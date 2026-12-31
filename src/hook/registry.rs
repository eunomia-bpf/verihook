#![forbid(unsafe_code)]
//! Serialized control plane. Public handles are generations, never mapping addresses.
use super::{Error, Result};
pub const CAPACITY: usize = 16_384;

#[derive(Clone, Copy)]
pub struct Entry {
    pub site: usize,
    pub target: usize,
    pub got: usize,
    pub generation: usize,
}

const EMPTY: Entry = Entry {
    site: 0,
    target: 0,
    got: 0,
    generation: 0,
};

pub struct Registry {
    slots: [Entry; CAPACITY],
    epoch: usize,
}

#[allow(
    clippy::large_const_arrays,
    reason = "const initialization of the retained registry"
)]
pub const INITIAL: Registry = Registry {
    slots: [EMPTY; CAPACITY],
    epoch: 0,
};

/// Inline hooks compete for a target. Slot hooks compete for a slot,
/// allowing different slots to point at the same target.
pub fn conflicts(entry: Entry, target: usize, got: usize) -> bool {
    entry.site != 0
        && if got != 0 {
            entry.got == got
        } else {
            entry.target == target
        }
}

/// Never wrap the generation counter and accidentally revive a stale handle.
pub fn ticket(index: usize, epoch: usize) -> Result<usize> {
    if index >= CAPACITY || epoch == usize::MAX {
        return Err(Error::Capacity);
    }
    Ok(epoch + 1)
}

impl Registry {
    /// Check for duplicates and predict the next reservation without mutation.
    /// The caller must serialize planning and reservation.
    pub fn plan(&self, target: usize, got: usize) -> Result<(usize, usize)> {
        if target == 0 {
            return Err(Error::Invalid);
        }
        let mut free = CAPACITY;
        let mut duplicate = false;
        let mut idx = 0;
        while idx < CAPACITY {
            let entry = self.slots[idx];
            if conflicts(entry, target, got) {
                duplicate = true;
                break;
            }
            if entry.site == 0 && free == CAPACITY {
                free = idx
            }
            idx += 1;
        }
        if duplicate {
            return Err(Error::Duplicate);
        }
        Ok((free, ticket(free, self.epoch)?))
    }

    /// Commit the first available slot and return its new generation.
    pub fn reserve(&mut self, site: usize, target: usize, got: usize) -> Result<usize> {
        if site == 0 {
            return Err(Error::Invalid);
        }
        let (free, generation) = self.plan(target, got)?;
        let Some(slot) = self.slots.get_mut(free) else {
            return Err(Error::Capacity);
        };
        *slot = Entry {
            site,
            target,
            got,
            generation,
        };
        self.epoch = generation;
        Ok(generation)
    }

    pub fn find(&self, id: usize) -> Result<(usize, Entry)> {
        if id == 0 {
            return Err(Error::Invalid);
        }
        let mut idx = 0;
        while idx < CAPACITY {
            if self.slots[idx].generation == id {
                break;
            }
            idx += 1
        }
        let entry = *self.slots.get(idx).ok_or(Error::Invalid)?;
        Ok((idx, entry))
    }
    // Used after restoration or to roll back an unpublished reservation.
    pub fn take(&mut self, id: usize) -> Result<usize> {
        let (idx, entry) = self.find(id)?;
        let Some(slot) = self.slots.get_mut(idx) else {
            return Err(Error::Invalid);
        };
        *slot = EMPTY;
        Ok(entry.site)
    }
}

#!/bin/sh
exec timeout -k 5 900 "$(dirname "$0")/../suite.sh" langs "$@"

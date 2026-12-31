import java.util.ArrayList;
import java.util.concurrent.CyclicBarrier;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;

public final class JavaJniTest {
    private static native void run(int command);

    public static void main(String[] args) throws Exception {
        System.load(args[0]);
        int threads = 8, calls = 10000;
        try (var pool = Executors.newFixedThreadPool(threads)) {
            for (int mode : new int[] {0, 8, 16, 32}) {
                run(mode);
                var start = new CyclicBarrier(threads);
                var workers = new ArrayList<Future<Void>>();
                for (int t = 0; t < threads; ++t) {
                    boolean collect = t == 0;
                    workers.add(pool.submit(() -> {
                        start.await();
                        for (int i = 0; i < calls; ++i) {
                            if (collect && i == calls / 2) System.gc();
                            Object value = i % 4 == 0 ? null : new Object();
                            try {
                                value.hashCode();
                                run(1);
                            } catch (NullPointerException expected) {
                                run(1);
                            }
                        }
                        return null;
                    }));
                }
                for (var worker : workers) worker.get();
                run(-threads * calls);
            }
        }
        System.out.println("OpenJDK JNI passed");
    }
}

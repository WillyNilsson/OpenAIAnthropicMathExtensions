// Independent re-implementation of the exhaustive search for single-failure-robust
// sparse arrays (RMRA model). Written from the problem definition, not from arrays.cpp.
// Differences on purpose: plain count arrays instead of bit masks, one layer = explicit
// four-way choice (none / left / both / right), final test straight from the definition.
//
//   gcc -O3 -march=native mysearch.c -o mysearch
//   ./mysearch N L [part]      part: 0 = site 2 absent, 1 = site 2 present (to split over 2 cores)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, L, part = -1;
static int marks[64], m;
static unsigned char present[256];
static int cnt[256];
static long long missing;                 // sum over d=1..L-1 of max(0, 2 - cnt[d])
static unsigned long long nodes, healthy, robust;

static inline void add(int x) {
    for (int k = 0; k < m; k++) {
        int d = x > marks[k] ? x - marks[k] : marks[k] - x;
        if (d < L && cnt[d] < 2) missing--;
        cnt[d]++;
    }
    marks[m++] = x; present[x] = 1;
}
static inline void rem(int x) {
    m--; present[x] = 0;
    for (int k = 0; k < m; k++) {
        int d = x > marks[k] ? x - marks[k] : marks[k] - x;
        cnt[d]--;
        if (d < L && cnt[d] < 2) missing++;
    }
}

// Straight from the definition: remove each interior sensor in turn; all of 1..L must survive.
static int is_robust(void) {
    int pos[64], n = 0;
    for (int x = 0; x <= L; x++) if (present[x]) pos[n++] = x;
    if (n != N) return 0;
    for (int f = 1; f < n - 1; f++) {
        unsigned char seen[256];
        memset(seen, 0, (size_t)L + 1);
        for (int a = 0; a < n; a++) if (a != f)
            for (int b = a + 1; b < n; b++) if (b != f) seen[pos[b] - pos[a]] = 1;
        for (int d = 1; d <= L; d++) if (!seen[d]) return 0;
    }
    return 1;
}
static void leaf(void) {
    if (missing != 0) return;
    healthy++;
    if (!is_robust()) return;
    robust++;
    printf("SOL N=%d L=%d :", N, L);
    for (int x = 0; x <= L; x++) if (present[x]) printf(" %d", x);
    printf("\n"); fflush(stdout);
}

// All layers {k, L-k} with k < i are decided. r sensors are still to be placed in [i, L-i].
// sym = 1 while the chosen set equals its mirror image.
static void rec(int i, int r, int sym) {
    nodes++;
    if (r == 0) { leaf(); return; }
    int j = L - i;
    if (j - i + 1 < r) return;                                   // not enough sites left
    if (missing > (long long)r * (2 * N - r - 1) / 2) return;    // not enough new pairs left
    if (i == j) {                                                // single middle site
        if (r == 1) { add(i); leaf(); rem(i); }
        return;
    }
    // part: -1 everything | 0 site 2 absent | 1 site 2 present | 2 site 2 present, L-2 absent | 3 both present
    int allow_absent = !(i == 2 && part >= 1);
    int allow_present = !(i == 2 && part == 0);
    int allow_left_only = !(i == 2 && part == 3);
    int allow_both = !(i == 2 && part == 2);
    // After this layer every later sensor lies in [i+1, L-i-1], so it is at distance
    // at most L-i-1 from anything: distance j = L-i can no longer gain a pair.
    if (allow_absent) {
        if (cnt[j] >= 2) rec(i + 1, r, sym);                     // none
        if (!sym) {                                              // right only (mirror of "left only" while symmetric)
            add(j);
            if (cnt[j] >= 2) rec(i + 1, r - 1, 0);
            rem(j);
        }
    }
    if (allow_present) {
        add(i);
        if (allow_left_only && cnt[j] >= 2) rec(i + 1, r - 1, 0); // left only
        if (allow_both && r >= 2) {
            add(j);
            if (cnt[j] >= 2) rec(i + 1, r - 2, sym);             // both
            rem(j);
        }
        rem(i);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    N = atoi(argv[1]); L = atoi(argv[2]);
    if (argc > 3) part = atoi(argv[3]);
    if (N < 3 || L < N - 1 || L > 200) return 2;
    m = 0; memset(present, 0, sizeof present); memset(cnt, 0, sizeof cnt);
    missing = 2LL * (L - 1);
    marks[m++] = 0; present[0] = 1;
    add(L);                                   // cnt[L] = 1 ; d = L is not counted in "missing"
    rec(1, N - 2, 1);
    printf("DONE N=%d L=%d part=%d nodes=%llu healthy_leaves=%llu robust_classes=%llu\n",
           N, L, part, nodes, healthy, robust);
    return 0;
}

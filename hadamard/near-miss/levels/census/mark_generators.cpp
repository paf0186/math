// Each row and column has a positive vertex and a negative vertex.
// Edges within a color join opposites. Cross edges encode the entries.
#include <iostream>
#include "nauty.h"

static void save(int, int *perm, int *, int, int, int) {
    for (int i = 0; i < 80; i += 2) std::cout << perm[i] << " ";
    std::cout << "\n";
}

int main() {
    constexpr int m = SETWORDSNEEDED(80);
    nauty_check(WORDSIZE, m, 80, NAUTYVERSIONID);
    for (int b = 0; b < 3; ++b) {
        graph g[80 * m];
        int lab[80], ptn[80], orbits[80];
        EMPTYGRAPH(g, m, 80);
        for (int i = 0; i < 80; ++i) {
            lab[i] = i;
            ptn[i] = (i + 1) % 40 != 0;
        }
        for (int i = 0; i < 80; i += 2) ADDONEEDGE(g, i, i+1, m);
        for (int i = 0; i < 20; ++i) {
            int row;
            if (!(std::cin >> std::hex >> row)) return 1;
            for (int j = 0; j < 20; ++j)
                for (int s = 0; s < 2; ++s)
                    ADDONEEDGE(g, 2*i+s, 40+2*j+(s^((row>>j)&1)), m);
        }
        DEFAULTOPTIONS_GRAPH(options);
        options.defaultptn = FALSE;
        options.userautomproc = save;
        statsblk stats;
        std::cout << "base " << b << "\n";
        densenauty(g, lab, ptn, orbits, &options, &stats, m, 80, nullptr);
    }
}

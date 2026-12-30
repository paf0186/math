"""Check translated repairs using the two J8 tiles and the separate repair."""

from itertools import permutations, product

import numpy as np


def circ(mask):
    return np.array([[1 - 2*((mask >> ((j-i) % 8)) & 1) for j in range(8)] for i in range(8)])


def walsh(n):
    return np.array([[(-1)**((i & j).bit_count() % 2) for j in range(n)] for i in range(n)])


def mixed(assignment, characters, s):
    return sum(
        characters[s, z] * assignment[z] @ assignment[z ^ s].T
        for z in range(len(assignment))
    )


def main():
    a, c = circ(17), circ(11)
    h = walsh(8)
    h[:, 0] *= -1
    h[1:] *= -1
    for t in (2, 4):
        for assignment in product((a, c), repeat=t):
            assert not np.array_equal(sum(y @ y.T for y in assignment), 8*t*np.eye(8))
    print("The optimal two-tile law has no dyadic row Gram at factors two or four")

    checked = 0
    w = walsh(4)
    for hh in (h, h.T):
        tiles = [a, c, c, hh]
        assert np.array_equal(sum(y @ y.T for y in tiles), 32*np.eye(8))
        assert np.array_equal(sum(y.T @ y for y in tiles), 32*np.eye(8))
        assert sum((y < 0).sum() for y in tiles) == 86
        for slot in set(permutations(range(4))):
            if slot.index(1) > slot.index(2):
                continue
            assignment = [tiles[i] for i in slot]
            for character in permutations((1, 2, 3)):
                b = w[(0, *character), :]
                assert any(np.any(mixed(assignment, b, s)) for s in (1, 2, 3))
                checked += 1
    print(f"All {checked} tested four-slot arrangements have a nonzero mixed product")
    print("For the displayed order (A,C,C,H), the standard s=1 product has maximum",
          int(np.abs(mixed([a,c,c,h], w, 1)).max()))


if __name__ == "__main__":
    main()

"""Regenerate the packed ranks in Triples.Sieve using forward edges only.

Rank zero means a forbidden initial triple. Rank r in 1..25 means that
one of the four required neighbours is missing after r-1 rounds. A rank
of 26 means the cell is still present. Each round is simultaneous.
The Lean proof checks the ranks locally and does not trust this program.
"""


def ranks():
    live = set(range(896))
    result = [0] * 1024
    for level in range(1, 27):
        for cell in live:
            result[cell] = level
        keep = live.copy()
        for multiplier in (2, 3):
            edges = {(i, (multiplier * i + r) % 1024)
                     for i in live for r in range(multiplier)}
            keep.intersection_update(i for i, j in edges if j in live)
            keep.intersection_update(j for _, j in edges)
        if keep == live:
            assert level == 26 and len(live) == 22
        live = keep
    return result


if __name__ == "__main__":
    # The low five bits hold cell zero. Print the hexadecimal literal
    # in short blocks that can be compared with the checked Lean source.
    table = ranks()
    packed = sum(rank << (5*i) for i, rank in enumerate(table))
    print(hex(packed))
    print([i for i, r in enumerate(table) if r == 26])
    # Three overlapping ten-bit cells form one twelve-bit word.
    # Both endpoints of its scaled interval must be near one multiple.
    for word in range(4096):
        if all(table[(word >> s) % 1024] == 26 for s in range(3)):
            distance = (805*word) % 4096
            assert distance == 0 or distance >= 4096-805

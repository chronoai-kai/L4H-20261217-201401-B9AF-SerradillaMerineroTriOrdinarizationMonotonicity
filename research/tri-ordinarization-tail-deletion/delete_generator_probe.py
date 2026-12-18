from collections import Counter
from time import monotonic


def is_generator(value, gaps):
    return value not in gaps and all(
        part in gaps or value - part in gaps
        for part in range(1, value // 2 + 1)
    )


def closure(gaps):
    for gap in gaps:
        if not all(part in gaps or gap - part in gaps for part in range(1, gap // 2 + 1)):
            return False
    return True


def eligible(gaps):
    genus = len(gaps)
    if genus < 3:
        return None
    m = next((number for number in range(1, genus) if number not in gaps), genus)
    if m > genus - 2:
        return None
    third_gap = sorted(gaps)[-3]
    if not closure((gaps - {third_gap}) | {m}):
        return None
    return m, third_gap, sum(number not in gaps for number in range(1, genus - 1))


def inspect(max_genus):
    start = monotonic()
    level = {frozenset()}
    totals = Counter()
    first = {}
    try:
        for genus in range(1, max_genus + 1):
            level = {
                gaps | {value}
                for gaps in level
                for value in range(max(gaps, default=0) + 1, 2 * genus)
                if is_generator(value, gaps)
            }
            counts = Counter()
            for gaps in sorted(level, key=lambda gs: tuple(sorted(gs))):
                facts = eligible(gaps)
                if facts is None:
                    continue
                m, third, depth = facts
                n = genus - 1
                F = max(gaps)
                if F < 2 * m or (n < 2 * m and F < 3 * m) or (2 * m <= n and is_generator(n, gaps)):
                    continue
                counts["remaining"] += 1
                for offset in range(1, 4):
                    value = n + offset
                    if 2 * m <= n and n in gaps and value < third and is_generator(value, gaps):
                        image = gaps | {value}
                        assert closure(image) and eligible(image) == (m, third, depth)
                        kind = f"delete_cutoff_plus_{offset}"
                        counts[kind] += 1
                        first.setdefault(kind, (genus, m, depth, sorted(gaps), value))
                        witness = next(
                            (b for b in range(1, max(gaps) - n + 1)
                             if b != value and b not in gaps and n + b in gaps),
                            None,
                        )
                        if witness is not None:
                            counts[f"disjoint_{offset}"] += 1
                            first.setdefault(
                                f"disjoint_{offset}", (genus, sorted(gaps), n, value, witness)
                            )
                        if closure(image - {n}) and eligible(image - {n}) == (m, third, depth):
                            counts[f"collision_{offset}"] += 1
                            first.setdefault(f"collision_{offset}", (genus, sorted(gaps), sorted(image - {n})))
            totals.update(counts)
            print(genus, len(level), dict(counts))
        print("totals", dict(totals))
        print("first witnesses", first)
        print("stopping reason: completed the requested genus range")
    finally:
        print(f"elapsed {monotonic() - start:.3f} seconds")


inspect(15)

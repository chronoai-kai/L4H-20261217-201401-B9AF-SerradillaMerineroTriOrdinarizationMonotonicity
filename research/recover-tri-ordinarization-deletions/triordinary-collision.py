from time import monotonic

START = monotonic()
STOP = START + 20
MAX_GENUS = 18


def multiplicity(gaps):
    return next(n for n in range(1, len(gaps) + 2) if n not in gaps)


def closed(gaps):
    return all(all(a in gaps or total - a in gaps for a in range(1, total // 2 + 1))
               for total in gaps)


def depth(gaps):
    genus = len(gaps)
    if genus < 3:
        return 0
    m = multiplicity(gaps)
    if m > genus - 2:
        return 0
    third = sorted(gaps)[-3]
    if not closed(gaps - {third} | {m}):
        return 0
    return sum(x not in gaps for x in range(1, genus - 1))


def children(gaps):
    if not gaps:
        yield frozenset({1})
        return
    conductor = max(gaps) + 1
    for k in range(conductor, conductor + multiplicity(gaps)):
        trial = gaps | {k}
        if closed(trial):
            yield trial


def two_rule_collision(group):
    tails = {}
    between = {}
    checked = 0
    for gaps in group:
        if monotonic() > STOP:
            raise TimeoutError
        r = depth(gaps)
        if not r:
            continue
        checked += 1
        _, second, third = sorted(gaps, reverse=True)[:3]
        cutoff = len(gaps) - 1
        for k in range(cutoff, second):
            if k in gaps or (k != cutoff and cutoff not in gaps):
                continue
            image = gaps | {k}
            if not closed(image) or depth(image) != r:
                continue
            if k < third and all(
                any(b not in gaps and u + b in gaps for b in range(1, cutoff))
                for u in gaps if cutoff <= u < k
            ):
                tails[image] = (gaps, k)
            if third < k < second:
                between[image] = (gaps, k)
    collisions = tails.keys() & between.keys()
    if collisions:
        common = min(collisions, key=lambda s: sorted(s))
        x, x_del = tails[common]
        y, y_del = between[common]
        print("eligible parents", checked, "tail outputs", len(tails), "between outputs", len(between))
        print("tail source", sorted(x), "deleted", x_del, "depth", depth(x))
        print("between source", sorted(y), "deleted", y_del, "depth", depth(y))
        print("shared image", sorted(common), "depth", depth(common), "collision outputs", len(collisions))
        return True
    print("eligible parents", checked, "tail outputs", len(tails), "between outputs", len(between))
    return False


example = frozenset({1, 2, 3, 4, 5, 8, 9, 11, 15})
assert closed(example) and closed(example | {10}) and depth(example) == depth(example | {10}) == 2
layer = {frozenset()}
ending = "completed genus bound"
try:
    for genus in range(MAX_GENUS + 1):
        print("genus", genus, "semigroups", len(layer))
        if two_rule_collision(layer):
            ending = "found first collision"
            break
        if genus < MAX_GENUS:
            following = set()
            for s in layer:
                if monotonic() > STOP:
                    raise TimeoutError
                following.update(children(s))
            layer = following
except TimeoutError:
    ending = "time budget reached before completing this genus"
finally:
    print("stopped:", ending, "elapsed seconds:", round(monotonic() - START, 4))

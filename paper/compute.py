"""Check the induced graph used in the illustration at L = 1."""
from ouropen_emit import Emitter

STEPS = {'A': (0, 0), 'B': (1, 0), 'C': (0, 1)}
F = 'BA' + 'BC' + 'ACAB' + 'CB' + 'CA'
G = F.translate(str.maketrans('BC', 'CB'))


def walk(word):
    side, x, y = 1, 0, 0
    yield side, x, y
    for letter in word:
        dx, dy = STEPS[letter]
        x, y = x + side * dx, y + side * dy
        side = -side
        yield side, x, y


def verify():
    out = Emitter()
    paths = [list(walk(word)) for word in (F, G)]
    out.check('simple_circuits', all(p[0] == p[-1] and
              len(set(p)) == len(p) - 1 for p in paths))
    out.check('shared_endpoints', set(paths[0]) & set(paths[1]) ==
              {(1, 0, 0), (-1, 0, 0)})
    vertices = set().union(*paths)
    induced = {frozenset((v, (-1, x + dx, y + dy)))
               for v in vertices for side, x, y in [v] if side == 1
               for dx, dy in STEPS.values()
               if (-1, x + dx, y + dy) in vertices}
    drawn = {frozenset(edge) for p in paths for edge in zip(p, p[1:])}
    out.check('induced_edges', induced == drawn)
    out.save()


if __name__ == '__main__':
    verify()

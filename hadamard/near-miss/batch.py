"""Give the decoder every input with group and target labels removed."""
import csv
import sys


def runs():
    for n in range(4, 33, 4):
        with open(f'raw/run{n}.csv') as f:
            yield from csv.DictReader(f)
        if n > 4:
            with open(f'raw/four{n}.csv') as f:
                yield from csv.DictReader(f)


if __name__ == '__main__':
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(['id', 'n', 'x'])
    for row in runs():
        w.writerow([row['id'], row['n'], row['x']])

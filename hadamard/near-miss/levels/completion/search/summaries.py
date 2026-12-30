"""Write CSV summaries of the detailed search results."""
import argparse
import csv
import json
from pathlib import Path


def path_rows(results):
    yield ['record', 'radius', 'stuck', 'requires_unit_loss',
           'preserve_edges', 'partial_loss_edges', 'replace_all_edges']
    for record, case in sorted(results.items()):
        for radius, result in sorted(case['radii'].items()):
            edge = result['exact_size_edges']
            yield [record, radius, sum(result['stuck_by_level'].values()),
                   sum(result['requires_unit_loss_by_level'].values()),
                   edge['preserve'], edge['partial_loss'], edge['replace_all']]


def block_rows(results):
    yield ['record', 'variant', 'tested', 'equal_magnitudes', 'factorizable',
           'full_masks', 'max_units', 'best_support_match', 'best_c_match',
           'best_d_match', 'best_common_match']
    for record, case in sorted(results.items()):
        comparison = case.get('original_factor_comparison', {})
        maxima = comparison.get('maxima', {})
        for variant in ('reduced', 'lifted', 'lifted_raw'):
            if variant not in case:
                continue
            entry = case[variant]
            yield [record, variant, entry['tested'], entry['equal_magnitudes'],
                   entry['factorizable'], comparison.get('full_masks'),
                   comparison.get('max_units'),
                   *(maxima.get(k, {}).get('rows') for k in ('support', 'c', 'd', 'common'))]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, default=Path('.'))
    args = parser.parse_args()
    for name, rows in (('paths', path_rows), ('blocks', block_rows)):
        with (args.directory / f'{name}.json').open() as source:
            values = json.load(source)
        with (args.directory / f'{name}.csv').open('w', newline='') as out:
            csv.writer(out, lineterminator='\n').writerows(rows(values))

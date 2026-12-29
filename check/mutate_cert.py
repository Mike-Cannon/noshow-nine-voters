# Writes damaged certificates; each checker must reject its copy. usage: python mutate_cert.py DATA_DIR OUT_DIR
import sys
data, out = sys.argv[1:]
def copy(name, new, change):
    rows = [l.rstrip('\n').split('\t') for l in open(f'{data}/{name}') if l.strip()]
    change(rows); open(f'{out}/{new}', 'w', newline='\n').write('\n'.join('\t'.join(r) for r in rows) + '\n')
def swap(v):                      # voter v always casts the reversed ballot, so the additions still link up
    def go(rows):
        for r in rows:
            if r[v] != '-': r[v] = r[v][::-1]
    return go
copy('sunil_labelled_9.tsv', 'bad_sunil.tsv', swap(0))
copy('eckersley_profiles.tsv', 'bad_eckersley.tsv', swap(0))
def extra(rows): rows[0].append('aebcdf')        # one ballot too many in profile 1
copy('eckersley_profiles.tsv', 'bad_eckersley_extra.tsv', extra)
def last_two(rows):                              # voter 7: prefixes still match, but profile 18 loses its Condorcet winner
    for r in rows:
        if r[6] == 'feadcb': r[6] = 'feadbc'
copy('eckersley_profiles.tsv', 'bad_eckersley_sum.tsv', last_two)
def uniform(rows):                               # consistent lotteries, but too far from the required bound
    for r in rows:
        if '60' not in r[1:]: r[1:] = ['10'] * 6
copy('eckersley_lotteries.tsv', 'bad_lotteries_loss.tsv', uniform)
def lottery(rows): rows[-1][1:3] = ['60', '0']; rows[-1][3:] = ['0'] * 4
copy('eckersley_lotteries.tsv', 'bad_lotteries.tsv', lottery)

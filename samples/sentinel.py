"""A sliding-window maximum with a magic sentinel.

Bounded-exhaustive and random tests (values in [-10, 10]) cannot tell it from
the real thing; `python -m quadfix samples/sentinel.py --rewrite out.py --prove`
finds the input where it is wrong and refuses the rewrite.
"""


def window_peak(values, width):
    peaks = []
    for start in range(len(values) - width + 1):
        best = -1000                      # assumes values never go below -1000
        for j in range(start, start + width):
            if values[j] > best:
                best = values[j]
        peaks.append(best)
    return peaks

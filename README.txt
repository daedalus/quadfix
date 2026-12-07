quadfix patch series: shift support + tchoukaillon (OEIS A382454)

Apply with:
  git am 000*.patch

Or, after unzipping:
  unzip quadfix-shift-and-tchoukaillon-patches.zip
  git am 000*.patch

Two commits:
  0001: feat(proof): support lshift/rshift by a concrete amount
  0002: feat(specs): add tchoukaillon (OEIS A382454) and prefix-sum replacement

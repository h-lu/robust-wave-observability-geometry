# Lean formalization

This project contains the complete proofs of the five numbered principal results of the [paper](../paper.pdf). See the repository README for the mathematical scope.

The frozen types are in `Challenge.lean` and `Solution/Statement.lean`. The proof entry points are `Solution/Theorem11.lean`, `Solution/Theorem12.lean`, `Solution/MovingConclusions.lean`, and `Solution/Theorem14.lean`; `Solution.lean` imports the completed proofs.

With Lean 4.36.0 and the locked Mathlib dependencies, run:

```sh
lake --no-cache build Challenge Solution
```

Challenge has five deliberate placeholders for the comparison input; the Solution closures use only propext, Quot.sound and Classical.choice. The standard Comparator, Lean kernel, Con-Ron and NanoDa accepted the exact joint export locally. Hosted verification is tracked by the repository's dynamic CI badge.

Third-party sources in `vendor/TauCeti` derive from [Tau Ceti, pinned revision d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), with upstream contributor headers and [Apache-2.0 license](vendor/LICENSE) preserved. The proof of `TauCeti.W1p0.isCompactOperator_valueL` in [RellichKondrachov.lean](vendor/TauCeti/Analysis/Sobolev/RellichKondrachov.lean) was adapted for efficient kernel replay; its theorem statement and definitions are unchanged. Original proof code is licensed under [Apache-2.0](../LICENSE), and the paper retains [CC BY 4.0](../PAPER-LICENSE.md).

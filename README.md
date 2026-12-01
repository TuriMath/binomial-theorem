# Binomial theorem

(x + y)ⁿ = Σₖ C(n,k) xⁿ⁻ᵏ yᵏ, for x, y in any commutative ring and every natural number n, with k running from 0 to n.

**Source:** Wikipedia, "Binomial theorem"; Freek Wiedijk, *Formalizing 100 Theorems*, item 44.
**Status:** verified, Tier 1. This one is calibration: Mathlib already has the result, and we re-proved it to test the pipeline.

## What is checked

`Theorems/BinomialTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved by induction with Pascal's rule, not by citing add_pow. Hardest part: index shifting with sum_range_succ' and truncated subtraction n+1-k.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

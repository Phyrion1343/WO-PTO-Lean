# Finite bare cutoffs and the integer points of 1-Y

[Combined statement](../OrdinalPTO.lean#L54) · [Lean entry](../OneYTruth/BareGap.lean) · [Axiom reports](BareGap.txt)

For a positive external integer $n$, let $d_{n+2}$ denote the order type of the strict initial segment below $[1,n+2]$ in the generated lexicographic **1-Y** order. The Lean [definition of rank](../OneYTruth/PairPTO/ActualOrdinal.lean#L21) uses `Ordinal.typein`. In particular, `seedWord (n+1)` has values `[1,n+2]`.

$$
|N_n^-|_{\mathrm{WO}}=|N_n^+|_{\mathrm{WO}}=d_{n+2}.
$$

This is the pointwise result from Astra's *裸截止与 1-Y 的整数点* (14 December 2026). The Lean construction uses a partial recursion calculus for the upper bound. The [strict bound](../OneYTruth/BareGap/Exact.lean#L16) applies to every individual presentation in the global spectrum. Equality holds at the supremum. In particular both spectra have the same supremum, and no individual presentation attains it. The proof makes no claim of mutual interpretability.

## Which cut is being measured?

Let $A$ be the designated old model and $a$ its ordinal height. The two [first-order theories](../OneYTruth/BareGap/Theory.lean) use the same thin base. Its [WO convention](../OneYTruth/BareGap/Spectrum.lean) tests an actual computable well-order, allowing a recursive domain. The WO sentence uses programs evaluated in the old model and tests descent against reals of the outer structure.

* For the global theory `plus n`, the ordinal $c=a\cdot n$ has a block chart. The [history](../OneYTruth/BareGap/History.lean#L12) provides carrier, assignments and satisfaction at every $i<c$. Its terminal union $D_c$ exists as a set, and $D_a=A$. No satisfaction table at $c$ is required. This is the precise meaning of the extra level in the shorthand $a\cdot n+1$.
* For the local theory `minus n`, one block requires only the base. With more blocks there is one common containing set. For every $j<n-1$ and every internal old ordinal $q<a$, a local chart and a closed history reach $a\cdot(j+1)+\omega^2(q+1)+2$, with carrier $A$ at $a$ and final carrier contained in the common set. The witnesses need not form a single function.
* [Restriction](../OneYTruth/BareGap/Restriction.lean) gives local witnesses from the strict global history. The theorem `sandwich` in [Spectrum](../OneYTruth/BareGap/Spectrum.lean) transfers the resulting comparison to the two WO ordinals.

## Proof map

1. **Lower bound.** At fixed initial width, [Width](../OneYTruth/BareGap/Width.lean) identifies a recursive Kleene–Brouwer order and proves cofinality as the width varies. The endpoint construction uses a finite number of static rows above the dynamic bands. [Lower](../OneYTruth/BareGap/Lower.lean#L34) proves the fixed-width instances with auxiliary true arithmetic. [Guard](../OneYTruth/BareGap/Guard.lean) eliminates the finite support of those extra sentences for the ordinal bound. The comparison program may change in this step.
2. **Upper bound for one block.** [FirstExact](../OneYTruth/BareGap/FirstExact.lean) uses the static challenge construction. It gives the strict upper bound at $[1,3]$.
3. **Upper bound for two or more blocks.** The [sparse calculus](../OneYTruth/BareGap/Partial.lean) requires the recursive equation at occupied stages and at cofinally many stages for each tuple. [SparseRefute](../OneYTruth/BareGap/SparseRefute.lean) converts a proof at the global cut to a refutation in this calculus. [Updates](../OneYTruth/BareGap/Updates.lean) and [Recur](../OneYTruth/BareGap/Recur.lean) verify these two kinds of instances. [Compile](../OneYTruth/BareGap/Compile.lean) converts the refutation to a challenge machine. Its endpoints belong to a single finite-width order whose [strict rank bound](../OneYTruth/BareGap/FairBound.lean) is below the required seed.
4. **Equality and supremum.** [Exact](../OneYTruth/BareGap/Exact.lean#L31) combines the two bounds and uses cofinality of the original seeds. In `finite_sup`, $k+1$ ranges over all positive block counts. The result takes the supremum of the individual WO ordinals.

## Reproduction

Run from the repository root after obtaining the pinned dependencies.

```sh
lake build OneYTruth.BareGap
lake env lean OneYTruth/BareGap.lean
lake env lean --run Replay.lean --local OneYTruth.BareGap
```

The [combined verification record](README.md) includes this entry and the rest of the project.

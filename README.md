# Complete mappings of Clifford semigroups

[中文说明](README.zh-CN.md) · [Proof guide](NOTE.md) · [Claim index](CLAIMS.md) · [Priority review](PRIORITY.md) · [Verification log](verification/check.txt)

A complete mapping of $S$ is a permutation $f$ of the entire carrier for which $x\mapsto xf(x)$ is also a permutation. For Clifford semigroups of any cardinality the criterion below reduces this problem to finite group tests and a covering problem on a partially ordered set.

## Classification

Take a regular semigroup with central idempotents. Order its idempotents by $e\le d$ if $ed=e$. Write $G_e$ for the group at $e$. Mark a level if $G_e$ is finite and has no complete mapping.

Form a partially ordered set $P$ as follows.

* A finite group contributes a single point.
* An infinite group $G_e$ contributes a copy of the integer chain for each element of $G_e$. Distinct copies at this level are incomparable.
* Across distinct levels use the strict order of the levels.

**The semigroup has a complete mapping if and only if there is a family of pairwise disjoint strictly increasing copies of $\mathbb Z$ in $P$ covering every marked point.** Chains may skip points and visit unmarked levels. The empty family is allowed.

[`clifford_iff`](CliffordCM/Intrinsic.lean#L167) proves the statement directly from the two semigroup conditions. [`criterion`](CliffordCM/Criterion.lean#L10) proves a somewhat more general version for ordered families of group tables. The criterion is structural. It does not provide a decision procedure on arbitrary presentations of infinite orders. The finite tests use the definition of a complete mapping on the finite group, with no classification theorem assumed.

## Consequences and limitations

* With at most countably many marked levels it suffices to find a chain through each separately. With countably many levels all finite, these are simply chains in the original order. See [`countable_bad` and `countable_finite`](CliffordCM/Criterion.lean).
* With finitely many levels, each marked level needs an infinite group strictly above and another strictly below. See [`finite_levels` and `three_levels`](CliffordCM/Bounds.lean).
* An uncountable antichain between two countable tails, with a group of order two everywhere, defeats the individual-chain test. See [`antichain_example`](CliffordCM/Fork.lean#L170).
* Changing the connecting maps while keeping the indexed groups and order fixed preserves the answer. See [`same_layers`](CliffordCM/Criterion.lean#L13).

The proof uses a two-column exchange and independent supplies of identity projections. It needs neither the finite group near-transversal theorem nor Hall–Paige. The infinite matching lemma and the two-permutation idea have [earlier implementations](https://github.com/QingCaiA/infinite-complete-mappings/tree/31ae92f15a9f50e2100881b326443da220796659). The classification, allocation argument and intrinsic reduction are proved here.

This treats the Clifford subclass of [Araújo et al., Problem 15.2, p. 59](https://arxiv.org/pdf/2608.25092v1#page=59) and the ordinary $k=1$ Clifford case of [Problem 15.8, p. 60](https://arxiv.org/pdf/2608.25092v1#page=60). General inverse and regular semigroups and higher powers remain outside this work. This is AI-assisted research. No claim of peer review, global priority or first formalization is made.

## Reproduce the verification

Use Git, Python 3.10+ and Lean via elan. Run from a fresh checkout.

```sh
git clone https://github.com/QingCaiA/clifford-complete-mappings.git
cd clifford-complete-mappings
lake exe cache get
python verify.py
```

The [toolchain](lean-toolchain) selects Lean 4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and seven transitive packages. An already built matching Lake package directory can be supplied as `CLIFFORD_DEPS` in place of the cache step. The recorded run used this option. The script verifies the eight Git revisions and checks for tracked changes.

[`verify.py`](verify.py) builds the 15 modules serially with `lean -j1 -DwarningAsError=true` into a new empty directory. [`Audit.lean`](Audit.lean) prints 32 public theorem signatures and their individual axiom sets and checks the transitive union for every project declaration. [`Replay.lean`](Replay.lean) re-submits the declarations to Lean's kernel with only the external imports in the starting environment. It rejects project axioms, unsafe and partial constants. The recorded result is **306 declarations, including 184 theorem declarations**, with only `propext`, `Classical.choice` and `Quot.sound`. Use `python verify.py --record` to regenerate the log and input hashes.

Replay uses the same Lean kernel and trusts the pinned external libraries. It neither rebuilds mathlib from source nor supplies an independent implementation of the kernel. Some definitions use `noncomputable` to avoid executable auxiliary code. Their terms are kernel checked. The verification tools adapt those of the [earlier repository](https://github.com/QingCaiA/infinite-complete-mappings/tree/31ae92f15a9f50e2100881b326443da220796659).

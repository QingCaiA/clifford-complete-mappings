# Claim-to-proof index

All declaration names below are relative to `CliffordCM`. [The transcript](verification/check.txt) records the actual public signatures and axiom dependencies. The [proof guide](NOTE.md) explains the argument.

## Semantics and main statements

| Written assertion | Exact formal location and scope |
| --- | --- |
| A complete mapping on the whole carrier | [`HasCM`](CliffordCM/Basic.lean#L12) uses two bijectivity requirements on $f$ and $x\mapsto x f(x)$. No algebraic condition on $f$ is imposed. |
| Every Clifford semigroup, arbitrary cardinality | [`Clifford`](CliffordCM/Intrinsic.lean#L10) assumes an associative multiplication, `∀ x, ∃ y, x*y*x = x` and centrality of every idempotent. [`clifford_iff`](CliffordCM/Intrinsic.lean#L167) takes just these data. There is no pre-supplied decomposition, inverse operation, finiteness or countability. |
| Which groups and which order | [`unitAt`, `unit_mul`, `Level`, `levelOrder`, `Layer` and `layerGroup`](CliffordCM/Intrinsic.lean) use all idempotents, order $ed=e$, and fibers of the local identity. `decode`, `restrictTo` and `intrinsicTable` construct the required table. `transport` transfers the result both ways. |
| More general table version | [`Table`](CliffordCM/Basic.lean#L16), [`criterion`](CliffordCM/Criterion.lean#L10), [`necessary`](CliffordCM/Necessary.lean#L233), [`sufficient`](CliffordCM/Assemble.lean#L212). The laws include both level inequalities, group multiplication within each level, and a homomorphism acting from a strictly higher row on a lower column. Neither associativity across levels nor a meet operation is separately required in this version. |
| Marked levels and expanded order | [`Bad`, `Point`, `base`, `Rise` and `Cover`](CliffordCM/Basic.lean#L25). The point coordinates are a level, one element of its group, and an integer. At finite levels `ok` forces the last two to be $1,0$. The same-level comparison uses equality of the dependent pairs of level and element. `finite_point`, `rise_le`, `rise_irr` and `rise_trans` check this model. |
| Pairwise disjoint two-sided chains | `Cover` quantifies over an index type $I$ and **one injection** $I\times\mathbb Z\to P$. `Rise` is required at every consecutive pair. Transitivity gives strict increase. Every marked base point belongs to the range. There is no requirement to hit other points. |
| Invariance with respect to connecting maps | [`same_layers`](CliffordCM/Criterion.lean#L13) compares two tables with identical underlying indexed groups and order. No assertion about the number of mappings or the actual permutations is made. |

The core declarations use one arbitrary universe `u`. In particular the groups may be noncommutative and of different cardinalities. Empty index types are harmless. The two concrete specializations `three_levels` and `antichain_example` use small types.

## Specializations and counterexample

| Assertion | Formal location |
| --- | --- |
| At most countably many marks, with arbitrary other levels | [`Through` and `countable_bad`](CliffordCM/Criterion.lean#L16). Each mark has its own integer-indexed chain, with unrestricted overlap in this test. |
| Countably many levels all finite | [`countable_finite`](CliffordCM/Criterion.lean#L37) uses `StrictMono` directly in the original order. |
| Finite number of levels, possibly infinite groups | [`through_between` and `finite_levels`](CliffordCM/Bounds.lean). The quantifiers are for every bad level there exist two bounding infinite groups. They may depend on the level. |
| Three totally ordered levels with a bad middle | [`three_levels`](CliffordCM/Bounds.lean#L48). Both outer groups must be infinite, and this suffices for any table satisfying the laws. No nontrivial-image condition occurs. |
| Split-zero order and product | [`Fork`, `forkOrder`, `forkMeet`, `line`, `productTable`, `productSemigroup` and `productClifford`](CliffordCM/Fork.lean). Integer coordinate zero has one point per element of $A$. The operation is meet in the first coordinate and group multiplication in the second. |
| Individual chains everywhere, no disjoint cover | [`fork_through` and `fork_no_cover`](CliffordCM/Fork.lean#L111). The former requires nonempty $A$. The latter holds for any uncountable $A$ and any fixed finite group without a complete mapping. |
| Concrete Clifford counterexample | [`boolGroup`, `xor_bad` and `antichain_example`](CliffordCM/Fork.lean#L153). The latter simultaneously checks the Clifford hypotheses, every local failure, every individual chain and failure of a complete mapping on the full product. The local group operation is Boolean XOR. |

## Proof ingredients

* [Chains.lean](CliffordCM/Chains.lean) proves `countable_rising_perm`, `countable_components`, `rising_perm`, `rising_perm_iff_chains` and `countable_cover_iff`. The countability of the fibers of the two chosen steps is important in the arbitrary-cardinality lemma. [Necessary.lean](CliffordCM/Necessary.lean) verifies it for the two permutations arising from the transversal.
* [`layout_of_cover`](CliffordCM/Layout.lean#L23) counts chains through a given infinite level, proves uniqueness at finite levels, and supplies the upper and lower alternatives. [`reserve`](CliffordCM/Reserve.lean#L39) quantifies over a family of homomorphisms into possibly different finite groups. It chooses an injective family of kernel elements disjoint from an injective copy of the source. [`zones`](CliffordCM/Donors.lean#L69) allocates the countable sets of available rows.
* [`place`](CliffordCM/Transfer.lean#L61) takes explicit finite extension hypotheses. [`swapBlock` and `finitePlacement`](CliffordCM/Finite.lean) prove the relevant instance. [`smallSolution`](CliffordCM/Assemble.lean) supplies those hypotheses, handles untouched levels, and tracks the rows left over.
* [`infinite_matching`](CliffordCM/Infinite.lean#L86) is the earlier three-coordinate existence lemma. [`infinitePlacement`](CliffordCM/Infinite.lean#L158) checks the hypotheses for actual rows including imported rows, with no injectivity required of their projections. [`bound` and `assignment`](CliffordCM/Assemble.lean) prove the cardinal estimate and partition into solved layers. `sufficient` converts back from columns to a row permutation.

The proof has no assumption about the existence of near transversals or about Sylow subgroups. It leaves the finite group test as `HasCM` on that finite group. No formalization of Hall–Paige, of Goddyn–Halasz, of a general $k$-power criterion, or of a complete classification of all inverse semigroups is claimed.

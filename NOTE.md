# A chain criterion for complete mappings

The [statement](README.md#classification) uses classical choice. The [proof index](CLAIMS.md) links each step to its Lean declaration.

## From the semigroup to its table

Suppose $S$ is regular and every idempotent is central. For each $x$ choose $b$ with $xbx=x$. Then $y=bxb$ satisfies $xyx=x$ and $yxy=y$. The two central idempotents $xy$ and $yx$ agree. Indeed their product reduces to one of them in one order and to the other in the reverse order.

Put $u(x)=xy$. This is the unique $e$ satisfying $ex=x$ and $e\in xS$. For if $e=xt$, then $u(x)e=e$ and $eu(x)=u(x)$. Centrality identifies the two. Applying this test to $u(x)u(z)$ gives

$$
u(xz)=u(x)u(z).
$$

For the right-ideal condition take the product of the chosen inverses in reverse order. Also $u(y)=u(x)$ for the chosen mutual inverse, and each idempotent is its own support. Thus $G_e=\{x:u(x)=e\}$ is a group with identity $e$. The ordered set of levels is the idempotents ordered by $e\le d$ exactly when $ed=e$. For $e<d$ the map $G_d\to G_e$ given by $x\mapsto ex$ is a homomorphism by centrality. For $z\in G_e$ we have $xz=(ex)z$.

[Intrinsic.lean](CliffordCM/Intrinsic.lean) constructs these groups and transports complete mappings along the bijection between their disjoint union and $S$. In fact the remaining argument works with just the following laws, recorded in [`Table`](CliffordCM/Basic.lean). The product level is below both inputs, multiplication within a level is its group multiplication, and a higher row applied to a lower column acts by the displayed type of group homomorphism. No laws relating different homomorphisms are used. The order may be any partial order under these hypotheses.

## From a transversal to disjoint chains

Write $F(x)=f(x)$, $P(x)=xf(x)$ and $Q=P\circ F^{-1}$. Both $P$ and $Q$ are permutations that can only decrease levels. For either permutation a finite level has an exit if and only if it has an entrance. This follows by restricting the permutation or its inverse to the finite level when there is no exit.

Call a finite level active if at least one permutation exits it. Every marked level is active. Otherwise $P$ and $Q^{-1}$ preserve the level, so $F=Q^{-1}P$ restricts to an injection of it into itself, necessarily a permutation. Together with $P$ it gives the forbidden local complete mapping.

Take the active finite points and all expanded infinite points. Represent an edge endpoint in a finite group by its single point. In an infinite group represent the actual element $a$ by position $0$ on the integer chain labelled $a$. At each active finite point choose a strictly higher neighbor from an entrance and a strictly lower neighbor from an exit. At every infinite point use the adjacent points on its own integer chain. Each of the two chosen functions has countable fibers. Indeed, at the other end of an edge one can recover possible origins using the two reverse permutations and the labels of that endpoint. Each point represents only finitely many original elements. Vertical neighbors have the same label. An endpoint may be shared between the two permutations.

The undirected components of the two functions are countable by taking successive neighborhoods. Within a component, alternate requests to supply a successor and a predecessor in a growing finite one-to-one matching. Every point has arbitrarily long strict increases and decreases there, so a fresh choice is always possible. The resulting permutation increases strictly. Its orbits give the required disjoint copies of $\mathbb Z$. See [Necessary.lean](CliffordCM/Necessary.lean) and [Chains.lean](CliffordCM/Chains.lean).

## Reading the capacities of a cover

For each chain $i$ let $C_i$ be its set of original levels. [Layout.lean](CliffordCM/Layout.lean) extracts the following information.

1. Each $C_i$ is countable. A finite level belongs to at most one $C_i$, and every marked level belongs to one.
2. An infinite level $e$ of size $\kappa$ belongs to at most $\kappa$ chains. Pick one point from each visit by a distinct chain and use disjointness and $|G_e\times\mathbb Z|=\kappa$.
3. Above each finite level on a chain there is an infinite level on it or infinitely many distinct finite levels on it. The analogous statement holds below. Indeed the corresponding tail has infinitely many positions and cannot repeat a finite level.

A finite level outside all chains is solved locally. The rest of the proof constructs the rows used by each column. On each level the products will be a permutation of that level.

## A supply of rows acting as the identity

For an infinite source $G_e$ allocate a row for each request $(i,b,n)$ with $e,b\in C_i$, $b<e$, $G_b$ finite and $n\in\mathbb N$. The row must project to $1$ in $G_b$. There are at most $\kappa=|G_e|$ such requests. Interleave $\kappa$ further requests for arbitrary rows to keep in reserve.

Order the combined requests in type the initial ordinal of $\kappa$. Even for singular $\kappa$ the earlier choices at each step number strictly less than $\kappa$. They cannot exhaust any required kernel. If they did, multiplying them by representatives of the finitely many image values would cover $G_e$, which is impossible. Thus all the rows can be chosen distinctly. See [Reserve.lean](CliffordCM/Reserve.lean).

Give chain $i$ access to its allocated rows and all rows in its finite levels. These countable sets of rows are pairwise disjoint. For each finite target $b$ on the chain, infinitely many available rows act as the identity on its columns. If no infinite level lies above $b$ on this chain, take the identities of the infinitely many higher finite levels. See [Donors.lean](CliffordCM/Donors.lean).

## The exchange that avoids a finite group theorem

Process each chain separately. Enumerate its finite levels and the rows of finite levels on it that have **no lower infinite level on the chain**. Require every listed level to be filled and every listed row to be used. At any finite stage only finitely many levels and rows have been used. Skip fulfilled requests.

To fill an unfilled level, use distinct unused identity-acting rows for all its columns. To accommodate a required unused row $r$, choose a lower finite level $b$ still unfilled with all its own rows unused. Such levels are infinite in number before the finite exclusions. Put $a$ equal to the projection of $r$ into $G_b$.

| Column | Chosen row | Product in the target group |
| --- | --- | --- |
| $1$ | $r$ | $a$ |
| $a$, only when $a\ne 1$ | The local row $a^{-1}$ | $1$ |
| Every other column $y$ | A different unused identity-acting row, avoiding the two designated rows | $y$ |

This exchanges the symbols $1$ and $a$. When $a=1$ only the first and last rules apply. The construction includes singleton groups and noncommutative groups. [Finite.lean](CliffordCM/Finite.lean) proves the exchange and [Transfer.lean](CliffordCM/Transfer.lean) proves the countable extension argument using finite sets of compatible, immutable blocks. A level that has donated a row can still be filled later using the first rule for an unfilled level.

This use of many higher identity projections is the reason neither a near transversal nor a compactness argument for a two-sided recurrence is needed.

## Finishing all infinite levels

Any unused finite row now has a strictly lower infinite level on its chain. Choose one such destination for it. Every unused infinite row stays at its original level. At $e$ the assigned set of rows has size $\kappa$. It contains the reserved copy of $G_e$, and at most $\kappa$ chains each contribute at most countably many finite rows.

For [`infinitePlacement`](CliffordCM/Infinite.lean) label this set of rows by $G_e$ and consider allowed triples of column, row and product. A fixed row, even one from above, has a whole permutation of column-product pairs. At a fixed column the reserved local rows give $\kappa$ distinct products. At a fixed product $z$ the reserved rows $x$ give distinct columns $x^{-1}z$. This verifies the three hypotheses of the earlier [matching lemma](https://github.com/QingCaiA/infinite-complete-mappings/blob/31ae92f15a9f50e2100881b326443da220796659/InfiniteCM/Bateman.lean#L83), included here with its proof. For clarity, it orders all coordinate requests by the initial ordinal. Each unfulfilled request has a choice avoiding both sets of used coordinates, since the union of two smaller cardinalities is still smaller.

[Assemble.lean](CliffordCM/Assemble.lean) shows that these assignments partition all rows. The function from columns to their selected rows is bijective, and the column-to-product function is the disjoint union of the level permutations. Inverting the first function gives the required complete mapping.

## Boundaries

For countably many marks take one chain through each and consider their countable union. The same matching argument on this union makes the chains disjoint. For a finite set of levels, both tails through a finite mark must encounter infinite levels. Conversely a vertical tail in each of two bounding infinite levels supplies a chain through the mark.

For the counterexample split level zero of $\mathbb Z$ into an uncountable antichain $A$. Meet of distinct middle points is $-1$. Take a group of order two at every point with the usual direct product multiplication. Each point is marked and each lies on an integer chain. A disjoint cover would give each middle point a distinct successor in the positive integers. This contradicts uncountability. [Fork.lean](CliffordCM/Fork.lean) checks the order, meet, semigroup, local failure and global obstruction. See the [priority review](PRIORITY.md) for an earlier one-sided order example.

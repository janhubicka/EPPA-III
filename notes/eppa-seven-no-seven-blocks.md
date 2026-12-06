# No seven-block witnesses below 224

This strengthens the preceding [forced-six-map and valuation obstructions](eppa-seven-valuation-obstruction.md). In particular the global interval remains 119 <= eppa(7) <= 224, but a whole natural family of potential improvements to the parity construction is now excluded.

**Theorem.** For each of F~a??, FJY??, F~z_?, and F~r??, a minimum EPPA witness of order less than 224 has no invariant partition into seven blocks.

The argument also excludes all natural alternating or symmetric block quotients below this order **when the block kernel is transitive on each block**. We use the exact finite groupoid check of the previous note and the pinned primitive group catalogue, rather than a census of vertex-transitive hosts.

## 1. Descent of a permutation action with transitive normal kernel

Let L be a transitive permutation group of degree m<32, and let pi:L -> Q be a surjection with transitive kernel K, where Q is A_d or S_d, d>=6.

**Descent lemma.** If L is imprimitive, there is a transitive permutation group of smaller degree admitting a surjection onto Q with transitive kernel.

Take an invariant partition into b blocks of size s (m=bs, b,s>=2), and write N for the kernel of the block action.

If pi(N)=1, the quotient block action L/N still surjects onto Q, with transitive kernel the image of K, as required.

Otherwise pi(N) contains A_d, by normality in Q. If s<d this is impossible: N embeds into a product of b copies of S_s. The filtration obtained by successively killing its coordinate projections has factors isomorphic to subgroups of S_s, all of order at most s!<|A_d|. Hence N cannot have A_d as a composition factor.

Thus s>=d>=6 and b<=5. For each block B_i let N_i be the kernel of the restriction of N to B_i. All pi(N_i) are equal, since K is transitive on blocks and conjugation by K acts trivially on Q. They are normal subgroups of pi(N), so if nontrivial they contain A_d. If all these images contain A_d, the intersection of all N_i has image containing A_d: use [N_i,N_j] <= N_i intersection N_j, and [A_d,A_d]=A_d, inductively. This contradicts the faithfulness of the original action, because the intersection is trivial. Therefore pi(N_i)=1.

Let L_B and L_(B) be the setwise and pointwise stabilisers of one block B. Transitivity of K on the blocks gives pi(L_B)=Q. The image pi(L_(B)) is normal in Q. Since L_(B) intersect N=N_i is killed, this image is a quotient of a subgroup of S_(b-1), which is solvable for b<=5. No nontrivial solvable normal subgroup of Q exists. Hence pi kills L_(B), and descends to the induced group L_B^B on s points. The image of K intersect L_B is transitive there (an element of K carrying one point of B to another necessarily preserves B). This is the required smaller permutation action. QED.

The lemma is useful independently of EPPA: it avoids classifying the imprimitive local permutation groups individually.

## 2. Primitive local groups of degree less than 32

For Q=S6, a primitive local group L of degree m with transitive kernel must have |L| divisible by 720m. The pinned PrimGrp catalogue (gps1.g, upstream commit 4ce779157c2a89b2ef513caf1efb2afb905baf2b) contains 242 entries at degrees 2 through 31. The explicit entries passing the divisibility test are:

| Degree | Group |
|---:|---|
| 11 | M11 |
| 12 | M12 |
| 16 | 2^4:GL(4,2) |
| 16 | 2^4:S6 |
| 22 | M22, M22:2 |
| 23 | M23 |
| 24 | M24 |
| 28 | PSp(6,2) |

The catalogue's symbolic entries are separately checked: they are natural alternating/symmetric groups, prime-degree affine groups, and almost simple projective or set actions. The prime-affine groups are solvable. An almost simple group cannot have a quotient S6 with nontrivial kernel: either the simple socle is killed, leaving the solvable outer quotient, or its image is the simple normal subgroup A6 and the kernel centralises the socle, hence is trivial. Here one only needs the standard simple-group and outer-group descriptions for the particular projective, symmetric and sporadic families in the list. The groups of degree <=5 are too small. The trivial kernel cannot be transitive on a nontrivial set.

Thus all the almost simple entries in the table are excluded as well. A surjection from 2^4:GL(4,2) kills the normal translations, but GL(4,2) is simple and not S6. The sole possibility is 2^4:S6 in its affine action of degree 16, with kernel exactly the regular translations 2^4.

By the descent lemma, any imprimitive local action of degree <32 would yield a primitive such action of degree <=15. Hence it too is impossible.

**Corollary.** For any transitive L of degree 2<=m<32 mapping onto S6 with transitive kernel, m=16, L=2^4:S6 (in the pinned primitive action), and the kernel is the regular elementary abelian group of order 16.

## 3. Application to seven blocks

Let Gamma be the full automorphism group of a minimum EPPA witness H for one of our four targets, with an invariant partition into seven blocks. Neither the target nor its complement is a union of cliques. By the transversal lemma the seven selected points meet all seven blocks. Each target has a twin transposition, which is an actual transposition in the quotient action, and that action is transitive of prime degree. Thus P=S7.

The previous forced-six-map check rules out a nontrivial faithful refinement by the orbits of the block kernel K. We reran the constituent coset computations: for F~a?? the candidate configurations at orders 42,70,105,140 number 1,1,1,8; for F~z_? those at 70,140 number 1,8; for F~r?? the order-105 configuration is unique; FJY?? has no candidate faithful action. No configuration satisfies the necessary pair-orbital and transporter conditions. Hence K is transitive on each block.

Fix a block B. Denote its local permutation group by L_B, the image of K by K_B, and the image in P_B=S6 of the pointwise block stabiliser by R_B. By the pointwise-block lemma in the six-vertex paper, R_B cannot contain A6 (which acts doubly transitively on the other six blocks). Since R_B is normal in S6 it is trivial. Consequently the quotient map Gamma_B -> S6 descends to L_B, with kernel K_B. The local kernel is transitive. Section 2 applies, giving m=16, L_B=2^4:S6, and K_B=2^4 acting regularly.

Let N_C be the kernel of the restriction of K to another block C. Its image U in K_B is invariant under the pair-block stabiliser, whose action by conjugation on the translations K_B includes a faithful A5 (from the natural S5 in S6 fixing C).

This A5 action is irreducible on F2^4: any nonzero proper invariant subspace gives induced representations on the subspace and quotient of dimensions at most three. Simplicity and the orders of GL(i,2), i<=3, force both to be trivial. The remaining image is a 2-group of unipotent block matrices, contradicting faithfulness. Hence U=0 or U=K_B.

If U=K_B, the kernel N_C fixes C pointwise and acts transitively on B. Together with transitivity of K on C this makes K transitive on B x C. As P is doubly transitive on blocks, all cross-block pairs would then form a single orbital, contrary to the selected edges and nonedges lying in distinct orbitals.

Thus U=0 for every distinct pair of blocks. Every element of K fixing one block pointwise fixes all blocks pointwise, hence is the identity. In particular K itself is elementary abelian of order 16. Since K is abelian, conjugation induces a homomorphism P=S7 -> GL(4,2). Its restriction to P_B=S6 is faithful (it is the local linear action). Normality of the kernel and the normal subgroup structure of S7 force the entire homomorphism to be faithful. But GL(4,2) has order 20160 and is simple (isomorphic to A8). A subgroup S7 would have index four; its coset action would give a nontrivial homomorphism from this simple group into S4, impossible.

This proves the theorem.

## 4. More natural quotients with a transitive block kernel

The same descent lemma applies to natural alternating and symmetric actions on b>=8 blocks. Assume the global block kernel is transitive on each block. By transversality the seven selected points are in distinct blocks. When b>=16 and bm<224, we have b>=m+2, and the earlier pointwise-block lemma excludes these actions by the order of A_(b-1).

For 8<=b<=15 we apply the descent lemma to Q=A_(b-1) or S_(b-1), if the pointwise-block lemma has not already applied. Any nontrivial local kernel must be transitive; all local degrees are <=27. The exact catalogue test of divisibility by m|Q|, together with the same almost-simple and symbolic-family arguments, leaves just two possible primitive local actions:

* b=8, P=A8, local group 2^4:A7, m=16;
* b=9, P=A9, local group 2^4:A8, m=16.

All other candidate explicit groups are the almost simple Mathieu groups already excluded, or 2^4:A8 with a proposed incompatible quotient. Since every possible primitive local degree here is 16, the descent lemma excludes imprimitive local actions (a proper block size or block count is at most 13).

The A8 block action cannot realise a transposition of two selected twins fixing the other five selected blocks: it fixes the sole unselected block too, making the permutation odd.

For A9 repeat the argument of Section 3, with A7 acting faithfully on K_B=F2^4 via the pair-block stabiliser. This representation is irreducible for the same reason as the A5 argument (GL(i,2), i<=3, cannot contain A7). Thus the block kernel would again be F2^4 and the conjugation map A9 -> GL(4,2) would be injective, now impossible even by order.

This excludes all natural A_b and S_b quotients under the additional hypothesis of a transitive fibre kernel. For b>=8, the possibility of a nontransitive block kernel still needs separate treatment. The forced-six-map argument for b=7 does not transfer directly because a partial map need no longer determine a unique permutation of the unselected blocks.

## 5. Reproduction and status

The checker

    python scripts/seven-transitive-fibre.py /path/to/gps1.g

pins the input SHA-256, verifies every symbolic entry in the local degree range and all the explicit-order candidate lists. The candidate lists were computed directly from the pinned input. The mathematical exclusions use the usual finite group identifications and the earlier pointwise-block lemma. The earlier faithful coset computations were also rerun locally. The consolidated catalogue checker has not yet been executed as one independent command against a local copy of the input.

These are structural exclusions, not a new numerical lower bound for eppa(7). The known upper bounds and the exact 119-point example are unchanged. No census, data branch, or publication was modified.

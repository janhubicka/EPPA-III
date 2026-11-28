import EPPAIII.Primitive.SmallWitnessNamedClassification
import EPPAIII.TwoGraphs.TaylorObstacleFull
import EPPAIII.TwoGraphs.TaylorIntrinsicFibreAction
import EPPAIII.TwoGraphs.TrivialTwoGraphBoth
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

/-!
# Named homogeneous two-graphs: small one-point certificates

For fixed distinct a,b, the vertices other than a,b split into two
classes according to the discrepancy of adjacency to a and b.
A compatible fixed set must lie wholly in one class. It is enough
to exhibit a two-graph automorphism sending a to b and fixing that
class pointwise.

The concrete tables have 15 involutions on the six-point model
and 30 involutions on the ten-point model. Lean checks the explicit
tables, not an enumeration of partial maps or of whole automorphism
groups. The existing structural induction supplies homogeneity.
-/

namespace EPPAIII.TwoGraphs

def pairAdjDiscrepancy {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b r : V) : Bool :=
  Bool.xor (decide (G.Adj a r)) (decide (G.Adj b r))

theorem parity_agreement_iff_discrepancy {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b r s : V) :
    (OddBaseTriple G a r s ↔ OddBaseTriple G b r s) ↔
      pairAdjDiscrepancy G a b r = pairAdjDiscrepancy G a b s := by
  have hsa : G.Adj s a ↔ G.Adj a s := G.adj_comm s a
  have hsb : G.Adj s b ↔ G.Adj b s := G.adj_comm s b
  simp only [OddBaseTriple,pairAdjDiscrepancy,hsa,hsb]
  by_cases har : G.Adj a r <;> by_cases hbr : G.Adj b r <;>
    by_cases has : G.Adj a s <;> by_cases hbs : G.Adj b s <;>
    by_cases hrs : G.Adj r s <;> simp_all [Bool.xor]

/-- Two class movers for each pair suffice for all finite partial
two-graph automorphisms. -/
theorem two_graph_homogeneous_of_discrepancy_movers {V : Type*}
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hMove : ∀ (a b : V) (k : Bool), a ≠ b →
      ∃ q : Equiv.Perm V, IsTwoGraphAutomorphism G q ∧ q a = b ∧
        ∀ r : V, r ≠ a → r ≠ b → pairAdjDiscrepancy G a b r = k → q r = r) :
    IsHomogeneousTwoGraph G := by
  classical
  apply two_graph_homogeneous_of_one_point_extensions G
  intro R a b hab ha hb hParity
  by_cases hR : R.Nonempty
  · obtain ⟨s,hs⟩ := hR
    obtain ⟨q,hq,hqa,hFix⟩ := hMove a b (pairAdjDiscrepancy G a b s) hab
    exact ⟨q,hq,hqa,fun r hr => hFix r
      (fun he => ha (he ▸ hr)) (fun he => hb (he ▸ hr))
      ((parity_agreement_iff_discrepancy G a b r s).mp (hParity r hr s hs))⟩
  · obtain ⟨q,hq,hqa,_⟩ := hMove a b false hab
    exact ⟨q,hq,hqa,fun r hr => (hR ⟨r,hr⟩).elim⟩

/-- Turn finite indexed tables of involutions into a homogeneous
two-graph on its original vertex type. No completeness assertion
about the ambient automorphism group is needed. -/
theorem two_graph_homogeneous_of_involution_table {V : Type*}
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n m : ℕ} (label : Fin n → V)
    (hInj : Function.Injective label) (hSurj : Function.Surjective label)
    (moves : Fin m → Fin n → Fin n)
    (hInv : ∀ k x, moves k (moves k x) = x)
    (hPres : ∀ k x y z,
      OddBaseTriple G (label x) (label y) (label z) ↔
      OddBaseTriple G (label (moves k x)) (label (moves k y)) (label (moves k z)))
    (hMove : ∀ (a b : Fin n) (k : Bool), a ≠ b →
      ∃ i : Fin m, moves i a = b ∧
        ∀ r : Fin n, r ≠ a → r ≠ b →
          pairAdjDiscrepancy G (label a) (label b) (label r) = k → moves i r = r) :
    IsHomogeneousTwoGraph G := by
  classical
  let E : Fin n ≃ V := Equiv.ofBijective label ⟨hInj,hSurj⟩
  apply two_graph_homogeneous_of_discrepancy_movers G
  intro a b k hab
  obtain ⟨i,rfl⟩ := hSurj a
  obtain ⟨j,rfl⟩ := hSurj b
  obtain ⟨l,hl,hFix⟩ := hMove i j k (fun h => hab (congrArg label h))
  let p : Equiv.Perm (Fin n) :=
    { toFun := moves l
      invFun := moves l
      left_inv := hInv l
      right_inv := hInv l }
  let q : Equiv.Perm V := (E.symm.trans p).trans E
  have hOn (x : Fin n) : q (label x) = label (moves l x) := by
    change E (p (E.symm (E x))) = E (moves l x)
    exact congrArg (fun i => E (p i)) (E.symm_apply_apply x)
  refine ⟨q,?_,?_,?_⟩
  · intro x y z
    obtain ⟨x',rfl⟩ := hSurj x
    obtain ⟨y',rfl⟩ := hSurj y
    obtain ⟨z',rfl⟩ := hSurj z
    rw [hOn,hOn,hOn]
    exact hPres l x' y' z'
  · rw [hOn,hl]
  · intro r hra hrb hbit
    obtain ⟨x,rfl⟩ := hSurj r
    rw [hOn,hFix x (fun h => hra (congrArg label h))
      (fun h => hrb (congrArg label h)) hbit]

/-- The parity predicates are independent of which decidable adjacency
instance is used by an imported statement. -/
theorem two_graph_homogeneity_change_decider {V : Type*}
    (G : SimpleGraph V) (d e : DecidableRel G.Adj)
    (h : @IsHomogeneousTwoGraph V G d) : @IsHomogeneousTwoGraph V G e := by
  have he : d = e := Subsingleton.elim _ _
  exact he ▸ h

end EPPAIII.TwoGraphs

namespace EPPAIII.Primitive

open EPPAIII.TwoGraphs EPPAIII.DoubleCover EPPAIII.BlockSystems

private instance addIsolateAdjDec {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (addIsolate G).Adj
  | none, none => isFalse (fun h => h)
  | none, some _ => isFalse (fun h => h)
  | some _, none => isFalse (fun h => h)
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))

private def icosaLabel : Fin 6 → Option (Fin 5) :=
  ![none,some 0,some 1,some 2,some 3,some 4]

private def johnsonLabel : Fin 10 → Option (Fin 3 × Fin 3) :=
  ![none,some (0,0),some (0,1),some (0,2),
    some (1,0),some (1,1),some (1,2),
    some (2,0),some (2,1),some (2,2)]

private def icosaMoves : Fin 15 → Fin 6 → Fin 6 :=
  ![![1,0,5,3,4,2],
    ![1,0,2,4,3,5],
    ![2,3,0,1,4,5],
    ![2,1,0,3,5,4],
    ![3,1,4,0,2,5],
    ![3,5,2,0,4,1],
    ![4,1,2,5,0,3],
    ![4,2,1,3,0,5],
    ![5,4,2,3,1,0],
    ![5,1,3,2,4,0],
    ![0,2,1,5,4,3],
    ![0,3,2,1,5,4],
    ![0,4,3,2,1,5],
    ![0,5,4,3,2,1],
    ![0,1,5,4,3,2]]

private def johnsonMoves : Fin 30 → Fin 10 → Fin 10 :=
  ![![1,0,3,2,7,5,6,4,8,9],
    ![1,0,2,3,4,9,8,7,6,5],
    ![2,3,0,1,4,8,6,7,5,9],
    ![2,1,0,3,9,5,7,6,8,4],
    ![3,2,1,0,4,5,9,7,8,6],
    ![3,1,2,0,8,7,6,5,4,9],
    ![4,7,2,3,0,6,5,1,8,9],
    ![4,1,9,8,0,5,6,7,3,2],
    ![5,1,8,3,6,0,4,7,2,9],
    ![5,9,2,7,4,0,6,3,8,1],
    ![6,1,2,9,5,4,0,7,8,3],
    ![6,8,7,3,4,5,0,2,1,9],
    ![7,4,2,3,1,5,6,0,9,8],
    ![7,1,6,5,4,3,2,0,8,9],
    ![8,1,5,3,4,2,6,9,0,7],
    ![8,6,2,4,3,5,1,7,0,9],
    ![9,1,2,6,4,5,3,8,7,0],
    ![9,5,4,3,2,1,6,7,8,0],
    ![0,2,1,3,5,4,6,8,7,9],
    ![0,3,2,1,6,5,4,9,8,7],
    ![0,4,5,6,1,2,3,7,8,9],
    ![0,5,2,8,4,1,7,6,3,9],
    ![0,6,9,3,4,7,1,5,8,2],
    ![0,7,8,9,4,5,6,1,2,3],
    ![0,8,2,5,9,3,6,7,1,4],
    ![0,9,6,3,8,5,2,7,4,1],
    ![0,1,3,2,4,6,5,7,9,8],
    ![0,1,4,7,2,5,8,3,6,9],
    ![0,1,7,4,3,9,6,2,8,5],
    ![0,1,2,3,7,8,9,4,5,6]]

private theorem icosaLabel_inj : ∀ a b : Fin 6,
    icosaLabel a = icosaLabel b → a = b := by decide
private theorem icosaLabel_surj : ∀ a : Option (Fin 5),
    ∃ i : Fin 6, icosaLabel i = a := by decide

private theorem johnsonLabel_inj : ∀ a b : Fin 10,
    johnsonLabel a = johnsonLabel b → a = b := by decide
private theorem johnsonLabel_surj : ∀ a : Option (Fin 3 × Fin 3),
    ∃ i : Fin 10, johnsonLabel i = a := by decide

private theorem icosaMoves_inv : ∀ k x, icosaMoves k (icosaMoves k x) = x := by decide
private theorem johnsonMoves_inv : ∀ k x, johnsonMoves k (johnsonMoves k x) = x := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem icosaMoves_pres : ∀ (k : Fin 15) (x y z : Fin 6),
    OddBaseTriple icosahedralTaylorBase (icosaLabel x) (icosaLabel y) (icosaLabel z) ↔
    OddBaseTriple icosahedralTaylorBase (icosaLabel (icosaMoves k x))
      (icosaLabel (icosaMoves k y)) (icosaLabel (icosaMoves k z)) := by
  unfold OddBaseTriple
  intro k
  fin_cases k <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
private theorem johnsonMoves_pres : ∀ (k : Fin 30) (x y z : Fin 10),
    OddBaseTriple johnsonTaylorBase (johnsonLabel x) (johnsonLabel y) (johnsonLabel z) ↔
    OddBaseTriple johnsonTaylorBase (johnsonLabel (johnsonMoves k x))
      (johnsonLabel (johnsonMoves k y)) (johnsonLabel (johnsonMoves k z)) := by
  unfold OddBaseTriple
  intro k
  fin_cases k <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem icosaMoves_cover : ∀ (a b : Fin 6) (k : Bool), a ≠ b →
    ∃ i : Fin 15, icosaMoves i a = b ∧
      ∀ r : Fin 6, r ≠ a → r ≠ b →
        pairAdjDiscrepancy icosahedralTaylorBase (icosaLabel a) (icosaLabel b)
          (icosaLabel r) = k → icosaMoves i r = r := by
  intro a
  fin_cases a <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem johnsonMoves_cover : ∀ (a b : Fin 10) (k : Bool), a ≠ b →
    ∃ i : Fin 30, johnsonMoves i a = b ∧
      ∀ r : Fin 10, r ≠ a → r ≠ b →
        pairAdjDiscrepancy johnsonTaylorBase (johnsonLabel a) (johnsonLabel b)
          (johnsonLabel r) = k → johnsonMoves i r = r := by
  intro a
  fin_cases a <;> decide

/-- The two explicit finite bases are homogeneous as two-graphs. -/
theorem icosahedralTaylorBase_homogeneous : IsHomogeneousTwoGraph icosahedralTaylorBase :=
  two_graph_homogeneous_of_involution_table icosahedralTaylorBase icosaLabel
    icosaLabel_inj icosaLabel_surj icosaMoves icosaMoves_inv icosaMoves_pres icosaMoves_cover

theorem johnsonTaylorBase_homogeneous : IsHomogeneousTwoGraph johnsonTaylorBase :=
  two_graph_homogeneous_of_involution_table johnsonTaylorBase johnsonLabel
    johnsonLabel_inj johnsonLabel_surj johnsonMoves johnsonMoves_inv johnsonMoves_pres johnsonMoves_cover

/-- Discharge the finite homogeneity input already present in the
main named-witness classification. -/
theorem namedTaylorFiniteChecks_proved : NamedTaylorFiniteChecks := by
  constructor
  · exact two_graph_homogeneity_change_decider _ _ _ icosahedralTaylorBase_homogeneous
  · exact two_graph_homogeneity_change_decider _ _ _ johnsonTaylorBase_homogeneous

set_option maxRecDepth 20000 in
private theorem icosa_even_coverage :
    ∀ x y : Option (Fin 5), x ≠ y →
      ∃ z, x ≠ z ∧ y ≠ z ∧ EvenTriple icosahedralTaylorBase x y z := by
  unfold EvenTriple
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem johnson_even_coverage :
    ∀ x y : Option (Fin 3 × Fin 3), x ≠ y →
      ∃ z, x ≠ z ∧ y ≠ z ∧ EvenTriple johnsonTaylorBase x y z := by
  unfold EvenTriple
  decide

theorem icosahedralTaylorBase_invariant_pairs :
    HasInvariantPairs (taylorPairGraph icosahedralTaylorBase) :=
  taylor_invariant_pairs_of_even_coverage icosahedralTaylorBase icosa_even_coverage

theorem johnsonTaylorBase_invariant_pairs :
    HasInvariantPairs (taylorPairGraph johnsonTaylorBase) :=
  taylor_invariant_pairs_of_even_coverage johnsonTaylorBase johnson_even_coverage

/-- The complete arbitrary-selection criteria for the two concrete
Taylor bases. Named host-model isomorphisms are a separate interface. -/
theorem icosahedralTaylor_eppa_iff (S : Finset (Bool × Option (Fin 5))) :
    IsEPPAOnSubset (taylorPairGraph icosahedralTaylorBase) S ↔
      ¬ ∃ x y : Option (Fin 5), ∃ b : Bool,
        x ≠ y ∧ (false,x) ∈ S ∧ (true,x) ∈ S ∧ (b,y) ∈ S :=
  taylor_eppa_iff_no_full_fibre_and_third icosahedralTaylorBase
    icosahedralTaylorBase_invariant_pairs icosahedralTaylorBase_homogeneous S

theorem johnsonTaylor_eppa_iff (S : Finset (Bool × Option (Fin 3 × Fin 3))) :
    IsEPPAOnSubset (taylorPairGraph johnsonTaylorBase) S ↔
      ¬ ∃ x y : Option (Fin 3 × Fin 3), ∃ b : Bool,
        x ≠ y ∧ (false,x) ∈ S ∧ (true,x) ∈ S ∧ (b,y) ∈ S :=
  taylor_eppa_iff_no_full_fibre_and_third johnsonTaylorBase
    johnsonTaylorBase_invariant_pairs johnsonTaylorBase_homogeneous S

end EPPAIII.Primitive

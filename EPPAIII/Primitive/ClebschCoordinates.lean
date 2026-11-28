import EPPAIII.EPPA.Definitions
import EPPAIII.Primitive.ClebschSchlafliModels
import EPPAIII.Primitive.BoundedIntersectionProfiles
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image

/-!
# Coordinates for the structural Clebsch proof

In the binary Cayley model, vertices are uniquely represented by subsets
of at most two of the five connection vectors. All checks below concern
these local coordinate identities, not an enumeration of EPPA subsets.
Coordinate permutations and translations are constructed explicitly.
-/

namespace EPPAIII.Primitive

/-- Labels of the five connection vectors: the four unit bits and 1111. -/
def clebschLabel (v : Fin 16) : Finset (Fin 5) :=
  ![∅,{0},{1},{0,1},{2},{0,2},{1,2},{3,4},
    {3},{0,3},{1,3},{2,4},{2,3},{1,4},{0,4},{4}] v

theorem clebschLabel_card_le : ∀ v : Fin 16, (clebschLabel v).card ≤ 2 := by
  decide

theorem clebschLabel_injective : Function.Injective clebschLabel := by
  have h : ∀ a b : Fin 16, clebschLabel a = clebschLabel b → a = b := by
    decide
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem clebschLabel_surjective_bounded :
    ∀ A : Finset (Fin 5), A.card ≤ 2 → ∃ v : Fin 16, clebschLabel v = A := by
  decide

abbrev ClebschCoordinate := {A : Finset (Fin 5) // A.card ≤ 2}

noncomputable def clebschLabelEquiv : Fin 16 ≃ ClebschCoordinate :=
  Equiv.ofBijective (fun v => ⟨clebschLabel v,clebschLabel_card_le v⟩) (by
    constructor
    · intro a b h
      exact clebschLabel_injective (congrArg Subtype.val h)
    · intro A
      obtain ⟨v,hv⟩ := clebschLabel_surjective_bounded A.val A.property
      exact ⟨v,Subtype.ext hv⟩)

/-- Adjacency is determined by the cardinality of the symmetric difference:
one connection vector, or its four-element complement. -/
set_option maxHeartbeats 2000000 in
theorem clebschLabel_adj : ∀ a b : Fin 16,
    clebschGraph.Adj a b ↔
      (clebschLabel a).card + (clebschLabel b).card =
        2 * (clebschLabel a ∩ clebschLabel b).card + 1 ∨
      (clebschLabel a).card + (clebschLabel b).card =
        2 * (clebschLabel a ∩ clebschLabel b).card + 4 := by
  decide

def clebschCoordinatePerm (p : Equiv.Perm (Fin 5)) :
    Equiv.Perm ClebschCoordinate where
  toFun A := ⟨A.val.map p.toEmbedding,by simpa using A.property⟩
  invFun A := ⟨A.val.map p.symm.toEmbedding,by simpa using A.property⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    simp
  right_inv A := by
    apply Subtype.ext
    ext x
    simp

noncomputable def clebschLift (p : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 16) :=
  (clebschLabelEquiv.trans (clebschCoordinatePerm p)).trans clebschLabelEquiv.symm

theorem clebschLift_label (p : Equiv.Perm (Fin 5)) (v : Fin 16) :
    clebschLabel (clebschLift p v) = (clebschLabel v).map p.toEmbedding := by
  exact congrArg Subtype.val
    (clebschLabelEquiv.apply_symm_apply (clebschCoordinatePerm p (clebschLabelEquiv v)))

theorem clebschLift_auto (p : Equiv.Perm (Fin 5)) :
    IsGraphAutomorphism clebschGraph (clebschLift p) := by
  intro a b
  rw [clebschLabel_adj a b,clebschLabel_adj (clebschLift p a) (clebschLift p b)]
  simp only [clebschLift_label, ← Finset.map_inter, Finset.card_map]

/-- Translation in the given binary coordinate labelling. -/
def clebschXor (a b : Fin 16) : Fin 16 :=
  ⟨Nat.xor a.val b.val % 16, Nat.mod_lt _ (by decide)⟩

private theorem clebschXor_cancel :
    ∀ a b : Fin 16, clebschXor a (clebschXor a b) = b := by
  decide

def clebschTranslate (a : Fin 16) : Equiv.Perm (Fin 16) where
  toFun := clebschXor a
  invFun := clebschXor a
  left_inv := clebschXor_cancel a
  right_inv := clebschXor_cancel a

theorem clebschTranslate_self : ∀ a : Fin 16, clebschTranslate a a = 0 := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem clebschTranslate_auto (a : Fin 16) :
    IsGraphAutomorphism clebschGraph (clebschTranslate a) := by
  have h : ∀ a b c : Fin 16, clebschGraph.Adj b c ↔
      clebschGraph.Adj (clebschXor a b) (clebschXor a c) := by
    decide
  exact h a

/-- After anchoring at zero, the graph detects the size of every label. -/
theorem clebschLabel_card_formula : ∀ v : Fin 16, (clebschLabel v).card =
    if v = 0 then 0 else if clebschGraph.Adj 0 v then 1 else 2 := by
  decide

/-- Pairwise intersections are determined by equality, label size, and
adjacency. This is the finite local formula used by the structural proof. -/
set_option maxHeartbeats 2000000 in
theorem clebschLabel_inter_card_formula : ∀ a b : Fin 16,
    (clebschLabel a ∩ clebschLabel b).card =
      if a = b then (clebschLabel a).card
      else if (clebschLabel a).card = 0 ∨ (clebschLabel b).card = 0 then 0
      else if (clebschLabel a).card = 1 ∧ (clebschLabel b).card = 1 then 0
      else if (clebschLabel a).card = 2 ∧ (clebschLabel b).card = 2 then
        if clebschGraph.Adj a b then 0 else 1
      else if clebschGraph.Adj a b then 1 else 0 := by
  decide

end EPPAIII.Primitive

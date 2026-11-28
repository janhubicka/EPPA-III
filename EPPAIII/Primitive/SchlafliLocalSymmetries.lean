import EPPAIII.Primitive.SchlafliLocalCoordinates
import EPPAIII.EPPA.Definitions
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
# Local symmetries of the Schläfli coordinate model

Coordinate permutations and even symmetric-difference translations
preserve the three local adjacency rules. The proofs act on the
explicit coordinates, without enumerating the ambient group.
-/

namespace EPPAIII.Primitive

open scoped symmDiff

def schlafliPermLabel (p : Equiv.Perm (Fin 5)) : SchlafliLocalLabel → SchlafliLocalLabel
  | none => none
  | some (Sum.inl A) => schlafliEvenLabel (A.map p.toEmbedding)
  | some (Sum.inr (i,b)) => schlafliSignedLabel (p i) b

theorem schlafliPermLabel_valid (p : Equiv.Perm (Fin 5)) (A : SchlafliLocalLabel) :
    SchlafliValidLabel A ↔ SchlafliValidLabel (schlafliPermLabel p A) := by
  rcases A with _ | (A | ⟨i,b⟩)
  all_goals simp [SchlafliValidLabel,schlafliPermLabel,schlafliEvenLabel,schlafliSignedLabel]

private theorem schlafliPermLabel_cancel (p : Equiv.Perm (Fin 5)) (A : SchlafliLocalLabel) :
    schlafliPermLabel p.symm (schlafliPermLabel p A) = A := by
  rcases A with _ | (A | ⟨i,b⟩)
  · rfl
  · change some (Sum.inl ((A.map p.toEmbedding).map p.symm.toEmbedding)) =
      some (Sum.inl A)
    congr 2
    ext x
    simp
  · simp [schlafliPermLabel,schlafliSignedLabel]

def schlafliLabelPerm (p : Equiv.Perm (Fin 5)) : Equiv.Perm SchlafliLocalLabel where
  toFun := schlafliPermLabel p
  invFun := schlafliPermLabel p.symm
  left_inv := schlafliPermLabel_cancel p
  right_inv := fun A => by simpa only [Equiv.symm_symm] using schlafliPermLabel_cancel p.symm A

theorem schlafliPermLabel_adj (p : Equiv.Perm (Fin 5)) (A B : SchlafliLocalLabel) :
    schlafliLocalAdj A B ↔
      schlafliLocalAdj (schlafliPermLabel p A) (schlafliPermLabel p B) := by
  rcases A with _ | (A | ⟨i,b⟩) <;> rcases B with _ | (B | ⟨j,c⟩)
  all_goals simp [schlafliPermLabel,schlafliEvenLabel,schlafliSignedLabel,
    schlafliLocalAdj,← Finset.map_sdiff]

/-- Lift an arbitrary permutation of the coordinate labels preserving the
valid-label condition to a permutation of the original 27 vertices. -/
noncomputable def schlafliCoordinatePerm (p : Equiv.Perm SchlafliLocalLabel)
    (hp : ∀ A, SchlafliValidLabel A ↔ SchlafliValidLabel (p A)) :
    Equiv.Perm SchlafliLocalCoordinate where
  toFun A := ⟨p A.val,(hp A.val).mp A.property⟩
  invFun A := ⟨p.symm A.val,(hp (p.symm A.val)).mpr (by simpa using A.property)⟩
  left_inv A := Subtype.ext (p.symm_apply_apply A.val)
  right_inv A := Subtype.ext (p.apply_symm_apply A.val)

noncomputable def schlafliLiftLocal (p : Equiv.Perm SchlafliLocalLabel)
    (hp : ∀ A, SchlafliValidLabel A ↔ SchlafliValidLabel (p A)) :
    Equiv.Perm (Fin 27) :=
  (schlafliLocalEquiv.trans (schlafliCoordinatePerm p hp)).trans schlafliLocalEquiv.symm

theorem schlafliLiftLocal_label (p : Equiv.Perm SchlafliLocalLabel)
    (hp : ∀ A, SchlafliValidLabel A ↔ SchlafliValidLabel (p A))
    (v : Fin 27) :
    schlafliLocalLabel (schlafliLiftLocal p hp v) = p (schlafliLocalLabel v) := by
  exact congrArg Subtype.val
    (schlafliLocalEquiv.apply_symm_apply (schlafliCoordinatePerm p hp (schlafliLocalEquiv v)))

theorem schlafliLiftLocal_auto (p : Equiv.Perm SchlafliLocalLabel)
    (hp : ∀ A, SchlafliValidLabel A ↔ SchlafliValidLabel (p A))
    (hAdj : ∀ A B, schlafliLocalAdj A B ↔ schlafliLocalAdj (p A) (p B)) :
    IsGraphAutomorphism schlafliGraph (schlafliLiftLocal p hp) := by
  intro a b
  rw [schlafliLocalLabel_adj a b,
    schlafliLocalLabel_adj (schlafliLiftLocal p hp a) (schlafliLiftLocal p hp b),
    schlafliLiftLocal_label,schlafliLiftLocal_label]
  exact hAdj _ _

noncomputable def schlafliLiftPerm (p : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 27) :=
  schlafliLiftLocal (schlafliLabelPerm p) (schlafliPermLabel_valid p)

theorem schlafliLiftPerm_auto (p : Equiv.Perm (Fin 5)) :
    IsGraphAutomorphism schlafliGraph (schlafliLiftPerm p) :=
  schlafliLiftLocal_auto (schlafliLabelPerm p) (schlafliPermLabel_valid p)
    (schlafliPermLabel_adj p)

theorem schlafliLiftPerm_label (p : Equiv.Perm (Fin 5)) (v : Fin 27) :
    schlafliLocalLabel (schlafliLiftPerm p v) =
      schlafliPermLabel p (schlafliLocalLabel v) :=
  schlafliLiftLocal_label (schlafliLabelPerm p) (schlafliPermLabel_valid p) v

/-- Add an even subset in the even-subset part of the label space,
and flip exactly the signs indexed by its members. -/
def schlafliShiftLabel (F : Finset (Fin 5)) : SchlafliLocalLabel → SchlafliLocalLabel
  | none => none
  | some (Sum.inl A) => schlafliEvenLabel (A ∆ F)
  | some (Sum.inr (i,b)) => schlafliSignedLabel i (Bool.xor b (decide (i ∈ F)))

private theorem shift_cancel_set (A F : Finset (Fin 5)) :
    (A ∆ F) ∆ F = A := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

private theorem schlafliShiftLabel_cancel (F : Finset (Fin 5)) (A : SchlafliLocalLabel) :
    schlafliShiftLabel F (schlafliShiftLabel F A) = A := by
  rcases A with _ | (A | ⟨i,b⟩)
  · rfl
  · simp [schlafliShiftLabel,schlafliEvenLabel,shift_cancel_set]
  · by_cases hi : i ∈ F <;> cases b <;>
      simp [schlafliShiftLabel,schlafliSignedLabel,hi,Bool.xor]

def schlafliLabelShift (F : Finset (Fin 5)) : Equiv.Perm SchlafliLocalLabel where
  toFun := schlafliShiftLabel F
  invFun := schlafliShiftLabel F
  left_inv := schlafliShiftLabel_cancel F
  right_inv := schlafliShiftLabel_cancel F

set_option maxHeartbeats 4000000 in
private theorem even_shift_parity :
    ∀ A F : Finset (Fin 5), F.card % 2 = 0 →
      (A.card % 2 = 0 ↔ (A ∆ F).card % 2 = 0) := by decide

theorem schlafliShiftLabel_valid (F : Finset (Fin 5)) (hF : F.card % 2 = 0)
    (A : SchlafliLocalLabel) :
    SchlafliValidLabel A ↔ SchlafliValidLabel (schlafliShiftLabel F A) := by
  rcases A with _ | (A | ⟨i,b⟩)
  · rfl
  · exact even_shift_parity A F hF
  · rfl

private theorem symmDiff_card_sum (A B : Finset (Fin 5)) :
    (A ∆ B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def,Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

private theorem shift_symmDiff (A B F : Finset (Fin 5)) :
    (A ∆ F) ∆ (B ∆ F) = A ∆ B := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

private theorem shift_sign_membership (A F : Finset (Fin 5)) (i : Fin 5) (b : Bool) :
    (i ∈ A ↔ b = true) ↔ (i ∈ A ∆ F ↔ Bool.xor b (decide (i ∈ F)) = true) := by
  by_cases hi : i ∈ F <;> cases b <;> simp [Finset.mem_symmDiff,hi,Bool.xor]

theorem schlafliShiftLabel_adj (F : Finset (Fin 5)) (A B : SchlafliLocalLabel) :
    schlafliLocalAdj A B ↔
      schlafliLocalAdj (schlafliShiftLabel F A) (schlafliShiftLabel F B) := by
  rcases A with _ | (A | ⟨i,b⟩) <;> rcases B with _ | (B | ⟨j,c⟩)
  all_goals try rfl
  · change (A \ B).card + (B \ A).card = 2 ↔
      ((A ∆ F) \ (B ∆ F)).card + ((B ∆ F) \ (A ∆ F)).card = 2
    rw [← symmDiff_card_sum,← symmDiff_card_sum,shift_symmDiff]
  · exact shift_sign_membership A F j c
  · exact shift_sign_membership B F i b

noncomputable def schlafliLiftShift (F : Finset (Fin 5)) (hF : F.card % 2 = 0) :
    Equiv.Perm (Fin 27) :=
  schlafliLiftLocal (schlafliLabelShift F) (schlafliShiftLabel_valid F hF)

theorem schlafliLiftShift_auto (F : Finset (Fin 5)) (hF : F.card % 2 = 0) :
    IsGraphAutomorphism schlafliGraph (schlafliLiftShift F hF) :=
  schlafliLiftLocal_auto (schlafliLabelShift F) (schlafliShiftLabel_valid F hF)
    (schlafliShiftLabel_adj F)

theorem schlafliLiftShift_label (F : Finset (Fin 5)) (hF : F.card % 2 = 0)
    (v : Fin 27) :
    schlafliLocalLabel (schlafliLiftShift F hF v) =
      schlafliShiftLabel F (schlafliLocalLabel v) :=
  schlafliLiftLocal_label (schlafliLabelShift F) (schlafliShiftLabel_valid F hF) v

end EPPAIII.Primitive

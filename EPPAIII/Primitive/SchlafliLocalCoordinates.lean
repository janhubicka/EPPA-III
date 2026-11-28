import EPPAIII.Primitive.ClebschSchlafliModels
import EPPAIII.Primitive.BoundedIntersectionProfiles
import Mathlib.Data.Fin.VecNotation

/-!
# Local coordinates for the structural Schläfli proof

The distinguished vertex is a_6 (index 5). Its sixteen neighbours are
the even subsets of five coordinates; its ten nonneighbours are signed
coordinates. The following local adjacency table is the input for the
structural extension argument in the standalone note.
-/

namespace EPPAIII.Primitive

abbrev SchlafliLocalLabel := Option (Finset (Fin 5) ⊕ (Fin 5 × Bool))

def schlafliEvenLabel (A : Finset (Fin 5)) : SchlafliLocalLabel :=
  some (Sum.inl A)

def schlafliSignedLabel (i : Fin 5) (b : Bool) : SchlafliLocalLabel :=
  some (Sum.inr (i,b))

def schlafliLocalLabel (v : Fin 27) : SchlafliLocalLabel :=
  ![schlafliEvenLabel {1,2,3,4},schlafliEvenLabel {0,2,3,4},
    schlafliEvenLabel {0,1,3,4},schlafliEvenLabel {0,1,2,4},
    schlafliEvenLabel {0,1,2,3},none,
    schlafliSignedLabel 0 false,schlafliSignedLabel 1 false,
    schlafliSignedLabel 2 false,schlafliSignedLabel 3 false,
    schlafliSignedLabel 4 false,schlafliEvenLabel ∅,
    schlafliEvenLabel {0,1},schlafliEvenLabel {0,2},
    schlafliEvenLabel {0,3},schlafliEvenLabel {0,4},schlafliSignedLabel 0 true,
    schlafliEvenLabel {1,2},schlafliEvenLabel {1,3},schlafliEvenLabel {1,4},
    schlafliSignedLabel 1 true,schlafliEvenLabel {2,3},
    schlafliEvenLabel {2,4},schlafliSignedLabel 2 true,
    schlafliEvenLabel {3,4},schlafliSignedLabel 3 true,
    schlafliSignedLabel 4 true] v

def SchlafliValidLabel : SchlafliLocalLabel → Prop
  | some (Sum.inl A) => A.card % 2 = 0
  | _ => True

instance : DecidablePred SchlafliValidLabel := by
  intro v
  cases v with
  | none => exact isTrue trivial
  | some v => cases v <;> unfold SchlafliValidLabel <;> infer_instance

theorem schlafliLocalLabel_valid :
    ∀ v : Fin 27, SchlafliValidLabel (schlafliLocalLabel v) := by
  decide

set_option maxHeartbeats 2000000 in
theorem schlafliLocalLabel_injective : Function.Injective schlafliLocalLabel := by
  have h : ∀ a b : Fin 27, schlafliLocalLabel a = schlafliLocalLabel b → a = b := by
    decide
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem schlafliLocalLabel_surjective_valid :
    ∀ A : SchlafliLocalLabel, SchlafliValidLabel A →
      ∃ v : Fin 27, schlafliLocalLabel v = A := by
  decide

abbrev SchlafliLocalCoordinate := {A : SchlafliLocalLabel // SchlafliValidLabel A}

noncomputable def schlafliLocalEquiv : Fin 27 ≃ SchlafliLocalCoordinate :=
  Equiv.ofBijective (fun v => ⟨schlafliLocalLabel v,schlafliLocalLabel_valid v⟩) (by
    constructor
    · intro a b h
      exact schlafliLocalLabel_injective (congrArg Subtype.val h)
    · intro A
      obtain ⟨v,hv⟩ := schlafliLocalLabel_surjective_valid A.val A.property
      exact ⟨v,Subtype.ext hv⟩)

/-- The three adjacency rules in the local-coordinate model. -/
def schlafliLocalAdj : SchlafliLocalLabel → SchlafliLocalLabel → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl _), none => True
  | some (Sum.inl A), some (Sum.inl B) => (A \ B).card + (B \ A).card = 2
  | some (Sum.inr (i,_)), some (Sum.inr (j,_)) => i ≠ j
  | some (Sum.inl A), some (Sum.inr (i,b)) => (i ∈ A ↔ b = true)
  | some (Sum.inr (i,b)), some (Sum.inl A) => (i ∈ A ↔ b = true)
  | _, _ => False

instance : DecidableRel schlafliLocalAdj
  | none, none => isFalse (fun h => h)
  | none, some (Sum.inl _) => isTrue trivial
  | none, some (Sum.inr _) => isFalse (fun h => h)
  | some (Sum.inl _), none => isTrue trivial
  | some (Sum.inr _), none => isFalse (fun h => h)
  | some (Sum.inl A), some (Sum.inl B) =>
      inferInstanceAs (Decidable ((A \ B).card + (B \ A).card = 2))
  | some (Sum.inr (i,_)), some (Sum.inr (j,_)) =>
      inferInstanceAs (Decidable (i ≠ j))
  | some (Sum.inl A), some (Sum.inr (i,b)) =>
      inferInstanceAs (Decidable (i ∈ A ↔ b = true))
  | some (Sum.inr (i,b)), some (Sum.inl A) =>
      inferInstanceAs (Decidable (i ∈ A ↔ b = true))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem schlafliLocalLabel_adj : ∀ a b : Fin 27, schlafliGraph.Adj a b ↔
    schlafliLocalAdj (schlafliLocalLabel a) (schlafliLocalLabel b) := by
  decide

end EPPAIII.Primitive

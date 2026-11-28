import EPPAIII.Primitive.SchlafliRootedExtension
import Mathlib.Data.Fin.VecNotation

/-!
# Vertex and ordered-edge normalization in the Schläfli graph

The local even-subset shifts and coordinate permutations are combined
with two explicit symmetries of the double-six model. These are only
the swap of the two sixes and the index transposition (0 5), not a
computed list of all ambient automorphisms.
-/

namespace EPPAIII.Primitive

open scoped symmDiff

private def schlafliSideSwapFn : Fin 27 → Fin 27 :=
  ![6,7,8,9,10,11,0,1,2,3,4,5,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]

private def schlafliIndexSwapFn : Fin 27 → Fin 27 :=
  ![5,1,2,3,4,0,11,7,8,9,10,6,20,23,25,26,16,17,18,19,12,21,22,13,24,14,15]

private theorem schlafliSideSwap_inv : ∀ a : Fin 27,
    schlafliSideSwapFn (schlafliSideSwapFn a) = a := by decide

private theorem schlafliIndexSwap_inv : ∀ a : Fin 27,
    schlafliIndexSwapFn (schlafliIndexSwapFn a) = a := by decide

def schlafliSideSwap : Equiv.Perm (Fin 27) where
  toFun := schlafliSideSwapFn
  invFun := schlafliSideSwapFn
  left_inv := schlafliSideSwap_inv
  right_inv := schlafliSideSwap_inv

def schlafliIndexSwap : Equiv.Perm (Fin 27) where
  toFun := schlafliIndexSwapFn
  invFun := schlafliIndexSwapFn
  left_inv := schlafliIndexSwap_inv
  right_inv := schlafliIndexSwap_inv

set_option maxHeartbeats 4000000 in
theorem schlafliSideSwap_auto : IsGraphAutomorphism schlafliGraph schlafliSideSwap := by
  have h : ∀ a b : Fin 27, schlafliGraph.Adj a b ↔
      schlafliGraph.Adj (schlafliSideSwapFn a) (schlafliSideSwapFn b) := by decide
  exact h

set_option maxHeartbeats 4000000 in
theorem schlafliIndexSwap_auto : IsGraphAutomorphism schlafliGraph schlafliIndexSwap := by
  have h : ∀ a b : Fin 27, schlafliGraph.Adj a b ↔
      schlafliGraph.Adj (schlafliIndexSwapFn a) (schlafliIndexSwapFn b) := by decide
  exact h

private theorem auto_trans (p q : Equiv.Perm (Fin 27))
    (hp : IsGraphAutomorphism schlafliGraph p)
    (hq : IsGraphAutomorphism schlafliGraph q) :
    IsGraphAutomorphism schlafliGraph (p.trans q) :=
  fun a b => (hp a b).trans (hq (p a) (p b))

theorem schlafliLiftShift_fixes_anchor (F : Finset (Fin 5)) (hF : F.card % 2 = 0) :
    schlafliLiftShift F hF 5 = 5 := by
  apply schlafliLocalLabel_injective
  rw [schlafliLiftShift_label]
  have h : schlafliLocalLabel (5 : Fin 27) = none := by decide
  rw [h]
  rfl

theorem schlafliLiftShift_even_to_empty (a : Fin 27) (F : Finset (Fin 5))
    (hF : F.card % 2 = 0) (ha : schlafliLocalLabel a = schlafliEvenLabel F) :
    schlafliLiftShift F hF a = 11 := by
  apply schlafliLocalLabel_injective
  rw [schlafliLiftShift_label,ha]
  have h : schlafliLocalLabel (11 : Fin 27) = schlafliEvenLabel ∅ := by decide
  rw [h]
  change schlafliEvenLabel (F ∆ F) = schlafliEvenLabel ∅
  congr 1
  ext x
  simp [Finset.mem_symmDiff]

private theorem schlafli_root_neighbour_even : ∀ a : Fin 27,
    schlafliGraph.Adj 5 a → ∃ A : Finset (Fin 5),
      A.card % 2 = 0 ∧ schlafliLocalLabel a = schlafliEvenLabel A := by decide

/-- Transitivity follows from the two double-six symmetries and the
already defined local coordinate automorphisms. -/
theorem schlafli_normalize_vertex (a : Fin 27) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧ q a = 5 := by
  classical
  have hRoot : schlafliLocalLabel (5 : Fin 27) = none := by decide
  have hSide11 : schlafliSideSwap 11 = 5 := by decide
  have hSide6 : schlafliSideSwap 6 = 0 := by decide
  have hIndex0 : schlafliIndexSwap 0 = 5 := by decide
  cases h : schlafliLocalLabel a with
  | none =>
    have ha : a = 5 := schlafliLocalLabel_injective (h.trans hRoot.symm)
    exact ⟨Equiv.refl _,fun _ _ => Iff.rfl,ha⟩
  | some s =>
    cases s with
    | inl F =>
      have hF := schlafliLocalLabel_valid a
      rw [h] at hF
      change F.card % 2 = 0 at hF
      have hMove := schlafliLiftShift_even_to_empty a F hF h
      refine ⟨(schlafliLiftShift F hF).trans schlafliSideSwap,
        auto_trans _ _ (schlafliLiftShift_auto F hF) schlafliSideSwap_auto,?_⟩
      change schlafliSideSwap (schlafliLiftShift F hF a) = 5
      rw [hMove,hSide11]
    | inr ib =>
      rcases ib with ⟨i,b⟩
      let p : Equiv.Perm (Fin 5) := Equiv.swap i 0
      have hp : p i = 0 := by simp [p]
      let F : Finset (Fin 5) := if b then {0,1} else ∅
      have hF : F.card % 2 = 0 := by
        cases b <;> simp [F]
      have hFlip : Bool.xor b (decide ((0 : Fin 5) ∈ F)) = false := by
        cases b <;> simp [F,Bool.xor]
      have hSix : schlafliLocalLabel (6 : Fin 27) = schlafliSignedLabel 0 false := by decide
      have hMove : schlafliLiftShift F hF (schlafliLiftPerm p a) = 6 := by
        apply schlafliLocalLabel_injective
        rw [schlafliLiftShift_label,schlafliLiftPerm_label,h]
        change schlafliShiftLabel F (schlafliSignedLabel (p i) b) = schlafliLocalLabel 6
        rw [hp,hSix]
        change schlafliSignedLabel 0 (Bool.xor b (decide ((0 : Fin 5) ∈ F))) =
          schlafliSignedLabel 0 false
        rw [hFlip]
      refine ⟨(((schlafliLiftPerm p).trans (schlafliLiftShift F hF)).trans
          schlafliSideSwap).trans schlafliIndexSwap,
        auto_trans _ _ (auto_trans _ _ (auto_trans _ _
          (schlafliLiftPerm_auto p) (schlafliLiftShift_auto F hF))
          schlafliSideSwap_auto) schlafliIndexSwap_auto,?_⟩
      change schlafliIndexSwap (schlafliSideSwap
        (schlafliLiftShift F hF (schlafliLiftPerm p a))) = 5
      rw [hMove,hSide6,hIndex0]

/-- Every ordered adjacent pair can be sent to the distinguished pair
(a_6,b_6), with no appeal to a previously computed automorphism group. -/
theorem schlafli_normalize_edge (a b : Fin 27) (hab : schlafliGraph.Adj a b) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      q a = 5 ∧ q b = 11 := by
  obtain ⟨p,hp,ha⟩ := schlafli_normalize_vertex a
  have h := (hp a b).mp hab
  rw [ha] at h
  obtain ⟨F,hF,hLabel⟩ := schlafli_root_neighbour_even (p b) h
  refine ⟨p.trans (schlafliLiftShift F hF),
    auto_trans _ _ hp (schlafliLiftShift_auto F hF),?_ ,?_⟩
  · change schlafliLiftShift F hF (p a) = 5
    rw [ha,schlafliLiftShift_fixes_anchor]
  · exact schlafliLiftShift_even_to_empty (p b) F hF hLabel

end EPPAIII.Primitive

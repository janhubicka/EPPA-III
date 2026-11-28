import EPPAIII.Primitive.IntersectionProfiles
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Bounded intersections suffice to recover the coordinate permutation

If every member of an indexed family has size at most r, then every
nonempty intersection has a subfamily of at most r+1 members with the
same intersection. Choose one member and one exclusion witness for each
of its points outside the full intersection. Applying this separately
to each of two families proves that agreement of small intersection
cardinalities implies agreement of every intersection cardinality.

The case r=2 is the common extension mechanism for the triangular,
Clebsch and Schläfli obstacle proofs.
-/

namespace EPPAIII.Primitive

open Finset

noncomputable def coordinateIntersection {I V : Type*} [Fintype V]
    (A : I → Finset V) (J : Finset I) : Finset V := by
  classical
  exact univ.filter fun x => ∀ i ∈ J, x ∈ A i

theorem mem_coordinateIntersection {I V : Type*} [Fintype V]
    (A : I → Finset V) (J : Finset I) (x : V) :
    x ∈ coordinateIntersection A J ↔ ∀ i ∈ J, x ∈ A i := by
  classical
  simp [coordinateIntersection]

theorem coordinateIntersection_mono {I V : Type*} [Fintype V]
    (A : I → Finset V) {K J : Finset I} (hK : K ⊆ J) :
    coordinateIntersection A J ⊆ coordinateIntersection A K := by
  intro x hx
  exact (mem_coordinateIntersection A K x).mpr
    (fun i hi => (mem_coordinateIntersection A J x).mp hx i (hK hi))

@[simp] theorem coordinateIntersection_empty {I V : Type*} [Fintype V]
    (A : I → Finset V) : coordinateIntersection A ∅ = univ := by
  classical
  ext x
  simp [mem_coordinateIntersection]

@[simp] theorem coordinateIntersection_singleton {I V : Type*} [Fintype V]
    (A : I → Finset V) (i : I) :
    coordinateIntersection A {i} = A i := by
  classical
  ext x
  simp [mem_coordinateIntersection]

theorem coordinateIntersection_pair {I V : Type*} [Fintype V]
    [DecidableEq I] [DecidableEq V] (A : I → Finset V) (i j : I) :
    coordinateIntersection A {i,j} = A i ∩ A j := by
  classical
  ext x
  simp only [mem_coordinateIntersection, mem_inter, mem_insert, mem_singleton]
  constructor
  · intro h
    exact ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩
  · intro h l hl
    rcases hl with rfl | rfl
    · exact h.1
    · exact h.2

theorem coordinateIntersection_triple {I V : Type*} [Fintype V]
    [DecidableEq I] [DecidableEq V] (A : I → Finset V) (i j k : I) :
    coordinateIntersection A {i,j,k} = A i ∩ A j ∩ A k := by
  classical
  ext x
  simp only [mem_coordinateIntersection, mem_inter, mem_insert, mem_singleton]
  constructor
  · intro h
    exact ⟨⟨h i (Or.inl rfl), h j (Or.inr (Or.inl rfl))⟩,
      h k (Or.inr (Or.inr rfl))⟩
  · intro h l hl
    rcases hl with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2

/-- The intersection of any subfamily is determined by at most r+1
of its members, if all members have cardinality at most r. -/
theorem coordinateIntersection_small_subfamily {I V : Type*} [Fintype V]
    (r : ℕ) (A : I → Finset V) (hA : ∀ i, (A i).card ≤ r)
    (J : Finset I) :
    ∃ K : Finset I, K ⊆ J ∧ K.card ≤ r + 1 ∧
      coordinateIntersection A K = coordinateIntersection A J := by
  classical
  by_cases hEmpty : J = ∅
  · subst J
    exact ⟨∅, fun _ h => h, by simp, rfl⟩
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let bad := A i \ coordinateIntersection A J
  have hBad (x : bad) : ∃ j ∈ J, x.val ∉ A j := by
    have hn : x.val ∉ coordinateIntersection A J :=
      (Finset.mem_sdiff.mp x.property).2
    by_contra hNo
    apply hn
    apply (mem_coordinateIntersection A J x.val).mpr
    intro j hj
    by_contra hnj
    exact hNo ⟨j,hj,hnj⟩
  let f (x : bad) : I := (hBad x).choose
  have hf (x : bad) : f x ∈ J ∧ x.val ∉ A (f x) :=
    (hBad x).choose_spec
  let K := insert i (bad.attach.image f)
  have hK : K ⊆ J := by
    intro j hj
    change j ∈ insert i (bad.attach.image f) at hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
      exact (hf x).1
  have hCard : K.card ≤ r + 1 := by
    have hInsert := Finset.card_insert_le i (bad.attach.image f)
    have hImage : (bad.attach.image f).card ≤ bad.card := by
      calc
        _ ≤ bad.attach.card := Finset.card_image_le
        _ = bad.card := by simp
    have hSub : bad ⊆ A i := Finset.sdiff_subset
    have hBadCard := (Finset.card_le_card hSub).trans (hA i)
    change (insert i (bad.attach.image f)).card ≤ r + 1
    omega
  refine ⟨K,hK,hCard,?_⟩
  apply Finset.Subset.antisymm ?_ (coordinateIntersection_mono A hK)
  intro x hx
  apply (mem_coordinateIntersection A J x).mpr
  intro j hj
  by_contra hnj
  have hMem := (mem_coordinateIntersection A K x).mp hx
  have hiK : i ∈ K := by simp [K]
  have hxBad : x ∈ bad := by
    refine Finset.mem_sdiff.mpr ⟨hMem i hiK, ?_⟩
    intro h
    exact hnj ((mem_coordinateIntersection A J x).mp h j hj)
  let z : bad := ⟨x,hxBad⟩
  have hzK : f z ∈ K := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨z,by simp,rfl⟩
  exact (hf z).2 (hMem (f z) hzK)

/-- Small intersection cardinalities determine all intersection cardinalities. -/
theorem coordinateIntersection_card_eq_of_bounded {I V : Type*} [Fintype V]
    (r : ℕ) (A B : I → Finset V)
    (hA : ∀ i, (A i).card ≤ r) (hB : ∀ i, (B i).card ≤ r)
    (h : ∀ J : Finset I, J.card ≤ r + 1 →
      (coordinateIntersection A J).card = (coordinateIntersection B J).card)
    (J : Finset I) :
    (coordinateIntersection A J).card = (coordinateIntersection B J).card := by
  obtain ⟨K,hK,hKs,hKB⟩ := coordinateIntersection_small_subfamily r B hB J
  obtain ⟨L,hL,hLs,hLA⟩ := coordinateIntersection_small_subfamily r A hA J
  apply le_antisymm
  · calc
      _ ≤ (coordinateIntersection A K).card :=
        Finset.card_le_card (coordinateIntersection_mono A hK)
      _ = (coordinateIntersection B K).card := h K hKs
      _ = _ := congrArg Finset.card hKB
  · calc
      _ ≤ (coordinateIntersection B L).card :=
        Finset.card_le_card (coordinateIntersection_mono B hL)
      _ = (coordinateIntersection A L).card := (h L hLs).symm
      _ = _ := congrArg Finset.card hLA

/-- A bounded family is reconstructed from small intersections by a
single coordinate permutation. The previous intersection-profile theorem
provides the final bijection between membership-profile classes. -/
theorem exists_perm_of_bounded_intersection_card_eq {I V : Type*}
    [Fintype I] [Fintype V] [DecidableEq V]
    (r : ℕ) (A B : I → Finset V)
    (hA : ∀ i, (A i).card ≤ r) (hB : ∀ i, (B i).card ≤ r)
    (h : ∀ J : Finset I, J.card ≤ r + 1 →
      (coordinateIntersection A J).card = (coordinateIntersection B J).card) :
    ∃ e : Equiv.Perm V, ∀ i, (A i).map e.toEmbedding = B i := by
  classical
  apply exists_perm_of_intersection_card_eq
  intro J
  calc
    _ = (coordinateIntersection A J).card := by
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_coordinateIntersection]
    _ = (coordinateIntersection B J).card :=
      coordinateIntersection_card_eq_of_bounded r A B hA hB h J
    _ = _ := by
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_coordinateIntersection]

end EPPAIII.Primitive

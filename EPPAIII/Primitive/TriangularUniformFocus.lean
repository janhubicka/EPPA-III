import EPPAIII.Primitive.TriangularObstruction
import EPPAIII.EPPA.IncidenceSignature

/-!
# Theorem 9.1: the triangular graph, without an order bound on the selection

The ambient obstruction to a root triangle coexisting with a star of
three edges is already proved in TriangularObstruction. For sufficiency,
use the intersection-profile permutation theorem. In the star-free case
all intersections of three or more distinct selected edges are empty.
The triangle-free case is the existing positive triangular theorem.
-/

namespace EPPAIII.Primitive

/-- Three distinct selected edges through a common underlying point. -/
def TriangularHasStar {V : Type*} (S : Set (TwoSet V)) : Prop :=
  ∃ (x : V) (a b c : S), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    x ∈ a.val.val ∧ x ∈ b.val.val ∧ x ∈ c.val.val

private theorem starFree_intersection_zero {I V : Type*} [Fintype V]
    [DecidableEq V] {S : Set (TwoSet V)} (hS : ¬ TriangularHasStar S)
    (A : I ↪ S) (J : Finset I) (hJ : 2 < J.card) :
    (Finset.univ.filter fun x => ∀ i ∈ J, x ∈ (A i).val.val).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  have hlt : ({i,j} : Finset I).card < J.card := by
    simpa [hij] using hJ
  obtain ⟨k,hk,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hki : k ≠ i := fun he => hn (by simp [he])
  have hkj : k ≠ j := fun he => hn (by simp [he])
  have hx' := (Finset.mem_filter.mp hx).2
  exact hS ⟨x,A i,A j,A k,A.injective.ne hij,A.injective.ne hki.symm,
    A.injective.ne hkj.symm,hx' i hi,hx' j hj,hx' k hk⟩

private theorem pair_intersection_one {V : Type*} [Fintype V] [DecidableEq V]
    (a b : TwoSet V) (hAdj : (triangularGraph V).Adj a b) :
    (Finset.univ.filter fun x => x ∈ a.val ∧ x ∈ b.val).card = 1 := by
  classical
  obtain ⟨hab,x,ha,hb⟩ := hAdj
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  have hEq : (Finset.univ.filter fun y => y ∈ a.val ∧ y ∈ b.val) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact EPPAIII.LineGraph.distinct_two_edges_unique_shared_point
        a.val b.val a.property b.property hne y x h.1 h.2 ha hb
    · rintro rfl
      exact ⟨ha,hb⟩
  simp [hEq]

private theorem pair_intersection_zero {V : Type*} [Fintype V] [DecidableEq V]
    (a b : TwoSet V) (hab : a ≠ b) (hAdj : ¬ (triangularGraph V).Adj a b) :
    (Finset.univ.filter fun x => x ∈ a.val ∧ x ∈ b.val).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hx).2
  exact hAdj ⟨hab,x,ha,hb⟩

/-- Star-free selections (including root triangles) also have EPPA,
independently of their occupancy and of the order of the host. -/
theorem triangularGraph_eppa_of_noStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set (TwoSet V)) [Fintype S] (hS : ¬ TriangularHasStar S) :
    TriangularSelectionEPPA S := by
  classical
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro D p hp
  let A : D ↪ S := ⟨Subtype.val, Subtype.val_injective⟩
  let B : D ↪ S := A.trans p.toEmbedding
  have hAdj (i j : D) :
      (triangularGraph V).Adj (A i).val (A j).val ↔
        (triangularGraph V).Adj (B i).val (B j).val :=
    hp i.val j.val i.property j.property
  obtain ⟨e,he⟩ := exists_perm_of_intersection_card_eq
    (fun i : D => (A i).val.val) (fun i : D => (B i).val.val) (by
      intro J
      by_cases hJ : 2 < J.card
      · rw [starFree_intersection_zero hS A J hJ, starFree_intersection_zero hS B J hJ]
      · by_cases hTwo : J.card = 2
        · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hTwo
          have hFilter (C : D ↪ S) :
              (Finset.univ.filter fun x => ∀ l ∈ ({i,j} : Finset D),
                x ∈ (C l).val.val) =
              (Finset.univ.filter fun x =>
                x ∈ (C i).val.val ∧ x ∈ (C j).val.val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h
              exact ⟨h i (by simp),h j (by simp)⟩
            · intro h l hl
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl
              · exact h.1
              · exact h.2
          change
            (Finset.univ.filter fun x => ∀ l ∈ ({i,j} : Finset D),
              x ∈ (A l).val.val).card =
            (Finset.univ.filter fun x => ∀ l ∈ ({i,j} : Finset D),
              x ∈ (B l).val.val).card
          rw [hFilter A, hFilter B]
          by_cases hA : (triangularGraph V).Adj (A i).val (A j).val
          · rw [pair_intersection_one _ _ hA,
              pair_intersection_one _ _ ((hAdj i j).mp hA)]
          · have hB := fun hb => hA ((hAdj i j).mpr hb)
            have hNA : (A i).val ≠ (A j).val :=
              fun h => hij (A.injective (Subtype.ext h))
            have hNB : (B i).val ≠ (B j).val :=
              fun h => hij (B.injective (Subtype.ext h))
            rw [pair_intersection_zero _ _ hNA hA,
              pair_intersection_zero _ _ hNB hB]
        · by_cases hZero : J.card = 0
          · simp [Finset.card_eq_zero.mp hZero]
          · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : J.card = 1)
            simp [(A i).val.property, (B i).val.property])
  exact ⟨twoSetPerm e,twoSetPerm_automorphism e,
    fun i hi => Subtype.ext (he ⟨i,hi⟩)⟩

/-- For at least five underlying points, all actual selections have
EPPA exactly when they do not contain both a root triangle and a
three-edge star. This is the uniform-focus formulation of item 2,
before translating the two forbidden configurations in the paper. -/
theorem triangularGraph_eppa_iff_uniform_focus {V : Type*}
    [Fintype V] [DecidableEq V] (S : Set (TwoSet V)) [Fintype S]
    (hV : 5 ≤ Fintype.card V) :
    TriangularSelectionEPPA S ↔
      TriangleFreeEdges S ∨ ¬ TriangularHasStar S := by
  classical
  constructor
  · intro hEppa
    by_cases hStar : TriangularHasStar S
    · left
      intro a b c hab hac hbc h₁ h₂ h₃
      obtain ⟨x,u,v,w,huv,huw,hvw,hxu,hxv,hxw⟩ := hStar
      exact triangularGraph_no_root_triangle_and_star hV hEppa
        hab hac hbc h₁ h₂ h₃ x u v w huv huw hvw hxu hxv hxw
    · exact Or.inr hStar
  · rintro (hFree | hNoStar)
    · exact triangularGraph_eppa_induce S hFree
    · exact triangularGraph_eppa_of_noStar S hNoStar

end EPPAIII.Primitive

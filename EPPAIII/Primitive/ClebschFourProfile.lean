import EPPAIII.Primitive.ClebschCoordinates
import EPPAIII.Primitive.FiniteObstacleNegative
import Mathlib.Tactic

/-!
# The local four-point invariant for Clebsch

The anchored coordinate proof uses intersections of at most three labels.
The only ambiguous triple of labels consists of three distinct intersecting
pairs; together with the anchor these give an independent four-set.
The triple intersection is then detected by a common neighbour in the host.
No selected-subgraph enumeration is used.
-/

namespace EPPAIII.Primitive

def ClebschIndependentFour (a b c d : Fin 16) : Prop :=
  b ≠ a ∧ c ≠ a ∧ d ≠ a ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ¬ clebschGraph.Adj a b ∧ ¬ clebschGraph.Adj a c ∧
  ¬ clebschGraph.Adj a d ∧ ¬ clebschGraph.Adj b c ∧
  ¬ clebschGraph.Adj b d ∧ ¬ clebschGraph.Adj c d

instance (a b c d : Fin 16) : Decidable (ClebschIndependentFour a b c d) := by
  unfold ClebschIndependentFour
  infer_instance

def ClebschCommonFour (a b c d : Fin 16) : Prop :=
  ∃ x : Fin 16, clebschGraph.Adj x a ∧ clebschGraph.Adj x b ∧
    clebschGraph.Adj x c ∧ clebschGraph.Adj x d

instance (a b c d : Fin 16) : Decidable (ClebschCommonFour a b c d) := by
  unfold ClebschCommonFour
  infer_instance

theorem clebschIndependentFour_auto (q : Equiv.Perm (Fin 16))
    (hq : IsGraphAutomorphism clebschGraph q) (a b c d : Fin 16) :
    ClebschIndependentFour a b c d ↔
      ClebschIndependentFour (q a) (q b) (q c) (q d) := by
  simp only [ClebschIndependentFour, q.injective.ne_iff,
    ← hq a b, ← hq a c, ← hq a d, ← hq b c, ← hq b d, ← hq c d]

theorem clebschCommonFour_auto (q : Equiv.Perm (Fin 16))
    (hq : IsGraphAutomorphism clebschGraph q) (a b c d : Fin 16) :
    ClebschCommonFour a b c d ↔ ClebschCommonFour (q a) (q b) (q c) (q d) := by
  constructor
  · rintro ⟨x,ha,hb,hc,hd⟩
    exact ⟨q x,(hq x a).mp ha,(hq x b).mp hb,(hq x c).mp hc,(hq x d).mp hd⟩
  · rintro ⟨x,ha,hb,hc,hd⟩
    obtain ⟨y,rfl⟩ := q.surjective x
    exact ⟨y,(hq y a).mpr ha,(hq y b).mpr hb,(hq y c).mpr hc,(hq y d).mpr hd⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The local triple-intersection formula. Outside independent four-sets
the intersection cardinality is the minimum of the pairwise cardinalities.
For an independent four-set, it is zero or one according to the
common-neighbour predicate. This checks only 16^3 local coordinate triples. -/
theorem clebschLabel_triple_card_formula : ∀ a b c : Fin 16,
    (clebschLabel a ∩ clebschLabel b ∩ clebschLabel c).card =
      if ClebschIndependentFour 0 a b c then
        if ClebschCommonFour 0 a b c then 1 else 0
      else min (clebschLabel a ∩ clebschLabel b).card
        (min (clebschLabel a ∩ clebschLabel c).card
          (clebschLabel b ∩ clebschLabel c).card) := by
  decide

/-- Extension of any two injective families in the anchored Clebsch model
from adjacency and the common-neighbour status of independent four-sets
containing zero. The anchor need not itself occur in the index type. -/
theorem clebsch_anchored_extension {I : Type*} [Fintype I]
    (u v : I → Fin 16) (hu : Function.Injective u) (hv : Function.Injective v)
    (hZero : ∀ i, u i = 0 ↔ v i = 0)
    (hAdj0 : ∀ i, clebschGraph.Adj 0 (u i) ↔ clebschGraph.Adj 0 (v i))
    (hAdj : ∀ i j, clebschGraph.Adj (u i) (u j) ↔ clebschGraph.Adj (v i) (v j))
    (hFour : ∀ i j k, ClebschIndependentFour 0 (u i) (u j) (u k) →
      (ClebschCommonFour 0 (u i) (u j) (u k) ↔
        ClebschCommonFour 0 (v i) (v j) (v k))) :
    ∃ q : Equiv.Perm (Fin 16), IsGraphAutomorphism clebschGraph q ∧
      ∀ i, q (u i) = v i := by
  classical
  have hEq (i j : I) : u i = u j ↔ v i = v j :=
    hu.eq_iff.trans hv.eq_iff.symm
  have hSize (i : I) : (clebschLabel (u i)).card = (clebschLabel (v i)).card := by
    rw [clebschLabel_card_formula (u i),clebschLabel_card_formula (v i)]
    simp only [hZero i,hAdj0 i]
  have hPair (i j : I) : (clebschLabel (u i) ∩ clebschLabel (u j)).card =
      (clebschLabel (v i) ∩ clebschLabel (v j)).card := by
    rw [clebschLabel_inter_card_formula (u i) (u j),
      clebschLabel_inter_card_formula (v i) (v j)]
    simp only [hEq i j,hSize i,hSize j,hAdj i j]
  have hInd (i j k : I) : ClebschIndependentFour 0 (u i) (u j) (u k) ↔
      ClebschIndependentFour 0 (v i) (v j) (v k) := by
    simp only [ClebschIndependentFour,ne_eq,hZero i,hZero j,hZero k,
      hEq i j,hEq i k,hEq j k,hAdj0 i,hAdj0 j,hAdj0 k,
      hAdj i j,hAdj i k,hAdj j k]
  have hTriple (i j k : I) :
      (clebschLabel (u i) ∩ clebschLabel (u j) ∩ clebschLabel (u k)).card =
        (clebschLabel (v i) ∩ clebschLabel (v j) ∩ clebschLabel (v k)).card := by
    rw [clebschLabel_triple_card_formula (u i) (u j) (u k),
      clebschLabel_triple_card_formula (v i) (v j) (v k)]
    by_cases h : ClebschIndependentFour 0 (u i) (u j) (u k)
    · rw [if_pos h,if_pos ((hInd i j k).mp h)]
      simp only [hFour i j k h]
    · rw [if_neg h,if_neg (fun hv' => h ((hInd i j k).mpr hv')),
        hPair i j,hPair i k,hPair j k]
  obtain ⟨p,hp⟩ := exists_perm_of_bounded_intersection_card_eq 2
    (fun i => clebschLabel (u i)) (fun i => clebschLabel (v i))
    (fun i => clebschLabel_card_le (u i)) (fun i => clebschLabel_card_le (v i)) (by
      intro J hJ
      by_cases h3 : J.card = 3
      · obtain ⟨i,j,k,_,_,_,rfl⟩ := Finset.card_eq_three.mp h3
        simpa only [coordinateIntersection_triple] using hTriple i j k
      · by_cases h2 : J.card = 2
        · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp h2
          simpa only [coordinateIntersection_pair] using hPair i j
        · by_cases h0 : J.card = 0
          · simp [Finset.card_eq_zero.mp h0]
          · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : J.card = 1)
            simpa only [coordinateIntersection_singleton] using hSize i)
  refine ⟨clebschLift p,clebschLift_auto p,fun i => ?_⟩
  exact clebschLabel_injective ((clebschLift_label p (u i)).trans (hp i))

/-- Uniformity concerns actual selected independent four-sets, not merely
one representative of each abstract induced graph. -/
def ClebschUniformFour (S : Set (Fin 16)) : Prop :=
  ∀ a b c d e f g h : S,
    ClebschIndependentFour a.val b.val c.val d.val →
    ClebschIndependentFour e.val f.val g.val h.val →
    (ClebschCommonFour a.val b.val c.val d.val ↔
      ClebschCommonFour e.val f.val g.val h.val)

/-- Sufficiency of the four-point invariant for arbitrary selected
subgraphs. Choose a domain anchor, translate the two families to zero,
apply the bounded-intersection extension, and undo the translations. -/
theorem clebsch_eppa_of_uniformFour (S : Set (Fin 16))
    (hUniform : ClebschUniformFour S) :
    IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S) := by
  classical
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  intro D p hp
  by_cases hEmpty : D = ∅
  · subst D
    exact ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun z hz => (Finset.notMem_empty z hz).elim⟩
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let t := clebschTranslate x.val
  let t' := clebschTranslate (p x).val
  have ht := clebschTranslate_auto x.val
  have ht' : IsGraphAutomorphism clebschGraph t' := clebschTranslate_auto (p x).val
  have ht0 : t x.val = 0 := clebschTranslate_self x.val
  have ht'0 : t' (p x).val = 0 := clebschTranslate_self (p x).val
  let u (i : D) : Fin 16 := t i.val.val
  let v (i : D) : Fin 16 := t' (p i.val).val
  have hu : Function.Injective u := fun _ _ h =>
    Subtype.ext (Subtype.ext (t.injective h))
  have hv : Function.Injective v := fun _ _ h =>
    Subtype.ext (p.injective (Subtype.ext (t'.injective h)))
  have hZero (i : D) : u i = 0 ↔ v i = 0 := by
    change t i.val.val = 0 ↔ t' (p i.val).val = 0
    constructor
    · intro h
      have hi : i.val = x := Subtype.ext (t.injective (h.trans ht0.symm))
      rw [hi,ht'0]
    · intro h
      have hi : i.val = x := p.injective (Subtype.ext (t'.injective (h.trans ht'0.symm)))
      rw [hi,ht0]
  have hAdj0 (i : D) : clebschGraph.Adj 0 (u i) ↔ clebschGraph.Adj 0 (v i) := by
    calc
      _ ↔ clebschGraph.Adj x.val i.val.val := by
        rw [← ht0]
        exact (ht _ _).symm
      _ ↔ clebschGraph.Adj (p x).val (p i.val).val := hp x i.val hx i.property
      _ ↔ _ := by
        rw [← ht'0]
        exact ht' _ _
  have hAdj (i j : D) : clebschGraph.Adj (u i) (u j) ↔
      clebschGraph.Adj (v i) (v j) :=
    (ht _ _).symm.trans ((hp i.val j.val i.property j.property).trans (ht' _ _))
  have hFour (i j k : D) (h : ClebschIndependentFour 0 (u i) (u j) (u k)) :
      ClebschCommonFour 0 (u i) (u j) (u k) ↔
        ClebschCommonFour 0 (v i) (v j) (v k) := by
    have hSource := clebschIndependentFour_auto t ht x.val i.val.val j.val.val k.val.val
    have hTarget := clebschIndependentFour_auto t' ht' (p x).val
      (p i.val).val (p j.val).val (p k.val).val
    rw [ht0] at hSource
    rw [ht'0] at hTarget
    have hs := hSource.mpr h
    have hn : ClebschIndependentFour 0 (v i) (v j) (v k) := by
      have hEq (a b : D) : u a = u b ↔ v a = v b := hu.eq_iff.trans hv.eq_iff.symm
      simpa only [ClebschIndependentFour,ne_eq,hZero i,hZero j,hZero k,
        hEq i j,hEq i k,hEq j k,hAdj0 i,hAdj0 j,hAdj0 k,
        hAdj i j,hAdj i k,hAdj j k] using h
    have hs' := hTarget.mpr hn
    have hA := clebschCommonFour_auto t ht x.val i.val.val j.val.val k.val.val
    have hB := clebschCommonFour_auto t' ht' (p x).val
      (p i.val).val (p j.val).val (p k.val).val
    rw [ht0] at hA
    rw [ht'0] at hB
    exact hA.symm.trans ((hUniform x i.val j.val k.val
      (p x) (p i.val) (p j.val) (p k.val) hs hs').trans hB)
  obtain ⟨q,hq,hMap⟩ := clebsch_anchored_extension u v hu hv hZero hAdj0 hAdj hFour
  let Q := (t.trans q).trans t'.symm
  refine ⟨Q,?_,?_⟩
  · intro a b
    change clebschGraph.Adj a b ↔
      clebschGraph.Adj (t'.symm (q (t a))) (t'.symm (q (t b)))
    exact (ht a b).trans ((hq (t a) (t b)).trans (by
      simpa only [Equiv.apply_symm_apply] using
        (ht' (t'.symm (q (t a))) (t'.symm (q (t b)))).symm))
  · intro z hz
    have h : q (t z.val) = t' (p z).val := hMap ⟨z,hz⟩
    change t'.symm (q (t z.val)) = (p z).val
    rw [h,Equiv.symm_apply_apply]

end EPPAIII.Primitive

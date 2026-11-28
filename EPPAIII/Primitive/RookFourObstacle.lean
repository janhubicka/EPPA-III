import EPPAIII.Primitive.RookTwoEdgeCriterion
import Mathlib.Tactic

/-!
# Theorem 9.1: the exact four-by-four rook obstruction

A same-direction two-edge matching uses all four coordinates on its
varying axis. Any selected point outside its two parallel lines gives
a disjoint edge and a two-edge path. If there is no such obstruction,
the selection is confined to two parallel lines, so an opposite-direction
matching cannot occur. The converse follows by looking at the two
edges of the path in turn, paired with the isolated edge.
-/

namespace EPPAIII.Primitive

private abbrev Cell4 := Fin 4 × Fin 4

/-- An induced copy of a two-edge path and a disjoint edge.
The path is ordered a-b-c, the isolated edge d-e. -/
def RookFourHasPathEdge (S : Set Cell4) : Prop :=
  ∃ a b c d e : S,
    (rookGraph 4).Adj a.val b.val ∧ (rookGraph 4).Adj b.val c.val ∧
    a.val ≠ c.val ∧ ¬ (rookGraph 4).Adj a.val c.val ∧
    (rookGraph 4).Adj d.val e.val ∧
    a.val ≠ d.val ∧ a.val ≠ e.val ∧ b.val ≠ d.val ∧
    b.val ≠ e.val ∧ c.val ≠ d.val ∧ c.val ≠ e.val ∧
    ¬ (rookGraph 4).Adj a.val d.val ∧ ¬ (rookGraph 4).Adj a.val e.val ∧
    ¬ (rookGraph 4).Adj b.val d.val ∧ ¬ (rookGraph 4).Adj b.val e.val ∧
    ¬ (rookGraph 4).Adj c.val d.val ∧ ¬ (rookGraph 4).Adj c.val e.val

/-- Four distinct values exhaust a four-point coordinate set.
This tiny finite fact is checked by the kernel. -/
private theorem four_coordinates_exhaust :
    ∀ a b c d z : Fin 4,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
        z = a ∨ z = b ∨ z = c ∨ z = d := by decide

set_option maxHeartbeats 2000000 in
private theorem rows_of_parallel_matching {S : Set Cell4}
    (hNo : ¬ RookFourHasPathEdge S) (a b c d : S)
    (hM : RookInducedMatching a.val b.val c.val d.val)
    (ha : a.val.1 = b.val.1) (hc : c.val.1 = d.val.1) :
    ∀ z : S, z.val.1 = a.val.1 ∨ z.val.1 = c.val.1 := by
  have hCols : a.val.2 ≠ b.val.2 ∧ a.val.2 ≠ c.val.2 ∧
      a.val.2 ≠ d.val.2 ∧ b.val.2 ≠ c.val.2 ∧ b.val.2 ≠ d.val.2 ∧
      c.val.2 ≠ d.val.2 := by
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM
    grind
  intro z
  by_contra hz
  have hza : z.val.1 ≠ a.val.1 := fun h => hz (Or.inl h)
  have hzc : z.val.1 ≠ c.val.1 := fun h => hz (Or.inr h)
  rcases four_coordinates_exhaust _ _ _ _ z.val.2 hCols with h | h | h | h
  · apply hNo
    refine ⟨z,a,b,c,d,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,b,a,c,d,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,c,d,a,b,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,d,c,a,b,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind

set_option maxHeartbeats 2000000 in
private theorem columns_of_parallel_matching {S : Set Cell4}
    (hNo : ¬ RookFourHasPathEdge S) (a b c d : S)
    (hM : RookInducedMatching a.val b.val c.val d.val)
    (ha : a.val.2 = b.val.2) (hc : c.val.2 = d.val.2) :
    ∀ z : S, z.val.2 = a.val.2 ∨ z.val.2 = c.val.2 := by
  have hRows : a.val.1 ≠ b.val.1 ∧ a.val.1 ≠ c.val.1 ∧
      a.val.1 ≠ d.val.1 ∧ b.val.1 ≠ c.val.1 ∧ b.val.1 ≠ d.val.1 ∧
      c.val.1 ≠ d.val.1 := by
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM
    grind
  intro z
  by_contra hz
  have hza : z.val.2 ≠ a.val.2 := fun h => hz (Or.inl h)
  have hzc : z.val.2 ≠ c.val.2 := fun h => hz (Or.inr h)
  rcases four_coordinates_exhaust _ _ _ _ z.val.1 hRows with h | h | h | h
  · apply hNo
    refine ⟨z,a,b,c,d,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,b,a,c,d,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,c,d,a,b,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind
  · apply hNo
    refine ⟨z,d,c,a,b,?_⟩
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hM ⊢
    grind

set_option maxHeartbeats 2000000 in
private theorem rookFour_pathEdge_of_conflicts (S : Set Cell4)
    (hSame : rookHasMatchingDirection S True)
    (hOpp : rookHasMatchingDirection S False) :
    RookFourHasPathEdge S := by
  classical
  by_contra hNo
  obtain ⟨a,b,c,d,hM,hSame⟩ := hSame
  obtain ⟨u,v,w,z,hN,hOpp⟩ := hOpp
  have hs : rookSameDirection a.val b.val c.val d.val := hSame.mpr trivial
  have ho : ¬ rookSameDirection u.val v.val w.val z.val := hOpp.mp
  by_cases ha : a.val.1 = b.val.1
  · have hc : c.val.1 = d.val.1 := hs.mp ha
    have hRows := rows_of_parallel_matching hNo a b c d hM ha hc
    have hu := hRows u
    have hv := hRows v
    have hw := hRows w
    have hz := hRows z
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hN
    simp only [rookSameDirection] at ho
    grind (splits := 20)
  · have hc : c.val.1 ≠ d.val.1 := fun h => ha (hs.mpr h)
    have ha' : a.val.2 = b.val.2 := hM.1.2.resolve_left ha
    have hc' : c.val.2 = d.val.2 := hM.2.1.2.resolve_left hc
    have hCols := columns_of_parallel_matching hNo a b c d hM ha' hc'
    have hu := hCols u
    have hv := hCols v
    have hw := hCols w
    have hz := hCols z
    simp only [RookInducedMatching, rookGraph, ne_eq, Prod.ext_iff] at hN
    simp only [rookSameDirection] at ho
    grind (splits := 20)

set_option maxHeartbeats 2000000 in
private theorem conflicts_of_rookFour_pathEdge (S : Set Cell4)
    (h : RookFourHasPathEdge S) :
    rookHasMatchingDirection S True ∧ rookHasMatchingDirection S False := by
  classical
  obtain ⟨a,b,c,d,e,h⟩ := h
  have hM : RookInducedMatching a.val b.val d.val e.val := by
    simp only [RookInducedMatching]
    tauto
  have hN : RookInducedMatching b.val c.val d.val e.val := by
    simp only [RookInducedMatching]
    tauto
  have hDir : rookSameDirection a.val b.val d.val e.val ↔
      ¬ rookSameDirection b.val c.val d.val e.val := by
    simp only [rookSameDirection, rookGraph, ne_eq, Prod.ext_iff] at h ⊢
    grind
  by_cases hS : rookSameDirection a.val b.val d.val e.val
  · exact ⟨⟨a,b,d,e,hM,⟨fun _ => trivial, fun _ => hS⟩⟩,
      ⟨b,c,d,e,hN,⟨hDir.mp hS,False.elim⟩⟩⟩
  · have hT : rookSameDirection b.val c.val d.val e.val := by
      by_contra hn
      exact hS (hDir.mpr hn)
    exact ⟨⟨b,c,d,e,hN,⟨fun _ => trivial, fun _ => hT⟩⟩,
      ⟨a,b,d,e,hM,⟨hS,False.elim⟩⟩⟩

/-- The precise equivalence between the coordinate conflict and the
abstract forbidden induced graph K₂ disjoint union P₃. -/
theorem rookFour_pathEdge_iff_conflicts (S : Set Cell4) :
    RookFourHasPathEdge S ↔
      rookHasMatchingDirection S True ∧ rookHasMatchingDirection S False :=
  ⟨conflicts_of_rookFour_pathEdge S,
    fun h => rookFour_pathEdge_of_conflicts S h.1 h.2⟩

/-- Item 3 of Theorem 9.1, for every selected subgraph of R₄. -/
theorem rookFour_eppa_iff_no_pathEdge (S : Set Cell4) :
    IsEPPAEmbedding ((rookGraph 4).induce S) (rookGraph 4)
      (Function.Embedding.subtype S) ↔ ¬ RookFourHasPathEdge S :=
  (rookGraph_eppa_iff_no_conflicting_matchings S).trans
    (not_congr (rookFour_pathEdge_iff_conflicts S).symm)

end EPPAIII.Primitive

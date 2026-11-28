import EPPAIII.Primitive.SchlafliLocalSymmetries
import EPPAIII.Primitive.FiniteObstacleNegative
import Mathlib.Tactic

/-!
# The rooted two-coordinate extension theorem for Schläfli

Anchor an ordered adjacent pair at vertices 5 and 11 (a_6,b_6).
The remaining vertices are classified by a type and a coordinate support
of size at most two. The type is detected by adjacency to the anchors.
The only extra triple-intersection information not detected by the
induced graph is the extendability of a five-clique through the anchors.

Small finite decisions establish local coordinate identities. The
extension theorem is then obtained from bounded intersection profiles,
with no enumeration of selected subgraphs or partial automorphisms.
-/

namespace EPPAIII.Primitive

def schlafliKindOfLabel : SchlafliLocalLabel → ℕ
  | none => 0
  | some (Sum.inl A) => if A.card = 0 then 1 else if A.card = 2 then 2 else 3
  | some (Sum.inr (_,b)) => if b then 5 else 4

def schlafliSupportOfLabel : SchlafliLocalLabel → Finset (Fin 5)
  | none => ∅
  | some (Sum.inl A) => if A.card = 4 then Finset.univ \ A else A
  | some (Sum.inr (i,_)) => {i}

def schlafliRootKind (v : Fin 27) : ℕ :=
  schlafliKindOfLabel (schlafliLocalLabel v)

def schlafliRootSupport (v : Fin 27) : Finset (Fin 5) :=
  schlafliSupportOfLabel (schlafliLocalLabel v)

theorem schlafliRootKind_formula : ∀ v : Fin 27,
    schlafliRootKind v =
      if v = 5 then 0 else if v = 11 then 1
      else if schlafliGraph.Adj 5 v then
        if schlafliGraph.Adj 11 v then 2 else 3
      else if schlafliGraph.Adj 11 v then 4 else 5 := by decide

theorem schlafliRootSupport_card : ∀ v : Fin 27,
    (schlafliRootSupport v).card =
      if schlafliRootKind v ≤ 1 then 0
      else if schlafliRootKind v = 2 then 2 else 1 := by decide

theorem schlafliRootSupport_card_le : ∀ v : Fin 27,
    (schlafliRootSupport v).card ≤ 2 := by decide

set_option maxHeartbeats 2000000 in
theorem schlafliRootSignature_injective : ∀ a b : Fin 27,
    schlafliRootKind a = schlafliRootKind b →
      schlafliRootSupport a = schlafliRootSupport b → a = b := by decide

theorem schlafliKindOfLabel_perm (p : Equiv.Perm (Fin 5)) (A : SchlafliLocalLabel) :
    schlafliKindOfLabel (schlafliPermLabel p A) = schlafliKindOfLabel A := by
  rcases A with _ | (A | ⟨i,b⟩)
  all_goals simp [schlafliKindOfLabel,schlafliPermLabel,
    schlafliEvenLabel,schlafliSignedLabel]

theorem schlafliSupportOfLabel_perm (p : Equiv.Perm (Fin 5)) (A : SchlafliLocalLabel) :
    schlafliSupportOfLabel (schlafliPermLabel p A) =
      (schlafliSupportOfLabel A).map p.toEmbedding := by
  classical
  rcases A with _ | (A | ⟨i,b⟩)
  · simp [schlafliSupportOfLabel,schlafliPermLabel]
  · have hU : (Finset.univ : Finset (Fin 5)).map p.toEmbedding = Finset.univ := by
      ext x
      simp
    simp only [schlafliPermLabel,schlafliEvenLabel,schlafliSupportOfLabel,
      Finset.card_map]
    split
    · rw [Finset.map_sdiff,hU]
    · rfl
  · simp [schlafliPermLabel,schlafliSignedLabel,schlafliSupportOfLabel]

theorem schlafliLiftPerm_kind (p : Equiv.Perm (Fin 5)) (a : Fin 27) :
    schlafliRootKind (schlafliLiftPerm p a) = schlafliRootKind a := by
  unfold schlafliRootKind
  rw [schlafliLiftPerm_label,schlafliKindOfLabel_perm]

theorem schlafliLiftPerm_support (p : Equiv.Perm (Fin 5)) (a : Fin 27) :
    schlafliRootSupport (schlafliLiftPerm p a) =
      (schlafliRootSupport a).map p.toEmbedding := by
  unfold schlafliRootSupport
  rw [schlafliLiftPerm_label,schlafliSupportOfLabel_perm]

set_option maxHeartbeats 4000000 in
/-- All pair intersections are functions of the rooted types, equality
and adjacency. The signed-coordinate types are 4 (false) and 5 (true). -/
theorem schlafliRoot_pair_formula : ∀ a b : Fin 27,
    (schlafliRootSupport a ∩ schlafliRootSupport b).card =
      if a = b then (schlafliRootSupport a).card
      else if schlafliRootKind a ≤ 1 ∨ schlafliRootKind b ≤ 1 then 0
      else if schlafliRootKind a = 2 ∧ schlafliRootKind b = 2 then
        if schlafliGraph.Adj a b then 1 else 0
      else if schlafliRootKind a = 3 ∧ schlafliRootKind b = 3 then 0
      else if 4 ≤ schlafliRootKind a ∧ 4 ≤ schlafliRootKind b then
        if schlafliGraph.Adj a b then 0 else 1
      else if (schlafliRootKind a = 2 ∧ schlafliRootKind b = 3) ∨
        (schlafliRootKind a = 3 ∧ schlafliRootKind b = 2) then
        if schlafliGraph.Adj a b then 0 else 1
      else if schlafliRootKind a = 2 ∨ schlafliRootKind b = 2 then
        if (schlafliGraph.Adj a b ↔
          (schlafliRootKind a = 5 ∨ schlafliRootKind b = 5)) then 1 else 0
      else if (schlafliGraph.Adj a b ↔
          (schlafliRootKind a = 4 ∨ schlafliRootKind b = 4)) then 1 else 0 := by
  decide

def SchlafliFiveClique (u : Fin 5 → Fin 27) : Prop :=
  ∀ i j : Fin 5, i ≠ j → schlafliGraph.Adj (u i) (u j)

instance (u : Fin 5 → Fin 27) : Decidable (SchlafliFiveClique u) := by
  unfold SchlafliFiveClique
  infer_instance

def SchlafliFiveExtendable (u : Fin 5 → Fin 27) : Prop :=
  ∃ z : Fin 27, ∀ i : Fin 5, schlafliGraph.Adj z (u i)

instance (u : Fin 5 → Fin 27) : Decidable (SchlafliFiveExtendable u) := by
  unfold SchlafliFiveExtendable
  infer_instance

theorem schlafliFiveClique_injective (u : Fin 5 → Fin 27)
    (hu : SchlafliFiveClique u) : Function.Injective u := by
  intro i j hij
  by_contra hn
  exact (schlafliGraph.ne_of_adj (hu i j hn)) hij

theorem schlafliFiveClique_auto (q : Equiv.Perm (Fin 27))
    (hq : IsGraphAutomorphism schlafliGraph q) (u : Fin 5 → Fin 27) :
    SchlafliFiveClique u ↔ SchlafliFiveClique (fun i => q (u i)) := by
  constructor
  · intro h i j hij
    exact (hq _ _).mp (h i j hij)
  · intro h i j hij
    exact (hq _ _).mpr (h i j hij)

theorem schlafliFiveExtendable_auto (q : Equiv.Perm (Fin 27))
    (hq : IsGraphAutomorphism schlafliGraph q) (u : Fin 5 → Fin 27) :
    SchlafliFiveExtendable u ↔ SchlafliFiveExtendable (fun i => q (u i)) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨q z,fun i => (hq _ _).mp (hz i)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := q.surjective z
    exact ⟨w,fun i => (hq _ _).mpr (hz i)⟩

def SchlafliRootTriangle (a b c : Fin 27) : Prop :=
  schlafliRootKind a = 2 ∧ schlafliRootKind b = 2 ∧ schlafliRootKind c = 2 ∧
    schlafliGraph.Adj a b ∧ schlafliGraph.Adj a c ∧ schlafliGraph.Adj b c

instance (a b c : Fin 27) : Decidable (SchlafliRootTriangle a b c) := by
  unfold SchlafliRootTriangle
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem schlafliRootTriangle_iff_fiveClique : ∀ a b c : Fin 27,
    SchlafliRootTriangle a b c ↔ SchlafliFiveClique (![5,11,a,b,c]) := by
  intro a
  fin_cases a <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
/-- Only three distinct pair labels forming a triangle of the rooted
intersection graph require the five-clique extension bit. All other
triple intersection sizes are the minimum of their pairwise sizes. -/
theorem schlafliRoot_triple_formula : ∀ a b c : Fin 27,
    (schlafliRootSupport a ∩ schlafliRootSupport b ∩ schlafliRootSupport c).card =
      if SchlafliRootTriangle a b c then
        if SchlafliFiveExtendable (![5,11,a,b,c]) then 1 else 0
      else min (schlafliRootSupport a ∩ schlafliRootSupport b).card
        (min (schlafliRootSupport a ∩ schlafliRootSupport c).card
          (schlafliRootSupport b ∩ schlafliRootSupport c).card) := by
  intro a
  fin_cases a <;> decide

/-- A common-neighbour status must be uniform over actual selected
five-cliques, not just a list of abstract clique isomorphism types. -/
def SchlafliUniformFive (S : Set (Fin 27)) : Prop :=
  ∀ u v : Fin 5 → S,
    SchlafliFiveClique (fun i => (u i).val) →
    SchlafliFiveClique (fun i => (v i).val) →
    (SchlafliFiveExtendable (fun i => (u i).val) ↔
      SchlafliFiveExtendable (fun i => (v i).val))

theorem schlafli_uniformFive_of_eppa (S : Set (Fin 27))
    (hEppa : IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S)) : SchlafliUniformFive S := by
  classical
  intro u v hu hv
  let a : Fin 5 → Fin 27 := fun i => (u i).val
  let b : Fin 5 → Fin 27 := fun i => (v i).val
  have ha : Function.Injective a := schlafliFiveClique_injective a hu
  have hb : Function.Injective b := schlafliFiveClique_injective b hv
  have hIso : ∀ i j, schlafliGraph.Adj (a i) (a j) ↔
      schlafliGraph.Adj (b i) (b j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp
    · exact ⟨fun _ => hv i j hij,fun _ => hu i j hij⟩
  constructor
  · intro hYes
    by_contra hNo
    exact not_eppa_of_tuple_common_neighbour schlafliGraph S b a
      (fun i => (v i).property) (fun i => (u i).property)
      hb ha (fun i j => (hIso i j).symm) hNo hYes hEppa
  · intro hYes
    by_contra hNo
    exact not_eppa_of_tuple_common_neighbour schlafliGraph S a b
      (fun i => (u i).property) (fun i => (v i).property)
      ha hb hIso hNo hYes hEppa

/-- The structural extension theorem after an ordered adjacent pair has
been normalized. It preserves both anchors and all the indexed vertices.
There is no assumption on the size of the partial map. -/
theorem schlafli_rooted_extension {I : Type*} [Fintype I]
    (u v : I → Fin 27) (hu : Function.Injective u) (hv : Function.Injective v)
    (h5 : ∀ i, u i = 5 ↔ v i = 5)
    (h11 : ∀ i, u i = 11 ↔ v i = 11)
    (hAdj5 : ∀ i, schlafliGraph.Adj 5 (u i) ↔ schlafliGraph.Adj 5 (v i))
    (hAdj11 : ∀ i, schlafliGraph.Adj 11 (u i) ↔ schlafliGraph.Adj 11 (v i))
    (hAdj : ∀ i j, schlafliGraph.Adj (u i) (u j) ↔ schlafliGraph.Adj (v i) (v j))
    (hFive : ∀ i j k, SchlafliRootTriangle (u i) (u j) (u k) →
      (SchlafliFiveExtendable (![5,11,u i,u j,u k]) ↔
        SchlafliFiveExtendable (![5,11,v i,v j,v k]))) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      q 5 = 5 ∧ q 11 = 11 ∧ ∀ i, q (u i) = v i := by
  classical
  have hEq (i j : I) : u i = u j ↔ v i = v j :=
    hu.eq_iff.trans hv.eq_iff.symm
  have hKind (i : I) : schlafliRootKind (u i) = schlafliRootKind (v i) := by
    rw [schlafliRootKind_formula (u i),schlafliRootKind_formula (v i)]
    simp only [h5 i,h11 i,hAdj5 i,hAdj11 i]
  have hSize (i : I) :
      (schlafliRootSupport (u i)).card = (schlafliRootSupport (v i)).card := by
    rw [schlafliRootSupport_card (u i),schlafliRootSupport_card (v i),hKind i]
  have hPair (i j : I) :
      (schlafliRootSupport (u i) ∩ schlafliRootSupport (u j)).card =
        (schlafliRootSupport (v i) ∩ schlafliRootSupport (v j)).card := by
    rw [schlafliRoot_pair_formula (u i) (u j),schlafliRoot_pair_formula (v i) (v j)]
    simp only [hEq i j,hKind i,hKind j,hSize i,hAdj i j]
  have hTri (i j k : I) :
      SchlafliRootTriangle (u i) (u j) (u k) ↔
        SchlafliRootTriangle (v i) (v j) (v k) := by
    simp only [SchlafliRootTriangle,hKind i,hKind j,hKind k,
      hAdj i j,hAdj i k,hAdj j k]
  have hTriple (i j k : I) :
      (schlafliRootSupport (u i) ∩ schlafliRootSupport (u j) ∩
        schlafliRootSupport (u k)).card =
      (schlafliRootSupport (v i) ∩ schlafliRootSupport (v j) ∩
        schlafliRootSupport (v k)).card := by
    rw [schlafliRoot_triple_formula (u i) (u j) (u k),
      schlafliRoot_triple_formula (v i) (v j) (v k)]
    by_cases h : SchlafliRootTriangle (u i) (u j) (u k)
    · rw [if_pos h,if_pos ((hTri i j k).mp h)]
      simp only [hFive i j k h]
    · rw [if_neg h,if_neg (fun hh => h ((hTri i j k).mpr hh)),
        hPair i j,hPair i k,hPair j k]
  obtain ⟨p,hp⟩ := exists_perm_of_bounded_intersection_card_eq 2
    (fun i => schlafliRootSupport (u i)) (fun i => schlafliRootSupport (v i))
    (fun i => schlafliRootSupport_card_le (u i))
    (fun i => schlafliRootSupport_card_le (v i)) (by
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
  have hAnchor5 : schlafliRootSupport (5 : Fin 27) = ∅ := by decide
  have hAnchor11 : schlafliRootSupport (11 : Fin 27) = ∅ := by decide
  refine ⟨schlafliLiftPerm p,schlafliLiftPerm_auto p,?_,?_,?_⟩
  · apply schlafliRootSignature_injective
    · exact schlafliLiftPerm_kind p 5
    · rw [schlafliLiftPerm_support,hAnchor5,Finset.map_empty]
  · apply schlafliRootSignature_injective
    · exact schlafliLiftPerm_kind p 11
    · rw [schlafliLiftPerm_support,hAnchor11,Finset.map_empty]
  · intro i
    apply schlafliRootSignature_injective
    · exact (schlafliLiftPerm_kind p (u i)).trans (hKind i)
    · exact (schlafliLiftPerm_support p (u i)).trans (hp i)

end EPPAIII.Primitive

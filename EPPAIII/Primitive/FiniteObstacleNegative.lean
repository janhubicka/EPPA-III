import EPPAIII.EPPA.Definitions
import EPPAIII.Primitive.ClebschSchlafliModels
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Small negative certificates for the finite obstacle graphs

The labelled tuples were obtained from the independent finite regression.
Only their adjacency matrices and the existence of an ambient common
neighbour are checked; no external assertion about an automorphism
group is needed. These are negative certificates for the indicated
actual selections, not yet a classification of every selection.
-/

namespace EPPAIII.Primitive

/-- Two isomorphic selected tuples with different ambient common-neighbour
existence obstruct EPPA. The vertices of both tuples must actually be
selected. -/
theorem not_eppa_of_tuple_common_neighbour {V : Type*}
    (H : SimpleGraph V) (S : Set V) {k : ℕ} (u v : Fin k → V)
    (hu : ∀ i, u i ∈ S) (hv : ∀ i, v i ∈ S)
    (huInj : Function.Injective u) (hvInj : Function.Injective v)
    (hIso : ∀ i j, H.Adj (u i) (u j) ↔ H.Adj (v i) (v j))
    (hNo : ¬ ∃ x, ∀ i, H.Adj x (u i))
    (hYes : ∃ x, ∀ i, H.Adj x (v i)) :
    ¬ IsEPPAEmbedding (H.induce S) H (Function.Embedding.subtype S) := by
  classical
  let a : Fin k → S := fun i => ⟨u i,hu i⟩
  let b : Fin k → S := fun i => ⟨v i,hv i⟩
  have haInj : Function.Injective a := fun _ _ h => huInj (congrArg Subtype.val h)
  have hbInj : Function.Injective b := fun _ _ h => hvInj (congrArg Subtype.val h)
  intro hEppa
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair a b haInj hbInj
  let D := (Finset.univ : Finset (Fin k)).image a
  have hPartial : IsPartialGraphAutomorphism (H.induce S) D p := by
    intro x y hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    rw [hp,hp]
    exact hIso i j
  obtain ⟨q,hq,hExt⟩ := hEppa.2 D p hPartial
  obtain ⟨z,hz⟩ := hYes
  apply hNo
  refine ⟨q.symm z,fun i => ?_⟩
  have hm := hExt (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change q (u i) = (p (a i)).val at hm
  rw [hp] at hm
  change q (u i) = v i at hm
  apply (hq (q.symm z) (u i)).mpr
  simpa only [q.apply_symm_apply,hm] using hz i

/-- The fixed Clebsch minimal obstruction, one edge and three isolates. -/
def clebschObstacle : Finset (Fin 16) := {0,1,6,10,12}

/-- The labelled Schläfli O₆ obstruction. -/
def schlafliSixObstacle : Finset (Fin 27) := {0,1,2,3,4,16}

/-- The ten-point Schläfli obstruction from the exhaustive regression.
Identification with the manuscript figure is a separate source check. -/
def schlafliTenObstacle : Finset (Fin 27) := {0,1,2,3,4,6,7,8,11,24}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem clebsch_obstacle_not_eppa (S : Set (Fin 16))
    (hS : ∀ x ∈ clebschObstacle, x ∈ S) :
    ¬ IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S) := by
  apply not_eppa_of_tuple_common_neighbour clebschGraph S
    (![12,10,6,0] : Fin 4 → Fin 16) ![1,6,10,12]
  · intro i
    fin_cases i <;> apply hS <;> decide
  · intro i
    fin_cases i <;> apply hS <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem schlafli_six_obstacle_not_eppa (S : Set (Fin 27))
    (hS : ∀ x ∈ schlafliSixObstacle, x ∈ S) :
    ¬ IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) := by
  apply not_eppa_of_tuple_common_neighbour schlafliGraph S
    (![1,2,3,4,16] : Fin 5 → Fin 27) ![4,3,2,1,0]
  · intro i
    fin_cases i <;> apply hS <;> decide
  · intro i
    fin_cases i <;> apply hS <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem schlafli_ten_obstacle_not_eppa (S : Set (Fin 27))
    (hS : ∀ x ∈ schlafliTenObstacle, x ∈ S) :
    ¬ IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) := by
  apply not_eppa_of_tuple_common_neighbour schlafliGraph S
    (![6,7,8,11,24] : Fin 5 → Fin 27) ![4,3,2,1,0]
  · intro i
    fin_cases i <;> apply hS <;> decide
  · intro i
    fin_cases i <;> apply hS <;> decide
  · decide
  · decide
  · decide
  · decide
  · decide

end EPPAIII.Primitive

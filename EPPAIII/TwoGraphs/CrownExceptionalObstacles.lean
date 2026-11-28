import EPPAIII.TwoGraphs.TaylorObstacleFull
import EPPAIII.TwoGraphs.TaylorIntrinsicFibreAction
import EPPAIII.TwoGraphs.TrivialTwoGraphBoth
import EPPAIII.TwoGraphs.UniformFibreHomogeneity

/-!
# Crown graphs and the homogeneous exceptional Taylor double

The edgeless base gives the crown graph. Its empty two-graph
is homogeneous and every pair has an even extension when n >= 3.
The complete base gives the disjoint union of two equal cliques,
which is homogeneous, including the degenerate small orders.
-/

namespace EPPAIII.TwoGraphs

open EPPAIII.DoubleCover

abbrev crownTaylorBase (n : ℕ) : SimpleGraph (Fin n) := ⊥

/-- The usual crown graph on two layers, with the matching deleted. -/
theorem crownTaylor_adjacency (n : ℕ) (a b : Bool × Fin n) :
    (taylorPairGraph (crownTaylorBase n)).Adj a b ↔
      a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  change (a.2 ≠ b.2 ∧ (False ↔ a.1 = b.1)) ↔
    a.1 ≠ b.1 ∧ a.2 ≠ b.2
  tauto

theorem crownTaylorBase_homogeneous (n : ℕ) :
    IsHomogeneousTwoGraph (crownTaylorBase n) := by
  apply no_odd_triple_two_graph_homogeneous
  intro a b c
  simp [OddBaseTriple,crownTaylorBase,Bool.xor]

theorem crownTaylorBase_even_coverage (n : ℕ) (hn : 3 ≤ n) :
    ∀ x y : Fin n, x ≠ y →
      ∃ z, x ≠ z ∧ y ≠ z ∧ EvenTriple (crownTaylorBase n) x y z := by
  classical
  intro x y hxy
  have hOut : ∃ z : Fin n, z ∉ ({x,y} : Finset (Fin n)) := by
    by_contra h
    have hall : ({x,y} : Finset (Fin n)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro z
      by_contra hz
      exact h ⟨z,hz⟩
    have hc : ({x,y} : Finset (Fin n)).card = 2 := by simp [hxy]
    rw [hall,Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨z,hz⟩ := hOut
  refine ⟨z,?_,?_,?_⟩
  · intro h
    exact hz (by simp [h])
  · intro h
    exact hz (by simp [h])
  · simp [EvenTriple,crownTaylorBase]

theorem crownTaylor_invariant_pairs (n : ℕ) (hn : 3 ≤ n) :
    HasInvariantPairs (taylorPairGraph (crownTaylorBase n)) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    simp [a,b] at he
  letI : Nontrivial (Fin n) := ⟨⟨a,b,hab⟩⟩
  exact taylor_invariant_pairs_of_even_coverage _ (crownTaylorBase_even_coverage n hn)

theorem crownTaylor_eppa_iff (n : ℕ) (hn : 3 ≤ n)
    (S : Finset (Bool × Fin n)) :
    IsEPPAOnSubset (taylorPairGraph (crownTaylorBase n)) S ↔
      ¬ ∃ x y : Fin n, ∃ b : Bool,
        x ≠ y ∧ (false,x) ∈ S ∧ (true,x) ∈ S ∧ (b,y) ∈ S :=
  taylor_eppa_iff_no_full_fibre_and_third (crownTaylorBase n)
    (crownTaylor_invariant_pairs n hn) (crownTaylorBase_homogeneous n) S

abbrev exceptionalTaylorBase (n : ℕ) : SimpleGraph (Fin n) := ⊤

/-- The complete base gives precisely two disjoint complete layers. -/
theorem exceptionalTaylor_adjacency (n : ℕ) (a b : Bool × Fin n) :
    (taylorPairGraph (exceptionalTaylorBase n)).Adj a b ↔
      a.1 = b.1 ∧ a ≠ b := by
  change (a.2 ≠ b.2 ∧ (a.2 ≠ b.2 ↔ a.1 = b.1)) ↔
    a.1 = b.1 ∧ a ≠ b
  simp only [ne_eq,Prod.ext_iff]
  tauto

theorem exceptionalTaylor_homogeneous (n : ℕ) :
    IsHomogeneousGraph (taylorPairGraph (exceptionalTaylorBase n)) := by
  classical
  apply homogeneous_of_uniform_complete_fibres _ (fun a : Bool × Fin n => a.1) n
  · intro b
    let e : {a : Bool × Fin n // a.1 = b} ≃ Fin n :=
      { toFun := fun a => a.val.2
        invFun := fun x => ⟨(b,x),rfl⟩
        left_inv := by
          intro a
          apply Subtype.ext
          exact Prod.ext a.property.symm rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e,Fintype.card_fin]
  · exact exceptionalTaylor_adjacency n

theorem exceptionalTaylor_every_subset_eppa (n : ℕ)
    (S : Finset (Bool × Fin n)) :
    IsEPPAOnSubset (taylorPairGraph (exceptionalTaylorBase n)) S := by
  let H := taylorPairGraph (exceptionalTaylorBase n)
  have h : IsEPPAEmbedding H H (Function.Embedding.refl (Bool × Fin n)) :=
    ⟨fun _ _ => Iff.rfl,exceptionalTaylor_homogeneous n⟩
  have he := eppa_embedding_of_induced_embedding (selectedSubsetGraph H S) H H
    (selectedSubsetInclusion S) (Function.Embedding.refl _) (fun _ _ => Iff.rfl) h
  exact he

end EPPAIII.TwoGraphs

import EPPAIII.Primitive.TriangularLiteralObstacles
import EPPAIII.Primitive.FixedEmbeddingCases
import EPPAIII.DoubleCover.CompleteTaylor
import EPPAIII.TwoGraphs.HomogeneityTransport
import EPPAIII.CliqueCovers.CliqueUnionHomogeneity
import EPPAIII.EPPA.ComplementTransport
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-!
# Small triangular graphs are homogeneous

For at most three ground points the triangular graph is complete.
For four ground points it is the complement of three disjoint edges.
Only the six-vertex model identification is checked by finite decision.
The arbitrary selected-subgraph EPPA conclusion follows by heredity.
-/

namespace EPPAIII.Primitive

private theorem homogeneous_complement {V : Type*} (G : SimpleGraph V)
    (h : EPPAIII.DoubleCover.IsHomogeneousGraph G) :
    EPPAIII.DoubleCover.IsHomogeneousGraph Gᶜ := by
  intro D p hp
  obtain ⟨q,hq,hm⟩ := h D p (partial_complement_implies_original G D p hp)
  exact ⟨q,EPPAIII.BlockSystems.graphAutomorphism_complement G q hq,hm⟩

theorem triangularGraph_homogeneous_card_le_three {V : Type*}
    [Fintype V] [DecidableEq V] (hV : Fintype.card V ≤ 3) :
    EPPAIII.DoubleCover.IsHomogeneousGraph (triangularGraph V) := by
  apply EPPAIII.DoubleCover.homogeneous_of_complete
  intro a b hab
  by_contra hNo
  have hD : Disjoint a.val b.val := by
    rw [Finset.disjoint_left]
    intro x ha hb
    exact hNo ⟨hab,x,ha,hb⟩
  have hC : (a.val ∪ b.val).card = 4 := by
    rw [Finset.card_union_of_disjoint hD,a.property,b.property]
  have hLe : (a.val ∪ b.val).card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ (a.val ∪ b.val))
  omega

/-- Relabel the ground points of a triangular graph. -/
def triangularTwoSetEquiv {V W : Type*} (e : V ≃ W) :
    TwoSet V ≃ TwoSet W where
  toFun a := ⟨a.val.map e.toEmbedding,by simp [a.property]⟩
  invFun b := ⟨b.val.map e.symm.toEmbedding,by simp [b.property]⟩
  left_inv a := by
    apply Subtype.ext
    ext x
    simp
  right_inv b := by
    apply Subtype.ext
    ext x
    simp

theorem triangularTwoSetEquiv_adj {V W : Type*} (e : V ≃ W)
    (a b : TwoSet V) :
    (triangularGraph V).Adj a b ↔
      (triangularGraph W).Adj (triangularTwoSetEquiv e a) (triangularTwoSetEquiv e b) := by
  classical
  change (a ≠ b ∧ ∃ x, x ∈ a.val ∧ x ∈ b.val) ↔
    (triangularTwoSetEquiv e a ≠ triangularTwoSetEquiv e b ∧
      ∃ x, x ∈ a.val.map e.toEmbedding ∧ x ∈ b.val.map e.toEmbedding)
  simp only [Finset.mem_map_equiv]
  constructor
  · rintro ⟨hne,x,ha,hb⟩
    exact ⟨(triangularTwoSetEquiv e).injective.ne hne,e x,by simpa,by simpa⟩
  · rintro ⟨hne,x,ha,hb⟩
    exact ⟨fun h => hne (congrArg (triangularTwoSetEquiv e) h),e.symm x,ha,hb⟩

private def t4Cell (p : Fin 3 × Fin 2) : TwoSet (Fin 4) :=
  (![![(triangularPair (0 : Fin 4) 1 (by decide)),triangularPair 2 3 (by decide)],
      ![triangularPair 0 2 (by decide),triangularPair 1 3 (by decide)],
      ![triangularPair 0 3 (by decide),triangularPair 1 2 (by decide)]]
      : Fin 3 → Fin 2 → TwoSet (Fin 4)) p.1 p.2

private theorem t4Cell_inj : ∀ a b : Fin 3 × Fin 2,
    t4Cell a = t4Cell b → a = b := by decide

private theorem t4Cell_surj : ∀ a : TwoSet (Fin 4),
    ∃ p : Fin 3 × Fin 2, t4Cell p = a := by decide

private noncomputable def t4Equiv : (Fin 3 × Fin 2) ≃ TwoSet (Fin 4) :=
  Equiv.ofBijective t4Cell ⟨t4Cell_inj,t4Cell_surj⟩

private instance : DecidableRel (triangularGraph (Fin 4)).Adj := by
  intro a b
  change Decidable (a ≠ b ∧ ∃ x : Fin 4, x ∈ a.val ∧ x ∈ b.val)
  infer_instance

private theorem t4Cell_adj : ∀ a b : Fin 3 × Fin 2,
    (triangularGraph (Fin 4)).Adj (t4Cell a) (t4Cell b) ↔ a.1 ≠ b.1 := by decide

private theorem t4_homogeneous : EPPAIII.DoubleCover.IsHomogeneousGraph
    (triangularGraph (Fin 4)) := by
  have hModel := homogeneous_complement (EPPAIII.cliqueUnion 3 2)
    (EPPAIII.CliqueCovers.cliqueUnion_isHomogeneous 3 2)
  have hGraph : ((triangularGraph (Fin 4)).comap t4Equiv) =
      (EPPAIII.cliqueUnion 3 2)ᶜ := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    change (triangularGraph (Fin 4)).Adj (t4Cell a) (t4Cell b) ↔
      a ≠ b ∧ ¬ (a.1 = b.1 ∧ a.2 ≠ b.2)
    rw [t4Cell_adj]
    constructor
    · intro hn
      exact ⟨fun h => hn (congrArg Prod.fst h),fun h => hn h.1⟩
    · rintro ⟨hn,hAdj⟩ h
      exact hAdj ⟨h,fun he => hn (Prod.ext h he)⟩
  have hPull : EPPAIII.DoubleCover.IsHomogeneousGraph
      ((triangularGraph (Fin 4)).comap t4Equiv) := hGraph.symm ▸ hModel
  have hBack := EPPAIII.TwoGraphs.homogeneous_comap_equiv
    ((triangularGraph (Fin 4)).comap t4Equiv) t4Equiv.symm hPull
  have hBackGraph : ((triangularGraph (Fin 4)).comap t4Equiv).comap
      t4Equiv.symm = triangularGraph (Fin 4) := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    change (triangularGraph (Fin 4)).Adj (t4Equiv (t4Equiv.symm a))
      (t4Equiv (t4Equiv.symm b)) ↔ (triangularGraph (Fin 4)).Adj a b
    simp
  simpa only [hBackGraph] using hBack

/-- All triangular graphs on at most four ground points are homogeneous. -/
theorem triangularGraph_homogeneous_card_le_four {V : Type*}
    [Fintype V] [DecidableEq V] (hV : Fintype.card V ≤ 4) :
    EPPAIII.DoubleCover.IsHomogeneousGraph (triangularGraph V) := by
  by_cases hSmall : Fintype.card V ≤ 3
  · exact triangularGraph_homogeneous_card_le_three hSmall
  have hFour : Fintype.card V = 4 := by omega
  let e := Fintype.equivFinOfCardEq hFour
  let f := triangularTwoSetEquiv e
  have h := EPPAIII.TwoGraphs.homogeneous_comap_equiv
    (triangularGraph (Fin 4)) f t4_homogeneous
  have heq : (triangularGraph (Fin 4)).comap f = triangularGraph V := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    exact (triangularTwoSetEquiv_adj e a b).symm
  simpa only [heq] using h

theorem triangularGraph_eppa_card_le_four {V : Type*}
    [Fintype V] [DecidableEq V] (S : Set (TwoSet V))
    (hV : Fintype.card V ≤ 4) : TriangularSelectionEPPA S := by
  let H := triangularGraph V
  have h : IsEPPAEmbedding H H (Function.Embedding.refl (TwoSet V)) :=
    ⟨fun _ _ => Iff.rfl,triangularGraph_homogeneous_card_le_four hV⟩
  exact eppa_induce_selected H H (Function.Embedding.refl _) h S

end EPPAIII.Primitive

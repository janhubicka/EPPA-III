import EPPAIII.TwoGraphs.TaylorObstacleNecessary
import EPPAIII.EPPA.MinimalObstructions

/-!
# Theorem 9.1, Taylor clause: all selected subsets

The negative direction is the previously checked invariant-fibre argument.
For sufficiency, a selection avoiding the triple is either contained in a
single fibre or extends to a full transversal. No half-order assumption.
-/

namespace EPPAIII.TwoGraphs

open EPPAIII.DoubleCover

/-- A single fibre is an EPPA selection: any permutation of its two side
bits extends by simultaneously permuting the side bits on all fibres. -/
theorem taylor_single_fibre_eppa {V : Type*} (G : SimpleGraph V) (x : V) :
    IsEPPAEmbedding ((taylorPairGraph G).comap
      (fun b : Bool => (b,x))) (taylorPairGraph G)
      (⟨fun b : Bool => (b,x), fun a b h => congrArg Prod.fst h⟩ :
        Bool ↪ Bool × V) := by
  constructor
  · intro a b
    rfl
  · intro D p hp
    refine ⟨Equiv.prodCongr p (Equiv.refl V), ?_, ?_⟩
    · rintro ⟨a,u⟩ ⟨b,v⟩
      change (u ≠ v ∧ (G.Adj u v ↔ a = b)) ↔
        (u ≠ v ∧ (G.Adj u v ↔ p a = p b))
      rw [p.injective.eq_iff]
    · intro b hb
      rfl

/-- The actual induced EPPA subsets of an invariant-fibre Taylor double
with homogeneous two-graph are exactly those avoiding a whole fibre
together with a vertex of a second fibre. -/
theorem taylor_eppa_iff_no_full_fibre_and_third
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hPairs : HasInvariantPairs (taylorPairGraph G))
    (hHomogeneous : IsHomogeneousTwoGraph G)
    (S : Finset (Bool × V)) :
    IsEPPAOnSubset (taylorPairGraph G) S ↔
      ¬ ∃ x y : V, ∃ b : Bool,
        x ≠ y ∧ (false,x) ∈ S ∧ (true,x) ∈ S ∧ (b,y) ∈ S := by
  classical
  refine ⟨taylor_ep_subset_has_no_full_fibre_and_third G hPairs S, ?_⟩
  intro hNo
  let H := taylorPairGraph G
  by_cases hFull : ∃ x : V, (false,x) ∈ S ∧ (true,x) ∈ S
  · obtain ⟨x,hf,ht⟩ := hFull
    have hCoord : ∀ a : {w : Bool × V // w ∈ S}, a.val.2 = x := by
      rintro ⟨⟨b,y⟩,hy⟩
      by_contra hne
      exact hNo ⟨x,y,b,Ne.symm hne,hf,ht,hy⟩
    let f : {w : Bool × V // w ∈ S} ↪ Bool :=
      ⟨fun a => a.val.1, fun a b h => Subtype.ext
        (Prod.ext h ((hCoord a).trans (hCoord b).symm))⟩
    let e : Bool ↪ Bool × V :=
      ⟨fun b => (b,x), fun a b h => congrArg Prod.fst h⟩
    have hModel : IsInducedGraphEmbedding (selectedSubsetGraph H S)
        (H.comap e) f := by
      intro a b
      have ha : e (f a) = a.val := Prod.ext rfl (hCoord a).symm
      have hb : e (f b) = b.val := Prod.ext rfl (hCoord b).symm
      change H.Adj a.val b.val ↔ H.Adj (e (f a)) (e (f b))
      rw [ha,hb]
    have h := eppa_embedding_of_induced_embedding
      (selectedSubsetGraph H S) (H.comap e) H f e hModel
      (taylor_single_fibre_eppa G x)
    -- The composite has the same underlying map as the inclusion.
    have heq : f.trans e = selectedSubsetInclusion S := by
      apply Function.Embedding.ext
      intro a
      exact Prod.ext rfl (hCoord a).symm
    change IsEPPAEmbedding (selectedSubsetGraph H S) H (f.trans e) at h
    rw [heq] at h
    exact h
  · let t : V → Bool := fun x => if (true,x) ∈ S then true else false
    have hSide : ∀ a : {w : Bool × V // w ∈ S}, t a.val.2 = a.val.1 := by
      rintro ⟨⟨b,x⟩,hb⟩
      cases b
      · have hn : (true,x) ∉ S := fun ht => hFull ⟨x,hb,ht⟩
        simp [t,hn]
      · simp [t,hb]
    let f : {w : Bool × V // w ∈ S} ↪ V :=
      ⟨fun a => a.val.2, fun a b h => Subtype.ext
        (Prod.ext ((hSide a).symm.trans ((congrArg t h).trans (hSide b))) h)⟩
    let e := taylorTransversalEmbedding t
    have hEq : ∀ a : {w : Bool × V // w ∈ S}, e (f a) = a.val :=
      fun a => Prod.ext (hSide a) rfl
    have hModel : IsInducedGraphEmbedding (selectedSubsetGraph H S)
        (taylorTransversalGraph G t) f := by
      intro a b
      change H.Adj a.val b.val ↔ H.Adj (e (f a)) (e (f b))
      rw [hEq a,hEq b]
    have h := eppa_embedding_of_induced_embedding
      (selectedSubsetGraph H S) (taylorTransversalGraph G t) H f e hModel
      (homogeneous_two_graph_all_transversals_eppa G hHomogeneous t)
    have heq : f.trans e = selectedSubsetInclusion S := by
      apply Function.Embedding.ext
      intro a
      exact hEq a
    change IsEPPAEmbedding (selectedSubsetGraph H S) H (f.trans e) at h
    rw [heq] at h
    exact h


/-- The full fibre with a third vertex from a different fibre induces
exactly one edge. The natural pair is its distinguished nonedge.
This records the additional literal assertion in Theorem 9.1(1). -/
theorem taylor_full_fibre_triple_edges {V : Type*} (G : SimpleGraph V)
    (x y : V) (b : Bool) (hxy : x ≠ y) :
    ¬ (taylorPairGraph G).Adj (false,x) (true,x) ∧
      ((taylorPairGraph G).Adj (false,x) (b,y) ↔
        ¬ (taylorPairGraph G).Adj (true,x) (b,y)) := by
  constructor
  · exact taylor_mates_not_adj G false x
  · change (x ≠ y ∧ (G.Adj x y ↔ (false : Bool) = b)) ↔
      ¬ (x ≠ y ∧ (G.Adj x y ↔ (true : Bool) = b))
    classical
    cases b <;> simp [hxy]

end EPPAIII.TwoGraphs

import EPPAIII.Primitive.SchlafliObstacleReduction
import Mathlib.Data.Fintype.EquivFin

/-!
# Both abstract Schläfli obstructions force mixed five-cliques

The extension criterion is already structural. For necessity we normalize
an ordered adjacent pair in the two prescribed configurations. The four
remaining vertices in the local calculation belong to the ten common
neighbours of that pair. The second obstruction has a unique cross-profile
after its extendable five-clique is normalized.

The small finite decisions concern only these rooted configurations and
the single cross-profile, not a search over arbitrary selected graphs.
-/

namespace EPPAIII.Primitive

private def rootedPair (i : Fin 10) : Fin 27 :=
  (![12,13,14,15,17,18,19,21,22,24] : Fin 10 → Fin 27) i

private theorem rootedPair_cover : ∀ z : Fin 27,
    schlafliGraph.Adj 5 z → schlafliGraph.Adj 11 z →
      ∃ i : Fin 10, rootedPair i = z := by decide

private def rootedFive (a b c : Fin 27) : Fin 5 → Fin 27 := ![5,11,a,b,c]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem rooted_diamond_check : ∀ a b c d : Fin 10,
    SchlafliFiveClique (rootedFive (rootedPair a) (rootedPair b) (rootedPair c)) →
    SchlafliFiveClique (rootedFive (rootedPair a) (rootedPair b) (rootedPair d)) →
    rootedPair c ≠ rootedPair d →
    ¬ schlafliGraph.Adj (rootedPair c) (rootedPair d) →
    ¬ (SchlafliFiveExtendable (rootedFive (rootedPair a) (rootedPair b) (rootedPair c)) ↔
      SchlafliFiveExtendable (rootedFive (rootedPair a) (rootedPair b) (rootedPair d))) := by
  intro a
  fin_cases a <;> decide

private theorem rooted_five_pair_labels (a b c : Fin 27)
    (h : SchlafliFiveClique (rootedFive a b c)) :
    (∃ i, rootedPair i = a) ∧ (∃ i, rootedPair i = b) ∧ (∃ i, rootedPair i = c) := by
  exact ⟨rootedPair_cover a (h 0 2 (by decide)) (h 1 2 (by decide)),
    rootedPair_cover b (h 0 3 (by decide)) (h 1 3 (by decide)),
    rootedPair_cover c (h 0 4 (by decide)) (h 1 4 (by decide))⟩

/-- A rooted induced diamond of the pair labels gives different
extension bits for its two five-cliques. -/
theorem schlafli_rooted_diamond_mixed (a b c d : Fin 27)
    (hA : SchlafliFiveClique (rootedFive a b c))
    (hB : SchlafliFiveClique (rootedFive a b d))
    (hne : c ≠ d) (hn : ¬ schlafliGraph.Adj c d) :
    ¬ (SchlafliFiveExtendable (rootedFive a b c) ↔
      SchlafliFiveExtendable (rootedFive a b d)) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := rooted_five_pair_labels a b c hA
  obtain ⟨_,_,⟨l,hl⟩⟩ := rooted_five_pair_labels a b d hB
  rw [← hi,← hj,← hk] at hA
  rw [← hi,← hj,← hl] at hB
  rw [← hk,← hl] at hne hn
  rw [← hi,← hj,← hk,← hl]
  exact rooted_diamond_check i j k l hA hB hne hn

/-- Every induced O6, not merely a chosen labelled representative,
violates uniform five-clique extendability. -/
theorem schlafli_O6_not_uniform (S : Set (Fin 27))
    (hO : SchlafliHasO6 S) : ¬ SchlafliUniformFive S := by
  classical
  rintro hUniform
  obtain ⟨T,z,x,hCard,hCli,hT,hz,hNz,hx,hNx,hAdj⟩ := hO
  let U := T.erase x
  have hU : U.card = 4 := by
    change (T.erase x).card = 4
    rw [Finset.card_erase_of_mem hx,hCard] <;> decide
  let e := (Finset.equivFinOfCardEq hU).symm
  let w (i : Fin 4) : S := ⟨(e i).val,hT _ (Finset.mem_erase.mp (e i).property).2⟩
  let a : S := ⟨x,hT x hx⟩
  let b : S := ⟨z,hz⟩
  have hw : Function.Injective w := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z : S => z.val) h
  have hwT (i : Fin 4) : (w i).val ∈ T := (Finset.mem_erase.mp (e i).property).2
  have hwx (i : Fin 4) : (w i).val ≠ x := (Finset.mem_erase.mp (e i).property).1
  have hww (i j : Fin 4) (hne : i ≠ j) : schlafliGraph.Adj (w i).val (w j).val :=
    hCli _ (hwT i) _ (hwT j) (fun h => hne (hw (Subtype.ext h)))
  have hwa (i : Fin 4) : schlafliGraph.Adj (w i).val a.val :=
    hCli _ (hwT i) _ hx (hwx i)
  have hwb (i : Fin 4) : schlafliGraph.Adj (w i).val b.val :=
    (hAdj _ (hwT i) (hwx i)).symm
  let u : Fin 5 → S := ![w 0,w 1,w 2,w 3,a]
  let v : Fin 5 → S := ![w 0,w 1,w 2,w 3,b]
  have hu : SchlafliFiveClique (fun i => (u i).val) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | exact hww _ _ (by decide)
      | exact hwa _
      | exact (hwa _).symm
  have hv : SchlafliFiveClique (fun i => (v i).val) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | exact hww _ _ (by decide)
      | exact hwb _
      | exact (hwb _).symm
  obtain ⟨q,hq,h0,h1⟩ := schlafli_normalize_edge (w 0).val (w 1).val
    (hww 0 1 (by decide))
  let c := q (w 2).val
  let d := q (w 3).val
  let A := q a.val
  let B := q b.val
  have hmU : (fun i : Fin 5 => q (u i).val) = rootedFive c d A := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · rfl
    · rfl
  have hmV : (fun i : Fin 5 => q (v i).val) = rootedFive c d B := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · rfl
    · rfl
  have hu' := (schlafliFiveClique_auto q hq (fun i => (u i).val)).mp hu
  have hv' := (schlafliFiveClique_auto q hq (fun i => (v i).val)).mp hv
  rw [hmU] at hu'
  rw [hmV] at hv'
  have hab : A ≠ B := by
    intro h
    have hEq : x = z := q.injective h
    exact hNz (hEq ▸ hx)
  have hn : ¬ schlafliGraph.Adj A B := fun h => hNx ((hq z x).mpr h.symm)
  have hEU := schlafliFiveExtendable_auto q hq (fun i => (u i).val)
  have hEV := schlafliFiveExtendable_auto q hq (fun i => (v i).val)
  rw [hmU] at hEU
  rw [hmV] at hEV
  exact schlafli_rooted_diamond_mixed c d A B hu' hv' hab hn
    (hEU.symm.trans ((hUniform u v hu hv).trans hEV))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem rooted_X_check : ∀ a b c d : Fin 10,
    SchlafliFiveClique (rootedFive (rootedPair a) (rootedPair b) (rootedPair c)) →
    schlafliGraph.Adj (rootedPair a) (rootedPair d) →
    ¬ schlafliGraph.Adj (rootedPair b) (rootedPair d) →
    ¬ schlafliGraph.Adj (rootedPair c) (rootedPair d) →
    rootedPair b ≠ rootedPair d → rootedPair c ≠ rootedPair d →
    SchlafliFiveExtendable (rootedFive (rootedPair a) (rootedPair b) (rootedPair c)) := by
  intro a
  fin_cases a <;> decide

private theorem rooted_X_extendable (a b c d : Fin 27)
    (hCli : SchlafliFiveClique (rootedFive a b c))
    (hd5 : schlafliGraph.Adj 5 d) (hd11 : schlafliGraph.Adj 11 d)
    (had : schlafliGraph.Adj a d) (hbd : ¬ schlafliGraph.Adj b d)
    (hcd : ¬ schlafliGraph.Adj c d) (hnb : b ≠ d) (hnc : c ≠ d) :
    SchlafliFiveExtendable (rootedFive a b c) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := rooted_five_pair_labels a b c hCli
  obtain ⟨l,hl⟩ := rootedPair_cover d hd5 hd11
  rw [← hi,← hj,← hk] at hCli
  rw [← hi,← hl] at had
  rw [← hj,← hl] at hbd hnb
  rw [← hk,← hl] at hcd hnc
  rw [← hi,← hj,← hk]
  exact rooted_X_check i j k l hCli had hbd hcd hnb hnc

private def canonicalLeft : Fin 5 → Fin 27 := ![0,1,2,3,4]
private def canonicalRight : Fin 5 → Fin 27 := ![6,7,8,11,24]

private theorem canonical_left_clique : SchlafliFiveClique canonicalLeft := by decide
private theorem canonical_left_extendable : SchlafliFiveExtendable canonicalLeft := by decide
private theorem canonical_right_nonextendable : ¬ SchlafliFiveExtendable canonicalRight := by decide

set_option maxHeartbeats 4000000 in
private theorem canonical_cross_unique : ∀ (j : Fin 5) (z : Fin 27),
    (∀ i : Fin 5, canonicalLeft i ≠ z) →
    (∀ i : Fin 5, schlafliGraph.Adj (canonicalLeft i) z ↔
      i.val < 3 ∧ (j = i ∨ j = 4)) →
      z = canonicalRight j := by decide

/-- For every actual induced X, its specified first five-clique is
extendable and the specified second is nonextendable. -/
theorem schlafli_X_mixed (u v : Fin 5 → Fin 27)
    (hu : SchlafliFiveClique u) (hv : SchlafliFiveClique v)
    (hDisj : ∀ i j, u i ≠ v j)
    (hCross : ∀ i j, schlafliGraph.Adj (u i) (v j) ↔
      i.val < 3 ∧ (j = i ∨ j = 4)) :
    SchlafliFiveExtendable u ∧ ¬ SchlafliFiveExtendable v := by
  obtain ⟨q,hq,h0,h1⟩ := schlafli_normalize_edge (u 0) (u 1) (hu 0 1 (by decide))
  have hmU : (fun i : Fin 5 => q (u i)) = rootedFive (q (u 2)) (q (u 3)) (q (u 4)) := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · rfl
    · rfl
  have hCli := (schlafliFiveClique_auto q hq u).mp hu
  rw [hmU] at hCli
  have hYes (i : Fin 5) (h : i.val < 3) :
      schlafliGraph.Adj (q (u i)) (q (v 4)) :=
    (hq _ _).mp ((hCross i 4).mpr ⟨h,Or.inr rfl⟩)
  have hNo (i : Fin 5) (h : ¬ i.val < 3) :
      ¬ schlafliGraph.Adj (q (u i)) (q (v 4)) :=
    fun ha => h (((hCross i 4).mp ((hq _ _).mpr ha)).1)
  have hd5 := hYes 0 (by decide)
  have hd11 := hYes 1 (by decide)
  rw [h0] at hd5
  rw [h1] at hd11
  have he := rooted_X_extendable _ _ _ _ hCli hd5 hd11
    (hYes 2 (by decide)) (hNo 3 (by decide)) (hNo 4 (by decide))
    (q.injective.ne (hDisj 3 4)) (q.injective.ne (hDisj 4 4))
  have hU := schlafliFiveExtendable_auto q hq u
  rw [hmU] at hU
  have hExt := hU.mpr he
  refine ⟨hExt,?_⟩
  obtain ⟨r,hr,hMap⟩ := schlafli_map_extendable_five u canonicalLeft hu
    canonical_left_clique hExt canonical_left_extendable
  have hV (j : Fin 5) : r (v j) = canonicalRight j := by
    apply canonical_cross_unique
    · intro i
      rw [← hMap i]
      exact r.injective.ne (hDisj i j)
    · intro i
      rw [← hMap i,← hr (u i) (v j)]
      exact hCross i j
  intro hExtV
  have h := (schlafliFiveExtendable_auto r hr v).mp hExtV
  have hEq : (fun i => r (v i)) = canonicalRight := funext hV
  rw [hEq] at h
  exact canonical_right_nonextendable h

theorem schlafli_X_not_uniform (S : Set (Fin 27))
    (hX : SchlafliHasX S) : ¬ SchlafliUniformFive S := by
  intro hUniform
  obtain ⟨u,v,hu,hv,hU,hV,hDisj,hCross⟩ := hX
  let a : Fin 5 → S := fun i => ⟨u i,hu i⟩
  let b : Fin 5 → S := fun i => ⟨v i,hv i⟩
  obtain ⟨hYes,hNo⟩ := schlafli_X_mixed u v hU hV hDisj hCross
  exact hNo ((hUniform a b hU hV).mp hYes)

/-- The full Schläfli clause of Theorem 9.1: EPPA on an arbitrary
actual induced subset iff both abstract induced obstructions are absent. -/
theorem schlafli_eppa_iff_no_O6_X (S : Set (Fin 27)) :
    IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) ↔
      ¬ SchlafliHasO6 S ∧ ¬ SchlafliHasX S := by
  constructor
  · intro h
    have hU := schlafli_uniformFive_of_eppa S h
    exact ⟨fun hO => schlafli_O6_not_uniform S hO hU,
      fun hX => schlafli_X_not_uniform S hX hU⟩
  · rintro ⟨hO,hX⟩
    exact schlafli_eppa_of_no_O6_X S hO hX

end EPPAIII.Primitive

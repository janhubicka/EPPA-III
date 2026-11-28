import EPPAIII.Primitive.ClebschFourProfile

/-!
# The exact Clebsch obstacle criterion

The proof follows the standalone note. In the rooted coordinate model a
nonextendable independent four-set is a triangle of two-element labels.
A permutation of the five connection coordinates puts it into the
canonical plane {0,3,5,6}. An outside vertex with exactly one neighbour
in that plane creates the forbidden edge plus three isolated points.
The remaining eight vertices form the crown graph.

The finite decisions below are only local coordinate identities (rooted
tuples, a single canonical plane and its cosets), not a search over
selected graphs, partial automorphisms, or ambient automorphism groups.
-/

namespace EPPAIII.Primitive

private theorem independentTuple (a b c d : Fin 16)
    (h : ClebschIndependentFour a b c d) :
    Function.Injective (![a,b,c,d] : Fin 4 → Fin 16) ∧
      ∀ i j : Fin 4, ¬ clebschGraph.Adj
        ((![a,b,c,d] : Fin 4 → Fin 16) i)
        ((![a,b,c,d] : Fin 4 → Fin 16) j) := by
  rcases h with ⟨hba,hca,hda,hbc,hbd,hcd,hab',hac',had',hbc',hbd',hcd'⟩
  have hba' : ¬ clebschGraph.Adj b a := fun h => hab' h.symm
  have hca' : ¬ clebschGraph.Adj c a := fun h => hac' h.symm
  have hda' : ¬ clebschGraph.Adj d a := fun h => had' h.symm
  have hcb' : ¬ clebschGraph.Adj c b := fun h => hbc' h.symm
  have hdb' : ¬ clebschGraph.Adj d b := fun h => hbd' h.symm
  have hdc' : ¬ clebschGraph.Adj d c := fun h => hcd' h.symm
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> grind
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all

private theorem commonTuple_iff (a b c d : Fin 16) :
    (∃ x, ∀ i : Fin 4, clebschGraph.Adj x ((![a,b,c,d] : Fin 4 → Fin 16) i)) ↔
      ClebschCommonFour a b c d := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,hx 0,hx 1,hx 2,hx 3⟩
  · rintro ⟨x,ha,hb,hc,hd⟩
    refine ⟨x,?_⟩
    intro i
    fin_cases i <;> assumption

private theorem clebsch_mixedFour_not_eppa (S : Set (Fin 16))
    (a b c d e f g h : S)
    (hA : ClebschIndependentFour a.val b.val c.val d.val)
    (hB : ClebschIndependentFour e.val f.val g.val h.val)
    (hNo : ¬ ClebschCommonFour a.val b.val c.val d.val)
    (hYes : ClebschCommonFour e.val f.val g.val h.val) :
    ¬ IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S) := by
  let u : Fin 4 → Fin 16 := ![a.val,b.val,c.val,d.val]
  let v : Fin 4 → Fin 16 := ![e.val,f.val,g.val,h.val]
  obtain ⟨hu,huAdj⟩ := independentTuple _ _ _ _ hA
  obtain ⟨hv,hvAdj⟩ := independentTuple _ _ _ _ hB
  refine not_eppa_of_tuple_common_neighbour clebschGraph S u v ?_ ?_ hu hv ?_ ?_ ?_
  · intro i
    fin_cases i <;> first | exact a.property | exact b.property | exact c.property | exact d.property
  · intro i
    fin_cases i <;> first | exact e.property | exact f.property | exact g.property | exact h.property
  · intro i j
    exact ⟨fun h => (huAdj i j h).elim,fun h => (hvAdj i j h).elim⟩
  · exact fun h => hNo ((commonTuple_iff _ _ _ _).mp h)
  · exact (commonTuple_iff _ _ _ _).mpr hYes

/-- Necessity of the four-point invariant: two independent four-tuples
of different ambient common-neighbour status cannot be interchanged. -/
theorem clebsch_uniformFour_of_eppa (S : Set (Fin 16))
    (hEppa : IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S)) : ClebschUniformFour S := by
  intro a b c d e f g h hA hB
  constructor
  · intro hYes
    by_contra hNo
    exact clebsch_mixedFour_not_eppa S e f g h a b c d hB hA hNo hYes hEppa
  · intro hYes
    by_contra hNo
    exact clebsch_mixedFour_not_eppa S a b c d e f g h hA hB hNo hYes hEppa

theorem clebsch_eppa_iff_uniformFour (S : Set (Fin 16)) :
    IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S) ↔ ClebschUniformFour S :=
  ⟨clebsch_uniformFour_of_eppa S,clebsch_eppa_of_uniformFour S⟩

/-- The forbidden induced graph: a single edge and three isolates. -/
def ClebschHasEdgeThreeIsolates (S : Set (Fin 16)) : Prop :=
  ∃ a b c d e : S, clebschGraph.Adj a.val b.val ∧
    ClebschIndependentFour a.val c.val d.val e.val ∧
    ClebschIndependentFour b.val c.val d.val e.val

private theorem clebschLift_zero (p : Equiv.Perm (Fin 5)) :
    clebschLift p 0 = 0 := by
  apply clebschLabel_injective
  have h : clebschLabel (0 : Fin 16) = ∅ := by decide
  rw [clebschLift_label,h,Finset.map_empty]

private theorem rooted_neighbour_label :
    ∀ a : Fin 16, clebschGraph.Adj 0 a →
      ∃ i : Fin 5, clebschLabel a = {i} := by decide

/-- Explicit normalization of an ordered edge using a translation and
one permutation of the connection vectors. -/
theorem clebsch_normalize_edge (a b : Fin 16) (hab : clebschGraph.Adj a b) :
    ∃ q : Equiv.Perm (Fin 16), IsGraphAutomorphism clebschGraph q ∧
      q a = 0 ∧ q b = 1 := by
  let t := clebschTranslate a
  have ht : IsGraphAutomorphism clebschGraph t := clebschTranslate_auto a
  have hta : t a = 0 := clebschTranslate_self a
  have hb := (ht a b).mp hab
  rw [hta] at hb
  obtain ⟨i,hi⟩ := rooted_neighbour_label (t b) hb
  let p := Equiv.swap i (0 : Fin 5)
  have hpi : p i = 0 := by simp [p]
  have hl : clebschLabel (1 : Fin 16) = {0} := by decide
  refine ⟨t.trans (clebschLift p),fun x y =>
    (ht x y).trans (clebschLift_auto p (t x) (t y)), ?_,?_⟩
  · change clebschLift p (t a) = 0
    rw [hta,clebschLift_zero]
  · change clebschLift p (t b) = 1
    apply clebschLabel_injective
    rw [clebschLift_label,hi,hl]
    simp [hpi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem rooted_edge_mixed_status :
    ∀ c d e : Fin 16, ClebschIndependentFour 0 c d e →
      ClebschIndependentFour 1 c d e →
        ¬ (ClebschCommonFour 0 c d e ↔ ClebschCommonFour 1 c d e) := by
  decide

theorem clebsch_no_edgeThreeIsolates_of_uniformFour (S : Set (Fin 16))
    (hUniform : ClebschUniformFour S) : ¬ ClebschHasEdgeThreeIsolates S := by
  rintro ⟨a,b,c,d,e,hab,hA,hB⟩
  obtain ⟨q,hq,hqa,hqb⟩ := clebsch_normalize_edge _ _ hab
  have hA' := (clebschIndependentFour_auto q hq _ _ _ _).mp hA
  have hB' := (clebschIndependentFour_auto q hq _ _ _ _).mp hB
  rw [hqa] at hA'
  rw [hqb] at hB'
  have hC := clebschCommonFour_auto q hq a.val c.val d.val e.val
  have hD := clebschCommonFour_auto q hq b.val c.val d.val e.val
  rw [hqa] at hC
  rw [hqb] at hD
  exact rooted_edge_mixed_status _ _ _ hA' hB'
    (hC.symm.trans ((hUniform a c d e b c d e hA hB).trans hD))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem rooted_noncommon_triangle :
    ∀ a b c : Fin 16, ClebschIndependentFour 0 a b c →
      ¬ ClebschCommonFour 0 a b c →
        ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          clebschLabel a = {i,j} ∧ clebschLabel b = {i,k} ∧
          clebschLabel c = {j,k} := by
  decide

/-- Normalization of the independent four-set of the no-common-neighbour
type. Its three nonzero labels are a triangle on three coordinates. -/
theorem clebsch_normalize_noncommonFour (a b c d : Fin 16)
    (hInd : ClebschIndependentFour a b c d)
    (hNo : ¬ ClebschCommonFour a b c d) :
    ∃ q : Equiv.Perm (Fin 16), IsGraphAutomorphism clebschGraph q ∧
      q a = 0 ∧ q b = 3 ∧ q c = 5 ∧ q d = 6 := by
  classical
  let t := clebschTranslate a
  have ht : IsGraphAutomorphism clebschGraph t := clebschTranslate_auto a
  have hta : t a = 0 := clebschTranslate_self a
  have hRoot := (clebschIndependentFour_auto t ht a b c d).mp hInd
  have hCommon := clebschCommonFour_auto t ht a b c d
  rw [hta] at hRoot hCommon
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ :=
    rooted_noncommon_triangle _ _ _ hRoot (fun h => hNo (hCommon.mpr h))
  let u : Fin 3 → Fin 5 := ![i,j,k]
  let v : Fin 3 → Fin 5 := ![0,1,2]
  have hu : Function.Injective u := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [u] <;> grind
  have hv : Function.Injective v := by
    have h : Function.Injective (![0,1,2] : Fin 3 → Fin 5) := by decide
    exact h
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair u v hu hv
  have hpi : p i = 0 := hp 0
  have hpj : p j = 1 := hp 1
  have hpk : p k = 2 := hp 2
  have h3 : clebschLabel (3 : Fin 16) = {0,1} := by decide
  have h5 : clebschLabel (5 : Fin 16) = {0,2} := by decide
  have h6 : clebschLabel (6 : Fin 16) = {1,2} := by decide
  refine ⟨t.trans (clebschLift p),fun x y =>
    (ht x y).trans (clebschLift_auto p (t x) (t y)), ?_,?_ ,?_ ,?_⟩
  · change clebschLift p (t a) = 0
    rw [hta,clebschLift_zero]
  · change clebschLift p (t b) = 3
    apply clebschLabel_injective
    rw [clebschLift_label,hi,h3]
    simp [hpi,hpj]
  · change clebschLift p (t c) = 5
    apply clebschLabel_injective
    rw [clebschLift_label,hj,h5]
    simp [hpi,hpk]
  · change clebschLift p (t d) = 6
    apply clebschLabel_injective
    rw [clebschLift_label,hk,h6]
    simp [hpj,hpk]

private def clebschPlane : Fin 4 → Fin 16 := ![0,3,5,6]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem outside_cube_yields_obstacle :
    ∀ x : Fin 16, 8 ≤ x.val →
      ∃ a b c d : Fin 4, clebschGraph.Adj x (clebschPlane a) ∧
        ClebschIndependentFour x (clebschPlane b) (clebschPlane c) (clebschPlane d) ∧
        ClebschIndependentFour (clebschPlane a) (clebschPlane b)
          (clebschPlane c) (clebschPlane d) := by decide

private theorem translate_preserves_cube :
    ∀ a b : Fin 16, a.val < 8 → b.val < 8 →
      (clebschTranslate a b).val < 8 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem rooted_cube_no_common :
    ∀ b c d : Fin 16, b.val < 8 → c.val < 8 → d.val < 8 →
      ClebschIndependentFour 0 b c d → ¬ ClebschCommonFour 0 b c d := by
  decide

private theorem cube_no_common (a b c d : Fin 16)
    (ha : a.val < 8) (hb : b.val < 8) (hc : c.val < 8) (hd : d.val < 8)
    (hInd : ClebschIndependentFour a b c d) : ¬ ClebschCommonFour a b c d := by
  let t := clebschTranslate a
  have ht : IsGraphAutomorphism clebschGraph t := clebschTranslate_auto a
  have hta : t a = 0 := clebschTranslate_self a
  have h := (clebschIndependentFour_auto t ht _ _ _ _).mp hInd
  have hC := clebschCommonFour_auto t ht a b c d
  rw [hta] at h hC
  exact fun hc' => rooted_cube_no_common _ _ _
    (translate_preserves_cube a b ha hb) (translate_preserves_cube a c ha hc)
    (translate_preserves_cube a d ha hd) h (hC.mp hc')

/-- If a selection avoids the forbidden graph, the presence of a
no-common-neighbour independent four-set forces all such four-sets
to have that same type. Normalize the first four-set and confine
the selection to the canonical eight-vertex crown. -/
theorem clebsch_uniformFour_of_no_edgeThreeIsolates (S : Set (Fin 16))
    (hAvoid : ¬ ClebschHasEdgeThreeIsolates S) : ClebschUniformFour S := by
  classical
  by_cases hBad : ∃ a b c d : S, ClebschIndependentFour a.val b.val c.val d.val ∧
      ¬ ClebschCommonFour a.val b.val c.val d.val
  · obtain ⟨a,b,c,d,hInd,hNo⟩ := hBad
    obtain ⟨q,hq,hqa,hqb,hqc,hqd⟩ := clebsch_normalize_noncommonFour _ _ _ _ hInd hNo
    have hPlane (i : Fin 4) : ∃ z : S, q z.val = clebschPlane i := by
      fin_cases i
      · exact ⟨a,hqa⟩
      · exact ⟨b,hqb⟩
      · exact ⟨c,hqc⟩
      · exact ⟨d,hqd⟩
    have hCube (z : S) : (q z.val).val < 8 := by
      by_contra hn
      obtain ⟨i,j,k,l,he,hF,hG⟩ :=
        outside_cube_yields_obstacle (q z.val) (by omega)
      obtain ⟨u,hu⟩ := hPlane i
      obtain ⟨v,hv⟩ := hPlane j
      obtain ⟨w,hw⟩ := hPlane k
      obtain ⟨r,hr⟩ := hPlane l
      apply hAvoid
      refine ⟨z,u,v,w,r,?_ ,?_ ,?_⟩
      · apply (hq z.val u.val).mpr
        rw [hu]
        exact he
      · apply (clebschIndependentFour_auto q hq _ _ _ _).mpr
        rw [hv,hw,hr]
        exact hF
      · apply (clebschIndependentFour_auto q hq _ _ _ _).mpr
        rw [hu,hv,hw,hr]
        exact hG
    have hAll (u v w r : S) (h : ClebschIndependentFour u.val v.val w.val r.val) :
        ¬ ClebschCommonFour u.val v.val w.val r.val := by
      intro hCommon
      exact cube_no_common _ _ _ _ (hCube u) (hCube v) (hCube w) (hCube r)
        ((clebschIndependentFour_auto q hq _ _ _ _).mp h)
        ((clebschCommonFour_auto q hq _ _ _ _).mp hCommon)
    intro u v w r u' v' w' r' hA hB
    exact ⟨fun h => (hAll u v w r hA h).elim,fun h => (hAll u' v' w' r' hB h).elim⟩
  · intro a b c d e f g h hA hB
    have hC : ClebschCommonFour a.val b.val c.val d.val := by
      by_contra hn
      exact hBad ⟨a,b,c,d,hA,hn⟩
    have hD : ClebschCommonFour e.val f.val g.val h.val := by
      by_contra hn
      exact hBad ⟨e,f,g,h,hB,hn⟩
    exact ⟨fun _ => hD,fun _ => hC⟩

/-- The complete Clebsch clause of Theorem 9.1, at every selection size
and for every actual induced embedding in the canonical model. -/
theorem clebsch_eppa_iff_no_edgeThreeIsolates (S : Set (Fin 16)) :
    IsEPPAEmbedding (clebschGraph.induce S) clebschGraph
      (Function.Embedding.subtype S) ↔ ¬ ClebschHasEdgeThreeIsolates S :=
  (clebsch_eppa_iff_uniformFour S).trans
    ⟨clebsch_no_edgeThreeIsolates_of_uniformFour S,
      clebsch_uniformFour_of_no_edgeThreeIsolates S⟩

end EPPAIII.Primitive

import EPPAIII.Primitive.SchlafliNormalization

/-!
# Arbitrary partial-map extension in the Schläfli graph

For an independent map, normalize an ordered nonedge and use the unique
third point nonadjacent to both anchors. Otherwise normalize an ordered
edge and apply the rooted intersection-profile extension theorem.
The only additional hypothesis is uniform extendability of selected
five-cliques. The resulting equivalence concerns every actual selection.
-/

namespace EPPAIII.Primitive

private theorem auto_comp (p q : Equiv.Perm (Fin 27))
    (hp : IsGraphAutomorphism schlafliGraph p)
    (hq : IsGraphAutomorphism schlafliGraph q) :
    IsGraphAutomorphism schlafliGraph (p.trans q) :=
  fun a b => (hp a b).trans (hq (p a) (p b))

private theorem auto_inv (p : Equiv.Perm (Fin 27))
    (hp : IsGraphAutomorphism schlafliGraph p) :
    IsGraphAutomorphism schlafliGraph p.symm := by
  intro a b
  simpa only [Equiv.apply_symm_apply] using (hp (p.symm a) (p.symm b)).symm

private theorem rooted_nonadj_signed : ∀ a : Fin 27,
    a ≠ 5 → ¬ schlafliGraph.Adj 5 a →
      ∃ i : Fin 5, ∃ b : Bool, schlafliLocalLabel a = schlafliSignedLabel i b := by decide

theorem schlafliLiftPerm_fixes_anchor (p : Equiv.Perm (Fin 5)) :
    schlafliLiftPerm p 5 = 5 := by
  apply schlafliLocalLabel_injective
  rw [schlafliLiftPerm_label]
  have h : schlafliLocalLabel (5 : Fin 27) = none := by decide
  rw [h]
  rfl

/-- Move any nonneighbour of the root, other than the root itself,
to the false signed label at coordinate zero, fixing the root. -/
theorem schlafli_normalize_root_nonedge (a : Fin 27)
    (ha : a ≠ 5) (hn : ¬ schlafliGraph.Adj 5 a) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      q 5 = 5 ∧ q a = 6 := by
  obtain ⟨i,b,h⟩ := rooted_nonadj_signed a ha hn
  let p : Equiv.Perm (Fin 5) := Equiv.swap i 0
  have hp : p i = 0 := by simp [p]
  let F : Finset (Fin 5) := if b then {0,1} else ∅
  have hF : F.card % 2 = 0 := by cases b <;> simp [F]
  have hFlip : Bool.xor b (decide ((0 : Fin 5) ∈ F)) = false := by
    cases b <;> simp [F,Bool.xor]
  have hSix : schlafliLocalLabel (6 : Fin 27) = schlafliSignedLabel 0 false := by decide
  refine ⟨(schlafliLiftPerm p).trans (schlafliLiftShift F hF),
    auto_comp _ _ (schlafliLiftPerm_auto p) (schlafliLiftShift_auto F hF),?_,?_⟩
  · change schlafliLiftShift F hF (schlafliLiftPerm p 5) = 5
    rw [schlafliLiftPerm_fixes_anchor,schlafliLiftShift_fixes_anchor]
  · change schlafliLiftShift F hF (schlafliLiftPerm p a) = 6
    apply schlafliLocalLabel_injective
    rw [schlafliLiftShift_label,schlafliLiftPerm_label,h]
    change schlafliShiftLabel F (schlafliSignedLabel (p i) b) = schlafliLocalLabel 6
    rw [hp,hSix]
    change schlafliSignedLabel 0 (Bool.xor b (decide ((0 : Fin 5) ∈ F))) =
      schlafliSignedLabel 0 false
    rw [hFlip]

theorem schlafli_normalize_nonedge (a b : Fin 27) (hne : a ≠ b)
    (hn : ¬ schlafliGraph.Adj a b) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      q a = 5 ∧ q b = 6 := by
  obtain ⟨p,hp,ha⟩ := schlafli_normalize_vertex a
  have hne' : p b ≠ 5 := by
    intro h
    exact hne (p.injective (ha.trans h.symm))
  have hn' : ¬ schlafliGraph.Adj 5 (p b) := by
    intro h
    apply hn
    apply (hp a b).mpr
    rwa [ha]
  obtain ⟨q,hq,hq5,hqb⟩ := schlafli_normalize_root_nonedge (p b) hne' hn'
  refine ⟨p.trans q,auto_comp p q hp hq,?_,hqb⟩
  change q (p a) = 5
  rw [ha,hq5]

private theorem rooted_nonedge_unique_third : ∀ z : Fin 27,
    z ≠ 5 → z ≠ 6 → ¬ schlafliGraph.Adj 5 z →
      ¬ schlafliGraph.Adj 6 z → z = 16 := by decide

/-- Every correspondence of independent families extends. The only
possible size of an independent family with more than two points is
three, and normalization of the first two determines the third. -/
theorem schlafli_independent_extension {I : Type*}
    (u v : I → Fin 27) (hu : Function.Injective u) (hv : Function.Injective v)
    (hU : ∀ i j, ¬ schlafliGraph.Adj (u i) (u j))
    (hV : ∀ i j, ¬ schlafliGraph.Adj (v i) (v j)) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      ∀ i, q (u i) = v i := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    by_cases hJ : ∃ j : I, j ≠ i
    · obtain ⟨j,hji⟩ := hJ
      obtain ⟨p,hp,hpi,hpj⟩ := schlafli_normalize_nonedge (u i) (u j)
        (fun h => hji (hu h).symm) (hU i j)
      obtain ⟨r,hr,hri,hrj⟩ := schlafli_normalize_nonedge (v i) (v j)
        (fun h => hji (hv h).symm) (hV i j)
      refine ⟨p.trans r.symm,auto_comp p r.symm hp (auto_inv r hr),?_⟩
      intro k
      change r.symm (p (u k)) = v k
      apply r.injective
      rw [r.apply_symm_apply]
      by_cases hki : k = i
      · subst k
        rw [hpi,hri]
      by_cases hkj : k = j
      · subst k
        rw [hpj,hrj]
      have hPu5 : p (u k) ≠ 5 := fun h => hki (hu (p.injective (h.trans hpi.symm)))
      have hPu6 : p (u k) ≠ 6 := fun h => hkj (hu (p.injective (h.trans hpj.symm)))
      have hRv5 : r (v k) ≠ 5 := fun h => hki (hv (r.injective (h.trans hri.symm)))
      have hRv6 : r (v k) ≠ 6 := fun h => hkj (hv (r.injective (h.trans hrj.symm)))
      have hP5 : ¬ schlafliGraph.Adj 5 (p (u k)) := by
        rw [← hpi,← hp (u i) (u k)]
        exact hU i k
      have hP6 : ¬ schlafliGraph.Adj 6 (p (u k)) := by
        rw [← hpj,← hp (u j) (u k)]
        exact hU j k
      have hR5 : ¬ schlafliGraph.Adj 5 (r (v k)) := by
        rw [← hri,← hr (v i) (v k)]
        exact hV i k
      have hR6 : ¬ schlafliGraph.Adj 6 (r (v k)) := by
        rw [← hrj,← hr (v j) (v k)]
        exact hV j k
      exact (rooted_nonedge_unique_third _ hPu5 hPu6 hP5 hP6).trans
        (rooted_nonedge_unique_third _ hRv5 hRv6 hR5 hR6).symm
    · obtain ⟨p,hp,hpi⟩ := schlafli_normalize_vertex (u i)
      obtain ⟨r,hr,hri⟩ := schlafli_normalize_vertex (v i)
      refine ⟨p.trans r.symm,auto_comp p r.symm hp (auto_inv r hr),?_⟩
      intro j
      have hji : j = i := by
        by_contra h
        exact hJ ⟨j,h⟩
      subst j
      change r.symm (p (u i)) = v i
      apply r.injective
      rw [r.apply_symm_apply,hpi,hri]
  · exact ⟨Equiv.refl _,fun _ _ => Iff.rfl,fun i => (hI ⟨i⟩).elim⟩

/-- The positive direction of the uniform-five-clique characterization
for all actual selected subgraphs of the Schläfli graph. -/
theorem schlafli_eppa_of_uniformFive (S : Set (Fin 27))
    (hUniform : SchlafliUniformFive S) :
    IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) := by
  classical
  refine ⟨fun _ _ => Iff.rfl,?_⟩
  intro D p hp
  let u0 (i : D) : Fin 27 := i.val.val
  let v0 (i : D) : Fin 27 := (p i.val).val
  have hu0 : Function.Injective u0 := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hv0 : Function.Injective v0 := fun _ _ h => Subtype.ext (p.injective (Subtype.ext h))
  have hAdj0 (i j : D) : schlafliGraph.Adj (u0 i) (u0 j) ↔
      schlafliGraph.Adj (v0 i) (v0 j) :=
    hp i.val j.val i.property j.property
  by_cases hEdge : ∃ x y : D, schlafliGraph.Adj (u0 x) (u0 y)
  · obtain ⟨x,y,hxy⟩ := hEdge
    obtain ⟨t,ht,ht5,ht11⟩ := schlafli_normalize_edge (u0 x) (u0 y) hxy
    obtain ⟨r,hr,hr5,hr11⟩ := schlafli_normalize_edge (v0 x) (v0 y) ((hAdj0 x y).mp hxy)
    let u (i : D) : Fin 27 := t (u0 i)
    let v (i : D) : Fin 27 := r (v0 i)
    have hu : Function.Injective u := t.injective.comp hu0
    have hv : Function.Injective v := r.injective.comp hv0
    have hux : u x = 5 := ht5
    have huy : u y = 11 := ht11
    have hvx : v x = 5 := hr5
    have hvy : v y = 11 := hr11
    have h5 (i : D) : u i = 5 ↔ v i = 5 := by
      constructor
      · intro h
        have hi : i = x := hu (h.trans hux.symm)
        rw [hi,hvx]
      · intro h
        have hi : i = x := hv (h.trans hvx.symm)
        rw [hi,hux]
    have h11 (i : D) : u i = 11 ↔ v i = 11 := by
      constructor
      · intro h
        have hi : i = y := hu (h.trans huy.symm)
        rw [hi,hvy]
      · intro h
        have hi : i = y := hv (h.trans hvy.symm)
        rw [hi,huy]
    have hAdj (i j : D) : schlafliGraph.Adj (u i) (u j) ↔
        schlafliGraph.Adj (v i) (v j) :=
      (ht _ _).symm.trans ((hAdj0 i j).trans (hr _ _))
    have hAdj5 (i : D) : schlafliGraph.Adj 5 (u i) ↔ schlafliGraph.Adj 5 (v i) := by
      simpa only [hux,hvx] using hAdj x i
    have hAdj11 (i : D) : schlafliGraph.Adj 11 (u i) ↔ schlafliGraph.Adj 11 (v i) := by
      simpa only [huy,hvy] using hAdj y i
    have hKind (i : D) : schlafliRootKind (u i) = schlafliRootKind (v i) := by
      rw [schlafliRootKind_formula (u i),schlafliRootKind_formula (v i)]
      simp only [h5 i,h11 i,hAdj5 i,hAdj11 i]
    have hFive (i j k : D) (h : SchlafliRootTriangle (u i) (u j) (u k)) :
        SchlafliFiveExtendable (![5,11,u i,u j,u k]) ↔
          SchlafliFiveExtendable (![5,11,v i,v j,v k]) := by
      let w : Fin 5 → S := ![x.val,y.val,i.val,j.val,k.val]
      let w' : Fin 5 → S := fun l => p (w l)
      have hMapA : (fun l : Fin 5 => t (w l).val) = ![5,11,u i,u j,u k] := by
        funext l
        fin_cases l
        · exact ht5
        · exact ht11
        · rfl
        · rfl
        · rfl
      have hMapB : (fun l : Fin 5 => r (w' l).val) = ![5,11,v i,v j,v k] := by
        funext l
        fin_cases l
        · exact hr5
        · exact hr11
        · rfl
        · rfl
        · rfl
      have hTriB : SchlafliRootTriangle (v i) (v j) (v k) := by
        simpa only [SchlafliRootTriangle,hKind i,hKind j,hKind k,
          hAdj i j,hAdj i k,hAdj j k] using h
      have hCliqueA := (schlafliRootTriangle_iff_fiveClique _ _ _).mp h
      have hCliqueB := (schlafliRootTriangle_iff_fiveClique _ _ _).mp hTriB
      have hA := schlafliFiveClique_auto t ht (fun l => (w l).val)
      have hB := schlafliFiveClique_auto r hr (fun l => (w' l).val)
      rw [hMapA] at hA
      rw [hMapB] at hB
      have hC := schlafliFiveExtendable_auto t ht (fun l => (w l).val)
      have hD := schlafliFiveExtendable_auto r hr (fun l => (w' l).val)
      rw [hMapA] at hC
      rw [hMapB] at hD
      exact hC.symm.trans ((hUniform w w' (hA.mpr hCliqueA) (hB.mpr hCliqueB)).trans hD)
    obtain ⟨q,hq,_,_,hMap⟩ := schlafli_rooted_extension u v hu hv h5 h11 hAdj5 hAdj11 hAdj hFive
    refine ⟨(t.trans q).trans r.symm,
      auto_comp _ _ (auto_comp t q ht hq) (auto_inv r hr),?_⟩
    intro z hz
    have h := hMap ⟨z,hz⟩
    change r.symm (q (t z.val)) = (p z).val
    change q (t z.val) = r (p z).val at h
    rw [h,r.symm_apply_apply]
  · have hU (i j : D) : ¬ schlafliGraph.Adj (u0 i) (u0 j) := fun h => hEdge ⟨i,j,h⟩
    have hV (i j : D) : ¬ schlafliGraph.Adj (v0 i) (v0 j) :=
      fun h => hU i j ((hAdj0 i j).mpr h)
    obtain ⟨q,hq,hMap⟩ := schlafli_independent_extension u0 v0 hu0 hv0 hU hV
    exact ⟨q,hq,fun z hz => hMap ⟨z,hz⟩⟩

/-- Uniform ambient extendability of the five-cliques is exactly EPPA. -/
theorem schlafli_eppa_iff_uniformFive (S : Set (Fin 27)) :
    IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) ↔ SchlafliUniformFive S :=
  ⟨schlafli_uniformFive_of_eppa S,schlafli_eppa_of_uniformFive S⟩

end EPPAIII.Primitive

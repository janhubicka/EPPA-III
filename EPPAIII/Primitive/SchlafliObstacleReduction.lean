import EPPAIII.Primitive.SchlafliUniformFive
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Reduction of mixed Schläfli five-cliques to the two obstacles

Normalize an extendable five-clique to the first five vertices of a
double-six. An outside vertex adjacent to exactly four of these already
gives O6. On the remaining 22 vertices, a nonextendable five-clique
either gives O6 with another vertex of the distinguished five-clique,
or is one of ten labelled configurations of the second obstruction X.

The extension theorem and normalization are structural. The local
double-six case analysis is checked using a covered increasing-clique
search (272 five-cliques, not all selected graphs of the host).
The two converse implications are kept separate.
-/

namespace EPPAIII.Primitive

private theorem obstAutoComp (p q : Equiv.Perm (Fin 27))
    (hp : IsGraphAutomorphism schlafliGraph p)
    (hq : IsGraphAutomorphism schlafliGraph q) :
    IsGraphAutomorphism schlafliGraph (p.trans q) :=
  fun a b => (hp a b).trans (hq (p a) (p b))

private theorem obstAutoInv (p : Equiv.Perm (Fin 27))
    (hp : IsGraphAutomorphism schlafliGraph p) :
    IsGraphAutomorphism schlafliGraph p.symm := by
  intro a b
  simpa only [Equiv.apply_symm_apply] using (hp (p.symm a) (p.symm b)).symm

/-- Any ordered extendable five-clique can be sent to any other.
This follows from the rooted extension theorem, not a group search. -/
theorem schlafli_map_extendable_five (u v : Fin 5 → Fin 27)
    (hu : SchlafliFiveClique u) (hv : SchlafliFiveClique v)
    (he : SchlafliFiveExtendable u) (hf : SchlafliFiveExtendable v) :
    ∃ q : Equiv.Perm (Fin 27), IsGraphAutomorphism schlafliGraph q ∧
      ∀ i, q (u i) = v i := by
  classical
  obtain ⟨t,ht,ht0,ht1⟩ := schlafli_normalize_edge (u 0) (u 1) (hu 0 1 (by decide))
  obtain ⟨r,hr,hr0,hr1⟩ := schlafli_normalize_edge (v 0) (v 1) (hv 0 1 (by decide))
  let a (i : Fin 5) := t (u i)
  let b (i : Fin 5) := r (v i)
  have ha : Function.Injective a := t.injective.comp (schlafliFiveClique_injective u hu)
  have hb : Function.Injective b := r.injective.comp (schlafliFiveClique_injective v hv)
  have ha0 : a 0 = 5 := ht0
  have ha1 : a 1 = 11 := ht1
  have hb0 : b 0 = 5 := hr0
  have hb1 : b 1 = 11 := hr1
  have h5 (i : Fin 5) : a i = 5 ↔ b i = 5 := by
    constructor
    · intro h
      have hi : i = 0 := ha (h.trans ha0.symm)
      rw [hi,hb0]
    · intro h
      have hi : i = 0 := hb (h.trans hb0.symm)
      rw [hi,ha0]
  have h11 (i : Fin 5) : a i = 11 ↔ b i = 11 := by
    constructor
    · intro h
      have hi : i = 1 := ha (h.trans ha1.symm)
      rw [hi,hb1]
    · intro h
      have hi : i = 1 := hb (h.trans hb1.symm)
      rw [hi,ha1]
  have hAdj (i j : Fin 5) : schlafliGraph.Adj (a i) (a j) ↔
      schlafliGraph.Adj (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp
    · exact ⟨fun _ => (hr _ _).mp (hv i j hij),
        fun _ => (ht _ _).mp (hu i j hij)⟩
  have hAdj5 (i : Fin 5) : schlafliGraph.Adj 5 (a i) ↔
      schlafliGraph.Adj 5 (b i) := by
    simpa only [ha0,hb0] using hAdj 0 i
  have hAdj11 (i : Fin 5) : schlafliGraph.Adj 11 (a i) ↔
      schlafliGraph.Adj 11 (b i) := by
    simpa only [ha1,hb1] using hAdj 1 i
  have heA : SchlafliFiveExtendable a := (schlafliFiveExtendable_auto t ht u).mp he
  have heB : SchlafliFiveExtendable b := (schlafliFiveExtendable_auto r hr v).mp hf
  obtain ⟨za,hza⟩ := heA
  obtain ⟨zb,hzb⟩ := heB
  have hFive (i j k : Fin 5) (_ : SchlafliRootTriangle (a i) (a j) (a k)) :
      SchlafliFiveExtendable (![5,11,a i,a j,a k]) ↔
        SchlafliFiveExtendable (![5,11,b i,b j,b k]) := by
    have hA : SchlafliFiveExtendable (![5,11,a i,a j,a k]) := by
      refine ⟨za,?_⟩
      intro l
      fin_cases l
      · change schlafliGraph.Adj za 5
        simpa only [ha0] using hza 0
      · change schlafliGraph.Adj za 11
        simpa only [ha1] using hza 1
      · exact hza i
      · exact hza j
      · exact hza k
    have hB : SchlafliFiveExtendable (![5,11,b i,b j,b k]) := by
      refine ⟨zb,?_⟩
      intro l
      fin_cases l
      · change schlafliGraph.Adj zb 5
        simpa only [hb0] using hzb 0
      · change schlafliGraph.Adj zb 11
        simpa only [hb1] using hzb 1
      · exact hzb i
      · exact hzb j
      · exact hzb k
    exact ⟨fun _ => hB,fun _ => hA⟩
  obtain ⟨q,hq,_,_,hm⟩ := schlafli_rooted_extension a b ha hb h5 h11 hAdj5 hAdj11 hAdj hFive
  refine ⟨(t.trans q).trans r.symm,
    obstAutoComp _ _ (obstAutoComp t q ht hq) (obstAutoInv r hr),?_⟩
  intro i
  change r.symm (q (a i)) = v i
  rw [hm i]
  exact r.symm_apply_apply (v i)

def SchlafliCliqueSet (T : Finset (Fin 27)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → schlafliGraph.Adj a b

instance (T : Finset (Fin 27)) : Decidable (SchlafliCliqueSet T) := by
  unfold SchlafliCliqueSet
  infer_instance

def SchlafliSetExtendable (T : Finset (Fin 27)) : Prop :=
  ∃ z : Fin 27, ∀ a ∈ T, schlafliGraph.Adj z a

instance (T : Finset (Fin 27)) : Decidable (SchlafliSetExtendable T) := by
  unfold SchlafliSetExtendable
  infer_instance

def SchlafliAlmostSix (T : Finset (Fin 27)) (z x : Fin 27) : Prop :=
  z ∉ T ∧ x ∈ T ∧ ¬ schlafliGraph.Adj z x ∧
    ∀ a ∈ T, a ≠ x → schlafliGraph.Adj z a

instance (T : Finset (Fin 27)) (z x : Fin 27) : Decidable (SchlafliAlmostSix T z x) := by
  unfold SchlafliAlmostSix
  infer_instance

/-- Exact induced K6 minus one edge: a five-clique and one new vertex
adjacent to all but one of its members. -/
def SchlafliHasO6 (S : Set (Fin 27)) : Prop :=
  ∃ (T : Finset (Fin 27)) (z x : Fin 27),
    T.card = 5 ∧ SchlafliCliqueSet T ∧ (∀ a ∈ T, a ∈ S) ∧ z ∈ S ∧
      SchlafliAlmostSix T z x

/-- The ten-point abstract graph X from the standalone note: two
disjoint five-cliques with exactly the six specified cross edges. -/
def SchlafliHasX (S : Set (Fin 27)) : Prop :=
  ∃ u v : Fin 5 → Fin 27,
    (∀ i, u i ∈ S) ∧ (∀ i, v i ∈ S) ∧
      SchlafliFiveClique u ∧ SchlafliFiveClique v ∧
      (∀ i j, u i ≠ v j) ∧
      ∀ i j, schlafliGraph.Adj (u i) (v j) ↔ i.val < 3 ∧ (j = i ∨ j = 4)

/-- Both forbidden induced patterns transport along any ambient
automorphism that sends the first selection into the second. -/
theorem schlafli_O6_map {S R : Set (Fin 27)} (q : Equiv.Perm (Fin 27))
    (hq : IsGraphAutomorphism schlafliGraph q) (hm : ∀ z ∈ S, q z ∈ R)
    (h : SchlafliHasO6 S) : SchlafliHasO6 R := by
  obtain ⟨T,z,x,hCard,hCli,hT,hz,hNo,hx,hNx,hAdj⟩ := h
  refine ⟨T.map q.toEmbedding,q z,q x,by simpa using hCard,?_,?_,hm z hz,?_,?_,?_,?_⟩
  · intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp hb
    exact (hq a' b').mp (hCli a' ha' b' hb' (fun h => hab (congrArg q h)))
  · intro a ha
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    exact hm a' (hT a' ha')
  · intro hz'
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hz'
    have he' : a = z := q.injective he
    exact hNo (he' ▸ ha)
  · exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  · exact fun h => hNx ((hq z x).mpr h)
  · intro a ha hne
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    exact (hq z a').mp (hAdj a' ha' (fun h => hne (congrArg q h)))

theorem schlafli_X_map {S R : Set (Fin 27)} (q : Equiv.Perm (Fin 27))
    (hq : IsGraphAutomorphism schlafliGraph q) (hm : ∀ z ∈ S, q z ∈ R)
    (h : SchlafliHasX S) : SchlafliHasX R := by
  obtain ⟨u,v,hu,hv,hU,hV,hDisj,hCross⟩ := h
  exact ⟨fun i => q (u i),fun i => q (v i),
    fun i => hm _ (hu i),fun i => hm _ (hv i),
    (schlafliFiveClique_auto q hq u).mp hU,
    (schlafliFiveClique_auto q hq v).mp hV,
    fun i j h => hDisj i j (q.injective h),
    fun i j => (hq (u i) (v j)).symm.trans (hCross i j)⟩

private def distinguishedFive : Finset (Fin 27) := {0,1,2,3,4}
private def distinguishedTuple : Fin 5 → Fin 27 := ![0,1,2,3,4]
private def allowedVertex (x : Fin 27) : Prop :=
  x ∉ ({16,20,23,25,26} : Finset (Fin 27))

instance (x : Fin 27) : Decidable (allowedVertex x) := by
  unfold allowedVertex
  infer_instance

private theorem distinguished_card : distinguishedFive.card = 5 := by decide
private theorem distinguished_clique : SchlafliCliqueSet distinguishedFive := by decide
private theorem distinguished_tuple_clique : SchlafliFiveClique distinguishedTuple := by decide
private theorem distinguished_tuple_ext : SchlafliFiveExtendable distinguishedTuple := by decide

private theorem distinguished_member : ∀ x : Fin 27, x ∈ distinguishedFive →
    ∃ i : Fin 5, distinguishedTuple i = x := by decide

private theorem excluded_makes_O6 : ∀ z : Fin 27, ¬ allowedVertex z →
    ∃ x : Fin 27, SchlafliAlmostSix distinguishedFive z x := by decide

/-- A compact computational presentation of the same adjacency
relation. Each row stores its 27 neighbours as a bit mask. The finite
identity relating it to the actual graph is checked once in the kernel,
instead of repeatedly unfolding the double-six model during the local
clique computation. -/
private def localAdjMask (a : Fin 27) : Nat :=
  (![134086782,132243645,119394619,81506871,45577263,24049695,134090625,132247362,119398084,81509832,45579216,24049632,2092860,14933690,52805046,88701870,110163870,16531065,54156661,89561965,110040925,63335667,95070955,108209883,107792871,95765975,64586703] : Fin 27 → Nat) a

private def localFastAdj (a b : Fin 27) : Prop :=
  (localAdjMask a).testBit b.val = true

private instance (a b : Fin 27) : Decidable (localFastAdj a b) := by
  unfold localFastAdj
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem localFastAdj_iff : ∀ a b : Fin 27,
    localFastAdj a b ↔ schlafliGraph.Adj a b := by decide

private def localChildren (T : Finset (Fin 27)) : List (Finset (Fin 27)) :=
  ((List.finRange 27).filter fun z =>
    decide (allowedVertex z ∧ ∀ a ∈ T, a < z ∧ localFastAdj z a)).map
      (fun z => insert z T)

/-- Increasing clique enumeration for the normalized double-six
calculation. No subgraph EPPA search is involved. -/
private def localCliques : ℕ → List (Finset (Fin 27))
  | 0 => [∅]
  | n + 1 => (localCliques n).flatMap localChildren

/-- Coverage of the local enumeration follows by erasing the maximum.
This proof does not use a finite decision about completeness. -/
private theorem localCliques_complete (n : ℕ) (T : Finset (Fin 27))
    (hc : T.card = n) (hT : SchlafliCliqueSet T)
    (hAllowed : ∀ z ∈ T, allowedVertex z) : T ∈ localCliques n := by
  induction n generalizing T with
  | zero =>
    have h : T = ∅ := Finset.card_eq_zero.mp hc
    simp [h,localCliques]
  | succ n ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let z := T.max' hne
    have hz : z ∈ T := T.max'_mem hne
    let U := T.erase z
    have hU : U.card = n := by
      change (T.erase z).card = n
      rw [Finset.card_erase_of_mem hz,hc]
      omega
    have hUs : U ⊆ T := Finset.erase_subset _ _
    have huCli : SchlafliCliqueSet U := fun a ha b hb hn =>
      hT a (hUs ha) b (hUs hb) hn
    have hPrev := ih U hU huCli (fun a ha => hAllowed a (hUs ha))
    rw [localCliques]
    apply List.mem_flatMap.mpr
    refine ⟨U,hPrev,?_⟩
    unfold localChildren
    apply List.mem_map.mpr
    refine ⟨z,?_,Finset.insert_erase hz⟩
    apply List.mem_filter.mpr
    refine ⟨by simp,decide_eq_true ?_⟩
    refine ⟨hAllowed z hz,?_⟩
    intro a ha
    have hlt : a < z := T.lt_max'_of_mem_erase_max' hne ha
    exact ⟨hlt,(localFastAdj_iff z a).mpr (hT z hz a (hUs ha) hlt.ne.symm)⟩

private def xLeft : Fin 10 → Fin 5 → Fin 27 :=
![![2,3,4,0,1],
    ![1,3,4,0,2],
    ![1,2,4,0,3],
    ![1,2,3,0,4],
    ![0,3,4,1,2],
    ![0,2,4,1,3],
    ![0,2,3,1,4],
    ![0,1,4,2,3],
    ![0,1,3,2,4],
    ![0,1,2,3,4]]

private def xRight : Fin 10 → Fin 5 → Fin 27 :=
![![8,9,10,11,12],
    ![7,9,10,11,13],
    ![7,8,10,11,14],
    ![7,8,9,11,15],
    ![6,9,10,11,17],
    ![6,8,10,11,18],
    ![6,8,9,11,19],
    ![6,7,10,11,21],
    ![6,7,9,11,22],
    ![6,7,8,11,24]]

private def xRightSet (i : Fin 10) : Finset (Fin 27) :=
  Finset.univ.image (xRight i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem x_pattern_check : ∀ k : Fin 10,
    (∀ i, xLeft k i ∈ distinguishedFive) ∧
    SchlafliFiveClique (xLeft k) ∧ SchlafliFiveClique (xRight k) ∧
    (∀ i j, xLeft k i ≠ xRight k j) ∧
    ∀ i j, schlafliGraph.Adj (xLeft k i) (xRight k j) ↔
      i.val < 3 ∧ (j = i ∨ j = 4) := by decide

private def LocalMixedOutcome (T : Finset (Fin 27)) : Prop :=
  SchlafliSetExtendable T ∨
    (∃ z : Fin 27, z ∈ distinguishedFive ∧ ∃ x : Fin 27, SchlafliAlmostSix T z x) ∨
      ∃ k : Fin 10, T = xRightSet k

instance (T : Finset (Fin 27)) : Decidable (LocalMixedOutcome T) := by
  unfold LocalMixedOutcome
  infer_instance

/-- The finite decision is computed on the compact adjacency
table, and transferred to the actual graph via its checked identity. -/
private def FastLocalMixedOutcome (T : Finset (Fin 27)) : Prop :=
  (∃ z : Fin 27, ∀ a ∈ T, localFastAdj z a) ∨
    (∃ z ∈ distinguishedFive, ∃ x ∈ T,
      z ∉ T ∧ ¬ localFastAdj z x ∧
      ∀ a ∈ T, a ≠ x → localFastAdj z a) ∨
    ∃ k : Fin 10, T = xRightSet k

private instance (T : Finset (Fin 27)) : Decidable (FastLocalMixedOutcome T) := by
  unfold FastLocalMixedOutcome
  infer_instance

private theorem fastLocalMixedOutcome_sound (T : Finset (Fin 27))
    (h : FastLocalMixedOutcome T) : LocalMixedOutcome T := by
  rcases h with ⟨z,hz⟩ | ⟨z,hz,x,hx,hn,hNx,hAdj⟩ | hX
  · exact Or.inl ⟨z,fun a ha => (localFastAdj_iff z a).mp (hz a ha)⟩
  · exact Or.inr (Or.inl ⟨z,hz,x,hn,hx,
      fun h => hNx ((localFastAdj_iff z x).mpr h),
      fun a ha hne => (localFastAdj_iff z a).mp (hAdj a ha hne)⟩)
  · exact Or.inr (Or.inr hX)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem local_mixed_check :
    (localCliques 5).all (fun T => decide (FastLocalMixedOutcome T)) = true := by decide

private theorem local_mixed_outcome (T : Finset (Fin 27))
    (hc : T.card = 5) (hCli : SchlafliCliqueSet T)
    (hAllowed : ∀ z ∈ T, allowedVertex z) : LocalMixedOutcome T :=
  fastLocalMixedOutcome_sound T
    (of_decide_eq_true ((List.all_eq_true.mp local_mixed_check) T
      (localCliques_complete 5 T hc hCli hAllowed)))

/-- Once the first five-clique has been normalized, the second one
forces one of the exact abstract induced patterns. -/
theorem schlafli_normalized_mixed_forces_obstacle (S : Set (Fin 27))
    (hA : ∀ z ∈ distinguishedFive, z ∈ S)
    (T : Finset (Fin 27)) (hc : T.card = 5) (hCli : SchlafliCliqueSet T)
    (hT : ∀ z ∈ T, z ∈ S) (hNo : ¬ SchlafliSetExtendable T) :
    SchlafliHasO6 S ∨ SchlafliHasX S := by
  classical
  by_cases hAll : ∀ z ∈ T, allowedVertex z
  · rcases local_mixed_outcome T hc hCli hAll with hExt | hO | hX
    · exact (hNo hExt).elim
    · obtain ⟨z,hz,x,hx⟩ := hO
      exact Or.inl ⟨T,z,x,hc,hCli,hT,hA z hz,hx⟩
    · obtain ⟨k,hk⟩ := hX
      obtain ⟨hLeft,hC1,hC2,hDisj,hCross⟩ := x_pattern_check k
      refine Or.inr ⟨xLeft k,xRight k,fun i => hA _ (hLeft i),?_,hC1,hC2,hDisj,hCross⟩
      intro i
      apply hT
      rw [hk]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · push_neg at hAll
    obtain ⟨z,hz,hn⟩ := hAll
    obtain ⟨x,hx⟩ := excluded_makes_O6 z hn
    exact Or.inl ⟨distinguishedFive,z,x,distinguished_card,distinguished_clique,hA,hT z hz,hx⟩

/-- The global mixed-five-clique obstruction reduction. The selected
vertices in both patterns are transported back through the actual
normalization automorphism. -/
theorem schlafli_mixed_five_forces_obstacle (S : Set (Fin 27)) (u v : Fin 5 → S)
    (hu : SchlafliFiveClique (fun i => (u i).val))
    (hv : SchlafliFiveClique (fun i => (v i).val))
    (he : SchlafliFiveExtendable (fun i => (u i).val))
    (hn : ¬ SchlafliFiveExtendable (fun i => (v i).val)) :
    SchlafliHasO6 S ∨ SchlafliHasX S := by
  classical
  obtain ⟨q,hq,hMap⟩ := schlafli_map_extendable_five (fun i => (u i).val)
    distinguishedTuple hu distinguished_tuple_clique he distinguished_tuple_ext
  let R : Set (Fin 27) := {z | q.symm z ∈ S}
  have hA (z : Fin 27) (hz : z ∈ distinguishedFive) : z ∈ R := by
    obtain ⟨i,hi⟩ := distinguished_member z hz
    change q.symm z ∈ S
    rw [← hi,← hMap i,q.symm_apply_apply]
    exact (u i).property
  let f : Fin 5 → Fin 27 := fun i => q (v i).val
  let T : Finset (Fin 27) := Finset.univ.image f
  have hf : Function.Injective f := q.injective.comp
    (schlafliFiveClique_injective _ hv)
  have hc : T.card = 5 := by
    change (Finset.univ.image f).card = 5
    rw [Finset.card_image_of_injective _ hf]
    decide
  have hCli : SchlafliCliqueSet T := by
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact (hq _ _).mp (hv i j (fun h => hab (congrArg f h)))
  have hT (z : Fin 27) (hz : z ∈ T) : z ∈ R := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    change q.symm (q (v i).val) ∈ S
    rw [q.symm_apply_apply]
    exact (v i).property
  have hNo : ¬ SchlafliSetExtendable T := by
    rintro ⟨z,hz⟩
    apply hn
    apply (schlafliFiveExtendable_auto q hq (fun i => (v i).val)).mpr
    exact ⟨z,fun i => hz (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  rcases schlafli_normalized_mixed_forces_obstacle R hA T hc hCli hT hNo with hO | hX
  · exact Or.inl (schlafli_O6_map q.symm (obstAutoInv q hq) (fun _ hz => hz) hO)
  · exact Or.inr (schlafli_X_map q.symm (obstAutoInv q hq) (fun _ hz => hz) hX)

/-- Avoiding the two exact induced patterns suffices for EPPA,
for an arbitrary actual induced selection in Schläfli. -/
theorem schlafli_eppa_of_no_O6_X (S : Set (Fin 27))
    (hO : ¬ SchlafliHasO6 S) (hX : ¬ SchlafliHasX S) :
    IsEPPAEmbedding (schlafliGraph.induce S) schlafliGraph
      (Function.Embedding.subtype S) := by
  classical
  apply schlafli_eppa_of_uniformFive S
  intro u v hu hv
  constructor
  · intro he
    by_contra hn
    exact (schlafli_mixed_five_forces_obstacle S u v hu hv he hn).elim hO hX
  · intro he
    by_contra hn
    exact (schlafli_mixed_five_forces_obstacle S v u hv hu he hn).elim hO hX

end EPPAIII.Primitive

import EPPAIII.Primitive.TriangularUniformFocus
import Mathlib.Tactic

/-!
# Literal induced obstructions for triangular graphs

A diamond consists of two triangles sharing an edge, whose remaining
vertices are distinct and nonadjacent. A root triangle and a three-edge
star form the other forbidden induced graph precisely when their
underlying supports are disjoint.

The translation from the uniform-focus theorem to the two printed
obstructions is purely combinatorial, uniformly in the ambient order.
-/

namespace EPPAIII.Primitive

/-- An induced diamond O4 in the actual selected subgraph. -/
def TriangularHasDiamond {V : Type*} (S : Set (TwoSet V)) : Prop :=
  ∃ a b c d : S,
    (triangularGraph V).Adj a.val b.val ∧
    (triangularGraph V).Adj a.val c.val ∧
    (triangularGraph V).Adj b.val c.val ∧
    (triangularGraph V).Adj a.val d.val ∧
    (triangularGraph V).Adj b.val d.val ∧
    c ≠ d ∧ ¬ (triangularGraph V).Adj c.val d.val

/-- A root triangle and a star of three selected edges with disjoint
underlying supports. This is the mixed-focus induced 2K3 in the paper. -/
def TriangularHasMixedTwoTriangles {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) : Prop :=
  ∃ (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    triangularPair a b hab ∈ S ∧ triangularPair a c hac ∈ S ∧
    triangularPair b c hbc ∈ S ∧
    ∃ (x : V) (u v w : S),
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      x ∈ u.val.val ∧ x ∈ v.val.val ∧ x ∈ w.val.val ∧
      ∀ t : V, t = a ∨ t = b ∨ t = c →
        t ∉ u.val.val ∧ t ∉ v.val.val ∧ t ∉ w.val.val

private theorem pair_mem_iff {V : Type*} [DecidableEq V]
    {x y t : V} (h : x ≠ y) :
    t ∈ (triangularPair x y h).val ↔ t = x ∨ t = y := by
  simp [triangularPair]

private theorem pair_comm {V : Type*} [DecidableEq V]
    {x y : V} (h : x ≠ y) :
    triangularPair x y h = triangularPair y x h.symm := by
  apply Subtype.ext
  ext t
  simp [triangularPair,or_comm]

private theorem pair_ne_from_extra {V : Type*} [DecidableEq V]
    {a b : TwoSet V} {t : V} (ha : t ∈ a.val) (hb : t ∉ b.val) : a ≠ b :=
  fun h => hb (h ▸ ha)

/-- An additional edge with one endpoint in the root triangle and the
other outside it produces a literal induced diamond. -/
theorem triangular_extra_edge_gives_diamond {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) {x y z t : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : x ≠ t) (hyt : y ≠ t) (hzt : z ≠ t)
    (hA : triangularPair x y hxy ∈ S)
    (hB : triangularPair x z hxz ∈ S)
    (hC : triangularPair y z hyz ∈ S)
    (hD : triangularPair x t hxt ∈ S) : TriangularHasDiamond S := by
  let a : S := ⟨triangularPair x y hxy,hA⟩
  let b : S := ⟨triangularPair x z hxz,hB⟩
  let c : S := ⟨triangularPair y z hyz,hC⟩
  let d : S := ⟨triangularPair x t hxt,hD⟩
  obtain ⟨hab,hac,hbc⟩ := root_pairs_adjacent hxy hxz hyz
  have htD : t ∈ d.val.val := by simp [d,triangularPair]
  have htA : t ∉ a.val.val := by simp [a,triangularPair,hxt.symm,hyt.symm]
  have htB : t ∉ b.val.val := by simp [b,triangularPair,hxt.symm,hzt.symm]
  have htC : t ∉ c.val.val := by simp [c,triangularPair,hyt.symm,hzt.symm]
  have had : (triangularGraph V).Adj a.val d.val :=
    ⟨(pair_ne_from_extra htD htA).symm,x,by simp [a,triangularPair],by simp [d,triangularPair]⟩
  have hbd : (triangularGraph V).Adj b.val d.val :=
    ⟨(pair_ne_from_extra htD htB).symm,x,by simp [b,triangularPair],by simp [d,triangularPair]⟩
  have hcd : c ≠ d := fun h =>
    pair_ne_from_extra htD htC (congrArg Subtype.val h.symm)
  refine ⟨a,b,c,d,hab,hac,hbc,had,hbd,hcd,?_⟩
  rintro ⟨_,q,hqc,hqd⟩
  have h1 : q = y ∨ q = z := (pair_mem_iff hyz).mp hqc
  have h2 : q = x ∨ q = t := (pair_mem_iff hxt).mp hqd
  rcases h1 with rfl | rfl <;> rcases h2 with h | h
  · exact hxy h.symm
  · exact hyt h
  · exact hxz h.symm
  · exact hzt h

/-- In a diamond-free selection, an edge incident with a vertex
of a selected root triangle must be one of the two triangle edges
through that vertex. -/
private theorem incident_of_no_diamond {V : Type*} [DecidableEq V]
    {S : Set (TwoSet V)} (hNo : ¬ TriangularHasDiamond S)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hA : triangularPair x y hxy ∈ S)
    (hB : triangularPair x z hxz ∈ S)
    (hC : triangularPair y z hyz ∈ S)
    (e : S) (hx : x ∈ e.val.val) :
    e.val = triangularPair x y hxy ∨ e.val = triangularPair x z hxz := by
  obtain ⟨t,hxt,he⟩ := exists_triangularPair_of_mem hx
  by_cases hty : t = y
  · subst t
    exact Or.inl he
  by_cases htz : t = z
  · subst t
    exact Or.inr he
  exact (hNo (triangular_extra_edge_gives_diamond S hxy hxz hyz
    hxt (fun h => hty h.symm) (fun h => htz h.symm) hA hB hC (he ▸ e.property))).elim

private theorem no_three_incident {V : Type*} [DecidableEq V]
    {S : Set (TwoSet V)} {a b : TwoSet V}
    (u v w : S) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u.val = a ∨ u.val = b)
    (hv : v.val = a ∨ v.val = b)
    (hw : w.val = a ∨ w.val = b) : False := by
  have huv' : u.val ≠ v.val := fun h => huv (Subtype.ext h)
  have huw' : u.val ≠ w.val := fun h => huw (Subtype.ext h)
  have hvw' : v.val ≠ w.val := fun h => hvw (Subtype.ext h)
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;> grind

private theorem edge_avoids_root_vertex {V : Type*} [DecidableEq V]
    {S : Set (TwoSet V)} (hNo : ¬ TriangularHasDiamond S)
    {x y z p : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hA : triangularPair x y hxy ∈ S)
    (hB : triangularPair x z hxz ∈ S)
    (hC : triangularPair y z hyz ∈ S)
    (hpX : p ≠ x) (hpY : p ≠ y) (hpZ : p ≠ z)
    (e : S) (hp : p ∈ e.val.val) : x ∉ e.val.val := by
  intro hx
  rcases incident_of_no_diamond hNo hxy hxz hyz hA hB hC e hx with he | he
  · have h := (pair_mem_iff hxy).mp (he ▸ hp)
    exact h.elim hpX hpY
  · have h := (pair_mem_iff hxz).mp (he ▸ hp)
    exact h.elim hpX hpZ

/-- If both focus types occur and there is no induced diamond, their
supports must be disjoint. In particular they induce the mixed 2K3. -/
theorem triangular_mixed_focus_of_no_diamond {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) (hNo : ¬ TriangularHasDiamond S)
    (hTri : ¬ TriangleFreeEdges S) (hStar : TriangularHasStar S) :
    TriangularHasMixedTwoTriangles S := by
  classical
  have hRoot : ∃ (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      triangularPair a b hab ∈ S ∧ triangularPair a c hac ∈ S ∧
        triangularPair b c hbc ∈ S := by
    by_contra hn
    apply hTri
    intro a b c hab hac hbc hA hB hC
    exact hn ⟨a,b,c,hab,hac,hbc,hA,hB,hC⟩
  obtain ⟨a,b,c,hab,hac,hbc,hA,hB,hC⟩ := hRoot
  obtain ⟨p,u,v,w,huv,huw,hvw,hpu,hpv,hpw⟩ := hStar
  have hBA : triangularPair b a hab.symm ∈ S := pair_comm hab ▸ hA
  have hCA : triangularPair c a hac.symm ∈ S := pair_comm hac ▸ hB
  have hCB : triangularPair c b hbc.symm ∈ S := pair_comm hbc ▸ hC
  have hpa : p ≠ a := by
    rintro rfl
    exact no_three_incident u v w huv huw hvw
      (incident_of_no_diamond hNo hab hac hbc hA hB hC u hpu)
      (incident_of_no_diamond hNo hab hac hbc hA hB hC v hpv)
      (incident_of_no_diamond hNo hab hac hbc hA hB hC w hpw)
  have hpb : p ≠ b := by
    rintro rfl
    exact no_three_incident u v w huv huw hvw
      (incident_of_no_diamond hNo hab.symm hbc hac hBA hC hB u hpu)
      (incident_of_no_diamond hNo hab.symm hbc hac hBA hC hB v hpv)
      (incident_of_no_diamond hNo hab.symm hbc hac hBA hC hB w hpw)
  have hpc : p ≠ c := by
    rintro rfl
    exact no_three_incident u v w huv huw hvw
      (incident_of_no_diamond hNo hac.symm hbc.symm hab hCA hCB hA u hpu)
      (incident_of_no_diamond hNo hac.symm hbc.symm hab hCA hCB hA v hpv)
      (incident_of_no_diamond hNo hac.symm hbc.symm hab hCA hCB hA w hpw)
  refine ⟨a,b,c,hab,hac,hbc,hA,hB,hC,p,u,v,w,huv,huw,hvw,hpu,hpv,hpw,?_⟩
  intro t ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨edge_avoids_root_vertex hNo hab hac hbc hA hB hC hpa hpb hpc u hpu,
      edge_avoids_root_vertex hNo hab hac hbc hA hB hC hpa hpb hpc v hpv,
      edge_avoids_root_vertex hNo hab hac hbc hA hB hC hpa hpb hpc w hpw⟩
  · exact ⟨edge_avoids_root_vertex hNo hab.symm hbc hac hBA hC hB hpb hpa hpc u hpu,
      edge_avoids_root_vertex hNo hab.symm hbc hac hBA hC hB hpb hpa hpc v hpv,
      edge_avoids_root_vertex hNo hab.symm hbc hac hBA hC hB hpb hpa hpc w hpw⟩
  · exact ⟨edge_avoids_root_vertex hNo hac.symm hbc.symm hab hCA hCB hA hpc hpa hpb u hpu,
      edge_avoids_root_vertex hNo hac.symm hbc.symm hab hCA hCB hA hpc hpa hpb v hpv,
      edge_avoids_root_vertex hNo hac.symm hbc.symm hab hCA hCB hA hpc hpa hpb w hpw⟩

private theorem closing_edge {V : Type*} [DecidableEq V]
    {a b e : TwoSet V} {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : a = triangularPair x y hxy) (hb : b = triangularPair x z hxz)
    (hae : (triangularGraph V).Adj a e) (hbe : (triangularGraph V).Adj b e)
    (hx : x ∉ e.val) : e = triangularPair y z hyz := by
  obtain ⟨_,s,hsa,hse⟩ := hae
  obtain ⟨_,t,htb,hte⟩ := hbe
  have hs : s = x ∨ s = y := (pair_mem_iff hxy).mp (ha ▸ hsa)
  have ht : t = x ∨ t = z := (pair_mem_iff hxz).mp (hb ▸ htb)
  have hy : y ∈ e.val := by
    rcases hs with h | h
    · exact (hx (h ▸ hse)).elim
    · exact h ▸ hse
  have hz : z ∈ e.val := by
    rcases ht with h | h
    · exact (hx (h ▸ hte)).elim
    · exact h ▸ hte
  exact triangularPair_of_mem hy hz hyz

/-- A diamond has precisely the two different focus types: the
triangles through its shared edge cannot both be stars and cannot
both be root triangles. -/
theorem triangular_diamond_mixed_focus {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) (h : TriangularHasDiamond S) :
    ¬ TriangleFreeEdges S ∧ TriangularHasStar S := by
  classical
  obtain ⟨a,b,c,d,hab,hac,hbc,had,hbd,hcd,hN⟩ := h
  obtain ⟨hab',x,hxa,hxb⟩ := hab
  obtain ⟨y,hxy,ha⟩ := exists_triangularPair_of_mem hxa
  obtain ⟨z,hxz,hb⟩ := exists_triangularPair_of_mem hxb
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hab' (ha.trans hb.symm)
  have hA : triangularPair x y hxy ∈ S := ha ▸ a.property
  have hB : triangularPair x z hxz ∈ S := hb ▸ b.property
  have hncd : c.val ≠ d.val := fun h => hcd (Subtype.ext h)
  have hCloseC (hn : x ∉ c.val.val) : c.val = triangularPair y z hyz :=
    closing_edge hxy hxz hyz ha hb hac hbc hn
  have hCloseD (hn : x ∉ d.val.val) : d.val = triangularPair y z hyz :=
    closing_edge hxy hxz hyz ha hb had hbd hn
  by_cases hxc : x ∈ c.val.val
  · have hxd : x ∉ d.val.val := fun h => hN ⟨hncd,x,hxc,h⟩
    have hC : triangularPair y z hyz ∈ S := hCloseD hxd ▸ d.property
    exact ⟨fun h => h hxy hxz hyz hA hB hC,
      ⟨x,a,b,c,fun h => hab' (congrArg Subtype.val h),
        fun h => hac.1 (congrArg Subtype.val h),
        fun h => hbc.1 (congrArg Subtype.val h),hxa,hxb,hxc⟩⟩
  · have hxd : x ∈ d.val.val := by
      by_contra hn
      exact hncd ((hCloseC hxc).trans (hCloseD hn).symm)
    have hC : triangularPair y z hyz ∈ S := hCloseC hxc ▸ c.property
    exact ⟨fun h => h hxy hxz hyz hA hB hC,
      ⟨x,a,b,d,fun h => hab' (congrArg Subtype.val h),
        fun h => had.1 (congrArg Subtype.val h),
        fun h => hbd.1 (congrArg Subtype.val h),hxa,hxb,hxd⟩⟩

theorem triangular_mixedTwoTriangles_mixed_focus {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) (h : TriangularHasMixedTwoTriangles S) :
    ¬ TriangleFreeEdges S ∧ TriangularHasStar S := by
  obtain ⟨a,b,c,hab,hac,hbc,hA,hB,hC,p,u,v,w,huv,huw,hvw,hpu,hpv,hpw,_⟩ := h
  exact ⟨fun h => h hab hac hbc hA hB hC,⟨p,u,v,w,huv,huw,hvw,hpu,hpv,hpw⟩⟩

theorem triangular_uniform_focus_iff_no_obstacles {V : Type*} [DecidableEq V]
    (S : Set (TwoSet V)) :
    (TriangleFreeEdges S ∨ ¬ TriangularHasStar S) ↔
      ¬ TriangularHasDiamond S ∧ ¬ TriangularHasMixedTwoTriangles S := by
  classical
  constructor
  · intro h
    constructor
    · intro hD
      obtain ⟨hT,hS⟩ := triangular_diamond_mixed_focus S hD
      exact h.elim hT (fun hn => hn hS)
    · intro hM
      obtain ⟨hT,hS⟩ := triangular_mixedTwoTriangles_mixed_focus S hM
      exact h.elim hT (fun hn => hn hS)
  · rintro ⟨hD,hM⟩
    by_cases hT : TriangleFreeEdges S
    · exact Or.inl hT
    · exact Or.inr (fun hS => hM (triangular_mixed_focus_of_no_diamond S hD hT hS))

/-- Literal item 2 of Theorem 9.1 for every n >= 5. -/
theorem triangularGraph_eppa_iff_no_diamond_mixedTriangles {V : Type*}
    [Fintype V] [DecidableEq V] (S : Set (TwoSet V)) [Fintype S]
    (hV : 5 ≤ Fintype.card V) :
    TriangularSelectionEPPA S ↔
      ¬ TriangularHasDiamond S ∧ ¬ TriangularHasMixedTwoTriangles S :=
  (triangularGraph_eppa_iff_uniform_focus S hV).trans
    (triangular_uniform_focus_iff_no_obstacles S)

end EPPAIII.Primitive

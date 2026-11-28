import EPPAIII.Primitive.NamedTaylorObstacleCertificates
import Mathlib.Data.Fintype.Powerset

/-!
# Identifying the two Taylor doubles with the named graphs

The icosahedron is represented by its two poles and two cyclic rings.
Johnson J(6,3) has the three-element subsets of Fin 6 as vertices,
with two vertices adjacent when they intersect in two points.
Explicit bijections identify the actual Taylor fibres with antipodal
pairs and complementary triples. Only the finite model-identification
tables are checked by decision.
-/

namespace EPPAIII.Primitive

open EPPAIII.TwoGraphs

private instance modelIsolateDec {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (addIsolate G).Adj
  | none, none => isFalse (fun h => h)
  | none, some _ => isFalse (fun h => h)
  | some _, none => isFalse (fun h => h)
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))

private instance modelTaylorDec {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (taylorPairGraph G).Adj :=
  fun a b => inferInstanceAs (Decidable (a.2 ≠ b.2 ∧ (G.Adj a.2 b.2 ↔ a.1 = b.1)))

private def icosaRingAdj (u v : Fin 12) : Prop :=
  u ≠ v ∧
  let a := min u.val v.val
  let b := max u.val v.val
  if a = 0 then b ≤ 5
  else if b = 11 then 6 ≤ a
  else if b ≤ 5 ∨ 6 ≤ a then (b-a)%5 = 1 ∨ (b-a)%5 = 4
  else a ≤ 5 ∧ 6 ≤ b ∧ ((b-a)%5 = 0 ∨ (b-a)%5 = 4)

private instance : DecidableRel icosaRingAdj := by
  intro a b
  unfold icosaRingAdj
  infer_instance

/-- Two poles (0,11), upper ring (1,...,5), lower ring (6,...,10). -/
def icosahedralRingGraph : SimpleGraph (Fin 12) where
  Adj := icosaRingAdj
  symm := ⟨by
    have h : ∀ a b : Fin 12, icosaRingAdj a b → icosaRingAdj b a := by decide
    exact h⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel icosahedralRingGraph.Adj :=
  inferInstanceAs (DecidableRel icosaRingAdj)

/-- Natural Taylor coordinates to the standard ring model. -/
def icosahedralRingLabel : Bool × Option (Fin 5) → Fin 12
  | (false,none) => 0
  | (false,some i) => ⟨i.val+6,by omega⟩
  | (true,none) => 11
  | (true,some i) => (![4,5,1,2,3] : Fin 5 → Fin 12) i

private theorem icosaRing_inj : ∀ a b : Bool × Option (Fin 5),
    icosahedralRingLabel a = icosahedralRingLabel b → a = b := by decide

private theorem icosaRing_surj : ∀ a : Fin 12, ∃ b : Bool × Option (Fin 5),
    icosahedralRingLabel b = a := by decide

set_option maxHeartbeats 4000000 in
theorem icosahedralRingLabel_adj : ∀ a b : Bool × Option (Fin 5),
    (taylorPairGraph icosahedralTaylorBase).Adj a b ↔
      icosahedralRingGraph.Adj (icosahedralRingLabel a) (icosahedralRingLabel b) := by decide

noncomputable def icosahedralTaylorRingIso :
    taylorPairGraph icosahedralTaylorBase ≃g icosahedralRingGraph where
  toEquiv := Equiv.ofBijective icosahedralRingLabel ⟨icosaRing_inj,icosaRing_surj⟩
  map_rel_iff' := by
    intro a b
    exact (icosahedralRingLabel_adj a b).symm

/-- The literal three-subset model for Johnson J(6,3). -/
abbrev Johnson63Vertex := {A : Finset (Fin 6) // A.card = 3}

def johnson63Graph : SimpleGraph Johnson63Vertex where
  Adj a b := (a.val ∩ b.val).card = 2
  symm := ⟨by
    intro a b h
    change (a.val ∩ b.val).card = 2 at h
    change (b.val ∩ a.val).card = 2
    rwa [Finset.inter_comm]⟩
  loopless := ⟨by
    intro a h
    change (a.val ∩ a.val).card = 2 at h
    simp [a.property] at h⟩

private instance : DecidableRel johnson63Graph.Adj :=
  fun a b => inferInstanceAs (Decidable ((a.val ∩ b.val).card = 2))

private def johnson63Bottom : Option (Fin 3 × Fin 3) → Finset (Fin 6)
  | none => {0,1,2}
  | some p =>
      (![![{0,4,5},{0,3,5},{0,3,4}],
          ![{1,4,5},{1,3,5},{1,3,4}],
          ![{2,4,5},{2,3,5},{2,3,4}]] :
        Fin 3 → Fin 3 → Finset (Fin 6)) p.1 p.2

private def johnson63Set (a : Bool × Option (Fin 3 × Fin 3)) : Finset (Fin 6) :=
  if a.1 then Finset.univ \ johnson63Bottom a.2 else johnson63Bottom a.2

private theorem johnson63Set_card : ∀ a : Bool × Option (Fin 3 × Fin 3),
    (johnson63Set a).card = 3 := by decide

def johnson63Label (a : Bool × Option (Fin 3 × Fin 3)) : Johnson63Vertex :=
  ⟨johnson63Set a,johnson63Set_card a⟩

private theorem johnsonLabel_inj : ∀ a b : Bool × Option (Fin 3 × Fin 3),
    johnson63Label a = johnson63Label b → a = b := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem johnsonLabel_surj : ∀ a : Johnson63Vertex,
    ∃ b : Bool × Option (Fin 3 × Fin 3), johnson63Label b = a := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem johnson63Label_adj : ∀ a b : Bool × Option (Fin 3 × Fin 3),
    (taylorPairGraph johnsonTaylorBase).Adj a b ↔
      johnson63Graph.Adj (johnson63Label a) (johnson63Label b) := by decide

noncomputable def johnsonTaylor63Iso :
    taylorPairGraph johnsonTaylorBase ≃g johnson63Graph where
  toEquiv := Equiv.ofBijective johnson63Label ⟨johnsonLabel_inj,johnsonLabel_surj⟩
  map_rel_iff' := by
    intro a b
    exact (johnson63Label_adj a b).symm

/-- The labels of the two vertices of each natural Taylor fibre
are complementary three-sets in the Johnson graph. -/
theorem johnson63Label_mates : ∀ a : Option (Fin 3 × Fin 3),
    (johnson63Label (true,a)).val =
      Finset.univ \ (johnson63Label (false,a)).val := by decide

/-- The two ring labels in each fibre are the usual antipodal pair
of the two-ring icosahedral presentation. -/
theorem icosahedralRingLabel_mates : ∀ a : Option (Fin 5),
    icosahedralRingLabel (true,a) =
      (![11,8,9,10,6,7,4,5,1,2,3,0] : Fin 12 → Fin 12)
        (icosahedralRingLabel (false,a)) := by decide

end EPPAIII.Primitive

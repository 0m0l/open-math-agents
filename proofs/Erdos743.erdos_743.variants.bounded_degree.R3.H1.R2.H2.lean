import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases


namespace TreePacking743

abbrev K := {k : ℕ // 2 ≤ k ∧ k ≤ 5}
abbrev Place (k : ℕ) := (Fin k → Fin 6) × Fin k × Fin k

def host : List (Nat × Nat) := [(0,3),(0,4),(0,5),(1,3),(2,4),(3,4),(3,5)]

def hit (A : (k : ℕ) → Fin k → Fin k → Prop) (k : ℕ)
    (s : Place k) (x y : Fin 6) : Prop :=
  ∃ a b, (A k a b ∧ ¬ ((a = s.2.1 ∧ b = s.2.2) ∨ (a = s.2.2 ∧ b = s.2.1))) ∧
    s.1 a = x ∧ s.1 b = y

def Valid (A : (k : ℕ) → Fin k → Fin k → Prop) (F : (k : K) → Place k.val) : Prop :=
  (∀ k, Function.Injective (F k).1) ∧
  (∀ k : K, k.val ≠ 4 →
    (∀ w, A k.val (F k).2.1 w ↔ w = (F k).2.2) ∧ ((F k).1 (F k).2.2).val < 3 ∧
    ∀ v, v ≠ (F k).2.1 → v ≠ (F k).2.2 → 3 ≤ ((F k).1 v).val) ∧
  (∀ k : K, k.val = 4 → (F k).2.1 = (F k).2.2) ∧
  (∀ x : Fin 6, x.val < 3 → ∃ i : K, i.val ≠ 4 ∧ (F i).1 (F i).2.2 = x ∧
    ∀ j : K, j.val ≠ 4 → (F j).1 (F j).2.2 = x → j = i) ∧
  (∀ (k : K) (x y : Fin 6), hit A k.val (F k) x y → (x.val,y.val) ∈ host ∨ (y.val,x.val) ∈ host) ∧
  (∀ k l : K, k.val < l.val → ∀ x y, hit A k.val (F k) x y → ¬ hit A l.val (F l) x y)

def transport (F : (k : K) → Place k.val) (p : (k : K) → Fin k.val ≃ Fin k.val)
    (k : K) : Place k.val :=
  ((F k).1 ∘ p k, (p k).symm (F k).2.1, (p k).symm (F k).2.2)

theorem hit_transport {A B : (k : ℕ) → Fin k → Fin k → Prop}
    (p : (k : K) → Fin k.val ≃ Fin k.val)
    (hp : ∀ (k : K) a b, A k.val a b ↔ B k.val (p k a) (p k b))
    (F : (k : K) → Place k.val) (k : K) (x y : Fin 6) :
    hit A k.val (transport F p k) x y ↔ hit B k.val (F k) x y := by
  constructor
  · rintro ⟨a, b, ⟨ha, hn⟩, hx, hy⟩
    refine ⟨p k a, p k b, ⟨(hp k a b).mp ha, ?_⟩, hx, hy⟩
    simpa [transport, Equiv.apply_eq_iff_eq_symm_apply] using hn
  · rintro ⟨a, b, ⟨ha, hn⟩, hx, hy⟩
    refine ⟨(p k).symm a, (p k).symm b, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (hp k _ _).mpr (by simpa using ha)
    · simpa [transport] using hn
    · simpa [transport] using hx
    · simpa [transport] using hy

theorem valid_transport {A B : (k : ℕ) → Fin k → Fin k → Prop}
    (p : (k : K) → Fin k.val ≃ Fin k.val)
    (hp : ∀ (k : K) a b, A k.val a b ↔ B k.val (p k a) (p k b))
    (F : (k : K) → Place k.val) (hF : Valid B F) :
    Valid A (transport F p) := by
  rcases hF with ⟨hinj, hleaf, h4, hroot, he, hdisj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (hinj k).comp (p k).injective
  · intro k hk
    obtain ⟨hAdj, hpos, hrest⟩ := hleaf k hk
    refine ⟨?_, by simpa [transport] using hpos, ?_⟩
    · intro w
      rw [hp k]
      simpa [transport, Equiv.apply_eq_iff_eq_symm_apply] using hAdj (p k w)
    · intro v hv1 hv2
      simpa [transport] using
        hrest (p k v)
          (by simpa [transport, Equiv.apply_eq_iff_eq_symm_apply] using hv1)
          (by simpa [transport, Equiv.apply_eq_iff_eq_symm_apply] using hv2)
  · intro k hk
    exact congrArg (p k).symm (h4 k hk)
  · simpa [transport] using hroot
  · intro k x y h
    exact he k x y ((hit_transport p hp F k x y).mp h)
  · intro k l hkl x y h h'
    exact hdisj k l hkl x y ((hit_transport p hp F k x y).mp h)
      ((hit_transport p hp F l x y).mp h')

end TreePacking743

namespace TreePacking743

instance : Fintype K :=
  Fintype.ofEquiv (Fin 4) {
    toFun i := ⟨i.val + 2, by omega, by have := i.isLt; omega⟩
    invFun k := ⟨k.val - 2, by have := k.property.1; have := k.property.2; omega⟩
    left_inv i := by ext; simp
    right_inv k := by
      apply Subtype.ext
      change k.val - 2 + 2 = k.val
      have := k.property.1
      omega
  }

def adjOf (es : List (Nat × Nat)) {k : ℕ} (a b : Fin k) : Prop :=
  (a.val, b.val) ∈ es ∨ (b.val, a.val) ∈ es

instance decAdjOf (es : List (Nat × Nat)) {k : ℕ} (a b : Fin k) :
    Decidable (adjOf es a b) := inferInstanceAs
  (Decidable ((a.val, b.val) ∈ es ∨ (b.val, a.val) ∈ es))

def edges (u : Bool) (v : Fin 3) (k : ℕ) : List (Nat × Nat) :=
  if k = 2 then [(0,1)]
  else if k = 3 then [(0,1),(1,2)]
  else if k = 4 then
    if u then [(0,1),(0,2),(0,3)] else [(0,1),(1,2),(2,3)]
  else if v = 0 then [(0,1),(1,2),(2,3),(3,4)]
  else if v = 1 then [(0,1),(0,2),(0,3),(0,4)]
  else [(0,1),(0,2),(0,3),(3,4)]

abbrev B (u : Bool) (v : Fin 3) (k : ℕ) : Fin k → Fin k → Prop :=
  adjOf (edges u v k)

def mkRow (a : Place 2) (b : Place 3) (c : Place 4) (d : Place 5)
    (k : K) : Place k.val :=
  if h : k.val = 2 then h.symm ▸ a
  else if h : k.val = 3 then h.symm ▸ b
  else if h : k.val = 4 then h.symm ▸ c
  else if h : k.val = 5 then h.symm ▸ d
  else False.elim (by have := k.property.1; have := k.property.2; omega)
def row0 : (k : K) → Place k.val := mkRow
  (![0,1], 0, 1) (![0,2,4], 0, 1) (![1,3,0,4], 0, 0) (![1,0,5,3,4], 0, 1)

def row1 : (k : K) → Place k.val := mkRow
  (![0,2], 0, 1) (![0,1,3], 0, 1) (![2,4,3,5], 0, 0) (![0,1,3,4,5], 1, 0)

def row2 : (k : K) → Place k.val := mkRow
  (![0,2], 0, 1) (![0,1,3], 0, 1) (![0,3,4,2], 0, 0) (![0,1,4,5,3], 1, 0)

def row3 : (k : K) → Place k.val := mkRow
  (![0,1], 1, 0) (![0,1,3], 0, 1) (![0,3,4,5], 0, 0) (![0,2,4,3,5], 0, 1)

def row4 : (k : K) → Place k.val := mkRow
  (![0,1], 0, 1) (![0,2,4], 0, 1) (![3,1,4,5], 0, 0) (![0,1,3,4,5], 1, 0)

def row5 : (k : K) → Place k.val := mkRow
  (![0,1], 0, 1) (![0,2,4], 0, 1) (![3,0,1,4], 0, 0) (![0,1,4,5,3], 1, 0)

def chooseRow (u : Bool) (v : Fin 3) : (k : K) → Place k.val :=
  if u then (if v = 0 then row3 else if v = 1 then row4 else row5)
  else (if v = 0 then row0 else if v = 1 then row1 else row2)

instance decHit (u : Bool) (v : Fin 3) (k : ℕ) (s : Place k) (x y : Fin 6) :
    Decidable (hit (B u v) k s x y) := by
  unfold hit
  infer_instance

theorem valid_rows (u : Bool) (v : Fin 3) :
    Valid (B u v) (chooseRow u v) := by
  cases u <;> fin_cases v <;> simp only [Valid, Function.Injective] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end TreePacking743
namespace TreePacking743

abbrev UE (k : ℕ) := {e : Fin k × Fin k // e.1 < e.2}

def readAdj {k : ℕ} (S : Finset (UE k)) (a b : Fin k) : Prop :=
  if h : a < b then ⟨(a,b),h⟩ ∈ S
  else if h : b < a then ⟨(b,a),h⟩ ∈ S else False

instance decReadAdj {k : ℕ} (S : Finset (UE k)) (a b : Fin k) :
    Decidable (readAdj S a b) := by
  unfold readAdj
  infer_instance

def decode {k : ℕ} (S : Finset (UE k)) : SimpleGraph (Fin k) where
  Adj := readAdj S
  symm := by
    constructor
    intro a b h
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simpa [readAdj, hlt, not_lt_of_gt hlt] using h
    · exact h
    · simpa [readAdj, hgt, not_lt_of_gt hgt] using h
  loopless := by constructor; intro a; simp [readAdj]

instance decDecode {k : ℕ} (S : Finset (UE k)) : DecidableRel (decode S).Adj :=
  fun a b => decReadAdj S a b

def encode {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : Finset (UE k) :=
  Finset.univ.filter (fun e => G.Adj e.val.1 e.val.2)

theorem decode_encode {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    decode (encode G) = G := by
  ext a b
  change readAdj (encode G) a b ↔ G.Adj a b
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp [readAdj, hlt, encode]
  · simp [readAdj]
  · simpa [readAdj, hgt, not_lt_of_gt hgt, encode] using
      (show G.Adj b a ↔ G.Adj a b from ⟨fun h => h.symm, fun h => h.symm⟩)

def decTree {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] : Decidable G.IsTree :=
  decidable_of_iff (G.edgeFinset.card + 1 = k ∧ G.Connected) (by
    rw [and_comm, SimpleGraph.isTree_iff_connected_and_card]
    simp [SimpleGraph.edgeFinset])

instance decTreeDecode {k : ℕ} (S : Finset (UE k)) : Decidable (decode S).IsTree :=
  decTree (decode S)

def shapeEdges (u : Bool) (v : Fin 3) (k : ℕ) : List (Nat × Nat) :=
  if k = 2 then [(0,1)] else if k = 3 then [(0,1),(1,2)] else if k = 4 then
    if u then [(0,1),(0,2),(0,3)] else [(0,1),(1,2),(2,3)]
  else if v = 0 then [(0,1),(1,2),(2,3),(3,4)] else if v = 1 then
    [(0,1),(0,2),(0,3),(0,4)] else [(0,1),(0,2),(0,3),(3,4)]

def shapeAdj {k : ℕ} (u : Bool) (v : Fin 3) (a b : Fin k) : Prop :=
  (a.val,b.val) ∈ shapeEdges u v k ∨ (b.val,a.val) ∈ shapeEdges u v k

instance decShapeAdj {k : ℕ} (u : Bool) (v : Fin 3) (a b : Fin k) :
    Decidable (shapeAdj u v a b) := by unfold shapeAdj; infer_instance

def Covers (k : ℕ) : Prop :=
  ∀ S : Finset (UE k), (decode S).IsTree →
    ∃ (u : Bool) (v : Fin 3) (p : Equiv.Perm (Fin k)),
      ∀ a b, (decode S).Adj a b ↔ shapeAdj u v (p a) (p b)

def cutOK {k : ℕ} (S : Finset (UE k)) : Prop :=
  ∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ →
    ∃ a : Fin k, ∃ b : Fin k, a ∈ U ∧ b ∉ U ∧ readAdj S a b

instance decCut {k : ℕ} (S : Finset (UE k)) : Decidable (cutOK S) := by
  unfold cutOK
  infer_instance

theorem walk_stays {k : ℕ} {G : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hclose : ∀ a b, a ∈ U → G.Adj a b → b ∈ U)
    {a b : Fin k} (w : G.Walk a b) (ha : a ∈ U) : b ∈ U := by
  induction w with
  | nil => exact ha
  | cons hab w ih => exact ih (hclose _ _ ha hab)

theorem tree_cut {k : ℕ} (S : Finset (UE k)) (hG : (decode S).IsTree) : cutOK S := by
  intro U hU hUniv
  classical
  by_contra h
  have hclose (a b : Fin k) (ha : a ∈ U) (hab : (decode S).Adj a b) : b ∈ U := by
    by_contra hb
    exact h ⟨a,b,ha,hb,hab⟩
  obtain ⟨a,ha⟩ := hU
  apply hUniv
  apply Finset.eq_univ_of_forall
  intro b
  obtain ⟨p⟩ := hG.connected.preconnected a b
  exact walk_stays hclose p ha

/-- The bounds use the number of ordered upper-triangular edges. -/
def key {k : ℕ} (S : Finset (UE k)) : ℕ :=
  ∑ e ∈ S, 2 ^ (k * e.val.1.val + e.val.2.val)

abbrev Row (k : ℕ) := ℕ × Bool × Fin 3 × (Fin k → Fin k)

def verifies {k : ℕ} (S : Finset (UE k)) (r : Row k) : Prop :=
  (∀ a b, r.2.2.2 a = r.2.2.2 b → a = b) ∧
  ∀ a b, readAdj S a b ↔ shapeAdj r.2.1 r.2.2.1 (r.2.2.2 a) (r.2.2.2 b)

instance decVerifies {k : ℕ} (S : Finset (UE k)) (r : Row k) :
    Decidable (verifies S r) := by unfold verifies; infer_instance

def recipe {k : ℕ} (rows : List (Row k)) (S : Finset (UE k)) : Prop :=
  match rows.find? (fun r => r.1 == key S) with
  | none => ∃ U : Finset (Fin k), U.Nonempty ∧ U ≠ Finset.univ ∧
      ∀ a b, a ∈ U → b ∉ U → ¬ readAdj S a b
  | some r => verifies S r

instance decRecipe {k : ℕ} (rows : List (Row k)) (S : Finset (UE k)) :
    Decidable (recipe rows S) := by
  unfold recipe
  split <;> infer_instance

def verified {k : ℕ} (rows : List (Row k)) : Prop :=
  ∀ S : Finset (UE k), (decode S).edgeFinset.card + 1 = k → recipe rows S

theorem covers_of_verified {k : ℕ} {rows : List (Row k)} (h : verified rows) : Covers k := by
  intro S hs
  have hcard : (decode S).edgeFinset.card + 1 = k := by simpa using hs.card_edgeFinset
  have hu := h S hcard
  unfold recipe at hu
  split at hu
  · obtain ⟨U,hne,hp,hcut⟩ := hu
    obtain ⟨a,b,ha,hb,hab⟩ := tree_cut S hs U hne hp
    exact (hcut a b ha hb hab).elim
  · rename_i r _
    rcases hu with ⟨hinj, hadj⟩
    have hi : Function.Injective r.2.2.2 := fun _ _ hEq => hinj _ _ hEq
    exact ⟨r.2.1, r.2.2.1, Equiv.ofBijective r.2.2.2
      ⟨hi, Finite.injective_iff_surjective.mp hi⟩, hadj⟩

def rows2 : List (Row 2) := [
  (2, false, 0, ![0,1])]

def rows3 : List (Row 3) := [
  (6, false, 0, ![1,0,2]),
  (34, false, 0, ![0,1,2]),
  (36, false, 0, ![0,2,1])]

def rows4 : List (Row 4) := [
  (14, true, 0, ![0,1,2,3]),
  (74, false, 0, ![1,2,3,0]),
  (76, false, 0, ![1,3,2,0]),
  (134, false, 0, ![1,2,0,3]),
  (140, false, 0, ![1,3,0,2]),
  (194, true, 0, ![1,0,2,3]),
  (196, false, 0, ![0,2,1,3]),
  (200, false, 0, ![0,2,3,1]),
  (2054, false, 0, ![1,0,2,3]),
  (2058, false, 0, ![1,0,3,2]),
  (2114, false, 0, ![0,1,2,3]),
  (2116, true, 0, ![1,2,0,3]),
  (2120, false, 0, ![0,3,2,1]),
  (2178, false, 0, ![0,1,3,2]),
  (2180, false, 0, ![0,3,1,2]),
  (2184, true, 0, ![1,2,3,0])]

def rows5 : List (Row 5) := [
  (30, false, 1, ![0,1,2,3,4]),
  (154, false, 2, ![0,3,4,1,2]),
  (156, false, 2, ![0,4,3,1,2]),
  (278, false, 2, ![0,3,1,4,2]),
  (284, false, 2, ![0,4,1,3,2]),
  (402, false, 2, ![3,0,1,2,4]),
  (404, false, 0, ![1,3,2,4,0]),
  (408, false, 0, ![1,3,4,2,0]),
  (526, false, 2, ![0,3,1,2,4]),
  (540, false, 2, ![0,4,1,2,3]),
  (650, false, 2, ![3,0,1,4,2]),
  (652, false, 0, ![1,3,2,0,4]),
  (664, false, 0, ![1,3,4,0,2]),
  (774, false, 2, ![3,0,4,1,2]),
  (780, false, 0, ![1,3,0,2,4]),
  (788, false, 0, ![1,3,0,4,2]),
  (898, false, 1, ![1,0,2,3,4]),
  (900, false, 2, ![4,0,3,1,2]),
  (904, false, 2, ![4,0,1,3,2]),
  (912, false, 2, ![4,0,1,2,3]),
  (8214, false, 2, ![0,1,3,4,2]),
  (8218, false, 2, ![0,1,4,3,2]),
  (8338, false, 0, ![1,2,3,4,0]),
  (8340, false, 2, ![3,1,0,2,4]),
  (8344, false, 0, ![1,4,3,2,0]),
  (8466, false, 0, ![1,2,4,3,0]),
  (8468, false, 0, ![1,4,2,3,0]),
  (8472, false, 2, ![3,1,2,0,4]),
  (8710, false, 0, ![2,1,3,4,0]),
  (8714, false, 0, ![2,1,4,3,0]),
  (8724, false, 0, ![2,0,3,4,1]),
  (8728, false, 0, ![2,0,4,3,1]),
  (8834, false, 2, ![1,0,3,4,2]),
  (8836, false, 2, ![1,3,0,2,4]),
  (8840, false, 0, ![0,3,2,1,4]),
  (8848, false, 0, ![0,2,3,4,1]),
  (8962, false, 2, ![1,0,4,3,2]),
  (8964, false, 0, ![0,3,1,2,4]),
  (8968, false, 2, ![1,3,2,0,4]),
  (8976, false, 0, ![0,2,4,3,1]),
  (16398, false, 2, ![0,1,3,2,4]),
  (16410, false, 2, ![0,1,4,2,3]),
  (16522, false, 0, ![1,2,3,0,4]),
  (16524, false, 2, ![3,1,0,4,2]),
  (16536, false, 0, ![1,4,3,0,2]),
  (16646, false, 0, ![2,1,3,0,4]),
  (16652, false, 0, ![2,0,3,1,4]),
  (16658, false, 0, ![2,1,4,0,3]),
  (16664, false, 0, ![2,0,4,1,3]),
  (16770, false, 2, ![1,0,3,2,4]),
  (16772, false, 2, ![1,3,0,4,2]),
  (16776, false, 0, ![0,2,3,1,4]),
  (16784, false, 0, ![0,3,2,4,1]),
  (16906, false, 0, ![1,2,4,0,3]),
  (16908, false, 0, ![1,4,2,0,3]),
  (16920, false, 2, ![3,1,2,4,0]),
  (17154, false, 2, ![1,0,4,2,3]),
  (17156, false, 0, ![0,3,1,4,2]),
  (17160, false, 0, ![0,2,4,1,3]),
  (17168, false, 2, ![1,3,2,4,0]),
  (24582, false, 2, ![3,4,0,1,2]),
  (24586, false, 0, ![1,0,3,2,4]),
  (24594, false, 0, ![1,0,3,4,2]),
  (24706, false, 2, ![4,3,0,1,2]),
  (24708, false, 1, ![1,2,0,3,4]),
  (24712, false, 2, ![4,1,0,3,2]),
  (24720, false, 2, ![4,1,0,2,3]),
  (24834, false, 0, ![0,1,3,2,4]),
  (24836, false, 2, ![1,4,0,3,2]),
  (24840, false, 2, ![1,2,3,0,4]),
  (24848, false, 0, ![0,4,2,3,1]),
  (25090, false, 0, ![0,1,3,4,2]),
  (25092, false, 2, ![1,4,0,2,3]),
  (25096, false, 0, ![0,4,2,1,3]),
  (25104, false, 2, ![1,2,3,4,0]),
  (524302, false, 2, ![0,1,2,3,4]),
  (524310, false, 2, ![0,1,2,4,3]),
  (524426, false, 0, ![2,1,0,3,4]),
  (524428, false, 0, ![2,0,1,3,4]),
  (524434, false, 0, ![2,1,0,4,3]),
  (524436, false, 0, ![2,0,1,4,3]),
  (524550, false, 0, ![1,2,0,3,4]),
  (524556, false, 2, ![3,1,4,0,2]),
  (524564, false, 0, ![1,4,0,3,2]),
  (524674, false, 2, ![1,0,2,3,4]),
  (524676, false, 0, ![0,2,1,3,4]),
  (524680, false, 2, ![1,3,4,0,2]),
  (524688, false, 0, ![0,3,4,2,1]),
  (524806, false, 0, ![1,2,0,4,3]),
  (524812, false, 0, ![1,4,0,2,3]),
  (524820, false, 2, ![3,1,4,2,0]),
  (524930, false, 2, ![1,0,2,4,3]),
  (524932, false, 0, ![0,2,1,4,3]),
  (524936, false, 0, ![0,3,4,1,2]),
  (524944, false, 2, ![1,3,4,2,0]),
  (532486, false, 0, ![1,0,2,3,4]),
  (532490, false, 2, ![3,4,1,0,2]),
  (532498, false, 0, ![1,0,4,3,2]),
  (532610, false, 0, ![0,1,2,3,4]),
  (532612, false, 2, ![1,2,0,3,4]),
  (532616, false, 2, ![1,4,3,0,2]),
  (532624, false, 0, ![0,4,3,2,1]),
  (532738, false, 2, ![4,3,1,0,2]),
  (532740, false, 2, ![4,1,3,0,2]),
  (532744, false, 1, ![1,2,3,0,4]),
  (532752, false, 2, ![4,1,2,0,3]),
  (532994, false, 0, ![0,1,4,3,2]),
  (532996, false, 0, ![0,4,1,2,3]),
  (533000, false, 2, ![1,4,2,0,3]),
  (533008, false, 2, ![1,2,4,3,0]),
  (540678, false, 0, ![1,0,2,4,3]),
  (540682, false, 0, ![1,0,4,2,3]),
  (540690, false, 2, ![3,4,1,2,0]),
  (540802, false, 0, ![0,1,2,4,3]),
  (540804, false, 2, ![1,2,0,4,3]),
  (540808, false, 0, ![0,4,3,1,2]),
  (540816, false, 2, ![1,4,3,2,0]),
  (540930, false, 0, ![0,1,4,2,3]),
  (540932, false, 0, ![0,4,1,3,2]),
  (540936, false, 2, ![1,2,4,0,3]),
  (540944, false, 2, ![1,4,2,3,0]),
  (541186, false, 2, ![4,3,1,2,0]),
  (541188, false, 2, ![4,1,3,2,0]),
  (541192, false, 2, ![4,1,2,3,0]),
  (541200, false, 1, ![1,2,3,4,0])]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem check2 : verified rows2 := by unfold verified; decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem check3 : verified rows3 := by unfold verified; decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem check4 : verified rows4 := by unfold verified; decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
theorem check5 : verified rows5 := by unfold verified; decide +kernel

theorem cover2 : Covers 2 := covers_of_verified check2
theorem cover3 : Covers 3 := covers_of_verified check3
theorem cover4 : Covers 4 := covers_of_verified check4
theorem cover5 : Covers 5 := covers_of_verified check5

end TreePacking743
namespace TreePacking743

theorem classifyTree {k : ℕ} (covers : Covers k) (G : SimpleGraph (Fin k))
    (hG : G.IsTree) :
    ∃ (u : Bool) (v : Fin 3) (p : Equiv.Perm (Fin k)),
      ∀ a b, G.Adj a b ↔ shapeAdj u v (p a) (p b) := by
  classical
  have h := covers (encode G)
  rw [decode_encode] at h
  exact h hG

theorem packed (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 5, (T k).IsTree) :
    ∃ F : (k : K) → Place k.val, Valid (fun k => (T k).Adj) F := by
  classical
  obtain ⟨u2,v2,p2,h2⟩ := classifyTree cover2 (T 2) (hT 2 (by decide))
  obtain ⟨u3,v3,p3,h3⟩ := classifyTree cover3 (T 3) (hT 3 (by decide))
  obtain ⟨u,v4,p4,h4⟩ := classifyTree cover4 (T 4) (hT 4 (by decide))
  obtain ⟨u5,v,p5,h5⟩ := classifyTree cover5 (T 5) (hT 5 (by decide))
  have hh (k : K) : ∃ p : Equiv.Perm (Fin k.val),
      ∀ a b, (T k.val).Adj a b ↔ B u v k.val (p a) (p b) := by
    rcases k with ⟨k,hl,hr⟩
    interval_cases k
    · exact ⟨p2, by simpa [shapeAdj, shapeEdges, B, adjOf, edges] using h2⟩
    · exact ⟨p3, by simpa [shapeAdj, shapeEdges, B, adjOf, edges] using h3⟩
    · exact ⟨p4, by simpa [shapeAdj, shapeEdges, B, adjOf, edges] using h4⟩
    · exact ⟨p5, by simpa [shapeAdj, shapeEdges, B, adjOf, edges] using h5⟩
  choose p hp using hh
  exact ⟨transport (chooseRow u v) p, valid_transport p hp _ (valid_rows u v)⟩

end TreePacking743

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R2.H2 := by
  intro T hT
  exact TreePacking743.packed T hT

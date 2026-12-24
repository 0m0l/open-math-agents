import OMAStatements.S_mo_220190
import Mathlib

section ModSzankowski

namespace MO220190

noncomputable section

open scoped BigOperators
open Finset

/-!
# Explicit Szankowski-type 12-bucket bit-partition and weighted Rademacher system

This file builds:
1. Binary tree nodes `Node m := Fin m → Bool` with `snoc`, `init`, `last`.
2. Explicit 12-bucket partitions `deltaBlock` and `nablaBlock` of `Node m` with:
   - `|A ∩ B| ≤ 1` for every `A ∈ Δ_m`, `B ∈ ∇_m`,
   - `|B| ≥ 2 ^ ((m - 3) / 12)` for every `B ∈ ∇_m`,
   - all 9 Szankowski suffix maps send each `B ∈ ∇_{n+2}` into a single `A ∈ Δ_m`.
3. Countable space `K` with probability weights `mu : K → ℝ` (`HasSum mu 1`),
   finitely supported functions `eCoord`, `gCoord`, `zVec`, `zDual`, `yVec`,
   exact biorthogonality, exact telescoping identity `β_{n+1} - β_n`,
   and uniform pointwise weak-1-summability bound across all `t : K`.
-/

/-- Level-`m` binary tree nodes. -/
abbrev Node (m : ℕ) := Fin m → Bool

/-- Append a bit at the right end of a level-`m` node. -/
def snoc {m : ℕ} (w : Node m) (b : Bool) : Node (m + 1) :=
  fun i => if h : i.val < m then w ⟨i.val, h⟩ else b

/-- Drop the last bit of a level-`(m + 1)` node. -/
def init {m : ℕ} (u : Node (m + 1)) : Node m :=
  fun i => u ⟨i.val, by omega⟩

/-- Read the last bit of a level-`(m + 1)` node. -/
def last {m : ℕ} (u : Node (m + 1)) : Bool :=
  u ⟨m, by omega⟩

@[simp] lemma snoc_lt {m : ℕ} (w : Node m) (b : Bool) (i : Fin (m + 1)) (h : i.val < m) :
    snoc w b i = w ⟨i.val, h⟩ := by
  simp [snoc, h]

@[simp] lemma snoc_last {m : ℕ} (w : Node m) (b : Bool) :
    snoc w b ⟨m, by omega⟩ = b := by
  simp [snoc]

@[simp] lemma init_snoc {m : ℕ} (w : Node m) (b : Bool) :
    init (snoc w b) = w := by
  funext i
  simp [init, snoc, i.isLt]

@[simp] lemma last_snoc {m : ℕ} (w : Node m) (b : Bool) :
    last (snoc w b) = b := by
  simp [last, snoc]

@[simp] lemma snoc_init_last {m : ℕ} (u : Node (m + 1)) :
    snoc (init u) (last u) = u := by
  funext i
  by_cases h : i.val < m
  · simp [snoc, init, h]
  · have hm : i.val = m := by omega
    have hi : i = ⟨m, by omega⟩ := Fin.ext hm
    rw [hi]
    simp [snoc, last]

lemma snoc_injective {m : ℕ} : Function.Injective (fun p : Node m × Bool => snoc p.1 p.2) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have := congrArg init h
    simpa using this
  have h2 : p.2 = q.2 := by
    have := congrArg last h
    simpa using this
  exact Prod.ext h1 h2

/-- Equivalence between `Node (m + 1)` and `Node m × Bool`. -/
def nodeSuccEquiv (m : ℕ) : Node (m + 1) ≃ Node m × Bool where
  toFun u := (init u, last u)
  invFun p := snoc p.1 p.2
  left_inv u := snoc_init_last u
  right_inv p := by simp

/-- Sign `±1` associated with a boolean (`false ↦ 1`, `true ↦ -1`). -/
def bsign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bsign_false : bsign false = 1 := rfl
@[simp] lemma bsign_true : bsign true = -1 := rfl
@[simp] lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by cases b <;> norm_num [bsign]
@[simp] lemma bsign_mul_self (b : Bool) : bsign b * bsign b = 1 := by cases b <;> norm_num [bsign]
@[simp] lemma abs_bsign (b : Bool) : |bsign b| = 1 := by cases b <;> norm_num [bsign]

/-- Color in `Fin 4` given by the last two bits of a node at level `m ≥ 2`. -/
def color (m : ℕ) (v : Node m) : Fin 4 :=
  if h : 2 ≤ m then
    ⟨(if v ⟨m - 2, by omega⟩ then 2 else 0) + (if v ⟨m - 1, by omega⟩ then 1 else 0), by
      split_ifs <;> omega⟩
  else 0

lemma color_eq_of_last_two {m : ℕ} {u v : Node m}
    (h1 : ∀ h : 2 ≤ m, u ⟨m - 2, by omega⟩ = v ⟨m - 2, by omega⟩)
    (h2 : ∀ h : 2 ≤ m, u ⟨m - 1, by omega⟩ = v ⟨m - 1, by omega⟩) :
    color m u = color m v := by
  by_cases hm : 2 ≤ m
  · simp only [color, hm, ↓reduceDIte]
    exact Fin.ext (by dsimp only; rw [h1 hm, h2 hm])
  · simp only [color, hm, ↓reduceDIte]

/-- 12 disjoint residue buckets across 3 consecutive levels and 4 colors. -/
def bucket (m : ℕ) (c : Fin 4) : ℕ := 4 * (m % 3) + c.val

lemma bucket_lt_12 (m : ℕ) (c : Fin 4) : bucket m c < 12 := by
  have hc := c.isLt
  have hm := Nat.mod_lt m (by decide : 0 < 3)
  unfold bucket
  omega

lemma bucket_ne_of_color_ne {m : ℕ} {c₁ c₂ : Fin 4} (h : c₁ ≠ c₂) :
    bucket m c₁ ≠ bucket m c₂ := by
  intro heq
  unfold bucket at heq
  apply h
  exact Fin.ext (by omega)

lemma bucket_ne_succ (m : ℕ) (c₁ c₂ : Fin 4) :
    bucket m c₁ ≠ bucket (m + 1) c₂ := by
  intro heq
  have hc₁ := c₁.isLt
  have hc₂ := c₂.isLt
  unfold bucket at heq
  omega

/-- Active bit positions of `(m, c)`. Using `i.val + 3 < m` leaves the last 3 bits constant on every `∇_m` block. -/
def inBucket (m : ℕ) (c : Fin 4) (i : Fin m) : Prop :=
  i.val + 3 < m ∧ i.val % 12 = bucket m c

instance (m : ℕ) (c : Fin 4) (i : Fin m) : Decidable (inBucket m c i) := by
  unfold inBucket
  infer_instance

def posSet (m : ℕ) (c : Fin 4) : Finset (Fin m) :=
  Finset.univ.filter (fun i => inBucket m c i)

lemma mem_posSet_iff (m : ℕ) (c : Fin 4) (i : Fin m) :
    i ∈ posSet m c ↔ inBucket m c i := by
  rw [posSet, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma card_posSet_ge (m : ℕ) (c : Fin 4) :
    (m - 3) / 12 ≤ (posSet m c).card := by
  let q := (m - 3) / 12
  let f : Fin q → Fin m := fun r =>
    ⟨12 * r.val + bucket m c, by
      have hr := r.isLt
      have hb := bucket_lt_12 m c
      have hq : 12 * q ≤ m - 3 := Nat.mul_div_le (m - 3) 12
      omega⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have hv : 12 * r₁.val + bucket m c = 12 * r₂.val + bucket m c := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hf_mem : ∀ r : Fin q, f r ∈ posSet m c := by
    intro r
    rw [mem_posSet_iff, inBucket]
    dsimp only [f]
    have hr := r.isLt
    have hb := bucket_lt_12 m c
    have hq : 12 * q ≤ m - 3 := Nat.mul_div_le (m - 3) 12
    refine ⟨by omega, ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hsub : Finset.univ.image f ⊆ posSet m c := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, -, rfl⟩
    exact hf_mem r
  calc q = (Finset.univ : Finset (Fin q)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (posSet m c).card := Finset.card_le_card hsub

/-- Key defining the `Δ_m` equivalence class of `v`. -/
def deltaKey (m : ℕ) (v : Node m) : Fin 4 × Node m :=
  (color m v, fun i => if inBucket m (color m v) i then v i else false)

/-- Key defining the `∇_m` equivalence class of `v`. -/
def nablaKey (m : ℕ) (v : Node m) : Fin 4 × Node m :=
  (color m v, fun i => if inBucket m (color m v) i then false else v i)

/-- Index type for nonempty `Δ_m` blocks. -/
abbrev DeltaIdx (m : ℕ) := {k : Fin 4 × Node m // ∃ v : Node m, deltaKey m v = k}

/-- Index type for nonempty `∇_m` blocks. -/
abbrev NablaIdx (m : ℕ) := {k : Fin 4 × Node m // ∃ v : Node m, nablaKey m v = k}

def deltaIdxOf (m : ℕ) (v : Node m) : DeltaIdx m :=
  ⟨deltaKey m v, ⟨v, rfl⟩⟩

def nablaIdxOf (m : ℕ) (v : Node m) : NablaIdx m :=
  ⟨nablaKey m v, ⟨v, rfl⟩⟩

def deltaBlock (m : ℕ) (a : DeltaIdx m) : Finset (Node m) :=
  Finset.univ.filter (fun v => deltaKey m v = a.1)

def nablaBlock (m : ℕ) (b : NablaIdx m) : Finset (Node m) :=
  Finset.univ.filter (fun v => nablaKey m v = b.1)

lemma mem_deltaBlock_iff (m : ℕ) (a : DeltaIdx m) (v : Node m) :
    v ∈ deltaBlock m a ↔ deltaKey m v = a.1 := by
  rw [deltaBlock, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_nablaBlock_iff (m : ℕ) (b : NablaIdx m) (v : Node m) :
    v ∈ nablaBlock m b ↔ nablaKey m v = b.1 := by
  rw [nablaBlock, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_deltaBlock_self (m : ℕ) (v : Node m) :
    v ∈ deltaBlock m (deltaIdxOf m v) :=
  (mem_deltaBlock_iff m (deltaIdxOf m v) v).mpr rfl

lemma mem_nablaBlock_self (m : ℕ) (v : Node m) :
    v ∈ nablaBlock m (nablaIdxOf m v) :=
  (mem_nablaBlock_iff m (nablaIdxOf m v) v).mpr rfl

lemma deltaBlock_nonempty (m : ℕ) (a : DeltaIdx m) : (deltaBlock m a).Nonempty := by
  rcases a.2 with ⟨v, hv⟩
  exact ⟨v, (mem_deltaBlock_iff m a v).mpr hv⟩

lemma nablaBlock_nonempty (m : ℕ) (b : NablaIdx m) : (nablaBlock m b).Nonempty := by
  rcases b.2 with ⟨v, hv⟩
  exact ⟨v, (mem_nablaBlock_iff m b v).mpr hv⟩

lemma card_deltaBlock_pos (m : ℕ) (a : DeltaIdx m) : 0 < (deltaBlock m a).card :=
  Finset.card_pos.mpr (deltaBlock_nonempty m a)

lemma card_nablaBlock_pos (m : ℕ) (b : NablaIdx m) : 0 < (nablaBlock m b).card :=
  Finset.card_pos.mpr (nablaBlock_nonempty m b)

/-- Intersection of any `Δ_m` block and `∇_m` block has at most one element. -/
lemma delta_nabla_unique {m : ℕ} {u v : Node m}
    (hd : deltaKey m u = deltaKey m v) (hn : nablaKey m u = nablaKey m v) : u = v := by
  have hc : color m u = color m v := congrArg Prod.fst hd
  have h1 := congrArg Prod.snd hd
  have h2 := congrArg Prod.snd hn
  funext i
  by_cases hi : inBucket m (color m u) i
  · have hi' : inBucket m (color m v) i := hc ▸ hi
    have h1i := congrFun h1 i
    simp only [deltaKey, hi, hi', ↓reduceIte] at h1i
    exact h1i
  · have hi' : ¬ inBucket m (color m v) i := hc ▸ hi
    have h2i := congrFun h2 i
    simp only [nablaKey, hi, hi', ↓reduceIte] at h2i
    exact h2i

/-- On a `∇_m` block, every bit outside `posSet` is constant, and `color` is constant. -/
lemma nablaKey_eq_iff {m : ℕ} {u v : Node m} :
    nablaKey m u = nablaKey m v ↔
      color m u = color m v ∧ ∀ i : Fin m, ¬ inBucket m (color m u) i → u i = v i := by
  constructor
  · intro h
    have hc : color m u = color m v := congrArg Prod.fst h
    refine ⟨hc, ?_⟩
    intro i hi
    have hi' : ¬ inBucket m (color m v) i := hc ▸ hi
    have h2i := congrFun (congrArg Prod.snd h) i
    simp only [nablaKey, hi, hi', ↓reduceIte] at h2i
    exact h2i
  · rintro ⟨hc, hbits⟩
    refine Prod.ext hc ?_
    funext i
    dsimp only [nablaKey]
    by_cases hi : inBucket m (color m u) i
    · have hi' : inBucket m (color m v) i := hc ▸ hi
      simp only [hi, hi', ↓reduceIte]
    · have hi' : ¬ inBucket m (color m v) i := hc ▸ hi
      simp only [hi, hi', ↓reduceIte]
      exact hbits i hi

lemma deltaKey_eq_iff {m : ℕ} {u v : Node m} :
    deltaKey m u = deltaKey m v ↔
      color m u = color m v ∧ ∀ i : Fin m, inBucket m (color m u) i → u i = v i := by
  constructor
  · intro h
    have hc : color m u = color m v := congrArg Prod.fst h
    refine ⟨hc, ?_⟩
    intro i hi
    have hi' : inBucket m (color m v) i := hc ▸ hi
    have h1i := congrFun (congrArg Prod.snd h) i
    simp only [deltaKey, hi, hi', ↓reduceIte] at h1i
    exact h1i
  · rintro ⟨hc, hbits⟩
    refine Prod.ext hc ?_
    funext i
    dsimp only [deltaKey]
    by_cases hi : inBucket m (color m u) i
    · have hi' : inBucket m (color m v) i := hc ▸ hi
      simp only [hi, hi', ↓reduceIte]
      exact hbits i hi
    · have hi' : ¬ inBucket m (color m v) i := hc ▸ hi
      simp only [hi, hi', ↓reduceIte]

/-- Exact cardinality of every `∇_m` block: `|B| = 2 ^ |posSet m c|`. -/
lemma card_nablaBlock (m : ℕ) (b : NablaIdx m) :
    (nablaBlock m b).card = 2 ^ (posSet m b.1.1).card := by
  rcases b.2 with ⟨v₀, hv₀⟩
  have hc₀ : color m v₀ = b.1.1 := congrArg Prod.fst hv₀
  let P := posSet m b.1.1
  let toBits : Node m → (P → Bool) := fun v i => v i.1
  let fromBits : (P → Bool) → Node m := fun f i =>
    if h : i ∈ P then f ⟨i, h⟩ else v₀ i
  have hmem_from : ∀ f : P → Bool, fromBits f ∈ nablaBlock m b := by
    intro f
    rw [mem_nablaBlock_iff, ← hv₀, nablaKey_eq_iff]
    have hcol : color m (fromBits f) = color m v₀ := by
      apply color_eq_of_last_two
      · intro hm
        have h1 : (⟨m - 2, by omega⟩ : Fin m) ∉ P := by
          rw [mem_posSet_iff, inBucket]; dsimp only; omega
        simp [fromBits, h1]
      · intro hm
        have h2 : (⟨m - 1, by omega⟩ : Fin m) ∉ P := by
          rw [mem_posSet_iff, inBucket]; dsimp only; omega
        simp [fromBits, h2]
    refine ⟨hcol, ?_⟩
    intro i hi
    have hiP : i ∉ P := by
      rw [mem_posSet_iff]
      rwa [← hc₀, ← hcol]
    simp [fromBits, hiP]
  have hcard : (nablaBlock m b).card = Fintype.card (P → Bool) := by
    refine Finset.card_bij (fun v _ => toBits v) ?_ ?_ ?_
    · intro v _; exact Finset.mem_univ _
    · intro u hu v hv heq
      have hu' : nablaKey m u = nablaKey m v₀ := ((mem_nablaBlock_iff m b u).mp hu).trans hv₀.symm
      have hv' : nablaKey m v = nablaKey m v₀ := ((mem_nablaBlock_iff m b v).mp hv).trans hv₀.symm
      have huv : nablaKey m u = nablaKey m v := hu'.trans hv'.symm
      rw [nablaKey_eq_iff] at huv
      have hcu : color m u = b.1.1 := (congrArg Prod.fst hu').trans hc₀
      funext i
      by_cases hi : inBucket m (color m u) i
      · have hiP : i ∈ P := by
          rw [mem_posSet_iff]
          rwa [← hcu]
        exact congrFun heq ⟨i, hiP⟩
      · exact huv.2 i hi
    · intro f _
      refine ⟨fromBits f, hmem_from f, ?_⟩
      funext ⟨i, hi⟩
      simp [toBits, fromBits, hi]
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

lemma card_nablaBlock_ge (m : ℕ) (b : NablaIdx m) :
    2 ^ ((m - 3) / 12) ≤ (nablaBlock m b).card := by
  rw [card_nablaBlock]
  exact Nat.pow_le_pow_right (by decide) (card_posSet_ge m b.1.1)

/-- Partition sum of `deltaBlock` cardinalities equals `2 ^ m`. -/
lemma sum_card_deltaBlock (m : ℕ) :
    ∑ a : DeltaIdx m, (deltaBlock m a).card = 2 ^ m := by
  have h1 : (Finset.univ : Finset (Node m)).card =
      ∑ a : DeltaIdx m, (deltaBlock m a).card := by
    have hbi : (Finset.univ : Finset (Node m)) =
        Finset.univ.biUnion (fun a : DeltaIdx m => deltaBlock m a) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
      exact ⟨deltaIdxOf m v, mem_deltaBlock_self m v⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1' := (mem_deltaBlock_iff m a₁ v).mp hv₁
    have h2' := (mem_deltaBlock_iff m a₂ v).mp hv₂
    exact hne (Subtype.ext (h1'.symm.trans h2'))
  rw [← h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-!
### The 9 Szankowski suffix maps from `Node (n + 2)` to levels `n + 1`, `n + 2`, `n + 3`
-/

/-- The two level-`(n + 1)` targets `w 0`, `w 1` for `u = w a b`. -/
def mapPrev {n : ℕ} (d : Bool) (u : Node (n + 2)) : Node (n + 1) :=
  snoc (init (init u)) d

/-- Sibling in level `n + 2`: `w a (!b)`. -/
def mapSib {n : ℕ} (u : Node (n + 2)) : Node (n + 2) :=
  snoc (init u) (!last u)

/-- Two cousins in level `n + 2`: `w (!a) d`. -/
def mapCous {n : ℕ} (d : Bool) (u : Node (n + 2)) : Node (n + 2) :=
  snoc (snoc (init (init u)) (!last (init u))) d

/-- Four children in level `n + 3`: `w a c d`. -/
def mapNext {n : ℕ} (c d : Bool) (u : Node (n + 2)) : Node (n + 3) :=
  snoc (snoc (init u) c) d

/-- Every `mapPrev d` is constant on `deltaKey (n + 1)` across each `∇_{n+2}` block (for `n ≥ 1`). -/
lemma deltaKey_mapPrev_const {n : ℕ} (hn : 1 ≤ n) (d : Bool)
    {u v : Node (n + 2)} (h : nablaKey (n + 2) u = nablaKey (n + 2) v) :
    deltaKey (n + 1) (mapPrev d u) = deltaKey (n + 1) (mapPrev d v) := by
  rw [nablaKey_eq_iff] at h
  rw [deltaKey_eq_iff]
  have hcol : color (n + 1) (mapPrev d u) = color (n + 1) (mapPrev d v) := by
    apply color_eq_of_last_two
    · intro _
      have hi : ¬ inBucket (n + 2) (color (n + 2) u) ⟨n - 1, by omega⟩ := by
        simp only [inBucket]; omega
      have hb := h.2 ⟨n - 1, by omega⟩ hi
      have hlt : n + 1 - 2 < n := by omega
      simp only [mapPrev, snoc, init, hlt, ↓reduceDIte]
      have hidx : (⟨n + 1 - 2, by omega⟩ : Fin (n + 2)) = ⟨n - 1, by omega⟩ :=
        Fin.ext (show n + 1 - 2 = n - 1 by omega)
      rw [hidx]; exact hb
    · intro _
      have hnot : ¬ (n + 1 - 1 < n) := by omega
      simp only [mapPrev, snoc, hnot, ↓reduceDIte]
  refine ⟨hcol, ?_⟩
  intro i hi
  have hi_lt : i.val < n := by unfold inBucket at hi; omega
  have hi_not : ¬ inBucket (n + 2) (color (n + 2) u) ⟨i.val, by omega⟩ := by
    intro hbad
    have hne := bucket_ne_succ (n + 1) (color (n + 1) (mapPrev d u)) (color (n + 2) u)
    exact hne (hi.2.symm.trans hbad.2)
  have hb := h.2 ⟨i.val, by omega⟩ hi_not
  simp only [mapPrev, snoc, init, hi_lt, ↓reduceDIte]
  exact hb

/-- `mapSib` is constant on `deltaKey (n + 2)` across each `∇_{n+2}` block. -/
lemma deltaKey_mapSib_const {n : ℕ}
    {u v : Node (n + 2)} (h : nablaKey (n + 2) u = nablaKey (n + 2) v) :
    deltaKey (n + 2) (mapSib u) = deltaKey (n + 2) (mapSib v) := by
  rw [nablaKey_eq_iff] at h
  rw [deltaKey_eq_iff]
  have hbit_n : u ⟨n, by omega⟩ = v ⟨n, by omega⟩ :=
    h.2 ⟨n, by omega⟩ (by simp [inBucket])
  have hbit_n1 : u ⟨n + 1, by omega⟩ = v ⟨n + 1, by omega⟩ :=
    h.2 ⟨n + 1, by omega⟩ (by simp [inBucket])
  have hcol : color (n + 2) (mapSib u) = color (n + 2) (mapSib v) := by
    apply color_eq_of_last_two
    · intro _
      have hlt : n + 2 - 2 < n + 1 := by omega
      simp only [mapSib, snoc, init, hlt, ↓reduceDIte]
      have hidx : (⟨n + 2 - 2, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ :=
        Fin.ext (show n + 2 - 2 = n by omega)
      rw [hidx]; exact hbit_n
    · intro _
      have hnot : ¬ (n + 2 - 1 < n + 1) := by omega
      simp only [mapSib, snoc, last, hnot, ↓reduceDIte]
      exact congrArg (!·) hbit_n1
  have hcol_ne : color (n + 2) (mapSib u) ≠ color (n + 2) u := by
    intro heq
    have hval := congrArg Fin.val heq
    unfold color at hval
    have h2 : 2 ≤ n + 2 := by omega
    simp only [h2, ↓reduceDIte] at hval
    have h1 : mapSib u ⟨n + 2 - 2, by omega⟩ = u ⟨n + 2 - 2, by omega⟩ := by
      have hlt : n + 2 - 2 < n + 1 := by omega
      simp only [mapSib, snoc, init, hlt, ↓reduceDIte]
    have h2' : mapSib u ⟨n + 2 - 1, by omega⟩ = !(u ⟨n + 2 - 1, by omega⟩) := by
      have hnot : ¬ (n + 2 - 1 < n + 1) := by omega
      simp only [mapSib, snoc, last, hnot, ↓reduceDIte]
      rfl
    rw [h1, h2'] at hval
    generalize u ⟨n + 2 - 2, by omega⟩ = b0 at hval
    generalize u ⟨n + 2 - 1, by omega⟩ = b1 at hval
    cases b0 <;> cases b1 <;> simp at hval
  refine ⟨hcol, ?_⟩
  intro i hi
  have hi_lt : i.val < n + 1 := by unfold inBucket at hi; omega
  have hi_not : ¬ inBucket (n + 2) (color (n + 2) u) i := by
    intro hbad
    exact bucket_ne_of_color_ne hcol_ne (hi.2.symm.trans hbad.2)
  have hb := h.2 i hi_not
  simp only [mapSib, snoc, init, hi_lt, ↓reduceDIte]
  exact hb

/-- `mapCous d` is constant on `deltaKey (n + 2)` across each `∇_{n+2}` block. -/
lemma deltaKey_mapCous_const {n : ℕ} (d : Bool)
    {u v : Node (n + 2)} (h : nablaKey (n + 2) u = nablaKey (n + 2) v) :
    deltaKey (n + 2) (mapCous d u) = deltaKey (n + 2) (mapCous d v) := by
  rw [nablaKey_eq_iff] at h
  rw [deltaKey_eq_iff]
  have hbit_n : u ⟨n, by omega⟩ = v ⟨n, by omega⟩ :=
    h.2 ⟨n, by omega⟩ (by simp [inBucket])
  have hcol : color (n + 2) (mapCous d u) = color (n + 2) (mapCous d v) := by
    apply color_eq_of_last_two
    · intro _
      have hlt : n + 2 - 2 < n + 1 := by omega
      have hnot : ¬ (n + 2 - 2 < n) := by omega
      simp only [mapCous, snoc, last, init, hlt, hnot, ↓reduceDIte]
      exact congrArg (!·) hbit_n
    · intro _
      have hnot : ¬ (n + 2 - 1 < n + 1) := by omega
      simp only [mapCous, snoc, hnot, ↓reduceDIte]
  have hcol_ne : color (n + 2) (mapCous d u) ≠ color (n + 2) u := by
    intro heq
    have hval := congrArg Fin.val heq
    unfold color at hval
    have h2 : 2 ≤ n + 2 := by omega
    simp only [h2, ↓reduceDIte] at hval
    have h1 : mapCous d u ⟨n + 2 - 2, by omega⟩ = !(u ⟨n + 2 - 2, by omega⟩) := by
      have hlt : n + 2 - 2 < n + 1 := by omega
      have hnot : ¬ (n + 2 - 2 < n) := by omega
      simp only [mapCous, snoc, last, init, hlt, hnot, ↓reduceDIte]
      rfl
    rw [h1] at hval
    generalize u ⟨n + 2 - 2, by omega⟩ = b0 at hval
    generalize u ⟨n + 2 - 1, by omega⟩ = b1 at hval
    generalize mapCous d u ⟨n + 2 - 1, by omega⟩ = b2 at hval
    cases b0 <;> cases b1 <;> cases b2 <;> simp at hval
  refine ⟨hcol, ?_⟩
  intro i hi
  have hi_lt : i.val < n := by unfold inBucket at hi; omega
  have hi_lt1 : i.val < n + 1 := by omega
  have hi_not : ¬ inBucket (n + 2) (color (n + 2) u) i := by
    intro hbad
    exact bucket_ne_of_color_ne hcol_ne (hi.2.symm.trans hbad.2)
  have hb := h.2 i hi_not
  simp only [mapCous, snoc, init, hi_lt, hi_lt1, ↓reduceDIte]
  exact hb

/-- `mapNext c d` is constant on `deltaKey (n + 3)` across each `∇_{n+2}` block. -/
lemma deltaKey_mapNext_const {n : ℕ} (c d : Bool)
    {u v : Node (n + 2)} (h : nablaKey (n + 2) u = nablaKey (n + 2) v) :
    deltaKey (n + 3) (mapNext c d u) = deltaKey (n + 3) (mapNext c d v) := by
  rw [nablaKey_eq_iff] at h
  rw [deltaKey_eq_iff]
  have hcol : color (n + 3) (mapNext c d u) = color (n + 3) (mapNext c d v) := by
    apply color_eq_of_last_two
    · intro _
      have hlt : n + 3 - 2 < n + 2 := by omega
      have hnot : ¬ (n + 3 - 2 < n + 1) := by omega
      simp only [mapNext, snoc, hlt, hnot, ↓reduceDIte]
    · intro _
      have hnot : ¬ (n + 3 - 1 < n + 2) := by omega
      simp only [mapNext, snoc, hnot, ↓reduceDIte]
  refine ⟨hcol, ?_⟩
  intro i hi
  have hi_lt : i.val < n + 1 := by unfold inBucket at hi; omega
  have hi_lt2 : i.val < n + 2 := by omega
  have hi_not : ¬ inBucket (n + 2) (color (n + 2) u) ⟨i.val, by omega⟩ := by
    intro hbad
    have hne := bucket_ne_succ (n + 2) (color (n + 2) u) (color (n + 3) (mapNext c d u))
    exact hne (hbad.2.symm.trans hi.2)
  have hb := h.2 ⟨i.val, by omega⟩ hi_not
  simp only [mapNext, snoc, init, hi_lt, hi_lt2, ↓reduceDIte]
  exact hb

/-!
### Preimage cardinality bounds for the 9 suffix maps
-/

lemma card_preimage_le_of_fiber_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (f : α → β) (S : Finset β) (k : ℕ)
    (hf : ∀ y ∈ S, (Finset.univ.filter (fun x => f x = y)).card ≤ k) :
    (Finset.univ.filter (fun x => f x ∈ S)).card ≤ k * S.card := by
  have hdecomp : Finset.univ.filter (fun x => f x ∈ S) =
      S.biUnion (fun y => Finset.univ.filter (fun x => f x = y)) := by
    ext x
    simp
  rw [hdecomp]
  calc (S.biUnion (fun y => Finset.univ.filter (fun x => f x = y))).card
      ≤ ∑ y ∈ S, (Finset.univ.filter (fun x => f x = y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S, k := Finset.sum_le_sum hf
    _ = k * S.card := by simp [mul_comm]

lemma card_preimage_mapPrev_le {n : ℕ} (d : Bool) (S : Finset (Node (n + 1))) :
    (Finset.univ.filter (fun u : Node (n + 2) => mapPrev d u ∈ S)).card ≤ 4 * S.card := by
  apply card_preimage_le_of_fiber_le
  intro y _
  let g : Node (n + 2) → Bool × Bool := fun u => (last (init u), last u)
  have hsub : Finset.univ.filter (fun u : Node (n + 2) => mapPrev d u = y) ⊆
      Finset.univ.filter (fun u : Node (n + 2) => init (init u) = init y) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have := congrArg init hu
    simpa [mapPrev] using this
  calc (Finset.univ.filter (fun u : Node (n + 2) => mapPrev d u = y)).card
      ≤ (Finset.univ.filter (fun u : Node (n + 2) => init (init u) = init y)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card := by
        refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
        intro u₁ hu₁ u₂ hu₂ hg
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h1 : init (init u₁) = init (init u₂) := hu₁.trans hu₂.symm
        have h2 : last (init u₁) = last (init u₂) := congrArg Prod.fst hg
        have h3 : last u₁ = last u₂ := congrArg Prod.snd hg
        have hinit : init u₁ = init u₂ := by
          rw [← snoc_init_last (init u₁), ← snoc_init_last (init u₂), h1, h2]
        rw [← snoc_init_last u₁, ← snoc_init_last u₂, hinit, h3]
    _ = 4 := by decide

lemma mapSib_injective {n : ℕ} : Function.Injective (@mapSib n) := by
  intro u₁ u₂ h
  have h1 : init u₁ = init u₂ := by
    have := congrArg init h; simpa [mapSib] using this
  have h2 : last u₁ = last u₂ := by
    have := congrArg last h
    simp only [mapSib, last_snoc] at this
    cases hl₁ : last u₁ <;> cases hl₂ : last u₂ <;> simp [hl₁, hl₂] at this ⊢
  rw [← snoc_init_last u₁, ← snoc_init_last u₂, h1, h2]

lemma card_preimage_mapSib_le {n : ℕ} (S : Finset (Node (n + 2))) :
    (Finset.univ.filter (fun u : Node (n + 2) => mapSib u ∈ S)).card ≤ 4 * S.card := by
  have h1 : (Finset.univ.filter (fun u : Node (n + 2) => mapSib u ∈ S)).card ≤ S.card :=
    Finset.card_le_card_of_injOn mapSib (fun u hu => by simpa using hu)
      (fun u₁ _ u₂ _ h => mapSib_injective h)
  omega

lemma card_preimage_mapCous_le {n : ℕ} (d : Bool) (S : Finset (Node (n + 2))) :
    (Finset.univ.filter (fun u : Node (n + 2) => mapCous d u ∈ S)).card ≤ 4 * S.card := by
  apply card_preimage_le_of_fiber_le
  intro y _
  calc (Finset.univ.filter (fun u : Node (n + 2) => mapCous d u = y)).card
      ≤ (Finset.univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn last (fun _ _ => Finset.mem_univ _) ?_
        intro u₁ hu₁ u₂ hu₂ hl
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h := hu₁.trans hu₂.symm
        have hi : init (mapCous d u₁) = init (mapCous d u₂) := congrArg init h
        simp only [mapCous, init_snoc] at hi
        have h1 : init (init u₁) = init (init u₂) := by
          have := congrArg init hi; simpa using this
        have h2 : last (init u₁) = last (init u₂) := by
          have := congrArg last hi
          simp only [last_snoc] at this
          cases h₂₁ : last (init u₁) <;> cases h₂₂ : last (init u₂) <;> simp [h₂₁, h₂₂] at this ⊢
        have hinit : init u₁ = init u₂ := by
          rw [← snoc_init_last (init u₁), ← snoc_init_last (init u₂), h1, h2]
        rw [← snoc_init_last u₁, ← snoc_init_last u₂, hinit, hl]
    _ = 2 := by decide
    _ ≤ 4 := by decide

lemma card_preimage_mapNext_le {n : ℕ} (c d : Bool) (S : Finset (Node (n + 3))) :
    (Finset.univ.filter (fun u : Node (n + 2) => mapNext c d u ∈ S)).card ≤ 4 * S.card := by
  apply card_preimage_le_of_fiber_le
  intro y _
  calc (Finset.univ.filter (fun u : Node (n + 2) => mapNext c d u = y)).card
      ≤ (Finset.univ : Finset Bool).card := by
        refine Finset.card_le_card_of_injOn last (fun _ _ => Finset.mem_univ _) ?_
        intro u₁ hu₁ u₂ hu₂ hl
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        have h := hu₁.trans hu₂.symm
        have hi : init (init (mapNext c d u₁)) = init (init (mapNext c d u₂)) :=
          congrArg (fun x => init (init x)) h
        simp only [mapNext, init_snoc] at hi
        rw [← snoc_init_last u₁, ← snoc_init_last u₂, hi, hl]
    _ = 2 := by decide
    _ ≤ 4 := by decide

/-!
### Countable space `K`, probability distribution `mu`, and Rademacher coordinates
-/

/-- The countable index set `K = ⨆_{m, a} (deltaBlock m a → Bool)`. -/
abbrev K := Σ (m : ℕ) (a : DeltaIdx m), (deltaBlock m a → Bool)

/-- Level probability weights `cWeight m = 1 / ((m + 1) * (m + 2))`, summing to `1`. -/
def cWeight (m : ℕ) : ℝ := 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))

lemma cWeight_pos (m : ℕ) : 0 < cWeight m := by
  unfold cWeight
  positivity

lemma sum_cWeight_range (N : ℕ) :
    ∑ m ∈ Finset.range N, cWeight m = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cWeight
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

lemma hasSum_cWeight : HasSum cWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => (cWeight_pos m).le)]
  have hlim : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [sum_cWeight_range] using hlim

/-- Weight of block `(m, a)`: `blockProb m a = cWeight m * |A| / 2 ^ m`. -/
def blockProb (m : ℕ) (a : DeltaIdx m) : ℝ :=
  cWeight m * ((deltaBlock m a).card : ℝ) / (2 : ℝ) ^ m

lemma blockProb_pos (m : ℕ) (a : DeltaIdx m) : 0 < blockProb m a := by
  unfold blockProb
  have hc := cWeight_pos m
  have ha : (0 : ℝ) < (deltaBlock m a).card := Nat.cast_pos.mpr (card_deltaBlock_pos m a)
  positivity

lemma sum_blockProb (m : ℕ) : ∑ a : DeltaIdx m, blockProb m a = cWeight m := by
  unfold blockProb
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hs : (∑ a : DeltaIdx m, ((deltaBlock m a).card : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast sum_card_deltaBlock m
  rw [hs, mul_div_cancel_right₀ _ (by positivity)]

/-- Probability mass `mu t` on `K`. -/
def mu (t : K) : ℝ :=
  blockProb t.1 t.2.1 / (2 : ℝ) ^ (deltaBlock t.1 t.2.1).card

lemma mu_pos (t : K) : 0 < mu t := by
  unfold mu
  have hb := blockProb_pos t.1 t.2.1
  positivity

lemma mu_nonneg (t : K) : 0 ≤ mu t := (mu_pos t).le

lemma sum_mu_fiber (m : ℕ) (a : DeltaIdx m) :
    ∑ σ : (deltaBlock m a → Bool), mu ⟨m, a, σ⟩ = blockProb m a := by
  simp only [mu, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel₀ _ (by positivity)

/-- Finite slice of `K` at level `m`. -/
def levelSet (m : ℕ) : Finset K :=
  Finset.univ.biUnion (fun a : DeltaIdx m =>
    Finset.univ.image (fun σ : deltaBlock m a → Bool => (⟨m, a, σ⟩ : K)))

lemma sum_mu_levelSet (m : ℕ) : ∑ t ∈ levelSet m, mu t = cWeight m := by
  unfold levelSet
  rw [Finset.sum_biUnion]
  · rw [← sum_blockProb m]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_image]
    · exact sum_mu_fiber m a
    · intro σ₁ _ σ₂ _ h
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  · intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_image.mp ht₁ with ⟨σ₁, _, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨σ₂, _, h⟩
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact hne (Sigma.mk.inj_iff.mp h2).1.symm

lemma sum_mu_finset_le_one (s : Finset K) : ∑ t ∈ s, mu t ≤ 1 := by
  let N := (s.image Sigma.fst).sup id + 1
  let big : Finset K := (Finset.range N).biUnion levelSet
  have hsub : s ⊆ big := by
    intro t ht
    rw [Finset.mem_biUnion]
    refine ⟨t.1, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : t.1 ≤ (s.image Sigma.fst).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst ht)
      omega
    · rcases t with ⟨m, a, σ⟩
      unfold levelSet
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint levelSet := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨a₁, _, h₁⟩
    rcases Finset.mem_image.mp h₁ with ⟨σ₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨a₂, _, h₂⟩
    rcases Finset.mem_image.mp h₂ with ⟨σ₂, _, h⟩
    exact hne (congrArg Sigma.fst h).symm
  calc ∑ t ∈ s, mu t ≤ ∑ t ∈ big, mu t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => mu_nonneg t)
    _ = ∑ m ∈ Finset.range N, ∑ t ∈ levelSet m, mu t := Finset.sum_biUnion hdisj
    _ = ∑ m ∈ Finset.range N, cWeight m := by simp_rw [sum_mu_levelSet]
    _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := sum_cWeight_range N
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith

lemma summable_mu : Summable mu :=
  summable_of_sum_le mu_nonneg sum_mu_finset_le_one

lemma hasSum_mu : HasSum mu 1 := by
  have htsum : ∑' t : K, mu t = 1 := by
    apply le_antisymm
    · exact summable_mu.tsum_le_of_sum_le sum_mu_finset_le_one
    · by_contra hlt
      push Not at hlt
      set δ := 1 - ∑' t : K, mu t
      have hδ : 0 < δ := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      have hbig : 1 - 1 / ((N + 1 : ℕ) : ℝ) ≤ ∑' t : K, mu t := by
        let big : Finset K := (Finset.range N).biUnion levelSet
        have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint levelSet := by
          intro m₁ _ m₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht₁ ht₂
          rcases Finset.mem_biUnion.mp ht₁ with ⟨a₁, _, h₁⟩
          rcases Finset.mem_image.mp h₁ with ⟨σ₁, _, rfl⟩
          rcases Finset.mem_biUnion.mp ht₂ with ⟨a₂, _, h₂⟩
          rcases Finset.mem_image.mp h₂ with ⟨σ₂, _, h⟩
          exact hne (congrArg Sigma.fst h).symm
        have heq : ∑ t ∈ big, mu t = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_biUnion hdisj]
          simp_rw [sum_mu_levelSet]
          exact sum_cWeight_range N
        rw [← heq]
        exact summable_mu.sum_le_tsum big (fun t _ => mu_nonneg t)
      have hsmall : 1 / ((N + 1 : ℕ) : ℝ) < δ := by
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < δ * (N : ℝ) := by
          rw [div_lt_iff₀ hδ] at hN; linarith
        push_cast
        nlinarith
      linarith
  rw [← htsum]
  exact summable_mu.hasSum

/-- Rademacher coordinate function `gCoord m v : K → ℝ`, cast-free on the block index. -/
def gCoord (m : ℕ) (v : Node m) : K → ℝ
  | ⟨m', a', σ'⟩ =>
    if hm : m = m' then
      if hv : (hm ▸ v : Node m') ∈ deltaBlock m' a' then
        bsign (σ' ⟨hm ▸ v, hv⟩)
      else 0
    else 0

/-- Dual-scaled Rademacher function `eCoord m v : K → ℝ`. -/
def eCoord (m : ℕ) (v : Node m) (t : K) : ℝ :=
  (blockProb m (deltaIdxOf m v))⁻¹ * gCoord m v t

/-- Finite support of `gCoord m v` inside `K`. -/
def fiberSet (m : ℕ) (a : DeltaIdx m) : Finset K :=
  Finset.univ.image (fun σ : deltaBlock m a → Bool => (⟨m, a, σ⟩ : K))

lemma gCoord_eq_zero_of_not_mem {m : ℕ} {v : Node m} {t : K}
    (ht : t ∉ fiberSet m (deltaIdxOf m v)) : gCoord m v t = 0 := by
  rcases t with ⟨m', a', σ'⟩
  dsimp only [gCoord]
  split_ifs with hm hv
  · subst hm
    have ha : a' = deltaIdxOf m v := by
      apply Subtype.ext
      exact ((mem_deltaBlock_iff m a' v).mp hv).symm
    subst ha
    exfalso
    apply ht
    exact Finset.mem_image.mpr ⟨σ', Finset.mem_univ _, rfl⟩
  · rfl
  · rfl

lemma eCoord_eq_zero_of_not_mem {m : ℕ} {v : Node m} {t : K}
    (ht : t ∉ fiberSet m (deltaIdxOf m v)) : eCoord m v t = 0 := by
  simp [eCoord, gCoord_eq_zero_of_not_mem ht]

lemma gCoord_fiber (m : ℕ) (v : Node m) (σ : deltaBlock m (deltaIdxOf m v) → Bool) :
    gCoord m v ⟨m, deltaIdxOf m v, σ⟩ = bsign (σ ⟨v, mem_deltaBlock_self m v⟩) := by
  simp [gCoord, mem_deltaBlock_self]

lemma abs_gCoord_le_one (m : ℕ) (v : Node m) (t : K) : |gCoord m v t| ≤ 1 := by
  rcases t with ⟨m', a', σ'⟩
  dsimp only [gCoord]
  split_ifs
  · rw [abs_bsign]
  · simp
  · simp

lemma gCoord_ne_zero_implies {m : ℕ} {v : Node m} {t : K} (h : gCoord m v t ≠ 0) :
    t ∈ fiberSet m (deltaIdxOf m v) := by
  by_contra ht
  exact h (gCoord_eq_zero_of_not_mem ht)

/-- Orthogonality of Rademacher signs over `S → Bool`. -/
lemma sum_bsign_mul_bsign {α : Type*} [Fintype α] [DecidableEq α] (x y : α) :
    ∑ σ : α → Bool, bsign (σ x) * bsign (σ y) =
      if x = y then (2 : ℝ) ^ Fintype.card α else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    let flip : (α → Bool) → (α → Bool) := fun σ z => if z = x then !(σ x) else σ z
    have hflip_inv : Function.Involutive flip := by
      intro σ; funext z
      by_cases hz : z = x
      · subst hz; simp [flip]
      · simp [flip, hz]
    have hsum_eq : ∑ σ : α → Bool, bsign (σ x) * bsign (σ y) =
        ∑ σ : α → Bool, bsign (flip σ x) * bsign (flip σ y) :=
      (Fintype.sum_equiv hflip_inv.toPerm _ _ (fun _ => rfl)).symm
    have hneg : ∀ σ : α → Bool, bsign (flip σ x) * bsign (flip σ y) =
        -(bsign (σ x) * bsign (σ y)) := by
      intro σ
      have hyx : y ≠ x := Ne.symm hxy
      simp [flip, hyx]
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

/-- Weighted inner product on `K` for finitely-supported functions. -/
def kPair (f g : K → ℝ) : ℝ :=
  ∑' t : K, mu t * f t * g t

/-- Exact biorthogonality `∑' t, mu t * eCoord m v t * gCoord m' v' t = δ_{(m,v),(m',v')}`. -/
lemma kPair_eCoord_gCoord (m m' : ℕ) (v : Node m) (v' : Node m') :
    kPair (eCoord m v) (gCoord m' v') =
      if h : m = m' then (if h ▸ v = v' then 1 else 0) else 0 := by
  unfold kPair
  have hsupp : ∀ t : K, t ∉ fiberSet m (deltaIdxOf m v) →
      mu t * eCoord m v t * gCoord m' v' t = 0 := by
    intro t ht
    rw [eCoord_eq_zero_of_not_mem ht, mul_zero, zero_mul]
  rw [tsum_eq_sum hsupp]
  have hinj : Function.Injective (fun σ : deltaBlock m (deltaIdxOf m v) → Bool =>
      (⟨m, deltaIdxOf m v, σ⟩ : K)) := by
    intro σ₁ σ₂ h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  unfold fiberSet
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  by_cases hm : m = m'
  · subst hm
    simp only [↓reduceDIte]
    by_cases hv' : v' ∈ deltaBlock m (deltaIdxOf m v)
    · have hterm : ∀ σ : deltaBlock m (deltaIdxOf m v) → Bool,
          mu ⟨m, deltaIdxOf m v, σ⟩ * eCoord m v ⟨m, deltaIdxOf m v, σ⟩ *
            gCoord m v' ⟨m, deltaIdxOf m v, σ⟩ =
          ((2 : ℝ) ^ (deltaBlock m (deltaIdxOf m v)).card)⁻¹ *
            (bsign (σ ⟨v, mem_deltaBlock_self m v⟩) * bsign (σ ⟨v', hv'⟩)) := by
        intro σ
        have hbp : blockProb m (deltaIdxOf m v) ≠ 0 := (blockProb_pos m (deltaIdxOf m v)).ne'
        have hg1 := gCoord_fiber m v σ
        have hg2 : gCoord m v' ⟨m, deltaIdxOf m v, σ⟩ = bsign (σ ⟨v', hv'⟩) := by
          simp [gCoord, hv']
        rw [eCoord, hg1, hg2, mu]
        field_simp [hbp]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_bsign_mul_bsign]
      simp only [Fintype.card_coe]
      by_cases hv : v = v'
      · subst hv
        simp only [↓reduceIte]
        exact inv_mul_cancel₀ (by positivity)
      · have hne : (⟨v, mem_deltaBlock_self m v⟩ : deltaBlock m (deltaIdxOf m v)) ≠ ⟨v', hv'⟩ := by
          intro heq; exact hv (congrArg Subtype.val heq)
        simp [hv, hne]
    · have hne : v ≠ v' := fun h => hv' (h ▸ mem_deltaBlock_self m v)
      rw [if_neg hne]
      refine Finset.sum_eq_zero ?_
      intro σ _
      have hg2 : gCoord m v' ⟨m, deltaIdxOf m v, σ⟩ = 0 := by simp [gCoord, hv']
      rw [hg2, mul_zero]
  · rw [dif_neg hm]
    refine Finset.sum_eq_zero ?_
    intro σ _
    have hm' : m' ≠ m := Ne.symm hm
    have hg2 : gCoord m' v' ⟨m, deltaIdxOf m v, σ⟩ = 0 := by simp [gCoord, hm']
    rw [hg2, mul_zero]

/-!
### Rademacher averaging bound (Cauchy-Schwarz + orthogonality)
-/

lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
            refine Finset.sum_congr rfl (fun y _ => by ring)
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            simp [← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]
    ring
  linarith

lemma avg_bsign_abs_le {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, |∑ a : α, bsign (ε a) * f a| ≤
      Real.sqrt (∑ a : α, (f a) ^ 2) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card α := by positivity
  have hcard : ((Finset.univ : Finset (α → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card α := by
    simp
  have hcs : (∑ ε : α → Bool, |∑ a : α, bsign (ε a) * f a|) ^ 2 ≤
      ((Finset.univ : Finset (α → Bool)).card : ℝ) *
        ∑ ε : α → Bool, (∑ a : α, bsign (ε a) * f a) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (α → Bool))
      (fun ε => |∑ a : α, bsign (ε a) * f a|)
    simpa [sq_abs] using this
  have hsq : ∑ ε : α → Bool, (∑ a : α, bsign (ε a) * f a) ^ 2 =
      (2 : ℝ) ^ Fintype.card α * ∑ a : α, (f a) ^ 2 := by
    calc ∑ ε : α → Bool, (∑ a : α, bsign (ε a) * f a) ^ 2
        = ∑ ε : α → Bool, ∑ a : α, ∑ b : α, (bsign (ε a) * f a) * (bsign (ε b) * f b) := by
          refine Finset.sum_congr rfl (fun ε _ => ?_)
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ a : α, ∑ b : α, (∑ ε : α → Bool, bsign (ε a) * bsign (ε b)) * (f a * f b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun ε _ => by ring)
      _ = ∑ a : α, ∑ b : α, (if a = b then (2 : ℝ) ^ Fintype.card α else 0) * (f a * f b) := by
          simp_rw [sum_bsign_mul_bsign]
      _ = ∑ a : α, (2 : ℝ) ^ Fintype.card α * (f a) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => by simp [sq])
      _ = (2 : ℝ) ^ Fintype.card α * ∑ a : α, (f a) ^ 2 := by
          rw [Finset.mul_sum]
  rw [hcard, hsq] at hcs
  have hlhs_nonneg : 0 ≤ ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, |∑ a : α, bsign (ε a) * f a| := by
    positivity
  rw [← Real.sqrt_sq hlhs_nonneg]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, inv_pow]
  have hle : (((2 : ℝ) ^ Fintype.card α) ^ 2)⁻¹ *
      (∑ ε : α → Bool, |∑ a : α, bsign (ε a) * f a|) ^ 2 ≤
      (((2 : ℝ) ^ Fintype.card α) ^ 2)⁻¹ *
      ((2 : ℝ) ^ Fintype.card α * ((2 : ℝ) ^ Fintype.card α * ∑ a : α, (f a) ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hcancel : (((2 : ℝ) ^ Fintype.card α) ^ 2)⁻¹ *
      ((2 : ℝ) ^ Fintype.card α * ((2 : ℝ) ^ Fintype.card α * ∑ a : α, (f a) ^ 2)) =
      ∑ a : α, (f a) ^ 2 := by
    field_simp [hpos.ne']
  linarith

/-!
### Szankowski basis vectors `zVec`, duals `zDual`, difference vectors `yVec`, and telescoping
-/

/-- Szankowski basis vector `z(n, w) : K → ℝ` (6 terms). -/
def zVec (n : ℕ) (w : Node n) (t : K) : ℝ :=
  eCoord (n + 1) (snoc w false) t - eCoord (n + 1) (snoc w true) t +
  eCoord (n + 2) (snoc (snoc w false) false) t + eCoord (n + 2) (snoc (snoc w false) true) t +
  eCoord (n + 2) (snoc (snoc w true) false) t + eCoord (n + 2) (snoc (snoc w true) true) t

/-- Dual vector `z'(n, w) : K → ℝ` (2 terms, bounded by 1 in sup norm). -/
def zDual (n : ℕ) (w : Node n) (t : K) : ℝ :=
  (1 / 2 : ℝ) * (gCoord (n + 1) (snoc w false) t - gCoord (n + 1) (snoc w true) t)

/-- Difference vector `y(n + 2, u) = bsign (last u) • z(n + 1, init u) - z(n, init (init u))`. -/
def yVec (n : ℕ) (u : Node (n + 2)) (t : K) : ℝ :=
  bsign (last u) * zVec (n + 1) (init u) t - zVec n (init (init u)) t

lemma abs_zDual_le_one (n : ℕ) (w : Node n) (t : K) : |zDual n w t| ≤ 1 := by
  unfold zDual
  have h1 := abs_gCoord_le_one (n + 1) (snoc w false) t
  have h2 := abs_gCoord_le_one (n + 1) (snoc w true) t
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri : |gCoord (n + 1) (snoc w false) t - gCoord (n + 1) (snoc w true) t| ≤ 2 := by
    calc |gCoord (n + 1) (snoc w false) t - gCoord (n + 1) (snoc w true) t|
        ≤ |gCoord (n + 1) (snoc w false) t| + |gCoord (n + 1) (snoc w true) t| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  linarith

/-- Explicit 9-term expansion of `yVec n u t` showing the `(n + 2, u)` coordinate cancels. -/
lemma yVec_eq_nine_terms (n : ℕ) (u : Node (n + 2)) (t : K) :
    yVec n u t =
      -eCoord (n + 1) (mapPrev false u) t +
      eCoord (n + 1) (mapPrev true u) t -
      2 * eCoord (n + 2) (mapSib u) t -
      eCoord (n + 2) (mapCous false u) t -
      eCoord (n + 2) (mapCous true u) t +
      bsign (last u) * (
        eCoord (n + 3) (mapNext false false u) t +
        eCoord (n + 3) (mapNext false true u) t +
        eCoord (n + 3) (mapNext true false u) t +
        eCoord (n + 3) (mapNext true true u) t) := by
  set w := init (init u)
  set a := last (init u)
  set b := last u
  have hu : u = snoc (snoc w a) b := by
    have h1 : init u = snoc w a := (snoc_init_last (init u)).symm
    calc u = snoc (init u) b := (snoc_init_last u).symm
      _ = snoc (snoc w a) b := by rw [h1]
  have hinit : init u = snoc w a := by rw [hu, init_snoc]
  have hlast : last u = b := by rw [hu, last_snoc]
  have hprev : ∀ d : Bool, mapPrev d u = snoc w d := by intro d; rfl
  have hsib : mapSib u = snoc (snoc w a) (!b) := by simp [mapSib, hinit, hlast]
  have hcous : ∀ d : Bool, mapCous d u = snoc (snoc w (!a)) d := by intro d; rfl
  have hnext : ∀ c d : Bool, mapNext c d u = snoc (snoc (snoc w a) c) d := by
    intro c d; simp [mapNext, hinit]
  simp only [yVec, zVec, hinit, hlast, hprev, hsib, hcous, hnext]
  cases a <;> cases b <;> simp [bsign] <;> ring

lemma kPair_sub_left {f₁ f₂ g : K → ℝ}
    (hf₁ : Summable (fun t => mu t * f₁ t * g t))
    (hf₂ : Summable (fun t => mu t * f₂ t * g t)) :
    kPair (fun t => f₁ t - f₂ t) g = kPair f₁ g - kPair f₂ g := by
  unfold kPair
  have h : (fun t => mu t * (f₁ t - f₂ t) * g t) =
      fun t => mu t * f₁ t * g t - mu t * f₂ t * g t := by
    funext t; ring
  rw [h, hf₁.tsum_sub hf₂]

lemma kPair_mul_left (c : ℝ) (f g : K → ℝ) :
    kPair (fun t => c * f t) g = c * kPair f g := by
  unfold kPair
  have h : (fun t => mu t * (c * f t) * g t) = fun t => c * (mu t * f t * g t) := by
    funext t; ring
  rw [h, tsum_mul_left]

lemma kPair_sub_right {f g₁ g₂ : K → ℝ}
    (hg₁ : Summable (fun t => mu t * f t * g₁ t))
    (hg₂ : Summable (fun t => mu t * f t * g₂ t)) :
    kPair f (fun t => g₁ t - g₂ t) = kPair f g₁ - kPair f g₂ := by
  unfold kPair
  have h : (fun t => mu t * f t * (g₁ t - g₂ t)) =
      fun t => mu t * f t * g₁ t - mu t * f t * g₂ t := by
    funext t; ring
  rw [h, hg₁.tsum_sub hg₂]

lemma kPair_mul_right (c : ℝ) (f g : K → ℝ) :
    kPair f (fun t => c * g t) = c * kPair f g := by
  unfold kPair
  have h : (fun t => mu t * f t * (c * g t)) = fun t => c * (mu t * f t * g t) := by
    funext t; ring
  rw [h, tsum_mul_left]

lemma summable_mu_eCoord_mul (m : ℕ) (v : Node m) (g : K → ℝ) :
    Summable (fun t => mu t * eCoord m v t * g t) := by
  refine summable_of_ne_finset_zero (s := fiberSet m (deltaIdxOf m v)) ?_
  intro t ht
  rw [eCoord_eq_zero_of_not_mem ht, mul_zero, zero_mul]

lemma summable_mu_zVec_mul (m : ℕ) (v : Node m) (g : K → ℝ) :
    Summable (fun t => mu t * zVec m v t * g t) := by
  have h1 := summable_mu_eCoord_mul (m + 1) (snoc v false) g
  have h2 := summable_mu_eCoord_mul (m + 1) (snoc v true) g
  have h3 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v false) false) g
  have h4 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v false) true) g
  have h5 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v true) false) g
  have h6 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v true) true) g
  have heq : (fun t => mu t * zVec m v t * g t) =
      fun t =>
        (((((mu t * eCoord (m + 1) (snoc v false) t * g t -
             mu t * eCoord (m + 1) (snoc v true) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v false) false) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v false) true) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v true) false) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v true) true) t * g t) := by
    funext t; unfold zVec; ring
  rw [heq]
  exact (((((h1.sub h2).add h3).add h4).add h5).add h6)

lemma kPair_zVec_eq (m : ℕ) (v : Node m) (g : K → ℝ) :
    kPair (zVec m v) g =
      kPair (eCoord (m + 1) (snoc v false)) g -
      kPair (eCoord (m + 1) (snoc v true)) g +
      kPair (eCoord (m + 2) (snoc (snoc v false) false)) g +
      kPair (eCoord (m + 2) (snoc (snoc v false) true)) g +
      kPair (eCoord (m + 2) (snoc (snoc v true) false)) g +
      kPair (eCoord (m + 2) (snoc (snoc v true) true)) g := by
  have h1 := summable_mu_eCoord_mul (m + 1) (snoc v false) g
  have h2 := summable_mu_eCoord_mul (m + 1) (snoc v true) g
  have h3 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v false) false) g
  have h4 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v false) true) g
  have h5 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v true) false) g
  have h6 := summable_mu_eCoord_mul (m + 2) (snoc (snoc v true) true) g
  unfold kPair
  have heq : (fun t => mu t * zVec m v t * g t) =
      fun t =>
        (((((mu t * eCoord (m + 1) (snoc v false) t * g t -
             mu t * eCoord (m + 1) (snoc v true) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v false) false) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v false) true) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v true) false) t * g t) +
             mu t * eCoord (m + 2) (snoc (snoc v true) true) t * g t) := by
    funext t; unfold zVec; ring
  rw [heq]
  rw [((((h1.sub h2).add h3).add h4).add h5).tsum_add h6]
  rw [(((h1.sub h2).add h3).add h4).tsum_add h5]
  rw [((h1.sub h2).add h3).tsum_add h4]
  rw [(h1.sub h2).tsum_add h3]
  rw [h1.tsum_sub h2]

lemma snoc_eq_iff {m : ℕ} (u v : Node m) (a b : Bool) :
    snoc u a = snoc v b ↔ u = v ∧ a = b := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg init h, by simpa using congrArg last h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Exact biorthogonality of `zVec` and `zDual`: `kPair (zVec m v) (zDual n w) = δ_{(m,v),(n,w)}`. -/
lemma kPair_zVec_zDual (m n : ℕ) (v : Node m) (w : Node n) :
    kPair (zVec m v) (zDual n w) =
      if h : m = n then (if h ▸ v = w then 1 else 0) else 0 := by
  have heval : ∀ (k : ℕ) (u : Node k),
      kPair (eCoord k u) (zDual n w) =
        (1 / 2 : ℝ) * (kPair (eCoord k u) (gCoord (n + 1) (snoc w false)) -
                       kPair (eCoord k u) (gCoord (n + 1) (snoc w true))) := by
    intro k u
    unfold zDual
    rw [kPair_mul_right]
    congr 1
    exact kPair_sub_right (summable_mu_eCoord_mul k u _) (summable_mu_eCoord_mul k u _)
  rw [kPair_zVec_eq]
  simp_rw [heval, kPair_eCoord_gCoord]
  by_cases hmn : m = n
  · subst hmn
    have hne : m + 2 ≠ m + 1 := by omega
    simp only [↓reduceDIte, hne, snoc_eq_iff]
    by_cases hvw : v = w
    · subst hvw; simp; norm_num
    · simp [hvw]
  · rw [dif_neg hmn]
    have hne1 : m + 1 ≠ n + 1 := by omega
    simp only [hne1, ↓reduceDIte]
    by_cases hm2 : m + 2 = n + 1
    · have hmn' : n = m + 1 := by omega
      subst hmn'
      simp only [↓reduceDIte]
      have hw : w = snoc (init w) (last w) := (snoc_init_last w).symm
      rw [hw]
      simp only [snoc_eq_iff]
      by_cases hinit : v = init w
      · subst hinit
        cases last w <;> simp
      · simp [hinit]
    · simp [hm2]

/-- Core linear relation on every basis vector `zVec m v`:
    `kPair (zVec m v) (zDual n w) = (1/4) * ∑ a b, kPair (zVec m v) (gCoord (n+2) (w a b))`. -/
lemma kPair_zVec_zDual_eq_quarter_sum (m n : ℕ) (v : Node m) (w : Node n) :
    kPair (zVec m v) (zDual n w) =
      (1 / 4 : ℝ) * (
        kPair (zVec m v) (gCoord (n + 2) (snoc (snoc w false) false)) +
        kPair (zVec m v) (gCoord (n + 2) (snoc (snoc w false) true)) +
        kPair (zVec m v) (gCoord (n + 2) (snoc (snoc w true) false)) +
        kPair (zVec m v) (gCoord (n + 2) (snoc (snoc w true) true))) := by
  rw [kPair_zVec_zDual]
  simp_rw [kPair_zVec_eq, kPair_eCoord_gCoord]
  by_cases hmn : m = n
  · subst hmn
    have hne : m + 1 ≠ m + 2 := by omega
    simp only [↓reduceDIte, hne, snoc_eq_iff]
    by_cases hvw : v = w
    · subst hvw; simp; norm_num
    · simp [hvw]
  · rw [dif_neg hmn]
    have hne2 : m + 2 ≠ n + 2 := by omega
    simp only [hne2, ↓reduceDIte]
    by_cases hm1 : m + 1 = n + 2
    · have hmn' : m = n + 1 := by omega
      subst hmn'
      simp only [↓reduceDIte]
      have hv : v = snoc (init v) (last v) := (snoc_init_last v).symm
      rw [hv]
      simp only [snoc_eq_iff]
      by_cases hinit : init v = w
      · subst hinit
        cases last v <;> simp
      · simp [hinit]
    · simp only [hm1, ↓reduceDIte]
      norm_num

/-- Level-`n` trace functional on rank-1 pairings `(φ, ψ)` where `φ` acts on `zVec` and `ψ` on `zDual`. -/
def betaRank1 (n : ℕ) (φ ψ : (K → ℝ) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ w : Node n, φ (zVec n w) * ψ (zDual n w)

/-- Exact rank-1 telescoping identity. -/
lemma betaRank1_sub (n : ℕ) (φ ψ : (K → ℝ) → ℝ)
    (hφ_y : ∀ u : Node (n + 2),
      φ (yVec n u) = bsign (last u) * φ (zVec (n + 1) (init u)) - φ (zVec n (init (init u))))
    (hψ_dual : ∀ w : Node (n + 1),
      ψ (zDual (n + 1) w) = (1 / 2 : ℝ) * (ψ (gCoord (n + 2) (snoc w false)) - ψ (gCoord (n + 2) (snoc w true))))
    (hψ_q : ∀ w : Node n,
      ψ (zDual n w) = (1 / 4 : ℝ) * (
        ψ (gCoord (n + 2) (snoc (snoc w false) false)) +
        ψ (gCoord (n + 2) (snoc (snoc w false) true)) +
        ψ (gCoord (n + 2) (snoc (snoc w true) false)) +
        ψ (gCoord (n + 2) (snoc (snoc w true) true)))) :
    betaRank1 (n + 1) φ ψ - betaRank1 n φ ψ =
      ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ u : Node (n + 2), φ (yVec n u) * ψ (gCoord (n + 2) u) := by
  unfold betaRank1
  have hsum2 : ∑ u : Node (n + 2), φ (yVec n u) * ψ (gCoord (n + 2) u) =
      ∑ w : Node n,
        (φ (yVec n (snoc (snoc w false) false)) * ψ (gCoord (n + 2) (snoc (snoc w false) false)) +
         φ (yVec n (snoc (snoc w false) true)) * ψ (gCoord (n + 2) (snoc (snoc w false) true)) +
         φ (yVec n (snoc (snoc w true) false)) * ψ (gCoord (n + 2) (snoc (snoc w true) false)) +
         φ (yVec n (snoc (snoc w true) true)) * ψ (gCoord (n + 2) (snoc (snoc w true) true))) := by
    rw [Fintype.sum_equiv (nodeSuccEquiv (n + 1)) _ (fun p =>
      φ (yVec n (snoc p.1 p.2)) * ψ (gCoord (n + 2) (snoc p.1 p.2))) (fun u => by simp [nodeSuccEquiv])]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_equiv (nodeSuccEquiv n) _ (fun p =>
      ∑ b : Bool, φ (yVec n (snoc (snoc p.1 p.2) b)) * ψ (gCoord (n + 2) (snoc (snoc p.1 p.2) b)))
      (fun u => by simp [nodeSuccEquiv])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [Fintype.sum_bool]
    ring
  have hsum1 : ∑ v : Node (n + 1), φ (zVec (n + 1) v) * ψ (zDual (n + 1) v) =
      ∑ w : Node n,
        (φ (zVec (n + 1) (snoc w false)) * ψ (zDual (n + 1) (snoc w false)) +
         φ (zVec (n + 1) (snoc w true)) * ψ (zDual (n + 1) (snoc w true))) := by
    rw [Fintype.sum_equiv (nodeSuccEquiv n) _ (fun p =>
      φ (zVec (n + 1) (snoc p.1 p.2)) * ψ (zDual (n + 1) (snoc p.1 p.2)))
      (fun u => by simp [nodeSuccEquiv])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [Fintype.sum_bool]
    ring
  rw [hsum1, hsum2]
  simp_rw [hφ_y, hψ_dual, hψ_q, init_snoc, last_snoc, bsign_false, bsign_true]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hp : ((2 : ℝ) ^ (n + 2))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * (1 / 4 : ℝ) := by
    rw [pow_add]; ring
  have hp1 : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * (1 / 2 : ℝ) := by
    rw [pow_succ]; ring
  rw [hp, hp1]
  ring

/-- Identity-operator telescoping: `∑ u : Node (n+2), kPair (yVec n u) (gCoord (n+2) u) = 0`. -/
lemma sum_kPair_yVec_gCoord (n : ℕ) :
    ∑ u : Node (n + 2), kPair (yVec n u) (gCoord (n + 2) u) = 0 := by
  have hsub : ∀ u : Node (n + 2), kPair (yVec n u) (gCoord (n + 2) u) = 0 := by
    intro u
    have hydef : yVec n u = fun t => bsign (last u) * zVec (n + 1) (init u) t - zVec n (init (init u)) t := rfl
    rw [hydef]
    have h1 := summable_mu_zVec_mul (n + 1) (init u) (gCoord (n + 2) u)
    have h2 := summable_mu_zVec_mul n (init (init u)) (gCoord (n + 2) u)
    have h1' : Summable (fun t => mu t * (bsign (last u) * zVec (n + 1) (init u) t) * gCoord (n + 2) u t) := by
      have : (fun t => mu t * (bsign (last u) * zVec (n + 1) (init u) t) * gCoord (n + 2) u t) =
          fun t => bsign (last u) * (mu t * zVec (n + 1) (init u) t * gCoord (n + 2) u t) := by
        funext t; ring
      rw [this]; exact h1.mul_left _
    rw [kPair_sub_left h1' h2, kPair_mul_left]
    rw [kPair_zVec_eq, kPair_zVec_eq]
    simp_rw [kPair_eCoord_gCoord]
    have hne1 : n + 1 + 2 ≠ n + 2 := by omega
    have hne2 : n + 1 ≠ n + 2 := by omega
    simp only [↓reduceDIte, hne1, hne2]
    set w := init (init u)
    set a := last (init u)
    set b := last u
    have hu : u = snoc (snoc w a) b := by
      have hinit : init u = snoc w a := (snoc_init_last (init u)).symm
      calc u = snoc (init u) b := (snoc_init_last u).symm
        _ = snoc (snoc w a) b := by rw [hinit]
    have hinit : init u = snoc w a := by rw [hu, init_snoc]
    rw [hinit, hu]
    simp only [snoc_eq_iff]
    cases a <;> cases b <;> simp [bsign]
  exact Finset.sum_eq_zero (fun u _ => hsub u)

/-!
### Block-averaged Szankowski vectors `yBlock` and duals `gBlock`
-/

/-- Block-averaged vector `yBlock n b ε t = ∑ u ∈ nablaBlock (n + 2) b, bsign (ε u) * yVec n u t`. -/
def yBlock (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool) (t : K) : ℝ :=
  ∑ u : nablaBlock (n + 2) b, bsign (ε u) * yVec n u.1 t

/-- Block-averaged dual `gBlock n b ε t = ∑ u ∈ nablaBlock (n + 2) b, bsign (ε u) * gCoord (n + 2) u t`. -/
def gBlock (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool) (t : K) : ℝ :=
  ∑ u : nablaBlock (n + 2) b, bsign (ε u) * gCoord (n + 2) u.1 t

/-- Key norm bound: `|gBlock n b ε t| ≤ 1` for every `t : K` (at most one `u ∈ B` meets `t`'s `Δ`-block!). -/
lemma abs_gBlock_le_one (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool) (t : K) :
    |gBlock n b ε t| ≤ 1 := by
  unfold gBlock
  by_cases hex : ∃ u₀ : nablaBlock (n + 2) b, gCoord (n + 2) u₀.1 t ≠ 0
  · rcases hex with ⟨u₀, hu₀⟩
    have huniq : ∀ u : nablaBlock (n + 2) b, u ≠ u₀ →
        bsign (ε u) * gCoord (n + 2) u.1 t = 0 := by
      intro u hne
      by_cases hg : gCoord (n + 2) u.1 t = 0
      · simp [hg]
      · exfalso
        have ht1 := gCoord_ne_zero_implies hu₀
        have ht2 := gCoord_ne_zero_implies hg
        simp only [fiberSet, Finset.mem_image, Finset.mem_univ, true_and] at ht1 ht2
        rcases ht1 with ⟨σ₁, hσ₁⟩
        rcases ht2 with ⟨σ₂, hσ₂⟩
        have heq := hσ₁.trans hσ₂.symm
        have ha : deltaIdxOf (n + 2) u₀.1 = deltaIdxOf (n + 2) u.1 := by
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact (Sigma.mk.inj_iff.mp h2).1
        have hd : deltaKey (n + 2) u₀.1 = deltaKey (n + 2) u.1 := congrArg Subtype.val ha
        have hn1 : nablaKey (n + 2) u₀.1 = b.1 := (mem_nablaBlock_iff (n + 2) b u₀.1).mp u₀.2
        have hn2 : nablaKey (n + 2) u.1 = b.1 := (mem_nablaBlock_iff (n + 2) b u.1).mp u.2
        have hu_eq : u₀.1 = u.1 := delta_nabla_unique hd (hn1.trans hn2.symm)
        exact hne (Subtype.ext hu_eq.symm)
    rw [Finset.sum_eq_single u₀ (fun u _ hne => huniq u hne) (fun h => absurd (Finset.mem_univ u₀) h)]
    rw [abs_mul, abs_bsign, one_mul]
    exact abs_gCoord_le_one (n + 2) u₀.1 t
  · push Not at hex
    have hzero : ∀ u : nablaBlock (n + 2) b, bsign (ε u) * gCoord (n + 2) u.1 t = 0 := by
      intro u; simp [hex u]
    rw [Finset.sum_eq_zero (fun u _ => hzero u)]
    norm_num

/-- Rademacher averaging reproduces the diagonal sum over `nablaBlock (n + 2) b`. -/
lemma avg_yBlock_gBlock (n : ℕ) (b : NablaIdx (n + 2)) (f g : Node (n + 2) → ℝ) :
    ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
      ∑ ε : nablaBlock (n + 2) b → Bool,
        (∑ u : nablaBlock (n + 2) b, bsign (ε u) * f u.1) *
        (∑ v : nablaBlock (n + 2) b, bsign (ε v) * g v.1) =
    ∑ u : nablaBlock (n + 2) b, f u.1 * g u.1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (nablaBlock (n + 2) b).card := by positivity
  have hsum : ∑ ε : nablaBlock (n + 2) b → Bool,
      (∑ u : nablaBlock (n + 2) b, bsign (ε u) * f u.1) *
      (∑ v : nablaBlock (n + 2) b, bsign (ε v) * g v.1) =
      (2 : ℝ) ^ (nablaBlock (n + 2) b).card * ∑ u : nablaBlock (n + 2) b, f u.1 * g u.1 := by
    calc ∑ ε : nablaBlock (n + 2) b → Bool,
          (∑ u : nablaBlock (n + 2) b, bsign (ε u) * f u.1) *
          (∑ v : nablaBlock (n + 2) b, bsign (ε v) * g v.1)
        = ∑ ε : nablaBlock (n + 2) b → Bool,
            ∑ u : nablaBlock (n + 2) b, ∑ v : nablaBlock (n + 2) b,
              (bsign (ε u) * bsign (ε v)) * (f u.1 * g v.1) := by
          refine Finset.sum_congr rfl (fun ε _ => ?_)
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by ring))
      _ = ∑ u : nablaBlock (n + 2) b, ∑ v : nablaBlock (n + 2) b,
            (∑ ε : nablaBlock (n + 2) b → Bool, bsign (ε u) * bsign (ε v)) * (f u.1 * g v.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.sum_mul]
      _ = ∑ u : nablaBlock (n + 2) b, ∑ v : nablaBlock (n + 2) b,
            (if u = v then (2 : ℝ) ^ (nablaBlock (n + 2) b).card else 0) * (f u.1 * g v.1) := by
          simp_rw [sum_bsign_mul_bsign, Fintype.card_coe]
      _ = ∑ u : nablaBlock (n + 2) b, (2 : ℝ) ^ (nablaBlock (n + 2) b).card * (f u.1 * g u.1) := by
          refine Finset.sum_congr rfl (fun u _ => by simp)
      _ = (2 : ℝ) ^ (nablaBlock (n + 2) b).card * ∑ u : nablaBlock (n + 2) b, f u.1 * g u.1 := by
          rw [Finset.mul_sum]
  rw [hsum, inv_mul_cancel_left₀ hpos.ne']

/-- Partitioning a sum over `Node (n + 2)` by `NablaIdx (n + 2)`. -/
lemma sum_node_eq_sum_nablaBlock {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Node (n + 2) → M) :
    ∑ u : Node (n + 2), f u =
      ∑ b : NablaIdx (n + 2), ∑ u : nablaBlock (n + 2) b, f u.1 := by
  have hbi : (Finset.univ : Finset (Node (n + 2))) =
      Finset.univ.biUnion (fun b : NablaIdx (n + 2) => nablaBlock (n + 2) b) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact ⟨nablaIdxOf (n + 2) u, mem_nablaBlock_self (n + 2) u⟩
  conv_lhs => rw [hbi]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun b _ => (Finset.sum_coe_sort (nablaBlock (n + 2) b) f).symm)
  · intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (mem_nablaBlock_iff (n + 2) b₁ u).mp hu₁
    have h2 := (mem_nablaBlock_iff (n + 2) b₂ u).mp hu₂
    exact hne (Subtype.ext (h1.symm.trans h2))

/-!
### Uniform pointwise weak-1-summability bound across all `t : K`
-/

/-- Generic bound for one suffix map `f : Node (n + 2) → Node m`. -/
lemma sum_nabla_avg_eCoord_map_le {n m : ℕ}
    (f : Node (n + 2) → Node m)
    (hconst : ∀ u v : Node (n + 2),
      nablaKey (n + 2) u = nablaKey (n + 2) v → deltaKey m (f u) = deltaKey m (f v))
    (hpre : ∀ S : Finset (Node m),
      (Finset.univ.filter (fun u : Node (n + 2) => f u ∈ S)).card ≤ 4 * S.card)
    (t : K) (ht1 : t.1 = m) :
    ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ b : NablaIdx (n + 2),
        ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord m (f u.1) t| ≤
      4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ (n + 2)) / (cWeight m * Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) := by
  subst ht1
  set a₀ := t.2.1
  have hbp_pos : 0 < blockProb t.1 a₀ := blockProb_pos t.1 a₀
  let goodB : Finset (NablaIdx (n + 2)) :=
    Finset.univ.filter (fun b => ∀ u ∈ nablaBlock (n + 2) b, f u ∈ deltaBlock t.1 a₀)
  have hterm_zero : ∀ b : NablaIdx (n + 2), b ∉ goodB →
      ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
        ∑ ε : nablaBlock (n + 2) b → Bool,
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| = 0 := by
    intro b hb
    simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    push Not at hb
    rcases hb with ⟨u₀, hu₀, hfu₀⟩
    have hall : ∀ u : nablaBlock (n + 2) b, eCoord t.1 (f u.1) t = 0 := by
      intro u
      have hnk : nablaKey (n + 2) u.1 = nablaKey (n + 2) u₀ := by
        have h1 : nablaKey (n + 2) u.1 = b.1 := (mem_nablaBlock_iff (n + 2) b u.1).mp u.2
        have h2 : nablaKey (n + 2) u₀ = b.1 := (mem_nablaBlock_iff (n + 2) b u₀).mp hu₀
        exact h1.trans h2.symm
      have hdk : deltaKey t.1 (f u.1) = deltaKey t.1 (f u₀) := hconst u.1 u₀ hnk
      have hne : deltaIdxOf t.1 (f u.1) ≠ a₀ := by
        intro heq
        apply hfu₀
        rw [mem_deltaBlock_iff, ← hdk]
        exact congrArg Subtype.val heq
      have hnotmem : t ∉ fiberSet t.1 (deltaIdxOf t.1 (f u.1)) := by
        intro hmem
        simp only [fiberSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨σ, hσ⟩
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
        exact hne (Sigma.mk.inj_iff.mp h2).1
      exact eCoord_eq_zero_of_not_mem hnotmem
    have hsum0 : ∀ ε : nablaBlock (n + 2) b → Bool,
        |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| = 0 := by
      intro ε
      rw [Finset.sum_eq_zero (fun u _ => by rw [hall u, mul_zero]), abs_zero]
    rw [Finset.sum_eq_zero (fun ε _ => hsum0 ε), mul_zero]
  have hterm_le : ∀ b ∈ goodB,
      ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
        ∑ ε : nablaBlock (n + 2) b → Bool,
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| ≤
        (blockProb t.1 a₀)⁻¹ * Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) := by
    intro b hb
    have hcs := avg_bsign_abs_le (fun u : nablaBlock (n + 2) b => eCoord t.1 (f u.1) t)
    simp only [Fintype.card_coe] at hcs
    refine hcs.trans ?_
    have hsq_le : ∑ u : nablaBlock (n + 2) b, (eCoord t.1 (f u.1) t) ^ 2 ≤
        ((nablaBlock (n + 2) b).card : ℝ) * ((blockProb t.1 a₀)⁻¹) ^ 2 := by
      have hpt : ∀ u : nablaBlock (n + 2) b, (eCoord t.1 (f u.1) t) ^ 2 ≤ ((blockProb t.1 a₀)⁻¹) ^ 2 := by
        intro u
        simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hfu : f u.1 ∈ deltaBlock t.1 a₀ := hb u.1 u.2
        have ha : deltaIdxOf t.1 (f u.1) = a₀ := Subtype.ext ((mem_deltaBlock_iff t.1 a₀ (f u.1)).mp hfu)
        unfold eCoord
        rw [ha, mul_pow]
        have hg : (gCoord t.1 (f u.1) t) ^ 2 ≤ 1 := by
          have h1 := abs_gCoord_le_one t.1 (f u.1) t
          have h0 := abs_nonneg (gCoord t.1 (f u.1) t)
          have hsq : |gCoord t.1 (f u.1) t| ^ 2 ≤ 1 ^ 2 := by nlinarith
          rwa [sq_abs, one_pow] at hsq
        nlinarith [sq_nonneg ((blockProb t.1 a₀)⁻¹)]
      calc ∑ u : nablaBlock (n + 2) b, (eCoord t.1 (f u.1) t) ^ 2
          ≤ ∑ _u : nablaBlock (n + 2) b, ((blockProb t.1 a₀)⁻¹) ^ 2 :=
            Finset.sum_le_sum (fun u _ => hpt u)
        _ = ((nablaBlock (n + 2) b).card : ℝ) * ((blockProb t.1 a₀)⁻¹) ^ 2 := by simp
    calc Real.sqrt (∑ u : nablaBlock (n + 2) b, (eCoord t.1 (f u.1) t) ^ 2)
        ≤ Real.sqrt (((nablaBlock (n + 2) b).card : ℝ) * ((blockProb t.1 a₀)⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) * (blockProb t.1 a₀)⁻¹ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hbp_pos.le)]
      _ = (blockProb t.1 a₀)⁻¹ * Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) := mul_comm _ _
  have hsum_restrict :
      ∑ b : NablaIdx (n + 2),
        ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| =
      ∑ b ∈ goodB,
        ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| := by
    symm
    exact Finset.sum_subset (Finset.subset_univ goodB) (fun b _ hb => hterm_zero b hb)
  have hmin_pos : 0 < Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by positivity
  have hsqrt_le : ∀ b : NablaIdx (n + 2),
      Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) ≤
        ((nablaBlock (n + 2) b).card : ℝ) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by
    intro b
    have hge_nat : 2 ^ ((n - 1) / 12) ≤ (nablaBlock (n + 2) b).card := by
      have h1 := card_nablaBlock_ge (n + 2) b
      have hsub : n + 2 - 3 = n - 1 := by omega
      rwa [hsub] at h1
    have hge : (2 : ℝ) ^ ((n - 1) / 12) ≤ ((nablaBlock (n + 2) b).card : ℝ) := by
      exact_mod_cast hge_nat
    have hsq_ge : Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) ≤ Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) :=
      Real.sqrt_le_sqrt hge
    rw [le_div_iff₀ hmin_pos]
    calc Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) * Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))
        ≤ Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) * Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsq_ge (Real.sqrt_nonneg _)
      _ = ((nablaBlock (n + 2) b).card : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hcard_good_le : ∑ b ∈ goodB, (nablaBlock (n + 2) b).card ≤ 4 * (deltaBlock t.1 a₀).card := by
    have hdisj : (goodB : Set (NablaIdx (n + 2))).PairwiseDisjoint (fun b => nablaBlock (n + 2) b) := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      have h1 := (mem_nablaBlock_iff (n + 2) b₁ u).mp hu₁
      have h2 := (mem_nablaBlock_iff (n + 2) b₂ u).mp hu₂
      exact hne (Subtype.ext (h1.symm.trans h2))
    rw [← Finset.card_biUnion hdisj]
    have hsub : goodB.biUnion (fun b => nablaBlock (n + 2) b) ⊆
        Finset.univ.filter (fun u : Node (n + 2) => f u ∈ deltaBlock t.1 a₀) := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨b, hb, hub⟩
      simp only [goodB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb u hub
    exact (Finset.card_le_card hsub).trans (hpre (deltaBlock t.1 a₀))
  have hcard_good_real :
      ∑ b ∈ goodB, ((nablaBlock (n + 2) b).card : ℝ) ≤ 4 * ((deltaBlock t.1 a₀).card : ℝ) := by
    exact_mod_cast hcard_good_le
  calc ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool,
              |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t|
      = ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b ∈ goodB,
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool,
              |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord t.1 (f u.1) t| := by
        rw [hsum_restrict]
    _ ≤ ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b ∈ goodB, (blockProb t.1 a₀)⁻¹ * Real.sqrt ((nablaBlock (n + 2) b).card : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ ≤ ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b ∈ goodB, (blockProb t.1 a₀)⁻¹ * (((nablaBlock (n + 2) b).card : ℝ) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hsqrt_le b) (inv_nonneg.mpr hbp_pos.le)
    _ = ((2 : ℝ) ^ (n + 2))⁻¹ * (blockProb t.1 a₀)⁻¹ / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) *
        ∑ b ∈ goodB, ((nablaBlock (n + 2) b).card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
        ring
    _ ≤ ((2 : ℝ) ^ (n + 2))⁻¹ * (blockProb t.1 a₀)⁻¹ / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) *
        (4 * ((deltaBlock t.1 a₀).card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hcard_good_real (by positivity)
    _ = 4 * ((2 : ℝ) ^ t.1 / (2 : ℝ) ^ (n + 2)) / (cWeight t.1 * Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) := by
        have ha_ne : ((deltaBlock t.1 a₀).card : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (card_deltaBlock_pos t.1 a₀)).ne'
        have hc_ne : cWeight t.1 ≠ 0 := (cWeight_pos t.1).ne'
        have h2t : (2 : ℝ) ^ t.1 ≠ 0 := by positivity
        have h2n : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
        unfold blockProb
        field_simp [ha_ne, hc_ne, h2t, h2n, hmin_pos.ne']

lemma yBlock_eq_zero_of_level_ne {n : ℕ} {b : NablaIdx (n + 2)}
    {ε : nablaBlock (n + 2) b → Bool} {t : K}
    (h1 : t.1 ≠ n + 1) (h2 : t.1 ≠ n + 2) (h3 : t.1 ≠ n + 3) :
    yBlock n b ε t = 0 := by
  unfold yBlock
  refine Finset.sum_eq_zero (fun u _ => ?_)
  have hy : yVec n u.1 t = 0 := by
    rw [yVec_eq_nine_terms]
    have he0 : ∀ {m : ℕ} (v : Node m), t.1 ≠ m → eCoord m v t = 0 := by
      intro m v hne
      apply eCoord_eq_zero_of_not_mem
      intro hm
      simp only [fiberSet, Finset.mem_image, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨σ, hσ⟩
      exact hne (congrArg Sigma.fst hσ).symm
    simp [he0 _ h1, he0 _ h2, he0 _ h3]
  rw [hy, mul_zero]

lemma sum_nabla_avg_yBlock_le {n : ℕ} (hn : 1 ≤ n) (t : K) :
    ((2 : ℝ) ^ (n + 2))⁻¹ *
      ∑ b : NablaIdx (n + 2),
        ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t| ≤
      if t.1 = n + 1 ∨ t.1 = n + 2 ∨ t.1 = n + 3 then
        80 * (((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ)) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))
      else 0 := by
  by_cases hlev : t.1 = n + 1 ∨ t.1 = n + 2 ∨ t.1 = n + 3
  · rw [if_pos hlev]
    have hsplit : ∀ (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool),
        |yBlock n b ε t| ≤
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev false u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev true u.1) t| +
          2 * |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous false u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous true u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false false u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false true u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true false u.1) t| +
          |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true true u.1) t| := by
      intro b ε
      rcases b.2 with ⟨v₀, hv₀⟩
      have hlast_const : ∀ u : nablaBlock (n + 2) b, last u.1 = last v₀ := by
        intro u
        have hnk : nablaKey (n + 2) u.1 = nablaKey (n + 2) v₀ :=
          ((mem_nablaBlock_iff (n + 2) b u.1).mp u.2).trans hv₀.symm
        rw [nablaKey_eq_iff] at hnk
        exact hnk.2 ⟨n + 1, by omega⟩ (by simp [inBucket])
      have hexp : yBlock n b ε t =
          -(∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev false u.1) t) +
          (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev true u.1) t) -
          2 * (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t) -
          (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous false u.1) t) -
          (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous true u.1) t) +
          bsign (last v₀) * (
            (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false false u.1) t) +
            (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false true u.1) t) +
            (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true false u.1) t) +
            (∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true true u.1) t)) := by
        unfold yBlock
        simp_rw [yVec_eq_nine_terms, hlast_const]
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [hexp]
      set s1 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev false u.1) t
      set s2 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev true u.1) t
      set s3 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t
      set s4 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous false u.1) t
      set s5 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous true u.1) t
      set s6 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false false u.1) t
      set s7 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false true u.1) t
      set s8 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true false u.1) t
      set s9 := ∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true true u.1) t
      have htri : |-s1 + s2 - 2 * s3 - s4 - s5 + bsign (last v₀) * (s6 + s7 + s8 + s9)| ≤
          |-s1| + |s2| + |2 * s3| + |s4| + |s5| + |bsign (last v₀) * (s6 + s7 + s8 + s9)| := by
        have hA := abs_add_le (-s1 + s2 - 2 * s3 - s4 - s5) (bsign (last v₀) * (s6 + s7 + s8 + s9))
        have hB := abs_sub (-s1 + s2 - 2 * s3 - s4) s5
        have hC := abs_sub (-s1 + s2 - 2 * s3) s4
        have hD := abs_sub (-s1 + s2) (2 * s3)
        have hE := abs_add_le (-s1) s2
        linarith
      have h69 : |bsign (last v₀) * (s6 + s7 + s8 + s9)| ≤ |s6| + |s7| + |s8| + |s9| := by
        rw [abs_mul, abs_bsign, one_mul]
        have hA := abs_add_le (s6 + s7 + s8) s9
        have hB := abs_add_le (s6 + s7) s8
        have hC := abs_add_le s6 s7
        linarith
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      linarith
    have hzero_map : ∀ {m : ℕ} (f : Node (n + 2) → Node m), t.1 ≠ m →
        ((2 : ℝ) ^ (n + 2))⁻¹ *
          ∑ b : NablaIdx (n + 2),
            ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
              ∑ ε : nablaBlock (n + 2) b → Bool,
                |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord m (f u.1) t| = 0 := by
      intro m f hne
      have he0 : ∀ u : Node (n + 2), eCoord m (f u) t = 0 := by
        intro u
        apply eCoord_eq_zero_of_not_mem
        intro hm
        simp only [fiberSet, Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨σ, hσ⟩
        exact hne (congrArg Sigma.fst hσ).symm
      simp [he0]
    set B := (((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ)) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))
    have havg : ∀ {m : ℕ} (f : Node (n + 2) → Node m),
        (∀ u v : Node (n + 2), nablaKey (n + 2) u = nablaKey (n + 2) v → deltaKey m (f u) = deltaKey m (f v)) →
        (∀ S : Finset (Node m), (Finset.univ.filter (fun u : Node (n + 2) => f u ∈ S)).card ≤ 4 * S.card) →
        m ≤ n + 3 →
        ((2 : ℝ) ^ (n + 2))⁻¹ *
          ∑ b : NablaIdx (n + 2),
            ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
              ∑ ε : nablaBlock (n + 2) b → Bool,
                |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord m (f u.1) t| ≤ 8 * B := by
      intro m f hconst hpre hmle
      by_cases htm : t.1 = m
      · have hbd := sum_nabla_avg_eCoord_map_le f hconst hpre t htm
        refine hbd.trans ?_
        have hpow_le : (2 : ℝ) ^ m / (2 : ℝ) ^ (n + 2) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n + 3) :=
            pow_le_pow_right₀ (by norm_num) hmle
          have h23 : (2 : ℝ) ^ (n + 3) = 2 * (2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
          linarith
        have hcw : (cWeight m)⁻¹ = ((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ) := by
          rw [htm, cWeight, one_div, inv_inv]
        have hrew : 4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ (n + 2)) / (cWeight m * Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) =
            4 * ((2 : ℝ) ^ m / (2 : ℝ) ^ (n + 2)) * (cWeight m)⁻¹ / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by
          ring
        rw [hrew, hcw]
        have h8B : 8 * B = 8 * (((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ)) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by
          simp only [B]; ring
        rw [h8B]
        have hpos1 : 0 ≤ (((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ)) := by positivity
        have hpos2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := Real.sqrt_nonneg _
        apply div_le_div_of_nonneg_right _ hpos2
        nlinarith
      · rw [hzero_map f htm]
        positivity
    have hB1 := havg (mapPrev false) (fun u v h => deltaKey_mapPrev_const hn false h)
      (card_preimage_mapPrev_le false) (by omega)
    have hB2 := havg (mapPrev true) (fun u v h => deltaKey_mapPrev_const hn true h)
      (card_preimage_mapPrev_le true) (by omega)
    have hB3 := havg mapSib (fun u v h => deltaKey_mapSib_const h)
      card_preimage_mapSib_le (by omega)
    have hB4 := havg (mapCous false) (fun u v h => deltaKey_mapCous_const false h)
      (card_preimage_mapCous_le false) (by omega)
    have hB5 := havg (mapCous true) (fun u v h => deltaKey_mapCous_const true h)
      (card_preimage_mapCous_le true) (by omega)
    have hB6 := havg (mapNext false false) (fun u v h => deltaKey_mapNext_const false false h)
      (card_preimage_mapNext_le false false) (by omega)
    have hB7 := havg (mapNext false true) (fun u v h => deltaKey_mapNext_const false true h)
      (card_preimage_mapNext_le false true) (by omega)
    have hB8 := havg (mapNext true false) (fun u v h => deltaKey_mapNext_const true false h)
      (card_preimage_mapNext_le true false) (by omega)
    have hB9 := havg (mapNext true true) (fun u v h => deltaKey_mapNext_const true true h)
      (card_preimage_mapNext_le true true) (by omega)
    have hstep : ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t| ≤
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev false u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev true u.1) t| +
        2 * (((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t|) +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous false u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous true u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false false u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false true u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true false u.1) t| +
        ((2 : ℝ) ^ (n + 2))⁻¹ * ∑ b : NablaIdx (n + 2), ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
          ∑ ε : nablaBlock (n + 2) b → Bool,
            |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true true u.1) t| := by
      have h1 : ∀ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t| ≤
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool,
              (|∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev false u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 1) (mapPrev true u.1) t| +
               2 * |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous false u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapCous true u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false false u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext false true u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true false u.1) t| +
               |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 3) (mapNext true true u.1) t|) := by
        intro b
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => hsplit b ε) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (NablaIdx (n + 2)))) (fun b _ => h1 b))
        (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 2))⁻¹)
      refine h2.trans (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      have hfactor : ∑ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            (2 * ∑ ε : nablaBlock (n + 2) b → Bool,
              |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t|) =
          2 * ∑ b : NablaIdx (n + 2),
            ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
              ∑ ε : nablaBlock (n + 2) b → Bool,
                |∑ u : nablaBlock (n + 2) b, bsign (ε u) * eCoord (n + 2) (mapSib u.1) t| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hfactor]
      ring
    have h80 : 80 * (((t.1 + 1 : ℕ) : ℝ) * ((t.1 + 2 : ℕ) : ℝ)) /
        Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) = 80 * B := by
      simp only [B]; ring
    rw [h80]
    linarith
  · rw [if_neg hlev]
    push Not at hlev
    have h0 : ∀ (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool),
        |yBlock n b ε t| = 0 := by
      intro b ε
      rw [yBlock_eq_zero_of_level_ne hlev.1 hlev.2.1 hlev.2.2, abs_zero]
    simp [h0]

/-- Scaling sequence `alphaWeight n = (2 : ℝ)⁻¹ ^ (n / 48)` tending to `0`. -/
def alphaWeight (n : ℕ) : ℝ := ((2 : ℝ) ^ (n / 48))⁻¹

lemma alphaWeight_pos (n : ℕ) : 0 < alphaWeight n := by
  unfold alphaWeight; positivity

lemma alphaWeight_le_one (n : ℕ) : alphaWeight n ≤ 1 := by
  unfold alphaWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma nat_le_two_pow (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith

lemma tendsto_alphaWeight : Filter.Tendsto alphaWeight Filter.atTop (nhds 0) := by
  unfold alphaWeight
  have hpow : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (n / 48)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt b
    refine ⟨48 * k, fun n hn => ?_⟩
    have hdiv : k ≤ n / 48 := by omega
    have h1 := nat_le_two_pow k
    have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n / 48) := pow_le_pow_right₀ (by norm_num) hdiv
    linarith
  exact tendsto_inv_atTop_zero.comp hpow

lemma sq_add_two_le_five_mul_two_pow (q : ℕ) :
    ((q : ℝ) + 2) ^ 2 ≤ 5 * (2 : ℝ) ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num
    · have hge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      have hsq : ((k : ℝ) + 3) ^ 2 ≤ 2 * ((k : ℝ) + 2) ^ 2 := by nlinarith
      have hcast : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
      have h2 : 5 * (2 : ℝ) ^ (k + 1) = 2 * (5 * (2 : ℝ) ^ k) := by rw [pow_succ]; ring
      rw [hcast, h2]
      linarith

/-- Explicit uniform constant bounding `alphaWeight n⁻¹ * (80 * (m+1)*(m+2) / √(2^((n-1)/12)))`. -/
lemma uniform_decay_term_le (n m : ℕ) (hm : m ≤ n + 3) :
    (alphaWeight n)⁻¹ * (80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) /
      Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) ≤ 2000000 := by
  have h1 : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) ^ 2 := by
    have ha : ((m + 1 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n + 5)
    have hb : ((m + 2 : ℕ) : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 5)
    nlinarith
  have hroot : (2 : ℝ) ^ ((n - 1) / 24) ≤ Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n - 1) / 24))]
    apply Real.sqrt_le_sqrt
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hratio : (2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) ≤
      2 * ((2 : ℝ) ^ (n / 48))⁻¹ := by
    have hpos : 0 < Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by positivity
    rw [div_le_iff₀ hpos]
    have hexp : 2 * (n / 48) ≤ (n - 1) / 24 + 1 := by omega
    have hpow : (2 : ℝ) ^ (2 * (n / 48)) ≤ (2 : ℝ) ^ ((n - 1) / 24 + 1) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hlhs : (2 : ℝ) ^ (n / 48) = (2 : ℝ) ^ (2 * (n / 48)) * ((2 : ℝ) ^ (n / 48))⁻¹ := by
      rw [two_mul, pow_add]; field_simp
    have hrhs : 2 * ((2 : ℝ) ^ (n / 48))⁻¹ * (2 : ℝ) ^ ((n - 1) / 24) =
        (2 : ℝ) ^ ((n - 1) / 24 + 1) * ((2 : ℝ) ^ (n / 48))⁻¹ := by
      rw [pow_succ]; ring
    calc (2 : ℝ) ^ (n / 48)
        = (2 : ℝ) ^ (2 * (n / 48)) * ((2 : ℝ) ^ (n / 48))⁻¹ := hlhs
      _ ≤ (2 : ℝ) ^ ((n - 1) / 24 + 1) * ((2 : ℝ) ^ (n / 48))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 * ((2 : ℝ) ^ (n / 48))⁻¹ * (2 : ℝ) ^ ((n - 1) / 24) := hrhs.symm
      _ ≤ 2 * ((2 : ℝ) ^ (n / 48))⁻¹ * Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
  have hpoly : ((n + 5 : ℕ) : ℝ) ^ 2 ≤ 12000 * (2 : ℝ) ^ (n / 48) := by
    set q := n / 48
    have hnq : n + 5 ≤ 48 * (q + 2) := by omega
    have hnq_r : ((n + 5 : ℕ) : ℝ) ≤ 48 * ((q : ℝ) + 2) := by exact_mod_cast hnq
    have hq2 := sq_add_two_le_five_mul_two_pow q
    have h0 : 0 ≤ ((n + 5 : ℕ) : ℝ) := by positivity
    nlinarith
  have hrew : (alphaWeight n)⁻¹ * (80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) /
      Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) =
      80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) := by
    unfold alphaWeight
    rw [inv_inv]
    ring
  rw [hrew]
  have hpos_r : 0 ≤ (2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)) := by positivity
  have hstep1 : 80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
      ((2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) ≤
      80 * ((n + 5 : ℕ) : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ (n / 48))⁻¹) := by
    have ha : 80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ 80 * ((n + 5 : ℕ) : ℝ) ^ 2 := by
      linarith
    calc 80 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12)))
        ≤ 80 * ((n + 5 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ (n / 48) / Real.sqrt ((2 : ℝ) ^ ((n - 1) / 12))) :=
          mul_le_mul_of_nonneg_right ha hpos_r
      _ ≤ 80 * ((n + 5 : ℕ) : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ (n / 48))⁻¹) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
  have hstep2 : 80 * ((n + 5 : ℕ) : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ (n / 48))⁻¹) ≤ 2000000 := by
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ 160 * ((2 : ℝ) ^ (n / 48))⁻¹)
    have h2ne : (2 : ℝ) ^ (n / 48) ≠ 0 := by positivity
    have hsimp1 : ((n + 5 : ℕ) : ℝ) ^ 2 * (160 * ((2 : ℝ) ^ (n / 48))⁻¹) =
        80 * ((n + 5 : ℕ) : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ (n / 48))⁻¹) := by ring
    have hsimp2 : 12000 * (2 : ℝ) ^ (n / 48) * (160 * ((2 : ℝ) ^ (n / 48))⁻¹) = 1920000 := by
      field_simp [h2ne]; norm_num
    linarith
  exact hstep1.trans hstep2

/-- Uniform bound over ALL levels `n ≥ 1` at any fixed `t : K` (at most 3 levels contribute). -/
lemma sum_range_yBlock_le (N : ℕ) (t : K) :
    ∑ n ∈ Finset.Ico 1 N,
      (alphaWeight n)⁻¹ * ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t| ≤ 6000000 := by
  let hit : Finset ℕ := ({t.1 - 1, t.1 - 2, t.1 - 3} : Finset ℕ)
  have hterm : ∀ n ∈ Finset.Ico 1 N,
      (alphaWeight n)⁻¹ * ((2 : ℝ) ^ (n + 2))⁻¹ *
        ∑ b : NablaIdx (n + 2),
          ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
            ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t| ≤
        if n ∈ hit then (2000000 : ℝ) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hbd := mul_le_mul_of_nonneg_left (sum_nabla_avg_yBlock_le hn1 t)
      (inv_nonneg.mpr (alphaWeight_pos n).le)
    rw [← mul_assoc] at hbd
    by_cases hlev : t.1 = n + 1 ∨ t.1 = n + 2 ∨ t.1 = n + 3
    · have hmem : n ∈ hit := by
        simp only [hit, Finset.mem_insert, Finset.mem_singleton]
        rcases hlev with h | h | h <;> omega
      rw [if_pos hlev] at hbd
      rw [if_pos hmem]
      exact hbd.trans (uniform_decay_term_le n t.1 (by rcases hlev with h | h | h <;> omega))
    · rw [if_neg hlev, mul_zero] at hbd
      split_ifs
      · linarith
      · exact hbd
  calc ∑ n ∈ Finset.Ico 1 N,
        (alphaWeight n)⁻¹ * ((2 : ℝ) ^ (n + 2))⁻¹ *
          ∑ b : NablaIdx (n + 2),
            ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
              ∑ ε : nablaBlock (n + 2) b → Bool, |yBlock n b ε t|
      ≤ ∑ n ∈ Finset.Ico 1 N, (if n ∈ hit then (2000000 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ n ∈ (Finset.Ico 1 N).filter (· ∈ hit), (2000000 : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ = (((Finset.Ico 1 N).filter (· ∈ hit)).card : ℝ) * 2000000 := by simp
    _ ≤ (hit.card : ℝ) * 2000000 := by
        have hsub : (Finset.Ico 1 N).filter (· ∈ hit) ⊆ hit := fun n hn => (Finset.mem_filter.mp hn).2
        have hcle : (((Finset.Ico 1 N).filter (· ∈ hit)).card : ℝ) ≤ (hit.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
    _ ≤ 3 * 2000000 := by
        have hc3 : hit.card ≤ 3 := by
          calc hit.card ≤ ({t.1 - 2, t.1 - 3} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({t.1 - 3} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le (t.1 - 2) {t.1 - 3}]
            _ = 3 := by simp
        have hc3r : (hit.card : ℝ) ≤ 3 := by exact_mod_cast hc3
        linarith
    _ = 6000000 := by norm_num

/-- Also bound the level-1 base terms `zVec 1 w` uniformly at every `t : K`. -/
lemma sum_zVec_one_le (t : K) :
    (1 / 2 : ℝ) * ∑ w : Node 1, |zVec 1 w t| ≤ 10000 := by
  have hz : ∀ w : Node 1, |zVec 1 w t| ≤ 10000 := by
    intro w
    have he : ∀ (m : ℕ) (v : Node m), m ≤ 3 → |eCoord m v t| ≤ 160 := by
      intro m v hm
      unfold eCoord
      rw [abs_mul, abs_inv, abs_of_pos (blockProb_pos m (deltaIdxOf m v))]
      have hg := abs_gCoord_le_one m v t
      have hbp_ge : (1 / 160 : ℝ) ≤ blockProb m (deltaIdxOf m v) := by
        unfold blockProb cWeight
        have ha : (1 : ℝ) ≤ ((deltaBlock m (deltaIdxOf m v)).card : ℝ) := by
          exact_mod_cast card_deltaBlock_pos m (deltaIdxOf m v)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : m + 1 ≤ 4)
        have hm2 : ((m + 2 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : m + 2 ≤ 5)
        have hpow : (2 : ℝ) ^ m ≤ 8 := by
          have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hm
          linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        have hc_ge : (1 / 20 : ℝ) ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have hnum : (1 / 20 : ℝ) ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
            ((deltaBlock m (deltaIdxOf m v)).card : ℝ) := by
          nlinarith
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have hinv : (blockProb m (deltaIdxOf m v))⁻¹ ≤ 160 := by
        rw [inv_le_comm₀ (blockProb_pos m (deltaIdxOf m v)) (by norm_num)]
        linarith
      calc (blockProb m (deltaIdxOf m v))⁻¹ * |gCoord m v t|
          ≤ (blockProb m (deltaIdxOf m v))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr (blockProb_pos m (deltaIdxOf m v)).le)
        _ ≤ 160 := by linarith
    unfold zVec
    have h1 := he 2 (snoc w false) (by omega)
    have h2 := he 2 (snoc w true) (by omega)
    have h3 := he 3 (snoc (snoc w false) false) (by omega)
    have h4 := he 3 (snoc (snoc w false) true) (by omega)
    have h5 := he 3 (snoc (snoc w true) false) (by omega)
    have h6 := he 3 (snoc (snoc w true) true) (by omega)
    have ht1 := abs_add_le (eCoord 2 (snoc w false) t - eCoord 2 (snoc w true) t +
      eCoord 3 (snoc (snoc w false) false) t + eCoord 3 (snoc (snoc w false) true) t +
      eCoord 3 (snoc (snoc w true) false) t) (eCoord 3 (snoc (snoc w true) true) t)
    have ht2 := abs_add_le (eCoord 2 (snoc w false) t - eCoord 2 (snoc w true) t +
      eCoord 3 (snoc (snoc w false) false) t + eCoord 3 (snoc (snoc w false) true) t)
      (eCoord 3 (snoc (snoc w true) false) t)
    have ht3 := abs_add_le (eCoord 2 (snoc w false) t - eCoord 2 (snoc w true) t +
      eCoord 3 (snoc (snoc w false) false) t) (eCoord 3 (snoc (snoc w false) true) t)
    have ht4 := abs_add_le (eCoord 2 (snoc w false) t - eCoord 2 (snoc w true) t)
      (eCoord 3 (snoc (snoc w false) false) t)
    have ht5 := abs_sub (eCoord 2 (snoc w false) t) (eCoord 2 (snoc w true) t)
    linarith
  calc (1 / 2 : ℝ) * ∑ w : Node 1, |zVec 1 w t|
      ≤ (1 / 2 : ℝ) * ∑ _w : Node 1, (10000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hz w) (by norm_num)
    _ = 10000 := by simp

end

end MO220190
end ModSzankowski

section ModOperatorSpace

/-!
# Operator space `X`, 1-summing dual operator `U`, and Szankowski rank-1 sequence

Clean-room formalization of the Banach space `X = X1 × X2` (`X1 = C0 ⧸ N1`, `X2 = L1 ⧸ N2`),
the operator `U : X →L[ℝ] X` whose dual `U*` is 1-summing with constant `1`, the enumerated
sequence `(alphaSeq, dualSeq, vecSeq)` satisfying:
1. `alphaSeq j > 0`, `alphaSeq j ≤ 1`, `alphaSeq j → 0`,
2. `‖vecSeq j‖ ≤ 1`,
3. weak 1-summability `∑' j, |dualSeq j x| ≤ 6010000 * ‖x‖`,
4. zero-operator condition `HasSum (fun j => alphaSeq j • (dualSeq j x • vecSeq j)) 0`,
5. unit trace `HasSum (fun j => alphaSeq j * dualSeq j (U (vecSeq j))) 1`,
6. explicit increasing finite-dimensional filtration `Xsub : ℕ → Submodule ℝ X` with dense union.
-/

open scoped BigOperators
open Filter Topology

namespace MO220190

noncomputable section

/-!
### Section 1: Spaces `L1`, `Linf`, `C0`, and finite-support constructors
-/

abbrev L1 := ↥(lp (fun _ : K => ℝ) 1)
abbrev Linf := ↥(lp (fun _ : K => ℝ) ⊤)

lemma norm_L1_eq_tsum (h : L1) : ‖h‖ = ∑' t : K, |h t| := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h1 h]
  simp [Real.norm_eq_abs]

lemma summable_abs_L1 (h : L1) : Summable (fun t : K => |h t|) := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  have hm := (memℓp_gen_iff h1).mp h.2
  simpa [Real.norm_eq_abs] using hm

/-- Closed subspace `c_0(K) ⊂ ℓ^∞(K)` of functions vanishing at infinity. -/
def C0Sub : Submodule ℝ Linf where
  carrier := {f : Linf | Tendsto (fun t : K => f t) cofinite (nhds 0)}
  add_mem' := by
    intro f g hf hg
    change Tendsto (fun t : K => (f + g : Linf) t) cofinite (nhds 0)
    simpa using hf.add hg
  zero_mem' := by
    change Tendsto (fun t : K => (0 : Linf) t) cofinite (nhds 0)
    simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := cofinite)
  smul_mem' := by
    intro c f hf
    change Tendsto (fun t : K => (c • f : Linf) t) cofinite (nhds 0)
    simpa using hf.const_mul c

lemma isClosed_C0Sub : IsClosed (C0Sub : Set Linf) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  change Tendsto (fun t : K => f t) cofinite (nhds 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (ε / 2) (by linarith) with ⟨N, hN⟩
  have hN0 : dist (u N) f < ε / 2 := hN N le_rfl
  have huN : Tendsto (fun t : K => u N t) cofinite (nhds 0) := hu N
  rw [Metric.tendsto_nhds] at huN
  filter_upwards [huN (ε / 2) (by linarith)] with t ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  have hdiff : |(u N t) - f t| ≤ ‖u N - f‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) (u N - f) t
  have hdist : ‖u N - f‖ < ε / 2 := by simpa [dist_eq_norm] using hN0
  have htri : |f t| ≤ |f t - u N t| + |u N t| := by
    simpa [sub_add_cancel] using abs_add_le (f t - u N t) (u N t)
  rw [abs_sub_comm] at htri
  linarith

instance : IsClosed (C0Sub : Set Linf) := isClosed_C0Sub

abbrev C0 := ↥C0Sub

instance : CompleteSpace C0 := isClosed_C0Sub.completeSpace_coe

lemma abs_C0_apply_le (g : C0) (t : K) : |g.1 t| ≤ ‖g‖ := by
  have h := lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) g.1 t
  simpa [Real.norm_eq_abs] using h

/-- Construct an element of `C0` from a function vanishing outside a `Finset K`. -/
def mkC0Fin (f : K → ℝ) (S : Finset K) (hS : ∀ t, t ∉ S → f t = 0) : C0 :=
  ⟨(⟨f, by
      show Memℓp f ⊤
      rw [memℓp_infty_iff]
      refine ⟨∑ t ∈ S, |f t|, ?_⟩
      rintro _ ⟨t, rfl⟩
      simp only [Real.norm_eq_abs]
      by_cases ht : t ∈ S
      · exact Finset.single_le_sum (fun x _ => abs_nonneg (f x)) ht
      · rw [hS t ht, abs_zero]
        exact Finset.sum_nonneg (fun x _ => abs_nonneg (f x))⟩ : Linf), by
      change Tendsto f cofinite (nhds 0)
      rw [tendsto_nhds]
      intro U hU h0
      change ∀ᶠ t : K in cofinite, f t ∈ U
      rw [Filter.eventually_cofinite]
      refine (S.finite_toSet).subset ?_
      intro t ht
      by_contra hnot
      exact ht (by simpa [hS t hnot] using h0)⟩

lemma mkC0Fin_apply (f : K → ℝ) (S : Finset K) (hS : ∀ t, t ∉ S → f t = 0) (t : K) :
    (mkC0Fin f S hS).1 t = f t := rfl

lemma norm_mkC0Fin_le (f : K → ℝ) (S : Finset K) (hS : ∀ t, t ∉ S → f t = 0) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ t, |f t| ≤ M) : ‖mkC0Fin f S hS‖ ≤ M := by
  change ‖(mkC0Fin f S hS).1‖ ≤ M
  refine lp.norm_le_of_forall_le hM (fun t => ?_)
  rw [Real.norm_eq_abs, mkC0Fin_apply]
  exact hf t

/-- Standard unit vector `e_t ∈ C0`. -/
def basisC0 (t : K) : C0 :=
  mkC0Fin (fun s => if s = t then 1 else 0) {t} (by
    intro s hs
    simp only [Finset.mem_singleton] at hs
    simp [hs])

lemma basisC0_apply (t s : K) : (basisC0 t).1 s = if s = t then 1 else 0 := rfl

/-- Standard unit vector `e_t ∈ L1`. -/
def basisL1 (t : K) : L1 := lp.single 1 t 1

lemma norm_basisL1 (t : K) : ‖basisL1 t‖ = 1 := by
  simp [basisL1, lp.norm_single]

lemma lp_single_eq_smul_basisL1 (t : K) (c : ℝ) :
    lp.single (E := fun _ : K => ℝ) 1 t c = c • basisL1 t := by
  ext s
  simp only [basisL1, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h]

/-!
### Section 2: Finite-support lemmas for Szankowski functions
-/

lemma mem_levelSet_iff (m : ℕ) (t : K) : t ∈ levelSet m ↔ t.1 = m := by
  unfold levelSet
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨a, σ, rfl⟩; rfl
  · intro h
    rcases t with ⟨m', a, σ⟩
    dsimp only at h
    subst h
    exact ⟨a, σ, rfl⟩

lemma gCoord_eq_zero_of_not_mem_levelSet {m : ℕ} {v : Node m} {t : K}
    (ht : t ∉ levelSet m) : gCoord m v t = 0 := by
  apply gCoord_eq_zero_of_not_mem
  intro hmem
  apply ht
  rw [mem_levelSet_iff]
  simp only [fiberSet, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨σ, rfl⟩
  rfl

lemma eCoord_eq_zero_of_not_mem_levelSet {m : ℕ} {v : Node m} {t : K}
    (ht : t ∉ levelSet m) : eCoord m v t = 0 := by
  unfold eCoord
  rw [gCoord_eq_zero_of_not_mem_levelSet ht, mul_zero]

lemma zVec_eq_zero_of_not_mem {n : ℕ} {w : Node n} {t : K}
    (ht : t ∉ levelSet (n + 1) ∪ levelSet (n + 2)) : zVec n w t = 0 := by
  rw [Finset.mem_union, not_or] at ht
  unfold zVec
  simp [eCoord_eq_zero_of_not_mem_levelSet ht.1, eCoord_eq_zero_of_not_mem_levelSet ht.2]

lemma zDual_eq_zero_of_not_mem {n : ℕ} {w : Node n} {t : K}
    (ht : t ∉ levelSet (n + 1)) : zDual n w t = 0 := by
  unfold zDual
  simp [gCoord_eq_zero_of_not_mem_levelSet ht]

lemma yVec_eq_zero_of_not_mem {n : ℕ} {u : Node (n + 2)} {t : K}
    (ht : t ∉ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3)) : yVec n u t = 0 := by
  rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at ht
  unfold yVec
  have h1 : t ∉ levelSet (n + 2) ∪ levelSet (n + 3) := by
    rw [Finset.mem_union, not_or]; exact ⟨ht.1.2, ht.2⟩
  have h2 : t ∉ levelSet (n + 1) ∪ levelSet (n + 2) := by
    rw [Finset.mem_union, not_or]; exact ⟨ht.1.1, ht.1.2⟩
  rw [zVec_eq_zero_of_not_mem h1, zVec_eq_zero_of_not_mem h2]
  ring

lemma yBlock_eq_zero_of_not_mem {n : ℕ} {b : NablaIdx (n + 2)} {ε : nablaBlock (n + 2) b → Bool}
    {t : K} (ht : t ∉ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3)) :
    yBlock n b ε t = 0 := by
  unfold yBlock
  exact Finset.sum_eq_zero fun u _ => by rw [yVec_eq_zero_of_not_mem ht, mul_zero]

lemma gBlock_eq_zero_of_not_mem {n : ℕ} {b : NablaIdx (n + 2)} {ε : nablaBlock (n + 2) b → Bool}
    {t : K} (ht : t ∉ levelSet (n + 2)) : gBlock n b ε t = 0 := by
  unfold gBlock
  exact Finset.sum_eq_zero fun u _ => by rw [gCoord_eq_zero_of_not_mem_levelSet ht, mul_zero]

/-- `zDual n w` as an element of `C0` with norm `≤ 1`. -/
def zDualC0 (n : ℕ) (w : Node n) : C0 :=
  mkC0Fin (zDual n w) (levelSet (n + 1)) (fun _ ht => zDual_eq_zero_of_not_mem ht)

lemma norm_zDualC0_le_one (n : ℕ) (w : Node n) : ‖zDualC0 n w‖ ≤ 1 :=
  norm_mkC0Fin_le _ _ _ zero_le_one (abs_zDual_le_one n w)

/-- `gBlock n b ε` as an element of `C0` with norm `≤ 1`. -/
def gBlockC0 (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool) : C0 :=
  mkC0Fin (gBlock n b ε) (levelSet (n + 2)) (fun _ ht => gBlock_eq_zero_of_not_mem ht)

lemma norm_gBlockC0_le_one (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool) :
    ‖gBlockC0 n b ε‖ ≤ 1 :=
  norm_mkC0Fin_le _ _ _ zero_le_one (abs_gBlock_le_one n b ε)

/-!
### Section 3: Embedding `U0Raw : C0 →L[ℝ] L1`, closed kernels `N1, N2`, quotient `X = X1 × X2`
-/

/-- Coordinate evaluation functional on `C0`. -/
def evalC0 (t : K) : StrongDual ℝ C0 :=
  LinearMap.mkContinuous
    { toFun := fun g => g.1 t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun g => by dsimp only; rw [one_mul, Real.norm_eq_abs]; exact abs_C0_apply_le g t)

/-- Coordinate evaluation functional on `L1`. -/
def evalL1 (t : K) : StrongDual ℝ L1 :=
  LinearMap.mkContinuous
    { toFun := fun h => h t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun h => by
      dsimp only; rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) h t)

/-- Weighted inclusion `U0Raw : C0 →L[ℝ] L1`, `(U0Raw g) t = mu t * g t`. -/
def U0Raw : C0 →L[ℝ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun g => (⟨fun t => mu t * g.1 t, by
        show Memℓp (fun t => mu t * g.1 t) 1
        have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
        rw [memℓp_gen_iff h1]
        have hsum : Summable (fun t : K => mu t * ‖g‖) := summable_mu.mul_right ‖g‖
        refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) hsum
        simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (mu_pos t)]
        exact mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)⟩ : L1)
      map_add' := fun g₁ g₂ => by
        ext t
        change mu t * (g₁.1 t + g₂.1 t) = mu t * g₁.1 t + mu t * g₂.1 t
        ring
      map_smul' := fun c g => by
        ext t
        change mu t * (c * g.1 t) = c * (mu t * g.1 t)
        ring }
    1 (fun g => by
      rw [one_mul, norm_L1_eq_tsum]
      have hsum_lhs : Summable (fun t : K => |mu t * g.1 t|) := by
        have hsum : Summable (fun t : K => mu t * ‖g‖) := summable_mu.mul_right ‖g‖
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_) hsum
        rw [abs_mul, abs_of_pos (mu_pos t)]
        exact mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
      have hsum_rhs : Summable (fun t : K => mu t * ‖g‖) := summable_mu.mul_right ‖g‖
      calc ∑' t : K, |mu t * g.1 t|
          ≤ ∑' t : K, mu t * ‖g‖ := by
            refine Summable.tsum_le_tsum (fun t => ?_) hsum_lhs hsum_rhs
            rw [abs_mul, abs_of_pos (mu_pos t)]
            exact mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
        _ = (∑' t : K, mu t) * ‖g‖ := tsum_mul_right
        _ = ‖g‖ := by rw [hasSum_mu.tsum_eq, one_mul])

lemma U0Raw_apply (g : C0) (t : K) : U0Raw g t = mu t * g.1 t := rfl

lemma norm_U0Raw_le_one : ‖U0Raw‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun g => ?_)
  rw [one_mul, norm_L1_eq_tsum]
  have hsum_lhs : Summable (fun t : K => |mu t * g.1 t|) := by
    have hsum : Summable (fun t : K => mu t * ‖g‖) := summable_mu.mul_right ‖g‖
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_) hsum
    rw [abs_mul, abs_of_pos (mu_pos t)]
    exact mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
  have hsum_rhs : Summable (fun t : K => mu t * ‖g‖) := summable_mu.mul_right ‖g‖
  calc ∑' t : K, |U0Raw g t|
      = ∑' t : K, |mu t * g.1 t| := rfl
    _ ≤ ∑' t : K, mu t * ‖g‖ := by
        refine Summable.tsum_le_tsum (fun t => ?_) hsum_lhs hsum_rhs
        rw [abs_mul, abs_of_pos (mu_pos t)]
        exact mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
    _ = (∑' t : K, mu t) * ‖g‖ := tsum_mul_right
    _ = ‖g‖ := by rw [hasSum_mu.tsum_eq, one_mul]

/-- Continuous pairing functional `g ↦ ∑ t, mu t * zVec m v t * g t` on `C0`. -/
def pairC0 (m : ℕ) (v : Node m) : StrongDual ℝ C0 :=
  ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2), (mu t * zVec m v t) • evalC0 t

lemma pairC0_apply (m : ℕ) (v : Node m) (g : C0) :
    pairC0 m v g = ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2), mu t * zVec m v t * g.1 t := by
  unfold pairC0
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rfl

lemma pairC0_eq_kPair (m : ℕ) (v : Node m) (g : C0) :
    pairC0 m v g = kPair (zVec m v) (fun t => g.1 t) := by
  rw [pairC0_apply, kPair]
  symm
  refine tsum_eq_sum (s := levelSet (m + 1) ∪ levelSet (m + 2)) (fun t ht => ?_)
  rw [zVec_eq_zero_of_not_mem ht]
  ring

/-- Continuous pairing functional `h ↦ ∑ t, zVec m v t * h t` on `L1`. -/
def pairL1 (m : ℕ) (v : Node m) : StrongDual ℝ L1 :=
  ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2), (zVec m v t) • evalL1 t

lemma pairL1_apply (m : ℕ) (v : Node m) (h : L1) :
    pairL1 m v h = ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2), zVec m v t * h t := by
  unfold pairL1
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rfl

lemma pairL1_U0Raw (m : ℕ) (v : Node m) (g : C0) :
    pairL1 m v (U0Raw g) = pairC0 m v g := by
  rw [pairL1_apply, pairC0_apply]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [U0Raw_apply]
  ring

/-- Closed submodule `N1 ≤ C0` annihilated by all `zVec m v`. -/
def N1 : Submodule ℝ C0 :=
  ⨅ (m : ℕ) (v : Node m), LinearMap.ker (pairC0 m v).toLinearMap

/-- Closed submodule `N2 ≤ L1` annihilated by all `zVec m v`. -/
def N2 : Submodule ℝ L1 :=
  ⨅ (m : ℕ) (v : Node m), LinearMap.ker (pairL1 m v).toLinearMap

lemma mem_N1_iff (g : C0) : g ∈ N1 ↔ ∀ (m : ℕ) (v : Node m), pairC0 m v g = 0 := by
  simp [N1, Submodule.mem_iInf, LinearMap.mem_ker]

lemma mem_N2_iff (h : L1) : h ∈ N2 ↔ ∀ (m : ℕ) (v : Node m), pairL1 m v h = 0 := by
  simp [N2, Submodule.mem_iInf, LinearMap.mem_ker]

lemma isClosed_N1 : IsClosed (N1 : Set C0) := by
  have hset : (N1 : Set C0) = ⋂ (m : ℕ), ⋂ (v : Node m), (LinearMap.ker (pairC0 m v).toLinearMap : Set C0) := by
    ext g; simp [mem_N1_iff]
  rw [hset]
  exact isClosed_iInter fun m => isClosed_iInter fun v => (pairC0 m v).isClosed_ker

lemma isClosed_N2 : IsClosed (N2 : Set L1) := by
  have hset : (N2 : Set L1) = ⋂ (m : ℕ), ⋂ (v : Node m), (LinearMap.ker (pairL1 m v).toLinearMap : Set L1) := by
    ext h; simp [mem_N2_iff]
  rw [hset]
  exact isClosed_iInter fun m => isClosed_iInter fun v => (pairL1 m v).isClosed_ker

instance : IsClosed (N1 : Set C0) := isClosed_N1
instance : IsClosed (N2 : Set L1) := isClosed_N2

/-- Diamond-free wrapper around a Banach quotient `E ⧸ S` by a closed submodule `S`. -/
structure QWrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) where
  val : E ⧸ S

namespace QWrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Submodule ℝ E}

lemma ext {x y : QWrap S} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero (QWrap S) := ⟨⟨0⟩⟩
instance : Add (QWrap S) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (QWrap S) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (QWrap S) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (QWrap S) := ⟨fun c x => ⟨c • x.val⟩⟩

instance : AddCommGroup (QWrap S) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)

instance : Module ℝ (QWrap S) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance [hS : IsClosed (S : Set E)] : NormedAddCommGroup (QWrap S) :=
  letI : NormedAddCommGroup (E ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  { dist := fun x y => dist x.val y.val
    dist_self := fun x => dist_self x.val
    dist_comm := fun x y => dist_comm x.val y.val
    dist_triangle := fun x y z => dist_triangle x.val y.val z.val
    eq_of_dist_eq_zero := fun h => ext (eq_of_dist_eq_zero h)
    norm := fun x => ‖x.val‖
    dist_eq := fun x y => by
      rw [dist_eq_norm, norm_sub_rev]
      change ‖y.val - x.val‖ = ‖-x.val + y.val‖
      rw [sub_eq_neg_add] }

lemma norm_def [hS : IsClosed (S : Set E)] (x : QWrap S) :
    ‖x‖ = @norm (E ⧸ S) (Submodule.Quotient.normedAddCommGroup S).toNorm x.val := rfl

instance [hS : IsClosed (S : Set E)] : NormedSpace ℝ (QWrap S) where
  norm_smul_le c x := by
    let _ : NormedAddCommGroup (E ⧸ S) := Submodule.Quotient.normedAddCommGroup S
    let _ : NormedSpace ℝ (E ⧸ S) := Submodule.Quotient.normedSpace S ℝ
    exact norm_smul_le c x.val

instance [hS : IsClosed (S : Set E)] [CompleteSpace E] : CompleteSpace (QWrap S) := by
  let _ : NormedAddCommGroup (E ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  let e : QWrap S ≃ᵢ (E ⧸ S) :=
    { toFun := QWrap.val
      invFun := QWrap.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm]; rfl }
  exact e.completeSpace_iff.mpr (Submodule.Quotient.completeSpace S)

end QWrap

abbrev X1 := QWrap N1
abbrev X2 := QWrap N2
abbrev X := X1 × X2

/-- Helper: any quotient element has a representative of norm strictly less than `‖q‖ + ε`. -/
lemma exists_rep_norm_lt {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (S : Submodule ℝ M) [IsClosed (S : Set M)] (q : QWrap S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M, QWrap.mk (Submodule.Quotient.mk x) = q ∧ ‖x‖ < ‖q‖ + ε := by
  rcases q with ⟨q₀⟩
  rcases Submodule.Quotient.mk_surjective S q₀ with ⟨x₀, rfl⟩
  let _ : NormedAddCommGroup (M ⧸ S) := Submodule.Quotient.normedAddCommGroup S
  have hnorm : ‖QWrap.mk (Submodule.Quotient.mk x₀ : M ⧸ S)‖ = Metric.infDist x₀ (S : Set M) :=
    QuotientAddGroup.norm_mk x₀
  have hlt : Metric.infDist x₀ (S : Set M) < ‖QWrap.mk (Submodule.Quotient.mk x₀ : M ⧸ S)‖ + ε := by
    linarith
  have hne : (S : Set M).Nonempty := ⟨0, S.zero_mem⟩
  rcases (Metric.infDist_lt_iff hne).mp hlt with ⟨y, hy, hdist⟩
  refine ⟨x₀ - y, ?_, ?_⟩
  · apply QWrap.ext
    rw [Submodule.Quotient.eq]
    simpa using S.neg_mem hy
  · simpa [dist_eq_norm] using hdist

/-- Helper: lift a continuous linear map vanishing on `S` to `QWrap S` with same norm bound. -/
def liftQuotCLM {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Submodule ℝ M) [IsClosed (S : Set M)] (f : M →L[ℝ] F) (hker : ∀ x ∈ S, f x = 0)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x : M, ‖f x‖ ≤ C * ‖x‖) : QWrap S →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun q => Submodule.liftQ S f.toLinearMap
        (fun x hx => LinearMap.mem_ker.mpr (hker x hx)) q.val
      map_add' := fun a b => map_add _ a.val b.val
      map_smul' := fun c a => map_smul _ c a.val }
    C (fun q => by
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases exists_rep_norm_lt S q (by positivity : 0 < ε / (C + 1)) with ⟨x, rfl, hx⟩
      have hfx : ‖Submodule.liftQ S f.toLinearMap
          (fun x hx => LinearMap.mem_ker.mpr (hker x hx)) (Submodule.Quotient.mk x)‖ = ‖f x‖ := rfl
      change ‖Submodule.liftQ S f.toLinearMap
          (fun x hx => LinearMap.mem_ker.mpr (hker x hx)) (Submodule.Quotient.mk x)‖ ≤ _
      rw [hfx]
      have hstep : C * (‖QWrap.mk (Submodule.Quotient.mk x : M ⧸ S)‖ + ε / (C + 1)) ≤
          C * ‖QWrap.mk (Submodule.Quotient.mk x : M ⧸ S)‖ + ε := by
        have hle : C * (ε / (C + 1)) ≤ ε := by
          have hC1 : 0 < C + 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hC1]
          nlinarith
        linarith
      exact (hf x).trans ((mul_le_mul_of_nonneg_left hx.le hC).trans hstep))

/-- Continuous quotient map `mk1 : C0 →L[ℝ] X1`. -/
def mk1 : C0 →L[ℝ] X1 :=
  LinearMap.mkContinuous
    { toFun := fun g => QWrap.mk (Submodule.Quotient.mk g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun g => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le N1 g)

/-- Continuous quotient map `mk2 : L1 →L[ℝ] X2`. -/
def mk2 : L1 →L[ℝ] X2 :=
  LinearMap.mkContinuous
    { toFun := fun h => QWrap.mk (Submodule.Quotient.mk h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun h => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le N2 h)

lemma mk1_apply (g : C0) : mk1 g = QWrap.mk (Submodule.Quotient.mk g) := rfl
lemma mk2_apply (h : L1) : mk2 h = QWrap.mk (Submodule.Quotient.mk h) := rfl

lemma mk1_surjective : Function.Surjective mk1 := fun ⟨q⟩ => by
  rcases Submodule.Quotient.mk_surjective N1 q with ⟨g, rfl⟩
  exact ⟨g, rfl⟩

lemma mk2_surjective : Function.Surjective mk2 := fun ⟨q⟩ => by
  rcases Submodule.Quotient.mk_surjective N2 q with ⟨h, rfl⟩
  exact ⟨h, rfl⟩

lemma norm_mk1_le (g : C0) : ‖mk1 g‖ ≤ ‖g‖ := Submodule.Quotient.norm_mk_le N1 g
lemma norm_mk2_le (h : L1) : ‖mk2 h‖ ≤ ‖h‖ := Submodule.Quotient.norm_mk_le N2 h

/-- Induced map `U0 : X1 →L[ℝ] X2` sending `mk1 g ↦ mk2 (U0Raw g)`. -/
def U0 : X1 →L[ℝ] X2 :=
  liftQuotCLM N1 (mk2.comp U0Raw)
    (fun g hg => by
      apply QWrap.ext
      change (Submodule.Quotient.mk (U0Raw g) : L1 ⧸ N2) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_N2_iff]
      intro m v
      rw [pairL1_U0Raw]
      exact (mem_N1_iff g).mp hg m v)
    zero_le_one (fun g => by
      rw [one_mul]
      calc ‖mk2 (U0Raw g)‖ ≤ ‖U0Raw g‖ := norm_mk2_le _
        _ ≤ ‖U0Raw‖ * ‖g‖ := U0Raw.le_opNorm g
        _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right norm_U0Raw_le_one (norm_nonneg g)
        _ = ‖g‖ := one_mul _)

lemma U0_mk1 (g : C0) : U0 (mk1 g) = mk2 (U0Raw g) := rfl

/-- The operator `U : X →L[ℝ] X` given by `U (a, b) = (0, U0 a)`. -/
def U : X →L[ℝ] X :=
  (ContinuousLinearMap.inr ℝ X1 X2).comp (U0.comp (ContinuousLinearMap.fst ℝ X1 X2))

lemma U_apply (a : X1) (b : X2) : U (a, b) = (0, U0 a) := rfl

/-!
### Section 4: Direct 1-summing inequality for `U*` with constant `1`
-/

/-- Direct proof that `U*` is 1-summing with constant `1`: for any finite family of functionals
    `f : ι → StrongDual ℝ X` bounded in weak `ℓ¹` by `M`, `∑ i ∈ s, ‖(f i).comp U‖ ≤ M`. -/
theorem sum_norm_comp_U_le {ι : Type*} (s : Finset ι) (f : ι → StrongDual ℝ X)
    {M : ℝ} (_hM : 0 ≤ M) (hweak : ∀ x : X, ‖x‖ ≤ 1 → ∑ i ∈ s, |f i x| ≤ M) :
    ∑ i ∈ s, ‖(f i).comp U‖ ≤ M := by
  let eX : K → X := fun t => (0, mk2 (basisL1 t))
  have heX_norm : ∀ t : K, ‖eX t‖ ≤ 1 := by
    intro t
    change max ‖(0 : X1)‖ ‖mk2 (basisL1 t)‖ ≤ 1
    rw [norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖mk2 (basisL1 t)‖ ≤ ‖basisL1 t‖ := norm_mk2_le _
      _ = 1 := norm_basisL1 t
  let φ : ι → K → ℝ := fun i t => f i (eX t)
  have hφ_bd : ∀ i t, |φ i t| ≤ ‖f i‖ := by
    intro i t
    calc |f i (eX t)| = ‖f i (eX t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f i‖ * ‖eX t‖ := (f i).le_opNorm (eX t)
      _ ≤ ‖f i‖ * 1 := mul_le_mul_of_nonneg_left (heX_norm t) (norm_nonneg _)
      _ = ‖f i‖ := mul_one _
  have hφ_sum : ∀ i, Summable (fun t : K => mu t * |φ i t|) := by
    intro i
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (mu_nonneg t) (abs_nonneg _)) (fun t => ?_)
      (summable_mu.mul_right ‖f i‖)
    exact mul_le_mul_of_nonneg_left (hφ_bd i t) (mu_nonneg t)
  have hsingle : ∀ i, ‖(f i).comp U‖ ≤ ∑' t : K, mu t * |φ i t| := by
    intro i
    have htsum_nonneg : 0 ≤ ∑' t : K, mu t * |φ i t| :=
      tsum_nonneg fun t => mul_nonneg (mu_nonneg t) (abs_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ htsum_nonneg (fun x => ?_)
    rcases x with ⟨q₁, q₂⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    let C : ℝ := ∑' t : K, mu t * |φ i t|
    rcases exists_rep_norm_lt N1 q₁ (by positivity : 0 < ε / (C + 1)) with ⟨g, hq₁, hg⟩
    have hU : U (q₁, q₂) = (0, mk2 (U0Raw g)) := by
      rw [U_apply, ← hq₁]; rfl
    let L : L1 →L[ℝ] ℝ := (f i).comp ((ContinuousLinearMap.inr ℝ X1 X2).comp mk2)
    have hL_apply : ∀ h : L1, L h = f i (0, mk2 h) := fun _ => rfl
    have hsum_single : HasSum (fun t : K => lp.single (E := fun _ : K => ℝ) 1 t (U0Raw g t)) (U0Raw g) :=
      lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) (U0Raw g)
    have hsum_f : HasSum (fun t : K => (mu t * g.1 t) * φ i t) (f i (U (q₁, q₂))) := by
      rw [hU, ← hL_apply]
      have hmap := hsum_single.map L L.continuous
      convert hmap using 1
      ext t
      rw [Function.comp_apply, lp_single_eq_smul_basisL1, map_smul, smul_eq_mul, U0Raw_apply, hL_apply]
    have hsum_abs : Summable (fun t : K => |(mu t * g.1 t) * φ i t|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_)
        ((hφ_sum i).mul_right ‖g‖)
      rw [abs_mul, abs_mul, abs_of_pos (mu_pos t)]
      calc mu t * |g.1 t| * |φ i t|
          ≤ mu t * ‖g‖ * |φ i t| := by
            have := mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = mu t * |φ i t| * ‖g‖ := by ring
    have hnorm_le : ‖f i (U (q₁, q₂))‖ ≤ C * ‖g‖ := by
      rw [← hsum_f.tsum_eq]
      calc ‖∑' t : K, (mu t * g.1 t) * φ i t‖
          ≤ ∑' t : K, ‖(mu t * g.1 t) * φ i t‖ := norm_tsum_le_tsum_norm hsum_abs
        _ = ∑' t : K, mu t * |g.1 t| * |φ i t| := by
            congr 1; ext t; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (mu_pos t)]
        _ ≤ ∑' t : K, mu t * |φ i t| * ‖g‖ := by
            refine Summable.tsum_le_tsum (fun t => ?_) ?_ ((hφ_sum i).mul_right ‖g‖)
            · have := mul_le_mul_of_nonneg_left (abs_C0_apply_le g t) (mu_nonneg t)
              have := mul_le_mul_of_nonneg_right this (abs_nonneg (φ i t))
              linarith
            · convert hsum_abs using 1
              ext t; rw [abs_mul, abs_mul, abs_of_pos (mu_pos t)]
        _ = C * ‖g‖ := tsum_mul_right
    have hq₁_le : ‖q₁‖ ≤ ‖(q₁, q₂)‖ := le_max_left _ _
    have hC1 : 0 < C + 1 := by linarith
    have hstep : C * (‖(q₁, q₂)‖ + ε / (C + 1)) ≤ C * ‖(q₁, q₂)‖ + ε := by
      have hce : C * (ε / (C + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hC1]; nlinarith
      linarith
    have hg' : ‖g‖ ≤ ‖(q₁, q₂)‖ + ε / (C + 1) := by linarith
    exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hg' htsum_nonneg).trans hstep)
  calc ∑ i ∈ s, ‖(f i).comp U‖
      ≤ ∑ i ∈ s, ∑' t : K, mu t * |φ i t| := Finset.sum_le_sum fun i _ => hsingle i
    _ = ∑' t : K, ∑ i ∈ s, mu t * |φ i t| := (Summable.tsum_finsetSum fun i _ => hφ_sum i).symm
    _ = ∑' t : K, mu t * ∑ i ∈ s, |φ i t| := by
        congr 1; ext t; rw [← Finset.mul_sum]
    _ ≤ ∑' t : K, mu t * M := by
        refine Summable.tsum_le_tsum (fun t => ?_) ?_ (summable_mu.mul_right M)
        · exact mul_le_mul_of_nonneg_left (hweak (eX t) (heX_norm t)) (mu_nonneg t)
        · have hs := summable_sum (s := s) (fun i _ => hφ_sum i)
          convert hs using 1
          ext t; simp [Finset.mul_sum]
    _ = (∑' t : K, mu t) * M := tsum_mul_right
    _ = M := by rw [hasSum_mu.tsum_eq, one_mul]

/-!
### Section 5: Block-ordered enumeration of all Szankowski rank-1 terms over `ℕ`
-/

/-- Level-`k` finite index type: level `0` is `Node 1`, level `n + 1` is `Σ b : NablaIdx (n+3), (B → Bool)`. -/
abbrev BucketType : ℕ → Type
  | 0 => Node 1
  | n + 1 => Σ b : NablaIdx (n + 3), (nablaBlock (n + 3) b → Bool)

instance (k : ℕ) : Fintype (BucketType k) := by
  cases k with
  | zero => dsimp [BucketType]; infer_instance
  | succ n => dsimp [BucketType]; infer_instance

instance (k : ℕ) : DecidableEq (BucketType k) := by
  cases k with
  | zero => dsimp [BucketType]; infer_instance
  | succ n => dsimp [BucketType]; infer_instance

lemma bucketCard_pos (k : ℕ) : 0 < Fintype.card (BucketType k) := by
  cases k with
  | zero =>
    dsimp [BucketType]
    have : Nonempty (Node 1) := ⟨fun _ => false⟩
    exact Fintype.card_pos
  | succ n =>
    dsimp [BucketType]
    have : Nonempty (Σ b : NablaIdx (n + 3), (nablaBlock (n + 3) b → Bool)) :=
      ⟨⟨nablaIdxOf (n + 3) (fun _ => false), fun _ => false⟩⟩
    exact Fintype.card_pos

/-- Cumulative bucket offsets in `ℕ`. -/
def bucketOffset : ℕ → ℕ
  | 0 => 0
  | k + 1 => bucketOffset k + Fintype.card (BucketType k)

lemma bucketOffset_strictMono : StrictMono bucketOffset := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  dsimp [bucketOffset]
  have := bucketCard_pos k
  omega

lemma bucketOffset_mono : Monotone bucketOffset := bucketOffset_strictMono.monotone

lemma bucketOffset_ge (k : ℕ) : k ≤ bucketOffset k := by
  induction k with
  | zero => simp [bucketOffset]
  | succ k ih =>
    dsimp [bucketOffset]
    have := bucketCard_pos k
    omega

lemma exists_lt_bucketOffset_succ (j : ℕ) : ∃ k : ℕ, j < bucketOffset (k + 1) := by
  refine ⟨j, ?_⟩
  have := bucketOffset_ge (j + 1)
  omega

def findBucket (j : ℕ) : ℕ := Nat.find (exists_lt_bucketOffset_succ j)

lemma lt_bucketOffset_findBucket_succ (j : ℕ) : j < bucketOffset (findBucket j + 1) :=
  Nat.find_spec (exists_lt_bucketOffset_succ j)

lemma bucketOffset_findBucket_le (j : ℕ) : bucketOffset (findBucket j) ≤ j := by
  cases hk : findBucket j with
  | zero => simp [bucketOffset]
  | succ k' =>
    by_contra hnot
    have hlt' : j < bucketOffset (k' + 1) := by omega
    have hlt_find : k' < Nat.find (exists_lt_bucketOffset_succ j) := by
      change k' < findBucket j; omega
    exact Nat.find_min (exists_lt_bucketOffset_succ j) hlt_find hlt'

lemma sub_bucketOffset_findBucket_lt (j : ℕ) :
    j - bucketOffset (findBucket j) < Fintype.card (BucketType (findBucket j)) := by
  have h1 := lt_bucketOffset_findBucket_succ j
  have h2 := bucketOffset_findBucket_le j
  dsimp [bucketOffset] at h1
  omega

def invBucket (j : ℕ) : Σ k : ℕ, BucketType k :=
  ⟨findBucket j, (Fintype.equivFin (BucketType (findBucket j))).symm
    ⟨j - bucketOffset (findBucket j), sub_bucketOffset_findBucket_lt j⟩⟩

/-- Bijection between `Σ k, BucketType k` and `ℕ` respecting level order. -/
def idxEquiv : (Σ k : ℕ, BucketType k) ≃ ℕ where
  toFun p := bucketOffset p.1 + (Fintype.equivFin (BucketType p.1) p.2).val
  invFun := invBucket
  left_inv := by
    rintro ⟨k, x⟩
    set j := bucketOffset k + (Fintype.equivFin (BucketType k) x).val
    have hlt : j < bucketOffset (k + 1) := by
      dsimp [j, bucketOffset]
      have := (Fintype.equivFin (BucketType k) x).isLt
      omega
    have hk_eq : findBucket j = k := by
      apply le_antisymm
      · exact Nat.find_min' (exists_lt_bucketOffset_succ j) hlt
      · by_contra hnot
        have hlt' : findBucket j + 1 ≤ k := by omega
        have hle := bucketOffset_mono hlt'
        have hspec : j < bucketOffset (findBucket j + 1) := lt_bucketOffset_findBucket_succ j
        have hj_ge : bucketOffset k ≤ j := by dsimp [j]; omega
        omega
    change invBucket j = ⟨k, x⟩
    unfold invBucket
    have haux : ∀ (k' : ℕ) (hkk : k' = k) (hdiff : j - bucketOffset k' < Fintype.card (BucketType k')),
        (⟨k', (Fintype.equivFin (BucketType k')).symm ⟨j - bucketOffset k', hdiff⟩⟩ : Σ k : ℕ, BucketType k) =
        ⟨k, x⟩ := by
      intro k' hkk hdiff
      subst hkk
      congr 1
      have hfin : (⟨j - bucketOffset k', hdiff⟩ : Fin (Fintype.card (BucketType k'))) =
          Fintype.equivFin (BucketType k') x := by
        ext; dsimp [j]; omega
      rw [hfin, Equiv.symm_apply_apply]
    exact haux (findBucket j) hk_eq (sub_bucketOffset_findBucket_lt j)
  right_inv := by
    intro j
    dsimp only [invBucket]
    rw [Equiv.apply_symm_apply]
    have hge := bucketOffset_findBucket_le j
    dsimp only
    omega

lemma idxEquiv_lt_bucketOffset_iff (p : Σ k : ℕ, BucketType k) (N : ℕ) :
    idxEquiv p < bucketOffset N ↔ p.1 < N := by
  constructor
  · intro h
    by_contra hnot
    have hge : N ≤ p.1 := by omega
    have hle := bucketOffset_mono hge
    dsimp [idxEquiv] at h
    omega
  · intro h
    have hsucc : p.1 + 1 ≤ N := by omega
    have hle := bucketOffset_mono hsucc
    have hlt : idxEquiv p < bucketOffset (p.1 + 1) := by
      dsimp [idxEquiv, bucketOffset]
      have := (Fintype.equivFin (BucketType p.1) p.2).isLt
      omega
    omega

lemma sum_range_bucketOffset {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ j ∈ Finset.range (bucketOffset N), F j =
      ∑ k ∈ Finset.range N, ∑ x : BucketType k, F (idxEquiv ⟨k, x⟩) := by
  have hsig : ∑ k ∈ Finset.range N, ∑ x : BucketType k, F (idxEquiv ⟨k, x⟩) =
      ∑ p ∈ (Finset.range N).sigma (fun k => (Finset.univ : Finset (BucketType k))), F (idxEquiv p) :=
    (Finset.sum_sigma (Finset.range N) (fun k => (Finset.univ : Finset (BucketType k)))
      (fun p => F (idxEquiv p))).symm
  rw [hsig]
  refine Finset.sum_bij (fun j _ => idxEquiv.symm j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_sigma, Finset.mem_range]
    refine ⟨?_, Finset.mem_univ _⟩
    have := (idxEquiv_lt_bucketOffset_iff (idxEquiv.symm j) N).mp
    rw [Equiv.apply_symm_apply] at this
    exact this hj
  · intro j₁ _ j₂ _ h
    exact idxEquiv.symm.injective h
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨idxEquiv p, Finset.mem_range.mpr ((idxEquiv_lt_bucketOffset_iff p N).mpr hp.1), ?_⟩
    exact Equiv.symm_apply_apply idxEquiv p
  · intro j _
    simp

/-!
### Section 6: The sequences `(alphaSeq, dualSeq, vecSeq)` and their exact properties
-/

/-- Helper: continuous linear functional on `L1` given by a finitely-supported weight `f`. -/
def l1FuncFin (f : K → ℝ) (S : Finset K) : StrongDual ℝ L1 :=
  ∑ t ∈ S, (f t) • evalL1 t

lemma l1FuncFin_apply (f : K → ℝ) (S : Finset K) (h : L1) :
    l1FuncFin f S h = ∑ t ∈ S, f t * h t := by
  unfold l1FuncFin
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rfl

/-- Helper: lift `l1FuncFin f S` to `X2` and pull back to `X` via second projection. -/
def xDualOfFin (f : K → ℝ) (S : Finset K) (hker : ∀ h ∈ N2, l1FuncFin f S h = 0) :
    StrongDual ℝ X :=
  (liftQuotCLM N2 (l1FuncFin f S) hker (norm_nonneg (l1FuncFin f S))
    (fun h => (l1FuncFin f S).le_opNorm h)).comp (ContinuousLinearMap.snd ℝ X1 X2)

lemma xDualOfFin_apply (f : K → ℝ) (S : Finset K) (hker : ∀ h ∈ N2, l1FuncFin f S h = 0)
    (a : X1) (h : L1) :
    xDualOfFin f S hker (a, mk2 h) = ∑ t ∈ S, f t * h t := by
  change Submodule.liftQ N2 (l1FuncFin f S).toLinearMap
    (fun x hx => LinearMap.mem_ker.mpr (hker x hx)) (Submodule.Quotient.mk h) = _
  exact l1FuncFin_apply f S h

lemma l1FuncFin_yBlock_ker (n : ℕ) (b : NablaIdx (n + 2)) (ε : nablaBlock (n + 2) b → Bool)
    (h : L1) (hh : h ∈ N2) :
    l1FuncFin (yBlock n b ε) (levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3)) h = 0 := by
  rw [l1FuncFin_apply]
  have hterm : ∀ u : nablaBlock (n + 2) b,
      ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3),
        bsign (ε u) * yVec n u.1 t * h t = 0 := by
    intro u
    have hsplit : ∀ t, bsign (ε u) * yVec n u.1 t * h t =
        bsign (ε u) * (bsign (last u.1) * (zVec (n + 1) (init u.1) t * h t) -
          (zVec n (init (init u.1)) t * h t)) := by
      intro t; unfold yVec; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3),
        zVec (n + 1) (init u.1) t * h t = pairL1 (n + 1) (init u.1) h := by
      rw [pairL1_apply]
      symm
      refine Finset.sum_subset ?_ (fun t _ ht => ?_)
      · intro t ht
        rw [Finset.mem_union] at ht
        rw [Finset.mem_union, Finset.mem_union]
        rcases ht with h2 | h3
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      · rw [zVec_eq_zero_of_not_mem ht, zero_mul]
    have h2 : ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3),
        zVec n (init (init u.1)) t * h t = pairL1 n (init (init u.1)) h := by
      rw [pairL1_apply]
      symm
      refine Finset.sum_subset ?_ (fun t _ ht => ?_)
      · intro t ht
        exact Finset.mem_union_left _ ht
      · rw [zVec_eq_zero_of_not_mem ht, zero_mul]
    rw [h1, h2, (mem_N2_iff h).mp hh (n + 1) (init u.1),
      (mem_N2_iff h).mp hh n (init (init u.1))]
    ring
  calc ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3), yBlock n b ε t * h t
      = ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3),
          ∑ u : nablaBlock (n + 2) b, bsign (ε u) * yVec n u.1 t * h t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        unfold yBlock; rw [Finset.sum_mul]
    _ = ∑ u : nablaBlock (n + 2) b,
          ∑ t ∈ levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3),
            bsign (ε u) * yVec n u.1 t * h t := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero (fun u _ => hterm u)

/-- Scalar weights `alphaSeq : ℕ → ℝ`. -/
def alphaOfBucket : (p : Σ k : ℕ, BucketType k) → ℝ
  | ⟨0, _⟩ => 1
  | ⟨n + 1, _⟩ => alphaWeight (n + 1)

def alphaSeq (j : ℕ) : ℝ := alphaOfBucket (idxEquiv.symm j)

/-- Dual functionals `dualSeq : ℕ → StrongDual ℝ X`. -/
def dualOfBucket : (p : Σ k : ℕ, BucketType k) → StrongDual ℝ X
  | ⟨0, w⟩ =>
      (1 / 2 : ℝ) • xDualOfFin (zVec 1 w) (levelSet 2 ∪ levelSet 3)
        (fun h hh => by
          rw [l1FuncFin_apply, ← pairL1_apply]
          exact (mem_N2_iff h).mp hh 1 w)
  | ⟨n + 1, ⟨b, ε⟩⟩ =>
      ((alphaWeight (n + 1))⁻¹ * ((2 : ℝ) ^ (n + 3))⁻¹ *
        ((2 : ℝ) ^ (nablaBlock (n + 3) b).card)⁻¹) •
      xDualOfFin (yBlock (n + 1) b ε)
        (levelSet (n + 2) ∪ levelSet (n + 3) ∪ levelSet (n + 4))
        (l1FuncFin_yBlock_ker (n + 1) b ε)

def dualSeq (j : ℕ) : StrongDual ℝ X := dualOfBucket (idxEquiv.symm j)

/-- Raw `C0` vectors `rawVecSeq : ℕ → C0`. -/
def rawVecOfBucket : (p : Σ k : ℕ, BucketType k) → C0
  | ⟨0, w⟩ => zDualC0 1 w
  | ⟨n + 1, ⟨b, ε⟩⟩ => gBlockC0 (n + 1) b ε

def rawVecSeq (j : ℕ) : C0 := rawVecOfBucket (idxEquiv.symm j)

/-- Vectors `vecSeq : ℕ → X` given by `(mk1 (rawVecSeq j), 0)`. -/
def vecSeq (j : ℕ) : X := (mk1 (rawVecSeq j), 0)

lemma alphaSeq_pos (j : ℕ) : 0 < alphaSeq j := by
  unfold alphaSeq
  rcases idxEquiv.symm j with ⟨k, x⟩
  cases k with
  | zero => exact zero_lt_one
  | succ n => exact alphaWeight_pos (n + 1)

lemma alphaSeq_le_one (j : ℕ) : alphaSeq j ≤ 1 := by
  unfold alphaSeq
  rcases idxEquiv.symm j with ⟨k, x⟩
  cases k with
  | zero => exact le_rfl
  | succ n => exact alphaWeight_le_one (n + 1)

lemma tendsto_alphaSeq : Tendsto alphaSeq atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hta := (Metric.tendsto_atTop.mp tendsto_alphaWeight) ε hε
  rcases hta with ⟨M, hM⟩
  refine ⟨bucketOffset (M + 1), fun j hj => ?_⟩
  unfold alphaSeq
  have hlev : M + 1 ≤ (idxEquiv.symm j).1 := by
    by_contra hlt
    have h1 : (idxEquiv.symm j).1 < M + 1 := by omega
    have h2 := (idxEquiv_lt_bucketOffset_iff (idxEquiv.symm j) (M + 1)).mpr h1
    rw [Equiv.apply_symm_apply] at h2
    omega
  cases hk : (idxEquiv.symm j).1 with
  | zero => omega
  | succ n =>
    have hge : M ≤ n + 1 := by omega
    have hval : alphaOfBucket (idxEquiv.symm j) = alphaWeight (n + 1) := by
      rcases hpair : idxEquiv.symm j with ⟨k', x'⟩
      rw [hpair] at hk
      dsimp only at hk
      subst hk
      rfl
    rw [hval]
    exact hM (n + 1) hge

lemma norm_rawVecSeq_le_one (j : ℕ) : ‖rawVecSeq j‖ ≤ 1 := by
  unfold rawVecSeq
  rcases idxEquiv.symm j with ⟨k, x⟩
  cases k with
  | zero => exact norm_zDualC0_le_one 1 x
  | succ n =>
    rcases x with ⟨b, ε⟩
    exact norm_gBlockC0_le_one (n + 1) b ε

lemma norm_vecSeq_le_one (j : ℕ) : ‖vecSeq j‖ ≤ 1 := by
  change max ‖mk1 (rawVecSeq j)‖ ‖(0 : X2)‖ ≤ 1
  rw [norm_zero, max_eq_left (norm_nonneg _)]
  exact (norm_mk1_le _).trans (norm_rawVecSeq_le_one j)

/-- Weak `ℓ¹` bound for `dualSeq` on every finite set `s : Finset ℕ`. -/
lemma sum_abs_dualSeq_le (s : Finset ℕ) (x : X) :
    ∑ j ∈ s, |dualSeq j x| ≤ 6010000 * ‖x‖ := by
  rcases x with ⟨q₁, q₂⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases exists_rep_norm_lt N2 q₂ (by positivity : 0 < ε / 6010000) with ⟨h, hq₂, hh⟩
  -- Choose `N` so `s ⊆ Finset.range (bucketOffset (N + 1))`.
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (bucketOffset (N + 1)) := by
    intro j hj
    rw [Finset.mem_range]
    have h1 : j ≤ s.sup id := Finset.le_sup (f := id) hj
    have h2 : N + 1 ≤ bucketOffset (N + 1) := bucketOffset_ge (N + 1)
    omega
  have hle_range : ∑ j ∈ s, |dualSeq j (q₁, q₂)| ≤
      ∑ j ∈ Finset.range (bucketOffset (N + 1)), |dualSeq j (q₁, q₂)| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  -- Bound the level-0 part by `10000 * ‖h‖`.
  have h0_le : ∑ w : Node 1, |dualOfBucket ⟨0, w⟩ (q₁, mk2 h)| ≤ 10000 * ‖h‖ := by
    have hterm : ∀ w : Node 1,
        |dualOfBucket ⟨0, w⟩ (q₁, mk2 h)| ≤
          (1 / 2 : ℝ) * ∑ t ∈ levelSet 2 ∪ levelSet 3, |zVec 1 w t| * |h t| := by
      intro w
      have hval : dualOfBucket ⟨0, w⟩ (q₁, mk2 h) =
          (1 / 2 : ℝ) * ∑ t ∈ levelSet 2 ∪ levelSet 3, zVec 1 w t * h t := by
        simp only [dualOfBucket, smul_apply, smul_eq_mul, xDualOfFin_apply]
      rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∑ t ∈ levelSet 2 ∪ levelSet 3, zVec 1 w t * h t|
          ≤ ∑ t ∈ levelSet 2 ∪ levelSet 3, |zVec 1 w t * h t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ levelSet 2 ∪ levelSet 3, |zVec 1 w t| * |h t| := by
            refine Finset.sum_congr rfl (fun t _ => abs_mul _ _)
    calc ∑ w : Node 1, |dualOfBucket ⟨0, w⟩ (q₁, mk2 h)|
        ≤ ∑ w : Node 1, (1 / 2 : ℝ) * ∑ t ∈ levelSet 2 ∪ levelSet 3, |zVec 1 w t| * |h t| :=
          Finset.sum_le_sum fun w _ => hterm w
      _ = ∑ t ∈ levelSet 2 ∪ levelSet 3, ((1 / 2 : ℝ) * ∑ w : Node 1, |zVec 1 w t|) * |h t| := by
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [← Finset.sum_mul]; ring
      _ ≤ ∑ t ∈ levelSet 2 ∪ levelSet 3, (10000 : ℝ) * |h t| := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_right (sum_zVec_one_le t) (abs_nonneg _)
      _ = 10000 * ∑ t ∈ levelSet 2 ∪ levelSet 3, |h t| := by rw [← Finset.mul_sum]
      _ ≤ 10000 * ∑' t : K, |h t| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_abs_L1 h)
      _ = 10000 * ‖h‖ := by rw [norm_L1_eq_tsum]
  -- Bound the level `1..N` part by `6000000 * ‖h‖` using `sum_range_yBlock_le`.
  let Uset : Finset K := (Finset.range (N + 4)).biUnion levelSet
  have h1_le : ∑ m ∈ Finset.range N,
      ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
        |dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h)| ≤ 6000000 * ‖h‖ := by
    have hterm : ∀ m ∈ Finset.range N, ∀ (b : NablaIdx (m + 3)) (ε' : nablaBlock (m + 3) b → Bool),
        |dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h)| ≤
          (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
            ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
            ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t| := by
      intro m hm b ε'
      rw [Finset.mem_range] at hm
      have hcpos : 0 ≤ (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
          ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ := by
        have := alphaWeight_pos (m + 1); positivity
      have hval : dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h) =
          ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
            ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹) *
            ∑ t ∈ levelSet (m + 2) ∪ levelSet (m + 3) ∪ levelSet (m + 4),
              yBlock (m + 1) b ε' t * h t := by
        simp only [dualOfBucket, smul_apply, smul_eq_mul, xDualOfFin_apply]
      rw [hval, abs_mul, abs_of_nonneg hcpos]
      refine mul_le_mul_of_nonneg_left ?_ hcpos
      have hsub_u : levelSet (m + 2) ∪ levelSet (m + 3) ∪ levelSet (m + 4) ⊆ Uset := by
        intro t ht
        rw [Finset.mem_biUnion]
        rw [Finset.mem_union, Finset.mem_union] at ht
        rcases ht with (h2 | h3) | h4
        · exact ⟨m + 2, Finset.mem_range.mpr (by omega), h2⟩
        · exact ⟨m + 3, Finset.mem_range.mpr (by omega), h3⟩
        · exact ⟨m + 4, Finset.mem_range.mpr (by omega), h4⟩
      calc |∑ t ∈ levelSet (m + 2) ∪ levelSet (m + 3) ∪ levelSet (m + 4),
              yBlock (m + 1) b ε' t * h t|
          ≤ ∑ t ∈ levelSet (m + 2) ∪ levelSet (m + 3) ∪ levelSet (m + 4),
              |yBlock (m + 1) b ε' t * h t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t ∈ levelSet (m + 2) ∪ levelSet (m + 3) ∪ levelSet (m + 4),
              |yBlock (m + 1) b ε' t| * |h t| :=
            Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)
    have hstep1 : ∑ m ∈ Finset.range N,
        ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
          |dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h)| ≤
        ∑ m ∈ Finset.range N,
          ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
            (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
              ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
              ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t| :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun ε' _ =>
        hterm m hm b ε'
    have hswap : ∑ m ∈ Finset.range N,
          ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
            (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
              ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
              ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t| =
        ∑ t ∈ Uset,
          (∑ n ∈ Finset.Ico 1 (N + 1),
            (alphaWeight n)⁻¹ * ((2 : ℝ) ^ (n + 2))⁻¹ *
              ∑ b : NablaIdx (n + 2),
                ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
                  ∑ ε' : nablaBlock (n + 2) b → Bool, |yBlock n b ε' t|) * |h t| := by
      have hinner : ∀ m ∈ Finset.range N,
          ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
            (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
              ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
              ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t| =
          ∑ t ∈ Uset,
            ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
              ∑ b : NablaIdx (m + 3),
                ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                  ∑ ε' : nablaBlock (m + 3) b → Bool, |yBlock (m + 1) b ε' t|) * |h t| := by
        intro m _
        calc ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
              (alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
                ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                ∑ t ∈ Uset, |yBlock (m + 1) b ε' t| * |h t|
            = ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
                ∑ t ∈ Uset,
                  ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
                    ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                    |yBlock (m + 1) b ε' t|) * |h t| := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ε' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ b : NablaIdx (m + 3), ∑ t ∈ Uset, ∑ ε' : nablaBlock (m + 3) b → Bool,
                ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
                  ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                  |yBlock (m + 1) b ε' t|) * |h t| := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ t ∈ Uset, ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
                ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
                  ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                  |yBlock (m + 1) b ε' t|) * |h t| := Finset.sum_comm
          _ = ∑ t ∈ Uset,
                ((alphaWeight (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 3))⁻¹ *
                  ∑ b : NablaIdx (m + 3),
                    ((2 : ℝ) ^ (nablaBlock (m + 3) b).card)⁻¹ *
                      ∑ ε' : nablaBlock (m + 3) b → Bool, |yBlock (m + 1) b ε' t|) * |h t| := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ε' _ => by ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [h1m]
    calc ∑ m ∈ Finset.range N,
          ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
            |dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h)|
        ≤ ∑ t ∈ Uset,
            (∑ n ∈ Finset.Ico 1 (N + 1),
              (alphaWeight n)⁻¹ * ((2 : ℝ) ^ (n + 2))⁻¹ *
                ∑ b : NablaIdx (n + 2),
                  ((2 : ℝ) ^ (nablaBlock (n + 2) b).card)⁻¹ *
                    ∑ ε' : nablaBlock (n + 2) b → Bool, |yBlock n b ε' t|) * |h t| := by
          rw [← hswap]; exact hstep1
      _ ≤ ∑ t ∈ Uset, (6000000 : ℝ) * |h t| := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_right (sum_range_yBlock_le (N + 1) t) (abs_nonneg _)
      _ = 6000000 * ∑ t ∈ Uset, |h t| := by rw [← Finset.mul_sum]
      _ ≤ 6000000 * ∑' t : K, |h t| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_abs_L1 h)
      _ = 6000000 * ‖h‖ := by rw [norm_L1_eq_tsum]
  -- Combine level 0 and levels `1..N`.
  have hrange_eq : ∑ j ∈ Finset.range (bucketOffset (N + 1)), |dualSeq j (q₁, q₂)| =
      (∑ w : Node 1, |dualOfBucket ⟨0, w⟩ (q₁, mk2 h)|) +
      ∑ m ∈ Finset.range N,
        ∑ b : NablaIdx (m + 3), ∑ ε' : nablaBlock (m + 3) b → Bool,
          |dualOfBucket ⟨m + 1, ⟨b, ε'⟩⟩ (q₁, mk2 h)| := by
    rw [sum_range_bucketOffset, ← hq₂, ← mk2_apply, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => by simp [dualSeq]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ε' _ => by simp [dualSeq]
  have hq₂_le : ‖q₂‖ ≤ ‖(q₁, q₂)‖ := le_max_right _ _
  have hfinal : 6010000 * ‖h‖ ≤ 6010000 * ‖(q₁, q₂)‖ + ε := by
    have h1 : ‖h‖ ≤ ‖(q₁, q₂)‖ + ε / 6010000 := by linarith
    linarith
  linarith

lemma summable_abs_dualSeq (x : X) : Summable (fun j : ℕ => |dualSeq j x|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (fun s => sum_abs_dualSeq_le s x)

lemma tsum_abs_dualSeq_le (x : X) : ∑' j : ℕ, |dualSeq j x| ≤ 6010000 * ‖x‖ :=
  (summable_abs_dualSeq x).tsum_le_of_sum_le (fun s => sum_abs_dualSeq_le s x)

/-- Summability of `‖(dualSeq j).comp U‖` via 1-summing `U*`! -/
lemma summable_norm_dualSeq_comp_U : Summable (fun j : ℕ => ‖(dualSeq j).comp U‖) := by
  refine summable_of_sum_le (c := 6010000) (fun _ => norm_nonneg _) (fun s => ?_)
  exact sum_norm_comp_U_le s dualSeq (by norm_num : (0 : ℝ) ≤ 6010000) (fun x hx => by
    calc ∑ j ∈ s, |dualSeq j x| ≤ 6010000 * ‖x‖ := sum_abs_dualSeq_le s x
      _ ≤ 6010000 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 6010000 := mul_one _)

/-!
### Section 7: Zero-operator condition and unit trace
-/

/-- Absolute summability of `j ↦ alphaSeq j • (dualSeq j x • rawVecSeq j)` in `C0`. -/
lemma summable_raw_series (x : X) :
    Summable (fun j : ℕ => alphaSeq j • (dualSeq j x • rawVecSeq j)) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (summable_abs_dualSeq x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (alphaSeq_pos j)]
  have ha := alphaSeq_le_one j
  have hv := norm_rawVecSeq_le_one j
  have h1 : |dualSeq j x| * ‖rawVecSeq j‖ ≤ |dualSeq j x| * 1 :=
    mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h2 : alphaSeq j * (|dualSeq j x| * ‖rawVecSeq j‖) ≤ 1 * |dualSeq j x| := by
    calc alphaSeq j * (|dualSeq j x| * ‖rawVecSeq j‖)
        ≤ alphaSeq j * |dualSeq j x| := by
          refine mul_le_mul_of_nonneg_left (by linarith) (alphaSeq_pos j).le
      _ ≤ 1 * |dualSeq j x| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  linarith

/-- Zero-operator condition: `HasSum (fun j => alphaSeq j • (dualSeq j x • vecSeq j)) 0` for all `x : X`. -/
theorem hasSum_rank1_zero (x : X) :
    HasSum (fun j : ℕ => alphaSeq j • (dualSeq j x • vecSeq j)) (0 : X) := by
  have hraw := (summable_raw_series x).hasSum
  let S : C0 := ∑' j : ℕ, alphaSeq j • (dualSeq j x • rawVecSeq j)
  have hS_in_N1 : S ∈ N1 := by
    rw [mem_N1_iff]
    intro m v
    rcases x with ⟨q₁, q₂⟩
    rcases mk2_surjective q₂ with ⟨h, rfl⟩
    have hpair_sum : HasSum (fun j : ℕ => alphaSeq j * dualSeq j (q₁, mk2 h) * pairC0 m v (rawVecSeq j))
        (pairC0 m v S) := by
      have hmap := hraw.map (pairC0 m v) (pairC0 m v).continuous
      convert hmap using 1
      ext j
      rw [Function.comp_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    -- Evaluate partial sums along `bucketOffset (N + 1)` using `betaRank1_sub`!
    let φ : (K → ℝ) → ℝ := fun f => ∑' t : K, f t * h t
    let ψ : (K → ℝ) → ℝ := fun g => kPair (zVec m v) g
    have hφ_fin : ∀ (f : K → ℝ) (A : Finset K), (∀ t, t ∉ A → f t = 0) →
        φ f = ∑ t ∈ A, f t * h t := by
      intro f A hA
      exact tsum_eq_sum (fun t ht => by rw [hA t ht, zero_mul])
    have hφ_y : ∀ (n : ℕ) (u : Node (n + 2)),
        φ (yVec n u) = bsign (last u) * φ (zVec (n + 1) (init u)) - φ (zVec n (init (init u))) := by
      intro n u
      let A := levelSet (n + 1) ∪ levelSet (n + 2) ∪ levelSet (n + 3)
      rw [hφ_fin (yVec n u) A (fun _ ht => yVec_eq_zero_of_not_mem ht)]
      have h1 : φ (zVec (n + 1) (init u)) = ∑ t ∈ A, zVec (n + 1) (init u) t * h t := by
        apply hφ_fin
        intro t ht
        apply zVec_eq_zero_of_not_mem
        intro hmem; apply ht
        rw [Finset.mem_union] at hmem
        rw [Finset.mem_union, Finset.mem_union]
        rcases hmem with h2 | h3
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      have h2 : φ (zVec n (init (init u))) = ∑ t ∈ A, zVec n (init (init u)) t * h t := by
        apply hφ_fin
        intro t ht
        apply zVec_eq_zero_of_not_mem
        intro hmem; apply ht
        exact Finset.mem_union_left _ hmem
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold yVec; ring
    have hψ_dual : ∀ (n : ℕ) (w : Node (n + 1)),
        ψ (zDual (n + 1) w) = (1 / 2 : ℝ) *
          (ψ (gCoord (n + 2) (snoc w false)) - ψ (gCoord (n + 2) (snoc w true))) := by
      intro n w
      change kPair (zVec m v) (zDual (n + 1) w) = _
      unfold zDual
      rw [kPair_mul_right]
      congr 1
      exact kPair_sub_right (summable_mu_zVec_mul m v _) (summable_mu_zVec_mul m v _)
    have hψ_q : ∀ (n : ℕ) (w : Node n),
        ψ (zDual n w) = (1 / 4 : ℝ) * (
          ψ (gCoord (n + 2) (snoc (snoc w false) false)) +
          ψ (gCoord (n + 2) (snoc (snoc w false) true)) +
          ψ (gCoord (n + 2) (snoc (snoc w true) false)) +
          ψ (gCoord (n + 2) (snoc (snoc w true) true))) :=
      fun n w => kPair_zVec_zDual_eq_quarter_sum m n v w
    have hpartial : ∀ N : ℕ,
        ∑ j ∈ Finset.range (bucketOffset (N + 1)),
          alphaSeq j * dualSeq j (q₁, mk2 h) * pairC0 m v (rawVecSeq j) =
        betaRank1 (N + 1) φ ψ := by
      intro N
      rw [sum_range_bucketOffset, Finset.sum_range_succ', add_comm]
      -- Level 0 = `betaRank1 1 φ ψ`.
      have hlev0 : ∑ w : Node 1,
          alphaSeq (idxEquiv ⟨0, w⟩) * dualSeq (idxEquiv ⟨0, w⟩) (q₁, mk2 h) *
            pairC0 m v (rawVecSeq (idxEquiv ⟨0, w⟩)) = betaRank1 1 φ ψ := by
        unfold betaRank1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [alphaSeq, dualSeq, rawVecSeq, Equiv.symm_apply_apply, alphaOfBucket,
          dualOfBucket, rawVecOfBucket, smul_apply, smul_eq_mul,
          xDualOfFin_apply, pairC0_eq_kPair]
        have hφw : φ (zVec 1 w) = ∑ t ∈ levelSet 2 ∪ levelSet 3, zVec 1 w t * h t :=
          hφ_fin _ _ (fun _ ht => zVec_eq_zero_of_not_mem ht)
        have hψw : ψ (zDual 1 w) = kPair (zVec m v) (fun t => (zDualC0 1 w).1 t) := rfl
        rw [hφw, ← hψw]
        ring
      -- Level `k + 1` = `betaRank1 (k + 2) φ ψ - betaRank1 (k + 1) φ ψ`.
      have hlevk : ∀ k : ℕ,
          ∑ x' : BucketType (k + 1),
            alphaSeq (idxEquiv ⟨k + 1, x'⟩) * dualSeq (idxEquiv ⟨k + 1, x'⟩) (q₁, mk2 h) *
              pairC0 m v (rawVecSeq (idxEquiv ⟨k + 1, x'⟩)) =
          betaRank1 (k + 2) φ ψ - betaRank1 (k + 1) φ ψ := by
        intro k
        rw [Fintype.sum_sigma]
        have hrewrite : ∀ (b : NablaIdx (k + 3)),
            ∑ ε' : nablaBlock (k + 3) b → Bool,
              alphaSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) *
                dualSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) (q₁, mk2 h) *
                pairC0 m v (rawVecSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩)) =
            ((2 : ℝ) ^ (k + 3))⁻¹ *
              ∑ u : nablaBlock (k + 3) b, φ (yVec (k + 1) u.1) * ψ (gCoord (k + 3) u.1) := by
          intro b
          have hterm : ∀ ε' : nablaBlock (k + 3) b → Bool,
              alphaSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) *
                dualSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) (q₁, mk2 h) *
                pairC0 m v (rawVecSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩)) =
              ((2 : ℝ) ^ (k + 3))⁻¹ * (((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
                ((∑ u : nablaBlock (k + 3) b, bsign (ε' u) * φ (yVec (k + 1) u.1)) *
                 (∑ u : nablaBlock (k + 3) b, bsign (ε' u) * ψ (gCoord (k + 3) u.1)))) := by
            intro ε'
            simp only [alphaSeq, dualSeq, rawVecSeq, Equiv.symm_apply_apply, alphaOfBucket,
              dualOfBucket, rawVecOfBucket, smul_apply, smul_eq_mul,
              xDualOfFin_apply, pairC0_eq_kPair]
            have hα : alphaWeight (k + 1) ≠ 0 := (alphaWeight_pos (k + 1)).ne'
            have hφb : ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                yBlock (k + 1) b ε' t * h t =
                ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * φ (yVec (k + 1) u.1) := by
              calc ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                    yBlock (k + 1) b ε' t * h t
                  = ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                      ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * (yVec (k + 1) u.1 t * h t) := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    unfold yBlock; rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u _ => by ring
                _ = ∑ u : nablaBlock (k + 3) b,
                      bsign (ε' u) * ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                        yVec (k + 1) u.1 t * h t := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
                _ = ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * φ (yVec (k + 1) u.1) := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    congr 1
                    exact (hφ_fin _ _ (fun _ ht => yVec_eq_zero_of_not_mem ht)).symm
            have hψb : kPair (zVec m v) (fun t => (gBlockC0 (k + 1) b ε').1 t) =
                ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * ψ (gCoord (k + 3) u.1) := by
              rw [← pairC0_eq_kPair, pairC0_apply]
              calc ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2),
                    mu t * zVec m v t * gBlock (k + 1) b ε' t
                  = ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2),
                      ∑ u : nablaBlock (k + 3) b,
                        bsign (ε' u) * (mu t * zVec m v t * gCoord (k + 3) u.1 t) := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    unfold gBlock; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u _ => by ring
                _ = ∑ u : nablaBlock (k + 3) b,
                      bsign (ε' u) * ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2),
                        mu t * zVec m v t * gCoord (k + 3) u.1 t := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
                _ = ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * ψ (gCoord (k + 3) u.1) := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    congr 1
                    change ∑ t ∈ levelSet (m + 1) ∪ levelSet (m + 2),
                      mu t * zVec m v t * gCoord (k + 3) u.1 t = kPair (zVec m v) (gCoord (k + 3) u.1)
                    unfold kPair
                    symm
                    exact tsum_eq_sum (fun t ht => by rw [zVec_eq_zero_of_not_mem ht]; ring)
            rw [hφb, hψb]
            have hcancel : alphaWeight (k + 1) * ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
                ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹) =
                ((2 : ℝ) ^ (k + 3))⁻¹ * ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ := by
              field_simp [hα]
            calc alphaWeight (k + 1) *
                  ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
                    ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
                    ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * φ (yVec (k + 1) u.1)) *
                  ∑ u : nablaBlock (k + 3) b, bsign (ε' u) * ψ (gCoord (k + 3) u.1)
                = (alphaWeight (k + 1) * ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
                    ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹)) *
                  ((∑ u : nablaBlock (k + 3) b, bsign (ε' u) * φ (yVec (k + 1) u.1)) *
                   (∑ u : nablaBlock (k + 3) b, bsign (ε' u) * ψ (gCoord (k + 3) u.1))) := by ring
              _ = _ := by rw [hcancel]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
          exact avg_yBlock_gBlock (k + 1) b (fun u => φ (yVec (k + 1) u)) (fun u => ψ (gCoord (k + 3) u))
        simp_rw [hrewrite, ← Finset.mul_sum]
        rw [← sum_node_eq_sum_nablaBlock (k + 1) (fun u => φ (yVec (k + 1) u) * ψ (gCoord (k + 3) u))]
        exact (betaRank1_sub (k + 1) φ ψ (hφ_y (k + 1)) (hψ_dual (k + 1)) (hψ_q (k + 1))).symm
      rw [hlev0]
      simp_rw [hlevk]
      -- Telescope `betaRank1 1 + ∑_{k < N} (betaRank1 (k+2) - betaRank1 (k+1)) = betaRank1 (N+1)`.
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        ring
    have hbeta_zero : ∀ N : ℕ, m ≤ N → betaRank1 (N + 1) φ ψ = 0 := by
      intro N hN
      unfold betaRank1
      have h0 : ∀ w : Node (N + 1), φ (zVec (N + 1) w) * ψ (zDual (N + 1) w) = 0 := by
        intro w
        change φ (zVec (N + 1) w) * kPair (zVec m v) (zDual (N + 1) w) = 0
        rw [kPair_zVec_zDual, dif_neg (by omega : m ≠ N + 1), mul_zero]
      rw [Finset.sum_eq_zero (fun w _ => h0 w), mul_zero]
    have htend : Tendsto (fun N : ℕ =>
        ∑ j ∈ Finset.range (bucketOffset (N + 1)),
          alphaSeq j * dualSeq j (q₁, mk2 h) * pairC0 m v (rawVecSeq j))
        atTop (nhds (pairC0 m v S)) := by
      have hnat := hpair_sum.tendsto_sum_nat
      have hbo : Tendsto (fun N : ℕ => bucketOffset (N + 1)) atTop atTop :=
        (bucketOffset_strictMono.tendsto_atTop).comp (tendsto_add_atTop_nat 1)
      exact hnat.comp hbo
    have htend0 : Tendsto (fun N : ℕ =>
        ∑ j ∈ Finset.range (bucketOffset (N + 1)),
          alphaSeq j * dualSeq j (q₁, mk2 h) * pairC0 m v (rawVecSeq j))
        atTop (nhds 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := m) (fun N hN => ?_)
      rw [hpartial N, hbeta_zero N hN]
    exact tendsto_nhds_unique htend htend0
  -- Map `hraw` through `g ↦ (mk1 g, 0)` and use `mk1 S = 0`!
  let L : C0 →L[ℝ] X := (ContinuousLinearMap.inl ℝ X1 X2).comp mk1
  have hS0 : L S = 0 := by
    change (mk1 S, (0 : X2)) = (0, 0)
    apply Prod.ext
    · apply QWrap.ext
      change (Submodule.Quotient.mk S : C0 ⧸ N1) = 0
      exact (Submodule.Quotient.mk_eq_zero N1).mpr hS_in_N1
    · rfl
  have hmap := hraw.map L L.continuous
  rw [hS0] at hmap
  convert hmap using 1
  ext j <;> simp [L, vecSeq, map_smul]

/-- Unit trace: `HasSum (fun j => alphaSeq j * dualSeq j (U (vecSeq j))) 1`. -/
theorem hasSum_trace_one :
    HasSum (fun j : ℕ => alphaSeq j * dualSeq j (U (vecSeq j))) 1 := by
  have hsum : Summable (fun j : ℕ => alphaSeq j * dualSeq j (U (vecSeq j))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      summable_norm_dualSeq_comp_U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (alphaSeq_pos j)]
    have h1 : |dualSeq j (U (vecSeq j))| ≤ ‖(dualSeq j).comp U‖ := by
      calc |((dualSeq j).comp U) (vecSeq j)|
          = ‖((dualSeq j).comp U) (vecSeq j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(dualSeq j).comp U‖ * ‖vecSeq j‖ := ((dualSeq j).comp U).le_opNorm (vecSeq j)
        _ ≤ ‖(dualSeq j).comp U‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_vecSeq_le_one j) (norm_nonneg _)
        _ = ‖(dualSeq j).comp U‖ := mul_one _
    calc alphaSeq j * |dualSeq j (U (vecSeq j))|
        ≤ 1 * ‖(dualSeq j).comp U‖ :=
          mul_le_mul (alphaSeq_le_one j) h1 (abs_nonneg _) zero_le_one
      _ = ‖(dualSeq j).comp U‖ := one_mul _
  -- Compute every partial sum over `bucketOffset (N + 1)` to be literally `1`!
  have hpartial : ∀ N : ℕ,
      ∑ j ∈ Finset.range (bucketOffset (N + 1)),
        alphaSeq j * dualSeq j (U (vecSeq j)) = 1 := by
    intro N
    rw [sum_range_bucketOffset, Finset.sum_range_succ', add_comm]
    -- Level 0 sums to `1`.
    have h0 : ∑ w : Node 1,
        alphaSeq (idxEquiv ⟨0, w⟩) * dualSeq (idxEquiv ⟨0, w⟩) (U (vecSeq (idxEquiv ⟨0, w⟩))) = 1 := by
      have hterm : ∀ w : Node 1,
          alphaSeq (idxEquiv ⟨0, w⟩) * dualSeq (idxEquiv ⟨0, w⟩) (U (vecSeq (idxEquiv ⟨0, w⟩))) =
            (1 / 2 : ℝ) := by
        intro w
        simp only [alphaSeq, dualSeq, vecSeq, rawVecSeq, Equiv.symm_apply_apply, alphaOfBucket,
          dualOfBucket, rawVecOfBucket, U_apply, U0_mk1, smul_apply,
          smul_eq_mul, xDualOfFin_apply, U0Raw_apply]
        have hk : ∑ t ∈ levelSet 2 ∪ levelSet 3, zVec 1 w t * (mu t * (zDualC0 1 w).1 t) =
            kPair (zVec 1 w) (zDual 1 w) := by
          unfold kPair
          symm
          rw [tsum_eq_sum (s := levelSet 2 ∪ levelSet 3) (fun t ht => by
            rw [zVec_eq_zero_of_not_mem ht]; ring)]
          refine Finset.sum_congr rfl fun t _ => ?_
          change mu t * zVec 1 w t * zDual 1 w t = zVec 1 w t * (mu t * zDual 1 w t)
          ring
        rw [hk, kPair_zVec_zDual]
        simp
      simp_rw [hterm]
      simp
    -- Every level `k + 1` sums to `0`.
    have hk0 : ∀ k : ℕ,
        ∑ x' : BucketType (k + 1),
          alphaSeq (idxEquiv ⟨k + 1, x'⟩) *
            dualSeq (idxEquiv ⟨k + 1, x'⟩) (U (vecSeq (idxEquiv ⟨k + 1, x'⟩))) = 0 := by
      intro k
      rw [Fintype.sum_sigma]
      have hb : ∀ b : NablaIdx (k + 3),
          ∑ ε' : nablaBlock (k + 3) b → Bool,
            alphaSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) *
              dualSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) (U (vecSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩))) =
          ((2 : ℝ) ^ (k + 3))⁻¹ *
            ∑ u : nablaBlock (k + 3) b, kPair (yVec (k + 1) u.1) (gCoord (k + 3) u.1) := by
        intro b
        have hterm : ∀ ε' : nablaBlock (k + 3) b → Bool,
            alphaSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) *
              dualSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩) (U (vecSeq (idxEquiv ⟨k + 1, ⟨b, ε'⟩⟩))) =
            ((2 : ℝ) ^ (k + 3))⁻¹ * (((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
              ∑ t ∈ levelSet (k + 3), mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t) := by
          intro ε'
          simp only [alphaSeq, dualSeq, vecSeq, rawVecSeq, Equiv.symm_apply_apply, alphaOfBucket,
            dualOfBucket, rawVecOfBucket, U_apply, U0_mk1, smul_apply,
            smul_eq_mul, xDualOfFin_apply, U0Raw_apply]
          have hα : alphaWeight (k + 1) ≠ 0 := (alphaWeight_pos (k + 1)).ne'
          have hsum_eq' : ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
              yBlock (k + 1) b ε' t * (mu t * (gBlockC0 (k + 1) b ε').1 t) =
              ∑ t ∈ levelSet (k + 3), mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t := by
            calc ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                  yBlock (k + 1) b ε' t * (mu t * (gBlockC0 (k + 1) b ε').1 t)
                = ∑ t ∈ levelSet (k + 2) ∪ levelSet (k + 3) ∪ levelSet (k + 4),
                    mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t :=
                  Finset.sum_congr rfl fun t _ => by
                    change yBlock (k + 1) b ε' t * (mu t * gBlock (k + 1) b ε' t) = _; ring
              _ = ∑ t ∈ levelSet (k + 3), mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t := by
                  symm
                  refine Finset.sum_subset ?_ (fun t _ ht => by
                    rw [gBlock_eq_zero_of_not_mem ht, mul_zero])
                  intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)
          rw [hsum_eq']
          have hcancel : alphaWeight (k + 1) * ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
              ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹) =
              ((2 : ℝ) ^ (k + 3))⁻¹ * ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ := by
            field_simp [hα]
          calc alphaWeight (k + 1) *
                ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
                  ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
                  ∑ t ∈ levelSet (k + 3), mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t)
              = (alphaWeight (k + 1) * ((alphaWeight (k + 1))⁻¹ * ((2 : ℝ) ^ (k + 3))⁻¹ *
                  ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹)) *
                ∑ t ∈ levelSet (k + 3), mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t := by ring
            _ = _ := by rw [hcancel]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        calc ∑ t ∈ levelSet (k + 3), ((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
              ∑ ε' : nablaBlock (k + 3) b → Bool,
                mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t
            = ∑ t ∈ levelSet (k + 3), mu t * (((2 : ℝ) ^ (nablaBlock (k + 3) b).card)⁻¹ *
                ∑ ε' : nablaBlock (k + 3) b → Bool,
                  yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              have hpull : ∑ ε' : nablaBlock (k + 3) b → Bool,
                  mu t * yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t =
                  mu t * ∑ ε' : nablaBlock (k + 3) b → Bool,
                    yBlock (k + 1) b ε' t * gBlock (k + 1) b ε' t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ε' _ => by ring
              rw [hpull]; ring
          _ = ∑ t ∈ levelSet (k + 3), mu t *
                ∑ u : nablaBlock (k + 3) b, yVec (k + 1) u.1 t * gCoord (k + 3) u.1 t := by
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 1
              exact avg_yBlock_gBlock (k + 1) b (fun u => yVec (k + 1) u t) (fun u => gCoord (k + 3) u t)
          _ = ∑ u : nablaBlock (k + 3) b, ∑ t ∈ levelSet (k + 3),
                mu t * yVec (k + 1) u.1 t * gCoord (k + 3) u.1 t := by
              simp_rw [Finset.mul_sum, ← mul_assoc]
              exact Finset.sum_comm
          _ = ∑ u : nablaBlock (k + 3) b, kPair (yVec (k + 1) u.1) (gCoord (k + 3) u.1) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              unfold kPair
              symm
              exact tsum_eq_sum (fun t ht => by rw [gCoord_eq_zero_of_not_mem_levelSet ht, mul_zero])
      simp_rw [hb, ← Finset.mul_sum]
      rw [← sum_node_eq_sum_nablaBlock (k + 1) (fun u => kPair (yVec (k + 1) u) (gCoord (k + 3) u))]
      rw [sum_kPair_yVec_gCoord (k + 1), mul_zero]
    rw [h0, Finset.sum_eq_zero (fun k _ => hk0 k), add_zero]
  have htend : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (bucketOffset (N + 1)), alphaSeq j * dualSeq j (U (vecSeq j)))
      atTop (nhds (∑' j : ℕ, alphaSeq j * dualSeq j (U (vecSeq j)))) := by
    have hnat := hsum.hasSum.tendsto_sum_nat
    have hbo : Tendsto (fun N : ℕ => bucketOffset (N + 1)) atTop atTop :=
      (bucketOffset_strictMono.tendsto_atTop).comp (tendsto_add_atTop_nat 1)
    exact hnat.comp hbo
  have htend1 : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range (bucketOffset (N + 1)), alphaSeq j * dualSeq j (U (vecSeq j)))
      atTop (nhds 1) := by
    simp_rw [hpartial]
    exact tendsto_const_nhds
  have heq : ∑' j : ℕ, alphaSeq j * dualSeq j (U (vecSeq j)) = 1 :=
    tendsto_nhds_unique htend htend1
  rw [← heq]
  exact hsum.hasSum

/-!
### Section 8: Dense increasing finite-dimensional filtration `Xsub : ℕ → Submodule ℝ X`
-/

instance : Nonempty K :=
  ⟨⟨0, deltaIdxOf 0 (fun i => Fin.elim0 i), fun _ => false⟩⟩

/-- Surjective enumeration of the countable space `K`. -/
def enumK : ℕ → K := Classical.choose (exists_surjective_nat K)

lemma enumK_surjective : Function.Surjective enumK :=
  Classical.choose_spec (exists_surjective_nat K)

/-- Finite generating set at stage `n`. -/
def XgenSet (n : ℕ) : Set X :=
  ((fun k => (mk1 (basisC0 (enumK k)), (0 : X2))) '' (Finset.range (n + 1) : Set ℕ)) ∪
  ((fun k => ((0 : X1), mk2 (basisL1 (enumK k)))) '' (Finset.range (n + 1) : Set ℕ))

lemma XgenSet_finite (n : ℕ) : (XgenSet n).Finite :=
  ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)

/-- Increasing finite-dimensional subspaces `Xsub n ≤ X`. -/
def Xsub (n : ℕ) : Submodule ℝ X := Submodule.span ℝ (XgenSet n)

lemma Xsub_mono : Monotone Xsub := by
  intro m n hmn
  apply Submodule.span_mono
  intro x hx
  simp only [XgenSet, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hx ⊢
  rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨k, by omega, rfl⟩
  · exact Or.inr ⟨k, by omega, rfl⟩

instance Xsub_finiteDimensional (n : ℕ) : FiniteDimensional ℝ (Xsub n) :=
  FiniteDimensional.span_of_finite ℝ (XgenSet_finite n)

lemma basisC0_mem_Xsub {n k : ℕ} (hk : k ≤ n) :
    (mk1 (basisC0 (enumK k)), (0 : X2)) ∈ Xsub n := by
  apply Submodule.subset_span
  simp only [XgenSet, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  exact Or.inl ⟨k, by omega, rfl⟩

lemma basisL1_mem_Xsub {n k : ℕ} (hk : k ≤ n) :
    ((0 : X1), mk2 (basisL1 (enumK k))) ∈ Xsub n := by
  apply Submodule.subset_span
  simp only [XgenSet, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  exact Or.inr ⟨k, by omega, rfl⟩

lemma exists_fin_approx_C0 (g : C0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S₁ : Finset K, ‖g - ∑ t ∈ S₁, (g.1 t) • basisC0 t‖ ≤ δ := by
  have hg_ev : ∀ᶠ t : K in cofinite, |g.1 t| < δ := by
    have ht := (Metric.tendsto_nhds.mp g.2) δ hδ
    filter_upwards [ht] with t ht
    simpa [Real.dist_eq] using ht
  have hS1_fin : {t : K | ¬ |g.1 t| < δ}.Finite := Filter.eventually_cofinite.mp hg_ev
  refine ⟨hS1_fin.toFinset, ?_⟩
  let S₁ : Finset K := hS1_fin.toFinset
  let g' : C0 := ∑ t ∈ S₁, (g.1 t) • basisC0 t
  change ‖(g - g').1‖ ≤ δ
  refine lp.norm_le_of_forall_le hδ.le (fun s => ?_)
  have hval : (g - g').1 s = g.1 s - ∑ t ∈ S₁, g.1 t * (basisC0 t).1 s := by
    have hg's : g'.1 s = ∑ t ∈ S₁, g.1 t * (basisC0 t).1 s := by
      change (∑ t ∈ S₁, (g.1 t) • basisC0 t).1 s = _
      have hcoe : (∑ t ∈ S₁, (g.1 t) • basisC0 t).1 = ∑ t ∈ S₁, (g.1 t) • (basisC0 t).1 :=
        map_sum C0Sub.subtype _ S₁
      rw [hcoe, lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change g.1 s - g'.1 s = _
    rw [hg's]
  rw [Real.norm_eq_abs, hval]
  by_cases hs : s ∈ S₁
  · have hsum : ∑ t ∈ S₁, g.1 t * (basisC0 t).1 s = g.1 s := by
      rw [Finset.sum_eq_single s]
      · simp [basisC0_apply]
      · intro t _ hne; simp [basisC0_apply, hne.symm]
      · intro hnot; exact absurd hs hnot
    rw [hsum, sub_self, abs_zero]
    exact hδ.le
  · have hsum : ∑ t ∈ S₁, g.1 t * (basisC0 t).1 s = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : s ≠ t := fun heq => hs (heq ▸ ht)
      simp [basisC0_apply, hne]
    rw [hsum, sub_zero]
    have hnot : ¬ (¬ |g.1 s| < δ) := fun hc => hs (hS1_fin.mem_toFinset.mpr hc)
    push Not at hnot
    exact hnot.le

lemma exists_fin_approx_L1 (h : L1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S₂ : Finset K, ‖h - ∑ t ∈ S₂, (h t) • basisL1 t‖ < δ := by
  have hh_sum : HasSum (fun t : K => (h t) • basisL1 t) h := by
    have heq : (fun t : K => (h t) • basisL1 t) = (fun t : K => lp.single 1 t (h t)) :=
      funext fun t => (lp_single_eq_smul_basisL1 t (h t)).symm
    rw [heq]
    exact lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) h
  rcases ((Metric.tendsto_nhds.mp hh_sum) δ hδ).exists with ⟨S₂, hS₂⟩
  exact ⟨S₂, by simpa [dist_eq_norm, norm_sub_rev] using hS₂⟩

/-- The union `⋃ n, Xsub n` is dense in `X`. -/
theorem dense_iUnion_Xsub : Dense (⋃ n : ℕ, (Xsub n : Set X)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  rcases x with ⟨q₁, q₂⟩
  rcases mk1_surjective q₁ with ⟨g, rfl⟩
  rcases mk2_surjective q₂ with ⟨h, rfl⟩
  rcases exists_fin_approx_C0 g (half_pos hε) with ⟨S₁, hg'_diff⟩
  rcases exists_fin_approx_L1 h (half_pos hε) with ⟨S₂, hh'_diff⟩
  let g' : C0 := ∑ t ∈ S₁, (g.1 t) • basisC0 t
  let h' : L1 := ∑ t ∈ S₂, (h t) • basisL1 t
  let preIdx : K → ℕ := fun t => Classical.choose (enumK_surjective t)
  have hpre : ∀ t : K, enumK (preIdx t) = t := fun t => Classical.choose_spec (enumK_surjective t)
  let N : ℕ := (S₁ ∪ S₂).sup preIdx
  let y : X := (mk1 g', mk2 h')
  have hy_mem : y ∈ Xsub N := by
    have h1 : (mk1 g', (0 : X2)) ∈ Xsub N := by
      have heq : (mk1 g', (0 : X2)) = ∑ t ∈ S₁, (g.1 t) • (mk1 (basisC0 t), (0 : X2)) := by
        apply Prod.ext
        · change mk1.toLinearMap (∑ t ∈ S₁, (g.1 t) • basisC0 t) = (∑ t ∈ S₁, (g.1 t) • (mk1 (basisC0 t), (0 : X2))).1
          rw [map_sum, Prod.fst_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          change mk1 ((g.1 t) • basisC0 t) = (g.1 t) • mk1 (basisC0 t)
          exact map_smul mk1 (g.1 t) (basisC0 t)
        · rw [Prod.snd_sum]
          exact (Finset.sum_eq_zero fun t _ => smul_zero (g.1 t)).symm
      rw [heq]
      refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
      rw [← hpre t]
      exact basisC0_mem_Xsub (Finset.le_sup (f := preIdx) (Finset.mem_union_left _ ht))
    have h2 : ((0 : X1), mk2 h') ∈ Xsub N := by
      have heq : ((0 : X1), mk2 h') = ∑ t ∈ S₂, (h t) • ((0 : X1), mk2 (basisL1 t)) := by
        apply Prod.ext
        · rw [Prod.fst_sum]
          exact (Finset.sum_eq_zero fun t _ => smul_zero (h t)).symm
        · change mk2.toLinearMap (∑ t ∈ S₂, (h t) • basisL1 t) = (∑ t ∈ S₂, (h t) • ((0 : X1), mk2 (basisL1 t))).2
          rw [map_sum, Prod.snd_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          change mk2 ((h t) • basisL1 t) = (h t) • mk2 (basisL1 t)
          exact map_smul mk2 (h t) (basisL1 t)
      rw [heq]
      refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
      rw [← hpre t]
      exact basisL1_mem_Xsub (Finset.le_sup (f := preIdx) (Finset.mem_union_right _ ht))
    have hsum : y = (mk1 g', (0 : X2)) + ((0 : X1), mk2 h') := by
      apply Prod.ext <;> simp only [y, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    rw [hsum]
    exact Submodule.add_mem _ h1 h2
  refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨N, hy_mem⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hdiff : (mk1 g, mk2 h) - y = (mk1 (g - g'), mk2 (h - h')) := by
    apply Prod.ext
    · exact (map_sub mk1 g g').symm
    · exact (map_sub mk2 h h').symm
  rw [hdiff, Prod.norm_def, max_lt_iff]
  exact ⟨(norm_mk1_le _).trans_lt (hg'_diff.trans_lt (half_lt_self hε)),
         (norm_mk2_le _).trans_lt (hh'_diff.trans (half_lt_self hε))⟩

end

end MO220190
end ModOperatorSpace

section ModJamesSpace

/-!
# Vector-valued James space `Z = W_0 ⊂ W_∞` with shrinking FDD and `Z'' ≃L[ℝ] W_∞`

Given a real Banach space `X` and an increasing sequence of finite-dimensional subspaces
`Xsub : ℕ → Submodule ℝ X` whose union is dense in `X`, we construct:
1. The Banach space `WInf Xsub` of sequences `a : ℕ → X` with `a n ∈ Xsub n` and finite
   James 2-variation norm `‖a‖ = sup_p √(‖a(p_0)‖^2 + ∑ ‖a(p_{j+1}) - a(p_j)‖^2)`.
2. The closed subspace `ZSpace Xsub := {a : WInf Xsub | a n → 0}`.
3. The surjective limit map `phi : WInf Xsub →L[ℝ] X` (`‖phi‖ ≤ 1`, `ker phi = ZSpace Xsub`)
   with explicit bounded lifting (`∀ x, ∃ a, phi a = x ∧ ‖a‖ ≤ 2 * ‖x‖`).
4. Truncations `Q N : WInf Xsub →L[ℝ] ZSpace Xsub` (`‖Q N‖ ≤ √2`) giving a shrinking FDD of
   `ZSpace Xsub` (`∀ f : StrongDual ℝ (ZSpace Xsub), ‖f - f.comp (Q_Z N)‖ → 0`).
5. Explicit linear homeomorphism `bidualEquiv : WInf Xsub ≃L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))`
   extending `NormedSpace.inclusionInDoubleDual ℝ (ZSpace Xsub)`.
6. Finite-rank contractions `P N = (inclN N).comp (projN N) : WInf Xsub →L[ℝ] WInf Xsub`
   factoring through the finite-dimensional space `FinTuple Xsub N := ∀ k : Fin (N + 1), Xsub k`,
   with `‖P N‖ ≤ 1` and `∀ a : WInf Xsub, P N a → a` in norm.
-/

open scoped BigOperators
open Filter Topology

namespace MO220190

noncomputable section

section James

variable {X : Type*} [NormedAddCommGroup X]

/-!
### Section 1: James 2-variation seminorms and Minkowski inequality
-/

/-- Strictly increasing index tuple of length `k + 1`. -/
abbrev IncTuple := Σ k : ℕ, {p : Fin (k + 1) → ℕ // StrictMono p}

/-- Squared James 2-variation along a tuple `p`. -/
def jSumSq (a : ℕ → X) (pk : IncTuple) : ℝ :=
  ‖a (pk.2.1 0)‖ ^ 2 + ∑ j : Fin pk.1, ‖a (pk.2.1 j.succ) - a (pk.2.1 j.castSucc)‖ ^ 2

/-- James 2-variation seminorm along a tuple `p`. -/
def jSeminorm (a : ℕ → X) (pk : IncTuple) : ℝ :=
  Real.sqrt (jSumSq a pk)

lemma jSumSq_nonneg (a : ℕ → X) (pk : IncTuple) : 0 ≤ jSumSq a pk := by
  unfold jSumSq
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma jSeminorm_nonneg (a : ℕ → X) (pk : IncTuple) : 0 ≤ jSeminorm a pk :=
  Real.sqrt_nonneg _

lemma jSeminorm_sq (a : ℕ → X) (pk : IncTuple) : (jSeminorm a pk) ^ 2 = jSumSq a pk :=
  Real.sq_sqrt (jSumSq_nonneg a pk)

lemma jSumSq_zero (pk : IncTuple) : jSumSq (0 : ℕ → X) pk = 0 := by
  simp [jSumSq]

lemma jSeminorm_zero (pk : IncTuple) : jSeminorm (0 : ℕ → X) pk = 0 := by
  simp [jSeminorm, jSumSq_zero]

lemma jSumSq_smul [NormedSpace ℝ X] (c : ℝ) (a : ℕ → X) (pk : IncTuple) :
    jSumSq (c • a) pk = c ^ 2 * jSumSq a pk := by
  unfold jSumSq
  have h1 : ∀ j : Fin pk.1, ‖(c • a) (pk.2.1 j.succ) - (c • a) (pk.2.1 j.castSucc)‖ ^ 2 =
      c ^ 2 * ‖a (pk.2.1 j.succ) - a (pk.2.1 j.castSucc)‖ ^ 2 := by
    intro j
    change ‖c • a (pk.2.1 j.succ) - c • a (pk.2.1 j.castSucc)‖ ^ 2 = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [h1, ← Finset.mul_sum]
  change ‖c • a (pk.2.1 0)‖ ^ 2 + _ = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma jSeminorm_smul [NormedSpace ℝ X] (c : ℝ) (a : ℕ → X) (pk : IncTuple) :
    jSeminorm (c • a) pk = |c| * jSeminorm a pk := by
  unfold jSeminorm
  rw [jSumSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma jSumSq_neg (a : ℕ → X) (pk : IncTuple) : jSumSq (-a) pk = jSumSq a pk := by
  unfold jSumSq
  have h1 : ∀ j : Fin pk.1, ‖(-a) (pk.2.1 j.succ) - (-a) (pk.2.1 j.castSucc)‖ ^ 2 =
      ‖a (pk.2.1 j.succ) - a (pk.2.1 j.castSucc)‖ ^ 2 := by
    intro j
    change ‖-a (pk.2.1 j.succ) - -a (pk.2.1 j.castSucc)‖ ^ 2 = _
    have heq : -a (pk.2.1 j.succ) - -a (pk.2.1 j.castSucc) = -(a (pk.2.1 j.succ) - a (pk.2.1 j.castSucc)) := by abel
    rw [heq, norm_neg]
  simp_rw [h1]
  change ‖-a (pk.2.1 0)‖ ^ 2 + _ = _
  rw [norm_neg]

lemma jSeminorm_neg (a : ℕ → X) (pk : IncTuple) : jSeminorm (-a) pk = jSeminorm a pk := by
  unfold jSeminorm; rw [jSumSq_neg]

/-- Elementary Cauchy-Schwarz inequality on `Fin m` for reals. -/
lemma cauchy_schwarz_fin {m : ℕ} (u v : Fin m → ℝ) :
    (∑ i : Fin m, u i * v i) ^ 2 ≤ (∑ i : Fin m, (u i) ^ 2) * (∑ i : Fin m, (v i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) u v
  exact h

/-- Euclidean Minkowski inequality for nonnegative finite tuples. -/
lemma sqrt_add_sq_le {m : ℕ} (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    Real.sqrt (∑ i : Fin m, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
  have hu2 : 0 ≤ ∑ i : Fin m, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv2 : 0 ≤ ∑ i : Fin m, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, u i * v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hv i)
  have hcs : ∑ i : Fin m, u i * v i ≤
      Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
    rw [← Real.sqrt_mul hu2]
    exact Real.le_sqrt_of_sq_le (cauchy_schwarz_fin u v)
  have hrhs_nonneg : 0 ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hexp : ∑ i : Fin m, (u i + v i) ^ 2 =
      (∑ i : Fin m, (u i) ^ 2) + 2 * (∑ i : Fin m, u i * v i) + (∑ i : Fin m, (v i) ^ 2) := by
    have hpt : ∀ i : Fin m, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hsq : (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 =
      (∑ i : Fin m, (u i) ^ 2) +
        2 * (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) +
        (∑ i : Fin m, (v i) ^ 2) := by
    have h1 : (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 =
        (Real.sqrt (∑ i : Fin m, (u i) ^ 2)) ^ 2 +
          2 * (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) +
          (Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hu2, Real.sq_sqrt hv2]
  rw [hsq]
  linarith

lemma jSeminorm_add_le (a b : ℕ → X) (pk : IncTuple) :
    jSeminorm (a + b) pk ≤ jSeminorm a pk + jSeminorm b pk := by
  rcases pk with ⟨k, ⟨p, hp⟩⟩
  let u : Fin (k + 1) → ℝ := fun i =>
    Fin.cases ‖a (p 0)‖ (fun j => ‖a (p j.succ) - a (p j.castSucc)‖) i
  let v : Fin (k + 1) → ℝ := fun i =>
    Fin.cases ‖b (p 0)‖ (fun j => ‖b (p j.succ) - b (p j.castSucc)‖) i
  have hu : ∀ i, 0 ≤ u i := fun i => Fin.cases (norm_nonneg _) (fun _ => norm_nonneg _) i
  have hv : ∀ i, 0 ≤ v i := fun i => Fin.cases (norm_nonneg _) (fun _ => norm_nonneg _) i
  have hsum_u : ∑ i : Fin (k + 1), (u i) ^ 2 = jSumSq a ⟨k, ⟨p, hp⟩⟩ := by
    rw [Fin.sum_univ_succ]; rfl
  have hsum_v : ∑ i : Fin (k + 1), (v i) ^ 2 = jSumSq b ⟨k, ⟨p, hp⟩⟩ := by
    rw [Fin.sum_univ_succ]; rfl
  have hle : jSumSq (a + b) ⟨k, ⟨p, hp⟩⟩ ≤ ∑ i : Fin (k + 1), (u i + v i) ^ 2 := by
    rw [Fin.sum_univ_succ]
    unfold jSumSq
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · have h0 : ‖(a + b) (p 0)‖ ≤ u 0 + v 0 := norm_add_le (a (p 0)) (b (p 0))
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    · have hj : ‖(a + b) (p j.succ) - (a + b) (p j.castSucc)‖ ≤ u j.succ + v j.succ := by
        have heq : (a + b) (p j.succ) - (a + b) (p j.castSucc) =
            (a (p j.succ) - a (p j.castSucc)) + (b (p j.succ) - b (p j.castSucc)) := by
          change (a (p j.succ) + b (p j.succ)) - (a (p j.castSucc) + b (p j.castSucc)) = _
          abel
        rw [heq]
        exact norm_add_le _ _
      exact pow_le_pow_left₀ (norm_nonneg _) hj 2
  unfold jSeminorm
  calc Real.sqrt (jSumSq (a + b) ⟨k, ⟨p, hp⟩⟩)
      ≤ Real.sqrt (∑ i : Fin (k + 1), (u i + v i) ^ 2) := Real.sqrt_le_sqrt hle
    _ ≤ Real.sqrt (∑ i : Fin (k + 1), (u i) ^ 2) + Real.sqrt (∑ i : Fin (k + 1), (v i) ^ 2) :=
        sqrt_add_sq_le u v hu hv
    _ = Real.sqrt (jSumSq a ⟨k, ⟨p, hp⟩⟩) + Real.sqrt (jSumSq b ⟨k, ⟨p, hp⟩⟩) := by
        rw [hsum_u, hsum_v]

/-- Singleton tuple `(n)`. -/
def singleTuple (n : ℕ) : IncTuple :=
  ⟨0, ⟨fun _ => n, fun a b hab => by exfalso; omega⟩⟩

lemma jSeminorm_singleTuple (a : ℕ → X) (n : ℕ) : jSeminorm a (singleTuple n) = ‖a n‖ := by
  simp [jSeminorm, jSumSq, singleTuple, Real.sqrt_sq (norm_nonneg _)]

/-- Pair tuple `(m, n)` for `m < n`. -/
def pairTuple {m n : ℕ} (h : m < n) : IncTuple :=
  ⟨1, ⟨![m, n], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

lemma norm_sub_le_jSeminorm_pair (a : ℕ → X) {m n : ℕ} (h : m < n) :
    ‖a n - a m‖ ≤ jSeminorm a (pairTuple h) := by
  have hle : ‖a n - a m‖ ^ 2 ≤ jSumSq a (pairTuple h) := by
    unfold jSumSq pairTuple
    simp only [Fin.sum_univ_one]
    change ‖a n - a m‖ ^ 2 ≤ ‖a m‖ ^ 2 + ‖a n - a m‖ ^ 2
    linarith [sq_nonneg ‖a m‖]
  exact Real.le_sqrt_of_sq_le hle

/-!
### Section 2: The Banach space `WInf Xsub`
-/

variable [NormedSpace ℝ X]

/-- The space `W_∞` of sequences `a : ℕ → X` with `a n ∈ Xsub n` and finite James norm. -/
structure WInf (Xsub : ℕ → Submodule ℝ X) where
  seq : ℕ → X
  mem_sub : ∀ n : ℕ, seq n ∈ Xsub n
  bdd : BddAbove (Set.range (jSeminorm seq))

namespace WInf

variable {Xsub : ℕ → Submodule ℝ X}

lemma ext {a b : WInf Xsub} (h : ∀ n, a.seq n = b.seq n) : a = b := by
  cases a; cases b; congr; ext n; exact h n

instance : Zero (WInf Xsub) where
  zero := ⟨0, fun n => (Xsub n).zero_mem, ⟨0, by rintro _ ⟨pk, rfl⟩; simp [jSeminorm_zero]⟩⟩

instance : Add (WInf Xsub) where
  add a b := ⟨a.seq + b.seq, fun n => (Xsub n).add_mem (a.mem_sub n) (b.mem_sub n), by
    rcases a.bdd with ⟨Ma, hMa⟩
    rcases b.bdd with ⟨Mb, hMb⟩
    refine ⟨Ma + Mb, ?_⟩
    rintro _ ⟨pk, rfl⟩
    exact (jSeminorm_add_le a.seq b.seq pk).trans
      (add_le_add (hMa ⟨pk, rfl⟩) (hMb ⟨pk, rfl⟩))⟩

instance : Neg (WInf Xsub) where
  neg a := ⟨-a.seq, fun n => (Xsub n).neg_mem (a.mem_sub n), by
    rcases a.bdd with ⟨Ma, hMa⟩
    refine ⟨Ma, ?_⟩
    rintro _ ⟨pk, rfl⟩
    rw [jSeminorm_neg]
    exact hMa ⟨pk, rfl⟩⟩

instance : Sub (WInf Xsub) where
  sub a b := ⟨a.seq - b.seq, fun n => (Xsub n).sub_mem (a.mem_sub n) (b.mem_sub n), by
    have h : a.seq - b.seq = a.seq + (-b.seq) := sub_eq_add_neg _ _
    rw [h]
    rcases a.bdd with ⟨Ma, hMa⟩
    rcases b.bdd with ⟨Mb, hMb⟩
    refine ⟨Ma + Mb, ?_⟩
    rintro _ ⟨pk, rfl⟩
    exact (jSeminorm_add_le a.seq (-b.seq) pk).trans (by
      rw [jSeminorm_neg]
      exact add_le_add (hMa ⟨pk, rfl⟩) (hMb ⟨pk, rfl⟩))⟩

instance : SMul ℝ (WInf Xsub) where
  smul c a := ⟨c • a.seq, fun n => (Xsub n).smul_mem c (a.mem_sub n), by
    rcases a.bdd with ⟨Ma, hMa⟩
    refine ⟨|c| * Ma, ?_⟩
    rintro _ ⟨pk, rfl⟩
    rw [jSeminorm_smul]
    exact mul_le_mul_of_nonneg_left (hMa ⟨pk, rfl⟩) (abs_nonneg c)⟩

@[simp] lemma zero_seq (n : ℕ) : (0 : WInf Xsub).seq n = 0 := rfl
@[simp] lemma add_seq (a b : WInf Xsub) (n : ℕ) : (a + b).seq n = a.seq n + b.seq n := rfl
@[simp] lemma sub_seq (a b : WInf Xsub) (n : ℕ) : (a - b).seq n = a.seq n - b.seq n := rfl
@[simp] lemma neg_seq (a : WInf Xsub) (n : ℕ) : (-a).seq n = -a.seq n := rfl
@[simp] lemma smul_seq (c : ℝ) (a : WInf Xsub) (n : ℕ) : (c • a).seq n = c • a.seq n := rfl

/-- Raw James 2-variation norm function on `WInf Xsub`. -/
def jNorm (a : WInf Xsub) : ℝ := ⨆ pk : IncTuple, jSeminorm a.seq pk

lemma jSeminorm_le_jNorm (a : WInf Xsub) (pk : IncTuple) : jSeminorm a.seq pk ≤ jNorm a :=
  le_ciSup a.bdd pk

lemma jNorm_le_of_forall (a : WInf Xsub) {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ pk : IncTuple, jSeminorm a.seq pk ≤ C) : jNorm a ≤ C := by
  have : Nonempty IncTuple := ⟨singleTuple 0⟩
  exact ciSup_le h

lemma jNorm_nonneg (a : WInf Xsub) : 0 ≤ jNorm a :=
  (jSeminorm_nonneg a.seq (singleTuple 0)).trans (jSeminorm_le_jNorm a (singleTuple 0))

lemma jNorm_zero : jNorm (0 : WInf Xsub) = 0 := by
  apply le_antisymm
  · exact jNorm_le_of_forall 0 le_rfl (fun pk => by
      change jSeminorm (0 : ℕ → X) pk ≤ 0
      rw [jSeminorm_zero])
  · exact jNorm_nonneg 0

lemma jNorm_add_le (a b : WInf Xsub) : jNorm (a + b) ≤ jNorm a + jNorm b := by
  refine jNorm_le_of_forall (a + b) (add_nonneg (jNorm_nonneg a) (jNorm_nonneg b)) (fun pk => ?_)
  exact (jSeminorm_add_le a.seq b.seq pk).trans
    (add_le_add (jSeminorm_le_jNorm a pk) (jSeminorm_le_jNorm b pk))

lemma jNorm_neg (a : WInf Xsub) : jNorm (-a) = jNorm a := by
  unfold jNorm
  congr 1; ext pk; exact jSeminorm_neg a.seq pk

lemma jNorm_smul (c : ℝ) (a : WInf Xsub) : jNorm (c • a) = |c| * jNorm a := by
  apply le_antisymm
  · refine jNorm_le_of_forall (c • a) (mul_nonneg (abs_nonneg c) (jNorm_nonneg a)) (fun pk => ?_)
    change jSeminorm (c • a.seq) pk ≤ _
    rw [jSeminorm_smul]
    exact mul_le_mul_of_nonneg_left (jSeminorm_le_jNorm a pk) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      have h0 : (0 : ℝ) • a = 0 := WInf.ext fun n => zero_smul ℝ (a.seq n)
      rw [h0, jNorm_zero, abs_zero, zero_mul]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      refine jNorm_le_of_forall a (div_nonneg (jNorm_nonneg _) hpos.le) (fun pk => ?_)
      rw [le_div_iff₀' hpos, ← jSeminorm_smul]
      exact jSeminorm_le_jNorm (c • a) pk

lemma eq_zero_of_jNorm_eq_zero {a : WInf Xsub} (h : jNorm a = 0) : a = 0 := by
  apply WInf.ext; intro n
  have h1 : ‖a.seq n‖ ≤ 0 := by
    rw [← jSeminorm_singleTuple a.seq n, ← h]
    exact jSeminorm_le_jNorm a (singleTuple n)
  exact norm_le_zero_iff.mp h1

instance : NormedAddCommGroup (WInf Xsub) where
  add_assoc a b c := WInf.ext fun _ => add_assoc _ _ _
  zero_add a := WInf.ext fun _ => zero_add _
  add_zero a := WInf.ext fun _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := WInf.ext fun _ => neg_add_cancel _
  add_comm a b := WInf.ext fun _ => add_comm _ _
  sub_eq_add_neg a b := WInf.ext fun _ => sub_eq_add_neg _ _
  norm := jNorm
  dist a b := jNorm (a - b)
  dist_self a := by
    have h : a - a = 0 := WInf.ext fun n => sub_self (a.seq n)
    rw [h, jNorm_zero]
  dist_comm a b := by
    have h : a - b = -(b - a) := WInf.ext fun n => (neg_sub (b.seq n) (a.seq n)).symm
    rw [h, jNorm_neg]
  dist_triangle a b c := by
    have h : a - c = (a - b) + (b - c) := WInf.ext fun n => by
      change a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n); abel
    rw [h]
    exact jNorm_add_le (a - b) (b - c)
  eq_of_dist_eq_zero h := WInf.ext fun n =>
    sub_eq_zero.mp (congrArg (fun w : WInf Xsub => w.seq n) (eq_zero_of_jNorm_eq_zero h))
  dist_eq x y := by
    have h : x - y = -(-x + y) := WInf.ext fun n => by
      change x.seq n - y.seq n = -(-x.seq n + y.seq n); abel
    rw [h, jNorm_neg]

lemma norm_def (a : WInf Xsub) : ‖a‖ = ⨆ pk : IncTuple, jSeminorm a.seq pk := rfl

lemma jSeminorm_le_norm (a : WInf Xsub) (pk : IncTuple) : jSeminorm a.seq pk ≤ ‖a‖ :=
  jSeminorm_le_jNorm a pk

lemma jSumSq_le_norm_sq (a : WInf Xsub) (pk : IncTuple) : jSumSq a.seq pk ≤ ‖a‖ ^ 2 := by
  rw [← jSeminorm_sq]
  exact pow_le_pow_left₀ (jSeminorm_nonneg _ _) (jSeminorm_le_norm a pk) 2

lemma norm_le_of_forall (a : WInf Xsub) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ pk : IncTuple, jSeminorm a.seq pk ≤ C) : ‖a‖ ≤ C :=
  jNorm_le_of_forall a hC h

lemma norm_seq_le (a : WInf Xsub) (n : ℕ) : ‖a.seq n‖ ≤ ‖a‖ := by
  rw [← jSeminorm_singleTuple a.seq n]
  exact jSeminorm_le_norm a (singleTuple n)

lemma norm_sub_seq_le (a : WInf Xsub) {m n : ℕ} (h : m < n) : ‖a.seq n - a.seq m‖ ≤ ‖a‖ :=
  (norm_sub_le_jSeminorm_pair a.seq h).trans (jSeminorm_le_norm a (pairTuple h))

instance : NormedSpace ℝ (WInf Xsub) where
  one_smul _ := WInf.ext fun _ => one_smul _ _
  mul_smul _ _ _ := WInf.ext fun _ => mul_smul _ _ _
  smul_zero _ := WInf.ext fun _ => smul_zero _
  smul_add _ _ _ := WInf.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := WInf.ext fun _ => add_smul _ _ _
  zero_smul _ := WInf.ext fun _ => zero_smul _ _
  norm_smul_le c a := by change jNorm (c • a) ≤ ‖c‖ * jNorm a; rw [jNorm_smul, Real.norm_eq_abs]

/-- `WInf Xsub` is complete whenever every `Xsub n` is closed (in particular, finite-dimensional)
    and `X` is complete. -/
instance completeSpace [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)] :
    CompleteSpace (WInf Xsub) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Each coordinate `m ↦ (u m).seq n` is Cauchy in `Xsub n` (which is closed in `X`).
  have hcoord : ∀ n : ℕ, CauchySeq (fun m => (u m).seq n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun i hi j hj => ?_⟩
    have hd : ‖u i - u j‖ < ε := by simpa [dist_eq_norm] using hN i hi j hj
    have hle : ‖(u i).seq n - (u j).seq n‖ ≤ ‖u i - u j‖ := norm_seq_le (u i - u j) n
    simpa [dist_eq_norm] using hle.trans_lt hd
  choose lim hlim using fun n => cauchySeq_tendsto_of_complete (hcoord n)
  have hmem : ∀ n : ℕ, lim n ∈ Xsub n := by
    intro n
    have hclosed : IsClosed (Xsub n : Set X) := (Xsub n).closed_of_finiteDimensional
    exact hclosed.mem_of_tendsto (hlim n) (Eventually.of_forall fun m => (u m).mem_sub n)
  -- Uniform bound on `‖u m‖`.
  rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N₀, hN₀⟩
  let M : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun m => ‖u m‖) + 1
  have hu_le : ∀ m : ℕ, ‖u m‖ ≤ M := by
    intro m
    by_cases hm : m ≤ N₀
    · have h1 : ‖u m‖ ≤ (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun m => ‖u m‖) :=
        Finset.le_sup' (fun m => ‖u m‖) (Finset.mem_range.mpr (by omega))
      linarith
    · have h1 : ‖u m - u N₀‖ < 1 := by
        simpa [dist_eq_norm] using hN₀ m (by omega) N₀ le_rfl
      have h2 : ‖u N₀‖ ≤ (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
          (fun m => ‖u m‖) :=
        Finset.le_sup' (fun m => ‖u m‖) (Finset.mem_range.mpr (by omega))
      have htri : ‖u m‖ ≤ ‖u m - u N₀‖ + ‖u N₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (u m - u N₀) (u N₀)
      linarith
  have hj_tend : ∀ pk : IncTuple, Tendsto (fun m => jSeminorm (u m).seq pk) atTop
      (nhds (jSeminorm lim pk)) := by
    intro ⟨k, ⟨p, hp⟩⟩
    unfold jSeminorm jSumSq
    refine Continuous.tendsto Real.continuous_sqrt _ |>.comp ?_
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun j _ => ?_)
    · exact ((hlim (p 0)).norm).pow 2
    · exact (((hlim (p j.succ)).sub (hlim (p j.castSucc))).norm).pow 2
  have hbdd : BddAbove (Set.range (jSeminorm lim)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨pk, rfl⟩
    exact le_of_tendsto (hj_tend pk) (Eventually.of_forall fun m =>
      (jSeminorm_le_norm (u m) pk).trans (hu_le m))
  let a : WInf Xsub := ⟨lim, hmem, hbdd⟩
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.cauchySeq_iff.mp hu (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u m - a‖ ≤ ε / 2 := by
    refine norm_le_of_forall (u m - a) (by linarith) (fun pk => ?_)
    have htend : Tendsto (fun r => jSeminorm ((u m - u r).seq) pk) atTop
        (nhds (jSeminorm ((u m - a).seq) pk)) := by
      rcases pk with ⟨k, ⟨p, hp⟩⟩
      unfold jSeminorm jSumSq
      refine Continuous.tendsto Real.continuous_sqrt _ |>.comp ?_
      refine Tendsto.add ?_ (tendsto_finsetSum _ fun j _ => ?_)
      · exact ((tendsto_const_nhds.sub (hlim (p 0))).norm).pow 2
      · exact (((tendsto_const_nhds.sub (hlim (p j.succ))).sub
          (tendsto_const_nhds.sub (hlim (p j.castSucc)))).norm).pow 2
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun r hr => ?_⟩
    exact (jSeminorm_le_norm (u m - u r) pk).trans (by
      simpa [dist_eq_norm] using (hN m hm r hr).le)
  linarith

/-!
### Section 3: Limit map `phi : WInf Xsub →L[ℝ] X`, closed subspace `ZSpace`, and lifting
-/

/-- Every element of `WInf Xsub` is a Cauchy sequence in `X`. -/
lemma cauchySeq_seq (a : WInf Xsub) : CauchySeq a.seq := by
  rw [Metric.cauchySeq_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  -- Inductively build `q 0 < q 1 < ...` with `‖a (q (2r+1)) - a (q (2r))‖ ≥ ε`.
  have hstep : ∀ N : ℕ, ∃ m n : ℕ, N < m ∧ m < n ∧ ε ≤ ‖a.seq n - a.seq m‖ := by
    intro N
    rcases hbad (N + 1) with ⟨i, hi, j, hj, hdist⟩
    rw [dist_eq_norm] at hdist
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨i, j, by omega, hij, by simpa [norm_sub_rev] using hdist⟩
    · simp at hdist; linarith
    · exact ⟨j, i, by omega, hji, hdist⟩
  let pairSeq : ℕ → ℕ × ℕ := Nat.rec
    (let h0 := hstep 0; (Classical.choose h0, Classical.choose (Classical.choose_spec h0)))
    (fun _ prev => let hr := hstep prev.2; (Classical.choose hr, Classical.choose (Classical.choose_spec hr)))
  have hpair_lt : ∀ r : ℕ, (pairSeq r).1 < (pairSeq r).2 ∧
      ε ≤ ‖a.seq (pairSeq r).2 - a.seq (pairSeq r).1‖ := by
    intro r
    cases r with
    | zero =>
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep 0))
      exact ⟨hspec.2.1, hspec.2.2⟩
    | succ r =>
      have hspec := Classical.choose_spec (Classical.choose_spec (hstep (pairSeq r).2))
      exact ⟨hspec.2.1, hspec.2.2⟩
  have hpair_chain : ∀ r : ℕ, (pairSeq r).2 < (pairSeq (r + 1)).1 := fun r =>
    (Classical.choose_spec (Classical.choose_spec (hstep (pairSeq r).2))).1
  -- Build a strictly increasing tuple of length `2 * R` for large `R`.
  obtain ⟨R, hR⟩ := exists_nat_gt (‖a‖ ^ 2 / ε ^ 2)
  let R' := R + 1
  let p : Fin (2 * R') → ℕ := fun i =>
    if i.val % 2 = 0 then (pairSeq (i.val / 2)).1 else (pairSeq (i.val / 2)).2
  have hp_mono : StrictMono p := by
    have hsucc : ∀ i : ℕ, (hi : i + 1 < 2 * R') →
        p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ := by
      intro i hi
      dsimp only [p]
      by_cases he : i % 2 = 0
      · have ho : (i + 1) % 2 ≠ 0 := by omega
        have hd : (i + 1) / 2 = i / 2 := by omega
        simp only [he, ho, ↓reduceIte, hd]
        exact (hpair_lt (i / 2)).1
      · have he1 : (i + 1) % 2 = 0 := by omega
        have hd : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [he, he1, ↓reduceIte, hd]
        exact hpair_chain (i / 2)
    intro i j hij
    have haux : ∀ d : ℕ, ∀ (i : ℕ) (hi : i + d + 1 < 2 * R'),
        p ⟨i, by omega⟩ < p ⟨i + d + 1, hi⟩ := by
      intro d
      induction d with
      | zero => intro i hi; exact hsucc i hi
      | succ d ih =>
        intro i hi
        exact (ih i (by omega)).trans (hsucc (i + d + 1) hi)
    have hd : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
    have hres := haux (j.val - i.val - 1) i.val (by omega)
    have hi_eq : (⟨i.val, by omega⟩ : Fin (2 * R')) = i := Fin.ext rfl
    have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (2 * R')) = j := Fin.ext (by dsimp; omega)
    rw [hi_eq, hj_eq] at hres
    exact hres
  let k₀ : ℕ := 2 * R' - 1
  have hk0 : k₀ + 1 = 2 * R' := by omega
  let p' : Fin (k₀ + 1) → ℕ := fun i => p ⟨i.val, by omega⟩
  have hp' : StrictMono p' := fun i j hij => hp_mono hij
  let pk : IncTuple := ⟨k₀, ⟨p', hp'⟩⟩
  have hsq_ge : (R' : ℝ) * ε ^ 2 ≤ jSumSq a.seq pk := by
    change (R' : ℝ) * ε ^ 2 ≤ ‖a.seq (p' 0)‖ ^ 2 + ∑ j : Fin k₀, ‖a.seq (p' j.succ) - a.seq (p' j.castSucc)‖ ^ 2
    have hle1 : ∑ r : Fin R', ‖a.seq (p' ⟨2 * r.val + 1, by omega⟩) -
        a.seq (p' ⟨2 * r.val, by omega⟩)‖ ^ 2 ≤
        ∑ j : Fin k₀, ‖a.seq (p' j.succ) - a.seq (p' j.castSucc)‖ ^ 2 := by
      let emb : Fin R' ↪ Fin k₀ :=
        ⟨fun r => ⟨2 * r.val, by omega⟩, fun r₁ r₂ h => by
          ext; have := congrArg Fin.val h; dsimp at this; omega⟩
      have hmap : ∑ r : Fin R', ‖a.seq (p' ⟨2 * r.val + 1, by omega⟩) -
            a.seq (p' ⟨2 * r.val, by omega⟩)‖ ^ 2 =
          ∑ j ∈ Finset.univ.map emb, ‖a.seq (p' j.succ) - a.seq (p' j.castSucc)‖ ^ 2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => rfl
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have hterm : ∀ r : Fin R', ε ^ 2 ≤
        ‖a.seq (p' ⟨2 * r.val + 1, by omega⟩) - a.seq (p' ⟨2 * r.val, by omega⟩)‖ ^ 2 := by
      intro r
      have h1 : p' ⟨2 * r.val, by omega⟩ = (pairSeq r.val).1 := by
        dsimp only [p', p]
        have he : (2 * r.val) % 2 = 0 := by omega
        have hd : (2 * r.val) / 2 = r.val := by omega
        simp [he, hd]
      have h2 : p' ⟨2 * r.val + 1, by omega⟩ = (pairSeq r.val).2 := by
        dsimp only [p', p]
        have hd : (2 * r.val + 1) / 2 = r.val := by omega
        simp [hd]
      rw [h1, h2]
      exact pow_le_pow_left₀ hε.le (hpair_lt r.val).2 2
    have hsum_ge : (R' : ℝ) * ε ^ 2 ≤
        ∑ r : Fin R', ‖a.seq (p' ⟨2 * r.val + 1, by omega⟩) -
          a.seq (p' ⟨2 * r.val, by omega⟩)‖ ^ 2 := by
      calc (R' : ℝ) * ε ^ 2 = ∑ _r : Fin R', ε ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ => hterm r
    linarith [sq_nonneg ‖a.seq (p' 0)‖]
  have hle_norm : jSumSq a.seq pk ≤ ‖a‖ ^ 2 := jSumSq_le_norm_sq a pk
  have hR'_gt : ‖a‖ ^ 2 < (R' : ℝ) * ε ^ 2 := by
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1 : ‖a‖ ^ 2 < (R : ℝ) * ε ^ 2 := (div_lt_iff₀ hpos).mp hR
    have h2 : (R : ℝ) < (R' : ℝ) := by exact_mod_cast (by omega : R < R')
    nlinarith
  linarith

/-- Limit of a `WInf Xsub` sequence in `X`. -/
def phiFun [CompleteSpace X] (a : WInf Xsub) : X :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_seq a))

lemma tendsto_phiFun [CompleteSpace X] (a : WInf Xsub) :
    Tendsto a.seq atTop (nhds (phiFun a)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_seq a))

lemma norm_phiFun_le [CompleteSpace X] (a : WInf Xsub) : ‖phiFun a‖ ≤ ‖a‖ :=
  le_of_tendsto (tendsto_phiFun a).norm (Eventually.of_forall fun n => norm_seq_le a n)

/-- Continuous limit map `phi : WInf Xsub →L[ℝ] X` (`‖phi‖ ≤ 1`). -/
def phi [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) : WInf Xsub →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := phiFun
      map_add' := fun a b =>
        tendsto_nhds_unique (tendsto_phiFun (a + b)) ((tendsto_phiFun a).add (tendsto_phiFun b))
      map_smul' := fun c a =>
        tendsto_nhds_unique (tendsto_phiFun (c • a)) ((tendsto_phiFun a).const_smul c) }
    1 (fun a => by rw [one_mul]; exact norm_phiFun_le a)

lemma tendsto_phi [CompleteSpace X] (a : WInf Xsub) :
    Tendsto a.seq atTop (nhds (phi Xsub a)) := tendsto_phiFun a

lemma norm_phi_le_one [CompleteSpace X] : ‖phi Xsub‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by
    rw [one_mul]; exact norm_phiFun_le a)

/-- Diamond-free structure wrapper for the closed subspace `Z = ker phi ⊂ WInf Xsub`. -/
structure ZSpace [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) where
  val : WInf Xsub
  mem_ker : phi Xsub val = 0

namespace ZSpace

variable [CompleteSpace X] {Xsub : ℕ → Submodule ℝ X}

lemma ext {z₁ z₂ : ZSpace Xsub} (h : z₁.val = z₂.val) : z₁ = z₂ := by
  cases z₁; cases z₂; cases h; rfl

lemma tendsto_zero (z : ZSpace Xsub) : Tendsto z.val.seq atTop (nhds 0) := by
  rw [← z.mem_ker]; exact tendsto_phi z.val

def ofTendstoZero (a : WInf Xsub) (h : Tendsto a.seq atTop (nhds 0)) : ZSpace Xsub :=
  ⟨a, tendsto_nhds_unique (tendsto_phi a) h⟩

instance : Zero (ZSpace Xsub) := ⟨⟨0, map_zero _⟩⟩
instance : Add (ZSpace Xsub) := ⟨fun a b => ⟨a.val + b.val, by rw [map_add, a.mem_ker, b.mem_ker, add_zero]⟩⟩
instance : Neg (ZSpace Xsub) := ⟨fun a => ⟨-a.val, by rw [map_neg, a.mem_ker, neg_zero]⟩⟩
instance : Sub (ZSpace Xsub) := ⟨fun a b => ⟨a.val - b.val, by rw [map_sub, a.mem_ker, b.mem_ker, sub_zero]⟩⟩
instance : SMul ℝ (ZSpace Xsub) := ⟨fun c a => ⟨c • a.val, by rw [map_smul, a.mem_ker, smul_zero]⟩⟩

instance : NormedAddCommGroup (ZSpace Xsub) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  norm z := ‖z.val‖
  dist z₁ z₂ := dist z₁.val z₂.val
  dist_self z := dist_self z.val
  dist_comm z₁ z₂ := dist_comm z₁.val z₂.val
  dist_triangle z₁ z₂ z₃ := dist_triangle z₁.val z₂.val z₃.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq z₁ z₂ := by
    rw [dist_eq_norm, norm_sub_rev]
    change ‖z₂.val - z₁.val‖ = ‖-z₁.val + z₂.val‖
    rw [sub_eq_neg_add]

instance : NormedSpace ℝ (ZSpace Xsub) where
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)
  norm_smul_le c z := norm_smul_le c z.val

/-- Canonical isometric inclusion `ZSpace Xsub →L[ℝ] WInf Xsub`. -/
def coeCLM (Xsub : ℕ → Submodule ℝ X) : ZSpace Xsub →L[ℝ] WInf Xsub :=
  LinearMap.mkContinuous
    { toFun := ZSpace.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by rw [one_mul]; exact le_rfl)

lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → ZSpace Xsub) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (coeCLM Xsub).toLinearMap f s

instance completeSpace [∀ n, FiniteDimensional ℝ (Xsub n)] : CompleteSpace (ZSpace Xsub) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  rcases cauchySeq_tendsto_of_complete hval with ⟨a, ha⟩
  have hker : phi Xsub a = 0 := by
    have hphi := ((phi Xsub).continuous.tendsto a).comp ha
    have h0 : Tendsto (fun n => phi Xsub (u n).val) atTop (nhds 0) := by
      simp_rw [fun n => (u n).mem_ker]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hphi h0
  refine ⟨⟨a, hker⟩, ?_⟩
  rw [Metric.tendsto_atTop] at ha ⊢
  exact ha

end ZSpace

/-- Explicit bounded lifting: every `x : X` lifts to `a : WInf Xsub` with `phi a = x` and `‖a‖ ≤ 2 * ‖x‖`. -/
theorem exists_lift_phi [CompleteSpace X] (hmono : Monotone Xsub)
    (hdense : Dense (⋃ n : ℕ, (Xsub n : Set X))) (x : X) :
    ∃ a : WInf Xsub, phi Xsub a = x ∧ ‖a‖ ≤ 2 * ‖x‖ := by
  classical
  by_cases hx : x = 0
  · subst hx; exact ⟨0, map_zero _, by simp⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- For each `k : ℕ`, choose `(N_k, y_k)` with `y_k ∈ Xsub N_k` and `‖x - y_k‖ < ‖x‖ / (8 * 2^k)`.
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (y : X), y ∈ Xsub n ∧ ‖x - y‖ < ‖x‖ / (8 * (2 : ℝ) ^ k) := by
    intro k
    have hε : 0 < ‖x‖ / (8 * (2 : ℝ) ^ k) := by positivity
    rcases Metric.dense_iff.mp hdense x _ hε with ⟨y, hdist, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
    exact ⟨n, y, hn, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose rawN rawY hrawY_mem hrawY_dist using hex
  -- Make `N` strictly increasing via `N 0 = rawN 0`, `N (k + 1) = max (N k + 1) (rawN (k + 1))`.
  let incN : ℕ → ℕ := Nat.rec (rawN 0) (fun k prev => max (prev + 1) (rawN (k + 1)))
  have hincN_strict : StrictMono incN :=
    strictMono_nat_of_lt_succ fun k => by change incN k < max (incN k + 1) (rawN (k + 1)); omega
  have hincN_ge : ∀ k : ℕ, rawN k ≤ incN k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hincN_ge_id : ∀ k : ℕ, k ≤ incN k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := hincN_strict (by omega : k < k + 1)
      omega
  -- Piecewise constant sequence: `0` for `n < incN 0`, `rawY k` for `incN k ≤ n < incN (k + 1)`.
  have hex_k : ∀ n : ℕ, ∃ k : ℕ, n < incN (k + 1) := by
    intro n; exact ⟨n, lt_of_le_of_lt (hincN_ge_id n) (hincN_strict (by omega : n < n + 1))⟩
  let idxOf : ℕ → ℕ := fun (n : ℕ) =>
    @ite ℕ (n < incN 0) (Nat.decLt n (incN 0)) 0 (Nat.find (hex_k n) + 1)
  -- `valOf 0 = 0`, `valOf (k + 1) = rawY k`.
  let valOf : ℕ → X := fun r => match r with
    | 0 => 0
    | k + 1 => rawY k
  let seq : ℕ → X := fun n => valOf (idxOf n)
  have hidx_mono : Monotone idxOf := by
    intro m n hmn
    dsimp only [idxOf]
    rcases lt_or_ge m (incN 0) with hm | hm
    · rw [if_pos hm]; exact Nat.zero_le _
    · have hm' : ¬ m < incN 0 := by omega
      have hn' : ¬ n < incN 0 := by omega
      rw [if_neg hm', if_neg hn']
      have hspec := Nat.find_spec (hex_k n)
      have hlt : m < incN (Nat.find (hex_k n) + 1) := by omega
      have hle : Nat.find (hex_k m) ≤ Nat.find (hex_k n) := Nat.find_min' (hex_k m) hlt
      omega
  have hseq_mem : ∀ n : ℕ, seq n ∈ Xsub n := by
    intro n
    dsimp only [seq, idxOf]
    rcases lt_or_ge n (incN 0) with h0 | h0
    · rw [if_pos h0]; exact (Xsub n).zero_mem
    · have h0' : ¬ n < incN 0 := by omega
      rw [if_neg h0']
      set k := Nat.find (hex_k n)
      have hk_ge : incN k ≤ n := by
        cases hk : k with
        | zero => omega
        | succ k' =>
          by_contra hlt
          have hlt' : n < incN (k' + 1) := by omega
          exact Nat.find_min (hex_k n) (m := k') (by change k' < k; omega) hlt'
      have hraw_le : rawN k ≤ n := (hincN_ge k).trans hk_ge
      exact hmono hraw_le (hrawY_mem k)
  -- Jump norm bounds: `‖valOf (r + 1) - valOf r‖`.
  have hjump : ∀ r : ℕ, ‖valOf (r + 1) - valOf r‖ ≤
      if r = 0 then (9 / 8 : ℝ) * ‖x‖ else (3 / 8 : ℝ) * ‖x‖ / (2 : ℝ) ^ r := by
    intro r
    cases r with
    | zero =>
      simp only [valOf, sub_zero, ↓reduceIte]
      have h0 := hrawY_dist 0
      simp only [pow_zero, mul_one] at h0
      have htri : ‖rawY 0‖ ≤ ‖x‖ + ‖x - rawY 0‖ := by
        calc ‖rawY 0‖ = ‖x - (x - rawY 0)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - rawY 0‖ := norm_sub_le x (x - rawY 0)
      linarith
    | succ k =>
      simp only [valOf, Nat.succ_ne_zero, ↓reduceIte]
      have h1 := hrawY_dist (k + 1)
      have h2 := hrawY_dist k
      have htri : ‖rawY (k + 1) - rawY k‖ ≤ ‖x - rawY (k + 1)‖ + ‖x - rawY k‖ := by
        have : rawY (k + 1) - rawY k = -(x - rawY (k + 1)) + (x - rawY k) := by abel
        rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have heq : ‖x‖ / (8 * (2 : ℝ) ^ (k + 1)) + ‖x‖ / (8 * (2 : ℝ) ^ k) =
          (3 / 8 : ℝ) * ‖x‖ / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
  have hsum_jumps : ∀ R : ℕ, ∑ r ∈ Finset.range R, ‖valOf (r + 1) - valOf r‖ ≤ 2 * ‖x‖ := by
    intro R
    cases R with
    | zero => simp
    | succ R =>
      rw [Finset.sum_range_succ']
      have h0 : ‖valOf 1 - valOf 0‖ ≤ (9 / 8 : ℝ) * ‖x‖ := by simpa using hjump 0
      have htail : ∑ k ∈ Finset.range R, ‖valOf (k + 2) - valOf (k + 1)‖ ≤ (3 / 8 : ℝ) * ‖x‖ := by
        have hgeom : ∑ k ∈ Finset.range R, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
          have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) R
          rw [h]
          have hrew : ((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ R := by ring
          rw [hrew]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := by positivity
          linarith
        calc ∑ k ∈ Finset.range R, ‖valOf (k + 2) - valOf (k + 1)‖
            ≤ ∑ k ∈ Finset.range R, (3 / 8 : ℝ) * ‖x‖ / (2 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum fun k _ => by simpa using hjump (k + 1)
          _ = (3 / 16 : ℝ) * ‖x‖ * ∑ k ∈ Finset.range R, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [pow_succ, one_div, inv_pow]; ring
          _ ≤ (3 / 16 : ℝ) * ‖x‖ * 2 := by
              exact mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (3 / 8 : ℝ) * ‖x‖ := by ring
      linarith
  -- Bound `jSeminorm seq pk ≤ 2 * ‖x‖` via `√(∑ c_i^2) ≤ ∑ c_i`.
  have hsem_le : ∀ pk : IncTuple, jSeminorm seq pk ≤ 2 * ‖x‖ := by
    intro ⟨k, ⟨p, hp⟩⟩
    have hdiff_bound : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
        ‖valOf r₂ - valOf r₁‖ ≤ ∑ r ∈ Finset.Ico r₁ r₂, ‖valOf (r + 1) - valOf r‖ := by
      intro r₁ r₂ hle
      induction hle with
      | refl => simp
      | step hle ih =>
        rename_i m
        rw [Finset.sum_Ico_succ_top hle]
        have htri : ‖valOf (m + 1) - valOf r₁‖ ≤ ‖valOf m - valOf r₁‖ + ‖valOf (m + 1) - valOf m‖ := by
          have : valOf (m + 1) - valOf r₁ = (valOf m - valOf r₁) + (valOf (m + 1) - valOf m) := by abel
          rw [this]; exact norm_add_le _ _
        linarith
    have h1 : ‖seq (p 0)‖ + ∑ j : Fin k, ‖seq (p j.succ) - seq (p j.castSucc)‖ ≤ 2 * ‖x‖ := by
      have h0 : ‖seq (p 0)‖ ≤ ∑ r ∈ Finset.Ico 0 (idxOf (p 0)), ‖valOf (r + 1) - valOf r‖ := by
        simpa [seq, valOf] using hdiff_bound 0 (idxOf (p 0)) (Nat.zero_le _)
      have hj : ∀ j : Fin k, ‖seq (p j.succ) - seq (p j.castSucc)‖ ≤
          ∑ r ∈ Finset.Ico (idxOf (p j.castSucc)) (idxOf (p j.succ)),
            ‖valOf (r + 1) - valOf r‖ := fun j =>
        hdiff_bound _ _ (hidx_mono (hp Fin.castSucc_lt_succ).le)
      have htele : (∑ r ∈ Finset.Ico 0 (idxOf (p 0)), ‖valOf (r + 1) - valOf r‖) +
          ∑ j : Fin k, ∑ r ∈ Finset.Ico (idxOf (p j.castSucc)) (idxOf (p j.succ)),
            ‖valOf (r + 1) - valOf r‖ =
          ∑ r ∈ Finset.range (idxOf (p (Fin.last k))), ‖valOf (r + 1) - valOf r‖ := by
        clear h0 hj
        induction k with
        | zero => simp [Nat.Ico_zero_eq_range]
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          let p' : Fin (k + 1) → ℕ := fun i => p i.castSucc
          have hp' : StrictMono p' := fun i j hij => hp (Fin.castSucc_lt_castSucc_iff.mpr hij)
          have hih := ih p' hp'
          rw [← add_assoc]
          have heq1 : (∑ r ∈ Finset.Ico 0 (idxOf (p 0)), ‖valOf (r + 1) - valOf r‖) +
              ∑ j : Fin k, ∑ r ∈ Finset.Ico (idxOf (p j.castSucc.castSucc))
                (idxOf (p j.castSucc.succ)), ‖valOf (r + 1) - valOf r‖ =
              ∑ r ∈ Finset.range (idxOf (p (Fin.last k).castSucc)),
                ‖valOf (r + 1) - valOf r‖ := hih
          rw [heq1, ← Nat.Ico_zero_eq_range, Fin.succ_last]
          have hle_end : idxOf (p (Fin.last k).castSucc) ≤ idxOf (p (Fin.last (k + 1))) :=
            hidx_mono (hp (Fin.castSucc_lt_succ (i := Fin.last k))).le
          rw [Finset.sum_Ico_consecutive (fun r => ‖valOf (r + 1) - valOf r‖)
            (Nat.zero_le _) hle_end, Nat.Ico_zero_eq_range]
      calc ‖seq (p 0)‖ + ∑ j : Fin k, ‖seq (p j.succ) - seq (p j.castSucc)‖
          ≤ (∑ r ∈ Finset.Ico 0 (idxOf (p 0)), ‖valOf (r + 1) - valOf r‖) +
            ∑ j : Fin k, ∑ r ∈ Finset.Ico (idxOf (p j.castSucc)) (idxOf (p j.succ)),
              ‖valOf (r + 1) - valOf r‖ := add_le_add h0 (Finset.sum_le_sum fun j _ => hj j)
        _ = ∑ r ∈ Finset.range (idxOf (p (Fin.last k))), ‖valOf (r + 1) - valOf r‖ := htele
        _ ≤ 2 * ‖x‖ := hsum_jumps _
    -- Compare `√(c_0^2 + ∑ c_j^2) ≤ c_0 + ∑ c_j`.
    have hsq_le : jSumSq seq ⟨k, ⟨p, hp⟩⟩ ≤
        (‖seq (p 0)‖ + ∑ j : Fin k, ‖seq (p j.succ) - seq (p j.castSucc)‖) ^ 2 := by
      have hsum_sq_le : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
        intro ι s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
          have hs0 : 0 ≤ ∑ i ∈ s, f i :=
            Finset.sum_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
          have hih := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
          nlinarith
      have hinner := hsum_sq_le (ι := Fin k) Finset.univ
        (fun j : Fin k => ‖seq (p j.succ) - seq (p j.castSucc)‖)
        (fun (j : Fin k) _ => norm_nonneg (seq (p j.succ) - seq (p j.castSucc)))
      have ha0 : 0 ≤ ‖seq (p 0)‖ := norm_nonneg _
      have hb0 : 0 ≤ ∑ j : Fin k, ‖seq (p j.succ) - seq (p j.castSucc)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      unfold jSumSq; dsimp only
      nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩).trans h1
  let a : WInf Xsub := ⟨seq, hseq_mem, ⟨2 * ‖x‖, by rintro _ ⟨pk, rfl⟩; exact hsem_le pk⟩⟩
  refine ⟨a, ?_, norm_le_of_forall a (by positivity) hsem_le⟩
  -- Prove `a.seq → x`.
  have hlim : Tendsto a.seq atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (‖x‖ / ε)
    refine ⟨incN K₀, fun n hn => ?_⟩
    have hn0 : ¬ n < incN 0 := by
      have := hincN_strict.monotone (Nat.zero_le K₀)
      omega
    have hk_ge : K₀ ≤ Nat.find (hex_k n) := by
      by_contra hlt
      have hlt' : Nat.find (hex_k n) + 1 ≤ K₀ := by omega
      have h1 := hincN_strict.monotone hlt'
      have h2 := Nat.find_spec (hex_k n)
      omega
    have hval : a.seq n = rawY (Nat.find (hex_k n)) := by
      change valOf (idxOf n) = _
      dsimp only [idxOf]
      rw [if_neg hn0]
    rw [hval, dist_eq_norm, norm_sub_rev]
    have hd := hrawY_dist (Nat.find (hex_k n))
    have hpow : (K₀ : ℝ) ≤ (2 : ℝ) ^ (Nat.find (hex_k n)) := by
      have h1 : (K₀ : ℝ) ≤ (Nat.find (hex_k n) : ℝ) := by exact_mod_cast hk_ge
      have h2 : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]; push_cast
          have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
      exact h1.trans (h2 _)
    have hlt_eps : ‖x‖ / (8 * (2 : ℝ) ^ (Nat.find (hex_k n))) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : ‖x‖ < (K₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₀
      have hpos2 : 0 < (2 : ℝ) ^ (Nat.find (hex_k n)) := by positivity
      nlinarith
    exact hd.trans hlt_eps
  exact tendsto_nhds_unique (tendsto_phi a) hlim

/-!
### Section 4: Truncation `Q N`, approximation `P N`, and tail variation decay
-/

/-- Tail 2-variation beyond `N`: `sup` of `∑ ‖a(q_{j+1}) - a(q_j)‖^2` over `N ≤ q_0 < ... < q_m`. -/
def tailSq (a : WInf Xsub) (N : ℕ) (pk : IncTuple) : ℝ :=
  if N ≤ pk.2.1 0 then ∑ j : Fin pk.1, ‖a.seq (pk.2.1 j.succ) - a.seq (pk.2.1 j.castSucc)‖ ^ 2 else 0

lemma tailSq_le_norm_sq (a : WInf Xsub) (N : ℕ) (pk : IncTuple) :
    tailSq a N pk ≤ ‖a‖ ^ 2 := by
  unfold tailSq
  split_ifs
  · have h := jSumSq_le_norm_sq a pk
    unfold jSumSq at h
    linarith [sq_nonneg ‖a.seq (pk.2.1 0)‖]
  · exact sq_nonneg _

/-- Tail 2-variation tends to `0` uniformly: `∀ ε > 0, ∃ N, ∀ pk, tailSq a N pk ≤ ε`. -/
lemma exists_tailSq_le (a : WInf Xsub) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ pk : IncTuple, tailSq a N pk ≤ ε := by
  by_contra hnot
  push Not at hnot
  -- Inductively pick disjoint strictly increasing tuples each contributing `> ε`.
  have hstep : ∀ M : ℕ, ∃ pk : IncTuple, M < pk.2.1 0 ∧
      ε < ∑ j : Fin pk.1, ‖a.seq (pk.2.1 j.succ) - a.seq (pk.2.1 j.castSucc)‖ ^ 2 := by
    intro M
    rcases hnot (M + 1) with ⟨pk, hpk⟩
    unfold tailSq at hpk
    split_ifs at hpk with hge
    · exact ⟨pk, by omega, hpk⟩
    · linarith
  -- Build concatenated strictly increasing chains of total variation `> R * ε`.
  have hchain : ∀ R : ℕ, ∃ pk : IncTuple,
      (R : ℝ) * ε ≤ ∑ j : Fin pk.1, ‖a.seq (pk.2.1 j.succ) - a.seq (pk.2.1 j.castSucc)‖ ^ 2 := by
    intro R
    induction R with
    | zero => exact ⟨singleTuple 0, by simp [Finset.sum_nonneg]⟩
    | succ R ih =>
      rcases ih with ⟨⟨k₁, ⟨p₁, hp₁⟩⟩, h1⟩
      rcases hstep (p₁ (Fin.last k₁)) with ⟨⟨k₂, ⟨p₂, hp₂⟩⟩, hgap, h2⟩
      change p₁ (Fin.last k₁) < p₂ 0 at hgap
      -- Concatenate `p₁` (length `k₁ + 1`) and `p₂` (length `k₂ + 1`) into length `k₁ + (k₂ + 1) + 1`.
      let p : Fin ((k₁ + (k₂ + 1)) + 1) → ℕ := fun i =>
        if h : i.val ≤ k₁ then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - (k₁ + 1), by omega⟩
      have hp : StrictMono p := by
        intro i j hij
        dsimp only [p]
        split_ifs with hi hj hj
        · exact hp₁ hij
        · have hle1 : p₁ ⟨i.val, by omega⟩ ≤ p₁ (Fin.last k₁) :=
            hp₁.monotone (show (⟨i.val, by omega⟩ : Fin (k₁ + 1)) ≤ Fin.last k₁ by
              simp [Fin.le_iff_val_le_val]; omega)
          have hle2 : p₂ 0 ≤ p₂ ⟨j.val - (k₁ + 1), by omega⟩ :=
            hp₂.monotone (Fin.zero_le _)
          omega
        · omega
        · exact hp₂ (by simp [Fin.lt_def]; omega)
      refine ⟨⟨k₁ + (k₂ + 1), ⟨p, hp⟩⟩, ?_⟩
      have hsplit : ∑ j : Fin (k₁ + (k₂ + 1)), ‖a.seq (p j.succ) - a.seq (p j.castSucc)‖ ^ 2 =
          (∑ j : Fin k₁, ‖a.seq (p₁ j.succ) - a.seq (p₁ j.castSucc)‖ ^ 2) +
          ‖a.seq (p₂ 0) - a.seq (p₁ (Fin.last k₁))‖ ^ 2 +
          (∑ j : Fin k₂, ‖a.seq (p₂ j.succ) - a.seq (p₂ j.castSucc)‖ ^ 2) := by
        rw [Fin.sum_univ_add]
        have hleft : ∑ j : Fin k₁, ‖a.seq (p (Fin.castAdd (k₂ + 1) j).succ) -
              a.seq (p (Fin.castAdd (k₂ + 1) j).castSucc)‖ ^ 2 =
            ∑ j : Fin k₁, ‖a.seq (p₁ j.succ) - a.seq (p₁ j.castSucc)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [p]
          have h1' : j.val + 1 ≤ k₁ := by omega
          have h2' : j.val ≤ k₁ := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_castAdd, h1', h2', ↓reduceDIte]
          rfl
        have hright : ∑ j : Fin (k₂ + 1), ‖a.seq (p (Fin.natAdd k₁ j).succ) -
              a.seq (p (Fin.natAdd k₁ j).castSucc)‖ ^ 2 =
            ‖a.seq (p₂ 0) - a.seq (p₁ (Fin.last k₁))‖ ^ 2 +
            ∑ j : Fin k₂, ‖a.seq (p₂ j.succ) - a.seq (p₂ j.castSucc)‖ ^ 2 := by
          rw [Fin.sum_univ_succ]
          congr 1
          · dsimp only [p]
            have h1' : ¬ (k₁ + 1 ≤ k₁) := by omega
            simp [h1', Fin.last]
          · refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [p]
            have h1' : ¬ (k₁ + (j.val + 1) + 1 ≤ k₁) := by omega
            have h2' : ¬ (k₁ + (j.val + 1) ≤ k₁) := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_natAdd, h1', h2', ↓reduceDIte]
            have he1 : (⟨k₁ + (j.val + 1) + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ :=
              Fin.ext (by dsimp; omega)
            have he2 : (⟨k₁ + (j.val + 1) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc :=
              Fin.ext (by dsimp; omega)
            rw [he1, he2]
        rw [hleft, hright, add_assoc]
      rw [hsplit]
      push_cast
      linarith [sq_nonneg ‖a.seq (p₂ 0) - a.seq (p₁ (Fin.last k₁))‖]
  obtain ⟨R, hR⟩ := exists_nat_gt (‖a‖ ^ 2 / ε)
  rcases hchain R with ⟨pk, hpk⟩
  have hle : ∑ j : Fin pk.1, ‖a.seq (pk.2.1 j.succ) - a.seq (pk.2.1 j.castSucc)‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have h := jSumSq_le_norm_sq a pk
    unfold jSumSq at h
    linarith [sq_nonneg ‖a.seq (pk.2.1 0)‖]
  have hgt : ‖a‖ ^ 2 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR
  linarith

/-- Helper: bound `jSumSq` of a sequence `b` that vanishes on `≤ N` and equals `a n - a N` on `> N`. -/
lemma jSumSq_tail_le (a : WInf Xsub) (N : ℕ) (pk : IncTuple)
    (b : ℕ → X) (hb : ∀ n, b n = if n ≤ N then 0 else a.seq n - a.seq N) :
    ∃ qk : IncTuple, jSumSq b pk ≤ tailSq a N qk := by
  rcases pk with ⟨k, ⟨p, hp⟩⟩
  by_cases hall : p (Fin.last k) ≤ N
  · refine ⟨singleTuple N, ?_⟩
    have h0 : ∀ i : Fin (k + 1), b (p i) = 0 := by
      intro i; rw [hb, if_pos ((hp.monotone (Fin.le_last i)).trans hall)]
    have hz : jSumSq b ⟨k, ⟨p, hp⟩⟩ = 0 := by
      unfold jSumSq
      rw [h0 0, norm_zero, sq, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun j _ => by rw [h0 j.succ, h0 j.castSucc, sub_self, norm_zero, sq, mul_zero]
    rw [hz]; unfold tailSq; split_ifs
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  · push Not at hall
    have hexN : ∃ m : ℕ, ∃ hm : m < k + 1, N < p ⟨m, hm⟩ := ⟨k, by omega, hall⟩
    let i₀ := Nat.find hexN
    have hi₀_spec : ∃ hm : i₀ < k + 1, N < p ⟨i₀, hm⟩ := Nat.find_spec hexN
    have hi₀_lt : i₀ < k + 1 := hi₀_spec.1
    have hi₀_gt : N < p ⟨i₀, hi₀_lt⟩ := hi₀_spec.2
    have hbefore : ∀ i : Fin (k + 1), i.val < i₀ → p i ≤ N := by
      intro i hi
      by_contra hnot
      have hgt' : N < p ⟨i.val, i.isLt⟩ := by simpa using hnot
      exact Nat.find_min hexN hi ⟨i.isLt, hgt'⟩
    let m := k - i₀ + 1
    let q : Fin (m + 1) → ℕ := fun r =>
      if h : r.val = 0 then N else p ⟨i₀ + r.val - 1, by omega⟩
    have hq : StrictMono q := by
      intro r₁ r₂ hr
      dsimp only [q]
      split_ifs with h1 h2 h2
      · omega
      · have hle : p ⟨i₀, hi₀_lt⟩ ≤ p ⟨i₀ + r₂.val - 1, by omega⟩ :=
          hp.monotone (by simp [Fin.le_iff_val_le_val]; omega)
        omega
      · omega
      · exact hp (by simp [Fin.lt_def]; omega)
    refine ⟨⟨m, ⟨q, hq⟩⟩, ?_⟩
    have hq0 : N ≤ q 0 := by simp [q]
    unfold tailSq
    rw [if_pos hq0]
    unfold jSumSq
    dsimp only
    by_cases hi0 : i₀ = 0
    · have hp0 : N < p 0 := by convert hi₀_gt using 2; ext; exact hi0.symm
      have hb_all : ∀ i : Fin (k + 1), b (p i) = a.seq (p i) - a.seq N := by
        intro i
        have hgt : N < p i := lt_of_lt_of_le hp0 (hp.monotone (Fin.zero_le i))
        rw [hb, if_neg (by omega)]
      have hq_sum : ∑ r : Fin m, ‖a.seq (q r.succ) - a.seq (q r.castSucc)‖ ^ 2 =
          ‖a.seq (p 0) - a.seq N‖ ^ 2 +
          ∑ j : Fin k, ‖a.seq (p j.succ) - a.seq (p j.castSucc)‖ ^ 2 := by
        have hm_eq : m = k + 1 := by omega
        have hq_succ : ∑ r : Fin m, ‖a.seq (q r.succ) - a.seq (q r.castSucc)‖ ^ 2 =
            ‖a.seq (q ⟨1, by omega⟩) - a.seq (q 0)‖ ^ 2 +
            ∑ j : Fin k, ‖a.seq (q ⟨j.val + 2, by omega⟩) - a.seq (q ⟨j.val + 1, by omega⟩)‖ ^ 2 := by
          let e : Fin (k + 1) ≃ Fin m := finCongr hm_eq.symm
          rw [← Fintype.sum_equiv e (fun r => ‖a.seq (q (e r).succ) - a.seq (q (e r).castSucc)‖ ^ 2) _
            (fun _ => rfl)]
          rw [Fin.sum_univ_succ]
          rfl
        rw [hq_succ]
        congr 1
        · dsimp only [q]
          simp only [Fin.val_zero, ↓reduceDIte, Nat.one_ne_zero]
          have he : (⟨i₀ + 1 - 1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [he]
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [q]
          have h1 : j.val + 2 ≠ 0 := by omega
          have h2 : j.val + 1 ≠ 0 := by omega
          simp only [h1, h2, ↓reduceDIte]
          have he1 : (⟨i₀ + (j.val + 2) - 1, by omega⟩ : Fin (k + 1)) = j.succ := Fin.ext (by dsimp; omega)
          have he2 : (⟨i₀ + (j.val + 1) - 1, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext (by dsimp; omega)
          rw [he1, he2]
      rw [hq_sum, hb_all 0]
      refine le_of_eq (congrArg (‖a.seq (p 0) - a.seq N‖ ^ 2 + ·) ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb_all j.succ, hb_all j.castSucc]
      have : (a.seq (p j.succ) - a.seq N) - (a.seq (p j.castSucc) - a.seq N) =
          a.seq (p j.succ) - a.seq (p j.castSucc) := by abel
      rw [this]
    · have hb0 : b (p 0) = 0 := by rw [hb, if_pos (hbefore 0 (by simp; omega))]
      rw [hb0, norm_zero, sq, mul_zero, zero_add]
      have hsum_eq : ∑ j : Fin k, ‖b (p j.succ) - b (p j.castSucc)‖ ^ 2 =
          ∑ r : Fin m, ‖a.seq (q r.succ) - a.seq (q r.castSucc)‖ ^ 2 := by
        let emb : Fin m ↪ Fin k :=
          ⟨fun r => ⟨i₀ - 1 + r.val, by omega⟩, fun r₁ r₂ h => by
            ext; have := congrArg Fin.val h; dsimp at this; omega⟩
        have hsub : ∑ j : Fin k, ‖b (p j.succ) - b (p j.castSucc)‖ ^ 2 =
            ∑ j ∈ Finset.univ.map emb, ‖b (p j.succ) - b (p j.castSucc)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
          have hj_lt : j.val < i₀ - 1 := by
            by_contra hge
            apply hj
            rw [Finset.mem_map]
            refine ⟨⟨j.val - (i₀ - 1), by omega⟩, Finset.mem_univ _, ?_⟩
            exact Fin.ext (by change i₀ - 1 + (j.val - (i₀ - 1)) = j.val; omega)
          have h1 : b (p j.succ) = 0 := by rw [hb, if_pos (hbefore j.succ (by simp; omega))]
          have h2 : b (p j.castSucc) = 0 := by rw [hb, if_pos (hbefore j.castSucc (by simp; omega))]
          rw [h1, h2, sub_self, norm_zero, sq, mul_zero]
        rw [hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1_idx : (emb r).castSucc = ⟨i₀ - 1 + r.val, by omega⟩ := rfl
        have h2_idx : (emb r).succ = ⟨i₀ - 1 + r.val + 1, by omega⟩ := rfl
        have hq_succ : q r.succ = p ⟨i₀ - 1 + r.val + 1, by omega⟩ := by
          dsimp only [q]
          have hne : r.succ.val ≠ 0 := by rw [Fin.val_succ]; omega
          rw [dif_neg hne]
          congr 1; exact Fin.ext (by dsimp only; rw [Fin.val_succ]; omega)
        rw [h1_idx, h2_idx, hq_succ]
        by_cases hr0 : r.val = 0
        · have hq_cast : q r.castSucc = N := by
            dsimp only [q]
            have h0 : r.castSucc.val = 0 := by rw [Fin.val_castSucc]; exact hr0
            rw [dif_pos h0]
          have h1 : b (p ⟨i₀ - 1 + r.val, by omega⟩) = 0 := by
            rw [hb, if_pos (hbefore ⟨i₀ - 1 + r.val, by omega⟩ (by dsimp; omega))]
          have hgt : N < p ⟨i₀ - 1 + r.val + 1, by omega⟩ := by
            convert hi₀_gt using 2; ext; dsimp; omega
          have h2 : b (p ⟨i₀ - 1 + r.val + 1, by omega⟩) =
              a.seq (p ⟨i₀ - 1 + r.val + 1, by omega⟩) - a.seq N := by
            rw [hb, if_neg (by omega)]
          rw [h1, h2, sub_zero, hq_cast]
        · have hq_cast : q r.castSucc = p ⟨i₀ - 1 + r.val, by omega⟩ := by
            dsimp only [q]
            have hne : r.castSucc.val ≠ 0 := by rw [Fin.val_castSucc]; exact hr0
            rw [dif_neg hne]
            congr 1; exact Fin.ext (by dsimp only; rw [Fin.val_castSucc]; omega)
          have hgt1 : N < p ⟨i₀ - 1 + r.val, by omega⟩ :=
            lt_of_lt_of_le hi₀_gt (hp.monotone (by simp [Fin.le_iff_val_le_val]; omega))
          have hgt2 : N < p ⟨i₀ - 1 + r.val + 1, by omega⟩ :=
            lt_of_lt_of_le hi₀_gt (hp.monotone (by simp [Fin.le_iff_val_le_val]; omega))
          have h1 : b (p ⟨i₀ - 1 + r.val, by omega⟩) =
              a.seq (p ⟨i₀ - 1 + r.val, by omega⟩) - a.seq N := by rw [hb, if_neg (by omega)]
          have h2 : b (p ⟨i₀ - 1 + r.val + 1, by omega⟩) =
              a.seq (p ⟨i₀ - 1 + r.val + 1, by omega⟩) - a.seq N := by rw [hb, if_neg (by omega)]
          rw [h1, h2, hq_cast]
          congr 2; abel
      exact le_of_eq hsum_eq

/-- Single standalone bound for the truncated sequence `n ↦ if n ≤ N then a.seq n else 0`. -/
lemma jSeminorm_QRaw_le (N : ℕ) (a : WInf Xsub) (pk : IncTuple) :
    jSeminorm (fun n => if n ≤ N then a.seq n else 0) pk ≤ Real.sqrt 2 * ‖a‖ := by
  rcases pk with ⟨k, ⟨p, hp⟩⟩
  unfold jSeminorm
  rw [← Real.sqrt_sq (norm_nonneg a), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  unfold jSumSq
  dsimp only
  by_cases hnone : N < p 0
  · have h0 : ∀ i : Fin (k + 1), (if p i ≤ N then a.seq (p i) else 0) = 0 := by
      intro i; rw [if_neg]; have := hp.monotone (Fin.zero_le i); omega
    rw [h0 0, norm_zero, zero_pow (by norm_num), zero_add]
    rw [Finset.sum_eq_zero fun j _ => by rw [h0 j.succ, h0 j.castSucc, sub_self, norm_zero, zero_pow (by norm_num)]]
    positivity
  · push Not at hnone
    by_cases hall : p (Fin.last k) ≤ N
    · have heq : ∀ i : Fin (k + 1), (if p i ≤ N then a.seq (p i) else 0) = a.seq (p i) := fun i =>
        if_pos ((hp.monotone (Fin.le_last i)).trans hall)
      simp_rw [heq]
      have h := jSumSq_le_norm_sq a ⟨k, ⟨p, hp⟩⟩
      unfold jSumSq at h; dsimp only at h
      nlinarith [sq_nonneg ‖a‖]
    · push Not at hall
      have hex : ∃ m : ℕ, ∃ hm : m < k + 1, N < p ⟨m, hm⟩ := ⟨k, by omega, hall⟩
      let i₁ := Nat.find hex
      have hi₁_lt : i₁ < k + 1 := (Nat.find_spec hex).1
      have hi₁_gt : N < p ⟨i₁, hi₁_lt⟩ := (Nat.find_spec hex).2
      have hi₁_pos : 0 < i₁ := by
        by_contra h0; push Not at h0
        have heq0 : i₁ = 0 := by omega
        have : N < p 0 := by convert hi₁_gt using 2; ext; exact heq0.symm
        omega
      have hle_before : ∀ i : Fin (k + 1), i.val < i₁ → p i ≤ N := by
        intro i hi; by_contra hgt
        have hgt' : N < p ⟨i.val, i.isLt⟩ := by simpa using hgt
        exact Nat.find_min hex hi ⟨i.isLt, hgt'⟩
      have hgt_after : ∀ i : Fin (k + 1), i₁ ≤ i.val → N < p i := fun i hi =>
        lt_of_lt_of_le hi₁_gt (hp.monotone (by simp [Fin.le_iff_val_le_val]; exact hi))
      let qk : IncTuple := ⟨i₁ - 1, ⟨fun i => p ⟨i.val, by omega⟩, fun i j hij => hp hij⟩⟩
      have hsum_split : ∑ j : Fin k,
            ‖(if p j.succ ≤ N then a.seq (p j.succ) else 0) -
              (if p j.castSucc ≤ N then a.seq (p j.castSucc) else 0)‖ ^ 2 =
          (∑ j : Fin (i₁ - 1), ‖a.seq (qk.2.1 j.succ) - a.seq (qk.2.1 j.castSucc)‖ ^ 2) +
          ‖a.seq (p ⟨i₁ - 1, by omega⟩)‖ ^ 2 := by
        let emb : Fin i₁ ↪ Fin k :=
          ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h => Fin.ext (congrArg (Fin.val (n := k)) h)⟩
        have hsub : ∑ j : Fin k,
              ‖(if p j.succ ≤ N then a.seq (p j.succ) else 0) -
                (if p j.castSucc ≤ N then a.seq (p j.castSucc) else 0)‖ ^ 2 =
            ∑ j ∈ Finset.univ.map emb,
              ‖(if p j.succ ≤ N then a.seq (p j.succ) else 0) -
                (if p j.castSucc ≤ N then a.seq (p j.castSucc) else 0)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
          have hge : i₁ ≤ j.val := by
            by_contra hlt; apply hj; rw [Finset.mem_map]
            exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          have h1 := hgt_after j.succ (by simp; omega)
          have h2 := hgt_after j.castSucc (by simp; omega)
          rw [if_neg (by omega), if_neg (by omega), sub_self, norm_zero, zero_pow (by norm_num)]
        rw [hsub, Finset.sum_map]
        have hi1_eq : i₁ = (i₁ - 1) + 1 := by omega
        let e : Fin ((i₁ - 1) + 1) ≃ Fin i₁ := finCongr hi1_eq.symm
        rw [← Fintype.sum_equiv e (fun j =>
          ‖(if p (emb (e j)).succ ≤ N then a.seq (p (emb (e j)).succ) else 0) -
            (if p (emb (e j)).castSucc ≤ N then a.seq (p (emb (e j)).castSucc) else 0)‖ ^ 2) _
          (fun _ => rfl)]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have he1 : (emb (e j.castSucc)).succ = ⟨j.val + 1, by omega⟩ :=
            Fin.ext (by change (e j.castSucc).val + 1 = j.val + 1; simp [e])
          have he2 : (emb (e j.castSucc)).castSucc = ⟨j.val, by omega⟩ :=
            Fin.ext (by change (e j.castSucc).val = j.val; simp [e])
          rw [he1, he2]
          have h1 := hle_before ⟨j.val + 1, by omega⟩ (by dsimp; omega)
          have h2 := hle_before ⟨j.val, by omega⟩ (by dsimp; omega)
          rw [if_pos h1, if_pos h2]; rfl
        · have he1 : (emb (e (Fin.last (i₁ - 1)))).succ = ⟨i₁, by omega⟩ :=
            Fin.ext (by change (e (Fin.last (i₁ - 1))).val + 1 = i₁; simp [e]; omega)
          have he2 : (emb (e (Fin.last (i₁ - 1)))).castSucc = ⟨i₁ - 1, by omega⟩ :=
            Fin.ext (by change (e (Fin.last (i₁ - 1))).val = i₁ - 1; simp [e])
          rw [he1, he2]
          have h1 := hgt_after ⟨i₁, by omega⟩ (by dsimp; omega)
          have h2 := hle_before ⟨i₁ - 1, by omega⟩ (by dsimp; omega)
          rw [if_neg (by omega), if_pos h2, zero_sub, norm_neg]
      rw [if_pos hnone, hsum_split]
      have h0_eq : p 0 = qk.2.1 0 := rfl
      have h1 := jSumSq_le_norm_sq a qk
      unfold jSumSq at h1
      have h2 : ‖a.seq (p ⟨i₁ - 1, by omega⟩)‖ ^ 2 ≤ ‖a‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le a _) 2
      rw [h0_eq]
      linarith

/-- Truncation `QRaw N a`, `(QRaw N a).seq n = if n ≤ N then a.seq n else 0`. -/
def QRaw (N : ℕ) (a : WInf Xsub) : WInf Xsub where
  seq n := if n ≤ N then a.seq n else 0
  mem_sub n := by
    split_ifs
    · exact a.mem_sub n
    · exact (Xsub n).zero_mem
  bdd := ⟨Real.sqrt 2 * ‖a‖, by rintro _ ⟨pk, rfl⟩; exact jSeminorm_QRaw_le N a pk⟩

lemma norm_QRaw_le (N : ℕ) (a : WInf Xsub) : ‖QRaw N a‖ ≤ Real.sqrt 2 * ‖a‖ :=
  norm_le_of_forall (QRaw N a) (by positivity) (jSeminorm_QRaw_le N a)

/-- Continuous truncation `QMap N : WInf Xsub →L[ℝ] ZSpace Xsub` (`‖QMap N‖ ≤ √2`). -/
def QMap [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) (N : ℕ) :
    WInf Xsub →L[ℝ] ZSpace Xsub :=
  LinearMap.mkContinuous
    { toFun := fun a => ZSpace.ofTendstoZero (QRaw N a) (by
        refine tendsto_atTop_of_eventually_const (i₀ := N + 1) (fun n hn => ?_)
        dsimp [QRaw]; rw [if_neg (by omega)])
      map_add' := fun a b => ZSpace.ext (WInf.ext fun n => by
        change (if n ≤ N then a.seq n + b.seq n else 0) =
          (if n ≤ N then a.seq n else 0) + (if n ≤ N then b.seq n else 0)
        split_ifs <;> simp)
      map_smul' := fun c a => ZSpace.ext (WInf.ext fun n => by
        change (if n ≤ N then c • a.seq n else 0) = c • (if n ≤ N then a.seq n else 0)
        split_ifs <;> simp) }
    (Real.sqrt 2) (fun a => norm_QRaw_le N a)

lemma norm_QMap_le [CompleteSpace X] (N : ℕ) : ‖QMap Xsub N‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun a => norm_QRaw_le N a)

/-- Restriction `QZ N : ZSpace Xsub →L[ℝ] ZSpace Xsub`. -/
def QZ [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) (N : ℕ) :
    ZSpace Xsub →L[ℝ] ZSpace Xsub :=
  (QMap Xsub N).comp (ZSpace.coeCLM Xsub)

lemma norm_QZ_le [CompleteSpace X] (N : ℕ) : ‖QZ Xsub N‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun z => ?_)
  exact norm_QRaw_le N z.val

lemma QZ_QMap_of_le [CompleteSpace X] {M N : ℕ} (hMN : M ≤ N) (a : WInf Xsub) :
    QZ Xsub M (QMap Xsub N a) = QMap Xsub M a := by
  apply ZSpace.ext; apply WInf.ext; intro n
  change (if n ≤ M then (if n ≤ N then a.seq n else 0) else 0) = if n ≤ M then a.seq n else 0
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

/-- Single standalone bound for the stopped sequence `n ↦ a.seq (min n N)`. -/
lemma jSeminorm_PRaw_le (N : ℕ) (a : WInf Xsub) (pk : IncTuple) :
    jSeminorm (fun n => a.seq (min n N)) pk ≤ ‖a‖ := by
  rcases pk with ⟨k, ⟨p, hp⟩⟩
  unfold jSeminorm
  rw [← Real.sqrt_sq (norm_nonneg a)]
  apply Real.sqrt_le_sqrt
  unfold jSumSq
  dsimp only
  by_cases hnone : N ≤ p 0
  · have hconst : ∀ i : Fin (k + 1), min (p i) N = N := fun i =>
      Nat.min_eq_right (hnone.trans (hp.monotone (Fin.zero_le i)))
    simp_rw [hconst, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le a N) 2
  · push Not at hnone
    by_cases hall : p (Fin.last k) ≤ N
    · have heq : ∀ i : Fin (k + 1), min (p i) N = p i := fun i =>
        Nat.min_eq_left ((hp.monotone (Fin.le_last i)).trans hall)
      simp_rw [heq]
      exact jSumSq_le_norm_sq a ⟨k, ⟨p, hp⟩⟩
    · push Not at hall
      have hex : ∃ m : ℕ, ∃ hm : m < k + 1, N ≤ p ⟨m, hm⟩ := ⟨k, by omega, hall.le⟩
      let i₁ := Nat.find hex
      have hi₁_lt : i₁ < k + 1 := (Nat.find_spec hex).1
      have hi₁_ge : N ≤ p ⟨i₁, hi₁_lt⟩ := (Nat.find_spec hex).2
      have hi₁_pos : 0 < i₁ := by
        by_contra h0; push Not at h0
        have heq0 : i₁ = 0 := by omega
        have : N ≤ p 0 := by convert hi₁_ge using 2; ext; exact heq0.symm
        omega
      have hlt_before : ∀ i : Fin (k + 1), i.val < i₁ → p i < N := by
        intro i hi; by_contra hge
        have hge' : N ≤ p ⟨i.val, i.isLt⟩ := by simpa using hge
        exact Nat.find_min hex hi ⟨i.isLt, hge'⟩
      have hge_after : ∀ i : Fin (k + 1), i₁ ≤ i.val → N ≤ p i := fun i hi =>
        hi₁_ge.trans (hp.monotone (by simp [Fin.le_iff_val_le_val]; exact hi))
      let q : Fin (i₁ + 1) → ℕ := fun i => if h : i.val < i₁ then p ⟨i.val, by omega⟩ else N
      have hq : StrictMono q := by
        intro i j hij; dsimp only [q]
        split_ifs with hi hj hj
        · exact hp hij
        · exact hlt_before ⟨i.val, by omega⟩ hi
        · omega
        · omega
      have h0 : min (p 0) N = q 0 := by
        dsimp only [q]
        have h0lt : (0 : Fin (i₁ + 1)).val < i₁ := hi₁_pos
        rw [dif_pos h0lt]
        exact Nat.min_eq_left hnone.le
      have hsum_eq : ∑ j : Fin k, ‖a.seq (min (p j.succ) N) - a.seq (min (p j.castSucc) N)‖ ^ 2 =
          ∑ j : Fin i₁, ‖a.seq (q j.succ) - a.seq (q j.castSucc)‖ ^ 2 := by
        let emb : Fin i₁ ↪ Fin k :=
          ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h => Fin.ext (congrArg (Fin.val (n := k)) h)⟩
        have hsub : ∑ j : Fin k, ‖a.seq (min (p j.succ) N) - a.seq (min (p j.castSucc) N)‖ ^ 2 =
            ∑ j ∈ Finset.univ.map emb, ‖a.seq (min (p j.succ) N) - a.seq (min (p j.castSucc) N)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
          have hge : i₁ ≤ j.val := by
            by_contra hlt; apply hj; rw [Finset.mem_map]
            exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
          rw [Nat.min_eq_right (hge_after j.succ (by simp; omega)),
            Nat.min_eq_right (hge_after j.castSucc (by simp; omega)),
            sub_self, norm_zero, zero_pow (by norm_num)]
        rw [hsub, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcast : (emb j).castSucc = ⟨j.val, by omega⟩ := rfl
        have hsucc : (emb j).succ = ⟨j.val + 1, by omega⟩ := rfl
        have hq_cast : q j.castSucc = p ⟨j.val, by omega⟩ := by
          dsimp only [q]
          have hjlt : j.castSucc.val < i₁ := j.isLt
          rw [dif_pos hjlt]; rfl
        have hq_succ : q j.succ = min (p ⟨j.val + 1, by omega⟩) N := by
          dsimp only [q]
          by_cases hj : j.val + 1 < i₁
          · have hjs : j.succ.val < i₁ := by rw [Fin.val_succ]; exact hj
            rw [dif_pos hjs, Nat.min_eq_left (hlt_before ⟨j.val + 1, by omega⟩ hj).le]; rfl
          · have hjs : ¬ j.succ.val < i₁ := by rw [Fin.val_succ]; exact hj
            rw [dif_neg hjs, Nat.min_eq_right (hge_after ⟨j.val + 1, by omega⟩ (by dsimp; omega))]
        have h2 : min (p ⟨j.val, by omega⟩) N = p ⟨j.val, by omega⟩ :=
          Nat.min_eq_left (hlt_before ⟨j.val, by omega⟩ j.isLt).le
        rw [hcast, hsucc, h2, hq_cast, hq_succ]
      rw [h0, hsum_eq]
      exact jSumSq_le_norm_sq a ⟨i₁, ⟨q, hq⟩⟩

/-- Contractive approximation `PRaw hmono N a` given by `n ↦ a (min n N)`. -/
def PRaw (hmono : Monotone Xsub) (N : ℕ) (a : WInf Xsub) : WInf Xsub where
  seq n := a.seq (min n N)
  mem_sub n := hmono (Nat.min_le_left n N) (a.mem_sub (min n N))
  bdd := ⟨‖a‖, by rintro _ ⟨pk, rfl⟩; exact jSeminorm_PRaw_le N a pk⟩

lemma norm_PRaw_le (hmono : Monotone Xsub) (N : ℕ) (a : WInf Xsub) :
    ‖PRaw hmono N a‖ ≤ ‖a‖ :=
  norm_le_of_forall (PRaw hmono N a) (norm_nonneg a) (jSeminorm_PRaw_le N a)

/-- Finite-rank contraction `PMap hmono N : WInf Xsub →L[ℝ] WInf Xsub` (`‖PMap‖ ≤ 1`). -/
def PMap (hmono : Monotone Xsub) (N : ℕ) : WInf Xsub →L[ℝ] WInf Xsub :=
  LinearMap.mkContinuous
    { toFun := PRaw hmono N
      map_add' := fun a b => WInf.ext fun _ => rfl
      map_smul' := fun c a => WInf.ext fun _ => rfl }
    1 (fun a => by rw [one_mul]; exact norm_PRaw_le hmono N a)

lemma norm_PMap_le_one (hmono : Monotone Xsub) (N : ℕ) : ‖PMap hmono N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a => by
    rw [one_mul]; exact norm_PRaw_le hmono N a)

/-- Pointwise strong convergence: `PMap hmono N a → a` in norm for EVERY `a : WInf Xsub`. -/
theorem tendsto_PMap (hmono : Monotone Xsub) (a : WInf Xsub) :
    Tendsto (fun N => PMap hmono N a) atTop (nhds a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_tailSq_le a (by positivity : 0 < (ε / 2) ^ 2) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle : ‖a - PMap hmono N a‖ ≤ ε / 2 := by
    refine norm_le_of_forall (a - PMap hmono N a) (by linarith) (fun pk => ?_)
    have hb : ∀ n, (a - PMap hmono N a).seq n = if n ≤ N then 0 else a.seq n - a.seq N := by
      intro n
      change a.seq n - a.seq (min n N) = _
      split_ifs with h
      · rw [Nat.min_eq_left h, sub_self]
      · rw [Nat.min_eq_right (by omega)]
    rcases jSumSq_tail_le a N pk (a - PMap hmono N a).seq hb with ⟨qk, hqk⟩
    have htail_mono : tailSq a N qk ≤ tailSq a N₀ qk := by
      unfold tailSq
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    have hsq : jSumSq (a - PMap hmono N a).seq pk ≤ (ε / 2) ^ 2 :=
      hqk.trans (htail_mono.trans (hN₀ qk))
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  linarith

/-- Norm of a step sequence `n ↦ if n ≤ N then 0 else x₀` is `≤ ‖x₀‖`. -/
lemma norm_stepTail_le (a : WInf Xsub) (N : ℕ) (x₀ : X)
    (ha : ∀ n, a.seq n = if n ≤ N then 0 else x₀) : ‖a‖ ≤ ‖x₀‖ := by
  refine norm_le_of_forall a (norm_nonneg x₀) (fun ⟨k, ⟨p, hp⟩⟩ => ?_)
  unfold jSeminorm
  rw [← Real.sqrt_sq (norm_nonneg x₀)]
  apply Real.sqrt_le_sqrt
  unfold jSumSq
  by_cases h0 : N < p 0
  · have hall : ∀ i : Fin (k + 1), a.seq (p i) = x₀ := by
      intro i; rw [ha, if_neg]; have := hp.monotone (Fin.zero_le i); omega
    rw [hall 0]
    rw [Finset.sum_eq_zero fun j _ => by rw [hall j.succ, hall j.castSucc, sub_self, norm_zero, sq, mul_zero]]
    linarith
  · push Not at h0
    rw [ha (p 0), if_pos h0, norm_zero, sq, mul_zero, zero_add]
    by_cases hall : p (Fin.last k) ≤ N
    · rw [Finset.sum_eq_zero fun j _ => by
        rw [ha, ha, if_pos ((hp.monotone (Fin.le_last _)).trans hall),
          if_pos ((hp.monotone (Fin.le_last _)).trans hall), sub_self, norm_zero, sq, mul_zero]]
      exact sq_nonneg _
    · push Not at hall
      have hex : ∃ m : ℕ, ∃ hm : m < k + 1, N < p ⟨m, hm⟩ := ⟨k, by omega, hall⟩
      let i₁ := Nat.find hex
      have hi₁_lt : i₁ < k + 1 := (Nat.find_spec hex).1
      have hi₁_gt : N < p ⟨i₁, hi₁_lt⟩ := (Nat.find_spec hex).2
      have hi₁_pos : 0 < i₁ := by
        by_contra h; push Not at h
        have : i₁ = 0 := by omega
        have : N < p 0 := by convert hi₁_gt using 2; ext; exact this.symm
        omega
      let j₀ : Fin k := ⟨i₁ - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have h1 : p j₀.castSucc ≤ N := by
          by_contra hgt
          have hgt' : N < p ⟨i₁ - 1, by omega⟩ := by
            have heq : j₀.castSucc = ⟨i₁ - 1, by omega⟩ := rfl
            rw [heq] at hgt; omega
          exact Nat.find_min hex (show i₁ - 1 < i₁ by omega) ⟨by omega, hgt'⟩
        have h2 : N < p j₀.succ := by
          convert hi₁_gt using 2; ext; dsimp [j₀]; omega
        rw [ha (p j₀.succ), ha (p j₀.castSucc), if_neg (by omega), if_pos h1, sub_zero]
      · intro j _ hne
        by_cases hlt : j.val < i₁ - 1
        · have h1 : p j.succ ≤ N := by
            by_contra hgt
            have hgt' : N < p ⟨j.val + 1, j.succ.isLt⟩ := by
              have heq : j.succ = ⟨j.val + 1, j.succ.isLt⟩ := rfl
              rw [heq] at hgt; omega
            exact Nat.find_min hex (show j.val + 1 < i₁ by omega) ⟨j.succ.isLt, hgt'⟩
          have h2 : p j.castSucc ≤ N := by
            by_contra hgt
            have hgt' : N < p ⟨j.val, j.castSucc.isLt⟩ := by
              have heq : j.castSucc = ⟨j.val, j.castSucc.isLt⟩ := rfl
              rw [heq] at hgt; omega
            exact Nat.find_min hex (show j.val < i₁ by omega) ⟨j.castSucc.isLt, hgt'⟩
          rw [ha (p j.succ), ha (p j.castSucc), if_pos h1, if_pos h2, sub_self, norm_zero, sq, mul_zero]
        · have hge : i₁ ≤ j.val := by
            have : j.val ≠ i₁ - 1 := fun heq => hne (Fin.ext heq)
            omega
          have h1 : N < p j.succ :=
            lt_of_lt_of_le hi₁_gt (hp.monotone (by simp [Fin.le_iff_val_le_val]; omega))
          have h2 : N < p j.castSucc :=
            lt_of_lt_of_le hi₁_gt (hp.monotone (by simp [Fin.le_iff_val_le_val]; omega))
          rw [ha (p j.succ), ha (p j.castSucc), if_neg (by omega), if_neg (by omega), sub_self, norm_zero, sq, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

/-- Strong convergence `QZ Xsub N z → z` for every `z : ZSpace Xsub`. -/
theorem tendsto_QZ [CompleteSpace X] (hmono : Monotone Xsub) (z : ZSpace Xsub) :
    Tendsto (fun N => QZ Xsub N z) atTop (nhds z) := by
  have hz0 : Tendsto z.val.seq atTop (nhds 0) := z.tendsto_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp (tendsto_PMap hmono z.val) (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hz0 (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  change dist (QRaw N z.val) z.val < ε
  rw [dist_eq_norm]
  have h1 : ‖PMap hmono N z.val - z.val‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₁ N ((le_max_left _ _).trans hN)
  have h2 : ‖PMap hmono N z.val - QRaw N z.val‖ ≤ ‖z.val.seq N‖ := by
    refine norm_stepTail_le (PMap hmono N z.val - QRaw N z.val) N (z.val.seq N) (fun n => ?_)
    change z.val.seq (min n N) - (if n ≤ N then z.val.seq n else 0) = _
    split_ifs with h
    · rw [Nat.min_eq_left h, sub_self]
    · rw [Nat.min_eq_right (by omega), sub_zero]
  have h3 : ‖z.val.seq N‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ N ((le_max_right _ _).trans hN)
  have htri : ‖QRaw N z.val - z.val‖ ≤ ‖PMap hmono N z.val - QRaw N z.val‖ + ‖PMap hmono N z.val - z.val‖ := by
    have : QRaw N z.val - z.val = -(PMap hmono N z.val - QRaw N z.val) + (PMap hmono N z.val - z.val) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

/-!
### Section 5: Disjoint block bound and shrinking FDD property of `ZSpace Xsub`
-/

/-- Disjoint block bound in `WInf`: if `b 0, ..., b (R - 1)` are supported in disjoint intervals
    `(M r, M (r + 1)]`, then `‖∑ r, b r‖^2 ≤ 5 * ∑ r, ‖b r‖^2`. -/
lemma norm_sum_disjoint_blocks_sq {R : ℕ} (M : ℕ → ℕ) (hM : StrictMono M)
    (b : Fin R → WInf Xsub)
    (hsupp : ∀ (r : Fin R) (n : ℕ), ¬ (M r.val < n ∧ n ≤ M (r.val + 1)) → (b r).seq n = 0) :
    ‖∑ r : Fin R, b r‖ ^ 2 ≤ 5 * ∑ r : Fin R, ‖b r‖ ^ 2 := by
  have hnonneg : 0 ≤ 5 * ∑ r : Fin R, ‖b r‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle : ‖∑ r : Fin R, b r‖ ≤ Real.sqrt (5 * ∑ r : Fin R, ‖b r‖ ^ 2) := by
    refine norm_le_of_forall _ (Real.sqrt_nonneg _) (fun ⟨k, ⟨p, hp⟩⟩ => ?_)
    unfold jSeminorm
    apply Real.sqrt_le_sqrt
    let B : WInf Xsub := ∑ r : Fin R, b r
    have hBseq : ∀ n : ℕ, B.seq n = ∑ r : Fin R, (b r).seq n := by
      intro n
      dsimp only [B]
      induction (Finset.univ : Finset (Fin R)) using Finset.cons_induction with
      | empty => simp
      | cons r s hr ih => rw [Finset.sum_cons, Finset.sum_cons, add_seq, ih]
    -- Helper: if `n ∈ (M r, M (r + 1)]`, then `B.seq n = (b r).seq n`.
    have hB_in : ∀ (r : Fin R) (n : ℕ), M r.val < n → n ≤ M (r.val + 1) →
        B.seq n = (b r).seq n := by
      intro r n h1 h2
      rw [hBseq, Finset.sum_eq_single r]
      · intro r' _ hne
        apply hsupp r' n
        rintro ⟨h1', h2'⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hM.monotone (show r'.val + 1 ≤ r.val by omega); omega
        · have := hM.monotone (show r.val + 1 ≤ r'.val by omega); omega
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    have hB_out : ∀ n : ℕ, (∀ r : Fin R, ¬ (M r.val < n ∧ n ≤ M (r.val + 1))) → B.seq n = 0 := by
      intro n hout
      rw [hBseq]
      exact Finset.sum_eq_zero fun r _ => hsupp r n (hout r)
    -- Partition indices `j : Fin k` into same-block (for some `r`) and cross-block.
    let inBlock (r : Fin R) (i : Fin (k + 1)) : Prop := M r.val < p i ∧ p i ≤ M (r.val + 1)
    let sameBlock (r : Fin R) (j : Fin k) : Prop := inBlock r j.castSucc ∧ inBlock r j.succ
    let isSame (j : Fin k) : Prop := ∃ r : Fin R, sameBlock r j
    -- Bound each block's internal sum + optional initial term by `‖b r‖^2`.
    have hblock_le : ∀ r : Fin R,
        (if inBlock r 0 then ‖B.seq (p 0)‖ ^ 2 else 0) +
        ∑ j ∈ Finset.univ.filter (sameBlock r), ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
          ‖b r‖ ^ 2 := by
      intro r
      let S : Finset (Fin (k + 1)) := Finset.univ.filter (inBlock r)
      by_cases hS : S.Nonempty
      · -- Order elements of `S` strictly increasingly using `S.orderEmbOfFin`.
        have hcard : 0 < S.card := Finset.card_pos.mpr hS
        let emb := S.orderEmbOfFin rfl
        let q : Fin ((S.card - 1) + 1) → ℕ := fun t => p (emb ⟨t.val, by omega⟩)
        have hq : StrictMono q := fun t₁ t₂ ht => hp (emb.strictMono ht)
        have hS_mem : ∀ t : Fin S.card, inBlock r (emb t) := fun t =>
          (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl t)).2
        have hB_emb : ∀ t : Fin S.card, B.seq (p (emb t)) = (b r).seq (p (emb t)) := fun t =>
          hB_in r (p (emb t)) (hS_mem t).1 (hS_mem t).2
        -- Every `j` with `sameBlock r j` corresponds to a unique `t : Fin (S.card - 1)` with
        -- `emb t = j.castSucc` and `emb (t + 1) = j.succ`!
        have hstep_map : ∀ j ∈ Finset.univ.filter (sameBlock r),
            ∃ t : Fin (S.card - 1), emb ⟨t.val, by omega⟩ = j.castSucc ∧
              emb ⟨t.val + 1, by omega⟩ = j.succ := by
          intro j hj
          have hsb := (Finset.mem_filter.mp hj).2
          have h1 : j.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb.1⟩
          have h2 : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb.2⟩
          rcases (S.range_orderEmbOfFin rfl).symm.subset h1 with ⟨t₁, ht₁⟩
          rcases (S.range_orderEmbOfFin rfl).symm.subset h2 with ⟨t₂, ht₂⟩
          have ht_lt : t₁ < t₂ := by
            by_contra hle; push Not at hle
            have := emb.monotone hle
            rw [ht₁, ht₂] at this
            exact (Fin.castSucc_lt_succ (i := j)).not_ge this
          have ht_succ : t₂.val = t₁.val + 1 := by
            by_contra hne
            have hmid : t₁.val + 1 < t₂.val := by omega
            have hlt1 : emb t₁ < emb ⟨t₁.val + 1, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
            have hlt2 : emb ⟨t₁.val + 1, by omega⟩ < emb t₂ := emb.strictMono (by simp [Fin.lt_def]; exact hmid)
            rw [ht₁] at hlt1; rw [ht₂] at hlt2
            have hv1 : j.val < (emb ⟨t₁.val + 1, by omega⟩).val := hlt1
            have hv2 : (emb ⟨t₁.val + 1, by omega⟩).val < j.val + 1 := hlt2
            omega
          refine ⟨⟨t₁.val, by omega⟩, ht₁, ?_⟩
          convert ht₂ using 2; ext; exact ht_succ.symm
        have hsum_le : ∑ j ∈ Finset.univ.filter (sameBlock r),
              ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
            ∑ t : Fin (S.card - 1), ‖(b r).seq (q t.succ) - (b r).seq (q t.castSucc)‖ ^ 2 := by
          have hfin_inj : ∀ (j₁ : Fin k) (hj₁ : j₁ ∈ Finset.univ.filter (sameBlock r))
              (j₂ : Fin k) (hj₂ : j₂ ∈ Finset.univ.filter (sameBlock r)),
              Classical.choose (hstep_map j₁ hj₁) = Classical.choose (hstep_map j₂ hj₂) → j₁ = j₂ := by
            intro j₁ hj₁ j₂ hj₂ heq
            have hs1 := (Classical.choose_spec (hstep_map j₁ hj₁)).1
            have hs2 := (Classical.choose_spec (hstep_map j₂ hj₂)).1
            have hval : j₁.castSucc = j₂.castSucc := by
              rw [← hs1, ← hs2, heq]
            exact Fin.castSucc_injective k hval
          have hterm_eq : ∀ (j : Fin k) (hj : j ∈ Finset.univ.filter (sameBlock r)),
              ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 =
              ‖(b r).seq (q (Classical.choose (hstep_map j hj)).succ) -
                (b r).seq (q (Classical.choose (hstep_map j hj)).castSucc)‖ ^ 2 := by
            intro j hj
            have hspec := Classical.choose_spec (hstep_map j hj)
            set t := Classical.choose (hstep_map j hj)
            have hq1 : q t.castSucc = p j.castSucc := by dsimp [q]; rw [hspec.1]
            have hq2 : q t.succ = p j.succ := by dsimp [q]; rw [hspec.2]
            have hsb := (Finset.mem_filter.mp hj).2
            rw [hq1, hq2, hB_in r (p j.succ) hsb.2.1 hsb.2.2,
              hB_in r (p j.castSucc) hsb.1.1 hsb.1.2]
          -- Sum over `j ∈ filter` equals sum over image in `Fin (S.card - 1)` ≤ full sum!
          let g : (j : Fin k) → j ∈ Finset.univ.filter (sameBlock r) → Fin (S.card - 1) :=
            fun j hj => Classical.choose (hstep_map j hj)
          have himg : ∑ j ∈ Finset.univ.filter (sameBlock r),
                ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 =
              ∑ t ∈ (Finset.univ.filter (sameBlock r)).attach.image (fun x => g x.1 x.2),
                ‖(b r).seq (q t.succ) - (b r).seq (q t.castSucc)‖ ^ 2 := by
            rw [Finset.sum_image]
            · rw [← Finset.sum_attach (Finset.univ.filter (sameBlock r))]
              refine Finset.sum_congr rfl fun x _ => hterm_eq x.1 x.2
            · intro x _ y _ heq
              exact Subtype.ext (hfin_inj x.1 x.2 y.1 y.2 heq)
          rw [himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        have h0_le : (if inBlock r 0 then ‖B.seq (p 0)‖ ^ 2 else 0) ≤ ‖(b r).seq (q 0)‖ ^ 2 := by
          split_ifs with h0
          · have h0S : (0 : Fin (k + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            have hemb0 : emb ⟨0, hcard⟩ = 0 := by
              rcases (S.range_orderEmbOfFin rfl).symm.subset h0S with ⟨t, ht⟩
              have hle : emb ⟨0, hcard⟩ ≤ emb t := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
              rw [ht] at hle
              exact le_antisymm hle (Fin.zero_le _)
            have hq0 : q 0 = p 0 := by dsimp [q]; rw [hemb0]
            rw [hq0, hB_in r (p 0) h0.1 h0.2]
          · exact sq_nonneg _
        have hjsq := jSumSq_le_norm_sq (b r) ⟨S.card - 1, ⟨q, hq⟩⟩
        unfold jSumSq at hjsq
        linarith
      · -- `S` is empty: both terms vanish!
        have h0 : ¬ inBlock r 0 := fun h => hS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have hfilt : Finset.univ.filter (sameBlock r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ hsb
          exact hS ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb.1⟩⟩
        rw [if_neg h0, hfilt, Finset.sum_empty, add_zero]
        exact sq_nonneg _
    -- Sum of same-block + initial term is `≤ ∑ r, ‖b r‖^2`.
    have hpart_same : ‖B.seq (p 0)‖ ^ 2 +
        ∑ j ∈ Finset.univ.filter isSame, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
        ∑ r : Fin R, ‖b r‖ ^ 2 := by
      have h0_eq : ‖B.seq (p 0)‖ ^ 2 = ∑ r : Fin R, if inBlock r 0 then ‖B.seq (p 0)‖ ^ 2 else 0 := by
        by_cases hex : ∃ r : Fin R, inBlock r 0
        · rcases hex with ⟨r₀, hr₀⟩
          rw [Finset.sum_eq_single r₀]
          · rw [if_pos hr₀]
          · intro r _ hne
            rw [if_neg]
            rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := hM.monotone (show r.val + 1 ≤ r₀.val by omega); linarith [hr₀.1]
            · have := hM.monotone (show r₀.val + 1 ≤ r.val by omega); linarith [hr₀.2]
          · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
        · push Not at hex
          rw [hB_out (p 0) hex, norm_zero, sq, mul_zero]
          exact (Finset.sum_eq_zero fun r _ => if_neg (hex r)).symm
      have hsame_eq : ∑ j ∈ Finset.univ.filter isSame, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 =
          ∑ r : Fin R, ∑ j ∈ Finset.univ.filter (sameBlock r),
            ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 := by
        have hbi : Finset.univ.filter isSame =
            (Finset.univ : Finset (Fin R)).biUnion (fun r => Finset.univ.filter (sameBlock r)) := by
          ext j; simp [isSame]
        rw [hbi, Finset.sum_biUnion]
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        have h1 := (Finset.mem_filter.mp hj₁).2.1
        have h2 := (Finset.mem_filter.mp hj₂).2.1
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hM.monotone (show r₁.val + 1 ≤ r₂.val by omega); linarith [h1.2, h2.1]
        · have := hM.monotone (show r₂.val + 1 ≤ r₁.val by omega); linarith [h2.2, h1.1]
      rw [h0_eq, hsame_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => hblock_le r
    -- Bound cross-block terms by `4 * ∑ r, ‖b r‖^2`!
    have hpart_cross : ∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j),
          ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
        4 * ∑ r : Fin R, ‖b r‖ ^ 2 := by
      have h2sq : ∀ j : Fin k, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
          2 * ‖B.seq (p j.succ)‖ ^ 2 + 2 * ‖B.seq (p j.castSucc)‖ ^ 2 := by
        intro j
        have htri : ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ≤
            ‖B.seq (p j.succ)‖ + ‖B.seq (p j.castSucc)‖ := norm_sub_le _ _
        have hsq : ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤
            (‖B.seq (p j.succ)‖ + ‖B.seq (p j.castSucc)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖B.seq (p j.succ)‖ - ‖B.seq (p j.castSucc)‖)]
      have hleft : ∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j), ‖B.seq (p j.castSucc)‖ ^ 2 ≤
          ∑ r : Fin R, ‖b r‖ ^ 2 := by
        have hpt : ∀ j : Fin k, ‖B.seq (p j.castSucc)‖ ^ 2 =
            ∑ r : Fin R, if inBlock r j.castSucc then ‖B.seq (p j.castSucc)‖ ^ 2 else 0 := by
          intro j
          by_cases hex : ∃ r : Fin R, inBlock r j.castSucc
          · rcases hex with ⟨r₀, hr₀⟩
            rw [Finset.sum_eq_single r₀]
            · rw [if_pos hr₀]
            · intro r _ hne
              rw [if_neg]; rintro ⟨h1, h2⟩
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have := hM.monotone (show r.val + 1 ≤ r₀.val by omega); linarith [hr₀.1]
              · have := hM.monotone (show r₀.val + 1 ≤ r.val by omega); linarith [hr₀.2]
            · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
          · push Not at hex
            rw [hB_out _ hex, norm_zero, sq, mul_zero]
            exact (Finset.sum_eq_zero fun r _ => if_neg (hex r)).symm
        rw [Finset.sum_congr rfl fun j _ => hpt j]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ => ?_
        -- At most ONE `j` with `¬ isSame j` has `inBlock r j.castSucc`!
        let T := (Finset.univ.filter (fun j : Fin k => ¬ isSame j)).filter (fun j => inBlock r j.castSucc)
        have hT_card : T.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          have h1 := Finset.mem_filter.mp hj₁
          have h2 := Finset.mem_filter.mp hj₂
          have hns1 := (Finset.mem_filter.mp h1.1).2
          have hns2 := (Finset.mem_filter.mp h2.1).2
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · -- `j₁ < j₂`: `p j₁.castSucc < p j₁.succ ≤ p j₂.castSucc ≤ M(r+1)`, so `inBlock r j₁.succ`!
            have hle : j₁.succ ≤ j₂.castSucc := by simp [Fin.le_iff_val_le_val]; omega
            have hin : inBlock r j₁.succ :=
              ⟨lt_trans h1.2.1 (hp (Fin.castSucc_lt_succ (i := j₁))), (hp.monotone hle).trans h2.2.2⟩
            exact hns1 ⟨r, h1.2, hin⟩
          · have hle : j₂.succ ≤ j₁.castSucc := by simp [Fin.le_iff_val_le_val]; omega
            have hin : inBlock r j₂.succ :=
              ⟨lt_trans h2.2.1 (hp (Fin.castSucc_lt_succ (i := j₂))), (hp.monotone hle).trans h1.2.2⟩
            exact hns2 ⟨r, h2.2, hin⟩
        have hsumT : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ isSame j),
              (if inBlock r j.castSucc then ‖B.seq (p j.castSucc)‖ ^ 2 else 0) =
            ∑ j ∈ T, ‖B.seq (p j.castSucc)‖ ^ 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hsumT]
        have hbound : ∀ j ∈ T, ‖B.seq (p j.castSucc)‖ ^ 2 ≤ ‖b r‖ ^ 2 := by
          intro j hj
          have hin := (Finset.mem_filter.mp hj).2
          rw [hB_in r _ hin.1 hin.2]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le (b r) _) 2
        calc ∑ j ∈ T, ‖B.seq (p j.castSucc)‖ ^ 2
            ≤ ∑ _j ∈ T, ‖b r‖ ^ 2 := Finset.sum_le_sum hbound
          _ = (T.card : ℝ) * ‖b r‖ ^ 2 := by simp
          _ ≤ 1 * ‖b r‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hT_card) (sq_nonneg _)
          _ = ‖b r‖ ^ 2 := one_mul _
      have hright : ∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j), ‖B.seq (p j.succ)‖ ^ 2 ≤
          ∑ r : Fin R, ‖b r‖ ^ 2 := by
        have hpt : ∀ j : Fin k, ‖B.seq (p j.succ)‖ ^ 2 =
            ∑ r : Fin R, if inBlock r j.succ then ‖B.seq (p j.succ)‖ ^ 2 else 0 := by
          intro j
          by_cases hex : ∃ r : Fin R, inBlock r j.succ
          · rcases hex with ⟨r₀, hr₀⟩
            rw [Finset.sum_eq_single r₀]
            · rw [if_pos hr₀]
            · intro r _ hne
              rw [if_neg]; rintro ⟨h1, h2⟩
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have := hM.monotone (show r.val + 1 ≤ r₀.val by omega); linarith [hr₀.1]
              · have := hM.monotone (show r₀.val + 1 ≤ r.val by omega); linarith [hr₀.2]
            · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
          · push Not at hex
            rw [hB_out _ hex, norm_zero, sq, mul_zero]
            exact (Finset.sum_eq_zero fun r _ => if_neg (hex r)).symm
        rw [Finset.sum_congr rfl fun j _ => hpt j]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun r _ => ?_
        let T := (Finset.univ.filter (fun j : Fin k => ¬ isSame j)).filter (fun j => inBlock r j.succ)
        have hT_card : T.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          have h1 := Finset.mem_filter.mp hj₁
          have h2 := Finset.mem_filter.mp hj₂
          have hns1 := (Finset.mem_filter.mp h1.1).2
          have hns2 := (Finset.mem_filter.mp h2.1).2
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : j₁.succ ≤ j₂.castSucc := by simp [Fin.le_iff_val_le_val]; omega
            have hin : inBlock r j₂.castSucc :=
              ⟨lt_of_lt_of_le h1.2.1 (hp.monotone hle), (hp (Fin.castSucc_lt_succ (i := j₂))).le.trans h2.2.2⟩
            exact hns2 ⟨r, hin, h2.2⟩
          · have hle : j₂.succ ≤ j₁.castSucc := by simp [Fin.le_iff_val_le_val]; omega
            have hin : inBlock r j₁.castSucc :=
              ⟨lt_of_lt_of_le h2.2.1 (hp.monotone hle), (hp (Fin.castSucc_lt_succ (i := j₁))).le.trans h1.2.2⟩
            exact hns1 ⟨r, hin, h1.2⟩
        have hsumT : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ isSame j),
              (if inBlock r j.succ then ‖B.seq (p j.succ)‖ ^ 2 else 0) =
            ∑ j ∈ T, ‖B.seq (p j.succ)‖ ^ 2 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hsumT]
        have hbound : ∀ j ∈ T, ‖B.seq (p j.succ)‖ ^ 2 ≤ ‖b r‖ ^ 2 := by
          intro j hj
          have hin := (Finset.mem_filter.mp hj).2
          rw [hB_in r _ hin.1 hin.2]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_seq_le (b r) _) 2
        calc ∑ j ∈ T, ‖B.seq (p j.succ)‖ ^ 2
            ≤ ∑ _j ∈ T, ‖b r‖ ^ 2 := Finset.sum_le_sum hbound
          _ = (T.card : ℝ) * ‖b r‖ ^ 2 := by simp
          _ ≤ 1 * ‖b r‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hT_card) (sq_nonneg _)
          _ = ‖b r‖ ^ 2 := one_mul _
      calc ∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j),
              ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2
          ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j),
              (2 * ‖B.seq (p j.succ)‖ ^ 2 + 2 * ‖B.seq (p j.castSucc)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => h2sq j
        _ = 2 * (∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j), ‖B.seq (p j.succ)‖ ^ 2) +
            2 * (∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j), ‖B.seq (p j.castSucc)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * ∑ r : Fin R, ‖b r‖ ^ 2 := by linarith
    -- Combine same-block + cross-block!
    unfold jSumSq
    have hsplit_all : ∑ j : Fin k, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 =
        (∑ j ∈ Finset.univ.filter isSame, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j => ¬ isSame j), ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ isSame _).symm
    change ‖B.seq (p 0)‖ ^ 2 + ∑ j : Fin k, ‖B.seq (p j.succ) - B.seq (p j.castSucc)‖ ^ 2 ≤ _
    rw [hsplit_all]
    linarith
  calc ‖∑ r : Fin R, b r‖ ^ 2
      ≤ (Real.sqrt (5 * ∑ r : Fin R, ‖b r‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 5 * ∑ r : Fin R, ‖b r‖ ^ 2 := Real.sq_sqrt hnonneg

/-- Shrinking FDD theorem: for every `f : StrongDual ℝ (ZSpace Xsub)`,
    `f.comp (QZ Xsub N) → f` in operator norm! -/
theorem tendsto_dual_QZ [CompleteSpace X] (hmono : Monotone Xsub)
    (f : StrongDual ℝ (ZSpace Xsub)) :
    Tendsto (fun N => f.comp (QZ Xsub N)) atTop (nhds f) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  -- For any `M`, find `M' > M` and `b : ZSpace Xsub` supported on `(M, M']` with `‖b‖ ≤ 4`, `f b ≥ ε / 2`.
  have hstep : ∀ M : ℕ, ∃ (M' : ℕ) (b : ZSpace Xsub), M < M' ∧
      (∀ n : ℕ, ¬ (M < n ∧ n ≤ M') → b.val.seq n = 0) ∧ ‖b‖ ≤ 4 ∧ ε / 2 ≤ f b := by
    intro M
    rcases hbad (M + 1) with ⟨N, hNM, hdist⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist
    -- Since `‖f - f ∘ QZ N‖ ≥ ε`, pick `z ∈ ZSpace Xsub` with `‖z‖ ≤ 1` and `|(f - f ∘ QZ N) z| > 3ε/4`.
    have hex_z : ∃ z : ZSpace Xsub, ‖z‖ ≤ 1 ∧ 3 * ε / 4 < |(f - f.comp (QZ Xsub N)) z| := by
      by_contra hno
      push Not at hno
      have hle : ‖f - f.comp (QZ Xsub N)‖ ≤ 3 * ε / 4 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun z => ?_)
        by_cases hz : z = 0
        · subst hz; simp
        · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          have hu : ‖(‖z‖⁻¹ : ℝ) • z‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
          have h1 := hno ((‖z‖⁻¹ : ℝ) • z) hu
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
          simpa [Real.norm_eq_abs, mul_comm] using h2
      linarith
    rcases hex_z with ⟨z, hz1, hzval⟩
    let w : ZSpace Xsub := z - QZ Xsub N z
    have hw_val : 3 * ε / 4 < |f w| := by simpa [w, map_sub] using hzval
    -- Since `QZ K w → w`, choose `M' > N` (hence `> M`) with `|f (QZ M' w) - f w| < ε / 4`.
    have hlim : Tendsto (fun K => f (QZ Xsub K w)) atTop (nhds (f w)) :=
      (f.continuous.tendsto w).comp (tendsto_QZ hmono w)
    rcases Metric.tendsto_atTop.mp hlim (ε / 4) (by linarith) with ⟨K₀, hK₀⟩
    let M' := max (N + 1) K₀
    let b₀ : ZSpace Xsub := QZ Xsub M' w
    have hfw_diff : |f b₀ - f w| < ε / 4 := by
      simpa [Real.dist_eq, b₀] using hK₀ M' (le_max_right _ _)
    have hfb₀ : ε / 2 ≤ |f b₀| := by
      have htri : |f w| ≤ |f b₀| + |f b₀ - f w| := by
        have := abs_add_le (f b₀) (f w - f b₀)
        rw [add_sub_cancel, abs_sub_comm] at this
        exact this
      linarith
    -- Flip sign if needed so `f b ≥ ε / 2`.
    let sgn : ℝ := if 0 ≤ f b₀ then 1 else -1
    let b : ZSpace Xsub := sgn • b₀
    have hfb : ε / 2 ≤ f b := by
      dsimp only [b, sgn]
      split_ifs with hpos
      · simp only [one_smul]; rwa [abs_of_nonneg hpos] at hfb₀
      · simp only [neg_smul, one_smul, map_neg]
        rw [abs_of_neg (not_le.mp hpos)] at hfb₀; exact hfb₀
    have hb_norm : ‖b‖ ≤ 4 := by
      have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hbn : ‖b‖ = ‖b₀‖ := by
        dsimp only [b]; rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
      rw [hbn]
      have h1 : ‖b₀‖ ≤ Real.sqrt 2 * ‖w‖ := norm_QRaw_le M' w.val
      have h2 : ‖w‖ ≤ ‖z‖ + ‖QZ Xsub N z‖ := norm_sub_le _ _
      have h3 : ‖QZ Xsub N z‖ ≤ Real.sqrt 2 * ‖z‖ := norm_QRaw_le N z.val
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hsq2_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      nlinarith [norm_nonneg w, norm_nonneg z, norm_nonneg (QZ Xsub N z)]
    have hb_supp : ∀ n : ℕ, ¬ (M < n ∧ n ≤ M') → b.val.seq n = 0 := by
      intro n hn
      change sgn • (if n ≤ M' then z.val.seq n - (if n ≤ N then z.val.seq n else 0) else 0) = 0
      by_cases h1 : n ≤ M'
      · have hleM : n ≤ M := by omega
        have hleN : n ≤ N := by omega
        simp [h1, hleN]
      · simp [h1]
    exact ⟨M', b, by omega, hb_supp, hb_norm, hfb⟩
  -- Inductively build `M 0 < M 1 < ...` and `b 0, b 1, ...`!
  let build : ℕ → Σ' (_M : ℕ), ZSpace Xsub := Nat.rec
    ⟨0, 0⟩
    (fun _ prev =>
      let h := hstep prev.1
      ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩)
  let Mseq : ℕ → ℕ := fun r => (build r).1
  let bseq : ℕ → ZSpace Xsub := fun r => (build (r + 1)).2
  have hM_strict : StrictMono Mseq :=
    strictMono_nat_of_lt_succ fun r =>
      (Classical.choose_spec (Classical.choose_spec (hstep (build r).1))).1
  have hb_prop : ∀ r : ℕ,
      (∀ n : ℕ, ¬ (Mseq r < n ∧ n ≤ Mseq (r + 1)) → (bseq r).val.seq n = 0) ∧
      ‖bseq r‖ ≤ 4 ∧ ε / 2 ≤ f (bseq r) := fun r =>
    (Classical.choose_spec (Classical.choose_spec (hstep (build r).1))).2
  -- Choose large `R` so `R * (ε / 2) > ‖f‖ * √(80 * R)`!
  obtain ⟨R, hR⟩ := exists_nat_gt (320 * ‖f‖ ^ 2 / ε ^ 2 + 1)
  let sumB : ZSpace Xsub := ∑ r : Fin R, bseq r.val
  have hnorm_sq : ‖sumB‖ ^ 2 ≤ 80 * (R : ℝ) := by
    have hcoe : sumB.val = ∑ r : Fin R, (bseq r.val).val := ZSpace.val_sum _ _
    change ‖sumB.val‖ ^ 2 ≤ _
    rw [hcoe]
    have h1 := norm_sum_disjoint_blocks_sq Mseq hM_strict (fun r : Fin R => (bseq r.val).val)
      (fun r n hn => (hb_prop r.val).1 n hn)
    have h2 : ∑ r : Fin R, ‖(bseq r.val).val‖ ^ 2 ≤ 16 * (R : ℝ) := by
      calc ∑ r : Fin R, ‖(bseq r.val).val‖ ^ 2
          ≤ ∑ _r : Fin R, (16 : ℝ) := Finset.sum_le_sum fun r _ => by
            have : ‖(bseq r.val).val‖ ≤ 4 := (hb_prop r.val).2.1
            nlinarith [norm_nonneg (bseq r.val).val]
        _ = 16 * (R : ℝ) := by simp; ring
    linarith
  have hval_ge : (R : ℝ) * (ε / 2) ≤ f sumB := by
    rw [map_sum]
    calc (R : ℝ) * (ε / 2) = ∑ _r : Fin R, (ε / 2) := by simp
      _ ≤ ∑ r : Fin R, f (bseq r.val) := Finset.sum_le_sum fun r _ => (hb_prop r.val).2.2
  have hval_le : f sumB ≤ ‖f‖ * ‖sumB‖ := (le_abs_self _).trans (f.le_opNorm sumB)
  have hsq : ((R : ℝ) * (ε / 2)) ^ 2 ≤ (‖f‖ * ‖sumB‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hval_ge.trans hval_le) 2
  have hsq2 : (‖f‖ * ‖sumB‖) ^ 2 ≤ ‖f‖ ^ 2 * (80 * (R : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 320 * ‖f‖ ^ 2 / ε ^ 2 := by positivity
    linarith
  have hlt : 320 * ‖f‖ ^ 2 / ε ^ 2 < (R : ℝ) := by linarith
  have hlt2 : 320 * ‖f‖ ^ 2 < (R : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt
  nlinarith

/-!
### Section 6: Explicit linear homeomorphism `bidualEquiv : WInf Xsub ≃L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))`
-/

/-- Coordinate projection `coordMap n : ZSpace Xsub →L[ℝ] Xsub n` (`‖coordMap n‖ ≤ 1`). -/
def coordMap [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) (n : ℕ) :
    ZSpace Xsub →L[ℝ] Xsub n :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨z.val.seq n, z.val.mem_sub n⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by rw [one_mul]; exact norm_seq_le z.val n)

omit [NormedSpace ℝ X] in
/-- Standalone James norm bound for a single-coordinate impulse `n ↦ if n = k then v else 0`. -/
lemma jSeminorm_single_le (k : ℕ) (v : X) (pk : IncTuple) :
    jSeminorm (fun n => if n = k then v else 0) pk ≤ Real.sqrt 2 * ‖v‖ := by
  rcases pk with ⟨m, ⟨p, hp⟩⟩
  unfold jSeminorm
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  unfold jSumSq
  dsimp only
  by_cases hex : ∃ i : Fin (m + 1), p i = k
  · rcases hex with ⟨i₀, hi₀⟩
    have huniq : ∀ i : Fin (m + 1), p i = k → i = i₀ := fun i hi => hp.injective (hi.trans hi₀.symm)
    by_cases hi0 : i₀ = 0
    · subst hi0
      have h0 : ‖if p 0 = k then v else 0‖ ^ 2 = ‖v‖ ^ 2 := by rw [if_pos hi₀]
      have hsum_le : ∑ j : Fin m,
            ‖(if p j.succ = k then v else 0) - (if p j.castSucc = k then v else 0)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        cases m with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_succ]
          have hrest : ∑ j : Fin m,
                ‖(if p j.succ.succ = k then v else 0) -
                  (if p j.succ.castSucc = k then v else 0)‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h1 : p j.succ.succ ≠ k := fun h => absurd (huniq _ h) (Fin.succ_ne_zero _)
            have h2 : p j.succ.castSucc ≠ k := fun h => by
              have := huniq _ h; exact absurd (congrArg Fin.val this) (by simp)
            rw [if_neg h1, if_neg h2, sub_self, norm_zero, zero_pow (by norm_num)]
          rw [hrest, add_zero]
          have h1 : p (0 : Fin (m + 1)).succ ≠ k := fun h => absurd (huniq _ h) (Fin.succ_ne_zero _)
          have h2 : p (0 : Fin (m + 1)).castSucc = k := hi₀
          rw [if_neg h1, if_pos h2, zero_sub, norm_neg]
      rw [h0]; linarith
    · have h0z : (if p 0 = k then v else 0) = 0 := if_neg (fun h => hi0 (huniq 0 h).symm)
      rw [h0z, norm_zero, zero_pow (by norm_num), zero_add]
      let T : Finset (Fin m) := Finset.univ.filter (fun j => j.succ = i₀ ∨ j.castSucc = i₀)
      have hsumT : ∑ j : Fin m,
            ‖(if p j.succ = k then v else 0) - (if p j.castSucc = k then v else 0)‖ ^ 2 =
          ∑ j ∈ T, ‖(if p j.succ = k then v else 0) - (if p j.castSucc = k then v else 0)‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
        rw [if_neg (fun h => hj.1 (huniq _ h)), if_neg (fun h => hj.2 (huniq _ h)),
          sub_self, norm_zero, zero_pow (by norm_num)]
      rw [hsumT]
      have hterm : ∀ j ∈ T,
          ‖(if p j.succ = k then v else 0) - (if p j.castSucc = k then v else 0)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        intro j _
        by_cases h1 : p j.succ = k
        · have h2 : p j.castSucc ≠ k := fun h2 =>
            (Fin.castSucc_lt_succ (i := j)).ne (hp.injective (h2.trans h1.symm))
          rw [if_pos h1, if_neg h2, sub_zero]
        · by_cases h2 : p j.castSucc = k
          · rw [if_neg h1, if_pos h2, zero_sub, norm_neg]
          · rw [if_neg h1, if_neg h2, sub_self, norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
      have hcard : T.card ≤ 2 := by
        have hsub : T ⊆ (Finset.univ.filter (fun j : Fin m => j.succ = i₀)) ∪
            (Finset.univ.filter (fun j : Fin m => j.castSucc = i₀)) := by
          intro j hj; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_union]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
        have hc1 : (Finset.univ.filter (fun j : Fin m => j.succ = i₀)).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          exact Fin.succ_injective m ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have hc2 : (Finset.univ.filter (fun j : Fin m => j.castSucc = i₀)).card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          exact Fin.castSucc_injective m ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      calc ∑ j ∈ T, _ ≤ ∑ _j ∈ T, ‖v‖ ^ 2 := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) * ‖v‖ ^ 2 := by simp
        _ ≤ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  · push Not at hex
    rw [if_neg (hex 0), norm_zero, zero_pow (by norm_num), zero_add]
    rw [Finset.sum_eq_zero fun j _ => by
      rw [if_neg (hex j.succ), if_neg (hex j.castSucc), sub_self, norm_zero, zero_pow (by norm_num)]]
    positivity

/-- Single-coordinate embedding `embedMap k : Xsub k →L[ℝ] ZSpace Xsub` (`‖embedMap k‖ ≤ √2`). -/
def embedMap [CompleteSpace X] (Xsub : ℕ → Submodule ℝ X) (k : ℕ) :
    Xsub k →L[ℝ] ZSpace Xsub :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ZSpace.ofTendstoZero
          ⟨fun n => if n = k then v.1 else 0,
           fun n => by
             by_cases h : n = k
             · subst h; simp [v.2]
             · simp [h],
           ⟨Real.sqrt 2 * ‖v.1‖, by rintro _ ⟨pk, rfl⟩; exact jSeminorm_single_le k v.1 pk⟩⟩
          (tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => if_neg (by omega))
      map_add' := fun u v => ZSpace.ext (WInf.ext fun n => by
        change (if n = k then u.1 + v.1 else 0) =
          (if n = k then u.1 else 0) + (if n = k then v.1 else 0)
        split_ifs <;> simp)
      map_smul' := fun c v => ZSpace.ext (WInf.ext fun n => by
        change (if n = k then c • v.1 else 0) = c • (if n = k then v.1 else 0)
        split_ifs <;> simp) }
    (Real.sqrt 2) (fun v => norm_le_of_forall _ (by positivity) (jSeminorm_single_le k v.1))

lemma QZ_eq_sum_embed_coord [CompleteSpace X] (N : ℕ) (z : ZSpace Xsub) :
    QZ Xsub N z = ∑ k ∈ Finset.range (N + 1), embedMap Xsub k (coordMap Xsub k z) := by
  apply ZSpace.ext; apply WInf.ext; intro n
  have hcoe : (∑ k ∈ Finset.range (N + 1), embedMap Xsub k (coordMap Xsub k z)).val =
      ∑ k ∈ Finset.range (N + 1), (embedMap Xsub k (coordMap Xsub k z)).val :=
    ZSpace.val_sum _ _
  change (QRaw N z.val).seq n = (∑ k ∈ Finset.range (N + 1), embedMap Xsub k (coordMap Xsub k z)).val.seq n
  rw [hcoe]
  have hsum : (∑ k ∈ Finset.range (N + 1), (embedMap Xsub k (coordMap Xsub k z)).val).seq n =
      ∑ k ∈ Finset.range (N + 1), if n = k then z.val.seq k else 0 := by
    induction (Finset.range (N + 1)) using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, add_seq, ih]; rfl
  rw [hsum]
  dsimp only [QRaw]
  by_cases hn : n ≤ N
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp
    · intro k _ hne; exact if_neg hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hn]
    exact (Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_range] at hk; omega)).symm

/-- Forward map `toBidual : WInf Xsub →L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))`. -/
lemma cauchySeq_eval_QMap [CompleteSpace X] (hmono : Monotone Xsub) (a : WInf Xsub)
    (f : StrongDual ℝ (ZSpace Xsub)) :
    CauchySeq (fun N => f (QMap Xsub N a)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht := Metric.tendsto_atTop.mp (tendsto_dual_QZ hmono f) (ε / (Real.sqrt 2 * (‖a‖ + 1))) (by positivity)
  rcases ht with ⟨K, hK⟩
  refine ⟨K, fun M hM N hN => ?_⟩
  wlog hle : M ≤ N generalizing M N
  · rw [dist_comm]; exact this N hN M hM (le_of_not_ge hle)
  rw [Real.dist_eq, abs_sub_comm]
  have heq : f (QMap Xsub N a) - f (QMap Xsub M a) =
      (f - f.comp (QZ Xsub M)) (QMap Xsub N a) := by
    simp [QZ_QMap_of_le hle]
  rw [heq]
  have h1 : |(f - f.comp (QZ Xsub M)) (QMap Xsub N a)| ≤
      ‖f - f.comp (QZ Xsub M)‖ * ‖QMap Xsub N a‖ := (f - f.comp (QZ Xsub M)).le_opNorm _
  have h2 : ‖f - f.comp (QZ Xsub M)‖ < ε / (Real.sqrt 2 * (‖a‖ + 1)) := by
    simpa [dist_eq_norm, norm_sub_rev] using hK M hM
  have h3 : ‖QMap Xsub N a‖ ≤ Real.sqrt 2 * ‖a‖ := norm_QRaw_le N a
  have h4 : ‖f - f.comp (QZ Xsub M)‖ * ‖QMap Xsub N a‖ ≤
      ‖f - f.comp (QZ Xsub M)‖ * (Real.sqrt 2 * (‖a‖ + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [Real.sqrt_nonneg 2]
  have h5 : ‖f - f.comp (QZ Xsub M)‖ * (Real.sqrt 2 * (‖a‖ + 1)) < ε :=
    (lt_div_iff₀ (by positivity)).mp h2
  linarith

def toBidualFun [CompleteSpace X] (hmono : Monotone Xsub) (a : WInf Xsub)
    (f : StrongDual ℝ (ZSpace Xsub)) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_eval_QMap hmono a f))

lemma tendsto_toBidualFun [CompleteSpace X] (hmono : Monotone Xsub) (a : WInf Xsub)
    (f : StrongDual ℝ (ZSpace Xsub)) :
    Tendsto (fun N => f (QMap Xsub N a)) atTop (nhds (toBidualFun hmono a f)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_eval_QMap hmono a f))

def toBidualDual [CompleteSpace X] (hmono : Monotone Xsub) (a : WInf Xsub) :
    StrongDual ℝ (StrongDual ℝ (ZSpace Xsub)) :=
  LinearMap.mkContinuous
    { toFun := toBidualFun hmono a
      map_add' := fun f g =>
        tendsto_nhds_unique (tendsto_toBidualFun hmono a (f + g))
          ((tendsto_toBidualFun hmono a f).add (tendsto_toBidualFun hmono a g))
      map_smul' := fun c f =>
        tendsto_nhds_unique (tendsto_toBidualFun hmono a (c • f))
          ((tendsto_toBidualFun hmono a f).const_mul c) }
    (Real.sqrt 2 * ‖a‖) (fun f => by
      refine le_of_tendsto (tendsto_toBidualFun hmono a f).norm (Eventually.of_forall fun N => ?_)
      calc ‖f (QMap Xsub N a)‖ ≤ ‖f‖ * ‖QMap Xsub N a‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (Real.sqrt 2 * ‖a‖) := mul_le_mul_of_nonneg_left (norm_QRaw_le N a) (norm_nonneg f)
        _ = Real.sqrt 2 * ‖a‖ * ‖f‖ := by ring)

def toBidual [CompleteSpace X] (hmono : Monotone Xsub) :
    WInf Xsub →L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub)) :=
  LinearMap.mkContinuous
    { toFun := toBidualDual hmono
      map_add' := fun a b => by
        ext f
        refine tendsto_nhds_unique (tendsto_toBidualFun hmono (a + b) f) ?_
        have h := (tendsto_toBidualFun hmono a f).add (tendsto_toBidualFun hmono b f)
        exact h.congr (fun N => by simp only [map_add])
      map_smul' := fun c a => by
        ext f
        refine tendsto_nhds_unique (tendsto_toBidualFun hmono (c • a) f) ?_
        have h := (tendsto_toBidualFun hmono a f).const_mul c
        exact h.congr (fun N => by simp only [map_smul, smul_eq_mul]) }
    (Real.sqrt 2) (fun a => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
      refine le_of_tendsto (tendsto_toBidualFun hmono a f).norm (Eventually.of_forall fun N => ?_)
      calc ‖f (QMap Xsub N a)‖ ≤ ‖f‖ * ‖QMap Xsub N a‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (Real.sqrt 2 * ‖a‖) := mul_le_mul_of_nonneg_left (norm_QRaw_le N a) (norm_nonneg f)
        _ = Real.sqrt 2 * ‖a‖ * ‖f‖ := by ring)

lemma toBidual_coe_Z [CompleteSpace X] (hmono : Monotone Xsub) (z : ZSpace Xsub) :
    toBidual hmono z.val = NormedSpace.inclusionInDoubleDual ℝ (ZSpace Xsub) z := by
  ext f
  have h1 : Tendsto (fun N => f (QMap Xsub N z.val)) atTop (nhds (toBidual hmono z.val f)) :=
    tendsto_toBidualFun hmono z.val f
  have h2 : Tendsto (fun N => f (QZ Xsub N z)) atTop (nhds (f z)) :=
    (f.continuous.tendsto z).comp (tendsto_QZ hmono z)
  exact tendsto_nhds_unique h1 h2

/-- Finite-dimensional coordinate extraction for `u ∈ Z''` via `Module.finBasis`. -/
def extractCoord [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)]
    (u : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))) (n : ℕ) : Xsub n :=
  let b := Module.finBasis ℝ (Xsub n)
  ∑ i, u ((b.coord i).toContinuousLinearMap.comp (coordMap Xsub n)) • b i

lemma extractCoord_pairing [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)]
    (u : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))) (n : ℕ) (φ : StrongDual ℝ (Xsub n)) :
    φ (extractCoord u n) = u (φ.comp (coordMap Xsub n)) := by
  unfold extractCoord
  set b := Module.finBasis ℝ (Xsub n)
  let cCLM : Fin (Module.finrank ℝ (Xsub n)) → StrongDual ℝ (Xsub n) := fun i =>
    (b.coord i).toContinuousLinearMap
  have hdecomp : φ = ∑ i, φ (b i) • cCLM i := by
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hv : v = ∑ i, b.coord i v • b i := (b.sum_repr v).symm
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    change b.coord i v * φ (b i) = φ (b i) * b.coord i v
    ring
  rw [map_sum]
  have h1 : ∑ i, φ (u ((cCLM i).comp (coordMap Xsub n)) • b i) =
      u (∑ i, φ (b i) • (cCLM i).comp (coordMap Xsub n)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1]
  congr 1
  ext z
  conv_rhs => rw [hdecomp]
  simp [ContinuousLinearMap.comp_apply]

/-- Standalone James norm bound for the coordinate-extracted sequence of `u ∈ Z''`. -/
lemma jSeminorm_fromBidual_le [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)]
    (u : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))) (pk : IncTuple) :
    jSeminorm (fun n => (extractCoord u n).1) pk ≤ Real.sqrt 2 * ‖u‖ := by
  rcases pk with ⟨k, ⟨p, hp⟩⟩
  let N := p (Fin.last k)
  let zN : ZSpace Xsub := ∑ r ∈ Finset.range (N + 1), embedMap Xsub r (extractCoord u r)
  have hpair : ∀ f : StrongDual ℝ (ZSpace Xsub), f zN = u (f.comp (QZ Xsub N)) := by
    intro f
    have hfQZ : f.comp (QZ Xsub N) =
        ∑ r ∈ Finset.range (N + 1), (f.comp (embedMap Xsub r)).comp (coordMap Xsub r) := by
      ext z
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
      rw [QZ_eq_sum_embed_coord N z, map_sum]
    rw [hfQZ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => extractCoord_pairing u r (f.comp (embedMap Xsub r))
  have hzN_norm : ‖zN‖ ≤ Real.sqrt 2 * ‖u‖ := by
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ : ZSpace Xsub →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))).norm_map zN]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
    change ‖f zN‖ ≤ _
    rw [hpair f]
    calc ‖u (f.comp (QZ Xsub N))‖
        ≤ ‖u‖ * ‖f.comp (QZ Xsub N)‖ := u.le_opNorm _
      _ ≤ ‖u‖ * (‖f‖ * ‖QZ Xsub N‖) := mul_le_mul_of_nonneg_left (f.opNorm_comp_le _) (norm_nonneg u)
      _ ≤ ‖u‖ * (‖f‖ * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_QZ_le N) (norm_nonneg f)) (norm_nonneg u)
      _ = Real.sqrt 2 * ‖u‖ * ‖f‖ := by ring
  have hagree : ∀ i : Fin (k + 1), zN.val.seq (p i) = (extractCoord u (p i)).1 := by
    intro i
    have hle : p i ≤ N := hp.monotone (Fin.le_last i)
    have hcoe : zN.val = ∑ r ∈ Finset.range (N + 1), (embedMap Xsub r (extractCoord u r)).val :=
      ZSpace.val_sum _ _
    rw [hcoe]
    have hsum : (∑ r ∈ Finset.range (N + 1), (embedMap Xsub r (extractCoord u r)).val).seq (p i) =
        ∑ r ∈ Finset.range (N + 1), if p i = r then (extractCoord u r).1 else 0 := by
      induction (Finset.range (N + 1)) using Finset.cons_induction with
      | empty => simp
      | cons r s hr ih => rw [Finset.sum_cons, Finset.sum_cons, add_seq, ih]; rfl
    rw [hsum, Finset.sum_eq_single (p i)]
    · simp
    · intro r _ hne; exact if_neg hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hjeq : jSeminorm (fun n => (extractCoord u n).1) ⟨k, ⟨p, hp⟩⟩ =
      jSeminorm zN.val.seq ⟨k, ⟨p, hp⟩⟩ := by
    unfold jSeminorm jSumSq; simp_rw [hagree]
  rw [hjeq]
  exact (jSeminorm_le_norm zN.val ⟨k, ⟨p, hp⟩⟩).trans hzN_norm

/-- Inverse map `fromBidualRaw : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub)) → WInf Xsub`. -/
def fromBidualRaw [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)]
    (u : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))) : WInf Xsub where
  seq n := (extractCoord u n).1
  mem_sub n := (extractCoord u n).2
  bdd := ⟨Real.sqrt 2 * ‖u‖, by rintro _ ⟨pk, rfl⟩; exact jSeminorm_fromBidual_le u pk⟩

/-- Explicit continuous linear equivalence `WInf Xsub ≃L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub))`. -/
def bidualEquiv [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)] (hmono : Monotone Xsub) :
    WInf Xsub ≃L[ℝ] StrongDual ℝ (StrongDual ℝ (ZSpace Xsub)) where
  toLinearMap := (toBidual hmono).toLinearMap
  invFun := fromBidualRaw
  left_inv := by
    intro a
    apply WInf.ext; intro n
    have hphi : ∀ φ : StrongDual ℝ (Xsub n),
        φ (extractCoord (toBidual hmono a) n) = φ ⟨a.seq n, a.mem_sub n⟩ := by
      intro φ
      rw [extractCoord_pairing]
      have h1 := tendsto_toBidualFun hmono a (φ.comp (coordMap Xsub n))
      have h2 : Tendsto (fun N => (φ.comp (coordMap Xsub n)) (QMap Xsub N a)) atTop
          (nhds (φ ⟨a.seq n, a.mem_sub n⟩)) := by
        refine tendsto_atTop_of_eventually_const (i₀ := n) (fun N hN => ?_)
        rw [ContinuousLinearMap.comp_apply]
        congr 1; apply Subtype.ext
        change (QRaw N a).seq n = a.seq n
        dsimp [QRaw]; rw [if_pos hN]
      exact tendsto_nhds_unique h1 h2
    have heq : extractCoord (toBidual hmono a) n = ⟨a.seq n, a.mem_sub n⟩ := by
      let b := Module.finBasis ℝ (Xsub n)
      rw [← b.sum_repr (extractCoord (toBidual hmono a) n), ← b.sum_repr ⟨a.seq n, a.mem_sub n⟩]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact hphi (b.coord i).toContinuousLinearMap
    exact congrArg Subtype.val heq
  right_inv := by
    intro u
    ext f
    have h1 := tendsto_toBidualFun hmono (fromBidualRaw u) f
    have hpair : ∀ N : ℕ, f (QMap Xsub N (fromBidualRaw u)) = u (f.comp (QZ Xsub N)) := by
      intro N
      have hQ : QMap Xsub N (fromBidualRaw u) =
          ∑ r ∈ Finset.range (N + 1), embedMap Xsub r (extractCoord u r) := by
        apply ZSpace.ext; apply WInf.ext; intro n
        have hcoe : (∑ r ∈ Finset.range (N + 1), embedMap Xsub r (extractCoord u r)).val =
            ∑ r ∈ Finset.range (N + 1), (embedMap Xsub r (extractCoord u r)).val :=
          ZSpace.val_sum _ _
        change (QRaw N (fromBidualRaw u)).seq n = _
        rw [hcoe]
        have hsum : (∑ r ∈ Finset.range (N + 1), (embedMap Xsub r (extractCoord u r)).val).seq n =
            ∑ r ∈ Finset.range (N + 1), if n = r then (extractCoord u r).1 else 0 := by
          induction (Finset.range (N + 1)) using Finset.cons_induction with
          | empty => simp
          | cons r s hr ih => rw [Finset.sum_cons, Finset.sum_cons, add_seq, ih]; rfl
        rw [hsum]
        dsimp only [QRaw, fromBidualRaw]
        by_cases hn : n ≤ N
        · rw [if_pos hn, Finset.sum_eq_single n]
          · simp
          · intro r _ hne; exact if_neg hne.symm
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [if_neg hn]
          exact (Finset.sum_eq_zero fun r hr => if_neg (by rw [Finset.mem_range] at hr; omega)).symm
      rw [hQ, map_sum]
      have hfQZ : f.comp (QZ Xsub N) =
          ∑ r ∈ Finset.range (N + 1), (f.comp (embedMap Xsub r)).comp (coordMap Xsub r) := by
        ext z
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
        rw [QZ_eq_sum_embed_coord N z, map_sum]
      rw [hfQZ, map_sum]
      refine Finset.sum_congr rfl fun r _ => extractCoord_pairing u r (f.comp (embedMap Xsub r))
    have h2 : Tendsto (fun N => f (QMap Xsub N (fromBidualRaw u))) atTop (nhds (u f)) := by
      simp_rw [hpair]
      exact (u.continuous.tendsto f).comp (tendsto_dual_QZ hmono f)
    exact tendsto_nhds_unique h1 h2
  continuous_toFun := (toBidual hmono).continuous
  continuous_invFun := by
    let invCLM : StrongDual ℝ (StrongDual ℝ (ZSpace Xsub)) →L[ℝ] WInf Xsub :=
      LinearMap.mkContinuous
        { toFun := fromBidualRaw
          map_add' := fun u v => by
            apply WInf.ext; intro n; dsimp [fromBidualRaw, extractCoord]
            simp_rw [add_apply, add_smul]
            rw [Finset.sum_add_distrib]; rfl
          map_smul' := fun c u => by
            apply WInf.ext; intro n; dsimp [fromBidualRaw, extractCoord]
            simp_rw [smul_apply, smul_eq_mul, mul_smul]
            rw [← Finset.smul_sum]; rfl }
        (Real.sqrt 2) (fun u => norm_le_of_forall (fromBidualRaw u) (by positivity)
          (jSeminorm_fromBidual_le u))
    exact invCLM.continuous

lemma bidualEquiv_coe_Z [CompleteSpace X] [∀ n, FiniteDimensional ℝ (Xsub n)]
    (hmono : Monotone Xsub) (z : ZSpace Xsub) :
    bidualEquiv hmono z.val = NormedSpace.inclusionInDoubleDual ℝ (ZSpace Xsub) z :=
  toBidual_coe_Z hmono z

/-!
### Section 7: Explicit finite-dimensional factorization `PMap hmono N = (inclN hmono N).comp (projN N)`
-/

/-- Finite-dimensional tuple space `∀ k : Fin (N + 1), Xsub k`. -/
abbrev FinTuple (Xsub : ℕ → Submodule ℝ X) (N : ℕ) := ∀ k : Fin (N + 1), Xsub k

/-- Continuous projection `projN N : WInf Xsub →L[ℝ] FinTuple Xsub N`. -/
def projN (Xsub : ℕ → Submodule ℝ X) (N : ℕ) : WInf Xsub →L[ℝ] FinTuple Xsub N :=
  LinearMap.mkContinuous
    { toFun := fun a k => ⟨a.seq k.val, a.mem_sub k.val⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg a)]
      intro k
      exact norm_seq_le a k.val)

/-- Continuous inclusion `inclN hmono N : FinTuple Xsub N →L[ℝ] WInf Xsub`. -/
def inclN [∀ n, FiniteDimensional ℝ (Xsub n)] (hmono : Monotone Xsub) (N : ℕ) :
    FinTuple Xsub N →L[ℝ] WInf Xsub :=
  let L : FinTuple Xsub N →ₗ[ℝ] WInf Xsub :=
    { toFun := fun v =>
        ⟨fun n => if h : n ≤ N then (v ⟨n, by omega⟩).1 else (v ⟨N, by omega⟩).1,
         fun n => by
           split_ifs with h
           · exact (v ⟨n, by omega⟩).2
           · exact hmono (by omega : N ≤ n) (v ⟨N, by omega⟩).2,
         by
           -- Bounded by `((N + 1) * 2 + 1) * ‖v‖` since the sequence is constant for `n ≥ N`.
           let B := (2 * (N + 1 : ℝ) + 1) * ‖v‖
           refine ⟨B, ?_⟩
           rintro _ ⟨⟨k, ⟨p, hp⟩⟩, rfl⟩
           let f : ℕ → X := fun n => if h : n ≤ N then (v ⟨n, by omega⟩).1 else (v ⟨N, by omega⟩).1
           have hf_le : ∀ n : ℕ, ‖f n‖ ≤ ‖v‖ := by
             intro n; dsimp only [f]
             split_ifs with h
             · exact norm_le_pi_norm v ⟨n, by omega⟩
             · exact norm_le_pi_norm v ⟨N, by omega⟩
           have hsum_le : jSumSq f ⟨k, ⟨p, hp⟩⟩ ≤ ((N + 1 : ℝ) * 4 + 1) * ‖v‖ ^ 2 := by
             unfold jSumSq
             let T := Finset.univ.filter (fun j : Fin k => p j.castSucc < N)
             have hsumT : ∑ j : Fin k, ‖f (p j.succ) - f (p j.castSucc)‖ ^ 2 =
                 ∑ j ∈ T, ‖f (p j.succ) - f (p j.castSucc)‖ ^ 2 := by
               symm
               refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
               simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
               have h1 : N < p j.succ := lt_of_le_of_lt hj (hp (Fin.castSucc_lt_succ (i := j)))
               have h2 : f (p j.succ) = (v ⟨N, by omega⟩).1 := by dsimp [f]; rw [dif_neg (by omega)]
               have h3 : f (p j.castSucc) = (v ⟨N, by omega⟩).1 := by
                 dsimp [f]
                 by_cases heq : p j.castSucc = N
                 · rw [dif_pos heq.le]
                   have hval : ∀ (m : ℕ) (hm : m < N + 1), m = N → (v ⟨m, hm⟩).1 = (v ⟨N, by omega⟩).1 := by
                     rintro m hm rfl; rfl
                   exact hval _ _ heq
                 · rw [dif_neg (by omega)]
               rw [h2, h3, sub_self, norm_zero, sq, mul_zero]
             rw [hsumT]
             have hTcard : T.card ≤ N := by
               have himg : (T.image (fun j : Fin k => p j.castSucc)).card ≤ (Finset.range N).card := by
                 refine Finset.card_le_card (fun m hm => ?_)
                 rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
                 exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
               rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.castSucc_injective k (hp.injective h)),
                 Finset.card_range] at himg
               exact himg
             have hterm : ∀ j ∈ T, ‖f (p j.succ) - f (p j.castSucc)‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
               intro j _
               have h1 : ‖f (p j.succ) - f (p j.castSucc)‖ ≤ 2 * ‖v‖ :=
                 (norm_sub_le _ _).trans (by linarith [hf_le (p j.succ), hf_le (p j.castSucc)])
               calc ‖f (p j.succ) - f (p j.castSucc)‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 :=
                     pow_le_pow_left₀ (norm_nonneg _) h1 2
                 _ = 4 * ‖v‖ ^ 2 := by ring
             have h0 : ‖f (p 0)‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf_le (p 0)) 2
             have hTs : ∑ j ∈ T, ‖f (p j.succ) - f (p j.castSucc)‖ ^ 2 ≤ (N : ℝ) * (4 * ‖v‖ ^ 2) := by
               calc ∑ j ∈ T, _ ≤ ∑ _j ∈ T, (4 * ‖v‖ ^ 2) := Finset.sum_le_sum hterm
                 _ = (T.card : ℝ) * (4 * ‖v‖ ^ 2) := by simp
                 _ ≤ (N : ℝ) * (4 * ‖v‖ ^ 2) :=
                     mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity)
             nlinarith [sq_nonneg ‖v‖]
           unfold jSeminorm
           refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
           have hBsq : ((N + 1 : ℝ) * 4 + 1) * ‖v‖ ^ 2 ≤ B ^ 2 := by
             dsimp only [B]
             nlinarith [sq_nonneg ‖v‖]
           exact hsum_le.trans hBsq⟩
      map_add' := fun u v => WInf.ext fun n => by dsimp; split_ifs <;> rfl
      map_smul' := fun c v => WInf.ext fun n => by dsimp; split_ifs <;> rfl }
  L.toContinuousLinearMap

lemma inclN_comp_projN [∀ n, FiniteDimensional ℝ (Xsub n)] (hmono : Monotone Xsub) (N : ℕ) :
    (inclN hmono N).comp (projN Xsub N) = PMap hmono N := by
  ext a
  apply WInf.ext; intro n
  change (if h : n ≤ N then a.seq n else a.seq N) = a.seq (min n N)
  split_ifs with h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]

end WInf

end James

end

end MO220190
end ModJamesSpace

section ModDisproof

/-!
# Clean-room disproof of `mo-220190` (`OMA.S_mo_220190.main`)

We specialize `OMA.S_mo_220190.main` to `𝕜 = ℝ`, `p = 1`, `X = MO220190.X`, `Y = ZSpace Xsub`,
construct `T : X →L[ℝ] Y` with a compact factorization `T'' = R ∘ S` through `ℓ¹(ℕ, ℝ)`,
and derive `1 = 0` from any compact factorization `T = A ∘ B` through `ℓ¹(ℕ, ℝ)` via
dominated convergence on finite-dimensional traces `LinearMap.trace ℝ (FinTuple Xsub N)`.
-/

open scoped BigOperators ENNReal
open Filter Topology

namespace MO220190

noncomputable section

abbrev L1Nat := ↥(lp (fun _ : ℕ => ℝ) 1)
abbrev W := WInf Xsub
abbrev Z := WInf.ZSpace Xsub

lemma norm_L1Nat_eq_tsum (c : L1Nat) : ‖c‖ = ∑' j : ℕ, |c j| := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h1 c]
  simp [Real.norm_eq_abs]

lemma summable_abs_L1Nat (c : L1Nat) : Summable (fun j : ℕ => |c j|) := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  have hm := (memℓp_gen_iff h1).mp c.2
  simpa [Real.norm_eq_abs] using hm

/-- Coordinate evaluation on `L1Nat`. -/
def evalNat (k : ℕ) : StrongDual ℝ L1Nat :=
  LinearMap.mkContinuous
    { toFun := fun c => c k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun c => by
      dsimp only; rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) c k)

/-- Standard unit vector in `L1Nat`. -/
def basisNat (k : ℕ) : L1Nat := lp.single 1 k 1

lemma norm_basisNat (k : ℕ) : ‖basisNat k‖ = 1 := by
  simp [basisNat, lp.norm_single]

lemma lp_single_nat_eq_smul (k : ℕ) (r : ℝ) :
    lp.single (E := fun _ : ℕ => ℝ) 1 k r = r • basisNat k := by
  ext j
  simp only [basisNat, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-!
### Section 1: Lifting `vecSeq` to `W`, compact `S : X'' →L[ℝ] ℓ¹`, bounded `R : ℓ¹ →L[ℝ] Z''`, and `T : X →L[ℝ] Z`
-/

def phiW : W →L[ℝ] X := WInf.phi Xsub
def bidualZ : W ≃L[ℝ] StrongDual ℝ (StrongDual ℝ Z) := WInf.bidualEquiv Xsub_mono

/-- Lift each `vecSeq j : X` to `zLift j : W` with `phiW (zLift j) = vecSeq j` and `‖zLift j‖ ≤ 2`. -/
def zLift (j : ℕ) : W :=
  Classical.choose (WInf.exists_lift_phi Xsub_mono dense_iUnion_Xsub (vecSeq j))

lemma phiW_zLift (j : ℕ) : phiW (zLift j) = vecSeq j :=
  (Classical.choose_spec (WInf.exists_lift_phi Xsub_mono dense_iUnion_Xsub (vecSeq j))).1

lemma norm_zLift_le_two (j : ℕ) : ‖zLift j‖ ≤ 2 := by
  have h1 : ‖zLift j‖ ≤ 2 * ‖vecSeq j‖ :=
    (Classical.choose_spec (WInf.exists_lift_phi Xsub_mono dense_iUnion_Xsub (vecSeq j))).2
  have h2 := norm_vecSeq_le_one j
  linarith

/-- Bidual weak `ℓ¹` bound: for every `u ∈ X''` and `s : Finset ℕ`, `∑ j ∈ s, |u (dualSeq j)| ≤ 6010000 * ‖u‖`. -/
lemma sum_abs_bidual_dualSeq_le (s : Finset ℕ) (u : StrongDual ℝ (StrongDual ℝ X)) :
    ∑ j ∈ s, |u (dualSeq j)| ≤ 6010000 * ‖u‖ := by
  let sgn : ℕ → ℝ := fun j => if 0 ≤ u (dualSeq j) then 1 else -1
  let F : StrongDual ℝ X := ∑ j ∈ s, sgn j • dualSeq j
  have hF_norm : ‖F‖ ≤ 6010000 := by
    refine ContinuousLinearMap.opNorm_le_bound F (by norm_num) (fun x => ?_)
    have hval : F x = ∑ j ∈ s, sgn j * dualSeq j x := by
      unfold F
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, hval]
    calc |∑ j ∈ s, sgn j * dualSeq j x|
        ≤ ∑ j ∈ s, |sgn j * dualSeq j x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ s, |dualSeq j x| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul]
          have hs : |sgn j| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [hs, one_mul]
      _ ≤ 6010000 * ‖x‖ := sum_abs_dualSeq_le s x
  have hsum_eq : ∑ j ∈ s, |u (dualSeq j)| = u F := by
    unfold F
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    dsimp only [sgn]
    split_ifs with hpos
    · rw [one_mul, abs_of_nonneg hpos]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hpos)]
  rw [hsum_eq]
  calc u F ≤ |u F| := le_abs_self _
    _ = ‖u F‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u‖ * ‖F‖ := u.le_opNorm F
    _ ≤ ‖u‖ * 6010000 := mul_le_mul_of_nonneg_left hF_norm (norm_nonneg u)
    _ = 6010000 * ‖u‖ := mul_comm _ _

lemma summable_abs_bidual_dualSeq (u : StrongDual ℝ (StrongDual ℝ X)) :
    Summable (fun j : ℕ => |u (dualSeq j)|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) (fun s => sum_abs_bidual_dualSeq_le s u)

lemma tsum_abs_bidual_dualSeq_le (u : StrongDual ℝ (StrongDual ℝ X)) :
    ∑' j : ℕ, |u (dualSeq j)| ≤ 6010000 * ‖u‖ :=
  (summable_abs_bidual_dualSeq u).tsum_le_of_sum_le (fun s => sum_abs_bidual_dualSeq_le s u)

/-- Operator `S : X'' →L[ℝ] ℓ¹` sending `u ↦ (alphaSeq j * u (dualSeq j))`. -/
def SOp : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] L1Nat :=
  LinearMap.mkContinuous
    { toFun := fun (u : StrongDual ℝ (StrongDual ℝ X)) =>
        (⟨fun j => alphaSeq j * u (dualSeq j), by
          show Memℓp (fun j => alphaSeq j * u (dualSeq j)) 1
          have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
          rw [memℓp_gen_iff h1]
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
            (summable_abs_bidual_dualSeq u)
          simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos (alphaSeq_pos j)]
          calc alphaSeq j * |u (dualSeq j)| ≤ 1 * |u (dualSeq j)| :=
                mul_le_mul_of_nonneg_right (alphaSeq_le_one j) (abs_nonneg _)
            _ = |u (dualSeq j)| := one_mul _⟩ : L1Nat)
      map_add' := fun u v => by
        ext j; change alphaSeq j * (u (dualSeq j) + v (dualSeq j)) =
          alphaSeq j * u (dualSeq j) + alphaSeq j * v (dualSeq j); ring
      map_smul' := fun c u => by
        ext j; change alphaSeq j * (c * u (dualSeq j)) =
          c * (alphaSeq j * u (dualSeq j)); ring }
    6010000 (fun u => by
      rw [norm_L1Nat_eq_tsum]
      have hsum : Summable (fun j : ℕ => |alphaSeq j * u (dualSeq j)|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
          (summable_abs_bidual_dualSeq u)
        rw [abs_mul, abs_of_pos (alphaSeq_pos j)]
        calc alphaSeq j * |u (dualSeq j)| ≤ 1 * |u (dualSeq j)| :=
              mul_le_mul_of_nonneg_right (alphaSeq_le_one j) (abs_nonneg _)
          _ = |u (dualSeq j)| := one_mul _
      calc ∑' j : ℕ, |alphaSeq j * u (dualSeq j)|
          ≤ ∑' j : ℕ, |u (dualSeq j)| := by
            refine Summable.tsum_le_tsum (fun j => ?_) hsum (summable_abs_bidual_dualSeq u)
            rw [abs_mul, abs_of_pos (alphaSeq_pos j)]
            calc alphaSeq j * |u (dualSeq j)| ≤ 1 * |u (dualSeq j)| :=
                  mul_le_mul_of_nonneg_right (alphaSeq_le_one j) (abs_nonneg _)
              _ = |u (dualSeq j)| := one_mul _
        _ ≤ 6010000 * ‖u‖ := tsum_abs_bidual_dualSeq_le u)

lemma SOp_apply (u : StrongDual ℝ (StrongDual ℝ X)) (j : ℕ) :
    SOp u j = alphaSeq j * u (dualSeq j) := rfl

lemma norm_SOp_le (u : StrongDual ℝ (StrongDual ℝ X)) : ‖SOp u‖ ≤ 6010000 * ‖u‖ := by
  rw [norm_L1Nat_eq_tsum]
  have hsum : Summable (fun j : ℕ => |alphaSeq j * u (dualSeq j)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
      (summable_abs_bidual_dualSeq u)
    rw [abs_mul, abs_of_pos (alphaSeq_pos j)]
    calc alphaSeq j * |u (dualSeq j)| ≤ 1 * |u (dualSeq j)| :=
          mul_le_mul_of_nonneg_right (alphaSeq_le_one j) (abs_nonneg _)
      _ = |u (dualSeq j)| := one_mul _
  calc ∑' j : ℕ, |alphaSeq j * u (dualSeq j)|
      ≤ ∑' j : ℕ, |u (dualSeq j)| := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsum (summable_abs_bidual_dualSeq u)
        rw [abs_mul, abs_of_pos (alphaSeq_pos j)]
        calc alphaSeq j * |u (dualSeq j)| ≤ 1 * |u (dualSeq j)| :=
              mul_le_mul_of_nonneg_right (alphaSeq_le_one j) (abs_nonneg _)
          _ = |u (dualSeq j)| := one_mul _
    _ ≤ 6010000 * ‖u‖ := tsum_abs_bidual_dualSeq_le u

/-- Image of the closed unit ball of `X''` under `SOp` is relatively compact in `L1Nat`. -/
lemma isCompact_closure_SOp_image :
    IsCompact (closure (SOp '' {u : StrongDual ℝ (StrongDual ℝ X) | ‖u‖ ≤ 1})) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨totallyBounded_closure.mpr ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have ht := (Metric.tendsto_atTop.mp tendsto_alphaSeq) (ε / (4 * 6010000)) (by positivity)
  rcases ht with ⟨N, hN⟩
  let fromFin : (Fin N → ℝ) →L[ℝ] L1Nat :=
    LinearMap.mkContinuous
      { toFun := fun (v : Fin N → ℝ) => ∑ k : Fin N, v k • basisNat k.val
        map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by simp [mul_smul, Finset.smul_sum] }
      (N : ℝ) (fun v => by
        calc ‖∑ k : Fin N, v k • basisNat k.val‖
            ≤ ∑ k : Fin N, ‖v k • basisNat k.val‖ := norm_sum_le _ _
          _ = ∑ k : Fin N, |v k| := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs, norm_basisNat, mul_one]
          _ ≤ ∑ _k : Fin N, ‖v‖ := Finset.sum_le_sum fun k _ => norm_le_pi_norm v k
          _ = (N : ℝ) * ‖v‖ := by simp)
  have hKN_comp : IsCompact (fromFin '' Metric.closedBall (0 : Fin N → ℝ) 6010000) :=
    (isCompact_closedBall (0 : Fin N → ℝ) 6010000).image fromFin.continuous
  rcases Metric.totallyBounded_iff.mp hKN_comp.totallyBounded (ε / 2) (by linarith) with ⟨t, ht_fin, ht_cov⟩
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  let v : Fin N → ℝ := fun k => alphaSeq k.val * u (dualSeq k.val)
  have hv_mem : v ∈ Metric.closedBall (0 : Fin N → ℝ) 6010000 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    change |alphaSeq k.val * u (dualSeq k.val)| ≤ 6010000
    rw [abs_mul, abs_of_pos (alphaSeq_pos k.val)]
    have h1 : |u (dualSeq k.val)| ≤ 6010000 * ‖u‖ := by
      simpa using sum_abs_bidual_dualSeq_le {k.val} u
    have h2 : alphaSeq k.val ≤ 1 := alphaSeq_le_one k.val
    have hu1 : ‖u‖ ≤ 1 := hu
    nlinarith [abs_nonneg (u (dualSeq k.val))]
  have hfv_cov := ht_cov ⟨v, hv_mem, rfl⟩
  simp only [Set.mem_iUnion, exists_prop] at hfv_cov ⊢
  rcases hfv_cov with ⟨y, hyt, hy_ball⟩
  refine ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  have hfv_apply : ∀ j : ℕ, (fromFin v) j = if j < N then alphaSeq j * u (dualSeq j) else 0 := by
    intro j
    change (∑ k : Fin N, v k • basisNat k.val) j = _
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisNat, lp.single_apply]
    by_cases hj : j < N
    · rw [if_pos hj, Finset.sum_eq_single ⟨j, hj⟩]
      · simp [v]
      · intro k _ hne
        have hne' : j ≠ k.val := fun heq => hne (Fin.ext heq.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : j ≠ k.val := by omega
      simp [hne]
  have hdiff : dist (SOp u) (fromFin v) ≤ ε / 4 := by
    rw [dist_eq_norm, norm_L1Nat_eq_tsum]
    have hterm : ∀ j : ℕ, |(SOp u - fromFin v) j| ≤
        (ε / (4 * 6010000)) * |u (dualSeq j)| := by
      intro j
      change |SOp u j - (fromFin v) j| ≤ _
      rw [SOp_apply, hfv_apply]
      split_ifs with hj
      · rw [sub_self, abs_zero]; positivity
      · rw [sub_zero, abs_mul, abs_of_pos (alphaSeq_pos j)]
        have ha : alphaSeq j < ε / (4 * 6010000) := by
          have := hN j (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_pos (alphaSeq_pos j)] at this
          exact this
        exact mul_le_mul_of_nonneg_right ha.le (abs_nonneg _)
    have hsum_lhs : Summable (fun j : ℕ => |(SOp u - fromFin v) j|) :=
      summable_abs_L1Nat (SOp u - fromFin v)
    calc ∑' j : ℕ, |(SOp u - fromFin v) j|
        ≤ ∑' j : ℕ, (ε / (4 * 6010000)) * |u (dualSeq j)| :=
          Summable.tsum_le_tsum hterm hsum_lhs ((summable_abs_bidual_dualSeq u).mul_left _)
      _ = (ε / (4 * 6010000)) * ∑' j : ℕ, |u (dualSeq j)| := tsum_mul_left
      _ ≤ (ε / (4 * 6010000)) * (6010000 * ‖u‖) :=
          mul_le_mul_of_nonneg_left (tsum_abs_bidual_dualSeq_le u) (by positivity)
      _ ≤ (ε / (4 * 6010000)) * (6010000 * 1) := by
          have hu1 : ‖u‖ ≤ 1 := hu
          have hpos : 0 ≤ ε / (4 * 6010000) := by positivity
          nlinarith
      _ = ε / 4 := by ring
  exact (dist_triangle (SOp u) (fromFin v) y).trans_lt (by linarith)

/-- `SOp` is a compact operator. -/
theorem isCompactOperator_SOp : IsCompactOperator SOp :=
  ⟨closure (SOp '' {u : StrongDual ℝ (StrongDual ℝ X) | ‖u‖ ≤ 1}),
    isCompact_closure_SOp_image,
    Filter.mem_of_superset
      (Metric.closedBall_mem_nhds (0 : StrongDual ℝ (StrongDual ℝ X)) zero_lt_one)
      (fun u hu => subset_closure ⟨u, by
        rw [Metric.mem_closedBall] at hu
        have hd : dist u (0 : StrongDual ℝ (StrongDual ℝ X)) = ‖u‖ := by
          convert dist_zero_right u
        change ‖u‖ ≤ 1
        linarith, rfl⟩)⟩

/-- Bounded operator `RW : L1Nat →L[ℝ] W` sending `c ↦ ∑' j, c j • zLift j`. -/
lemma summable_RW (c : L1Nat) : Summable (fun j : ℕ => c j • zLift j) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_abs_L1Nat c).mul_right 2)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_zLift_le_two j) (abs_nonneg _)

def RW : L1Nat →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun c => ∑' j : ℕ, c j • zLift j
      map_add' := fun c d => by
        have h : (fun j : ℕ => (c + d) j • zLift j) = fun j => c j • zLift j + d j • zLift j := by
          ext j; change (c j + d j) • zLift j = _; rw [add_smul]
        rw [h]
        exact (summable_RW c).tsum_add (summable_RW d)
      map_smul' := fun r c => by
        have h : (fun j : ℕ => (r • c) j • zLift j) = fun j => r • (c j • zLift j) := by
          ext j; change (r * c j) • zLift j = _; rw [mul_smul]
        rw [h]
        exact ((summable_RW c).hasSum.const_smul r).tsum_eq }
    2 (fun c => by
      dsimp only
      have hnorm_sum : Summable (fun j : ℕ => ‖c j • zLift j‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
          ((summable_abs_L1Nat c).mul_right 2)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_zLift_le_two j) (abs_nonneg _)
      calc ‖∑' j : ℕ, c j • zLift j‖
          ≤ ∑' j : ℕ, ‖c j • zLift j‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' j : ℕ, |c j| * 2 := by
            refine Summable.tsum_le_tsum (fun j => ?_) hnorm_sum ((summable_abs_L1Nat c).mul_right 2)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_zLift_le_two j) (abs_nonneg _)
        _ = (∑' j : ℕ, |c j|) * 2 := tsum_mul_right
        _ = 2 * ‖c‖ := by rw [norm_L1Nat_eq_tsum, mul_comm])

/-- Bounded operator `ROp : L1Nat →L[ℝ] Z''`. -/
def ROp : L1Nat →L[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
  bidualZ.toContinuousLinearMap.comp RW

/-- The map `WMap : X →L[ℝ] W` sending `x ↦ RW (SOp (j_X x)) = ∑' j, (alphaSeq j * dualSeq j x) • zLift j`. -/
def WMap : X →L[ℝ] W :=
  RW.comp (SOp.comp (NormedSpace.inclusionInDoubleDual ℝ X))

lemma WMap_hasSum (x : X) :
    HasSum (fun j : ℕ => (alphaSeq j * dualSeq j x) • zLift j) (WMap x) := by
  exact (summable_RW (SOp (NormedSpace.inclusionInDoubleDual ℝ X x))).hasSum

lemma phiW_WMap_eq_zero (x : X) : phiW (WMap x) = 0 := by
  have h1 := (WMap_hasSum x).map phiW phiW.continuous
  have h2 : (⇑phiW ∘ fun j : ℕ => (alphaSeq j * dualSeq j x) • zLift j) =
      (fun j : ℕ => alphaSeq j • (dualSeq j x • vecSeq j)) :=
    funext fun j => by
      change phiW ((alphaSeq j * dualSeq j x) • zLift j) = _
      rw [map_smul, phiW_zLift, mul_smul]
  rw [h2] at h1
  exact h1.unique (hasSum_rank1_zero x)

/-- The counterexample operator `TOp : X →L[ℝ] Z`! -/
def TOp : X →L[ℝ] Z :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨WMap x, phiW_WMap_eq_zero x⟩
      map_add' := fun x y => WInf.ZSpace.ext (map_add WMap x y)
      map_smul' := fun c x => WInf.ZSpace.ext (map_smul WMap c x) }
    ‖WMap‖ (fun x => WMap.le_opNorm x)

lemma TOp_coe (x : X) : (TOp x).val = WMap x := rfl

lemma norm_bidualZ_le (a : W) : ‖bidualZ a‖ ≤ Real.sqrt 2 * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
  refine le_of_tendsto (WInf.tendsto_toBidualFun Xsub_mono a f).norm (Eventually.of_forall fun N => ?_)
  calc ‖f (WInf.QMap Xsub N a)‖ ≤ ‖f‖ * ‖WInf.QMap Xsub N a‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (Real.sqrt 2 * ‖a‖) := mul_le_mul_of_nonneg_left (WInf.norm_QRaw_le N a) (norm_nonneg f)
    _ = Real.sqrt 2 * ‖a‖ * ‖f‖ := by ring

lemma norm_ROp_le (c : L1Nat) : ‖ROp c‖ ≤ (2 * Real.sqrt 2) * ‖c‖ := by
  calc ‖bidualZ (RW c)‖ ≤ Real.sqrt 2 * ‖RW c‖ := norm_bidualZ_le (RW c)
    _ ≤ Real.sqrt 2 * (2 * ‖c‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have h := RW.le_opNorm c
        have hRW : ‖RW‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
        exact h.trans (mul_le_mul_of_nonneg_right hRW (norm_nonneg c))
    _ = (2 * Real.sqrt 2) * ‖c‖ := by ring

/-- Verification of the bidual factorization identity: `∀ u ψ, ROp (SOp u) ψ = u (ψ.comp TOp)`. -/
theorem ROp_SOp_eq (u : StrongDual ℝ (StrongDual ℝ X)) (ψ : StrongDual ℝ Z) :
    ROp (SOp u) ψ = u (ψ.comp TOp) := by
  -- Step 1: Norm convergence of partial sums `F N = ∑ j < N, (alphaSeq j * bidualZ (zLift j) ψ) • dualSeq j`
  -- to `ψ.comp TOp` in `StrongDual ℝ X`!
  let coeff : ℕ → ℝ := fun j => alphaSeq j * bidualZ (zLift j) ψ
  let partSum : ℕ → StrongDual ℝ X := fun N => ∑ j ∈ Finset.range N, coeff j • dualSeq j
  have hcoeff_bd : ∀ j : ℕ, |bidualZ (zLift j) ψ| ≤ Real.sqrt 2 * 2 * ‖ψ‖ := by
    intro j
    calc |bidualZ (zLift j) ψ|
        = ‖bidualZ (zLift j) ψ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖bidualZ (zLift j)‖ * ‖ψ‖ := (bidualZ (zLift j)).le_opNorm ψ
      _ ≤ (Real.sqrt 2 * ‖zLift j‖) * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right (norm_bidualZ_le (zLift j)) (norm_nonneg ψ)
      _ ≤ (Real.sqrt 2 * 2) * ‖ψ‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
          exact mul_le_mul_of_nonneg_left (norm_zLift_le_two j) (Real.sqrt_nonneg _)
  let Kconst : ℝ := Real.sqrt 2 * 2 * ‖ψ‖ * 6010000 + 1
  have hKpos : 0 < Kconst := by positivity
  -- Show `partSum N → ψ.comp TOp` in operator norm!
  have hpart_tend : Tendsto partSum atTop (nhds (ψ.comp TOp)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := (Metric.tendsto_atTop.mp tendsto_alphaSeq) (ε / (2 * Kconst)) (by positivity)
    rcases ht with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : ‖ψ.comp TOp - partSum N‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun x => ?_)
      -- Compute `(ψ.comp TOp) x = ∑' j, coeff j * dualSeq j x`!
      have hψT : (ψ.comp TOp) x = ∑' j : ℕ, coeff j * dualSeq j x := by
        have h1 : (ψ.comp TOp) x = bidualZ (WMap x) ψ := by
          change ψ (TOp x) = WInf.bidualEquiv Xsub_mono (TOp x).val ψ
          rw [WInf.bidualEquiv_coe_Z Xsub_mono (TOp x)]
          rfl
        rw [h1]
        let L : W →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ψ).comp bidualZ.toContinuousLinearMap
        have hmap := (WMap_hasSum x).map L L.continuous
        change L (WMap x) = _
        rw [← hmap.tsum_eq]
        congr 1; funext j
        change bidualZ ((alphaSeq j * dualSeq j x) • zLift j) ψ = coeff j * dualSeq j x
        rw [map_smul, smul_apply, smul_eq_mul]
        dsimp only [coeff]; ring
      have hsum_coeff : Summable (fun j : ℕ => coeff j * dualSeq j x) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
          ((summable_abs_dualSeq x).mul_left (Real.sqrt 2 * 2 * ‖ψ‖))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (alphaSeq_pos j)]
        have h1 := alphaSeq_le_one j
        have h2 := hcoeff_bd j
        have h3 : alphaSeq j * |bidualZ (zLift j) ψ| ≤ Real.sqrt 2 * 2 * ‖ψ‖ := by
          calc alphaSeq j * |bidualZ (zLift j) ψ|
              ≤ 1 * (Real.sqrt 2 * 2 * ‖ψ‖) :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = Real.sqrt 2 * 2 * ‖ψ‖ := one_mul _
        exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      have hpart_val : partSum N x = ∑ j ∈ Finset.range N, coeff j * dualSeq j x := by
        unfold partSum
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hdiff_tail : (ψ.comp TOp - partSum N) x =
          ∑' j : ℕ, if j < N then 0 else coeff j * dualSeq j x := by
        rw [sub_apply, hψT, hpart_val]
        have hsplit := hsum_coeff.sum_add_tsum_nat_add N
        -- Express tail `∑' j, if j < N then 0 else f j = ∑' k, f (k + N)`.
        have htail : (∑' j : ℕ, if j < N then 0 else coeff j * dualSeq j x) =
            ∑' k : ℕ, coeff (k + N) * dualSeq (k + N) x := by
          have hshift := (summable_nat_add_iff N).mpr hsum_coeff
          have h1 : HasSum (fun j : ℕ => if j < N then (0 : ℝ) else coeff j * dualSeq j x)
              (∑' k : ℕ, coeff (k + N) * dualSeq (k + N) x) := by
            rw [← hasSum_nat_add_iff' N]
            have h0 : ∑ j ∈ Finset.range N, (if j < N then (0 : ℝ) else coeff j * dualSeq j x) = 0 :=
              Finset.sum_eq_zero fun j hj => if_pos (Finset.mem_range.mp hj)
            rw [h0, sub_zero]
            convert hshift.hasSum using 1
            ext k; rw [if_neg (by omega)]
          exact h1.tsum_eq
        rw [htail]
        linarith
      rw [Real.norm_eq_abs, hdiff_tail]
      have hsum_abs_tail : Summable (fun j : ℕ => |if j < N then (0 : ℝ) else coeff j * dualSeq j x|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
          ((summable_abs_dualSeq x).mul_left (Real.sqrt 2 * 2 * ‖ψ‖))
        split_ifs
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_mul, abs_of_pos (alphaSeq_pos j)]
          have h1 := alphaSeq_le_one j
          have h2 := hcoeff_bd j
          have h3 : alphaSeq j * |bidualZ (zLift j) ψ| ≤ Real.sqrt 2 * 2 * ‖ψ‖ := by
            calc alphaSeq j * |bidualZ (zLift j) ψ|
                ≤ 1 * (Real.sqrt 2 * 2 * ‖ψ‖) :=
                  mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = Real.sqrt 2 * 2 * ‖ψ‖ := one_mul _
          exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      have hbound_j : ∀ j : ℕ, |if j < N then (0 : ℝ) else coeff j * dualSeq j x| ≤
          ((ε / (2 * Kconst)) * (Real.sqrt 2 * 2 * ‖ψ‖)) * |dualSeq j x| := by
        intro j
        split_ifs with hj
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_mul, abs_of_pos (alphaSeq_pos j)]
          have ha : alphaSeq j < ε / (2 * Kconst) := by
            have := hN₀ j (by omega)
            rw [Real.dist_eq, sub_zero, abs_of_pos (alphaSeq_pos j)] at this
            exact this
          have h1 := mul_le_mul ha.le (hcoeff_bd j) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      calc |∑' j : ℕ, if j < N then (0 : ℝ) else coeff j * dualSeq j x|
          ≤ ∑' j : ℕ, |if j < N then (0 : ℝ) else coeff j * dualSeq j x| := by
            have hnorm : Summable (fun j : ℕ => ‖if j < N then (0 : ℝ) else coeff j * dualSeq j x‖) := by
              simpa [Real.norm_eq_abs] using hsum_abs_tail
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' j : ℕ, ((ε / (2 * Kconst)) * (Real.sqrt 2 * 2 * ‖ψ‖)) * |dualSeq j x| :=
            Summable.tsum_le_tsum hbound_j hsum_abs_tail ((summable_abs_dualSeq x).mul_left _)
        _ = ((ε / (2 * Kconst)) * (Real.sqrt 2 * 2 * ‖ψ‖)) * ∑' j : ℕ, |dualSeq j x| :=
            tsum_mul_left
        _ ≤ ((ε / (2 * Kconst)) * (Real.sqrt 2 * 2 * ‖ψ‖)) * (6010000 * ‖x‖) :=
            mul_le_mul_of_nonneg_left (tsum_abs_dualSeq_le x) (by positivity)
        _ ≤ (ε / 2) * ‖x‖ := by
            have hle1 : (Real.sqrt 2 * 2 * ‖ψ‖) * 6010000 ≤ Kconst := by
              dsimp only [Kconst]; linarith
            have hmul : (ε / (2 * Kconst)) * ((Real.sqrt 2 * 2 * ‖ψ‖) * 6010000) ≤
                ε / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            have heq : (ε / (2 * Kconst)) * (Real.sqrt 2 * 2 * ‖ψ‖) * (6010000 * ‖x‖) =
                ((ε / (2 * Kconst)) * ((Real.sqrt 2 * 2 * ‖ψ‖) * 6010000)) * ‖x‖ := by
              ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hmul (norm_nonneg x)
    linarith
  -- Step 2: Apply `u` to `partSum N → ψ.comp TOp` and compare with `ROp (SOp u) ψ`!
  have hu_tend : Tendsto (fun N => ∑ j ∈ Finset.range N, coeff j * u (dualSeq j)) atTop
      (nhds (u (ψ.comp TOp))) := by
    have h1 := (u.continuous.tendsto (ψ.comp TOp)).comp hpart_tend
    refine h1.congr fun N => ?_
    dsimp only [Function.comp_apply, partSum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hROp_sum : HasSum (fun j : ℕ => coeff j * u (dualSeq j)) (ROp (SOp u) ψ) := by
    let L : W →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ψ).comp bidualZ.toContinuousLinearMap
    have hmap : HasSum (⇑L ∘ fun j : ℕ => (SOp u j) • zLift j) (ROp (SOp u) ψ) :=
      (summable_RW (SOp u)).hasSum.map L L.continuous
    have hfn : (⇑L ∘ fun j : ℕ => (SOp u j) • zLift j) = fun j : ℕ => coeff j * u (dualSeq j) :=
      funext fun j => by
        change bidualZ ((SOp u j) • zLift j) ψ = coeff j * u (dualSeq j)
        rw [map_smul, smul_apply, smul_eq_mul, SOp_apply]
        dsimp only [coeff]; ring
    rw [hfn] at hmap
    exact hmap
  exact tendsto_nhds_unique hROp_sum.tendsto_sum_nat hu_tend

/-!
### Section 2: Compact operator into `ℓ¹` factorization lemma
-/

/-- Every compact operator `B : X →L[ℝ] ℓ¹` factors coordinatewise as `B x k = beta k * bDual k x`
    with `0 < beta k ≤ 1`, `beta k → 0`, and `(bDual k)` weakly 1-summable! -/
lemma compact_to_L1_factor (B : X →L[ℝ] L1Nat) (hB : IsCompactOperator B) :
    ∃ (beta : ℕ → ℝ) (bDual : ℕ → StrongDual ℝ X) (M : ℝ),
      0 ≤ M ∧
      (∀ k, 0 < beta k ∧ beta k ≤ 1) ∧
      Tendsto beta atTop (nhds 0) ∧
      (∀ k x, B x k = beta k * bDual k x) ∧
      (∀ (s : Finset ℕ) (x : X), ∑ k ∈ s, |bDual k x| ≤ M * ‖x‖) := by
  -- Step 1: Uniform tail decay on `K_B := closure (B '' closedBall 0 1)`.
  have hcomp : IsCompact (closure (B '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall B.toLinearMap zero_lt_one).mp hB
  have htail : ∀ ε > 0, ∃ L : ℕ, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ s : Finset ℕ, (∀ k ∈ s, L ≤ k) → ∑ k ∈ s, |B x k| ≤ ε := by
    intro ε hε
    rcases hcomp.elim_nhds_subcover (fun y => Metric.ball y (ε / 2))
      (fun y _ => Metric.ball_mem_nhds y (by linarith)) with ⟨t, _, hcov⟩
    -- For each `y ∈ t`, find `L_y` so tail sum beyond `L_y` is `< ε / 2`.
    have hexL : ∀ y : L1Nat, ∃ L : ℕ, ∀ s : Finset ℕ, (∀ k ∈ s, L ≤ k) → ∑ k ∈ s, |y k| ≤ ε / 2 := by
      intro y
      have hs := (summable_abs_L1Nat y).hasSum.tendsto_sum_nat
      rcases (Metric.tendsto_atTop.mp hs) (ε / 2) (by linarith) with ⟨L, hL⟩
      refine ⟨L, fun s hs_ge => ?_⟩
      let M := max L (s.sup id + 1)
      have hdisj : Disjoint (Finset.range L) s := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := Finset.mem_range.mp hk1
        have h2 := hs_ge k hk2
        omega
      have hsub : Finset.range L ∪ s ⊆ Finset.range M := by
        intro k hk
        rw [Finset.mem_range]
        rw [Finset.mem_union] at hk
        rcases hk with h1 | h2
        · have := Finset.mem_range.mp h1; omega
        · have := Finset.le_sup (f := id) h2; dsimp at this; omega
      have hsum_le : (∑ k ∈ Finset.range L, |y k|) + ∑ k ∈ s, |y k| ≤ ∑' k : ℕ, |y k| := by
        rw [← Finset.sum_union hdisj]
        exact Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_abs_L1Nat y)
      have hclose := hL L le_rfl
      rw [Real.dist_eq] at hclose
      have hle_tsum : ∑ k ∈ Finset.range L, |y k| ≤ ∑' k : ℕ, |y k| :=
        Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_abs_L1Nat y)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tsum)] at hclose
      linarith
    choose Ly hLy using hexL
    refine ⟨t.sup Ly, fun x hx s hs_ge => ?_⟩
    have hBx_mem : B x ∈ closure (B '' Metric.closedBall 0 1) :=
      subset_closure ⟨x, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
    have hmem_union := hcov hBx_mem
    simp only [Set.mem_iUnion, exists_prop] at hmem_union
    rcases hmem_union with ⟨y, hyt, hball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have h1 : ∑ k ∈ s, |B x k - y k| ≤ ‖B x - y‖ := by
      rw [norm_L1Nat_eq_tsum]
      exact Summable.sum_le_tsum s (fun _ _ => abs_nonneg _) (summable_abs_L1Nat (B x - y))
    have h2 : ∑ k ∈ s, |y k| ≤ ε / 2 :=
      hLy y s (fun k hk => (Finset.le_sup (f := Ly) hyt).trans (hs_ge k hk))
    have htri : ∑ k ∈ s, |B x k| ≤ (∑ k ∈ s, |B x k - y k|) + ∑ k ∈ s, |y k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      simpa [sub_add_cancel] using abs_add_le (B x k - y k) (y k)
    linarith
  -- Step 2: Choose strictly increasing cutoffs `L 0 = 0 < L 1 < L 2 < ...` with tail ≤ `(1/4)^m`.
  choose rawL hrawL using fun m : ℕ => htail ((1 / 4 : ℝ) ^ m) (by positivity)
  let L : ℕ → ℕ := Nat.rec 0 (fun m prev => max (prev + 1) (rawL (m + 1)))
  have hL_strict : StrictMono L := strictMono_nat_of_lt_succ fun m => by
    change L m < max (L m + 1) (rawL (m + 1)); omega
  have hL_ge_raw : ∀ m : ℕ, 1 ≤ m → rawL m ≤ L m := by
    intro m hm; cases m with
    | zero => omega
    | succ m => exact le_max_right _ _
  have hL_ge_id : ∀ m : ℕ, m ≤ L m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => have := hL_strict (by omega : m < m + 1); omega
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, k < L (m + 1) := fun k =>
    ⟨k, lt_of_le_of_lt (hL_ge_id k) (hL_strict (by omega : k < k + 1))⟩
  let blk : ℕ → ℕ := fun k => Nat.find (hex_m k)
  have hblk_lt : ∀ k : ℕ, k < L (blk k + 1) := fun k => Nat.find_spec (hex_m k)
  have hblk_ge : ∀ k : ℕ, L (blk k) ≤ k := by
    intro k
    cases hm : blk k with
    | zero => simp [L]
    | succ m' =>
      by_contra hlt
      exact Nat.find_min (hex_m k) (m := m') (by change m' < blk k; omega) (by omega)
  let beta : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (blk k)
  let bDual : ℕ → StrongDual ℝ X := fun k => (beta k)⁻¹ • ((evalNat k).comp B)
  refine ⟨beta, bDual, ‖B‖ + 1, by positivity, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [beta]
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · -- `beta k → 0`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rcases (Metric.tendsto_atTop.mp hpow) ε hε with ⟨M₀, hM₀⟩
    refine ⟨L M₀, fun k hk => ?_⟩
    have hblk_ge_M0 : M₀ ≤ blk k := by
      by_contra hlt
      have h1 : blk k + 1 ≤ M₀ := by omega
      have h2 := hL_strict.monotone h1
      have h3 := hblk_lt k
      omega
    exact hM₀ (blk k) hblk_ge_M0
  · intro k x
    change B x k = beta k * ((beta k)⁻¹ * B x k)
    have hne : beta k ≠ 0 := by dsimp [beta]; positivity
    field_simp [hne]
  · -- Weak 1-summability: `∑ k ∈ s, |bDual k x| ≤ (‖B‖ + 1) * ‖x‖`.
    intro s x
    -- First prove for `‖x‖ ≤ 1`, then scale!
    have hunit : ∀ y : X, ‖y‖ ≤ 1 → ∑ k ∈ s, |bDual k y| ≤ ‖B‖ + 1 := by
      intro y hy
      let R := s.sup blk + 1
      -- Partition `s` by `m ∈ Finset.range R` according to `blk k = m`.
      have hpart : ∑ k ∈ s, |bDual k y| =
          ∑ m ∈ Finset.range R, ∑ k ∈ s.filter (fun k => blk k = m), |bDual k y| := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext k
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · intro hk
            have hle : blk k ≤ s.sup blk := Finset.le_sup (f := blk) hk
            exact ⟨blk k, by omega, hk, rfl⟩
          · rintro ⟨_, _, hk, _⟩; exact hk
        · intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro k h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart, Finset.sum_range_succ']
      -- Block `m = 0`: `beta k = 1`, sum ≤ `‖B y‖ ≤ ‖B‖`.
      have h0 : ∑ k ∈ s.filter (fun k => blk k = 0), |bDual k y| ≤ ‖B‖ := by
        have heq : ∑ k ∈ s.filter (fun k => blk k = 0), |bDual k y| =
            ∑ k ∈ s.filter (fun k => blk k = 0), |B y k| := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hbk := (Finset.mem_filter.mp hk).2
          change |(beta k)⁻¹ * B y k| = |B y k|
          simp [beta, hbk]
        rw [heq]
        calc ∑ k ∈ s.filter (fun k => blk k = 0), |B y k|
            ≤ ∑' k : ℕ, |B y k| :=
              Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_abs_L1Nat (B y))
          _ = ‖B y‖ := (norm_L1Nat_eq_tsum (B y)).symm
          _ ≤ ‖B‖ * ‖y‖ := B.le_opNorm y
          _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg B)
          _ = ‖B‖ := mul_one _
      -- Blocks `m + 1`: `beta k = (1/2)^(m+1)`, tail ≤ `(1/4)^(m+1)`, product ≤ `(1/2)^(m+1)`!
      have hm_le : ∀ m : ℕ, ∑ k ∈ s.filter (fun k => blk k = m + 1), |bDual k y| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        intro m
        have heq : ∑ k ∈ s.filter (fun k => blk k = m + 1), |bDual k y| =
            (2 : ℝ) ^ (m + 1) * ∑ k ∈ s.filter (fun k => blk k = m + 1), |B y k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hbk := (Finset.mem_filter.mp hk).2
          change |(beta k)⁻¹ * B y k| = _
          rw [abs_mul]
          dsimp only [beta]; rw [hbk]
          rw [one_div, inv_pow, inv_inv, abs_of_pos (by positivity)]
        rw [heq]
        have htail_m : ∑ k ∈ s.filter (fun k => blk k = m + 1), |B y k| ≤ (1 / 4 : ℝ) ^ (m + 1) := by
          refine hrawL (m + 1) y hy _ (fun k hk => ?_)
          have hbk := (Finset.mem_filter.mp hk).2
          exact (hL_ge_raw (m + 1) (by omega)).trans (hbk ▸ hblk_ge k)
        calc (2 : ℝ) ^ (m + 1) * ∑ k ∈ s.filter (fun k => blk k = m + 1), |B y k|
            ≤ (2 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left htail_m (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 1) := by
              rw [← mul_pow]; norm_num
      have hgeom : ∑ m ∈ Finset.range (s.sup blk), (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
        have h1 : ∑ m ∈ Finset.range (s.sup blk), (1 / 2 : ℝ) ^ (m + 1) =
            (1 / 2 : ℝ) * ∑ m ∈ Finset.range (s.sup blk), (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
        rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (s.sup blk) - 1) / (1 / 2 - 1)) =
            1 - (1 / 2 : ℝ) ^ (s.sup blk) := by ring
        rw [hrew]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s.sup blk) := by positivity
        linarith
      have htail_sum : ∑ m ∈ Finset.range (s.sup blk),
          ∑ k ∈ s.filter (fun k => blk k = m + 1), |bDual k y| ≤ 1 :=
        (Finset.sum_le_sum fun m _ => hm_le m).trans hgeom
      linarith
    by_cases hx : x = 0
    · subst hx; simp
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have h1 := hunit ((‖x‖⁻¹ : ℝ) • x) hu
      have hscale : ∑ k ∈ s, |bDual k ((‖x‖⁻¹ : ℝ) • x)| = ‖x‖⁻¹ * ∑ k ∈ s, |bDual k x| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      rw [hscale] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at h2
      exact h2

/-!
### Section 3: Rank-1 trace formula and final contradiction `1 = 0`
-/

/-- Trace of an operator `E_N = projN ∘ WMap ∘ U ∘ phiW ∘ inclN` equals the convergent series of
    rank-1 traces whenever `WMap x = ∑' k, (c k * f k x) • w k` (via finite basis coordinates). -/
lemma trace_EN_eq_tsum (N : ℕ) (c : ℕ → ℝ) (f : ℕ → StrongDual ℝ X) (w : ℕ → W)
    (hrep : ∀ x : X, HasSum (fun k : ℕ => (c k * f k x) • w k) (WMap x)) :
    let V := WInf.FinTuple Xsub N
    let EN : V →L[ℝ] V := (WInf.projN Xsub N).comp
      (WMap.comp (U.comp (phiW.comp (WInf.inclN Xsub_mono N))))
    LinearMap.trace ℝ V EN.toLinearMap =
      ∑' k : ℕ, c k * f k (U (phiW (WInf.PMap Xsub_mono N (w k)))) := by
  intro V EN
  let L : V →L[ℝ] X := phiW.comp (WInf.inclN Xsub_mono N)
  let b := Module.finBasis ℝ V
  have htr_eq : LinearMap.trace ℝ V EN.toLinearMap = ∑ i, b.coord i (EN (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply]
  have hcoord_sum : ∀ i, HasSum
      (fun k : ℕ => (c k * f k (U (L (b i)))) * b.coord i (WInf.projN Xsub N (w k)))
      (b.coord i (EN (b i))) := by
    intro i
    let coordCLM : W →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap.comp (WInf.projN Xsub N)
    have h1 : HasSum (⇑coordCLM ∘ fun k : ℕ => (c k * f k (U (L (b i)))) • w k) (b.coord i (EN (b i))) :=
      (hrep (U (L (b i)))).map coordCLM coordCLM.continuous
    have hfn : (⇑coordCLM ∘ fun k : ℕ => (c k * f k (U (L (b i)))) • w k) =
        fun k : ℕ => (c k * f k (U (L (b i)))) * b.coord i (WInf.projN Xsub N (w k)) :=
      funext fun k => by
        change b.coord i (WInf.projN Xsub N ((c k * f k (U (L (b i)))) • w k)) = _
        rw [map_smul, map_smul, smul_eq_mul]
    rw [hfn] at h1
    exact h1
  have htot := hasSum_sum fun i (_ : i ∈ Finset.univ) => hcoord_sum i
  have hterm : ∀ k : ℕ,
      (∑ i, (c k * f k (U (L (b i)))) * b.coord i (WInf.projN Xsub N (w k))) =
      c k * f k (U (phiW (WInf.PMap Xsub_mono N (w k)))) := by
    intro k
    have hP : L (WInf.projN Xsub N (w k)) = phiW (WInf.PMap Xsub_mono N (w k)) := by
      change phiW (((WInf.inclN Xsub_mono N).comp (WInf.projN Xsub N)) (w k)) = _
      rw [WInf.inclN_comp_projN]
    conv_rhs => rw [← hP, ← b.sum_repr (WInf.projN Xsub N (w k))]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    simp only [Module.Basis.coord_apply]; ring
  rw [htr_eq, ← htot.tsum_eq]
  congr 1; funext k; exact hterm k

/-- No compact factorization of `TOp : X →L[ℝ] Z` through `ℓ¹(ℕ, ℝ)` exists! -/
theorem not_exists_compact_factor_TOp :
    ¬ ∃ (B : X →L[ℝ] L1Nat) (A : L1Nat →L[ℝ] Z), IsCompactOperator B ∧ A.comp B = TOp := by
  rintro ⟨B, A, hB, hAB⟩
  rcases compact_to_L1_factor B hB with ⟨beta, bDual, M, hM, hbeta_bd, _, hB_eq, hbDual_weak⟩
  -- Define `EN N` and `trSeq N := LinearMap.trace ℝ (FinTuple Xsub N) (EN N)`.
  let trSeq : ℕ → ℝ := fun N =>
    LinearMap.trace ℝ (WInf.FinTuple Xsub N)
      (((WInf.projN Xsub N).comp
        (WMap.comp (U.comp (phiW.comp (WInf.inclN Xsub_mono N))))).toLinearMap)
  -- Way 1: `trSeq N → 1` via `WMap x = ∑' j, (alphaSeq j * dualSeq j x) • zLift j`.
  have htr_way1 : ∀ N : ℕ, trSeq N =
      ∑' j : ℕ, alphaSeq j * dualSeq j (U (phiW (WInf.PMap Xsub_mono N (zLift j)))) := fun N =>
    trace_EN_eq_tsum N alphaSeq dualSeq zLift WMap_hasSum
  have htend1 : Tendsto trSeq atTop (nhds 1) := by
    have h1 : Tendsto (fun N => ∑' j : ℕ, alphaSeq j * dualSeq j (U (phiW (WInf.PMap Xsub_mono N (zLift j)))))
        atTop (nhds (∑' j : ℕ, alphaSeq j * dualSeq j (U (vecSeq j)))) := by
      refine tendsto_tsum_of_dominated_convergence (summable_norm_dualSeq_comp_U.mul_left 2) ?_ ?_
      · intro j
        have hP := WInf.tendsto_PMap Xsub_mono (zLift j)
        have hphi : Tendsto (fun N => phiW (WInf.PMap Xsub_mono N (zLift j))) atTop (nhds (vecSeq j)) := by
          rw [← phiW_zLift j]
          exact (phiW.continuous.tendsto (zLift j)).comp hP
        have hU : Tendsto (fun N => U (phiW (WInf.PMap Xsub_mono N (zLift j)))) atTop (nhds (U (vecSeq j))) :=
          (U.continuous.tendsto _).comp hphi
        exact (((dualSeq j).continuous.tendsto _).comp hU).const_mul (alphaSeq j)
      · refine Eventually.of_forall fun N j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (alphaSeq_pos j)]
        have h1 : |((dualSeq j).comp U) (phiW (WInf.PMap Xsub_mono N (zLift j)))| ≤
            ‖(dualSeq j).comp U‖ * 2 := by
          calc |((dualSeq j).comp U) (phiW (WInf.PMap Xsub_mono N (zLift j)))|
              = ‖((dualSeq j).comp U) (phiW (WInf.PMap Xsub_mono N (zLift j)))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(dualSeq j).comp U‖ * ‖phiW (WInf.PMap Xsub_mono N (zLift j))‖ := ((dualSeq j).comp U).le_opNorm _
            _ ≤ ‖(dualSeq j).comp U‖ * ‖WInf.PMap Xsub_mono N (zLift j)‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact (phiW.le_opNorm _).trans (by
                  calc ‖phiW‖ * ‖WInf.PMap Xsub_mono N (zLift j)‖
                      ≤ 1 * ‖WInf.PMap Xsub_mono N (zLift j)‖ :=
                        mul_le_mul_of_nonneg_right WInf.norm_phi_le_one (norm_nonneg _)
                    _ = ‖WInf.PMap Xsub_mono N (zLift j)‖ := one_mul _)
            _ ≤ ‖(dualSeq j).comp U‖ * 2 := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                calc ‖WInf.PMap Xsub_mono N (zLift j)‖
                    ≤ ‖WInf.PMap Xsub_mono N‖ * ‖zLift j‖ := (WInf.PMap Xsub_mono N).le_opNorm _
                  _ ≤ 1 * 2 := mul_le_mul (WInf.norm_PMap_le_one Xsub_mono N) (norm_zLift_le_two j)
                      (norm_nonneg _) zero_le_one
                  _ = 2 := one_mul _
        calc alphaSeq j * |dualSeq j (U (phiW (WInf.PMap Xsub_mono N (zLift j))))|
            ≤ 1 * (‖(dualSeq j).comp U‖ * 2) :=
              mul_le_mul (alphaSeq_le_one j) h1 (abs_nonneg _) zero_le_one
          _ = 2 * ‖(dualSeq j).comp U‖ := by ring
    change Tendsto (fun N => trSeq N) atTop (nhds 1)
    simp_rw [htr_way1]
    rw [← hasSum_trace_one.tsum_eq]
    exact h1
  -- Way 2: `trSeq N → 0` via `WMap x = (A (B x)).val = ∑' k, (beta k * bDual k x) • (A (basisNat k)).val`.
  let aVec : ℕ → W := fun k => (A (basisNat k)).val
  have haVec_norm : ∀ k : ℕ, ‖aVec k‖ ≤ ‖A‖ := fun k => by
    calc ‖(A (basisNat k)).val‖ = ‖A (basisNat k)‖ := rfl
      _ ≤ ‖A‖ * ‖basisNat k‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [norm_basisNat, mul_one]
  have haVec_ker : ∀ k : ℕ, phiW (aVec k) = 0 := fun k =>
    (A (basisNat k)).mem_ker
  have hbDual_U : Summable (fun k : ℕ => ‖(bDual k).comp U‖) := by
    refine summable_of_sum_le (c := M) (fun _ => norm_nonneg _) (fun s => ?_)
    exact sum_norm_comp_U_le s bDual hM (fun x hx => by
      calc ∑ k ∈ s, |bDual k x| ≤ M * ‖x‖ := hbDual_weak s x
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx hM
        _ = M := mul_one _)
  have hrep2 : ∀ x : X, HasSum (fun k : ℕ => (beta k * bDual k x) • aVec k) (WMap x) := by
    intro x
    have hBx : HasSum (fun k : ℕ => (B x k) • basisNat k) (B x) := by
      have heq : (fun k : ℕ => (B x k) • basisNat k) = (fun k : ℕ => lp.single 1 k (B x k)) :=
        funext fun k => (lp_single_nat_eq_smul k (B x k)).symm
      rw [heq]
      exact lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) (B x)
    let L : L1Nat →L[ℝ] W := (WInf.ZSpace.coeCLM Xsub).comp A
    have hL_Bx : L (B x) = WMap x := by
      change (A (B x)).val = WMap x
      have hABx : A (B x) = TOp x := congrArg (fun f : X →L[ℝ] Z => f x) hAB
      rw [hABx, TOp_coe]
    have hmap := hBx.map L L.continuous
    rw [hL_Bx] at hmap
    convert hmap using 1
    ext k
    change (beta k * bDual k x) • aVec k = L ((B x k) • basisNat k)
    rw [map_smul, hB_eq k x]
    rfl
  have htr_way2 : ∀ N : ℕ, trSeq N =
      ∑' k : ℕ, beta k * bDual k (U (phiW (WInf.PMap Xsub_mono N (aVec k)))) := fun N =>
    trace_EN_eq_tsum N beta bDual aVec hrep2
  have htend0 : Tendsto trSeq atTop (nhds 0) := by
    have h0 : Tendsto (fun N => ∑' k : ℕ, beta k * bDual k (U (phiW (WInf.PMap Xsub_mono N (aVec k)))))
        atTop (nhds (∑' _k : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hbDual_U.mul_left ‖A‖) ?_ ?_
      · intro k
        have hP := WInf.tendsto_PMap Xsub_mono (aVec k)
        have hphi : Tendsto (fun N => phiW (WInf.PMap Xsub_mono N (aVec k))) atTop (nhds 0) := by
          rw [← haVec_ker k]
          exact (phiW.continuous.tendsto (aVec k)).comp hP
        have hU : Tendsto (fun N => U (phiW (WInf.PMap Xsub_mono N (aVec k)))) atTop (nhds 0) := by
          simpa [Function.comp_def, map_zero] using (U.continuous.tendsto 0).comp hphi
        have hbd : Tendsto (fun N => bDual k (U (phiW (WInf.PMap Xsub_mono N (aVec k))))) atTop (nhds 0) := by
          simpa [Function.comp_def, map_zero] using ((bDual k).continuous.tendsto 0).comp hU
        simpa using hbd.const_mul (beta k)
      · refine Eventually.of_forall fun N k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hbeta_bd k).1]
        have h1 : |((bDual k).comp U) (phiW (WInf.PMap Xsub_mono N (aVec k)))| ≤
            ‖(bDual k).comp U‖ * ‖A‖ := by
          calc |((bDual k).comp U) (phiW (WInf.PMap Xsub_mono N (aVec k)))|
              = ‖((bDual k).comp U) (phiW (WInf.PMap Xsub_mono N (aVec k)))‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(bDual k).comp U‖ * ‖phiW (WInf.PMap Xsub_mono N (aVec k))‖ := ((bDual k).comp U).le_opNorm _
            _ ≤ ‖(bDual k).comp U‖ * ‖WInf.PMap Xsub_mono N (aVec k)‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact (phiW.le_opNorm _).trans (by
                  calc ‖phiW‖ * ‖WInf.PMap Xsub_mono N (aVec k)‖
                      ≤ 1 * ‖WInf.PMap Xsub_mono N (aVec k)‖ :=
                        mul_le_mul_of_nonneg_right WInf.norm_phi_le_one (norm_nonneg _)
                    _ = ‖WInf.PMap Xsub_mono N (aVec k)‖ := one_mul _)
            _ ≤ ‖(bDual k).comp U‖ * ‖A‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                calc ‖WInf.PMap Xsub_mono N (aVec k)‖
                    ≤ ‖WInf.PMap Xsub_mono N‖ * ‖aVec k‖ := (WInf.PMap Xsub_mono N).le_opNorm _
                  _ ≤ 1 * ‖A‖ := mul_le_mul (WInf.norm_PMap_le_one Xsub_mono N) (haVec_norm k)
                      (norm_nonneg _) zero_le_one
                  _ = ‖A‖ := one_mul _
        calc beta k * |bDual k (U (phiW (WInf.PMap Xsub_mono N (aVec k))))|
            ≤ 1 * (‖(bDual k).comp U‖ * ‖A‖) :=
              mul_le_mul (hbeta_bd k).2 h1 (abs_nonneg _) zero_le_one
          _ = ‖A‖ * ‖(bDual k).comp U‖ := by ring
    change Tendsto (fun N => trSeq N) atTop (nhds 0)
    simp_rw [htr_way2]
    simpa using h0
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique htend1 htend0
  norm_num at h10

/-!
### Section 4: Universe-polymorphic lifting to arbitrary `Type u_1`, `Type u_2`, `Type u_3`
-/

/-- Universe-lifted copy of `ℝ` at arbitrary universe level `u`. -/
structure LiftR.{u} : Type u where
  val : ℝ

namespace LiftR

universe u

lemma ext {a b : LiftR.{u}} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DenselyNormedField LiftR.{u} where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  inv a := ⟨a.val⁻¹⟩
  div a b := ⟨a.val / b.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := ext (pow_zero a.val)
  npow_succ n a := ext (pow_succ a.val n)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  mul_comm _ _ := ext (mul_comm _ _)
  div_eq_mul_inv _ _ := ext (div_eq_mul_inv _ _)
  zpow z a := ⟨a.val ^ z⟩
  zpow_zero' a := ext (zpow_zero a.val)
  zpow_succ' n a := ext (by
    change a.val ^ ((n.succ : ℕ) : ℤ) = a.val ^ (n : ℤ) * a.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n a := ext (by
    change a.val ^ (Int.negSucc n) = (a.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg LiftR.val h)⟩
  mul_inv_cancel a ha := ext (mul_inv_cancel₀ fun h => ha (ext h))
  inv_zero := ext inv_zero
  natCast n := ⟨(n : ℝ)⟩
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast z := ⟨(z : ℝ)⟩
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (by
    change ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ)
    exact Int.cast_negSucc n)
  nnratCast q := ⟨(q : ℝ)⟩
  nnratCast_def q := ext (by change (q : ℝ) = (q.num : ℝ) / (q.den : ℝ); exact NNRat.cast_def q)
  ratCast q := ⟨(q : ℝ)⟩
  ratCast_def q := ext (by change (q : ℝ) = (q.num : ℝ) / (q.den : ℝ); exact Rat.cast_def q)
  nnqsmul := fun q a => ⟨q • a.val⟩
  nnqsmul_def := fun q a => ext (NNRat.smul_def q a.val)
  qsmul := fun q a => ⟨q • a.val⟩
  qsmul_def := fun q a => ext (Rat.smul_def q a.val)
  norm a := ‖a.val‖
  dist a b := dist a.val b.val
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_neg_add]
  norm_mul a b := norm_mul a.val b.val
  lt_norm_lt x y hx hxy := by
    rcases DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hxy with ⟨a, h1, h2⟩
    exact ⟨⟨a⟩, h1, h2⟩

instance : StarRing LiftR.{u} where
  star x := x
  star_involutive _ := rfl
  star_mul a b := mul_comm a b
  star_add _ _ := rfl

instance : NormedAlgebra ℝ LiftR.{u} where
  smul r x := ⟨r * x.val⟩
  algebraMap :=
    { toFun := LiftR.mk
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' r x := ext (mul_comm r x.val)
  smul_def' _ _ := rfl
  norm_smul_le r x := by change ‖r * x.val‖ ≤ ‖r‖ * ‖x.val‖; rw [norm_mul]

instance : CompleteSpace LiftR.{u} := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  rcases cauchySeq_tendsto_of_complete hval with ⟨l, hl⟩
  refine ⟨⟨l⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢; exact hl

instance : PartialOrder LiftR.{u} where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)

instance : DecidableEq LiftR.{u} := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨ext, congrArg LiftR.val⟩

instance : RCLike LiftR.{u} where
  re := ⟨⟨LiftR.val, rfl⟩, fun _ _ => rfl⟩
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    apply ext
    change z.val + 0 * 0 = z.val
    ring
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax a b := by change a.val * b.val = a.val * b.val - 0 * 0; ring
  mul_im_ax _ _ := by change (0 : ℝ) = _ * 0 + 0 * _; ring
  conj_re_ax _ := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; ring
  conj_I_ax := by simp
  norm_sq_eq_def_ax z := by
    change ‖z.val‖ ^ 2 = z.val * z.val + 0 * 0
    rw [Real.norm_eq_abs, sq_abs, sq]; ring
  mul_im_I_ax _ := by change (0 : ℝ) * 0 = 0; ring
  le_iff_re_im := by
    intro z w
    change z.val ≤ w.val ↔ z.val ≤ w.val ∧ (0 : ℝ) = 0
    simp

end LiftR

/-- Universe-lifted copy of a real Banach space `E : Type` at arbitrary universe `u`. -/
structure LiftVec.{u} (E : Type) : Type u where
  val : E

namespace LiftVec

universe u v

variable {E : Type}

lemma ext {a b : LiftVec.{u} E} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance [NormedAddCommGroup E] : NormedAddCommGroup (LiftVec.{u} E) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  norm a := ‖a.val‖
  dist a b := dist a.val b.val
  dist_self a := dist_self a.val
  dist_comm a b := dist_comm a.val b.val
  dist_triangle a b c := dist_triangle a.val b.val c.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq x y := by
    change dist x.val y.val = ‖-x.val + y.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_neg_add]

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace LiftR.{v} (LiftVec.{u} E) where
  smul c a := ⟨c.val • a.val⟩
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul c d a := ext (mul_smul c.val d.val a.val)
  smul_zero c := ext (smul_zero c.val)
  smul_add c a b := ext (smul_add c.val a.val b.val)
  add_smul c d a := ext (add_smul c.val d.val a.val)
  zero_smul a := ext (zero_smul ℝ a.val)
  norm_smul_le c a := norm_smul_le c.val a.val

instance [NormedAddCommGroup E] [CompleteSpace E] : CompleteSpace (LiftVec.{u} E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
  rcases cauchySeq_tendsto_of_complete hval with ⟨l, hl⟩
  refine ⟨⟨l⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢; exact hl

end LiftVec

/-- Main universe-polymorphic disproof of `OMA.S_mo_220190.main`! -/
theorem disproof_main.{u_1, u_2, u_3} : ¬ (type_of% @OMA.S_mo_220190.main.{u_1, u_2, u_3}) := by
  intro hmain
  let LpL := ↥(lp (fun _ : ℕ => LiftR.{u_1}) 1)
  -- Isometric bijections between `L1Nat` and `LpL`.
  let toLpL : L1Nat → LpL := fun c =>
    ⟨fun j => ⟨c j⟩, by
      show Memℓp (fun j => (⟨c j⟩ : LiftR.{u_1})) 1
      have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
      rw [memℓp_gen_iff h1]
      have hsum : Summable (fun i : ℕ => ‖c i‖ ^ (1 : ENNReal).toReal) :=
        (memℓp_gen_iff h1).mp c.2
      exact hsum⟩
  let fromLpL : LpL → L1Nat := fun c =>
    ⟨fun j => (c j).val, by
      show Memℓp (fun j => (c j).val) 1
      have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
      rw [memℓp_gen_iff h1]
      have hsum : Summable (fun i : ℕ => ‖c i‖ ^ (1 : ENNReal).toReal) :=
        (memℓp_gen_iff h1).mp c.2
      exact hsum⟩
  have hnorm_toLpL : ∀ c : L1Nat, ‖toLpL c‖ = ‖c‖ := fun c => by
    have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
    rw [lp.norm_eq_tsum_rpow h1 (toLpL c), lp.norm_eq_tsum_rpow h1 c]
    rfl
  have hnorm_fromLpL : ∀ c : LpL, ‖fromLpL c‖ = ‖c‖ := fun c => by
    have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by simp
    rw [lp.norm_eq_tsum_rpow h1 (fromLpL c), lp.norm_eq_tsum_rpow h1 c]
    rfl
  have htoLpL_cont : Continuous toLpL := by
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε, hε, fun d hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have hsub : toLpL d - toLpL c = toLpL (d - c) := by
      ext j; simp [toLpL]; rfl
    rw [hsub, hnorm_toLpL]; exact hd
  have hfromLpL_cont : Continuous fromLpL := by
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε, hε, fun d hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have hsub : fromLpL d - fromLpL c = fromLpL (d - c) := by
      ext j; simp [fromLpL]; rfl
    rw [hsub, hnorm_fromLpL]; exact hd
  have hto_from_LpL : ∀ c : LpL, toLpL (fromLpL c) = c := fun c => by ext j; rfl
  have hfrom_to_LpL : ∀ c : L1Nat, fromLpL (toLpL c) = c := fun c => by ext j; rfl
  -- Transfer duals and biduals between `X`/`Z` and `LiftVec X`/`LiftVec Z`.
  let fromDualX : StrongDual LiftR.{u_1} (LiftVec.{u_2} X) → StrongDual ℝ X := fun φ =>
    LinearMap.mkContinuous
      { toFun := fun x => (φ ⟨x⟩).val
        map_add' := fun x y => congrArg LiftR.val (map_add φ ⟨x⟩ ⟨y⟩)
        map_smul' := fun r x => congrArg LiftR.val (map_smul φ ⟨r⟩ ⟨x⟩) }
      ‖φ‖ (fun x => φ.le_opNorm ⟨x⟩)
  let toDualX : StrongDual ℝ X → StrongDual LiftR.{u_1} (LiftVec.{u_2} X) := fun φ =>
    LinearMap.mkContinuous
      { toFun := fun x => ⟨φ x.val⟩
        map_add' := fun x y => LiftR.ext (map_add φ x.val y.val)
        map_smul' := fun r x => LiftR.ext (map_smul φ r.val x.val) }
      ‖φ‖ (fun x => φ.le_opNorm x.val)
  let fromBidualX : StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_2} X)) →
      StrongDual ℝ (StrongDual ℝ X) := fun u =>
    LinearMap.mkContinuous
      { toFun := fun φ => (u (toDualX φ)).val
        map_add' := fun φ ψ => by
          have h : toDualX (φ + ψ) = toDualX φ + toDualX ψ := by ext x; rfl
          change (u (toDualX (φ + ψ))).val = (u (toDualX φ)).val + (u (toDualX ψ)).val
          rw [h, map_add]; rfl
        map_smul' := fun r φ => by
          have h : toDualX (r • φ) = (⟨r⟩ : LiftR.{u_1}) • toDualX φ := by ext x; rfl
          change (u (toDualX (r • φ))).val = r * (u (toDualX φ)).val
          rw [h, map_smul]; rfl }
      ‖u‖ (fun φ => by
        have hle : ‖toDualX φ‖ ≤ ‖φ‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (fun x => φ.le_opNorm x.val)
        exact (u.le_opNorm (toDualX φ)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg u)))
  let fromDualZ : StrongDual LiftR.{u_1} (LiftVec.{u_3} Z) → StrongDual ℝ Z := fun φ =>
    LinearMap.mkContinuous
      { toFun := fun z => (φ ⟨z⟩).val
        map_add' := fun z w => congrArg LiftR.val (map_add φ ⟨z⟩ ⟨w⟩)
        map_smul' := fun r z => congrArg LiftR.val (map_smul φ ⟨r⟩ ⟨z⟩) }
      ‖φ‖ (fun z => φ.le_opNorm ⟨z⟩)
  let toBidualZ : StrongDual ℝ (StrongDual ℝ Z) →
      StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_3} Z)) := fun v =>
    LinearMap.mkContinuous
      { toFun := fun φ => ⟨v (fromDualZ φ)⟩
        map_add' := fun φ ψ => LiftR.ext (by
          have h : fromDualZ (φ + ψ) = fromDualZ φ + fromDualZ ψ := by ext z; rfl
          change v (fromDualZ (φ + ψ)) = v (fromDualZ φ) + v (fromDualZ ψ)
          rw [h, map_add])
        map_smul' := fun r φ => LiftR.ext (by
          have h : fromDualZ (r • φ) = r.val • fromDualZ φ := by ext z; rfl
          change v (fromDualZ (r • φ)) = r.val * v (fromDualZ φ)
          rw [h, map_smul, smul_eq_mul]) }
      ‖v‖ (fun φ => by
        have hle : ‖fromDualZ φ‖ ≤ ‖φ‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (fun z => φ.le_opNorm ⟨z⟩)
        exact (v.le_opNorm (fromDualZ φ)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg v)))
  -- Lifted operators `TL`, `SL`, `RL`.
  let TL : LiftVec.{u_2} X →L[LiftR.{u_1}] LiftVec.{u_3} Z :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨TOp x.val⟩
        map_add' := fun x y => LiftVec.ext (map_add TOp x.val y.val)
        map_smul' := fun r x => LiftVec.ext (map_smul TOp r.val x.val) }
      ‖TOp‖ (fun x => TOp.le_opNorm x.val)
  have hnorm_fromBidualX : ∀ u, ‖fromBidualX u‖ ≤ ‖u‖ := fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) (fun φ => by
      have h2 : ‖toDualX φ‖ ≤ ‖φ‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (fun x => φ.le_opNorm x.val)
      exact (u.le_opNorm (toDualX φ)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg u)))
  let SL : StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_2} X)) →L[LiftR.{u_1}] LpL :=
    LinearMap.mkContinuous
      { toFun := fun u => toLpL (SOp (fromBidualX u))
        map_add' := fun u v => by
          ext j
          have h : fromBidualX (u + v) = fromBidualX u + fromBidualX v := by ext φ; rfl
          change (⟨SOp (fromBidualX (u + v)) j⟩ : LiftR.{u_1}) = ⟨SOp (fromBidualX u) j + SOp (fromBidualX v) j⟩
          rw [h, map_add]; rfl
        map_smul' := fun r u => by
          ext j
          have h : fromBidualX (r • u) = r.val • fromBidualX u := by ext φ; rfl
          change (⟨SOp (fromBidualX (r • u)) j⟩ : LiftR.{u_1}) = ⟨r.val * SOp (fromBidualX u) j⟩
          rw [h, map_smul]; rfl }
      6010000 (fun u => by
        change ‖toLpL (SOp (fromBidualX u))‖ ≤ 6010000 * ‖u‖
        rw [hnorm_toLpL]
        exact (norm_SOp_le (fromBidualX u)).trans
          (mul_le_mul_of_nonneg_left (hnorm_fromBidualX u) (by norm_num)))
  let RL : LpL →L[LiftR.{u_1}] StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_3} Z)) :=
    LinearMap.mkContinuous
      { toFun := fun c => toBidualZ (ROp (fromLpL c))
        map_add' := fun c d => by
          ext φ
          have h : fromLpL (c + d) = fromLpL c + fromLpL d := by ext j; rfl
          change (⟨ROp (fromLpL (c + d)) (fromDualZ φ)⟩ : LiftR.{u_1}) =
            ⟨ROp (fromLpL c) (fromDualZ φ) + ROp (fromLpL d) (fromDualZ φ)⟩
          rw [h, map_add]; rfl
        map_smul' := fun r c => by
          ext φ
          have h : fromLpL (r • c) = r.val • fromLpL c := by ext j; rfl
          change (⟨ROp (fromLpL (r • c)) (fromDualZ φ)⟩ : LiftR.{u_1}) =
            ⟨r.val * ROp (fromLpL c) (fromDualZ φ)⟩
          rw [h, map_smul]; rfl }
      (2 * Real.sqrt 2) (fun c => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun φ => ?_)
        have hle : ‖fromDualZ φ‖ ≤ ‖φ‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (fun z => φ.le_opNorm ⟨z⟩)
        calc ‖ROp (fromLpL c) (fromDualZ φ)‖
            ≤ ‖ROp (fromLpL c)‖ * ‖fromDualZ φ‖ := (ROp (fromLpL c)).le_opNorm _
          _ ≤ ((2 * Real.sqrt 2) * ‖fromLpL c‖) * ‖φ‖ :=
              mul_le_mul (norm_ROp_le (fromLpL c)) hle (norm_nonneg _) (by positivity)
          _ = (2 * Real.sqrt 2) * ‖c‖ * ‖φ‖ := by rw [hnorm_fromLpL])
  -- `SL` is compact because `SOp` maps the closed unit ball into a compact set and `‖fromBidualX u‖ ≤ ‖u‖`.
  have hSL_comp : IsCompactOperator SL :=
    ⟨toLpL '' closure (SOp '' {v : StrongDual ℝ (StrongDual ℝ X) | ‖v‖ ≤ 1}),
      isCompact_closure_SOp_image.image htoLpL_cont,
      Filter.mem_of_superset
        (Metric.closedBall_mem_nhds
          (0 : StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_2} X))) zero_lt_one)
        (fun u hu => ⟨SOp (fromBidualX u),
          subset_closure ⟨fromBidualX u,
            (hnorm_fromBidualX u).trans (by
              rw [Metric.mem_closedBall] at hu
              have hd : dist u (0 : StrongDual LiftR.{u_1} (StrongDual LiftR.{u_1} (LiftVec.{u_2} X))) = ‖u‖ := by
                convert dist_zero_right u
              linarith), rfl⟩, rfl⟩)⟩
  -- Bidual factorization identity for `(SL, RL, TL)`.
  have hRL_SL : ∀ u φ, RL (SL u) φ = u (φ.comp TL) := by
    intro u φ
    apply LiftR.ext
    change ROp (fromLpL (toLpL (SOp (fromBidualX u)))) (fromDualZ φ) = (u (φ.comp TL)).val
    rw [hfrom_to_LpL, ROp_SOp_eq]
    change (u (toDualX ((fromDualZ φ).comp TOp))).val = (u (φ.comp TL)).val
    congr 2
  -- Apply `hmain` to `(LiftR, LiftVec X, LiftVec Z, 1, TL)` and pull back the compact factorization!
  rcases hmain LiftR.{u_1} (LiftVec.{u_2} X) (LiftVec.{u_3} Z) 1 (by simp : (1 : ℝ≥0∞) ≠ ∞) TL
      ⟨SL, RL, hSL_comp, hRL_SL⟩ with ⟨BL, AL, hBL, hALBL⟩
  let B₀ : X →L[ℝ] L1Nat :=
    LinearMap.mkContinuous
      { toFun := fun x => fromLpL (BL ⟨x⟩)
        map_add' := fun x y => by
          ext j
          change ((BL (⟨x⟩ + ⟨y⟩)) j).val = _
          rw [map_add]; rfl
        map_smul' := fun r x => by
          ext j
          change ((BL ((⟨r⟩ : LiftR.{u_1}) • ⟨x⟩)) j).val = _
          rw [map_smul]; rfl }
      ‖BL‖ (fun x => by
        change ‖fromLpL (BL ⟨x⟩)‖ ≤ ‖BL‖ * ‖x‖
        rw [hnorm_fromLpL]; exact BL.le_opNorm ⟨x⟩)
  let A₀ : L1Nat →L[ℝ] Z :=
    LinearMap.mkContinuous
      { toFun := fun c => (AL (toLpL c)).val
        map_add' := fun c d => by
          have h : toLpL (c + d) = toLpL c + toLpL d := by ext j; rfl
          change (AL (toLpL (c + d))).val = (AL (toLpL c)).val + (AL (toLpL d)).val
          rw [h, map_add]; rfl
        map_smul' := fun r c => by
          have h : toLpL (r • c) = (⟨r⟩ : LiftR.{u_1}) • toLpL c := by ext j; rfl
          change (AL (toLpL (r • c))).val = r • (AL (toLpL c)).val
          rw [h, map_smul]; rfl }
      ‖AL‖ (fun c => by
        change ‖AL (toLpL c)‖ ≤ ‖AL‖ * ‖c‖
        rw [← hnorm_toLpL]; exact AL.le_opNorm (toLpL c))
  have hB₀_comp : IsCompactOperator B₀ := by
    rcases hBL with ⟨K, hK, hmem⟩
    have hmk_cont : Continuous (LiftVec.mk : X → LiftVec.{u_2} X) := by
      rw [Metric.continuous_iff]; intro x ε hε; exact ⟨ε, hε, fun y hy => hy⟩
    refine ⟨fromLpL '' K, hK.image hfromLpL_cont, ?_⟩
    have hpre : (LiftVec.mk : X → LiftVec.{u_2} X) ⁻¹' (BL ⁻¹' K) ∈ nhds (0 : X) :=
      hmk_cont.continuousAt.preimage_mem_nhds hmem
    exact Filter.mem_of_superset hpre (fun x hx => ⟨BL ⟨x⟩, hx, rfl⟩)
  have hA₀B₀ : A₀.comp B₀ = TOp := by
    apply ContinuousLinearMap.ext; intro x
    change (AL (toLpL (fromLpL (BL ⟨x⟩)))).val = TOp x
    rw [hto_from_LpL]
    have h := congrArg (fun f : LiftVec.{u_2} X →L[LiftR.{u_1}] LiftVec.{u_3} Z => (f ⟨x⟩).val) hALBL
    exact h
  exact not_exists_compact_factor_TOp ⟨B₀, A₀, hB₀_comp, hA₀B₀⟩

end

end MO220190
end ModDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220190.main) :=
  MO220190.disproof_main

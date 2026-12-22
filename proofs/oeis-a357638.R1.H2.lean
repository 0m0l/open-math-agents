import OMAReductions.R_oeis_a357638_R1
import Mathlib

-- Step oeis-a357638.R1.H2: hypothesis H2 of reduction oeis-a357638.R1
-- Credit: @lettucrisp
-- H2 := (∀ j : ℕ, T j j=1 ∧ T (3*j) j=1)

/-!
Proof idea.  Summing the signs `+,-,-,+,+,-,-,+,...` of the rows over the cells of one column of
height `x` gives `G x = 1, 0, -1, 0` according as `x ≡ 1, 2, 3, 0 (mod 4)`, so the skew sum of a
partition is the sum of `G` over its parts.

* `T j j`: the fibre is `skew = j = Σ parts`; since `x - G x ≥ 0` with equality only at `x = 1`,
  the only partition is `1 + 1 + ... + 1`.
* `T (3j) j`: the fibre is `skew = -j`, so `Σ (x + 3 G x) = 3j - 3j = 0`; since `x + 3 G x ≥ 0`
  with equality only at `x = 3`, the only partition is `3 + 3 + ... + 3`.
-/

open OMA.S_oeis_a357638

/-- The signed number of rows `i < a` (`+` for `i ≡ 0, 3`, `-` for `i ≡ 1, 2` mod 4): it is
`1`, `0`, `-1`, `0` according as `a ≡ 1, 2, 3, 0 (mod 4)`. -/
theorem a357638_rowsum (a : ℕ) :
    (∑ i ∈ Finset.range a, if positive i then (1 : ℤ) else -1) =
      if a % 4 = 1 then 1 else if a % 4 = 3 then -1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [positive, Bool.or_eq_true, beq_iff_eq]
    have h4 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have : (a + 1) % 4 = (a % 4 + 1) % 4 := by omega
    rw [this]
    interval_cases (a % 4) <;> simp

/-- The skew sum only sees each part modulo 4: parts `≡ 1` count `+1`, parts `≡ 3` count `-1`. -/
theorem a357638_skew_aux (N : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ N) :
    (∑ i ∈ Finset.range N,
        if positive i then ((s.countP (i < ·) : ℕ) : ℤ) else -((s.countP (i < ·) : ℕ) : ℤ)) =
      (s.map fun x => if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ x ∈ s, x ≤ N := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ha : a ≤ N := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih hs', ← a357638_rowsum a]
    have hsplit : ∀ i ∈ Finset.range N,
        (if positive i then (((a ::ₘ s).countP (i < ·) : ℕ) : ℤ)
          else -(((a ::ₘ s).countP (i < ·) : ℕ) : ℤ)) =
        (if i < a then (if positive i then (1 : ℤ) else -1) else 0) +
          (if positive i then ((s.countP (i < ·) : ℕ) : ℤ) else -((s.countP (i < ·) : ℕ) : ℤ)) := by
      intro i _
      rw [Multiset.countP_cons]
      by_cases hp : positive i <;> by_cases hi : i < a <;> simp [hp, hi] <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

theorem a357638_skew {n : ℕ} (p : n.Partition) :
    skew p = (p.parts.map fun x => if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0).sum := by
  unfold skew rowLen
  apply a357638_skew_aux
  intro x hx
  rw [← p.parts_sum]
  exact Multiset.le_sum_of_mem hx

theorem a357638_sum {n : ℕ} (p : n.Partition) :
    (p.parts.map (fun x : ℕ => (x : ℤ))).sum = (n : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) p.parts_sum
  rw [Nat.cast_multiset_sum] at h
  exact h

/-- Bounds on the skew sum: `skew ≤ n` and `-3 * skew ≤ n`. -/
theorem a357638_bounds {n : ℕ} (p : n.Partition) : skew p ≤ n ∧ -3 * skew p ≤ n := by
  rw [a357638_skew, ← a357638_sum p]
  constructor
  · apply Multiset.sum_map_le_sum_map
    intro x hx
    have := p.parts_pos hx
    split_ifs <;> omega
  · rw [← Multiset.sum_map_mul_left]
    apply Multiset.sum_map_le_sum_map
    intro x hx
    have := p.parts_pos hx
    split_ifs <;> omega

/-- If a nonnegative weight sums to zero over the parts, every part has weight zero. -/
theorem a357638_all {n : ℕ} (p : n.Partition) (w : ℕ → ℤ) (hw : ∀ x ∈ p.parts, 0 ≤ w x)
    (hs : (p.parts.map w).sum = 0) : ∀ x ∈ p.parts, w x = 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  have hlt : (p.parts.map (fun _ => (0 : ℤ))).sum < (p.parts.map w).sum :=
    Multiset.sum_lt_sum (fun i hi => hw i hi) ⟨x, hx, lt_of_le_of_ne (hw x hx) (Ne.symm hne)⟩
  simp at hlt
  omega

/-- The fibre of a single-valued partition `replicate k a` is a singleton when the weight
`w x = c * x - d * G x` vanishes exactly at `x = a`. -/
theorem a357638_unique (N j a : ℕ) (ha : 0 < a) (hN : N = a * j)
    (target : ℤ) (ht : target = 2 * (j : ℤ) - N)
    (hval : (if a % 4 = 1 then (1 : ℤ) else if a % 4 = 3 then -1 else 0) * j = target)
    (w : ℕ → ℤ) (hw0 : ∀ x, 0 < x → 0 ≤ w x) (hwa : ∀ x, 0 < x → w x = 0 → x = a)
    (hwsum : ∀ q : N.Partition, skew q = target → (q.parts.map w).sum = 0) :
    Nat.card (Fiber N j) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  have hpos : ∀ {i : ℕ}, i ∈ Multiset.replicate j a → 0 < i := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact ha
  have hsum : (Multiset.replicate j a).sum = N := by
    rw [Multiset.sum_replicate, hN, smul_eq_mul, mul_comm]
  let q0 : N.Partition := ⟨Multiset.replicate j a, hpos, hsum⟩
  have hq0 : skew q0 = 2 * (j : ℤ) - N := by
    rw [a357638_skew, ← ht, ← hval]
    simp [q0, Multiset.map_replicate, Multiset.sum_replicate, mul_comm]
  refine ⟨⟨q0, hq0⟩, ?_⟩
  rintro ⟨q, hq⟩
  apply Subtype.ext
  apply Nat.Partition.ext
  show q.parts = Multiset.replicate j a
  have hall := a357638_all q w (fun x hx => hw0 x (q.parts_pos hx)) (hwsum q (by rw [hq, ht]))
  have heq : ∀ x ∈ q.parts, x = a := fun x hx => hwa x (q.parts_pos hx) (hall x hx)
  have hrep : q.parts = Multiset.replicate (Multiset.card q.parts) a :=
    Multiset.eq_replicate.mpr ⟨rfl, heq⟩
  have hcard : Multiset.card q.parts = j := by
    have h1 := q.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_left ha (by rw [mul_comm]; exact h1.trans hN)
  rw [hrep, hcard]

theorem OMA.solution : OMA.R_oeis_a357638_R1.H2 := by
  intro j
  constructor
  · show Nat.card (Fiber j j) = 1
    refine a357638_unique j j 1 one_pos (by ring) j (by ring) (by simp)
      (fun x => (x : ℤ) - (if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0))
      (fun x hx => by split_ifs <;> omega) (fun x hx h => by split_ifs at h <;> omega) ?_
    intro q hq
    rw [Multiset.sum_map_sub, a357638_sum, ← a357638_skew, hq]
    exact sub_self _
  · show Nat.card (Fiber (3 * j) j) = 1
    refine a357638_unique (3 * j) j 3 (by norm_num) (by ring) (-(j : ℤ)) (by push_cast; ring)
      (by simp)
      (fun x => (x : ℤ) + 3 * (if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0))
      (fun x hx => by split_ifs <;> omega) (fun x hx h => by split_ifs at h <;> omega) ?_
    intro q hq
    rw [Multiset.sum_map_add, a357638_sum, Multiset.sum_map_mul_left, ← a357638_skew, hq]
    push_cast
    ring

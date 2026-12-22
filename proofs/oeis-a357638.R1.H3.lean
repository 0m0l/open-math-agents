import OMAReductions.R_oeis_a357638_R1
import Mathlib

-- Step oeis-a357638.R1.H3: hypothesis H3 of reduction oeis-a357638.R1
-- Credit: @lettucrisp
-- H3 := (∀ (j n : ℕ), n≤4*j → T n j=T (4*j-n) j)

/-!
Proof idea.  Summing the signs `+,-,-,+,+,-,-,+,...` of the rows over the cells of one column of
height `x` gives `G x = 1, 0, -1, 0` according as `x ≡ 1, 2, 3, 0 (mod 4)`, so the skew sum of a
partition is the sum of `G` over its parts.

The involution `σ` of the positive integers swapping `4k+1 ↔ 4k+3` (fixing even numbers) satisfies
`σ x = x + 2 G x` and `G (σ x) = - G x`.  Applied to every part, it sends a partition of `n` with
skew `s` to a partition of `n + 2 s` with skew `-s`.  With `s = 2j - n` this is a bijection between
the fibres `Fiber n j` and `Fiber (4j - n) j`.
-/

open OMA.S_oeis_a357638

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

/-- The involution `4k+1 ↔ 4k+3`. -/
def a357638_sigma (x : ℕ) : ℕ := if x % 4 = 1 then x + 2 else if x % 4 = 3 then x - 2 else x

theorem a357638_sigma_sigma (x : ℕ) : a357638_sigma (a357638_sigma x) = x := by
  unfold a357638_sigma
  split_ifs <;> omega

theorem a357638_sigma_pos {x : ℕ} (hx : 0 < x) : 0 < a357638_sigma x := by
  unfold a357638_sigma
  split_ifs <;> omega

theorem a357638_sigma_cast (x : ℕ) :
    ((a357638_sigma x : ℕ) : ℤ) =
      (x : ℤ) + 2 * (if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0) := by
  unfold a357638_sigma
  split_ifs <;> omega

theorem a357638_sigma_G (x : ℕ) :
    (if a357638_sigma x % 4 = 1 then (1 : ℤ) else if a357638_sigma x % 4 = 3 then -1 else 0) =
      -(if x % 4 = 1 then (1 : ℤ) else if x % 4 = 3 then -1 else 0) := by
  unfold a357638_sigma
  split_ifs <;> omega

theorem a357638_sum_sigma {a : ℕ} (p : a.Partition) :
    (((p.parts.map a357638_sigma).sum : ℕ) : ℤ) = (a : ℤ) + 2 * skew p := by
  rw [Nat.cast_multiset_sum, Multiset.map_map, a357638_skew, ← a357638_sum p,
    ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  exact a357638_sigma_cast x

/-- Apply `σ` to every part. -/
def a357638_flip {a b : ℕ} (p : a.Partition) (h : (a : ℤ) + 2 * skew p = b) : b.Partition where
  parts := p.parts.map a357638_sigma
  parts_pos := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hi
    exact a357638_sigma_pos (p.parts_pos hx)
  parts_sum := by
    have := (a357638_sum_sigma p).trans h
    exact_mod_cast this

theorem a357638_skew_flip {a b : ℕ} (p : a.Partition) (h : (a : ℤ) + 2 * skew p = b) :
    skew (a357638_flip p h) = - skew p := by
  rw [a357638_skew, a357638_skew]
  change ((p.parts.map a357638_sigma).map _).sum = _
  rw [Multiset.map_map, ← Multiset.sum_map_neg]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  exact a357638_sigma_G x

theorem a357638_flip_flip {a b : ℕ} (p : a.Partition) (h : (a : ℤ) + 2 * skew p = b)
    (h' : (b : ℤ) + 2 * skew (a357638_flip p h) = a) : a357638_flip (a357638_flip p h) h' = p := by
  apply Nat.Partition.ext
  change ((p.parts.map a357638_sigma).map a357638_sigma) = p.parts
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p.parts]
  apply Multiset.map_congr rfl
  intro x _
  exact a357638_sigma_sigma x

theorem OMA.solution : OMA.R_oeis_a357638_R1.H3 := by
  intro j n hn
  unfold T
  apply Nat.card_congr
  exact
    { toFun := fun q => ⟨a357638_flip q.1 (by rw [q.2]; omega),
        by rw [a357638_skew_flip, q.2]; omega⟩
      invFun := fun r => ⟨a357638_flip r.1 (by rw [r.2]; omega),
        by rw [a357638_skew_flip, r.2]; omega⟩
      left_inv := fun q => by
        apply Subtype.ext
        apply a357638_flip_flip
        case h => rw [q.2]; omega
        case h' => rw [a357638_skew_flip, q.2]; omega
      right_inv := fun r => by
        apply Subtype.ext
        apply a357638_flip_flip
        case h => rw [r.2]; omega
        case h' => rw [a357638_skew_flip, r.2]; omega }

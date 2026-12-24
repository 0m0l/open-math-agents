import OMAReductions.R_oeis_a000079_R1_H4_R1

-- Step: oeis-a000079.R1.H4.R1.H1
-- Credit: @EtienneLefranc
-- Credit: @science-prince
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170386
-- Exact first descent for all 70 residue families, with sharp bounds.
-- Each finite certificate is checked by decide in Lean's kernel.
-- This proves this reduction step only, not the Collatz conjecture.

open OMA.S_oeis_a000079

namespace OMA.HailstoneCertificate

/-- Symbolic iteration of an affine family. An odd coefficient means that the
next parity is not uniform across the family, so the certificate stops. -/
def trace : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, b => some (a, b)
  | k + 1, a, b =>
    if a % 2 = 0 then
      if b % 2 = 0 then trace k (a / 2) (b / 2)
      else trace k (3 * a) (3 * b + 1)
    else none

/-- Every successful trace is an exact identity for every member of the family. -/
theorem trace_sound (k a b A B : ℕ) (h : trace k a b = some (A, B)) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) = A * t + B := by
  induction k generalizing a b with
  | zero =>
      simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ k ih =>
      by_cases ha : a % 2 = 0
      · have hm : a * t = 2 * ((a / 2) * t) := by
          have he : a = 2 * (a / 2) := by omega
          conv_lhs => rw [he]
          ring
        by_cases hb : b % 2 = 0
        · simp only [trace, if_pos ha, if_pos hb] at h
          have hs : hailstoneStep (a * t + b) = (a / 2) * t + b / 2 := by
            unfold hailstoneStep
            rw [if_pos (by omega)]
            omega
          rw [Function.iterate_succ_apply, hs]
          exact ih (a / 2) (b / 2) h
        · simp only [trace, if_pos ha, if_neg hb] at h
          have hs : hailstoneStep (a * t + b) = (3 * a) * t + (3 * b + 1) := by
            unfold hailstoneStep
            rw [if_neg (by omega)]
            ring
          rw [Function.iterate_succ_apply, hs]
          exact ih (3 * a) (3 * b + 1) h
      · simp only [trace, if_neg ha, reduceCtorEq] at h

theorem trace_descent (k a b A B t : ℕ) (h : trace k a b = some (A, B))
    (ha : A ≤ a) (hb : B < b) : hailstoneStep^[k] (a * t + b) < a * t + b := by
  rw [trace_sound k a b A B h t]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t ha) hb

end OMA.HailstoneCertificate

open OMA.S_oeis_a000079

namespace OMA.HailstoneCertificate

def drops (a b k : ℕ) : Bool :=
  match trace k a b with
  | none => false
  | some (A, B) => decide (A ≤ a ∧ B < b)

def stays (a b k : ℕ) : Bool :=
  match trace k a b with
  | none => false
  | some (A, B) => decide (a ≤ A ∧ b ≤ B)

theorem drops_sound (a b k : ℕ) (h : drops a b k = true) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) < a * t + b := by
  unfold drops at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : A ≤ a ∧ B < b := of_decide_eq_true h
    exact trace_descent k a b A B t ht hp.1 hp.2

theorem stays_sound (a b k : ℕ) (h : stays a b k = true) (t : ℕ) :
    a * t + b ≤ hailstoneStep^[k] (a * t + b) := by
  unfold stays at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : a ≤ A ∧ b ≤ B := of_decide_eq_true h
    rw [trace_sound k a b A B ht t]
    exact Nat.add_le_add (Nat.mul_le_mul_right t hp.1) hp.2

def firstDrop (a b k : ℕ) : Bool :=
  drops a b k && (List.range k).all (stays a b)

theorem firstDrop_sound (a b k : ℕ) (h : firstDrop a b k = true) (t : ℕ) :
    hailstoneStep^[k] (a * t + b) < a * t + b ∧
      ∀ j < k, a * t + b ≤ hailstoneStep^[j] (a * t + b) := by
  have hh : drops a b k = true ∧ (List.range k).all (stays a b) = true := by
    simpa only [firstDrop, Bool.and_eq_true] using h
  refine ⟨drops_sound a b k hh.1 t, ?_⟩
  intro j hj
  exact stays_sound a b j (List.all_eq_true.mp hh.2 j (List.mem_range.mpr hj)) t

def contracts (m r k U C : ℕ) : Bool :=
  match trace k m r with
  | none => false
  | some (A, B) => decide (A ≤ U ∧ m * B ≤ U * r + C)

theorem contracts_sound (m r k U C : ℕ) (h : contracts m r k U C = true) (t : ℕ) :
    m * hailstoneStep^[k] (m * t + r) ≤ U * (m * t + r) + C := by
  unfold contracts at h
  split at h
  · contradiction
  · rename_i A B ht
    have hp : A ≤ U ∧ m * B ≤ U * r + C := of_decide_eq_true h
    rw [trace_sound k m r A B ht t]
    nlinarith [Nat.mul_le_mul_left m (Nat.mul_le_mul_right t hp.1)]

end OMA.HailstoneCertificate

namespace OMA.HailstoneCertificate

/-- Pairs of residue and exact first descent time, in ordinary hailstone steps. -/
def schedule : List (ℕ × ℕ) :=
  [(191, 21), (255, 21), (287, 16), (383, 19), (543, 21), (575, 16),
    (735, 16), (799, 21), (1087, 19), (1215, 21), (1247, 21), (1311, 16),
    (1567, 21), (1599, 16), (1727, 21), (1759, 16), (1823, 19), (1855, 19),
    (1983, 21), (2015, 21), (2079, 21), (2239, 19), (2271, 21), (2335, 16),
    (2431, 21), (2591, 19), (2623, 16), (2783, 16), (2975, 19), (3039, 21),
    (3135, 21), (3295, 19), (3359, 16), (3455, 21), (3551, 21), (3647, 16),
    (3807, 16), (3903, 21), (3967, 21), (4063, 19), (4159, 21), (4223, 21),
    (4383, 16), (4479, 19), (4671, 16), (4831, 16), (4927, 21), (5023, 21),
    (5183, 19), (5407, 16), (5439, 21), (5695, 16), (5855, 16), (5919, 19),
    (5951, 19), (6047, 21), (6335, 19), (6431, 16), (6559, 21), (6687, 19),
    (6719, 16), (6815, 21), (6879, 16), (7071, 19), (7391, 19), (7455, 16),
    (7743, 16), (7903, 16), (7967, 21), (8159, 19)]

def residues : List ℕ := schedule.map Prod.fst

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem schedule_checked : ∀ p ∈ schedule,
    p.2 ≤ 21 ∧ firstDrop 8192 p.1 p.2 = true ∧
      contracts 8192 p.1 p.2 6561 10433 = true := by
  decide

/-- The first descent time, its minimality, and a quantitative contraction. -/
theorem first_descent (n : ℕ) (h : n % 8192 ∈ residues) :
    ∃ k : ℕ, k ≤ 21 ∧ hailstoneStep^[k] n < n ∧
      (∀ j < k, n ≤ hailstoneStep^[j] n) ∧
      8192 * hailstoneStep^[k] n ≤ 6561 * n + 10433 := by
  obtain ⟨⟨r, k⟩, hm, he⟩ := List.mem_map.mp h
  change r = n % 8192 at he
  have hc := schedule_checked (r, k) hm
  have hn : 8192 * (n / 8192) + r = n := by
    rw [he]
    exact Nat.div_add_mod n 8192
  have hd := firstDrop_sound 8192 r k hc.2.1 (n / 8192)
  have hb := contracts_sound 8192 r k 6561 10433 hc.2.2 (n / 8192)
  rw [hn] at hd hb
  exact ⟨k, hc.1, hd.1, hd.2, hb⟩

/-- The family containing 191 attains the uniform upper bound. -/
theorem sharp_witness :
    (∀ j : Fin 21, 191 ≤ hailstoneStep^[j.val] 191) ∧
      hailstoneStep^[21] 191 = 154 := by
  decide

/-- Twenty-one is the least uniform ordinary-step bound for these classes. -/
theorem optimal_uniform_bound (K : ℕ) :
    (∀ n : ℕ, n % 8192 ∈ residues →
      ∃ k : ℕ, k ≤ K ∧ hailstoneStep^[k] n < n) ↔ 21 ≤ K := by
  constructor
  · intro h
    by_contra hK
    obtain ⟨k, hk, hd⟩ := h 191 (by decide)
    have ht : k < 21 := by omega
    exact (not_lt_of_ge (sharp_witness.1 ⟨k, ht⟩)) hd
  · intro hK n hn
    obtain ⟨k, hk, hd, _, _⟩ := first_descent n hn
    exact ⟨k, le_trans hk hK, hd⟩

/-- The contraction's additive constant is attained at the first descent. -/
theorem contraction_witness :
    firstDrop 8192 1247 21 = true ∧
      hailstoneStep^[21] 1247 = 1000 ∧
      8192 * hailstoneStep^[21] 1247 = 6561 * 1247 + 10433 := by
  decide

/-- No smaller nonnegative constant works at every first descent. -/
theorem optimal_contraction_constant (C : ℕ)
    (h : ∀ n k : ℕ, n % 8192 ∈ residues →
      hailstoneStep^[k] n < n → (∀ j < k, n ≤ hailstoneStep^[j] n) →
      8192 * hailstoneStep^[k] n ≤ 6561 * n + C) : 10433 ≤ C := by
  have hd := firstDrop_sound 8192 1247 21 contraction_witness.1 0
  simp only [Nat.mul_zero, Nat.zero_add] at hd
  have hc := h 1247 21 (by decide) hd.1 hd.2
  rw [contraction_witness.2.1] at hc
  omega

end OMA.HailstoneCertificate

theorem OMA.solution : OMA.R_oeis_a000079_R1_H4_R1.H1 := by
  intro n _ _ h
  change n % 8192 ∈ OMA.HailstoneCertificate.residues at h
  obtain ⟨k, _, hd, _, _⟩ := OMA.HailstoneCertificate.first_descent n h
  exact ⟨k, hd⟩

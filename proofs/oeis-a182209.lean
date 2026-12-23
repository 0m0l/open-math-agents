import OMAStatements.S_oeis_a182209

/-!
Shevelev's S₃ criterion for A182209 and A209554. Statement and first proof by
@ishaanko (#56702, #62674). The five-bit classification and the seven-step
bound are from @ANaka (site receipt 52076, a158fdfcf8ef). This shorter proof
by @science-prince uses a binary digit recursion and localizes every obstruction to the last four starts.
-/

namespace OMA.HammingBlocks
open OMA.S_oeis_a182209 Nat

private lemma cut (a b : ℕ) :
    D a b = D (a % 32) (b % 32) + D (a / 32) (b / 32) := by
  let w (x : ℕ) := (digits 2 x).sum
  have step (x : ℕ) : w x = x % 2 + w (x / 2) := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · rfl
    simp only [w, digits_def' one_lt_two h, List.sum_cons]
  have split (x k : ℕ) : w x = w (x % 2 ^ k) + w (x / 2 ^ k) := by
    induction k generalizing x with
    | zero => simp [w, Nat.mod_one]
    | succ k ih =>
      rw [Nat.pow_succ', step x, step (x % _), mod_mul_right_mod, mod_mul_right_div_self,
        ← Nat.div_div_eq_div_mul, ih (x / 2), add_assoc]
  simpa only [D, w, xor_mod_two_pow, xor_div_two_pow] using split (a ^^^ b) 5

private lemma same {a b : ℕ} (h : a / 32 = b / 32) :
    D a b = D (a % 32) (b % 32) := by rw [cut, h]; simp [D]

/-- Every failing endpoint has a counterexample among its four predecessors. -/
theorem failure (n : ℕ) (hc : 1 < n % 32) : ∃ m < n,
    n ≤ m + 4 ∧ 2 ≤ D m n ∧ D m n ≤ 3 ∧ ∀ s < n, m < s → D m s ≠ D m n := by
  have bad : ∀ c < 32, 1 < c → ∃ r < c,
      c ≤ r + 4 ∧ 2 ≤ D r c ∧ D r c ≤ 3 ∧ ∀ s < c, r < s → D r s ≠ D r c := by decide +kernel
  obtain ⟨r, hr, h4, hd, hu, stop⟩ := bad _ (mod_lt n (by decide)) hc
  let m := n - n % 32 + r
  have e : m % 32 = r := by omega
  refine ⟨m, by omega, by omega, ?_⟩
  rw [same (a := m) (b := n) (by omega), e]
  refine ⟨hd, hu, fun s hs h => ?_⟩
  rw [same (a := m) (b := s) (by omega), e]
  exact stop _ (by omega) (by omega)

/-- The bound four is sharp even for odd endpoints. -/
theorem sharp : ∀ m < 17, 17 ≤ m + 3 → 2 ≤ D m 17 → D m 17 ≤ 3 →
    ∃ s < 17, m < s ∧ D m s = D m 17 := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/proofs/oeis-a182209.lean#L46-L88 (via LTS Wiki)
theorem nearby {n m : ℕ} (hc : n % 32 ≤ 1) (hm : m < n)
    (hd : 2 ≤ D m n) (hu : D m n ≤ 3) :
    ∃ j : Fin 8, 0 < j.val ∧ m + j.val < n ∧ D m (m + j.val) = D m n := by
  have q : m / 32 < n / 32 := by
    by_contra! he
    rw [same (a := m) (b := n) (by omega)] at hd
    have small : ∀ i < 2, ∀ k < 2, D i k ≤ 1 := by decide
    have := small (m % 32) (by omega) (n % 32) (by omega)
    omega
  have lt : D (m % 32) (n % 32) < D m n := by
    rw [cut m n, lt_add_iff_pos_right]
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem _, pos_of_ne_zero (getLast_digit_ne_zero 2 (Nat.xor_ne_zero_iff.2 q.ne))⟩
  have jump : ∀ (r : Fin 32) (c : Fin 2) (d : Fin 4), 2 ≤ d.val → D r c < d.val →
      ∃ j : Fin 8, 0 < j.val ∧ r.val + j.val < 32 ∧ D r (r.val + j.val) = d.val := by decide +kernel
  obtain ⟨j, hj, bound, eq⟩ := jump ⟨m % 32, by omega⟩ ⟨n % 32, by omega⟩
    ⟨D m n, by omega⟩ hd lt
  change m % 32 + j.val < 32 at bound
  refine ⟨j, hj, by omega, ?_⟩
  rw [same (a := m) (b := m + j.val) (by omega), show (m + j.val) % 32 = m % 32 + j.val by omega]
  exact eq

theorem classify (n : ℕ) : S 3 n ↔ n % 32 ≤ 1 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨m, hm, _, hd, hu, stop⟩ := failure n hc
    obtain ⟨s, hs, hsn, e⟩ := h m hm hd hu
    exact stop s hsn hs e
  · intro hc m hm hd hu
    obtain ⟨j, hj, lt, eq⟩ := nearby hc hm hd hu
    exact ⟨_, by omega, lt, eq⟩

end OMA.HammingBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a182209.main := by
  rintro n ⟨u, hu⟩ _
  rw [OMA.HammingBlocks.classify]
  exact ⟨fun _ => ⟨n / 32, by omega⟩, by rintro ⟨t, rfl⟩; omega⟩

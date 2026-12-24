import OMAReductions.R_oeis_a030127_R2

-- Step oeis-a030127.R2.H1: hypothesis H1 of reduction oeis-a030127.R2
-- Credit: @josephabickel

namespace OeisA030127R2H1

private lemma two_pow_zmod3 (r : ℕ) :
    ((2 : ZMod 3) ^ r) = if r % 2 = 0 then 1 else 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ, ih]
    by_cases h : r % 2 = 0
    · have h' : (r + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (r + 1) % 2 = 0 := by omega
      simp [h, h']; decide

private lemma sum_Icc_split_first {α : Type*} [AddCommMonoid α] (a b : ℕ) (h : a ≤ b) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc a b, f j = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  have h1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert]
  simp only [Finset.mem_Icc]; omega

private lemma sum_Icc_split_last {α : Type*} [AddCommMonoid α] (a b : ℕ) (ha : a ≤ b) (hb : 1 ≤ b)
    (f : ℕ → α) :
    ∑ j ∈ Finset.Icc a b, f j = (∑ j ∈ Finset.Icc a (b - 1), f j) + f b := by
  cases b with
  | zero => omega
  | succ b' =>
    have h1 : Finset.Icc a (b' + 1) = insert (b' + 1) (Finset.Icc a b') := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert, add_comm]
    · simp only [Nat.add_sub_cancel]
    · simp only [Finset.mem_Icc]; omega

private lemma sum_Icc_shift_one {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j = ∑ j ∈ Finset.Icc a b, f (j + 1) := by
  refine Finset.sum_nbij' (fun x => x - 1) (fun y => y + 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; omega
  · intro y _; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx; congr 1; omega

end OeisA030127R2H1

open OeisA030127R2H1 in
theorem OMA.solution : OMA.R_oeis_a030127_R2.H1 := by
  intro n hn h12 S hinit hrec ⟨z, hz⟩
  set k : ℕ := n / 2 with hk_def
  have hn_eq : n = 2 * k := by omega
  have hk_ge : 6 ≤ k := by omega
  have hk_even : k % 2 = 0 := by omega
  have hk_mod3 : k % 3 = 0 := by omega
  -- Lift S(m) for m < 2n to an integer sequence T
  have hint := HannaSomos.Common.integral_before hn hinit hrec
  let T : ℕ → ℤ := fun m => if h : m < 2 * n then (hint m h).choose else 0
  have hST : ∀ m, m < 2 * n → S m = (T m : ℚ) := fun m hm => by
    simp only [T, dif_pos hm]
    exact (hint m hm).choose_spec
  have hT_init : ∀ i, i < n → T i = 1 := by
    intro i hi
    have hq : (T i : ℚ) = (1 : ℤ) := by rw [← hST i (by omega), hinit i hi]; norm_num
    exact_mod_cast hq
  have hT_rec : ∀ m, n ≤ m → m < 2 * n →
      T m = ∑ j ∈ Finset.Icc 1 k, T (m - j) * T (m - n + j) := by
    intro m hm1 hm2
    have hq : (T m : ℚ) = ((∑ j ∈ Finset.Icc 1 k, T (m - j) * T (m - n + j) : ℤ) : ℚ) := by
      rw [← hST m hm2, hrec m hm1, hinit (m - n) (by omega), div_one]
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [hST (m - j) (by omega), hST (m - n + j) (by omega)]
    exact_mod_cast hq
  -- Closed form on the first half: T (n + r) = 2^r * (k - 1) + 1 for r < k
  have hT_lin : ∀ r, r < k → T (n + r) = 2 ^ r * ((k : ℤ) - 1) + 1 := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [add_zero, hT_rec n le_rfl (by omega)]
      have hterm : ∀ j ∈ Finset.Icc 1 k, T (n - j) * T (n - n + j) = 1 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n - j) (by omega), hT_init (n - n + j) (by omega), one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one, pow_zero, one_mul]
      omega
    | succ r ih =>
      intro hr
      have h_prev : T (n + r) = ∑ j ∈ Finset.Icc 1 k, T (n + r - j) := by
        rw [hT_rec (n + r) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + r - n + j) (by omega), mul_one]
      have h_curr : T (n + (r + 1)) = ∑ j ∈ Finset.Icc 1 k, T (n + r + 1 - j) := by
        rw [hT_rec (n + (r + 1)) (by omega) (by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + (r + 1) - n + j) (by omega), mul_one]
        rfl
      rw [sum_Icc_split_first 1 k (by omega)] at h_curr
      have hshift : ∑ j ∈ Finset.Icc 2 k, T (n + r + 1 - j) =
          ∑ j ∈ Finset.Icc 1 (k - 1), T (n + r - j) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1]
        rw [sum_Icc_shift_one 1 (k - 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; omega
      rw [sum_Icc_split_last 1 k (by omega) (by omega)] at h_prev
      have hlast : T (n + r - k) = 1 := hT_init (n + r - k) (by omega)
      have hfirst : T (n + r + 1 - 1) = T (n + r) := rfl
      have hstep : T (n + (r + 1)) = 2 * T (n + r) - 1 := by
        rw [h_curr, hfirst, hshift]
        linarith [h_prev, hlast]
      rw [hstep, ih (by omega), pow_succ']
      ring
  -- Modulo 3 on the first half: (T (n + r) : ZMod 3) = if r % 2 = 0 then 0 else 2
  have hk_z3 : (k : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff k 3).mpr (by omega)
  have hT_z3 : ∀ r, r < k → ((T (n + r) : ℤ) : ZMod 3) = if r % 2 = 0 then 0 else 2 := by
    intro r hr
    rw [hT_lin r hr]
    push_cast
    rw [hk_z3, two_pow_zmod3 r]
    split_ifs <;> decide
  -- Compute T (n + k) = 2 * T (n + k - 1) - k - 1 + k^2, hence (T (n + k) : ZMod 3) = 0
  have hT_nk_z3 : ((T (n + k) : ℤ) : ZMod 3) = 0 := by
    have h_nk : T (n + k) = (∑ j ∈ Finset.Icc 1 (k - 1), T (n + k - j)) + T n * T n := by
      rw [hT_rec (n + k) (by omega) (by omega), sum_Icc_split_last 1 k (by omega) (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + k - n + j) (by omega), mul_one]
      · congr 1
        · congr 1; omega
        · congr 1; omega
    rw [sum_Icc_split_first 1 (k - 1) (by omega)] at h_nk
    have hshift : ∑ j ∈ Finset.Icc 2 (k - 1), T (n + k - j) =
        ∑ j ∈ Finset.Icc 1 (k - 2), T (n + k - 1 - j) := by
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk2]
      rw [sum_Icc_shift_one 1 (k - 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; omega
    have h_prev : T (n + k - 1) = (∑ j ∈ Finset.Icc 1 (k - 2), T (n + k - 1 - j)) + T n + 1 := by
      rw [hT_rec (n + k - 1) (by omega) (by omega)]
      have h1 : ∀ j ∈ Finset.Icc 1 k, T (n + k - 1 - j) * T (n + k - 1 - n + j) = T (n + k - 1 - j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [hT_init (n + k - 1 - n + j) (by omega), mul_one]
      rw [Finset.sum_congr rfl h1, sum_Icc_split_last 1 k (by omega) (by omega),
          sum_Icc_split_last 1 (k - 1) (by omega) (by omega)]
      have heq1 : n + k - 1 - (k - 1) = n := by omega
      have heq2 : T (n + k - 1 - k) = 1 := hT_init (n + k - 1 - k) (by omega)
      have heq3 : k - 1 - 1 = k - 2 := by omega
      rw [heq1, heq2, heq3]
    have hTn : T n = k := by simpa using hT_lin 0 (by omega)
    have hrel : T (n + k) = 2 * T (n + k - 1) - (k : ℤ) - 1 + (k : ℤ) * (k : ℤ) := by
      rw [h_nk, hshift, hTn]
      have : T (n + k - 1) = (∑ j ∈ Finset.Icc 1 (k - 2), T (n + k - 1 - j)) + (k : ℤ) + 1 := by
        rw [hTn] at h_prev; exact h_prev
      linarith
    have hcast : ((T (n + k) : ℤ) : ZMod 3) =
        2 * ((T (n + k - 1) : ℤ) : ZMod 3) - (k : ZMod 3) - 1 + (k : ZMod 3) * (k : ZMod 3) := by
      rw [hrel]; push_cast; ring
    have hprev_z3 : ((T (n + k - 1) : ℤ) : ZMod 3) = 2 := by
      have h1 : n + k - 1 = n + (k - 1) := by omega
      rw [h1, hT_z3 (k - 1) (by omega)]
      have hodd : (k - 1) % 2 ≠ 0 := by omega
      simp [hodd]
    rw [hcast, hprev_z3, hk_z3]
    decide
  -- Relate k * z to num2n = ∑ j ∈ Icc 1 k, T (2n - j) * T (n + j)
  let num2n : ℤ := ∑ j ∈ Finset.Icc 1 k, T (2 * n - j) * T (n + j)
  have hkz : (k : ℤ) * z = num2n := by
    have hSn : S n = (k : ℚ) := by
      rw [hST n (by omega)]
      have hTn : T n = k := by simpa using hT_lin 0 (by omega)
      rw [hTn]; norm_cast
    have hk_ne : (k : ℚ) ≠ 0 := by positivity
    have hrec2n := hrec (2 * n) (by omega)
    rw [hz, show 2 * n - n = n by omega, hSn] at hrec2n
    have hmul : (z : ℚ) * (k : ℚ) = ∑ j ∈ Finset.Icc 1 k, S (2 * n - j) * S (n + j) := by
      rw [hrec2n, div_mul_cancel₀ _ hk_ne]
    have hq : (((k : ℤ) * z : ℤ) : ℚ) = (num2n : ℚ) := by
      have hsum : ∑ j ∈ Finset.Icc 1 k, S (2 * n - j) * S (n + j) = (num2n : ℚ) := by
        simp only [num2n]; push_cast
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hST (2 * n - j) (by omega), hST (n + j) (by omega)]
      push_cast
      linarith [hmul, hsum]
    exact_mod_cast hq
  -- Compare T (2n - 1) and num2n modulo 3: num2n ≡ 3 * T (2n - 1) - 1 ≡ 2 (mod 3)!
  let M : ZMod 3 := ∑ j ∈ Finset.Icc 1 (k - 2),
    ((T (2 * n - 1 - j) : ℤ) : ZMod 3) * ((T (n - 1 + j) : ℤ) : ZMod 3)
  have hT2n1_z3 : ((T (2 * n - 1) : ℤ) : ZMod 3) = M + 1 := by
    have h1 := hT_rec (2 * n - 1) (by omega) (by omega)
    rw [sum_Icc_split_last 1 k (by omega) (by omega),
        sum_Icc_split_last 1 (k - 1) (by omega) (by omega)] at h1
    have hcast : ((T (2 * n - 1) : ℤ) : ZMod 3) =
        (∑ j ∈ Finset.Icc 1 (k - 2),
          ((T (2 * n - 1 - j) : ℤ) : ZMod 3) * ((T (2 * n - 1 - n + j) : ℤ) : ZMod 3)) +
        ((T (2 * n - 1 - (k - 1)) : ℤ) : ZMod 3) * ((T (2 * n - 1 - n + (k - 1)) : ℤ) : ZMod 3) +
        ((T (2 * n - 1 - k) : ℤ) : ZMod 3) * ((T (2 * n - 1 - n + k) : ℤ) : ZMod 3) := by
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [h1, hk2]; push_cast; rfl
    rw [hcast]
    have hmid : (∑ j ∈ Finset.Icc 1 (k - 2),
          ((T (2 * n - 1 - j) : ℤ) : ZMod 3) * ((T (2 * n - 1 - n + j) : ℤ) : ZMod 3)) = M := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 3; omega
    have hkm1 : ((T (2 * n - 1 - (k - 1)) : ℤ) : ZMod 3) = 0 := by
      have : 2 * n - 1 - (k - 1) = n + k := by omega
      rw [this, hT_nk_z3]
    have hk_term1 : ((T (2 * n - 1 - k) : ℤ) : ZMod 3) = 2 := by
      have : 2 * n - 1 - k = n + (k - 1) := by omega
      rw [this, hT_z3 (k - 1) (by omega)]
      have hodd : (k - 1) % 2 ≠ 0 := by omega
      simp [hodd]
    have hk_term2 : ((T (2 * n - 1 - n + k) : ℤ) : ZMod 3) = 2 := by
      have : 2 * n - 1 - n + k = n + (k - 1) := by omega
      rw [this, hT_z3 (k - 1) (by omega)]
      have hodd : (k - 1) % 2 ≠ 0 := by omega
      simp [hodd]
    rw [hmid, hkm1, zero_mul, add_zero, hk_term1, hk_term2]
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    rw [h22]
  have hnum_z3 : (num2n : ZMod 3) = 2 * ((T (2 * n - 1) : ℤ) : ZMod 3) + M := by
    have h1 : num2n = T (2 * n - 1) * T (n + 1) +
        (∑ j ∈ Finset.Icc 2 (k - 1), T (2 * n - j) * T (n + j)) +
        T (2 * n - k) * T (n + k) := by
      dsimp only [num2n]
      rw [sum_Icc_split_last 1 k (by omega) (by omega),
          sum_Icc_split_first 1 (k - 1) (by omega)]
    have hcast : (num2n : ZMod 3) =
        ((T (2 * n - 1) : ℤ) : ZMod 3) * ((T (n + 1) : ℤ) : ZMod 3) +
        (∑ j ∈ Finset.Icc 2 (k - 1), ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3)) +
        ((T (2 * n - k) : ℤ) : ZMod 3) * ((T (n + k) : ℤ) : ZMod 3) := by
      rw [h1]; push_cast; rfl
    rw [hcast, hT_nk_z3, mul_zero, add_zero]
    have hTn1 : ((T (n + 1) : ℤ) : ZMod 3) = 2 := by
      rw [hT_z3 1 (by omega)]; decide
    have hmid : (∑ j ∈ Finset.Icc 2 (k - 1),
          ((T (2 * n - j) : ℤ) : ZMod 3) * ((T (n + j) : ℤ) : ZMod 3)) = M := by
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [hk2]
      rw [sum_Icc_shift_one 1 (k - 2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hidx1 : 2 * n - (j + 1) = 2 * n - 1 - j := by omega
      have hidx2 : n - 1 + j = n + (j - 1) := by omega
      rw [hidx1, hidx2, hT_z3 (j + 1) (by omega), hT_z3 (j - 1) (by omega)]
      have hpar : (j + 1) % 2 = (j - 1) % 2 := by omega
      rw [hpar]
    rw [hTn1, hmid, mul_comm ((T (2 * n - 1) : ℤ) : ZMod 3) 2]
  have hnum_eq2 : (num2n : ZMod 3) = 2 := by
    rw [hnum_z3, hT2n1_z3]
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc 2 * (M + 1) + M = 3 * M + 2 := by ring
      _ = 0 * M + 2 := by rw [h3]
      _ = 2 := by ring
  have hnum_eq0 : (num2n : ZMod 3) = 0 := by
    have hk_z3' : (k : ZMod 3) = 0 := by simpa using hk_z3
    rw [← hkz]; push_cast; rw [hk_z3', zero_mul]
  rw [hnum_eq0] at hnum_eq2
  exact absurd hnum_eq2 (by decide)

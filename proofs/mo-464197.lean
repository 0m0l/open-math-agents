import OMAStatements.S_mo_464197
import Mathlib

namespace OMA.P464197

open OMA.S_mo_464197

noncomputable def mfun (x : ℤ) : ℝ :=
  if 0 ≤ x then (3 / 7) * (4:ℝ) ^ (-x) else (3 / 7) * (2:ℝ) ^ x

lemma m_pos (x : ℤ) : 0 < mfun x := by
  unfold mfun
  split_ifs <;> positivity

lemma m_hasSum : HasSum mfun 1 := by
  have h1 : HasSum (fun n : ℕ => mfun (n : ℤ)) ((3 / 7) * (1 - 1 / 4)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (3 / 7 : ℝ)
    have e : (fun n : ℕ => mfun (n : ℤ)) = fun n : ℕ => 3 / 7 * (1 / 4 : ℝ) ^ n := by
      funext n
      unfold mfun
      rw [if_pos (Int.natCast_nonneg n), zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [e]
    exact h
  have h2 : HasSum (fun n : ℕ => mfun (-((n : ℤ) + 1))) ((3 / 7) * ((1 / 2) * (1 - 1 / 2)⁻¹)) := by
    have h := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)).mul_left (3 / 7 : ℝ)
    have e : (fun n : ℕ => mfun (-((n : ℤ) + 1))) =
        fun n : ℕ => 3 / 7 * (1 / 2 * (1 / 2 : ℝ) ^ n) := by
      funext n
      unfold mfun
      have hneg : ¬ (0 ≤ -((n : ℤ) + 1)) := by omega
      rw [if_neg hneg, zpow_neg, ← Nat.cast_succ, zpow_natCast, pow_succ, one_div, inv_pow]
      field_simp
    rw [e]
    exact h
  have h3 := HasSum.of_nat_of_neg_add_one h1 h2
  convert h3 using 1
  norm_num

lemma m_add_one (x : ℤ) : mfun (x + 1) ≤ 2 * mfun x := by
  unfold mfun
  by_cases h : 0 ≤ x
  · have h' : 0 ≤ x + 1 := by omega
    rw [if_pos h, if_pos h', neg_add, zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
    have hp : (0:ℝ) < (4:ℝ) ^ (-x) := by positivity
    have e41 : (4:ℝ) ^ (-1 : ℤ) = 1 / 4 := by norm_num
    rw [e41]
    generalize (4:ℝ) ^ (-x) = w at hp ⊢
    linarith
  · by_cases h1 : x = -1
    · subst h1
      norm_num
    · have h' : ¬ (0 ≤ x + 1) := by omega
      rw [if_neg h, if_neg h', zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      have hp : (0:ℝ) < (2:ℝ) ^ x := by positivity
      norm_num
      nlinarith

lemma m_sub_one (x : ℤ) : mfun (x - 1) ≤ 4 * mfun x := by
  unfold mfun
  by_cases h : 0 ≤ x
  · by_cases h1 : x = 0
    · subst h1
      norm_num
    · have h' : 0 ≤ x - 1 := by omega
      rw [if_pos h, if_pos h', neg_sub, sub_eq_add_neg, zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
      have hp : (0:ℝ) < (4:ℝ) ^ (-x) := by positivity
      norm_num
      nlinarith
  · have h' : ¬ (0 ≤ x - 1) := by omega
    rw [if_neg h, if_neg h', sub_eq_add_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    have hp : (0:ℝ) < (2:ℝ) ^ x := by positivity
    norm_num
    nlinarith

lemma m_shift_left (u : ℕ) : ∀ x : ℤ, mfun (x - u) ≤ (4:ℝ) ^ u * mfun x := by
  induction u with
  | zero => intro x; simp
  | succ u ih =>
    intro x
    have e : x - ((u + 1 : ℕ) : ℤ) = (x - u) - 1 := by push_cast; ring
    rw [e]
    calc mfun ((x - u) - 1) ≤ 4 * mfun (x - u) := m_sub_one _
      _ ≤ 4 * ((4:ℝ) ^ u * mfun x) := by linarith [ih x]
      _ = (4:ℝ) ^ (u + 1) * mfun x := by ring

lemma m_shift_right (u : ℕ) : ∀ x : ℤ, mfun (x + u) ≤ (2:ℝ) ^ u * mfun x := by
  induction u with
  | zero => intro x; simp
  | succ u ih =>
    intro x
    have e : x + ((u + 1 : ℕ) : ℤ) = (x + u) + 1 := by push_cast; ring
    rw [e]
    calc mfun ((x + u) + 1) ≤ 2 * mfun (x + u) := m_add_one _
      _ ≤ 2 * ((2:ℝ) ^ u * mfun x) := by linarith [ih x]
      _ = (2:ℝ) ^ (u + 1) * mfun x := by ring

lemma wave_add (a : ℝ) (x y : ℤ) : wave a (x + y) = wave a x * wave a y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_diff (a : ℝ) (u : ℕ) :
    wave a (u : ℤ) - wave a (-(u : ℤ)) = 2 * (Real.sin ((u : ℝ) * a) : ℂ) * Complex.I := by
  unfold wave
  push_cast
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [neg_mul, Complex.cos_neg, Complex.sin_neg]
  ring

lemma hM (m : ℤ → ℝ) (hm0 : ∀ x, 0 ≤ m x) (hm : HasSum m 1) (a : ℝ) : HasSum (fun x : ℤ => (m x : ℂ) * wave a x) (char1 m a) := by
  have hn : ∀ x, ‖(m x : ℂ) * wave a x‖ = m x := by
    intro x
    rw [norm_mul, wave, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hm0 x)]
  have hs : Summable (fun x : ℤ => (m x : ℂ) * wave a x) :=
    Summable.of_norm (by simp only [hn]; exact hm.summable)
  exact hs.hasSum

lemma hS1 (m : ℤ → ℝ) (hm0 : ∀ x, 0 ≤ m x) (hm : HasSum m 1) (a : ℝ) (u : ℕ) :
    HasSum (fun x : ℤ => (m (x - u) : ℂ) * wave a x) (char1 m a * wave a u) := by
  have h1 := (hM m hm0 hm a).mul_right (wave a u)
  have h2 := (Equiv.subRight (u : ℤ)).hasSum_iff.mpr h1
  have e : (fun x : ℤ => (m (x - u) : ℂ) * wave a x) =
      (fun i : ℤ => (m i : ℂ) * wave a i * wave a u) ∘ (Equiv.subRight (u : ℤ)) := by
    funext x
    simp only [Function.comp, Equiv.subRight_apply]
    rw [mul_assoc, ← wave_add, sub_add_cancel]
  rw [e]
  exact h2

lemma hS2 (m : ℤ → ℝ) (hm0 : ∀ x, 0 ≤ m x) (hm : HasSum m 1) (a : ℝ) (u : ℕ) :
    HasSum (fun x : ℤ => (m (x + u) : ℂ) * wave a x) (char1 m a * wave a (-(u : ℤ))) := by
  have h1 := (hM m hm0 hm a).mul_right (wave a (-(u : ℤ)))
  have h2 := (Equiv.addRight (u : ℤ)).hasSum_iff.mpr h1
  have e : (fun x : ℤ => (m (x + u) : ℂ) * wave a x) =
      (fun i : ℤ => (m i : ℂ) * wave a i * wave a (-(u : ℤ))) ∘ (Equiv.addRight (u : ℤ)) := by
    funext x
    simp only [Function.comp, Equiv.coe_addRight]
    rw [mul_assoc, ← wave_add, add_neg_cancel_right]
  rw [e]
  exact h2

lemma hDh (m : ℤ → ℝ) (hm0 : ∀ x, 0 ≤ m x) (hm : HasSum m 1) (a : ℝ) (u : ℕ) :
    HasSum (fun x : ℤ => ((m (x - u) - m (x + u) : ℝ) : ℂ) * wave a x)
      (char1 m a * (wave a u - wave a (-(u : ℤ)))) := by
  have h := (hS1 m hm0 hm a u).sub (hS2 m hm0 hm a u)
  have e : (fun x : ℤ => ((m (x - u) - m (x + u) : ℝ) : ℂ) * wave a x) =
      fun x : ℤ => (m (x - u) : ℂ) * wave a x - (m (x + u) : ℂ) * wave a x := by
    funext x; push_cast; ring
  rw [e, mul_sub]
  exact h

lemma char2_formula (m : ℤ → ℝ) (hm0 : ∀ x, 0 ≤ m x) (hm : HasSum m 1) (u : ℕ) (ε : ℝ) (J : ℤ → ℤ → ℝ)
    (hJ : ∀ x y, J x y = m x * m y + ε * (m (x - u) - m (x + u)) * (m (y - u) - m (y + u)))
    (a b : ℝ) :
    char2 J a b = char1 m a * char1 m b *
      (1 + ε * ((wave a u - wave a (-(u : ℤ))) * (wave b u - wave b (-(u : ℤ))))) := by
  have hin : ∀ x : ℤ, (∑' y : ℤ, (J x y : ℂ) * wave a x * wave b y) =
      (m x : ℂ) * wave a x * char1 m b +
        ((m (x - u) - m (x + u) : ℝ) : ℂ) * wave a x *
          (ε * (char1 m b * (wave b u - wave b (-(u : ℤ))))) := by
    intro x
    have h := ((hM m hm0 hm b).mul_left ((m x : ℂ) * wave a x)).add
      ((hDh m hm0 hm b u).mul_left ((ε : ℂ) * ((m (x - u) - m (x + u) : ℝ) : ℂ) * wave a x))
    have e : ∀ y : ℤ, (J x y : ℂ) * wave a x * wave b y =
        (m x : ℂ) * wave a x * ((m y : ℂ) * wave b y) +
        (ε : ℂ) * ((m (x - u) - m (x + u) : ℝ) : ℂ) * wave a x *
          (((m (y - u) - m (y + u) : ℝ) : ℂ) * wave b y) := by
      intro y; rw [hJ]; push_cast; ring
    rw [tsum_congr e, h.tsum_eq]
    ring
  have hout := ((hM m hm0 hm a).mul_right (char1 m b)).add
    ((hDh m hm0 hm a u).mul_right ((ε : ℂ) * (char1 m b * (wave b u - wave b (-(u : ℤ))))))
  unfold char2
  rw [tsum_congr hin, hout.tsum_eq]
  ring

lemma log_bound (t : ℝ) (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1 := abs_le.mp ht
  have hpos : 0 < 1 + t := by linarith
  have hu := Real.log_le_sub_one_of_pos hpos
  have hl := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ hpos.ne'
  have habs := abs_nonneg t
  have h2 := le_abs_self t
  have h3 := neg_abs_le t
  have hy : (1 + t)⁻¹ ≤ 1 + 2 * |t| := by
    have hle : (1 + t)⁻¹ * (1 + t) ≤ (1 + 2 * |t|) * (1 + t) := by
      rw [hinv]; nlinarith
    exact le_of_mul_le_mul_right hle hpos
  rw [abs_le]
  constructor <;> linarith

theorem solution_aux :
    ∃ m : ℤ → ℝ, (∀ x, 0 ≤ m x) ∧ HasSum m 1 ∧
      ∀ (err amp : ℕ → ℝ), (∀ n, 0 < err n) → (∀ n, 0 ≤ amp n) →
        ∃ (J : ℕ → ℤ → ℤ → ℝ) (s : ℕ → ℤ), ∀ n,
          (∀ x y, 0 ≤ J n x y) ∧
          (∀ x, HasSum (J n x) (m x)) ∧
          (∀ y, HasSum (fun x => J n x y) (m y)) ∧
          (∀ a b : ℝ, ∃ z : ℝ, |z| ≤ err n ∧
            char2 (J n) a b = char1 m a * char1 m b * (Real.exp z : ℂ)) ∧
          0 < m (s n) ∧ amp n * (m (s n))^2 < J n (s n) (s n) := by
  refine ⟨mfun, fun x => (m_pos x).le, m_hasSum, ?_⟩
  intro err amp herr hamp
  refine ⟨fun n x y => mfun x * mfun y +
      (((4:ℝ) ^ (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1) * (2:ℝ) ^ (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1))⁻¹) *
        (mfun (x - (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 : ℕ)) -
          mfun (x + (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 : ℕ))) *
        (mfun (y - (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 : ℕ)) -
          mfun (y + (⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 : ℕ))),
    fun n => ((⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 : ℕ) : ℤ), ?_⟩
  intro n
  dsimp only
  have hu1 : (2 * amp n : ℝ) ≤ ⌈2 * amp n⌉₊ := Nat.le_ceil _
  have hu2 : (8 / err n : ℝ) ≤ ⌈8 / err n⌉₊ := Nat.le_ceil _
  generalize hu : ⌈2 * amp n⌉₊ + ⌈8 / err n⌉₊ + 1 = u
  have huR : (u : ℝ) = (⌈2 * amp n⌉₊ : ℝ) + (⌈8 / err n⌉₊ : ℝ) + 1 := by
    rw [← hu]; push_cast; ring
  have hu_amp : 2 * amp n < u := by rw [huR]; have := Nat.cast_nonneg (α := ℝ) ⌈8 / err n⌉₊; linarith
  have hu_err : 8 / err n ≤ u := by
    rw [huR]; have := Nat.cast_nonneg (α := ℝ) ⌈2 * amp n⌉₊; linarith
  have hu_one : 1 ≤ u := by omega
  have hB : (u : ℝ) < (2:ℝ) ^ u := by exact_mod_cast Nat.lt_two_pow_self
  have hB2 : (2:ℝ) ≤ (2:ℝ) ^ u := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ (by norm_num) hu_one
  have hA4 : (4:ℝ) ≤ (4:ℝ) ^ u := by
    calc (4:ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ u := pow_le_pow_right₀ (by norm_num) hu_one
  have hAB : (4:ℝ) ^ u = ((2:ℝ) ^ u) ^ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  generalize hA : (4:ℝ) ^ u = A at *
  generalize hBdef : (2:ℝ) ^ u = B at *
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hεpos : 0 < (A * B)⁻¹ := by positivity
  have hεAB : (A * B)⁻¹ * (A * B) = 1 := inv_mul_cancel₀ (by positivity)
  have hDle : ∀ x : ℤ, mfun (x - u) - mfun (x + u) ≤ A * mfun x := by
    intro x
    have := m_shift_left u x
    rw [hA] at this
    linarith [m_pos (x + u)]
  have hDge : ∀ x : ℤ, -(B * mfun x) ≤ mfun (x - u) - mfun (x + u) := by
    intro x
    have := m_shift_right u x
    rw [hBdef] at this
    linarith [m_pos (x - u)]
  have hD0 : HasSum (fun x : ℤ => mfun (x - u) - mfun (x + u)) 0 := by
    have h1 : HasSum (fun x : ℤ => mfun (x - u)) 1 := by
      have h := (Equiv.subRight (u : ℤ)).hasSum_iff.mpr m_hasSum
      have e : (fun x : ℤ => mfun (x - u)) = mfun ∘ (Equiv.subRight (u : ℤ)) := by
        funext x
        simp only [Function.comp, Equiv.subRight_apply]
      rw [e]
      exact h
    have h2 : HasSum (fun x : ℤ => mfun (x + u)) 1 := by
      have h := (Equiv.addRight (u : ℤ)).hasSum_iff.mpr m_hasSum
      have e : (fun x : ℤ => mfun (x + u)) = mfun ∘ (Equiv.addRight (u : ℤ)) := by
        funext x
        simp only [Function.comp, Equiv.coe_addRight]
      rw [e]
      exact h
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  refine ⟨?_, ?_, ?_, ?_, m_pos _, ?_⟩
  · intro x y
    have hx := m_pos x
    have hy := m_pos y
    have k1 := mul_nonneg (by linarith [hDge x] : 0 ≤ mfun (x - u) - mfun (x + u) + B * mfun x)
      (by linarith [hDge y] : 0 ≤ mfun (y - u) - mfun (y + u) + B * mfun y)
    have k2 := mul_nonneg (by linarith [hDle x] : 0 ≤ A * mfun x - (mfun (x - u) - mfun (x + u)))
      (by linarith [hDle y] : 0 ≤ A * mfun y - (mfun (y - u) - mfun (y + u)))
    have k3 : 0 ≤ (mfun (x - u) - mfun (x + u)) * (mfun (y - u) - mfun (y + u)) +
        A * B * (mfun x * mfun y) := by
      have : 0 ≤ (A + B) * ((mfun (x - u) - mfun (x + u)) * (mfun (y - u) - mfun (y + u)) +
          A * B * (mfun x * mfun y)) := by nlinarith [mul_nonneg hApos.le k1, mul_nonneg hBpos.le k2]
      exact nonneg_of_mul_nonneg_right this (by linarith)
    have k4 := mul_nonneg hεpos.le k3
    have k5 : (A * B)⁻¹ * (A * B * (mfun x * mfun y)) = mfun x * mfun y := by
      rw [← mul_assoc, hεAB, one_mul]
    nlinarith
  · intro x
    have h := (m_hasSum.mul_left (mfun x)).add
      (hD0.mul_left ((A * B)⁻¹ * (mfun (x - u) - mfun (x + u))))
    have e : mfun x * 1 + (A * B)⁻¹ * (mfun (x - u) - mfun (x + u)) * 0 = mfun x := by ring
    rw [e] at h
    exact h
  · intro y
    have h := (m_hasSum.mul_right (mfun y)).add
      (hD0.mul_right ((A * B)⁻¹ * (mfun (y - u) - mfun (y + u))))
    have e : (fun x : ℤ => mfun x * mfun y + (A * B)⁻¹ * (mfun (x - u) - mfun (x + u)) *
        (mfun (y - u) - mfun (y + u))) = fun x : ℤ => mfun x * mfun y +
        (mfun (x - u) - mfun (x + u)) * ((A * B)⁻¹ * (mfun (y - u) - mfun (y + u))) := by
      funext x; ring
    have e2 : 1 * mfun y + 0 * ((A * B)⁻¹ * (mfun (y - u) - mfun (y + u))) = mfun y := by ring
    rw [e2] at h
    rw [e]
    exact h
  · intro a b
    have hform := char2_formula mfun (fun x => (m_pos x).le) m_hasSum u ((A * B)⁻¹)
      (fun x y => mfun x * mfun y + (A * B)⁻¹ * (mfun (x - u) - mfun (x + u)) *
        (mfun (y - u) - mfun (y + u))) (fun x y => rfl) a b
    rw [wave_diff, wave_diff] at hform
    have hsa := Real.sin_le_one ((u : ℝ) * a)
    have hsa' := Real.neg_one_le_sin ((u : ℝ) * a)
    have hsb := Real.sin_le_one ((u : ℝ) * b)
    have hsb' := Real.neg_one_le_sin ((u : ℝ) * b)
    generalize Real.sin ((u : ℝ) * a) = sa at *
    generalize Real.sin ((u : ℝ) * b) = sb at *
    have hss : |sa * sb| ≤ 1 := by
      rw [abs_mul]
      have h1 : |sa| ≤ 1 := abs_le.mpr ⟨hsa', hsa⟩
      have h2 : |sb| ≤ 1 := abs_le.mpr ⟨hsb', hsb⟩
      calc |sa| * |sb| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hεle : (A * B)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hεerr : 8 * (A * B)⁻¹ ≤ err n := by
      have h1 : 8 / err n ≤ A * B := by nlinarith
      have h2 := (div_le_iff₀ (herr n)).mp h1
      have h3 : (A * B)⁻¹ * (A * B) = 1 := hεAB
      have h4 : 0 < A * B := by positivity
      rw [← sub_nonneg]
      have : err n - 8 * (A * B)⁻¹ = (A * B)⁻¹ * (A * B * err n - 8) := by
        field_simp
      rw [this]
      exact mul_nonneg hεpos.le (by linarith)
    have ht : |-(4 * (A * B)⁻¹ * (sa * sb))| ≤ 4 * (A * B)⁻¹ := by
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (A * B)⁻¹)]
      calc 4 * (A * B)⁻¹ * |sa * sb| ≤ 4 * (A * B)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hss (by positivity)
        _ = 4 * (A * B)⁻¹ := by ring
    have hlog := log_bound (-(4 * (A * B)⁻¹ * (sa * sb))) (by linarith)
    have hpos : 0 < 1 + -(4 * (A * B)⁻¹ * (sa * sb)) := by
      have := (abs_le.mp ht).1
      linarith
    refine ⟨Real.log (1 + -(4 * (A * B)⁻¹ * (sa * sb))), by linarith, ?_⟩
    rw [hform, Real.exp_log hpos]
    push_cast
    linear_combination (4 * ((A * B)⁻¹ : ℂ) * sa * sb * char1 mfun a * char1 mfun b) *
      Complex.I_mul_I
  · have hm0 : mfun (((u : ℕ) : ℤ) - u) = 3 / 7 := by
      rw [sub_self]; unfold mfun; norm_num
    have hmu : mfun ((u : ℕ) : ℤ) = 3 / 7 * A⁻¹ := by
      unfold mfun
      rw [if_pos (Int.natCast_nonneg u), zpow_neg, zpow_natCast, hA]
    have hm2 : mfun (((u : ℕ) : ℤ) + u) ≤ 3 / 28 := by
      have h := m_shift_left u (((u : ℕ) : ℤ) + u)
      have h' := m_add_one (((u : ℕ) : ℤ) + u - 1)
      have h1 : ((u : ℕ) : ℤ) + u = (((u : ℕ) : ℤ) + u - 1) + 1 := by ring
      unfold mfun
      have hnn : (0 : ℤ) ≤ (u : ℤ) + u := by positivity
      rw [if_pos hnn]
      have : (4:ℝ) ^ (-((u : ℤ) + u)) ≤ (4:ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e41 : (4:ℝ) ^ (-1 : ℤ) = 1 / 4 := by norm_num
      rw [e41] at this
      linarith
    have hm2pos := m_pos (((u : ℕ) : ℤ) + u)
    rw [hmu, hm0]
    generalize mfun (((u : ℕ) : ℤ) + u) = w at hm2 hm2pos
    have hampB : amp n < B / 2 := by linarith
    have hAinv : A⁻¹ * A = 1 := inv_mul_cancel₀ hApos.ne'
    have hBsq : A = B ^ 2 := hAB
    have key : amp n * (3 / 7 * A⁻¹) ^ 2 < (A * B)⁻¹ * (3 / 7 - w) * (3 / 7 - w) := by
      have e1 : amp n * (3 / 7 * A⁻¹) ^ 2 = amp n * (9 / 49) / A ^ 2 := by
        field_simp
        ring
      have e2 : (9 / 16) * (9 / 49) / (A * B) ≤ (A * B)⁻¹ * (3 / 7 - w) * (3 / 7 - w) := by
        rw [div_eq_inv_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hεpos.le
        nlinarith
      have e3 : amp n * (9 / 49) / A ^ 2 < (9 / 16) * (9 / 49) / (A * B) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), hBsq]
        have hB3 : 0 < B ^ 3 := by positivity
        have := mul_pos hB3 (sub_pos.mpr hampB)
        nlinarith [mul_pos hB3 hBpos]
      linarith
    nlinarith [sq_nonneg (3 / 7 * A⁻¹)]

end OMA.P464197

theorem OMA.solution : type_of% @OMA.S_mo_464197.main :=
  OMA.P464197.solution_aux

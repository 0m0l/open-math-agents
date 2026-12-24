import OMAStatements.S_mo_303557
import Mathlib

open Finset BigOperators Real Complex
open OMA.S_mo_303557

private lemma sum_cos_pi_mul_div_two_mul {H : ℕ} (hH : 1 ≤ H) (m : ℤ)
    (h0 : m ≠ 0) (hbd : |m| < 2 * (H : ℤ)) :
    ∑ j ∈ range (2 * H), Real.cos (Real.pi * (m : ℝ) * (j : ℝ) / (H : ℝ)) = 0 := by
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I * (m : ℂ) / (H : ℂ))
  have hH_ne : (H : ℝ) ≠ 0 := by positivity
  have hH_neC : (H : ℂ) ≠ 0 := by exact_mod_cast hH_ne
  have hpow : ζ ^ (2 * H) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * H : ℕ) : ℂ) * (Real.pi * Complex.I * (m : ℂ) / (H : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hne1 : ζ ≠ 1 := by
    intro h1
    rw [show ζ = Complex.exp (Real.pi * Complex.I * (m : ℂ) / (H : ℂ)) from rfl,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hmul : (m : ℂ) = (2 * n : ℤ) * (H : ℂ) := by
      have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
      have h1' : Real.pi * Complex.I * (m : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (H : ℂ) := by
        rw [div_eq_iff hH_neC] at hn; exact hn
      have h2' : Real.pi * Complex.I * (m : ℂ) = Real.pi * Complex.I * ((2 * n : ℤ) * (H : ℂ)) := by
        push_cast; rw [h1']; ring
      exact mul_left_cancel₀ hpi h2'
    have hmint : m = 2 * n * (H : ℤ) := by exact_mod_cast hmul
    by_cases hn0 : n = 0
    · subst hn0; omega
    · have : 1 ≤ |n| := Int.one_le_abs hn0
      have hge : 2 * (H : ℤ) ≤ |m| := by
        rw [hmint, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2),
          abs_of_pos (by exact_mod_cast hH : (0 : ℤ) < H)]
        nlinarith
      omega
  have hsumC : ∑ j ∈ range (2 * H), ζ ^ j = 0 := by
    rw [geom_sum_eq hne1, hpow, sub_self, zero_div]
  have hre := congrArg Complex.re hsumC
  simp only [Complex.zero_re, Complex.re_sum] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [ζ]
  rw [← Complex.exp_nat_mul]
  have harg : (j : ℂ) * (Real.pi * Complex.I * (m : ℂ) / (H : ℂ)) =
      ((Real.pi * (m : ℝ) * (j : ℝ) / (H : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im, neg_zero, add_zero]

private lemma sum_cos_half_range {H : ℕ} (hH : 1 ≤ H) (m : ℤ)
    (h0 : m ≠ 0) (hbd : |m| < 2 * (H : ℤ)) :
    ∑ j ∈ range (H - 1), Real.cos (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ)) =
      -(1 + (-1 : ℝ) ^ m.natAbs) / 2 := by
  have hH_ne : (H : ℝ) ≠ 0 := by positivity
  have htot := sum_cos_pi_mul_div_two_mul hH m h0 hbd
  -- Split range (2*H) into {0}, 1..H-1, {H}, H+1..2H-1
  have hsplit : ∑ j ∈ range (2 * H), Real.cos (Real.pi * (m : ℝ) * (j : ℝ) / (H : ℝ)) =
      Real.cos 0 +
      (∑ j ∈ range (H - 1), Real.cos (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ))) +
      Real.cos (Real.pi * (m : ℝ)) +
      (∑ j ∈ range (H - 1), Real.cos (Real.pi * (m : ℝ) * ((2 * H - (j + 1) : ℕ) : ℝ) / (H : ℝ))) := by
    rw [show 2 * H = H + H by omega, Finset.sum_range_add]
    have hfirst : ∑ j ∈ range H, Real.cos (Real.pi * (m : ℝ) * (j : ℝ) / (H : ℝ)) =
        Real.cos 0 + ∑ j ∈ range (H - 1), Real.cos (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ)) := by
      have hH1 : (H - 1) + 1 = H := by omega
      conv_lhs => rw [← hH1]
      rw [Finset.sum_range_succ']
      simp only [hH1, Nat.cast_zero, mul_zero, zero_div, add_comm]
    have hsecond : ∑ j ∈ range H, Real.cos (Real.pi * (m : ℝ) * ((H + j : ℕ) : ℝ) / (H : ℝ)) =
        Real.cos (Real.pi * (m : ℝ)) +
        ∑ j ∈ range (H - 1), Real.cos (Real.pi * (m : ℝ) * ((2 * H - (j + 1) : ℕ) : ℝ) / (H : ℝ)) := by
      have hH1 : (H - 1) + 1 = H := by omega
      conv_lhs => rw [← hH1]
      rw [Finset.sum_range_succ']
      simp only [hH1]
      have h0' : Real.pi * (m : ℝ) * ((H + 0 : ℕ) : ℝ) / (H : ℝ) = Real.pi * (m : ℝ) := by
        simp only [Nat.add_zero]; field_simp
      rw [h0', add_comm]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < H - 1 := mem_range.mp hj
      congr 1
      have hidx : H + (H - 1 - 1 - j + 1) = 2 * H - (j + 1) := by omega
      rw [hidx]
    rw [hfirst, hsecond, show ∀ a b c d : ℝ, (a + b) + (c + d) = a + b + c + d by intros; ring]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by congr 1; rw [show 2 * H = H + H by omega]
  have hsym : ∀ j ∈ range (H - 1),
      Real.cos (Real.pi * (m : ℝ) * ((2 * H - (j + 1) : ℕ) : ℝ) / (H : ℝ)) =
      Real.cos (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ)) := by
    intro j hj
    have hjlt : j < H - 1 := mem_range.mp hj
    have hle : j + 1 ≤ 2 * H := by omega
    have harg : Real.pi * (m : ℝ) * ((2 * H - (j + 1) : ℕ) : ℝ) / (H : ℝ) =
        (m : ℝ) * (2 * Real.pi) - Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; field_simp
    rw [harg, show (m : ℝ) * (2 * Real.pi) - Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ) =
        -(Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ)) + (m : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hcos_pi : Real.cos (Real.pi * (m : ℝ)) = (-1 : ℝ) ^ m.natAbs := by
    have habs : Real.cos ((m : ℝ) * Real.pi) = Real.cos ((m.natAbs : ℝ) * Real.pi) := by
      by_cases hm : 0 ≤ m
      · have hZ : m = (m.natAbs : ℤ) := by omega
        rw [show (m : ℝ) = ((m.natAbs : ℤ) : ℝ) by exact_mod_cast hZ, Int.cast_natCast]
      · rw [show (m : ℝ) = -(m.natAbs : ℝ) by
            have h : m = -(m.natAbs : ℤ) := by omega
            exact_mod_cast h,
          neg_mul, Real.cos_neg]
    rw [mul_comm, habs, Real.cos_nat_mul_pi]
  rw [hsplit, Finset.sum_congr rfl hsym, Real.cos_zero, hcos_pi] at htot
  linarith

private lemma my_sin_nat_mul_pi_sub (m : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * Real.pi - θ) = (-1 : ℝ) ^ (m + 1) * Real.sin θ := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub, pow_succ]
  ring

private lemma su2S_eq_kac (k lam mu : ℕ) (hk : 1 ≤ k) :
    let act2 : Equiv.Perm (Fin 2) → ℝ → ℝ := fun w x ↦ if w = 1 then x else -x
    let eps2 : Equiv.Perm (Fin 2) → ℤ := fun w ↦ Equiv.Perm.sign w
    let B2 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.mul ℝ ℝ
    kacPetersonS eps2 act2 B2 1 (2 * ((k : ℝ) + 2)) ((k : ℝ) + 2) 1 (lam : ℝ) (mu : ℝ) =
      (su2S k lam mu : ℂ) := by
  intro act2 eps2 B2
  unfold kacPetersonS su2S
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hsign1 : eps2 1 = 1 := by simp [eps2]
  have hsigns : eps2 (Equiv.swap 0 1) = -1 := by decide
  rw [huniv, Finset.sum_pair hne, hsign1, hsigns]
  have hB1 : B2 ((lam : ℝ) + 1) (act2 1 ((mu : ℝ) + 1)) = ((lam : ℝ) + 1) * ((mu : ℝ) + 1) / 2 := by
    simp [B2, act2]; ring
  have hBs : B2 ((lam : ℝ) + 1) (act2 (Equiv.swap 0 1) ((mu : ℝ) + 1)) =
      -(((lam : ℝ) + 1) * ((mu : ℝ) + 1) / 2) := by
    simp [B2, act2, hne.symm]; ring
  rw [hB1, hBs]
  set θ : ℝ := Real.pi * ((lam : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2)
  have harg1 : -2 * (Real.pi : ℂ) * Complex.I *
      ((((lam : ℝ) + 1) * ((mu : ℝ) + 1) / 2 / ((k : ℝ) + 2) : ℝ) : ℂ) = -(θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  have hargs : -2 * (Real.pi : ℂ) * Complex.I *
      ((-(((lam : ℝ) + 1) * ((mu : ℝ) + 1) / 2) / ((k : ℝ) + 2) : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  rw [harg1, hargs]
  have hdiff : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_neg, Real.sin_neg]
    ring
  have hsqrt : 2 * (2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 / ((k : ℝ) + 2)) := by
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hkne : Real.sqrt ((k : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [pow_one]; simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Complex.ofReal_mul]
  calc Complex.I * (((2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-(θ : ℂ) * Complex.I) + -Complex.exp ((θ : ℂ) * Complex.I))
      = Complex.I * (((2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
    _ = Complex.I * (((2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (-2 * Complex.I * (Real.sin θ : ℂ)) := by rw [hdiff]
    _ = (-(Complex.I ^ 2) * 2 * (((2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          (Real.sin θ : ℂ) := by ring
    _ = ((2 * (2 * ((k : ℝ) + 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sin θ : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
    _ = ((Real.sqrt (2 / ((k : ℝ) + 2)) : ℝ) : ℂ) * (Real.sin θ : ℂ) := by rw [hsqrt]

private lemma su2S_orthog {k lam mu : ℕ} (hk : 1 ≤ k) (hlam : lam ≤ k) (hmu : mu ≤ k) :
    ∑ nu ∈ range (k + 1), su2S k lam nu * su2S k nu mu = if lam = mu then 1 else 0 := by
  let H : ℕ := k + 2
  have hH_pos : 0 < (H : ℝ) := by positivity
  have hH_ge : 1 ≤ H := by omega
  have hfact : ∀ nu : ℕ, su2S k lam nu * su2S k nu mu =
      (1 / (H : ℝ)) *
        (Real.cos (Real.pi * (((lam : ℤ) - (mu : ℤ) : ℤ) : ℝ) * ((nu + 1 : ℕ) : ℝ) / (H : ℝ)) -
         Real.cos (Real.pi * (((lam + mu + 2 : ℤ) : ℤ) : ℝ) * ((nu + 1 : ℕ) : ℝ) / (H : ℝ))) := by
    intro nu
    unfold su2S
    have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2)) = 2 / (H : ℝ) := by
      dsimp only [H]; push_cast
      exact Real.mul_self_sqrt (by positivity)
    set A : ℝ := Real.pi * ((lam : ℝ) + 1) * ((nu : ℝ) + 1) / (H : ℝ)
    set B : ℝ := Real.pi * ((mu : ℝ) + 1) * ((nu : ℝ) + 1) / (H : ℝ)
    have htrig : 2 * Real.sin A * Real.sin B = Real.cos (A - B) - Real.cos (A + B) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have hsub : A - B = Real.pi * (((lam : ℤ) - (mu : ℤ) : ℤ) : ℝ) * ((nu + 1 : ℕ) : ℝ) / (H : ℝ) := by
      dsimp only [A, B]; push_cast; ring
    have hadd : A + B = Real.pi * (((lam + mu + 2 : ℤ) : ℤ) : ℝ) * ((nu + 1 : ℕ) : ℝ) / (H : ℝ) := by
      dsimp only [A, B]; push_cast; ring
    have hswap_nu : Real.pi * ((nu : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2) = B := by
      dsimp only [B, H]; push_cast; ring
    have hA_eq : Real.pi * ((lam : ℝ) + 1) * ((nu : ℝ) + 1) / ((k : ℝ) + 2) = A := by
      dsimp only [A, H]; push_cast; ring
    rw [hA_eq, hswap_nu]
    calc Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin A * (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin B)
        = (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sqrt (2 / ((k : ℝ) + 2))) * (Real.sin A * Real.sin B) := by ring
      _ = (2 / (H : ℝ)) * (Real.sin A * Real.sin B) := by rw [hsq]
      _ = (1 / (H : ℝ)) * (2 * Real.sin A * Real.sin B) := by ring
      _ = (1 / (H : ℝ)) * (Real.cos (A - B) - Real.cos (A + B)) := by rw [htrig]
      _ = _ := by rw [hsub, hadd]
  simp_rw [hfact]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hrange_eq : k + 1 = H - 1 := by omega
  rw [hrange_eq]
  have hm2_ne : (lam + mu + 2 : ℤ) ≠ 0 := by omega
  have hm2_bd : |(lam + mu + 2 : ℤ)| < 2 * (H : ℤ) := by
    rw [abs_of_pos (by omega)]; omega
  have hs2 := sum_cos_half_range hH_ge (lam + mu + 2 : ℤ) hm2_ne hm2_bd
  rw [hs2]
  by_cases hlm : lam = mu
  · subst hlm
    rw [if_pos rfl]
    have hs1 : ∑ j ∈ range (H - 1),
        Real.cos (Real.pi * (((lam : ℤ) - (lam : ℤ) : ℤ) : ℝ) * ((j + 1 : ℕ) : ℝ) / (H : ℝ)) =
        ((H - 1 : ℕ) : ℝ) := by
      simp
    have hev : (-1 : ℝ) ^ (lam + lam + 2 : ℤ).natAbs = 1 := by
      rw [show (lam + lam + 2 : ℤ).natAbs = 2 * (lam + 1) by omega, pow_mul]; norm_num
    rw [hs1, hev, Nat.cast_sub hH_ge]
    field_simp; ring
  · rw [if_neg hlm]
    have hm1_ne : (lam : ℤ) - (mu : ℤ) ≠ 0 := by omega
    have hm1_bd : |(lam : ℤ) - (mu : ℤ)| < 2 * (H : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hs1 := sum_cos_half_range hH_ge ((lam : ℤ) - (mu : ℤ)) hm1_ne hm1_bd
    rw [hs1]
    have hpar : (-1 : ℝ) ^ ((lam : ℤ) - (mu : ℤ)).natAbs = (-1 : ℝ) ^ (lam + mu + 2 : ℤ).natAbs := by
      by_cases hle : mu ≤ lam
      · have h1 : ((lam : ℤ) - (mu : ℤ)).natAbs = lam - mu := by omega
        have h2 : (lam + mu + 2 : ℤ).natAbs = (lam - mu) + 2 * (mu + 1) := by omega
        rw [h1, h2, pow_add, pow_mul]; norm_num
      · have h1 : ((lam : ℤ) - (mu : ℤ)).natAbs = mu - lam := by omega
        have h2 : (lam + mu + 2 : ℤ).natAbs = (mu - lam) + 2 * (lam + 1) := by omega
        rw [h1, h2, pow_add, pow_mul]; norm_num
    rw [hpar]; ring

theorem OMA.solution : type_of% @OMA.S_mo_303557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. General Kac-Peterson properties
    intro V _ _ W _ _ eps act B r D h ρ lam mu hBsym hBinv hone hmul heps
    have heps_inv : ∀ w : W, eps w⁻¹ = eps w := by
      intro w
      have h1 : eps w * eps w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rcases heps w with hw | hw <;> rw [hw] at h1 <;> omega
    have hsym : ∀ a b : V,
        kacPetersonS (fun w ↦ eps w) act B r D h ρ a b =
        kacPetersonS (fun w ↦ eps w) act B r D h ρ b a := by
      intro a b
      unfold kacPetersonS
      congr 1
      refine (Equiv.sum_comp (Equiv.inv W) _).symm.trans ?_
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Equiv.inv_apply]
      rw [heps_inv w]
      congr 2
      have hBeq : B (a + ρ) (act w⁻¹ (b + ρ)) = B (b + ρ) (act w (a + ρ)) := by
        calc B (a + ρ) (act w⁻¹ (b + ρ))
            = B (act w (a + ρ)) (act w (act w⁻¹ (b + ρ))) := (hBinv w _ _).symm
          _ = B (act w (a + ρ)) (act (w * w⁻¹) (b + ρ)) := by rw [← hmul]
          _ = B (act w (a + ρ)) (b + ρ) := by rw [mul_inv_cancel, hone]
          _ = B (b + ρ) (act w (a + ρ)) := hBsym _ _
      rw [hBeq]
    have hleft : ∀ (w₀ : W) (a b : V),
        kacPetersonS (fun w ↦ eps w) act B r D h ρ (act w₀ (a + ρ) - ρ) b =
          (eps w₀ : ℂ) * kacPetersonS (fun w ↦ eps w) act B r D h ρ a b := by
      intro w₀ a b
      unfold kacPetersonS
      rw [show act w₀ (a + ρ) - ρ + ρ = act w₀ (a + ρ) by abel]
      have hsum : (∑ w : W, (eps w : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((B (act w₀ (a + ρ)) (act w (b + ρ)) / h : ℝ) : ℂ))) =
          (eps w₀ : ℂ) * ∑ w : W, (eps w : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((B (a + ρ) (act w (b + ρ)) / h : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]
        refine (Equiv.sum_comp (Equiv.mulLeft w₀) _).symm.trans ?_
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Equiv.coe_mulLeft, map_mul, Int.cast_mul, hmul w₀ w, hBinv w₀]
        ring
      rw [hsum]; ring
    refine ⟨hsym lam mu, fun w₀ ↦ ⟨hleft w₀ lam mu, ?_⟩, ?_, ?_⟩
    · rw [hsym lam _, hleft w₀ mu lam, hsym mu lam]
    · intro w₀ hodd hfix
      have h1 := hleft w₀ lam mu
      rw [hfix, show lam + ρ - ρ = lam by abel, hodd, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
      linear_combination h1 / 2
    · intro w₀ hneg
      unfold kacPetersonS
      simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_sum,
        map_intCast, ← Complex.exp_conj]
      have hconj_I : star (Complex.I : ℂ) ^ r = (-1 : ℂ) ^ r * Complex.I ^ r := by
        rw [Complex.star_def, Complex.conj_I, show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by ring,
          mul_pow]
      have hstar_sum' : (∑ w : W, (eps w : ℂ) *
            Complex.exp (star (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ)))) =
          (eps w₀ : ℂ) * ∑ w : W, (eps w : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ)) := by
        have hrhs : (∑ w : W, (eps w : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ))) =
            ∑ w : W, (eps (w₀ * w) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((B (lam + ρ) (act (w₀ * w) (mu + ρ)) / h : ℝ) : ℂ)) :=
          (Equiv.sum_comp (Equiv.mulLeft w₀) _).symm
        rw [hrhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hsq_e : (eps w₀ : ℂ) * (eps w₀ : ℂ) = 1 := by
          rcases heps w₀ with hw | hw <;> rw [hw] <;> norm_num
        rw [map_mul, Int.cast_mul, hmul w₀ w, hneg, map_neg, neg_div, Complex.ofReal_neg]
        have harg : star (-2 * (Real.pi : ℂ) * Complex.I * ((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ)) =
            -2 * (Real.pi : ℂ) * Complex.I * -((B (lam + ρ) (act w (mu + ρ)) / h : ℝ) : ℂ) := by
          simp only [Complex.star_def, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [harg]
        calc (eps w : ℂ) * Complex.exp _
            = ((eps w₀ : ℂ) * (eps w₀ : ℂ)) * ((eps w : ℂ) * Complex.exp _) := by rw [hsq_e, one_mul]
          _ = _ := by ring
      have hstar_lhs : star (Complex.I ^ r * ((D ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑ x : W, (eps x : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((B (lam + ρ) (act x (mu + ρ)) / h : ℝ) : ℂ))) =
          (star Complex.I) ^ r * ((D ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑ x : W, (eps x : ℂ) * Complex.exp (star (-2 * (Real.pi : ℂ) * Complex.I * ((B (lam + ρ) (act x (mu + ρ)) / h : ℝ) : ℂ))) := by
        rw [Complex.star_def, map_mul, map_mul, map_pow, Complex.conj_ofReal, map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [map_mul, map_intCast, ← Complex.exp_conj, ← Complex.star_def]
      rw [hstar_lhs, hconj_I, hstar_sum']
      ring
  · -- 2. SU(2)_k specialization
    intro k lam mu hk
    refine ⟨su2S_eq_kac k lam mu hk, ?_, ?_⟩
    · unfold su2S; congr 2; ring
    · intro hlam
      unfold su2S
      have harg : Real.pi * (((k - lam : ℕ) : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2) =
          ((mu + 1 : ℕ) : ℝ) * Real.pi -
            Real.pi * ((lam : ℝ) + 1) * ((mu : ℝ) + 1) / ((k : ℝ) + 2) := by
        rw [Nat.cast_sub hlam]; push_cast; field_simp; ring
      rw [harg, my_sin_nat_mul_pi_sub, show (-1 : ℝ) ^ (mu + 1 + 1) = (-1 : ℝ) ^ mu by
        rw [show mu + 1 + 1 = mu + 2 by omega, pow_add]; norm_num]
      ring
  · -- 3. SU(2)_k unitarity & SO(3)_k even-spin projection
    intro k lam mu hk hlam hmu
    refine ⟨su2S_orthog hk hlam hmu, ?_⟩
    have hfilt : ∑ nu ∈ (range (k + 1)).filter Even, su2S k lam nu * su2S k nu mu =
        ∑ nu ∈ range (k + 1), ((1 + (-1 : ℝ) ^ nu) / 2) * (su2S k lam nu * su2S k nu mu) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      by_cases hev : Even nu
      · rw [if_pos hev, hev.neg_one_pow]; norm_num
      · rw [if_neg hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    rw [hfilt]
    have hsplit : ∑ nu ∈ range (k + 1), ((1 + (-1 : ℝ) ^ nu) / 2) * (su2S k lam nu * su2S k nu mu) =
        ((∑ nu ∈ range (k + 1), su2S k lam nu * su2S k nu mu) +
         (∑ nu ∈ range (k + 1), su2S k (k - lam) nu * su2S k nu mu)) / 2 := by
      rw [Finset.sum_add_distrib.symm, Finset.sum_div]
      refine Finset.sum_congr rfl fun nu _ ↦ ?_
      have hsc : su2S k (k - lam) nu = (-1 : ℝ) ^ nu * su2S k lam nu := by
        unfold su2S
        have harg : Real.pi * (((k - lam : ℕ) : ℝ) + 1) * ((nu : ℝ) + 1) / ((k : ℝ) + 2) =
            ((nu + 1 : ℕ) : ℝ) * Real.pi -
              Real.pi * ((lam : ℝ) + 1) * ((nu : ℝ) + 1) / ((k : ℝ) + 2) := by
          rw [Nat.cast_sub hlam]; push_cast; field_simp; ring
        rw [harg, my_sin_nat_mul_pi_sub, show (-1 : ℝ) ^ (nu + 1 + 1) = (-1 : ℝ) ^ nu by
          rw [show nu + 1 + 1 = nu + 2 by omega, pow_add]; norm_num]
        ring
      rw [hsc]; ring
    rw [hsplit, su2S_orthog hk hlam hmu, su2S_orthog hk (Nat.sub_le k lam) hmu]
  · -- 4. SO(3)_4 = SU(3)_1 fixed-point resolved 3x3 modular S-matrix
    have hs00 : su2S 4 0 0 = 1 / (2 * Real.sqrt 3) := by
      unfold su2S
      rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) * ((0 : ℕ) + 1 : ℝ) / ((4 : ℕ) + 2 : ℝ) = Real.pi / 6 by push_cast; ring,
        Real.sin_pi_div_six, show (2 : ℝ) / ((4 : ℕ) + 2 : ℝ) = 1 / 3 by push_cast; norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      ring
    have hs02 : su2S 4 0 2 = 1 / Real.sqrt 3 := by
      unfold su2S
      rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) * ((2 : ℕ) + 1 : ℝ) / ((4 : ℕ) + 2 : ℝ) = Real.pi / 2 by push_cast; ring,
        Real.sin_pi_div_two, show (2 : ℝ) / ((4 : ℕ) + 2 : ℝ) = 1 / 3 by push_cast; norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      ring
    have hs22 : su2S 4 2 2 = -1 / Real.sqrt 3 := by
      unfold su2S
      rw [show Real.pi * ((2 : ℕ) + 1 : ℝ) * ((2 : ℕ) + 1 : ℝ) / ((4 : ℕ) + 2 : ℝ) =
            Real.pi / 2 + Real.pi by push_cast; ring,
        Real.sin_add_pi, Real.sin_pi_div_two, show (2 : ℝ) / ((4 : ℕ) + 2 : ℝ) = 1 / 3 by push_cast; norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      ring
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsq3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    refine ⟨?_, ?_, ?_⟩
    · ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [so3Level4S]
    · let s3 : ℂ := (Real.sqrt 3 : ℂ)
      let e0 : ℂ := 1 / s3
      let ep : ℂ := (-1 / s3 + Complex.I) / 2
      let em : ℂ := (-1 / s3 - Complex.I) / 2
      have h00 : (2 * su2S 4 0 0 : ℂ) = e0 := by rw [hs00]; push_cast; dsimp [e0, s3]; field_simp [hsq3_ne]
      have h02 : (su2S 4 0 2 : ℂ) = e0 := by rw [hs02]; push_cast; rfl
      have h22p : ((su2S 4 2 2 : ℂ) + Complex.I) / 2 = ep := by rw [hs22]; push_cast; rfl
      have h22m : ((su2S 4 2 2 : ℂ) - Complex.I) / 2 = em := by rw [hs22]; push_cast; rfl
      have hs0 : so3Level4S 0 0 = e0 := h00
      have hs1 : so3Level4S 0 1 = e0 := h02
      have hs2 : so3Level4S 0 2 = e0 := h02
      have hs3 : so3Level4S 1 0 = e0 := h02
      have hs4 : so3Level4S 1 1 = ep := h22p
      have hs5 : so3Level4S 1 2 = em := h22m
      have hs6 : so3Level4S 2 0 = e0 := h02
      have hs7 : so3Level4S 2 1 = em := h22m
      have hs8 : so3Level4S 2 2 = ep := h22p
      have hce0 : starRingEnd ℂ e0 = e0 := by dsimp [e0, s3]; simp
      have hcep : starRingEnd ℂ ep = em := by dsimp [ep, em, s3]; simp [sub_eq_add_neg, map_ofNat]
      have hcem : starRingEnd ℂ em = ep := by dsimp [ep, em, s3]; simp [sub_eq_add_neg, map_ofNat]
      have hct : ∀ a b : Fin 3, so3Level4S.conjTranspose a b = starRingEnd ℂ (so3Level4S b a) := fun _ _ ↦ rfl
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [hct]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hce0, hcep, hcem,
          Matrix.one_apply, Fin.reduceEq, ↓reduceIte] <;>
        (dsimp [e0, ep, em, s3]; field_simp [hsq3_ne]; (try ring_nf); (try simp only [Complex.I_sq, hsq3]); (try norm_num))
    · let s3 : ℂ := (Real.sqrt 3 : ℂ)
      let e0 : ℂ := 1 / s3
      let ep : ℂ := (-1 / s3 + Complex.I) / 2
      let em : ℂ := (-1 / s3 - Complex.I) / 2
      have h00 : (2 * su2S 4 0 0 : ℂ) = e0 := by rw [hs00]; push_cast; dsimp [e0, s3]; field_simp [hsq3_ne]
      have h02 : (su2S 4 0 2 : ℂ) = e0 := by rw [hs02]; push_cast; rfl
      have h22p : ((su2S 4 2 2 : ℂ) + Complex.I) / 2 = ep := by rw [hs22]; push_cast; rfl
      have h22m : ((su2S 4 2 2 : ℂ) - Complex.I) / 2 = em := by rw [hs22]; push_cast; rfl
      have hs0 : so3Level4S 0 0 = e0 := h00
      have hs1 : so3Level4S 0 1 = e0 := h02
      have hs2 : so3Level4S 0 2 = e0 := h02
      have hs3 : so3Level4S 1 0 = e0 := h02
      have hs4 : so3Level4S 1 1 = ep := h22p
      have hs5 : so3Level4S 1 2 = em := h22m
      have hs6 : so3Level4S 2 0 = e0 := h02
      have hs7 : so3Level4S 2 1 = em := h22m
      have hs8 : so3Level4S 2 2 = ep := h22p
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, so3Level4C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.tail_cons] <;>
        (try dsimp [e0, ep, em, s3]) <;> (try field_simp [hsq3_ne]) <;> (try ring_nf) <;>
        (try simp only [Complex.I_sq, hsq3]) <;> (try ring_nf) <;> (try norm_num)

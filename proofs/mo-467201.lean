import OMAStatements.S_mo_467201
import Mathlib

namespace OMA467201

open Real MeasureTheory

variable {T : ℝ}

lemma ker_cont (m : ℤ) : Continuous fun t : ℝ => (fourier m (t : AddCircle T) : ℂ) :=
  (fourier m).continuous.comp (AddCircle.continuous_mk' T)

lemma ker_dil (n k : ℤ) (t : ℝ) :
    (fourier (n * k) (t : AddCircle T) : ℂ) = fourier k (((n : ℝ) * t : ℝ) : AddCircle T) := by
  simp only [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma uniq [hT : Fact (0 < T)] (g : ℝ → ℂ) (hc : Continuous g) (hp : Function.Periodic g T)
    (h : ∀ m : ℤ, ∫ t in (0:ℝ)..T, (fourier (-m) (t : AddCircle T) : ℂ) * g t = 0) (t : ℝ) :
    g t = 0 := by
  let G : C(AddCircle T, ℂ) := ⟨hp.lift, hc.quotient_liftOn' _⟩
  have hG : ∀ n : ℤ, fourierCoeff G n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    have : ∀ x : ℝ, (fourier (-n) (x : AddCircle T)) • G x
        = fourier (-n) (x : AddCircle T) * g x := fun x => rfl
    simp only [this, h n, smul_zero]
  have hs : Summable (fourierCoeff G) := by
    have : fourierCoeff G = fun _ => 0 := funext hG
    rw [this]; exact summable_zero
  have := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle T)
  simp only [hG, zero_smul] at this
  exact (this.unique hasSum_zero)

lemma dil_dvd (g : ℝ → ℂ) (hc : Continuous g) (hp : Function.Periodic g T) (n : ℤ) (hn : n ≠ 0)
    (k : ℤ) :
    ∫ t in (0:ℝ)..T, (fourier (-(n * k)) (t : AddCircle T) : ℂ) * g (n * t)
      = ∫ t in (0:ℝ)..T, (fourier (-k) (t : AddCircle T) : ℂ) * g t := by
  set ψ : ℝ → ℂ := fun s => (fourier (-k) (s : AddCircle T) : ℂ) * g s with hψ
  have hψc : Continuous ψ := (ker_cont (-k)).mul hc
  have hψp : Function.Periodic ψ T := by
    intro s
    show (fourier (-k) ((s + T : ℝ) : AddCircle T) : ℂ) * g (s + T) = _
    rw [AddCircle.coe_add_period, hp s]
  have h1 : ∀ t : ℝ, (fourier (-(n * k)) (t : AddCircle T) : ℂ) * g (n * t) = ψ ((n:ℝ) * t) := by
    intro t
    rw [← mul_neg, ker_dil]
  simp only [h1]
  rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hn)]
  have h2 := hψp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hψc.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul] at h2
  rw [mul_zero, h2, Complex.real_smul]
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  push_cast
  field_simp

lemma dil_ndvd (g : ℝ → ℂ) (hp : Function.Periodic g T) (hT : T ≠ 0) (n m : ℤ) (hn : n ≠ 0)
    (h : ¬ n ∣ m) :
    ∫ t in (0:ℝ)..T, (fourier (-m) (t : AddCircle T) : ℂ) * g (n * t) = 0 := by
  set φ : ℝ → ℂ := fun t => (fourier (-m) (t : AddCircle T) : ℂ) * g (n * t) with hφ
  have hφp : Function.Periodic φ T := by
    intro t
    show (fourier (-m) ((t + T : ℝ) : AddCircle T) : ℂ) * g (n * (t + T)) = _
    rw [AddCircle.coe_add_period, mul_add]
    have := hp.int_mul n (n * t)
    rw [this]
  set δ : ℝ := T / n with hδ
  set ω : ℂ := fourier (-m) (δ : AddCircle T) with hω_def
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hshift : ∀ t, φ (t + δ) = ω * φ t := by
    intro t
    show (fourier (-m) ((t + δ : ℝ) : AddCircle T) : ℂ) * g (n * (t + δ))
      = ω * (fourier (-m) (t : AddCircle T) * g (n * t))
    have e1 : (n : ℝ) * (t + δ) = n * t + T := by rw [hδ]; field_simp
    rw [e1, hp]
    have e2 : (fourier (-m) ((t + δ : ℝ) : AddCircle T) : ℂ)
        = ω * fourier (-m) (t : AddCircle T) := by
      simp only [hω_def, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e2, mul_assoc]
  have hω : ω ≠ 1 := by
    intro hω1
    rw [hω_def, hδ, fourier_coe_apply, Complex.exp_eq_one_iff] at hω1
    obtain ⟨j, hj⟩ := hω1
    apply h
    refine ⟨-j, ?_⟩
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
    have h4 : (m : ℂ) + n * j = 0 := by
      push_cast at hj
      field_simp at hj
      linear_combination (-1 : ℂ) * hj
    have h5 : m + n * j = 0 := by exact_mod_cast h4
    linarith
  have key : ∫ t in (0:ℝ)..T, φ t = ω * ∫ t in (0:ℝ)..T, φ t := by
    calc ∫ t in (0:ℝ)..T, φ t = ∫ t in δ..δ + T, φ t := by
          have := hφp.intervalIntegral_add_eq 0 δ
          rwa [zero_add] at this
      _ = ∫ t in (0:ℝ)..T, φ (t + δ) := by
          rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm]
      _ = ω * ∫ t in (0:ℝ)..T, φ t := by
          simp only [hshift]
          rw [intervalIntegral.integral_const_mul]
  have h6 : (1 - ω) * ∫ t in (0:ℝ)..T, φ t = 0 := by linear_combination key
  rcases mul_eq_zero.mp h6 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hω
  · exact h1

lemma ker_zero (t : ℝ) : (fourier (-(0:ℤ)) (t : AddCircle T) : ℂ) = 1 := by simp

lemma coeff_eq (g : ℝ → ℂ) (hc : Continuous g) (l : ℤ →₀ ℂ)
    (H : ∀ t : ℝ, ∑ n ∈ l.support, l n * g (n * t) = 0) (m : ℤ) :
    ∑ n ∈ l.support,
      l n * ∫ t in (0:ℝ)..T, (fourier (-m) (t : AddCircle T) : ℂ) * g (n * t) = 0 := by
  have h1 : ∫ t in (0:ℝ)..T, ∑ n ∈ l.support,
      l n * ((fourier (-m) (t : AddCircle T) : ℂ) * g (n * t)) = 0 := by
    have h0 : ∀ t : ℝ, ∑ n ∈ l.support,
        l n * ((fourier (-m) (t : AddCircle T) : ℂ) * g (n * t)) = 0 := by
      intro t
      have h := congrArg (fun z => (fourier (-m) (t : AddCircle T) : ℂ) * z) (H t)
      simp only [Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun n _ => by ring
    simp only [h0]
    exact intervalIntegral.integral_zero
  rw [intervalIntegral.integral_finsetSum] at h1
  · rw [← h1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro n _
    exact (continuous_const.mul ((ker_cont (-m)).mul
      (hc.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _

lemma key [hT : Fact (0 < T)] (g : ℝ → ℂ) (hc : Continuous g) (hp : Function.Periodic g T)
    (ε : ℂ) (hpar : ∀ t, g (-t) = ε * g t)
    (hmean : ∫ t in (0:ℝ)..T, g t = 0) (hg : ∃ t, g t ≠ 0)
    (l : ℤ →₀ ℂ) (hl0 : l 0 = 0)
    (H : ∀ t : ℝ, ∑ n ∈ l.support, l n * g (n * t) = 0)
    (N : ℕ) (hN : 0 < N) (hmin : ∀ n : ℤ, n.natAbs < N → l n = 0) :
    l N + ε * l (-(N : ℤ)) = 0 := by
  set b : ℤ → ℂ := fun k => ∫ t in (0:ℝ)..T, (fourier (-k) (t : AddCircle T) : ℂ) * g t with hb
  have hT0 : T ≠ 0 := hT.out.ne'
  have hb0 : b 0 = 0 := by
    simp only [hb, ker_zero, one_mul]
    exact hmean
  have hbneg : ∀ k, b (-k) = ε * b k := by
    intro k
    have h1 := dil_dvd g hc hp (-1) (by norm_num) (-k)
    have h2 : ∀ t : ℝ, (fourier (-(-1 * -k)) (t : AddCircle T) : ℂ) * g (((-1 : ℤ) : ℝ) * t)
        = ε * ((fourier (-k) (t : AddCircle T) : ℂ) * g t) := by
      intro t
      have e1 : (((-1 : ℤ) : ℝ) * t) = -t := by push_cast; ring
      have e2 : -(-1 * -k) = -k := by ring
      rw [e1, e2, hpar]; ring
    simp only [h2] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.symm
  have hbex : ∃ k, b k ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    obtain ⟨t, ht⟩ := hg
    exact ht (uniq g hc hp hcon t)
  have hbexN : ∃ D : ℕ, 0 < D ∧ b D ≠ 0 := by
    obtain ⟨k, hk⟩ := hbex
    refine ⟨k.natAbs, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos k.natAbs with h0 | h0
      · exfalso; apply hk; rw [Int.natAbs_eq_zero.mp h0]; exact hb0
      · exact h0
    · rcases Int.natAbs_eq k with h1 | h1
      · rw [← h1]; exact hk
      · intro h2; apply hk; rw [h1, hbneg, h2, mul_zero]
  classical
  obtain ⟨hDpos, hbD⟩ := Nat.find_spec hbexN
  set D := Nat.find hbexN with hD
  have hDmin : ∀ k : ℤ, k.natAbs < D → b k = 0 := by
    intro k hk
    have h1 : b (k.natAbs : ℤ) = 0 := by
      rcases Nat.eq_zero_or_pos k.natAbs with h0 | h0
      · rw [h0, Nat.cast_zero]; exact hb0
      · by_contra h2
        exact Nat.find_min hbexN hk ⟨h0, h2⟩
    rcases Int.natAbs_eq k with h2 | h2
    · rw [h2]; exact h1
    · rw [h2, hbneg, h1, mul_zero]
  have hsum := coeff_eq (T := T) g hc l H ((N : ℤ) * D)
  rw [Finset.sum_eq_add (N : ℤ) (-(N : ℤ))] at hsum
  · have e1 : ∫ t in (0:ℝ)..T, (fourier (-((N : ℤ) * D)) (t : AddCircle T) : ℂ)
        * g (((N : ℤ) : ℝ) * t) = b D :=
      dil_dvd g hc hp N (by exact_mod_cast hN.ne') D
    have e2 : ∫ t in (0:ℝ)..T, (fourier (-((N : ℤ) * D)) (t : AddCircle T) : ℂ)
        * g (((-(N : ℤ) : ℤ) : ℝ) * t) = ε * b D := by
      have h := dil_dvd g hc hp (-(N:ℤ)) (by simpa using hN.ne') (-(D:ℤ))
      rw [neg_mul_neg] at h
      rw [h]; exact hbneg D
    rw [e1, e2] at hsum
    have h : (l N + ε * l (-(N:ℤ))) * b D = 0 := by linear_combination hsum
    exact (mul_eq_zero.mp h).resolve_right hbD
  · intro h
    have h' : (N : ℤ) = 0 := by linarith
    exact hN.ne' (by exact_mod_cast h')
  · intro n hn hne
    have hln : l n ≠ 0 := Finsupp.mem_support_iff.mp hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hln hl0
    by_cases hdvd : n ∣ (N : ℤ) * D
    · obtain ⟨k, hk⟩ := hdvd
      rw [hk, dil_dvd g hc hp n hn0 k]
      have hk' : k.natAbs < D := by
        have h1 : n.natAbs * k.natAbs = N * D := by
          rw [← Int.natAbs_mul, ← hk, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        have h2 : N ≤ n.natAbs := by
          by_contra h3; exact hln (hmin n (not_le.mp h3))
        have h3 : n.natAbs ≠ N := by
          intro h4
          rcases Int.natAbs_eq n with h5 | h5
          · exact hne.1 (by rw [h5, h4])
          · exact hne.2 (by rw [h5, h4])
        have h4 : N < n.natAbs := lt_of_le_of_ne h2 (Ne.symm h3)
        by_contra h5
        rw [not_lt] at h5
        nlinarith
      show l n * b k = 0
      rw [hDmin k hk', mul_zero]
    · rw [dil_ndvd g hp hT0 n _ hn0 hdvd, mul_zero]
  · intro h; rw [Finsupp.notMem_support_iff.mp h, zero_mul]
  · intro h; rw [Finsupp.notMem_support_iff.mp h, zero_mul]

end OMA467201

theorem OMA.solution : type_of% @OMA.S_mo_467201.main := by
  intro f hc hp hne hinj hmean
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [linearIndependent_iff]
  intro l hl
  have H : ∀ t : ℝ, ∑ n ∈ l.support, l n * f (n * t) = 0 := by
    intro t
    have h := congrFun hl t
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h
  have hl0 : l 0 = 0 := by
    have hsum := OMA467201.coeff_eq (T := 2 * Real.pi) f hc l H 0
    rw [Finset.sum_eq_single (0 : ℤ)] at hsum
    · have e : ∫ t in (0:ℝ)..(2 * Real.pi),
          (fourier (-(0:ℤ)) (t : AddCircle (2 * Real.pi)) : ℂ) * f (((0:ℤ):ℝ) * t)
          = ((2 * Real.pi : ℝ) : ℂ) * f 0 := by
        have h0 : ∀ t : ℝ, (fourier (-(0:ℤ)) (t : AddCircle (2 * Real.pi)) : ℂ)
            * f (((0:ℤ):ℝ) * t) = f 0 := by
          intro t; rw [OMA467201.ker_zero, one_mul, Int.cast_zero, zero_mul]
        simp only [h0]
        rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      rw [e] at hsum
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
      exact (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero h2pi (hne 0))
    · intro n _ hn0
      have h := OMA467201.dil_dvd (T := 2 * Real.pi) f hc hp n hn0 0
      rw [mul_zero] at h
      rw [h]
      simp only [OMA467201.ker_zero, one_mul]
      rw [hmean, mul_zero]
    · intro h; rw [Finsupp.notMem_support_iff.mp h, zero_mul]
  by_contra hl_ne
  have hex : ∃ N : ℕ, ∃ n : ℤ, n.natAbs = N ∧ l n ≠ 0 := by
    obtain ⟨n, hn⟩ := Finsupp.ne_iff.mp hl_ne
    exact ⟨n.natAbs, n, rfl, by simpa using hn⟩
  classical
  obtain ⟨n₀, hn₀, hln₀⟩ := Nat.find_spec hex
  have hNmin : ∀ n : ℤ, n.natAbs < Nat.find hex → l n = 0 := by
    intro n hn; by_contra h; exact Nat.find_min hex hn ⟨n, rfl, h⟩
  set N := Nat.find hex with hNdef
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      rw [h0] at hn₀
      rw [Int.natAbs_eq_zero.mp hn₀] at hln₀
      exact hln₀ hl0
    · exact h0
  have gen : ∀ ε : ℂ, ε * ε = 1 → (∃ t, f t + ε * f (-t) ≠ 0) →
      l N + ε * l (-(N:ℤ)) = 0 := by
    intro ε hε hex'
    refine OMA467201.key (T := 2 * Real.pi) (fun t => f t + ε * f (-t)) ?_ ?_ ε ?_ ?_ hex' l hl0 ?_
      N hNpos hNmin
    · exact hc.add (continuous_const.mul (hc.comp continuous_neg))
    · intro t
      show f (t + 2 * Real.pi) + ε * f (-(t + 2 * Real.pi)) = f t + ε * f (-t)
      rw [hp t, neg_add', hp.sub_eq]
    · intro t
      show f (-t) + ε * f (- -t) = ε * (f t + ε * f (-t))
      rw [neg_neg]
      linear_combination (-(f (-t))) * hε
    · have hneg : ∫ t in (0:ℝ)..(2 * Real.pi), f (-t) = 0 := by
        rw [intervalIntegral.integral_comp_neg]
        have h := hp.intervalIntegral_add_eq (-(2 * Real.pi)) 0
        rw [neg_add_cancel, zero_add, hmean] at h
        rw [neg_zero, h]
      have hI : ∫ t in (0:ℝ)..(2 * Real.pi), (f t + ε * f (-t))
          = (∫ t in (0:ℝ)..(2 * Real.pi), f t) + ∫ t in (0:ℝ)..(2 * Real.pi), ε * f (-t) :=
        intervalIntegral.integral_add (hc.intervalIntegrable _ _)
          ((continuous_const.mul (hc.comp continuous_neg)).intervalIntegrable _ _)
      rw [hI, intervalIntegral.integral_const_mul, hmean, hneg, mul_zero, add_zero]
    · intro t
      show ∑ n ∈ l.support, l n * (f (n * t) + ε * f (-(n * t))) = 0
      have h2 : ∑ n ∈ l.support, l n * f (-((n:ℝ) * t)) = 0 := by
        have h := H (-t)
        simpa only [mul_neg] using h
      calc ∑ n ∈ l.support, l n * (f (n * t) + ε * f (-(n * t)))
          = ∑ n ∈ l.support, l n * f (n * t)
              + ε * ∑ n ∈ l.support, l n * f (-(n * t)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ = 0 := by rw [H t, h2]; ring
  have h1 := gen 1 (by ring) ⟨0, fun h => hne 0 (by
    rw [neg_zero, one_mul] at h
    linear_combination h / 2)⟩
  have h2 := gen (-1) (by ring) ⟨Real.pi / 2, fun h => by
    have e1 : f (Real.pi / 2) = f (-(Real.pi / 2) + 2 * Real.pi) := by
      rw [hp]; linear_combination h
    have hpi := Real.pi_pos
    have h3 := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e1
    linarith⟩
  have hlN : l N = 0 := by linear_combination (h1 + h2) / 2
  have hlN' : l (-(N:ℤ)) = 0 := by linear_combination (h1 - h2) / 2
  rcases Int.natAbs_eq n₀ with h | h
  · rw [h, hn₀] at hln₀; exact hln₀ hlN
  · rw [h, hn₀] at hln₀; exact hln₀ hlN'

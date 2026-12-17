import OMAStatements.S_arxiv_2209_11874
import Mathlib

namespace OMA.Aux2209
open OMA.S_arxiv_2209_11874

lemma omega_eq : omega = ⟨-1/2, Real.sqrt 3 / 2⟩ := by
  unfold omega
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : (2 * Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp; norm_num

lemma omega_re : omega.re = -1/2 := by rw [omega_eq]
lemma omega_im : omega.im = Real.sqrt 3 / 2 := by rw [omega_eq]

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma omega_sq : omega ^ 2 = -1 - omega := by
  apply Complex.ext <;> simp [pow_two, omega_re, omega_im] <;> nlinarith [sqrt3_sq]

noncomputable def E (x y : ℤ) : ℂ := (x:ℂ) + (y:ℂ) * omega

lemma E_re (x y : ℤ) : (E x y).re = x - y/2 := by simp [E, omega_re]; ring
lemma E_im (x y : ℤ) : (E x y).im = y * (Real.sqrt 3 / 2) := by simp [E, omega_im]

lemma E_mul (x1 y1 x2 y2 : ℤ) :
    E x1 y1 * E x2 y2 = E (x1*x2 - y1*y2) (x1*y2 + x2*y1 - y1*y2) := by
  unfold E
  have h := omega_sq
  push_cast
  linear_combination ((y1:ℂ) * y2) * h

lemma E_add (x1 y1 x2 y2 : ℤ) : E x1 y1 + E x2 y2 = E (x1+x2) (y1+y2) := by
  unfold E; push_cast; ring

lemma E_sub (x1 y1 x2 y2 : ℤ) : E x1 y1 - E x2 y2 = E (x1-x2) (y1-y2) := by
  unfold E; push_cast; ring

lemma E_neg (x y : ℤ) : -E x y = E (-x) (-y) := by unfold E; push_cast; ring

lemma E_inj {x y x' y' : ℤ} (h : E x y = E x' y') : x = x' ∧ y = y' := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [E_im, E_im] at him
  rw [E_re, E_re] at hre
  have hs : (0:ℝ) < Real.sqrt 3 / 2 := by positivity
  have hy : (y:ℝ) = y' := by
    have := mul_right_cancel₀ hs.ne' him; exact this
  have hy' : y = y' := by exact_mod_cast hy
  subst hy'
  refine ⟨?_, rfl⟩
  have : (x:ℝ) = x' := by linarith
  exact_mod_cast this

lemma normSq_E (x y : ℤ) : Complex.normSq (E x y) = ((x^2 - x*y + y^2 : ℤ) : ℝ) := by
  rw [Complex.normSq_apply, E_re, E_im]
  push_cast
  nlinarith [sqrt3_sq]

lemma mem_iff (z : ℂ) : z ∈ integers ↔ ∃ x y : ℤ, z = E x y := by
  constructor
  · intro hz
    unfold integers at hz
    induction hz using Subring.closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff] at hx; exact ⟨0, 1, by simp [E, hx]⟩
    | zero => exact ⟨0, 0, by simp [E]⟩
    | one => exact ⟨1, 0, by simp [E]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, E_add _ _ _ _⟩
    | neg x _ hx =>
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨-a, -b, E_neg _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
      exact ⟨_, _, E_mul _ _ _ _⟩
  · rintro ⟨x, y, rfl⟩
    unfold E integers
    apply Subring.add_mem _ (intCast_mem _ x)
    exact Subring.mul_mem _ (intCast_mem _ y) (Subring.subset_closure rfl)

lemma E_mem (x y : ℤ) : E x y ∈ integers := (mem_iff _).mpr ⟨x, y, rfl⟩

noncomputable def EE (x y : ℤ) : Eisenstein := ⟨E x y, E_mem x y⟩

lemma EE_surj (a : Eisenstein) : ∃ x y : ℤ, a = EE x y := by
  obtain ⟨x, y, h⟩ := (mem_iff a.1).mp a.2
  exact ⟨x, y, Subtype.ext h⟩

lemma EE_coe (x y : ℤ) : ((EE x y : Eisenstein) : ℂ) = E x y := rfl

lemma EE_mul (x1 y1 x2 y2 : ℤ) :
    EE x1 y1 * EE x2 y2 = EE (x1*x2 - y1*y2) (x1*y2 + x2*y1 - y1*y2) :=
  Subtype.ext (E_mul _ _ _ _)

lemma EE_sub (x1 y1 x2 y2 : ℤ) : EE x1 y1 - EE x2 y2 = EE (x1-x2) (y1-y2) :=
  Subtype.ext (E_sub _ _ _ _)

lemma EE_inj {x y x' y' : ℤ} (h : EE x y = EE x' y') : x = x' ∧ y = y' :=
  E_inj (congrArg Subtype.val h)

lemma EE_one : (1 : Eisenstein) = EE 1 0 := Subtype.ext (by simp [EE, E])
lemma EE_zero : (0 : Eisenstein) = EE 0 0 := Subtype.ext (by simp [EE, E])
lemma EE_omega : omegaInt = EE 0 1 := Subtype.ext (by simp [EE, E, omegaInt])
lemma EE_natCast (k : ℕ) : (k : Eisenstein) = EE k 0 := Subtype.ext (by simp [EE, E])
lemma EE_three : (3 : Eisenstein) = EE 3 0 := by
  rw [show (3:Eisenstein) = ((3:ℕ):Eisenstein) by norm_cast, EE_natCast]; rfl

/-- divisibility in coordinates -/
lemma dvd_iff (a b : Eisenstein) : a ∣ b ↔ ∃ u v : ℤ, b = a * EE u v := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨u, v, rfl⟩ := EE_surj c
    exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, h⟩; exact ⟨_, h⟩

lemma three_dvd_iff (x y : ℤ) : (3 : Eisenstein) ∣ EE x y ↔ 3 ∣ x ∧ 3 ∣ y := by
  rw [dvd_iff, EE_three]
  constructor
  · rintro ⟨u, v, h⟩
    rw [EE_mul] at h
    obtain ⟨h1, h2⟩ := EE_inj h
    exact ⟨⟨u, by rw [h1]; ring⟩, ⟨v, by rw [h2]; ring⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨u, v, by rw [EE_mul]; congr 1 <;> ring⟩


def nrm (x y : ℤ) : ℤ := x^2 - x*y + y^2

lemma nrm_nonneg (x y : ℤ) : 0 ≤ nrm x y := by unfold nrm; nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

lemma nrm_pos {x y : ℤ} (h : ¬ (x = 0 ∧ y = 0)) : 1 ≤ nrm x y := by
  unfold nrm
  by_contra hc
  push Not at hc
  have h1 : x^2 - x*y + y^2 ≤ 0 := by omega
  have hx : x = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y, sq_nonneg (x+y)]
  have hy : y = 0 := by subst hx; nlinarith
  exact h ⟨hx, hy⟩

lemma normSq_EE (x y : ℤ) : Complex.normSq ((EE x y : Eisenstein) : ℂ) = (nrm x y : ℝ) := by
  rw [EE_coe, normSq_E]; rfl

lemma nrm_mul (x1 y1 x2 y2 : ℤ) :
    nrm (x1*x2 - y1*y2) (x1*y2 + x2*y1 - y1*y2) = nrm x1 y1 * nrm x2 y2 := by
  unfold nrm; ring

lemma nrm_eq_one {x y : ℤ} (h : nrm x y = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨
    (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
  unfold nrm at h
  have hx : x^2 ≤ 4 := by nlinarith [sq_nonneg (x - 2*y)]
  have hy : y^2 ≤ 4 := by nlinarith [sq_nonneg (2*x - y)]
  have hx' : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  have hy' : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨h1, h2⟩ := hx'; obtain ⟨h3, h4⟩ := hy'
  interval_cases x <;> interval_cases y <;> simp_all

lemma isUnit_of_nrm_one {x y : ℤ} (h : nrm x y = 1) : IsUnit (EE x y) := by
  have h' : EE x y * EE (x - y) (-y) = 1 := by
    rw [EE_mul, EE_one]
    unfold nrm at h
    congr 1 <;> nlinarith
  exact isUnit_iff_exists_inv.mpr ⟨_, h'⟩

lemma nrm_of_isUnit {x y : ℤ} (h : IsUnit (EE x y)) : nrm x y = 1 := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists.mp h
  obtain ⟨u, v, rfl⟩ := EE_surj b
  rw [EE_mul, EE_one] at hb
  have h1 := congrArg (fun t : Eisenstein => Complex.normSq (t : ℂ)) hb.1
  simp only [normSq_EE] at h1
  rw [nrm_mul] at h1
  have h2 : nrm x y * nrm u v = nrm 1 0 := by exact_mod_cast h1
  have h3 : nrm 1 0 = 1 := by unfold nrm; ring
  rw [h3] at h2
  have := nrm_nonneg x y; have := nrm_nonneg u v
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
  · exact h
  · omega

/-- a prime congruent to 1 mod 3 cannot divide an element of norm 3 -/
lemma prime_not_dvd_norm3 {p w : Eisenstein} (hp : Prime p) (h3 : (3 : Eisenstein) ∣ p - 1)
    (hw : ∃ x y : ℤ, w = EE x y ∧ nrm x y = 3) (hd : p ∣ w) : False := by
  obtain ⟨x, y, rfl, hn⟩ := hw
  obtain ⟨px, py, rfl⟩ := EE_surj p
  obtain ⟨u, v, huv⟩ := (dvd_iff _ _).mp hd
  rw [EE_mul] at huv
  obtain ⟨e1, e2⟩ := EE_inj huv
  have hm : nrm px py * nrm u v = 3 := by rw [← nrm_mul, ← e1, ← e2, hn]
  rw [EE_one, EE_sub, three_dvd_iff] at h3
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h3
  have hpx : px = 1 + 3 * s := by omega
  have hpy : py = 3 * t := by omega
  have hmod : nrm px py % 3 = 1 := by
    unfold nrm; rw [hpx, hpy]; ring_nf; omega
  have hpos := nrm_nonneg px py
  have hpos2 := nrm_nonneg u v
  have : nrm px py = 1 := by
    have hdvd : nrm px py ∣ 3 := ⟨nrm u v, hm.symm⟩
    have hle : nrm px py ≤ 3 := Int.le_of_dvd (by norm_num) hdvd
    interval_cases h : nrm px py <;> omega
  exact hp.not_isUnit (isUnit_of_nrm_one this)

lemma primeSymbol_norm_le (b p : Eisenstein) (hp : Prime p) (h3 : (3 : Eisenstein) ∣ p - 1) :
    ‖primeSymbol b p‖ ≤ 1 := by
  unfold primeSymbol
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  set e := (⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3
  have hw : ‖omega‖ = 1 := by
    unfold omega; exact Complex.norm_exp_ofReal_mul_I _
  have key : ∀ (A B : Eisenstein), p ∣ b ^ e - A → p ∣ b ^ e - B →
      (∃ x y : ℤ, A - B = EE x y ∧ nrm x y = 3) → False := by
    intro A B hA hB hAB
    have : p ∣ A - B := by
      have := dvd_sub hB hA
      rwa [show b ^ e - B - (b ^ e - A) = A - B by ring] at this
    obtain ⟨x, y, hxy, hn⟩ := hAB
    exact prime_not_dvd_norm3 hp h3 ⟨x, y, hxy, hn⟩ (hxy ▸ this)
  have o1 : omegaInt ^ 0 - omegaInt ^ 1 = EE 1 (-1) := by
    rw [pow_zero, pow_one, EE_one, EE_omega, EE_sub]; rfl
  have o2 : omegaInt ^ 0 - omegaInt ^ 2 = EE 2 1 := by
    rw [pow_zero, EE_one, EE_omega, pow_two, EE_mul, EE_sub]; rfl
  have o3 : omegaInt ^ 1 - omegaInt ^ 2 = EE 1 2 := by
    rw [pow_one, EE_omega, pow_two, EE_mul, EE_sub]; rfl
  have n1 : nrm 1 (-1) = 3 := by unfold nrm; norm_num
  have n2 : nrm 2 1 = 3 := by unfold nrm; norm_num
  have n3 : nrm 1 2 = 3 := by unfold nrm; norm_num
  by_cases c0 : p ∣ b ^ e - omegaInt ^ 0 <;> by_cases c1 : p ∣ b ^ e - omegaInt ^ 1 <;>
    by_cases c2 : p ∣ b ^ e - omegaInt ^ 2 <;> simp only [c0, c1, c2, if_true, if_false]
  all_goals first
    | exact (key _ _ c0 c1 ⟨1, -1, o1, n1⟩).elim
    | exact (key _ _ c0 c2 ⟨2, 1, o2, n2⟩).elim
    | exact (key _ _ c1 c2 ⟨1, 2, o3, n3⟩).elim
    | simp [hw]

lemma cubicSymbol_norm_le (b a : Eisenstein) : ‖cubicSymbol b a‖ ≤ 1 := by
  unfold cubicSymbol
  dsimp only
  split_ifs with h
  · rw [norm_prod]
    apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact primeSymbol_norm_le b p hp.1 hp.2.1
  · simp


lemma nrm_coe (x y : ℤ) : ‖((EE x y : Eisenstein) : ℂ)‖ ^ 2 = (nrm x y : ℝ) := by
  rw [← normSq_EE, Complex.sq_norm]

lemma conj_mul (x y : ℤ) : EE x y * EE (x - y) (-y) = EE (nrm x y) 0 := by
  rw [EE_mul]; unfold nrm; congr 1 <;> ring

lemma quot_surj (x y : ℤ) (hN : 0 < nrm x y) :
    Function.Surjective (fun ij : Fin (nrm x y).toNat × Fin (nrm x y).toNat =>
      Ideal.Quotient.mk (Ideal.span {EE x y}) (EE ij.1 ij.2)) := by
  intro r
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨u, v, rfl⟩ := EE_surj z
  set N := nrm x y with hNdef
  have hN' : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hN.le
  refine ⟨(⟨(u % N).toNat, ?_⟩, ⟨(v % N).toNat, ?_⟩), ?_⟩
  · have := Int.emod_lt_of_pos u hN; have := Int.emod_nonneg u hN.ne'; omega
  · have := Int.emod_lt_of_pos v hN; have := Int.emod_nonneg v hN.ne'; omega
  · simp only
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    have h1 : (((u % N).toNat : ℕ) : ℤ) = u % N := Int.toNat_of_nonneg (Int.emod_nonneg u hN.ne')
    have h2 : (((v % N).toNat : ℕ) : ℤ) = v % N := Int.toNat_of_nonneg (Int.emod_nonneg v hN.ne')
    rw [h1, h2, EE_sub]
    refine ⟨EE (x - y) (-y) * EE (-(u / N)) (-(v / N)), ?_⟩
    rw [← mul_assoc, conj_mul, EE_mul]
    congr 1
    · have := Int.emod_def u N; rw [← hNdef]; linarith
    · have := Int.emod_def v N; rw [← hNdef]; linarith

lemma addChar_norm (z : ℂ) : ‖additiveCharacter z‖ = 1 := by
  unfold additiveCharacter; exact Complex.norm_exp_ofReal_mul_I _

lemma gaussSum_norm_le (μ : ℂ) (x y : ℤ) (hN : 0 < nrm x y) :
    ‖OMA.S_arxiv_2209_11874.gaussSum μ (EE x y)‖ ≤ (nrm x y : ℝ) ^ 2 := by
  classical
  have hs := quot_surj x y hN
  have : Finite (Eisenstein ⧸ Ideal.span {EE x y}) := Finite.of_surjective _ hs
  let _ : Fintype (Eisenstein ⧸ Ideal.span {EE x y}) := Fintype.ofFinite _
  unfold OMA.S_arxiv_2209_11874.gaussSum
  rw [tsum_fintype]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Eisenstein ⧸ Ideal.span {EE x y},
      ‖cubicSymbol (3 * r.out) (EE x y) *
        additiveCharacter (3 * μ * ((r.out : Eisenstein) : ℂ) / ((EE x y : Eisenstein) : ℂ))‖ ≤ 1 := by
    intro r
    rw [norm_mul, addChar_norm, mul_one]
    exact cubicSymbol_norm_le _ _
  refine (Finset.sum_le_sum (fun r _ => hterm r)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  have hc := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  have hN' : ((nrm x y).toNat : ℝ) = (nrm x y : ℝ) := by
    have := Int.toNat_of_nonneg hN.le
    exact_mod_cast this
  calc (Fintype.card (Eisenstein ⧸ Ideal.span {EE x y}) : ℝ)
      ≤ ((nrm x y).toNat * (nrm x y).toNat : ℕ) := by exact_mod_cast hc
    _ = (nrm x y : ℝ) ^ 2 := by push_cast; rw [hN']; ring


lemma lambda_eq : lambda = ⟨0, Real.sqrt 3⟩ := by
  apply Complex.ext <;> simp [lambda, omega_re, omega_im] <;> ring

lemma norm_lambda : ‖lambda‖ = Real.sqrt 3 := by
  rw [lambda_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Real.sqrt_sq (Real.sqrt_nonneg 3)]

lemma norm_omega : ‖omega‖ = 1 := by unfold omega; exact Complex.norm_exp_ofReal_mul_I _

lemma norm_phase (j : Fin 3) : ‖phase j‖ = 1 := by
  unfold phase; split_ifs
  all_goals first | exact Complex.norm_exp_ofReal_mul_I _ | simp

lemma rpow3 (m : ℕ) : (3:ℝ) ^ ((m:ℝ)/2) = Real.sqrt 3 ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

lemma sqrt3_ge_one : 1 ≤ Real.sqrt 3 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)

lemma key_ineq (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (m : ℕ) (k : ℤ)
    (hmk : (m:ℤ) ≤ 14 + 3*k) :
    A^4 * (B/A) * Real.sqrt 3 ^ m ≤ 3^7 * (Real.sqrt 3 ^ k * A * B^3)^3 := by
  set t := Real.sqrt 3 with ht
  have ht1 : 1 ≤ t := sqrt3_ge_one
  have ht0 : 0 < t := by linarith
  have h14 : (3:ℝ)^7 = t ^ (14:ℤ) := by
    rw [show (14:ℤ) = ((14:ℕ):ℤ) by rfl, zpow_natCast, show 14 = 2 * 7 by rfl, pow_mul, ht,
      sqrt3_sq]
  have hz : t ^ m ≤ t ^ (14:ℤ) * (t ^ k) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast (t ^ k), ← zpow_mul, ← zpow_add₀ ht0.ne']
    exact zpow_le_zpow_right₀ ht1 (by push_cast; linarith)
  have hB9 : B ≤ B^9 := by
    calc B = B^1 := (pow_one B).symm
      _ ≤ B^9 := pow_le_pow_right₀ hB (by norm_num)
  have hA0 : 0 < A := by linarith
  have e1 : A^4 * (B/A) * t^m = A^3 * B * t^m := by field_simp
  have e2 : (3:ℝ)^7 * (t ^ k * A * B^3)^3 = A^3 * B^9 * (t ^ (14:ℤ) * (t^k)^3) := by
    rw [h14]; ring
  rw [e1, e2]
  have hpos : 0 ≤ t ^ m := by positivity
  have hA3 : 0 < A^3 := by positivity
  calc A^3 * B * t^m ≤ A^3 * B^9 * t^m := by gcongr
    _ ≤ A^3 * B^9 * (t ^ (14:ℤ) * (t^k)^3) := by gcongr

lemma ne_zero_of_decomp {a b : Eisenstein} (h : ThetaDecomposition a b) : a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨h.1.ne_zero, ?_⟩
  rintro rfl
  have := h.2.2
  rw [zero_sub, EE_one, show -EE 1 0 = EE (-1) 0 from Subtype.ext (E_neg 1 0), three_dvd_iff] at this
  omega

lemma norm_ge_one {a : Eisenstein} (ha : a ≠ 0) : 1 ≤ ‖(a:ℂ)‖ := by
  obtain ⟨x, y, rfl⟩ := EE_surj a
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; exact ha EE_zero.symm
  have h1 := nrm_pos hxy
  have h2 := nrm_coe x y
  have h3 : (1:ℝ) ≤ nrm x y := by exact_mod_cast h1
  nlinarith [norm_nonneg ((EE x y : Eisenstein) : ℂ)]

lemma gauss_bound (μ : ℂ) {a : Eisenstein} (ha : a ≠ 0) :
    ‖OMA.S_arxiv_2209_11874.gaussSum μ a‖ ≤ ‖(a:ℂ)‖ ^ 4 := by
  obtain ⟨x, y, rfl⟩ := EE_surj a
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; exact ha EE_zero.symm
  have h1 := nrm_pos hxy
  refine (gaussSum_norm_le μ x y (by omega)).trans (le_of_eq ?_)
  rw [← nrm_coe]; ring

lemma theta_value_bound {μ z : ℂ} (h : ThetaValue μ z) : ‖z‖ ≤ 3^7 * ‖μ‖^3 := by
  rcases h with ⟨a, b, n, j, u, hd, hn, hu, hμ, hz⟩ | ⟨a, b, n, u, hd, hu, hμ, hz⟩
  · obtain ⟨ha, hb⟩ := ne_zero_of_decomp hd
    have hA := norm_ge_one ha; have hB := norm_ge_one hb
    have hu1 : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
    have hmu : ‖μ‖ = Real.sqrt 3 ^ ((3 * (n:ℤ)) - 4) * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 := by
      rw [hμ]; simp only [norm_mul, norm_pow, norm_zpow, hu1, norm_omega, norm_lambda]; ring
    have hr : (3:ℝ) ^ ((n:ℝ)/2 + 2) = Real.sqrt 3 ^ (n + 4) := by
      rw [← rpow3]; congr 1; push_cast; ring
    have hz' : ‖z‖ ≤ ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * Real.sqrt 3 ^ (n+4) := by
      rw [hz, norm_mul, norm_mul, norm_phase, one_mul, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_div, hr]
      rw [show ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * Real.sqrt 3 ^ (n+4) =
        ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖ * Real.sqrt 3 ^ (n+4)) by ring]
      exact mul_le_mul_of_nonneg_right (gauss_bound _ ha) (by positivity)
    refine hz'.trans ?_
    rw [hmu]
    exact key_ineq _ _ hA hB _ _ (by push_cast; omega)
  · obtain ⟨ha, hb⟩ := ne_zero_of_decomp hd
    have hA := norm_ge_one ha; have hB := norm_ge_one hb
    have hu1 : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
    have hmu : ‖μ‖ = Real.sqrt 3 ^ ((3 * (n:ℤ)) - 3) * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 := by
      rw [hμ]; simp only [norm_mul, norm_pow, norm_zpow, hu1, norm_lambda]; ring
    have hr : (3:ℝ) ^ (((n:ℝ) + 5) / 2) = Real.sqrt 3 ^ (n + 5) := by
      rw [← rpow3]; congr 1; push_cast; ring
    have hz' : ‖z‖ ≤ ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * Real.sqrt 3 ^ (n+5) := by
      rw [hz, norm_mul, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_div, hr]
      rw [show ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * Real.sqrt 3 ^ (n+5) =
        ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖ * Real.sqrt 3 ^ (n+5)) by ring]
      exact mul_le_mul_of_nonneg_right (gauss_bound _ ha) (by positivity)
    refine hz'.trans ?_
    rw [hmu]
    exact key_ineq _ _ hA hB _ _ (by push_cast; omega)

lemma theta_bound (μ : ℂ) : ‖theta μ‖ ≤ 3^7 * ‖μ‖^3 := by
  unfold theta
  split_ifs with h
  · exact theta_value_bound (Classical.choose_spec h)
  · simp


/-! geometry of the terms for d = 2 -/

lemma lambda_E : lambda = E 1 2 := by simp [lambda, E]

lemma lambda_cube : lambda ^ 3 = E (-3) (-6) := by
  rw [lambda_E, pow_succ, pow_two, E_mul, E_mul]; norm_num

lemma lambda_ne : lambda ≠ 0 := by
  intro h; have := congrArg Complex.im h; rw [lambda_eq] at this; simp at this

noncomputable def nu (a : Eisenstein) : ℂ := (a : ℂ) / lambda ^ 3
noncomputable def nu' (a : Eisenstein) : ℂ := 1 + ((2:ℕ) : ℂ) * nu a

lemma norm_lambda_pow (k : ℕ) : ‖lambda ^ k‖ = Real.sqrt 3 ^ k := by rw [norm_pow, norm_lambda]

lemma nu'_eq (x y : ℤ) : nu' (EE x y) = E (2*x - 3) (2*y - 6) / lambda ^ 3 := by
  unfold nu' nu
  have h3 : lambda ^ 3 ≠ 0 := pow_ne_zero _ lambda_ne
  rw [lambda_cube] at h3 ⊢
  rw [EE_coe, eq_div_iff h3, add_mul, mul_assoc, div_mul_cancel₀ _ h3]
  unfold E; push_cast; ring

lemma sqrt3_pow6 : Real.sqrt 3 ^ 6 = 27 := by
  rw [show 6 = 2 * 3 by rfl, pow_mul, sqrt3_sq]; norm_num

lemma sqrt3_pow3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sqrt3_sq]

/-- the size of the product `ν ν'` -/
noncomputable def rr (a : Eisenstein) : ℝ := ‖nu a * nu' a‖

lemma rr_eq (x y : ℤ) : rr (EE x y) = ‖E x y‖ * ‖E (2*x - 3) (2*y - 6)‖ / 27 := by
  unfold rr
  rw [nu'_eq, nu, EE_coe, norm_mul, norm_div, norm_div, norm_lambda_pow, sqrt3_pow3]
  have : (0:ℝ) < Real.sqrt 3 := by positivity
  have h3 : (3 * Real.sqrt 3) * (3 * Real.sqrt 3) = 27 := by nlinarith [sqrt3_sq]
  field_simp
  rw [sqrt3_sq]; ring

lemma normE_sq (x y : ℤ) : ‖E x y‖ ^ 2 = (nrm x y : ℝ) := by
  rw [Complex.sq_norm, normSq_E]; rfl

lemma rr_sq (x y : ℤ) : rr (EE x y) ^ 2 = (nrm x y * nrm (2*x-3) (2*y-6) : ℤ) / 729 := by
  rw [rr_eq, div_pow, mul_pow, normE_sq, normE_sq]; push_cast; norm_num

lemma nrm_odd_pos (x y : ℤ) : 1 ≤ nrm (2*x-3) (2*y-6) := nrm_pos (by omega)

lemma small_cases (x y : ℤ) (hx : ¬ (x = 0 ∧ y = 0))
    (h : nrm x y * nrm (2*x-3) (2*y-6) ≤ 7) : (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by
  have h1 := nrm_pos hx
  have h2 := nrm_odd_pos x y
  have h3 : nrm x y ≤ 7 := by nlinarith
  unfold nrm at h3
  have hx2 : x^2 ≤ 14 := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 2*y)]
  have hy2 : y^2 ≤ 14 := by nlinarith [sq_nonneg (x - y), sq_nonneg (2*x - y)]
  have : -3 ≤ x ∧ x ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  have : -3 ≤ y ∧ y ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨a1, a2⟩ := ‹-3 ≤ x ∧ x ≤ 3›
  obtain ⟨b1, b2⟩ := ‹-3 ≤ y ∧ y ≤ 3›
  unfold nrm at h
  interval_cases x <;> interval_cases y <;> simp_all

/-- every term other than the dominant two (and zero) has `rr ≥ √8/27` -/
lemma rr_rest (x y : ℤ) (hx : ¬ (x = 0 ∧ y = 0)) (h1 : ¬ (x = 1 ∧ y = 3))
    (h2 : ¬ (x = 2 ∧ y = 3)) : 8 / 729 ≤ rr (EE x y) ^ 2 := by
  rw [rr_sq]
  have : 8 ≤ nrm x y * nrm (2*x-3) (2*y-6) := by
    by_contra hc
    rcases small_cases x y hx (by omega) with h | h
    · exact h1 h
    · exact h2 h
  have : (8:ℝ) ≤ ((nrm x y * nrm (2*x-3) (2*y-6) : ℤ) : ℝ) := by exact_mod_cast this
  linarith

lemma rr_ge (x y : ℤ) (hx : ¬ (x = 0 ∧ y = 0)) : 1 / 729 ≤ rr (EE x y) ^ 2 := by
  rw [rr_sq]
  have := nrm_pos hx; have := nrm_odd_pos x y
  have : 1 ≤ nrm x y * nrm (2*x-3) (2*y-6) := by nlinarith
  have : (1:ℝ) ≤ ((nrm x y * nrm (2*x-3) (2*y-6) : ℤ) : ℝ) := by exact_mod_cast this
  linarith

lemma rr_nonneg (a : Eisenstein) : 0 ≤ rr a := norm_nonneg _

lemma norm_E_ge (x y : ℤ) : (1 + |(x:ℝ)|) * (1 + |(y:ℝ)|) ≤ 2 * (1 + ‖E x y‖) ^ 2 := by
  have h := normE_sq x y
  unfold nrm at h; push_cast at h
  have hn := norm_nonneg (E x y)
  have hxa : |(x:ℝ)|^2 = (x:ℝ)^2 := sq_abs _
  have hya : |(y:ℝ)|^2 = (y:ℝ)^2 := sq_abs _
  have := abs_nonneg (x:ℝ); have := abs_nonneg (y:ℝ)
  nlinarith [sq_nonneg (|(x:ℝ)| - |(y:ℝ)|), sq_nonneg ((x:ℝ) - y), sq_nonneg (|(x:ℝ)| - 1),
    sq_nonneg (|(y:ℝ)| - 1)]

/-- `rr` grows quadratically -/
lemma rr_ge_quad (x y : ℤ) (hx : ¬ (x = 0 ∧ y = 0)) :
    (1 + ‖E x y‖) ^ 2 / 1323 ≤ rr (EE x y) := by
  rw [rr_eq]
  set A := ‖E x y‖
  set M := ‖E (2*x-3) (2*y-6)‖
  have hA : 1 ≤ A := by
    have := nrm_pos hx; have h := normE_sq x y
    have : (1:ℝ) ≤ nrm x y := by exact_mod_cast this
    nlinarith [norm_nonneg (E x y)]
  have hM : 1 ≤ M := by
    have := nrm_odd_pos x y; have h := normE_sq (2*x-3) (2*y-6)
    have : (1:ℝ) ≤ nrm (2*x-3) (2*y-6) := by exact_mod_cast this
    nlinarith [norm_nonneg (E (2*x-3) (2*y-6))]
  have htri : 2 * A - 6 ≤ M := by
    have e : E (2*x-3) (2*y-6) = 2 * E x y + E (-3) (-6) := by unfold E; push_cast; ring
    have hl : ‖E (-3) (-6)‖ ≤ 6 := by
      have h := normE_sq (-3) (-6)
      have : nrm (-3) (-6) = 27 := by unfold nrm; norm_num
      rw [this] at h
      push_cast at h
      nlinarith [norm_nonneg (E (-3) (-6))]
    have := norm_sub_norm_le (2 * E x y) (-E (-3) (-6))
    simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_ofNat] at this
    simp only [M, e]; linarith
  have key : (1 + A)^2 ≤ 49 * (A * M) := by
    rcases le_or_gt A 6 with h | h
    · nlinarith
    · nlinarith
  linarith [key]


/-! summability -/

noncomputable def kk (x : ℤ) : ℝ := ((1 + |(x:ℝ)|) ^ 7)⁻¹

lemma kk_summable : Summable kk := by
  have h1 : Summable (fun n : ℤ => 1 / (n:ℝ) ^ 2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have h2 : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
  refine Summable.of_nonneg_of_le (fun n => by unfold kk; positivity) (fun n => ?_) (h1.add h2)
  unfold kk
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, if_false, add_zero]
    have hn' : (1:ℝ) ≤ |(n:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have hsq : (n:ℝ)^2 = |(n:ℝ)|^2 := (sq_abs _).symm
    rw [hsq, one_div]
    apply inv_anti₀ (by positivity)
    calc |(n:ℝ)|^2 ≤ (1 + |(n:ℝ)|)^2 := by gcongr; linarith
      _ ≤ (1 + |(n:ℝ)|)^7 := pow_le_pow_right₀ (by linarith) (by norm_num)

noncomputable def eqv : ℤ × ℤ ≃ Eisenstein :=
  Equiv.ofBijective (fun p => EE p.1 p.2)
    ⟨fun p q h => Prod.ext (EE_inj h).1 (EE_inj h).2,
     fun a => by obtain ⟨x, y, rfl⟩ := EE_surj a; exact ⟨(x, y), rfl⟩⟩

noncomputable def hh (a : Eisenstein) : ℝ := ((1 + ‖(a:ℂ)‖) ^ 14)⁻¹

lemma hh_summable : Summable hh := by
  rw [← eqv.summable_iff]
  have hp : Summable (fun p : ℤ × ℤ => kk p.1 * kk p.2) :=
    kk_summable.mul_of_nonneg kk_summable (fun _ => by unfold kk; positivity)
      (fun _ => by unfold kk; positivity)
  refine Summable.of_nonneg_of_le (fun p => by unfold hh; simp only [Function.comp]; positivity) (fun p => ?_)
    (hp.mul_left (2^7))
  show ((1 + ‖E p.1 p.2‖) ^ 14)⁻¹ ≤ 2^7 * (kk p.1 * kk p.2)
  unfold kk
  have h := norm_E_ge p.1 p.2
  have hpos : 0 < (1 + |(p.1:ℝ)|) * (1 + |(p.2:ℝ)|) := by positivity
  rw [← mul_inv, ← mul_pow, show (2:ℝ)^7 * ((((1 + |(p.1:ℝ)|) * (1 + |(p.2:ℝ)|)) ^ 7)⁻¹)
    = (((1 + |(p.1:ℝ)|) * (1 + |(p.2:ℝ)|) / 2) ^ 7)⁻¹ by field_simp]
  apply inv_anti₀ (by positivity)
  rw [show (1 + ‖E p.1 p.2‖) ^ 14 = ((1 + ‖E p.1 p.2‖) ^ 2) ^ 7 by ring]
  gcongr
  linarith

noncomputable def gg (a : Eisenstein) : ℝ := if rr a = 0 then 0 else (rr a)⁻¹ ^ 7

lemma gg_nonneg (a : Eisenstein) : 0 ≤ gg a := by
  unfold gg; split_ifs
  · rfl
  · have := rr_nonneg a; positivity

lemma gg_summable : Summable gg := by
  refine Summable.of_nonneg_of_le gg_nonneg (fun a => ?_) (hh_summable.mul_left (1323^7))
  obtain ⟨x, y, rfl⟩ := EE_surj a
  unfold gg hh
  split_ifs with h0
  · positivity
  · have hxy : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩; apply h0; rw [rr_eq]; simp [E]
    have hq := rr_ge_quad x y hxy
    rw [EE_coe]
    have hpos : 0 < (1 + ‖E x y‖) ^ 2 / 1323 := by positivity
    have hr : (rr (EE x y))⁻¹ ≤ ((1 + ‖E x y‖) ^ 2 / 1323)⁻¹ := inv_anti₀ hpos hq
    have hr0 : 0 ≤ (rr (EE x y))⁻¹ := inv_nonneg.mpr (rr_nonneg _)
    calc (rr (EE x y))⁻¹ ^ 7 ≤ (((1 + ‖E x y‖) ^ 2 / 1323)⁻¹) ^ 7 := pow_le_pow_left₀ hr0 hr 7
      _ = 1323 ^ 7 * ((1 + ‖E x y‖) ^ 14)⁻¹ := by field_simp

/-! the terms -/

noncomputable def term (n : ℕ) (a : Eisenstein) : ℂ :=
  theta (nu a) * star (theta (nu' a)) * ((rr a : ℝ) : ℂ) ^ (-(n : ℂ))

lemma term_norm_le (n : ℕ) (hn : 10 ≤ n) (a : Eisenstein) (m : ℝ) (hm : 0 < m)
    (hr : rr a = 0 ∨ m ≤ rr a) : ‖term n a‖ ≤ 3^14 * gg a * (m⁻¹) ^ (n - 10) := by
  unfold term
  rcases hr with h0 | hm'
  · rw [h0, Complex.ofReal_zero, Complex.zero_cpow (by
      intro h; have := congrArg Complex.re h; simp at this; omega)]
    simp only [mul_zero, norm_zero]
    have := gg_nonneg a
    positivity
  · have hr0 : 0 < rr a := lt_of_lt_of_le hm hm'
    have hg : gg a = (rr a)⁻¹ ^ 7 := by unfold gg; rw [if_neg hr0.ne']
    rw [norm_mul, norm_mul, norm_star, Complex.norm_cpow_eq_rpow_re_of_pos hr0]
    have hre : (-(n:ℂ)).re = -(n:ℝ) := by simp
    rw [hre, Real.rpow_neg hr0.le, Real.rpow_natCast]
    have h1 := theta_bound (nu a)
    have h2 := theta_bound (nu' a)
    have hrr : rr a = ‖nu a‖ * ‖nu' a‖ := norm_mul _ _
    have hprod : ‖theta (nu a)‖ * ‖theta (nu' a)‖ ≤ 3^14 * rr a ^ 3 := by
      calc ‖theta (nu a)‖ * ‖theta (nu' a)‖ ≤ (3^7 * ‖nu a‖^3) * (3^7 * ‖nu' a‖^3) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 3^14 * rr a ^ 3 := by rw [hrr]; ring
    have hinv : (rr a)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hm'
    have hsplit : (rr a ^ n)⁻¹ = (rr a)⁻¹ ^ 3 * ((rr a)⁻¹ ^ 7 * (rr a)⁻¹ ^ (n - 10)) := by
      rw [← pow_add, ← pow_add, inv_pow]; congr 2; omega
    have hpow : (rr a)⁻¹ ^ (n - 10) ≤ m⁻¹ ^ (n - 10) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hinv _
    calc ‖theta (nu a)‖ * ‖theta (nu' a)‖ * (rr a ^ n)⁻¹
        ≤ 3^14 * rr a ^ 3 * (rr a ^ n)⁻¹ := by gcongr
      _ = 3^14 * ((rr a)⁻¹ ^ 7 * (rr a)⁻¹ ^ (n - 10)) := by
          rw [hsplit]; field_simp
      _ ≤ 3^14 * ((rr a)⁻¹ ^ 7 * m⁻¹ ^ (n - 10)) := by gcongr
      _ = 3^14 * gg a * (m⁻¹) ^ (n - 10) := by rw [hg]; ring

lemma rr_dichotomy_all (a : Eisenstein) : rr a = 0 ∨ 1/27 ≤ rr a := by
  obtain ⟨x, y, rfl⟩ := EE_surj a
  by_cases hxy : x = 0 ∧ y = 0
  · left; obtain ⟨rfl, rfl⟩ := hxy; rw [rr_eq]; simp [E]
  · right
    have h := rr_ge x y hxy
    have h0 := rr_nonneg (EE x y)
    nlinarith

noncomputable def a1 : Eisenstein := EE 1 3
noncomputable def a2 : Eisenstein := EE 2 3

lemma rr_dichotomy_rest (a : Eisenstein) (h1 : a ≠ a1) (h2 : a ≠ a2) :
    rr a = 0 ∨ Real.sqrt 8 / 27 ≤ rr a := by
  obtain ⟨x, y, rfl⟩ := EE_surj a
  by_cases hxy : x = 0 ∧ y = 0
  · left; obtain ⟨rfl, rfl⟩ := hxy; rw [rr_eq]; simp [E]
  · right
    have h1' : ¬ (x = 1 ∧ y = 3) := by rintro ⟨rfl, rfl⟩; exact h1 rfl
    have h2' : ¬ (x = 2 ∧ y = 3) := by rintro ⟨rfl, rfl⟩; exact h2 rfl
    have h := rr_rest x y hxy h1' h2'
    have h0 := rr_nonneg (EE x y)
    have hs : (Real.sqrt 8 / 27)^2 = 8/729 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs0 : 0 ≤ Real.sqrt 8 / 27 := by positivity
    nlinarith

lemma term_summable (n : ℕ) (hn : 10 ≤ n) : Summable (term n) :=
  Summable.of_norm_bounded ((gg_summable.mul_left (3^14)).mul_right ((1/27 : ℝ)⁻¹ ^ (n - 10)))
    (fun a => term_norm_le n hn a (1/27) (by norm_num) (rr_dichotomy_all a))

noncomputable def restT (n : ℕ) (a : Eisenstein) : ℂ := if a = a1 ∨ a = a2 then 0 else term n a

lemma rest_norm_le (n : ℕ) (hn : 10 ≤ n) :
    ‖∑' a, restT n a‖ ≤ 3^14 * (∑' a, gg a) * ((Real.sqrt 8 / 27)⁻¹) ^ (n - 10) := by
  have hb : ∀ a, ‖restT n a‖ ≤ 3^14 * gg a * ((Real.sqrt 8 / 27)⁻¹) ^ (n - 10) := by
    intro a
    unfold restT
    split_ifs with h
    · simp only [norm_zero]; have := gg_nonneg a; positivity
    · push Not at h
      exact term_norm_le n hn a _ (by positivity) (rr_dichotomy_rest a h.1 h.2)
  have hs := (gg_summable.mul_left (3^14)).mul_right ((Real.sqrt 8 / 27)⁻¹ ^ (n - 10))
  refine (tsum_of_norm_bounded hs.hasSum hb).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left]

lemma a1_ne_a2 : a1 ≠ a2 := by
  intro h; have := (EE_inj h).1; norm_num at this

lemma tsum_split (n : ℕ) (hn : 10 ≤ n) :
    ∑' a, term n a = term n a1 + term n a2 + ∑' a, restT n a := by
  have hs := term_summable n hn
  set T : Eisenstein → ℂ := fun a => if a = a1 ∨ a = a2 then term n a else 0 with hT
  have hdec : term n = fun a => T a + restT n a := by
    funext a; simp only [hT, restT]; split_ifs <;> simp
  have hTs : ∑' a, T a = term n a1 + term n a2 := by
    rw [tsum_eq_sum (s := {a1, a2})]
    · rw [Finset.sum_pair a1_ne_a2]; simp [hT, a1_ne_a2, a1_ne_a2.symm]
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [hT, ha.1, ha.2]
  have hTsum : Summable T := summable_of_ne_finset_zero (s := {a1, a2}) (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [hT, ha.1, ha.2])
  have hRsum : Summable (restT n) := by
    refine Summable.of_norm_bounded (hs.norm) (fun a => ?_)
    unfold restT; split_ifs <;> simp
  conv_lhs => rw [hdec]
  rw [hTsum.tsum_add hRsum, hTs]


/-! exact theta values at the dominant points -/

lemma normSq_lambda : Complex.normSq lambda = 3 := by
  rw [lambda_eq, Complex.normSq_mk]; simp [sqrt3_sq]

lemma normSq_omega : Complex.normSq omega = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_omega]; norm_num

lemma normSq_u {u : ℂ} (hu : u = 1 ∨ u = -1) : Complex.normSq u = 1 := by
  rcases hu with rfl | rfl <;> simp

lemma normSq_eis (a : Eisenstein) : ∃ x y : ℤ, a = EE x y ∧ Complex.normSq (a:ℂ) = (nrm x y : ℝ) := by
  obtain ⟨x, y, rfl⟩ := EE_surj a
  exact ⟨x, y, rfl, normSq_EE x y⟩

lemma lam_pow_mul (m : ℕ) (k : ℤ) (h : k + 3 = m) :
    lambda ^ k = lambda ^ m / lambda ^ 3 := by
  have h0 := lambda_ne
  rw [eq_div_iff (pow_ne_zero _ h0), ← zpow_natCast lambda 3, ← zpow_add₀ h0,
    show k + ((3:ℕ):ℤ) = (m:ℤ) by push_cast; omega, zpow_natCast]

lemma unit_one {b : Eisenstein} (hb : ∃ x y : ℤ, b = EE x y ∧ nrm x y = 1)
    (h3 : (3:Eisenstein) ∣ b - 1) : b = 1 := by
  obtain ⟨x, y, rfl, hn⟩ := hb
  rw [EE_one, EE_sub, three_dvd_iff] at h3
  rw [EE_one]
  rcases nrm_eq_one hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> first | rfl | omega

/-- theta at `c / λ^3` for `c` of norm 1 or 7 -/
lemma theta_special (c a0 : Eisenstein) (cx cy : ℤ) (hc : c = EE cx cy)
    (hN : nrm cx cy = 1 ∨ nrm cx cy = 7)
    (hsq : Squarefree a0) (h30 : (3:Eisenstein) ∣ a0 - 1) (hpm : a0 = c ∨ a0 = -c)
    (huniq : ∀ a : Eisenstein, (a = c ∨ a = -c) → (3:Eisenstein) ∣ a - 1 → a = a0) :
    theta ((c:ℂ) / lambda ^ 3) =
      star (OMA.S_arxiv_2209_11874.gaussSum 1 a0) *
        ((‖((1:Eisenstein):ℂ) / (a0:ℂ)‖ * (3:ℝ) ^ ((((0:ℕ):ℝ) + 5) / 2) : ℝ) : ℂ) := by
  have h0 := lambda_ne
  have hl3 : lambda ^ 3 ≠ 0 := pow_ne_zero _ h0
  have hNc : Complex.normSq (c:ℂ) = (nrm cx cy : ℝ) := by rw [hc]; exact normSq_EE _ _
  have hex : ThetaValue ((c:ℂ) / lambda ^ 3) (star (OMA.S_arxiv_2209_11874.gaussSum 1 a0) *
        ((‖((1:Eisenstein):ℂ) / (a0:ℂ)‖ * (3:ℝ) ^ ((((0:ℕ):ℝ) + 5) / 2) : ℝ) : ℂ)) := by
    right
    refine ⟨a0, 1, 0, if a0 = c then 1 else -1, ⟨hsq, h30, by simp⟩, ?_, ?_, rfl⟩
    · split_ifs <;> simp
    · rw [lam_pow_mul 0 _ (by norm_num)]
      split_ifs with h
      · rw [h]; simp; ring
      · have : a0 = -c := hpm.resolve_left h
        rw [this]; push_cast; simp; ring
  have huni : ∀ z, ThetaValue ((c:ℂ) / lambda ^ 3) z → z = star (OMA.S_arxiv_2209_11874.gaussSum 1 a0) *
        ((‖((1:Eisenstein):ℂ) / (a0:ℂ)‖ * (3:ℝ) ^ ((((0:ℕ):ℝ) + 5) / 2) : ℝ) : ℂ) := by
    intro z hz
    rcases hz with ⟨a, b, n, j, u, hd, hn, hu, hμ, hz⟩ | ⟨a, b, n, u, hd, hu, hμ, hz⟩
    · exfalso
      rw [lam_pow_mul (3*n-1) _ (by omega), div_eq_iff hl3] at hμ
      have e : (c:ℂ) = u * omega ^ j.val * lambda ^ (3*n-1) * a * b^3 := by
        rw [hμ]; field_simp
      have e2 := congrArg Complex.normSq e
      simp only [map_mul, map_pow, normSq_u hu, normSq_omega, normSq_lambda, hNc] at e2
      obtain ⟨ax, ay, -, ha⟩ := normSq_eis a
      obtain ⟨bx, by', -, hb⟩ := normSq_eis b
      rw [ha, hb] at e2
      have e3 : nrm cx cy = 3 ^ (3*n-1) * nrm ax ay * nrm bx by' ^ 3 := by
        have : ((nrm cx cy : ℤ) : ℝ) = ((3 ^ (3*n-1) * nrm ax ay * nrm bx by' ^ 3 : ℤ) : ℝ) := by
          push_cast; rw [e2]; ring
        exact_mod_cast this
      have h3 : (3:ℤ) ∣ nrm cx cy := by
        rw [e3]; apply Dvd.dvd.mul_right; apply Dvd.dvd.mul_right
        exact dvd_pow_self 3 (by omega)
      rcases hN with h | h <;> rw [h] at h3 <;> norm_num at h3
    · have e : (c:ℂ) = u * lambda ^ (3*n) * a * b^3 := by
        rw [lam_pow_mul (3*n) _ (by omega)] at hμ
        rw [div_eq_iff hl3] at hμ; rw [hμ]; field_simp
      have e2 := congrArg Complex.normSq e
      simp only [map_mul, map_pow, normSq_u hu, normSq_lambda, hNc] at e2
      obtain ⟨ax, ay, hax, ha⟩ := normSq_eis a
      obtain ⟨bx, by', hbx, hb⟩ := normSq_eis b
      rw [ha, hb] at e2
      have e3 : nrm cx cy = 3 ^ (3*n) * nrm ax ay * nrm bx by' ^ 3 := by
        have : ((nrm cx cy : ℤ) : ℝ) = ((3 ^ (3*n) * nrm ax ay * nrm bx by' ^ 3 : ℤ) : ℝ) := by
          push_cast; rw [e2]; ring
        exact_mod_cast this
      obtain ⟨ha0, hb0⟩ := ne_zero_of_decomp hd
      have hpa : 1 ≤ nrm ax ay := nrm_pos (by rintro ⟨rfl, rfl⟩; exact ha0 (hax.trans EE_zero.symm))
      have hpb : 1 ≤ nrm bx by' := nrm_pos (by rintro ⟨rfl, rfl⟩; exact hb0 (hbx.trans EE_zero.symm))
      have hc7 : nrm cx cy ≤ 7 := by rcases hN with h | h <;> omega
      have hn0 : n = 0 := by
        by_contra hn
        have : (27:ℤ) ≤ 3 ^ (3*n) := by
          calc (27:ℤ) = 3^3 := by norm_num
            _ ≤ 3^(3*n) := pow_le_pow_right₀ (by norm_num) (by omega)
        have : 27 * 1 * 1 ≤ 3 ^ (3*n) * nrm ax ay * nrm bx by' ^ 3 := by
          have hb3 : 1 ≤ nrm bx by' ^ 3 := one_le_pow₀ hpb
          gcongr
        omega
      subst hn0
      have hb1 : nrm bx by' = 1 := by
        by_contra hne
        have : 2 ≤ nrm bx by' := by omega
        have : 2^3 ≤ nrm bx by' ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        simp at e3
        nlinarith
      have hbe : b = 1 := unit_one ⟨bx, by', hbx, hb1⟩ hd.2.2
      subst hbe
      have hua : (a:ℂ) = u * c := by
        rw [e]; simp; rcases hu with rfl | rfl <;> ring
      have ha' : a = c ∨ a = -c := by
        rcases hu with rfl | rfl
        · left; exact Subtype.ext (by rw [hua]; ring)
        · right; exact Subtype.ext (by rw [hua]; push_cast; ring)
      have := huniq a ha' hd.2.1
      subst this
      rw [hz]
  unfold theta
  have hE : ∃ z, ThetaValue ((c:ℂ) / lambda ^ 3) z := ⟨_, hex⟩
  rw [dif_pos hE]
  exact huni _ (Classical.choose_spec hE)


/-! the two primes of norm 7 -/

noncomputable def b2 : Eisenstein := EE (-2) (-3)

lemma a1_test (x y : ℤ) : a1 ∣ EE x y ↔ (7:ℤ) ∣ x + 2*y := by
  rw [a1, dvd_iff]
  constructor
  · rintro ⟨u, v, h⟩
    rw [EE_mul] at h
    obtain ⟨h1, h2⟩ := EE_inj h
    exact ⟨u - v, by rw [h1, h2]; ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨y - 2*m, y - 3*m, ?_⟩
    rw [EE_mul]; congr 1 <;> linarith

lemma b2_test (x y : ℤ) : b2 ∣ EE x y ↔ (7:ℤ) ∣ x + 4*y := by
  rw [b2, dvd_iff]
  constructor
  · rintro ⟨u, v, h⟩
    rw [EE_mul] at h
    obtain ⟨h1, h2⟩ := EE_inj h
    exact ⟨v - 2*u, by rw [h1, h2]; ring⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - y, 3*m - 2*y, ?_⟩
    rw [EE_mul]; congr 1 <;> linarith

lemma int7_prime : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

lemma prime_of_test (P : Eisenstein) (px py w : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (hw : (7:ℤ) ∣ w^2 + w + 1)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y) : Prime P := by
  refine ⟨?_, ?_, ?_⟩
  · rintro h; rw [hP] at h
    have := (EE_inj (h.trans EE_zero)); rw [this.1, this.2] at hn; unfold nrm at hn; norm_num at hn
  · rw [hP]; intro hu; have := nrm_of_isUnit hu; omega
  · intro A B hAB
    obtain ⟨x1, y1, rfl⟩ := EE_surj A
    obtain ⟨x2, y2, rfl⟩ := EE_surj B
    rw [EE_mul, htest] at hAB
    rw [htest, htest]
    obtain ⟨m, hm⟩ := hw
    have : (7:ℤ) ∣ (x1 + w*y1) * (x2 + w*y2) := by
      have e : (x1 + w*y1) * (x2 + w*y2) = (x1*x2 - y1*y2 + w*(x1*y2 + x2*y1 - y1*y2))
          + 7 * (m * y1 * y2) := by linear_combination (y1*y2) * hm
      rw [e]; exact dvd_add hAB (dvd_mul_right _ _)
    exact int7_prime.dvd_or_dvd this

lemma a1_prime : Prime a1 := prime_of_test a1 1 3 2 rfl (by unfold nrm; norm_num) (by norm_num) a1_test
lemma b2_prime : Prime b2 := prime_of_test b2 (-2) (-3) 4 rfl (by unfold nrm; norm_num) (by norm_num) b2_test

lemma a1_three : (3:Eisenstein) ∣ a1 - 1 := by
  rw [a1, EE_one, EE_sub, three_dvd_iff]; norm_num
lemma b2_three : (3:Eisenstein) ∣ b2 - 1 := by
  rw [b2, EE_one, EE_sub, three_dvd_iff]; norm_num

lemma primes_eq (P : Eisenstein) (px py : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (h3 : (3:Eisenstein) ∣ P - 1) (hpr : Prime P) :
    {p : Eisenstein | Prime p ∧ (3 : Eisenstein) ∣ p - 1 ∧ p ∣ P} = {P} := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hp3, ⟨q, hq⟩⟩
    obtain ⟨x, y, rfl⟩ := EE_surj p
    obtain ⟨u, v, rfl⟩ := EE_surj q
    have hm : nrm x y * nrm u v = 7 := by
      rw [hP, EE_mul] at hq
      obtain ⟨e1, e2⟩ := EE_inj hq
      rw [← nrm_mul, ← e1, ← e2, hn]
    have hnu : nrm x y ≠ 1 := fun h => hp.not_isUnit (isUnit_of_nrm_one h)
    have h1 := nrm_pos (show ¬ (x = 0 ∧ y = 0) by
      rintro ⟨rfl, rfl⟩; exact hp.ne_zero EE_zero.symm)
    have h2 := nrm_nonneg u v
    have hq1 : nrm u v = 1 := by
      have hd : nrm x y ∣ 7 := ⟨_, hm.symm⟩
      have hle : nrm x y ≤ 7 := Int.le_of_dvd (by norm_num) hd
      have h7 : nrm x y = 7 := by
        interval_cases h : nrm x y <;> first | omega | (norm_num at hd)
      rw [h7] at hm; omega
    have hq3 : (3:Eisenstein) ∣ EE u v - 1 := by
      have e : EE u v - 1 = (P - 1) - (EE x y - 1) * EE u v := by rw [hq]; ring
      rw [e]; exact dvd_sub h3 (dvd_mul_of_dvd_left hp3 _)
    have := unit_one ⟨u, v, rfl, hq1⟩ hq3
    rw [hq, this, mul_one]
  · rintro rfl; exact ⟨hpr, h3, dvd_rfl⟩

lemma cubic_eq_prime (b P : Eisenstein) (px py : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (h3 : (3:Eisenstein) ∣ P - 1) (hpr : Prime P) : cubicSymbol b P = primeSymbol b P := by
  unfold cubicSymbol
  dsimp only
  have hs := primes_eq P px py hP hn h3 hpr
  have hf : {p : Eisenstein | Prime p ∧ (3 : Eisenstein) ∣ p - 1 ∧ p ∣ P}.Finite := by
    rw [hs]; exact Set.finite_singleton _
  rw [dif_pos hf]
  have : hf.toFinset = {P} := by
    ext p; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]; rw [hs]; rfl
  rw [this, Finset.prod_singleton]

lemma prime_exp (P : Eisenstein) (px py : ℤ) (hP : P = EE px py) (hn : nrm px py = 7) :
    (⌊‖(P : ℂ)‖ ^ 2⌋₊ - 1) / 3 = 2 := by
  rw [hP, nrm_coe, hn]; norm_num

/-! independence of the representative -/

lemma cubic_congr (a b b' : Eisenstein) (h : a ∣ b - b') :
    cubicSymbol (3 * b) a = cubicSymbol (3 * b') a := by
  unfold cubicSymbol
  dsimp only
  split_ifs with hf
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    have hpb : p ∣ (3*b) - (3*b') := by
      rw [show 3*b - 3*b' = 3 * (b - b') by ring]
      exact dvd_mul_of_dvd_right (hp.2.2.trans h) _
    unfold primeSymbol
    apply Finset.sum_congr rfl
    intro j _
    have hX := hpb.trans (sub_dvd_pow_sub_pow (3*b) (3*b') ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3))
    have hiff : p ∣ (3*b) ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - omegaInt ^ j.val ↔
        p ∣ (3*b') ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - omegaInt ^ j.val := by
      constructor
      · intro h1
        have := dvd_sub h1 hX
        rwa [sub_sub_sub_cancel_left] at this
      · intro h1
        have := dvd_add h1 hX
        rwa [show (3 * b') ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - omegaInt ^ j.val +
          ((3 * b) ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - (3 * b') ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3)) =
          (3 * b) ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - omegaInt ^ j.val by ring] at this
    by_cases h1 : p ∣ (3*b) ^ ((⌊‖(p : ℂ)‖ ^ 2⌋₊ - 1) / 3) - omegaInt ^ j.val
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
  · rfl

lemma addChar_congr (a b b' : Eisenstein) (ha : a ≠ 0) (h : a ∣ b - b') :
    additiveCharacter (3 * 1 * (b:ℂ) / (a:ℂ)) = additiveCharacter (3 * 1 * (b':ℂ) / (a:ℂ)) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨x, y, rfl⟩ := EE_surj t
  have ha' : (a:ℂ) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hb : (b:ℂ) = b' + a * E x y := by
    have := congrArg (fun z : Eisenstein => (z:ℂ)) ht
    have hs : ((b - b' : Eisenstein) : ℂ) = (b:ℂ) - b' := rfl
    have hm : ((a * EE x y : Eisenstein) : ℂ) = (a:ℂ) * (EE x y : Eisenstein) := rfl
    simp only [hs, hm, EE_coe] at this
    linear_combination this
  have e : 3 * 1 * (b:ℂ) / (a:ℂ) = 3 * 1 * (b':ℂ) / (a:ℂ) + 3 * E x y := by
    rw [hb]; field_simp
  unfold additiveCharacter
  rw [e, Complex.add_re]
  have hre : (3 * E x y).re = 3 * x - 3 * y / 2 := by
    simp [E, omega_re]; ring
  rw [hre]
  have : ((4 * Real.pi * ((3 * 1 * (b':ℂ) / (a:ℂ)).re + (3 * x - 3 * y / 2)) : ℝ) : ℂ) * Complex.I
      = ((4 * Real.pi * (3 * 1 * (b':ℂ) / (a:ℂ)).re : ℝ) : ℂ) * Complex.I +
        ((6 * x - 3 * y : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

noncomputable def FF (a b : Eisenstein) : ℂ :=
  cubicSymbol (3 * b) a * additiveCharacter (3 * 1 * (b:ℂ) / (a:ℂ))

lemma gauss_fin7 (P : Eisenstein) (w : ℤ) (hne : P ≠ 0)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y) :
    OMA.S_arxiv_2209_11874.gaussSum 1 P = ∑ k : Fin 7, FF P (EE k 0) := by
  classical
  set g : Fin 7 → Eisenstein ⧸ Ideal.span {P} := fun k => Ideal.Quotient.mk _ (EE k 0) with hg
  have hmk : ∀ b b' : Eisenstein, Ideal.Quotient.mk (Ideal.span {P}) b =
      Ideal.Quotient.mk (Ideal.span {P}) b' ↔ P ∣ b - b' := by
    intro b b'
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  have hbij : Function.Bijective g := by
    constructor
    · intro i j hij
      simp only [hg, hmk, EE_sub, htest] at hij
      ext
      have := i.isLt; have := j.isLt
      omega
    · intro r
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨x, y, rfl⟩ := EE_surj b
      refine ⟨⟨((x + w*y) % 7).toNat, by omega⟩, ?_⟩
      simp only [hg, hmk, EE_sub, htest]
      have h0 := Int.emod_nonneg (x + w*y) (by norm_num : (7:ℤ) ≠ 0)
      have : ((((x + w*y) % 7).toNat : ℕ) : ℤ) = (x + w*y) % 7 := Int.toNat_of_nonneg h0
      simp only [Fin.val_mk, this]
      have e1 : w * (0 - y) = -(w*y) := by ring
      omega
  have : Finite (Eisenstein ⧸ Ideal.span {P}) := Finite.of_surjective _ hbij.2
  let _ : Fintype (Eisenstein ⧸ Ideal.span {P}) := Fintype.ofFinite _
  unfold OMA.S_arxiv_2209_11874.gaussSum
  rw [tsum_fintype]
  symm
  apply Fintype.sum_bijective g hbij
  intro k
  show FF P (EE k 0) = cubicSymbol (3 * (g k).out) P *
      additiveCharacter (3 * 1 * (((g k).out : Eisenstein) : ℂ) / (P : ℂ))
  have hc : P ∣ EE k 0 - (g k).out := by
    rw [← hmk]; simp [hg]
  unfold FF
  rw [cubic_congr P _ _ hc, addChar_congr P _ _ hne hc]


/-! evaluating the two Gauss sums -/

lemma omega_sq_re : (omega ^ 2).re = -1/2 := by
  rw [omega_sq]; simp [omega_re]; norm_num
lemma omega_sq_im : (omega ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [omega_sq]; simp [omega_im]

lemma three_k_sq (k : ℤ) : (3 * EE k 0) ^ 2 = EE (9 * k^2) 0 := by
  rw [EE_three, pow_two, EE_mul, EE_mul]; congr 1 <;> ring

lemma omegaInt_sq : omegaInt ^ 2 = EE (-1) (-1) := by
  rw [EE_omega, pow_two, EE_mul]; rfl

noncomputable def chi (w k : ℤ) : ℂ :=
  (if (7:ℤ) ∣ 9 * k^2 - 1 + w * (0 - 0) then 1 else 0) +
  (if (7:ℤ) ∣ 9 * k^2 - 0 + w * (0 - 1) then omega else 0) +
  (if (7:ℤ) ∣ 9 * k^2 - -1 + w * (0 - -1) then omega ^ 2 else 0)

lemma prime_val (P : Eisenstein) (px py w : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y) (k : ℤ) :
    primeSymbol (3 * EE k 0) P = chi w k := by
  classical
  unfold primeSymbol
  rw [prime_exp P px py hP hn, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, three_k_sq]
  have e0 : omegaInt ^ 0 = EE 1 0 := by rw [pow_zero, EE_one]
  have e1 : omegaInt ^ 1 = EE 0 1 := by rw [pow_one, EE_omega]
  have c0 : P ∣ EE (9 * k^2) 0 - omegaInt ^ 0 ↔ (7:ℤ) ∣ 9 * k^2 - 1 + w * (0 - 0) := by
    rw [e0, EE_sub, htest]
  have c1 : P ∣ EE (9 * k^2) 0 - omegaInt ^ 1 ↔ (7:ℤ) ∣ 9 * k^2 - 0 + w * (0 - 1) := by
    rw [e1, EE_sub, htest]
  have c2 : P ∣ EE (9 * k^2) 0 - omegaInt ^ 2 ↔ (7:ℤ) ∣ 9 * k^2 - -1 + w * (0 - -1) := by
    rw [omegaInt_sq, EE_sub, htest]
  rw [if_congr c0 rfl rfl, if_congr c1 rfl rfl, if_congr c2 rfl rfl, pow_zero, pow_one]
  rfl

lemma addChar_val (P : Eisenstein) (hre : (P:ℂ).re = -1/2) (hns : Complex.normSq (P:ℂ) = 7)
    (k : ℕ) : additiveCharacter (3 * 1 * ((EE (k:ℤ) 0 : Eisenstein) : ℂ) / (P:ℂ)) =
      Complex.exp (((-(6 * (k:ℝ) * (Real.pi / 7))) : ℝ) * Complex.I) := by
  unfold additiveCharacter
  congr 3
  rw [EE_coe, Complex.div_re, hre, hns]
  simp [E]
  ring

lemma FF_re (P : Eisenstein) (px py w : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (h3 : (3:Eisenstein) ∣ P - 1) (hpr : Prime P)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y)
    (hre : (P:ℂ).re = -1/2) (k : ℕ) :
    (FF P (EE (k:ℤ) 0)).re = (chi w k).re * Real.cos (6 * (k:ℝ) * (Real.pi / 7)) +
      (chi w k).im * Real.sin (6 * (k:ℝ) * (Real.pi / 7)) := by
  have hns : Complex.normSq (P:ℂ) = 7 := by rw [hP, normSq_EE, hn]; norm_num
  unfold FF
  rw [cubic_eq_prime _ P px py hP hn h3 hpr, prime_val P px py w hP hn htest, addChar_val P hre hns,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

lemma ang1 : 6 * ((1:ℕ):ℝ) * (Real.pi / 7) = Real.pi - Real.pi / 7 := by push_cast; ring
lemma ang2 : 6 * ((2:ℕ):ℝ) * (Real.pi / 7) = -(2 * Real.pi / 7) + ((1:ℤ):ℝ) * (2 * Real.pi) := by
  push_cast; ring
lemma ang3 : 6 * ((3:ℕ):ℝ) * (Real.pi / 7) = 4 * Real.pi / 7 + ((1:ℤ):ℝ) * (2 * Real.pi) := by
  push_cast; ring
lemma ang4 : 6 * ((4:ℕ):ℝ) * (Real.pi / 7) = -(4 * Real.pi / 7) + ((2:ℤ):ℝ) * (2 * Real.pi) := by
  push_cast; ring
lemma ang5 : 6 * ((5:ℕ):ℝ) * (Real.pi / 7) = 2 * Real.pi / 7 + ((2:ℤ):ℝ) * (2 * Real.pi) := by
  push_cast; ring
lemma ang6 : 6 * ((6:ℕ):ℝ) * (Real.pi / 7) = -(Real.pi - Real.pi / 7) + ((3:ℤ):ℝ) * (2 * Real.pi) := by
  push_cast; ring

lemma gauss_re (P : Eisenstein) (px py w : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (h3 : (3:Eisenstein) ∣ P - 1) (hpr : Prime P)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y)
    (hre : (P:ℂ).re = -1/2) (hne : P ≠ 0) :
    (OMA.S_arxiv_2209_11874.gaussSum 1 P).re = ∑ k ∈ Finset.range 7,
      ((chi w k).re * Real.cos (6 * (k:ℝ) * (Real.pi / 7)) +
      (chi w k).im * Real.sin (6 * (k:ℝ) * (Real.pi / 7))) := by
  rw [gauss_fin7 P w hne htest, Complex.re_sum,
    Fin.sum_univ_eq_sum_range (fun k => (FF P (EE (k:ℤ) 0)).re) 7]
  apply Finset.sum_congr rfl
  intro k _
  exact FF_re P px py w hP hn h3 hpr htest hre k

lemma trig_pos : 0 < Real.cos (Real.pi / 7) + 2 * Real.cos (2 * Real.pi / 7) -
    Real.cos (4 * Real.pi / 7) := by
  have hp := Real.pi_pos
  have h1 : 0 < Real.cos (Real.pi / 7) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (2 * Real.pi / 7) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 : Real.cos (4 * Real.pi / 7) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  linarith

lemma gauss_re_val (P : Eisenstein) (px py w : ℤ) (hP : P = EE px py) (hn : nrm px py = 7)
    (h3 : (3:Eisenstein) ∣ P - 1) (hpr : Prime P)
    (htest : ∀ x y, P ∣ EE x y ↔ (7:ℤ) ∣ x + w*y)
    (hre : (P:ℂ).re = -1/2) (hne : P ≠ 0) (hw : w = 2 ∨ w = 4) :
    (OMA.S_arxiv_2209_11874.gaussSum 1 P).re = Real.cos (Real.pi / 7) +
      2 * Real.cos (2 * Real.pi / 7) - Real.cos (4 * Real.pi / 7) := by
  rw [gauss_re P px py w hP hn h3 hpr htest hre hne]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [ang1, ang2, ang3, ang4, ang5, ang6]
  simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi, Real.cos_neg, Real.sin_neg]
  rcases hw with rfl | rfl <;>
  · simp only [chi]
    norm_num [omega_re, omega_im, omega_sq_re, omega_sq_im]
    ring


/-! the Gauss sum of the unit and the four theta values -/

lemma EE_neg (x y : ℤ) : -EE x y = EE (-x) (-y) := Subtype.ext (E_neg x y)

lemma cubic_one (b : Eisenstein) : cubicSymbol b 1 = 1 := by
  unfold cubicSymbol
  dsimp only
  have hs : {p : Eisenstein | Prime p ∧ (3 : Eisenstein) ∣ p - 1 ∧ p ∣ 1} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, -, h1⟩
    exact hp.not_isUnit (isUnit_of_dvd_one h1)
  have hf : {p : Eisenstein | Prime p ∧ (3 : Eisenstein) ∣ p - 1 ∧ p ∣ 1}.Finite := by
    rw [hs]; exact Set.finite_empty
  rw [dif_pos hf]
  have : hf.toFinset = ∅ := by
    ext p; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]; rw [hs]; simp
  rw [this, Finset.prod_empty]

lemma addChar_one (b : Eisenstein) :
    additiveCharacter (3 * 1 * (b:ℂ) / ((1:Eisenstein):ℂ)) = 1 := by
  obtain ⟨x, y, rfl⟩ := EE_surj b
  unfold additiveCharacter
  have h1 : ((1:Eisenstein):ℂ) = 1 := rfl
  rw [h1, div_one, EE_coe]
  have hre : (3 * 1 * E x y).re = 3 * x - 3 * y / 2 := by
    simp [E, omega_re]; ring
  rw [hre]
  have : ((4 * Real.pi * (3 * x - 3 * y / 2) : ℝ) : ℂ) * Complex.I =
      ((6 * x - 3 * y : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma gauss_one : OMA.S_arxiv_2209_11874.gaussSum 1 1 = 1 := by
  classical
  unfold OMA.S_arxiv_2209_11874.gaussSum
  have hsub : Subsingleton (Eisenstein ⧸ Ideal.span {(1:Eisenstein)}) := by
    rw [Ideal.span_singleton_one]; infer_instance
  rw [tsum_eq_single 0 (fun b hb => absurd (Subsingleton.elim b 0) hb)]
  dsimp only
  rw [cubic_one, addChar_one, one_mul]

noncomputable def W : ℝ := (3:ℝ) ^ ((((0:ℕ):ℝ) + 5) / 2)

lemma W_pos : 0 < W := by unfold W; positivity

lemma a1_ne : a1 ≠ 0 := a1_prime.ne_zero
lemma b2_ne : b2 ≠ 0 := b2_prime.ne_zero

lemma not3 (x y : ℤ) (h : ¬ (3:ℤ) ∣ x) : ¬ (3:Eisenstein) ∣ EE x y := by
  rw [three_dvd_iff]; tauto

lemma theta_unit (x : ℤ) (hx : x = 1 ∨ x = -1) :
    theta (((EE x 0 : Eisenstein) : ℂ) / lambda ^ 3) = (W : ℂ) := by
  have h := theta_special (EE x 0) 1 x 0 rfl (by left; rcases hx with rfl | rfl <;> (unfold nrm; norm_num))
    squarefree_one (by simp) ?_ ?_
  · rw [h, gauss_one]; unfold W; simp
  · rcases hx with rfl | rfl
    · left; exact EE_one
    · right; rw [EE_neg]; exact EE_one
  · intro a ha h3
    rcases hx with rfl | rfl <;> rcases ha with rfl | rfl
    · exact EE_one.symm
    · exfalso; rw [EE_neg, EE_one, EE_sub] at h3; exact not3 _ _ (by norm_num) h3
    · exfalso; rw [EE_one, EE_sub] at h3; exact not3 _ _ (by norm_num) h3
    · rw [EE_neg]; exact EE_one.symm

lemma theta_a1 : theta (nu a1) = star (OMA.S_arxiv_2209_11874.gaussSum 1 a1) *
    ((‖((1:Eisenstein):ℂ) / (a1:ℂ)‖ * W : ℝ) : ℂ) := by
  have h := theta_special a1 a1 1 3 rfl (by right; unfold nrm; norm_num)
    a1_prime.squarefree a1_three (Or.inl rfl) ?_
  · exact h
  · intro a ha h3
    rcases ha with rfl | rfl
    · rfl
    · exfalso; rw [a1, EE_neg, EE_one, EE_sub] at h3; exact not3 _ _ (by norm_num) h3

lemma theta_a2 : theta (nu a2) = star (OMA.S_arxiv_2209_11874.gaussSum 1 b2) *
    ((‖((1:Eisenstein):ℂ) / (b2:ℂ)‖ * W : ℝ) : ℂ) := by
  have h := theta_special a2 b2 2 3 rfl (by right; unfold nrm; norm_num)
    b2_prime.squarefree b2_three (Or.inr (by rw [a2, b2, EE_neg])) ?_
  · exact h
  · intro a ha h3
    rcases ha with rfl | rfl
    · exfalso; rw [a2, EE_one, EE_sub] at h3; exact not3 _ _ (by norm_num) h3
    · rw [a2, b2, EE_neg]

lemma nu'_a1 : nu' a1 = ((EE (-1) 0 : Eisenstein) : ℂ) / lambda ^ 3 := by
  rw [a1, nu'_eq, EE_coe]; norm_num
lemma nu'_a2 : nu' a2 = ((EE 1 0 : Eisenstein) : ℂ) / lambda ^ 3 := by
  rw [a2, nu'_eq, EE_coe]; norm_num

lemma rr_a1 : rr a1 ^ 2 = 7 / 729 := by rw [a1, rr_sq]; unfold nrm; norm_num
lemma rr_a2 : rr a2 ^ 2 = 7 / 729 := by rw [a2, rr_sq]; unfold nrm; norm_num

lemma rr_a12 : rr a2 = rr a1 := by
  have h1 := rr_nonneg a1; have h2 := rr_nonneg a2
  have := rr_a1; have := rr_a2
  nlinarith

lemma rr_a1_pos : 0 < rr a1 := by
  have h1 := rr_nonneg a1; have := rr_a1
  rcases h1.lt_or_eq with h | h
  · exact h
  · rw [← h] at this; norm_num at this

lemma cpow_real (r : ℝ) (hr : 0 < r) (n : ℕ) : ((r:ℝ):ℂ) ^ (-(n:ℂ)) = (((r ^ n)⁻¹ : ℝ) : ℂ) := by
  rw [show -(n:ℂ) = ((-(n:ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr.le,
    Real.rpow_neg hr.le, Real.rpow_natCast]

noncomputable def TT : ℝ := Real.cos (Real.pi / 7) + 2 * Real.cos (2 * Real.pi / 7) -
    Real.cos (4 * Real.pi / 7)

lemma re_g1 : (OMA.S_arxiv_2209_11874.gaussSum 1 a1).re = TT :=
  gauss_re_val a1 1 3 2 rfl (by unfold nrm; norm_num) a1_three a1_prime a1_test
    (by rw [a1, EE_coe]; simp [E, omega_re]; norm_num) a1_ne (Or.inl rfl)

lemma re_g2 : (OMA.S_arxiv_2209_11874.gaussSum 1 b2).re = TT :=
  gauss_re_val b2 (-2) (-3) 4 rfl (by unfold nrm; norm_num) b2_three b2_prime b2_test
    (by rw [b2, EE_coe]; simp [E, omega_re]; norm_num) b2_ne (Or.inr rfl)

lemma dominant_lower (n : ℕ) :
    (TT * (‖((1:Eisenstein):ℂ) / (a1:ℂ)‖ + ‖((1:Eisenstein):ℂ) / (b2:ℂ)‖) * W * W) *
      (rr a1 ^ n)⁻¹ ≤ ‖term n a1 + term n a2‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold term
  rw [theta_a1, theta_a2, nu'_a1, nu'_a2, theta_unit (-1) (Or.inr rfl), theta_unit 1 (Or.inl rfl),
    rr_a12, cpow_real _ rr_a1_pos]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, re_g1, re_g2, mul_zero, sub_zero, zero_mul, Complex.conj_ofReal]
  ring_nf
  rfl


/-! the contradiction -/

lemma pell_eq (n : ℕ) : pellSeries 2 (n:ℂ) = ∑' a, term n a := rfl

lemma rr_lt : rr a1 < Real.sqrt 8 / 27 := by
  have h1 := rr_a1_pos
  have hs : (Real.sqrt 8 / 27)^2 = 8/729 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 8 / 27 := by positivity
  nlinarith [rr_a1]

lemma rr_lt_one : rr a1 < 1 := by
  have h1 := rr_a1_pos
  nlinarith [rr_a1]

lemma M_pos : 0 < TT * (‖((1:Eisenstein):ℂ) / (a1:ℂ)‖ + ‖((1:Eisenstein):ℂ) / (b2:ℂ)‖) * W * W := by
  have h1 : 0 < ‖((1:Eisenstein):ℂ) / (a1:ℂ)‖ := by
    rw [norm_pos_iff]
    refine div_ne_zero (by simp) (fun h => a1_ne (Subtype.ext h))
  have h2 := norm_nonneg (((1:Eisenstein):ℂ) / (b2:ℂ))
  have := W_pos
  have : 0 < TT := trig_pos
  positivity

theorem final_test : ¬ (∀ d : ℕ, 1 < d → (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ d) →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = (s - 2 / 3) * pellSeries d s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ s : ℂ, 1 / 2 + ε < s.re → ε < ‖s - 2 / 3‖ →
          ‖G s / (s - 2 / 3)‖ ≤ C * ‖s‖ ^ (7 / 2 : ℝ)) := by
  intro hmain
  obtain ⟨G, -, hG, hB⟩ := hmain 2 (by norm_num) (by
    intro p hp hd
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 : 2^3 ≤ p^3 := Nat.pow_le_pow_left hp.two_le 3
    omega)
  obtain ⟨C, hC, hCb⟩ := hB (1/10) (by norm_num)
  set M := TT * (‖((1:Eisenstein):ℂ) / (a1:ℂ)‖ + ‖((1:Eisenstein):ℂ) / (b2:ℂ)‖) * W * W with hM
  set r := rr a1 with hr
  set ρ := Real.sqrt 8 / 27 with hρ
  set A := 3^14 * (∑' a, gg a) with hA
  have hA0 : 0 ≤ A := by have : 0 ≤ ∑' a, gg a := tsum_nonneg gg_nonneg; positivity
  have hr0 : 0 < r := rr_a1_pos
  have hρ0 : 0 < ρ := by positivity
  have key : ∀ n : ℕ, 10 ≤ n → M * (r ^ n)⁻¹ ≤ C * (n:ℝ)^4 + A * (ρ⁻¹) ^ (n - 10) := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn10 : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hs1 : 1 < (n:ℂ).re := by simp; linarith
    have hne : (n:ℂ) - 2/3 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hb := hCb (n:ℂ) (by simp; linarith) (by
      rw [show (n:ℂ) - 2/3 = (((n:ℝ) - 2/3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)
    rw [hG _ hs1, mul_div_cancel_left₀ _ hne, pell_eq, tsum_split n hn] at hb
    have hnorm : ‖(n:ℂ)‖ ^ (7/2:ℝ) ≤ (n:ℝ)^4 := by
      rw [Complex.norm_natCast]
      have := Real.rpow_le_rpow_of_exponent_le hn1 (show (7/2:ℝ) ≤ ((4:ℕ):ℝ) by norm_num)
      rwa [Real.rpow_natCast] at this
    have hrest := rest_norm_le n hn
    have hdom := dominant_lower n
    have htri : ‖term n a1 + term n a2‖ ≤
        ‖term n a1 + term n a2 + ∑' a, restT n a‖ + ‖∑' a, restT n a‖ := by
      have := norm_sub_le (term n a1 + term n a2 + ∑' a, restT n a) (∑' a, restT n a)
      rwa [add_sub_cancel_right] at this
    calc M * (r ^ n)⁻¹ ≤ ‖term n a1 + term n a2‖ := hdom
      _ ≤ C * ‖(n:ℂ)‖ ^ (7/2:ℝ) + A * (ρ⁻¹) ^ (n - 10) := by linarith
      _ ≤ C * (n:ℝ)^4 + A * (ρ⁻¹) ^ (n - 10) := by gcongr
  have hrl : |r| < 1 := by rw [abs_of_pos hr0]; exact rr_lt_one
  have hq : |r / ρ| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hρ0]; exact rr_lt
  have t1 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hrl).comp
    (Filter.tendsto_add_atTop_nat 10)).const_mul C
  have t2 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).const_mul A
  have t3 := t1.add t2
  rw [mul_zero, mul_zero, add_zero] at t3
  obtain ⟨m, hm⟩ := (t3.eventually (gt_mem_nhds M_pos)).exists
  have k := key (m + 10) (by omega)
  simp only [Function.comp, Nat.add_sub_cancel] at hm k
  have hrn : 0 < r ^ (m + 10) := pow_pos hr0 _
  have k2 : M ≤ C * ((m + 10 : ℕ) : ℝ)^4 * r^(m+10) + A * ((ρ⁻¹) ^ m * r^(m+10)) := by
    have := mul_le_mul_of_nonneg_right k hrn.le
    rw [mul_assoc, inv_mul_cancel₀ hrn.ne', mul_one] at this
    linarith
  have hpow : (ρ⁻¹) ^ m * r^(m+10) ≤ (r / ρ) ^ m := by
    rw [pow_add, div_eq_mul_inv, mul_pow]
    have h10 : r ^ 10 ≤ 1 := pow_le_one₀ hr0.le rr_lt_one.le
    have : 0 ≤ (ρ⁻¹) ^ m * r ^ m := by positivity
    nlinarith
  have : A * ((ρ⁻¹) ^ m * r^(m+10)) ≤ A * (r / ρ) ^ m := mul_le_mul_of_nonneg_left hpow hA0
  have hm' : C * (((m + 10 : ℕ) : ℝ) ^ 4 * r ^ (m + 10)) + A * (r / ρ) ^ m < M := hm
  nlinarith

end OMA.Aux2209

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_11874.main) := by
  exact OMA.Aux2209.final_test

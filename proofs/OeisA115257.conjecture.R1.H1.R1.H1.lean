import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

namespace OeisA115257Quad

private noncomputable def revP (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), C ((Nat.centralBinom (n - i) : ℤ) ^ 2) * X ^ i

private lemma map_sum_eq {R S : Type} [Semiring R] [Semiring S] (f : R →+* S)
    (s : Finset ℕ) (g : ℕ → R[X]) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.map_add, ih]

private lemma eval_sum_eq {R : Type} [CommSemiring R] (x : R)
    (s : Finset ℕ) (g : ℕ → R[X]) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.eval_add, ih]

private lemma revP_monic (n : ℕ) : (revP n).Monic :=
  A115257Lift.monic_revInt (fun k => (Nat.centralBinom k : ℤ) ^ 2) n (by decide)

private lemma revP_natDegree (n : ℕ) : (revP n).natDegree = n :=
  A115257Lift.natDegree_revInt (fun k => (Nat.centralBinom k : ℤ) ^ 2) n (by decide)

private lemma revP_coeff (n i : ℕ) :
    (revP n).coeff i = if i ≤ n then (Nat.centralBinom (n - i) : ℤ) ^ 2 else 0 :=
  A115257Lift.coeff_revInt (fun k => (Nat.centralBinom k : ℤ) ^ 2) n i

private lemma revP_map_rat (n : ℕ) :
    (revP n).map (algebraMap ℤ ℚ) = (polyP n).reverse := by
  have h : (Nat.centralBinom n : ℤ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast Nat.centralBinom_ne_zero n)
  simpa [revP, polyP] using
    (A115257Lift.reverse_trunc_eq (fun k => (Nat.centralBinom k : ℤ) ^ 2) n h).symm

private lemma even_index_real_pos (n : ℕ) (x : ℝ) :
    0 < ((polyP (2 * n)).map (algebraMap ℚ ℝ)).eval x := by
  let a (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) ^ 2
  let r (k : ℕ) : ℝ := ((4 : ℝ) - 2 / ((k : ℝ) + 1)) ^ 2
  have ha (k : ℕ) : 0 ≤ a k := sq_nonneg _
  have hr (k : ℕ) : a (k + 1) = r k * a k := by
    have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hn : (k : ℝ) + 1 ≠ 0 := by positivity
    have h' : (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
      (eq_div_iff hn).mpr (by linarith only [h])
    dsimp only [a, r]
    rw [h']
    field_simp
    ring
  have hrmono (k : ℕ) : r k ≤ r (k + 1) := by
    dsimp only [r]
    push_cast
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      (show (2 : ℝ) ≤ 4 * ((k : ℝ) + 1) by nlinarith [show (0 : ℝ) ≤ k by positivity])
    have h2 : (2 : ℝ) / ((k : ℝ) + 1 + 1) ≤ 2 / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have htriple (k : ℕ) : 0 ≤ a k + 2 * a (k + 1) * x + a (k + 2) * x ^ 2 := by
    have h : 0 ≤ a k * (1 + r k * x) ^ 2 +
        ((r (k + 1) - r k) * a (k + 1)) * x ^ 2 :=
      add_nonneg (mul_nonneg (ha k) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hrmono k)) (ha _)) (sq_nonneg _))
    rw [hr (k + 1), hr k]
    rw [hr k] at h
    linarith only [h]
  have hlower (j : ℕ) : 1 + a (2 * j) * x ^ (2 * j) ≤
      2 * ∑ k ∈ Finset.range (2 * j + 1), a k * x ^ k := by
    induction j with
    | zero => norm_num [a, Nat.centralBinom]
    | succ j ih =>
      rw [Nat.mul_succ, show 2 * j + 2 + 1 = (2 * j + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hx : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; positivity
      have h := mul_nonneg hx (htriple (2 * j))
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega]
      simp only [pow_add, pow_one]
      linarith only [ih, h]
  have hv : ((polyP (2 * n)).map (algebraMap ℚ ℝ)).eval x =
      ∑ k ∈ Finset.range (2 * n + 1), a k * x ^ k := by
    unfold polyP
    rw [map_sum_eq, eval_sum_eq]
    refine Finset.sum_congr rfl fun k _ => by simp [a]
  rw [hv]
  have hx : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
  linarith [hlower n, mul_nonneg (ha (2 * n)) hx]

private lemma lift_quadratic_factor (n : ℕ) (g : ℚ[X]) (hg_deg : g.natDegree = 2)
    (hdiv_orig : g ∣ polyP n) :
    ∃ (b c : ℤ) (B : ℤ[X]),
      B.Monic ∧ revP n = (X ^ 2 + C b * X + C c) * B ∧ (2 : ℤ) ∣ b ∧ (2 : ℤ) ∣ c ∧
      c ≠ 0 ∧ c ∣ (Nat.centralBinom n : ℤ) ^ 2 := by
  rcases hdiv_orig with ⟨f, hgf⟩
  have hp0 : (polyP n).coeff 0 = 1 := by
    simpa [Nat.centralBinom] using coeff_family false n 0
  have hg0 : g.coeff 0 ≠ 0 := by
    intro hz
    rw [hgf, mul_coeff_zero, hz, zero_mul] at hp0
    norm_num at hp0
  have hFm : (revP n).Monic := revP_monic n
  have hFmap : (revP n).map (algebraMap ℤ ℚ) = (polyP n).reverse := revP_map_rat n
  have hdiv : g.reverse ∣ (revP n).map (algebraMap ℤ ℚ) := by
    rw [hFmap, hgf, reverse_mul_of_domain]
    exact dvd_mul_right _ _
  have hgr0 : g.reverse ≠ 0 := fun h => hg0 (by rw [reverse_eq_zero.mp h, coeff_zero])
  have hc : g.reverse.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hgr0
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hFm hdiv
  have hAmap : A.map (algebraMap ℤ ℚ) = g.reverse * C g.reverse.leadingCoeff⁻¹ := by
    calc
      _ = (A.map (algebraMap ℤ ℚ) * C g.reverse.leadingCoeff) * C g.reverse.leadingCoeff⁻¹ := by
        rw [mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]
      _ = _ := by rw [hA]
  have hAm : A.Monic := ((IsFractionRing.injective ℤ ℚ).monic_map_iff).mpr
    (hAmap ▸ monic_mul_leadingCoeff_inv hgr0)
  have hdivMap : A.map (algebraMap ℤ ℚ) ∣ (revP n).map (algebraMap ℤ ℚ) := by
    obtain ⟨Q, hQ⟩ := hdiv
    rw [hAmap]
    refine ⟨C g.reverse.leadingCoeff * Q, ?_⟩
    rw [← mul_assoc, mul_assoc g.reverse, ← C_mul, inv_mul_cancel₀ hc, C_1, mul_one, hQ]
  have hzero : (revP n %ₘ A).map (algebraMap ℤ ℚ) = 0 := by
    rw [map_modByMonic _ hAm, modByMonic_eq_zero_iff_dvd (hAm.map _)]
    exact hdivMap
  have hdvd : A ∣ revP n := (modByMonic_eq_zero_iff_dvd hAm).mp
    ((Polynomial.map_eq_zero_iff (IsFractionRing.injective ℤ ℚ)).mp hzero)
  obtain ⟨B, hAB⟩ := hdvd
  have hBm : B.Monic := hAm.of_mul_monic_left (hAB ▸ hFm)
  have hdeg : A.natDegree = 2 := by
    rw [← hAm.natDegree_map (algebraMap ℤ ℚ), hAmap,
      natDegree_mul_C (inv_ne_zero hc), reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (Or.inr hg0), Nat.sub_zero, hg_deg]
  set b : ℤ := A.coeff 1
  set c : ℤ := A.coeff 0
  have hA_eq : A = X ^ 2 + C b * X + C c := by
    ext k
    match k with
    | 0 =>
      simp only [coeff_add, coeff_X_pow, mul_coeff_zero, coeff_X_zero, mul_zero, coeff_C_zero,
        show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, c]
    | 1 =>
      simp only [coeff_add, coeff_X_pow, coeff_mul_X, coeff_C_zero, coeff_C_succ,
        show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add, add_zero, b]
    | 2 =>
      have h2 : A.coeff 2 = 1 := by
        rw [← hdeg]
        exact hAm.coeff_natDegree
      simp only [h2, coeff_add, coeff_X_pow, coeff_mul_X, coeff_C_succ, ↓reduceIte, add_zero]
    | k + 3 =>
      have h0 : A.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [h0, coeff_add, coeff_X_pow, coeff_mul_X, coeff_C_succ,
        show k + 3 ≠ 2 by omega, ↓reduceIte, add_zero]
  obtain ⟨W, hW⟩ := A115257Power.fP_form n
  have hF4 : revP n = X ^ n + C 4 * W := by simpa [revP] using hW
  let red := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hfour : (4 : (ZMod 2)[X]) = 0 := by
    rw [show (4 : (ZMod 2)[X]) = 2 * 2 by norm_num, htwo, zero_mul]
  have hred : red (A * B) = X ^ n := by
    rw [← hAB, hF4]
    simp [red, hfour]
  have hrA : A.map (Int.castRingHom (ZMod 2)) = X ^ 2 := by
    have h := (BinomialPowerTwo.red_eq_X_pow_of_mul hAm hBm hred).1
    rwa [hdeg] at h
  have hb2 : (2 : ℤ) ∣ b := by
    have hz := congrArg (fun P : (ZMod 2)[X] => P.coeff 1) hrA
    rw [coeff_map, coeff_X_pow] at hz
    simp at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hz
  have hc2 : (2 : ℤ) ∣ c := by
    have hz := congrArg (fun P : (ZMod 2)[X] => P.coeff 0) hrA
    rw [coeff_map, coeff_X_pow] at hz
    simp at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hz
  have hc_dvd : c ∣ (Nat.centralBinom n : ℤ) ^ 2 := by
    have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) hAB
    rw [revP_coeff n 0, if_pos (Nat.zero_le n), Nat.sub_zero, mul_coeff_zero] at h0
    exact ⟨B.coeff 0, h0⟩
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hc_dvd
    have hpos : (0 : ℤ) < (Nat.centralBinom n : ℤ) ^ 2 := by
      have := Nat.centralBinom_pos n
      positivity
    omega
  rw [hA_eq] at hAB
  exact ⟨b, c, B, hBm, hAB, hb2, hc2, hc_ne, hc_dvd⟩

private lemma no_real_root_of_even (n : ℕ) (he : Even n) (b c : ℤ) (B : ℤ[X])
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B) : b ^ 2 < 4 * c := by
  by_contra hge
  push_neg at hge
  obtain ⟨m, hm⟩ := he
  have hnm : n = 2 * m := by omega
  have hdisc_nonneg : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 4 * (c : ℝ) := by
    exact_mod_cast (show (0 : ℤ) ≤ b ^ 2 - 4 * c by omega)
  set s : ℝ := Real.sqrt ((b : ℝ) ^ 2 - 4 * (c : ℝ))
  have hs2 : s ^ 2 = (b : ℝ) ^ 2 - 4 * (c : ℝ) := Real.sq_sqrt hdisc_nonneg
  set w : ℝ := (-(b : ℝ) + s) / 2
  have hw_root : w ^ 2 + (b : ℝ) * w + (c : ℝ) = 0 := by
    dsimp only [w]
    linear_combination hs2 / 4
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0] at hw_root
    have hc0 : (c : ℝ) = 0 := by linarith
    have hcZ : c = 0 := by exact_mod_cast hc0
    have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) hAB
    rw [revP_coeff n 0, if_pos (Nat.zero_le n), Nat.sub_zero, mul_coeff_zero] at h0
    simp [hcZ] at h0
    exact Nat.centralBinom_ne_zero n (by exact_mod_cast h0)
  have hFeval : ((revP n).map (Int.castRingHom ℝ)).eval w = 0 := by
    rw [hAB, Polynomial.map_mul, eval_mul]
    have hAeval : ((X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℝ)).eval w = 0 := by
      simp [hw_root]
    rw [hAeval, zero_mul]
  have hsum : ((revP n).map (Int.castRingHom ℝ)).eval w =
      w ^ n * ((polyP n).map (algebraMap ℚ ℝ)).eval w⁻¹ := by
    have h1 : ((revP n).map (Int.castRingHom ℝ)).eval w =
        ∑ i ∈ Finset.range (n + 1), (Nat.centralBinom (n - i) : ℝ) ^ 2 * w ^ i := by
      unfold revP
      rw [map_sum_eq, eval_sum_eq]
      refine Finset.sum_congr rfl fun i _ => by simp
    have h2 : ((polyP n).map (algebraMap ℚ ℝ)).eval w⁻¹ =
        ∑ k ∈ Finset.range (n + 1), (Nat.centralBinom k : ℝ) ^ 2 * (w⁻¹) ^ k := by
      unfold polyP
      rw [map_sum_eq, eval_sum_eq]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [h1, h2, Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun i => (Nat.centralBinom (n - i) : ℝ) ^ 2 * w ^ i) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
    have hsub : n - (n + 1 - 1 - k) = k := by omega
    have hsub2 : n + 1 - 1 - k = n - k := by omega
    rw [hsub, hsub2]
    have hpow : w ^ n * (w⁻¹) ^ k = w ^ (n - k) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hw_ne), ← pow_add, Nat.sub_add_cancel hk']
    calc (Nat.centralBinom k : ℝ) ^ 2 * w ^ (n - k)
        = (Nat.centralBinom k : ℝ) ^ 2 * (w ^ n * (w⁻¹) ^ k) := by rw [hpow]
      _ = w ^ n * ((Nat.centralBinom k : ℝ) ^ 2 * (w⁻¹) ^ k) := by ring
  rw [hsum, hnm] at hFeval
  have hpos := even_index_real_pos m w⁻¹
  have hwn : w ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hw_ne
  rcases mul_eq_zero.mp hFeval with h1 | h2
  · exact hwn h1
  · linarith

private lemma no_square_disc (n : ℕ) (hn : 3 ≤ n) (b c : ℤ) (B : ℤ[X])
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hb2 : (2 : ℤ) ∣ b) (hc2 : (2 : ℤ) ∣ c) (hc_ne : c ≠ 0) :
    ∀ s : ℤ, b ^ 2 - 4 * c ≠ s ^ 2 := by
  intro s hs
  obtain ⟨b1, rfl⟩ := hb2
  have hs2_even : (2 : ℤ) ∣ s ^ 2 := ⟨2 * b1 ^ 2 - 2 * c, by linarith⟩
  have hs_even : (2 : ℤ) ∣ s := by
    by_contra hodd
    have hm : s % 2 = 1 := by omega
    have hsq : s ^ 2 % 2 = 1 := by
      have : s = 2 * (s / 2) + 1 := by omega
      rw [this]
      have : (2 * (s / 2) + 1) ^ 2 = 2 * (2 * (s / 2) ^ 2 + 2 * (s / 2)) + 1 := by ring
      rw [this]
      omega
    obtain ⟨t, ht⟩ := hs2_even
    omega
  obtain ⟨t, rfl⟩ := hs_even
  set r : ℤ := -b1 + t
  have hr_root : r ^ 2 + (2 * b1) * r + c = 0 := by
    have h4 : 4 * (r ^ 2 + (2 * b1) * r + c) = 0 := by
      dsimp only [r]
      linear_combination -hs
    omega
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0] at hr_root
    omega
  have hFeval : ((revP n).map (algebraMap ℤ ℚ)).eval (r : ℚ) = 0 := by
    rw [hAB, Polynomial.map_mul, eval_mul]
    have hAeval : ((X ^ 2 + C (2 * b1) * X + C c : ℤ[X]).map (algebraMap ℤ ℚ)).eval (r : ℚ) = 0 := by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C]
      simp only [eq_intCast]
      exact_mod_cast hr_root
    rw [hAeval, zero_mul]
  have hPeval : (polyP n).eval ((r : ℚ)⁻¹) = 0 := by
    have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr_ne
    have hsum : ((revP n).map (algebraMap ℤ ℚ)).eval (r : ℚ) =
        (r : ℚ) ^ n * (polyP n).eval ((r : ℚ)⁻¹) := by
      have h1 : ((revP n).map (algebraMap ℤ ℚ)).eval (r : ℚ) =
          ∑ i ∈ Finset.range (n + 1), (Nat.centralBinom (n - i) : ℚ) ^ 2 * (r : ℚ) ^ i := by
        unfold revP
        rw [map_sum_eq, eval_sum_eq]
        refine Finset.sum_congr rfl fun i _ => by simp
      have h2 : (polyP n).eval ((r : ℚ)⁻¹) =
          ∑ k ∈ Finset.range (n + 1), (Nat.centralBinom k : ℚ) ^ 2 * ((r : ℚ)⁻¹) ^ k := by
        unfold polyP
        rw [eval_sum_eq]
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [h1, h2, Finset.mul_sum]
      rw [← Finset.sum_range_reflect
        (fun i => (Nat.centralBinom (n - i) : ℚ) ^ 2 * (r : ℚ) ^ i) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
      have hsub : n - (n + 1 - 1 - k) = k := by omega
      have hsub2 : n + 1 - 1 - k = n - k := by omega
      rw [hsub, hsub2]
      have hpow : (r : ℚ) ^ n * ((r : ℚ)⁻¹) ^ k = (r : ℚ) ^ (n - k) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hrQ), ← pow_add,
          Nat.sub_add_cancel hk']
      calc (Nat.centralBinom k : ℚ) ^ 2 * (r : ℚ) ^ (n - k)
          = (Nat.centralBinom k : ℚ) ^ 2 * ((r : ℚ) ^ n * ((r : ℚ)⁻¹) ^ k) := by rw [hpow]
        _ = (r : ℚ) ^ n * ((Nat.centralBinom k : ℚ) ^ 2 * ((r : ℚ)⁻¹) ^ k) := by ring
    rw [hsum] at hFeval
    exact (mul_eq_zero.mp hFeval).resolve_left (pow_ne_zero n hrQ)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ho
  · have hnm : n = 2 * m := by omega
    rw [hnm] at hPeval
    have hpos := even_pos false ((r : ℚ)⁻¹) m
    simp only [Bool.false_eq_true, ↓reduceIte] at hpos
    linarith
  · have hne := odd_no_root false n hn ho ((r : ℚ)⁻¹)
    simp only [Bool.false_eq_true, ↓reduceIte] at hne
    exact hne hPeval

private noncomputable def aR (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) ^ 2

private lemma aR_pos (k : ℕ) : 0 < aR k := by
  have := Nat.centralBinom_pos k
  dsimp only [aR]
  positivity

private lemma aR_zero : aR 0 = 1 := by norm_num [aR, Nat.centralBinom]

private lemma aR_succ_mul (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 * aR (k + 1) = 4 * (2 * (k : ℝ) + 1) ^ 2 * aR k := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hsq := congrArg (fun x : ℝ => x ^ 2) h
  dsimp only [aR]
  linear_combination hsq

private lemma aR_diff16_pos (k : ℕ) : 0 < 16 * aR k - aR (k + 1) := by
  have h := aR_succ_mul k
  have ha := aR_pos k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlt : 4 * (2 * (k : ℝ) + 1) ^ 2 < 16 * ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hmul : ((k : ℝ) + 1) ^ 2 * aR (k + 1) < ((k : ℝ) + 1) ^ 2 * (16 * aR k) := by
    nlinarith [h, hlt, ha]
  have hkp : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  nlinarith

private lemma aR_diff4_nonneg (k : ℕ) : 0 ≤ aR (k + 1) - 4 * aR k := by
  have h := aR_succ_mul k
  have ha := aR_pos k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hle : 4 * ((k : ℝ) + 1) ^ 2 ≤ 4 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  have hmul : ((k : ℝ) + 1) ^ 2 * (4 * aR k) ≤ ((k : ℝ) + 1) ^ 2 * aR (k + 1) := by
    nlinarith [h, hle, ha]
  have hkp : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  nlinarith

private noncomputable def FC (n : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), (aR (n - i) : ℂ) * w ^ i

private lemma FC_eq_reflect (n : ℕ) (w : ℂ) :
    FC n w = ∑ k ∈ Finset.range (n + 1), (aR k : ℂ) * w ^ (n - k) := by
  unfold FC
  rw [← Finset.sum_range_reflect (fun i => (aR (n - i) : ℂ) * w ^ i) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
  have h1 : n - (n + 1 - 1 - k) = k := by omega
  have h2 : n + 1 - 1 - k = n - k := by omega
  rw [h1, h2]

private lemma FC_eval_eq (n : ℕ) (w : ℂ) :
    ((revP n).map (Int.castRingHom ℂ)).eval w = FC n w := by
  unfold revP FC
  rw [map_sum_eq, eval_sum_eq]
  refine Finset.sum_congr rfl fun i _ => by simp [aR]

private lemma FC_mul_sub (n : ℕ) (w : ℂ) (c0 : ℝ) :
    (w - (c0 : ℂ)) * FC n w =
      w ^ (n + 1) +
        (∑ k ∈ Finset.range n, ((aR (k + 1) - c0 * aR k : ℝ) : ℂ) * w ^ (n - k)) -
        ((c0 * aR n : ℝ) : ℂ) := by
  rw [FC_eq_reflect, sub_mul, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun k => w * ((aR k : ℂ) * w ^ (n - k))) n]
  rw [Finset.sum_range_succ (fun k => (c0 : ℂ) * ((aR k : ℂ) * w ^ (n - k))) n]
  have h0 : w * ((aR 0 : ℂ) * w ^ (n - 0)) = w ^ (n + 1) := by
    rw [aR_zero, Nat.sub_zero, Complex.ofReal_one, one_mul, pow_succ']
  have hn : (c0 : ℂ) * ((aR n : ℂ) * w ^ (n - n)) = ((c0 * aR n : ℝ) : ℂ) := by
    rw [Nat.sub_self, pow_zero, mul_one, Complex.ofReal_mul]
  rw [h0, hn]
  have hsum : (∑ k ∈ Finset.range n, w * ((aR (k + 1) : ℂ) * w ^ (n - (k + 1)))) -
        (∑ k ∈ Finset.range n, (c0 : ℂ) * ((aR k : ℂ) * w ^ (n - k))) =
      ∑ k ∈ Finset.range n, ((aR (k + 1) - c0 * aR k : ℝ) : ℂ) * w ^ (n - k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hpow : w * w ^ (n - (k + 1)) = w ^ (n - k) := by
      rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
    push_cast
    calc w * ((aR (k + 1) : ℂ) * w ^ (n - (k + 1))) - (c0 : ℂ) * ((aR k : ℂ) * w ^ (n - k))
        = (aR (k + 1) : ℂ) * (w * w ^ (n - (k + 1))) - (c0 : ℂ) * (aR k : ℂ) * w ^ (n - k) := by ring
      _ = (aR (k + 1) : ℂ) * w ^ (n - k) - (c0 : ℂ) * (aR k : ℂ) * w ^ (n - k) := by rw [hpow]
      _ = ((aR (k + 1) : ℂ) - (c0 : ℂ) * (aR k : ℂ)) * w ^ (n - k) := by ring
  linear_combination hsum

private lemma telescope16 (n : ℕ) :
    (∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n - k)) + 16 * aR n =
      (16 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp [aR_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have hrew : ∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n + 1 - k) =
        16 * ∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
      ring
    rw [hrew, pow_succ']
    linarith [ih]

private lemma telescope4 (n : ℕ) :
    (4 : ℝ) ^ (n + 1) +
      (∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n - k)) = 4 * aR n := by
  induction n with
  | zero => simp [aR_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have hrew : ∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n + 1 - k) =
        4 * ∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
      ring
    rw [hrew, pow_succ']
    linarith [ih]

private lemma complex_re_sum (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]

private lemma complex_norm_real (x : ℝ) : ‖(x : ℂ)‖ = |x| := by
  have hsq : ‖(x : ℂ)‖ ^ 2 = |x| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, add_zero, ← sq, sq_abs]
  nlinarith [norm_nonneg (x : ℂ), abs_nonneg x]

private lemma complex_norm_int (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  have hsq : ‖(z : ℂ)‖ ^ 2 = (z.natAbs : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.intCast_re, Complex.intCast_im,
      mul_zero, add_zero, ← sq]
    rw [← Int.cast_pow, ← Int.natAbs_sq z, Int.cast_pow, Int.cast_natCast]
  nlinarith [norm_nonneg (z : ℂ), Nat.cast_nonneg (α := ℝ) z.natAbs]

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  by_cases hz : 0 ≤ z
  · have h1 : (z.natAbs : ℤ) = z := by omega
    have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg h2]
    have h1' : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast h1
    simpa using h1'
  · have h1 : (z.natAbs : ℤ) = -z := by omega
    have h2 : (z : ℝ) < 0 := by exact_mod_cast (show z < 0 by omega)
    rw [abs_of_neg h2]
    have h1' : ((z.natAbs : ℤ) : ℝ) = ((-z : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h1'

private lemma nat_dvd_natAbs_of_int_dvd {m : ℕ} {z : ℤ} (h : (m : ℤ) ∣ z) : m ∣ z.natAbs := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k.natAbs, by rw [Int.natAbs_mul, Int.natAbs_natCast]⟩

private lemma norm_lin_lt_of_ne_pos {w : ℂ} {p q R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hR : ‖w‖ = R) (hne : w ≠ (R : ℂ)) :
    ‖(p : ℂ) * w + (q : ℂ)‖ < p * R + q := by
  have hR_nonneg : 0 ≤ R := hR ▸ norm_nonneg w
  have hw_sq : w.re ^ 2 + w.im ^ 2 = R ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hR
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    rw [sq, sq]; exact h
  have hre_lt : w.re < R := by
    by_contra hge
    push_neg at hge
    have hle : w.re ≤ R := by nlinarith [hw_sq, sq_nonneg w.im, hR_nonneg]
    have hre_eq : w.re = R := le_antisymm hle hge
    have him0 : w.im = 0 := by nlinarith [hw_sq, hre_eq]
    apply hne
    apply Complex.ext
    · simpa using hre_eq
    · simpa using him0
  have hnorm_sq : ‖(p : ℂ) * w + (q : ℂ)‖ ^ 2 < (p * R + q) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    have h1 : (p * w.re + q) * (p * w.re + q) + p * w.im * (p * w.im) =
        p ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * p * q * w.re + q ^ 2 := by ring
    rw [h1, hw_sq]
    have h2 : 0 < 2 * p * q * (R - w.re) := by
      have : 0 < R - w.re := by linarith
      positivity
    linarith
  have hpos : 0 ≤ p * R + q := by nlinarith
  nlinarith [norm_nonneg ((p : ℂ) * w + (q : ℂ)), hnorm_sq, hpos]

private lemma FC_pos_on_pos_real (n : ℕ) (r : ℝ) (hr : 0 < r) : FC n (r : ℂ) ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  simp only [FC, Complex.zero_re] at hre
  have hsum : (∑ i ∈ Finset.range (n + 1), ((aR (n - i) : ℂ) * (r : ℂ) ^ i)).re =
      ∑ i ∈ Finset.range (n + 1), aR (n - i) * r ^ i := by
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum] at hre
  have hterm : 0 < aR (n - 0) * r ^ 0 := by
    have := aR_pos (n - 0)
    positivity
  have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ aR (n - i) * r ^ i := fun i _ => by
    have := aR_pos (n - i)
    positivity
  have hle := Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  linarith

private lemma root_norm_lt_16 (n : ℕ) (hn : 3 ≤ n) (w : ℂ) (hw : FC n w = 0) : ‖w‖ < 16 := by
  by_contra hge
  push_neg at hge
  have hid := FC_mul_sub n w 16
  rw [hw, mul_zero] at hid
  have hw_eq : w ^ (n + 1) =
      (∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1) : ℝ) : ℂ) * w ^ (n - k)) +
        ((16 * aR n : ℝ) : ℂ) := by
    have hneg : ∑ k ∈ Finset.range n, ((aR (k + 1) - 16 * aR k : ℝ) : ℂ) * w ^ (n - k) =
        - ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1) : ℝ) : ℂ) * w ^ (n - k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hneg] at hid
    linear_combination -hid
  have htel := telescope16 n
  have hnorm_w : 0 < ‖w‖ := by linarith
  by_cases hgt : 16 < ‖w‖
  · have hbound : ‖w‖ ^ (n + 1) < ‖w‖ ^ (n + 1) := by
      have h1 : ‖w‖ ^ (n + 1) ≤
          (∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k)) + 16 * aR n := by
        rw [← norm_pow, hw_eq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_mul, complex_norm_real, abs_of_pos (aR_diff16_pos k), norm_pow]
        · rw [complex_norm_real, abs_of_pos (by linarith [aR_pos n])]
      have hdiv : (∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k)) + 16 * aR n <
          ‖w‖ ^ (n + 1) := by
        have hpos_pow : 0 < ‖w‖ ^ (n + 1) := pow_pos hnorm_w (n + 1)
        have hpos_16 : (0 : ℝ) < (16 : ℝ) ^ (n + 1) := by positivity
        have hratio : ((∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k)) +
            16 * aR n) / ‖w‖ ^ (n + 1) <
            ((∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n - k)) +
            16 * aR n) / (16 : ℝ) ^ (n + 1) := by
          rw [add_div, add_div, Finset.sum_div, Finset.sum_div]
          have hsum_le : ∑ k ∈ Finset.range n,
                (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k) / ‖w‖ ^ (n + 1) ≤
              ∑ k ∈ Finset.range n,
                (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n - k) / (16 : ℝ) ^ (n + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k < n := Finset.mem_range.mp hk
            have hpow1 : ‖w‖ ^ (n - k) / ‖w‖ ^ (n + 1) = (‖w‖ ^ (k + 1))⁻¹ := by
              have hsum : ‖w‖ ^ (n + 1) = ‖w‖ ^ (k + 1) * ‖w‖ ^ (n - k) := by
                rw [← pow_add]; congr 1; omega
              rw [div_eq_iff (pow_ne_zero _ (ne_of_gt hnorm_w)), hsum, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hnorm_w)), one_mul]
            have hpow2 : (16 : ℝ) ^ (n - k) / (16 : ℝ) ^ (n + 1) = ((16 : ℝ) ^ (k + 1))⁻¹ := by
              have hsum : (16 : ℝ) ^ (n + 1) = (16 : ℝ) ^ (k + 1) * (16 : ℝ) ^ (n - k) := by
                rw [← pow_add]; congr 1; omega
              rw [div_eq_iff (by positivity), hsum, ← mul_assoc,
                inv_mul_cancel₀ (by positivity), one_mul]
            rw [mul_div_assoc, mul_div_assoc, hpow1, hpow2]
            have hdiff := aR_diff16_pos k
            have hple : (16 : ℝ) ^ (k + 1) ≤ ‖w‖ ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) (le_of_lt hgt) (k + 1)
            have hinv : (‖w‖ ^ (k + 1))⁻¹ ≤ ((16 : ℝ) ^ (k + 1))⁻¹ :=
              inv_anti₀ (by positivity) hple
            exact mul_le_mul_of_nonneg_left hinv (le_of_lt hdiff)
          have hlast_lt : 16 * aR n / ‖w‖ ^ (n + 1) < 16 * aR n / (16 : ℝ) ^ (n + 1) := by
            have hplt : (16 : ℝ) ^ (n + 1) < ‖w‖ ^ (n + 1) :=
              pow_lt_pow_left₀ hgt (by positivity) (by omega)
            have hprod_lt : (16 * aR n / ‖w‖ ^ (n + 1)) * (‖w‖ ^ (n + 1) * (16 : ℝ) ^ (n + 1)) <
                (16 * aR n / (16 : ℝ) ^ (n + 1)) * (‖w‖ ^ (n + 1) * (16 : ℝ) ^ (n + 1)) := by
              field_simp
              nlinarith [hplt, aR_pos n]
            nlinarith [mul_pos hpos_pow hpos_16]
          linarith
        rw [htel, div_self (ne_of_gt hpos_16)] at hratio
        exact (div_lt_one hpos_pow).mp hratio
      linarith
    exact lt_irrefl _ hbound
  · have hnorm16 : ‖w‖ = 16 := le_antisymm (not_lt.mp hgt) hge
    have hne16 : w ≠ (16 : ℂ) := fun h => FC_pos_on_pos_real n 16 (by norm_num) (by simpa [h] using hw)
    have hsplit : ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1) : ℝ) : ℂ) * w ^ (n - k) =
        (((16 * aR 0 - aR 1 : ℝ) : ℂ) * w + ((16 * aR 1 - aR 2 : ℝ) : ℂ)) * w ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 2),
          ((16 * aR (k + 2) - aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 2)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      have h1 : m + 2 - 1 = m + 1 := by omega
      rw [h1, show m + 2 = (m + 1) + 1 by omega, pow_succ']
      ring
    have hsplitR : ∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * (16 : ℝ) ^ (n - k) =
        ((16 * aR 0 - aR 1) * 16 + (16 * aR 1 - aR 2)) * (16 : ℝ) ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 2),
          (16 * aR (k + 2) - aR (k + 3)) * (16 : ℝ) ^ (n - (k + 2)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      have h1 : m + 2 - 1 = m + 1 := by omega
      rw [h1, show m + 2 = (m + 1) + 1 by omega, pow_succ']
      ring
    have hlin_lt := norm_lin_lt_of_ne_pos (aR_diff16_pos 0) (aR_diff16_pos 1) hnorm16 hne16
    have hmain : (16 : ℝ) ^ (n + 1) < (16 : ℝ) ^ (n + 1) := by
      calc (16 : ℝ) ^ (n + 1) = ‖w ^ (n + 1)‖ := by rw [norm_pow, hnorm16]
        _ = ‖(((16 * aR 0 - aR 1 : ℝ) : ℂ) * w + ((16 * aR 1 - aR 2 : ℝ) : ℂ)) * w ^ (n - 1) +
              (∑ k ∈ Finset.range (n - 2),
                ((16 * aR (k + 2) - aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 2))) +
              ((16 * aR n : ℝ) : ℂ)‖ := by rw [hw_eq, hsplit]
        _ ≤ ‖(((16 * aR 0 - aR 1 : ℝ) : ℂ) * w + ((16 * aR 1 - aR 2 : ℝ) : ℂ)) * w ^ (n - 1)‖ +
            ‖∑ k ∈ Finset.range (n - 2),
              ((16 * aR (k + 2) - aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 2))‖ +
            ‖((16 * aR n : ℝ) : ℂ)‖ := by
              refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ < ((16 * aR 0 - aR 1) * 16 + (16 * aR 1 - aR 2)) * (16 : ℝ) ^ (n - 1) +
            (∑ k ∈ Finset.range (n - 2),
              (16 * aR (k + 2) - aR (k + 3)) * (16 : ℝ) ^ (n - (k + 2))) + 16 * aR n := by
              have hA : ‖(((16 * aR 0 - aR 1 : ℝ) : ℂ) * w + ((16 * aR 1 - aR 2 : ℝ) : ℂ)) *
                  w ^ (n - 1)‖ <
                  ((16 * aR 0 - aR 1) * 16 + (16 * aR 1 - aR 2)) * (16 : ℝ) ^ (n - 1) := by
                rw [norm_mul, norm_pow, hnorm16]
                exact mul_lt_mul_of_pos_right hlin_lt (by positivity)
              have hB : ‖∑ k ∈ Finset.range (n - 2),
                  ((16 * aR (k + 2) - aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 2))‖ ≤
                  ∑ k ∈ Finset.range (n - 2),
                    (16 * aR (k + 2) - aR (k + 3)) * (16 : ℝ) ^ (n - (k + 2)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [norm_mul, complex_norm_real,
                  abs_of_pos (aR_diff16_pos (k + 2)), norm_pow, hnorm16]
              have hC : ‖((16 * aR n : ℝ) : ℂ)‖ = 16 * aR n := by
                rw [complex_norm_real, abs_of_pos (by linarith [aR_pos n])]
              linarith
        _ = (16 : ℝ) ^ (n + 1) := by rw [← hsplitR, htel]
    exact lt_irrefl _ hmain

private lemma root_norm_gt_4 (n : ℕ) (hn : 3 ≤ n) (w : ℂ) (hw : FC n w = 0) : 4 < ‖w‖ := by
  by_contra hle
  push_neg at hle
  have hid := FC_mul_sub n w 4
  rw [hw, mul_zero] at hid
  have h4_eq : ((4 * aR n : ℝ) : ℂ) =
      w ^ (n + 1) + ∑ k ∈ Finset.range n, ((aR (k + 1) - 4 * aR k : ℝ) : ℂ) * w ^ (n - k) := by
    linear_combination hid
  have htel := telescope4 n
  by_cases hlt : ‖w‖ < 4
  · have hbound : 4 * aR n < 4 * aR n := by
      calc 4 * aR n = ‖((4 * aR n : ℝ) : ℂ)‖ := by
            rw [complex_norm_real, abs_of_pos (by linarith [aR_pos n])]
        _ ≤ ‖w ^ (n + 1)‖ +
            ‖∑ k ∈ Finset.range n, ((aR (k + 1) - 4 * aR k : ℝ) : ℂ) * w ^ (n - k)‖ := by
              rw [h4_eq]; exact norm_add_le _ _
        _ < (4 : ℝ) ^ (n + 1) +
            ∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n - k) := by
              have hA : ‖w ^ (n + 1)‖ < (4 : ℝ) ^ (n + 1) := by
                rw [norm_pow]
                exact pow_lt_pow_left₀ hlt (norm_nonneg w) (by omega)
              have hB : ‖∑ k ∈ Finset.range n,
                  ((aR (k + 1) - 4 * aR k : ℝ) : ℂ) * w ^ (n - k)‖ ≤
                  ∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n - k) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [norm_mul, complex_norm_real,
                  abs_of_nonneg (aR_diff4_nonneg k), norm_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hlt) _) (aR_diff4_nonneg k)
              linarith
        _ = 4 * aR n := htel
    exact lt_irrefl _ hbound
  · have hnorm4 : ‖w‖ = 4 := le_antisymm hle (not_lt.mp hlt)
    have hne4 : w ≠ (4 : ℂ) := fun h => FC_pos_on_pos_real n 4 (by norm_num) (by simpa [h] using hw)
    have hcb1 : Nat.centralBinom 1 = 2 := by decide
    have hcb2 : Nat.centralBinom 2 = 6 := by decide
    have hcb3 : Nat.centralBinom 3 = 20 := by decide
    have hdiff1 : 0 < aR 2 - 4 * aR 1 := by
      norm_num [aR, hcb1, hcb2]
    have hdiff2 : 0 < aR 3 - 4 * aR 2 := by
      norm_num [aR, hcb2, hcb3]
    have hdiff0 : aR 1 - 4 * aR 0 = 0 := by
      norm_num [aR, Nat.centralBinom, hcb1]
    have hsplit : ∑ k ∈ Finset.range n, ((aR (k + 1) - 4 * aR k : ℝ) : ℂ) * w ^ (n - k) =
        (((aR 2 - 4 * aR 1 : ℝ) : ℂ) * w + ((aR 3 - 4 * aR 2 : ℝ) : ℂ)) * w ^ (n - 2) +
        ∑ k ∈ Finset.range (n - 3),
          ((aR (k + 4) - 4 * aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 3)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [hdiff0, Complex.ofReal_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      have h1 : m + 3 - 1 = (m + 1) + 1 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      rw [h1, h2, pow_succ']
      ring
    have hsplitR : ∑ k ∈ Finset.range n, (aR (k + 1) - 4 * aR k) * (4 : ℝ) ^ (n - k) =
        ((aR 2 - 4 * aR 1) * 4 + (aR 3 - 4 * aR 2)) * (4 : ℝ) ^ (n - 2) +
        ∑ k ∈ Finset.range (n - 3),
          (aR (k + 4) - 4 * aR (k + 3)) * (4 : ℝ) ^ (n - (k + 3)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [hdiff0, zero_mul, add_zero, Nat.add_sub_cancel]
      have h1 : m + 3 - 1 = (m + 1) + 1 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      rw [h1, h2, pow_succ']
      ring
    have hlin_lt := norm_lin_lt_of_ne_pos hdiff1 hdiff2 hnorm4 hne4
    have hmain : 4 * aR n < 4 * aR n := by
      calc 4 * aR n = ‖((4 * aR n : ℝ) : ℂ)‖ := by
            rw [complex_norm_real, abs_of_pos (by linarith [aR_pos n])]
        _ ≤ ‖w ^ (n + 1)‖ +
            ‖(((aR 2 - 4 * aR 1 : ℝ) : ℂ) * w + ((aR 3 - 4 * aR 2 : ℝ) : ℂ)) * w ^ (n - 2)‖ +
            ‖∑ k ∈ Finset.range (n - 3),
              ((aR (k + 4) - 4 * aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 3))‖ := by
              rw [h4_eq, hsplit]
              refine (norm_add_le _ _).trans ?_
              have := norm_add_le
                ((((aR 2 - 4 * aR 1 : ℝ) : ℂ) * w + ((aR 3 - 4 * aR 2 : ℝ) : ℂ)) * w ^ (n - 2))
                (∑ k ∈ Finset.range (n - 3),
                  ((aR (k + 4) - 4 * aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 3)))
              linarith
        _ < (4 : ℝ) ^ (n + 1) +
            ((aR 2 - 4 * aR 1) * 4 + (aR 3 - 4 * aR 2)) * (4 : ℝ) ^ (n - 2) +
            ∑ k ∈ Finset.range (n - 3),
              (aR (k + 4) - 4 * aR (k + 3)) * (4 : ℝ) ^ (n - (k + 3)) := by
              have hA : ‖w ^ (n + 1)‖ = (4 : ℝ) ^ (n + 1) := by rw [norm_pow, hnorm4]
              have hB : ‖(((aR 2 - 4 * aR 1 : ℝ) : ℂ) * w + ((aR 3 - 4 * aR 2 : ℝ) : ℂ)) *
                  w ^ (n - 2)‖ <
                  ((aR 2 - 4 * aR 1) * 4 + (aR 3 - 4 * aR 2)) * (4 : ℝ) ^ (n - 2) := by
                rw [norm_mul, norm_pow, hnorm4]
                exact mul_lt_mul_of_pos_right hlin_lt (by positivity)
              have hC : ‖∑ k ∈ Finset.range (n - 3),
                  ((aR (k + 4) - 4 * aR (k + 3) : ℝ) : ℂ) * w ^ (n - (k + 3))‖ ≤
                  ∑ k ∈ Finset.range (n - 3),
                    (aR (k + 4) - 4 * aR (k + 3)) * (4 : ℝ) ^ (n - (k + 3)) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [norm_mul, complex_norm_real,
                  abs_of_nonneg (aR_diff4_nonneg (k + 3)), norm_pow, hnorm4]
              linarith
        _ = 4 * aR n := by rw [add_assoc, ← hsplitR, htel]
    exact lt_irrefl _ hmain

private def isNotSq : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => (k * k != d) && isNotSq k d

private lemma isNotSq_of_forall :
    ∀ (k d : ℕ), (∀ r : ℕ, r * r ≠ d) → isNotSq k d = true := by
  intro k d h
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [isNotSq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨h k, ih⟩

private def rootsInAnnulus (b c : ℤ) : Bool :=
  let ca := c.natAbs
  let ba := b.natAbs
  if 0 < c then
    if ba * ba < 4 * ca then true
    else
      let d := ba * ba - 4 * ca
      isNotSq 45 d && decide (8 < ba ∧ 4 * ba < ca + 16 ∧ 16 * ba < 256 + ca)
  else
    let d := ba * ba + 4 * ca
    isNotSq 45 d && decide (4 * ba + 16 < ca ∧ 16 * ba + ca < 256)

private lemma rootsInAnnulus_of_eval (n : ℕ) (hn : 3 ≤ n) (b c : ℤ)
    (hc_ne : c ≠ 0) (hnsq : ∀ s : ℤ, b ^ 2 - 4 * c ≠ s ^ 2)
    (eval_root : ∀ w : ℂ, w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0 → FC n w = 0) :
    rootsInAnnulus b c = true := by
  unfold rootsInAnnulus
  dsimp only
  by_cases hcpos : 0 < c
  · rw [if_pos hcpos]
    by_cases hlt : b.natAbs * b.natAbs < 4 * c.natAbs
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      rw [Bool.and_eq_true, decide_eq_true_eq]
      have hce : (c.natAbs : ℤ) = c := by omega
      have hbe : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
      have hd_cast : ((b.natAbs * b.natAbs - 4 * c.natAbs : ℕ) : ℤ) = b ^ 2 - 4 * c := by
        have hge : 4 * c.natAbs ≤ b.natAbs * b.natAbs := Nat.le_of_not_lt hlt
        rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_mul]
        have : (b.natAbs : ℤ) * (b.natAbs : ℤ) = b ^ 2 := by rw [← sq, hbe]
        omega
      have hnsq_d : isNotSq 45 (b.natAbs * b.natAbs - 4 * c.natAbs) = true := by
        refine isNotSq_of_forall 45 _ fun r hr => ?_
        have h1 : b ^ 2 - 4 * c = (r : ℤ) ^ 2 := by
          rw [← hd_cast, ← hr]; push_cast; ring
        exact hnsq _ h1
      have hdisc_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 4 * (c : ℝ) := by
        have : (0 : ℤ) ≤ b ^ 2 - 4 * c := by rw [← hd_cast]; positivity
        exact_mod_cast this
      set s : ℝ := Real.sqrt ((b : ℝ) ^ 2 - 4 * (c : ℝ))
      have hs2 : s ^ 2 = (b : ℝ) ^ 2 - 4 * (c : ℝ) := Real.sq_sqrt hdisc_nn
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      set r1 : ℝ := (-(b : ℝ) + s) / 2
      set r2 : ℝ := (-(b : ℝ) - s) / 2
      have hr1_root : ((r1 : ℂ) ^ 2 + (b : ℂ) * (r1 : ℂ) + (c : ℂ)) = 0 := by
        have h : r1 ^ 2 + (b : ℝ) * r1 + (c : ℝ) = 0 := by dsimp only [r1]; linear_combination hs2 / 4
        exact_mod_cast h
      have hr2_root : ((r2 : ℂ) ^ 2 + (b : ℂ) * (r2 : ℂ) + (c : ℂ)) = 0 := by
        have h : r2 ^ 2 + (b : ℝ) * r2 + (c : ℝ) = 0 := by dsimp only [r2]; linear_combination hs2 / 4
        exact_mod_cast h
      have hr1_gt : 4 < |r1| := by
        simpa [complex_norm_real] using root_norm_gt_4 n hn (r1 : ℂ) (eval_root _ hr1_root)
      have hr1_lt : |r1| < 16 := by
        simpa [complex_norm_real] using root_norm_lt_16 n hn (r1 : ℂ) (eval_root _ hr1_root)
      have hr2_gt : 4 < |r2| := by
        simpa [complex_norm_real] using root_norm_gt_4 n hn (r2 : ℂ) (eval_root _ hr2_root)
      have hr2_lt : |r2| < 16 := by
        simpa [complex_norm_real] using root_norm_lt_16 n hn (r2 : ℂ) (eval_root _ hr2_root)
      have hbaR : (b.natAbs : ℝ) = |(b : ℝ)| := natAbs_cast_real b
      have hcaR : (c.natAbs : ℝ) = (c : ℝ) := by
        have h1 : ((c.natAbs : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hce
        simpa using h1
      have hs_lt_ba : s < (b.natAbs : ℝ) := by
        have h1 : s ^ 2 < (b.natAbs : ℝ) ^ 2 := by
          rw [hs2, hbaR, sq_abs]
          have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
          linarith
        nlinarith only [h1, hs_nn, show (0 : ℝ) ≤ (b.natAbs : ℝ) by positivity]
      have hmax_lt : ((b.natAbs : ℝ) + s) / 2 < 16 := by
        by_cases hb0 : (0 : ℝ) ≤ (b : ℝ)
        · have hbe' : (b.natAbs : ℝ) = (b : ℝ) := by rw [hbaR, abs_of_nonneg hb0]
          have hr2eq : |r2| = ((b : ℝ) + s) / 2 := by
            rw [abs_of_neg (by dsimp only [r2]; linarith only [hb0, hs_nn, hs_lt_ba, hbe'])]; dsimp only [r2]; ring
          linarith only [hr2_lt, hr2eq, hbe']
        · push_neg at hb0
          have hbe' : (b.natAbs : ℝ) = -(b : ℝ) := by rw [hbaR, abs_of_neg hb0]
          have hr1eq : |r1| = (-(b : ℝ) + s) / 2 := by
            rw [abs_of_pos (by dsimp only [r1]; linarith only [hb0, hs_nn])]
          linarith only [hr1_lt, hr1eq, hbe']
      have hmin_gt : 4 < ((b.natAbs : ℝ) - s) / 2 := by
        by_cases hb0 : (0 : ℝ) ≤ (b : ℝ)
        · have hbe' : (b.natAbs : ℝ) = (b : ℝ) := by rw [hbaR, abs_of_nonneg hb0]
          have hr1eq : |r1| = ((b : ℝ) - s) / 2 := by
            rw [abs_of_neg (by dsimp only [r1]; linarith only [hs_lt_ba, hbe'])]; dsimp only [r1]; ring
          linarith only [hr1_gt, hr1eq, hbe']
        · push_neg at hb0
          have hbe' : (b.natAbs : ℝ) = -(b : ℝ) := by rw [hbaR, abs_of_neg hb0]
          have hr2eq : |r2| = (-(b : ℝ) - s) / 2 := by
            rw [abs_of_pos (by dsimp only [r2]; linarith only [hs_lt_ba, hbe'])]
          linarith only [hr2_gt, hr2eq, hbe']
      have hba_gt8R : (8 : ℝ) < (b.natAbs : ℝ) := by linarith only [hmin_gt, hs_nn]
      have hba_sq : (b.natAbs : ℝ) ^ 2 = (b : ℝ) ^ 2 := by rw [hbaR, sq_abs]
      have h4baR : 4 * (b.natAbs : ℝ) < (c.natAbs : ℝ) + 16 := by
        have hsq1 : s ^ 2 < ((b.natAbs : ℝ) - 8) ^ 2 := by nlinarith only [hmin_gt, hs_nn, hba_gt8R]
        nlinarith only [hsq1, hs2, hba_sq, hcaR]
      have h16baR : 16 * (b.natAbs : ℝ) < 256 + (c.natAbs : ℝ) := by
        have hba_lt32 : (b.natAbs : ℝ) < 32 := by linarith only [hmax_lt, hs_nn]
        have hsq2 : s ^ 2 < (32 - (b.natAbs : ℝ)) ^ 2 := by nlinarith only [hmax_lt, hs_nn, hba_lt32]
        nlinarith only [hsq2, hs2, hba_sq, hcaR]
      refine ⟨hnsq_d, ?_, ?_, ?_⟩
      · exact_mod_cast hba_gt8R
      · exact_mod_cast h4baR
      · exact_mod_cast h16baR
  · rw [if_neg hcpos, Bool.and_eq_true, decide_eq_true_eq]
    have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc_ne
    have hce : (c.natAbs : ℤ) = -c := by omega
    have hbe : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
    have hd_cast : ((b.natAbs * b.natAbs + 4 * c.natAbs : ℕ) : ℤ) = b ^ 2 - 4 * c := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq, hbe, hce]
      ring
    have hnsq_d : isNotSq 45 (b.natAbs * b.natAbs + 4 * c.natAbs) = true := by
      refine isNotSq_of_forall 45 _ fun r hr => ?_
      have h1 : b ^ 2 - 4 * c = (r : ℤ) ^ 2 := by
        rw [← hd_cast, ← hr]; push_cast; ring
      exact hnsq _ h1
    have hdisc_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 4 * (c : ℝ) := by
      have : (0 : ℤ) ≤ b ^ 2 - 4 * c := by rw [← hd_cast]; positivity
      exact_mod_cast this
    set s : ℝ := Real.sqrt ((b : ℝ) ^ 2 - 4 * (c : ℝ))
    have hs2 : s ^ 2 = (b : ℝ) ^ 2 - 4 * (c : ℝ) := Real.sq_sqrt hdisc_nn
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    set r1 : ℝ := (-(b : ℝ) + s) / 2
    set r2 : ℝ := (-(b : ℝ) - s) / 2
    have hr1_root : ((r1 : ℂ) ^ 2 + (b : ℂ) * (r1 : ℂ) + (c : ℂ)) = 0 := by
      have h : r1 ^ 2 + (b : ℝ) * r1 + (c : ℝ) = 0 := by dsimp only [r1]; linear_combination hs2 / 4
      exact_mod_cast h
    have hr2_root : ((r2 : ℂ) ^ 2 + (b : ℂ) * (r2 : ℂ) + (c : ℂ)) = 0 := by
      have h : r2 ^ 2 + (b : ℝ) * r2 + (c : ℝ) = 0 := by dsimp only [r2]; linear_combination hs2 / 4
      exact_mod_cast h
    have hr1_gt : 4 < |r1| := by
      simpa [complex_norm_real] using root_norm_gt_4 n hn (r1 : ℂ) (eval_root _ hr1_root)
    have hr1_lt : |r1| < 16 := by
      simpa [complex_norm_real] using root_norm_lt_16 n hn (r1 : ℂ) (eval_root _ hr1_root)
    have hr2_gt : 4 < |r2| := by
      simpa [complex_norm_real] using root_norm_gt_4 n hn (r2 : ℂ) (eval_root _ hr2_root)
    have hr2_lt : |r2| < 16 := by
      simpa [complex_norm_real] using root_norm_lt_16 n hn (r2 : ℂ) (eval_root _ hr2_root)
    have hbaR : (b.natAbs : ℝ) = |(b : ℝ)| := natAbs_cast_real b
    have hcaR : (c.natAbs : ℝ) = -(c : ℝ) := by
      have h1 : ((c.natAbs : ℤ) : ℝ) = ((-c : ℤ) : ℝ) := by exact_mod_cast hce
      simpa using h1
    have hs_gt_ba : (b.natAbs : ℝ) < s := by
      have h1 : (b.natAbs : ℝ) ^ 2 < s ^ 2 := by
        rw [hs2, hbaR, sq_abs]
        have : (c : ℝ) < 0 := by exact_mod_cast hcneg
        linarith only [this]
      nlinarith only [h1, hs_nn, show (0 : ℝ) ≤ (b.natAbs : ℝ) by positivity]
    have hmax_lt : ((b.natAbs : ℝ) + s) / 2 < 16 := by
      by_cases hb0 : (0 : ℝ) ≤ (b : ℝ)
      · have hbe' : (b.natAbs : ℝ) = (b : ℝ) := by rw [hbaR, abs_of_nonneg hb0]
        have hr2eq : |r2| = ((b : ℝ) + s) / 2 := by
          rw [abs_of_neg (by dsimp only [r2]; linarith only [hb0, hs_gt_ba, hbe'])]; dsimp only [r2]; ring
        linarith only [hr2_lt, hr2eq, hbe']
      · push_neg at hb0
        have hbe' : (b.natAbs : ℝ) = -(b : ℝ) := by rw [hbaR, abs_of_neg hb0]
        have hr1eq : |r1| = (-(b : ℝ) + s) / 2 := by
          rw [abs_of_pos (by dsimp only [r1]; linarith only [hb0, hs_nn])]
        linarith only [hr1_lt, hr1eq, hbe']
    have hmin_gt : 4 < (s - (b.natAbs : ℝ)) / 2 := by
      by_cases hb0 : (0 : ℝ) ≤ (b : ℝ)
      · have hbe' : (b.natAbs : ℝ) = (b : ℝ) := by rw [hbaR, abs_of_nonneg hb0]
        have hr1eq : |r1| = (s - (b : ℝ)) / 2 := by
          rw [abs_of_pos (by dsimp only [r1]; linarith only [hs_gt_ba, hbe'])]; dsimp only [r1]; ring
        linarith only [hr1_gt, hr1eq, hbe']
      · push_neg at hb0
        have hbe' : (b.natAbs : ℝ) = -(b : ℝ) := by rw [hbaR, abs_of_neg hb0]
        have hr2eq : |r2| = (s + (b : ℝ)) / 2 := by
          rw [abs_of_neg (by dsimp only [r2]; linarith only [hs_gt_ba, hbe'])]; dsimp only [r2]; ring
        linarith only [hr2_gt, hr2eq, hbe']
    have hba_sq : (b.natAbs : ℝ) ^ 2 = (b : ℝ) ^ 2 := by rw [hbaR, sq_abs]
    have h4baR : 4 * (b.natAbs : ℝ) + 16 < (c.natAbs : ℝ) := by
      have hba_nn : (0 : ℝ) ≤ (b.natAbs : ℝ) := Nat.cast_nonneg _
      have hsq1 : ((b.natAbs : ℝ) + 8) ^ 2 < s ^ 2 := by nlinarith only [hmin_gt, hs_nn, hba_nn]
      nlinarith only [hsq1, hs2, hba_sq, hcaR]
    have h16baR : 16 * (b.natAbs : ℝ) + (c.natAbs : ℝ) < 256 := by
      have hba_lt32 : (b.natAbs : ℝ) < 32 := by linarith only [hmax_lt, hs_nn]
      have hsq2 : s ^ 2 < (32 - (b.natAbs : ℝ)) ^ 2 := by nlinarith only [hmax_lt, hs_nn, hba_lt32]
      nlinarith only [hsq2, hs2, hba_sq, hcaR]
    refine ⟨hnsq_d, ?_, ?_⟩
    · exact_mod_cast h4baR
    · exact_mod_cast h16baR

private lemma quadratic_roots_bounds (n : ℕ) (hn : 3 ≤ n) (b c : ℤ) (B : ℤ[X])
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hb2 : (2 : ℤ) ∣ b) (hc2 : (2 : ℤ) ∣ c) (hc_ne : c ≠ 0)
    (hnsq : ∀ s : ℤ, b ^ 2 - 4 * c ≠ s ^ 2) :
    18 ≤ c.natAbs ∧ c.natAbs ≤ 254 ∧ b.natAbs ≤ 30 ∧
    rootsInAnnulus b c = true ∧
    ∃ w : ℂ, FC n w = 0 ∧ 0 < ‖w‖ ∧ ‖w‖ ^ 2 ≤ (c.natAbs : ℝ) := by
  have eval_root : ∀ w : ℂ, w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0 → FC n w = 0 := by
    intro w hw
    rw [← FC_eval_eq, hAB, Polynomial.map_mul, eval_mul]
    have hA : ((X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom ℂ)).eval w = 0 := by
      simp [hw]
    rw [hA, zero_mul]
  have exists_pair : ∃ w1 w2 : ℂ,
      w1 ^ 2 + (b : ℂ) * w1 + (c : ℂ) = 0 ∧
      w2 ^ 2 + (b : ℂ) * w2 + (c : ℂ) = 0 ∧
      w1 + w2 = -(b : ℂ) ∧ w1 * w2 = (c : ℂ) := by
    by_cases hdisc : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 4 * (c : ℝ)
    · set s : ℝ := Real.sqrt ((b : ℝ) ^ 2 - 4 * (c : ℝ))
      have hs2 : s ^ 2 = (b : ℝ) ^ 2 - 4 * (c : ℝ) := Real.sq_sqrt hdisc
      refine ⟨(((-(b : ℝ) + s) / 2 : ℝ) : ℂ), (((-(b : ℝ) - s) / 2 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
      · have h1 : ((-(b : ℝ) + s) / 2) ^ 2 + (b : ℝ) * ((-(b : ℝ) + s) / 2) + (c : ℝ) = 0 := by
          linear_combination hs2 / 4
        exact_mod_cast h1
      · have h2 : ((-(b : ℝ) - s) / 2) ^ 2 + (b : ℝ) * ((-(b : ℝ) - s) / 2) + (c : ℝ) = 0 := by
          linear_combination hs2 / 4
        exact_mod_cast h2
      · have h3 : (-(b : ℝ) + s) / 2 + (-(b : ℝ) - s) / 2 = -(b : ℝ) := by ring
        exact_mod_cast h3
      · have h4 : ((-(b : ℝ) + s) / 2) * ((-(b : ℝ) - s) / 2) = (c : ℝ) := by
          linear_combination -hs2 / 4
        exact_mod_cast h4
    · push_neg at hdisc
      set s : ℝ := Real.sqrt (4 * (c : ℝ) - (b : ℝ) ^ 2)
      have hs2 : s ^ 2 = 4 * (c : ℝ) - (b : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      let w1 : ℂ := ⟨-(b : ℝ) / 2, s / 2⟩
      let w2 : ℂ := ⟨-(b : ℝ) / 2, -s / 2⟩
      refine ⟨w1, w2, ?_, ?_, ?_, ?_⟩
      · apply Complex.ext <;> simp [w1, sq] <;> nlinarith only [hs2]
      · apply Complex.ext <;> simp [w2, sq] <;> nlinarith only [hs2]
      · apply Complex.ext <;> simp [w1, w2] <;> ring
      · apply Complex.ext <;> simp [w1, w2] <;> nlinarith only [hs2]
  obtain ⟨w1, w2, hw1, hw2, hsum, hprod⟩ := exists_pair
  have hF1 := eval_root w1 hw1
  have hF2 := eval_root w2 hw2
  have h1_gt := root_norm_gt_4 n hn w1 hF1
  have h1_lt := root_norm_lt_16 n hn w1 hF1
  have h2_gt := root_norm_gt_4 n hn w2 hF2
  have h2_lt := root_norm_lt_16 n hn w2 hF2
  have hprod_norm : ‖w1‖ * ‖w2‖ = (c.natAbs : ℝ) := by
    have h := congrArg norm hprod
    rw [norm_mul, complex_norm_int] at h
    exact h
  have hsum_norm : (b.natAbs : ℝ) ≤ ‖w1‖ + ‖w2‖ := by
    have h := congrArg norm hsum
    rw [norm_neg, complex_norm_int] at h
    have htr := norm_add_le w1 w2
    linarith only [h, htr]
  have hca_gt : 16 < (c.natAbs : ℝ) := by nlinarith only [hprod_norm, h1_gt, h2_gt]
  have hca_lt : (c.natAbs : ℝ) < 256 := by nlinarith only [hprod_norm, h1_lt, h2_lt, h1_gt, h2_gt]
  have hba_lt : (b.natAbs : ℝ) < 32 := by linarith only [hsum_norm, h1_lt, h2_lt]
  have hca_gtN : 16 < c.natAbs := by exact_mod_cast hca_gt
  have hca_ltN : c.natAbs < 256 := by exact_mod_cast hca_lt
  have hba_ltN : b.natAbs < 32 := by exact_mod_cast hba_lt
  have hca_even : 2 ∣ c.natAbs := nat_dvd_natAbs_of_int_dvd hc2
  have hba_even : 2 ∣ b.natAbs := nat_dvd_natAbs_of_int_dvd hb2
  have hca_lo : 18 ≤ c.natAbs := by omega
  have hca_hi : c.natAbs ≤ 254 := by omega
  have hba_hi : b.natAbs ≤ 30 := by omega
  have hsmall : ∃ w : ℂ, FC n w = 0 ∧ 0 < ‖w‖ ∧ ‖w‖ ^ 2 ≤ (c.natAbs : ℝ) := by
    by_cases hle : ‖w1‖ ≤ ‖w2‖
    · exact ⟨w1, hF1, by linarith only [h1_gt], by nlinarith only [hprod_norm, hle, h1_gt]⟩
    · exact ⟨w2, hF2, by linarith only [h2_gt], by nlinarith only [hprod_norm, hle, h2_gt]⟩
  have hann : rootsInAnnulus b c = true :=
    rootsInAnnulus_of_eval n hn b c hc_ne hnsq eval_root
  exact ⟨hca_lo, hca_hi, hba_hi, hann, hsmall⟩

private def fpStep (Wnum Wden k u : ℕ) : ℕ :=
  let n := k + 1
  let num := ((2 * n) * (2 * n) * u + 1000000 * (4 * n - 1)) * Wden
  let den := (2 * n - 1) * (2 * n - 1) * Wnum
  (num + den - 1) / den

private def fpRunFrom (Wnum Wden : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, u, 0 => u
  | start, u, steps + 1 => fpRunFrom Wnum Wden (start + 1) (fpStep Wnum Wden start u) steps

private lemma fpRunFrom_add (Wnum Wden : ℕ) :
    ∀ (s1 s2 start u : ℕ),
      fpRunFrom Wnum Wden start u (s1 + s2) =
        fpRunFrom Wnum Wden (start + s1) (fpRunFrom Wnum Wden start u s1) s2 := by
  intro s1
  induction s1 with
  | zero => intro s2 start u; simp [fpRunFrom]
  | succ s1 ih =>
    intro s2 start u
    rw [Nat.succ_add]
    simp only [fpRunFrom]
    rw [ih s2 (start + 1) (fpStep Wnum Wden start u)]
    congr 1; omega

private lemma fpRunFrom_succ_right (Wnum Wden : ℕ) (start u s : ℕ) :
    fpRunFrom Wnum Wden start u (s + 1) = fpStep Wnum Wden (start + s) (fpRunFrom Wnum Wden start u s) := by
  rw [fpRunFrom_add Wnum Wden s 1 start u]
  rfl

private def fpRun (Wnum Wden : ℕ) : ℕ → ℕ
  | 0 => (1000000 * Wden + Wnum - 1) / Wnum
  | k + 1 => fpStep Wnum Wden k (fpRun Wnum Wden k)

private lemma fpRun_eq_fpRunFrom (Wnum Wden : ℕ) (m : ℕ) :
    fpRun Wnum Wden m = fpRunFrom Wnum Wden 0 ((1000000 * Wden + Wnum - 1) / Wnum) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [fpRun]
    rw [ih, fpRunFrom_succ_right, Nat.zero_add]

private noncomputable def Tfun (W : ℝ) (m : ℕ) : ℝ :=
  (1 + ∑ k ∈ Finset.range m, ((16 * aR k - aR (k + 1)) / (16 : ℝ) ^ (k + 1)) * W ^ (k + 1)) /
    ((aR m / (16 : ℝ) ^ m) * W ^ (m + 1))

private lemma Tfun_ge_one_of_root (n : ℕ) (w : ℂ) (hw : FC n w = 0)
    (hw_pos : 0 < ‖w‖) (W0 : ℝ) (hW0_pos : 0 < W0) (hW0_le : W0 ≤ 16 / ‖w‖) :
    1 ≤ Tfun W0 n := by
  have hid := FC_mul_sub n w 16
  rw [hw, mul_zero] at hid
  have h16_eq : ((16 * aR n : ℝ) : ℂ) =
      w ^ (n + 1) - ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1) : ℝ) : ℂ) * w ^ (n - k) := by
    have hneg : ∑ k ∈ Finset.range n, ((aR (k + 1) - 16 * aR k : ℝ) : ℂ) * w ^ (n - k) =
        - ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1) : ℝ) : ℂ) * w ^ (n - k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hneg] at hid
    linear_combination hid
  have htri : 16 * aR n ≤
      ‖w‖ ^ (n + 1) + ∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k) := by
    have h1 : ‖((16 * aR n : ℝ) : ℂ)‖ = 16 * aR n := by
      rw [complex_norm_real, abs_of_pos (by linarith [aR_pos n])]
    rw [← h1, h16_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    refine add_le_add le_rfl ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, complex_norm_real, abs_of_pos (aR_diff16_pos k), norm_pow]
  set W : ℝ := 16 / ‖w‖
  have hW_pos : 0 < W := by positivity
  have h1_le_TW : 1 ≤ Tfun W n := by
    unfold Tfun
    have hden_pos : 0 < (aR n / (16 : ℝ) ^ n) * W ^ (n + 1) := by
      have := aR_pos n
      positivity
    rw [one_le_div hden_pos]
    have hscale : (aR n / (16 : ℝ) ^ n) * W ^ (n + 1) = 16 * aR n / ‖w‖ ^ (n + 1) := by
      dsimp only [W]
      rw [div_pow, pow_succ (16 : ℝ) n]
      field_simp
    rw [hscale]
    have hrhs : 1 + ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1)) / (16 : ℝ) ^ (k + 1)) * W ^ (k + 1) =
        (‖w‖ ^ (n + 1) + ∑ k ∈ Finset.range n, (16 * aR k - aR (k + 1)) * ‖w‖ ^ (n - k)) /
          ‖w‖ ^ (n + 1) := by
      rw [add_div, div_self (pow_ne_zero (n + 1) (ne_of_gt hw_pos)), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      dsimp only [W]
      rw [div_pow]
      have hpow : ‖w‖ ^ (n + 1) = ‖w‖ ^ (n - k) * ‖w‖ ^ (k + 1) := by
        rw [← pow_add, show n - k + (k + 1) = n + 1 by omega]
      rw [hpow]
      field_simp
    rw [hrhs]
    exact div_le_div_of_nonneg_right htri (by positivity)
  have hTW_le : Tfun W n ≤ Tfun W0 n := by
    unfold Tfun
    have han : 0 < aR n / (16 : ℝ) ^ n := by have := aR_pos n; positivity
    have hrew : ∀ U : ℝ, 0 < U →
        (1 + ∑ k ∈ Finset.range n, ((16 * aR k - aR (k + 1)) / (16 : ℝ) ^ (k + 1)) * U ^ (k + 1)) /
          ((aR n / (16 : ℝ) ^ n) * U ^ (n + 1)) =
        (U ^ (n + 1))⁻¹ / (aR n / (16 : ℝ) ^ n) +
          (∑ k ∈ Finset.range n,
            ((16 * aR k - aR (k + 1)) / (16 : ℝ) ^ (k + 1)) * (U ^ (n - k))⁻¹) /
            (aR n / (16 : ℝ) ^ n) := by
      intro U hU
      rw [mul_comm (aR n / (16 : ℝ) ^ n), ← div_div, add_div, add_div, one_div]
      congr 1
      rw [Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      have hpow : U ^ (n + 1) = U ^ (k + 1) * U ^ (n - k) := by
        rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
      rw [hpow]
      field_simp
    rw [hrew W hW_pos, hrew W0 hW0_pos]
    refine add_le_add
      (div_le_div_of_nonneg_right
        (inv_anti₀ (pow_pos hW0_pos _) (pow_le_pow_left₀ (le_of_lt hW0_pos) hW0_le _))
        (le_of_lt han))
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (le_of_lt han))
    have hdiff := aR_diff16_pos k
    have hcoeff : 0 ≤ (16 * aR k - aR (k + 1)) / (16 : ℝ) ^ (k + 1) := by positivity
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hW0_pos _) (pow_le_pow_left₀ (le_of_lt hW0_pos) hW0_le _)) hcoeff
  exact le_trans h1_le_TW hTW_le

private lemma Tfun_succ (W : ℝ) (hW : 0 < W) (m : ℕ) :
    Tfun W (m + 1) =
      (((2 * (m + 1) : ℕ) : ℝ) ^ 2 * Tfun W m + ((4 * (m + 1) - 1 : ℕ) : ℝ)) /
        (((2 * (m + 1) - 1 : ℕ) : ℝ) ^ 2 * W) := by
  unfold Tfun
  rw [Finset.sum_range_succ]
  have hrel := aR_succ_mul m
  have ha := aR_pos m
  have ha1 := aR_pos (m + 1)
  have hcast1 : ((2 * (m + 1) : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) := by push_cast; ring
  have hcast2 : ((2 * (m + 1) - 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  have hcast3 : ((4 * (m + 1) - 1 : ℕ) : ℝ) = 4 * (m : ℝ) + 3 := by
    have : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
    rw [this]; push_cast; ring
  rw [hcast1, hcast2, hcast3]
  have hrel' : (2 * ((m : ℝ) + 1)) ^ 2 * aR (m + 1) = 16 * (2 * (m : ℝ) + 1) ^ 2 * aR m := by
    linear_combination 4 * hrel
  have hrat : aR (m + 1) / (16 : ℝ) ^ (m + 1) =
      (2 * (m : ℝ) + 1) ^ 2 / (2 * ((m : ℝ) + 1)) ^ 2 * (aR m / (16 : ℝ) ^ m) := by
    rw [pow_succ (16 : ℝ) m]
    field_simp
    linear_combination hrel'
  have hdiff : (16 * aR m - aR (m + 1)) / (16 : ℝ) ^ (m + 1) =
      (4 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) ^ 2 * (aR m / (16 : ℝ) ^ m) := by
    rw [pow_succ (16 : ℝ) m]
    field_simp
    linear_combination -hrel'
  rw [hrat, hdiff, pow_succ W (m + 1)]
  have hpos1 : (0 : ℝ) < aR m / (16 : ℝ) ^ m := by positivity
  have hpos2 : (0 : ℝ) < (2 * (m : ℝ) + 1) := by positivity
  have hpos3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hpos4 : (0 : ℝ) < W ^ (m + 1) := pow_pos hW (m + 1)
  field_simp
  ring

private lemma Tfun_le_fpRun (Wnum Wden : ℕ) (hWn : 0 < Wnum) (hWd : 0 < Wden) (m : ℕ) :
    Tfun ((Wnum : ℝ) / (Wden : ℝ)) m ≤ (fpRun Wnum Wden m : ℝ) / 1000000 := by
  have hW : (0 : ℝ) < (Wnum : ℝ) / (Wden : ℝ) := by positivity
  induction m with
  | zero =>
    unfold Tfun fpRun
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, aR_zero, pow_zero, div_one,
      zero_add, pow_one, one_mul, one_div, inv_div]
    have hdiv : 1000000 * Wden ≤ ((1000000 * Wden + Wnum - 1) / Wnum) * Wnum := by
      have h := Nat.div_add_mod (1000000 * Wden + Wnum - 1) Wnum
      have hmod := Nat.mod_lt (1000000 * Wden + Wnum - 1) hWn
      rw [Nat.mul_comm] at h
      omega
    have hdivR : (1000000 : ℝ) * (Wden : ℝ) ≤
        (((1000000 * Wden + Wnum - 1) / Wnum : ℕ) : ℝ) * (Wnum : ℝ) := by
      exact_mod_cast hdiv
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  | succ m ih =>
    rw [Tfun_succ _ hW m]
    simp only [fpRun, fpStep]
    set u := fpRun Wnum Wden m
    set n := m + 1
    set num := ((2 * n) * (2 * n) * u + 1000000 * (4 * n - 1)) * Wden
    set den := (2 * n - 1) * (2 * n - 1) * Wnum
    have hden_pos : 0 < den := by
      dsimp only [den, n]
      have : 0 < 2 * (m + 1) - 1 := by omega
      positivity
    have hceil : num ≤ ((num + den - 1) / den) * den := by
      have h := Nat.div_add_mod (num + den - 1) den
      have hmod := Nat.mod_lt (num + den - 1) hden_pos
      rw [Nat.mul_comm] at h
      omega
    have hceilR : (num : ℝ) ≤ (((num + den - 1) / den : ℕ) : ℝ) * (den : ℝ) := by
      exact_mod_cast hceil
    have hnumR : (num : ℝ) =
        ((((2 * n : ℕ) : ℝ) ^ 2 * (u : ℝ) + 1000000 * ((4 * n - 1 : ℕ) : ℝ)) * (Wden : ℝ)) := by
      dsimp only [num]; push_cast; ring
    have hdenR : (den : ℝ) = ((2 * n - 1 : ℕ) : ℝ) ^ 2 * (Wnum : ℝ) := by
      dsimp only [den]; push_cast; ring
    have hstep : (((2 * n : ℕ) : ℝ) ^ 2 * Tfun ((Wnum : ℝ) / (Wden : ℝ)) m +
          ((4 * n - 1 : ℕ) : ℝ)) ≤
        (((2 * n : ℕ) : ℝ) ^ 2 * ((u : ℝ) / 1000000) + ((4 * n - 1 : ℕ) : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) le_rfl
    have hpos_den_real : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) ^ 2 * ((Wnum : ℝ) / (Wden : ℝ)) := by
      have : 0 < 2 * n - 1 := by omega
      positivity
    refine le_trans (div_le_div_of_nonneg_right hstep (le_of_lt hpos_den_real)) ?_
    rw [div_le_div_iff₀ hpos_den_real (by positivity)]
    have hWd_pos : (0 : ℝ) < (Wden : ℝ) := by positivity
    rw [hnumR, hdenR] at hceilR
    have hgoal : ((((2 * n : ℕ) : ℝ) ^ 2 * ((u : ℝ) / 1000000) + ((4 * n - 1 : ℕ) : ℝ)) * 1000000) * (Wden : ℝ) ≤
        ((((num + den - 1) / den : ℕ) : ℝ) * (((2 * n - 1 : ℕ) : ℝ) ^ 2 * ((Wnum : ℝ) / (Wden : ℝ)))) * (Wden : ℝ) := by
      have hL : ((((2 * n : ℕ) : ℝ) ^ 2 * ((u : ℝ) / 1000000) + ((4 * n - 1 : ℕ) : ℝ)) * 1000000) * (Wden : ℝ) =
          ((((2 * n : ℕ) : ℝ) ^ 2 * (u : ℝ) + 1000000 * ((4 * n - 1 : ℕ) : ℝ)) * (Wden : ℝ)) := by ring
      have hR : ((((num + den - 1) / den : ℕ) : ℝ) * (((2 * n - 1 : ℕ) : ℝ) ^ 2 * ((Wnum : ℝ) / (Wden : ℝ)))) * (Wden : ℝ) =
          (((num + den - 1) / den : ℕ) : ℝ) * (((2 * n - 1 : ℕ) : ℝ) ^ 2 * (Wnum : ℝ)) := by
        field_simp
      rw [hL, hR]
      exact hceilR
    exact le_of_mul_le_mul_right hgoal hWd_pos

private lemma Tfun_lt_one_ge (Wnum Wden N0 : ℕ) (hWn : 0 < Wnum) (hWd : 0 < Wden)
    (hfp : fpRun Wnum Wden N0 < 1000000)
    (hmono : 2 * (2 * N0 + 2) ^ 2 * Wden ≤ (2 * N0 + 1) ^ 2 * (Wnum + Wden)) :
    ∀ n ≥ N0, Tfun ((Wnum : ℝ) / (Wden : ℝ)) n < 1 := by
  have hW : (0 : ℝ) < (Wnum : ℝ) / (Wden : ℝ) := by positivity
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 := Tfun_le_fpRun Wnum Wden hWn hWd N0
    have h2 : (fpRun Wnum Wden N0 : ℝ) < 1000000 := by exact_mod_cast hfp
    linarith
  | succ m hm ih =>
    rw [Tfun_succ _ hW m]
    have hden_pos : (0 : ℝ) < ((2 * (m + 1) - 1 : ℕ) : ℝ) ^ 2 * ((Wnum : ℝ) / (Wden : ℝ)) := by
      have : 0 < 2 * (m + 1) - 1 := by omega
      positivity
    rw [div_lt_one hden_pos]
    have hcast1 : ((2 * (m + 1) : ℕ) : ℝ) = (2 * (m : ℝ) + 2) := by push_cast; ring
    have hcast2 : ((2 * (m + 1) - 1 : ℕ) : ℝ) = (2 * (m : ℝ) + 1) := by
      have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [this]; push_cast; ring
    have hcast3 : ((4 * (m + 1) - 1 : ℕ) : ℝ) = (4 * (m : ℝ) + 3) := by
      have : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
      rw [this]; push_cast; ring
    rw [hcast1, hcast2, hcast3]
    have hratio : 2 * (2 * m + 2) ^ 2 * Wden ≤ (2 * m + 1) ^ 2 * (Wnum + Wden) := by
      have hcross : (2 * N0 + 1) * (2 * m + 2) ≤ (2 * m + 1) * (2 * N0 + 2) := by nlinarith
      have hsq : (2 * N0 + 1) ^ 2 * (2 * m + 2) ^ 2 ≤ (2 * m + 1) ^ 2 * (2 * N0 + 2) ^ 2 := by
        have h0 := Nat.pow_le_pow_left hcross 2
        rwa [mul_pow, mul_pow] at h0
      have h1 : (2 * N0 + 1) ^ 2 * (2 * (2 * m + 2) ^ 2 * Wden) ≤
          (2 * m + 1) ^ 2 * (2 * (2 * N0 + 2) ^ 2 * Wden) := by
        have hmul := Nat.mul_le_mul_right (2 * Wden) hsq
        calc (2 * N0 + 1) ^ 2 * (2 * (2 * m + 2) ^ 2 * Wden)
            = (2 * N0 + 1) ^ 2 * (2 * m + 2) ^ 2 * (2 * Wden) := by ring
          _ ≤ (2 * m + 1) ^ 2 * (2 * N0 + 2) ^ 2 * (2 * Wden) := hmul
          _ = (2 * m + 1) ^ 2 * (2 * (2 * N0 + 2) ^ 2 * Wden) := by ring
      have h2 : (2 * m + 1) ^ 2 * (2 * (2 * N0 + 2) ^ 2 * Wden) ≤
          (2 * m + 1) ^ 2 * ((2 * N0 + 1) ^ 2 * (Wnum + Wden)) := Nat.mul_le_mul_left _ hmono
      have h3 : (2 * N0 + 1) ^ 2 * (2 * (2 * m + 2) ^ 2 * Wden) ≤
          (2 * N0 + 1) ^ 2 * ((2 * m + 1) ^ 2 * (Wnum + Wden)) := by
        calc _ ≤ _ := le_trans h1 h2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    have hratioR : 2 * (2 * (m : ℝ) + 2) ^ 2 * (Wden : ℝ) ≤
        (2 * (m : ℝ) + 1) ^ 2 * ((Wnum : ℝ) + (Wden : ℝ)) := by exact_mod_cast hratio
    have hlt1 : (2 * (m : ℝ) + 2) ^ 2 * Tfun ((Wnum : ℝ) / (Wden : ℝ)) m + (4 * (m : ℝ) + 3) <
        (2 * (m : ℝ) + 2) ^ 2 * 1 + (4 * (m : ℝ) + 3) := by
      have : (0 : ℝ) < (2 * (m : ℝ) + 2) ^ 2 := by positivity
      nlinarith
    have hWd_pos : (0 : ℝ) < (Wden : ℝ) := by positivity
    have hle2 : (2 * (m : ℝ) + 2) ^ 2 * 1 + (4 * (m : ℝ) + 3) ≤
        (2 * (m : ℝ) + 1) ^ 2 * ((Wnum : ℝ) / (Wden : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hWd_pos]
      nlinarith [hratioR]
    linarith

private lemma bucket_cutoff_of_check {n ca c_max Wnum Wden N0 : ℕ}
    (hca : ca ≤ c_max) (hWn : 0 < Wnum) (hWd : 0 < Wden)
    (hsq : c_max * Wnum ^ 2 ≤ 256 * Wden ^ 2)
    (hfp : fpRun Wnum Wden N0 < 1000000)
    (hmono : 2 * (2 * N0 + 2) ^ 2 * Wden ≤ (2 * N0 + 1) ^ 2 * (Wnum + Wden))
    (w : ℂ) (hw : FC n w = 0) (hw_pos : 0 < ‖w‖) (hw_sq : ‖w‖ ^ 2 ≤ (ca : ℝ)) :
    n < N0 := by
  have hW_le : (Wnum : ℝ) / (Wden : ℝ) ≤ 16 / ‖w‖ := by
    rw [div_le_div_iff₀ (by positivity) hw_pos]
    have h1 : (ca : ℝ) * (Wnum : ℝ) ^ 2 ≤ 256 * (Wden : ℝ) ^ 2 := by
      have hle : ca * Wnum ^ 2 ≤ 256 * Wden ^ 2 := le_trans (Nat.mul_le_mul_right _ hca) hsq
      exact_mod_cast hle
    have h2 : ((Wnum : ℝ) * ‖w‖) ^ 2 ≤ (16 * (Wden : ℝ)) ^ 2 := by
      have : (Wnum : ℝ) ^ 2 * ‖w‖ ^ 2 ≤ (Wnum : ℝ) ^ 2 * (ca : ℝ) :=
        mul_le_mul_of_nonneg_left hw_sq (by positivity)
      rw [mul_pow, mul_pow]
      nlinarith [h1, this]
    nlinarith [show (0 : ℝ) ≤ (Wnum : ℝ) * ‖w‖ by positivity,
      show (0 : ℝ) ≤ 16 * (Wden : ℝ) by positivity]
  have hge := Tfun_ge_one_of_root n w hw hw_pos ((Wnum : ℝ) / (Wden : ℝ)) (by positivity) hW_le
  by_contra hnot
  have hlt := Tfun_lt_one_ge Wnum Wden N0 hWn hWd hfp hmono n (not_lt.mp hnot)
  linarith

private def bucketN0 (ca : ℕ) : ℕ :=
  if ca ≤ 64 then 6
  else if ca ≤ 100 then 10
  else if ca ≤ 144 then 18
  else if ca ≤ 180 then 32
  else if ca ≤ 200 then 49
  else if ca ≤ 220 then 87
  else if ca ≤ 232 then 144
  else if ca ≤ 240 then 233
  else if ca ≤ 244 then 327
  else if ca ≤ 248 then 522
  else if ca ≤ 250 then 727
  else if ca ≤ 252 then 1151
  else 2508

private def checkOneBucket (c_max Wnum Wden N0 : ℕ) : Bool :=
  decide (0 < Wnum ∧ 0 < Wden ∧ c_max * Wnum ^ 2 ≤ 256 * Wden ^ 2 ∧
    fpRun Wnum Wden N0 < 1000000 ∧
    2 * (2 * N0 + 2) ^ 2 * Wden ≤ (2 * N0 + 1) ^ 2 * (Wnum + Wden))

private lemma fpRunFrom_step {Wnum Wden start s1 s2 start2 ssum u u1 u2 : ℕ}
    (hst : start + s1 = start2) (hss : s1 + s2 = ssum)
    (h1 : fpRunFrom Wnum Wden start u s1 = u1)
    (h2 : fpRunFrom Wnum Wden start2 u1 s2 = u2) :
    fpRunFrom Wnum Wden start u ssum = u2 := by
  rw [← hss, fpRunFrom_add, hst, h1, h2]

private lemma bucket_1_ok : checkOneBucket 64 200000 100000 6 = true := by decide +kernel
private lemma bucket_2_ok : checkOneBucket 100 160000 100000 10 = true := by decide +kernel
private lemma bucket_3_ok : checkOneBucket 144 133333 100000 18 = true := by decide +kernel
private lemma bucket_4_ok : checkOneBucket 180 119256 100000 32 = true := by decide +kernel
private lemma bucket_5_ok : checkOneBucket 200 113137 100000 49 = true := by decide +kernel
private lemma b6_0 : fpRunFrom 107871 100000 0 927034 75 = 1878989 := by decide +kernel
private lemma b6_1 : fpRunFrom 107871 100000 75 1878989 12 = 976285 := by decide +kernel
private lemma bucket_6_ok : checkOneBucket 220 107871 100000 87 = true := by
  have hfp : fpRun 107871 100000 87 = 976285 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 107871 - 1) / 107871 = 927034 by decide]
    exact fpRunFrom_step rfl rfl (b6_0) b6_1
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b7_0 : fpRunFrom 105045 100000 0 951973 75 = 12187817 := by decide +kernel
private lemma b7_1 : fpRunFrom 105045 100000 75 12187817 69 = 966387 := by decide +kernel
private lemma bucket_7_ok : checkOneBucket 232 105045 100000 144 = true := by
  have hfp : fpRun 105045 100000 144 = 966387 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 105045 - 1) / 105045 = 951973 by decide]
    exact fpRunFrom_step rfl rfl (b7_0) b7_1
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b8_0 : fpRunFrom 103279 100000 0 968252 75 = 42459569 := by decide +kernel
private lemma b8_1 : fpRunFrom 103279 100000 75 42459569 75 = 7823769 := by decide +kernel
private lemma b8_2 : fpRunFrom 103279 100000 150 7823769 75 = 1201929 := by decide +kernel
private lemma b8_3 : fpRunFrom 103279 100000 225 1201929 8 = 992237 := by decide +kernel
private lemma bucket_8_ok : checkOneBucket 240 103279 100000 233 = true := by
  have hfp : fpRun 103279 100000 233 = 992237 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 103279 - 1) / 103279 = 968252 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b8_0) b8_1) b8_2) b8_3
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b9_0 : fpRunFrom 102429 100000 0 976287 75 = 78474305 := by decide +kernel
private lemma b9_1 : fpRunFrom 102429 100000 75 78474305 75 = 26274096 := by decide +kernel
private lemma b9_2 : fpRunFrom 102429 100000 150 26274096 75 = 6714553 := by decide +kernel
private lemma b9_3 : fpRunFrom 102429 100000 225 6714553 75 = 1619932 := by decide +kernel
private lemma b9_4 : fpRunFrom 102429 100000 300 1619932 27 = 988379 := by decide +kernel
private lemma bucket_9_ok : checkOneBucket 244 102429 100000 327 = true := by
  have hfp : fpRun 102429 100000 327 = 988379 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 102429 - 1) / 102429 = 976287 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b9_0) b9_1) b9_2) b9_3) b9_4
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b10_0 : fpRunFrom 101600 100000 0 984252 75 = 143864468 := by decide +kernel
private lemma b10_1 : fpRunFrom 101600 100000 75 143864468 75 = 87848483 := by decide +kernel
private lemma b10_2 : fpRunFrom 101600 100000 150 87848483 75 = 40313168 := by decide +kernel
private lemma b10_3 : fpRunFrom 101600 100000 225 40313168 75 = 16522007 := by decide +kernel
private lemma b10_4 : fpRunFrom 101600 100000 300 16522007 75 = 6417457 := by decide +kernel
private lemma b10_5 : fpRunFrom 101600 100000 375 6417457 75 = 2453248 := by decide +kernel
private lemma b10_6 : fpRunFrom 101600 100000 450 2453248 72 = 999422 := by decide +kernel
private lemma bucket_10_ok : checkOneBucket 248 101600 100000 522 = true := by
  have hfp : fpRun 101600 100000 522 = 999422 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 101600 - 1) / 101600 = 984252 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b10_0) b10_1) b10_2) b10_3) b10_4) b10_5) b10_6
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b11_0 : fpRunFrom 101192 100000 0 988221 75 = 194329809 := by decide +kernel
private lemma b11_1 : fpRunFrom 101192 100000 75 194329809 75 = 160137706 := by decide +kernel
private lemma b11_2 : fpRunFrom 101192 100000 150 160137706 75 = 99024096 := by decide +kernel
private lemma b11_3 : fpRunFrom 101192 100000 225 99024096 75 = 54484714 := by decide +kernel
private lemma b11_4 : fpRunFrom 101192 100000 300 54484714 75 = 28158654 := by decide +kernel
private lemma b11_5 : fpRunFrom 101192 100000 375 28158654 75 = 14020724 := by decide +kernel
private lemma b11_6 : fpRunFrom 101192 100000 450 14020724 75 = 6832701 := by decide +kernel
private lemma b11_7 : fpRunFrom 101192 100000 525 6832701 75 = 3302914 := by decide +kernel
private lemma b11_8 : fpRunFrom 101192 100000 600 3302914 75 = 1608710 := by decide +kernel
private lemma b11_9 : fpRunFrom 101192 100000 675 1608710 52 = 992352 := by decide +kernel
private lemma bucket_11_ok : checkOneBucket 250 101192 100000 727 = true := by
  have hfp : fpRun 101192 100000 727 = 992352 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 101192 - 1) / 101192 = 988221 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b11_0) b11_1) b11_2) b11_3) b11_4) b11_5) b11_6) b11_7) b11_8) b11_9
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b12_0 : fpRunFrom 100790 100000 0 992162 75 = 261726404 := by decide +kernel
private lemma b12_1 : fpRunFrom 100790 100000 75 261726404 75 = 290332163 := by decide +kernel
private lemma b12_2 : fpRunFrom 100790 100000 150 290332163 75 = 241593983 := by decide +kernel
private lemma b12_3 : fpRunFrom 100790 100000 225 241593983 75 = 178726149 := by decide +kernel
private lemma b12_4 : fpRunFrom 100790 100000 300 178726149 75 = 123982957 := by decide +kernel
private lemma b12_5 : fpRunFrom 100790 100000 375 123982957 75 = 82596968 := by decide +kernel
private lemma b12_6 : fpRunFrom 100790 100000 450 82596968 75 = 53526769 := by decide +kernel
private lemma b12_7 : fpRunFrom 100790 100000 525 53526769 75 = 34008329 := by decide +kernel
private lemma b12_8 : fpRunFrom 100790 100000 600 34008329 75 = 21296546 := by decide +kernel
private lemma b12_9 : fpRunFrom 100790 100000 675 21296546 75 = 13196948 := by decide +kernel
private lemma b12_10 : fpRunFrom 100790 100000 750 13196948 75 = 8119886 := by decide +kernel
private lemma b12_11 : fpRunFrom 100790 100000 825 8119886 75 = 4977122 := by decide +kernel
private lemma b12_12 : fpRunFrom 100790 100000 900 4977122 75 = 3050508 := by decide +kernel
private lemma b12_13 : fpRunFrom 100790 100000 975 3050508 75 = 1878178 := by decide +kernel
private lemma b12_14 : fpRunFrom 100790 100000 1050 1878178 75 = 1168672 := by decide +kernel
private lemma b12_15 : fpRunFrom 100790 100000 1125 1168672 26 = 995260 := by decide +kernel
private lemma bucket_12_ok : checkOneBucket 252 100790 100000 1151 = true := by
  have hfp : fpRun 100790 100000 1151 = 995260 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 100790 - 1) / 100790 = 992162 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b12_0) b12_1) b12_2) b12_3) b12_4) b12_5) b12_6) b12_7) b12_8) b12_9) b12_10) b12_11) b12_12) b12_13) b12_14) b12_15
  unfold checkOneBucket
  rw [hfp]
  decide
private lemma b13_0 : fpRunFrom 100392 100000 0 996096 75 = 351952575 := by decide +kernel
private lemma b13_1 : fpRunFrom 100392 100000 75 351952575 75 = 524865195 := by decide +kernel
private lemma b13_2 : fpRunFrom 100392 100000 150 524865195 75 = 587189144 := by decide +kernel
private lemma b13_3 : fpRunFrom 100392 100000 225 587189144 75 = 583948345 := by decide +kernel
private lemma b13_4 : fpRunFrom 100392 100000 300 583948345 75 = 544439504 := by decide +kernel
private lemma b13_5 : fpRunFrom 100392 100000 375 544439504 75 = 487306727 := by decide +kernel
private lemma b13_6 : fpRunFrom 100392 100000 450 487306727 75 = 424060935 := by decide +kernel
private lemma b13_7 : fpRunFrom 100392 100000 525 424060935 75 = 361500474 := by decide +kernel
private lemma b13_8 : fpRunFrom 100392 100000 600 361500474 75 = 303362726 := by decide +kernel
private lemma b13_9 : fpRunFrom 100392 100000 675 303362726 75 = 251440842 := by decide +kernel
private lemma b13_10 : fpRunFrom 100392 100000 750 251440842 75 = 206330592 := by decide +kernel
private lemma b13_11 : fpRunFrom 100392 100000 825 206330592 75 = 167923248 := by decide +kernel
private lemma b13_12 : fpRunFrom 100392 100000 900 167923248 75 = 135725210 := by decide +kernel
private lemma b13_13 : fpRunFrom 100392 100000 975 135725210 75 = 109060736 := by decide +kernel
private lemma b13_14 : fpRunFrom 100392 100000 1050 109060736 75 = 87196418 := by decide +kernel
private lemma b13_15 : fpRunFrom 100392 100000 1125 87196418 75 = 69414191 := by decide +kernel
private lemma b13_16 : fpRunFrom 100392 100000 1200 69414191 75 = 55050914 := by decide +kernel
private lemma b13_17 : fpRunFrom 100392 100000 1275 55050914 75 = 43516834 := by decide +kernel
private lemma b13_18 : fpRunFrom 100392 100000 1350 43516834 75 = 34301151 := by decide +kernel
private lemma b13_19 : fpRunFrom 100392 100000 1425 34301151 75 = 26969975 := by decide +kernel
private lemma b13_20 : fpRunFrom 100392 100000 1500 26969975 75 = 21160230 := by decide +kernel
private lemma b13_21 : fpRunFrom 100392 100000 1575 21160230 75 = 16571685 := by decide +kernel
private lemma b13_22 : fpRunFrom 100392 100000 1650 16571685 75 = 12958468 := by decide +kernel
private lemma b13_23 : fpRunFrom 100392 100000 1725 12958468 75 = 10120828 := by decide +kernel
private lemma b13_24 : fpRunFrom 100392 100000 1800 10120828 75 = 7897570 := by decide +kernel
private lemma b13_25 : fpRunFrom 100392 100000 1875 7897570 75 = 6159358 := by decide +kernel
private lemma b13_26 : fpRunFrom 100392 100000 1950 6159358 75 = 4802935 := by decide +kernel
private lemma b13_27 : fpRunFrom 100392 100000 2025 4802935 75 = 3746216 := by decide +kernel
private lemma b13_28 : fpRunFrom 100392 100000 2100 3746216 75 = 2924194 := by decide +kernel
private lemma b13_29 : fpRunFrom 100392 100000 2175 2924194 75 = 2285577 := by decide +kernel
private lemma b13_30 : fpRunFrom 100392 100000 2250 2285577 75 = 1789989 := by decide +kernel
private lemma b13_31 : fpRunFrom 100392 100000 2325 1789989 75 = 1405749 := by decide +kernel
private lemma b13_32 : fpRunFrom 100392 100000 2400 1405749 75 = 1108047 := by decide +kernel
private lemma b13_33 : fpRunFrom 100392 100000 2475 1108047 33 = 999318 := by decide +kernel
private lemma bucket_13_ok : checkOneBucket 254 100392 100000 2508 = true := by
  have hfp : fpRun 100392 100000 2508 = 999318 := by
    rw [fpRun_eq_fpRunFrom, show (1000000 * 100000 + 100392 - 1) / 100392 = 996096 by decide]
    exact fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (fpRunFrom_step rfl rfl (b13_0) b13_1) b13_2) b13_3) b13_4) b13_5) b13_6) b13_7) b13_8) b13_9) b13_10) b13_11) b13_12) b13_13) b13_14) b13_15) b13_16) b13_17) b13_18) b13_19) b13_20) b13_21) b13_22) b13_23) b13_24) b13_25) b13_26) b13_27) b13_28) b13_29) b13_30) b13_31) b13_32) b13_33
  unfold checkOneBucket
  rw [hfp]
  decide

private lemma bucket_cutoff_of_true {n ca c_max Wnum Wden N0 : ℕ}
    (hca : ca ≤ c_max) (hchk : checkOneBucket c_max Wnum Wden N0 = true)
    (w : ℂ) (hw : FC n w = 0) (hw_pos : 0 < ‖w‖) (hw_sq : ‖w‖ ^ 2 ≤ (ca : ℝ)) :
    n < N0 := by
  unfold checkOneBucket at hchk
  rw [decide_eq_true_eq] at hchk
  exact bucket_cutoff_of_check hca hchk.1 hchk.2.1 hchk.2.2.1 hchk.2.2.2.1 hchk.2.2.2.2 w hw hw_pos hw_sq

private lemma bucketN0_le_1151 {ca : ℕ} (hca : ca ≤ 252) : bucketN0 ca ≤ 1151 := by
  unfold bucketN0
  by_cases h1 : ca ≤ 64
  · rw [if_pos h1]; decide
  rw [if_neg h1]; by_cases h2 : ca ≤ 100
  · rw [if_pos h2]; decide
  rw [if_neg h2]; by_cases h3 : ca ≤ 144
  · rw [if_pos h3]; decide
  rw [if_neg h3]; by_cases h4 : ca ≤ 180
  · rw [if_pos h4]; decide
  rw [if_neg h4]; by_cases h5 : ca ≤ 200
  · rw [if_pos h5]; decide
  rw [if_neg h5]; by_cases h6 : ca ≤ 220
  · rw [if_pos h6]; decide
  rw [if_neg h6]; by_cases h7 : ca ≤ 232
  · rw [if_pos h7]; decide
  rw [if_neg h7]; by_cases h8 : ca ≤ 240
  · rw [if_pos h8]; decide
  rw [if_neg h8]; by_cases h9 : ca ≤ 244
  · rw [if_pos h9]; decide
  rw [if_neg h9]; by_cases h10 : ca ≤ 248
  · rw [if_pos h10]; decide
  rw [if_neg h10]; by_cases h11 : ca ≤ 250
  · rw [if_pos h11]; decide
  rw [if_neg h11, if_pos hca]

private lemma bucketN0_254 : bucketN0 254 = 2508 := by decide

private lemma n_lt_bucketN0 {n ca : ℕ} (hca : ca ≤ 254)
    (w : ℂ) (hw : FC n w = 0) (hw_pos : 0 < ‖w‖) (hw_sq : ‖w‖ ^ 2 ≤ (ca : ℝ)) :
    n < bucketN0 ca := by
  unfold bucketN0
  by_cases h1 : ca ≤ 64
  · rw [if_pos h1]; exact bucket_cutoff_of_true h1 bucket_1_ok w hw hw_pos hw_sq
  rw [if_neg h1]; by_cases h2 : ca ≤ 100
  · rw [if_pos h2]; exact bucket_cutoff_of_true h2 bucket_2_ok w hw hw_pos hw_sq
  rw [if_neg h2]; by_cases h3 : ca ≤ 144
  · rw [if_pos h3]; exact bucket_cutoff_of_true h3 bucket_3_ok w hw hw_pos hw_sq
  rw [if_neg h3]; by_cases h4 : ca ≤ 180
  · rw [if_pos h4]; exact bucket_cutoff_of_true h4 bucket_4_ok w hw hw_pos hw_sq
  rw [if_neg h4]; by_cases h5 : ca ≤ 200
  · rw [if_pos h5]; exact bucket_cutoff_of_true h5 bucket_5_ok w hw hw_pos hw_sq
  rw [if_neg h5]; by_cases h6 : ca ≤ 220
  · rw [if_pos h6]; exact bucket_cutoff_of_true h6 bucket_6_ok w hw hw_pos hw_sq
  rw [if_neg h6]; by_cases h7 : ca ≤ 232
  · rw [if_pos h7]; exact bucket_cutoff_of_true h7 bucket_7_ok w hw hw_pos hw_sq
  rw [if_neg h7]; by_cases h8 : ca ≤ 240
  · rw [if_pos h8]; exact bucket_cutoff_of_true h8 bucket_8_ok w hw hw_pos hw_sq
  rw [if_neg h8]; by_cases h9 : ca ≤ 244
  · rw [if_pos h9]; exact bucket_cutoff_of_true h9 bucket_9_ok w hw hw_pos hw_sq
  rw [if_neg h9]; by_cases h10 : ca ≤ 248
  · rw [if_pos h10]; exact bucket_cutoff_of_true h10 bucket_10_ok w hw hw_pos hw_sq
  rw [if_neg h10]; by_cases h11 : ca ≤ 250
  · rw [if_pos h11]; exact bucket_cutoff_of_true h11 bucket_11_ok w hw hw_pos hw_sq
  rw [if_neg h11]; by_cases h12 : ca ≤ 252
  · rw [if_pos h12]; exact bucket_cutoff_of_true h12 bucket_12_ok w hw hw_pos hw_sq
  rw [if_neg h12]
  exact bucket_cutoff_of_true hca bucket_13_ok w hw hw_pos hw_sq

private noncomputable def vpInt (p : ℕ) (x : ℤ) : ℕ := x.natAbs.factorization p

private lemma pow_dvd_int_iff (p : ℕ) (hp : p.Prime) (x : ℤ) (hx : x ≠ 0) (k : ℕ) :
    ((p : ℤ) ^ k ∣ x) ↔ k ≤ vpInt p x := by
  have hna : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  unfold vpInt
  rw [← hp.pow_dvd_iff_le_factorization hna]
  constructor
  · intro h
    rw [← Int.natCast_pow] at h
    exact nat_dvd_natAbs_of_int_dvd h
  · intro h
    rcases h with ⟨q, hq⟩
    rcases Int.natAbs_eq x with hxpos | hxneg
    · refine ⟨(q : ℤ), ?_⟩
      rw [hxpos, hq]; push_cast; rfl
    · refine ⟨-(q : ℤ), ?_⟩
      have : x = -((x.natAbs : ℕ) : ℤ) := by omega
      rw [this, hq]; push_cast; ring

private lemma vpInt_mul (p : ℕ) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    vpInt p (x * y) = vpInt p x + vpInt p y := by
  unfold vpInt
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy),
    Finsupp.coe_add, Pi.add_apply]

private lemma pow_dvd_sum_of_all {ι : Type*} (s : Finset ι) (f : ι → ℤ) (d : ℤ)
    (h : ∀ i ∈ s, d ∣ f i) : d ∣ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact dvd_add (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma dumas_span_bound (p : ℕ) (hp : p.Prime) (u v : ℕ) (hv : 1 ≤ v)
    (A B : ℤ[X]) (hA : A ≠ 0) (hB : B ≠ 0) :
    let wv : ℤ[X] → ℕ → ℤ := fun P i => (v : ℤ) * (vpInt p (P.coeff i) : ℤ) + (u : ℤ) * (i : ℤ)
    ∀ (mA : ℤ) (LA RA : ℕ),
      (∀ i ∈ A.support, mA ≤ wv A i) →
      LA ∈ A.support → wv A LA = mA →
      RA ∈ A.support → wv A RA = mA →
      (∀ i ∈ A.support, i < LA → mA < wv A i) →
      (∀ i ∈ A.support, RA < i → mA < wv A i) →
      ∃ (mF : ℤ) (LF RF : ℕ),
        (∀ k ∈ (A * B).support, mF ≤ wv (A * B) k) ∧
        LF ∈ (A * B).support ∧ wv (A * B) LF = mF ∧
        RF ∈ (A * B).support ∧ wv (A * B) RF = mF ∧
        LF ≤ RF ∧ RA - LA ≤ RF - LF := by
  intro wv mA LA RA hA_min hLA_mem hLA_eq hRA_mem hRA_eq hLA_strict hRA_strict
  have hBs : B.support.Nonempty := Polynomial.support_nonempty.mpr hB
  let valsB : Finset ℤ := B.support.image (wv B)
  have hvalsB_ne : valsB.Nonempty := hBs.image _
  let mB : ℤ := valsB.min' hvalsB_ne
  have hmB_le : ∀ j ∈ B.support, mB ≤ wv B j := fun j hj =>
    Finset.min'_le valsB (wv B j) (Finset.mem_image_of_mem _ hj)
  let minSetB : Finset ℕ := B.support.filter (fun j => wv B j = mB)
  have hminSetB_ne : minSetB.Nonempty := by
    have hmem := Finset.min'_mem valsB hvalsB_ne
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq⟩⟩
  let LB : ℕ := minSetB.min' hminSetB_ne
  let RB : ℕ := minSetB.max' hminSetB_ne
  have hLB_mem : LB ∈ B.support := (Finset.mem_filter.mp (Finset.min'_mem minSetB hminSetB_ne)).1
  have hLB_eq : wv B LB = mB := (Finset.mem_filter.mp (Finset.min'_mem minSetB hminSetB_ne)).2
  have hRB_mem : RB ∈ B.support := (Finset.mem_filter.mp (Finset.max'_mem minSetB hminSetB_ne)).1
  have hRB_eq : wv B RB = mB := (Finset.mem_filter.mp (Finset.max'_mem minSetB hminSetB_ne)).2
  have hLB_le_RB : LB ≤ RB := Finset.min'_le minSetB RB (Finset.max'_mem minSetB hminSetB_ne)
  have hLB_strict : ∀ j ∈ B.support, j < LB → mB < wv B j := by
    intro j hj hlt
    have hle := hmB_le j hj
    by_contra hnot
    have heq : wv B j = mB := by omega
    have := Finset.min'_le minSetB j (Finset.mem_filter.mpr ⟨hj, heq⟩)
    omega
  have hRB_strict : ∀ j ∈ B.support, RB < j → mB < wv B j := by
    intro j hj hgt
    have hle := hmB_le j hj
    by_contra hnot
    have heq : wv B j = mB := by omega
    have := Finset.le_max' minSetB j (Finset.mem_filter.mpr ⟨hj, heq⟩)
    omega
  have hLA_le_RA : LA ≤ RA := by
    by_contra hgt
    have := hLA_strict RA hRA_mem (by omega)
    omega
  refine ⟨mA + mB, LA + LB, RA + RB, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · intro k hk
    have hk_ne : (A * B).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    dsimp only [wv]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk_ne ⊢
    dsimp only at hk_ne ⊢
    set S : ℤ := ∑ x ∈ Finset.range (k + 1), A.coeff x * B.coeff (k - x)
    by_contra hlt
    push_neg at hlt
    have hdiv_all : ∀ i ∈ Finset.range (k + 1),
        ((p : ℤ) ^ (vpInt p S + 1)) ∣
          (A.coeff i * B.coeff (k - i)) := by
      intro i hi
      by_cases hAi : A.coeff i = 0
      · simp [hAi]
      by_cases hBj : B.coeff (k - i) = 0
      · simp [hBj]
      have hiA : i ∈ A.support := Polynomial.mem_support_iff.mpr hAi
      have hjB : k - i ∈ B.support := Polynomial.mem_support_iff.mpr hBj
      have hhi := hA_min i hiA
      have hhj := hmB_le (k - i) hjB
      have hi_le : i ≤ k := by rw [Finset.mem_range] at hi; omega
      have hsum_v : (v : ℤ) * (vpInt p (A.coeff i * B.coeff (k - i)) : ℤ) + (u : ℤ) * (k : ℤ) ≥
          mA + mB := by
        rw [vpInt_mul p _ _ hAi hBj]
        have hk_eq : (k : ℤ) = (i : ℤ) + ((k - i : ℕ) : ℤ) := by omega
        dsimp only [wv] at hhi hhj
        push_cast
        have hlin : (v : ℤ) * ((vpInt p (A.coeff i) : ℤ) + (vpInt p (B.coeff (k - i)) : ℤ)) +
            (u : ℤ) * (k : ℤ) =
            ((v : ℤ) * (vpInt p (A.coeff i) : ℤ) + (u : ℤ) * (i : ℤ)) +
            ((v : ℤ) * (vpInt p (B.coeff (k - i)) : ℤ) + (u : ℤ) * ((k - i : ℕ) : ℤ)) := by
          linear_combination (u : ℤ) * hk_eq
        linarith
      have hvp_gt : vpInt p S + 1 ≤
          vpInt p (A.coeff i * B.coeff (k - i)) := by
        have hvZ : (1 : ℤ) ≤ (v : ℤ) := by omega
        by_contra hle
        have hleZ : (vpInt p (A.coeff i * B.coeff (k - i)) : ℤ) ≤ (vpInt p S : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_left hleZ (by omega : (0 : ℤ) ≤ (v : ℤ))
        linarith
      exact (pow_dvd_int_iff p hp _ (mul_ne_zero hAi hBj) _).mpr hvp_gt
    have hdvd_sum : ((p : ℤ) ^ (vpInt p S + 1)) ∣ S := pow_dvd_sum_of_all _ _ _ hdiv_all
    have hle := (pow_dvd_int_iff p hp S hk_ne (vpInt p S + 1)).mp hdvd_sum
    omega
  · have hLA_ne : A.coeff LA ≠ 0 := Polynomial.mem_support_iff.mp hLA_mem
    have hLB_ne : B.coeff LB ≠ 0 := Polynomial.mem_support_iff.mp hLB_mem
    have hmain_ne : A.coeff LA * B.coeff LB ≠ 0 := mul_ne_zero hLA_ne hLB_ne
    set t0 := vpInt p (A.coeff LA * B.coeff LB)
    have hrest_dvd : ((p : ℤ) ^ (t0 + 1)) ∣
        ∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x) := by
      apply pow_dvd_sum_of_all
      intro x hx
      have hx_ne : x ≠ LA := (Finset.mem_erase.mp hx).1
      have hx_le : x ≤ LA + LB := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      by_cases hAx : A.coeff x = 0
      · simp [hAx]
      by_cases hBy : B.coeff (LA + LB - x) = 0
      · simp [hBy]
      have hxA : x ∈ A.support := Polynomial.mem_support_iff.mpr hAx
      have hyB : LA + LB - x ∈ B.support := Polynomial.mem_support_iff.mpr hBy
      have hstrict : mA + mB < wv A x + wv B (LA + LB - x) := by
        by_cases hlt : x < LA
        · linarith [hLA_strict x hxA hlt, hmB_le (LA + LB - x) hyB]
        · have hltB : LA + LB - x < LB := by omega
          linarith [hA_min x hxA, hLB_strict (LA + LB - x) hyB hltB]
      have hvp_gt : t0 + 1 ≤ vpInt p (A.coeff x * B.coeff (LA + LB - x)) := by
        rw [vpInt_mul p _ _ hAx hBy]
        have ht0 : t0 = vpInt p (A.coeff LA) + vpInt p (B.coeff LB) := vpInt_mul p _ _ hLA_ne hLB_ne
        dsimp only [wv] at hstrict hLA_eq hLB_eq
        have hkeq : (x : ℤ) + ((LA + LB - x : ℕ) : ℤ) = (LA : ℤ) + (LB : ℤ) := by omega
        have hu_eq : (u : ℤ) * (x : ℤ) + (u : ℤ) * ((LA + LB - x : ℕ) : ℤ) =
            (u : ℤ) * (LA : ℤ) + (u : ℤ) * (LB : ℤ) := by linear_combination (u : ℤ) * hkeq
        by_contra hle
        have hleZ : (vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (LA + LB - x)) : ℤ) ≤
            (vpInt p (A.coeff LA) : ℤ) + (vpInt p (B.coeff LB) : ℤ) := by omega
        have hv_le := mul_le_mul_of_nonneg_left hleZ (by omega : (0 : ℤ) ≤ (v : ℤ))
        have hmul1 : (v : ℤ) * ((vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (LA + LB - x)) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff x) : ℤ) + (v : ℤ) * (vpInt p (B.coeff (LA + LB - x)) : ℤ) := by ring
        have hmul2 : (v : ℤ) * ((vpInt p (A.coeff LA) : ℤ) + (vpInt p (B.coeff LB) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff LA) : ℤ) + (v : ℤ) * (vpInt p (B.coeff LB) : ℤ) := by ring
        linarith
      exact (pow_dvd_int_iff p hp _ (mul_ne_zero hAx hBy) _).mpr hvp_gt
    rw [Polynomial.mem_support_iff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : LA < LA + LB + 1))]
    rw [Nat.add_sub_cancel_left]
    intro h0
    have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff LA * B.coeff LB) := by
      have : A.coeff LA * B.coeff LB =
          -(∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x)) := by
        linarith
      rw [this]
      exact dvd_neg.mpr hrest_dvd
    have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
    omega
  · have hLA_ne : A.coeff LA ≠ 0 := Polynomial.mem_support_iff.mp hLA_mem
    have hLB_ne : B.coeff LB ≠ 0 := Polynomial.mem_support_iff.mp hLB_mem
    have hmain_ne : A.coeff LA * B.coeff LB ≠ 0 := mul_ne_zero hLA_ne hLB_ne
    set t0 := vpInt p (A.coeff LA * B.coeff LB)
    have hrest_dvd : ((p : ℤ) ^ (t0 + 1)) ∣
        ∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x) := by
      apply pow_dvd_sum_of_all
      intro x hx
      have hx_ne : x ≠ LA := (Finset.mem_erase.mp hx).1
      have hx_le : x ≤ LA + LB := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      by_cases hAx : A.coeff x = 0
      · simp [hAx]
      by_cases hBy : B.coeff (LA + LB - x) = 0
      · simp [hBy]
      have hxA : x ∈ A.support := Polynomial.mem_support_iff.mpr hAx
      have hyB : LA + LB - x ∈ B.support := Polynomial.mem_support_iff.mpr hBy
      have hstrict : mA + mB < wv A x + wv B (LA + LB - x) := by
        by_cases hlt : x < LA
        · linarith [hLA_strict x hxA hlt, hmB_le (LA + LB - x) hyB]
        · have hltB : LA + LB - x < LB := by omega
          linarith [hA_min x hxA, hLB_strict (LA + LB - x) hyB hltB]
      have hvp_gt : t0 + 1 ≤ vpInt p (A.coeff x * B.coeff (LA + LB - x)) := by
        rw [vpInt_mul p _ _ hAx hBy]
        have ht0 : t0 = vpInt p (A.coeff LA) + vpInt p (B.coeff LB) := vpInt_mul p _ _ hLA_ne hLB_ne
        dsimp only [wv] at hstrict hLA_eq hLB_eq
        have hkeq : (x : ℤ) + ((LA + LB - x : ℕ) : ℤ) = (LA : ℤ) + (LB : ℤ) := by omega
        have hu_eq : (u : ℤ) * (x : ℤ) + (u : ℤ) * ((LA + LB - x : ℕ) : ℤ) =
            (u : ℤ) * (LA : ℤ) + (u : ℤ) * (LB : ℤ) := by linear_combination (u : ℤ) * hkeq
        by_contra hle
        have hleZ : (vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (LA + LB - x)) : ℤ) ≤
            (vpInt p (A.coeff LA) : ℤ) + (vpInt p (B.coeff LB) : ℤ) := by omega
        have hv_le := mul_le_mul_of_nonneg_left hleZ (by omega : (0 : ℤ) ≤ (v : ℤ))
        have hmul1 : (v : ℤ) * ((vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (LA + LB - x)) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff x) : ℤ) + (v : ℤ) * (vpInt p (B.coeff (LA + LB - x)) : ℤ) := by ring
        have hmul2 : (v : ℤ) * ((vpInt p (A.coeff LA) : ℤ) + (vpInt p (B.coeff LB) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff LA) : ℤ) + (v : ℤ) * (vpInt p (B.coeff LB) : ℤ) := by ring
        linarith
      exact (pow_dvd_int_iff p hp _ (mul_ne_zero hAx hBy) _).mpr hvp_gt
    have hcoeff_eq : (A * B).coeff (LA + LB) =
        A.coeff LA * B.coeff LB +
          ∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : LA < LA + LB + 1)),
        Nat.add_sub_cancel_left]
    have hcoeff_ne : (A * B).coeff (LA + LB) ≠ 0 := by
      rw [hcoeff_eq]
      intro h0
      have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff LA * B.coeff LB) := by
        have : A.coeff LA * B.coeff LB =
            -(∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x)) := by
          linarith
        rw [this]
        exact dvd_neg.mpr hrest_dvd
      have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
      omega
    have hvp_eq : vpInt p ((A * B).coeff (LA + LB)) = t0 := by
      apply le_antisymm
      · by_contra hgt
        have hdvd1 : ((p : ℤ) ^ (t0 + 1)) ∣ (A * B).coeff (LA + LB) :=
          (pow_dvd_int_iff p hp _ hcoeff_ne _).mpr (by omega)
        rw [hcoeff_eq] at hdvd1
        have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff LA * B.coeff LB) := by
          have := dvd_sub hdvd1 hrest_dvd
          simpa using this
        have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
        omega
      · have hd1 : ((p : ℤ) ^ t0) ∣ (A.coeff LA * B.coeff LB) :=
          (pow_dvd_int_iff p hp _ hmain_ne _).mpr le_rfl
        have hd2 : ((p : ℤ) ^ t0) ∣
            ∑ x ∈ (Finset.range (LA + LB + 1)).erase LA, A.coeff x * B.coeff (LA + LB - x) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ t0)) hrest_dvd
        have hdsum : ((p : ℤ) ^ t0) ∣ (A * B).coeff (LA + LB) := by
          rw [hcoeff_eq]; exact dvd_add hd1 hd2
        exact (pow_dvd_int_iff p hp _ hcoeff_ne _).mp hdsum
    dsimp only [wv] at hLA_eq hLB_eq ⊢
    rw [hvp_eq, show t0 = vpInt p (A.coeff LA) + vpInt p (B.coeff LB) from vpInt_mul p _ _ hLA_ne hLB_ne]
    push_cast
    linear_combination hLA_eq + hLB_eq
  · have hRA_ne : A.coeff RA ≠ 0 := Polynomial.mem_support_iff.mp hRA_mem
    have hRB_ne : B.coeff RB ≠ 0 := Polynomial.mem_support_iff.mp hRB_mem
    have hmain_ne : A.coeff RA * B.coeff RB ≠ 0 := mul_ne_zero hRA_ne hRB_ne
    set t0 := vpInt p (A.coeff RA * B.coeff RB)
    have hrest_dvd : ((p : ℤ) ^ (t0 + 1)) ∣
        ∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x) := by
      apply pow_dvd_sum_of_all
      intro x hx
      have hx_ne : x ≠ RA := (Finset.mem_erase.mp hx).1
      have hx_le : x ≤ RA + RB := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      by_cases hAx : A.coeff x = 0
      · simp [hAx]
      by_cases hBy : B.coeff (RA + RB - x) = 0
      · simp [hBy]
      have hxA : x ∈ A.support := Polynomial.mem_support_iff.mpr hAx
      have hyB : RA + RB - x ∈ B.support := Polynomial.mem_support_iff.mpr hBy
      have hstrict : mA + mB < wv A x + wv B (RA + RB - x) := by
        by_cases hgt : RA < x
        · linarith [hRA_strict x hxA hgt, hmB_le (RA + RB - x) hyB]
        · have hgtB : RB < RA + RB - x := by omega
          linarith [hA_min x hxA, hRB_strict (RA + RB - x) hyB hgtB]
      have hvp_gt : t0 + 1 ≤ vpInt p (A.coeff x * B.coeff (RA + RB - x)) := by
        rw [vpInt_mul p _ _ hAx hBy]
        have ht0 : t0 = vpInt p (A.coeff RA) + vpInt p (B.coeff RB) := vpInt_mul p _ _ hRA_ne hRB_ne
        dsimp only [wv] at hstrict hRA_eq hRB_eq
        have hkeq : (x : ℤ) + ((RA + RB - x : ℕ) : ℤ) = (RA : ℤ) + (RB : ℤ) := by omega
        have hu_eq : (u : ℤ) * (x : ℤ) + (u : ℤ) * ((RA + RB - x : ℕ) : ℤ) =
            (u : ℤ) * (RA : ℤ) + (u : ℤ) * (RB : ℤ) := by linear_combination (u : ℤ) * hkeq
        by_contra hle
        have hleZ : (vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (RA + RB - x)) : ℤ) ≤
            (vpInt p (A.coeff RA) : ℤ) + (vpInt p (B.coeff RB) : ℤ) := by omega
        have hv_le := mul_le_mul_of_nonneg_left hleZ (by omega : (0 : ℤ) ≤ (v : ℤ))
        have hmul1 : (v : ℤ) * ((vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (RA + RB - x)) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff x) : ℤ) + (v : ℤ) * (vpInt p (B.coeff (RA + RB - x)) : ℤ) := by ring
        have hmul2 : (v : ℤ) * ((vpInt p (A.coeff RA) : ℤ) + (vpInt p (B.coeff RB) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff RA) : ℤ) + (v : ℤ) * (vpInt p (B.coeff RB) : ℤ) := by ring
        linarith
      exact (pow_dvd_int_iff p hp _ (mul_ne_zero hAx hBy) _).mpr hvp_gt
    rw [Polynomial.mem_support_iff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : RA < RA + RB + 1))]
    rw [Nat.add_sub_cancel_left]
    intro h0
    have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff RA * B.coeff RB) := by
      have : A.coeff RA * B.coeff RB =
          -(∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x)) := by
        linarith
      rw [this]
      exact dvd_neg.mpr hrest_dvd
    have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
    omega
  · have hRA_ne : A.coeff RA ≠ 0 := Polynomial.mem_support_iff.mp hRA_mem
    have hRB_ne : B.coeff RB ≠ 0 := Polynomial.mem_support_iff.mp hRB_mem
    have hmain_ne : A.coeff RA * B.coeff RB ≠ 0 := mul_ne_zero hRA_ne hRB_ne
    set t0 := vpInt p (A.coeff RA * B.coeff RB)
    have hrest_dvd : ((p : ℤ) ^ (t0 + 1)) ∣
        ∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x) := by
      apply pow_dvd_sum_of_all
      intro x hx
      have hx_ne : x ≠ RA := (Finset.mem_erase.mp hx).1
      have hx_le : x ≤ RA + RB := by
        have := Finset.mem_range.mp (Finset.mem_of_mem_erase hx); omega
      by_cases hAx : A.coeff x = 0
      · simp [hAx]
      by_cases hBy : B.coeff (RA + RB - x) = 0
      · simp [hBy]
      have hxA : x ∈ A.support := Polynomial.mem_support_iff.mpr hAx
      have hyB : RA + RB - x ∈ B.support := Polynomial.mem_support_iff.mpr hBy
      have hstrict : mA + mB < wv A x + wv B (RA + RB - x) := by
        by_cases hgt : RA < x
        · linarith [hRA_strict x hxA hgt, hmB_le (RA + RB - x) hyB]
        · have hgtB : RB < RA + RB - x := by omega
          linarith [hA_min x hxA, hRB_strict (RA + RB - x) hyB hgtB]
      have hvp_gt : t0 + 1 ≤ vpInt p (A.coeff x * B.coeff (RA + RB - x)) := by
        rw [vpInt_mul p _ _ hAx hBy]
        have ht0 : t0 = vpInt p (A.coeff RA) + vpInt p (B.coeff RB) := vpInt_mul p _ _ hRA_ne hRB_ne
        dsimp only [wv] at hstrict hRA_eq hRB_eq
        have hkeq : (x : ℤ) + ((RA + RB - x : ℕ) : ℤ) = (RA : ℤ) + (RB : ℤ) := by omega
        have hu_eq : (u : ℤ) * (x : ℤ) + (u : ℤ) * ((RA + RB - x : ℕ) : ℤ) =
            (u : ℤ) * (RA : ℤ) + (u : ℤ) * (RB : ℤ) := by linear_combination (u : ℤ) * hkeq
        by_contra hle
        have hleZ : (vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (RA + RB - x)) : ℤ) ≤
            (vpInt p (A.coeff RA) : ℤ) + (vpInt p (B.coeff RB) : ℤ) := by omega
        have hv_le := mul_le_mul_of_nonneg_left hleZ (by omega : (0 : ℤ) ≤ (v : ℤ))
        have hmul1 : (v : ℤ) * ((vpInt p (A.coeff x) : ℤ) + (vpInt p (B.coeff (RA + RB - x)) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff x) : ℤ) + (v : ℤ) * (vpInt p (B.coeff (RA + RB - x)) : ℤ) := by ring
        have hmul2 : (v : ℤ) * ((vpInt p (A.coeff RA) : ℤ) + (vpInt p (B.coeff RB) : ℤ)) =
            (v : ℤ) * (vpInt p (A.coeff RA) : ℤ) + (v : ℤ) * (vpInt p (B.coeff RB) : ℤ) := by ring
        linarith
      exact (pow_dvd_int_iff p hp _ (mul_ne_zero hAx hBy) _).mpr hvp_gt
    have hcoeff_eq : (A * B).coeff (RA + RB) =
        A.coeff RA * B.coeff RB +
          ∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : RA < RA + RB + 1)),
        Nat.add_sub_cancel_left]
    have hcoeff_ne : (A * B).coeff (RA + RB) ≠ 0 := by
      rw [hcoeff_eq]
      intro h0
      have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff RA * B.coeff RB) := by
        have : A.coeff RA * B.coeff RB =
            -(∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x)) := by
          linarith
        rw [this]
        exact dvd_neg.mpr hrest_dvd
      have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
      omega
    have hvp_eq : vpInt p ((A * B).coeff (RA + RB)) = t0 := by
      apply le_antisymm
      · by_contra hgt
        have hdvd1 : ((p : ℤ) ^ (t0 + 1)) ∣ (A * B).coeff (RA + RB) :=
          (pow_dvd_int_iff p hp _ hcoeff_ne _).mpr (by omega)
        rw [hcoeff_eq] at hdvd1
        have hdvd_main : ((p : ℤ) ^ (t0 + 1)) ∣ (A.coeff RA * B.coeff RB) := by
          have := dvd_sub hdvd1 hrest_dvd
          simpa using this
        have hle := (pow_dvd_int_iff p hp _ hmain_ne _).mp hdvd_main
        omega
      · have hd1 : ((p : ℤ) ^ t0) ∣ (A.coeff RA * B.coeff RB) :=
          (pow_dvd_int_iff p hp _ hmain_ne _).mpr le_rfl
        have hd2 : ((p : ℤ) ^ t0) ∣
            ∑ x ∈ (Finset.range (RA + RB + 1)).erase RA, A.coeff x * B.coeff (RA + RB - x) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ t0)) hrest_dvd
        have hdsum : ((p : ℤ) ^ t0) ∣ (A * B).coeff (RA + RB) := by
          rw [hcoeff_eq]; exact dvd_add hd1 hd2
        exact (pow_dvd_int_iff p hp _ hcoeff_ne _).mp hdsum
    dsimp only [wv] at hRA_eq hRB_eq ⊢
    rw [hvp_eq, show t0 = vpInt p (A.coeff RA) + vpInt p (B.coeff RB) from vpInt_mul p _ _ hRA_ne hRB_ne]
    push_cast
    linear_combination hRA_eq + hRB_eq

private lemma dumas_revP_min_span (n p u v : ℕ) (hp : p.Prime) (hv : 1 ≤ v)
    (b c : ℤ) (B : ℤ[X]) (hBm : B.Monic) (hc_ne : c ≠ 0)
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (mA : ℤ) (LA RA : ℕ)
    (h1 : ∀ i ∈ (X ^ 2 + C b * X + C c : ℤ[X]).support,
      mA ≤ (v : ℤ) * (vpInt p ((X ^ 2 + C b * X + C c : ℤ[X]).coeff i) : ℤ) + (u : ℤ) * (i : ℤ))
    (h2 : LA ∈ (X ^ 2 + C b * X + C c : ℤ[X]).support)
    (h3 : (v : ℤ) * (vpInt p ((X ^ 2 + C b * X + C c : ℤ[X]).coeff LA) : ℤ) + (u : ℤ) * (LA : ℤ) = mA)
    (h4 : RA ∈ (X ^ 2 + C b * X + C c : ℤ[X]).support)
    (h5 : (v : ℤ) * (vpInt p ((X ^ 2 + C b * X + C c : ℤ[X]).coeff RA) : ℤ) + (u : ℤ) * (RA : ℤ) = mA)
    (h6 : ∀ i ∈ (X ^ 2 + C b * X + C c : ℤ[X]).support, i < LA →
      mA < (v : ℤ) * (vpInt p ((X ^ 2 + C b * X + C c : ℤ[X]).coeff i) : ℤ) + (u : ℤ) * (i : ℤ))
    (h7 : ∀ i ∈ (X ^ 2 + C b * X + C c : ℤ[X]).support, RA < i →
      mA < (v : ℤ) * (vpInt p ((X ^ 2 + C b * X + C c : ℤ[X]).coeff i) : ℤ) + (u : ℤ) * (i : ℤ)) :
    ∃ (k1 k2 : ℕ), k1 ≤ n ∧ k2 ≤ n ∧ RA - LA ≤ k2 - k1 ∧
      let f : ℕ → ℤ := fun k =>
        2 * (v : ℤ) * ((Nat.centralBinom k).factorization p : ℤ) - (u : ℤ) * (k : ℤ)
      f k1 = f k2 ∧ ∀ k ≤ n, f k1 ≤ f k := by
  let A : ℤ[X] := X ^ 2 + C b * X + C c
  have hAne : A ≠ 0 := by
    intro h0
    have := congrArg (fun P : ℤ[X] => P.coeff 0) h0
    simp [A] at this
    exact hc_ne this
  obtain ⟨mF, LF, RF, hFmin, hLF_mem, hLF_eq, hRF_mem, hRF_eq, hLR, hdiff⟩ :=
    dumas_span_bound p hp u v hv A B hAne hBm.ne_zero mA LA RA h1 h2 h3 h4 h5 h6 h7
  rw [← hAB] at hFmin hLF_mem hLF_eq hRF_mem hRF_eq
  have hLF_le : LF ≤ n := by
    by_contra hgt
    have := revP_coeff n LF
    rw [if_neg (by omega)] at this
    exact Polynomial.mem_support_iff.mp hLF_mem this
  have hRF_le : RF ≤ n := by
    by_contra hgt
    have := revP_coeff n RF
    rw [if_neg (by omega)] at this
    exact Polynomial.mem_support_iff.mp hRF_mem this
  have hvp_revP : ∀ i ≤ n, vpInt p ((revP n).coeff i) = 2 * (Nat.centralBinom (n - i)).factorization p := by
    intro i hi
    rw [revP_coeff n i, if_pos hi]
    unfold vpInt
    have hcast : ((Nat.centralBinom (n - i) : ℤ) ^ 2).natAbs = (Nat.centralBinom (n - i)) ^ 2 := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [hcast, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hmem_revP : ∀ i ≤ n, i ∈ (revP n).support := by
    intro i hi
    rw [Polynomial.mem_support_iff, revP_coeff n i, if_pos hi]
    exact pow_ne_zero 2 (by exact_mod_cast Nat.centralBinom_ne_zero (n - i))
  refine ⟨n - RF, n - LF, by omega, by omega, by omega, ?_, ?_⟩
  · dsimp only
    have hL := hLF_eq
    have hR := hRF_eq
    dsimp only at hL hR
    rw [hvp_revP LF hLF_le] at hL
    rw [hvp_revP RF hRF_le] at hR
    have h1' : (LF : ℤ) = (n : ℤ) - ((n - LF : ℕ) : ℤ) := by omega
    have h2' : (RF : ℤ) = (n : ℤ) - ((n - RF : ℕ) : ℤ) := by omega
    push_cast at hL hR
    rw [h1'] at hL
    rw [h2'] at hR
    linear_combination hR - hL
  · intro k hk
    dsimp only
    have hmin := hFmin (n - k) (hmem_revP (n - k) (by omega))
    have hR := hRF_eq
    dsimp only at hmin hR
    rw [hvp_revP (n - k) (by omega), show n - (n - k) = k by omega] at hmin
    rw [hvp_revP RF hRF_le] at hR
    have h1' : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    have h2' : (RF : ℤ) = (n : ℤ) - ((n - RF : ℕ) : ℤ) := by omega
    push_cast at hmin hR
    rw [h1'] at hmin
    rw [h2'] at hR
    have hs1 : (u : ℤ) * ((n : ℤ) - (k : ℤ)) = (u : ℤ) * (n : ℤ) - (u : ℤ) * (k : ℤ) := by ring
    have hs2 : (u : ℤ) * ((n : ℤ) - ((n - RF : ℕ) : ℤ)) = (u : ℤ) * (n : ℤ) - (u : ℤ) * ((n - RF : ℕ) : ℤ) := by ring
    linarith

private lemma dumas_quad_cond (n p : ℕ) (hp : p.Prime)
    (b c : ℤ) (B : ℤ[X]) (hBm : B.Monic) (hc_ne : c ≠ 0)
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B) :
    let vc := vpInt p c
    let vb := vpInt p b
    (b = 0 ∨ vc ≤ 2 * vb →
      ∃ k1 k2, k1 ≤ n ∧ k2 ≤ n ∧ 2 ≤ k2 - k1 ∧
        let f : ℕ → ℤ := fun k =>
          4 * ((Nat.centralBinom k).factorization p : ℤ) - (vc : ℤ) * (k : ℤ)
        f k1 = f k2 ∧ ∀ k ≤ n, f k1 ≤ f k) ∧
    (b ≠ 0 ∧ 2 * vb < vc →
      (∃ k1 k2, k1 ≤ n ∧ k2 ≤ n ∧ 1 ≤ k2 - k1 ∧
        let f : ℕ → ℤ := fun k =>
          2 * ((Nat.centralBinom k).factorization p : ℤ) - (vb : ℤ) * (k : ℤ)
        f k1 = f k2 ∧ ∀ k ≤ n, f k1 ≤ f k) ∧
      (∃ k1 k2, k1 ≤ n ∧ k2 ≤ n ∧ 1 ≤ k2 - k1 ∧
        let f : ℕ → ℤ := fun k =>
          2 * ((Nat.centralBinom k).factorization p : ℤ) - ((vc - vb : ℕ) : ℤ) * (k : ℤ)
        f k1 = f k2 ∧ ∀ k ≤ n, f k1 ≤ f k)) := by
  intro vc vb
  let A : ℤ[X] := X ^ 2 + C b * X + C c
  have hA0 : A.coeff 0 = c := by
    simp only [A, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
  have hA1 : A.coeff 1 = b := by
    simp only [A, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
  have hA2 : A.coeff 2 = 1 := by
    simp only [A, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
  have hAhi : ∀ i ≥ 3, A.coeff i = 0 := fun i hi => by
    simp only [A, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have h1 : i ≠ 2 := by omega
    have h2 : 1 ≠ i := by omega
    have h3 : i ≠ 0 := by omega
    simp [h1, h2, h3]
  have hA0_mem : 0 ∈ A.support := Polynomial.mem_support_iff.mpr (by rw [hA0]; exact hc_ne)
  have hA2_mem : 2 ∈ A.support := Polynomial.mem_support_iff.mpr (by rw [hA2]; norm_num)
  have hvp1 : vpInt p 1 = 0 := by simp [vpInt]
  constructor
  · intro hcase
    have hres := dumas_revP_min_span n p vc 2 hp (by omega) b c B hBm hc_ne hAB
      (2 * (vc : ℤ)) 0 2
      (fun i hi => by
        have hi3 : i < 3 := by
          by_contra hge
          exact Polynomial.mem_support_iff.mp hi (hAhi i (by omega))
        interval_cases i
        · simp [hA0, vc]
        · have hbne : b ≠ 0 := by
            have := Polynomial.mem_support_iff.mp hi
            rwa [hA1] at this
          rcases hcase with h0 | hle
          · exact absurd h0 hbne
          · change 2 * (vc : ℤ) ≤ 2 * (vpInt p (A.coeff 1) : ℤ) + (vc : ℤ) * 1
            rw [hA1]; dsimp only [vc]; omega
        · change 2 * (vc : ℤ) ≤ 2 * (vpInt p (A.coeff 2) : ℤ) + (vc : ℤ) * 2
          rw [hA2, hvp1]; omega)
      hA0_mem (by change 2 * (vpInt p (A.coeff 0) : ℤ) + (vc : ℤ) * 0 = 2 * (vc : ℤ); rw [hA0]; dsimp only [vc]; omega)
      hA2_mem (by change 2 * (vpInt p (A.coeff 2) : ℤ) + (vc : ℤ) * 2 = 2 * (vc : ℤ); rw [hA2, hvp1]; omega)
      (fun i _ hlt => by omega)
      (fun i hi hgt => absurd (hAhi i (by omega)) (Polynomial.mem_support_iff.mp hi))
    simpa [show (2 : ℤ) * ((2 : ℕ) : ℤ) = 4 by norm_num, mul_assoc] using hres
  · rintro ⟨hbne, hlt⟩
    have hA1_mem : 1 ∈ A.support := Polynomial.mem_support_iff.mpr (by rw [hA1]; exact hbne)
    constructor
    · have hres := dumas_revP_min_span n p vb 1 hp le_rfl b c B hBm hc_ne hAB
        (2 * (vb : ℤ)) 1 2
        (fun i hi => by
          have hi3 : i < 3 := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hi (hAhi i (by omega))
          interval_cases i
          · change 2 * (vb : ℤ) ≤ 1 * (vpInt p (A.coeff 0) : ℤ) + (vb : ℤ) * 0
            rw [hA0]; dsimp only [vc, vb] at hlt ⊢; omega
          · change 2 * (vb : ℤ) ≤ 1 * (vpInt p (A.coeff 1) : ℤ) + (vb : ℤ) * 1
            rw [hA1]; dsimp only [vb]; omega
          · change 2 * (vb : ℤ) ≤ 1 * (vpInt p (A.coeff 2) : ℤ) + (vb : ℤ) * 2
            rw [hA2, hvp1]; omega)
        hA1_mem (by change 1 * (vpInt p (A.coeff 1) : ℤ) + (vb : ℤ) * 1 = 2 * (vb : ℤ); rw [hA1]; dsimp only [vb]; omega)
        hA2_mem (by change 1 * (vpInt p (A.coeff 2) : ℤ) + (vb : ℤ) * 2 = 2 * (vb : ℤ); rw [hA2, hvp1]; omega)
        (fun i _ hlti => by
          have hi0 : i = 0 := by omega
          subst hi0
          change 2 * (vb : ℤ) < 1 * (vpInt p (A.coeff 0) : ℤ) + (vb : ℤ) * 0
          rw [hA0]; dsimp only [vc, vb] at hlt ⊢; omega)
        (fun i hi hgt => absurd (hAhi i (by omega)) (Polynomial.mem_support_iff.mp hi))
      simpa using hres
    · have hres := dumas_revP_min_span n p (vc - vb) 1 hp le_rfl b c B hBm hc_ne hAB
        (vc : ℤ) 0 1
        (fun i hi => by
          have hi3 : i < 3 := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hi (hAhi i (by omega))
          interval_cases i
          · change (vc : ℤ) ≤ 1 * (vpInt p (A.coeff 0) : ℤ) + ((vc - vb : ℕ) : ℤ) * 0
            rw [hA0]; dsimp only [vc]; omega
          · change (vc : ℤ) ≤ 1 * (vpInt p (A.coeff 1) : ℤ) + ((vc - vb : ℕ) : ℤ) * 1
            rw [hA1]; dsimp only [vc, vb] at hlt ⊢; omega
          · change (vc : ℤ) ≤ 1 * (vpInt p (A.coeff 2) : ℤ) + ((vc - vb : ℕ) : ℤ) * 2
            rw [hA2, hvp1]; dsimp only [vc, vb] at hlt ⊢; omega)
        hA0_mem (by change 1 * (vpInt p (A.coeff 0) : ℤ) + ((vc - vb : ℕ) : ℤ) * 0 = (vc : ℤ); rw [hA0]; dsimp only [vc]; omega)
        hA1_mem (by change 1 * (vpInt p (A.coeff 1) : ℤ) + ((vc - vb : ℕ) : ℤ) * 1 = (vc : ℤ); rw [hA1]; dsimp only [vc, vb] at hlt ⊢; omega)
        (fun i _ hlti => by omega)
        (fun i hi hgt => by
          have hi2 : i = 2 := by
            by_contra hne
            exact Polynomial.mem_support_iff.mp hi (hAhi i (by omega))
          subst hi2
          change (vc : ℤ) < 1 * (vpInt p (A.coeff 2) : ℤ) + ((vc - vb : ℕ) : ℤ) * 2
          rw [hA2, hvp1]; dsimp only [vc, vb] at hlt ⊢; omega)
      simpa using hres

private def s2 (k : ℕ) : ℕ := (Nat.digits 2 k).sum

private lemma s2_two_mul (m : ℕ) : s2 (2 * m) = s2 m := by
  by_cases hm : m = 0
  · subst hm; rfl
  · unfold s2
    rw [Nat.digits_def' (by decide) (by omega), List.sum_cons]
    have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [h1, h2, zero_add]

private lemma s2_two_mul_add_one (m : ℕ) : s2 (2 * m + 1) = s2 m + 1 := by
  unfold s2
  rw [Nat.digits_def' (by decide) (by omega), List.sum_cons]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, add_comm]

private lemma s2_succ_le (k : ℕ) : s2 (k + 1) ≤ s2 k + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k = 2 * m := by omega
      rw [hk, s2_two_mul_add_one, s2_two_mul]
    · have hk : k = 2 * m + 1 := by omega
      have h1 : k + 1 = 2 * (m + 1) := by omega
      rw [h1, hk, s2_two_mul, s2_two_mul_add_one]
      have hih := ih m (by omega)
      omega

private lemma s2_add_two_le (k : ℕ) : s2 (k + 2) ≤ s2 k + 1 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = 2 * m := by omega
    have h1 : k + 2 = 2 * (m + 1) := by omega
    rw [h1, hk, s2_two_mul, s2_two_mul]
    exact s2_succ_le m
  · have hk : k = 2 * m + 1 := by omega
    have h1 : k + 2 = 2 * (m + 1) + 1 := by omega
    rw [h1, hk, s2_two_mul_add_one, s2_two_mul_add_one]
    have := s2_succ_le m
    omega

private lemma s2_step_4_mono (q' q : ℕ) (h : q' < q) :
    2 * s2 q + 4 * q' < 2 * s2 q' + 4 * q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q' + d + 1 := ⟨q - q' - 1, by omega⟩
  induction d with
  | zero =>
    simp only [add_zero]
    have := s2_succ_le q'
    omega
  | succ d ih =>
    have := s2_succ_le (q' + d + 1)
    have h1 : q' + (d + 1) + 1 = (q' + d + 1) + 1 := by omega
    rw [h1]
    omega

private lemma s2_step_8_mono (q' q : ℕ) (h : q' < q) :
    4 * s2 q + 8 * q' < 4 * s2 q' + 8 * q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = q' + d + 1 := ⟨q - q' - 1, by omega⟩
  induction d with
  | zero =>
    simp only [add_zero]
    have := s2_succ_le q'
    omega
  | succ d ih =>
    have := s2_succ_le (q' + d + 1)
    have h1 : q' + (d + 1) + 1 = (q' + d + 1) + 1 := by omega
    rw [h1]
    omega

private lemma s2_zero : s2 0 = 0 := by simp [s2]
private lemma s2_one : s2 1 = 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, s2_two_mul_add_one, s2_zero]
private lemma s2_two : s2 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, s2_two_mul, s2_one]
private lemma s2_three : s2 3 = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, s2_two_mul_add_one, s2_one]
private lemma s2_four : s2 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, s2_two_mul, s2_two]
private lemma s2_five : s2 5 = 2 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, s2_two_mul_add_one, s2_two]
private lemma s2_six : s2 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, s2_two_mul, s2_three]
private lemma s2_seven : s2 7 = 3 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, s2_two_mul_add_one, s2_three]

private lemma s2_four_mul_add (q r : ℕ) (hr : r < 4) : s2 (4 * q + r) = s2 q + s2 r := by
  interval_cases r
  · rw [add_zero, show 4 * q = 2 * (2 * q) by omega, s2_two_mul, s2_two_mul, s2_zero, add_zero]
  · rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, s2_two_mul_add_one, s2_two_mul, s2_one]
  · rw [show 4 * q + 2 = 2 * (2 * q + 1) by omega, s2_two_mul, s2_two_mul_add_one, s2_two]
  · rw [show 4 * q + 3 = 2 * (2 * q + 1) + 1 by omega, s2_two_mul_add_one, s2_two_mul_add_one, s2_three]

private lemma s2_eight_mul_add (q r : ℕ) (hr : r < 8) : s2 (8 * q + r) = s2 q + s2 r := by
  have hdiv : 8 * q + r = 4 * (2 * q + r / 4) + (r % 4) := by omega
  rw [hdiv, s2_four_mul_add _ _ (by omega)]
  have hq : s2 (2 * q + r / 4) = s2 q + s2 (r / 4) := by
    have hr2 : r / 4 = 0 ∨ r / 4 = 1 := by omega
    rcases hr2 with h0 | h1
    · rw [h0, add_zero, s2_two_mul, s2_zero, add_zero]
    · rw [h1, s2_two_mul_add_one, s2_one]
  rw [hq]
  have hs : s2 r = s2 (r / 4) + s2 (r % 4) := by
    interval_cases r <;> simp [s2_zero, s2_one, s2_two, s2_three, s2_four, s2_five, s2_six, s2_seven] <;> decide
  omega

private lemma dumas_two_adic (n : ℕ) (b c : ℤ) (B : ℤ[X]) (hBm : B.Monic)
    (hb2 : (2 : ℤ) ∣ b) (hc2 : (2 : ℤ) ∣ c) (hc_ne : c ≠ 0)
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B) :
    let vc := vpInt 2 c
    1 ≤ vc ∧ vc ≤ 3 ∧
    (vc = 1 → 4 ≤ n % 8) ∧
    (vc = 2 → 2 ≤ n % 4) ∧
    (vc = 3 → n % 4 = 3 ∧ b ≠ 0 ∧ vpInt 2 b = 1) := by
  intro vc
  have hvc_ge1 : 1 ≤ vc := (pow_dvd_int_iff 2 Nat.prime_two c hc_ne 1).mp (by simpa using hc2)
  have hvb_ge1 : b ≠ 0 → 1 ≤ vpInt 2 b := fun hbne =>
    (pow_dvd_int_iff 2 Nat.prime_two b hbne 1).mp (by simpa using hb2)
  have hval2 : ∀ k, ((Nat.centralBinom k).factorization 2 : ℤ) = (s2 k : ℤ) := fun k => by
    exact_mod_cast A115257Valuation.central_val k
  have hno_span_ge3 : ∀ (u : ℕ), 3 ≤ u → ∀ (k1 k2 : ℕ), k1 ≤ n → k2 ≤ n → 1 ≤ k2 - k1 →
      (∀ k ≤ n, 2 * (s2 k1 : ℤ) - (u : ℤ) * (k1 : ℤ) ≤ 2 * (s2 k : ℤ) - (u : ℤ) * (k : ℤ)) →
      False := by
    intro u hu k1 k2 _ hk2 hdiff hmin
    have hstep := hmin (k1 + 1) (by omega)
    have hs : (s2 (k1 + 1) : ℤ) ≤ (s2 k1 : ℤ) + 1 := by exact_mod_cast s2_succ_le k1
    have huZ : (3 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    push_cast at hstep
    nlinarith
  have hno_span2_ge2 : ∀ (u : ℕ), 2 ≤ u → ∀ (k1 k2 : ℕ), k1 ≤ n → k2 ≤ n → 2 ≤ k2 - k1 →
      (∀ k ≤ n, 2 * (s2 k1 : ℤ) - (u : ℤ) * (k1 : ℤ) ≤ 2 * (s2 k : ℤ) - (u : ℤ) * (k : ℤ)) →
      False := by
    intro u hu k1 k2 _ hk2 hdiff hmin
    have hstep := hmin (k1 + 2) (by omega)
    have hs : (s2 (k1 + 2) : ℤ) ≤ (s2 k1 : ℤ) + 1 := by exact_mod_cast s2_add_two_le k1
    have huZ : (2 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    push_cast at hstep
    nlinarith
  have hno_span2_half_ge4 : ∀ (u : ℕ), 4 ≤ u → ∀ (k1 k2 : ℕ), k1 ≤ n → k2 ≤ n → 2 ≤ k2 - k1 →
      (∀ k ≤ n, 4 * (s2 k1 : ℤ) - (u : ℤ) * (k1 : ℤ) ≤ 4 * (s2 k : ℤ) - (u : ℤ) * (k : ℤ)) →
      False := by
    intro u hu k1 k2 _ hk2 hdiff hmin
    have hstep := hmin (k1 + 2) (by omega)
    have hs : (s2 (k1 + 2) : ℤ) ≤ (s2 k1 : ℤ) + 1 := by exact_mod_cast s2_add_two_le k1
    have huZ : (4 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu
    push_cast at hstep
    nlinarith
  have hslope2_odd : ∀ k1 k2, k1 ≤ n → k2 ≤ n → 1 ≤ k2 - k1 →
      2 * (s2 k1 : ℤ) - 2 * (k1 : ℤ) = 2 * (s2 k2 : ℤ) - 2 * (k2 : ℤ) →
      (∀ k ≤ n, 2 * (s2 k1 : ℤ) - 2 * (k1 : ℤ) ≤ 2 * (s2 k : ℤ) - 2 * (k : ℤ)) →
      n % 2 = 1 := by
    intro k1 k2 hk1 hk2 hdiff heq hmin
    have hgap : k2 - k1 = 1 := by
      by_contra hne
      exact hno_span2_ge2 2 le_rfl k1 k2 hk1 hk2 (by omega) hmin
    have hk2_eq : k2 = n := by
      by_contra hne
      have hstep := hmin (k1 + 2) (by omega)
      have hs := s2_add_two_le k1
      omega
    have hk1_eq : k1 = n - 1 := by omega
    by_contra heven
    have hn2 : n % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm_pos : 1 ≤ m := by omega
    have h1 : k1 = 2 * (m - 1) + 1 := by omega
    rw [h1, hk2_eq, hm, s2_two_mul_add_one, s2_two_mul] at heq
    have hs := s2_succ_le (m - 1)
    rw [show m - 1 + 1 = m by omega] at hs
    omega
  have hslope1_mod4 : ∀ k1 k2, k1 ≤ n → k2 ≤ n → 1 ≤ k2 - k1 →
      2 * (s2 k1 : ℤ) - (k1 : ℤ) = 2 * (s2 k2 : ℤ) - (k2 : ℤ) →
      (∀ k ≤ n, 2 * (s2 k1 : ℤ) - (k1 : ℤ) ≤ 2 * (s2 k : ℤ) - (k : ℤ)) →
      2 ≤ n % 4 := by
    intro k1 k2 hk1 hk2 hdiff heq hmin
    by_contra hlt
    set q := n / 4
    have h4q_le : 4 * q ≤ n := by omega
    have hmin_at_4q : ∀ k ≤ n, k ≠ 4 * q →
        2 * (s2 (4 * q) : ℤ) - (4 * q : ℤ) < 2 * (s2 k : ℤ) - (k : ℤ) := by
      intro k hk hne
      by_cases hkl : k < 4 * q
      · set q' := k / 4
        set r := k % 4
        have hkeq : k = 4 * q' + r := by omega
        have hr_lt : r < 4 := by omega
        have hqq : q' < q := by omega
        rw [hkeq, s2_four_mul_add q' r hr_lt, show 4 * q = 4 * q + 0 by omega,
          s2_four_mul_add q 0 (by omega)]
        have hstep := s2_step_4_mono q' q hqq
        have hr_nn : r ≤ 2 * s2 r := by
          interval_cases r <;> simp [s2_zero, s2_one, s2_two, s2_three] <;> decide
        rw [s2_zero]
        omega
      · have hkeq : k = 4 * q + 1 := by omega
        rw [hkeq, s2_four_mul_add q 1 (by omega), show 4 * q = 4 * q + 0 by omega,
          s2_four_mul_add q 0 (by omega), s2_one, s2_zero]
        omega
    have h1 := hmin (4 * q) h4q_le
    push_cast at h1
    have hk1_4q : k1 = 4 * q := by
      by_contra hne; linarith [hmin_at_4q k1 hk1 hne]
    have hk2_4q : k2 = 4 * q := by
      by_contra hne; linarith [hmin_at_4q k2 hk2 hne, heq]
    omega
  have hslope_half_mod8 : ∀ k1 k2, k1 ≤ n → k2 ≤ n → 1 ≤ k2 - k1 →
      4 * (s2 k1 : ℤ) - (k1 : ℤ) = 4 * (s2 k2 : ℤ) - (k2 : ℤ) →
      (∀ k ≤ n, 4 * (s2 k1 : ℤ) - (k1 : ℤ) ≤ 4 * (s2 k : ℤ) - (k : ℤ)) →
      4 ≤ n % 8 := by
    intro k1 k2 hk1 hk2 hdiff heq hmin
    by_contra hlt
    set q := n / 8
    have h8q_le : 8 * q ≤ n := by omega
    have hmin_at_8q : ∀ k ≤ n, k ≠ 8 * q →
        4 * (s2 (8 * q) : ℤ) - (8 * q : ℤ) < 4 * (s2 k : ℤ) - (k : ℤ) := by
      intro k hk hne
      by_cases hkl : k < 8 * q
      · set q' := k / 8
        set r := k % 8
        have hkeq : k = 8 * q' + r := by omega
        have hr_lt : r < 8 := by omega
        have hqq : q' < q := by omega
        rw [hkeq, s2_eight_mul_add q' r hr_lt, show 8 * q = 8 * q + 0 by omega,
          s2_eight_mul_add q 0 (by omega)]
        have hstep := s2_step_8_mono q' q hqq
        have hr_nn : r ≤ 4 * s2 r := by
          interval_cases r <;> simp [s2_zero, s2_one, s2_two, s2_three, s2_four, s2_five, s2_six, s2_seven] <;> decide
        rw [s2_zero]
        omega
      · set r := k - 8 * q
        have hkeq : k = 8 * q + r := by omega
        have hr_pos : 1 ≤ r := by omega
        have hr_lt : r < 4 := by omega
        rw [hkeq, s2_eight_mul_add q r (by omega), show 8 * q = 8 * q + 0 by omega,
          s2_eight_mul_add q 0 (by omega), s2_zero]
        have hr_gt : r < 4 * s2 r := by
          interval_cases r <;> simp [s2_one, s2_two, s2_three] <;> decide
        omega
    have h1 := hmin (8 * q) h8q_le
    push_cast at h1
    have hk1_8q : k1 = 8 * q := by
      by_contra hne; linarith [hmin_at_8q k1 hk1 hne]
    have hk2_8q : k2 = 8 * q := by
      by_contra hne; linarith [hmin_at_8q k2 hk2 hne, heq]
    omega
  have hd := dumas_quad_cond n 2 Nat.prime_two b c B hBm hc_ne hAB
  dsimp only at hd
  have hvc_le3 : vc ≤ 3 := by
    by_contra hgt
    by_cases hcase : b = 0 ∨ vc ≤ 2 * vpInt 2 b
    · obtain ⟨k1, k2, hk1, hk2, hdiff, _, hmin⟩ := hd.1 hcase
      simp only [hval2] at hmin
      exact hno_span2_half_ge4 vc (by omega) k1 k2 hk1 hk2 hdiff hmin
    · push_neg at hcase
      obtain ⟨_, ⟨k1, k2, hk1, hk2, hdiff, _, hmin⟩⟩ := hd.2 hcase
      simp only [hval2] at hmin
      have hge3 : 3 ≤ vc - vpInt 2 b := by omega
      exact hno_span_ge3 (vc - vpInt 2 b) hge3 k1 k2 hk1 hk2 hdiff hmin
  refine ⟨hvc_ge1, hvc_le3, ?_, ?_, ?_⟩
  · intro h1
    change vpInt 2 c = 1 at h1
    have hcase : b = 0 ∨ vc ≤ 2 * vpInt 2 b := by
      by_cases hb0 : b = 0
      · exact Or.inl hb0
      · right; have := hvb_ge1 hb0; omega
    obtain ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩ := hd.1 hcase
    simp only [hval2, h1, Nat.cast_one, one_mul] at heq hmin
    exact hslope_half_mod8 k1 k2 hk1 hk2 (by omega) heq hmin
  · intro h2
    change vpInt 2 c = 2 at h2
    have hcase : b = 0 ∨ vc ≤ 2 * vpInt 2 b := by
      by_cases hb0 : b = 0
      · exact Or.inl hb0
      · right; have := hvb_ge1 hb0; omega
    obtain ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩ := hd.1 hcase
    simp only [hval2, h2] at heq hmin
    have heq' : 2 * (s2 k1 : ℤ) - (k1 : ℤ) = 2 * (s2 k2 : ℤ) - (k2 : ℤ) := by omega
    have hmin' : ∀ k ≤ n, 2 * (s2 k1 : ℤ) - (k1 : ℤ) ≤ 2 * (s2 k : ℤ) - (k : ℤ) := fun k hk => by
      have := hmin k hk; omega
    exact hslope1_mod4 k1 k2 hk1 hk2 (by omega) heq' hmin'
  · intro h3
    change vpInt 2 c = 3 at h3
    have hb_case : b ≠ 0 ∧ vpInt 2 b = 1 := by
      by_contra hnot
      have hcase : b = 0 ∨ vc ≤ 2 * vpInt 2 b := by
        by_cases hb0 : b = 0
        · exact Or.inl hb0
        · right
          have hge1 := hvb_ge1 hb0
          have hne1 : vpInt 2 b ≠ 1 := fun h => hnot ⟨hb0, h⟩
          omega
      obtain ⟨k1, k2, hk1, hk2, hdiff, _, hmin⟩ := hd.1 hcase
      simp only [hval2, h3] at hmin
      have hstep := hmin (k1 + 2) (by omega)
      have hs := s2_add_two_le k1
      omega
    obtain ⟨⟨k1, k2, hk1, hk2, hd1, heq1, hmin1⟩, ⟨j1, j2, hj1, hj2, hd2, heq2, hmin2⟩⟩ :=
      hd.2 ⟨hb_case.1, by omega⟩
    simp only [hval2, hb_case.2, h3, show (3 - 1 : ℕ) = 2 by decide] at heq1 hmin1 heq2 hmin2
    have hmod4 : 2 ≤ n % 4 := hslope1_mod4 k1 k2 hk1 hk2 hd1 (by omega) (fun k hk => by have := hmin1 k hk; omega)
    have hodd : n % 2 = 1 := hslope2_odd j1 j2 hj1 hj2 hd2 (by omega) (fun k hk => by have := hmin2 k hk; omega)
    exact ⟨by omega, hb_case.1, hb_case.2⟩

private def legAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n / p + legAux p fuel (n / p)

private def leg (p n : ℕ) : ℕ := legAux p n n

private lemma legAux_indep (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 → legAux p fuel1 n = legAux p fuel2 n := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 n h1 _
    have h0 : n = 0 := by omega
    subst h0
    cases fuel2 <;> simp [legAux]
  | succ f1 ih =>
    intro fuel2 n h1 h2
    cases fuel2 with
    | zero =>
      have h0 : n = 0 := by omega
      subst h0; simp [legAux]
    | succ f2 =>
      simp only [legAux]
      split_ifs with h0
      · rfl
      · congr 1
        have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
        exact ih f2 (n / p) (by omega) (by omega)

private lemma leg_unfold (p n : ℕ) (hp : 2 ≤ p) :
    leg p n = if n = 0 then 0 else n / p + leg p (n / p) := by
  by_cases h0 : n = 0
  · subst h0; rfl
  · unfold leg
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [legAux, Nat.succ_ne_zero, ↓reduceIte]
    congr 1
    have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (by omega) (by omega)
    exact legAux_indep p hp m ((m + 1) / p) ((m + 1) / p) (by omega) le_rfl

private lemma leg_eq_fact (p : ℕ) (hp : p.Prime) (n : ℕ) :
    leg p n = (n.factorial).factorization p := by
  have hmul : (p - 1) * leg p n = n - (Nat.digits p n).sum := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [leg_unfold p 0 hp.two_le]
      · rw [leg_unfold p n hp.two_le, if_neg h0, Nat.digits_def' hp.one_lt (by omega),
          List.sum_cons, mul_add]
        have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
        have hih := ih (n / p) hlt
        have hdle := Nat.digit_sum_le p (n / p)
        have hdiv := Nat.div_add_mod n p
        have hp1 : 1 ≤ p := hp.one_le
        rw [hih]
        have hmul_sub : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
          cases p with
          | zero => omega
          | succ p' => simp [Nat.succ_mul]
        omega
  have hfact := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hp1 (hmul.trans hfact.symm)

private def vpBinom (p k : ℕ) : ℕ := leg p (2 * k) - 2 * leg p k

private lemma vpBinom_eq (p : ℕ) (hp : p.Prime) (k : ℕ) :
    vpBinom p k = (Nat.centralBinom k).factorization p := by
  unfold vpBinom
  rw [leg_eq_fact p hp (2 * k), leg_eq_fact p hp k]
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have h' := congrArg (fun x : ℕ => x.factorization p) h
  simp only [Nat.factorization_mul (Nat.centralBinom_ne_zero k) (Nat.factorial_ne_zero k),
    Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero k) (Nat.factorial_ne_zero k))
      (Nat.factorial_ne_zero k), Finsupp.coe_add, Pi.add_apply] at h'
  omega

private lemma nat_div_mod_unique {p q r n : ℕ} (hr : r < p) (heq : n = p * q + r) :
    n / p = q ∧ n % p = r := by
  have hp : 0 < p := by omega
  have hdm := Nat.div_add_mod n p
  have hml := Nat.mod_lt n hp
  have hq : n / p = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : p * (n / p + 1) ≤ p * q := Nat.mul_le_mul_left p hlt
      rw [mul_add, mul_one] at this; omega
    · have : p * (q + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p hgt
      rw [mul_add, mul_one] at this; omega
  exact ⟨hq, by rw [hq] at hdm; omega⟩

private lemma vpBinom_small_odd (p k : ℕ) (hp : p.Prime) (hodd : 2 < p) (hk : 2 * k < p * p) :
    (Nat.centralBinom k).factorization p = if 2 * (k % p) < p then 0 else 1 := by
  rw [← vpBinom_eq p hp k]
  unfold vpBinom
  have hdiv_lt : ∀ m, m < p * p → m / p < p := fun m hm => by
    by_contra hge
    have h1 : p * p ≤ p * (m / p) := Nat.mul_le_mul_left p (by omega)
    have h2 := Nat.div_add_mod m p
    omega
  have h1 : leg p (2 * k) = (2 * k) / p := by
    rw [leg_unfold p (2 * k) hp.two_le]
    by_cases h0 : 2 * k = 0
    · simp [h0]
    · rw [if_neg h0, leg_unfold p ((2 * k) / p) hp.two_le]
      have hq : (2 * k) / p < p := hdiv_lt (2 * k) hk
      by_cases hq0 : (2 * k) / p = 0
      · simp [hq0]
      · rw [if_neg hq0, Nat.div_eq_of_lt hq, leg_unfold p 0 hp.two_le]; simp
  have h2 : leg p k = k / p := by
    rw [leg_unfold p k hp.two_le]
    by_cases h0 : k = 0
    · simp [h0]
    · rw [if_neg h0, leg_unfold p (k / p) hp.two_le]
      have hq : k / p < p := hdiv_lt k (by omega)
      by_cases hq0 : k / p = 0
      · simp [hq0]
      · rw [if_neg hq0, Nat.div_eq_of_lt hq, leg_unfold p 0 hp.two_le]; simp
  rw [h1, h2]
  have hdiv : 2 * k = p * (2 * (k / p)) + 2 * (k % p) := by
    calc 2 * k = 2 * (p * (k / p) + k % p) := by rw [Nat.div_add_mod]
      _ = p * (2 * (k / p)) + 2 * (k % p) := by ring
  have hrem_lt : k % p < p := Nat.mod_lt k hp.pos
  split_ifs with hr
  · have hq : (2 * k) / p = 2 * (k / p) := (nat_div_mod_unique hr hdiv).1
    omega
  · have hdiv' : 2 * k = p * (2 * (k / p) + 1) + (2 * (k % p) - p) := by
      rw [mul_add, mul_one]; omega
    have hq : (2 * k) / p = 2 * (k / p) + 1 := (nat_div_mod_unique (by omega) hdiv').1
    omega

private lemma dumas_odd_prime_single (n p : ℕ) (hp : p.Prime) (hodd : 2 < p)
    (hsmall : 2 * n < p * p) (b c : ℤ) (B : ℤ[X]) (hBm : B.Monic) (hc_ne : c ≠ 0)
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B) (hvc : vpInt p c = 1) :
    n % p = if (p : ℤ) ∣ b then (p + 7) / 2 else (p + 3) / 2 := by
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega
  set h := (p - 1) / 2
  have hp_eq : p = 2 * h + 1 := by omega
  have hvp_k : ∀ k ≤ n, (Nat.centralBinom k).factorization p = if k % p ≤ h then 0 else 1 := by
    intro k hk
    rw [vpBinom_small_odd p k hp hodd (by omega)]
    split_ifs <;> omega
  have hdvd_n : 1 ≤ (Nat.centralBinom n).factorization p := by
    have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) hAB
    rw [revP_coeff n 0, if_pos (Nat.zero_le n), Nat.sub_zero, mul_coeff_zero] at h0
    have hq0 : (X ^ 2 + C b * X + C c).coeff 0 = c := by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; simp
    rw [hq0] at h0
    have hc_dvd : c ∣ (Nat.centralBinom n : ℤ) ^ 2 := ⟨B.coeff 0, h0⟩
    have hp_dvd_c : (p : ℤ) ∣ c := by
      have := (pow_dvd_int_iff p hp c hc_ne 1).mpr (by omega)
      simpa using this
    have hp_dvd_sq : p ∣ (Nat.centralBinom n) ^ 2 := by
      have := dvd_trans hp_dvd_c hc_dvd
      exact_mod_cast this
    have hp_dvd : p ∣ Nat.centralBinom n := hp.dvd_of_dvd_pow hp_dvd_sq
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp (by simpa using hp_dvd)
  have hr_gt_h : h < n % p := by
    have := hvp_k n le_rfl
    split_ifs at this with hle
    · omega
    · omega
  set q := n / p
  set r := n % p
  have hn_eq : p * q + r = n := Nat.div_add_mod n p
  have hr_lt : r < p := Nat.mod_lt n hp.pos
  set k0 := p * q + h
  have hk0_lt : k0 < n := by omega
  have hk0_rem : k0 % p = h := (nat_div_mod_unique (by omega : h < p) rfl).2
  have hrem_gt_k0 : ∀ k ≤ n, k0 < k → h < k % p := by
    intro k hk hgt
    have hk_eq : k = p * q + (k - p * q) := by omega
    have hrem := (nat_div_mod_unique (by omega : k - p * q < p) hk_eq).2
    omega
  have hvp_k0 : (Nat.centralBinom k0).factorization p = 0 := by
    rw [hvp_k k0 (by omega), if_pos (by omega)]
  have hd := dumas_quad_cond n p hp b c B hBm hc_ne hAB
  dsimp only at hd
  by_cases hpb : (p : ℤ) ∣ b
  · rw [if_pos hpb]
    have hcase : b = 0 ∨ vpInt p c ≤ 2 * vpInt p b := by
      by_cases hb0 : b = 0
      · exact Or.inl hb0
      · right
        have hvb1 : 1 ≤ vpInt p b := (pow_dvd_int_iff p hp b hb0 1).mp (by simpa using hpb)
        omega
    obtain ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩ := hd.1 hcase
    rw [hvc, Nat.cast_one, one_mul] at heq hmin
    have htarget : r = h + 4 := by
      by_contra hne
      by_cases hlt : r < h + 4
      · have hstrict : ∀ k ≤ n, k ≠ k0 →
            4 * ((Nat.centralBinom k0).factorization p : ℤ) - (k0 : ℤ) <
            4 * ((Nat.centralBinom k).factorization p : ℤ) - (k : ℤ) := by
          intro k hk hnek
          rw [hvp_k0]
          by_cases hkl : k < k0
          · have : (0 : ℤ) ≤ ((Nat.centralBinom k).factorization p : ℤ) := Nat.cast_nonneg _
            omega
          · have hrem : h < k % p := hrem_gt_k0 k hk (by omega)
            rw [hvp_k k hk, if_neg (by omega)]
            omega
        have hm0 := hmin k0 (by omega)
        have h1 : k1 = k0 := by by_contra h'; linarith [hstrict k1 hk1 h']
        have h2 : k2 = k0 := by by_contra h'; linarith [hstrict k2 hk2 h', heq]
        omega
      · have hgt : h + 4 < r := by omega
        have hvp_n : (Nat.centralBinom n).factorization p = 1 := by
          rw [hvp_k n le_rfl, if_neg (by omega)]
        have hstrict : ∀ k ≤ n, k ≠ n →
            4 * ((Nat.centralBinom n).factorization p : ℤ) - (n : ℤ) <
            4 * ((Nat.centralBinom k).factorization p : ℤ) - (k : ℤ) := by
          intro k hk hnen
          rw [hvp_n]
          by_cases hkl : k ≤ k0
          · have : (0 : ℤ) ≤ ((Nat.centralBinom k).factorization p : ℤ) := Nat.cast_nonneg _
            omega
          · have hrem : h < k % p := hrem_gt_k0 k hk (by omega)
            rw [hvp_k k hk, if_neg (by omega)]
            omega
        have hmn := hmin n le_rfl
        have h1 : k1 = n := by by_contra h'; linarith [hstrict k1 hk1 h']
        have h2 : k2 = n := by by_contra h'; linarith [hstrict k2 hk2 h', heq]
        omega
    omega
  · rw [if_neg hpb]
    have hbne : b ≠ 0 := fun h0 => hpb (by rw [h0]; exact dvd_zero _)
    have hvb0 : vpInt p b = 0 := by
      by_contra hnz
      exact hpb (by simpa using (pow_dvd_int_iff p hp b hbne 1).mpr (by omega))
    obtain ⟨_, ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩⟩ := hd.2 ⟨hbne, by omega⟩
    rw [hvc, hvb0, Nat.sub_zero, Nat.cast_one, one_mul] at heq hmin
    have htarget : r = h + 2 := by
      by_contra hne
      by_cases hlt : r < h + 2
      · have hr_eq : r = h + 1 := by omega
        have hstrict : ∀ k ≤ n, k ≠ k0 →
            2 * ((Nat.centralBinom k0).factorization p : ℤ) - (k0 : ℤ) <
            2 * ((Nat.centralBinom k).factorization p : ℤ) - (k : ℤ) := by
          intro k hk hnek
          rw [hvp_k0]
          by_cases hkl : k < k0
          · have : (0 : ℤ) ≤ ((Nat.centralBinom k).factorization p : ℤ) := Nat.cast_nonneg _
            omega
          · have hkn : k = n := by omega
            rw [hkn, hvp_k n le_rfl, if_neg (by omega)]
            omega
        have hm0 := hmin k0 (by omega)
        have h1 : k1 = k0 := by by_contra h'; linarith [hstrict k1 hk1 h']
        have h2 : k2 = k0 := by by_contra h'; linarith [hstrict k2 hk2 h', heq]
        omega
      · have hgt : h + 2 < r := by omega
        have hvp_n : (Nat.centralBinom n).factorization p = 1 := by
          rw [hvp_k n le_rfl, if_neg (by omega)]
        have hstrict : ∀ k ≤ n, k ≠ n →
            2 * ((Nat.centralBinom n).factorization p : ℤ) - (n : ℤ) <
            2 * ((Nat.centralBinom k).factorization p : ℤ) - (k : ℤ) := by
          intro k hk hnen
          rw [hvp_n]
          by_cases hkl : k ≤ k0
          · have : (0 : ℤ) ≤ ((Nat.centralBinom k).factorization p : ℤ) := Nat.cast_nonneg _
            omega
          · have hrem : h < k % p := hrem_gt_k0 k hk (by omega)
            rw [hvp_k k hk, if_neg (by omega)]
            omega
        have hmn := hmin n le_rfl
        have h1 : k1 = n := by by_contra h'; linarith [hstrict k1 hk1 h']
        have h2 : k2 = n := by by_contra h'; linarith [hstrict k2 hk2 h', heq]
        omega
    omega

private lemma prime_dvd_choose_self {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ p.choose i := by
  have h := Nat.choose_mul_factorial_mul_factorial (le_of_lt hip)
  have hdvd : p ∣ p.choose i * i.factorial * (p - i).factorial := by
    rw [h]
    exact Nat.dvd_factorial hp.pos le_rfl
  have h1 : ¬ p ∣ i.factorial := fun hd => by
    have := hp.dvd_factorial.mp hd; omega
  have h2 : ¬ p ∣ (p - i).factorial := fun hd => by
    have := hp.dvd_factorial.mp hd; omega
  rcases hp.dvd_mul.mp hdvd with hmul | hlast
  · rcases hp.dvd_mul.mp hmul with hc | hf
    · exact hc
    · exact absurd hf h1
  · exact absurd hlast h2

private lemma freshman_zmod {p : ℕ} (hp : p.Prime) (a b : ZMod p) :
    (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [add_pow, Finset.sum_range_succ]
  rw [show Finset.range p = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
  simp only [pow_zero, one_mul, mul_one, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, Nat.sub_self]
  have hmid : ∑ k ∈ Finset.range m,
      a ^ (k + 1) * b ^ (p - (k + 1)) * (p.choose (k + 1) : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    obtain ⟨t, ht⟩ := prime_dvd_choose_self hp (by omega) (by omega : k + 1 < p)
    have hzp : ((p : ℕ) : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
    rw [ht, Nat.cast_mul, hzp, zero_mul, mul_zero]
  rw [hmid, zero_add, add_comm]

private lemma fermat_zmod {p : ℕ} (hp : p.Prime) (s : ZMod p) : s ^ p = s := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hnat : ∀ n : ℕ, (n : ZMod p) ^ p = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp [zero_pow hp.ne_zero]
    | succ n ih =>
      rw [Nat.cast_succ, freshman_zmod hp, ih, one_pow]
  rw [← ZMod.natCast_zmod_val s]
  exact hnat s.val

private lemma centralBinom_mod_prime {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    ((Nat.centralBinom (p * q + r) : ℕ) : ZMod p) =
      (Nat.centralBinom q : ZMod p) * (Nat.centralBinom r : ZMod p) := by
  have hfresh : ((1 + X : (ZMod p)[X]) ^ p) = 1 + X ^ p := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [add_pow, Finset.sum_range_succ]
    rw [show Finset.range p = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
    simp only [pow_zero, one_mul, mul_one, one_pow, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, Nat.sub_self]
    have hmid : ∑ k ∈ Finset.range m,
        (X : (ZMod p)[X]) ^ (p - (k + 1)) * (p.choose (k + 1) : (ZMod p)[X]) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : k < m := Finset.mem_range.mp hk
      obtain ⟨t, ht⟩ := prime_dvd_choose_self hp (by omega) (by omega : k + 1 < p)
      have hzp : ((p : ℕ) : (ZMod p)[X]) = 0 := by
        have : ((p : ℕ) : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
        rw [← C_eq_natCast, this, C_0]
      rw [ht, Nat.cast_mul, hzp, zero_mul, mul_zero]
    rw [hmid, zero_add, add_comm]
  have hpoly : (1 + X : (ZMod p)[X]) ^ (2 * (p * q + r)) =
      (1 + X ^ p : (ZMod p)[X]) ^ (2 * q) * (1 + X : (ZMod p)[X]) ^ (2 * r) := by
    rw [show 2 * (p * q + r) = p * (2 * q) + 2 * r by ring, pow_add, pow_mul, hfresh]
  have hcoeff_1X : ∀ (m k : ℕ), ((1 + X : (ZMod p)[X]) ^ m).coeff k = (m.choose k : ZMod p) := by
    intro m k
    rw [add_comm, add_pow, finsetSum_coeff]
    by_cases hk : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp [coeff_X_pow]
      · intro i _ hik
        simp only [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
        simp [hik, hik.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · intro i hi
        have hi' : i < m + 1 := Finset.mem_range.mp hi
        simp only [one_pow, mul_one, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
        have hne : i ≠ k := by omega
        simp [hne, hne.symm]
  have hcoeff_1Xp : ∀ (m i : ℕ),
      ((1 + X ^ p : (ZMod p)[X]) ^ m).coeff i =
        if p ∣ i then (m.choose (i / p) : ZMod p) else 0 := by
    intro m i
    rw [add_comm, add_pow, finsetSum_coeff]
    split_ifs with hdvd
    · obtain ⟨t, rfl⟩ := hdvd
      have hdiv : p * t / p = t := Nat.mul_div_cancel_left t hp.pos
      rw [hdiv]
      by_cases ht : t ≤ m
      · rw [Finset.sum_eq_single t]
        · simp [← pow_mul, coeff_X_pow]
        · intro j _ hjt
          simp only [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
          have hne : p * t ≠ p * j := fun h => hjt (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
          simp [hne, hne.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        · intro j hj
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          simp only [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
          have hne : p * t ≠ p * j := fun h => by
            have := Nat.eq_of_mul_eq_mul_left hp.pos h; omega
          simp [hne, hne.symm]
    · refine Finset.sum_eq_zero fun j _ => ?_
      simp only [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
      have hne : i ≠ p * j := fun h => hdvd ⟨j, h⟩
      simp [hne, hne.symm]
  have hres := congrArg (fun P : (ZMod p)[X] => P.coeff (p * q + r)) hpoly
  rw [hcoeff_1X, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hres
  dsimp only at hres
  rw [Finset.sum_eq_single (p * q)] at hres
  · rw [hcoeff_1Xp, if_pos (dvd_mul_right p q), Nat.mul_div_cancel_left q hp.pos,
      Nat.add_sub_cancel_left, hcoeff_1X] at hres
    simpa [Nat.centralBinom_eq_two_mul_choose] using hres
  · intro i hi hne
    have hi_le : i ≤ p * q + r := by rw [Finset.mem_range] at hi; omega
    rw [hcoeff_1Xp, hcoeff_1X]
    split_ifs with hdvd
    · obtain ⟨t, rfl⟩ := hdvd
      have ht_lt : t < q := by
        by_contra hge
        have hgt : q < t := by
          have : t ≠ q := fun h => hne (by rw [h])
          omega
        have : p * (q + 1) ≤ p * t := Nat.mul_le_mul_left p hgt
        rw [mul_add, mul_one] at this
        omega
      have h2r_lt : 2 * r < p * q + r - p * t := by
        have : p * (t + 1) ≤ p * q := Nat.mul_le_mul_left p ht_lt
        rw [mul_add, mul_one] at this
        omega
      rw [Nat.choose_eq_zero_of_lt h2r_lt, Nat.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private def cbinomTbl (p : ℕ) : List ℕ :=
  match p with
  | 3 => [1, 1]
  | 5 => [1, 4, 1]
  | 7 => [1, 4, 1, 1]
  | 11 => [1, 4, 3, 4, 5, 1]
  | 13 => [1, 4, 10, 10, 12, 12, 1]
  | 17 => [1, 4, 2, 9, 4, 9, 2, 4, 1]
  | 19 => [1, 4, 17, 1, 17, 6, 11, 11, 11, 1]
  | 23 => [1, 4, 13, 9, 1, 1, 16, 2, 8, 4, 9, 1]
  | 29 => [1, 4, 7, 23, 28, 23, 16, 13, 7, 24, 9, 20, 20, 5, 1]
  | 31 => [1, 4, 5, 28, 2, 16, 5, 19, 25, 20, 16, 16, 25, 18, 16, 1]
  | 37 => [1, 4, 36, 30, 16, 12, 1, 7, 36, 4, 3, 26, 10, 10, 34, 3, 4, 11, 1]
  | 41 => [1, 4, 36, 31, 21, 36, 33, 21, 16, 36, 18, 32, 1, 8, 32, 36, 5, 25, 2, 25, 1]
  | 43 => [1, 4, 36, 13, 41, 36, 11, 21, 40, 40, 10, 31, 10, 23, 21, 21, 15, 16, 36, 9, 41, 1]
  | _ => []

private def testPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def cbinomSqSmall (p r : ℕ) : ℕ :=
  if 2 * r < p then (cbinomTbl p).getD r 0 else 0

private lemma testPrimes_prime {p : ℕ} (hp : p ∈ testPrimes) : p.Prime := by
  simp only [testPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma cbinomTbl_rec_ok :
    testPrimes.all (fun p =>
      ((cbinomTbl p).getD 0 0 == 1) &&
      (List.range ((p - 1) / 2)).all (fun r =>
        (((r + 1) * (r + 1) * (cbinomTbl p).getD (r + 1) 0) % p ==
          (4 * (2 * r + 1) * (2 * r + 1) * (cbinomTbl p).getD r 0) % p))) = true := by
  decide

private lemma zmod_natCast_mod (a m : ℕ) : ((a % m : ℕ) : ZMod m) = (a : ZMod m) := by
  have h := Nat.div_add_mod a m
  have hm : (m : ZMod m) = 0 := CharP.cast_eq_zero (ZMod m) m
  have hc := congrArg (fun k : ℕ => (k : ZMod m)) h
  simp only [Nat.cast_add, Nat.cast_mul, hm, zero_mul, zero_add] at hc
  exact hc

private def modNatOfInt (z : ℤ) (p : ℕ) : ℕ :=
  if 0 ≤ z then z.natAbs % p else (p - z.natAbs % p) % p

private lemma modNatOfInt_cast (z : ℤ) (p : ℕ) (hp : 0 < p) :
    (modNatOfInt z p : ZMod p) = (z : ZMod p) := by
  unfold modNatOfInt
  split_ifs with hz
  · have h1 : (z.natAbs : ℤ) = z := by omega
    rw [zmod_natCast_mod, ← Int.cast_natCast, h1]
  · have h1 : -((z.natAbs : ℕ) : ℤ) = z := by omega
    have hz_cast : (z : ZMod p) = -((z.natAbs : ℕ) : ZMod p) := by
      calc (z : ZMod p) = ((-((z.natAbs : ℕ) : ℤ) : ℤ) : ZMod p) := by rw [h1]
        _ = -((z.natAbs : ℕ) : ZMod p) := by rw [Int.cast_neg, Int.cast_natCast]
    rw [zmod_natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt z.natAbs hp)),
      CharP.cast_eq_zero (ZMod p) p, zero_sub, zmod_natCast_mod, hz_cast]

private lemma cbinomSqSmall_cast {p : ℕ} (hp_mem : p ∈ testPrimes) {r : ℕ} (hr : r < p) :
    (cbinomSqSmall p r : ZMod p) = (Nat.centralBinom r : ZMod p) ^ 2 := by
  have hp : p.Prime := testPrimes_prime hp_mem
  haveI : Fact p.Prime := ⟨hp⟩
  unfold cbinomSqSmall
  split_ifs with hhalf
  · have hrow := List.all_eq_true.mp cbinomTbl_rec_ok p hp_mem
    rw [Bool.and_eq_true, beq_iff_eq] at hrow
    have hind : ∀ k : ℕ, 2 * k < p →
        ((cbinomTbl p).getD k 0 : ZMod p) = (Nat.centralBinom k : ZMod p) ^ 2 := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hrow.1]; simp [Nat.centralBinom]
      | succ k ih =>
        intro hk
        have hk_lt : k < (p - 1) / 2 := by omega
        have hstep := List.all_eq_true.mp hrow.2 k (List.mem_range.mpr hk_lt)
        rw [beq_iff_eq] at hstep
        have hstepZ : (((k + 1) * (k + 1) * (cbinomTbl p).getD (k + 1) 0 : ℕ) : ZMod p) =
            ((4 * (2 * k + 1) * (2 * k + 1) * (cbinomTbl p).getD k 0 : ℕ) : ZMod p) := by
          rw [← zmod_natCast_mod, hstep, zmod_natCast_mod]
        have hcb := congrArg (fun x : ℕ => (x : ZMod p) ^ 2) (Nat.succ_mul_centralBinom_succ k)
        have hih := ih (by omega)
        have hmul_eq : ((k + 1 : ℕ) : ZMod p) ^ 2 * ((cbinomTbl p).getD (k + 1) 0 : ZMod p) =
            ((k + 1 : ℕ) : ZMod p) ^ 2 * (Nat.centralBinom (k + 1) : ZMod p) ^ 2 := by
          push_cast at hstepZ hcb ⊢
          rw [mul_pow, mul_pow, ← hih] at hcb
          calc ((k : ZMod p) + 1) ^ 2 * ((cbinomTbl p).getD (k + 1) 0 : ZMod p)
              = ((k : ZMod p) + 1) * ((k : ZMod p) + 1) * ((cbinomTbl p).getD (k + 1) 0 : ZMod p) := by ring
            _ = 4 * (2 * (k : ZMod p) + 1) * (2 * (k : ZMod p) + 1) * ((cbinomTbl p).getD k 0 : ZMod p) := hstepZ
            _ = (2 * (2 * (k : ZMod p) + 1)) ^ 2 * ((cbinomTbl p).getD k 0 : ZMod p) := by ring
            _ = ((k : ZMod p) + 1) ^ 2 * (Nat.centralBinom (k + 1) : ZMod p) ^ 2 := hcb.symm
        have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        exact mul_left_cancel₀ (pow_ne_zero 2 hk1_ne) hmul_eq
    exact hind r hhalf
  · have hdvd_cb : p ∣ Nat.centralBinom r := by
      have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * r - r = r by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
      have hdvd : p ∣ Nat.centralBinom r * r.factorial * r.factorial := by
        rw [h]
        exact Nat.dvd_factorial hp.pos (by omega)
      have hnf : ¬ p ∣ r.factorial := fun hd => by
        have := hp.dvd_factorial.mp hd; omega
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · rcases hp.dvd_mul.mp h1 with hc | hf
        · exact hc
        · exact absurd hf hnf
      · exact absurd h2 hnf
    have h0 : (Nat.centralBinom r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd_cb
    rw [h0, zero_pow (by decide), Nat.cast_zero]

private def cbinomSqModAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if k = 0 then 1
    else (cbinomSqModAux p fuel (k / p) * cbinomSqSmall p (k % p)) % p

private def cbinomSqMod (p k : ℕ) : ℕ := cbinomSqModAux p k k

private lemma cbinomSqModAux_cast {p : ℕ} (hp_mem : p ∈ testPrimes) :
    ∀ fuel k, k ≤ fuel → (cbinomSqModAux p fuel k : ZMod p) = (Nat.centralBinom k : ZMod p) ^ 2 := by
  have hp : p.Prime := testPrimes_prime hp_mem
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [cbinomSqModAux, Nat.centralBinom]
  | succ fuel ih =>
    intro k hk
    simp only [cbinomSqModAux]
    split_ifs with h0
    · subst h0; simp [Nat.centralBinom]
    · have hlt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
      rw [zmod_natCast_mod, Nat.cast_mul, ih (k / p) (by omega),
        cbinomSqSmall_cast hp_mem (Nat.mod_lt k hp.pos)]
      have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
      have hcb := centralBinom_mod_prime hp (k / p) (k % p) (Nat.mod_lt k hp.pos)
      rw [hdiv] at hcb
      rw [hcb, mul_pow]

private lemma cbinomSqMod_cast {p : ℕ} (hp_mem : p ∈ testPrimes) (k : ℕ) :
    (cbinomSqMod p k : ZMod p) = (Nat.centralBinom k : ZMod p) ^ 2 :=
  cbinomSqModAux_cast hp_mem k k le_rfl

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e =>
    if e = 0 then 1 % m
    else
      let half := powModAux m fuel ((a * a) % m) (e / 2)
      if e % 2 = 1 then (half * a) % m else half

private def powMod (a e m : ℕ) : ℕ := powModAux m e (a % m) e

private lemma powModAux_cast (m : ℕ) :
    ∀ fuel a e, e ≤ fuel → (powModAux m fuel a e : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e he
    have he0 : e = 0 := by omega
    subst he0; simp [powModAux, zmod_natCast_mod]
  | succ fuel ih =>
    intro a e he
    simp only [powModAux]
    split_ifs with h0 hodd
    · subst h0; simp [zmod_natCast_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
      rw [zmod_natCast_mod, Nat.cast_mul, ih ((a * a) % m) (e / 2) (by omega),
        zmod_natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, ← pow_succ]
      congr 1; omega
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by decide)
      rw [ih ((a * a) % m) (e / 2) (by omega), zmod_natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
      congr 1; omega

private lemma powMod_cast (a e m : ℕ) : (powMod a e m : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_cast m e (a % m) e le_rfl, zmod_natCast_mod]

private def smallSumLoop (p s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | steps + 1, i, sp, acc =>
    smallSumLoop p s steps (i + 1) ((sp * s) % p) ((acc + cbinomSqSmall p i * sp) % p)

private def smallSum (p s rem : ℕ) : ℕ := smallSumLoop p s (rem + 1) 0 (1 % p) 0

private lemma smallSumLoop_cast {p : ℕ} (hp_mem : p ∈ testPrimes) (s : ℕ) :
    ∀ (steps i sp acc : ℕ), i + steps ≤ p →
      (sp : ZMod p) = (s : ZMod p) ^ i →
      (smallSumLoop p s steps i sp acc : ZMod p) =
        (acc : ZMod p) + ∑ j ∈ Finset.range steps,
          ((Nat.centralBinom (i + j) : ZMod p) ^ 2) * (s : ZMod p) ^ (i + j) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _; simp [smallSumLoop]
  | succ steps ih =>
    intro i sp acc hle hsp
    simp only [smallSumLoop]
    have hsp' : (((sp * s) % p : ℕ) : ZMod p) = (s : ZMod p) ^ (i + 1) := by
      rw [zmod_natCast_mod, Nat.cast_mul, hsp, pow_succ]
    rw [ih (i + 1) ((sp * s) % p) ((acc + cbinomSqSmall p i * sp) % p) (by omega) hsp']
    rw [zmod_natCast_mod, Nat.cast_add, Nat.cast_mul,
      cbinomSqSmall_cast hp_mem (by omega), hsp, Finset.sum_range_succ']
    have hcongr : ∑ x ∈ Finset.range steps,
          (Nat.centralBinom (i + 1 + x) : ZMod p) ^ 2 * (s : ZMod p) ^ (i + 1 + x) =
        ∑ x ∈ Finset.range steps,
          (Nat.centralBinom (i + (x + 1)) : ZMod p) ^ 2 * (s : ZMod p) ^ (i + (x + 1)) := by
      refine Finset.sum_congr rfl fun x _ => by rw [show i + 1 + x = i + (x + 1) by omega]
    rw [hcongr, Nat.add_zero]
    ring

private lemma smallSum_cast {p : ℕ} (hp_mem : p ∈ testPrimes) (s rem : ℕ) (hrem : rem < p) :
    (smallSum p s rem : ZMod p) =
      ∑ j ∈ Finset.range (rem + 1), ((Nat.centralBinom j : ZMod p) ^ 2) * (s : ZMod p) ^ j := by
  unfold smallSum
  have h := smallSumLoop_cast hp_mem s (rem + 1) 0 (1 % p) 0 (by omega) (by simp [zmod_natCast_mod])
  simpa using h

private def evalPnModAux (p s : ℕ) : ℕ → ℕ → ℕ
  | 0, n => smallSum p s (n % p)
  | fuel + 1, n =>
    let q := n / p
    let rem := n % p
    if q = 0 then smallSum p s rem
    else (evalPnModAux p s fuel (q - 1) * smallSum p s (p - 1) +
      cbinomSqMod p q * powMod s q p * smallSum p s rem) % p

private def evalPnMod (p s n : ℕ) : ℕ := evalPnModAux p s n n

private lemma evalPnModAux_cast {p : ℕ} (hp_mem : p ∈ testPrimes) (s : ℕ) :
    ∀ fuel n, n ≤ fuel →
      (evalPnModAux p s fuel n : ZMod p) =
        ∑ k ∈ Finset.range (n + 1), ((Nat.centralBinom k : ZMod p) ^ 2) * (s : ZMod p) ^ k := by
  have hp : p.Prime := testPrimes_prime hp_mem
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp only [evalPnModAux, Nat.zero_mod]
    exact smallSum_cast hp_mem s 0 hp.pos
  | succ fuel ih =>
    intro n hn
    simp only [evalPnModAux]
    set q := n / p
    set rem := n % p
    have hrem : rem < p := Nat.mod_lt n hp.pos
    have hn_eq : n = p * q + rem := (Nat.div_add_mod n p).symm
    split_ifs with hq0
    · have hnr : n = rem := by rw [hn_eq, hq0, mul_zero, zero_add]
      rw [hnr]
      exact smallSum_cast hp_mem s rem hrem
    · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hn_pos : 0 < n := by
        have h1 : p * 1 ≤ p * q := Nat.mul_le_mul_left p hq_pos
        have := hp.pos
        omega
      have hq_lt : q - 1 < n := by
        have hlt : q < n := Nat.div_lt_self hn_pos hp.one_lt
        omega
      rw [zmod_natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        ih (q - 1) (by omega), smallSum_cast hp_mem s (p - 1) (by have := hp.two_le; omega),
        cbinomSqMod_cast hp_mem q, powMod_cast s q p, smallSum_cast hp_mem s rem hrem]
      rw [show p - 1 + 1 = p by have := hp.pos; omega, show q - 1 + 1 = q by omega]
      let f : ℕ → ZMod p := fun k => (Nat.centralBinom k : ZMod p) ^ 2 * (s : ZMod p) ^ k
      change (∑ j ∈ Finset.range q, f j) * (∑ i ∈ Finset.range p, f i) +
          f q * (∑ i ∈ Finset.range (rem + 1), f i) =
        ∑ k ∈ Finset.range (n + 1), f k
      have hf_mul : ∀ j i, i < p → f (p * j + i) = f j * f i := by
        intro j i hi
        dsimp only [f]
        rw [centralBinom_mod_prime hp j i hi, mul_pow, pow_add, pow_mul, fermat_zmod hp]
        ring
      have hsplit : ∑ k ∈ Finset.range (n + 1), f k =
          (∑ k ∈ Finset.range (p * q), f k) + ∑ i ∈ Finset.range (rem + 1), f (p * q + i) := by
        rw [show n + 1 = p * q + (rem + 1) by omega, Finset.sum_range_add]
      rw [hsplit]
      have htail : ∑ i ∈ Finset.range (rem + 1), f (p * q + i) =
          f q * ∑ i ∈ Finset.range (rem + 1), f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < p := by rw [Finset.mem_range] at hi; omega
        exact hf_mul q i hi'
      have hhead : ∀ m : ℕ, ∑ k ∈ Finset.range (p * m), f k =
          (∑ j ∈ Finset.range m, f j) * (∑ i ∈ Finset.range p, f i) := by
        intro m
        induction m with
        | zero => simp
        | succ m' ihm =>
          rw [mul_add, mul_one, Finset.sum_range_add, ihm, Finset.sum_range_succ, add_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          exact hf_mul m' i (Finset.mem_range.mp hi)
      rw [hhead q, htail]

private lemma lucas_contradiction {n p s : ℕ} (hp_mem : p ∈ testPrimes)
    (hs1 : 1 ≤ s) (hsp : s < p) (b c : ℤ) (B : ℤ[X])
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hroot : (modNatOfInt c p * s * s + modNatOfInt b p * s + 1) % p = 0)
    (hne : evalPnMod p s n ≠ 0) : False := by
  have hp : p.Prime := testPrimes_prime hp_mem
  haveI : Fact p.Prime := ⟨hp⟩
  have hs_ne : (s : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set r : ZMod p := (s : ZMod p)⁻¹
  have hsr : (s : ZMod p) * r = 1 := mul_inv_cancel₀ hs_ne
  have hrootZ : (c : ZMod p) * (s : ZMod p) ^ 2 + (b : ZMod p) * (s : ZMod p) + 1 = 0 := by
    have hdvd : p ∣ (modNatOfInt c p * s * s + modNatOfInt b p * s + 1) := Nat.dvd_of_mod_eq_zero hroot
    have h0 : ((modNatOfInt c p * s * s + modNatOfInt b p * s + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      modNatOfInt_cast c p hp.pos, modNatOfInt_cast b p hp.pos] at h0
    simpa [sq, mul_assoc] using h0
  have hAeval : ((X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom (ZMod p))).eval r = 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [eq_intCast]
    have h1 : r ^ 2 + (b : ZMod p) * r + (c : ZMod p) =
        r ^ 2 * ((c : ZMod p) * (s : ZMod p) ^ 2 + (b : ZMod p) * (s : ZMod p) + 1) := by
      have hsr2 : r ^ 2 * (s : ZMod p) ^ 2 = 1 := by
        rw [← mul_pow, mul_comm, hsr, one_pow]
      have hsr1 : r ^ 2 * (s : ZMod p) = r := by
        rw [sq, mul_assoc, mul_comm r (s : ZMod p), hsr, mul_one]
      calc r ^ 2 + (b : ZMod p) * r + (c : ZMod p)
          = (c : ZMod p) * 1 + (b : ZMod p) * r + r ^ 2 := by ring
        _ = (c : ZMod p) * (r ^ 2 * (s : ZMod p) ^ 2) + (b : ZMod p) * (r ^ 2 * (s : ZMod p)) + r ^ 2 := by
            rw [hsr2, hsr1]
        _ = r ^ 2 * ((c : ZMod p) * (s : ZMod p) ^ 2 + (b : ZMod p) * (s : ZMod p) + 1) := by ring
    rw [h1, hrootZ, mul_zero]
  have hFeval : ((revP n).map (Int.castRingHom (ZMod p))).eval r = 0 := by
    rw [hAB, Polynomial.map_mul, eval_mul, hAeval, zero_mul]
  have hPeval : ∑ k ∈ Finset.range (n + 1), ((Nat.centralBinom k : ZMod p) ^ 2) * (s : ZMod p) ^ k = 0 := by
    have hmul : (s : ZMod p) ^ n * ((revP n).map (Int.castRingHom (ZMod p))).eval r = 0 := by
      rw [hFeval, mul_zero]
    rw [← hmul]
    have hFsum : ((revP n).map (Int.castRingHom (ZMod p))).eval r =
        ∑ i ∈ Finset.range (n + 1), ((Nat.centralBinom (n - i) : ZMod p) ^ 2) * r ^ i := by
      unfold revP
      rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X]
      simp only [map_pow, map_natCast, eq_intCast]
    rw [hFsum, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun i => (s : ZMod p) ^ n * (((Nat.centralBinom (n - i) : ZMod p) ^ 2) * r ^ i)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by rw [Finset.mem_range] at hk; omega
    have h1 : n - (n + 1 - 1 - k) = k := by omega
    have h2 : n + 1 - 1 - k = n - k := by omega
    rw [h1, h2]
    have hpow : (s : ZMod p) ^ n * r ^ (n - k) = (s : ZMod p) ^ k := by
      have hsn : (s : ZMod p) ^ n = (s : ZMod p) ^ k * (s : ZMod p) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk']
      rw [hsn, mul_assoc, ← mul_pow, hsr, one_pow, mul_one]
    calc (Nat.centralBinom k : ZMod p) ^ 2 * (s : ZMod p) ^ k
        = (Nat.centralBinom k : ZMod p) ^ 2 * ((s : ZMod p) ^ n * r ^ (n - k)) := by rw [hpow]
      _ = (s : ZMod p) ^ n * ((Nat.centralBinom k : ZMod p) ^ 2 * r ^ (n - k)) := by ring
  have heval_zero : (evalPnMod p s n : ZMod p) = 0 := by
    unfold evalPnMod
    rw [evalPnModAux_cast hp_mem s n n le_rfl]
    exact hPeval
  have heval_lt : evalPnMod p s n < p := by
    have hss_lt : ∀ m, smallSum p s m < p := fun m => by
      have hloop : ∀ steps i sp acc, acc < p → smallSumLoop p s steps i sp acc < p := by
        intro steps
        induction steps with
        | zero => intro _ _ _ ha; exact ha
        | succ steps ih =>
          intro i sp acc _
          exact ih _ _ _ (Nat.mod_lt _ hp.pos)
      exact hloop _ _ _ _ hp.pos
    unfold evalPnMod
    cases n with
    | zero => exact hss_lt 0
    | succ m =>
      simp only [evalPnModAux]
      split_ifs
      · exact hss_lt _
      · exact Nat.mod_lt _ hp.pos
  have hdvd : p ∣ evalPnMod p s n := (ZMod.natCast_eq_zero_iff _ p).mp heval_zero
  have hpos : 0 < evalPnMod p s n := Nat.pos_of_ne_zero hne
  have := Nat.le_of_dvd hpos hdvd
  omega

private def allC : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (18, 6, [(3, 2)]), (20, 6, [(5, 1)]), (22, 6, [(11, 1)]),
  (24, 6, [(3, 1)]), (26, 6, [(13, 1)]), (28, 6, [(7, 1)]),
  (30, 6, [(3, 1), (5, 1)]), (34, 6, [(17, 1)]), (36, 6, [(3, 2)]),
  (38, 6, [(19, 1)]), (40, 6, [(5, 1)]), (42, 6, [(3, 1), (7, 1)]),
  (44, 6, [(11, 1)]), (46, 6, [(23, 1)]), (50, 6, [(5, 2)]),
  (52, 6, [(13, 1)]), (54, 6, [(3, 3)]), (56, 6, [(7, 1)]),
  (58, 6, [(29, 1)]), (60, 6, [(3, 1), (5, 1)]), (62, 6, [(31, 1)]),
  (66, 10, [(3, 1), (11, 1)]), (68, 10, [(17, 1)]), (70, 10, [(5, 1), (7, 1)]),
  (72, 10, [(3, 2)]), (74, 10, [(37, 1)]), (76, 10, [(19, 1)]),
  (78, 10, [(3, 1), (13, 1)]), (82, 10, [(41, 1)]), (84, 10, [(3, 1), (7, 1)]),
  (86, 10, [(43, 1)]), (88, 10, [(11, 1)]), (90, 10, [(3, 2), (5, 1)]),
  (92, 10, [(23, 1)]), (94, 10, [(47, 1)]), (98, 10, [(7, 2)]),
  (100, 10, [(5, 2)]), (102, 18, [(3, 1), (17, 1)]), (104, 18, [(13, 1)]),
  (106, 18, [(53, 1)]), (108, 18, [(3, 3)]), (110, 18, [(5, 1), (11, 1)]),
  (114, 18, [(3, 1), (19, 1)]), (116, 18, [(29, 1)]), (118, 18, [(59, 1)]),
  (120, 18, [(3, 1), (5, 1)]), (122, 18, [(61, 1)]), (124, 18, [(31, 1)]),
  (126, 18, [(3, 2), (7, 1)]), (130, 18, [(5, 1), (13, 1)]), (132, 18, [(3, 1), (11, 1)]),
  (134, 18, [(67, 1)]), (136, 18, [(17, 1)]), (138, 18, [(3, 1), (23, 1)]),
  (140, 18, [(5, 1), (7, 1)]), (142, 18, [(71, 1)]), (146, 32, [(73, 1)]),
  (148, 32, [(37, 1)]), (150, 32, [(3, 1), (5, 2)]), (152, 32, [(19, 1)]),
  (154, 32, [(7, 1), (11, 1)]), (156, 32, [(3, 1), (13, 1)]), (158, 32, [(79, 1)]),
  (162, 32, [(3, 4)]), (164, 32, [(41, 1)]), (166, 32, [(83, 1)]),
  (168, 32, [(3, 1), (7, 1)]), (170, 32, [(5, 1), (17, 1)]), (172, 32, [(43, 1)]),
  (174, 32, [(3, 1), (29, 1)]), (178, 32, [(89, 1)]), (180, 32, [(3, 2), (5, 1)]),
  (182, 49, [(7, 1), (13, 1)]), (184, 49, [(23, 1)]), (186, 49, [(3, 1), (31, 1)]),
  (188, 49, [(47, 1)]), (190, 49, [(5, 1), (19, 1)]), (194, 49, [(97, 1)]),
  (196, 49, [(7, 2)]), (198, 49, [(3, 2), (11, 1)]), (200, 49, [(5, 2)]),
  (202, 87, [(101, 1)]), (204, 87, [(3, 1), (17, 1)]), (206, 87, [(103, 1)]),
  (210, 87, [(3, 1), (5, 1), (7, 1)]), (212, 87, [(53, 1)]), (214, 87, [(107, 1)]),
  (216, 87, [(3, 3)]), (218, 87, [(109, 1)]), (220, 87, [(5, 1), (11, 1)]),
  (222, 144, [(3, 1), (37, 1)]), (226, 144, [(113, 1)]), (228, 144, [(3, 1), (19, 1)]),
  (230, 144, [(5, 1), (23, 1)]), (232, 144, [(29, 1)]), (234, 233, [(3, 2), (13, 1)]),
  (236, 233, [(59, 1)]), (238, 233, [(7, 1), (17, 1)]), (242, 327, [(11, 2)]),
  (244, 327, [(61, 1)]), (246, 522, [(3, 1), (41, 1)]), (248, 522, [(31, 1)]),
  (250, 727, [(5, 3)]), (252, 1151, [(3, 2), (7, 1)]), (254, 2508, [(127, 1)])
]

private def oddPrimes127 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private lemma oddPrimes127_prime {p : ℕ} (hp : p ∈ oddPrimes127) : p.Prime := by
  simp only [oddPrimes127, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def checkAllCRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun j =>
    let ca := lo + j
    if decide (18 ≤ ca) && decide (ca ≤ 254) && (ca % 2 == 0) && (ca % 16 != 0) then
      allC.any (fun x => (x.1 == ca) && (x.2.1 == bucketN0 ca))
    else true)

private def checkAllCFacOne (x : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  x.2.2.all (fun pe =>
    (oddPrimes127.any (fun q => q == pe.1)) && decide (2 < pe.1) && decide (1 ≤ pe.2) &&
    (x.1 % (pe.1 ^ pe.2) == 0) && (x.1 % (pe.1 ^ (pe.2 + 1)) != 0))

private lemma checkAllCR1 : checkAllCRange 0 64 = true := by decide +kernel
private lemma checkAllCR2 : checkAllCRange 64 64 = true := by decide +kernel
private lemma checkAllCR3 : checkAllCRange 128 64 = true := by decide +kernel
private lemma checkAllCR4 : checkAllCRange 192 64 = true := by decide +kernel
private lemma checkAllCF1 : (allC.take 55).all checkAllCFacOne = true := by decide +kernel
private lemma checkAllCF2 : (allC.drop 55).all checkAllCFacOne = true := by decide +kernel

private lemma allC_fac_ok : ∀ x ∈ allC, checkAllCFacOne x = true := by
  intro x hx
  have hsp : allC = allC.take 55 ++ allC.drop 55 := (List.take_append_drop 55 allC).symm
  rw [hsp, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact List.all_eq_true.mp checkAllCF1 x h1
  · exact List.all_eq_true.mp checkAllCF2 x h2

private lemma allC_complete {ca : ℕ} (hlo : 18 ≤ ca) (hhi : ca ≤ 254)
    (heven : 2 ∣ ca) (hnot16 : ¬ 16 ∣ ca) :
    ∃ fac, (ca, bucketN0 ca, fac) ∈ allC ∧
      ∀ pe ∈ fac, pe.1.Prime ∧ 2 < pe.1 ∧ 1 ≤ pe.2 ∧
        pe.1 ^ pe.2 ∣ ca ∧ ¬ pe.1 ^ (pe.2 + 1) ∣ ca := by
  have h1 : (if decide (18 ≤ ca) && decide (ca ≤ 254) && (ca % 2 == 0) && (ca % 16 != 0) then
      allC.any (fun x => (x.1 == ca) && (x.2.1 == bucketN0 ca)) else true) = true := by
    by_cases hc1 : ca < 64
    · have h := List.all_eq_true.mp checkAllCR1 ca (List.mem_range.mpr hc1)
      dsimp only at h
      rwa [Nat.zero_add] at h
    by_cases hc2 : ca < 128
    · have h := List.all_eq_true.mp checkAllCR2 (ca - 64) (List.mem_range.mpr (by omega))
      dsimp only at h
      rwa [show 64 + (ca - 64) = ca by omega] at h
    by_cases hc3 : ca < 192
    · have h := List.all_eq_true.mp checkAllCR3 (ca - 128) (List.mem_range.mpr (by omega))
      dsimp only at h
      rwa [show 128 + (ca - 128) = ca by omega] at h
    · have h := List.all_eq_true.mp checkAllCR4 (ca - 192) (List.mem_range.mpr (by omega))
      dsimp only at h
      rwa [show 192 + (ca - 192) = ca by omega] at h
  have hcond : (decide (18 ≤ ca) && decide (ca ≤ 254) && (ca % 2 == 0) && (ca % 16 != 0)) = true := by
    have hm2 : ca % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
    have hm16 : ca % 16 ≠ 0 := fun h => hnot16 (Nat.dvd_of_mod_eq_zero h)
    simp [hlo, hhi, hm2, hm16]
  rw [if_pos hcond, List.any_eq_true] at h1
  rcases h1 with ⟨⟨ca', n0', fac⟩, hmem, heq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨hca, hn0⟩
  rw [hca, hn0] at hmem
  refine ⟨fac, hmem, fun pe hpe => ?_⟩
  have h2 := allC_fac_ok (ca, bucketN0 ca, fac) hmem
  have h3 := List.all_eq_true.mp h2 pe hpe
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h3
  have hp_prime : pe.1.Prime := by
    rcases List.any_eq_true.mp h3.1.1.1.1 with ⟨q, hq_mem, hq_eq⟩
    rw [beq_iff_eq] at hq_eq
    rw [← hq_eq]
    exact oddPrimes127_prime hq_mem
  exact ⟨hp_prime, h3.1.1.1.2, h3.1.1.2,
    Nat.dvd_of_mod_eq_zero h3.1.2, fun hd => h3.2 (Nat.mod_eq_zero_of_dvd hd)⟩

private def dumasKeys : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 2), (3, 1, 1), (3, 3, 2), (3, 2, 1), (3, 3, 1), (3, 4, 1),
   (5, 1, 2), (5, 1, 1), (5, 3, 2), (5, 2, 1), (5, 3, 1),
   (7, 1, 2), (7, 1, 1), (7, 2, 1),
   (11, 1, 2), (11, 1, 1), (11, 2, 1)]

private abbrev DState := List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

private def dumasInit : DState :=
  dumasKeys.map fun x => (x.1, x.2.1, x.2.2, x.2.1 * 1150, 0, 0)

private def dumasStepOne (n v3 v5 v7 v11 : ℕ) (entry : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (p, u, v, mn, L, R) := entry
  let vp := if p = 3 then v3 else if p = 5 then v5 else if p = 7 then v7 else v11
  let val := 2 * v * vp + u * (1150 - n)
  if val < mn then (p, u, v, val, n, n)
  else if val = mn then (p, u, v, mn, L, n)
  else entry

private def dumasStep (n : ℕ) (st : DState) : DState :=
  let v3 := vpBinom 3 n
  let v5 := vpBinom 5 n
  let v7 := vpBinom 7 n
  let v11 := vpBinom 11 n
  st.map (dumasStepOne n v3 v5 v7 v11)

private def findDumas (p u v : ℕ) : DState → Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => none
  | x :: xs =>
    if (x.1 == p) && (x.2.1 == u) && (x.2.2.1 == v) then some x else findDumas p u v xs

private lemma findDumas_some {p u v : ℕ} {st : DState} {x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : findDumas p u v st = some x) :
    x ∈ st ∧ x.1 = p ∧ x.2.1 = u ∧ x.2.2.1 = v := by
  induction st with
  | nil => simp [findDumas] at h
  | cons y ys ih =>
    simp only [findDumas] at h
    split_ifs at h with hcond
    · cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨List.mem_cons_self, hcond.1.1, hcond.1.2, hcond.2⟩
    · obtain ⟨hmem, h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem y hmem, h1, h2, h3⟩

private def dumasSpan (st : DState) (p u v : ℕ) : ℕ :=
  match findDumas p u v st with
  | some x => x.2.2.2.2.2 - x.2.2.2.2.1
  | none => 999

private def vpNatSmall (p n : ℕ) : ℕ :=
  if n = 0 then 999
  else if n % p != 0 then 0
  else if (n / p) % p != 0 then 1
  else if (n / p / p) % p != 0 then 2
  else if (n / p / p / p) % p != 0 then 3
  else 4

private lemma vpNatSmall_eq {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) (hle : x.natAbs ≤ 30) :
    vpNatSmall p x.natAbs = vpInt p x := by
  unfold vpNatSmall vpInt
  have hna : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  rw [if_neg hna]
  have hstep : ∀ m, m ≠ 0 → (m % p = 0 ↔ 1 ≤ m.factorization p) := fun m hm => by
    rw [← Nat.dvd_iff_mod_eq_zero, ← hp.pow_dvd_iff_le_factorization hm, pow_one]
  by_cases h1 : x.natAbs % p ≠ 0
  · rw [if_pos (bne_iff_ne.mpr h1)]
    have : ¬ (1 ≤ x.natAbs.factorization p) := fun h => h1 ((hstep x.natAbs hna).mpr h)
    omega
  · push_neg at h1
    rw [if_neg (by simp [h1])]
    have hd1 : p ∣ x.natAbs := Nat.dvd_of_mod_eq_zero h1
    have hq1_ne : x.natAbs / p ≠ 0 := by
      obtain ⟨q, hq⟩ := hd1
      have : q ≠ 0 := fun h0 => hna (by rw [hq, h0, mul_zero])
      rw [hq, Nat.mul_div_cancel_left q hp.pos]; exact this
    have hf1 : x.natAbs.factorization p = (x.natAbs / p).factorization p + 1 := by
      obtain ⟨q, hq⟩ := hd1
      have hqne : q ≠ 0 := fun h0 => hna (by rw [hq, h0, mul_zero])
      rw [hq, Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hqne,
        Finsupp.coe_add, Pi.add_apply, hp.factorization_self, add_comm]
    by_cases h2 : (x.natAbs / p) % p ≠ 0
    · rw [if_pos (bne_iff_ne.mpr h2)]
      have : ¬ (1 ≤ (x.natAbs / p).factorization p) := fun h => h2 ((hstep _ hq1_ne).mpr h)
      omega
    · push_neg at h2
      rw [if_neg (by simp [h2])]
      have hd2 : p ∣ x.natAbs / p := Nat.dvd_of_mod_eq_zero h2
      have hq2_ne : x.natAbs / p / p ≠ 0 := by
        obtain ⟨q, hq⟩ := hd2
        have : q ≠ 0 := fun h0 => hq1_ne (by rw [hq, h0, mul_zero])
        rw [hq, Nat.mul_div_cancel_left q hp.pos]; exact this
      have hf2 : (x.natAbs / p).factorization p = (x.natAbs / p / p).factorization p + 1 := by
        obtain ⟨q, hq⟩ := hd2
        have hqne : q ≠ 0 := fun h0 => hq1_ne (by rw [hq, h0, mul_zero])
        rw [hq, Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hqne,
          Finsupp.coe_add, Pi.add_apply, hp.factorization_self, add_comm]
      by_cases h3 : (x.natAbs / p / p) % p ≠ 0
      · rw [if_pos (bne_iff_ne.mpr h3)]
        have : ¬ (1 ≤ (x.natAbs / p / p).factorization p) := fun h => h3 ((hstep _ hq2_ne).mpr h)
        omega
      · push_neg at h3
        rw [if_neg (by simp [h3])]
        have hd3 : p ∣ x.natAbs / p / p := Nat.dvd_of_mod_eq_zero h3
        have hq3_ne : x.natAbs / p / p / p ≠ 0 := by
          obtain ⟨q, hq⟩ := hd3
          have : q ≠ 0 := fun h0 => hq2_ne (by rw [hq, h0, mul_zero])
          rw [hq, Nat.mul_div_cancel_left q hp.pos]; exact this
        have hf3 : (x.natAbs / p / p).factorization p = (x.natAbs / p / p / p).factorization p + 1 := by
          obtain ⟨q, hq⟩ := hd3
          have hqne : q ≠ 0 := fun h0 => hq2_ne (by rw [hq, h0, mul_zero])
          rw [hq, Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hqne,
            Finsupp.coe_add, Pi.add_apply, hp.factorization_self, add_comm]
        by_cases h4 : (x.natAbs / p / p / p) % p ≠ 0
        · rw [if_pos (bne_iff_ne.mpr h4)]
          have : ¬ (1 ≤ (x.natAbs / p / p / p).factorization p) := fun h => h4 ((hstep _ hq3_ne).mpr h)
          omega
        · push_neg at h4
          rw [if_neg (by simp [h4])]
          have hd4 : p ∣ x.natAbs / p / p / p := Nat.dvd_of_mod_eq_zero h4
          have hq4_ne : x.natAbs / p / p / p / p ≠ 0 := by
            obtain ⟨q, hq⟩ := hd4
            have : q ≠ 0 := fun h0 => hq3_ne (by rw [hq, h0, mul_zero])
            rw [hq, Nat.mul_div_cancel_left q hp.pos]; exact this
          have hf4 : (x.natAbs / p / p / p).factorization p =
              (x.natAbs / p / p / p / p).factorization p + 1 := by
            obtain ⟨q, hq⟩ := hd4
            have hqne : q ≠ 0 := fun h0 => hq3_ne (by rw [hq, h0, mul_zero])
            rw [hq, Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hqne,
              Finsupp.coe_add, Pi.add_apply, hp.factorization_self, add_comm]
          have hp5_ndvd : ¬ p ^ 5 ∣ x.natAbs := by
            intro h5
            have hle5 := Nat.le_of_dvd (Nat.pos_of_ne_zero hna) h5
            have h25 : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp.two_le 5
            norm_num at h25
            omega
          have hlt5 : x.natAbs.factorization p < 5 := by
            by_contra hge5
            exact hp5_ndvd ((hp.pow_dvd_iff_le_factorization hna).mpr (by omega))
          omega

private def hasLucasWitness (n ca : ℕ) (c b : ℤ) : Bool :=
  testPrimes.any fun p =>
    (ca % p != 0) &&
    let cm := modNatOfInt c p
    let bm := modNatOfInt b p
    (List.range p).any fun s =>
      decide (1 ≤ s) && ((cm * s * s + bm * s + 1) % p == 0) &&
      (evalPnMod p s n != 0)

private def dumasFailOne (n : ℕ) (st : DState) (b : ℤ) (pe : ℕ × ℕ) : Bool :=
  let (p, e) := pe
  if (p == 3) || (p == 5) || (p == 7) || (p == 11) then
    if b = 0 then
      if e % 2 == 0 then decide (dumasSpan st p (e / 2) 1 < 2)
      else decide (dumasSpan st p e 2 < 2)
    else
      let vb := vpNatSmall p b.natAbs
      if e ≤ 2 * vb then
        if e % 2 == 0 then decide (dumasSpan st p (e / 2) 1 < 2)
        else decide (dumasSpan st p e 2 < 2)
      else
        (decide (0 < vb) && decide (dumasSpan st p vb 1 < 1)) ||
        decide (dumasSpan st p (e - vb) 1 < 1)
  else if (e == 1) && decide (2 * n < p * p) then
    let target := if b.natAbs % p == 0 then (p + 7) / 2 else (p + 3) / 2
    n % p != target
  else false

private def dumasKillAllB (n : ℕ) (st : DState) (pe : ℕ × ℕ) : Bool :=
  let (p, e) := pe
  if (p == 3) || (p == 5) || (p == 7) || (p == 11) then
    let highFail :=
      if e % 2 == 0 then decide (dumasSpan st p (e / 2) 1 < 2)
      else decide (dumasSpan st p e 2 < 2)
    let lowFail := (List.range ((e + 1) / 2)).all fun vb =>
      (decide (0 < vb) && decide (dumasSpan st p vb 1 < 1)) ||
      decide (dumasSpan st p (e - vb) 1 < 1)
    highFail && lowFail
  else if (e == 1) && decide (2 * n < p * p) then
    (n % p != (p + 3) / 2) && (n % p != (p + 7) / 2)
  else false

private lemma dumasKillAllB_implies_fail (n : ℕ) (st : DState) (b : ℤ) (pe : ℕ × ℕ)
    (h : dumasKillAllB n st pe = true) : dumasFailOne n st b pe = true := by
  rcases pe with ⟨p, e⟩
  unfold dumasKillAllB at h
  unfold dumasFailOne
  dsimp only at h ⊢
  by_cases hsm : ((p == 3) || (p == 5) || (p == 7) || (p == 11)) = true
  · rw [if_pos hsm] at h ⊢
    rw [Bool.and_eq_true] at h
    by_cases hb0 : b = 0
    · rw [if_pos hb0]; exact h.1
    · rw [if_neg hb0]
      by_cases hle : e ≤ 2 * vpNatSmall p b.natAbs
      · rw [if_pos hle]; exact h.1
      · rw [if_neg hle]
        exact List.all_eq_true.mp h.2 (vpNatSmall p b.natAbs) (List.mem_range.mpr (by omega))
  · rw [if_neg hsm] at h ⊢
    by_cases hodd : ((e == 1) && decide (2 * n < p * p)) = true
    · rw [if_pos hodd] at h ⊢
      rw [Bool.and_eq_true] at h
      by_cases hdiv : (b.natAbs % p == 0) = true
      · rw [if_pos hdiv]; exact h.2
      · rw [if_neg hdiv]; exact h.1
    · rw [if_neg hodd] at h
      cases h

private def checkOneCB (n : ℕ) (st : DState) (ca : ℕ) (fac : List (ℕ × ℕ)) (c b : ℤ) : Bool :=
  ((n % 2 == 0) && decide (4 * c ≤ b * b)) ||
  !rootsInAnnulus b c ||
  ((ca % 8 == 0) && ((b == 0) || (b.natAbs % 4 != 2))) ||
  fac.any (dumasFailOne n st b) ||
  hasLucasWitness n ca c b

private def bList : List ℤ :=
  [-30, -28, -26, -24, -22, -20, -18, -16, -14, -12, -10, -8, -6, -4, -2,
    0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]

private lemma mem_bList {b : ℤ} (heven : (2 : ℤ) ∣ b) (habs : b.natAbs ≤ 30) : b ∈ bList := by
  obtain ⟨k, rfl⟩ := heven
  have hk1 : -15 ≤ k := by omega
  have hk2 : k ≤ 15 := by omega
  interval_cases k <;> decide

private def checkAtN (n : ℕ) (st : DState) (active : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  active.all fun x =>
    let (ca, _, fac) := x
    let v2ok :=
      if ca % 8 == 0 then n % 4 == 3
      else if ca % 4 == 0 then decide (2 ≤ n % 4)
      else decide (4 ≤ n % 8)
    if !v2ok then true
    else if fac.any (fun pe => decide (2 * vpBinom pe.1 n < pe.2)) then true
    else if fac.any (dumasKillAllB n st) then true
    else
      bList.all (fun b => checkOneCB n st ca fac (ca : ℤ) b && checkOneCB n st ca fac (-(ca : ℤ)) b)

private def runScanLoop : ℕ → ℕ → DState → List (ℕ × ℕ × List (ℕ × ℕ)) → Option DState
  | 0, _, st, _ => some st
  | steps + 1, n, st, active =>
    let st' := dumasStep n st
    let active' := active.filter (fun x => decide (n < x.2.1))
    let ok := if n < 3 then true else checkAtN n st' active'
    if ok then runScanLoop steps (n + 1) st' active' else none

private def eqDEntry (a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  (a.1 == b.1) && (a.2.1 == b.2.1) && (a.2.2.1 == b.2.2.1) &&
  (a.2.2.2.1 == b.2.2.2.1) && (a.2.2.2.2.1 == b.2.2.2.2.1) && (a.2.2.2.2.2 == b.2.2.2.2.2)

private lemma eqDEntry_eq {a b : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : eqDEntry a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp only [eqDEntry, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private def eqDState : DState → DState → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqDEntry x y && eqDState xs ys
  | _, _ => false

private lemma eqDState_eq : ∀ (a b : DState), eqDState a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqDState, Bool.and_eq_true] at h
    rw [eqDEntry_eq h.1, eqDState_eq xs ys h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private def eqOptDState : Option DState → Option DState → Bool
  | none, none => true
  | some a, some b => eqDState a b
  | _, _ => false

private lemma eqOptDState_eq : ∀ {a b : Option DState}, eqOptDState a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => by rw [eqDState_eq a b h]
  | none, some _, h => by cases h
  | some _, none, h => by cases h

private def st35 : DState :=
  [(3, 1, 2, 1119, 31, 31), (3, 1, 1, 1118, 34, 34), (3, 3, 2, 3352, 34, 34),
   (3, 2, 1, 2234, 34, 35), (3, 3, 1, 3349, 35, 35), (3, 4, 1, 4464, 35, 35),
   (5, 1, 2, 1115, 35, 35), (5, 1, 1, 1115, 35, 35), (5, 3, 2, 3345, 35, 35),
   (5, 2, 1, 2230, 35, 35), (5, 3, 1, 3345, 35, 35), (7, 1, 2, 1119, 35, 35),
   (7, 1, 1, 1117, 35, 35), (7, 2, 1, 2232, 35, 35), (11, 1, 2, 1115, 35, 35),
   (11, 1, 1, 1115, 35, 35), (11, 2, 1, 2230, 35, 35)]

private def st100 : DState :=
  [(3, 1, 2, 1054, 100, 100), (3, 1, 1, 1052, 100, 100), (3, 3, 2, 3154, 100, 100),
   (3, 2, 1, 2102, 100, 100), (3, 3, 1, 3152, 100, 100), (3, 4, 1, 4202, 100, 100),
   (5, 1, 2, 1054, 100, 100), (5, 1, 1, 1052, 100, 100), (5, 3, 2, 3154, 100, 100),
   (5, 2, 1, 2102, 100, 100), (5, 3, 1, 3152, 100, 100), (7, 1, 2, 1050, 100, 100),
   (7, 1, 1, 1050, 100, 100), (7, 2, 1, 2100, 100, 100), (11, 1, 2, 1054, 100, 100),
   (11, 1, 1, 1052, 100, 100), (11, 2, 1, 2102, 100, 100)]

private def st175 : DState :=
  [(3, 1, 2, 979, 175, 175), (3, 1, 1, 977, 175, 175), (3, 3, 2, 2929, 175, 175),
   (3, 2, 1, 1952, 175, 175), (3, 3, 1, 2927, 175, 175), (3, 4, 1, 3902, 175, 175),
   (5, 1, 2, 975, 175, 175), (5, 1, 1, 975, 175, 175), (5, 3, 2, 2925, 175, 175),
   (5, 2, 1, 1950, 175, 175), (5, 3, 1, 2925, 175, 175), (7, 1, 2, 979, 171, 171),
   (7, 1, 1, 979, 171, 175), (7, 2, 1, 1954, 175, 175), (11, 1, 2, 979, 175, 175),
   (11, 1, 1, 977, 175, 175), (11, 2, 1, 1952, 175, 175)]

private def st250 : DState :=
  [(3, 1, 2, 903, 247, 247), (3, 1, 1, 902, 250, 250), (3, 3, 2, 2704, 250, 250),
   (3, 2, 1, 1802, 250, 250), (3, 3, 1, 2702, 250, 250), (3, 4, 1, 3602, 250, 250),
   (5, 1, 2, 900, 250, 250), (5, 1, 1, 900, 250, 250), (5, 3, 2, 2700, 250, 250),
   (5, 2, 1, 1800, 250, 250), (5, 3, 1, 2700, 250, 250), (7, 1, 2, 906, 248, 248),
   (7, 1, 1, 904, 248, 250), (7, 2, 1, 1804, 250, 250), (11, 1, 2, 903, 247, 247),
   (11, 1, 1, 902, 250, 250), (11, 2, 1, 1802, 250, 250)]

private def st330 : DState :=
  [(3, 1, 2, 822, 328, 328), (3, 1, 1, 822, 328, 330), (3, 3, 2, 2464, 330, 330),
   (3, 2, 1, 1642, 330, 330), (3, 3, 1, 2462, 330, 330), (3, 4, 1, 3282, 330, 330),
   (5, 1, 2, 828, 330, 330), (5, 1, 1, 824, 330, 330), (5, 3, 2, 2468, 330, 330),
   (5, 2, 1, 1644, 330, 330), (5, 3, 1, 2464, 330, 330), (7, 1, 2, 828, 330, 330),
   (7, 1, 1, 824, 330, 330), (7, 2, 1, 1644, 330, 330), (11, 1, 2, 824, 330, 330),
   (11, 1, 1, 822, 330, 330), (11, 2, 1, 1642, 330, 330)]

private def st410 : DState :=
  [(3, 1, 2, 749, 409, 409), (3, 1, 1, 745, 409, 409), (3, 3, 2, 2231, 409, 409),
   (3, 2, 1, 1486, 409, 409), (3, 3, 1, 2227, 409, 409), (3, 4, 1, 2968, 409, 410),
   (5, 1, 2, 744, 410, 410), (5, 1, 1, 742, 410, 410), (5, 3, 2, 2224, 410, 410),
   (5, 2, 1, 1482, 410, 410), (5, 3, 1, 2222, 410, 410), (7, 1, 2, 741, 409, 409),
   (7, 1, 1, 741, 409, 409), (7, 2, 1, 1482, 409, 410), (11, 1, 2, 740, 410, 410),
   (11, 1, 1, 740, 410, 410), (11, 2, 1, 1480, 410, 410)]

private def st490 : DState :=
  [(3, 1, 2, 664, 490, 490), (3, 1, 1, 662, 490, 490), (3, 3, 2, 1984, 490, 490),
   (3, 2, 1, 1322, 490, 490), (3, 3, 1, 1982, 490, 490), (3, 4, 1, 2642, 490, 490),
   (5, 1, 2, 671, 487, 487), (5, 1, 1, 666, 490, 490), (5, 3, 2, 1992, 490, 490),
   (5, 2, 1, 1326, 490, 490), (5, 3, 1, 1986, 490, 490), (7, 1, 2, 660, 490, 490),
   (7, 1, 1, 660, 490, 490), (7, 2, 1, 1320, 490, 490), (11, 1, 2, 661, 489, 489),
   (11, 1, 1, 661, 489, 489), (11, 2, 1, 1322, 489, 490)]

private def st570 : DState :=
  [(3, 1, 2, 584, 570, 570), (3, 1, 1, 582, 570, 570), (3, 3, 2, 1744, 570, 570),
   (3, 2, 1, 1162, 570, 570), (3, 3, 1, 1742, 570, 570), (3, 4, 1, 2322, 570, 570),
   (5, 1, 2, 592, 562, 570), (5, 1, 1, 586, 570, 570), (5, 3, 2, 1752, 570, 570),
   (5, 2, 1, 1166, 570, 570), (5, 3, 1, 1746, 570, 570), (7, 1, 2, 588, 570, 570),
   (7, 1, 1, 584, 570, 570), (7, 2, 1, 1164, 570, 570), (11, 1, 2, 588, 566, 570),
   (11, 1, 1, 584, 570, 570), (11, 2, 1, 1164, 570, 570)]

private def st650 : DState :=
  [(3, 1, 2, 509, 649, 649), (3, 1, 1, 505, 649, 649), (3, 3, 2, 1511, 649, 649),
   (3, 2, 1, 1006, 649, 650), (3, 3, 1, 1506, 650, 650), (3, 4, 1, 2006, 650, 650),
   (5, 1, 2, 500, 650, 650), (5, 1, 1, 500, 650, 650), (5, 3, 2, 1500, 650, 650),
   (5, 2, 1, 1000, 650, 650), (5, 3, 1, 1500, 650, 650), (7, 1, 2, 507, 647, 647),
   (7, 1, 1, 504, 650, 650), (7, 2, 1, 1004, 650, 650), (11, 1, 2, 500, 650, 650),
   (11, 1, 1, 500, 650, 650), (11, 2, 1, 1000, 650, 650)]

private def st730 : DState :=
  [(3, 1, 2, 420, 730, 730), (3, 1, 1, 420, 730, 730), (3, 3, 2, 1260, 730, 730),
   (3, 2, 1, 840, 730, 730), (3, 3, 1, 1260, 730, 730), (3, 4, 1, 1680, 730, 730),
   (5, 1, 2, 424, 730, 730), (5, 1, 1, 422, 730, 730), (5, 3, 2, 1264, 730, 730),
   (5, 2, 1, 842, 730, 730), (5, 3, 1, 1262, 730, 730), (7, 1, 2, 424, 730, 730),
   (7, 1, 1, 422, 730, 730), (7, 2, 1, 842, 730, 730), (11, 1, 2, 424, 730, 730),
   (11, 1, 1, 422, 730, 730), (11, 2, 1, 842, 730, 730)]

private def st810 : DState :=
  [(3, 1, 2, 340, 810, 810), (3, 1, 1, 340, 810, 810), (3, 3, 2, 1020, 810, 810),
   (3, 2, 1, 680, 810, 810), (3, 3, 1, 1020, 810, 810), (3, 4, 1, 1360, 810, 810),
   (5, 1, 2, 340, 810, 810), (5, 1, 1, 340, 810, 810), (5, 3, 2, 1020, 810, 810),
   (5, 2, 1, 680, 810, 810), (5, 3, 1, 1020, 810, 810), (7, 1, 2, 342, 808, 808),
   (7, 1, 1, 342, 808, 808), (7, 2, 1, 684, 808, 810), (11, 1, 2, 350, 808, 808),
   (11, 1, 1, 346, 808, 810), (11, 2, 1, 686, 810, 810)]

private def st890 : DState :=
  [(3, 1, 2, 276, 886, 886), (3, 1, 1, 269, 889, 889), (3, 3, 2, 799, 889, 889),
   (3, 2, 1, 530, 889, 890), (3, 3, 1, 790, 890, 890), (3, 4, 1, 1050, 890, 890),
   (5, 1, 2, 263, 887, 887), (5, 1, 1, 262, 890, 890), (5, 3, 2, 784, 890, 890),
   (5, 2, 1, 522, 890, 890), (5, 3, 1, 782, 890, 890), (7, 1, 2, 264, 890, 890),
   (7, 1, 1, 262, 890, 890), (7, 2, 1, 522, 890, 890), (11, 1, 2, 268, 890, 890),
   (11, 1, 1, 264, 890, 890), (11, 2, 1, 524, 890, 890)]

private def st970 : DState :=
  [(3, 1, 2, 195, 967, 967), (3, 1, 1, 188, 970, 970), (3, 3, 2, 556, 970, 970),
   (3, 2, 1, 368, 970, 970), (3, 3, 1, 548, 970, 970), (3, 4, 1, 728, 970, 970),
   (5, 1, 2, 192, 970, 970), (5, 1, 1, 186, 970, 970), (5, 3, 2, 552, 970, 970),
   (5, 2, 1, 366, 970, 970), (5, 3, 1, 546, 970, 970), (7, 1, 2, 189, 969, 969),
   (7, 1, 1, 185, 969, 969), (7, 2, 1, 366, 969, 970), (11, 1, 2, 184, 970, 970),
   (11, 1, 1, 182, 970, 970), (11, 2, 1, 362, 970, 970)]

private def st1060 : DState :=
  [(3, 1, 2, 93, 1057, 1057), (3, 1, 1, 92, 1060, 1060), (3, 3, 2, 274, 1060, 1060),
   (3, 2, 1, 182, 1060, 1060), (3, 3, 1, 272, 1060, 1060), (3, 4, 1, 362, 1060, 1060),
   (5, 1, 2, 94, 1060, 1060), (5, 1, 1, 92, 1060, 1060), (5, 3, 2, 274, 1060, 1060),
   (5, 2, 1, 182, 1060, 1060), (5, 3, 1, 272, 1060, 1060), (7, 1, 2, 94, 1060, 1060),
   (7, 1, 1, 92, 1060, 1060), (7, 2, 1, 182, 1060, 1060), (11, 1, 2, 98, 1060, 1060),
   (11, 1, 1, 94, 1060, 1060), (11, 2, 1, 184, 1060, 1060)]

private def st1150 : DState :=
  [(3, 1, 2, 15, 1147, 1147), (3, 1, 1, 9, 1147, 1147), (3, 3, 2, 20, 1150, 1150),
   (3, 2, 1, 10, 1150, 1150), (3, 3, 1, 10, 1150, 1150), (3, 4, 1, 10, 1150, 1150),
   (5, 1, 2, 4, 1150, 1150), (5, 1, 1, 2, 1150, 1150), (5, 3, 2, 4, 1150, 1150),
   (5, 2, 1, 2, 1150, 1150), (5, 3, 1, 2, 1150, 1150), (7, 1, 2, 0, 1150, 1150),
   (7, 1, 1, 0, 1150, 1150), (7, 2, 1, 0, 1150, 1150), (11, 1, 2, 5, 1149, 1149),
   (11, 1, 1, 3, 1149, 1149), (11, 2, 1, 4, 1149, 1149)]

private lemma scan_c1 : runScanLoop 35 1 dumasInit allC = some st35 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c2 : runScanLoop 65 36 st35 allC = some st100 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c3 : runScanLoop 75 101 st100 allC = some st175 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c4 : runScanLoop 75 176 st175 allC = some st250 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c5 : runScanLoop 80 251 st250 allC = some st330 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c6 : runScanLoop 80 331 st330 allC = some st410 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c7 : runScanLoop 80 411 st410 allC = some st490 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c8 : runScanLoop 80 491 st490 allC = some st570 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c9 : runScanLoop 80 571 st570 allC = some st650 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c10 : runScanLoop 80 651 st650 allC = some st730 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c11 : runScanLoop 80 731 st730 allC = some st810 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c12 : runScanLoop 80 811 st810 allC = some st890 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c13 : runScanLoop 80 891 st890 allC = some st970 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c14 : runScanLoop 90 971 st970 allC = some st1060 :=
  eqOptDState_eq (by decide +kernel)
private lemma scan_c15 : runScanLoop 90 1061 st1060 allC = some st1150 :=
  eqOptDState_eq (by decide +kernel)

private def check254HighOne (j : ℕ) : Bool :=
  let q := j + 9
  let n1 := 127 * q + 65
  let n2 := 127 * q + 67
  (if decide (n1 < 2508) && decide (4 ≤ n1 % 8) then
    bList.all (fun b =>
      if b == 0 then true
      else
        (((n1 % 2 == 0) && decide (4 * (254 : ℤ) ≤ b * b)) || !rootsInAnnulus b 254 || hasLucasWitness n1 254 254 b) &&
        (((n1 % 2 == 0) && decide (4 * (-254 : ℤ) ≤ b * b)) || !rootsInAnnulus b (-254) || hasLucasWitness n1 254 (-254) b))
   else true) &&
  (if decide (n2 < 2508) && decide (4 ≤ n2 % 8) then
    (!rootsInAnnulus 0 254 || hasLucasWitness n2 254 254 0) &&
    (!rootsInAnnulus 0 (-254) || hasLucasWitness n2 254 (-254) 0)
   else true)

private lemma check254High_1 : (List.range 4).all (fun j => check254HighOne j) = true := by decide +kernel
private lemma check254High_2 : (List.range 4).all (fun j => check254HighOne (j + 4)) = true := by decide +kernel
private lemma check254High_3 : (List.range 3).all (fun j => check254HighOne (j + 8)) = true := by decide +kernel

private lemma check254High_ok (j : ℕ) (hj : j < 11) : check254HighOne j = true := by
  by_cases h1 : j < 4
  · exact List.all_eq_true.mp check254High_1 j (List.mem_range.mpr h1)
  by_cases h2 : j < 8
  · have h := List.all_eq_true.mp check254High_2 (j - 4) (List.mem_range.mpr (by omega))
    rwa [show j - 4 + 4 = j by omega] at h
  · have h := List.all_eq_true.mp check254High_3 (j - 8) (List.mem_range.mpr (by omega))
    rwa [show j - 8 + 8 = j by omega] at h

private def dumasEntryInv (n : ℕ) (entry : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (p, u, v, mn, L, R) := entry
  (p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) ∧
  L ≤ n ∧ R ≤ n ∧
  (∀ k ≤ n, mn ≤ 2 * v * vpBinom p k + u * (1150 - k)) ∧
  2 * v * vpBinom p L + u * (1150 - L) = mn ∧
  2 * v * vpBinom p R + u * (1150 - R) = mn ∧
  (∀ k ≤ n, 2 * v * vpBinom p k + u * (1150 - k) = mn → L ≤ k ∧ k ≤ R)

private lemma dumasInit_inv : ∀ e ∈ dumasInit, dumasEntryInv 0 e := by
  intro e he
  unfold dumasInit at he
  rw [List.mem_map] at he
  rcases he with ⟨⟨p, u, v⟩, hmem, rfl⟩
  have hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    simp only [dumasKeys, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> simp
  have hv0 : vpBinom p 0 = 0 := by
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  refine ⟨hp, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk; have : k = 0 := by omega
    subst this; simp [hv0]
  · simp [hv0]
  · simp [hv0]
  · intro k hk _; omega

private lemma dumasStepOne_inv {n : ℕ} {e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hinv : dumasEntryInv n e) :
    dumasEntryInv (n + 1) (dumasStepOne (n + 1) (vpBinom 3 (n + 1)) (vpBinom 5 (n + 1))
      (vpBinom 7 (n + 1)) (vpBinom 11 (n + 1)) e) := by
  rcases e with ⟨p, u, v, mn, L, R⟩
  rcases hinv with ⟨hp, hLn, hRn, hmin, hLeq, hReq, hbounds⟩
  dsimp only [dumasStepOne]
  have hvp : (if p = 3 then vpBinom 3 (n + 1)
      else if p = 5 then vpBinom 5 (n + 1)
      else if p = 7 then vpBinom 7 (n + 1)
      else vpBinom 11 (n + 1)) = vpBinom p (n + 1) := by
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  rw [hvp]
  set val := 2 * v * vpBinom p (n + 1) + u * (1150 - (n + 1))
  split_ifs with hlt heq
  · refine ⟨hp, le_rfl, le_rfl, ?_, rfl, rfl, ?_⟩
    · intro k hk
      by_cases hkn : k ≤ n
      · have := hmin k hkn; omega
      · have hk1 : k = n + 1 := by omega
        subst hk1; exact le_rfl
    · intro k hk hkeq
      by_cases hkn : k ≤ n
      · have := hmin k hkn; omega
      · omega
  · refine ⟨hp, by omega, le_rfl, ?_, hLeq, heq, ?_⟩
    · intro k hk
      by_cases hkn : k ≤ n
      · exact hmin k hkn
      · have hk1 : k = n + 1 := by omega
        subst hk1; omega
    · intro k hk hkeq
      by_cases hkn : k ≤ n
      · have := hbounds k hkn hkeq; omega
      · omega
  · refine ⟨hp, by omega, by omega, ?_, hLeq, hReq, ?_⟩
    · intro k hk
      by_cases hkn : k ≤ n
      · exact hmin k hkn
      · have hk1 : k = n + 1 := by omega
        subst hk1; omega
    · intro k hk hkeq
      by_cases hkn : k ≤ n
      · exact hbounds k hkn hkeq
      · have hk1 : k = n + 1 := by omega
        subst hk1; omega

private lemma dumasStep_inv {n : ℕ} {st : DState} (h : ∀ e ∈ st, dumasEntryInv n e) :
    ∀ e ∈ dumasStep (n + 1) st, dumasEntryInv (n + 1) e := by
  intro e he
  unfold dumasStep at he
  rw [List.mem_map] at he
  rcases he with ⟨e0, he0, rfl⟩
  exact dumasStepOne_inv (h e0 he0)

private lemma dumasSpan_ge_of_min {n p u v req : ℕ} (hn : n ≤ 1150) (hreq : req ≤ 999)
    (hp : p.Prime) {st : DState} (hinv : ∀ e ∈ st, dumasEntryInv n e)
    (hex : ∃ k1 k2, k1 ≤ n ∧ k2 ≤ n ∧ req ≤ k2 - k1 ∧
      let f : ℕ → ℤ := fun k =>
        2 * (v : ℤ) * ((Nat.centralBinom k).factorization p : ℤ) - (u : ℤ) * (k : ℤ)
      f k1 = f k2 ∧ ∀ k ≤ n, f k1 ≤ f k) :
    req ≤ dumasSpan st p u v := by
  unfold dumasSpan
  cases hf : findDumas p u v st with
  | none => omega
  | some x =>
    obtain ⟨hmem, hp', hu', hv'⟩ := findDumas_some hf
    rcases x with ⟨p', u', v', mn, L, R⟩
    dsimp only at hp' hu' hv'
    subst p'; subst u'; subst v'
    rcases hinv _ hmem with ⟨_, hLn, hRn, hmin, hLeq, hReq, hbounds⟩
    rcases hex with ⟨k1, k2, hk1, hk2, hdiff, heq, hfmin⟩
    have hshift : ∀ k ≤ n,
        ((2 * v * vpBinom p k + u * (1150 - k) : ℕ) : ℤ) =
          (2 * (v : ℤ) * ((Nat.centralBinom k).factorization p : ℤ) - (u : ℤ) * (k : ℤ)) +
            (u : ℤ) * 1150 := fun k hk => by
      rw [vpBinom_eq p hp k]
      have hsub : ((1150 - k : ℕ) : ℤ) = 1150 - (k : ℤ) := by omega
      push_cast [hsub]
      ring
    have hk1_eq : 2 * v * vpBinom p k1 + u * (1150 - k1) = mn := by
      apply le_antisymm
      · have h1 := hfmin L hLn
        dsimp only at h1
        have h2 := hshift k1 hk1
        have h3 := hshift L hLn
        rw [hLeq] at h3
        have hleZ : ((2 * v * vpBinom p k1 + u * (1150 - k1) : ℕ) : ℤ) ≤ (mn : ℤ) := by
          linarith [h1, h2, h3]
        exact_mod_cast hleZ
      · exact hmin k1 hk1
    have hk2_eq : 2 * v * vpBinom p k2 + u * (1150 - k2) = mn := by
      dsimp only at heq
      have h2 := hshift k1 hk1
      have h3 := hshift k2 hk2
      rw [hk1_eq] at h2
      have heqZ : ((2 * v * vpBinom p k2 + u * (1150 - k2) : ℕ) : ℤ) = (mn : ℤ) := by
        linarith [heq, h2, h3]
      exact_mod_cast heqZ
    have hb1 := hbounds k1 hk1 hk1_eq
    have hb2 := hbounds k2 hk2 hk2_eq
    dsimp only
    omega

private lemma dumasFailOne_sound {n : ℕ} (hn : n ≤ 1150) {st : DState}
    (hinv : ∀ e ∈ st, dumasEntryInv n e) {b c : ℤ} {B : ℤ[X]}
    (hBm : B.Monic) (hc_ne : c ≠ 0) (hb_le : b.natAbs ≤ 30)
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    {pe : ℕ × ℕ} (hp : pe.1.Prime) (hodd : 2 < pe.1) (he1 : 1 ≤ pe.2)
    (hdvd : pe.1 ^ pe.2 ∣ c.natAbs) (hndvd : ¬ pe.1 ^ (pe.2 + 1) ∣ c.natAbs)
    (hfail : dumasFailOne n st b pe = true) : False := by
  rcases pe with ⟨p, e⟩
  dsimp only at hp hodd he1 hdvd hndvd
  have hvc : vpInt p c = e := by
    unfold vpInt
    have hna : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc_ne
    have hge : e ≤ c.natAbs.factorization p := (hp.pow_dvd_iff_le_factorization hna).mp hdvd
    have hlt : ¬ e + 1 ≤ c.natAbs.factorization p := fun h =>
      hndvd ((hp.pow_dvd_iff_le_factorization hna).mpr h)
    omega
  unfold dumasFailOne at hfail
  dsimp only at hfail
  by_cases hsmall : ((p == 3) || (p == 5) || (p == 7) || (p == 11)) = true
  · rw [if_pos hsmall] at hfail
    by_cases hb0 : b = 0
    · rw [if_pos hb0] at hfail
      have hd := (dumas_quad_cond n p hp b c B hBm hc_ne hAB).1 (Or.inl hb0)
      rw [hvc] at hd
      by_cases hev : (e % 2 == 0) = true
      · rw [if_pos hev, decide_eq_true_eq] at hfail
        have hsp : 2 ≤ dumasSpan st p (e / 2) 1 := by
          apply dumasSpan_ge_of_min hn (by decide) hp hinv
          rcases hd with ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩
          have he2 : e = 2 * (e / 2) := by
            have : e % 2 = 0 := beq_iff_eq.mp hev; omega
          have he2Z : (e : ℤ) = 2 * ((e / 2 : ℕ) : ℤ) := by exact_mod_cast he2
          refine ⟨k1, k2, hk1, hk2, hdiff, ?_, ?_⟩
          · simp only [Nat.cast_one, mul_one]; rw [he2Z] at heq; linarith
          · intro k hk; have := hmin k hk; simp only [Nat.cast_one, mul_one]; rw [he2Z] at this; linarith
        omega
      · rw [if_neg hev, decide_eq_true_eq] at hfail
        have hsp : 2 ≤ dumasSpan st p e 2 := by
          apply dumasSpan_ge_of_min hn (by decide) hp hinv
          simpa [mul_assoc] using hd
        omega
    · rw [if_neg hb0] at hfail
      have hvb : vpNatSmall p b.natAbs = vpInt p b := vpNatSmall_eq hp hb0 hb_le
      rw [hvb] at hfail
      by_cases h2vb : e ≤ 2 * vpInt p b
      · rw [if_pos h2vb] at hfail
        have hd := (dumas_quad_cond n p hp b c B hBm hc_ne hAB).1 (Or.inr (by omega))
        rw [hvc] at hd
        by_cases hev : (e % 2 == 0) = true
        · rw [if_pos hev, decide_eq_true_eq] at hfail
          have hsp : 2 ≤ dumasSpan st p (e / 2) 1 := by
            apply dumasSpan_ge_of_min hn (by decide) hp hinv
            rcases hd with ⟨k1, k2, hk1, hk2, hdiff, heq, hmin⟩
            have he2 : e = 2 * (e / 2) := by
              have : e % 2 = 0 := beq_iff_eq.mp hev; omega
            have he2Z : (e : ℤ) = 2 * ((e / 2 : ℕ) : ℤ) := by exact_mod_cast he2
            refine ⟨k1, k2, hk1, hk2, hdiff, ?_, ?_⟩
            · simp only [Nat.cast_one, mul_one]; rw [he2Z] at heq; linarith
            · intro k hk; have := hmin k hk; simp only [Nat.cast_one, mul_one]; rw [he2Z] at this; linarith
          omega
        · rw [if_neg hev, decide_eq_true_eq] at hfail
          have hsp : 2 ≤ dumasSpan st p e 2 := by
            apply dumasSpan_ge_of_min hn (by decide) hp hinv
            simpa [mul_assoc] using hd
          omega
      · rw [if_neg h2vb, Bool.or_eq_true] at hfail
        have hd := (dumas_quad_cond n p hp b c B hBm hc_ne hAB).2 ⟨hb0, by omega⟩
        rw [hvc] at hd
        rcases hfail with h1 | h2
        · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
          have hsp : 1 ≤ dumasSpan st p (vpInt p b) 1 := by
            apply dumasSpan_ge_of_min hn (by decide) hp hinv
            simpa using hd.1
          omega
        · rw [decide_eq_true_eq] at h2
          have hsp : 1 ≤ dumasSpan st p (e - vpInt p b) 1 := by
            apply dumasSpan_ge_of_min hn (by decide) hp hinv
            simpa using hd.2
          omega
  · rw [if_neg hsmall] at hfail
    by_cases hodd_small : ((e == 1) && decide (2 * n < p * p)) = true
    · rw [if_pos hodd_small] at hfail
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hodd_small
      rcases hodd_small with ⟨rfl, h2n⟩
      have hmod := dumas_odd_prime_single n p hp hodd h2n b c B hBm hc_ne hAB hvc
      rw [bne_iff_ne, ne_eq] at hfail
      apply hfail
      rw [hmod]
      have hiff : (p : ℤ) ∣ b ↔ b.natAbs % p = 0 := by
        constructor
        · intro hd
          exact Nat.mod_eq_zero_of_dvd (nat_dvd_natAbs_of_int_dvd hd)
        · intro hm
          rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, hq⟩
          rcases Int.natAbs_eq b with hbpos | hbneg
          · exact ⟨(q : ℤ), by rw [hbpos, hq]; push_cast; rfl⟩
          · exact ⟨-(q : ℤ), by
              have : b = -((b.natAbs : ℕ) : ℤ) := by omega
              rw [this, hq]; push_cast; ring⟩
      by_cases hpb : (p : ℤ) ∣ b
      · have hm : b.natAbs % p = 0 := hiff.mp hpb
        simp [hpb, hm]
      · have hm : b.natAbs % p ≠ 0 := fun h => hpb (hiff.mpr h)
        simp [hpb, hm]
    · rw [if_neg hodd_small] at hfail
      cases hfail

private lemma hasLucasWitness_sound {n ca : ℕ} {b c : ℤ} {B : ℤ[X]}
    (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hw : hasLucasWitness n ca c b = true) : False := by
  unfold hasLucasWitness at hw
  rw [List.any_eq_true] at hw
  rcases hw with ⟨p, hp_mem, h2⟩
  dsimp only at h2
  rw [Bool.and_eq_true, List.any_eq_true] at h2
  rcases h2.2 with ⟨s, hs_mem, h3⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h3
  exact lucas_contradiction hp_mem h3.1.1 (List.mem_range.mp hs_mem) b c B hAB h3.1.2 h3.2

private lemma checkOneCB_sound {n : ℕ} (hn : n ≤ 1150) {st : DState}
    (hinv : ∀ e ∈ st, dumasEntryInv n e) {b c : ℤ} {B : ℤ[X]}
    (hBm : B.Monic) (hb2 : (2 : ℤ) ∣ b) (hc2 : (2 : ℤ) ∣ c) (hc_ne : c ≠ 0)
    (hb_le : b.natAbs ≤ 30) (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hann : rootsInAnnulus b c = true)
    (heven_lt : Even n → b ^ 2 < 4 * c)
    {fac : List (ℕ × ℕ)}
    (hfac : ∀ pe ∈ fac, pe.1.Prime ∧ 2 < pe.1 ∧ 1 ≤ pe.2 ∧
      pe.1 ^ pe.2 ∣ c.natAbs ∧ ¬ pe.1 ^ (pe.2 + 1) ∣ c.natAbs)
    (hchk : checkOneCB n st c.natAbs fac c b = true) : False := by
  unfold checkOneCB at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with (((h1 | h2) | h3) | h4) | h5
  · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    have hev : Even n := ⟨n / 2, by omega⟩
    have := heven_lt hev
    have hsq : b * b = b ^ 2 := (sq b).symm
    linarith [h1.2]
  · simp [hann] at h2
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h3
    have h2ad := dumas_two_adic n b c B hBm hb2 hc2 hc_ne hAB
    dsimp only at h2ad
    have hvc3 : vpInt 2 c = 3 := by
      have hd8 : 2 ^ 3 ∣ c.natAbs := by
        rw [show (2 : ℕ) ^ 3 = 8 by decide]
        exact Nat.dvd_of_mod_eq_zero h3.1
      have hge3 : 3 ≤ vpInt 2 c :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc_ne)).mp hd8
      omega
    rcases h2ad.2.2.2.2 hvc3 with ⟨_, hbne, hvb1⟩
    unfold vpInt at hvb1
    rcases h3.2 with hb0 | hmod4
    · exact hbne hb0
    · have h2dvd : 2 ∣ b.natAbs := by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hbne)).mpr
          (show 1 ≤ b.natAbs.factorization 2 by omega)
        simpa using this
      have h4ndvd : ¬ 4 ∣ b.natAbs := fun h4 => by
        have h4' : 2 ^ 2 ∣ b.natAbs := by rwa [show (2 : ℕ) ^ 2 = 4 by decide]
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hbne)).mp h4'
        omega
      exact hmod4 (by omega)
  · rw [List.any_eq_true] at h4
    rcases h4 with ⟨pe, hpe_mem, hfail⟩
    rcases hfac pe hpe_mem with ⟨hp, hodd, he1, hdvd, hndvd⟩
    exact dumasFailOne_sound hn hinv hBm hc_ne hb_le hAB hp hodd he1 hdvd hndvd hfail
  · exact hasLucasWitness_sound hAB h5

private lemma runScanLoop_sound :
    ∀ (steps n0 : ℕ) (st stOut : DState) (active : List (ℕ × ℕ × List (ℕ × ℕ))),
      (∀ e ∈ st, dumasEntryInv (n0 - 1) e) →
      1 ≤ n0 →
      runScanLoop steps n0 st active = some stOut →
      (∀ e ∈ stOut, dumasEntryInv (n0 + steps - 1) e) ∧
      ∀ n, n0 ≤ n → n < n0 + steps → 3 ≤ n →
        ∃ stN, (∀ e ∈ stN, dumasEntryInv n e) ∧
          ∀ x ∈ active, n < x.2.1 →
            checkAtN n stN [x] = true := by
  intro steps
  induction steps with
  | zero =>
    intro n0 st stOut active hinv hn0 hrun
    simp only [runScanLoop, Option.some.injEq] at hrun
    subst hrun
    refine ⟨by simpa using hinv, fun n h1 h2 => by omega⟩
  | succ steps ih =>
    intro n0 st stOut active hinv hn0 hrun
    simp only [runScanLoop] at hrun
    by_cases hok : (if n0 < 3 then true else
        checkAtN n0 (dumasStep n0 st) (active.filter (fun x => decide (n0 < x.2.1)))) = true
    · rw [if_pos hok] at hrun
      have hst' : ∀ e ∈ dumasStep n0 st, dumasEntryInv n0 e := by
        have hres := dumasStep_inv hinv
        rwa [show n0 - 1 + 1 = n0 by omega] at hres
      have hnext := ih (n0 + 1) (dumasStep n0 st) stOut
        (active.filter (fun x => decide (n0 < x.2.1)))
        (by simpa using hst') (by omega) hrun
      refine ⟨?_, ?_⟩
      · have hidx : n0 + 1 + steps - 1 = n0 + (steps + 1) - 1 := by omega
        rw [← hidx]
        exact hnext.1
      · intro n hge hlt hn3
        by_cases heq : n = n0
        · subst heq
          refine ⟨dumasStep n st, hst', fun x hx hxn => ?_⟩
          rw [if_neg (by omega : ¬ (n < 3))] at hok
          unfold checkAtN at hok ⊢
          have hx' : x ∈ active.filter (fun x => decide (n < x.2.1)) :=
            List.mem_filter.mpr ⟨hx, decide_eq_true hxn⟩
          have hx_ok := List.all_eq_true.mp hok x hx'
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          exact hx_ok
        · rcases hnext.2 n (by omega) (by omega) hn3 with ⟨stN, hstN, hall⟩
          refine ⟨stN, hstN, fun x hx hxn => ?_⟩
          exact hall x (List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩) hxn
    · rw [if_neg hok] at hrun
      cases hrun

private lemma checkAtN_singleton_sound {n : ℕ} (hn : n ≤ 1150) {st : DState}
    (hinv : ∀ e ∈ st, dumasEntryInv n e) {b c : ℤ} {B : ℤ[X]}
    (hBm : B.Monic) (hb2 : (2 : ℤ) ∣ b) (hc2 : (2 : ℤ) ∣ c) (hc_ne : c ≠ 0)
    (hc_dvd : c ∣ (Nat.centralBinom n : ℤ) ^ 2)
    (hb_le : b.natAbs ≤ 30) (hAB : revP n = (X ^ 2 + C b * X + C c) * B)
    (hann : rootsInAnnulus b c = true) (heven_lt : Even n → b ^ 2 < 4 * c)
    {n0 : ℕ} {fac : List (ℕ × ℕ)}
    (hfac : ∀ pe ∈ fac, pe.1.Prime ∧ 2 < pe.1 ∧ 1 ≤ pe.2 ∧
      pe.1 ^ pe.2 ∣ c.natAbs ∧ ¬ pe.1 ^ (pe.2 + 1) ∣ c.natAbs)
    (hchk : checkAtN n st [(c.natAbs, n0, fac)] = true) : False := by
  unfold checkAtN at hchk
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hchk
  have h2ad := dumas_two_adic n b c B hBm hb2 hc2 hc_ne hAB
  dsimp only at h2ad
  have hv2ok : (if c.natAbs % 8 == 0 then n % 4 == 3
      else if c.natAbs % 4 == 0 then decide (2 ≤ n % 4)
      else decide (4 ≤ n % 8)) = true := by
    have hna : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc_ne
    split_ifs with h8 h4
    · have hvc3 : vpInt 2 c = 3 := by
        have hd8 : 2 ^ 3 ∣ c.natAbs := by
          rw [show (2 : ℕ) ^ 3 = 8 by decide]
          exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h8)
        have hge : 3 ≤ vpInt 2 c := (Nat.prime_two.pow_dvd_iff_le_factorization hna).mp hd8
        omega
      exact beq_iff_eq.mpr (h2ad.2.2.2.2 hvc3).1
    · have hvc2 : vpInt 2 c = 2 := by
        have hd4 : 2 ^ 2 ∣ c.natAbs := by
          rw [show (2 : ℕ) ^ 2 = 4 by decide]
          exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4)
        have hge : 2 ≤ vpInt 2 c := (Nat.prime_two.pow_dvd_iff_le_factorization hna).mp hd4
        have hlt : ¬ 3 ≤ vpInt 2 c := fun h3 => by
          have hd8 : 8 ∣ c.natAbs := by
            rw [← show (2 : ℕ) ^ 3 = 8 by decide]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization hna).mpr h3
          exact h8 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd8))
        omega
      exact decide_eq_true (h2ad.2.2.2.1 hvc2)
    · have hvc1 : vpInt 2 c = 1 := by
        have hlt : ¬ 2 ≤ vpInt 2 c := fun h2 => by
          have hd4 : 4 ∣ c.natAbs := by
            rw [← show (2 : ℕ) ^ 2 = 4 by decide]
            exact (Nat.prime_two.pow_dvd_iff_le_factorization hna).mpr h2
          exact h4 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd4))
        omega
      exact decide_eq_true (h2ad.2.2.1 hvc1)
  rw [hv2ok, Bool.not_true, if_neg Bool.false_ne_true] at hchk
  have hodd_ok : (fac.any (fun pe => decide (2 * vpBinom pe.1 n < pe.2))) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨pe, hpe_mem, hlt⟩
    rw [decide_eq_true_eq] at hlt
    rcases hfac pe hpe_mem with ⟨hp, _, _, hdvd, _⟩
    have hdvd_sq : pe.1 ^ pe.2 ∣ (Nat.centralBinom n) ^ 2 := by
      have hcN : c.natAbs ∣ (Nat.centralBinom n) ^ 2 := by
        rcases hc_dvd with ⟨q, hq⟩
        refine ⟨q.natAbs, ?_⟩
        have hna_eq := congrArg Int.natAbs hq
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna_eq
        exact hna_eq
      exact dvd_trans hdvd hcN
    have hle := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 (Nat.centralBinom_ne_zero n))).mp hdvd_sq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← vpBinom_eq pe.1 hp n] at hle
    omega
  rw [hodd_ok, if_neg Bool.false_ne_true] at hchk
  have hkill_ok : (fac.any (dumasKillAllB n st)) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨pe, hpe_mem, hkill⟩
    rcases hfac pe hpe_mem with ⟨hp, hodd, he1, hdvd, hndvd⟩
    exact dumasFailOne_sound hn hinv hBm hc_ne hb_le hAB hp hodd he1 hdvd hndvd
      (dumasKillAllB_implies_fail n st b pe hkill)
  rw [hkill_ok, if_neg Bool.false_ne_true] at hchk
  have hb_chk := List.all_eq_true.mp hchk b (mem_bList hb2 hb_le)
  rw [Bool.and_eq_true] at hb_chk
  rcases Int.natAbs_eq c with hcpos | hcneg
  · rw [← hcpos] at hb_chk
    exact checkOneCB_sound hn hinv hBm hb2 hc2 hc_ne hb_le hAB hann heven_lt hfac hb_chk.1
  · have hceq : -(c.natAbs : ℤ) = c := by omega
    rw [hceq] at hb_chk
    exact checkOneCB_sound hn hinv hBm hb2 hc2 hc_ne hb_le hAB hann heven_lt hfac hb_chk.2

private lemma scan_1150_all (n : ℕ) (hn3 : 3 ≤ n) (hn1150 : n ≤ 1150) :
    ∃ stN, (∀ e ∈ stN, dumasEntryInv n e) ∧
      ∀ x ∈ allC, n < x.2.1 → checkAtN n stN [x] = true := by
  have ⟨hi1, hc1⟩ := runScanLoop_sound 35 1 dumasInit st35 allC dumasInit_inv le_rfl scan_c1
  have ⟨hi2, hc2⟩ := runScanLoop_sound 65 36 st35 st100 allC hi1 (by decide) scan_c2
  have ⟨hi3, hc3⟩ := runScanLoop_sound 75 101 st100 st175 allC hi2 (by decide) scan_c3
  have ⟨hi4, hc4⟩ := runScanLoop_sound 75 176 st175 st250 allC hi3 (by decide) scan_c4
  have ⟨hi5, hc5⟩ := runScanLoop_sound 80 251 st250 st330 allC hi4 (by decide) scan_c5
  have ⟨hi6, hc6⟩ := runScanLoop_sound 80 331 st330 st410 allC hi5 (by decide) scan_c6
  have ⟨hi7, hc7⟩ := runScanLoop_sound 80 411 st410 st490 allC hi6 (by decide) scan_c7
  have ⟨hi8, hc8⟩ := runScanLoop_sound 80 491 st490 st570 allC hi7 (by decide) scan_c8
  have ⟨hi9, hc9⟩ := runScanLoop_sound 80 571 st570 st650 allC hi8 (by decide) scan_c9
  have ⟨hi10, hc10⟩ := runScanLoop_sound 80 651 st650 st730 allC hi9 (by decide) scan_c10
  have ⟨hi11, hc11⟩ := runScanLoop_sound 80 731 st730 st810 allC hi10 (by decide) scan_c11
  have ⟨hi12, hc12⟩ := runScanLoop_sound 80 811 st810 st890 allC hi11 (by decide) scan_c12
  have ⟨hi13, hc13⟩ := runScanLoop_sound 80 891 st890 st970 allC hi12 (by decide) scan_c13
  have ⟨hi14, hc14⟩ := runScanLoop_sound 90 971 st970 st1060 allC hi13 (by decide) scan_c14
  have ⟨_, hc15⟩ := runScanLoop_sound 90 1061 st1060 st1150 allC hi14 (by decide) scan_c15
  by_cases h1 : n ≤ 35
  · exact hc1 n (by omega) (by omega) hn3
  by_cases h2 : n ≤ 100
  · exact hc2 n (by omega) (by omega) hn3
  by_cases h3 : n ≤ 175
  · exact hc3 n (by omega) (by omega) hn3
  by_cases h4 : n ≤ 250
  · exact hc4 n (by omega) (by omega) hn3
  by_cases h5 : n ≤ 330
  · exact hc5 n (by omega) (by omega) hn3
  by_cases h6 : n ≤ 410
  · exact hc6 n (by omega) (by omega) hn3
  by_cases h7 : n ≤ 490
  · exact hc7 n (by omega) (by omega) hn3
  by_cases h8 : n ≤ 570
  · exact hc8 n (by omega) (by omega) hn3
  by_cases h9 : n ≤ 650
  · exact hc9 n (by omega) (by omega) hn3
  by_cases h10 : n ≤ 730
  · exact hc10 n (by omega) (by omega) hn3
  by_cases h11 : n ≤ 810
  · exact hc11 n (by omega) (by omega) hn3
  by_cases h12 : n ≤ 890
  · exact hc12 n (by omega) (by omega) hn3
  by_cases h13 : n ≤ 970
  · exact hc13 n (by omega) (by omega) hn3
  by_cases h14 : n ≤ 1060
  · exact hc14 n (by omega) (by omega) hn3
  exact hc15 n (by omega) (by omega) hn3

end OeisA115257Quad

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1.H1 := by
  intro n hn g _ hg_deg hdiv
  obtain ⟨b, c, B, hBm, hAB, hb2, hc2, hc_ne, hc_dvd⟩ :=
    OeisA115257Quad.lift_quadratic_factor n g hg_deg hdiv
  have hnsq := OeisA115257Quad.no_square_disc n hn b c B hAB hb2 hc2 hc_ne
  have heven_lt : Even n → b ^ 2 < 4 * c := fun he =>
    OeisA115257Quad.no_real_root_of_even n he b c B hAB
  obtain ⟨hca_lo, hca_hi, hba_hi, hann, ⟨w, hw, hw_pos, hw_sq⟩⟩ :=
    OeisA115257Quad.quadratic_roots_bounds n hn b c B hAB hb2 hc2 hc_ne hnsq
  have h2ad := OeisA115257Quad.dumas_two_adic n b c B hBm hb2 hc2 hc_ne hAB
  dsimp only at h2ad
  have hnot16 : ¬ 16 ∣ c.natAbs := fun h16 => by
    have h16' : 2 ^ 4 ∣ c.natAbs := by rwa [show (2 : ℕ) ^ 4 = 16 by decide]
    have hge4 : 4 ≤ OeisA115257Quad.vpInt 2 c :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc_ne)).mp h16'
    omega
  have hn_lt : n < OeisA115257Quad.bucketN0 c.natAbs :=
    OeisA115257Quad.n_lt_bucketN0 hca_hi w hw hw_pos hw_sq
  have hca_even : 2 ∣ c.natAbs := OeisA115257Quad.nat_dvd_natAbs_of_int_dvd hc2
  obtain ⟨fac, hmem_allC, hfac⟩ :=
    OeisA115257Quad.allC_complete hca_lo hca_hi hca_even hnot16
  by_cases hn1150 : n ≤ 1150
  · obtain ⟨stN, hstN, hall⟩ := OeisA115257Quad.scan_1150_all n hn hn1150
    have hchk := hall (c.natAbs, OeisA115257Quad.bucketN0 c.natAbs, fac) hmem_allC hn_lt
    exact OeisA115257Quad.checkAtN_singleton_sound hn1150 hstN hBm hb2 hc2 hc_ne hc_dvd
      hba_hi hAB hann heven_lt hfac hchk
  · have hca254 : c.natAbs = 254 := by
      by_contra hne
      have hle252 : c.natAbs ≤ 252 := by omega
      have hb_le : OeisA115257Quad.bucketN0 c.natAbs ≤ 1151 :=
        OeisA115257Quad.bucketN0_le_1151 hle252
      omega
    have hn_lt2508 : n < 2508 := by
      rw [hca254, OeisA115257Quad.bucketN0_254] at hn_lt
      exact hn_lt
    have hvc2_1 : OeisA115257Quad.vpInt 2 c = 1 := by
      unfold OeisA115257Quad.vpInt
      rw [hca254]
      have h1 : 2 ^ 1 ∣ 254 := by decide
      have h2 : ¬ 2 ^ 2 ∣ 254 := by decide
      have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (254 : ℕ) ≠ 0)).mp h1
      have hlt : ¬ 2 ≤ (254 : ℕ).factorization 2 := fun h =>
        h2 ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : (254 : ℕ) ≠ 0)).mpr h)
      omega
    have hmod8 : 4 ≤ n % 8 := h2ad.2.2.1 hvc2_1
    have hp127 : Nat.Prime 127 := by decide
    have hvc127 : OeisA115257Quad.vpInt 127 c = 1 := by
      unfold OeisA115257Quad.vpInt
      rw [hca254]
      have h1 : 127 ^ 1 ∣ 254 := by decide
      have h2 : ¬ 127 ^ 2 ∣ 254 := by decide
      have hge := (hp127.pow_dvd_iff_le_factorization (by decide : (254 : ℕ) ≠ 0)).mp h1
      have hlt : ¬ 2 ≤ (254 : ℕ).factorization 127 := fun h =>
        h2 ((hp127.pow_dvd_iff_le_factorization (by decide : (254 : ℕ) ≠ 0)).mpr h)
      omega
    have hmod127 := OeisA115257Quad.dumas_odd_prime_single n 127 hp127 (by decide) (by omega)
      b c B hBm hc_ne hAB hvc127
    have hj_lt : n / 127 - 9 < 11 := by omega
    have hq_eq : (n / 127 - 9) + 9 = n / 127 := by omega
    have hchk := OeisA115257Quad.check254High_ok (n / 127 - 9) hj_lt
    unfold OeisA115257Quad.check254HighOne at hchk
    dsimp only at hchk
    rw [hq_eq, Bool.and_eq_true] at hchk
    have hc_cases : c = 254 ∨ c = -254 := by
      rcases Int.natAbs_eq c with h | h <;> omega
    by_cases hb0 : b = 0
    · subst hb0
      have h127_dvd : ((127 : ℕ) : ℤ) ∣ 0 := dvd_zero _
      rw [if_pos h127_dvd] at hmod127
      have hn_eq : 127 * (n / 127) + 67 = n := by omega
      have h2 := hchk.2
      rw [hn_eq, if_pos (by simp [hn_lt2508, hmod8]), Bool.and_eq_true] at h2
      rcases hc_cases with rfl | rfl
      · have h21 := h2.1
        rw [Bool.or_eq_true] at h21
        rcases h21 with hnot | hluc
        · simp [hann] at hnot
        · exact OeisA115257Quad.hasLucasWitness_sound hAB hluc
      · have h22 := h2.2
        rw [Bool.or_eq_true] at h22
        rcases h22 with hnot | hluc
        · simp [hann] at hnot
        · exact OeisA115257Quad.hasLucasWitness_sound hAB hluc
    · have h127_ndvd : ¬ ((127 : ℕ) : ℤ) ∣ b := fun hd => by
        have hdN : 127 ∣ b.natAbs := OeisA115257Quad.nat_dvd_natAbs_of_int_dvd hd
        have hpos : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
        have := Nat.le_of_dvd hpos hdN
        omega
      rw [if_neg h127_ndvd] at hmod127
      have hn_eq : 127 * (n / 127) + 65 = n := by omega
      have h1 := hchk.1
      rw [hn_eq, if_pos (by simp [hn_lt2508, hmod8])] at h1
      have hb_chk := List.all_eq_true.mp h1 b (OeisA115257Quad.mem_bList hb2 hba_hi)
      rw [if_neg (by simp [hb0]), Bool.and_eq_true] at hb_chk
      rcases hc_cases with rfl | rfl
      · have hc1 := hb_chk.1
        simp only [Bool.or_eq_true] at hc1
        rcases hc1 with (hev | hnot) | hluc
        · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
          have := heven_lt ⟨n / 2, by omega⟩
          have hsq : b * b = b ^ 2 := (sq b).symm
          rw [hsq] at hev
          linarith [hev.2]
        · simp [hann] at hnot
        · exact OeisA115257Quad.hasLucasWitness_sound hAB hluc
      · have hc2' := hb_chk.2
        simp only [Bool.or_eq_true] at hc2'
        rcases hc2' with (hev | hnot) | hluc
        · rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
          have := heven_lt ⟨n / 2, by omega⟩
          have hsq : b * b = b ^ 2 := (sq b).symm
          rw [hsq] at hev
          linarith [hev.2]
        · simp [hann] at hnot
        · exact OeisA115257Quad.hasLucasWitness_sound hAB hluc

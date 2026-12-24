import OMAStatements.S_mo_310817
import Mathlib

open Complex Finset ArithmeticFunction
open scoped Pointwise
open OMA.S_mo_310817

private lemma conv_eq_shimura (k t : ℕ) (ψ a : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (shimuraFactor k ψ * sqSubseq t a) n = shimuraCoeff k t ψ a n := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y ↦ shimuraFactor k ψ x * sqSubseq t a y)]
  unfold shimuraCoeff
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd_dvd hn).ne'
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_ne_zero hd0)).ne'
  simp [shimuraFactor, sqSubseq, hd0, hq0]

private lemma lseries_factor_shift (k : ℕ) (ψ : ℕ → ℂ) (s : ℂ) :
    LSeries (fun d ↦ shimuraFactor k ψ d) s = LSeries (fun d ↦ ψ d) (s - (k - 1 : ℕ)) := by
  unfold LSeries
  refine tsum_congr fun d ↦ ?_
  by_cases hd0 : d = 0
  · simp [LSeries.term, hd0]
  simp only [LSeries.term, hd0, ↓reduceIte, shimuraFactor, coe_mk]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [Complex.cpow_sub _ _ hd_ne, Complex.cpow_natCast, div_div_eq_mul_div]

theorem OMA.solution : type_of% @OMA.S_mo_310817.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Convolution formula and b_t(1) = a(t)
    intro k t ψ a
    exact ⟨fun n hn ↦ conv_eq_shimura k t ψ a hn, fun h1 ↦ by simp [shimuraCoeff, h1]⟩
  · -- 2. Dirichlet-series factorization
    intro k t ψ a s hf hg
    have hcongr : LSeries (fun n ↦ shimuraCoeff k t ψ a n) s =
        LSeries (fun n ↦ (shimuraFactor k ψ * sqSubseq t a) n) s :=
      LSeries_congr (fun {n} hn ↦ (conv_eq_shimura k t ψ a (Nat.pos_of_ne_zero hn)).symm) s
    rw [hcongr, ArithmeticFunction.LSeries_mul' hf hg, lseries_factor_shift]
  · -- 3. Exact preservation of Hecke eigenvalues
    intro k t p ψ a lam eps hp hk hψm hhecke n hn
    -- Check ψ 1 = 1? Wait: if ψ 1 = 0 then ψ = 0 identically! So split on ψ 1 = 0 vs ψ 1 = 1!
    have hψ1_idem : ψ 1 = 0 ∨ ψ 1 = 1 := by
      have h : ψ 1 * ψ 1 = ψ 1 := by simpa using (hψm 1 1).symm
      have : ψ 1 * (ψ 1 - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h0 | h1
      · left; exact h0
      · right; exact sub_eq_zero.mp h1
    rcases hψ1_idem with hψ1_0 | hψ1_1
    · have hψ0 : ∀ x, ψ x = 0 := fun x ↦ by
        have := hψm 1 x; rw [one_mul, hψ1_0, zero_mul] at this; exact this
      simp [shimuraCoeff, hψ0]
    have hpow_ψ : ∀ i : ℕ, ψ (p ^ i) = ψ p ^ i := fun i ↦ by
      induction i with
      | zero => simpa using hψ1_1
      | succ i ih => rw [pow_succ, hψm, ih, pow_succ]
    have hfac : ∀ (e r : ℕ), ¬ p ∣ r → 1 ≤ r →
        shimuraCoeff k t ψ a (p ^ e * r) =
          ∑ d ∈ r.divisors, ψ d * (d : ℂ) ^ (k - 1) *
            ∑ i ∈ range (e + 1), (ψ p * (p : ℂ) ^ (k - 1)) ^ i *
              a (t * (p ^ (e - i) * (r / d)) ^ 2) := by
      intro e r hcop hr
      have hcop_pr : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hcop).pow_left e
      unfold shimuraCoeff
      rw [Nat.divisors_mul]
      have hbij : (∑ x ∈ (p ^ e).divisors * r.divisors, ψ x * (x : ℂ) ^ (k - 1) * a (t * (p ^ e * r / x) ^ 2)) =
          ∑ x ∈ (p ^ e).divisors ×ˢ r.divisors,
            ψ (x.1 * x.2) * ((x.1 * x.2 : ℕ) : ℂ) ^ (k - 1) * a (t * (p ^ e * r / (x.1 * x.2)) ^ 2) := by
        refine (Finset.sum_bij (fun (x : ℕ × ℕ) _ ↦ x.1 * x.2)
          (fun x hx ↦ Finset.mul_mem_mul (mem_product.mp hx).1 (mem_product.mp hx).2)
          (fun a ha b hb hab ↦ ?_)
          (fun z hz ↦ ?_)
          (fun _ _ ↦ rfl)).symm
        · have ha1 : a.1 ∣ p ^ e := Nat.dvd_of_mem_divisors (mem_product.mp ha).1
          have ha2 : a.2 ∣ r := Nat.dvd_of_mem_divisors (mem_product.mp ha).2
          have hb1 : b.1 ∣ p ^ e := Nat.dvd_of_mem_divisors (mem_product.mp hb).1
          have hb2 : b.2 ∣ r := Nat.dvd_of_mem_divisors (mem_product.mp hb).2
          have h1 : a.1 = b.1 := Nat.dvd_antisymm
            ((hcop_pr.coprime_dvd_left ha1 |>.coprime_dvd_right hb2).dvd_of_dvd_mul_right (hab ▸ dvd_mul_right a.1 a.2))
            ((hcop_pr.coprime_dvd_left hb1 |>.coprime_dvd_right ha2).dvd_of_dvd_mul_right (hab.symm ▸ dvd_mul_right b.1 b.2))
          have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_dvd_of_pos ha1 (pow_pos hp.pos e)) (h1 ▸ hab)
          exact Prod.ext h1 h2
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hz
          exact ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      rw [hbij, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hie : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
      have hdiv : p ^ e * r / (p ^ i * d) = p ^ (e - i) * (r / d) := by
        have hp_eq : p ^ e = p ^ i * p ^ (e - i) := by rw [← pow_add, Nat.add_sub_cancel' hie]
        have hr_eq : r = d * (r / d) := (Nat.mul_div_cancel' hd_dvd).symm
        conv_lhs => rw [hp_eq, hr_eq]
        rw [show p ^ i * p ^ (e - i) * (d * (r / d)) = (p ^ i * d) * (p ^ (e - i) * (r / d)) by ring]
        exact Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos i) (Nat.pos_of_dvd_of_pos hd_dvd hr))
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hdiv, hψm, Nat.cast_mul, mul_pow, mul_pow, hpow_ψ,
        show ((p ^ i : ℕ) : ℂ) ^ (k - 1) = ((p : ℂ) ^ (k - 1)) ^ i by
          rw [Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]]
      ring
    -- Factor n = p^e * r with ¬ p ∣ r
    let e := n.factorization p
    let r := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hn_eq : n = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
    have hcop_r : ¬ p ∣ r := by
      intro hd
      have h1 : p ^ (e + 1) ∣ n := by
        rw [hn_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hd
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : n ≠ 0)).mp h1
      omega
    have hpn_eq : p * n = p ^ (e + 1) * r := by rw [hn_eq, pow_succ]; ring
    rw [hpn_eq, hfac (e + 1) r hcop_r hr_pos, hn_eq, hfac e r hcop_r hr_pos, Finset.mul_sum]
    have hkey : ∀ d ∈ r.divisors,
        (∑ i ∈ range (e + 2), (ψ p * (p : ℂ) ^ (k - 1)) ^ i *
            a (t * (p ^ (e + 1 - i) * (r / d)) ^ 2)) +
        (if e = 0 then 0 else eps * (p : ℂ) ^ (2 * k - 1) *
            ∑ i ∈ range e, (ψ p * (p : ℂ) ^ (k - 1)) ^ i *
              a (t * (p ^ (e - 1 - i) * (r / d)) ^ 2)) =
        lam * ∑ i ∈ range (e + 1), (ψ p * (p : ℂ) ^ (k - 1)) ^ i *
            a (t * (p ^ (e - i) * (r / d)) ^ 2) := by
      intro d hd
      set q := r / d
      have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
      have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hr_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hr_pos)
      have hcop_q : ¬ p ∣ q := fun h ↦ hcop_r (h.trans (Nat.div_dvd_of_dvd hd_dvd))
      set α : ℂ := ψ p * (p : ℂ) ^ (k - 1)
      have hstep : ∀ i ∈ range (e + 1),
          lam * (α ^ i * a (t * (p ^ (e - i) * q) ^ 2)) =
            α ^ i * a (t * (p ^ (e + 1 - i) * q) ^ 2) +
              (if i = e then α ^ (e + 1) * a (t * q ^ 2)
               else eps * (p : ℂ) ^ (2 * k - 1) * (α ^ i * a (t * (p ^ (e - 1 - i) * q) ^ 2))) := by
        intro i hi
        have hie : i ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hm_pos : 1 ≤ p ^ (e - i) * q := Nat.mul_pos (pow_pos hp.pos _) hq_pos
        have hh := hhecke (p ^ (e - i) * q) hm_pos
        have hmul_p : p * (p ^ (e - i) * q) = p ^ (e + 1 - i) * q := by
          rw [show e + 1 - i = (e - i) + 1 by omega, pow_succ]; ring
        rw [hmul_p] at hh
        by_cases hlast : i = e
        · subst hlast
          have hnd : ¬ p ∣ p ^ (e - e) * q := by simpa using hcop_q
          rw [if_neg hnd] at hh
          simp only [Nat.sub_self, pow_zero, one_mul] at hh
          rw [if_pos rfl, Nat.sub_self, pow_zero, one_mul,
            show lam * (α ^ e * a (t * q ^ 2)) = α ^ e * (lam * a (t * q ^ 2)) by ring, hh]
          rw [pow_succ]; ring
        · have hlt : i < e := lt_of_le_of_ne hie hlast
          have hd_m : p ∣ p ^ (e - i) * q :=
            (dvd_pow_self p (by omega : e - i ≠ 0)).mul_right q
          have hdiv_m : (p ^ (e - i) * q) / p = p ^ (e - 1 - i) * q := by
            have : p ^ (e - i) * q = p * (p ^ (e - 1 - i) * q) := by
              rw [show e - i = (e - 1 - i) + 1 by omega, pow_succ]; ring
            rw [this]; exact Nat.mul_div_cancel_left _ hp.pos
          rw [if_pos hd_m, hdiv_m] at hh
          rw [if_neg hlast,
            show lam * (α ^ i * a (t * (p ^ (e - i) * q) ^ 2)) = α ^ i * (lam * a (t * (p ^ (e - i) * q) ^ 2)) by ring,
            hh]
          ring
      conv_rhs => rw [Finset.mul_sum, Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      rw [show range (e + 2) = insert (e + 1) (range (e + 1)) by ext x; simp [Finset.range_add_one]]
      rw [Finset.sum_insert (by simp)]
      have hlast_term : (∑ i ∈ range (e + 1),
          if i = e then α ^ (e + 1) * a (t * q ^ 2)
          else eps * (p : ℂ) ^ (2 * k - 1) * (α ^ i * a (t * (p ^ (e - 1 - i) * q) ^ 2))) =
          α ^ (e + 1) * a (t * q ^ 2) +
            if e = 0 then 0 else eps * (p : ℂ) ^ (2 * k - 1) *
              ∑ i ∈ range e, α ^ i * a (t * (p ^ (e - 1 - i) * q) ^ 2) := by
        rw [Finset.sum_range_succ, if_pos rfl]
        by_cases he0 : e = 0
        · rw [he0]; simp
        · rw [if_neg he0, add_comm]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [if_neg (by have := mem_range.mp hi; omega)]
      rw [hlast_term]
      simp only [Nat.sub_self, pow_zero, one_mul]
      ring
    by_cases he0 : e = 0
    · have hnd : ¬ p ∣ p ^ e * r := by rw [he0, pow_zero, one_mul]; exact hcop_r
      rw [if_neg hnd, add_zero]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hk' := hkey d hd
      rw [if_pos he0, add_zero] at hk'
      rw [← mul_assoc]
      have hl : (∑ i ∈ range (e + 1 + 1),
            (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e + 1 - i) * (r / d)) ^ 2)) =
          lam * ∑ i ∈ range (e + 1),
            (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e - i) * (r / d)) ^ 2) := hk'
      rw [hl]; ring
    · have hdp : p ∣ p ^ e * r := (dvd_pow_self p he0).mul_right r
      have hdiv_n : p ^ e * r / p = p ^ (e - 1) * r := by
        have : p ^ e * r = p * (p ^ (e - 1) * r) := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
          ring
        rw [this]; exact Nat.mul_div_cancel_left _ hp.pos
      rw [if_pos hdp, hdiv_n, hfac (e - 1) r hcop_r hr_pos, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hk' := hkey d hd
      rw [if_neg he0] at hk'
      have hfactor : ψ d * (d : ℂ) ^ (k - 1) *
          (∑ i ∈ range (e + 2), (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e + 1 - i) * (r / d)) ^ 2)) +
          eps * (p : ℂ) ^ (2 * k - 1) * (ψ d * (d : ℂ) ^ (k - 1) *
            ∑ i ∈ range e, (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e - 1 - i) * (r / d)) ^ 2)) =
          ψ d * (d : ℂ) ^ (k - 1) *
            ((∑ i ∈ range (e + 2), (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e + 1 - i) * (r / d)) ^ 2)) +
              eps * (p : ℂ) ^ (2 * k - 1) *
                ∑ i ∈ range e, (ψ p * (p : ℂ) ^ (k - 1)) ^ i * a (t * (p ^ (e - 1 - i) * (r / d)) ^ 2)) := by ring
      rw [show e + 1 + 1 = e + 2 by omega, show e - 1 + 1 = e by omega]
      rw [hfactor, hk']; ring
  · -- 4. Nebentypus squaring check: χ² = χ ↔ χ = 1
    intro M _ χ
    have hiff : χ ^ 2 = χ ↔ χ = 1 := by
      constructor
      · intro hsq
        ext x
        have hx : IsUnit (x : ZMod M) := x.isUnit
        have hxsq : χ x * χ x = χ x := by
          have := congrArg (fun f : DirichletCharacter ℂ M ↦ f x) hsq
          simpa [sq, MulChar.mul_apply] using this
        have hne : χ x ≠ 0 := by
          have hmul : χ x * χ⁻¹ x = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]
          intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
        rw [MulChar.one_apply hx]
        exact mul_left_cancel₀ hne (by rw [mul_one]; exact hxsq)
      · intro h1; rw [h1, one_pow]
    exact ⟨hiff, fun _ hne hsq ↦ hne (hiff.mp hsq)⟩

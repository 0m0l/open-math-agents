import OMAStatements.S_mo_444172

namespace OMA_mo_444172

open OMA.S_mo_444172 Matrix Filter
open scoped RestrictedProduct Matrix.Norms.Elementwise

noncomputable section

private lemma norm_det_eq_one_of_mem_Kp {p : Nat.Primes} {g : GL2 (Qp p)} (hg : g ∈ Kp p) :
    ‖g.val.det‖ = 1 := by
  have hle : ∀ u : GL2 (Qp p), (∀ i j, ‖u i j‖ ≤ 1) → ‖u.val.det‖ ≤ 1 := by
    intro u hu
    rw [Matrix.det_fin_two, sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (by rw [norm_mul]; exact mul_le_one₀ (hu 0 0) (norm_nonneg _) (hu 1 1))
      (by rw [norm_neg, norm_mul]; exact mul_le_one₀ (hu 0 1) (norm_nonneg _) (hu 1 0)))
  have h1 : ‖g.val.det‖ ≤ 1 := hle g (fun i j => (hg i j).1)
  have h2 : ‖(g⁻¹).val.det‖ ≤ 1 := hle g⁻¹ (fun i j => (hg i j).2)
  have hmul : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul]
    have : g.val * (g⁻¹).val = 1 := by
      change (g * g⁻¹).val = 1; simp
    rw [this, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

private def finiteFactor (x : FiniteGL) : ℂ :=
  ∏ᶠ p : Nat.Primes, (‖(x p).val.det‖ : ℂ) ^ 2

private def fCounter (g : AdelicGL) : ℂ :=
  ((g.1.val.det : ℂ) ^ 2) * finiteFactor g.2

private lemma mulSupport_finiteFactor_finite (x : FiniteGL) :
    (Function.mulSupport fun p : Nat.Primes => (‖(x p).val.det‖ : ℂ) ^ 2).Finite := by
  have h : ∀ᶠ p : Nat.Primes in cofinite, (‖(x p).val.det‖ : ℂ) ^ 2 = 1 := by
    filter_upwards [x.2] with p hp
    have h1 : ‖(x p).val.det‖ = 1 := norm_det_eq_one_of_mem_Kp hp
    rw [h1]; simp
  simpa [Function.mulSupport] using h

private lemma norm_padic_nat_prime_self (p : Nat.Primes) :
    ‖(p.val : Qp p)‖ = (p.val : ℝ)⁻¹ := by
  let _ : Fact p.val.Prime := primeFact p
  exact Padic.norm_p

private lemma norm_padic_nat_of_not_dvd {p : Nat.Primes} {n : ℕ} (hndvd : ¬ p.val ∣ n) :
    ‖(n : Qp p)‖ = 1 := by
  let _ : Fact p.val.Prime := primeFact p
  have hn0 : n ≠ 0 := by rintro rfl; exact hndvd (dvd_zero _)
  have h1 : ‖(n : Qp p)‖ ≤ 1 := by
    have := Padic.norm_rat_le_one (p := p.val) (q := (n : ℚ)) (by simpa using p.property.not_dvd_one)
    simpa using this
  have h2 : ‖((n : Qp p)⁻¹)‖ ≤ 1 := by
    have hden : ((n : ℚ)⁻¹).den = n := by
      have : (n : ℚ)⁻¹ = Rat.divInt 1 n := by simp [Rat.divInt_eq_div]
      rw [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hn0)]
    have := Padic.norm_rat_le_one (p := p.val) (q := (n : ℚ)⁻¹) (by rw [hden]; exact hndvd)
    simpa using this
  have hmul : ‖(n : Qp p)‖ * ‖(n : Qp p)⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), norm_one]
  nlinarith [norm_nonneg (n : Qp p), norm_nonneg (n : Qp p)⁻¹]

private lemma norm_padic_nat_prime_ne {p q : Nat.Primes} (h : p ≠ q) :
    ‖(q.val : Qp p)‖ = 1 := by
  have hndvd : ¬ p.val ∣ q.val := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq p.property q.property).mp hdvd
    exact h (Subtype.ext this)
  exact norm_padic_nat_of_not_dvd hndvd

private lemma rat_prod_formula_nat (m : ℕ) (hm : m ≠ 0) :
    (m : ℝ) * ∏ᶠ p : Nat.Primes, ‖(m : Qp p)‖ = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p₀, hp₀, hdvd⟩ := Nat.exists_prime_and_dvd hm1
      rcases hdvd with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hm
      have hk_lt : k < p₀ * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp₀.one_lt
      have hfin_p₀ : (Function.mulSupport fun p : Nat.Primes => ‖(p₀ : Qp p)‖).Finite := by
        let q₀ : Nat.Primes := ⟨p₀, hp₀⟩
        apply (Set.finite_singleton q₀).subset
        intro p hp
        by_contra hne
        exact hp (norm_padic_nat_prime_ne (q := q₀) (fun heq => hne (by simpa using heq)))
      have hfin_k : (Function.mulSupport fun p : Nat.Primes => ‖(k : Qp p)‖).Finite := by
        apply ((Set.finite_Iic k).preimage Subtype.val_injective.injOn).subset
        intro p hp
        by_contra hgt
        change ¬ p.val ≤ k at hgt
        push Not at hgt
        have hndvd : ¬ p.val ∣ k := fun hd => not_le_of_gt hgt (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd)
        exact hp (norm_padic_nat_of_not_dvd hndvd)
      have hp₀_prod : ∏ᶠ p : Nat.Primes, ‖(p₀ : Qp p)‖ = (p₀ : ℝ)⁻¹ := by
        let q₀ : Nat.Primes := ⟨p₀, hp₀⟩
        have hsub : (Function.mulSupport fun p : Nat.Primes => ‖(p₀ : Qp p)‖) ⊆ ({q₀} : Finset Nat.Primes) := by
          intro p hp
          simp only [Finset.coe_singleton, Set.mem_singleton_iff]
          by_contra hne
          exact hp (norm_padic_nat_prime_ne (q := q₀) hne)
        rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_singleton]
        exact norm_padic_nat_prime_self q₀
      have hmul : (∏ᶠ p : Nat.Primes, ‖((p₀ * k : ℕ) : Qp p)‖) =
          (∏ᶠ p : Nat.Primes, ‖(p₀ : Qp p)‖) * (∏ᶠ p : Nat.Primes, ‖(k : Qp p)‖) := by
        simp_rw [Nat.cast_mul, norm_mul]
        exact finprod_mul_distrib hfin_p₀ hfin_k
      rw [hmul, hp₀_prod, Nat.cast_mul]
      have hp0_ne : (p₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
      calc (p₀ : ℝ) * (k : ℝ) * ((p₀ : ℝ)⁻¹ * ∏ᶠ p : Nat.Primes, ‖(k : Qp p)‖)
          = ((p₀ : ℝ) * (p₀ : ℝ)⁻¹) * ((k : ℝ) * ∏ᶠ p : Nat.Primes, ‖(k : Qp p)‖) := by ring
        _ = 1 * 1 := by rw [mul_inv_cancel₀ hp0_ne, ih k hk_lt hk0]
        _ = 1 := one_mul 1

private lemma rat_prod_formula (q : ℚ) (hq : q ≠ 0) :
    |(q : ℝ)| * ∏ᶠ p : Nat.Primes, ‖(q : Qp p)‖ = 1 := by
  have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hd0 : q.den ≠ 0 := q.den_nz
  have hfin_n : (Function.mulSupport fun p : Nat.Primes => ‖(q.num.natAbs : Qp p)‖).Finite := by
    apply ((Set.finite_Iic q.num.natAbs).preimage Subtype.val_injective.injOn).subset
    intro p hp
    by_contra hgt
    change ¬ p.val ≤ q.num.natAbs at hgt
    push Not at hgt
    have hndvd : ¬ p.val ∣ q.num.natAbs := fun hd => not_le_of_gt hgt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
    exact hp (norm_padic_nat_of_not_dvd hndvd)
  have hfin_d : (Function.mulSupport fun p : Nat.Primes => ‖(q.den : Qp p)‖⁻¹).Finite := by
    apply ((Set.finite_Iic q.den).preimage Subtype.val_injective.injOn).subset
    intro p hp
    by_contra hgt
    change ¬ p.val ≤ q.den at hgt
    push Not at hgt
    have hndvd : ¬ p.val ∣ q.den := fun hd => not_le_of_gt hgt (Nat.le_of_dvd q.den_pos hd)
    exact hp (by simp [norm_padic_nat_of_not_dvd hndvd])
  have hq_norm : ∀ p : Nat.Primes, ‖(q : Qp p)‖ = ‖(q.num.natAbs : Qp p)‖ * ‖(q.den : Qp p)‖⁻¹ := by
    intro p
    have hq_eq : (q : Qp p) = (q.num : Qp p) / (q.den : Qp p) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    rw [hq_eq, norm_div, div_eq_mul_inv]
    congr 1
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h]; rw [Int.cast_natCast]
    · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
  have hq_real : |(q : ℝ)| = (q.num.natAbs : ℝ) * (q.den : ℝ)⁻¹ := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, div_eq_mul_inv]
    congr 1
    · rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    · rw [abs_of_pos (Nat.cast_pos.mpr q.den_pos)]
  simp_rw [hq_norm]
  rw [finprod_mul_distrib hfin_n hfin_d, hq_real]
  have hinv : (∏ᶠ p : Nat.Primes, ‖(q.den : Qp p)‖⁻¹) = (∏ᶠ p : Nat.Primes, ‖(q.den : Qp p)‖)⁻¹ := by
    rw [← finprod_inv_distrib]
  rw [hinv]
  have hn := rat_prod_formula_nat q.num.natAbs hn0
  have hd := rat_prod_formula_nat q.den hd0
  have hdp : ∏ᶠ p : Nat.Primes, ‖(q.den : Qp p)‖ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; norm_num at hd
  have hdn : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  calc (q.num.natAbs : ℝ) * (q.den : ℝ)⁻¹ *
        ((∏ᶠ p : Nat.Primes, ‖(q.num.natAbs : Qp p)‖) * (∏ᶠ p : Nat.Primes, ‖(q.den : Qp p)‖)⁻¹)
      = ((q.num.natAbs : ℝ) * ∏ᶠ p : Nat.Primes, ‖(q.num.natAbs : Qp p)‖) *
        ((q.den : ℝ) * ∏ᶠ p : Nat.Primes, ‖(q.den : Qp p)‖)⁻¹ := by
          rw [mul_inv]; ring
    _ = 1 * 1⁻¹ := by rw [hn, hd]
    _ = 1 := by norm_num

private lemma leftInvariant_fCounter : LeftInvariant fCounter := by
  intro γ g
  unfold fCounter finiteFactor
  have hq : γ.val.det ≠ 0 := by
    intro h0
    have h1 : γ.val.det * (γ⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul]; change (γ * γ⁻¹).val.det = 1; simp
    rw [h0, zero_mul] at h1; norm_num at h1
  have hreal : ((OMA.S_mo_444172.diagonal γ * g).1.val.det : ℂ) ^ 2 = ((γ.val.det : ℂ) ^ 2) * ((g.1.val.det : ℂ) ^ 2) := by
    have hdet : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ).val.det = (γ.val.det : ℝ) := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
    change (((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ).val * g.1.val).det : ℂ) ^ 2 = _
    rw [Matrix.det_mul, hdet, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_pow]
  have hfin_γ : (Function.mulSupport fun p : Nat.Primes => (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2).Finite := by
    have h1 : ∀ᶠ p : Nat.Primes in cofinite, ((OMA.S_mo_444172.diagonal γ).2 p) ∈ Kp p := (OMA.S_mo_444172.diagonal γ).2.2
    have h2 : ∀ᶠ p : Nat.Primes in cofinite, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2 = 1 := by
      filter_upwards [h1] with p hp
      have hdet : ((OMA.S_mo_444172.diagonal γ).2 p).val.det = ((γ.val.det : ℚ) : Qp p) := by
        change (Matrix.GeneralLinearGroup.map (Rat.castHom (Qp p)) γ).val.det = _
        rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
      rw [← hdet, norm_det_eq_one_of_mem_Kp hp]; simp
    simpa [Function.mulSupport] using h2
  have hfin_prod : (∏ᶠ p : Nat.Primes, (‖(((OMA.S_mo_444172.diagonal γ * g).2 p).val.det)‖ : ℂ) ^ 2) =
      (∏ᶠ p : Nat.Primes, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2) *
      (∏ᶠ p : Nat.Primes, (‖((g.2 p).val.det)‖ : ℂ) ^ 2) := by
    have hterm : ∀ p : Nat.Primes, (‖(((OMA.S_mo_444172.diagonal γ * g).2 p).val.det)‖ : ℂ) ^ 2 =
        (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2 * (‖((g.2 p).val.det)‖ : ℂ) ^ 2 := by
      intro p
      have hdet : ((OMA.S_mo_444172.diagonal γ * g).2 p).val.det = ((γ.val.det : ℚ) : Qp p) * (g.2 p).val.det := by
        have h1 : (Matrix.GeneralLinearGroup.map (Rat.castHom (Qp p)) γ).val.det = ((γ.val.det : ℚ) : Qp p) := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
        change ((Matrix.GeneralLinearGroup.map (Rat.castHom (Qp p)) γ).val * (g.2 p).val).det = _
        rw [Matrix.det_mul, h1]
      rw [hdet, norm_mul]; push_cast; ring
    simp_rw [hterm]
    exact finprod_mul_distrib hfin_γ (mulSupport_finiteFactor_finite g.2)
  rw [hreal, hfin_prod]
  have hprod_one : ((γ.val.det : ℂ) ^ 2) * (∏ᶠ p : Nat.Primes, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2) = 1 := by
    have hr := rat_prod_formula γ.val.det hq
    have hfin_r : (Function.mulSupport fun p : Nat.Primes => ‖((γ.val.det : ℚ) : Qp p)‖).Finite := by
      apply hfin_γ.subset
      intro p hp
      simp only [Function.mem_mulSupport] at hp ⊢
      intro h1
      have h2 : ‖((γ.val.det : ℚ) : Qp p)‖ ^ 2 = 1 := by exact_mod_cast h1
      have hnn := norm_nonneg ((γ.val.det : ℚ) : Qp p)
      exact hp (by nlinarith)
    have hsq : (∏ᶠ p : Nat.Primes, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2) =
        ((∏ᶠ p : Nat.Primes, ‖((γ.val.det : ℚ) : Qp p)‖ : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow]
      have h1 : (∏ᶠ p : Nat.Primes, ‖((γ.val.det : ℚ) : Qp p)‖ ^ 2) =
          (∏ᶠ p : Nat.Primes, ‖((γ.val.det : ℚ) : Qp p)‖) ^ 2 := by
        simp_rw [sq]
        exact finprod_mul_distrib hfin_r hfin_r
      rw [← h1]
      have hsub1 : (Function.mulSupport fun p : Nat.Primes => (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2) ⊆
          (hfin_r.toFinset : Set Nat.Primes) := by
        intro p hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport] at hp ⊢
        intro h1; exact hp (by simp [h1])
      have hsub2 : (Function.mulSupport fun p : Nat.Primes => ‖((γ.val.det : ℚ) : Qp p)‖ ^ 2) ⊆
          (hfin_r.toFinset : Set Nat.Primes) := by
        intro p hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_mulSupport] at hp ⊢
        intro h1; exact hp (by simp [h1])
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub1, finprod_eq_prod_of_mulSupport_subset _ hsub2]
      push_cast; rfl
    rw [hsq]
    have hq_sq : ((γ.val.det : ℂ) ^ 2) = (((|(γ.val.det : ℝ)| : ℝ) : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, Complex.ofReal_ratCast]
    rw [hq_sq, ← mul_pow]
    have : (((|(γ.val.det : ℝ)| : ℝ) : ℂ) * ((∏ᶠ p : Nat.Primes, ‖((γ.val.det : ℚ) : Qp p)‖ : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hr
    rw [this, one_pow]
  calc ((γ.val.det : ℂ) ^ 2) * ((g.1.val.det : ℂ) ^ 2) *
        ((∏ᶠ p : Nat.Primes, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2) *
          ∏ᶠ p : Nat.Primes, (‖((g.2 p).val.det)‖ : ℂ) ^ 2)
      = (((γ.val.det : ℂ) ^ 2) * (∏ᶠ p : Nat.Primes, (‖((γ.val.det : ℚ) : Qp p)‖ : ℂ) ^ 2)) *
        (((g.1.val.det : ℂ) ^ 2) * ∏ᶠ p : Nat.Primes, (‖((g.2 p).val.det)‖ : ℂ) ^ 2) := by ring
    _ = ((g.1.val.det : ℂ) ^ 2) * ∏ᶠ p : Nat.Primes, (‖((g.2 p).val.det)‖ : ℂ) ^ 2 := by
        rw [hprod_one, one_mul]

private lemma fCounter_mul_K {g k : AdelicGL} (hk : InK k) : fCounter (g * k) = fCounter g := by
  unfold fCounter finiteFactor
  have h1 : ((g * k).1.val.det : ℂ) ^ 2 = (g.1.val.det : ℂ) ^ 2 := by
    have hk_det : k.1.val.det ^ 2 = 1 := by
      have := congrArg Matrix.det hk.1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      linarith [sq k.1.val.det]
    change ((g.1.val * k.1.val).det : ℂ) ^ 2 = _
    rw [Matrix.det_mul]; push_cast
    have hk_c : (k.1.val.det : ℂ) ^ 2 = 1 := by exact_mod_cast hk_det
    calc ((g.1.val.det : ℂ) * (k.1.val.det : ℂ)) ^ 2
        = (g.1.val.det : ℂ) ^ 2 * (k.1.val.det : ℂ) ^ 2 := mul_pow _ _ 2
      _ = (g.1.val.det : ℂ) ^ 2 := by rw [hk_c, mul_one]
  have h2 : ∀ p : Nat.Primes, (‖((g.2 * k.2) p).val.det‖ : ℂ) ^ 2 = (‖(g.2 p).val.det‖ : ℂ) ^ 2 := by
    intro p
    change (‖((g.2 p).val * (k.2 p).val).det‖ : ℂ) ^ 2 = _
    rw [Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_Kp (hk.2 p), mul_one]
  rw [h1]
  congr 1
  exact finprod_congr h2

private lemma kFinite_fCounter : KFinite fCounter := by
  unfold KFinite
  have hsub : Submodule.span ℂ { h : AdelicGL → ℂ | ∃ k, InK k ∧ h = fun g => fCounter (g * k) } ≤
      Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ)) := by
    rw [Submodule.span_le]
    rintro h ⟨k, hk, rfl⟩
    have heq : (fun g => fCounter (g * k)) = fCounter := funext fun g => fCounter_mul_K hk
    rw [heq]
    exact Submodule.subset_span rfl
  haveI : FiniteDimensional ℂ (Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton fCounter)
  exact Submodule.finiteDimensional_of_le hsub

private lemma extend_fCounter_eq (x : FiniteGL) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A) :
    extend fCounter x A = finiteFactor x * ((A.det : ℂ) ^ 2) := by
  unfold extend
  rw [dif_pos hA]
  unfold fCounter
  change ((hA.unit.val.det : ℂ) ^ 2) * finiteFactor x = _
  rw [IsUnit.unit_spec, mul_comm]

private lemma smooth_fCounter : Smooth fCounter := by
  constructor
  · intro x
    have hcont : ContDiff ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℝ => finiteFactor x * ((A.det : ℂ) ^ 2)) := by
      have hdet : ContDiff ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℝ => A.det) := by
        simp_rw [Matrix.det_fin_two]
        have hentry : ∀ i j : Fin 2, ContDiff ℝ ⊤ (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) :=
          fun i j => (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 2 → ℝ) i)
        exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
      have hofReal : ContDiff ℝ ⊤ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := Complex.ofRealCLM.contDiff
      exact contDiff_const.mul ((hofReal.comp hdet).pow 2)
    exact hcont.contDiffOn.congr (fun A hA => extend_fCounter_eq x hA)
  · let U : Subgroup FiniteGL :=
      { carrier := { u | ∀ p, u p ∈ Kp p }
        one_mem' := fun p => (Kp p).one_mem
        mul_mem' := fun ha hb p => (Kp p).mul_mem (ha p) (hb p)
        inv_mem' := fun ha p => (Kp p).inv_mem (ha p) }
    refine ⟨U, ?_, ?_⟩
    · change IsOpen { u : FiniteGL | ∀ p, u p ∈ (Kp p : Set (GL2 (Qp p))) }
      refine RestrictedProduct.isOpen_forall_mem fun p => ?_
      let _ : Fact p.val.Prime := primeFact p
      have hball : IsOpen (Metric.closedBall (0 : Qp p) 1) :=
        IsUltrametricDist.isOpen_closedBall (0 : Qp p) (by norm_num)
      have hset : (Kp p : Set (GL2 (Qp p))) =
          ⋂ i : Fin 2, ⋂ j : Fin 2,
            ((fun g : GL2 (Qp p) => g.val i j) ⁻¹' Metric.closedBall (0 : Qp p) 1) ∩
            ((fun g : GL2 (Qp p) => (g⁻¹).val i j) ⁻¹' Metric.closedBall (0 : Qp p) 1) := by
        ext g
        simp [Kp, Metric.mem_closedBall, dist_zero_right]
      rw [hset]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
      · exact hball.preimage ((continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Qp p)))))
      · exact hball.preimage ((continuous_apply j).comp ((continuous_apply i).comp ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (Qp p))).comp continuous_inv)))
    · intro x y u hu
      have h2 : ∀ p : Nat.Primes, (‖((x * u) p).val.det‖ : ℂ) ^ 2 = (‖(x p).val.det‖ : ℂ) ^ 2 := by
        intro p
        change (‖((x p).val * (u p).val).det‖ : ℂ) ^ 2 = _
        rw [Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_Kp (hu p), mul_one]
      unfold fCounter finiteFactor
      congr 1
      exact finprod_congr h2

private lemma D_const_mul (X : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (f : AdelicGL → ℂ) (g : AdelicGL) :
    D X (c • f) g = c * D X f g := by
  unfold D
  have hfun : (fun t : ℝ => extend (c • f) g.2 (g.1.val * (1 + t • X))) =
      fun t : ℝ => c * extend f g.2 (g.1.val * (1 + t • X)) := by
    ext t
    unfold extend
    split_ifs with h <;> simp
  rw [hfun, deriv_const_mul_field]

private lemma D_fCounter (X : Matrix (Fin 2) (Fin 2) ℝ) (g : AdelicGL) :
    D X fCounter g = (2 * ((Matrix.trace X : ℝ) : ℂ)) * fCounter g := by
  unfold D
  have hdet_poly : ∀ t : ℝ, (g.1.val * (1 + t • X)).det =
      g.1.val.det * (1 + t * Matrix.trace X + t ^ 2 * X.det) := by
    intro t
    rw [Matrix.det_mul]
    congr 1
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, zero_add]
    ring
  have hunit_nhds : ∀ᶠ t : ℝ in nhds 0, IsUnit (g.1.val * (1 + t • X)) := by
    have hcont : Continuous (fun t : ℝ => (1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) := by
      fun_prop
    have h0 : (1 : ℝ) + 0 * Matrix.trace X + 0 ^ 2 * X.det ≠ 0 := by norm_num
    filter_upwards [hcont.continuousAt.eventually_ne h0] with t ht
    rw [Matrix.isUnit_iff_isUnit_det, hdet_poly t, isUnit_iff_ne_zero]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit)) ht
  have heq : (fun t : ℝ => extend fCounter g.2 (g.1.val * (1 + t • X))) =ᶠ[nhds 0]
      fun t : ℝ => fCounter g * ((1 + t * Matrix.trace X + t ^ 2 * X.det : ℝ) : ℂ) ^ 2 := by
    filter_upwards [hunit_nhds] with t ht
    rw [extend_fCounter_eq g.2 ht, hdet_poly t]
    unfold fCounter
    push_cast; ring
  rw [heq.deriv_eq]
  have hderiv_real : HasDerivAt (fun t : ℝ => (1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) (Matrix.trace X) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t * Matrix.trace X) (Matrix.trace X) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (Matrix.trace X)).const_add (1 : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * X.det) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const X.det)
    have h12 := h1.add h2
    rw [add_zero] at h12
    exact h12
  have hderiv_real_sq : HasDerivAt (fun t : ℝ => ((1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) ^ 2)
      (2 * Matrix.trace X) 0 := by
    have hm := hderiv_real.mul hderiv_real
    have hfun : (fun t : ℝ => ((1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) ^ 2) =
        fun t : ℝ => ((1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) * ((1 : ℝ) + t * Matrix.trace X + t ^ 2 * X.det) := by
      ext t; ring
    have h0 : (1 : ℝ) + 0 * Matrix.trace X + 0 ^ 2 * X.det = 1 := by ring
    rw [h0, mul_one, one_mul, ← two_mul] at hm
    rw [hfun]
    exact hm
  have hderiv_sq : HasDerivAt (fun t : ℝ => ((1 + t * Matrix.trace X + t ^ 2 * X.det : ℝ) : ℂ) ^ 2)
      (2 * ((Matrix.trace X : ℝ) : ℂ)) 0 := by
    have h := hderiv_real_sq.ofReal_comp
    simpa [Complex.ofReal_pow, Complex.ofReal_mul] using h
  have hderiv_full := hderiv_sq.const_mul (fCounter g)
  rw [hderiv_full.deriv, mul_comm]

private lemma centralOp_fCounter (b : Bool) :
    centralOp b fCounter = (if b then (8 : ℂ) else 4) • fCounter := by
  ext g
  cases b
  · simp only [centralOp, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    rw [D_fCounter, D_fCounter]
    have h0 : Matrix.trace (E 0 0) = 1 := by simp [E, Matrix.trace_fin_two]
    have h1 : Matrix.trace (E 1 1) = 1 := by simp [E, Matrix.trace_fin_two]
    rw [h0, h1]; push_cast; ring
  · simp only [centralOp, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ ij : Fin 2 × Fin 2,
        D (E ij.1 ij.2) (D (E ij.2 ij.1) fCounter) g =
          (2 * ((Matrix.trace (E ij.2 ij.1) : ℝ) : ℂ)) * ((2 * ((Matrix.trace (E ij.1 ij.2) : ℝ) : ℂ)) * fCounter g) := by
      intro ij
      have hinner : D (E ij.2 ij.1) fCounter = (2 * ((Matrix.trace (E ij.2 ij.1) : ℝ) : ℂ)) • fCounter := by
        ext h; exact D_fCounter (E ij.2 ij.1) h
      rw [hinner, D_const_mul, D_fCounter]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : Matrix.trace (E 0 0) = 1 := by simp [E, Matrix.trace_fin_two]
    have h11 : Matrix.trace (E 1 1) = 1 := by simp [E, Matrix.trace_fin_two]
    have h01 : Matrix.trace (E 0 1) = 0 := by simp [E, Matrix.trace_fin_two]
    have h10 : Matrix.trace (E 1 0) = 0 := by simp [E, Matrix.trace_fin_two]
    rw [h00, h11, h01, h10]; push_cast; ring

private lemma centralOp_smul (b : Bool) (c : ℂ) (f : AdelicGL → ℂ) :
    centralOp b (c • f) = c • centralOp b f := by
  ext g
  cases b
  · simp only [centralOp, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => D_const_mul (E i i) c f g
  · simp only [centralOp, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have h1 : D (E ij.2 ij.1) (c • f) = c • D (E ij.2 ij.1) f := by
      ext h; exact D_const_mul (E ij.2 ij.1) c f h
    rw [h1, D_const_mul]

private lemma zFinite_fCounter : ZFinite fCounter := by
  unfold ZFinite
  have hsub : Submodule.span ℂ (Set.range (fun l : List Bool => l.foldr centralOp fCounter)) ≤
      Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact Submodule.subset_span rfl
    | cons b bs ih =>
      change centralOp b (List.foldr centralOp fCounter bs) ∈ Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ))
      change List.foldr centralOp fCounter bs ∈ Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ)) at ih
      rw [Submodule.mem_span_singleton] at ih ⊢
      rcases ih with ⟨c, hc⟩
      rw [← hc, centralOp_smul, centralOp_fCounter, smul_smul]
      exact ⟨_, rfl⟩
  haveI : FiniteDimensional ℂ (Submodule.span ℂ ({fCounter} : Set (AdelicGL → ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton fCounter)
  exact Submodule.finiteDimensional_of_le hsub

private lemma moderateSlice_fCounter : ModerateSlice fCounter := by
  intro x
  refine ⟨4 * (‖finiteFactor x‖ + 1), 4, by positivity, by norm_num, fun y => ?_⟩
  unfold fCounter
  rw [norm_mul, norm_pow, Complex.norm_real]
  have hdet : ‖y.val.det‖ ≤ 2 * height y ^ 2 := by
    have h00 : ‖y.val 0 0‖ ≤ height y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h01 : ‖y.val 0 1‖ ≤ height y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have h10 : ‖y.val 1 0‖ ≤ height y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have h11 : ‖y.val 1 1‖ ≤ height y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hnn : 0 ≤ height y := le_trans (norm_nonneg _) h00
    rw [Matrix.det_fin_two]
    calc ‖y.val 0 0 * y.val 1 1 - y.val 0 1 * y.val 1 0‖
        ≤ ‖y.val 0 0 * y.val 1 1‖ + ‖y.val 0 1 * y.val 1 0‖ := norm_sub_le _ _
      _ = ‖y.val 0 0‖ * ‖y.val 1 1‖ + ‖y.val 0 1‖ * ‖y.val 1 0‖ := by rw [norm_mul, norm_mul]
      _ ≤ height y * height y + height y * height y := by
          gcongr
      _ = 2 * height y ^ 2 := by ring
  have hsq : ‖y.val.det‖ ^ 2 ≤ 4 * height y ^ 4 := by
    have hnn := norm_nonneg y.val.det
    nlinarith [sq_nonneg (height y ^ 2)]
  have hpow : height y ^ (4 : ℝ) = height y ^ (4 : ℕ) := Real.rpow_natCast _ 4
  rw [hpow]
  have h1 : ‖y.val.det‖ ^ 2 * ‖finiteFactor x‖ ≤ 4 * height y ^ 4 * (‖finiteFactor x‖ + 1) := by
    have hnn1 : 0 ≤ ‖finiteFactor x‖ := norm_nonneg _
    have hnn2 : 0 ≤ height y ^ 4 := by positivity
    nlinarith
  linarith

private lemma exists_strictMono_primes (k : ℕ) :
    ∃ p : Fin k → Nat.Primes, StrictMono (fun i => (p i).val) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨p, hp⟩
    let M : ℕ := (Finset.univ.sup fun i : Fin k => (p i).val) + 1
    obtain ⟨q, hqM, hq_prime⟩ := Nat.exists_infinite_primes M
    let qp : Nat.Primes := ⟨q, hq_prime⟩
    refine ⟨Fin.snoc p qp, ?_⟩
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact absurd hij (not_lt_of_ge (Fin.le_last j))
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        dsimp only
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        have hle : (p i).val ≤ Finset.univ.sup (fun i : Fin k => (p i).val) :=
          Finset.le_sup (f := fun i : Fin k => (p i).val) (Finset.mem_univ i)
        change (p i).val < q
        omega
      | cast j =>
        dsimp only
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hp (Fin.castSucc_lt_castSucc_iff.mp hij)

private def diagGL2 (p : Nat.Primes) (e : ℕ) : GL2 (Qp p) :=
  let a : Qp p := (p.val : Qp p) ^ (-(e : ℤ))
  let ainv : Qp p := (p.val : Qp p) ^ (e : ℤ)
  have ha : a * ainv = 1 := by
    let _ : Fact p.val.Prime := primeFact p
    dsimp only [a, ainv]
    rw [← zpow_add₀ (Nat.cast_ne_zero.mpr p.property.ne_zero), neg_add_cancel, zpow_zero]
  have hainv : ainv * a = 1 := by rw [mul_comm, ha]
  { val := !![a, 0; 0, 1]
    inv := !![ainv, 0; 0, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [hainv] }

private lemma norm_det_diagGL2 (p : Nat.Primes) (e : ℕ) :
    ‖(diagGL2 p e).val.det‖ = (p.val : ℝ) ^ e := by
  let _ : Fact p.val.Prime := primeFact p
  unfold diagGL2
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, sub_zero]
  rw [norm_zpow, Padic.norm_p, _root_.zpow_neg, _root_.inv_zpow, inv_inv, zpow_natCast]

private lemma height_diagGL2_le (p : Nat.Primes) (e : ℕ) :
    height (diagGL2 p e) ≤ (p.val : ℝ) ^ e := by
  let _ : Fact p.val.Prime := primeFact p
  have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  have hpe1 : (1 : ℝ) ≤ (p.val : ℝ) ^ e := one_le_pow₀ hp1
  have hpe_inv : ((p.val : ℝ)⁻¹) ^ e ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
  have ha : ‖((p.val : Qp p) ^ (-(e : ℤ)))‖ = (p.val : ℝ) ^ e := by
    rw [norm_zpow, Padic.norm_p, _root_.zpow_neg, _root_.inv_zpow, inv_inv, zpow_natCast]
  have hainv : ‖((p.val : Qp p) ^ (e : ℤ))‖ = ((p.val : ℝ)⁻¹) ^ e := by
    rw [norm_zpow, Padic.norm_p, zpow_natCast]
  unfold height entryHeight
  have hval : (diagGL2 p e).val = !![((p.val : Qp p) ^ (-(e : ℤ))), 0; 0, 1] := rfl
  have hinv : ((diagGL2 p e)⁻¹).val = !![((p.val : Qp p) ^ (e : ℤ)), 0; 0, 1] := rfl
  rw [hval, hinv]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_zero, norm_one, ha, hainv, max_le_iff]
  refine ⟨⟨⟨le_rfl, by positivity⟩, ⟨by positivity, hpe1⟩⟩, ⟨⟨le_trans hpe_inv hpe1, by positivity⟩, ⟨by positivity, hpe1⟩⟩⟩

private lemma not_moderateSup_fCounter : ¬ ModerateSup fCounter := by
  rintro ⟨C, N, hC, hN, hbound⟩
  let k : ℕ := Nat.ceil N + 1
  have hk_gt : N < (k : ℝ) := by
    have : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil N
    have hk : (k : ℝ) = (Nat.ceil N : ℝ) + 1 := by simp [k]
    linarith
  obtain ⟨p, hp_mono⟩ := exists_strictMono_primes k
  have hp_inj : Function.Injective p := fun i j h => hp_mono.injective (congrArg Subtype.val h)
  let P : ℕ := ∏ i : Fin k, (p i).val
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => (p i).property.pos
  let B : ℕ := max P (Nat.ceil (C * (P : ℝ) ^ 2) + 2)
  have hB_ge_P : P ≤ B := le_max_left _ _
  have hB_ge_2 : 2 ≤ B := le_trans (by omega : 2 ≤ Nat.ceil (C * (P : ℝ) ^ 2) + 2) (le_max_right _ _)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_gt_C : C * (P : ℝ) ^ 2 < (B : ℝ) := by
    have h1 : C * (P : ℝ) ^ 2 ≤ (Nat.ceil (C * (P : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C * (P : ℝ) ^ 2) + 2 : ℕ) ≤ B := le_max_right _ _
    have h2' : (Nat.ceil (C * (P : ℝ) ^ 2) : ℝ) + 2 ≤ (B : ℝ) := by exact_mod_cast h2
    linarith
  let e : Fin k → ℕ := fun i => Nat.log (p i).val B
  classical
  let xFun : ∀ q : Nat.Primes, GL2 (Qp q) := fun q =>
    if h : ∃ i : Fin k, p i = q then diagGL2 q (e h.choose) else 1
  have hx_mem : ∀ᶠ q : Nat.Primes in cofinite, xFun q ∈ Kp q := by
    apply Filter.Eventually.mono (Set.finite_range p).compl_mem_cofinite
    intro q hq
    simp only [Set.mem_compl_iff, Set.mem_range] at hq
    simp only [xFun, dif_neg hq]
    exact (Kp q).one_mem
  let x : FiniteGL := ⟨xFun, hx_mem⟩
  -- Bound supHeight (1, x) ≤ B
  have hheight1 : height (1 : GL2 ℝ) ≤ (B : ℝ) := by
    have h1 : height (1 : GL2 ℝ) = 1 := by
      unfold height entryHeight
      simp
    rw [h1]
    exact_mod_cast (by omega : 1 ≤ B)
  have hheight_x : ∀ q : Nat.Primes, height (x q) ≤ (B : ℝ) := by
    intro q
    change height (xFun q) ≤ (B : ℝ)
    unfold xFun
    split_ifs with h
    · refine le_trans (height_diagGL2_le q (e h.choose)) ?_
      have hlog : (p h.choose).val ^ (e h.choose) ≤ B :=
        Nat.pow_log_le_self (p h.choose).val (by omega : B ≠ 0)
      rw [h.choose_spec] at hlog
      exact_mod_cast hlog
    · have h1 : height (1 : GL2 (Qp q)) = 1 := by
        unfold height entryHeight; simp
      rw [h1]
      exact_mod_cast (by omega : 1 ≤ B)
  have hsup_le : supHeight (1, x) ≤ (B : ℝ) := by
    unfold supHeight
    refine max_le hheight1 (ciSup_le hheight_x)
  have hsup_nn : 0 ≤ supHeight (1, x) := by
    unfold supHeight
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_trans (by unfold height entryHeight; simp) (le_max_left _ _))
  -- Lower bound ‖fCounter (1, x)‖
  have hdet1 : ‖fCounter (1, x)‖ = ∏ i : Fin k, ((p i).val ^ (e i) : ℝ) ^ 2 := by
    unfold fCounter finiteFactor
    simp only [Units.val_one, Matrix.det_one, Complex.ofReal_one, one_pow, one_mul]
    have hsupp : (Function.mulSupport fun q : Nat.Primes => (‖(x q).val.det‖ : ℂ) ^ 2) ⊆
        (Finset.univ.image p : Set Nat.Primes) := by
      intro q hq
      simp only [Function.mem_mulSupport] at hq
      by_contra hnot
      have hne : ¬ ∃ i : Fin k, p i = q := by
        rintro ⟨i, rfl⟩; exact hnot (Finset.mem_image_of_mem p (Finset.mem_univ i))
      have : x q = 1 := by change xFun q = 1; simp [xFun, hne]
      exact hq (by simp [this])
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, norm_prod, Finset.prod_image (fun i _ j _ h => hp_inj h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hex : ∃ j : Fin k, p j = p i := ⟨i, rfl⟩
    have hchoose : hex.choose = i := hp_inj hex.choose_spec
    have hxq : x (p i) = diagGL2 (p i) (e i) := by
      change xFun (p i) = _
      simp only [xFun, dif_pos hex, hchoose]
    rw [hxq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_det_diagGL2]
  have hprod_gt : (B : ℝ) ^ k / (P : ℝ) < ∏ i : Fin k, ((p i).val ^ (e i) : ℝ) := by
    have hB_lt : ∀ i : Fin k, (B : ℝ) / ((p i).val : ℝ) < ((p i).val ^ (e i) : ℝ) := by
      intro i
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (p i).property.pos)]
      have hlog : B < (p i).val ^ (e i + 1) := Nat.lt_pow_succ_log_self (p i).property.one_lt B
      have hlog' : (B : ℝ) < ((p i).val : ℝ) ^ (e i + 1) := by exact_mod_cast hlog
      rw [pow_succ] at hlog'
      exact hlog'
    have hP_eq : (P : ℝ) = ∏ i : Fin k, ((p i).val : ℝ) := by simp [P]
    have hBk : (B : ℝ) ^ k = ∏ _ : Fin k, (B : ℝ) := by simp
    rw [hP_eq, hBk, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    simp_rw [← div_eq_mul_inv]
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => div_pos hB_pos (Nat.cast_pos.mpr (p i).property.pos)) (fun i _ => hB_lt i) hk_ne
  have hf_gt : C * (B : ℝ) ^ N < ‖fCounter (1, x)‖ := by
    have hsq_eq : (∏ i : Fin k, ((p i).val ^ (e i) : ℝ) ^ 2) = (∏ i : Fin k, ((p i).val ^ (e i) : ℝ)) ^ 2 :=
      Finset.prod_pow Finset.univ 2 (fun i : Fin k => ((p i).val ^ (e i) : ℝ))
    rw [hdet1, hsq_eq]
    have hsq : ((B : ℝ) ^ k / (P : ℝ)) ^ 2 < (∏ i : Fin k, ((p i).val ^ (e i) : ℝ)) ^ 2 := by
      exact pow_lt_pow_left₀ hprod_gt (by positivity) (by norm_num)
    have hB_pow : (B : ℝ) ^ (N + 1) ≤ (B : ℝ) ^ (2 * k) := by
      have h1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      have hexp : N + 1 ≤ ((2 * k : ℕ) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        push_cast; linarith
      calc (B : ℝ) ^ (N + 1) ≤ (B : ℝ) ^ ((2 * k : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hexp
        _ = (B : ℝ) ^ (2 * k) := Real.rpow_natCast _ _
    have hdiv : C * (B : ℝ) ^ N < ((B : ℝ) ^ k / (P : ℝ)) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm k 2, lt_div_iff₀ (by positivity)]
      have hBN_pos : (0 : ℝ) < (B : ℝ) ^ N := Real.rpow_pos_of_pos hB_pos N
      calc C * (B : ℝ) ^ N * (P : ℝ) ^ 2
          = (C * (P : ℝ) ^ 2) * (B : ℝ) ^ N := by ring
        _ < (B : ℝ) * (B : ℝ) ^ N := mul_lt_mul_of_pos_right hB_gt_C hBN_pos
        _ = (B : ℝ) ^ (N + 1) := by rw [Real.rpow_add hB_pos, Real.rpow_one, mul_comm]
        _ ≤ (B : ℝ) ^ (2 * k) := hB_pow
    exact lt_trans hdiv hsq
  have hle := hbound (1, x)
  have hsup_pow : supHeight (1, x) ^ N ≤ (B : ℝ) ^ N :=
    Real.rpow_le_rpow hsup_nn hsup_le hN.le
  have hle' : ‖fCounter (1, x)‖ ≤ C * (B : ℝ) ^ N :=
    le_trans hle (mul_le_mul_of_nonneg_left hsup_pow hC.le)
  linarith

end

end OMA_mo_444172

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444172.main) := by
  intro h
  have hiff := (h OMA_mo_444172.fCounter
    OMA_mo_444172.leftInvariant_fCounter
    OMA_mo_444172.kFinite_fCounter
    OMA_mo_444172.smooth_fCounter
    OMA_mo_444172.zFinite_fCounter).1
  exact OMA_mo_444172.not_moderateSup_fCounter (hiff.mp OMA_mo_444172.moderateSlice_fCounter)

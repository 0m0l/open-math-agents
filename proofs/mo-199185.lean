import OMAStatements.S_mo_199185

open Polynomial IntermediateField

namespace OMA.P_mo_199185

lemma rou_pm1 {α w : ℂ} (hint : IsIntegral ℚ α) (h3 : (minpoly ℚ α).natDegree = 3)
    (hw : w ∈ ℚ⟮α⟯) (n : ℕ) (hn : 0 < n) (hwn : w ^ n = 1) : w = 1 ∨ w = -1 := by
  have hle : ℚ⟮w⟯ ≤ ℚ⟮α⟯ := adjoin_simple_le_iff.mpr hw
  have hfin : Module.finrank ℚ ℚ⟮α⟯ = 3 := by rw [adjoin.finrank hint, h3]
  have hfo : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hwn⟩
  have hk : 0 < orderOf w := hfo.orderOf_pos
  have hprim : IsPrimitiveRoot w (orderOf w) := IsPrimitiveRoot.orderOf w
  have hwint : IsIntegral ℚ w := (hprim.isIntegral hk).tower_top
  have hdeg : Module.finrank ℚ ℚ⟮w⟯ = (orderOf w).totient := by
    rw [adjoin.finrank hwint, ← cyclotomic_eq_minpoly_rat hprim hk, natDegree_cyclotomic]
  have hdvd : (orderOf w).totient ∣ 3 := by
    rw [← hdeg, ← hfin]; exact finrank_dvd_of_le_right hle
  have h1 : (orderOf w).totient = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
    · exact h
    · exfalso
      have h2 : 2 < orderOf w := by
        by_contra hcon
        push Not at hcon
        interval_cases (orderOf w) <;> simp_all
      have := Nat.totient_even h2
      rw [h] at this
      exact absurd this (by decide)
  have hw2 : w * w = 1 := by
    have hpow := pow_orderOf_eq_one w
    rcases Nat.totient_eq_one_iff.mp h1 with h | h
    · rw [h, pow_one] at hpow; rw [hpow, one_mul]
    · rw [h, sq] at hpow; exact hpow
  exact mul_self_eq_one_iff.mp hw2

theorem main : ∀ f : ℤ[X], f.Monic → f.natDegree = 3 →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ((∃ α β : ℂ, α ≠ β ∧ aeval α f = 0 ∧ aeval β f = 0 ∧ IsOfFinOrder (α / β)) ↔
      ∃ c : ℤ, f = X ^ 3 + C c) := by
  intro f hmon hdeg hirr
  have hmonQ : (f.map (Int.castRingHom ℚ)).Monic := hmon.map _
  have hdegQ : (f.map (Int.castRingHom ℚ)).natDegree = 3 := by
    rw [hmon.natDegree_map]; exact hdeg
  have haevalQ : ∀ r : ℂ, aeval r (f.map (Int.castRingHom ℚ)) = aeval r f := by
    intro r
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  constructor
  · rintro ⟨α, β, hne, hα, hβ, hfo⟩
    obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfo
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [div_zero, zero_pow hn.ne'] at hζn
      exact zero_ne_one hζn
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [zero_div, zero_pow hn.ne'] at hζn
      exact zero_ne_one hζn
    have hαβn : α ^ n = β ^ n := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hβ0)] at hζn
      exact hζn
    set fQ := f.map (Int.castRingHom ℚ) with hfQ
    have hαQ : aeval α fQ = 0 := by rw [haevalQ]; exact hα
    have hint : IsIntegral ℚ α := ⟨fQ, hmonQ, hαQ⟩
    have hmin : minpoly ℚ α = fQ := (minpoly.eq_of_irreducible_of_monic hirr hαQ hmonQ).symm
    have h3 : (minpoly ℚ α).natDegree = 3 := by rw [hmin, hdegQ]
    have transfer : ∀ p : ℚ[X], aeval α p = 0 → ∀ r : ℂ, aeval r f = 0 → aeval r p = 0 := by
      intro p hp r hr
      obtain ⟨q, hq⟩ := hmin ▸ minpoly.dvd ℚ α hp
      rw [hq, map_mul, haevalQ, hr, zero_mul]
    have hfinα : Module.finrank ℚ ℚ⟮α⟯ = 3 := by rw [adjoin.finrank hint, h3]
    have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hint
    have DL : ∀ x ∈ ℚ⟮α⟯, x ∈ (⊥ : IntermediateField ℚ ℂ) ∨ ℚ⟮x⟯ = ℚ⟮α⟯ := by
      intro x hx
      have hle : ℚ⟮x⟯ ≤ ℚ⟮α⟯ := adjoin_simple_le_iff.mpr hx
      have hdvd := finrank_dvd_of_le_right hle
      rw [hfinα] at hdvd
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h | h
      · left
        rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff] at h
        exact h
      · right
        exact IntermediateField.eq_of_le_of_finrank_eq hle (h.trans hfinα.symm)
    -- Step 1: α ^ n is rational
    have hαn_mem : α ^ n ∈ ℚ⟮α⟯ := pow_mem (mem_adjoin_simple_self ℚ α) n
    obtain ⟨d, hd⟩ : ∃ d : ℚ, algebraMap ℚ ℂ d = α ^ n := by
      rcases DL _ hαn_mem with h | h
      · exact IntermediateField.mem_bot.mp h
      · exfalso
        have hmem : α ∈ ℚ⟮α ^ n⟯ := h ▸ mem_adjoin_simple_self ℚ α
        have halg : IsAlgebraic ℚ (α ^ n) := (hint.pow n).isAlgebraic
        have hmem' : α ∈ (ℚ⟮α ^ n⟯).toSubalgebra := hmem
        rw [adjoin_simple_toSubalgebra_of_isAlgebraic halg,
          Algebra.adjoin_singleton_eq_range_aeval] at hmem'
        obtain ⟨p, hp⟩ := hmem'
        have hp' : aeval (α ^ n) p = α := hp
        have hq := transfer (p.comp (X ^ n) - X) (by
          rw [map_sub, aeval_comp, aeval_X, map_pow, aeval_X, hp', sub_self]) β hβ
        rw [map_sub, aeval_comp, aeval_X, map_pow, aeval_X, ← hαβn, hp', sub_eq_zero] at hq
        exact hne hq
    -- Step 2: third root
    set fC := f.map (algebraMap ℤ ℂ) with hfC
    have hfC0 : fC ≠ 0 := (hmon.map _).ne_zero
    have hrootC : ∀ r : ℂ, aeval r f = 0 → r ∈ fC.roots := by
      intro r hr
      rw [mem_roots hfC0, IsRoot, hfC, eval_map_algebraMap, hr]
    have hspl : Splits fC := IsAlgClosed.splits fC
    have hdegC : fC.natDegree = 3 := by rw [hfC, hmon.natDegree_map]; exact hdeg
    have hcard : Multiset.card fC.roots = 3 := by rw [← hspl.natDegree_eq_card_roots, hdegC]
    have hαs := hrootC α hα
    have hβs : β ∈ fC.roots.erase α := Multiset.mem_erase_of_ne hne.symm |>.mpr (hrootC β hβ)
    have hcard2 : Multiset.card ((fC.roots.erase α).erase β) = 1 := by
      rw [Multiset.card_erase_of_mem hβs, Multiset.card_erase_of_mem hαs, hcard]; rfl
    obtain ⟨γ, hγ⟩ := Multiset.card_eq_one.mp hcard2
    have hroots : fC.roots = α ::ₘ β ::ₘ {γ} := by
      rw [← hγ, Multiset.cons_erase hβs, Multiset.cons_erase hαs]
    have hγs : γ ∈ fC.roots := by rw [hroots]; simp
    have hγ : aeval γ f = 0 := by
      have := (mem_roots hfC0).mp hγs
      rw [IsRoot, hfC, eval_map_algebraMap] at this
      exact this
    have hcoef : ((f.coeff 0 : ℤ) : ℂ) = -(α * β * γ) := by
      have := hspl.coeff_zero_eq_prod_roots_of_monic (hmon.map _)
      rw [hdegC, hroots, hfC, coeff_map] at this
      simp at this
      rw [this]; ring
    -- Step 3: γ ^ n = α ^ n
    have hγn : γ ^ n = α ^ n := by
      have := transfer (X ^ n - C d) (by
        rw [map_sub, map_pow, aeval_X, aeval_C, hd, sub_self]) γ hγ
      rw [map_sub, map_pow, aeval_X, aeval_C, hd, sub_eq_zero] at this
      exact this
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hγn
      exact pow_ne_zero n hα0 hγn.symm
    set w := (β / α) * (γ / α) with hw
    have hwn : w ^ n = 1 := by
      rw [hw, mul_pow, div_pow, div_pow, ← hαβn, hγn, div_self (pow_ne_zero _ hα0), one_mul]
    have hwα : w = -((f.coeff 0 : ℤ) : ℂ) / α ^ 3 := by
      rw [hcoef, hw]; field_simp
    have hwmem : w ∈ ℚ⟮α⟯ := by
      rw [hwα]
      refine div_mem (neg_mem ?_) (pow_mem (mem_adjoin_simple_self ℚ α) 3)
      have : ((f.coeff 0 : ℤ) : ℂ) = algebraMap ℚ ℂ ((f.coeff 0 : ℤ) : ℚ) := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    have hpm := rou_pm1 hint h3 hwmem n hn hwn
    -- Step 4: α ^ 3 is rational
    have hw3 : w * α ^ 3 = -((f.coeff 0 : ℤ) : ℂ) := by
      rw [hwα]; field_simp
    obtain ⟨e, he⟩ : ∃ e : ℚ, α ^ 3 = algebraMap ℚ ℂ e := by
      rcases hpm with h | h
      · refine ⟨-((f.coeff 0 : ℤ) : ℚ), ?_⟩
        rw [h, one_mul] at hw3
        rw [hw3]; simp
      · refine ⟨((f.coeff 0 : ℤ) : ℚ), ?_⟩
        rw [h] at hw3
        simp
        linear_combination -hw3
    have hdvd : fQ ∣ X ^ 3 - C e := by
      rw [← hmin]
      apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, aeval_C, he, sub_self]
    have hmon3 : (X ^ 3 - C e : ℚ[X]).Monic := monic_X_pow_sub_C e (by norm_num)
    have heq : X ^ 3 - C e = fQ :=
      eq_of_monic_of_dvd_of_natDegree_le hmonQ hmon3 hdvd (by rw [natDegree_X_pow_sub_C, hdegQ])
    refine ⟨f.coeff 0, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [← hfQ, ← heq]
    have hc : ((f.coeff 0 : ℤ) : ℚ) = -e := by
      have := congrArg (fun p => p.coeff 0) heq
      simp [hfQ, coeff_map] at this
      linarith
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, sub_eq_add_neg]
    rw [← C_neg, ← hc]
    simp
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      have hX : (X ^ 3 + C (0 : ℤ)).map (Int.castRingHom ℚ) = X * X ^ 2 := by simp; ring
      rcases hirr.isUnit_or_isUnit hX with h | h
      · exact not_isUnit_X h
      · exact not_isUnit_X ((isUnit_pow_iff (by norm_num)).mp h)
    have hev : ∀ r : ℂ, aeval r (X ^ 3 + C c) = r ^ 3 + (c : ℂ) := by
      intro r; simp
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : ℂ)) (by norm_num : 0 < 3)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), zero_eq_neg] at hr
      exact hc0 (by exact_mod_cast hr)
    have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
    have hω1 : ω ≠ 1 := hω.ne_one (by norm_num)
    have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
    refine ⟨ω * r, r, ?_, ?_, ?_, ?_⟩
    · intro h
      apply hω1
      have : (ω - 1) * r = 0 := by rw [sub_mul, h, one_mul, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' hr0
    · rw [hev, mul_pow, hω3, one_mul, hr, neg_add_cancel]
    · rw [hev, hr, neg_add_cancel]
    · rw [mul_div_assoc, div_self hr0, mul_one]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hω3⟩

end OMA.P_mo_199185

theorem OMA.solution : type_of% @OMA.S_mo_199185.main := OMA.P_mo_199185.main

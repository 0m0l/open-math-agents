-- Credit: @longvvy
import OMAReductions.R_oeis_a337455_R2

section Helpers

open Finset

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 + f x) = ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_mul, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        rw [Finset.prod_insert hat]
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 : a ∉ t₁ := fun hx => ha (Finset.mem_powerset.mp ht₁ hx)
        have h2 : a ∉ t₂ := fun hx => ha (Finset.mem_powerset.mp ht₂ hx)
        have := congrArg (fun u => u.erase a) h
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a t))

private lemma prod_primes_dvd_of_subset {h : ℕ} {S : Finset ℕ}
    (hS : S ⊆ h.primeFactors) : (∏ p ∈ S, p) ∣ h := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem : a ∈ h.primeFactors := hS (Finset.mem_insert_self a s)
    have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
    have ha_dvd : a ∣ h := Nat.dvd_of_mem_primeFactors ha_mem
    have hs_sub : s ⊆ h.primeFactors := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hs_dvd : (∏ p ∈ s, p) ∣ h := ih hs_sub
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hs_sub hp)
      have hne : a ≠ p := fun hEq => ha (hEq ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma card_multiples_Icc_le (t D : ℕ) :
    ((Finset.Icc 1 t).filter (fun h => D ∣ h)).card ≤ t / D := by
  have hinj : Set.InjOn (fun h => h / D)
      (((Finset.Icc 1 t).filter (fun h => D ∣ h) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    calc x = D * (x / D) := (Nat.mul_div_cancel' hx.2).symm
      _ = D * (y / D) := by rw [hxy]
      _ = y := Nat.mul_div_cancel' hy.2
  have hmaps : Set.MapsTo (fun h => h / D)
      (((Finset.Icc 1 t).filter (fun h => D ∣ h) : Finset ℕ) : Set ℕ)
      ((Finset.Icc 1 (t / D) : Finset ℕ) : Set ℕ) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    refine ⟨?_, Nat.div_le_div_right hx.1.2⟩
    have hmul : D * (x / D) = x := Nat.mul_div_cancel' hx.2
    exact Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmul; omega
  calc ((Finset.Icc 1 t).filter (fun h => D ∣ h)).card
      ≤ (Finset.Icc 1 (t / D)).card := Finset.card_le_card_of_injOn (fun h => h / D) hmaps hinj
    _ = t / D := by simp

private lemma div_totient_eq_prod {h : ℕ} (hh : 0 < h) :
    (h : ℝ) / (Nat.totient h : ℝ) =
      ∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have hq : (Nat.totient h : ℚ) = (h : ℚ) * ∏ p ∈ h.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors h
  have hr : (Nat.totient h : ℝ) = (h : ℝ) * ∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hq
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using this
  have hφ_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hprod_mul :
      (∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹)) *
        (∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [div_eq_iff hφ_pos.ne']
  rw [hr]
  calc (h : ℝ) = (h : ℝ) * 1 := (mul_one _).symm
    _ = (h : ℝ) * ((∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1)))) := by rw [hprod_mul]
    _ = (∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1))) *
          ((h : ℝ) * ∏ p ∈ h.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring

private lemma pow_one_add_sub_one_le (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ K - 1 ≤ (K : ℝ) * (2 : ℝ) ^ K * u := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h1u_nonneg : 0 ≤ (1 + u) ^ k - 1 := by
      have : (1 : ℝ) ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
      linarith
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hstep : (1 + u) ^ (k + 1) - 1 = (1 + u) * ((1 + u) ^ k - 1) + u := by ring
    rw [hstep]
    have hle1 : (1 + u) * ((1 + u) ^ k - 1) ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ k * u) :=
      mul_le_mul (by linarith) ih h1u_nonneg (by norm_num)
    have hu_le : u ≤ (2 : ℝ) ^ (k + 1) * u := by
      simpa using mul_le_mul_of_nonneg_right h2pow hu0
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
    push_cast
    nlinarith

private lemma sum_telescope_Icc_le_one (t : ℕ) :
    ∑ n ∈ Finset.Icc 2 t, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 := by
  induction t with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have h_exact : ∀ n : ℕ, 1 ≤ n →
          ∑ j ∈ Finset.Icc 2 n, ((1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ)) = 1 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ r hr ihr =>
          have hmem : r + 1 ∉ Finset.Icc 2 r := by simp
          have hins : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hins, Finset.sum_insert hmem, ihr]
          push_cast
          ring
      rw [h_exact (k + 2) (by omega)]
      have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith

end Helpers

theorem OMA.solution : OMA.R_oeis_a337455_R2.H3 := by
  open Finset in
  intro K
  let g : ℕ → ℝ := fun p => (1 + 1 / ((p : ℝ) - 1)) ^ K - 1
  have hg_nonneg : ∀ p : ℕ, 2 ≤ p → 0 ≤ g p := by
    intro p hp
    dsimp only [g]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hdiv_pos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos one_pos hp1
    have : (1 : ℝ) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ K := one_le_pow₀ (by linarith)
    linarith
  let C : ℝ := Real.exp ((K : ℝ) * (2 : ℝ) ^ K)
  refine ⟨⌈C⌉₊ + 1, fun t => ?_⟩
  have hC_pos : 0 ≤ C := (Real.exp_pos _).le
  have hsum_real :
      (∑ h ∈ Finset.Icc 1 t, ((⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℕ) : ℝ)) ≤
        ((⌈C⌉₊ + 1 : ℕ) : ℝ) * (t : ℝ) := by
    have hceil_step :
        (∑ h ∈ Finset.Icc 1 t, ((⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℕ) : ℝ)) ≤
          (∑ h ∈ Finset.Icc 1 t, (((h : ℝ) / (Nat.totient h : ℝ)) ^ K + 1)) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have h0 : 0 ≤ ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by positivity
      exact (Nat.ceil_lt_add_one h0).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hceil_step
    have hcard_eq : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    rw [hcard_eq] at hceil_step
    -- Bound the main sum by C * t
    let P : Finset ℕ := (Finset.Icc 1 t).filter Nat.Prime
    have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hmain_bound :
        ∑ h ∈ Finset.Icc 1 t, ((h : ℝ) / (Nat.totient h : ℝ)) ^ K ≤ C * (t : ℝ) := by
      have hexpand :
          ∑ h ∈ Finset.Icc 1 t, ((h : ℝ) / (Nat.totient h : ℝ)) ^ K =
            ∑ h ∈ Finset.Icc 1 t, ∑ S ∈ h.primeFactors.powerset, ∏ p ∈ S, g p := by
        refine Finset.sum_congr rfl fun h hh => ?_
        have hpos : 0 < h := by
          have := (Finset.mem_Icc.mp hh).1; omega
        rw [div_totient_eq_prod hpos, ← Finset.prod_pow]
        have hcongr : ∏ p ∈ h.primeFactors, (1 + 1 / ((p : ℝ) - 1)) ^ K =
            ∏ p ∈ h.primeFactors, (1 + g p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          dsimp only [g]; ring
        rw [hcongr, prod_one_add_eq_sum_powerset]
      rw [hexpand]
      -- Swap sum over h and subset S ∈ P.powerset
      have hswap_le :
          (∑ h ∈ Finset.Icc 1 t, ∑ S ∈ h.primeFactors.powerset, ∏ p ∈ S, g p) ≤
            ∑ S ∈ P.powerset,
              (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) *
                ∏ p ∈ S, g p := by
        have h1 :
            (∑ h ∈ Finset.Icc 1 t, ∑ S ∈ h.primeFactors.powerset, ∏ p ∈ S, g p) =
              ∑ h ∈ Finset.Icc 1 t, ∑ S ∈ P.powerset,
                if S ⊆ h.primeFactors then ∏ p ∈ S, g p else 0 := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext S
          simp only [Finset.mem_powerset, Finset.mem_filter]
          constructor
          · intro hS
            refine ⟨fun p hp => ?_, hS⟩
            have hp_mem := hS hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
            have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
            have hh1 := (Finset.mem_Icc.mp hh).1
            have hht := (Finset.mem_Icc.mp hh).2
            have hp_le : p ≤ t := (Nat.le_of_dvd (by omega) hp_dvd).trans hht
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime⟩
          · exact And.right
        rw [h1, Finset.sum_comm]
        refine Finset.sum_le_sum fun S hS => ?_
        have hprod_nonneg : 0 ≤ ∏ p ∈ S, g p := by
          refine Finset.prod_nonneg fun p hp => ?_
          exact hg_nonneg p (hP_prime p (Finset.mem_powerset.mp hS hp)).two_le
        calc (∑ h ∈ Finset.Icc 1 t, if S ⊆ h.primeFactors then ∏ p ∈ S, g p else 0)
            ≤ ∑ h ∈ Finset.Icc 1 t, if (∏ p ∈ S, p) ∣ h then ∏ p ∈ S, g p else 0 := by
              refine Finset.sum_le_sum fun h _ => ?_
              by_cases hsub : S ⊆ h.primeFactors
              · rw [if_pos hsub, if_pos (prod_primes_dvd_of_subset hsub)]
              · rw [if_neg hsub]
                split_ifs
                · exact hprod_nonneg
                · exact le_rfl
          _ = (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) *
                ∏ p ∈ S, g p := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Bound card of multiples by t / ∏ p ∈ S, p
      have hdiv_le :
          (∑ S ∈ P.powerset,
            (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) *
              ∏ p ∈ S, g p) ≤
            (t : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (g p / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S hS => ?_
        have hD_pos : 0 < ∏ p ∈ S, p := by
          refine Finset.prod_pos fun p hp => ?_
          exact (hP_prime p (Finset.mem_powerset.mp hS hp)).pos
        have hprod_nonneg : 0 ≤ ∏ p ∈ S, g p := by
          refine Finset.prod_nonneg fun p hp => ?_
          exact hg_nonneg p (hP_prime p (Finset.mem_powerset.mp hS hp)).two_le
        have hcard_real :
            (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) ≤
              (t : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
          have h1 : (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) ≤
              ((t / ∏ p ∈ S, p : ℕ) : ℝ) := by
            exact_mod_cast card_multiples_Icc_le t (∏ p ∈ S, p)
          have h2 : ((t / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (t : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hD_pos)]
            exact_mod_cast Nat.div_mul_le_self t (∏ p ∈ S, p)
          exact h1.trans h2
        calc (((Finset.Icc 1 t).filter (fun h => (∏ p ∈ S, p) ∣ h)).card : ℝ) *
                ∏ p ∈ S, g p
            ≤ ((t : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) * ∏ p ∈ S, g p :=
              mul_le_mul_of_nonneg_right hcard_real hprod_nonneg
          _ = (t : ℝ) * ∏ p ∈ S, (g p / (p : ℝ)) := by
              rw [Nat.cast_prod, Finset.prod_div_distrib]
              ring
      -- Collapse powerset sum back to product over P and bound by exp
      have hprod_exp :
          (∑ S ∈ P.powerset, ∏ p ∈ S, (g p / (p : ℝ))) ≤ C := by
        rw [← prod_one_add_eq_sum_powerset]
        calc ∏ p ∈ P, (1 + g p / (p : ℝ))
            ≤ ∏ p ∈ P, Real.exp (g p / (p : ℝ)) := by
              refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
              · have hp2 : 2 ≤ p := (hP_prime p hp).two_le
                have hgp : 0 ≤ g p := hg_nonneg p hp2
                positivity
              · linarith [Real.add_one_le_exp (g p / (p : ℝ))]
          _ = Real.exp (∑ p ∈ P, g p / (p : ℝ)) := (Real.exp_sum P _).symm
          _ ≤ Real.exp ((K : ℝ) * (2 : ℝ) ^ K) := by
              apply Real.exp_le_exp.mpr
              have hterm : ∀ p ∈ P,
                  g p / (p : ℝ) ≤
                    ((K : ℝ) * (2 : ℝ) ^ K) * ((1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
                intro p hp
                have hp2_nat : 2 ≤ p := (hP_prime p hp).two_le
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2_nat
                have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
                have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
                have hu1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
                  rw [div_le_one hp1]; linarith
                have hgb : g p ≤ (K : ℝ) * (2 : ℝ) ^ K * (1 / ((p : ℝ) - 1)) :=
                  pow_one_add_sub_one_le K hu0 hu1
                have hfrac : (1 / ((p : ℝ) - 1)) / (p : ℝ) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
                  field_simp
                  ring
                calc g p / (p : ℝ)
                    ≤ ((K : ℝ) * (2 : ℝ) ^ K * (1 / ((p : ℝ) - 1))) / (p : ℝ) :=
                      div_le_div_of_nonneg_right hgb hp0.le
                  _ = ((K : ℝ) * (2 : ℝ) ^ K) * ((1 / ((p : ℝ) - 1)) / (p : ℝ)) := by ring
                  _ = ((K : ℝ) * (2 : ℝ) ^ K) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by rw [hfrac]
              calc ∑ p ∈ P, g p / (p : ℝ)
                  ≤ ∑ p ∈ P, ((K : ℝ) * (2 : ℝ) ^ K) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
                    Finset.sum_le_sum hterm
                _ = ((K : ℝ) * (2 : ℝ) ^ K) *
                      ∑ p ∈ P, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
                    rw [← Finset.mul_sum]
                _ ≤ ((K : ℝ) * (2 : ℝ) ^ K) *
                      ∑ n ∈ Finset.Icc 2 t, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                    · intro p hp
                      have h1 := Finset.mem_filter.mp hp
                      exact Finset.mem_Icc.mpr ⟨h1.2.two_le, (Finset.mem_Icc.mp h1.1).2⟩
                    · intro n hn _
                      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
                      have h2 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
                      have : (1 : ℝ) / (n : ℝ) ≤ 1 / ((n : ℝ) - 1) :=
                        one_div_le_one_div_of_le h1 h2
                      linarith
                _ ≤ ((K : ℝ) * (2 : ℝ) ^ K) * 1 :=
                    mul_le_mul_of_nonneg_left (sum_telescope_Icc_le_one t) (by positivity)
                _ = (K : ℝ) * (2 : ℝ) ^ K := mul_one _
      calc ∑ h ∈ Finset.Icc 1 t, ∑ S ∈ h.primeFactors.powerset, ∏ p ∈ S, g p
          ≤ (t : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (g p / (p : ℝ)) := hswap_le.trans hdiv_le
        _ ≤ (t : ℝ) * C := mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg t)
        _ = C * (t : ℝ) := mul_comm _ _
    have hC_le : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    calc (∑ h ∈ Finset.Icc 1 t, ((⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℕ) : ℝ))
        ≤ C * (t : ℝ) + (t : ℝ) := by linarith
      _ = (C + 1) * (t : ℝ) := by ring
      _ ≤ ((⌈C⌉₊ + 1 : ℕ) : ℝ) * (t : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) ht_nonneg
  exact_mod_cast hsum_real

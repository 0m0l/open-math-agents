import OMAReductions.R_oeis_a066426_R2_H1_R1

/-!
# Euler product bounds for odd endpoints with totient prime to three

Credit: @rongou

The seven-prime hypothesis gives a preliminary lower bound of 78125.
An additive error of five in the doubled totient can then be absorbed
using the exact comparison ratio 10001/20000. The three finite sieves
encode the allowed prime classes below 311, 7793 and 8087. Each finite
comparison uses two integer products and the size of the finite set.
-/

namespace OMA.TotientMargin

/-- Compare products by retaining common primes and bounding the remaining
factors on either side of a cutoff. -/
theorem prod_at_cut (w s : Finset ℕ) (f : ℕ → ℚ) (b : ℚ)
    (hw0 : ∀ p ∈ w, 0 ≤ f p) (hb0 : 0 ≤ b)
    (hw : ∀ p ∈ w \ s, f p ≤ b) (hs : ∀ p ∈ s \ w, b ≤ f p)
    (hc : b ^ (w \ s).card ≤ b ^ (s \ w).card) :
    (∏ p ∈ w, f p) ≤ ∏ p ∈ s, f p := by
  have hd : (∏ p ∈ w \ s, f p) ≤ ∏ p ∈ s \ w, f p := calc
    _ ≤ ∏ _p ∈ w \ s, b := Finset.prod_le_prod
      (fun p h => hw0 p (Finset.mem_sdiff.mp h).1) hw
    _ = b ^ (w \ s).card := by simp
    _ ≤ b ^ (s \ w).card := hc
    _ = ∏ _p ∈ s \ w, b := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hb0) hs
  rw [← Finset.prod_inter_mul_prod_sdiff w s f]
  change _ ≤ ∏ p ∈ s, f p
  rw [← Finset.prod_inter_mul_prod_sdiff s w f, Finset.inter_comm s w]
  exact mul_le_mul_of_nonneg_left hd (Finset.prod_nonneg fun p h => hw0 p (Finset.mem_inter.mp h).1)

/-- A lower bound for the prime count and size from a totient bound with an additive error of five. The finite comparison uses the permitted primes below the cutoff. -/
theorem sieve_bound (o cut d P : ℕ) (allow : ℕ → Prop) [DecidablePred allow]
    (hpos : 50000 < o) (hcut : 1 ≤ cut) (hhalf : 2 * o.totient ≤ o + 5)
    (hs : ∀ p ∈ o.primeFactors, allow p)
    (hallow : ∀ p, allow p → 1 ≤ p)
    (table : let w := (Finset.range cut).filter allow
      w.card = d ∧ 10001 * (∏ p ∈ w, p) < 20000 * ∏ p ∈ w, (p - 1) ∧ P < cut * ∏ p ∈ w, p) :
    d < o.primeFactors.card ∧ P < o := by
  let w := (Finset.range cut).filter allow
  let s := o.primeFactors
  have hw (p : ℕ) (hp : p ∈ w) : p < cut ∧ 1 ≤ p := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_range.mp h1, hallow p h2⟩
  have hlarge (p : ℕ) (hp : p ∈ s \ w) : cut ≤ p := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    by_contra! hh
    exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hs p h1⟩)
  obtain ⟨hcount, hratio, hthreshold⟩ := table
  change w.card = d at hcount
  change 10001 * (∏ p ∈ w, p) < 20000 * ∏ p ∈ w, (p - 1) at hratio
  change P < cut * ∏ p ∈ w, p at hthreshold
  let f := fun p : ℕ => 1 - (p : ℚ)⁻¹
  have hmono {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : f i ≤ f j := by
    dsimp [f]
    exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast hi) (by exact_mod_cast hij)) 1
  have hf0 {p : ℕ} (hp : 1 ≤ p) : 0 ≤ f p := by simpa [f] using hmono (i := 1) (by decide) hp
  have htotal : d < s.card := by
    by_contra! hn
    have hc : (s \ w).card ≤ (w \ s).card := Finset.card_sdiff_le_card_sdiff_iff.mpr (by omega)
    have hbound := prod_at_cut w s f (f cut) (fun p h => hf0 (hw p h).2) (hf0 hcut)
      (fun p h => hmono (hw p (Finset.mem_sdiff.mp h).1).2 (hw p (Finset.mem_sdiff.mp h).1).1.le)
      (fun p h => hmono hcut (hlarge p h))
      (pow_le_pow_of_le_one (hf0 hcut) (by dsimp [f]; simp) hc)
    have hfrac : (∏ p ∈ w, f p) = (∏ p ∈ w, ((p - 1 : ℕ) : ℚ)) / ∏ p ∈ w, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have h := (hw p hp).2
      dsimp [f]
      rw [Nat.cast_sub h, Nat.cast_one]
      field_simp
    have hden : 0 < ∏ p ∈ w, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (hw p hp).2
    have hnum : 10001 * (∏ p ∈ w, (p : ℚ)) < 20000 * ∏ p ∈ w, ((p - 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_prod (R := ℚ) (fun p : ℕ => p) w,
        ← Nat.cast_prod (R := ℚ) (fun p : ℕ => p - 1) w]
      exact_mod_cast hratio
    have hwratio : (10001/20000 : ℚ) < ∏ p ∈ w, f p := by
      rw [hfrac, lt_div_iff₀ hden]
      linarith
    have ho := Nat.totient_eq_mul_prod_factors o
    change (o.totient : ℚ) = o * ∏ p ∈ s, f p at ho
    have hactual : (2 : ℚ) * o.totient ≤ o + 5 := by exact_mod_cast hhalf
    have hh := mul_lt_mul_of_pos_left (hwratio.trans_le hbound) (show (0:ℚ) < o by exact_mod_cast (show 0 < o by omega))
    have hsizeQ : (50000:ℚ) < o := by exact_mod_cast hpos
    linarith
  refine ⟨htotal, ?_⟩
  have hd : (w \ s).card + 1 ≤ (s \ w).card := by
    have hx := Finset.card_sdiff_add_card_inter w s
    have hy := Finset.card_sdiff_add_card_inter s w
    rw [Finset.inter_comm s w] at hy
    omega
  have hcutQ : 1 ≤ (cut : ℚ) := by exact_mod_cast hcut
  have hpower : (cut : ℚ) ^ ((w \ s).card + 1) ≤ (cut : ℚ) ^ (s \ w).card :=
    pow_le_pow_right₀ hcutQ hd
  have hdif : (cut : ℚ) * (∏ p ∈ w \ s, (p : ℚ)) ≤ ∏ p ∈ s \ w, (p : ℚ) := calc
    _ ≤ (cut : ℚ) * (∏ _p ∈ w \ s, (cut : ℚ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        (fun p hp => by exact_mod_cast (hw p (Finset.mem_sdiff.mp hp).1).1.le)
    _ = (cut : ℚ) ^ ((w \ s).card + 1) := by simp [pow_succ, mul_comm]
    _ ≤ _ := hpower
    _ = ∏ _p ∈ s \ w, (cut : ℚ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p hp => by exact_mod_cast hlarge p hp)
  have hall : cut * (∏ p ∈ w, p) ≤ ∏ p ∈ s, p := by
    have H : (cut : ℚ) * (∏ p ∈ w, (p : ℚ)) ≤ ∏ p ∈ s, (p : ℚ) := by
      rw [← Finset.prod_inter_mul_prod_sdiff w s (fun p : ℕ => (p : ℚ))]
      rw [← Finset.prod_inter_mul_prod_sdiff s w (fun p : ℕ => (p : ℚ)), Finset.inter_comm s w,
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left hdif (Finset.prod_nonneg fun _ _ => by positivity)
    rw [← Nat.cast_prod (R := ℚ) (fun p : ℕ => p) w,
      ← Nat.cast_prod (R := ℚ) (fun p : ℕ => p) s] at H
    exact_mod_cast H
  exact (hthreshold.trans_le hall).trans_le (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd o))

/-- With no factor three in either the number or its totient, every prime
divisor is five modulo six. The primes one modulo five are also excluded
whenever five does not divide the totient. -/
theorem prime_classes {m : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m) (ht : ¬3 ∣ m.totient)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    p % 6 = 5 ∧ (¬5 ∣ m.totient → p % 5 ≠ 1) := by
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have htdiv : p - 1 ∣ m.totient := by
    simpa only [Nat.totient_prime hpr] using Nat.totient_dvd_of_dvd hd
  have hpos := hpr.pos
  have h3p : ¬3 ∣ p := fun hx => h3 (hx.trans hd)
  have h3p' : ¬3 ∣ p - 1 := fun hx => ht (hx.trans htdiv)
  have h2p : ¬2 ∣ p := fun hx => ho.not_two_dvd_nat (hx.trans hd)
  have hmod3 : p % 3 = 2 := by omega
  have hmod2 : p % 2 = 1 := by omega
  have hr3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  have hr2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have hr := Nat.mod_lt p (by decide : 0 < 6)
  refine ⟨by omega, ?_⟩
  intro h5 hp5
  exact h5 ((show 5 ∣ p - 1 by omega).trans htdiv)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
theorem margin_bound {m : ℕ} (ho : Odd m) (h3 : ¬3 ∣ m) (ht : ¬3 ∣ m.totient)
    (hcard : 7 ≤ m.primeFactors.card) (hratio : 2 * m.totient ≤ m + 5) :
    (33 ≤ m.primeFactors.card ∧ 10 ^ 66 < m) ∧
    (¬5 ∣ m → 514 ≤ m.primeFactors.card ∧ 10 ^ 1752 < m) ∧
    (¬5 ∣ m.totient → 373 ≤ m.primeFactors.card ∧ 10 ^ 1263 < m) := by
  have hpos : 0 < m := by obtain ⟨j, hj⟩ := ho; omega
  have hsize : 50000 < m := calc
    50000 < 5 ^ 7 := by decide
    _ ≤ 5 ^ m.primeFactors.card := pow_le_pow_right₀ (by decide) hcard
    _ = ∏ _p ∈ m.primeFactors, 5 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (by
      intro p hp
      have h := (prime_classes ho h3 ht hp).1
      omega)
    _ ≤ m := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd m)
  let wheel := fun p : ℕ => p.Coprime (Nat.factorial 89) ∨ (p ≤ 89 ∧ p.Prime)
  have hwh (p : ℕ) (hp : p.Prime) : wheel p := by
    by_cases h : p ≤ 89
    · exact Or.inr ⟨h, hp⟩
    · exact Or.inl (hp.coprime_factorial_of_lt (by omega))
  refine ⟨?_, ?_, ?_⟩
  · let A := fun p : ℕ => p % 6 = 5 ∧ wheel p
    apply sieve_bound m 311 32 (10 ^ 66) A hsize (by decide) hratio
    · exact fun p hp => ⟨(prime_classes ho h3 ht hp).1, hwh p (Nat.prime_of_mem_primeFactors hp)⟩
    · intro p hp; have := hp.1; omega
    · decide +kernel
  · intro h5
    let A := fun p : ℕ => p % 6 = 5 ∧ p ≠ 5 ∧ wheel p
    apply sieve_bound m 8087 513 (10 ^ 1752) A hsize (by decide) hratio
    · exact fun p hp => ⟨(prime_classes ho h3 ht hp).1, fun h => h5 (h ▸ (Nat.dvd_of_mem_primeFactors hp)),
        hwh p (Nat.prime_of_mem_primeFactors hp)⟩
    · intro p hp; have := hp.1; omega
    · decide +kernel
  · intro h5
    let A := fun p : ℕ => p % 6 = 5 ∧ p % 5 ≠ 1 ∧ wheel p
    apply sieve_bound m 7793 372 (10 ^ 1263) A hsize (by decide) hratio
    · exact fun p hp => ⟨(prime_classes ho h3 ht hp).1, (prime_classes ho h3 ht hp).2 h5,
        hwh p (Nat.prime_of_mem_primeFactors hp)⟩
    · intro p hp; have := hp.1; omega
    · decide +kernel

end OMA.TotientMargin

theorem OMA.solution : OMA.R_oeis_a066426_R2_H1_R1.H1 := by
  intro m ho h3 ht hcard hratio
  exact OMA.TotientMargin.margin_bound ho h3 ht hcard hratio

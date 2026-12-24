import OMAStatements.S_oeis_a225129_ratio

-- Problem: Limit of coefficient ratios for the convolutory inverse of primes congruent to 1 mod 4 (A225129)
-- Upstream: formal-conjectures statements/oeis-a225129-ratio.lean:0 (declaration OMA.S_oeis_a225129_ratio.main)
-- Credit: @meishijin10086

namespace OMAOeisA225129Ratio

open Filter Topology

/-- Predicate for primes congruent to 1 modulo 4. -/
private abbrev IsP1 (k : ℕ) : Prop := k.Prime ∧ k % 4 = 1

/-- The sequence of primes congruent to 1 modulo 4. -/
private noncomputable def p (i : ℕ) : ℕ := Nat.nth IsP1 i

/-! ### Part 1: Infinitude and elementary subexponential upper bound for `p i` -/

/-- If `a` and `b` are coprime and an odd prime `q` divides `a^2 + b^2`, then `q % 4 = 1`. -/
private lemma sq_add_sq_prime_mod_four {a b q : ℕ} (hcop : a.Coprime b)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ a ^ 2 + b ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb : ¬ q ∣ b := by
    intro h
    have hqa2 : q ∣ a ^ 2 := by
      have h1 : q ∣ b ^ 2 := dvd_pow h (by omega)
      exact (Nat.dvd_add_left h1).mp hdvd
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa2
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h0
    exact hqb ((ZMod.natCast_eq_zero_iff b q).mp h0)
  have hsq : ((a : ZMod q) * (b : ZMod q)⁻¹) ^ 2 = -1 := by
    have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    have h1 : (a : ZMod q) ^ 2 = -((b : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left h0
    rw [mul_pow, h1, neg_mul, ← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  have hne3 : q % 4 ≠ 3 :=
    (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp ⟨(a : ZMod q) * (b : ZMod q)⁻¹, by
      rw [← sq, hsq]⟩
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · exact (hq2 rfl).elim
    · exact h
  omega

/-- There are infinitely many primes congruent to 1 modulo 4. -/
private lemma infinite_isP1 : {k : ℕ | IsP1 k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  set m : ℕ := (2 * N.factorial) ^ 2 + 1
  have hm1 : 1 < m := by
    have hpos : 0 < N.factorial := Nat.factorial_pos N
    dsimp [m]
    nlinarith
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm1)
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have : 2 ∣ 1 := by
      have h2f : 2 ∣ (2 * N.factorial) ^ 2 := dvd_pow (dvd_mul_right 2 _) (by omega)
      exact (Nat.dvd_add_right h2f).mp hqm
    omega
  have hq1 : q % 4 = 1 := by
    have hcop : (2 * N.factorial).Coprime 1 := Nat.coprime_one_right _
    have hdvd : q ∣ (2 * N.factorial) ^ 2 + 1 ^ 2 := by simpa [m] using hqm
    exact sq_add_sq_prime_mod_four hcop hq hq2 hdvd
  have hqgt : N < q := by
    by_contra hle
    push Not at hle
    have hqfac : q ∣ N.factorial := hq.dvd_factorial.mpr hle
    have hqsq : q ∣ (2 * N.factorial) ^ 2 := dvd_pow (dvd_mul_of_dvd_right hqfac 2) (by omega)
    have hq1dvd : q ∣ 1 := (Nat.dvd_add_right hqsq).mp hqm
    exact hq.not_dvd_one hq1dvd
  exact ⟨q, ⟨hq, hq1⟩, hqgt⟩

private lemma p_mem (i : ℕ) : IsP1 (p i) :=
  Nat.nth_mem_of_infinite infinite_isP1 i

private lemma p_strictMono : StrictMono p :=
  Nat.nth_strictMono infinite_isP1

private lemma isP1_ge_five {q : ℕ} (hq : IsP1 q) : 5 ≤ q := by
  have h2 := hq.1.two_le
  have h4 := hq.2
  omega

private lemma isP1_mod_twelve {q : ℕ} (hq : IsP1 q) : q % 12 = 1 ∨ q % 12 = 5 := by
  have h5 := isP1_ge_five hq
  have h4 := hq.2
  have h3 : ¬ 3 ∣ q := by
    intro h
    have h3eq : q = 3 := (hq.1.eq_one_or_self_of_dvd 3 h).resolve_left (by omega) |>.symm
    omega
  omega

private lemma p_zero_eq : p 0 = 5 := by
  have h5 : IsP1 5 := ⟨by decide, by decide⟩
  have h0 : p 0 ≤ 5 := by
    have := Nat.nth_count h5
    exact this ▸ p_strictMono.monotone (Nat.zero_le _)
  have hge : 5 ≤ p 0 := isP1_ge_five (p_mem 0)
  omega

private lemma p_one_eq : p 1 = 13 := by
  have h13 : IsP1 13 := ⟨by decide, by decide⟩
  have hc : Nat.count IsP1 13 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range 13).filter IsP1 = {5} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hp, h4⟩
        have hge : 5 ≤ k := isP1_ge_five ⟨hp, h4⟩
        have : k = 5 ∨ k = 9 := by omega
        rcases this with rfl | rfl
        · rfl
        · exfalso; exact (by decide : ¬ Nat.Prime 9) hp
      · rintro rfl
        exact ⟨by omega, by decide, by decide⟩
    rw [hset]
    simp
  rw [← hc]
  exact Nat.nth_count h13

private lemma p_add_two_ge (j : ℕ) : p j + 12 ≤ p (j + 2) := by
  have hlt1 : p j < p (j + 1) := p_strictMono (by omega)
  have hlt2 : p (j + 1) < p (j + 2) := p_strictMono (by omega)
  have hm0 := isP1_mod_twelve (p_mem j)
  have hm1 := isP1_mod_twelve (p_mem (j + 1))
  have hm2 := isP1_mod_twelve (p_mem (j + 2))
  omega

private lemma six_mul_add_five_le_p (j : ℕ) : 6 * j + 5 ≤ p j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rw [p_zero_eq]
    | 1 => rw [p_one_eq]; omega
    | j + 2 =>
      have h1 := ih j (by omega)
      have h2 := p_add_two_ge j
      omega

/-- Number of solutions `x ∈ {0, ..., n-1}` to `x^2 + 1 ≡ 0 (mod n)`. -/
private def sqNegOneCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun x => (x * x + 1) % n = 0)).card

private lemma sqNegOneCount_one : sqNegOneCount 1 = 1 := by decide

private lemma sqNegOneCount_two : sqNegOneCount 2 = 1 := by decide

private lemma sqNegOneCount_mul_le {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) :
    sqNegOneCount (m₁ * m₂) ≤ sqNegOneCount m₁ * sqNegOneCount m₂ := by
  unfold sqNegOneCount
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (x % m₁, x % m₂)) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    rcases hx with ⟨hxlt, hmod⟩
    have hm1 : 0 < m₁ := by
      by_contra h0; push Not at h0
      have hm0 : m₁ = 0 := by omega
      rw [hm0, zero_mul] at hxlt; omega
    have hm2 : 0 < m₂ := by
      by_contra h0; push Not at h0
      have hm0 : m₂ = 0 := by omega
      rw [hm0, mul_zero] at hxlt; omega
    have hdvd : m₁ * m₂ ∣ x * x + 1 := Nat.dvd_of_mod_eq_zero hmod
    have hd1 : m₁ ∣ x * x + 1 := dvd_trans (dvd_mul_right m₁ m₂) hdvd
    have hd2 : m₂ ∣ x * x + 1 := dvd_trans (dvd_mul_left m₂ m₁) hdvd
    refine ⟨⟨Nat.mod_lt x hm1, ?_⟩, ⟨Nat.mod_lt x hm2, ?_⟩⟩
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hd1
    · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hd2
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD m₁] := hxy.1
    have h2 : x ≡ y [MOD m₂] := hxy.2
    have h12 : x ≡ y [MOD m₁ * m₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12

private lemma sqNegOneCount_prime_pow_le {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : 1 ≤ e) :
    sqNegOneCount (q ^ e) ≤ 2 := by
  unfold sqNegOneCount
  set S := (Finset.range (q ^ e)).filter (fun x => (x * x + 1) % q ^ e = 0)
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' := hx₀
    simp only [S, Finset.mem_filter, Finset.mem_range] at hx₀'
    have hsub : S ⊆ {x₀, q ^ e - x₀} := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hd1 : (q ^ e : ℤ) ∣ ((x : ℤ) * x + 1) := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero hx.2
      have hd0 : (q ^ e : ℤ) ∣ ((x₀ : ℤ) * x₀ + 1) := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero hx₀'.2
      have hdiff : (q ^ e : ℤ) ∣ ((x : ℤ) - x₀) * ((x : ℤ) + x₀) := by
        have hsub' : (q ^ e : ℤ) ∣ ((x : ℤ) * x + 1) - ((x₀ : ℤ) * x₀ + 1) := dvd_sub hd1 hd0
        have heq : ((x : ℤ) * x + 1) - ((x₀ : ℤ) * x₀ + 1) = ((x : ℤ) - x₀) * ((x : ℤ) + x₀) := by ring
        rwa [heq] at hsub'
      have hnotboth : ¬ ((q : ℤ) ∣ (x : ℤ) - x₀ ∧ (q : ℤ) ∣ (x : ℤ) + x₀) := by
        rintro ⟨ha, hb⟩
        have h2x : (q : ℤ) ∣ 2 * (x : ℤ) := by
          have hab := dvd_add ha hb
          have heq : ((x : ℤ) - x₀) + ((x : ℤ) + x₀) = 2 * (x : ℤ) := by ring
          rwa [heq] at hab
        have hqprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have hqdiv : (q : ℤ) ∣ (2 : ℤ) ∨ (q : ℤ) ∣ (x : ℤ) := hqprimeZ.dvd_or_dvd h2x
        rcases hqdiv with hq2' | hqx
        · have hq2nat : q ∣ 2 := Int.ofNat_dvd.mp hq2'
          rcases Nat.prime_two.eq_one_or_self_of_dvd q hq2nat with h1 | h2
          · exact hq.ne_one h1
          · exact hq2 h2
        · have hq1 : (q : ℤ) ∣ (x : ℤ) * x + 1 :=
            dvd_trans (dvd_pow_self (q : ℤ) (by omega)) hd1
          have hqxx : (q : ℤ) ∣ (x : ℤ) * x := dvd_mul_of_dvd_left hqx _
          have hqone : (q : ℤ) ∣ 1 := (dvd_add_right hqxx).mp hq1
          exact hq.not_dvd_one (Int.ofNat_dvd.mp hqone)
      have hcases : (q ^ e : ℤ) ∣ (x : ℤ) - x₀ ∨ (q ^ e : ℤ) ∣ (x : ℤ) + x₀ := by
        by_cases h1 : (q : ℤ) ∣ (x : ℤ) - x₀
        · left
          have hcop : IsCoprime (q ^ e : ℤ) ((x : ℤ) + x₀) := by
            refine IsCoprime.pow_left ?_
            have hnot2 : ¬ (q : ℤ) ∣ (x : ℤ) + x₀ := fun h2 => hnotboth ⟨h1, h2⟩
            exact (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hnot2
          exact hcop.dvd_of_dvd_mul_right hdiff
        · right
          have hcop : IsCoprime (q ^ e : ℤ) ((x : ℤ) - x₀) := by
            refine IsCoprime.pow_left ?_
            exact (Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr h1
          exact hcop.dvd_of_dvd_mul_left hdiff
      rcases hcases with hd | hd
      · left
        obtain ⟨k, hk⟩ := hd
        have hlt1 : (x : ℤ) < q ^ e := by exact_mod_cast hx.1
        have hlt2 : (x₀ : ℤ) < q ^ e := by exact_mod_cast hx₀'.1
        have hqpos : (0 : ℤ) < q ^ e := by exact_mod_cast pow_pos hq.pos e
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      · right
        obtain ⟨k, hk⟩ := hd
        have hlt1 : (x : ℤ) < q ^ e := by exact_mod_cast hx.1
        have hlt2 : (x₀ : ℤ) < q ^ e := by exact_mod_cast hx₀'.1
        have hqpos : (0 : ℤ) < q ^ e := by exact_mod_cast pow_pos hq.pos e
        have hxpos : 0 < x + x₀ := by
          by_contra h0
          have hx0 : x = 0 := by omega
          subst hx0
          have : q ^ e ∣ 1 := by simpa using Nat.dvd_of_mod_eq_zero hx.2
          have := Nat.le_of_dvd (by omega) this
          have hqe : 2 ≤ q ^ e := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
          omega
        have hk1 : k = 1 := by nlinarith
        have hsumN : x + x₀ = q ^ e := by
          have hZ : (x : ℤ) + (x₀ : ℤ) = (q ^ e : ℤ) := by nlinarith
          exact_mod_cast hZ
        omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma sqNegOneCount_le_two_pow_omega {n : ℕ} (hn : 1 ≤ n) (h4 : ¬ 4 ∣ n) :
    sqNegOneCount n ≤ 2 ^ (n.primeFactors.erase 2).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [sqNegOneCount_one]
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
      set e := n.factorization q
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq (by omega) hqn
      have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
      set m := n / q ^ e
      have hnm : n = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
      have hm_ne0 : m ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hnm
        omega
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne0
      have hcop : (q ^ e).Coprime m := by
        refine Nat.Coprime.pow_left e ?_
        rw [hq.coprime_iff_not_dvd]
        intro hqm
        have hqe1 : q ^ (e + 1) ∣ n := by
          rw [hnm, pow_succ]
          exact mul_dvd_mul_left (q ^ e) hqm
        have := (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe1
        omega
      have hmlt : m < n := by
        have hqe2 : 2 ≤ q ^ e := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
        nlinarith
      have hm4 : ¬ 4 ∣ m := fun hm4' => h4 (hnm ▸ dvd_mul_of_dvd_right hm4' _)
      have ih_m := ih m hmlt hm_pos hm4
      have hmul : sqNegOneCount n ≤ sqNegOneCount (q ^ e) * sqNegOneCount m := by
        rw [hnm]; exact sqNegOneCount_mul_le hcop
      have hpf : n.primeFactors = insert q m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero e hq.ne_zero) hm_ne0,
          Nat.primeFactors_pow q (by omega), hq.primeFactors]
        ext r
        simp
      have hq_not_m : q ∉ m.primeFactors := by
        intro hmem
        have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hmem
        have := Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by omega)) hcop
        exact hq.not_dvd_one (this.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd)
      by_cases hq2 : q = 2
      · subst hq2
        have he1 : e = 1 := by
          by_contra hne
          have h2le : 2 ≤ e := by omega
          have h4dvd : 4 ∣ n := dvd_trans (show 4 ∣ 2 ^ e by
            have : 4 = 2 ^ 2 := by norm_num
            rw [this]; exact pow_dvd_pow 2 h2le) hqe_dvd
          exact h4 h4dvd
        have hpf2 : n.primeFactors.erase 2 = m.primeFactors.erase 2 := by
          rw [hpf, Finset.erase_insert hq_not_m, Finset.erase_eq_of_notMem hq_not_m]
        rw [he1, pow_one, sqNegOneCount_two, one_mul] at hmul
        rw [hpf2]
        exact le_trans hmul ih_m
      · have hcnt := sqNegOneCount_prime_pow_le hq hq2 he
        have hpf_card : (n.primeFactors.erase 2).card = (m.primeFactors.erase 2).card + 1 := by
          rw [hpf, Finset.erase_insert_of_ne hq2]
          rw [Finset.card_insert_of_notMem]
          intro hmem
          exact hq_not_m (Finset.mem_of_mem_erase hmem)
        rw [hpf_card, pow_succ']
        exact le_trans hmul (Nat.mul_le_mul hcnt ih_m)

private lemma prim_rep_le_sqNegOneCount (M n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun ab => ab.1.Coprime ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 2 = n))).card ≤ sqNegOneCount n := by
  have : NeZero n := ⟨by omega⟩
  unfold sqNegOneCount
  let f : ℕ × ℕ → ℕ := fun ab => ((ab.1 : ZMod n) * (ab.2 : ZMod n)⁻¹).val
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hab ⊢
    rcases hab with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hcop, hsum⟩
    have hcop_bn : ab.2.Coprime n := by
      rw [← hsum]
      have h1 : ab.2.Coprime (ab.1 ^ 2) := hcop.symm.pow_right 2
      simpa [sq] using (Nat.coprime_add_mul_right_right ab.2 (ab.1 ^ 2) ab.2).mpr h1
    have hbu : IsUnit (ab.2 : ZMod n) := (ZMod.isUnit_iff_coprime ab.2 n).mpr hcop_bn
    have hinv : (ab.2 : ZMod n) * (ab.2 : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hbu
    have hsq : ((f ab : ZMod n) * (f ab : ZMod n) + 1) = 0 := by
      have hfcast : (f ab : ZMod n) = (ab.1 : ZMod n) * (ab.2 : ZMod n)⁻¹ :=
        ZMod.natCast_zmod_val _
      rw [hfcast]
      have h0 : ((ab.1 ^ 2 + ab.2 ^ 2 : ℕ) : ZMod n) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at h0
      calc
        (ab.1 : ZMod n) * (ab.2 : ZMod n)⁻¹ * ((ab.1 : ZMod n) * (ab.2 : ZMod n)⁻¹) + 1
            = ((ab.1 : ZMod n) ^ 2 + (ab.2 : ZMod n) ^ 2) * ((ab.2 : ZMod n)⁻¹) ^ 2 := by
              have h2 : (ab.2 : ZMod n) ^ 2 * ((ab.2 : ZMod n)⁻¹) ^ 2 = 1 := by
                rw [← mul_pow, hinv, one_pow]
              linear_combination -h2
        _ = 0 := by rw [h0, zero_mul]
    refine ⟨ZMod.val_lt _, ?_⟩
    have hcast0 : ((f ab * f ab + 1 : ℕ) : ZMod n) = 0 := by push_cast; exact hsq
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ n).mp hcast0)
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
    rcases hx with ⟨⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩, hcopx, hsumx⟩
    rcases hy with ⟨⟨⟨hy1, _⟩, ⟨hy2, _⟩⟩, hcopy, hsumy⟩
    have hcop_x2 : x.2.Coprime n := by
      rw [← hsumx]
      have h1 : x.2.Coprime (x.1 ^ 2) := hcopx.symm.pow_right 2
      simpa [sq] using (Nat.coprime_add_mul_right_right x.2 (x.1 ^ 2) x.2).mpr h1
    have hcop_y2 : y.2.Coprime n := by
      rw [← hsumy]
      have h1 : y.2.Coprime (y.1 ^ 2) := hcopy.symm.pow_right 2
      simpa [sq] using (Nat.coprime_add_mul_right_right y.2 (y.1 ^ 2) y.2).mpr h1
    have hux : (x.2 : ZMod n) * (x.2 : ZMod n)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime x.2 n).mpr hcop_x2)
    have huy : (y.2 : ZMod n) * (y.2 : ZMod n)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime y.2 n).mpr hcop_y2)
    have hzeq : (x.1 : ZMod n) * (x.2 : ZMod n)⁻¹ = (y.1 : ZMod n) * (y.2 : ZMod n)⁻¹ := by
      have := congrArg (fun k : ℕ => (k : ZMod n)) hxy
      simpa [f, ZMod.natCast_zmod_val] using this
    have hcrossZ : (((x.1 : ℤ) * (y.2 : ℤ) - (y.1 : ℤ) * (x.2 : ℤ) : ℤ) : ZMod n) = 0 := by
      have h1 : (x.1 : ZMod n) * (y.2 : ZMod n) = (y.1 : ZMod n) * (x.2 : ZMod n) := by
        calc
          (x.1 : ZMod n) * (y.2 : ZMod n)
              = ((x.1 : ZMod n) * (x.2 : ZMod n)⁻¹) * (x.2 : ZMod n) * (y.2 : ZMod n) := by
                linear_combination -(x.1 : ZMod n) * (y.2 : ZMod n) * hux
          _ = ((y.1 : ZMod n) * (y.2 : ZMod n)⁻¹) * (x.2 : ZMod n) * (y.2 : ZMod n) := by
                rw [hzeq]
          _ = (y.1 : ZMod n) * (x.2 : ZMod n) := by
                linear_combination (y.1 : ZMod n) * (x.2 : ZMod n) * huy
      push_cast
      exact sub_eq_zero.mpr h1
    have hdvdZ : (n : ℤ) ∣ (x.1 : ℤ) * (y.2 : ℤ) - (y.1 : ℤ) * (x.2 : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hcrossZ
    have hlag : ((x.1 : ℤ) * (y.2 : ℤ) - (y.1 : ℤ) * (x.2 : ℤ)) ^ 2 +
        ((x.1 : ℤ) * (y.1 : ℤ) + (x.2 : ℤ) * (y.2 : ℤ)) ^ 2 = (n : ℤ) ^ 2 := by
      have hxZ : (x.1 : ℤ) ^ 2 + (x.2 : ℤ) ^ 2 = n := by exact_mod_cast hsumx
      have hyZ : (y.1 : ℤ) ^ 2 + (y.2 : ℤ) ^ 2 = n := by exact_mod_cast hsumy
      nlinarith
    have hpos_inner : (0 : ℤ) < (x.1 : ℤ) * (y.1 : ℤ) + (x.2 : ℤ) * (y.2 : ℤ) := by positivity
    obtain ⟨k, hk⟩ := hdvdZ
    have hk0 : k = 0 := by
      rw [hk] at hlag
      have hsq_pos : (0 : ℤ) < ((x.1 : ℤ) * (y.1 : ℤ) + (x.2 : ℤ) * (y.2 : ℤ)) ^ 2 :=
        sq_pos_of_pos hpos_inner
      have hmul : ((n : ℤ) * k) ^ 2 = (n : ℤ) ^ 2 * k ^ 2 := by ring
      have hlt : (n : ℤ) ^ 2 * k ^ 2 < (n : ℤ) ^ 2 * 1 := by linarith [hlag, hsq_pos, hmul]
      have hk2 : k * k < 1 := by
        have h : k ^ 2 < 1 := lt_of_mul_lt_mul_left hlt (sq_nonneg (n : ℤ))
        rwa [sq] at h
      by_contra hne
      have habs : 1 ≤ |k| := Int.one_le_abs hne
      have hsq1 : 1 ≤ k * k := by
        have := mul_le_mul habs habs (by omega) (abs_nonneg k)
        simpa [abs_mul_abs_self] using this
      omega
    have heq_cross : x.1 * y.2 = y.1 * x.2 := by
      have h0 : (x.1 : ℤ) * (y.2 : ℤ) - (y.1 : ℤ) * (x.2 : ℤ) = 0 := by rw [hk, hk0, mul_zero]
      have hZ : (x.1 : ℤ) * (y.2 : ℤ) = (y.1 : ℤ) * (x.2 : ℤ) := sub_eq_zero.mp h0
      exact_mod_cast hZ
    have hx1_eq : x.1 = y.1 := by
      have hd1 : x.1 ∣ y.1 := hcopx.dvd_of_dvd_mul_right ⟨y.2, heq_cross.symm⟩
      have hd2 : y.1 ∣ x.1 := hcopy.dvd_of_dvd_mul_right ⟨x.2, heq_cross⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hx2_eq : x.2 = y.2 := by
      rw [hx1_eq] at heq_cross
      exact Nat.mul_left_cancel (by omega : 0 < y.1) heq_cross.symm
    exact Prod.ext hx1_eq hx2_eq

/-- Smooth-number sum bounded by the finite Euler product over primes in `S`. -/
private lemma smooth_sum_le_euler (B : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) :
    ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ S),
      ((2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ)) ≤
    (3 / 2 : ℝ) * ∏ q ∈ S, (((q : ℝ) + 1) / ((q : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    have hsub : (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ ∅) ⊆ {1, 2} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      have h3 : 3 ≤ n := by omega
      by_cases hodd : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ n
      · rcases hodd with ⟨q, hq, hq2, hqn⟩
        have hmem : q ∈ n.primeFactors.erase 2 :=
          Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩⟩
        rw [hn.2.2] at hmem
        exact Finset.notMem_empty q hmem
      · push Not at hodd
        obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have hq2 : q = 2 := by
          by_contra hne2
          exact hodd q hq hne2 hqn
        subst hq2
        have hm1 : n / 2 ≠ 1 := by omega
        obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
        have hrn : r ∣ n := dvd_trans hrm (Nat.div_dvd_of_dvd hqn)
        have hr2 : r = 2 := by
          by_contra hne2
          exact hodd r hr hne2 hrn
        subst hr2
        have h4 : 4 ∣ n := by
          have : 2 * 2 ∣ 2 * (n / 2) := Nat.mul_dvd_mul_left 2 hrm
          rwa [Nat.mul_div_cancel' hqn] at this
        exact hn.2.1 h4
    calc
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ ∅),
          ((2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ))
          ≤ ∑ n ∈ ({1, 2} : Finset ℕ), ((2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 3 / 2 := by
            rw [Finset.sum_pair (by decide)]
            have h1 : (1 : ℕ).primeFactors.erase 2 = ∅ := by simp [Nat.primeFactors_one]
            have h2 : (2 : ℕ).primeFactors.erase 2 = ∅ := by simp [Nat.prime_two.primeFactors]
            rw [h1, h2]
            norm_num
  | @insert q S hqS ih =>
    have hq_info := hS q (Finset.mem_insert_self q S)
    have hqP : q.Prime := hq_info.1
    have hq3 : 3 ≤ q := hq_info.2
    have hq2 : q ≠ 2 := by omega
    have hS' : ∀ r ∈ S, r.Prime ∧ 3 ≤ r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hqS]
    set A := (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ insert q S)
    set A₀ := (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ S)
    let g : ℕ → ℝ := fun n => (2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ)
    have hsplit : ∑ n ∈ A, g n ≤
        (1 + ∑ e ∈ Finset.Icc 1 B, (2 : ℝ) / ((q : ℝ) ^ e)) * ∑ m ∈ A₀, g m := by
      have hA_split : ∑ n ∈ A, g n =
          ∑ n ∈ A.filter (fun n => ¬ q ∣ n), g n + ∑ n ∈ A.filter (fun n => q ∣ n), g n := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
      have hA_not : A.filter (fun n => ¬ q ∣ n) ⊆ A₀ := by
        intro n hn
        simp only [A, A₀, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨hn.1.1, hn.1.2.1, ?_⟩
        intro r hr
        have hrm := hn.1.2.2 hr
        rcases Finset.mem_insert.mp hrm with rfl | hrS
        · exfalso
          exact hn.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr))
        · exact hrS
      have hpart1 : ∑ n ∈ A.filter (fun n => ¬ q ∣ n), g n ≤ ∑ m ∈ A₀, g m :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_not (fun _ _ _ => by dsimp [g]; positivity)
      have hpart2 : ∑ n ∈ A.filter (fun n => q ∣ n), g n ≤
          ∑ p ∈ Finset.Icc 1 B ×ˢ A₀, ((2 : ℝ) / ((q : ℝ) ^ p.1)) * g p.2 := by
        let φ : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
        have hinj : Set.InjOn φ (A.filter (fun n => q ∣ n) : Set ℕ) := by
          intro n₁ _ n₂ _ hEq
          simp only [φ, Prod.mk.injEq] at hEq
          have h1 : q ^ n₁.factorization q * (n₁ / q ^ n₁.factorization q) = n₁ :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)
          have h2 : q ^ n₂.factorization q * (n₂ / q ^ n₂.factorization q) = n₂ :=
            Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
          have hq1 := hEq.1
          have hq2 := hEq.2
          calc
            n₁ = q ^ n₁.factorization q * (n₁ / q ^ n₁.factorization q) := h1.symm
            _ = q ^ n₁.factorization q * (n₂ / q ^ n₂.factorization q) := by rw [hq2]
            _ = q ^ n₂.factorization q * (n₂ / q ^ n₂.factorization q) := by rw [hq1]
            _ = n₂ := h2
        have hmaps : Set.MapsTo φ (A.filter (fun n => q ∣ n) : Set ℕ)
            ((Finset.Icc 1 B ×ˢ A₀ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, A, A₀, Finset.mem_product,
            Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨⟨hn1, hnB⟩, h4n, hsubn⟩, hqn⟩
          set e := n.factorization q
          set m := n / q ^ e
          have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hqP (by omega) hqn
          have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
          have hnm : n = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
          have heB : e ≤ B := by
            have hlt : e < 2 ^ e := Nat.lt_two_pow_self
            have hle1 : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left (by omega) e
            have hle2 : q ^ e ≤ n := Nat.le_of_dvd (by omega) hqe_dvd
            omega
          have hm_ne0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnm; omega
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne0
          have hmB : m ≤ B := le_trans (Nat.div_le_self n _) hnB
          have h4m : ¬ 4 ∣ m := fun hm4 => h4n (hnm ▸ dvd_mul_of_dvd_right hm4 _)
          have hqm_not : ¬ q ∣ m := by
            intro hqm
            have hqe1 : q ^ (e + 1) ∣ n := by
              rw [hnm, pow_succ]; exact mul_dvd_mul_left _ hqm
            have := (hqP.pow_dvd_iff_le_factorization (by omega)).mp hqe1
            omega
          have hsubm : m.primeFactors.erase 2 ⊆ S := by
            intro r hr
            have hr_ne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
            have hr_pf : r ∈ m.primeFactors := Finset.mem_of_mem_erase hr
            have hr_n : r ∈ n.primeFactors.erase 2 := by
              refine Finset.mem_erase.mpr ⟨hr_ne2, Nat.mem_primeFactors.mpr ?_⟩
              refine ⟨Nat.prime_of_mem_primeFactors hr_pf, ?_, by omega⟩
              exact hnm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr_pf) _
            rcases Finset.mem_insert.mp (hsubn hr_n) with rfl | hrS
            · exact (hqm_not (Nat.dvd_of_mem_primeFactors hr_pf)).elim
            · exact hrS
          exact ⟨⟨he1, heB⟩, ⟨⟨hm1, hmB⟩, h4m, hsubm⟩⟩
        have hterm : ∀ n ∈ A.filter (fun n => q ∣ n),
            g n = ((2 : ℝ) / ((q : ℝ) ^ (φ n).1)) * g (φ n).2 := by
          intro n hn
          simp only [Finset.mem_filter, A, Finset.mem_Icc] at hn
          rcases hn with ⟨⟨⟨hn1, _⟩, _, _⟩, hqn⟩
          set e := n.factorization q
          set m := n / q ^ e
          have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hqP (by omega) hqn
          have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
          have hnm : n = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
          have hm_ne0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hnm; omega
          have hqm_not : ¬ q ∣ m := by
            intro hqm
            have hqe1 : q ^ (e + 1) ∣ n := by
              rw [hnm, pow_succ]; exact mul_dvd_mul_left _ hqm
            have := (hqP.pow_dvd_iff_le_factorization (by omega)).mp hqe1
            omega
          have hpf_eq : n.primeFactors = insert q m.primeFactors := by
            rw [hnm, Nat.primeFactors_mul (pow_ne_zero e hqP.ne_zero) hm_ne0,
              Nat.primeFactors_pow q (by omega), hqP.primeFactors]
            ext r; simp
          have hq_not_m : q ∉ m.primeFactors := fun h => hqm_not (Nat.dvd_of_mem_primeFactors h)
          have hcard : (n.primeFactors.erase 2).card = (m.primeFactors.erase 2).card + 1 := by
            rw [hpf_eq, Finset.erase_insert_of_ne hq2,
              Finset.card_insert_of_notMem (fun h => hq_not_m (Finset.mem_of_mem_erase h))]
          have hnmR : (n : ℝ) = ((q : ℝ) ^ e) * (m : ℝ) := by exact_mod_cast hnm
          dsimp [g, φ]
          rw [hcard, pow_succ', hnmR]
          ring
        calc
          ∑ n ∈ A.filter (fun n => q ∣ n), g n
              = ∑ n ∈ A.filter (fun n => q ∣ n), ((2 : ℝ) / ((q : ℝ) ^ (φ n).1)) * g (φ n).2 :=
                Finset.sum_congr rfl hterm
          _ = ∑ p ∈ (A.filter (fun n => q ∣ n)).image φ, ((2 : ℝ) / ((q : ℝ) ^ p.1)) * g p.2 :=
                (Finset.sum_image (f := fun p : ℕ × ℕ => ((2 : ℝ) / ((q : ℝ) ^ p.1)) * g p.2)
                  (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ p ∈ Finset.Icc 1 B ×ˢ A₀, ((2 : ℝ) / ((q : ℝ) ^ p.1)) * g p.2 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [g]; positivity)
                intro p hp
                rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
                exact hmaps hn
      rw [Finset.sum_product] at hpart2
      simp only [← Finset.mul_sum] at hpart2
      rw [← Finset.sum_mul] at hpart2
      linarith
    have hgeom : 1 + ∑ e ∈ Finset.Icc 1 B, (2 : ℝ) / ((q : ℝ) ^ e) ≤
        ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
      have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hsum_eq : ∑ e ∈ Finset.Icc 1 B, ((q : ℝ)⁻¹) ^ e ≤ 1 / ((q : ℝ) - 1) := by
        have hstep : ((q : ℝ) - 1) * ∑ e ∈ Finset.Icc 1 B, ((q : ℝ)⁻¹) ^ e ≤ 1 := by
          have hmul : ∀ e : ℕ, ((q : ℝ) - 1) * ((q : ℝ)⁻¹) ^ (e + 1) =
              ((q : ℝ)⁻¹) ^ e - ((q : ℝ)⁻¹) ^ (e + 1) := by
            intro e
            have hqne : (q : ℝ) ≠ 0 := by linarith
            rw [pow_succ']
            field_simp [hqne]
          have hidx : ∑ e ∈ Finset.Icc 1 B, ((q : ℝ)⁻¹) ^ e =
              ∑ e ∈ Finset.range B, ((q : ℝ)⁻¹) ^ (e + 1) := by
            refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
            · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
            · intro e₁ he₁ e₂ he₂ h
              simp only [Finset.mem_Icc] at he₁ he₂; omega
            · intro k hk
              simp only [Finset.mem_range] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro e he
              simp only [Finset.mem_Icc] at he
              congr 1; omega
          rw [hidx, Finset.mul_sum]
          have htel : ∀ N : ℕ, ∑ e ∈ Finset.range N, (((q : ℝ)⁻¹) ^ e - ((q : ℝ)⁻¹) ^ (e + 1)) =
              1 - ((q : ℝ)⁻¹) ^ N := by
            intro N
            induction N with
            | zero => simp
            | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
          calc
            ∑ e ∈ Finset.range B, ((q : ℝ) - 1) * ((q : ℝ)⁻¹) ^ (e + 1)
                = ∑ e ∈ Finset.range B, (((q : ℝ)⁻¹) ^ e - ((q : ℝ)⁻¹) ^ (e + 1)) :=
                  Finset.sum_congr rfl (fun e _ => hmul e)
            _ = 1 - ((q : ℝ)⁻¹) ^ B := htel B
            _ ≤ 1 := by
                  have : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ B := by positivity
                  linarith
        exact (le_div_iff₀' hq1pos).mpr hstep
      have hrew : ∑ e ∈ Finset.Icc 1 B, (2 : ℝ) / ((q : ℝ) ^ e) =
          2 * ∑ e ∈ Finset.Icc 1 B, ((q : ℝ)⁻¹) ^ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [div_eq_mul_inv, inv_pow]
      rw [hrew]
      have h2 : 1 + 2 * (1 / ((q : ℝ) - 1)) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
        field_simp
        ring
      linarith
    have hA0_nonneg : 0 ≤ ∑ m ∈ A₀, g m := Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity)
    have hfac_nonneg : 0 ≤ ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
      have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
      have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      exact div_nonneg (by linarith) hq1pos.le
    calc
      ∑ n ∈ A, g n ≤ (1 + ∑ e ∈ Finset.Icc 1 B, (2 : ℝ) / ((q : ℝ) ^ e)) * ∑ m ∈ A₀, g m := hsplit
      _ ≤ (((q : ℝ) + 1) / ((q : ℝ) - 1)) * ∑ m ∈ A₀, g m :=
            mul_le_mul_of_nonneg_right hgeom hA0_nonneg
      _ ≤ (((q : ℝ) + 1) / ((q : ℝ) - 1)) *
            ((3 / 2 : ℝ) * ∏ r ∈ S, (((r : ℝ) + 1) / ((r : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (ih hS') hfac_nonneg
      _ = (3 / 2 : ℝ) * ((((q : ℝ) + 1) / ((q : ℝ) - 1)) *
            ∏ r ∈ S, (((r : ℝ) + 1) / ((r : ℝ) - 1))) := by ring

/-- Cube of the Euler product over the first `r` primes `≡ 1 (mod 4)` is at most `3*r + 1`. -/
private lemma euler_prod_cube_le (r : ℕ) :
    (∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1))) ^ 3 ≤ 3 * (r : ℝ) + 1 := by
  have h1 : (∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1))) ^ 3 =
      ∏ j ∈ Finset.range r, ((((p j : ℝ) + 1) / ((p j : ℝ) - 1)) ^ 3) := by
    rw [Finset.prod_pow]
  rw [h1]
  have hle : ∀ j ∈ Finset.range r,
      (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) ^ 3 ≤ (3 * (j : ℝ) + 4) / (3 * (j : ℝ) + 1) := by
    intro j _
    have hpj : (6 * (j : ℝ) + 5) ≤ (p j : ℝ) := by exact_mod_cast six_mul_add_five_le_p j
    have hp1 : (0 : ℝ) < (p j : ℝ) - 1 := by linarith
    have hstep1 : ((p j : ℝ) + 1) / ((p j : ℝ) - 1) ≤ (3 * (j : ℝ) + 3) / (3 * (j : ℝ) + 2) := by
      rw [div_le_div_iff₀ hp1 (by positivity)]
      nlinarith
    have hnonneg : (0 : ℝ) ≤ ((p j : ℝ) + 1) / ((p j : ℝ) - 1) :=
      div_nonneg (by linarith) hp1.le
    have hstep2 : (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) ^ 3 ≤
        ((3 * (j : ℝ) + 3) / (3 * (j : ℝ) + 2)) ^ 3 :=
      pow_le_pow_left₀ hnonneg hstep1 3
    have hstep3 : ((3 * (j : ℝ) + 3) / (3 * (j : ℝ) + 2)) ^ 3 ≤
        (3 * (j : ℝ) + 4) / (3 * (j : ℝ) + 1) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((j : ℝ))]
    exact le_trans hstep2 hstep3
  have htel : ∀ N : ℕ, ∏ j ∈ Finset.range N, ((3 * (j : ℝ) + 4) / (3 * (j : ℝ) + 1)) = 3 * (N : ℝ) + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ k ihk =>
      rw [Finset.prod_range_succ, ihk]
      push_cast
      have hne : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
  calc
    ∏ j ∈ Finset.range r, ((((p j : ℝ) + 1) / ((p j : ℝ) - 1)) ^ 3)
        ≤ ∏ j ∈ Finset.range r, ((3 * (j : ℝ) + 4) / (3 * (j : ℝ) + 1)) :=
          Finset.prod_le_prod (fun j _ => by
            have hpj : (6 * (j : ℝ) + 5) ≤ (p j : ℝ) := by exact_mod_cast six_mul_add_five_le_p j
            have hp1 : (0 : ℝ) < (p j : ℝ) - 1 := by linarith
            exact pow_nonneg (div_nonneg (by linarith) hp1.le) 3) hle
    _ = 3 * (r : ℝ) + 1 := htel r

/-- Lower bound for the shell sum `m ≥ 16`. -/
private lemma shell_sum_ge (m : ℕ) (hm : 16 ≤ m) :
    (5 : ℝ) / (4 * (m : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
      ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
  set h := m / 2
  have hh1 : 1 ≤ h := by omega
  have hhm : h ≤ m - 1 := by omega
  have h2h : 2 * h ≤ m := by omega
  have hm2h : m ≤ 2 * h + 1 := by omega
  have hsplit1 : ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
      ∑ k ∈ Finset.Icc (h + 1) m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) m) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 1 m = Finset.Icc 1 h ∪ Finset.Icc (h + 1) m := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsplit2 : ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) +
      ∑ k ∈ Finset.Icc (h + 1) (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (m - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 1 (m - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (m - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hmR : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hlow : ∀ k ∈ Finset.Icc 1 h, (4 : ℝ) / (5 * (m : ℝ) ^ 2) ≤ (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    intro k hk
    have hkR : (k : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have h2hR : 2 * (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hhigh : ∀ k ∈ Finset.Icc (h + 1) m, (1 : ℝ) / (2 * (m : ℝ) ^ 2) ≤ (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    intro k hk
    have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb1 : (h : ℝ) * ((4 : ℝ) / (5 * (m : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    calc
      (h : ℝ) * ((4 : ℝ) / (5 * (m : ℝ) ^ 2))
          = ∑ _k ∈ Finset.Icc 1 h, ((4 : ℝ) / (5 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Icc]; simp
      _ ≤ ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := Finset.sum_le_sum hlow
  have hb1' : (h : ℝ) * ((4 : ℝ) / (5 * (m : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    convert hb1 using 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hb2 : ((m - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.Icc (h + 1) m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := by
    calc
      ((m - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2))
          = ∑ _k ∈ Finset.Icc (h + 1) m, ((1 : ℝ) / (2 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Icc]
            have : m + 1 - (h + 1) = m - h := by omega
            rw [this, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc (h + 1) m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) := Finset.sum_le_sum hhigh
  have hb2' : ((m - 1 - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.Icc (h + 1) (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    calc
      ((m - 1 - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2))
          = ∑ _k ∈ Finset.Icc (h + 1) (m - 1), ((1 : ℝ) / (2 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Icc]
            have : m - 1 + 1 - (h + 1) = m - 1 - h := by omega
            rw [this, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc (h + 1) (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun k hk => by
              have hmem : k ∈ Finset.Icc (h + 1) m := Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 (by omega)⟩
              simpa [add_comm] using hhigh k hmem)
  rw [hsplit1, hsplit2]
  have hm_h : ((m - h : ℕ) : ℝ) = (m : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
  have hm1_h : ((m - 1 - h : ℕ) : ℝ) = (m : ℝ) - 1 - (h : ℝ) := by
    have : m - 1 - h + (h + 1) = m := by omega
    have hR : ((m - 1 - h : ℕ) : ℝ) + ((h : ℝ) + 1) = (m : ℝ) := by exact_mod_cast this
    linarith
  have hm2hR : (m : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hm2h
  have hcomb : (5 : ℝ) / (4 * (m : ℝ)) ≤
      (h : ℝ) * ((4 : ℝ) / (5 * (m : ℝ) ^ 2)) + ((m - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2)) +
      ((h : ℝ) * ((4 : ℝ) / (5 * (m : ℝ) ^ 2)) + ((m - 1 - h : ℕ) : ℝ) * ((1 : ℝ) / (2 * (m : ℝ) ^ 2))) := by
    rw [hm_h, hm1_h]
    have hmne : (m : ℝ) ≠ 0 := by linarith
    have hdiff : (h : ℝ) * (4 / (5 * (m : ℝ) ^ 2)) + ((m : ℝ) - (h : ℝ)) * (1 / (2 * (m : ℝ) ^ 2)) +
        ((h : ℝ) * (4 / (5 * (m : ℝ) ^ 2)) + ((m : ℝ) - 1 - (h : ℝ)) * (1 / (2 * (m : ℝ) ^ 2))) -
        5 / (4 * (m : ℝ)) = (12 * (h : ℝ) - 5 * (m : ℝ) - 10) / (20 * (m : ℝ) ^ 2) := by
      field_simp
      ring
    have hnum2 : (0 : ℝ) ≤ 12 * (h : ℝ) - 5 * (m : ℝ) - 10 := by linarith
    have hden2 : (0 : ℝ) < 20 * (m : ℝ) ^ 2 := by positivity
    have hge0 : (0 : ℝ) ≤ (12 * (h : ℝ) - 5 * (m : ℝ) - 10) / (20 * (m : ℝ) ^ 2) :=
      div_nonneg hnum2 hden2.le
    linarith
  linarith

private lemma harmonic_ge_log (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hunion : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hunion, Finset.sum_insert (by simp)]
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2) hkpos)
      have h2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
      linarith
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    have hcast2 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    linarith

private lemma sum_inv_sq_le_five_thirds (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 5 / 3 := by
  have h5_eq : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
  have hhead : ∑ d ∈ Finset.Icc (1 : ℕ) 5, (1 : ℝ) / ((d : ℝ) ^ 2) = 5269 / 3600 := by
    rw [h5_eq]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num
  by_cases hM : M ≤ 5
  · have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 5 := Finset.Icc_subset_Icc_right hM
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (_ : ℕ) _ _ => by positivity : ∀ d ∈ Finset.Icc 1 5, d ∉ Finset.Icc 1 M → (0 : ℝ) ≤ 1 / (d : ℝ) ^ 2)
    linarith
  · push Not at hM
    have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 M) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 M = Finset.Icc 1 5 ∪ Finset.Icc 6 M := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    have htail : ∑ d ∈ Finset.Icc 6 M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / 5 := by
      have hterm : ∀ d ∈ Finset.Icc 6 M,
          (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
        intro d hd
        have hdR : (6 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        have h1 : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
          field_simp; ring
        rw [h1, div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hd1pos)]
        nlinarith
      have hM6 : 6 ≤ M := by omega
      have htel : ∑ d ∈ Finset.Icc 6 M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) = 1 / 5 - 1 / (M : ℝ) := by
        clear hhead h5_eq hterm hunion hdisj hM
        induction M, hM6 using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ihk =>
          have hu : Finset.Icc 6 (k + 1) = insert (k + 1) (Finset.Icc 6 k) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp), ihk]
          push_cast; ring
      calc
        ∑ d ∈ Finset.Icc 6 M, (1 : ℝ) / ((d : ℝ) ^ 2)
            ≤ ∑ d ∈ Finset.Icc 6 M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := Finset.sum_le_sum hterm
        _ = 1 / 5 - 1 / (M : ℝ) := htel
        _ ≤ 1 / 5 := by
              have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
              linarith
    linarith

private lemma grid_sum_ge_log (M : ℕ) :
    (5 / 4 : ℝ) * Real.log ((M : ℝ) + 1) - 5 ≤
      ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
  have hdecomp : ∀ N : ℕ,
      ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) =
      ∑ m ∈ Finset.Icc 1 N,
        (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
         ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ k ihk =>
      have hu1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_product] at ihk ⊢
      rw [hu1, Finset.sum_insert (by simp)]
      simp only [Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k)]
      rw [Finset.sum_add_distrib, ← ihk]
      have hcomm : ∑ x ∈ Finset.Icc 1 k, (1 : ℝ) / ((x : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) =
          ∑ x ∈ Finset.Icc 1 (k + 1 - 1), (1 : ℝ) / ((x : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) := by
        simp
      have hrew : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) ^ 2) +
          ∑ y ∈ Finset.Icc 1 k, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2) =
          ∑ y ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
        rw [hu1, Finset.sum_insert (by simp)]
      rw [← hcomm, hrew]
      ring
  rw [hdecomp M]
  have h15 : ∑ m ∈ Finset.Icc (1 : ℕ) 15, (5 : ℝ) / (4 * (m : ℝ)) ≤ 5 := by
    have hset : Finset.Icc (1 : ℕ) 15 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hset]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    norm_num
  have hbound : ∑ m ∈ Finset.Icc 1 M, (5 : ℝ) / (4 * (m : ℝ)) - 5 ≤
      ∑ m ∈ Finset.Icc 1 M,
        (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
         ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
    by_cases hM : M ≤ 15
    · have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 15 := Finset.Icc_subset_Icc_right hM
      have hle5 : ∑ m ∈ Finset.Icc 1 M, (5 : ℝ) / (4 * (m : ℝ)) ≤ 5 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) h15
      have hnn : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M,
          (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
           ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) :=
        Finset.sum_nonneg (fun _ _ => add_nonneg
          (Finset.sum_nonneg (fun _ _ => by positivity))
          (Finset.sum_nonneg (fun _ _ => by positivity)))
      linarith
    · push Not at hM
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) 15) (Finset.Icc 16 M) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      have hunion : Finset.Icc (1 : ℕ) M = Finset.Icc (1 : ℕ) 15 ∪ Finset.Icc 16 M := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hnn15 : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 15,
          (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
           ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) :=
        Finset.sum_nonneg (fun _ _ => add_nonneg
          (Finset.sum_nonneg (fun _ _ => by positivity))
          (Finset.sum_nonneg (fun _ _ => by positivity)))
      have h16 : ∑ m ∈ Finset.Icc (16 : ℕ) M, (5 : ℝ) / (4 * (m : ℝ)) ≤
          ∑ m ∈ Finset.Icc (16 : ℕ) M,
            (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((m : ℝ) ^ 2 + (k : ℝ) ^ 2) +
             ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) :=
        Finset.sum_le_sum (fun m hm => shell_sum_ge m (Finset.mem_Icc.mp hm).1)
      linarith
  have hlog := harmonic_ge_log M
  have hfactor : ∑ m ∈ Finset.Icc 1 M, (5 : ℝ) / (4 * (m : ℝ)) =
      (5 / 4 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  linarith

private lemma grid_sum_le_coprime_sum (M : ℕ) :
    ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ≤
      (5 / 3 : ℝ) * ∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => ab.1.Coprime ab.2),
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
  set C := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => ab.1.Coprime ab.2)
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun ab => (ab.1.gcd ab.2, (ab.1 / ab.1.gcd ab.2, ab.2 / ab.1.gcd ab.2))
  have hinj : Set.InjOn φ ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x _ y _ hEq
    simp only [φ, Prod.mk.injEq] at hEq
    have hx1 : x.1 = x.1.gcd x.2 * (x.1 / x.1.gcd x.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hx2 : x.2 = x.1.gcd x.2 * (x.2 / x.1.gcd x.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hy1 : y.1 = y.1.gcd y.2 * (y.1 / y.1.gcd y.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hy2 : y.2 = y.1.gcd y.2 * (y.2 / y.1.gcd y.2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have h1 := hEq.1
    have h21 := hEq.2.1
    have h22 := hEq.2.2
    exact Prod.ext (by rw [hx1, hy1, h21, h1]) (by rw [hx2, hy2, h22, h1])
  have hmaps : Set.MapsTo φ ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      ((Finset.Icc 1 M ×ˢ C : Finset (ℕ × (ℕ × ℕ))) : Set (ℕ × (ℕ × ℕ))) := by
    intro ab hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, C, Finset.mem_filter] at hab ⊢
    rcases hab with ⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩
    set d := ab.1.gcd ab.2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left ab.2 (by omega)
    have hdM : d ≤ M := le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) haM
    have ha'_pos : 1 ≤ ab.1 / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd_pos
    have hb'_pos : 1 ≤ ab.2 / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hd_pos
    refine ⟨⟨hd_pos, hdM⟩, ⟨⟨⟨ha'_pos, le_trans (Nat.div_le_self _ _) haM⟩,
      ⟨hb'_pos, le_trans (Nat.div_le_self _ _) hbM⟩⟩, ?_⟩⟩
    exact Nat.coprime_div_gcd_div_gcd hd_pos
  have hterm : ∀ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
      (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) =
      ((1 : ℝ) / ((φ ab).1 : ℝ) ^ 2) * ((1 : ℝ) / (((φ ab).2.1 : ℝ) ^ 2 + ((φ ab).2.2 : ℝ) ^ 2)) := by
    intro ab hab
    simp only [Finset.mem_product, Finset.mem_Icc] at hab
    dsimp [φ]
    set d := ab.1.gcd ab.2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left ab.2 (by omega)
    have ha : (ab.1 : ℝ) = (d : ℝ) * ((ab.1 / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left ab.1 ab.2)).symm
    have hb : (ab.2 : ℝ) = (d : ℝ) * ((ab.2 / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right ab.1 ab.2)).symm
    rw [ha, hb]
    field_simp [hd_pos.ne']
  calc
    ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)
        = ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((1 : ℝ) / ((φ ab).1 : ℝ) ^ 2) * ((1 : ℝ) / (((φ ab).2.1 : ℝ) ^ 2 + ((φ ab).2.2 : ℝ) ^ 2)) :=
          Finset.sum_congr rfl hterm
    _ = ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image φ,
            ((1 : ℝ) / ((t.1 : ℝ) ^ 2)) * ((1 : ℝ) / ((t.2.1 : ℝ) ^ 2 + (t.2.2 : ℝ) ^ 2)) :=
          (Finset.sum_image (f := fun t : ℕ × (ℕ × ℕ) =>
            ((1 : ℝ) / ((t.1 : ℝ) ^ 2)) * ((1 : ℝ) / ((t.2.1 : ℝ) ^ 2 + (t.2.2 : ℝ) ^ 2)))
            (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ t ∈ Finset.Icc 1 M ×ˢ C,
            ((1 : ℝ) / ((t.1 : ℝ) ^ 2)) * ((1 : ℝ) / ((t.2.1 : ℝ) ^ 2 + (t.2.2 : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨ab, hab, rfl⟩
          exact hmaps hab
    _ = (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2)) *
          ∑ ab ∈ C, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
          rw [Finset.sum_product]
          simp only [← Finset.mul_sum]
          rw [← Finset.sum_mul]
    _ ≤ (5 / 3 : ℝ) * ∑ ab ∈ C, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (sum_inv_sq_le_five_thirds M)
            (Finset.sum_nonneg (fun _ _ => by positivity))

private lemma log_le_count_bound (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤
      (Nat.count IsP1 (2 * M ^ 2 + 1) : ℝ) / 50 + 18 := by
  set B := 2 * M ^ 2
  set r := Nat.count IsP1 (B + 1)
  set S := (Finset.range (B + 1)).filter IsP1
  have hS_img : S = (Finset.range r).image p := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hqB, hqP⟩
      refine ⟨Nat.count IsP1 q, ?_, Nat.nth_count hqP⟩
      exact Nat.count_strict_mono hqP hqB
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, p_mem j⟩
      by_contra hge
      push Not at hge
      have hle : r ≤ Nat.count IsP1 (p j) := Nat.count_monotone IsP1 hge
      dsimp only [p] at hle
      rw [Nat.count_nth_of_infinite infinite_isP1 j] at hle
      omega
  have hcop_le :
      ∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => ab.1.Coprime ab.2),
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ≤
      (3 / 2 : ℝ) * ∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) := by
    set C := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => ab.1.Coprime ab.2)
    set Smooth := (Finset.Icc 1 B).filter (fun n => ¬ 4 ∣ n ∧ n.primeFactors.erase 2 ⊆ S)
    have hfiber : ∑ ab ∈ C, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) =
        ∑ n ∈ Smooth, ∑ ab ∈ C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Smooth) (g := fun ab : ℕ × ℕ => ab.1 ^ 2 + ab.2 ^ 2)]
      intro ab hab
      simp only [C, Smooth, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab ⊢
      rcases hab with ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hcop⟩
      refine ⟨⟨by nlinarith, by dsimp [B]; nlinarith⟩, ?_, ?_⟩
      · intro h4
        have h2a : ab.1 % 2 = 0 ∧ ab.2 % 2 = 0 := by
          have hmod4 : (ab.1 ^ 2 + ab.2 ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
          have h1 : ab.1 = 2 * (ab.1 / 2) + ab.1 % 2 := (Nat.div_add_mod ab.1 2).symm
          have h2 : ab.2 = 2 * (ab.2 / 2) + ab.2 % 2 := (Nat.div_add_mod ab.2 2).symm
          rcases (by omega : ab.1 % 2 = 0 ∨ ab.1 % 2 = 1) with ha0 | ha1' <;>
          rcases (by omega : ab.2 % 2 = 0 ∨ ab.2 % 2 = 1) with hb0 | hb1'
          · exact ⟨ha0, hb0⟩
          · exfalso; rw [h1, h2, ha0, hb1'] at hmod4; ring_nf at hmod4; omega
          · exfalso; rw [h1, h2, ha1', hb0] at hmod4; ring_nf at hmod4; omega
          · exfalso; rw [h1, h2, ha1', hb1'] at hmod4; ring_nf at hmod4; omega
        have hd2 : 2 ∣ Nat.gcd ab.1 ab.2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2a.1)
          (Nat.dvd_of_mod_eq_zero h2a.2)
        rw [hcop.gcd_eq_one] at hd2
        omega
      · intro q hq
        have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
        have hqpf := Finset.mem_of_mem_erase hq
        have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have hqdvd : q ∣ ab.1 ^ 2 + ab.2 ^ 2 := Nat.dvd_of_mem_primeFactors hqpf
        have hq4 : q % 4 = 1 := sq_add_sq_prime_mod_four hcop hqP hq2 hqdvd
        have hqle : q ≤ B := le_trans (Nat.le_of_dvd (by nlinarith) hqdvd) (by dsimp [B]; nlinarith)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hqP, hq4⟩⟩
    have hinner : ∀ n ∈ Smooth,
        ∑ ab ∈ C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ≤
        ((2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ)) := by
      intro n hn
      simp only [Smooth, Finset.mem_filter, Finset.mem_Icc] at hn
      have hconst : ∑ ab ∈ C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) =
          ((C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n)).card : ℝ) / (n : ℝ) := by
        rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl (fun ab hab => ?_)
        have heq := (Finset.mem_filter.mp hab).2
        have heqR : (ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast heq
        rw [heqR, one_div]
      rw [hconst]
      have hcard1 : (C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n)).card ≤ sqNegOneCount n := by
        have hfilt : C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n) =
            (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
              (fun ab => ab.1.Coprime ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 2 = n) := by
          ext ab; simp [C, and_assoc]
        rw [hfilt]
        exact prim_rep_le_sqNegOneCount M n hn.1.1
      have hcard2 : sqNegOneCount n ≤ 2 ^ (n.primeFactors.erase 2).card :=
        sqNegOneCount_le_two_pow_omega hn.1.1 hn.2.1
      have hcardR : ((C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n)).card : ℝ) ≤
          (2 : ℝ) ^ (n.primeFactors.erase 2).card := by
        exact_mod_cast le_trans hcard1 hcard2
      exact div_le_div_of_nonneg_right hcardR (by positivity)
    have heuler := smooth_sum_le_euler B S (fun q hq => by
      have hqP := (Finset.mem_filter.mp hq).2
      exact ⟨hqP.1, le_trans (by omega) (isP1_ge_five hqP)⟩)
    have hprod_eq : ∏ q ∈ S, (((q : ℝ) + 1) / ((q : ℝ) - 1)) =
        ∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) := by
      rw [hS_img, Finset.prod_image (fun a _ b _ h => p_strictMono.injective h)]
    calc
      ∑ ab ∈ C, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2)
          = ∑ n ∈ Smooth, ∑ ab ∈ C.filter (fun ab => ab.1 ^ 2 + ab.2 ^ 2 = n),
              (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) := hfiber
      _ ≤ ∑ n ∈ Smooth, ((2 : ℝ) ^ (n.primeFactors.erase 2).card / (n : ℝ)) :=
            Finset.sum_le_sum hinner
      _ ≤ (3 / 2 : ℝ) * ∏ q ∈ S, (((q : ℝ) + 1) / ((q : ℝ) - 1)) := heuler
      _ = (3 / 2 : ℝ) * ∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) := by
            rw [hprod_eq]
  have h1 := grid_sum_ge_log M
  have h2 := grid_sum_le_coprime_sum M
  set P := ∏ j ∈ Finset.range r, (((p j : ℝ) + 1) / ((p j : ℝ) - 1)) with hPdef
  have hcop_le' :
      ∑ ab ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun ab => ab.1.Coprime ab.2),
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 + (ab.2 : ℝ) ^ 2) ≤ (3 / 2 : ℝ) * P := hcop_le
  have h3 : (3 / 4 : ℝ) * Real.log ((M : ℝ) + 1) - 3 ≤ (3 / 2 : ℝ) * P := by
    linarith [h1, h2, hcop_le']
  set y := (Real.log ((M : ℝ) + 1) - 4) / 2 with hydef
  have hyP : y ≤ P := by linarith [h3, hydef]
  have hPcube : P ^ 3 ≤ 3 * (r : ℝ) + 1 := euler_prod_cube_le r
  by_cases hy0 : y ≤ 0
  · have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    linarith [hy0, hydef, hr0]
  · push Not at hy0
    have hycube : y ^ 3 ≤ 3 * (r : ℝ) + 1 :=
      le_trans (pow_le_pow_left₀ hy0.le hyP 3) hPcube
    have hamgm : 300 * y ≤ y ^ 3 + 2000 := by
      have hsq : 0 ≤ (y - 10) ^ 2 * (y + 20) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    linarith [hydef, hycube, hamgm]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9
  linarith

private lemma exp_inv_twentyfive_le : Real.exp (1 / 25 : ℝ) ≤ 21 / 20 := by
  have h := Real.exp_bound (x := (1 / 25 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, (1 / 25 : ℝ) ^ m / (m.factorial : ℝ) = 26 / 25 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hsum] at h
  have habs := (abs_sub_le_iff.mp h).1
  norm_num at habs
  linarith

/-- Elementary exponential upper bound on `p i` with base `21/20`. -/
private lemma p_le_exp_bound (i : ℕ) :
    (p i : ℝ) ≤ 2 * (3 : ℝ) ^ 36 * (21 / 20 : ℝ) ^ i := by
  set E : ℝ := Real.exp ((i : ℝ) / 50 + 18)
  have hEpos : 0 < E := Real.exp_pos _
  set M : ℕ := Nat.floor E
  have hME : E < (M : ℝ) + 1 := Nat.lt_floor_add_one E
  have hlog_gt : (i : ℝ) / 50 + 18 < Real.log ((M : ℝ) + 1) := by
    rw [← Real.log_exp ((i : ℝ) / 50 + 18)]
    exact Real.log_lt_log hEpos hME
  have hcnt := log_le_count_bound M
  have hi_lt : i < Nat.count IsP1 (2 * M ^ 2 + 1) := by
    have : (i : ℝ) < (Nat.count IsP1 (2 * M ^ 2 + 1) : ℝ) := by linarith
    exact_mod_cast this
  have hpi_le : p i ≤ 2 * M ^ 2 := by
    by_contra hgt
    push Not at hgt
    have hle : Nat.count IsP1 (2 * M ^ 2 + 1) ≤ Nat.count IsP1 (p i) :=
      Nat.count_monotone IsP1 (by omega)
    dsimp only [p] at hle
    rw [Nat.count_nth_of_infinite infinite_isP1 i] at hle
    omega
  have hMleE : (M : ℝ) ≤ E := Nat.floor_le hEpos.le
  have hpiR : (p i : ℝ) ≤ 2 * E ^ 2 := by
    have h1 : (p i : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by exact_mod_cast hpi_le
    nlinarith
  have hE2 : E ^ 2 = Real.exp 36 * (Real.exp (1 / 25 : ℝ)) ^ i := by
    dsimp [E]
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hexp36 : Real.exp 36 ≤ (3 : ℝ) ^ 36 := by
    have h : Real.exp 36 = (Real.exp 1) ^ 36 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three 36
  have hexpi : (Real.exp (1 / 25 : ℝ)) ^ i ≤ (21 / 20 : ℝ) ^ i :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_inv_twentyfive_le i
  have hprod : E ^ 2 ≤ (3 : ℝ) ^ 36 * (21 / 20 : ℝ) ^ i := by
    rw [hE2]
    exact mul_le_mul hexp36 hexpi (by positivity) (by positivity)
  linarith

/-! ### Part 2: Exact first 100 primes `≡ 1 mod 4` and `p i < 2802` for `i < 200` -/

private def isPrimeBoolAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeBoolAux n (d + 2) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeBoolAux n 3 (n / 2 + 1)

private lemma isPrimeBoolAux_iff (n d fuel : ℕ) (hd : 3 ≤ d) (hdodd : d % 2 = 1)
    (hfuel : n ≤ d + 2 * fuel) (hndiv : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    isPrimeBoolAux n d fuel = true ↔ ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeBoolAux, true_iff]
    intro k hk2 hksq
    have hklt : k < d := by nlinarith
    exact hndiv k hk2 hklt
  | succ f ih =>
    unfold isPrimeBoolAux
    split_ifs with hgt hdiv
    · simp only [true_iff]
      intro k hk2 hksq
      have hklt : k < d := by nlinarith
      exact hndiv k hk2 hklt
    · simp only [false_iff]
      push Not
      exact ⟨d, by omega, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)⟩
    · have hnd : ¬ d ∣ n := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      have hnd1 : ¬ (d + 1) ∣ n := by
        intro h
        have h2d : 2 ∣ d + 1 := by omega
        exact hndiv 2 le_rfl (by omega) (dvd_trans h2d h)
      refine ih (d + 2) (by omega) (by omega) (by omega) ?_
      intro k hk2 hklt
      by_cases hkd : k < d
      · exact hndiv k hk2 hkd
      · have : k = d ∨ k = d + 1 := by omega
        rcases this with rfl | rfl
        · exact hnd
        · exact hnd1

private lemma isPrimeBool_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  split_ifs with hlt h2 heven
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · have hn2 : n = 2 := beq_iff_eq.mp h2
    subst hn2; simp [Nat.prime_two]
  · simp only [false_iff]
    intro hp
    have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp heven)
    rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h
    · omega
    · exact h2 (beq_iff_eq.mpr h.symm)
  · have hn3 : 3 ≤ n := by
      have : n ≠ 2 := fun h => h2 (beq_iff_eq.mpr h)
      omega
    have hnot2 : ¬ 2 ∣ n := fun h => heven (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
    rw [isPrimeBoolAux_iff n 3 (n / 2 + 1) le_rfl rfl (by omega) (fun k hk2 hk3 => by
      have : k = 2 := by omega
      subst this; exact hnot2)]
    constructor
    · intro h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hmlt hmd => ?_⟩
      by_cases hmsq : m * m ≤ n
      · exact h m hm2 hmsq hmd
      · set k := n / m
        have hkm : k * m = n := Nat.div_mul_cancel hmd
        have hk2 : 2 ≤ k := by nlinarith
        have hksq : k * k ≤ n := by nlinarith
        exact h k hk2 hksq ⟨m, hkm.symm⟩
    · intro hp k hk2 hksq hkd
      have hklt : k < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd k hkd with h | h <;> omega

private def isP1Bool (k : ℕ) : Bool :=
  isPrimeBool k && (k % 4 == 1)

private lemma isP1Bool_iff (k : ℕ) : isP1Bool k = true ↔ IsP1 k := by
  simp [isP1Bool, IsP1, isPrimeBool_iff]

private def pList100 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89,
   97, 101, 109, 113, 137, 149, 157, 173, 181, 193,
   197, 229, 233, 241, 257, 269, 277, 281, 293, 313,
   317, 337, 349, 353, 373, 389, 397, 401, 409, 421,
   433, 449, 457, 461, 509, 521, 541, 557, 569, 577,
   593, 601, 613, 617, 641, 653, 661, 673, 677, 701,
   709, 733, 757, 761, 769, 773, 797, 809, 821, 829,
   853, 857, 877, 881, 929, 937, 941, 953, 977, 997,
   1009, 1013, 1021, 1033, 1049, 1061, 1069, 1093, 1097, 1109,
   1117, 1129, 1153, 1181, 1193, 1201, 1213, 1217, 1229, 1237]

set_option maxRecDepth 200000 in
private lemma pList100_eq_filter :
    pList100 = (List.range 1238).filter isP1Bool := by
  decide

set_option maxRecDepth 200000 in
private lemma count_isP1_2802 :
    200 ≤ ((List.range 2802).filter isP1Bool).length := by
  decide

private lemma count_eq_list_filter (N : ℕ) :
    Nat.count IsP1 N = ((List.range N).filter isP1Bool).length := by
  rw [Nat.count_eq_card_filter_range]
  have h1 : ((Finset.range N).filter IsP1).card =
      ((List.range N).filter (fun k => decide (IsP1 k))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext k
    simp [List.mem_toFinset]
  rw [h1]
  congr 1
  refine List.filter_congr (fun k _ => ?_)
  rw [Bool.eq_iff_iff]
  simp [isP1Bool_iff, IsP1]

private lemma p_lt_2802 {i : ℕ} (hi : i < 200) : p i < 2802 := by
  by_contra hge
  push Not at hge
  have h1 : Nat.count IsP1 2802 ≤ Nat.count IsP1 (p i) := Nat.count_monotone IsP1 hge
  dsimp only [p] at h1
  rw [Nat.count_nth_of_infinite infinite_isP1 i, count_eq_list_filter] at h1
  have h2 := count_isP1_2802
  omega

private lemma p_eq_pList100 {i : ℕ} (hi : i < 100) :
    p i = pList100.getD i 0 := by
  have hlen : pList100.length = 100 := rfl
  have hfilt := pList100_eq_filter
  set L := (List.range 1238).filter isP1Bool
  have hLlen : L.length = 100 := by
    have : pList100.length = L.length := congrArg List.length hfilt
    omega
  have hget : pList100.getD i 0 = L[i]'(by omega) := by
    rw [hfilt]
    change L.getD i 0 = L[i]'(by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hget]
  have hsorted : L.Pairwise (· < ·) :=
    List.Pairwise.filter isP1Bool List.pairwise_lt_range
  set val := L[i]'(by omega)
  have hval_mem : val ∈ L := List.getElem_mem _
  have hval_P1 : IsP1 val := (isP1Bool_iff val).mp (List.mem_filter.mp hval_mem).2
  have hval_lt : val < 1238 := List.mem_range.mp (List.mem_filter.mp hval_mem).1
  have hcnt : Nat.count IsP1 val = i := by
    rw [count_eq_list_filter]
    have htake : (List.range val).filter isP1Bool = L.take i := by
      have hsub1 : (List.range val).filter isP1Bool = L.filter (fun k => decide (k < val)) := by
        dsimp [L]
        rw [List.filter_filter]
        have hrange : List.range val = (List.range 1238).filter (fun k => decide (k < val)) := by
          have : List.range 1238 = List.range val ++ (List.range (1238 - val)).map (· + val) := by
            have := List.range_add (n := val) (m := 1238 - val)
            have hadd : val + (1238 - val) = 1238 := by omega
            rw [hadd] at this
            simpa [add_comm] using this
          rw [this, List.filter_append]
          have hf1 : (List.range val).filter (fun k => decide (k < val)) = List.range val :=
            List.filter_eq_self.mpr (fun k hk => decide_eq_true (List.mem_range.mp hk))
          have hf2 : ((List.range (1238 - val)).map (· + val)).filter (fun k => decide (k < val)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk
            rcases List.mem_map.mp hk with ⟨m, _, rfl⟩
            simp
          rw [hf1, hf2, List.append_nil]
        rw [hrange, List.filter_filter]
        refine List.filter_congr (fun k _ => ?_)
        exact Bool.and_comm _ _
      rw [hsub1]
      have hsplitL : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      conv_lhs => rw [hsplitL]
      rw [List.filter_append]
      have hf1 : (L.take i).filter (fun k => decide (k < val)) = L.take i := by
        refine List.filter_eq_self.mpr (fun k hk => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
        have hjlt : j < i := by
          rw [List.length_take] at hj; omega
        rw [List.getElem_take]
        exact decide_eq_true (List.pairwise_iff_getElem.mp hsorted j i (by omega) (by omega) hjlt)
      have hf2 : (L.drop i).filter (fun k => decide (k < val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
        rw [List.getElem_drop]
        by_cases hj0 : j = 0
        · subst hj0; simp [val]
        · have hgt := List.pairwise_iff_getElem.mp hsorted i (i + j) (by omega) (by
            rw [List.length_drop] at hj; omega) (by omega)
          simp only [decide_eq_true_eq, not_lt]
          exact le_of_lt hgt
      rw [hf1, hf2, List.append_nil]
    rw [htake, List.length_take]
    omega
  dsimp only [p]
  rw [← hcnt]
  exact Nat.nth_count hval_P1

/-! ### Part 3: Tail bounds, continuity of `P`, and pinning `z₀` via scaled Horner arithmetic -/

private lemma summable_p_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 65 / 100) :
    Summable (fun i : ℕ => (p i : ℝ) * r ^ i) := by
  have hgeo : Summable (fun i : ℕ => 2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ i) := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
    linarith
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeo
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p_le_exp_bound i) (pow_nonneg hr0 i)

private lemma tail_from_200_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 65 / 100) :
    ∑' i : ℕ, (p (i + 200) : ℝ) * r ^ (i + 200) ≤
      2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 / (1 - (21 / 20 : ℝ) * r) := by
  have hq_lt : (21 / 20 : ℝ) * r < 1 := by linarith
  have hgeo : Summable (fun i : ℕ => 2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 *
      ((21 / 20 : ℝ) * r) ^ i) :=
    Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) hq_lt)
  have hsum : Summable (fun i : ℕ => (p (i + 200) : ℝ) * r ^ (i + 200)) :=
    (summable_p_mul_pow hr0 hr).comp_injective (add_left_injective 200)
  calc
    ∑' i : ℕ, (p (i + 200) : ℝ) * r ^ (i + 200)
        ≤ ∑' i : ℕ, (2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 * ((21 / 20 : ℝ) * r) ^ i) := by
          refine hsum.tsum_le_tsum (fun i => ?_) hgeo
          have hb := p_le_exp_bound (i + 200)
          calc
            (p (i + 200) : ℝ) * r ^ (i + 200)
                ≤ (2 * (3 : ℝ) ^ 36 * (21 / 20 : ℝ) ^ (i + 200)) * r ^ (i + 200) :=
                  mul_le_mul_of_nonneg_right hb (pow_nonneg hr0 _)
            _ = 2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 * ((21 / 20 : ℝ) * r) ^ i := by
                  rw [mul_assoc, ← mul_pow, pow_add]; ring
    _ = 2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 / (1 - (21 / 20 : ℝ) * r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq_lt, ← div_eq_mul_inv]

private lemma tail_from_N_le {N : ℕ} (hN : N ≤ 200) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 65 / 100) :
    ∑' i : ℕ, (p (i + N) : ℝ) * r ^ (i + N) ≤
      2802 * r ^ N / (1 - r) +
      2 * (3 : ℝ) ^ 36 * ((21 / 20 : ℝ) * r) ^ 200 / (1 - (21 / 20 : ℝ) * r) := by
  have hsum : Summable (fun i : ℕ => (p (i + N) : ℝ) * r ^ (i + N)) :=
    (summable_p_mul_pow hr0 hr).comp_injective (add_left_injective N)
  rw [← hsum.sum_add_tsum_nat_add (200 - N)]
  have htail : ∑' i : ℕ, (p (i + (200 - N) + N) : ℝ) * r ^ (i + (200 - N) + N) =
      ∑' i : ℕ, (p (i + 200) : ℝ) * r ^ (i + 200) := by
    refine tsum_congr (fun i => ?_)
    have : i + (200 - N) + N = i + 200 := by omega
    rw [this]
  rw [htail]
  have hmid : ∑ i ∈ Finset.range (200 - N), (p (i + N) : ℝ) * r ^ (i + N) ≤
      2802 * r ^ N / (1 - r) := by
    have hlt1 : r < 1 := by linarith
    have hle1 : ∑ i ∈ Finset.range (200 - N), (p (i + N) : ℝ) * r ^ (i + N) ≤
        ∑ i ∈ Finset.range (200 - N), (2802 * r ^ N) * r ^ i := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi200 : i + N < 200 := by
        have := Finset.mem_range.mp hi; omega
      have hp : (p (i + N) : ℝ) ≤ 2802 := by exact_mod_cast le_of_lt (p_lt_2802 hi200)
      rw [pow_add, mul_assoc, mul_comm (r ^ N)]
      exact mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hr0 i) (pow_nonneg hr0 N))
    have hle2 : ∑ i ∈ Finset.range (200 - N), (2802 * r ^ N) * r ^ i ≤
        2802 * r ^ N / (1 - r) := by
      rw [← Finset.mul_sum]
      have hgeo : ∑ i ∈ Finset.range (200 - N), r ^ i ≤ 1 / (1 - r) := by
        rw [one_div, ← tsum_geometric_of_lt_one hr0 hlt1]
        exact (summable_geometric_of_lt_one hr0 hlt1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
      calc
        2802 * r ^ N * ∑ i ∈ Finset.range (200 - N), r ^ i
            ≤ 2802 * r ^ N * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 2802 * r ^ N / (1 - r) := by ring
    exact le_trans hle1 hle2
  exact add_le_add hmid (tail_from_200_le hr0 hr)

private lemma tail_100_at_63_le :
    ∑' i : ℕ, (p (i + 100) : ℝ) * (63 / 100 : ℝ) ^ (i + 100) ≤ (1 : ℝ) / (10 : ℝ) ^ 15 := by
  have h := tail_from_N_le (N := 100) (by omega) (r := 63 / 100) (by norm_num) (by norm_num)
  refine le_trans h ?_
  norm_num

private lemma tail_40_at_65_le :
    ∑' i : ℕ, (p (i + 40) : ℝ) * (65 / 100 : ℝ) ^ (i + 40) ≤ (1 : ℝ) / 1000 := by
  have h := tail_from_N_le (N := 40) (by omega) (r := 65 / 100) (by norm_num) (by norm_num)
  refine le_trans h ?_
  norm_num

private lemma full_sum_at_65_le :
    ∑' i : ℕ, (p i : ℝ) * (65 / 100 : ℝ) ^ i ≤ 9000 := by
  have h := tail_from_N_le (N := 0) (by omega) (r := 65 / 100) (by norm_num) (by norm_num)
  simp only [add_zero, pow_zero, mul_one] at h
  refine le_trans h ?_
  norm_num

/-- Scaled integer interval Horner evaluation for `z = -zNum / zDen < 0`. -/
private def hornerStep (c : ℕ) (zNum zDen S : ℤ) (acc : ℤ × ℤ) : ℤ × ℤ :=
  let lo := (c : ℤ) * S + Int.ediv (-zNum * acc.2) zDen
  let hi := (c : ℤ) * S + Int.ediv (-zNum * acc.1 + zDen - 1) zDen
  (lo, hi)

private def hornerBounds (coeffs : List ℕ) (zNum zDen S : ℤ) : ℤ × ℤ :=
  coeffs.foldr (fun c acc => hornerStep c zNum zDen S acc) (0, 0)

private lemma ediv_le_div_real (a b : ℤ) (hb : 0 < b) :
    ((Int.ediv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have h3 : Int.ediv a b * b ≤ a := by
    change a / b * b ≤ a
    linarith
  exact_mod_cast h3

private lemma div_real_le_ediv_ceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Int.ediv (a + b - 1) b : ℤ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 :=
    Int.mul_ediv_add_emod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have h3 : a ≤ Int.ediv (a + b - 1) b * b := by
    change a ≤ (a + b - 1) / b * b
    linarith
  exact_mod_cast h3

private lemma hornerStep_sound {c : ℕ} {zNum zDen S : ℤ} {acc : ℤ × ℤ} {v : ℝ}
    (hzNum : 0 ≤ zNum) (hzDen : 0 < zDen) (hS : 0 < S)
    (hlo : (acc.1 : ℝ) / (S : ℝ) ≤ v) (hhi : v ≤ (acc.2 : ℝ) / (S : ℝ)) :
    ((hornerStep c zNum zDen S acc).1 : ℝ) / (S : ℝ) ≤
      (c : ℝ) + (-(zNum : ℝ) / (zDen : ℝ)) * v ∧
    (c : ℝ) + (-(zNum : ℝ) / (zDen : ℝ)) * v ≤
      ((hornerStep c zNum zDen S acc).2 : ℝ) / (S : ℝ) := by
  have hzNumR : (0 : ℝ) ≤ (zNum : ℝ) := by exact_mod_cast hzNum
  have hzDenR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast hzDen
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hneg : -(zNum : ℝ) / (zDen : ℝ) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hzNumR hzDenR.le)
  unfold hornerStep
  constructor
  · have h1 := ediv_le_div_real (-zNum * acc.2) zDen hzDen
    have h2 : (-(zNum : ℝ) / (zDen : ℝ)) * ((acc.2 : ℝ) / (S : ℝ)) ≤
        (-(zNum : ℝ) / (zDen : ℝ)) * v := mul_le_mul_of_nonpos_left hhi hneg
    push_cast at h1 ⊢
    rw [div_le_iff₀ hSR]
    have h3 : (-(zNum : ℝ) * (acc.2 : ℝ)) / (zDen : ℝ) =
        (-(zNum : ℝ) / (zDen : ℝ)) * (acc.2 : ℝ) := by ring
    have h4 : (-(zNum : ℝ) / (zDen : ℝ)) * (acc.2 : ℝ) ≤
        (-(zNum : ℝ) / (zDen : ℝ)) * v * (S : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 hSR.le
      have hcancel : (-(zNum : ℝ) / (zDen : ℝ)) * ((acc.2 : ℝ) / (S : ℝ)) * (S : ℝ) =
          (-(zNum : ℝ) / (zDen : ℝ)) * (acc.2 : ℝ) := by field_simp
      linarith
    linarith
  · have h1 := div_real_le_ediv_ceil (-zNum * acc.1) zDen hzDen
    have h2 : (-(zNum : ℝ) / (zDen : ℝ)) * v ≤
        (-(zNum : ℝ) / (zDen : ℝ)) * ((acc.1 : ℝ) / (S : ℝ)) :=
      mul_le_mul_of_nonpos_left hlo hneg
    push_cast at h1 ⊢
    rw [le_div_iff₀ hSR]
    have h3 : (-(zNum : ℝ) * (acc.1 : ℝ)) / (zDen : ℝ) =
        (-(zNum : ℝ) / (zDen : ℝ)) * (acc.1 : ℝ) := by ring
    have h4 : (-(zNum : ℝ) / (zDen : ℝ)) * v * (S : ℝ) ≤
        (-(zNum : ℝ) / (zDen : ℝ)) * (acc.1 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2 hSR.le
      have hcancel : (-(zNum : ℝ) / (zDen : ℝ)) * ((acc.1 : ℝ) / (S : ℝ)) * (S : ℝ) =
          (-(zNum : ℝ) / (zDen : ℝ)) * (acc.1 : ℝ) := by field_simp
      linarith
    linarith

private lemma hornerBounds_sound (coeffs : List ℕ) (zNum zDen S : ℤ)
    (hzNum : 0 ≤ zNum) (hzDen : 0 < zDen) (hS : 0 < S) :
    ((hornerBounds coeffs zNum zDen S).1 : ℝ) / (S : ℝ) ≤
      ∑ i ∈ Finset.range coeffs.length, (coeffs.getD i 0 : ℝ) * (-(zNum : ℝ) / (zDen : ℝ)) ^ i ∧
    ∑ i ∈ Finset.range coeffs.length, (coeffs.getD i 0 : ℝ) * (-(zNum : ℝ) / (zDen : ℝ)) ^ i ≤
      ((hornerBounds coeffs zNum zDen S).2 : ℝ) / (S : ℝ) := by
  induction coeffs with
  | nil => simp [hornerBounds]
  | cons c cs ih =>
    have hsum : ∑ i ∈ Finset.range (c :: cs).length,
        ((c :: cs).getD i 0 : ℝ) * (-(zNum : ℝ) / (zDen : ℝ)) ^ i =
        (c : ℝ) + (-(zNum : ℝ) / (zDen : ℝ)) *
          ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * (-(zNum : ℝ) / (zDen : ℝ)) ^ i := by
      simp only [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
        List.getD_cons_zero, List.getD_cons_succ, pow_succ']
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsum]
    change ((hornerStep c zNum zDen S (hornerBounds cs zNum zDen S)).1 : ℝ) / (S : ℝ) ≤ _ ∧
      _ ≤ ((hornerStep c zNum zDen S (hornerBounds cs zNum zDen S)).2 : ℝ) / (S : ℝ)
    exact hornerStep_sound hzNum hzDen hS ih.1 ih.2

private def zLoNum : ℤ := 628751038065387
private def zHiNum : ℤ := 628751038065384
private def zDen15 : ℤ := 10 ^ 15
private def scale20 : ℤ := 10 ^ 20

private noncomputable def zLo : ℝ := -(zLoNum : ℝ) / (zDen15 : ℝ)
private noncomputable def zHi : ℝ := -(zHiNum : ℝ) / (zDen15 : ℝ)

set_option maxRecDepth 200000 in
private lemma horner_zLo_lt :
    (hornerBounds pList100 zLoNum zDen15 scale20).2 < -5 * 10 ^ 5 := by
  decide

set_option maxRecDepth 200000 in
private lemma horner_zHi_gt :
    5 * 10 ^ 5 < (hornerBounds pList100 zHiNum zDen15 scale20).1 := by
  decide

/-- The generating function `P(z) = ∑' i, p_i * z^i`. -/
private noncomputable def Pfn (z : ℝ) : ℝ := ∑' i : ℕ, (p i : ℝ) * z ^ i

private lemma Pfn_summable {z : ℝ} (hz : |z| ≤ 65 / 100) :
    Summable (fun i : ℕ => (p i : ℝ) * z ^ i) := by
  refine Summable.of_norm_bounded (summable_p_mul_pow (r := 65 / 100) (by norm_num) le_rfl) ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz i) (Nat.cast_nonneg _)

private lemma Pfn_continuousOn : ContinuousOn Pfn (Set.Icc (-(65 / 100 : ℝ)) (65 / 100)) := by
  refine continuousOn_tsum (u := fun i => (p i : ℝ) * (65 / 100 : ℝ) ^ i) ?_
    (summable_p_mul_pow (by norm_num) le_rfl) ?_
  · intro i
    exact (continuous_const.mul (continuous_pow i)).continuousOn
  · intro i z hz
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    have habs : |z| ≤ 65 / 100 := abs_le.mpr hz
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) habs i) (Nat.cast_nonneg _)

private lemma Pfn_zLo_neg : Pfn zLo < 0 := by
  have hzLo_abs : |zLo| ≤ 63 / 100 := by
    dsimp [zLo, zLoNum, zDen15]; norm_num
  have hsum := Pfn_summable (le_trans hzLo_abs (by norm_num))
  unfold Pfn
  rw [← hsum.sum_add_tsum_nat_add 100]
  have hhead_eq : ∑ i ∈ Finset.range 100, (p i : ℝ) * zLo ^ i =
      ∑ i ∈ Finset.range pList100.length, (pList100.getD i 0 : ℝ) * (-(zLoNum : ℝ) / (zDen15 : ℝ)) ^ i := by
    have hlen : pList100.length = 100 := by decide
    rw [hlen]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [p_eq_pList100 (Finset.mem_range.mp hi)]
    rfl
  have hhead_ub : ∑ i ∈ Finset.range 100, (p i : ℝ) * zLo ^ i < -5 / (10 : ℝ) ^ 15 := by
    rw [hhead_eq]
    have hs := (hornerBounds_sound pList100 zLoNum zDen15 scale20
      (by decide) (by decide) (by decide)).2
    have hlt : ((hornerBounds pList100 zLoNum zDen15 scale20).2 : ℝ) < (-5 * 10 ^ 5 : ℝ) := by
      exact_mod_cast horner_zLo_lt
    have hdiv : ((hornerBounds pList100 zLoNum zDen15 scale20).2 : ℝ) / (scale20 : ℝ) <
        -5 / (10 : ℝ) ^ 15 := by
      have hS : (scale20 : ℝ) = (10 : ℝ) ^ 20 := by dsimp [scale20]; norm_num
      rw [hS]
      linarith
    exact lt_of_le_of_lt hs hdiv
  have htail_ub : ∑' i : ℕ, (p (i + 100) : ℝ) * zLo ^ (i + 100) ≤ 1 / (10 : ℝ) ^ 15 := by
    have hts1 : Summable (fun i : ℕ => (p (i + 100) : ℝ) * zLo ^ (i + 100)) :=
      hsum.comp_injective (add_left_injective 100)
    have hts2 : Summable (fun i : ℕ => (p (i + 100) : ℝ) * (63 / 100 : ℝ) ^ (i + 100)) :=
      (summable_p_mul_pow (by norm_num) (by norm_num)).comp_injective (add_left_injective 100)
    have hle : ∑' i : ℕ, (p (i + 100) : ℝ) * zLo ^ (i + 100) ≤
        ∑' i : ℕ, (p (i + 100) : ℝ) * (63 / 100 : ℝ) ^ (i + 100) := by
      refine hts1.tsum_le_tsum (fun i => ?_) hts2
      have h1 : zLo ^ (i + 100) ≤ (63 / 100 : ℝ) ^ (i + 100) :=
        le_trans (le_abs_self _) (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hzLo_abs _)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    exact le_trans hle tail_100_at_63_le
  linarith

private lemma Pfn_zHi_pos : 0 < Pfn zHi := by
  have hzHi_abs : |zHi| ≤ 63 / 100 := by
    dsimp [zHi, zHiNum, zDen15]; norm_num
  have hsum := Pfn_summable (le_trans hzHi_abs (by norm_num))
  unfold Pfn
  rw [← hsum.sum_add_tsum_nat_add 100]
  have hhead_eq : ∑ i ∈ Finset.range 100, (p i : ℝ) * zHi ^ i =
      ∑ i ∈ Finset.range pList100.length, (pList100.getD i 0 : ℝ) * (-(zHiNum : ℝ) / (zDen15 : ℝ)) ^ i := by
    have hlen : pList100.length = 100 := by decide
    rw [hlen]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [p_eq_pList100 (Finset.mem_range.mp hi)]
    rfl
  have hhead_lb : 5 / (10 : ℝ) ^ 15 < ∑ i ∈ Finset.range 100, (p i : ℝ) * zHi ^ i := by
    rw [hhead_eq]
    have hs := (hornerBounds_sound pList100 zHiNum zDen15 scale20
      (by decide) (by decide) (by decide)).1
    have hgt : (5 * 10 ^ 5 : ℝ) < ((hornerBounds pList100 zHiNum zDen15 scale20).1 : ℝ) := by
      exact_mod_cast horner_zHi_gt
    have hdiv : 5 / (10 : ℝ) ^ 15 <
        ((hornerBounds pList100 zHiNum zDen15 scale20).1 : ℝ) / (scale20 : ℝ) := by
      have hS : (scale20 : ℝ) = (10 : ℝ) ^ 20 := by dsimp [scale20]; norm_num
      rw [hS]
      linarith
    exact lt_of_lt_of_le hdiv hs
  have htail_lb : -(1 / (10 : ℝ) ^ 15) ≤ ∑' i : ℕ, (p (i + 100) : ℝ) * zHi ^ (i + 100) := by
    have hts1 : Summable (fun i : ℕ => (p (i + 100) : ℝ) * zHi ^ (i + 100)) :=
      hsum.comp_injective (add_left_injective 100)
    have hts2 : Summable (fun i : ℕ => (p (i + 100) : ℝ) * (63 / 100 : ℝ) ^ (i + 100)) :=
      (summable_p_mul_pow (by norm_num) (by norm_num)).comp_injective (add_left_injective 100)
    have hle : -(∑' i : ℕ, (p (i + 100) : ℝ) * (63 / 100 : ℝ) ^ (i + 100)) ≤
        ∑' i : ℕ, (p (i + 100) : ℝ) * zHi ^ (i + 100) := by
      rw [← tsum_neg]
      refine hts2.neg.tsum_le_tsum (fun i => ?_) hts1
      have h1 : -((63 / 100 : ℝ) ^ (i + 100)) ≤ zHi ^ (i + 100) := by
        have habs : |zHi ^ (i + 100)| ≤ (63 / 100 : ℝ) ^ (i + 100) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hzHi_abs _
        exact (abs_le.mp habs).1
      nlinarith [Nat.cast_nonneg (α := ℝ) (p (i + 100))]
    linarith [tail_100_at_63_le]
  linarith

private lemma exists_root_z0 : ∃ z₀ ∈ Set.Icc zLo zHi, Pfn z₀ = 0 := by
  have hle : zLo ≤ zHi := by dsimp [zLo, zHi, zLoNum, zHiNum, zDen15]; norm_num
  have hsub : Set.Icc zLo zHi ⊆ Set.Icc (-(65 / 100 : ℝ)) (65 / 100) := by
    intro x hx
    dsimp [zLo, zHi, zLoNum, zHiNum, zDen15] at hx
    constructor <;> linarith [hx.1, hx.2]
  have hcont : ContinuousOn Pfn (Set.Icc zLo zHi) := Pfn_continuousOn.mono hsub
  have h0mem : (0 : ℝ) ∈ Set.Icc (Pfn zLo) (Pfn zHi) := ⟨Pfn_zLo_neg.le, Pfn_zHi_pos.le⟩
  exact intermediate_value_Icc hle hcont h0mem

/-! ### Part 4: Weighted Wiener algebra `ℓ¹(R)` with `R = 13/20` and Neumann series -/

private noncomputable def R : ℝ := 13 / 20

private lemma R_eq : R = 13 / 20 := rfl

private lemma R_pos : 0 < R := by rw [R_eq]; norm_num

private lemma R_nonneg : 0 ≤ R := R_pos.le

private def delta0 (n : ℕ) : ℝ := if n = 0 then 1 else 0

private def cMul (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

private def InL1 (a : ℕ → ℝ) : Prop :=
  Summable (fun n : ℕ => |a n| * R ^ n)

private noncomputable def l1Norm (a : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, |a n| * R ^ n

private lemma l1Norm_nonneg (a : ℕ → ℝ) : 0 ≤ l1Norm a :=
  tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n))

private lemma cMul_assoc (a b c : ℕ → ℝ) : cMul (cMul a b) c = cMul a (cMul b c) := by
  funext n
  unfold cMul
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hEq
    simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    have hj : j₁ = j₂ := hEq.1
    have hi : i₁ - j₁ = i₂ - j₂ := hEq.2
    have hi' : i₁ = i₂ := by omega
    subst hj; subst hi'; rfl
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨j + k, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have : n - j - (i - j) = n - i := by omega
    rw [this]
    ring

private lemma cMul_delta0_left (a : ℕ → ℝ) : cMul delta0 a = a := by
  funext n
  unfold cMul delta0
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

private lemma cMul_add_left (a b c : ℕ → ℝ) :
    cMul (fun n => a n + b n) c = fun n => cMul a c n + cMul b c n := by
  funext n
  unfold cMul
  simp [add_mul, Finset.sum_add_distrib]

private lemma inL1_delta0 : InL1 delta0 := by
  refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
  have hne : n ≠ 0 := by simpa using hn
  simp [delta0, hne]

private lemma l1Norm_delta0 : l1Norm delta0 = 1 := by
  unfold l1Norm
  rw [tsum_eq_single 0]
  · simp [delta0]
  · intro n hn; simp [delta0, hn]

private lemma inL1_add {a b : ℕ → ℝ} (ha : InL1 a) (hb : InL1 b) :
    InL1 (fun n => a n + b n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n))
    (fun n => ?_) (ha.add hb)
  have h := abs_add_le (a n) (b n)
  have hR : 0 ≤ R ^ n := pow_nonneg R_nonneg n
  nlinarith

private lemma l1Norm_add_le {a b : ℕ → ℝ} (ha : InL1 a) (hb : InL1 b) :
    l1Norm (fun n => a n + b n) ≤ l1Norm a + l1Norm b := by
  unfold l1Norm
  rw [← ha.tsum_add hb]
  refine (inL1_add ha hb).tsum_le_tsum (fun n => ?_) (ha.add hb)
  have h := abs_add_le (a n) (b n)
  have hR : 0 ≤ R ^ n := pow_nonneg R_nonneg n
  nlinarith

private lemma inL1_sub {a b : ℕ → ℝ} (ha : InL1 a) (hb : InL1 b) :
    InL1 (fun n => a n - b n) := by
  have hb' : InL1 (fun n => -b n) := by simpa [InL1] using hb
  simpa [sub_eq_add_neg] using inL1_add ha hb'

private lemma inL1_mul {a b : ℕ → ℝ} (ha : InL1 a) (hb : InL1 b) :
    InL1 (cMul a b) ∧ l1Norm (cMul a b) ≤ l1Norm a * l1Norm b := by
  let f : ℕ → ℝ := fun n => |a n| * R ^ n
  let g : ℕ → ℝ := fun n => |b n| * R ^ n
  have hf_nn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n)
  have hg_nn : ∀ n, 0 ≤ g n := fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n)
  have hf_sum : Summable f := ha
  have hg_sum : Summable g := hb
  have ha_norm : Summable (fun n : ℕ => ‖f n‖) :=
    hf_sum.congr (fun n => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn n)])
  have hb_norm : Summable (fun n : ℕ => ‖g n‖) :=
    hg_sum.congr (fun n => by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n)])
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    Summable.mul_of_nonneg hf_sum hg_sum hf_nn hg_nn
  have hsum_antidiag : Summable (fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) := by
    have h := summable_sum_mul_antidiagonal_of_summable_mul hprod
    refine h.congr (fun n => ?_)
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n
  have hterm_le : ∀ n : ℕ, |cMul a b n| * R ^ n ≤
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    intro n
    have h1 : |cMul a b n| ≤ ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)| := by
      unfold cMul
      calc
        |∑ k ∈ Finset.range (n + 1), a k * b (n - k)|
            ≤ ∑ k ∈ Finset.range (n + 1), |a k * b (n - k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)| :=
              Finset.sum_congr rfl (fun k _ => abs_mul _ _)
    calc
      |cMul a b n| * R ^ n
          ≤ (∑ k ∈ Finset.range (n + 1), |a k| * |b (n - k)|) * R ^ n :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg R_nonneg n)
      _ = ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hpow : R ^ k * R ^ (n - k) = R ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
            dsimp [f, g]
            calc
              |a k| * |b (n - k)| * R ^ n = |a k| * |b (n - k)| * (R ^ k * R ^ (n - k)) := by rw [hpow]
              _ = (|a k| * R ^ k) * (|b (n - k)| * R ^ (n - k)) := by ring
  have hin : InL1 (cMul a b) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n))
      hterm_le hsum_antidiag
  refine ⟨hin, ?_⟩
  have htsum_eq : ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
      l1Norm a * l1Norm b := by
    change ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) = (∑' n, f n) * (∑' n, g n)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm]
    refine tsum_congr (fun n => ?_)
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm
  rw [← htsum_eq]
  exact hin.tsum_le_tsum hterm_le hsum_antidiag

/-- Cauchy product evaluation at `z` with `|z| ≤ R`. -/
private lemma tsum_cMul_eval {a b : ℕ → ℝ} (ha : InL1 a) (hb : InL1 b) {z : ℝ} (hz : |z| ≤ R) :
    (∑' n : ℕ, a n * z ^ n) * (∑' n : ℕ, b n * z ^ n) = ∑' n : ℕ, cMul a b n * z ^ n := by
  have ha' : Summable (fun n => ‖a n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n) (abs_nonneg _)
  have hb' : Summable (fun n => ‖b n * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hb
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n) (abs_nonneg _)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb']
  refine tsum_congr (fun n => ?_)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a i * z ^ i) * (b j * z ^ j)) n,
    cMul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  calc
    a k * z ^ k * (b (n - k) * z ^ (n - k)) = a k * b (n - k) * (z ^ k * z ^ (n - k)) := by ring
    _ = a k * b (n - k) * z ^ n := by rw [hpow]

/-- Iterated Cauchy powers of `e`. -/
private def cPow (e : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => delta0
  | m + 1 => cMul (cPow e m) e

private lemma inL1_cPow {e : ℕ → ℝ} (he : InL1 e) (m : ℕ) :
    InL1 (cPow e m) ∧ l1Norm (cPow e m) ≤ (l1Norm e) ^ m := by
  induction m with
  | zero =>
    exact ⟨inL1_delta0, by rw [cPow, l1Norm_delta0, pow_zero]⟩
  | succ k ih =>
    obtain ⟨hin, hle⟩ := inL1_mul ih.1 he
    refine ⟨hin, ?_⟩
    rw [cPow, pow_succ]
    exact le_trans hle (mul_le_mul_of_nonneg_right ih.2 (l1Norm_nonneg e))

private noncomputable def neumannSeries (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * cPow e m n

/-- Neumann series inverse in `ℓ¹(R)`: if `‖e‖ < 1`, then `δ₀ + e` has an inverse `u ∈ ℓ¹(R)`. -/
private lemma exists_l1_inv_of_norm_lt_one {e : ℕ → ℝ} (he : InL1 e) (hlt : l1Norm e < 1) :
    ∃ u : ℕ → ℝ, InL1 u ∧ cMul (fun n => delta0 n + e n) u = delta0 := by
  have h2d : Summable (fun p : ℕ × ℕ => |cPow e p.1 p.2| * R ^ p.2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg p.2))]
    refine ⟨fun m => (inL1_cPow he m).1, ?_⟩
    exact Summable.of_nonneg_of_le (fun m => l1Norm_nonneg (cPow e m))
      (fun m => (inL1_cPow he m).2)
      (summable_geometric_of_lt_one (l1Norm_nonneg e) hlt)
  have hcol : ∀ n : ℕ, Summable (fun m : ℕ => |cPow e m n| * R ^ n) := fun n =>
    (h2d.comp_injective (fun m₁ m₂ (h : (m₁, n) = (m₂, n)) => (Prod.mk.inj h).1)).congr (fun _ => rfl)
  have hcol_abs : ∀ n : ℕ, Summable (fun m : ℕ => |cPow e m n|) := by
    intro n
    have hRpos : (0 : ℝ) < R ^ n := pow_pos R_pos n
    have h := (hcol n).mul_right (R ^ n)⁻¹
    refine h.congr (fun m => ?_)
    field_simp [hRpos.ne']
  have hcol_signed : ∀ n : ℕ, Summable (fun m : ℕ => (-1 : ℝ) ^ m * cPow e m n) := by
    intro n
    refine Summable.of_norm_bounded (hcol_abs n) (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hu_le : ∀ n : ℕ, |neumannSeries e n| * R ^ n ≤ ∑' m : ℕ, |cPow e m n| * R ^ n := by
    intro n
    have h1 : |neumannSeries e n| ≤ ∑' m : ℕ, |cPow e m n| := by
      unfold neumannSeries
      have hnorm : Summable (fun m : ℕ => ‖(-1 : ℝ) ^ m * cPow e m n‖) := by
        refine (hcol_abs n).congr (fun m => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc
        |∑' m : ℕ, (-1 : ℝ) ^ m * cPow e m n|
            = ‖∑' m : ℕ, (-1 : ℝ) ^ m * cPow e m n‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ m * cPow e m n‖ := norm_tsum_le_tsum_norm hnorm
        _ = ∑' m : ℕ, |cPow e m n| := tsum_congr (fun m => by
              rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
    calc
      |neumannSeries e n| * R ^ n ≤ (∑' m : ℕ, |cPow e m n|) * R ^ n :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg R_nonneg n)
      _ = ∑' m : ℕ, |cPow e m n| * R ^ n := (tsum_mul_right).symm
  have hsum_rows : Summable (fun n : ℕ => ∑' m : ℕ, |cPow e m n| * R ^ n) := by
    have hswap : Summable (fun p : ℕ × ℕ => |cPow e p.2 p.1| * R ^ p.1) :=
      (h2d.comp_injective (Prod.swap_injective (α := ℕ) (β := ℕ))).congr (fun _ => rfl)
    exact ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg p.1))).mp hswap).2
  have hu_inL1 : InL1 (neumannSeries e) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n))
      hu_le hsum_rows
  refine ⟨neumannSeries e, hu_inL1, ?_⟩
  funext n
  have hcomm : cMul e (neumannSeries e) n = ∑' m : ℕ, (-1 : ℝ) ^ m * cPow e (m + 1) n := by
    unfold cMul
    have hterm : ∀ k ∈ Finset.range (n + 1),
        e k * neumannSeries e (n - k) = ∑' m : ℕ, (-1 : ℝ) ^ m * (e k * cPow e m (n - k)) := by
      intro k _
      unfold neumannSeries
      rw [← tsum_mul_left]
      exact tsum_congr (fun m => by ring)
    rw [Finset.sum_congr rfl hterm]
    rw [← Summable.tsum_finsetSum (fun k _ => by
      have h := (hcol_signed (n - k)).mul_left (e k)
      exact h.congr (fun m => by ring))]
    refine tsum_congr (fun m => ?_)
    rw [← Finset.mul_sum]
    congr 1
    change ∑ k ∈ Finset.range (n + 1), e k * cPow e m (n - k) =
      ∑ k ∈ Finset.range (n + 1), cPow e m k * e (n - k)
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ h1 k₂ h2 hEq; simp only [Finset.mem_range] at h1 h2; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      have : n - (n - k) = k := by omega
      rw [this, mul_comm]
  rw [cMul_add_left, cMul_delta0_left]
  dsimp only
  rw [hcomm]
  unfold neumannSeries
  rw [(hcol_signed n).tsum_eq_zero_add]
  have hc0 : cPow e 0 n = delta0 n := rfl
  rw [pow_zero, one_mul, hc0]
  have hcancel : ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * cPow e (m + 1) n +
      ∑' m : ℕ, (-1 : ℝ) ^ m * cPow e (m + 1) n = 0 := by
    have hs1 : Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * cPow e (m + 1) n) :=
      (hcol_signed n).comp_injective Nat.succ_injective
    have hs2 : Summable (fun m : ℕ => (-1 : ℝ) ^ m * cPow e (m + 1) n) := by
      have := hs1.neg
      exact this.congr (fun m => by rw [pow_succ]; ring)
    rw [← hs1.tsum_add hs2]
    have hzero : ∀ m : ℕ, (-1 : ℝ) ^ (m + 1) * cPow e (m + 1) n +
        (-1 : ℝ) ^ m * cPow e (m + 1) n = 0 := fun m => by rw [pow_succ]; ring
    rw [tsum_congr hzero, tsum_zero]
  rw [add_assoc, hcancel, add_zero]

/-! ### Part 5: Explicit rational polynomial `T₆` and `‖Q ⋆ T₆ - δ₀‖_{ℓ¹(R)} < 1` -/

private def zMidNum : ℤ := 628751
private def zMidDen : ℤ := 10 ^ 6
private def scale6 : ℤ := 10 ^ 6
private noncomputable def zMid : ℝ := -(zMidNum : ℝ) / (zMidDen : ℝ)

private def pList40 : List ℕ := pList100.take 40
private def tNum : List ℤ := [126, -127, -97, -44, 252, -32, -89]

private noncomputable def tPoly (k : ℕ) : ℝ :=
  ((tNum.getD k 0 : ℤ) : ℝ) / 1000

private lemma tPoly_eq_zero {k : ℕ} (hk : 7 ≤ k) : tPoly k = 0 := by
  have hlen : tNum.length = 7 := rfl
  have hget : tNum.getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; exact hk)]
    rfl
  unfold tPoly
  rw [hget]
  simp

private lemma inL1_tPoly : InL1 tPoly := by
  refine summable_of_ne_finset_zero (s := Finset.range 7) (fun k hk => ?_)
  have : 7 ≤ k := by simpa using hk
  simp [tPoly_eq_zero this]

private lemma l1Norm_tPoly_le : l1Norm tPoly ≤ 1 / 3 := by
  unfold l1Norm
  rw [tsum_eq_sum (s := Finset.range 7) (fun k hk => by
    have : 7 ≤ k := by simpa using hk
    simp [tPoly_eq_zero this])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tPoly, tNum, R]
  norm_num

/-- O(N) scan computing all 39 `qHat` Horner intervals in a single pass. -/
private def qScanAux (coeffs : List ℕ) (zNum zDen S : ℤ) : List (ℤ × ℤ) :=
  coeffs.foldr (fun c acc =>
    let prev := acc.headD (0, 0)
    hornerStep c zNum zDen S prev :: acc) []

private lemma qScanAux_headD (coeffs : List ℕ) (zNum zDen S : ℤ) :
    (qScanAux coeffs zNum zDen S).headD (0, 0) = hornerBounds coeffs zNum zDen S := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    change hornerStep c zNum zDen S ((qScanAux cs zNum zDen S).headD (0, 0)) =
      hornerStep c zNum zDen S (hornerBounds cs zNum zDen S)
    rw [ih]

private lemma qScanAux_getD (coeffs : List ℕ) (zNum zDen S : ℤ) (n : ℕ) :
    (qScanAux coeffs zNum zDen S).getD n (0, 0) =
      if n < coeffs.length then hornerBounds (coeffs.drop n) zNum zDen S else (0, 0) := by
  induction coeffs generalizing n with
  | nil => simp [qScanAux]
  | cons c cs ih =>
    cases n with
    | zero =>
      simp only [List.length_cons, Nat.zero_lt_succ, ite_true, List.drop_zero]
      change hornerStep c zNum zDen S ((qScanAux cs zNum zDen S).headD (0, 0)) =
        hornerStep c zNum zDen S (hornerBounds cs zNum zDen S)
      rw [qScanAux_headD]
    | succ k =>
      change (qScanAux cs zNum zDen S).getD k (0, 0) = _
      rw [ih k]
      simp [List.drop_succ_cons]

private def qScan39 : List (ℤ × ℤ) :=
  qScanAux (pList40.drop 1) zMidNum zMidDen scale6

/-- Upper bound `rHi n / 10^6 ≥ (13/20)^n`. -/
private def rHi : ℕ → ℤ
  | 0 => 10 ^ 6
  | n + 1 => Int.ediv (13 * rHi n + 19) 20

private lemma rHi_sound (n : ℕ) : R ^ n ≤ (rHi n : ℝ) / (10 ^ 6 : ℝ) := by
  induction n with
  | zero => simp [rHi]; norm_num
  | succ k ih =>
    have hdiv := div_real_le_ediv_ceil (13 * rHi k) 20 (by omega)
    have h1 : 13 * rHi k + 20 - 1 = 13 * rHi k + 19 := by omega
    rw [h1] at hdiv
    have hceil : (13 * (rHi k : ℝ)) / 20 ≤ ((Int.ediv (13 * rHi k + 19) 20 : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    change R ^ (k + 1) ≤ ((Int.ediv (13 * rHi k + 19) 20 : ℤ) : ℝ) / (10 ^ 6 : ℝ)
    calc
      R ^ (k + 1) = (13 / 20 : ℝ) * R ^ k := by rw [pow_succ', R_eq]
      _ ≤ (13 / 20 : ℝ) * ((rHi k : ℝ) / (10 ^ 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((13 * (rHi k : ℝ)) / 20) / (10 ^ 6 : ℝ) := by ring
      _ ≤ ((Int.ediv (13 * rHi k + 19) 20 : ℤ) : ℝ) / (10 ^ 6 : ℝ) :=
            div_le_div_of_nonneg_right hceil (by positivity)

private def rHiList : ℕ → List ℤ
  | 0 => [10 ^ 6]
  | n + 1 =>
    let prev := rHiList n
    let last := prev.getLastD (10 ^ 6)
    prev ++ [Int.ediv (13 * last + 19) 20]

private lemma getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => simp [List.getLastD]

private lemma rHiList_len_last (m : ℕ) :
    (rHiList m).length = m + 1 ∧ (rHiList m).getLastD (10 ^ 6) = rHi m ∧
      ∀ n ≤ m, (rHiList m).getD n 0 = rHi n := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases ih with ⟨hlen, hlast, hget⟩
    have hlen' : (rHiList (k + 1)).length = k + 2 := by
      simp [rHiList, hlen]
    have hlast' : (rHiList (k + 1)).getLastD (10 ^ 6) = rHi (k + 1) := by
      change (rHiList k ++ [Int.ediv (13 * (rHiList k).getLastD (10 ^ 6) + 19) 20]).getLastD (10 ^ 6) = _
      rw [getLastD_append_singleton, hlast]
      rfl
    refine ⟨hlen', hlast', fun n hn => ?_⟩
    change (rHiList k ++ [Int.ediv (13 * (rHiList k).getLastD (10 ^ 6) + 19) 20]).getD n 0 = rHi n
    rw [List.getD_eq_getElem?_getD]
    by_cases hnk : n ≤ k
    · rw [List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact hget n hnk
    · have hne : n = k + 1 := by omega
      subst hne
      rw [List.getElem?_append_right (by omega), hlen, hlast]
      simp [rHi]

private def termProdBounds (n : ℕ) : ℤ × ℤ :=
  let init : ℤ × ℤ := if n = 0 then (-scale6 * 1000, -scale6 * 1000) else (0, 0)
  (List.range 7).foldl (fun acc k =>
    if k ≤ n then
      let q := qScan39.getD (n - k) (0, 0)
      let tk := tNum.getD k 0
      if 0 ≤ tk then (acc.1 + tk * q.1, acc.2 + tk * q.2)
      else (acc.1 + tk * q.2, acc.2 + tk * q.1)
    else acc) init

private def totalErrNum : ℤ :=
  let rs := rHiList 44
  (List.range 45).foldl (fun acc n =>
    let b := termProdBounds n
    let m := max (Int.natAbs b.1) (Int.natAbs b.2)
    acc + (m : ℤ) * rs.getD n 0) 0

set_option maxRecDepth 200000 in
private lemma totalErrNum_lt : totalErrNum * 5 < 10 ^ 15 := by
  decide

private noncomputable def qHat (n : ℕ) : ℝ :=
  if n < 39 then
    ∑ m ∈ Finset.range (39 - n), (p (n + 1 + m) : ℝ) * zMid ^ m
  else 0

private lemma qScan39_sound (n : ℕ) :
    ((qScan39.getD n (0, 0)).1 : ℝ) / (scale6 : ℝ) ≤ qHat n ∧
    qHat n ≤ ((qScan39.getD n (0, 0)).2 : ℝ) / (scale6 : ℝ) := by
  unfold qScan39 qHat
  rw [qScanAux_getD]
  have hlen : (pList40.drop 1).length = 39 := by decide
  rw [hlen]
  split_ifs with hn
  · have hdrop_eq : (pList40.drop 1).drop n = pList40.drop (n + 1) := by
      rw [List.drop_drop, add_comm]
    rw [hdrop_eq]
    have hlen40 : pList40.length = 40 := by decide
    have hdrop_len : (pList40.drop (n + 1)).length = 39 - n := by
      rw [List.length_drop, hlen40]; omega
    have hsum_eq : ∑ i ∈ Finset.range (pList40.drop (n + 1)).length,
        ((pList40.drop (n + 1)).getD i 0 : ℝ) * (-(zMidNum : ℝ) / (zMidDen : ℝ)) ^ i =
        ∑ m ∈ Finset.range (39 - n), (p (n + 1 + m) : ℝ) * zMid ^ m := by
      rw [hdrop_len]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hmlt : m < 39 - n := Finset.mem_range.mp hm
      have hidx : n + 1 + m < 40 := by omega
      have hget : (pList40.drop (n + 1)).getD m 0 = pList100.getD (n + 1 + m) 0 := by
        simp only [pList40, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take]
        rw [if_pos hidx]
      rw [hget, ← p_eq_pList100 (by omega)]
      rfl
    have hs := hornerBounds_sound (pList40.drop (n + 1)) zMidNum zMidDen scale6
      (by decide) (by decide) (by decide)
    rw [hsum_eq] at hs
    exact hs
  · simp

private lemma termProdBounds_sound (n : ℕ) :
    ((termProdBounds n).1 : ℝ) / ((scale6 : ℝ) * 1000) ≤ cMul qHat tPoly n - delta0 n ∧
    cMul qHat tPoly n - delta0 n ≤ ((termProdBounds n).2 : ℝ) / ((scale6 : ℝ) * 1000) := by
  let step : ℤ × ℤ → ℕ → ℤ × ℤ := fun acc k =>
    if k ≤ n then
      let q := qScan39.getD (n - k) (0, 0)
      let tk := tNum.getD k 0
      if 0 ≤ tk then (acc.1 + tk * q.1, acc.2 + tk * q.2)
      else (acc.1 + tk * q.2, acc.2 + tk * q.1)
    else acc
  let init : ℤ × ℤ := if n = 0 then (-scale6 * 1000, -scale6 * 1000) else (0, 0)
  have hinv : ∀ j : ℕ,
      (((List.range j).foldl step init).1 : ℝ) / ((scale6 : ℝ) * 1000) ≤
        (∑ k ∈ (Finset.range j).filter (fun k => k ≤ n), qHat (n - k) * tPoly k) - delta0 n ∧
      (∑ k ∈ (Finset.range j).filter (fun k => k ≤ n), qHat (n - k) * tPoly k) - delta0 n ≤
        (((List.range j).foldl step init).2 : ℝ) / ((scale6 : ℝ) * 1000) := by
    intro j
    induction j with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.filter_empty,
        Finset.sum_empty, zero_sub, init, delta0]
      split_ifs
      · constructor <;> (dsimp [scale6]; norm_num)
      · constructor <;> norm_num
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfilt : (Finset.range (k + 1)).filter (fun m => m ≤ n) =
          if k ≤ n then insert k ((Finset.range k).filter (fun m => m ≤ n))
          else (Finset.range k).filter (fun m => m ≤ n) := by
        split_ifs with hkn
        · ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
        · ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, Finset.sum_insert (by simp)]
        have hq := qScan39_sound (n - k)
        set q := qScan39.getD (n - k) (0, 0)
        set tk := tNum.getD k 0
        have hstep_eq : step ((List.range k).foldl step init) k =
            if 0 ≤ tk then (((List.range k).foldl step init).1 + tk * q.1,
              ((List.range k).foldl step init).2 + tk * q.2)
            else (((List.range k).foldl step init).1 + tk * q.2,
              ((List.range k).foldl step init).2 + tk * q.1) := by
          dsimp [step, q, tk]; rw [if_pos hkn]
        rw [hstep_eq]
        by_cases htk : 0 ≤ tk
        · rw [if_pos htk]
          have htkR : (0 : ℝ) ≤ (tk : ℝ) := by exact_mod_cast htk
          have hlo1 : (tk : ℝ) * ((q.1 : ℝ) / (scale6 : ℝ)) ≤ (tk : ℝ) * qHat (n - k) :=
            mul_le_mul_of_nonneg_left hq.1 htkR
          have hhi1 : (tk : ℝ) * qHat (n - k) ≤ (tk : ℝ) * ((q.2 : ℝ) / (scale6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hq.2 htkR
          have hlo2 : ((tk : ℝ) * (q.1 : ℝ)) / ((scale6 : ℝ) * 1000) ≤ qHat (n - k) * tPoly k := by
            have hd := div_le_div_of_nonneg_right hlo1 (by norm_num : (0 : ℝ) ≤ 1000)
            unfold tPoly
            change _ ≤ qHat (n - k) * ((tk : ℝ) / 1000)
            linarith [show (tk : ℝ) * ((q.1 : ℝ) / (scale6 : ℝ)) / 1000 =
              ((tk : ℝ) * (q.1 : ℝ)) / ((scale6 : ℝ) * 1000) by ring,
              show (tk : ℝ) * qHat (n - k) / 1000 = qHat (n - k) * ((tk : ℝ) / 1000) by ring]
          have hhi2 : qHat (n - k) * tPoly k ≤ ((tk : ℝ) * (q.2 : ℝ)) / ((scale6 : ℝ) * 1000) := by
            have hd := div_le_div_of_nonneg_right hhi1 (by norm_num : (0 : ℝ) ≤ 1000)
            unfold tPoly
            change qHat (n - k) * ((tk : ℝ) / 1000) ≤ _
            linarith [show (tk : ℝ) * ((q.2 : ℝ) / (scale6 : ℝ)) / 1000 =
              ((tk : ℝ) * (q.2 : ℝ)) / ((scale6 : ℝ) * 1000) by ring,
              show (tk : ℝ) * qHat (n - k) / 1000 = qHat (n - k) * ((tk : ℝ) / 1000) by ring]
          constructor
          · push_cast; rw [add_div]; linarith [ih.1]
          · push_cast; rw [add_div]; linarith [ih.2]
        · rw [if_neg htk]
          have htkR : (tk : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge htk
          have hlo1 : (tk : ℝ) * ((q.2 : ℝ) / (scale6 : ℝ)) ≤ (tk : ℝ) * qHat (n - k) :=
            mul_le_mul_of_nonpos_left hq.2 htkR
          have hhi1 : (tk : ℝ) * qHat (n - k) ≤ (tk : ℝ) * ((q.1 : ℝ) / (scale6 : ℝ)) :=
            mul_le_mul_of_nonpos_left hq.1 htkR
          have hlo2 : ((tk : ℝ) * (q.2 : ℝ)) / ((scale6 : ℝ) * 1000) ≤ qHat (n - k) * tPoly k := by
            have hd := div_le_div_of_nonneg_right hlo1 (by norm_num : (0 : ℝ) ≤ 1000)
            unfold tPoly
            change _ ≤ qHat (n - k) * ((tk : ℝ) / 1000)
            linarith [show (tk : ℝ) * ((q.2 : ℝ) / (scale6 : ℝ)) / 1000 =
              ((tk : ℝ) * (q.2 : ℝ)) / ((scale6 : ℝ) * 1000) by ring,
              show (tk : ℝ) * qHat (n - k) / 1000 = qHat (n - k) * ((tk : ℝ) / 1000) by ring]
          have hhi2 : qHat (n - k) * tPoly k ≤ ((tk : ℝ) * (q.1 : ℝ)) / ((scale6 : ℝ) * 1000) := by
            have hd := div_le_div_of_nonneg_right hhi1 (by norm_num : (0 : ℝ) ≤ 1000)
            unfold tPoly
            change qHat (n - k) * ((tk : ℝ) / 1000) ≤ _
            linarith [show (tk : ℝ) * ((q.1 : ℝ) / (scale6 : ℝ)) / 1000 =
              ((tk : ℝ) * (q.1 : ℝ)) / ((scale6 : ℝ) * 1000) by ring,
              show (tk : ℝ) * qHat (n - k) / 1000 = qHat (n - k) * ((tk : ℝ) / 1000) by ring]
          constructor
          · push_cast; rw [add_div]; linarith [ih.1]
          · push_cast; rw [add_div]; linarith [ih.2]
      · rw [if_neg hkn]
        have hstep_eq : step ((List.range k).foldl step init) k = (List.range k).foldl step init := by
          dsimp [step]; rw [if_neg hkn]
        rw [hstep_eq]
        exact ih
  have hcmul : cMul qHat tPoly n =
      ∑ k ∈ (Finset.range 7).filter (fun k => k ≤ n), qHat (n - k) * tPoly k := by
    unfold cMul
    have hswap : ∑ k ∈ Finset.range (n + 1), qHat k * tPoly (n - k) =
        ∑ k ∈ Finset.range (n + 1), qHat (n - k) * tPoly k := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro k₁ h1 k₂ h2 h; simp only [Finset.mem_range] at h1 h2; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk; simp only [Finset.mem_range] at hk
        have : n - (n - k) = k := by omega
        rw [this]
    rw [hswap]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k hk hnot
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range, not_and_or, not_lt, not_le] at hnot
      have h7k : 7 ≤ k := by omega
      simp [tPoly_eq_zero h7k]
  rw [hcmul]
  exact hinv 7

private lemma inL1_qHat : InL1 qHat := by
  refine summable_of_ne_finset_zero (s := Finset.range 39) (fun n hn => ?_)
  have : ¬ n < 39 := by simpa using hn
  simp [qHat, this]

private lemma l1Norm_qHat_mul_t_sub_le :
    l1Norm (fun n => cMul qHat tPoly n - delta0 n) ≤ 1 / 5 := by
  unfold l1Norm
  have hsupp : ∀ n ∉ Finset.range 45, |cMul qHat tPoly n - delta0 n| * R ^ n = 0 := by
    intro n hn
    have hn45 : 45 ≤ n := by simpa using hn
    have hd0 : delta0 n = 0 := by simp [delta0]; omega
    have hcm : cMul qHat tPoly n = 0 := by
      unfold cMul
      refine Finset.sum_eq_zero (fun k hk => ?_)
      by_cases hk39 : k < 39
      · have h7 : 7 ≤ n - k := by omega
        simp [tPoly_eq_zero h7]
      · simp [qHat, hk39]
    simp [hd0, hcm]
  rw [tsum_eq_sum hsupp]
  set rs := rHiList 44
  have hrs : ∀ n ≤ 44, rs.getD n 0 = rHi n := (rHiList_len_last 44).2.2
  have hfold : ∀ N : ℕ, N ≤ 45 →
      ∑ n ∈ Finset.range N, |cMul qHat tPoly n - delta0 n| * R ^ n ≤
      (((List.range N).foldl (fun acc n =>
        let b := termProdBounds n
        let m := max (Int.natAbs b.1) (Int.natAbs b.2)
        acc + (m : ℤ) * rs.getD n 0) 0 : ℤ) : ℝ) / (10 ^ 15 : ℝ) := by
    intro N hN
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      have hb := termProdBounds_sound k
      have habs : |cMul qHat tPoly k - delta0 k| ≤
          ((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) /
            ((scale6 : ℝ) * 1000) := by
        rw [abs_le]
        have hcast1 : ((Int.natAbs (termProdBounds k).1 : ℕ) : ℝ) = |((termProdBounds k).1 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have hcast2 : ((Int.natAbs (termProdBounds k).2 : ℕ) : ℝ) = |((termProdBounds k).2 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h1 : -((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) ≤
            ((termProdBounds k).1 : ℝ) := by
          have ha : -((Int.natAbs (termProdBounds k).1 : ℕ) : ℝ) ≤ ((termProdBounds k).1 : ℝ) := by
            rw [hcast1]; exact neg_abs_le _
          have hm : (Int.natAbs (termProdBounds k).1 : ℝ) ≤
              ((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) := by
            exact_mod_cast le_max_left _ _
          linarith
        have h2 : ((termProdBounds k).2 : ℝ) ≤
            ((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) := by
          have ha : ((termProdBounds k).2 : ℝ) ≤ ((Int.natAbs (termProdBounds k).2 : ℕ) : ℝ) := by
            rw [hcast2]; exact le_abs_self _
          have hm : (Int.natAbs (termProdBounds k).2 : ℝ) ≤
              ((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) := by
            exact_mod_cast le_max_right _ _
          linarith
        constructor
        · rw [← neg_div]
          exact le_trans (div_le_div_of_nonneg_right h1 (by dsimp [scale6]; positivity)) hb.1
        · exact le_trans hb.2 (div_le_div_of_nonneg_right h2 (by dsimp [scale6]; positivity))
      have hr : R ^ k ≤ (rs.getD k 0 : ℝ) / (10 ^ 6 : ℝ) := by
        rw [hrs k (by omega)]
        exact rHi_sound k
      have hterm : |cMul qHat tPoly k - delta0 k| * R ^ k ≤
          (((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) *
            (rs.getD k 0 : ℝ)) / (10 ^ 15 : ℝ) := by
        calc
          |cMul qHat tPoly k - delta0 k| * R ^ k
              ≤ (((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) /
                  ((scale6 : ℝ) * 1000)) * ((rs.getD k 0 : ℝ) / (10 ^ 6 : ℝ)) :=
                mul_le_mul habs hr (pow_nonneg R_nonneg k) (by dsimp [scale6]; positivity)
          _ = (((max (Int.natAbs (termProdBounds k).1) (Int.natAbs (termProdBounds k).2) : ℕ) : ℝ) *
                  (rs.getD k 0 : ℝ)) / (10 ^ 15 : ℝ) := by dsimp [scale6]; ring
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div]
      linarith [ih (by omega), hterm]
  have h45 : ∑ n ∈ Finset.range 45, |cMul qHat tPoly n - delta0 n| * R ^ n ≤
      (totalErrNum : ℝ) / (10 ^ 15 : ℝ) := hfold 45 le_rfl
  have hlt : (totalErrNum : ℝ) * 5 < (10 ^ 15 : ℝ) := by exact_mod_cast totalErrNum_lt
  have hle : (totalErrNum : ℝ) / (10 ^ 15 : ℝ) ≤ 1 / 5 := by linarith
  exact le_trans h45 hle

/-! ### Part 6: Factoring `P = (X - z₀) Q`, inverting `Q`, and concluding the ratio limits -/

private noncomputable def qSeq (z₀ : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, (p (n + 1 + m) : ℝ) * z₀ ^ m

private lemma qSeq_summable {z₀ : ℝ} (hz₀ : |z₀| ≤ 63 / 100) (n : ℕ) :
    Summable (fun m : ℕ => (p (n + 1 + m) : ℝ) * z₀ ^ m) := by
  have h1 : Summable (fun m : ℕ => (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (n + 1 + m)) :=
    (summable_p_mul_pow (by norm_num) (by norm_num)).comp_injective (add_right_injective (n + 1))
  have h2 : Summable (fun m : ℕ => (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m) := by
    have h := h1.mul_right ((63 / 100 : ℝ) ^ (n + 1))⁻¹
    refine h.congr (fun m => ?_)
    rw [pow_add]
    have hne : (63 / 100 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp [hne]
  refine Summable.of_norm_bounded h2 (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z₀) hz₀ m) (Nat.cast_nonneg _)

/-- Reindex helper: sum over `(n, m)` with `n + 1 + m ≥ N₀` bounded by `50 * ∑_{k ≥ N₀} p_k R^k`. -/
private lemma reindex_q_tail_summable (N₀ : ℕ) :
    Summable (fun j : ℕ × ℕ =>
      if N₀ ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0) ∧
    ∑' j : ℕ × ℕ,
      (if N₀ ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0) ≤
      50 * ∑' k : ℕ, (p (k + N₀) : ℝ) * R ^ (k + N₀) := by
  have hpR := summable_p_mul_pow (r := R) R_nonneg (by rw [R_eq]; norm_num)
  have hdiag : Summable (fun k : ℕ =>
      if N₀ ≤ k then ∑ m ∈ Finset.range k, (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by
      split_ifs
      · exact Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (pow_nonneg R_nonneg _))
      · exact le_rfl) (fun k => ?_) (hpR.mul_right 50)
    split_ifs
    · have hterm : ∀ m ∈ Finset.range k,
          (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m) =
          (p k : ℝ) * R ^ k * (1 / R) * ((63 / 65 : ℝ) ^ m) := by
        intro m hm
        have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
        have hmul_pow : (63 / 65 : ℝ) ^ m * R ^ m = (63 / 100 : ℝ) ^ m := by
          rw [← mul_pow, R_eq]; norm_num
        have hR1 : R ^ (k - 1 - m) * R * R ^ m = R ^ k := by
          rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
        have hRne : R ≠ 0 := R_pos.ne'
        calc
          (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m)
              = (p k : ℝ) * ((63 / 65 : ℝ) ^ m * R ^ m) * R ^ (k - 1 - m) := by rw [hmul_pow]
          _ = (p k : ℝ) * (R ^ (k - 1 - m) * R * R ^ m) * (1 / R) * (63 / 65 : ℝ) ^ m := by
                field_simp [hRne]
          _ = (p k : ℝ) * R ^ k * (1 / R) * (63 / 65 : ℝ) ^ m := by rw [hR1]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hgeo : ∑ m ∈ Finset.range k, (63 / 65 : ℝ) ^ m ≤ 65 / 2 := by
        have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 63 / 65) (by norm_num)).sum_le_tsum
          (Finset.range k) (fun _ _ => by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
        linarith
      have hRval : (1 / R : ℝ) * (65 / 2) = 50 := by rw [R_eq]; norm_num
      have hnn : 0 ≤ (p k : ℝ) * R ^ k * (1 / R) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k)) (one_div_nonneg.mpr R_nonneg)
      calc
        (p k : ℝ) * R ^ k * (1 / R) * ∑ m ∈ Finset.range k, (63 / 65 : ℝ) ^ m
            ≤ (p k : ℝ) * R ^ k * (1 / R) * (65 / 2) := mul_le_mul_of_nonneg_left hgeo hnn
        _ = (p k : ℝ) * R ^ k * 50 := by rw [mul_assoc, hRval]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k)) (by norm_num)
  let F : (Σ k : ℕ, Fin k) → ℝ := fun s =>
    if N₀ ≤ s.1 then (p s.1 : ℝ) * (63 / 100 : ℝ) ^ (s.2 : ℕ) * R ^ (s.1 - 1 - (s.2 : ℕ)) else 0
  have hF_nn : ∀ s, 0 ≤ F s := fun s => by
    dsimp [F]; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (pow_nonneg R_nonneg _)
    · exact le_rfl
  have hF_row : ∀ k : ℕ, ∑' (m : Fin k), F ⟨k, m⟩ =
      if N₀ ≤ k then ∑ m ∈ Finset.range k, (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m) else 0 := by
    intro k
    rw [tsum_fintype]
    dsimp [F]
    split_ifs
    · exact Fin.sum_univ_eq_sum_range
        (fun m => (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m)) k
    · simp
  have hF_sum : Summable F := by
    rw [summable_sigma_of_nonneg hF_nn]
    exact ⟨fun _ => Summable.of_finite, by simp_rw [hF_row]; exact hdiag⟩
  have hfin_heq : ∀ {a b : ℕ} (h : a = b) (m : ℕ) (ha : m < a) (hb : m < b),
      (⟨m, ha⟩ : Fin a) ≍ (⟨m, hb⟩ : Fin b) := by
    rintro a _ rfl m ha hb; rfl
  let e : ℕ × ℕ ≃ Σ k : ℕ, Fin k :=
    { toFun := fun j => ⟨j.1 + 1 + j.2, ⟨j.2, by omega⟩⟩
      invFun := fun s => (s.1 - 1 - (s.2 : ℕ), (s.2 : ℕ))
      left_inv := by rintro ⟨n, m⟩; ext; · dsimp; omega
                     · rfl
      right_inv := by
        rintro ⟨k, ⟨m, hm⟩⟩
        exact Sigma.ext (by dsimp; omega) (hfin_heq (by dsimp; omega) m _ hm) }
  have hcomp_eq : (fun j : ℕ × ℕ =>
      if N₀ ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0) =
      F ∘ e := by
    funext j
    dsimp [F, e]
    have : j.1 + 1 + j.2 - 1 - j.2 = j.1 := by omega
    rw [this]
  have hsum2d : Summable (F ∘ e) := hF_sum.comp_injective e.injective
  refine ⟨hcomp_eq ▸ hsum2d, ?_⟩
  rw [hcomp_eq]
  change ∑' j : ℕ × ℕ, F (e j) ≤ _
  rw [e.tsum_eq F, hF_sum.tsum_sigma]
  simp only [hF_row]
  have hbound_k : ∀ k : ℕ,
      (if N₀ ≤ k then ∑ m ∈ Finset.range k, (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m) else 0) ≤
      (if N₀ ≤ k then 50 * ((p k : ℝ) * R ^ k) else 0) := by
    intro k
    split_ifs
    · have hterm : ∀ m ∈ Finset.range k,
          (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m) =
          (p k : ℝ) * R ^ k * (1 / R) * ((63 / 65 : ℝ) ^ m) := by
        intro m hm
        have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
        have hmul_pow : (63 / 65 : ℝ) ^ m * R ^ m = (63 / 100 : ℝ) ^ m := by
          rw [← mul_pow, R_eq]; norm_num
        have hR1 : R ^ (k - 1 - m) * R * R ^ m = R ^ k := by
          rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
        have hRne : R ≠ 0 := R_pos.ne'
        calc
          (p k : ℝ) * (63 / 100 : ℝ) ^ m * R ^ (k - 1 - m)
              = (p k : ℝ) * ((63 / 65 : ℝ) ^ m * R ^ m) * R ^ (k - 1 - m) := by rw [hmul_pow]
          _ = (p k : ℝ) * (R ^ (k - 1 - m) * R * R ^ m) * (1 / R) * (63 / 65 : ℝ) ^ m := by
                field_simp [hRne]
          _ = (p k : ℝ) * R ^ k * (1 / R) * (63 / 65 : ℝ) ^ m := by rw [hR1]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hgeo : ∑ m ∈ Finset.range k, (63 / 65 : ℝ) ^ m ≤ 65 / 2 := by
        have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 63 / 65) (by norm_num)).sum_le_tsum
          (Finset.range k) (fun _ _ => by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
        linarith
      have hRval : (1 / R : ℝ) * (65 / 2) = 50 := by rw [R_eq]; norm_num
      have hnn : 0 ≤ (p k : ℝ) * R ^ k * (1 / R) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k)) (one_div_nonneg.mpr R_nonneg)
      calc
        (p k : ℝ) * R ^ k * (1 / R) * ∑ m ∈ Finset.range k, (63 / 65 : ℝ) ^ m
            ≤ (p k : ℝ) * R ^ k * (1 / R) * (65 / 2) := mul_le_mul_of_nonneg_left hgeo hnn
        _ = 50 * ((p k : ℝ) * R ^ k) := by rw [mul_assoc, hRval]; ring
    · exact le_rfl
  have hrhs_sum : Summable (fun k : ℕ => if N₀ ≤ k then 50 * ((p k : ℝ) * R ^ k) else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k)); exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k))])
      (hpR.mul_left 50)
  have hle1 := hdiag.tsum_le_tsum hbound_k hrhs_sum
  have hshift : ∑' k : ℕ, (if N₀ ≤ k then 50 * ((p k : ℝ) * R ^ k) else 0) =
      50 * ∑' k : ℕ, (p (k + N₀) : ℝ) * R ^ (k + N₀) := by
    rw [← hrhs_sum.sum_add_tsum_nat_add N₀]
    have hzero : ∑ k ∈ Finset.range N₀, (if N₀ ≤ k then 50 * ((p k : ℝ) * R ^ k) else 0) = 0 :=
      Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))
    rw [hzero, zero_add]
    have htail : ∀ k : ℕ, (if N₀ ≤ k + N₀ then 50 * ((p (k + N₀) : ℝ) * R ^ (k + N₀)) else 0) =
        50 * ((p (k + N₀) : ℝ) * R ^ (k + N₀)) := fun k => if_pos (by omega)
    simp only [htail, tsum_mul_left]
  linarith

private lemma qSeq_inL1 {z₀ : ℝ} (hz₀ : |z₀| ≤ 63 / 100) : InL1 (qSeq z₀) := by
  have h2d : Summable (fun j : ℕ × ℕ => (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1) := by
    simpa using (reindex_q_tail_summable 0).1
  have hrows : Summable (fun n : ℕ => ∑' m : ℕ, (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n) :=
    ((summable_prod_of_nonneg (fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (pow_nonneg R_nonneg j.1))).mp h2d).2
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg n))
    (fun n => ?_) hrows
  have h1 : |qSeq z₀ n| ≤ ∑' m : ℕ, (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m := by
    unfold qSeq
    have hs1 : Summable (fun m => ‖(p (n + 1 + m) : ℝ) * z₀ ^ m‖) := (qSeq_summable hz₀ n).norm
    have hs2 : Summable (fun m => (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m) :=
      qSeq_summable (z₀ := 63 / 100) (by norm_num) n
    calc
      |∑' m : ℕ, (p (n + 1 + m) : ℝ) * z₀ ^ m|
          = ‖∑' m : ℕ, (p (n + 1 + m) : ℝ) * z₀ ^ m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖(p (n + 1 + m) : ℝ) * z₀ ^ m‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' m : ℕ, (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m := by
            refine hs1.tsum_le_tsum (fun m => ?_) hs2
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z₀) hz₀ m) (Nat.cast_nonneg _)
  calc
    |qSeq z₀ n| * R ^ n
        ≤ (∑' m : ℕ, (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m) * R ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg R_nonneg n)
    _ = ∑' m : ℕ, (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n := (tsum_mul_right).symm

/-- Bound on `‖qSeq zMid - qHat‖_{ℓ¹(R)} ≤ 1 / 20`. -/
private lemma l1Norm_qSeq_zMid_sub_qHat :
    l1Norm (fun n => qSeq zMid n - qHat n) ≤ 1 / 20 := by
  have hzM_abs : |zMid| ≤ 63 / 100 := by dsimp [zMid, zMidNum, zMidDen]; norm_num
  obtain ⟨h2d, h2d_le⟩ := reindex_q_tail_summable 40
  have h2d_nn : ∀ j : ℕ × ℕ, 0 ≤
      (if 40 ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0) := by
    intro j
    split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (pow_nonneg R_nonneg j.1)
    · exact le_rfl
  have hrows : Summable (fun n : ℕ => ∑' m : ℕ,
      if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n else 0) :=
    ((summable_prod_of_nonneg h2d_nn).mp h2d).2
  have hrow_le : ∀ n : ℕ, |qSeq zMid n - qHat n| * R ^ n ≤
      ∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n else 0 := by
    intro n
    have hdiff : qSeq zMid n - qHat n =
        ∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0 := by
      unfold qSeq qHat
      split_ifs with hn
      · rw [← (qSeq_summable hzM_abs n).sum_add_tsum_nat_add (39 - n)]
        rw [add_sub_cancel_left]
        have hs1 : Summable (fun m : ℕ => if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0) := by
          refine Summable.of_norm_bounded (qSeq_summable (z₀ := 63 / 100) (by norm_num) n) (fun m => ?_)
          split_ifs
          · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzM_abs m) (Nat.cast_nonneg _)
          · simp; positivity
        rw [← hs1.sum_add_tsum_nat_add (39 - n)]
        have hzero : ∑ m ∈ Finset.range (39 - n),
            (if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0) = 0 :=
          Finset.sum_eq_zero (fun m hm => if_neg (by have := Finset.mem_range.mp hm; omega))
        rw [hzero, zero_add]
        refine tsum_congr (fun m => ?_)
        rw [if_pos (by omega)]
      · rw [sub_zero]
        refine tsum_congr (fun m => ?_)
        rw [if_pos (by omega)]
    rw [hdiff]
    have hs_abs : Summable (fun m : ℕ => ‖if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        (qSeq_summable (z₀ := 63 / 100) (by norm_num) n)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzM_abs m) (Nat.cast_nonneg _)
      · simp; positivity
    have hs_ub : Summable (fun m : ℕ => if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m else 0) :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by split_ifs <;> [exact le_rfl; positivity])
        (qSeq_summable (z₀ := 63 / 100) (by norm_num) n)
    have hle1 : |∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0| ≤
        ∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m else 0 := by
      calc
        |∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0|
            = ‖∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0‖ :=
              norm_tsum_le_tsum_norm hs_abs
        _ ≤ ∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m else 0 := by
              refine hs_abs.tsum_le_tsum (fun m => ?_) hs_ub
              split_ifs
              · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzM_abs m) (Nat.cast_nonneg _)
              · simp
    calc
      |∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * zMid ^ m else 0| * R ^ n
          ≤ (∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m else 0) * R ^ n :=
            mul_le_mul_of_nonneg_right hle1 (pow_nonneg R_nonneg n)
      _ = ∑' m : ℕ, (if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m else 0) * R ^ n :=
            (tsum_mul_right).symm
      _ = ∑' m : ℕ, if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n else 0 :=
            tsum_congr (fun m => by split_ifs <;> ring)
  have hin : InL1 (fun n => qSeq zMid n - qHat n) := inL1_sub (qSeq_inL1 hzM_abs) inL1_qHat
  have htsum_eq : ∑' n : ℕ, ∑' m : ℕ,
      (if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n else 0) =
      ∑' j : ℕ × ℕ, if 40 ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0 :=
    (h2d.tsum_prod).symm
  have h40 := tail_40_at_65_le
  have hR40 : ∑' k : ℕ, (p (k + 40) : ℝ) * R ^ (k + 40) ≤ 1 / 1000 := by
    have : R = 65 / 100 := by rw [R_eq]; norm_num
    rw [this]; exact h40
  calc
    l1Norm (fun n => qSeq zMid n - qHat n)
        ≤ ∑' n : ℕ, ∑' m : ℕ,
            (if 40 ≤ n + 1 + m then (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ m * R ^ n else 0) :=
          hin.tsum_le_tsum hrow_le hrows
    _ = ∑' j : ℕ × ℕ, if 40 ≤ j.1 + 1 + j.2 then (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ j.2 * R ^ j.1 else 0 :=
          htsum_eq
    _ ≤ 50 * ∑' k : ℕ, (p (k + 40) : ℝ) * R ^ (k + 40) := h2d_le
    _ ≤ 1 / 20 := by linarith

/-- Bound on `‖qSeq z₀ - qSeq zMid‖_{ℓ¹(R)} ≤ 1` when `z₀ ∈ [zLo, zHi]`. -/
private lemma l1Norm_qSeq_sub_zMid {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc zLo zHi) :
    l1Norm (fun n => qSeq z₀ n - qSeq zMid n) ≤ 1 := by
  have hz0_abs : |z₀| ≤ 63 / 100 := by
    have h1 := hz₀.1; have h2 := hz₀.2
    dsimp [zLo, zHi, zLoNum, zHiNum, zDen15] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hzM_abs : |zMid| ≤ 63 / 100 := by dsimp [zMid, zMidNum, zMidDen]; norm_num
  have hdz : |z₀ - zMid| ≤ 4 / (10 ^ 8 : ℝ) := by
    have h1 := hz₀.1; have h2 := hz₀.2
    dsimp [zLo, zHi, zLoNum, zHiNum, zDen15, zMid, zMidNum, zMidDen] at h1 h2 ⊢
    rw [abs_le]; constructor <;> linarith
  have hpow_diff : ∀ m : ℕ, |z₀ ^ m - zMid ^ m| ≤ (m : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hident : z₀ ^ (k + 1) - zMid ^ (k + 1) =
          z₀ * (z₀ ^ k - zMid ^ k) + (z₀ - zMid) * zMid ^ k := by ring
      rw [hident]
      have h1 := abs_add_le (z₀ * (z₀ ^ k - zMid ^ k)) ((z₀ - zMid) * zMid ^ k)
      rw [abs_mul, abs_mul, abs_pow] at h1
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        have hstep1 : |z₀| * |z₀ ^ (j + 1) - zMid ^ (j + 1)| ≤
            (63 / 100 : ℝ) * (((j + 1 : ℕ) : ℝ) * (63 / 100 : ℝ) ^ j * |z₀ - zMid|) :=
          mul_le_mul hz0_abs ih (abs_nonneg _) (by norm_num)
        have hstep2 : |z₀ - zMid| * |zMid| ^ (j + 1) ≤
            |z₀ - zMid| * (63 / 100 : ℝ) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzM_abs _) (abs_nonneg _)
        have hpow : (63 / 100 : ℝ) * (63 / 100 : ℝ) ^ j = (63 / 100 : ℝ) ^ (j + 1) := by
          rw [pow_succ']
        have hstep1' : |z₀| * |z₀ ^ (j + 1) - zMid ^ (j + 1)| ≤
            ((j : ℝ) + 1) * (63 / 100 : ℝ) ^ (j + 1) * |z₀ - zMid| := by
          calc
            |z₀| * |z₀ ^ (j + 1) - zMid ^ (j + 1)|
                ≤ (63 / 100 : ℝ) * (((j + 1 : ℕ) : ℝ) * (63 / 100 : ℝ) ^ j * |z₀ - zMid|) := hstep1
            _ = ((j : ℝ) + 1) * ((63 / 100 : ℝ) * (63 / 100 : ℝ) ^ j) * |z₀ - zMid| := by
                  push_cast; ring
            _ = ((j : ℝ) + 1) * (63 / 100 : ℝ) ^ (j + 1) * |z₀ - zMid| := by rw [hpow]
        push_cast
        linarith [h1, hstep1', hstep2]
  have hpR := summable_p_mul_pow (r := R) R_nonneg (by rw [R_eq]; norm_num)
  have hgeo_deriv : ∀ k : ℕ,
      ∑ m ∈ Finset.range k, (m : ℝ) * (63 / 65 : ℝ) ^ (m - 1) ≤ (65 / 2 : ℝ) ^ 2 := by
    intro k
    set ρ : ℝ := 63 / 65
    have htel : ∀ N : ℕ,
        (1 - ρ) * ∑ m ∈ Finset.range (N + 1), (m : ℝ) * ρ ^ (m - 1) =
        (∑ m ∈ Finset.range N, ρ ^ m) - (N : ℝ) * ρ ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ s ihs =>
        rw [Finset.sum_range_succ, mul_add, ihs, Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel]
        push_cast
        rw [pow_succ]
        ring
    have hmul : (1 - ρ) * ∑ m ∈ Finset.range k, (m : ℝ) * ρ ^ (m - 1) ≤
        ∑ m ∈ Finset.range k, ρ ^ m := by
      cases k with
      | zero => simp
      | succ r =>
        rw [htel r, Finset.sum_range_succ]
        have hnn1 : 0 ≤ (r : ℝ) * ρ ^ r := by dsimp [ρ]; positivity
        have hnn2 : 0 ≤ ρ ^ r := by dsimp [ρ]; positivity
        linarith
    have hgeo1 : ∑ m ∈ Finset.range k, ρ ^ m ≤ 1 / (1 - ρ) := by
      rw [one_div, ← tsum_geometric_of_lt_one (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num)]
      exact (summable_geometric_of_lt_one (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num)).sum_le_tsum
        _ (fun _ _ => by dsimp [ρ]; positivity)
    have hpos : (0 : ℝ) < 1 - ρ := by dsimp [ρ]; norm_num
    have hfin : ∑ m ∈ Finset.range k, (m : ℝ) * ρ ^ (m - 1) ≤ 1 / (1 - ρ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hpos 2)]
      have h2 : (1 - ρ) * ∑ m ∈ Finset.range k, ρ ^ m ≤ 1 := (le_div_iff₀' hpos).mp hgeo1
      have := mul_le_mul_of_nonneg_left hmul hpos.le
      nlinarith
    have hval : 1 / (1 - ρ) ^ 2 = (65 / 2 : ℝ) ^ 2 := by dsimp [ρ]; norm_num
    linarith
  have hdiag_le : ∀ k : ℕ,
      ∑ m ∈ Finset.range k,
        (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m) ≤
      (p k : ℝ) * R ^ k * (|z₀ - zMid| * 2500) := by
    intro k
    have hterm : ∀ m ∈ Finset.range k,
        (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m) ≤
        (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) * ((m : ℝ) * (63 / 65 : ℝ) ^ (m - 1)) := by
      intro m hm
      cases m with
      | zero => simp
      | succ j =>
        have hjk : j + 2 ≤ k := Finset.mem_range.mp hm
        have hmul_pow : (63 / 65 : ℝ) ^ j * R ^ j = (63 / 100 : ℝ) ^ j := by
          rw [← mul_pow, R_eq]; norm_num
        have hR2 : R ^ (k - 1 - (j + 1)) * R ^ 2 * R ^ j = R ^ k := by
          rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
        have hRne : R ≠ 0 := R_pos.ne'
        simp only [Nat.add_sub_cancel]
        refine le_of_eq ?_
        calc
          ((j + 1 : ℕ) : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ j * |z₀ - zMid| * R ^ (k - 1 - (j + 1))
              = ((j + 1 : ℕ) : ℝ) * (p k : ℝ) * ((63 / 65 : ℝ) ^ j * R ^ j) * |z₀ - zMid| *
                  R ^ (k - 1 - (j + 1)) := by rw [hmul_pow]
          _ = (p k : ℝ) * (R ^ (k - 1 - (j + 1)) * R ^ 2 * R ^ j) * |z₀ - zMid| * (1 / R ^ 2) *
                (((j + 1 : ℕ) : ℝ) * (63 / 65 : ℝ) ^ j) := by
                  field_simp [hRne]
          _ = (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) *
                (((j + 1 : ℕ) : ℝ) * (63 / 65 : ℝ) ^ j) := by rw [hR2]
    have hconst : (1 / R ^ 2 : ℝ) * (65 / 2 : ℝ) ^ 2 = 2500 := by rw [R_eq]; norm_num
    calc
      ∑ m ∈ Finset.range k,
          (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m)
          ≤ ∑ m ∈ Finset.range k,
              (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) * ((m : ℝ) * (63 / 65 : ℝ) ^ (m - 1)) :=
            Finset.sum_le_sum hterm
      _ = (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) *
            ∑ m ∈ Finset.range k, (m : ℝ) * (63 / 65 : ℝ) ^ (m - 1) := by rw [← Finset.mul_sum]
      _ ≤ (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) * (65 / 2 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (hgeo_deriv k)
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k)) (abs_nonneg _))
                (by positivity))
      _ = (p k : ℝ) * R ^ k * (|z₀ - zMid| * 2500) := by
            calc
              (p k : ℝ) * R ^ k * |z₀ - zMid| * (1 / R ^ 2) * (65 / 2 : ℝ) ^ 2
                  = (p k : ℝ) * R ^ k * (|z₀ - zMid| * ((1 / R ^ 2) * (65 / 2 : ℝ) ^ 2)) := by ring
              _ = (p k : ℝ) * R ^ k * (|z₀ - zMid| * 2500) := by rw [hconst]
  have hdiag : Summable (fun k : ℕ =>
      ∑ m ∈ Finset.range k,
        (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m)) :=
    Summable.of_nonneg_of_le
      (fun _ => Finset.sum_nonneg (fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by positivity)) (abs_nonneg _)) (pow_nonneg R_nonneg _)))
      hdiag_le (hpR.mul_right (|z₀ - zMid| * 2500))
  let F : (Σ k : ℕ, Fin k) → ℝ := fun s =>
    ((s.2 : ℕ) : ℝ) * (p s.1 : ℝ) * (63 / 100 : ℝ) ^ ((s.2 : ℕ) - 1) * |z₀ - zMid| *
      R ^ (s.1 - 1 - (s.2 : ℕ))
  have hF_nn : ∀ s, 0 ≤ F s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)) (abs_nonneg _)) (pow_nonneg R_nonneg _)
  have hF_row : ∀ k : ℕ, ∑' (m : Fin k), F ⟨k, m⟩ =
      ∑ m ∈ Finset.range k,
        (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m) := by
    intro k
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun m =>
      (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m)) k
  have hF_sum : Summable F := by
    rw [summable_sigma_of_nonneg hF_nn]
    exact ⟨fun _ => Summable.of_finite, by simp_rw [hF_row]; exact hdiag⟩
  have hfin_heq : ∀ {a b : ℕ} (h : a = b) (m : ℕ) (ha : m < a) (hb : m < b),
      (⟨m, ha⟩ : Fin a) ≍ (⟨m, hb⟩ : Fin b) := by
    rintro a _ rfl m ha hb; rfl
  let e : ℕ × ℕ ≃ Σ k : ℕ, Fin k :=
    { toFun := fun j => ⟨j.1 + 1 + j.2, ⟨j.2, by omega⟩⟩
      invFun := fun s => (s.1 - 1 - (s.2 : ℕ), (s.2 : ℕ))
      left_inv := by rintro ⟨n, m⟩; ext; · dsimp; omega
                     · rfl
      right_inv := by
        rintro ⟨k, ⟨m, hm⟩⟩
        exact Sigma.ext (by dsimp; omega) (hfin_heq (by dsimp; omega) m _ hm) }
  have h2d_eq : (fun j : ℕ × ℕ =>
      (j.2 : ℝ) * (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ (j.2 - 1) * |z₀ - zMid| * R ^ j.1) =
      F ∘ e := by
    funext j; dsimp [F, e]
    have : j.1 + 1 + j.2 - 1 - j.2 = j.1 := by omega
    rw [this]
  have h2d : Summable (fun j : ℕ × ℕ =>
      (j.2 : ℝ) * (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ (j.2 - 1) * |z₀ - zMid| * R ^ j.1) :=
    h2d_eq ▸ hF_sum.comp_injective e.injective
  have h2d_nn : ∀ j : ℕ × ℕ, 0 ≤
      (j.2 : ℝ) * (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ (j.2 - 1) * |z₀ - zMid| * R ^ j.1 :=
    fun j => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by positivity)) (abs_nonneg _)) (pow_nonneg R_nonneg _)
  have hrows := ((summable_prod_of_nonneg h2d_nn).mp h2d)
  have hrow_le : ∀ n : ℕ, |qSeq z₀ n - qSeq zMid n| * R ^ n ≤
      ∑' m : ℕ, (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ n := by
    intro n
    have hdiff : qSeq z₀ n - qSeq zMid n =
        ∑' m : ℕ, (p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m) := by
      unfold qSeq
      rw [← (qSeq_summable hz0_abs n).tsum_sub (qSeq_summable hzM_abs n)]
      exact tsum_congr (fun m => by ring)
    rw [hdiff]
    have hcol_m : Summable (fun m : ℕ =>
        (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid|) := by
      have h := (hrows.1 n).mul_right (R ^ n)⁻¹
      refine h.congr (fun m => ?_)
      have hRne : R ^ n ≠ 0 := (pow_pos R_pos n).ne'
      field_simp [hRne]
    have hs_abs : Summable (fun m : ℕ => ‖(p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hcol_m
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        (p (n + 1 + m) : ℝ) * |z₀ ^ m - zMid ^ m|
            ≤ (p (n + 1 + m) : ℝ) * ((m : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid|) :=
              mul_le_mul_of_nonneg_left (hpow_diff m) (Nat.cast_nonneg _)
        _ = (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| := by ring
    have hle1 : |∑' m : ℕ, (p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)| ≤
        ∑' m : ℕ, (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| := by
      calc
        |∑' m : ℕ, (p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)|
            = ‖∑' m : ℕ, (p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖(p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)‖ := norm_tsum_le_tsum_norm hs_abs
        _ ≤ ∑' m : ℕ, (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| := by
              refine hs_abs.tsum_le_tsum (fun m => ?_) hcol_m
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              calc
                (p (n + 1 + m) : ℝ) * |z₀ ^ m - zMid ^ m|
                    ≤ (p (n + 1 + m) : ℝ) * ((m : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid|) :=
                      mul_le_mul_of_nonneg_left (hpow_diff m) (Nat.cast_nonneg _)
                _ = (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| := by ring
    calc
      |∑' m : ℕ, (p (n + 1 + m) : ℝ) * (z₀ ^ m - zMid ^ m)| * R ^ n
          ≤ (∑' m : ℕ, (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid|) * R ^ n :=
            mul_le_mul_of_nonneg_right hle1 (pow_nonneg R_nonneg n)
      _ = ∑' m : ℕ, (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ n :=
            (tsum_mul_right).symm
  have hin : InL1 (fun n => qSeq z₀ n - qSeq zMid n) :=
    inL1_sub (qSeq_inL1 hz0_abs) (qSeq_inL1 hzM_abs)
  have hfull : ∑' k : ℕ, (p k : ℝ) * R ^ k ≤ 9000 := by
    have : R = 65 / 100 := by rw [R_eq]; norm_num
    rw [this]; exact full_sum_at_65_le
  have hfull_nn : 0 ≤ ∑' k : ℕ, (p k : ℝ) * R ^ k :=
    tsum_nonneg (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg R_nonneg k))
  calc
    l1Norm (fun n => qSeq z₀ n - qSeq zMid n)
        ≤ ∑' n : ℕ, ∑' m : ℕ,
            (m : ℝ) * (p (n + 1 + m) : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ n :=
          hin.tsum_le_tsum hrow_le hrows.2
    _ = ∑' j : ℕ × ℕ,
          (j.2 : ℝ) * (p (j.1 + 1 + j.2) : ℝ) * (63 / 100 : ℝ) ^ (j.2 - 1) * |z₀ - zMid| * R ^ j.1 :=
          (h2d.tsum_prod).symm
    _ = ∑' k : ℕ, ∑' (m : Fin k), F ⟨k, m⟩ := by
          rw [h2d_eq]
          change ∑' j : ℕ × ℕ, F (e j) = _
          rw [e.tsum_eq F, hF_sum.tsum_sigma]
    _ = ∑' k : ℕ, ∑ m ∈ Finset.range k,
          (m : ℝ) * (p k : ℝ) * (63 / 100 : ℝ) ^ (m - 1) * |z₀ - zMid| * R ^ (k - 1 - m) := by
          simp only [hF_row]
    _ ≤ ∑' k : ℕ, (p k : ℝ) * R ^ k * (|z₀ - zMid| * 2500) :=
          hdiag.tsum_le_tsum hdiag_le (hpR.mul_right _)
    _ = (∑' k : ℕ, (p k : ℝ) * R ^ k) * (|z₀ - zMid| * 2500) := tsum_mul_right
    _ ≤ 9000 * ((4 / (10 ^ 8 : ℝ)) * 2500) := by
          have h1 : |z₀ - zMid| * 2500 ≤ (4 / (10 ^ 8 : ℝ)) * 2500 := by linarith
          exact mul_le_mul hfull h1 (mul_nonneg (abs_nonneg _) (by norm_num)) (by norm_num)
    _ ≤ 1 := by norm_num

/-- Existence of an `ℓ¹(R)` inverse `h` for `qSeq z₀` when `z₀ ∈ [zLo, zHi]`. -/
private lemma exists_qSeq_inv {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc zLo zHi) :
    ∃ h : ℕ → ℝ, InL1 h ∧ cMul (qSeq z₀) h = delta0 := by
  have hz0_abs : |z₀| ≤ 63 / 100 := by
    have h1 := hz₀.1; have h2 := hz₀.2
    dsimp [zLo, zHi, zLoNum, zHiNum, zDen15] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hzM_abs : |zMid| ≤ 63 / 100 := by dsimp [zMid, zMidNum, zMidDen]; norm_num
  set e : ℕ → ℝ := fun n => cMul (qSeq z₀) tPoly n - delta0 n
  have he_inL1 : InL1 e := inL1_sub (inL1_mul (qSeq_inL1 hz0_abs) inL1_tPoly).1 inL1_delta0
  set d1 : ℕ → ℝ := fun n => qSeq z₀ n - qSeq zMid n
  set d2 : ℕ → ℝ := fun n => qSeq zMid n - qHat n
  have hd1_inL1 : InL1 d1 := inL1_sub (qSeq_inL1 hz0_abs) (qSeq_inL1 hzM_abs)
  have hd2_inL1 : InL1 d2 := inL1_sub (qSeq_inL1 hzM_abs) inL1_qHat
  have hdecomp : e = fun n =>
      (cMul qHat tPoly n - delta0 n) + (cMul d1 tPoly n + cMul d2 tPoly n) := by
    funext n
    have hqeq : qSeq z₀ = fun k => qHat k + (d1 k + d2 k) := by
      funext k; dsimp [d1, d2]; ring
    dsimp [e]
    rw [hqeq, cMul_add_left, cMul_add_left]
    ring
  have h1 := l1Norm_qHat_mul_t_sub_le
  have h2 := (inL1_mul hd1_inL1 inL1_tPoly).2
  have h3 := (inL1_mul hd2_inL1 inL1_tPoly).2
  have h2' : l1Norm (cMul d1 tPoly) ≤ 1 / 3 := by
    calc
      l1Norm (cMul d1 tPoly) ≤ l1Norm d1 * l1Norm tPoly := h2
      _ ≤ 1 * (1 / 3) := mul_le_mul (l1Norm_qSeq_sub_zMid hz₀) l1Norm_tPoly_le
            (l1Norm_nonneg _) (by norm_num)
      _ = 1 / 3 := by ring
  have h3' : l1Norm (cMul d2 tPoly) ≤ 1 / 60 := by
    calc
      l1Norm (cMul d2 tPoly) ≤ l1Norm d2 * l1Norm tPoly := h3
      _ ≤ (1 / 20) * (1 / 3) := mul_le_mul l1Norm_qSeq_zMid_sub_qHat l1Norm_tPoly_le
            (l1Norm_nonneg _) (by norm_num)
      _ = 1 / 60 := by ring
  have he_lt : l1Norm e < 1 := by
    rw [hdecomp]
    have ha1 : InL1 (fun n => cMul qHat tPoly n - delta0 n) :=
      inL1_sub (inL1_mul inL1_qHat inL1_tPoly).1 inL1_delta0
    have ha2 : InL1 (cMul d1 tPoly) := (inL1_mul hd1_inL1 inL1_tPoly).1
    have ha3 : InL1 (cMul d2 tPoly) := (inL1_mul hd2_inL1 inL1_tPoly).1
    have hle1 := l1Norm_add_le ha1 (inL1_add ha2 ha3)
    have hle2 := l1Norm_add_le ha2 ha3
    linarith
  obtain ⟨u, hu_inL1, hu_inv⟩ := exists_l1_inv_of_norm_lt_one he_inL1 he_lt
  refine ⟨cMul tPoly u, (inL1_mul inL1_tPoly hu_inL1).1, ?_⟩
  rw [← cMul_assoc]
  have hqt : cMul (qSeq z₀) tPoly = fun n => delta0 n + e n := by
    funext n; dsimp [e]; ring
  rw [hqt, hu_inv]

/-- Algebraic factorization: `(X - z₀) ⋆ qSeq z₀ = p` when `Pfn z₀ = 0`. -/
private lemma lin_cMul_qSeq {z₀ : ℝ} (hz₀ : |z₀| ≤ 63 / 100) (hroot : Pfn z₀ = 0) :
    cMul (fun n => if n = 0 then -z₀ else if n = 1 then 1 else 0) (qSeq z₀) =
      fun n => (p n : ℝ) := by
  funext n
  cases n with
  | zero =>
    change ∑ k ∈ Finset.range 1,
      (if k = 0 then -z₀ else if k = 1 then 1 else 0) * qSeq z₀ (0 - k) = (p 0 : ℝ)
    rw [Finset.sum_range_one]
    simp only [↓reduceIte, Nat.sub_zero]
    unfold qSeq
    have hsum := Pfn_summable (le_trans hz₀ (by norm_num))
    have h0 := hsum.tsum_eq_zero_add
    unfold Pfn at hroot
    rw [h0, pow_zero, mul_one] at hroot
    have hshift : z₀ * ∑' m : ℕ, (p (0 + 1 + m) : ℝ) * z₀ ^ m =
        ∑' m : ℕ, (p (m + 1) : ℝ) * z₀ ^ (m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      have hm : 0 + 1 + m = m + 1 := by omega
      rw [hm, pow_succ]; ring
    linarith [hroot, hshift]
  | succ k =>
    unfold cMul
    have hsplit : ∑ i ∈ Finset.range (k + 2),
        (if i = 0 then -z₀ else if i = 1 then 1 else 0) * qSeq z₀ (k + 1 - i) =
        (-z₀) * qSeq z₀ (k + 1) + 1 * qSeq z₀ k := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range k,
          (if x + 1 + 1 = 0 then -z₀ else if x + 1 + 1 = 1 then 1 else 0) *
            qSeq z₀ (k + 1 - (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp)
      rw [hrest, zero_add]
      simp only [↓reduceIte, Nat.sub_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      ring
    rw [hsplit]
    unfold qSeq
    have h0 := (qSeq_summable hz₀ k).tsum_eq_zero_add
    rw [h0, pow_zero, mul_one, add_zero]
    have hshift : z₀ * ∑' m : ℕ, (p (k + 1 + 1 + m) : ℝ) * z₀ ^ m =
        ∑' m : ℕ, (p (k + 1 + (m + 1)) : ℝ) * z₀ ^ (m + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      have hm : k + 1 + 1 + m = k + 1 + (m + 1) := by omega
      rw [hm, pow_succ]; ring
    linarith [hshift]

/-- Uniqueness of right inverse in `cMul` when `a 0 ≠ 0`. -/
private lemma cMul_right_inv_unique {a x y : ℕ → ℝ} (ha0 : a 0 ≠ 0)
    (hx : cMul a x = delta0) (hy : cMul a y = delta0) : x = y := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq : cMul a x n = cMul a y n := by rw [hx, hy]
    unfold cMul at heq
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    simp only [Nat.sub_zero] at heq
    have hrest : ∑ k ∈ Finset.range n, a (k + 1) * x (n - (k + 1)) =
        ∑ k ∈ Finset.range n, a (k + 1) * y (n - (k + 1)) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlt : n - (k + 1) < n := by
        have := Finset.mem_range.mp hk; omega
      rw [ih (n - (k + 1)) hlt]
    rw [hrest] at heq
    have hmul : a 0 * x n = a 0 * y n := by linarith
    exact mul_left_cancel₀ ha0 hmul

end OMAOeisA225129Ratio

theorem OMA.solution : type_of% @OMA.S_oeis_a225129_ratio.main := by
  open OMAOeisA225129Ratio Filter Topology in
  dsimp only
  set p := Nat.nth (fun k : ℕ => k.Prime ∧ k % 4 = 1)
  set f : PowerSeries ℚ := PowerSeries.mk (fun i => (p i : ℚ))
  set b : ℕ → ℚ := fun n => PowerSeries.coeff n f⁻¹
  set B : ℕ → ℝ := fun n => (5 : ℝ) ^ (n + 1) * (b n : ℝ)
  have hp_eq : p = OMAOeisA225129Ratio.p := rfl
  obtain ⟨z₀, hz₀_mem, hroot⟩ := exists_root_z0
  have hz₀_lo : zLo ≤ z₀ := hz₀_mem.1
  have hz₀_hi : z₀ ≤ zHi := hz₀_mem.2
  have hz₀_neg : z₀ < 0 := by
    have : zHi < 0 := by dsimp [zHi, zHiNum, zDen15]; norm_num
    linarith
  have hz₀_ne0 : z₀ ≠ 0 := hz₀_neg.ne
  have hz₀_abs : |z₀| ≤ 63 / 100 := by
    dsimp [zLo, zHi, zLoNum, zHiNum, zDen15] at hz₀_lo hz₀_hi
    rw [abs_le]; constructor <;> linarith
  have hz₀_leR : |z₀| ≤ R := le_trans hz₀_abs (by rw [R_eq]; norm_num)
  set L : ℝ := z₀⁻¹
  have hL_ne0 : L ≠ 0 := inv_ne_zero hz₀_ne0
  have hL_bounds : -1.59045463062283 < L ∧ L ≤ -1.59045463062282 := by
    dsimp [L]
    have hlo : -(628751038065387 : ℝ) / 10 ^ 15 ≤ z₀ := by
      dsimp [zLo, zLoNum, zDen15] at hz₀_lo; norm_num at hz₀_lo ⊢; exact hz₀_lo
    have hhi : z₀ ≤ -(628751038065384 : ℝ) / 10 ^ 15 := by
      dsimp [zHi, zHiNum, zDen15] at hz₀_hi; norm_num at hz₀_hi ⊢; exact hz₀_hi
    have hneg_z : 0 < -z₀ := by linarith
    constructor
    · have h1 : -1.59045463062283 * (-z₀) < -1 := by nlinarith
      have h2 : (-1.59045463062283 - z₀⁻¹) * (-z₀) < 0 := by
        have hcancel : z₀⁻¹ * (-z₀) = -1 := by field_simp [hz₀_ne0]
        linarith [show (-1.59045463062283 - z₀⁻¹) * (-z₀) =
          -1.59045463062283 * (-z₀) - z₀⁻¹ * (-z₀) by ring]
      nlinarith
    · have h2 : (-1.59045463062282 - z₀⁻¹) * (-z₀) ≥ 0 := by
        have hcancel : z₀⁻¹ * (-z₀) = -1 := by field_simp [hz₀_ne0]
        have h1 : -1.59045463062282 * (-z₀) ≥ -1 := by nlinarith
        linarith [show (-1.59045463062282 - z₀⁻¹) * (-z₀) =
          -1.59045463062282 * (-z₀) - z₀⁻¹ * (-z₀) by ring]
      nlinarith
  obtain ⟨h, hh_inL1, hqh⟩ := exists_qSeq_inv hz₀_mem
  let lin : ℕ → ℝ := fun n => if n = 0 then -z₀ else if n = 1 then 1 else 0
  let geo : ℕ → ℝ := fun n => -L ^ (n + 1)
  have hlin_geo : cMul lin geo = delta0 := by
    funext n
    cases n with
    | zero =>
      change ∑ k ∈ Finset.range 1, lin k * geo (0 - k) = delta0 0
      rw [Finset.sum_range_one]
      simp only [lin, geo, delta0, ↓reduceIte, Nat.sub_zero, zero_add, pow_one, L]
      field_simp [hz₀_ne0]
    | succ k =>
      unfold cMul
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range k, lin (x + 1 + 1) * geo (k + 1 - (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [lin])
      rw [hrest, zero_add]
      simp only [lin, geo, delta0, ↓reduceIte, Nat.sub_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hmul : z₀ * L = 1 := mul_inv_cancel₀ hz₀_ne0
      rw [pow_succ']
      linear_combination L ^ (k + 1) * hmul
  have hp_cMul_b : cMul (fun n => (p n : ℝ)) (fun n => (b n : ℝ)) = delta0 := by
    have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
      dsimp [f]
      rw [hp_eq, p_zero_eq]
      norm_num
    have hmul1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf0
    funext n
    have hcoeff : PowerSeries.coeff n (f * f⁻¹) = PowerSeries.coeff n (1 : PowerSeries ℚ) :=
      congrArg (PowerSeries.coeff n) hmul1
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j f⁻¹) n,
      PowerSeries.coeff_one] at hcoeff
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) hcoeff
    push_cast at hcast
    unfold cMul delta0
    split_ifs at hcast ⊢ <;> simpa [f, b] using hcast
  have hp_cMul_hgeo : cMul (fun n => (p n : ℝ)) (cMul h geo) = delta0 := by
    have hfac : cMul lin (qSeq z₀) = fun n => (p n : ℝ) := by
      simpa [hp_eq] using lin_cMul_qSeq hz₀_abs hroot
    rw [← hfac, cMul_assoc, ← cMul_assoc (qSeq z₀) h geo, hqh, cMul_delta0_left, hlin_geo]
  have hp0_ne : (p 0 : ℝ) ≠ 0 := by rw [hp_eq, p_zero_eq]; norm_num
  have hb_eq : (fun n => (b n : ℝ)) = cMul h geo :=
    cMul_right_inv_unique hp0_ne hp_cMul_b hp_cMul_hgeo
  -- Rewrite b n = -L^(n+1) * S n where S n = ∑ j ∈ range (n+1), h j * z₀^j
  let S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 1), h j * z₀ ^ j
  have hb_formula : ∀ n : ℕ, (b n : ℝ) = -L ^ (n + 1) * S n := by
    intro n
    have h1 := congrFun hb_eq n
    rw [h1]
    unfold cMul geo
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : L ^ (n + 1) * z₀ ^ j = L ^ (n - j + 1) := by
      have h1 : n + 1 = (n - j + 1) + j := by omega
      rw [h1, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₀_ne0, one_pow, mul_one]
    calc
      h j * -L ^ (n - j + 1) = -(h j * L ^ (n - j + 1)) := by ring
      _ = -(h j * (L ^ (n + 1) * z₀ ^ j)) := by rw [hpow]
      _ = -L ^ (n + 1) * (h j * z₀ ^ j) := by ring
  -- S n → S_inf = ∑' j, h j * z₀^j, and S_inf ≠ 0 via tsum_cMul_eval
  have hh_z0_sum : Summable (fun j : ℕ => h j * z₀ ^ j) := by
    refine Summable.of_norm_bounded hh_inL1 (fun j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z₀) hz₀_leR j) (abs_nonneg _)
  set S_inf : ℝ := ∑' j : ℕ, h j * z₀ ^ j
  have hS_inf_ne0 : S_inf ≠ 0 := by
    have hev := tsum_cMul_eval (qSeq_inL1 hz₀_abs) hh_inL1 hz₀_leR
    rw [hqh] at hev
    have hdelta_eval : ∑' n : ℕ, delta0 n * z₀ ^ n = 1 := by
      rw [tsum_eq_single 0]
      · simp [delta0]
      · intro n hn; simp [delta0, hn]
    rw [hdelta_eval] at hev
    intro h0
    rw [show (∑' j : ℕ, h j * z₀ ^ j) = S_inf from rfl, h0, mul_zero] at hev
    norm_num at hev
  have hS_tendsto : Tendsto S atTop (nhds S_inf) := by
    have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, h j * z₀ ^ j) atTop (nhds S_inf) :=
      hh_z0_sum.hasSum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hS_ev_ne0 : ∀ᶠ n in atTop, S n ≠ 0 :=
    hS_tendsto.eventually_ne hS_inf_ne0
  have hb_ev_ne0 : ∀ᶠ n in atTop, (b n : ℝ) ≠ 0 ∧ B n ≠ 0 := by
    filter_upwards [hS_ev_ne0] with n hSn
    have hbn : (b n : ℝ) ≠ 0 := by
      rw [hb_formula n]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero (n + 1) hL_ne0)) hSn
    refine ⟨hbn, ?_⟩
    dsimp [B]
    exact mul_ne_zero (by positivity) hbn
  have hratio_b : Tendsto (fun n => (b (n + 1) : ℝ) / (b n : ℝ)) atTop (nhds L) := by
    have hS1 : Tendsto (fun n => S (n + 1)) atTop (nhds S_inf) :=
      hS_tendsto.comp (tendsto_add_atTop_nat 1)
    have hdiv : Tendsto (fun n => L * (S (n + 1) / S n)) atTop (nhds L) := by
      have h1 := (hS1.div hS_tendsto hS_inf_ne0).const_mul L
      simpa [div_self hS_inf_ne0] using h1
    refine hdiv.congr' ?_
    filter_upwards [hS_ev_ne0] with n hSn
    rw [hb_formula (n + 1), hb_formula n, pow_succ]
    have hLn : L ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hL_ne0
    field_simp [hLn, hSn]
  have hratio_B : Tendsto (fun n => B (n + 1) / B n) atTop (nhds (5 * L)) := by
    have h5 := hratio_b.const_mul 5
    refine h5.congr' ?_
    filter_upwards [hb_ev_ne0] with n ⟨hbn, _⟩
    dsimp [B]
    rw [pow_succ]
    have h5n : (5 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp [h5n, hbn]
  exact ⟨hb_ev_ne0, L, hL_bounds.1, hL_bounds.2, hratio_b, hratio_B⟩

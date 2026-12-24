import OMAReductions.R_oeis_a284187_R1_H1_R1

/-!
# Sparsity of even aliquot values with odd predecessors (OEIS A284187)

If `z` is odd and `s z = σ(z) - z` is even, then `σ(z) = z + s z` is odd, which forces `z` to be
an odd perfect square `k * k`. We bound the count of even `y ≤ 8 * x` of the form `s (k * k)` by
fixing `m ≥ 1`, setting `B = 2 ^ m`, and letting `N` be the product of all primes `p ≤ B`:
- `k = 1` contributes at most `1` value;
- if some prime `p ≤ B` divides `k`, then `k * k ≤ p * s (k * k) ≤ 8 * B * x`, so
  `k ≤ Nat.sqrt (8 * B * x)`;
- otherwise `k` is coprime to `N`, and `k ≤ s (k * k) ≤ 8 * x`, contributing at most
  `(8 * x / N + 1) * Nat.totient N` values.

By the Euler product bound and the harmonic lower bound `m / 2 ≤ ∑_{j=1}^{2^m} 1 / j`, we have
`Nat.totient N / N ≤ 2 / m`, which makes the asymptotic density zero.
-/

namespace OMA.OeisA284187OddToEven

open Filter Finset OMA.S_oeis_a284187
open scoped Classical

private lemma odd_sum_of_odd_mem {S : Finset ℕ} (hS : ∀ d ∈ S, Odd d) :
    Odd (∑ d ∈ S, d) ↔ Odd S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha_odd : Odd a := hS a (Finset.mem_insert_self a t)
    have ih' := ih (fun d hd ↦ hS d (Finset.mem_insert_of_mem hd))
    rcases ha_odd with ⟨u, hu⟩
    rw [Nat.odd_iff, Nat.odd_iff] at ih' ⊢
    omega

private lemma even_s_odd_is_square {z : ℕ} (hz : Odd z) (hs : Even (s z)) :
    ∃ k : ℕ, z = k * k := by
  have hz_pos : 0 < z := by rcases hz with ⟨u, hu⟩; omega
  have hne : z ≠ 0 := Nat.ne_of_gt hz_pos
  have hdiv_eq : z.divisors = insert z z.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases lt_or_eq_of_le (Nat.le_of_dvd hz_pos hdvd) with hlt | heq
      · exact Or.inr ⟨hdvd, hlt⟩
      · exact Or.inl heq
    · rintro (hdz | ⟨hdvd, _⟩)
      · rw [hdz]
        exact ⟨dvd_refl z, hne⟩
      · exact ⟨hdvd, hne⟩
  have hnot : z ∉ z.properDivisors := by
    simp [Nat.mem_properDivisors]
  have hsum_eq : ∑ d ∈ z.divisors, d = z + s z := by
    rw [hdiv_eq, Finset.sum_insert hnot]
    rfl
  have hsum_odd : Odd (∑ d ∈ z.divisors, d) := by
    rw [hsum_eq]
    rcases hz with ⟨u, hu⟩
    rcases hs with ⟨v, hv⟩
    exact ⟨u + v, by omega⟩
  have hdiv_odd : ∀ d ∈ z.divisors, Odd d := by
    intro d hd
    have hdvd : d ∣ z := (Nat.mem_divisors.mp hd).1
    rcases Nat.even_or_odd d with hev | hod
    · exfalso
      rcases hev with ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hdvd
      have hb2 : z = 2 * (a * b) := by rw [hb]; ring
      rcases hz with ⟨u, hu⟩
      omega
    · exact hod
  have hcard_odd : Odd z.divisors.card := (odd_sum_of_odd_mem hdiv_odd).mp hsum_odd
  by_contra hnsq
  let A := z.divisors.filter (fun d ↦ d < z / d)
  let B := z.divisors.filter (fun d ↦ ¬ d < z / d)
  have hsplit : A.card + B.card = z.divisors.card :=
    Finset.card_filter_add_card_filter_not (s := z.divisors) (p := fun d ↦ d < z / d)
  have hdiv_inv : ∀ d ∈ z.divisors, z / (z / d) = d := by
    intro d hd
    have hdvd : d ∣ z := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hmul : d * (z / d) = z := Nat.mul_div_cancel' hdvd
    have hqpos : 0 < z / d := Nat.div_pos (Nat.le_of_dvd hz_pos hdvd) hdpos
    have hq : z / d = d * (z / d) / d := (Nat.mul_div_cancel_left (z / d) hdpos).symm
    conv_lhs => rw [← hmul]
    rw [Nat.mul_div_cancel_left (z / d) hdpos, Nat.mul_div_cancel d hqpos]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun d _ ↦ z / d) ?_ ?_ ?_
    · intro d hd
      have hmem : d ∈ z.divisors := (Finset.mem_filter.mp hd).1
      have hlt : d < z / d := (Finset.mem_filter.mp hd).2
      have hdvd : d ∣ z := (Nat.mem_divisors.mp hmem).1
      have hq_mem : z / d ∈ z.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hne⟩
      refine Finset.mem_filter.mpr ⟨hq_mem, ?_⟩
      rw [hdiv_inv d hmem]
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      have hm₁ : d₁ ∈ z.divisors := (Finset.mem_filter.mp hd₁).1
      have hm₂ : d₂ ∈ z.divisors := (Finset.mem_filter.mp hd₂).1
      calc d₁ = z / (z / d₁) := (hdiv_inv d₁ hm₁).symm
        _ = z / (z / d₂) := by rw [heq]
        _ = d₂ := hdiv_inv d₂ hm₂
    · intro b hb
      have hmem : b ∈ z.divisors := (Finset.mem_filter.mp hb).1
      have hnl : ¬ b < z / b := (Finset.mem_filter.mp hb).2
      have hdvd : b ∣ z := (Nat.mem_divisors.mp hmem).1
      have hq_mem : z / b ∈ z.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hne⟩
      have hne_q : b ≠ z / b := by
        intro hbeq
        apply hnsq
        refine ⟨b, ?_⟩
        have hmul : b * (z / b) = z := Nat.mul_div_cancel' hdvd
        rw [← hbeq] at hmul
        exact hmul.symm
      refine ⟨z / b, Finset.mem_filter.mpr ⟨hq_mem, ?_⟩, hdiv_inv b hmem⟩
      rw [hdiv_inv b hmem]
      omega
  rcases hcard_odd with ⟨u, hu⟩
  omega

private lemma le_s_sq {k : ℕ} (hk : 2 ≤ k) : k ≤ s (k * k) := by
  have hmem : k ∈ (k * k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨k, rfl⟩, by nlinarith⟩
  unfold s
  exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hmem

private lemma sq_le_mul_s_sq {k p : ℕ} (hp : 2 ≤ p) (hpk : p ∣ k) (hk : k ≠ 0) :
    k * k ≤ p * s (k * k) := by
  have hpd : p ∣ k * k := dvd_mul_of_dvd_left hpk k
  have hpos : 0 < k * k := Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hk)
  have hmem : k * k / p ∈ (k * k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hpd, Nat.div_lt_self hpos (by omega)⟩
  have hle : k * k / p ≤ s (k * k) := by
    unfold s
    exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hmem
  calc k * k = p * (k * k / p) := (Nat.mul_div_cancel' hpd).symm
    _ ≤ p * s (k * k) := Nat.mul_le_mul_left p hle

private lemma harmonic_ge_half (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ m)) (Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have := (Finset.mem_Icc.mp hk1).2
      have := (Finset.mem_Icc.mp hk2).1
      omega
    have hunion :
        Icc (1 : ℕ) (2 ^ (m + 1)) =
          Icc (1 : ℕ) (2 ^ m) ∪ Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have htail_card : (Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
      rw [Nat.card_Icc]
      omega
    have htail :
        (1 : ℝ) / 2 ≤ ∑ k ∈ Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ k ∈ Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        have hpos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
        have hle : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2
        exact one_div_le_one_div_of_le hpos hle
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_const, htail_card, nsmul_eq_mul] at hsum_le
      have hval : ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 / 2 := by
        push_cast
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        ring
      linarith
    rw [hunion, Finset.sum_union hdisj]
    push_cast
    linarith

private lemma geom_sum_mul (r : ℝ) (B : ℕ) :
    (1 - r) * ∑ e ∈ range (B + 1), r ^ e = 1 - r ^ (B + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma totient_div_prod_primes_eq (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    0 < ∏ p ∈ Q, p ∧
      (Nat.totient (∏ p ∈ Q, p) : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) =
        ∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ)) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpP : p.Prime := hQ p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq ↦ hQ q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos_s, heq_s⟩ := ih hsP
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hpP.coprime_iff_not_dvd]
      intro hd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.prime id).mp hd
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hpP (hsP q hq)).mp hpq
      subst hqp
      exact hp hq
    refine ⟨by rw [Finset.prod_insert hp]; exact Nat.mul_pos hpP.pos hpos_s, ?_⟩
    have hprod_nat : ∏ q ∈ insert p s, q = p * ∏ q ∈ s, q := Finset.prod_insert hp
    rw [hprod_nat, Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpP]
    have hterm : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - (1 : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub hpP.one_lt.le, Nat.cast_one]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
      field_simp
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hterm, heq_s]

private lemma totient_div_prod_primes_le {m : ℕ} (hm : 1 ≤ m) :
    let B := 2 ^ m
    let P := (range (B + 1)).filter Nat.Prime
    let N := ∏ p ∈ P, p
    0 < N ∧ (Nat.totient N : ℝ) / (N : ℝ) ≤ 2 / (m : ℝ) := by
  intro B P N
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨hN_pos, hN_eq⟩ := totient_div_prod_primes_eq P hP_prime
  refine ⟨hN_pos, ?_⟩
  have hfac_pos : ∀ p ∈ P, (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).two_le
    have : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := Finset.prod_pos hfac_pos
  have hgeom : ∀ p ∈ P,
      ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hmul_le : (1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ 1 := by
      rw [geom_sum_mul]
      have hnn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (B + 1) := by positivity
      linarith
    have hpos := hfac_pos p hp
    calc ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e
        = (1 - (1 : ℝ) / (p : ℝ))⁻¹ *
            ((1 - (1 : ℝ) / (p : ℝ)) * ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e) := by
          field_simp
      _ ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hpos.le)
      _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := mul_one _
  have hprod_le :
      ∏ p ∈ P, ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤
        (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ by positivity)) hgeom
  have hexpand :
      ∏ p ∈ P, ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e =
        ∑ f : P → Fin (B + 1), ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val := by
    rw [← Finset.prod_coe_sort P (fun p ↦ ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e)]
    have hfin : ∀ p : P,
        ∑ e ∈ range (B + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e =
          ∑ e : Fin (B + 1), ((1 : ℝ) / (p.1 : ℝ)) ^ e.val :=
      fun p ↦ (Fin.sum_univ_eq_sum_range (fun e ↦ ((1 : ℝ) / (p.1 : ℝ)) ^ e) (B + 1)).symm
    simp_rw [hfin]
    exact Fintype.prod_sum (fun (p : P) (e : Fin (B + 1)) ↦ ((1 : ℝ) / (p.1 : ℝ)) ^ e.val)
  let φ : ℕ → (P → Fin (B + 1)) := fun k p ↦
    if h : k.factorization p.1 < B + 1 then ⟨k.factorization p.1, h⟩ else ⟨0, Nat.succ_pos B⟩
  have hφ_val : ∀ k ∈ Icc (1 : ℕ) B, ∀ p : P, (φ k p).val = k.factorization p.1 := by
    intro k hk p
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_le : k ≤ B := (Finset.mem_Icc.mp hk).2
    have hp2 : 2 ≤ p.1 := (hP_prime p.1 p.2).two_le
    have hpow_le : p.1 ^ k.factorization p.1 ≤ k := Nat.le_of_dvd hk_pos (Nat.ordProj_dvd k p.1)
    have h2_le : 2 ^ k.factorization p.1 ≤ p.1 ^ k.factorization p.1 :=
      Nat.pow_le_pow_left hp2 _
    have hlt_pow : k.factorization p.1 < 2 ^ k.factorization p.1 := Nat.lt_two_pow_self
    have hlt : k.factorization p.1 < B + 1 := by omega
    simp only [φ, dif_pos hlt]
  have hφ_prod : ∀ k ∈ Icc (1 : ℕ) B, ∏ p : P, p.1 ^ (φ k p).val = k := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_ne : k ≠ 0 := Nat.ne_of_gt hk_pos
    have hk_le : k ≤ B := (Finset.mem_Icc.mp hk).2
    have hsub : k.factorization.support ⊆ P := by
      intro q hq
      have hq_mem : q ∈ k.primeFactors := by rwa [← Nat.support_factorization]
      have hq_p : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
      have hq_le : q ≤ k := Nat.le_of_dvd hk_pos (Nat.mem_primeFactors.mp hq_mem).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_p⟩
    have hcongr : ∏ p : P, p.1 ^ (φ k p).val = ∏ p : P, p.1 ^ k.factorization p.1 :=
      Finset.prod_congr rfl (fun p _ ↦ by rw [hφ_val k hk p])
    rw [hcongr, Finset.prod_coe_sort P (fun q ↦ q ^ k.factorization q)]
    rw [← Finsupp.prod_of_support_subset k.factorization hsub (fun q e ↦ q ^ e)
      (fun _ _ ↦ pow_zero _)]
    exact Nat.prod_factorization_pow_eq_self hk_ne
  have hφ_inj : Set.InjOn φ (Icc (1 : ℕ) B : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    calc k₁ = ∏ p : P, p.1 ^ (φ k₁ p).val := (hφ_prod k₁ hk₁).symm
      _ = ∏ p : P, p.1 ^ (φ k₂ p).val := by simp only [heq]
      _ = k₂ := hφ_prod k₂ hk₂
  have hharm_le :
      ∑ k ∈ Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) ≤
        ∑ f : P → Fin (B + 1), ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val := by
    have hterm : ∀ k ∈ Icc (1 : ℕ) B,
        ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ k p).val = (1 : ℝ) / (k : ℝ) := by
      intro k hk
      have heq_nat : ∏ p : P, p.1 ^ (φ k p).val = k := hφ_prod k hk
      calc ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ k p).val
          = ∏ p : P, (1 : ℝ) / ((p.1 : ℝ) ^ (φ k p).val) :=
            Finset.prod_congr rfl (fun p _ ↦ one_div_pow (p.1 : ℝ) (φ k p).val)
        _ = (1 : ℝ) / ∏ p : P, ((p.1 : ℝ) ^ (φ k p).val) := by
            rw [Finset.prod_div_distrib, Finset.prod_const_one]
        _ = (1 : ℝ) / ((∏ p : P, p.1 ^ (φ k p).val : ℕ) : ℝ) := by
            push_cast
            rfl
        _ = (1 : ℝ) / (k : ℝ) := by rw [heq_nat]
    calc ∑ k ∈ Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ)
        = ∑ k ∈ Icc (1 : ℕ) B, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ k p).val :=
          Finset.sum_congr rfl (fun k hk ↦ (hterm k hk).symm)
      _ = ∑ f ∈ (Icc (1 : ℕ) B).image φ, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val := by
          exact (Finset.sum_image (s := Icc (1 : ℕ) B) (g := φ)
            (f := fun f : P → Fin (B + 1) ↦ ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val)
            hφ_inj).symm
      _ ≤ ∑ f : P → Fin (B + 1), ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
  have hinv_ge : (m : ℝ) / 2 ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    calc (m : ℝ) / 2 ≤ ∑ k ∈ Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) := harmonic_ge_half m
      _ ≤ ∑ f : P → Fin (B + 1), ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).val := hharm_le
      _ = ∏ p ∈ P, ∑ e ∈ range (B + 1), ((1 : ℝ) / (p : ℝ)) ^ e := hexpand.symm
      _ ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := hprod_le
  rw [hN_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul : (m : ℝ) / 2 * ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hinv_ge hprod_pos.le
    rwa [inv_mul_cancel₀ hprod_pos.ne'] at this
  rw [le_div_iff₀ hm_pos]
  linarith

private lemma card_range_coprime_mul {N : ℕ} (q : ℕ) :
    ((range (q * N)).filter (fun k ↦ Nat.Coprime k N)).card = q * Nat.totient N := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * N = q * N + N := by ring
    let B := (range N).image (fun r ↦ r + q * N)
    have hdisj : Disjoint (range (q * N)) B := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk2
      have := Finset.mem_range.mp hk1
      omega
    have hunion : range ((q + 1) * N) = range (q * N) ∪ B := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, B, Finset.mem_image]
      constructor
      · intro hk
        by_cases hlt : k < q * N
        · exact Or.inl hlt
        · exact Or.inr ⟨k - q * N, by omega, by omega⟩
      · rintro (hlt | ⟨r, hr, rfl⟩) <;> omega
    have hB_card : (B.filter (fun k ↦ Nat.Coprime k N)).card = Nat.totient N := by
      have hfil : B.filter (fun k ↦ Nat.Coprime k N) =
          ((range N).filter (fun r ↦ Nat.Coprime r N)).image (fun r ↦ r + q * N) := by
        ext k
        simp only [Finset.mem_filter, B, Finset.mem_image]
        constructor
        · rintro ⟨⟨r, hr, rfl⟩, hc⟩
          exact ⟨r, ⟨hr, (Nat.coprime_add_mul_right_left r N q).mp hc⟩, rfl⟩
        · rintro ⟨r, ⟨hr, hc⟩, rfl⟩
          exact ⟨⟨r, hr, rfl⟩, (Nat.coprime_add_mul_right_left r N q).mpr hc⟩
      rw [hfil, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
      rw [Nat.totient_eq_card_coprime]
      congr 1
      exact Finset.filter_congr (fun _ _ ↦ Nat.coprime_comm)
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)),
      ih, hB_card]
    ring

private lemma card_range_coprime_le {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ((range (M + 1)).filter (fun k ↦ Nat.Coprime k N)).card ≤
      (M / N + 1) * Nat.totient N := by
  have hsub : range (M + 1) ⊆ range ((M / N + 1) * N) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    have hmod : M % N < N := Nat.mod_lt M hN
    have hdiv : M = N * (M / N) + M % N := (Nat.div_add_mod M N).symm
    have hmul : (M / N + 1) * N = N * (M / N) + N := by ring
    omega
  calc ((range (M + 1)).filter (fun k ↦ Nat.Coprime k N)).card
      ≤ ((range ((M / N + 1) * N)).filter (fun k ↦ Nat.Coprime k N)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = (M / N + 1) * Nat.totient N := card_range_coprime_mul (M / N + 1)

end OMA.OeisA284187OddToEven

open Filter Finset OMA.S_oeis_a284187 OMA.OeisA284187OddToEven
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a284187_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a284187_R1_H1_R1.H2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (32 / ε)
  let m := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt : 32 / ε < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 1)
  let B := 2 ^ m
  let P := (range (B + 1)).filter Nat.Prime
  let N := ∏ p ∈ P, p
  obtain ⟨hN_pos, hphi⟩ := totient_div_prod_primes_le hm1
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hphi' : (Nat.totient N : ℝ) / (N : ℝ) ≤ 2 / (m : ℝ) := by
    simpa [B, P, N] using hphi
  have hphi8 : 8 * ((Nat.totient N : ℝ) / (N : ℝ)) < ε / 2 := by
    have h1 : 16 / (m : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have h32 : 32 < ε * (m : ℝ) := by
        rw [div_lt_iff₀ hε] at hm_gt
        simpa [mul_comm] using hm_gt
      linarith
    have hmul : 8 * ((Nat.totient N : ℝ) / (N : ℝ)) ≤ 8 * (2 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hphi' (by norm_num)
    have h2 : (8 : ℝ) * (2 / (m : ℝ)) = 16 / (m : ℝ) := by ring
    linarith
  obtain ⟨X₁, hX₁⟩ := exists_nat_gt ((2 + (Nat.totient N : ℝ)) / (ε / 3))
  obtain ⟨X₂, hX₂⟩ := exists_nat_gt ((8 * (B : ℝ)) / ((ε / 6) ^ 2))
  refine ⟨max (max X₁ X₂) 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx_X₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_X₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  let S_src := ({1} : Finset ℕ) ∪ range (Nat.sqrt (8 * B * x) + 1) ∪
    (range (8 * x + 1)).filter (fun k ↦ Nat.Coprime k N)
  have hsub :
      (range (8 * x + 1)).filter (fun y ↦ Even y ∧ ∃ z, Odd z ∧ s z = y) ⊆
        S_src.image (fun k ↦ s (k * k)) := by
    intro y hy
    obtain ⟨hy_r, hy_even, z, hz_odd, rfl⟩ := Finset.mem_filter.mp hy
    have hy_le : s z ≤ 8 * x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy_r)
    obtain ⟨k, rfl⟩ := even_s_odd_is_square hz_odd hy_even
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    have hk_pos : 0 < k := by
      rcases hz_odd with ⟨u, hu⟩
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    by_cases hk1 : k = 1
    · subst hk1
      simp [S_src]
    · have hk2 : 2 ≤ k := by omega
      have hk_le : k ≤ 8 * x := le_trans (le_s_sq hk2) hy_le
      by_cases hcop : Nat.Coprime k N
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩)
      · have hnot_all : ¬ ∀ p ∈ P, Nat.Coprime k p := fun hall ↦
          hcop (Nat.Coprime.prod_right hall)
        push Not at hnot_all
        obtain ⟨p, hpP, hncop⟩ := hnot_all
        have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
        have hp_le : p ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hpP).1)
        have hpk : p ∣ k := by
          by_contra hndvd
          apply hncop
          exact Nat.coprime_comm.mp (hp_prime.coprime_iff_not_dvd.mpr hndvd)
        have hksq_le : k * k ≤ 8 * B * x := by
          calc k * k ≤ p * s (k * k) := sq_le_mul_s_sq hp_prime.two_le hpk (by omega)
            _ ≤ B * (8 * x) := Nat.mul_le_mul hp_le hy_le
            _ = 8 * B * x := by ring
        have hk_sqrt : k ≤ Nat.sqrt (8 * B * x) := Nat.le_sqrt.mpr hksq_le
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  have hcard_le :
      ((range (8 * x + 1)).filter (fun y ↦ Even y ∧ ∃ z, Odd z ∧ s z = y)).card ≤
        1 + (Nat.sqrt (8 * B * x) + 1) + (8 * x / N + 1) * Nat.totient N := by
    calc ((range (8 * x + 1)).filter (fun y ↦ Even y ∧ ∃ z, Odd z ∧ s z = y)).card
        ≤ (S_src.image (fun k ↦ s (k * k))).card := Finset.card_le_card hsub
      _ ≤ S_src.card := Finset.card_image_le
      _ ≤ (({1} : Finset ℕ) ∪ range (Nat.sqrt (8 * B * x) + 1)).card +
            ((range (8 * x + 1)).filter (fun k ↦ Nat.Coprime k N)).card :=
          Finset.card_union_le _ _
      _ ≤ (({1} : Finset ℕ).card + (range (Nat.sqrt (8 * B * x) + 1)).card) +
            (8 * x / N + 1) * Nat.totient N :=
          Nat.add_le_add (Finset.card_union_le _ _) (card_range_coprime_le hN_pos (8 * x))
      _ = 1 + (Nat.sqrt (8 * B * x) + 1) + (8 * x / N + 1) * Nat.totient N := by
          simp
  have hcard_real :
      (((range (8 * x + 1)).filter (fun y ↦ Even y ∧ ∃ z, Odd z ∧ s z = y)).card : ℝ) ≤
        (2 + (Nat.totient N : ℝ)) + (Nat.sqrt (8 * B * x) : ℝ) +
          8 * ((Nat.totient N : ℝ) / (N : ℝ)) * (x : ℝ) := by
    have hc : (((range (8 * x + 1)).filter (fun y ↦ Even y ∧ ∃ z, Odd z ∧ s z = y)).card : ℝ) ≤
        1 + ((Nat.sqrt (8 * B * x) : ℝ) + 1) +
          (((8 * x / N : ℕ) : ℝ) + 1) * (Nat.totient N : ℝ) := by
      exact_mod_cast hcard_le
    have hdiv : ((8 * x / N : ℕ) : ℝ) ≤ (8 * (x : ℝ)) / (N : ℝ) := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := 8 * x) (n := N))
    have hphi_nn : (0 : ℝ) ≤ (Nat.totient N : ℝ) := by positivity
    have hdivmul : ((8 * x / N : ℕ) : ℝ) * (Nat.totient N : ℝ) ≤
        8 * ((Nat.totient N : ℝ) / (N : ℝ)) * (x : ℝ) := by
      calc ((8 * x / N : ℕ) : ℝ) * (Nat.totient N : ℝ)
          ≤ (8 * (x : ℝ) / (N : ℝ)) * (Nat.totient N : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv hphi_nn
        _ = 8 * ((Nat.totient N : ℝ) / (N : ℝ)) * (x : ℝ) := by ring_nf
    linarith [hc, hdivmul]
  have hterm1 : 2 + (Nat.totient N : ℝ) < (ε / 3) * (x : ℝ) := by
    have hx_gt : (2 + (Nat.totient N : ℝ)) / (ε / 3) < (x : ℝ) :=
      lt_of_lt_of_le hX₁ (by exact_mod_cast hx_X₁)
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 3)] at hx_gt
    simpa [mul_comm] using hx_gt
  have hterm2 : (Nat.sqrt (8 * B * x) : ℝ) < (ε / 6) * (x : ℝ) := by
    have hx_gt : (8 * (B : ℝ)) / ((ε / 6) ^ 2) < (x : ℝ) :=
      lt_of_lt_of_le hX₂ (by exact_mod_cast hx_X₂)
    have hsq_nat : Nat.sqrt (8 * B * x) * Nat.sqrt (8 * B * x) ≤ 8 * B * x :=
      Nat.sqrt_le (8 * B * x)
    have hsq_real : (Nat.sqrt (8 * B * x) : ℝ) ^ 2 ≤ 8 * (B : ℝ) * (x : ℝ) := by
      have : ((Nat.sqrt (8 * B * x) * Nat.sqrt (8 * B * x) : ℕ) : ℝ) ≤ ((8 * B * x : ℕ) : ℝ) := by
        exact_mod_cast hsq_nat
      push_cast at this
      nlinarith
    have hupper : 8 * (B : ℝ) * (x : ℝ) < ((ε / 6) * (x : ℝ)) ^ 2 := by
      have h1 : 8 * (B : ℝ) < (ε / 6) ^ 2 * (x : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 6) ^ 2)] at hx_gt
        simpa [mul_comm] using hx_gt
      calc 8 * (B : ℝ) * (x : ℝ) < ((ε / 6) ^ 2 * (x : ℝ)) * (x : ℝ) :=
            mul_lt_mul_of_pos_right h1 hx_pos
        _ = ((ε / 6) * (x : ℝ)) ^ 2 := by ring
    have hsq_lt : (Nat.sqrt (8 * B * x) : ℝ) ^ 2 < ((ε / 6) * (x : ℝ)) ^ 2 :=
      lt_of_le_of_lt hsq_real hupper
    have habs : |(Nat.sqrt (8 * B * x) : ℝ)| < |(ε / 6) * (x : ℝ)| := by
      rw [← sq_lt_sq]
      exact hsq_lt
    simpa [abs_of_nonneg (show (0 : ℝ) ≤ (Nat.sqrt (8 * B * x) : ℝ) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ (ε / 6) * (x : ℝ) by positivity)] using habs
  have hterm3 : 8 * ((Nat.totient N : ℝ) / (N : ℝ)) * (x : ℝ) < (ε / 2) * (x : ℝ) :=
    mul_lt_mul_of_pos_right hphi8 hx_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hx_pos]
  linarith

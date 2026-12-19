import OMAStatements.S_oeis_a097704
import Mathlib

open OMA.S_oeis_a097704

namespace OMA.P_oeis_a097704

/-! ## Part 1: Exact characterization of `InA097704` -/

private lemma sigma_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  unfold sigma
  rw [hab.divisors_mul, Finset.sum_map]
  change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach, x.1.1 * x.1.2 = _
  rw [Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => p.1 * p.2),
    Finset.sum_product, Finset.sum_mul_sum]

private lemma usigma_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    usigma (a * b) = usigma a * usigma b := by
  unfold usigma
  rw [hab.divisors_mul, Finset.filter_map, Finset.sum_map]
  change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach.filter
      (fun x => Nat.Coprime (x.1.1 * x.1.2) ((a * b) / (x.1.1 * x.1.2))),
    x.1.1 * x.1.2 = _
  have hfilt :
      (a.divisors ×ˢ b.divisors).attach.filter
        (fun x => Nat.Coprime (x.1.1 * x.1.2) ((a * b) / (x.1.1 * x.1.2))) =
      (a.divisors ×ˢ b.divisors).attach.filter
        (fun x => Nat.Coprime x.1.1 (a / x.1.1) ∧ Nat.Coprime x.1.2 (b / x.1.2)) := by
    refine Finset.filter_congr fun x _ => ?_
    rcases x with ⟨⟨d₁, d₂⟩, hx⟩
    simp only [Finset.mem_product, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨hd₁, ha⟩, ⟨hd₂, hb⟩⟩
    have hdiv : (a * b) / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
      have ha' : d₁ * (a / d₁) = a := Nat.mul_div_cancel' hd₁
      have hb' : d₂ * (b / d₂) = b := Nat.mul_div_cancel' hd₂
      have hpos : 0 < d₁ * d₂ := Nat.mul_pos (Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_ne_zero ha))
        (Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_ne_zero hb))
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [Nat.mul_div_cancel' (Nat.mul_dvd_mul hd₁ hd₂)]
      calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [ha', hb']
        _ = (d₁ * d₂) * ((a / d₁) * (b / d₂)) := by ring
    rw [hdiv]
    have h12 : Nat.Coprime d₁ (b / d₂) :=
      (hab.coprime_dvd_left hd₁).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)
    have h21 : Nat.Coprime d₂ (a / d₁) :=
      (hab.symm.coprime_dvd_left hd₂).coprime_dvd_right (Nat.div_dvd_of_dvd hd₁)
    constructor
    · intro hc
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at hc
      exact ⟨hc.1.1, hc.2.2⟩
    · rintro ⟨hc1, hc2⟩
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨⟨hc1, h12⟩, ⟨h21, hc2⟩⟩
  rw [hfilt]
  have hsum :
      ∑ x ∈ (a.divisors ×ˢ b.divisors).attach.filter
          (fun x => Nat.Coprime x.1.1 (a / x.1.1) ∧ Nat.Coprime x.1.2 (b / x.1.2)),
        x.1.1 * x.1.2 =
      ∑ p ∈ (a.divisors ×ˢ b.divisors).filter
          (fun p => Nat.Coprime p.1 (a / p.1) ∧ Nat.Coprime p.2 (b / p.2)),
        p.1 * p.2 := by
    rw [← Finset.sum_attach ((a.divisors ×ˢ b.divisors).filter
      (fun p => Nat.Coprime p.1 (a / p.1) ∧ Nat.Coprime p.2 (b / p.2))) (fun p => p.1 * p.2)]
    refine Finset.sum_bij (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ hxy => Subtype.ext (Subtype.mk.inj hxy)) ?_ (fun _ _ => rfl)
    rintro ⟨p, hp⟩ _
    simp only [Finset.mem_filter] at hp
    exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hp.2⟩, rfl⟩
  rw [hsum]
  have hprod :
      (a.divisors ×ˢ b.divisors).filter
        (fun p => Nat.Coprime p.1 (a / p.1) ∧ Nat.Coprime p.2 (b / p.2)) =
      (a.divisors.filter (fun d => Nat.Coprime d (a / d))) ×ˢ
      (b.divisors.filter (fun d => Nat.Coprime d (b / d))) := by
    ext ⟨d₁, d₂⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.sum_product, Finset.sum_mul_sum]

private lemma sigma_eq_usigma_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    sigma n = usigma n ↔ Squarefree n := by
  have hsub : n.divisors.filter (fun d => Nat.Coprime d (n / d)) ⊆ n.divisors :=
    Finset.filter_subset _ _
  have hsum :
      sigma n = usigma n ↔
        ∀ d ∈ n.divisors, Nat.Coprime d (n / d) := by
    unfold sigma usigma
    constructor
    · intro heq d hd
      by_contra hnc
      have hmem : d ∈ n.divisors \ n.divisors.filter (fun x => Nat.Coprime x (n / x)) := by
        simp [Finset.mem_sdiff, Finset.mem_filter, hd, hnc]
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hn)
      have hsdiff_pos :
          0 < ∑ x ∈ n.divisors \ n.divisors.filter (fun x => Nat.Coprime x (n / x)), x :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem)
      have hsplit := Finset.sum_sdiff hsub (f := id)
      simp only [id] at hsplit
      omega
    · intro hall
      congr 1
      symm
      exact Finset.filter_true_of_mem hall
  rw [hsum]
  constructor
  · intro hall x hx
    have hxn : x ∣ n := dvd_trans (dvd_mul_left x x) hx
    have hxmem : x ∈ n.divisors := Nat.mem_divisors.mpr ⟨hxn, hn⟩
    have hcop : Nat.Coprime x (n / x) := hall x hxmem
    have hxdvd : x ∣ n / x := by
      rcases hx with ⟨c, hc⟩
      have hxne : x ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_mul] at hc
        exact hn hc
      refine ⟨c, ?_⟩
      apply Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hxne)
      linarith
    have hx1 : x ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl x) hxdvd
      rwa [hcop.gcd_eq_one] at this
    exact isUnit_iff_dvd_one.mpr hx1
  · intro hsf d hd
    rw [Nat.mem_divisors] at hd
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg1
    have hp1 : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ n / d := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hpp : p * p ∣ n := by
      rw [← Nat.mul_div_cancel' hd.1]
      exact Nat.mul_dvd_mul hp1 hp2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hp) hpp

private lemma sigma_108 : sigma 108 = 280 := by decide
private lemma usigma_108 : usigma 108 = 140 := by decide

private lemma inA097704_iff (k : ℕ) :
    InA097704 k ↔ ¬ 3 ∣ (2 * k + 1) ∧ ¬ Squarefree (2 * k + 1) := by
  unfold InA097704 InA097703
  have h3 : (¬ ∃ r : ℕ, k = 3 * r + 1) ↔ ¬ 3 ∣ (2 * k + 1) := by
    constructor
    · intro h hdiv
      rcases hdiv with ⟨q, hq⟩
      apply h
      refine ⟨(q - 1) / 2, ?_⟩
      omega
    · intro h ⟨r, hr⟩
      apply h
      exact ⟨2 * r + 1, by omega⟩
  rw [h3]
  constructor
  · rintro ⟨hne, hnd3⟩
    refine ⟨hnd3, ?_⟩
    have hcop : Nat.Coprime 108 (2 * k + 1) := by
      have h2 : Nat.Coprime 2 (2 * k + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have h3' : Nat.Coprime 3 (2 * k + 1) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3
      have h4 : Nat.Coprime (2 ^ 2) (2 * k + 1) := h2.pow_left 2
      have h27 : Nat.Coprime (3 ^ 3) (2 * k + 1) := h3'.pow_left 3
      simpa using h4.mul_left h27
    have hm : 216 * k + 108 = 108 * (2 * k + 1) := by ring
    rw [hm, sigma_mul_of_coprime hcop, usigma_mul_of_coprime hcop, sigma_108, usigma_108] at hne
    intro hsf
    have heq := (sigma_eq_usigma_iff_squarefree (by omega : 2 * k + 1 ≠ 0)).mpr hsf
    apply hne
    rw [heq]
    ring
  · rintro ⟨hnd3, hnsf⟩
    refine ⟨?_, hnd3⟩
    have hcop : Nat.Coprime 108 (2 * k + 1) := by
      have h2 : Nat.Coprime 2 (2 * k + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have h3' : Nat.Coprime 3 (2 * k + 1) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3
      have h4 : Nat.Coprime (2 ^ 2) (2 * k + 1) := h2.pow_left 2
      have h27 : Nat.Coprime (3 ^ 3) (2 * k + 1) := h3'.pow_left 3
      simpa using h4.mul_left h27
    have hm : 216 * k + 108 = 108 * (2 * k + 1) := by ring
    rw [hm, sigma_mul_of_coprime hcop, usigma_mul_of_coprime hcop, sigma_108, usigma_108]
    intro heq
    have hsu : sigma (2 * k + 1) = usigma (2 * k + 1) := by omega
    exact hnsf ((sigma_eq_usigma_iff_squarefree (by omega : 2 * k + 1 ≠ 0)).mp hsu)

/-! ## Part 2: Exact characterization of `SatisfiesBernoulliCondition` via von Staudt-Clausen and Adams' theorem -/

private abbrev pInt (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x ≤ 1

private lemma pInt_iff_not_dvd_den {p : ℕ} [Fact p.Prime] {x : ℚ} :
    pInt p x ↔ ¬ p ∣ x.den :=
  Rat.padicValuation_le_one_iff

private lemma pInt_int {p : ℕ} [Fact p.Prime] (z : ℤ) : pInt p (z : ℚ) :=
  Int.padicValuation_le_one p z

private lemma pInt_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : pInt p (n : ℚ) := by
  exact_mod_cast Int.padicValuation_le_one p n

private lemma pInt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pInt p x) (hy : pInt p y) : pInt p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma pInt_sub {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pInt p x) (hy : pInt p y) : pInt p (x - y) :=
  (Rat.padicValuation p).map_sub_le hx hy

private lemma pInt_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) :=
  (Rat.padicValuation p).map_sum_le hf

private lemma pInt_one_div_prime_ne {p q : ℕ} [Fact p.Prime] (hqp : q.Prime) (hne : q ≠ p) :
    pInt p ((1 : ℚ) / q) := by
  rw [pInt_iff_not_dvd_den]
  have hden : ((1 : ℚ) / q).den = q := by simp [hqp.ne_zero]
  rw [hden]
  have hcop := (Nat.coprime_primes Fact.out hqp).mpr hne.symm
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop

/-- From von Staudt-Clausen: if `(p - 1) ∣ 2 * m` (`m > 0`), then `p ∣ (bernoulli (2 * m)).den`. -/
private lemma prime_dvd_den_bernoulli_of_sub_one_dvd {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hdvd : (p - 1) ∣ 2 * m) : p ∣ (bernoulli (2 * m)).den := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set S := (Finset.range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
  have hp_mem : p ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Fact.out, hdvd⟩
    have hle : p - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsplit : (∑ q ∈ S, (1 : ℚ) / q) = (1 : ℚ) / p + ∑ q ∈ S.erase p, (1 : ℚ) / q := by
    rw [← Finset.add_sum_erase _ _ hp_mem]
  have hz' : bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / q = (z : ℚ) := hz.symm
  have heq : (1 : ℚ) / p = (z : ℚ) - bernoulli (2 * m) - ∑ q ∈ S.erase p, (1 : ℚ) / q := by
    linarith [hz', hsplit]
  by_contra hnd
  have hp_b : pInt p (bernoulli (2 * m)) := pInt_iff_not_dvd_den.mpr hnd
  have hp_rest : pInt p (∑ q ∈ S.erase p, (1 : ℚ) / q) := by
    refine pInt_sum _ _ fun q hq => ?_
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
    exact pInt_one_div_prime_ne (Finset.mem_filter.mp hqS).2.1 hne
  have hp_one_div : pInt p ((1 : ℚ) / p) := by
    rw [heq]
    exact pInt_sub (pInt_sub (pInt_int z) hp_b) hp_rest
  rw [pInt_iff_not_dvd_den] at hp_one_div
  have hden : ((1 : ℚ) / p).den = p := by simp [(Fact.out : p.Prime).ne_zero]
  rw [hden] at hp_one_div
  exact hp_one_div (dvd_refl p)

/-- From von Staudt-Clausen: for any odd prime `p` and any `i : ℕ`, `p * bernoulli i` is `p`-integral. -/
private lemma pInt_mul_bernoulli {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (i : ℕ) :
    pInt p ((p : ℚ) * bernoulli i) := by
  rcases i with _ | _ | i
  · rw [bernoulli_zero, mul_one]; exact pInt_nat p
  · rw [bernoulli_one]
    have hne : (2 : ℕ) ≠ p := by omega
    have h2 : pInt p ((1 : ℚ) / 2) := pInt_one_div_prime_ne Nat.prime_two hne
    have hneg : (p : ℚ) * (-1 / 2) = ((-(p : ℤ) : ℤ) : ℚ) * ((1 : ℚ) / 2) := by
      push_cast; ring
    rw [hneg]
    exact pInt_mul (pInt_int (-(p : ℤ))) h2
  · rcases Nat.even_or_odd (i + 2) with ⟨r, hr⟩ | hodd
    · have hi : i + 2 = 2 * r := by omega
      rw [hi]
      obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen r
      set S := (Finset.range (2 * r + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * r
      have hz' : bernoulli (2 * r) + ∑ q ∈ S, (1 : ℚ) / q = (z : ℚ) := hz.symm
      have heq : (p : ℚ) * bernoulli (2 * r) =
          (p : ℚ) * (z : ℚ) - ∑ q ∈ S, (p : ℚ) * ((1 : ℚ) / q) := by
        rw [← Finset.mul_sum]
        have hmul := congrArg (fun x => (p : ℚ) * x) hz'
        rw [mul_add] at hmul
        linarith
      rw [heq]
      refine pInt_sub (pInt_mul (pInt_nat p) (pInt_int z)) (pInt_sum _ _ fun q hq => ?_)
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      by_cases hqp_eq : q = p
      · subst hqp_eq
        have hp_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
        have h1 : (q : ℚ) * ((1 : ℚ) / q) = 1 := by field_simp [hp_ne]
        rw [h1]
        exact pInt_nat 1
      · exact pInt_mul (pInt_nat p) (pInt_one_div_prime_ne hqp hqp_eq)
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
      exact pInt_nat 0

/-- Elementary bound: for an odd prime `p` and `d ≥ 2`, `(d + 1).factorization p ≤ d - 1`. -/
private lemma factorization_succ_le_sub_one_odd {p d : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hd : 2 ≤ d) : (d + 1).factorization p ≤ d - 1 := by
  apply Nat.factorization_le_of_le_pow
  induction hd with
  | refl =>
    have : 3 ≤ p ^ 1 := by simpa using hp3
    exact this
  | @step m hm ih =>
    have hm2 : 2 ≤ m := hm
    have hpow : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    calc m + 1 + 1 ≤ p ^ (m - 1) + 1 := by omega
      _ ≤ p ^ (m - 1) * p := by nlinarith
      _ = p ^ (m - 1 + 1) := (pow_succ p (m - 1)).symm
      _ = p ^ (m + 1 - 1) := by congr 1; omega

/-- If `M.factorization p ≤ N` and `M ≠ 0`, then `p ^ N / M` is `p`-integral. -/
private lemma pInt_pow_div {p M N : ℕ} [Fact p.Prime] (hM : M ≠ 0)
    (hv : M.factorization p ≤ N) : pInt p ((p : ℚ) ^ N / M) := by
  set e := M.factorization p
  set M' := M / p ^ e
  have hM'_cop : M'.Coprime p := (Nat.coprime_ordCompl Fact.out hM).symm
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdecomp : p ^ e * M' = M := Nat.ordProj_mul_ordCompl_eq_self M p
  have hM_eq : (M : ℚ) = (p : ℚ) ^ e * (M' : ℚ) := by
    rw [← hdecomp]; push_cast; rfl
  have hrw : (p : ℚ) ^ N / M = (p : ℚ) ^ (N - e) / M' := by
    rw [hM_eq, div_mul_eq_div_div]
    congr 1
    rw [div_eq_iff (pow_ne_zero e hp_ne), ← pow_add, Nat.sub_add_cancel hv]
  have hM'_eq : (p : ℚ) ^ (N - e) / (M' : ℚ) = Rat.divInt ((p ^ (N - e) : ℕ) : ℤ) (M' : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hrw, pInt_iff_not_dvd_den]
  have hdvd : ((p : ℚ) ^ (N - e) / (M' : ℚ)).den ∣ M' := by
    rw [hM'_eq]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (hM'_cop.coprime_dvd_left hdvd).symm

/-- Existence of a natural number `a` coprime to `p` with `¬ p ∣ (a ^ e - 1)` when `¬ (p - 1) ∣ e`. -/
private lemma exists_coprime_pow_not_dvd {p e : ℕ} [Fact p.Prime] (hnd : ¬ (p - 1) ∣ e) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p ∧ Nat.Coprime a p ∧ ¬ p ∣ (a ^ e - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hpow_ne : g ^ e ≠ 1 := by
    intro h1
    exact hnd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  let a : ℕ := (g : ZMod p).val
  have ha_lt : a < p := ZMod.val_lt _
  have ha_ne0 : a ≠ 0 := by
    intro h0
    have hz : (g : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (g : ZMod p), show (g : ZMod p).val = 0 from h0, Nat.cast_zero]
    exact g.ne_zero hz
  have ha_ge1 : 1 ≤ a := Nat.pos_of_ne_zero ha_ne0
  have ha_cop : Nat.Coprime a p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
    exact Nat.not_dvd_of_pos_of_lt ha_ge1 ha_lt
  refine ⟨a, ha_ge1, ha_lt, ha_cop, ?_⟩
  intro hdvd
  have h1le : 1 ≤ a ^ e := Nat.one_le_pow e a ha_ge1
  have hcast : ((a ^ e - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
  have hga : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  rw [hga] at hcast
  apply hpow_ne
  apply Units.ext
  simpa using hcast

/-- Power sum congruence: if `p` is prime, `p ^ 2 ∣ e`, `¬ (p - 1) ∣ e`, then
`p ^ 5 ∣ ∑ v ∈ Finset.range (p ^ 3), v ^ e`. -/
private lemma pow_five_dvd_sum_pow {p e : ℕ} [Fact p.Prime] (hp2 : p ^ 2 ∣ e)
    (hnd : ¬ (p - 1) ∣ e) :
    p ^ 5 ∣ ∑ v ∈ Finset.range (p ^ 3), v ^ e := by
  obtain ⟨a, ha1, _, hacop, hnd_a⟩ := exists_coprime_pow_not_dvd (p := p) hnd
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp3_pos : 0 < p ^ 3 := pow_pos hp_pos 3
  let f : ℕ → ℕ := fun v => (a * v) % (p ^ 3)
  have hf_maps : ∀ v ∈ Finset.range (p ^ 3), f v ∈ Finset.range (p ^ 3) := by
    intro v _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp3_pos)
  have hf_inj : ∀ v₁ ∈ Finset.range (p ^ 3), ∀ v₂ ∈ Finset.range (p ^ 3),
      f v₁ = f v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : v₁ < p ^ 3 := Finset.mem_range.mp hv₁
    have h2 : v₂ < p ^ 3 := Finset.mem_range.mp hv₂
    have hmod : a * v₁ ≡ a * v₂ [MOD p ^ 3] := heq
    have hcop3 : Nat.Coprime a (p ^ 3) := hacop.pow_right 3
    have hvmod : v₁ ≡ v₂ [MOD p ^ 3] := Nat.ModEq.cancel_left_of_coprime hcop3.symm hmod
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hvmod
  have hf_surj : ∀ b ∈ Finset.range (p ^ 3), ∃ v, ∃ (_ : v ∈ Finset.range (p ^ 3)), f v = b := by
    intro b hb
    obtain ⟨v, hv, hfv⟩ := Finset.surj_on_of_inj_on_of_card_le (fun v _ => f v) hf_maps
      (fun v₁ v₂ hv₁ hv₂ h => hf_inj v₁ hv₁ v₂ hv₂ h) le_rfl b hb
    exact ⟨v, hv, hfv.symm⟩
  have hterm : ∀ v ∈ Finset.range (p ^ 3),
      ((a * v) ^ e : ZMod (p ^ 5)) = ((f v) ^ e : ZMod (p ^ 5)) := by
    intro v _
    set r := (a * v) % (p ^ 3)
    set q := (a * v) / (p ^ 3)
    have hdiv : a * v = r + p ^ 3 * q := (Nat.mod_add_div (a * v) (p ^ 3)).symm
    have hterm_eq : (a * v) ^ e = ∑ j ∈ Finset.range (e + 1),
        (p ^ 3 * q) ^ j * r ^ (e - j) * e.choose j := by
      rw [hdiv, add_comm, add_pow]
      simp
    have hcast : (((a * v) ^ e : ℕ) : ZMod (p ^ 5)) =
        ∑ j ∈ Finset.range (e + 1),
          (((p ^ 3 * q) ^ j * r ^ (e - j) * e.choose j : ℕ) : ZMod (p ^ 5)) := by
      rw [hterm_eq, Nat.cast_sum]
    have hzero : ∀ j ∈ Finset.range (e + 1), j ≠ 0 →
        (((p ^ 3 * q) ^ j * r ^ (e - j) * e.choose j : ℕ) : ZMod (p ^ 5)) = 0 := by
      intro j hj hj0
      rw [ZMod.natCast_eq_zero_iff]
      rcases j with _ | _ | j'
      · contradiction
      · simp only [zero_add, pow_one, Nat.choose_one_right]
        rcases hp2 with ⟨c, hc⟩
        refine ⟨q * r ^ (e - 1) * c, ?_⟩
        rw [hc]
        ring
      · have hpow5 : p ^ 5 ∣ (p ^ 3) ^ (j' + 2) := by
          rw [← pow_mul]
          exact pow_dvd_pow p (by omega)
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow5 _) _) _
    have hsum_single :
        ∑ j ∈ Finset.range (e + 1),
          (((p ^ 3 * q) ^ j * r ^ (e - j) * e.choose j : ℕ) : ZMod (p ^ 5)) =
        (((p ^ 3 * q) ^ 0 * r ^ (e - 0) * e.choose 0 : ℕ) : ZMod (p ^ 5)) := by
      refine Finset.sum_eq_single 0 (fun j hj hj0 => hzero j hj hj0) (fun h0 => ?_)
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h0
    have hcast2 : (((a * v) ^ e : ℕ) : ZMod (p ^ 5)) = ((r ^ e : ℕ) : ZMod (p ^ 5)) := by
      rw [hcast, hsum_single]
      simp
    simpa [r, f] using hcast2
  set S := ∑ v ∈ Finset.range (p ^ 3), v ^ e
  have hsum_zmod : ((a ^ e * S : ℕ) : ZMod (p ^ 5)) = (S : ZMod (p ^ 5)) := by
    have hlhs : ((a ^ e * S : ℕ) : ZMod (p ^ 5)) =
        ∑ v ∈ Finset.range (p ^ 3), ((a * v) ^ e : ZMod (p ^ 5)) := by
      simp only [S, Finset.mul_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_pow]
    have hrhs : (S : ZMod (p ^ 5)) = ∑ v ∈ Finset.range (p ^ 3), ((f v) ^ e : ZMod (p ^ 5)) := by
      simp only [S, Nat.cast_sum, Nat.cast_pow]
      symm
      exact Finset.sum_bij (fun v _ => f v) hf_maps hf_inj hf_surj (fun _ _ => rfl)
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl hterm
  have h1le : 1 ≤ a ^ e := Nat.one_le_pow e a ha1
  have hdvd_prod : p ^ 5 ∣ (a ^ e - 1) * S := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one, sub_mul, one_mul, ← Nat.cast_mul,
      hsum_zmod, sub_self]
  have hcop_a : Nat.Coprime (p ^ 5) (a ^ e - 1) :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnd_a).pow_left 5
  exact hcop_a.dvd_of_dvd_mul_left hdvd_prod

/-- Adams' theorem (for `p ^ 2`): if `p` is an odd prime, `m > 0`, `p ^ 2 ∣ 2 * m`,
and `¬ (p - 1) ∣ 2 * m`, then `p ^ 2 ∣ (bernoulli (2 * m)).num.natAbs`. -/
private lemma prime_sq_dvd_num_bernoulli {p m : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hm : 0 < m) (hp2 : p ^ 2 ∣ 2 * m) (hnd : ¬ (p - 1) ∣ 2 * m) :
    p ^ 2 ∣ (bernoulli (2 * m)).num.natAbs := by
  have h2m_ge : 9 ≤ 2 * m := by
    have hle : p ^ 2 ≤ 2 * m := Nat.le_of_dvd (by omega) hp2
    nlinarith
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set S := ∑ v ∈ Finset.range (p ^ 3), v ^ (2 * m)
  have hS_dvd : p ^ 5 ∣ S := pow_five_dvd_sum_pow hp2 hnd
  obtain ⟨Q, hQ⟩ := hS_dvd
  have hfaul := sum_range_pow (p ^ 3) (2 * m)
  have hS_rat : (S : ℚ) = ∑ v ∈ Finset.range (p ^ 3), (v : ℚ) ^ (2 * m) := by
    simp [S]
  rw [← hS_rat, Finset.sum_range_succ, Nat.choose_succ_self_right,
    show 2 * m + 1 - 2 * m = 1 by omega, pow_one] at hfaul
  have h2m1_ne : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  have hlast :
      bernoulli (2 * m) * ((2 * m + 1 : ℕ) : ℚ) * ((p ^ 3 : ℕ) : ℚ) / (((2 * m : ℕ) : ℚ) + 1) =
      (p : ℚ) ^ 3 * bernoulli (2 * m) := by
    push_cast
    field_simp [h2m1_ne]
  rw [hlast] at hfaul
  have hdiv : (Q : ℚ) = bernoulli (2 * m) / (p : ℚ) ^ 2 +
      ∑ i ∈ Finset.range (2 * m),
        bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
          ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5) := by
    have hQ_rat : (S : ℚ) = (p : ℚ) ^ 5 * (Q : ℚ) := by
      rw [hQ]; push_cast; rfl
    have hp5_ne : (p : ℚ) ^ 5 ≠ 0 := pow_ne_zero 5 hp_ne
    have hsum_div :
        (∑ i ∈ Finset.range (2 * m),
          bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
            (((2 * m : ℕ) : ℚ) + 1)) / (p : ℚ) ^ 5 =
        ∑ i ∈ Finset.range (2 * m),
          bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
            ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_div]
      push_cast
      rfl
    have hstep := congrArg (fun x => x / (p : ℚ) ^ 5) hfaul
    simp only [add_div, hsum_div] at hstep
    rw [hQ_rat, mul_div_cancel_left₀ _ hp5_ne] at hstep
    have hbp : (p : ℚ) ^ 3 * bernoulli (2 * m) / (p : ℚ) ^ 5 = bernoulli (2 * m) / (p : ℚ) ^ 2 := by
      field_simp [hp_ne]
    rw [hbp] at hstep
    linarith [hstep]
  have hrem : pInt p (∑ i ∈ Finset.range (2 * m),
      bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
        ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5)) := by
    refine pInt_sum _ _ fun i hi => ?_
    have hilt : i < 2 * m := Finset.mem_range.mp hi
    by_cases hi_last : i = 2 * m - 1
    · have hodd : Odd i := by
        rw [hi_last]
        exact ⟨m - 1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp only [zero_mul, zero_div]
      exact pInt_nat 0
    · set d := 2 * m - i
      have hd2 : 2 ≤ d := by omega
      have hbin : ((2 * m + 1).choose i : ℚ) / (2 * (m : ℚ) + 1) =
          ((2 * m).choose i : ℚ) / ((d + 1 : ℕ) : ℚ) := by
        have hd1_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [div_eq_div_iff h2m1_ne hd1_ne]
        have hch : (2 * m).choose i * (2 * m + 1) = (2 * m + 1).choose i * (2 * m + 1 - i) := by
          have := Nat.choose_mul_succ_eq (2 * m) i
          have hsub : 2 * m - i + 1 = 2 * m + 1 - i := by omega
          linarith
        have hsub2 : 2 * m + 1 - i = d + 1 := by omega
        rw [hsub2] at hch
        exact_mod_cast hch.symm
      have hpow_rw : ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) / (p : ℚ) ^ 5 =
          (p : ℚ) * (p : ℚ) ^ (3 * d - 3) := by
        push_cast
        rw [← pow_mul]
        have hexp : 3 * (2 * m + 1 - i) = 5 + (1 + (3 * d - 3)) := by omega
        rw [hexp, pow_add, pow_add, pow_one]
        field_simp [hp_ne]
      have hrew :
          bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
            ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5) =
          ((p : ℚ) * bernoulli i) * ((2 * m).choose i : ℚ) *
            ((p : ℚ) ^ (3 * d - 3) / ((d + 1 : ℕ) : ℚ)) := by
        calc bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
              ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5)
            = bernoulli i * (((2 * m + 1).choose i : ℚ) / (2 * (m : ℚ) + 1)) *
              (((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) / (p : ℚ) ^ 5) := by
              field_simp [h2m1_ne, hp_ne]
          _ = bernoulli i * (((2 * m).choose i : ℚ) / ((d + 1 : ℕ) : ℚ)) *
              ((p : ℚ) * (p : ℚ) ^ (3 * d - 3)) := by rw [hbin, hpow_rw]
          _ = ((p : ℚ) * bernoulli i) * ((2 * m).choose i : ℚ) *
              ((p : ℚ) ^ (3 * d - 3) / ((d + 1 : ℕ) : ℚ)) := by ring
      rw [hrew]
      refine pInt_mul (pInt_mul (pInt_mul_bernoulli hp3 i) (pInt_nat _)) ?_
      refine pInt_pow_div (by omega) ?_
      exact (factorization_succ_le_sub_one_odd hp3 hd2).trans (by omega)
  have hp_bdiv : pInt p (bernoulli (2 * m) / (p : ℚ) ^ 2) := by
    have heq : bernoulli (2 * m) / (p : ℚ) ^ 2 = (Q : ℚ) -
        ∑ i ∈ Finset.range (2 * m),
          bernoulli i * ((2 * m + 1).choose i : ℚ) * ((p ^ 3 : ℕ) : ℚ) ^ (2 * m + 1 - i) /
            ((2 * (m : ℚ) + 1) * (p : ℚ) ^ 5) := by
      linarith [hdiv]
    rw [heq]
    exact pInt_sub (pInt_nat Q) hrem
  set b := bernoulli (2 * m)
  set q := b / (p : ℚ) ^ 2
  have hq_nd : ¬ p ∣ q.den := pInt_iff_not_dvd_den.mp hp_bdiv
  have hbq : b = (p : ℚ) ^ 2 * q := by
    simp only [q]
    field_simp [hp_ne]
  have hcross : (b.num : ℚ) * (q.den : ℚ) = (p : ℚ) ^ 2 * (q.num : ℚ) * (b.den : ℚ) := by
    have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hb_eq, hq_eq] at hbq
    field_simp [hbd, hqd] at hbq
    linarith
  have hcross_int : b.num * (q.den : ℤ) = (p : ℤ) ^ 2 * q.num * (b.den : ℤ) := by
    exact_mod_cast hcross
  have hcross_nat : b.num.natAbs * q.den = p ^ 2 * (q.num.natAbs * b.den) := by
    have h := congrArg Int.natAbs hcross_int
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    linarith
  have hdvd_mul : p ^ 2 ∣ b.num.natAbs * q.den := ⟨q.num.natAbs * b.den, hcross_nat⟩
  have hcop : Nat.Coprime (p ^ 2) q.den :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hq_nd).pow_left 2
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

/-- Exact characterization of `SatisfiesBernoulliCondition k` for every `k : ℕ`. -/
private lemma satisfiesBernoulliCondition_iff (k : ℕ) :
    SatisfiesBernoulliCondition k ↔
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ (2 * k + 1) ∧ ¬ (p - 1) ∣ (4 * k + 2) := by
  unfold SatisfiesBernoulliCondition
  set n := 2 * k + 1
  have h2n : 4 * k + 2 = 2 * n := by omega
  rw [h2n]
  constructor
  · intro hnsf
    rw [Nat.squarefree_iff_prime_squarefree] at hnsf
    push Not at hnsf
    obtain ⟨p, hp, hpp⟩ := hnsf
    have : Fact p.Prime := ⟨hp⟩
    have hpsq : p ^ 2 ∣ Nat.gcd n (bernoulli (2 * n)).num.natAbs := by
      simpa [sq] using hpp
    have hp_n : p ^ 2 ∣ n := dvd_trans hpsq (Nat.gcd_dvd_left _ _)
    have hp_num : p ∣ (bernoulli (2 * n)).num.natAbs :=
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (dvd_trans hpsq (Nat.gcd_dvd_right _ _))
    refine ⟨p, hp, hp_n, ?_⟩
    intro hsub
    have hp_den : p ∣ (bernoulli (2 * n)).den :=
      prime_dvd_den_bernoulli_of_sub_one_dvd (by omega : 0 < n) hsub
    have hcop : Nat.Coprime (bernoulli (2 * n)).num.natAbs (bernoulli (2 * n)).den :=
      (bernoulli (2 * n)).reduced
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_gcd hp_num hp_den
      rwa [hcop.gcd_eq_one] at this
    exact hp.not_dvd_one hp1
  · rintro ⟨p, hp, hp_n, hnd⟩
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      have : 2 ∣ n := dvd_trans (by decide : 2 ∣ 2 ^ 2) hp_n
      omega
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hp_2n : p ^ 2 ∣ 2 * n := dvd_mul_of_dvd_right hp_n 2
    have hp_num : p ^ 2 ∣ (bernoulli (2 * n)).num.natAbs :=
      prime_sq_dvd_num_bernoulli hp3 (by omega : 0 < n) hp_2n hnd
    have hp_gcd : p ^ 2 ∣ Nat.gcd n (bernoulli (2 * n)).num.natAbs :=
      Nat.dvd_gcd hp_n hp_num
    intro hsf
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hp) (by simpa [sq] using hp_gcd)

/-! ## Part 3: Characterization of exceptions (A098241), `k ≤ 2117`, and infinitude -/

private lemma exception_iff (k : ℕ) :
    (InA097704 k ∧ ¬ SatisfiesBernoulliCondition k) ↔
      ¬ 3 ∣ (2 * k + 1) ∧ ¬ Squarefree (2 * k + 1) ∧
        ∀ p : ℕ, p.Prime → p ^ 2 ∣ (2 * k + 1) → (p - 1) ∣ (4 * k + 2) := by
  rw [inA097704_iff, satisfiesBernoulliCondition_iff]
  push Not
  tauto

private lemma exception_has_special_prime {k : ℕ}
    (hk : InA097704 k ∧ ¬ SatisfiesBernoulliCondition k) :
    ∃ p : ℕ, p.Prime ∧ p % 12 = 11 ∧ ((p - 1) / 2) * p ^ 2 ∣ (2 * k + 1) := by
  rw [exception_iff] at hk
  rcases hk with ⟨hnd3, hnsf, hall⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hnsf
  push Not at hnsf
  obtain ⟨p, hp, hpp⟩ := hnsf
  have hp2 : p ^ 2 ∣ (2 * k + 1) := by simpa [sq] using hpp
  have hp1 : p ∣ (2 * k + 1) := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp_ne2
    · exact hodd
  have hsub : (p - 1) ∣ (4 * k + 2) := hall p hp hp2
  set h := (p - 1) / 2
  have hp_eq : p - 1 = 2 * h := by omega
  have hh_dvd : h ∣ (2 * k + 1) := by
    have : 2 * h ∣ 2 * (2 * k + 1) := by
      rw [← hp_eq]
      simpa [show 2 * (2 * k + 1) = 4 * k + 2 by omega] using hsub
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
  have hh_odd : h % 2 = 1 := by
    rcases hh_dvd with ⟨c, hc⟩
    have hm := congrArg (· % 2) hc
    rw [Nat.mul_mod] at hm
    have hmod : h % 2 = 0 ∨ h % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0] at hm
      omega
    · exact h1
  have hh_nd3 : ¬ 3 ∣ h := fun h3 => hnd3 (dvd_trans h3 hh_dvd)
  have hp_mod3 : p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := fun h0 => hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hp1)
    have hne1 : p % 3 ≠ 1 := by
      intro h1
      apply hh_nd3
      exact ⟨(p - 1) / 6, by omega⟩
    omega
  have hp_mod12 : p % 12 = 11 := by omega
  have hh_pos : 0 < h := by omega
  have hh_lt : h < p := by omega
  have hcop : Nat.Coprime h p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact Nat.not_dvd_of_pos_of_lt hh_pos hh_lt
  have hprod_dvd : h * p ^ 2 ∣ (2 * k + 1) :=
    (hcop.pow_right 2).mul_dvd_of_dvd_of_dvd hh_dvd hp2
  exact ⟨p, hp, hp_mod12, hprod_dvd⟩

private lemma prime_sq_dvd_605 {p : ℕ} (hp : p.Prime) (hp2 : p ^ 2 ∣ 605) : p = 11 := by
  have hp1 : p ∣ 5 * (11 * 11) := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  rcases hp.dvd_mul.mp hp1 with h5 | h121
  · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
    subst hp5
    exact absurd hp2 (by decide)
  · rcases hp.dvd_mul.mp h121 with h11 | h11
    · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11
    · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11

private lemma prime_sq_dvd_4235 {p : ℕ} (hp : p.Prime) (hp2 : p ^ 2 ∣ 4235) : p = 11 := by
  have hp1 : p ∣ 5 * (7 * (11 * 11)) := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2
  rcases hp.dvd_mul.mp hp1 with h5 | hrest
  · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
    subst hp5
    exact absurd hp2 (by decide)
  · rcases hp.dvd_mul.mp hrest with h7 | h121
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
      subst hp7
      exact absurd hp2 (by decide)
    · rcases hp.dvd_mul.mp h121 with h11 | h11
      · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11
      · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11

private lemma exceptions_le_2117 (k : ℕ) (hk : k ≤ 2117) :
    (InA097704 k ∧ ¬ SatisfiesBernoulliCondition k) ↔ k = 302 ∨ k = 2117 := by
  constructor
  · intro hexc
    obtain ⟨p, hp, hmod12, hdvd⟩ := exception_has_special_prime hexc
    obtain ⟨hnd3, _, hall⟩ := (exception_iff k).mp hexc
    clear hexc
    have hle : ((p - 1) / 2) * p ^ 2 ≤ 4235 := by
      have := Nat.le_of_dvd (by omega : 0 < 2 * k + 1) hdvd
      omega
    have hp_lt23 : p < 23 := by
      by_contra hge
      push Not at hge
      have h1 : 11 ≤ (p - 1) / 2 := by omega
      have h2 : 23 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      have h3 : 11 * 23 ^ 2 ≤ ((p - 1) / 2) * p ^ 2 := Nat.mul_le_mul h1 h2
      omega
    have hp11 : p = 11 := by omega
    subst hp11
    have h605 : 605 ∣ (2 * k + 1) := by
      rw [show (605 : ℕ) = ((11 - 1) / 2) * 11 ^ 2 by decide]
      exact hdvd
    clear hp hmod12 hdvd hle hp_lt23
    rcases h605 with ⟨q, hq⟩
    have hq_le : q ≤ 7 := by omega
    have hq_odd : q % 2 = 1 := by omega
    have hq_nd3 : q % 3 ≠ 0 := by
      intro h0
      apply hnd3
      exact ⟨605 * (q / 3), by omega⟩
    have hq_cases : q = 1 ∨ q = 5 ∨ q = 7 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · left; omega
    · exfalso
      have h5sq : 5 ^ 2 ∣ (2 * k + 1) := ⟨121, by omega⟩
      have h4 : (5 - 1) ∣ (4 * k + 2) := hall 5 (by decide) h5sq
      rcases h4 with ⟨c, hc⟩
      omega
    · right; omega
  · rintro (rfl | rfl)
    · rw [exception_iff]
      refine ⟨by decide, ?_, ?_⟩
      · intro hsf
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf 11 (by decide)) (by decide)
      · intro p hp hp2
        have hp11 : p = 11 := prime_sq_dvd_605 hp hp2
        subst hp11
        decide
    · rw [exception_iff]
      refine ⟨by decide, ?_, ?_⟩
      · intro hsf
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf 11 (by decide)) (by decide)
      · intro p hp hp2
        have hp11 : p = 11 := prime_sq_dvd_4235 hp hp2
        subst hp11
        decide

private lemma infinite_exceptions :
    Set.Infinite {k : ℕ | InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max N 13)
  have hp13 : 13 ≤ p := le_trans (le_max_right _ _) hge
  have hpN : N ≤ p := le_trans (le_max_left _ _) hge
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  let k := (605 * p - 1) / 2
  have hk_eq : 2 * k + 1 = 605 * p := by omega
  have hk_gt : N < k := by omega
  refine ⟨k, ?_, hk_gt⟩
  change InA097704 k ∧ ¬ SatisfiesBernoulliCondition k
  rw [exception_iff, hk_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3 with h3a | h3b
    · exact (by decide : ¬ 3 ∣ 605) h3a
    · have : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3b
      omega
  · intro hsf
    have h11 : 11 * 11 ∣ 605 * p := ⟨5 * p, by ring⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf 11 (by decide)) h11
  · intro q hq hq2
    have hq1 : q ∣ 605 * p := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
    have hq_cases : q = 5 ∨ q = 11 ∨ q = p := by
      rcases hq.dvd_mul.mp hq1 with h605 | hqp
      · have hfac : 605 = 5 * (11 * 11) := by norm_num
        rw [hfac] at h605
        rcases hq.dvd_mul.mp h605 with h5 | h121
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
        · rcases hq.dvd_mul.mp h121 with h11 | h11
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    rcases hq_cases with rfl | rfl | rfl
    · exfalso
      have h5 : 5 ∣ 121 * p := by
        have h : 5 * 5 ∣ 5 * (121 * p) := by
          simpa [show 605 * p = 5 * (121 * p) by ring] using hq2
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp h
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5 with h121 | h5p
      · exact (by decide : ¬ 5 ∣ 121) h121
      · have : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p
        omega
    · refine ⟨121 * p, ?_⟩
      omega
    · exfalso
      have hp605 : q ∣ 605 := by
        have h : q * q ∣ q * 605 := by simpa [sq, mul_comm] using hq2
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
      have hfac : 605 = 5 * (11 * 11) := by norm_num
      rw [hfac] at hp605
      rcases hq.dvd_mul.mp hp605 with h5 | h121
      · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
        omega
      · rcases hq.dvd_mul.mp h121 with h11 | h11
        · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
          omega
        · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h11
          omega

/-! ## Part 4: Quantitative density bound (eventually > 90% satisfy the Bernoulli condition) -/

private lemma sum_inv_cube_le (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, (1 : ℚ) / ((t + 1 : ℕ) : ℚ) ^ 3) ≤ 3 / 2 - 1 / (2 * (T : ℚ)) := by
  induction hT with
  | refl =>
    norm_num
  | @step m hm ih =>
    rw [Finset.sum_range_succ]
    have hm1 : 1 ≤ m := hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℚ) / ((m + 1 : ℕ) : ℚ) ^ 3 ≤
        1 / (2 * (m : ℚ)) - 1 / (2 * ((m + 1 : ℕ) : ℚ)) := by
      have hdiff : (1 : ℚ) / (2 * (m : ℚ)) - 1 / (2 * ((m + 1 : ℕ) : ℚ)) =
          1 / (2 * (m : ℚ) * ((m + 1 : ℕ) : ℚ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hpoly : 2 * (m : ℚ) * ((m : ℚ) + 1) ≤ ((m : ℚ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (m : ℚ)]
      simpa [Nat.cast_add, Nat.cast_one] using hpoly
    linarith

private lemma good_lower_bound (N : ℕ) :
    2 * (N / 75) ≤ Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k} := by
  let S₁ : Finset ℕ := (Finset.range (N / 75)).image (fun j => 75 * j + 12)
  let S₂ : Finset ℕ := (Finset.range (N / 75)).image (fun j => 75 * j + 62)
  have hcard1 : S₁.card = N / 75 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hcard2 : S₂.card = N / 75 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hx2
    omega
  have hsub : ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ) ⊆
      {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k} := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_union] at hk
    have hlt_and : k < N ∧ ¬ 3 ∣ (2 * k + 1) ∧ 5 ^ 2 ∣ (2 * k + 1) := by
      rcases hk with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
        have hjlt : j < N / 75 := Finset.mem_range.mp hj
        refine ⟨by omega, by omega, ⟨6 * j + 1, by omega⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have hjlt : j < N / 75 := Finset.mem_range.mp hj
        refine ⟨by omega, by omega, ⟨6 * j + 5, by omega⟩⟩
    rcases hlt_and with ⟨hlt, hnd3, h25⟩
    refine ⟨hlt, ?_, ?_⟩
    · rw [inA097704_iff]
      refine ⟨hnd3, ?_⟩
      intro hsf
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf 5 (by decide))
        (by simpa [sq] using h25)
    · rw [satisfiesBernoulliCondition_iff]
      refine ⟨5, by decide, h25, by omega⟩
  have hfin : ({k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k}).Finite :=
    (Set.finite_lt_nat N).subset (fun _ hk => hk.1)
  calc 2 * (N / 75) = S₁.card + S₂.card := by rw [hcard1, hcard2]; ring
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((S₁ ∪ S₂ : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k} :=
      Set.ncard_le_ncard hsub hfin

private lemma card_odd_multiples_le (N M : ℕ) (hM_odd : M % 2 = 1) (hM_pos : 0 < M) :
    ((Finset.range N).filter (fun k => M ∣ (2 * k + 1))).card ≤ N / M + 1 := by
  let S := (Finset.range N).filter (fun k => M ∣ (2 * k + 1))
  let g : ℕ → ℕ := fun k => (2 * k + 1) / (2 * M)
  have hg_maps : ∀ k ∈ S, g k ∈ Finset.range (N / M + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hle : (2 * k + 1) / (2 * M) ≤ (2 * N) / (2 * M) :=
      Nat.div_le_div_right (by omega)
    have hdiv : (2 * N) / (2 * M) = N / M := Nat.mul_div_mul_left N M (by decide : 0 < 2)
    change (2 * k + 1) / (2 * M) < N / M + 1
    omega
  have hg_inj : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : M ∣ (2 * k₁ + 1) := (Finset.mem_filter.mp hk₁).2
    have h2 : M ∣ (2 * k₂ + 1) := (Finset.mem_filter.mp hk₂).2
    rcases h1 with ⟨q₁, hq₁⟩
    rcases h2 with ⟨q₂, hq₂⟩
    have hq₁_odd : q₁ % 2 = 1 := by
      have hm := congrArg (· % 2) hq₁
      rw [Nat.mul_mod, hM_odd] at hm
      omega
    have hq₂_odd : q₂ % 2 = 1 := by
      have hm := congrArg (· % 2) hq₂
      rw [Nat.mul_mod, hM_odd] at hm
      omega
    have hdiv1 : (2 * k₁ + 1) / (2 * M) = q₁ / 2 := by
      rw [hq₁, show 2 * M = M * 2 by ring, Nat.mul_div_mul_left _ _ hM_pos]
    have hdiv2 : (2 * k₂ + 1) / (2 * M) = q₂ / 2 := by
      rw [hq₂, show 2 * M = M * 2 by ring, Nat.mul_div_mul_left _ _ hM_pos]
    have hqeq : q₁ = q₂ := by
      have hge : (2 * k₁ + 1) / (2 * M) = (2 * k₂ + 1) / (2 * M) := heq
      rw [hdiv1, hdiv2] at hge
      omega
    have h2eq : 2 * k₁ + 1 = 2 * k₂ + 1 := by rw [hq₁, hq₂, hqeq]
    omega
  calc S.card ≤ (Finset.range (N / M + 1)).card := Finset.card_le_card_of_injOn g hg_maps hg_inj
    _ = N / M + 1 := Finset.card_range _

private lemma exceptions_upper_bound (N : ℕ) (hN : 1 ≤ N) :
    (Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} : ℚ) ≤
      (Nat.sqrt N + 1 : ℚ) + 3 * (N : ℚ) / 1210 := by
  let M : ℕ → ℕ := fun t => (6 * t + 5) * (12 * t + 11) ^ 2
  let T : ℕ := Nat.sqrt N + 1
  have hM_lb : ∀ t : ℕ, 605 * (t + 1) ^ 3 ≤ M t := by
    intro t
    have h1 : 5 * (t + 1) ≤ 6 * t + 5 := by omega
    have h2 : 11 * (t + 1) ≤ 12 * t + 11 := by omega
    have h3 : (11 * (t + 1)) ^ 2 ≤ (12 * t + 11) ^ 2 := Nat.pow_le_pow_left h2 2
    have h4 : (5 * (t + 1)) * (11 * (t + 1)) ^ 2 ≤ (6 * t + 5) * (12 * t + 11) ^ 2 :=
      Nat.mul_le_mul h1 h3
    calc 605 * (t + 1) ^ 3 = (5 * (t + 1)) * (11 * (t + 1)) ^ 2 := by ring
      _ ≤ M t := h4
  have hM_odd : ∀ t : ℕ, M t % 2 = 1 := by
    intro t
    have h1 : (6 * t + 5) % 2 = 1 := by omega
    have h2 : (12 * t + 11) % 2 = 1 := by omega
    change ((6 * t + 5) * (12 * t + 11) ^ 2) % 2 = 1
    rw [sq, Nat.mul_mod, Nat.mul_mod (12 * t + 11), h1, h2]
  have hM_pos : ∀ t : ℕ, 0 < M t := by
    intro t
    have := hM_lb t
    positivity
  let U : Finset ℕ := (Finset.range T).biUnion
    (fun t => (Finset.range N).filter (fun k => M t ∣ (2 * k + 1)))
  have hsub : {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} ⊆ (U : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_biUnion]
    obtain ⟨p, hp, hmod12, hdvd⟩ := exception_has_special_prime ⟨hk.2.1, hk.2.2⟩
    let t := p / 12
    have hp_eq : p = 12 * t + 11 := by omega
    have hMt_eq : ((p - 1) / 2) * p ^ 2 = M t := by
      simp only [M, hp_eq]
      congr 1
      omega
    rw [hMt_eq] at hdvd
    have ht_lt : t < T := by
      have hle : M t ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hdvd
      have h605 : 605 * (t + 1) ^ 3 ≤ 2 * N := by
        have := hM_lb t
        have := hk.1
        omega
      by_contra hge
      push Not at hge
      have hsq : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
      have h1 : (Nat.sqrt N + 1) ^ 2 ≤ (t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (t + 1) ^ 2 ≤ (t + 1) ^ 3 := by
        calc (t + 1) ^ 2 = (t + 1) ^ 2 * 1 := by ring
          _ ≤ (t + 1) ^ 2 * (t + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (t + 1) ^ 3 := by ring
      omega
    exact ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hdvd⟩⟩
  have hcard_nat :
      Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} ≤
        ∑ t ∈ Finset.range T, (N / (605 * (t + 1) ^ 3) + 1) := by
    calc Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k}
        ≤ (U : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ t ∈ Finset.range T, ((Finset.range N).filter (fun k => M t ∣ (2 * k + 1))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.range T, (N / M t + 1) :=
        Finset.sum_le_sum fun t _ => card_odd_multiples_le N (M t) (hM_odd t) (hM_pos t)
      _ ≤ ∑ t ∈ Finset.range T, (N / (605 * (t + 1) ^ 3) + 1) :=
        Finset.sum_le_sum fun t _ =>
          Nat.add_le_add_right (Nat.div_le_div_left (hM_lb t) (by positivity)) 1
  have hcast :
      (Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} : ℚ) ≤
        ∑ t ∈ Finset.range T, ((N / (605 * (t + 1) ^ 3) + 1 : ℕ) : ℚ) := by
    exact_mod_cast hcard_nat
  have hsum_q :
      ∑ t ∈ Finset.range T, ((N / (605 * (t + 1) ^ 3) + 1 : ℕ) : ℚ) ≤
        (T : ℚ) + (N : ℚ) / 605 * ∑ t ∈ Finset.range T, (1 : ℚ) / ((t + 1 : ℕ) : ℚ) ^ 3 := by
    have hsplit :
        ∑ t ∈ Finset.range T, ((N / (605 * (t + 1) ^ 3) + 1 : ℕ) : ℚ) =
          (T : ℚ) + ∑ t ∈ Finset.range T, ((N / (605 * (t + 1) ^ 3) : ℕ) : ℚ) := by
      simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, add_comm]
    rw [hsplit, Finset.mul_sum]
    gcongr with t _
    have hdiv_le : ((N / (605 * (t + 1) ^ 3) : ℕ) : ℚ) ≤
        (N : ℚ) / ((605 * (t + 1) ^ 3 : ℕ) : ℚ) := Nat.cast_div_le
    calc ((N / (605 * (t + 1) ^ 3) : ℕ) : ℚ)
        ≤ (N : ℚ) / ((605 * (t + 1) ^ 3 : ℕ) : ℚ) := hdiv_le
      _ = (N : ℚ) / 605 * (1 / ((t + 1 : ℕ) : ℚ) ^ 3) := by push_cast; field_simp
  have hcube :
      (∑ t ∈ Finset.range T, (1 : ℚ) / ((t + 1 : ℕ) : ℚ) ^ 3) ≤ 3 / 2 := by
    have h1 := sum_inv_cube_le T (by omega : 1 ≤ T)
    have hpos : (0 : ℚ) ≤ 1 / (2 * (T : ℚ)) := by positivity
    linarith
  have hN_nonneg : (0 : ℚ) ≤ (N : ℚ) / 605 := by positivity
  have hmul :
      (N : ℚ) / 605 * (∑ t ∈ Finset.range T, (1 : ℚ) / ((t + 1 : ℕ) : ℚ) ^ 3) ≤
        (N : ℚ) / 605 * (3 / 2) := mul_le_mul_of_nonneg_left hcube hN_nonneg
  have hT_eq : (T : ℚ) = (Nat.sqrt N : ℚ) + 1 := by
    simp [T]
  linarith

private lemma eventually_ninety_percent :
    ∀ᶠ N in Filter.atTop,
      9 * Set.ncard {k : ℕ | k < N ∧ InA097704 k} <
        10 * Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k} := by
  rw [Filter.eventually_atTop]
  refine ⟨10 ^ 8, fun N hN => ?_⟩
  let A : Set ℕ := {k : ℕ | k < N ∧ InA097704 k}
  let G : Set ℕ := {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k}
  let E : Set ℕ := {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k}
  have hfinG : G.Finite := (Set.finite_lt_nat N).subset (fun _ hk => hk.1)
  have hfinE : E.Finite := (Set.finite_lt_nat N).subset (fun _ hk => hk.1)
  have hdisj : Disjoint G E := Set.disjoint_left.mpr fun _ hG hE => hE.2.2 hG.2.2
  have hunion : A = G ∪ E := by
    ext k
    simp only [A, G, E, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hcardA : A.ncard = G.ncard + E.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hfinG hfinE]
  change 9 * A.ncard < 10 * G.ncard
  rw [hcardA]
  suffices h9 : 9 * E.ncard < G.ncard by omega
  suffices h9q : 9 * (E.ncard : ℚ) < (G.ncard : ℚ) by exact_mod_cast h9q
  have hE_ub : (E.ncard : ℚ) ≤ (Nat.sqrt N + 1 : ℚ) + 3 * (N : ℚ) / 1210 :=
    exceptions_upper_bound N (by omega)
  have hG_lb_nat : 2 * (N / 75) ≤ G.ncard := good_lower_bound N
  have hG_lb : 2 * (N : ℚ) / 75 - 2 ≤ (G.ncard : ℚ) := by
    have hdiv : N < 75 * (N / 75) + 75 := by omega
    have hdiv_q : (N : ℚ) < 75 * ((N / 75 : ℕ) : ℚ) + 75 := by exact_mod_cast hdiv
    have hG_q : 2 * ((N / 75 : ℕ) : ℚ) ≤ (G.ncard : ℚ) := by exact_mod_cast hG_lb_nat
    linarith
  have hsqrt_le : (Nat.sqrt N : ℚ) ≤ (N : ℚ) / 10000 := by
    have h10k : 10000 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]
      omega
    have hmul : Nat.sqrt N * 10000 ≤ N := by
      calc Nat.sqrt N * 10000 ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ h10k
        _ ≤ N := Nat.sqrt_le N
    have hmul_q : (Nat.sqrt N : ℚ) * 10000 ≤ (N : ℚ) := by exact_mod_cast hmul
    linarith
  have hN_q : (10 ^ 8 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  linarith

end OMA.P_oeis_a097704

theorem OMA.solution : type_of% @OMA.S_oeis_a097704.main :=
  ⟨OMA.P_oeis_a097704.eventually_ninety_percent,
   OMA.P_oeis_a097704.exceptions_le_2117,
   OMA.P_oeis_a097704.infinite_exceptions⟩

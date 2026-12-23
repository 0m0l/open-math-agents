import OMAReductions.R_oeis_a275345_R2

-- Step oeis-a275345.R2.H2: hypothesis H2 of reduction oeis-a275345.R2
-- Credit: @zlutao663939-hub
-- H2 := ∀ (a b : ℕ) (m n : ℕ → ℕ), 0 < a → 0 < b →     (∀ k, 0 < m k) → (∀ k, 0 < n k) →     (∀ k, signature (m k) = signature a + Multiset.replicate k 1) →     (∀ k, signature (n k) = signature b + Multiset.replicate k 1) →     ((∀ k, OMA.S_oeis_a275345.b (m k) = OMA.S_oeis_a275345.b (n k)) ↔ signature a = signature b)

namespace OeisA275345H2Proof

open OMA.S_oeis_a275345
open Filter Topology Polynomial

/-! ### 一、素数签名多项式值与曲棍球棒因子求和恒等式 -/

/-- 素数签名对应的组合计数多项式在自然数 j 处的取值 -/
private def sigPolyVal (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  (sig.map fun e => (e + j - 1).choose e).prod

private lemma signature_pos {n e : ℕ} (he : e ∈ signature n) : 1 ≤ e := by
  unfold signature at he
  rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hp
  exact (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd

private lemma signature_one : signature 1 = 0 := by
  simp [signature]

private lemma signature_eq_zero_iff {n : ℕ} (hn : 0 < n) : signature n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have hpf : n.primeFactors = ∅ := by
      unfold signature at h
      have hcard := congrArg Multiset.card h
      simp only [Multiset.card_map, Multiset.card_zero] at hcard
      exact Finset.card_eq_zero.mp hcard
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
    rw [hpf] at hmem
    simp at hmem
  · rintro rfl
    exact signature_one

private lemma signature_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    signature (p ^ a) = {a} := by
  unfold signature
  have ha0 : a ≠ 0 := by omega
  rw [Nat.primeFactors_pow p ha0, hp.primeFactors]
  simp [Nat.Prime.factorization_pow hp]

private lemma signature_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    signature (a * b) = signature a + signature b := by
  unfold signature
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd
    exact hpp.not_dvd_one hd
  rw [Nat.primeFactors_mul ha hb, ← Finset.disjUnion_eq_union _ _ hdisj,
    Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hnb : ¬ p ∣ b := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hna : ¬ p ∣ a := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

private lemma sigPolyVal_empty (j : ℕ) : sigPolyVal 0 j = 1 := by
  simp [sigPolyVal]

private lemma sigPolyVal_singleton (e j : ℕ) : sigPolyVal {e} j = (e + j - 1).choose e := by
  simp [sigPolyVal]

private lemma sigPolyVal_add (s₁ s₂ : Multiset ℕ) (j : ℕ) :
    sigPolyVal (s₁ + s₂) j = sigPolyVal s₁ j * sigPolyVal s₂ j := by
  simp [sigPolyVal, Multiset.map_add, Multiset.prod_add]

private lemma sigPolyVal_replicate_one (k j : ℕ) :
    sigPolyVal (Multiset.replicate k 1) j = j ^ k := by
  simp [sigPolyVal, Multiset.map_replicate, Multiset.prod_replicate]

private lemma sigPolyVal_zero_of_ne_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) : sigPolyVal sig 0 = 0 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  have he1 : 1 ≤ e := hpos e he
  unfold sigPolyVal
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨e, he, ?_⟩)
  exact Nat.choose_eq_zero_of_lt (by omega)

private lemma sigPolyVal_one (sig : Multiset ℕ) : sigPolyVal sig 1 = 1 := by
  unfold sigPolyVal
  have h : sig.map (fun e => (e + 1 - 1).choose e) = sig.map (fun _ => 1) := by
    refine Multiset.map_congr rfl fun e _ => ?_
    simp
  rw [h, Multiset.map_const', Multiset.prod_replicate, one_pow]

private lemma sigPolyVal_pos {sig : Multiset ℕ} {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ sigPolyVal sig j := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    have h1 : 1 ≤ (e + j - 1).choose e := Nat.choose_pos (by omega)
    exact Nat.mul_pos h1 ih

private lemma sigPolyVal_mono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) :
    Monotone (sigPolyVal sig) := by
  intro j₁ j₂ hj
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_add,
      sigPolyVal_singleton, sigPolyVal_singleton]
    exact Nat.mul_le_mul (Nat.choose_le_choose e (by omega)) (ih hs)

private lemma sigPolyVal_two_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    2 ≤ sigPolyVal sig 2 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem he
  have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
  rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
  have h1 : 2 ≤ (e + 2 - 1).choose e := by
    rw [show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_self_right]
    omega
  have h2 : 1 ≤ sigPolyVal s 2 := sigPolyVal_pos (by omega)
  exact le_trans (by omega : 2 ≤ (e + 2 - 1).choose e * 1) (Nat.mul_le_mul_left _ h2)

private lemma choose_le_pow_clean (e j : ℕ) : (e + j - 1).choose e ≤ (j + e) ^ e := by
  have h1 : (e + j - 1).choose e ≤ (e + j - 1) ^ e := by
    have hmul := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
    have hle : (e + j - 1).descFactorial e ≤ (e + j - 1) ^ e := Nat.descFactorial_le_pow _ _
    have hfac : 1 ≤ e.factorial := Nat.factorial_pos e
    nlinarith
  exact le_trans h1 (Nat.pow_le_pow_left (by omega) e)

private lemma sigPolyVal_le_pow (sig : Multiset ℕ) (j : ℕ) :
    sigPolyVal sig j ≤ (j + sig.sum) ^ sig.sum := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton,
      Multiset.sum_add, Multiset.sum_singleton, pow_add]
    have h1 : (e + j - 1).choose e ≤ (j + (e + s.sum)) ^ e :=
      le_trans (choose_le_pow_clean e j) (Nat.pow_le_pow_left (by omega) e)
    have h2 : sigPolyVal s j ≤ (j + (e + s.sum)) ^ s.sum :=
      le_trans ih (Nat.pow_le_pow_left (by omega) s.sum)
    exact Nat.mul_le_mul h1 h2

/-- 曲棍球棒恒等式：∑_{a=0}^e C(a + j - 1, a) = C(e + j, e) -/
private lemma sum_choose_hockey (e j : ℕ) :
    ∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a = (e + j).choose e := by
  cases j with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha0
      exact Nat.choose_eq_zero_of_lt (by omega)
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos e)))
  | succ j =>
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : e + 1 + (j + 1) - 1 = e + (j + 1) := by omega
      have h2 : e + 1 + (j + 1) = (e + (j + 1)) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]

/-- 因子求和恒等式：∑_{d ∣ n} sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) -/
private lemma sum_divisors_sigPolyVal {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) := by
  suffices h : ∀ k : ℕ, ∀ n : ℕ, 0 < n → n.primeFactors.card = k →
      ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) by
    exact h n.primeFactors.card n hn rfl
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hk
    have hn1 : n = 1 := (signature_eq_zero_iff hn).mp (by simp [signature, hpf])
    subst hn1
    simp [signature_one, sigPolyVal_empty]
  | succ k ih =>
    intro n hn hk
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    have he1 : 1 ≤ e :=
      (hpp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    let m := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
    have hnot_pm : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hpp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
      dsimp [e] at hle
      omega
    have hcop : Nat.Coprime (p ^ e) m := (hpp.coprime_iff_not_dvd.mpr hnot_pm).pow_left e
    have hm_card : m.primeFactors.card = k := by
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p (by omega), hpp.primeFactors]
        ext x; simp
      have hpnot : p ∉ m.primeFactors := fun hmem =>
        hnot_pm (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.card_insert_of_notMem hpnot] at hk
      omega
    have hdiv_eq :
        n.divisors = ((Finset.range (e + 1)) ×ˢ m.divisors).image (fun x => p ^ x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hdn, _⟩
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdn; exact hn.ne' hdn
        let a := d.factorization p
        have ha_le : a ≤ e := Nat.factorization_le_iff_dvd hd0 hn.ne' |>.mpr hdn p
        let d2 := d / p ^ a
        have hda_mul : p ^ a * d2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hd2_dvd : d2 ∣ m := by
          have hcop_d2 : Nat.Coprime d2 (p ^ e) := by
            have hnot : ¬ p ∣ d2 := by
              intro hpd2
              have hpa1 : p ^ (a + 1) ∣ d := by
                rw [← hda_mul, pow_succ]
                exact Nat.mul_dvd_mul_left (p ^ a) hpd2
              have hle := (hpp.pow_dvd_iff_le_factorization hd0).mp hpa1
              dsimp [a] at hle; omega
            exact ((hpp.coprime_iff_not_dvd.mpr hnot).pow_left e).symm
          have hd2_n : d2 ∣ p ^ e * m := by
            rw [hmul]
            exact dvd_trans (by rw [← hda_mul]; exact dvd_mul_left d2 (p ^ a)) hdn
          exact hcop_d2.dvd_of_dvd_mul_left hd2_n
        exact ⟨(a, d2), ⟨by omega, hd2_dvd, hm_pos.ne'⟩, hda_mul⟩
      · rintro ⟨⟨a, d2⟩, ⟨ha, hd2m, _⟩, rfl⟩
        refine ⟨?_, hn.ne'⟩
        rw [← hmul]
        exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd2m
    have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2)
        (((Finset.range (e + 1)) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hd1m : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
      have hd2m : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
      have hd1_0 : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd1m; exact hm_pos.ne' hd1m
      have hd2_0 : d₂ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hnp1 : ¬ p ∣ d₁ := fun hp1 => hnot_pm (dvd_trans hp1 hd1m)
      have hnp2 : ¬ p ∣ d₂ := fun hp2 => hnot_pm (dvd_trans hp2 hd2m)
      have ha_eq : a₁ = a₂ := by
        have hfac := congrArg (fun x => x.factorization p) heq
        rw [Nat.factorization_mul (pow_ne_zero a₁ hpp.ne_zero) hd1_0,
          Nat.factorization_mul (pow_ne_zero a₂ hpp.ne_zero) hd2_0,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow hpp, Nat.Prime.factorization_pow hpp,
          Finsupp.single_eq_same, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnp1,
          Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero, add_zero] at hfac
        exact hfac
      subst ha_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a₁) heq)
    rw [hdiv_eq, Finset.sum_image (f := fun d => sigPolyVal (signature d) j) hinj,
      Finset.sum_product]
    have hsplit :
        (∑ a ∈ Finset.range (e + 1), ∑ d2 ∈ m.divisors, sigPolyVal (signature (p ^ a * d2)) j) =
        (∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a) *
          (∑ d2 ∈ m.divisors, sigPolyVal (signature d2) j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hd2m : d2 ∣ m := (Nat.mem_divisors.mp hd2).1
      have hd2_0 : d2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hcop_ad2 : Nat.Coprime (p ^ a) d2 :=
        (hcop.coprime_dvd_left (pow_dvd_pow p (by have := Finset.mem_range.mp ha; omega))).coprime_dvd_right hd2m
      rw [signature_mul_of_coprime (pow_ne_zero a hpp.ne_zero) hd2_0 hcop_ad2, sigPolyVal_add]
      congr 1
      cases a with
      | zero => simp [signature_one, sigPolyVal_empty]
      | succ a =>
        rw [signature_prime_pow hpp (Nat.succ_pos a), sigPolyVal_singleton]
    rw [hsplit, sum_choose_hockey e j, ih m hm_pos hm_card, ← hmul,
      signature_mul_of_coprime (pow_ne_zero e hpp.ne_zero) hm_pos.ne' hcop,
      sigPolyVal_add, signature_prime_pow hpp he1, sigPolyVal_singleton]
    simp

/-! ### 二、复/实幂级数 FC、HC、HR 及其收敛性与严格单调性 -/

private lemma summable_add_pow_mul_geom (S K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ j) := by
  have hbase0 : Summable (fun j : ℕ => (j : ℝ) ^ K * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr0])
  have hbase : Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ (j + S)) :=
    (summable_nat_add_iff S).mpr hbase0
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [zero_pow hj0]
  · have hmul := hbase.mul_right ((r ^ S)⁻¹)
    refine hmul.congr fun j => ?_
    rw [pow_add]
    have hne : r ^ S ≠ 0 := pow_ne_zero S hr_eq
    field_simp

private lemma summable_sigPolyVal_norm (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℝ) * r ^ j) := by
  have hbound := summable_add_pow_mul_geom sig.sum sig.sum hr0 hr1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 j)
  exact_mod_cast sigPolyVal_le_pow sig j

private lemma summable_sigPolyVal_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ j) := by
  refine Summable.of_norm ?_
  have h := summable_sigPolyVal_norm sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

/-- 复幂级数 F(sig, u) = (1 - u) * ∑' j, P_sig(j) * u^j -/
private noncomputable def FC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  (1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ j

private lemma FC_empty {u : ℂ} (hu : ‖u‖ < 1) : FC 0 u = 1 := by
  unfold FC
  simp only [sigPolyVal_empty, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hu]
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := sub_eq_zero.mp h |>.symm
    rw [this, norm_one] at hu
    linarith
  field_simp

/-- 核心复特征方程递推：对 n ≥ 2 且 0 < ‖u‖ < 1，∑_{d ∣ n} FC (signature d) u = u⁻¹ * FC (signature n) u -/
private lemma sum_divisors_FC {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∑ d ∈ n.divisors, FC (signature d) u = u⁻¹ * FC (signature n) u := by
  have hn_pos : 0 < n := by omega
  have hs : ∀ d ∈ n.divisors, Summable (fun j : ℕ => (sigPolyVal (signature d) j : ℂ) * u ^ j) :=
    fun d _ => summable_sigPolyVal_complex (signature d) hu1
  unfold FC
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  have hinner :
      (∑' j : ℕ, ∑ d ∈ n.divisors, (sigPolyVal (signature d) j : ℂ) * u ^ j) =
        ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    refine tsum_congr fun j => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_divisors_sigPolyVal hn_pos j
  rw [hinner]
  have hshift :
      (∑' j : ℕ, (sigPolyVal (signature n) j : ℂ) * u ^ j) =
        u * ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    have hsum := summable_sigPolyVal_complex (signature n) hu1
    rw [hsum.tsum_eq_zero_add]
    have hne : signature n ≠ 0 := by
      intro h0
      have := (signature_eq_zero_iff hn_pos).mp h0
      omega
    have h0 : sigPolyVal (signature n) 0 = 0 := sigPolyVal_zero_of_ne_zero (fun _ => signature_pos) hne
    simp only [h0, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [pow_succ']
    ring
  rw [hshift]
  field_simp

/-- 差分系数 Δ_j = P_sig(j + 1) - P_sig(j) ≥ 0 -/
private def sigDiff (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  sigPolyVal sig (j + 1) - sigPolyVal sig j

private lemma sigDiff_le (sig : Multiset ℕ) (j : ℕ) : sigDiff sig j ≤ sigPolyVal sig (j + 1) :=
  Nat.sub_le _ _

private lemma sigDiff_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    sigDiff sig 0 = 1 := by
  unfold sigDiff
  rw [sigPolyVal_one, sigPolyVal_zero_of_ne_zero hpos hne]

private lemma sigDiff_one_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 ≤ sigDiff sig 1 := by
  change 1 ≤ sigPolyVal sig 2 - sigPolyVal sig 1
  have h2 := sigPolyVal_two_ge hpos hne
  rw [sigPolyVal_one]
  omega

/-- 实/复幂级数 H(sig, t) = ∑' j, (P_sig(j+1) - P_sig(j)) * t^(j+2) -/
private noncomputable def HR (sig : Multiset ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (sigDiff sig j : ℝ) * t ^ (j + 2)

private noncomputable def HC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 2)

private lemma summable_sigDiff_real (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℝ) * r ^ (j + 2)) := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm sig hr0 hr1)
  have h2 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℝ) * r ^ (j + 2)) := by
    have := h1.mul_right r
    refine this.congr fun j => ?_
    rw [pow_succ (a := r) (n := j + 1)]
    ring
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h2
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
  exact_mod_cast sigDiff_le sig j

private lemma summable_sigDiff_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℂ) * u ^ (j + 2)) := by
  refine Summable.of_norm ?_
  have h := summable_sigDiff_real sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

/-- 核心代数恒等式：对非空正签名 sig 与 ‖u‖ < 1，HC sig u = u * FC sig u -/
private lemma HC_eq_mul_FC {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HC sig u = u * FC sig u := by
  have hsum := summable_sigPolyVal_complex sig hu
  have hsum1 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℂ) * u ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ (j + 1)) := by
    have := hsum.mul_right u
    refine this.congr fun j => ?_
    rw [pow_succ]; ring
  have hP0 : sigPolyVal sig 0 = 0 := sigPolyVal_zero_of_ne_zero hpos hne
  have hFC_diff :
      FC sig u = ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 1) := by
    unfold FC
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hmul : (∑' j : ℕ, u * ((sigPolyVal sig j : ℂ) * u ^ j)) =
        ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ (j + 1) := by
      refine tsum_congr fun j => ?_; rw [pow_succ]; ring
    rw [hmul, hsum.tsum_eq_zero_add]
    simp only [hP0, Nat.cast_zero, zero_mul, zero_add]
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun j => ?_
    have hmono : sigPolyVal sig j ≤ sigPolyVal sig (j + 1) := sigPolyVal_mono hpos (Nat.le_succ j)
    have hcast : (sigDiff sig j : ℂ) = (sigPolyVal sig (j + 1) : ℂ) - (sigPolyVal sig j : ℂ) := by
      unfold sigDiff
      exact Nat.cast_sub hmono
    rw [hcast]
    ring
  rw [hFC_diff, ← tsum_mul_left]
  unfold HC
  refine tsum_congr fun j => ?_
  rw [pow_succ]
  ring

private lemma HC_ofReal (sig : Multiset ℕ) (t : ℝ) : HC sig (t : ℂ) = (HR sig t : ℂ) := by
  unfold HC HR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  simp

private lemma norm_HC_le_HR (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖HC sig u‖ ≤ HR sig ‖u‖ := by
  unfold HC HR
  have h := norm_tsum_le_tsum_norm (summable_sigDiff_complex sig hu).norm
  refine le_trans h (le_of_eq (tsum_congr fun j => ?_))
  simp [norm_pow]

private lemma HR_zero (sig : Multiset ℕ) : HR sig 0 = 0 := by
  unfold HR
  simp

private lemma HR_strictMono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (hlt : t₁ < t₂) (h2 : t₂ < 1) :
    HR sig t₁ < HR sig t₂ := by
  have hs1 := summable_sigDiff_real sig h0 (lt_trans hlt h2)
  have hs2 := summable_sigDiff_real sig (le_trans h0 (le_of_lt hlt)) h2
  unfold HR
  refine Summable.tsum_lt_tsum (i := 0) (fun j => ?_) ?_ hs1 hs2
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ h0 (le_of_lt hlt) (j + 2)
  · rw [sigDiff_zero hpos hne]
    simp only [Nat.cast_one, one_mul, zero_add]
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)

private lemma HR_four_fifths_gt_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 < HR sig (4 / 5) := by
  have hs := summable_sigDiff_real sig (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  have hge :
      (∑ j ∈ Finset.range 2, (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) ≤ HR sig (4 / 5) :=
    hs.sum_le_tsum (Finset.range 2) fun j _ => by positivity
  have h0 : sigDiff sig 0 = 1 := sigDiff_zero hpos hne
  have h1 : (1 : ℝ) ≤ (sigDiff sig 1 : ℝ) := by exact_mod_cast sigDiff_one_ge hpos hne
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hge
  norm_num at hge ⊢
  nlinarith

private lemma HR_continuousOn (sig : Multiset ℕ) :
    ContinuousOn (HR sig) (Set.Icc (0 : ℝ) (4 / 5)) := by
  have hbound : Summable (fun j : ℕ => (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) :=
    summable_sigDiff_real sig (by norm_num) (by norm_num)
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) (4 / 5) => HR sig x.val) := by
    unfold HR
    refine continuous_tsum (fun j => ?_) hbound (fun j x => ?_)
    · exact continuous_const.mul (continuous_subtype_val.pow (j + 2))
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.property.1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ x.property.1 x.property.2 (j + 2)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-- 对任意非空正签名 sig，存在唯一的实根 u ∈ (0, 4/5) 满足 HR sig u = 1 -/
private lemma exists_unique_HR_root {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ HR sig u = 1 := by
  have hmem : (1 : ℝ) ∈ Set.Icc (HR sig 0) (HR sig (4 / 5)) := by
    rw [HR_zero]
    exact ⟨by norm_num, le_of_lt (HR_four_fifths_gt_one hpos hne)⟩
  obtain ⟨u, huIcc, huEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 5) (HR_continuousOn sig) hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hlt
    · rw [HR_zero] at huEq; norm_num at huEq
    · exact hlt
  have hu_lt1 : u < 1 := lt_of_le_of_lt huIcc.2 (by norm_num)
  refine ⟨u, ⟨hu_pos, hu_lt1, huEq⟩, ?_⟩
  rintro v ⟨hv0, hv1, hvEq⟩
  rcases lt_trichotomy v u with hlt | heq | hgt
  · have := HR_strictMono hpos hne (le_of_lt hv0) hlt hu_lt1
    linarith
  · exact heq
  · have := HR_strictMono hpos hne (le_of_lt hu_pos) hgt hv1
    linarith

/-- HR sig u = 1 在实数上的等价展开：∑' j, P_sig(j) * u^j = (u * (1 - u))⁻¹ -/
private lemma tsum_sigPolyVal_of_HR_eq_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hHR : HR sig u = 1) :
    (∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) = (u * (1 - u))⁻¹ := by
  have hunorm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have hC := HC_eq_mul_FC hpos hne hunorm
  rw [HC_ofReal, hHR] at hC
  unfold FC at hC
  have htsum_cast :
      (∑' j : ℕ, (sigPolyVal sig j : ℂ) * (u : ℂ) ^ j) =
        ((∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp
  rw [htsum_cast] at hC
  have hR : (1 : ℝ) = u * ((1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) := by
    exact_mod_cast hC
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_ne : 1 - u ≠ 0 := by linarith
  field_simp at hR ⊢
  linarith

/-! ### 三、Granvik 矩阵 B(N) 谱半径的精确刻画 -/

private lemma mem_spectrum_matrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · have h1 : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A).mulVec v = μ • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmul
    exact hmul.symm
  · rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]

private lemma B_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℂ) :
    (B N).mulVec v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + v ⟨N - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N ⟨0, by omega⟩ j * v j =
        ∑ j : Fin N,
          if j = ⟨0, by omega⟩ then v ⟨0, by omega⟩
          else if j = ⟨N - 1, by omega⟩ then v ⟨N - 1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [if_pos hjN, if_pos rfl, one_mul, if_neg hj_ne0, if_pos hj_eq, hj_eq]
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hdvd1 : j.val + 1 ∣ 1 := by rw [hj0]
        rw [if_neg hjN, if_pos hdvd1, one_mul, if_pos hj_eq, hj_eq]
      · have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        have hj_neN : j ≠ ⟨N - 1, by omega⟩ := fun h => hjN (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        have hndvd : ¬ (j.val + 1 ∣ 1) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [if_neg hjN, if_neg hndvd, zero_mul, if_neg hj_ne0, if_neg hj_neN]
  rw [h1]
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  simp only [ite_true]
  congr 1
  rw [Finset.sum_eq_single_of_mem ⟨N - 1, by omega⟩
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  · simp [hne.symm]
  · intro j hj hneN
    have hne0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
    simp [hne0, hneN]

/-- 将向量 v : Fin N → ℂ 延拓为 1-based 自然数函数，避免 Fin 下标依赖 -/
private def vNat {N : ℕ} (v : Fin N → ℂ) (d : ℕ) : ℂ :=
  if h : 1 ≤ d ∧ d ≤ N then v ⟨d - 1, by omega⟩ else 0

private lemma vNat_of_fin {N : ℕ} (v : Fin N → ℂ) (j : Fin N) : vNat v (j.val + 1) = v j := by
  unfold vNat
  rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
  congr 1

private lemma B_mulVec_pos {N : ℕ} (v : Fin N → ℂ) (i : Fin N) (hi : 0 < i.val) :
    (B N).mulVec v i = ∑ d ∈ (i.val + 1).divisors.erase N, vNat v d := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N i j * v j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1), v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hi0 : i.val ≠ 0 := by omega
      simp [hjN, hi0]
    · by_cases hdvd : j.val + 1 ∣ i.val + 1
      · simp [hjN, hdvd]
      · simp [hjN, hdvd]
  rw [h1]
  have hbij :
      (Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1)).image
        (fun j : Fin N => j.val + 1) = (i.val + 1).divisors.erase N := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨j, ⟨hjN, hdvd⟩, rfl⟩
      exact ⟨hjN, hdvd, Nat.succ_ne_zero _⟩
    · rintro ⟨hdN, hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_dvd_iff] at hdvd; exact Nat.succ_ne_zero _ hdvd
      have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hdlt : d - 1 < N := by omega
      have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      exact ⟨⟨d - 1, hdlt⟩, ⟨by dsimp; omega, by dsimp; rwa [hd_sub]⟩, by dsimp; exact hd_sub⟩
  have hinj : Set.InjOn (fun j : Fin N => j.val + 1)
      ((Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1) : Finset (Fin N)) :
        Set (Fin N)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← hbij, Finset.sum_image (f := vNat v) hinj]
  refine Finset.sum_congr rfl fun j _ => (vNat_of_fin v j).symm

/-- N = 1 时，B 1 = 1，谱半径 b 1 = 1 -/
private lemma b_one : OMA.S_oeis_a275345.b 1 = 1 := by
  have hB1 : B 1 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B]
  have hspec : spectrum ℂ (B 1) = {1} := by
    ext μ
    rw [mem_spectrum_matrix_iff, Set.mem_singleton_iff, hB1]
    constructor
    · rintro ⟨v, hv, hmul⟩
      rw [Matrix.one_mulVec] at hmul
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      have h0 := congrFun hmul 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_right_cancel₀ hv0 (by rw [one_mul]; exact h0)).symm
    · rintro rfl
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
      rw [Matrix.one_mulVec, one_smul]
  unfold OMA.S_oeis_a275345.b spectralRadius
  rw [hspec]
  simp

/-- 对任意 N ≥ 2，若 u ∈ (0, 1) 满足 HR (signature N) u = 1，则谱半径 b N = u⁻¹ -/
private lemma b_eq_inv_of_HR_eq_one {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hHR : HR (signature N) u = 1) :
    OMA.S_oeis_a275345.b N = u⁻¹ := by
  have hN_pos : 0 < N := by omega
  have hsig_ne : signature N ≠ 0 := by
    intro h0; have := (signature_eq_zero_iff hN_pos).mp h0; omega
  have hsig_pos : ∀ e ∈ signature N, 1 ≤ e := fun _ => signature_pos
  have huC_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)
  -- 第一步：构造特征值 u⁻¹ 的显式非零特征向量，证 u⁻¹ ∈ spectrum ℂ (B N)
  have hmem : ((u⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ (B N) := by
    rw [mem_spectrum_matrix_iff]
    let v : Fin N → ℂ := fun i =>
      if i.val + 1 = N then ((u⁻¹ - 1 : ℝ) : ℂ) else FC (signature (i.val + 1)) (u : ℂ)
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      dsimp [v]
      have h0N : (0 : ℕ) + 1 ≠ N := by omega
      rw [if_neg h0N, signature_one, FC_empty huC_norm]
    refine ⟨v, fun h0 => one_ne_zero (hv0.symm.trans (congrFun h0 ⟨0, by omega⟩)), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      subst hi_eq
      rw [B_mulVec_zero hN v, hv0]
      have hvN : v ⟨N - 1, by omega⟩ = ((u⁻¹ - 1 : ℝ) : ℂ) := by
        dsimp [v]; rw [if_pos (by omega)]
      rw [hvN]
      push_cast; ring
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [B_mulVec_pos v i hi_pos]
      have hvNat_eq : ∀ d ∈ (i.val + 1).divisors.erase N,
          vNat v d = FC (signature d) (u : ℂ) := by
        intro d hd
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ i.val + 1 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
        have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hddvd
        have hdleN : d ≤ N := le_trans hdle i.isLt
        unfold vNat
        rw [dif_pos ⟨hdpos, hdleN⟩]
        dsimp [v]
        have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
        rw [hsub, if_neg hdN]
      rw [Finset.sum_congr rfl hvNat_eq]
      by_cases hiN : i.val + 1 = N
      · have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
        rw [hiN]
        have hsum_all := sum_divisors_FC hN huC_ne huC_norm
        have hsum_erase :
            ∑ d ∈ N.divisors.erase N, FC (signature d) (u : ℂ) =
              ((u : ℂ)⁻¹ - 1) * FC (signature N) (u : ℂ) := by
          have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) (u : ℂ)) hNmem
          rw [hsum_all] at hadd
          linear_combination hadd
        have hFC_N : FC (signature N) (u : ℂ) = (u : ℂ)⁻¹ := by
          have hHC := HC_eq_mul_FC hsig_pos hsig_ne huC_norm
          rw [HC_ofReal, hHR] at hHC
          have h1 : (1 : ℂ) = (u : ℂ) * FC (signature N) (u : ℂ) := by simpa using hHC
          field_simp [huC_ne]
          rw [mul_comm]
          exact h1.symm
        rw [hsum_erase, hFC_N]
        dsimp [v]
        rw [if_pos hiN]
        push_cast; ring
      · have hNnot : N ∉ (i.val + 1).divisors := by
          intro hmemN
          have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
          omega
        rw [Finset.erase_eq_of_notMem hNnot, sum_divisors_FC (by omega) huC_ne huC_norm]
        dsimp [v]
        rw [if_neg hiN]
        push_cast; rfl
  -- 第二步：对任意 μ ∈ spectrum ℂ (B N)，证 ‖μ‖ ≤ u⁻¹
  have hub : ∀ μ ∈ spectrum ℂ (B N), ‖μ‖ ≤ u⁻¹ := by
    intro μ hμ
    by_cases hle1 : ‖μ‖ ≤ 1
    · have h1u : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr (le_of_lt hu1)
      exact le_trans hle1 h1u
    · push Not at hle1
      have hμ_ne0 : μ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle1; linarith
      have hμ_ne1 : μ ≠ 1 := by
        intro h1; rw [h1, norm_one] at hle1; linarith
      let w : ℂ := μ⁻¹
      have hw_ne0 : w ≠ 0 := inv_ne_zero hμ_ne0
      have hw_lt1 : ‖w‖ < 1 := by
        dsimp [w]
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hle1
      obtain ⟨v, hv_ne, hmul⟩ := (mem_spectrum_matrix_iff (B N) μ).mp hμ
      -- 强归纳证对所有 i < N - 1，v i = v 0 * FC (signature (i + 1)) w
      have hind : ∀ k : ℕ, (hk : k + 1 < N) →
          v ⟨k, by omega⟩ = v ⟨0, by omega⟩ * FC (signature (k + 1)) w := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          cases k with
          | zero =>
            rw [show (0 : ℕ) + 1 = 1 from rfl, signature_one, FC_empty hw_lt1, mul_one]
          | succ k =>
            have hrow := congrFun hmul ⟨k + 1, by omega⟩
            simp only [Pi.smul_apply, smul_eq_mul] at hrow
            rw [B_mulVec_pos v ⟨k + 1, by omega⟩ (Nat.succ_pos k)] at hrow
            have hNnot : N ∉ (k + 2).divisors := by
              intro hmemN
              have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
              omega
            rw [Finset.erase_eq_of_notMem hNnot] at hrow
            have hself_mem : k + 2 ∈ (k + 2).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero _⟩
            rw [← Finset.add_sum_erase _ _ hself_mem] at hrow
            have hv_self : vNat v (k + 2) = v ⟨k + 1, by omega⟩ := vNat_of_fin v ⟨k + 1, by omega⟩
            rw [hv_self] at hrow
            have hproper :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), vNat v d =
                  v ⟨0, by omega⟩ * ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_ne : d ≠ k + 2 := (Finset.mem_erase.mp hd).1
              have hddvd : d ∣ k + 2 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
              have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
              have hdlt : d < k + 2 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) hddvd) hd_ne
              unfold vNat
              rw [dif_pos ⟨hdpos, by omega⟩]
              have hih := ih (d - 1) (by omega) (by omega)
              simpa [Nat.sub_add_cancel hdpos] using hih
            rw [hproper] at hrow
            have hsum_all := sum_divisors_FC (n := k + 2) (by omega) hw_ne0 hw_lt1
            have hw_inv : w⁻¹ = μ := inv_inv μ
            rw [hw_inv] at hsum_all
            have hsum_er :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w =
                  (μ - 1) * FC (signature (k + 2)) w := by
              have hadd := Finset.add_sum_erase (k + 2).divisors (fun d => FC (signature d) w) hself_mem
              rw [hsum_all] at hadd
              linear_combination hadd
            rw [hsum_er] at hrow
            have hdiff : (μ - 1) * v ⟨k + 1, by omega⟩ =
                (μ - 1) * (v ⟨0, by omega⟩ * FC (signature (k + 2)) w) := by
              linear_combination -hrow
            exact mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne1) hdiff
      -- 由第 0 行得 v (N - 1) = (μ - 1) * v 0，从而 v 0 ≠ 0
      have hrow0 := congrFun hmul ⟨0, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrow0
      rw [B_mulVec_zero hN v] at hrow0
      have hvN_eq : v ⟨N - 1, by omega⟩ = (μ - 1) * v ⟨0, by omega⟩ := by
        linear_combination hrow0
      have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
        intro hv0
        apply hv_ne
        funext i
        by_cases hiN : i.val + 1 = N
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hvN_eq, hv0, mul_zero]; rfl
        · have hi_lt : i.val + 1 < N := by omega
          have := hind i.val hi_lt
          simpa [hv0] using this
      -- 由第 N - 1 行得 HC (signature N) w = 1
      have hrowN := congrFun hmul ⟨N - 1, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrowN
      rw [B_mulVec_pos v ⟨N - 1, by omega⟩ (by dsimp; omega)] at hrowN
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hrowN
      have hproperN :
          ∑ d ∈ N.divisors.erase N, vNat v d =
            v ⟨0, by omega⟩ * ∑ d ∈ N.divisors.erase N, FC (signature d) w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact hN_pos.ne' hddvd
        have hdlt : d < N := lt_of_le_of_ne (Nat.le_of_dvd hN_pos hddvd) hdN
        unfold vNat
        rw [dif_pos ⟨hdpos, by omega⟩]
        have hih := hind (d - 1) (by omega)
        simpa [Nat.sub_add_cancel hdpos] using hih
      rw [hproperN] at hrowN
      have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
      have hsum_allN := sum_divisors_FC hN hw_ne0 hw_lt1
      have hw_inv : w⁻¹ = μ := inv_inv μ
      rw [hw_inv] at hsum_allN
      have hsum_erN :
          ∑ d ∈ N.divisors.erase N, FC (signature d) w = (μ - 1) * FC (signature N) w := by
        have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) w) hNmem
        rw [hsum_allN] at hadd
        linear_combination hadd
      rw [hsum_erN, hvN_eq] at hrowN
      have hFC_eq : FC (signature N) w = μ := by
        have hmul_cancel : (v ⟨0, by omega⟩ * (μ - 1)) * FC (signature N) w =
            (v ⟨0, by omega⟩ * (μ - 1)) * μ := by
          linear_combination hrowN
        exact mul_left_cancel₀ (mul_ne_zero hv0_ne (sub_ne_zero.mpr hμ_ne1)) hmul_cancel
      have hHC_one : HC (signature N) w = 1 := by
        rw [HC_eq_mul_FC hsig_pos hsig_ne hw_lt1, hFC_eq]
        dsimp [w]
        exact inv_mul_cancel₀ hμ_ne0
      have hHR_ge : 1 ≤ HR (signature N) ‖w‖ := by
        calc
          (1 : ℝ) = ‖HC (signature N) w‖ := by rw [hHC_one, norm_one]
          _ ≤ HR (signature N) ‖w‖ := norm_HC_le_HR (signature N) hw_lt1
      have hu_le_w : u ≤ ‖w‖ := by
        by_contra hlt
        push Not at hlt
        have := HR_strictMono hsig_pos hsig_ne (norm_nonneg w) hlt hu1
        linarith
      have hnorm_w : ‖w‖ = ‖μ‖⁻¹ := norm_inv μ
      rw [hnorm_w] at hu_le_w
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
      calc
        ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ u⁻¹ := inv_anti₀ hu0 hu_le_w
  -- 第三步：合并上下界得到 spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹)
  have hsr : spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup₂_le fun μ hμ => ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hub μ hμ)
    · have hle := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (B N)) => (‖μ‖₊ : ENNReal))
        ((u⁻¹ : ℝ) : ℂ) hmem
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu0))] at hle
      exact hle
  unfold OMA.S_oeis_a275345.b
  rw [hsr, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hu0))]

/-- 推论（反向）：若正整数 M, N 素数签名相同，则谱半径相等 b M = b N -/
private lemma b_eq_of_signature_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hsig : signature M = signature N) :
    OMA.S_oeis_a275345.b M = OMA.S_oeis_a275345.b N := by
  by_cases hM1 : M = 1
  · subst hM1
    have hN1 : N = 1 := (signature_eq_zero_iff hN).mp (hsig.symm.trans signature_one)
    subst hN1; rfl
  · have hM2 : 2 ≤ M := by omega
    have hsig_ne : signature M ≠ 0 := fun h0 => hM1 ((signature_eq_zero_iff hM).mp h0)
    have hN1 : N ≠ 1 := fun h1 => hsig_ne (hsig.trans (h1 ▸ signature_one))
    have hN2 : 2 ≤ N := by omega
    obtain ⟨u, ⟨hu0, hu1, hHR⟩, _⟩ := exists_unique_HR_root (fun _ => signature_pos) hsig_ne
    rw [b_eq_inv_of_HR_eq_one hM2 hu0 hu1 hHR,
      b_eq_inv_of_HR_eq_one hN2 hu0 hu1 (hsig ▸ hHR)]

/-! ### 四、沿 k = 5t 的指数分离与单射衰减率 rho(j) = j^5 / 4^j -/

private noncomputable def rho (j : ℕ) : ℝ := (j : ℝ) ^ 5 / (4 : ℝ) ^ j

private lemma rho_pos {j : ℕ} (hj : 1 ≤ j) : 0 < rho j := by
  unfold rho
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  positivity

private lemma rho_succ_lt {j : ℕ} (hj : 4 ≤ j) : rho (j + 1) < rho j := by
  unfold rho
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((j + 1 : ℕ) : ℝ) ^ 5 < 4 * (j : ℝ) ^ 5 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hj
    push_cast
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [sq_nonneg ((t : ℝ) ^ 2), sq_nonneg (t : ℝ)]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  calc
    ((j + 1 : ℕ) : ℝ) ^ 5 * (4 : ℝ) ^ j
        < (4 * (j : ℝ) ^ 5) * (4 : ℝ) ^ j := mul_lt_mul_of_pos_right h1 h4pos
    _ = (j : ℝ) ^ 5 * (4 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private lemma rho_antitone_ge4 : ∀ {j₁ j₂ : ℕ}, 4 ≤ j₁ → j₁ ≤ j₂ → rho j₂ ≤ rho j₁ := by
  intro j₁ j₂ h4 hle
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact le_trans (le_of_lt (rho_succ_lt (le_trans h4 hm))) ih

private lemma rho_strictAnti_ge4 {j₁ j₂ : ℕ} (h4 : 4 ≤ j₁) (hlt : j₁ < j₂) :
    rho j₂ < rho j₁ := by
  have hle : j₁ + 1 ≤ j₂ := hlt
  exact lt_of_le_of_lt (rho_antitone_ge4 (by omega) hle) (rho_succ_lt h4)

private lemma rho_vals :
    rho 9 < rho 1 ∧ rho 1 < rho 8 ∧ rho 8 < rho 7 ∧ rho 7 < rho 6 ∧
    rho 6 < rho 2 ∧ rho 2 < rho 5 ∧ rho 5 < rho 3 ∧ rho 3 < rho 4 ∧ rho 4 = 4 := by
  unfold rho
  norm_num

/-- rho 在正整数上严格单射，且在 j = 4 处取得唯一最大值 4 -/
private lemma rho_inj_pos {j₁ j₂ : ℕ} (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) (heq : rho j₁ = rho j₂) :
    j₁ = j₂ := by
  have hv := rho_vals
  by_cases ha : j₁ ≤ 8 <;> by_cases hb : j₂ ≤ 8
  · interval_cases j₁ <;> interval_cases j₂ <;> first | rfl | (unfold rho at heq; norm_num at heq)
  · have hge9 : 9 ≤ j₂ := by omega
    have hle9 : rho j₂ ≤ rho 9 := rho_antitone_ge4 (by omega) hge9
    have hge1 : rho 1 ≤ rho j₁ := by
      interval_cases j₁ <;> linarith
    linarith
  · have hge9 : 9 ≤ j₁ := by omega
    have hle9 : rho j₁ ≤ rho 9 := rho_antitone_ge4 (by omega) hge9
    have hge1 : rho 1 ≤ rho j₂ := by
      interval_cases j₂ <;> linarith
    linarith
  · have h4a : 4 ≤ j₁ := by omega
    have h4b : 4 ≤ j₂ := by omega
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact False.elim ((ne_of_lt (rho_strictAnti_ge4 h4a hlt)) heq.symm)
    · rfl
    · exact False.elim ((ne_of_lt (rho_strictAnti_ge4 h4b hgt)) heq)

private lemma rho_le_rho3_of_ne_four {j : ℕ} (hj : 1 ≤ j) (hne : j ≠ 4) :
    rho j ≤ rho 3 := by
  have hv := rho_vals
  by_cases h8 : j ≤ 8
  · interval_cases j <;> first | exact absurd rfl hne | linarith
  · exact le_trans (rho_antitone_ge4 (j₁ := 9) (by omega) (by omega)) (by linarith)

private lemma rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  have hsum : Summable rho := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (r := (4 : ℝ)⁻¹) 5 (by norm_num)
    refine h.congr fun j => ?_
    unfold rho
    rw [inv_pow, div_eq_mul_inv]
  exact hsum.tendsto_atTop_zero

/-- 对任意签名 sig，加权尾项 ∑' j, P_sig(j) * (rho j)^2 * 2^j 收敛 -/
private lemma summable_tail_weight (sig : Multiset ℕ) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℝ) * (rho j) ^ 2 * (2 : ℝ) ^ j) := by
  let S := sig.sum
  have hbound : Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ (S + 10) * ((1 / 8 : ℝ)) ^ j) :=
    summable_add_pow_mul_geom S (S + 10) (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  have hP : (sigPolyVal sig j : ℝ) ≤ ((j + S : ℕ) : ℝ) ^ S := by
    exact_mod_cast sigPolyVal_le_pow sig j
  have hj10 : (j : ℝ) ^ 10 ≤ ((j + S : ℕ) : ℝ) ^ 10 := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_add_right j S) 10
  have hrw : (rho j) ^ 2 * (2 : ℝ) ^ j = (j : ℝ) ^ 10 * (1 / 8 : ℝ) ^ j := by
    unfold rho
    rw [div_pow, ← pow_mul, one_div, inv_pow]
    have h16 : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have h8 : (16 : ℝ) ^ j = (2 : ℝ) ^ j * (8 : ℝ) ^ j := by
      rw [← mul_pow]; norm_num
    rw [h16, h8]
    have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    have h8ne : (8 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  rw [mul_assoc, hrw, pow_add]
  calc
    (sigPolyVal sig j : ℝ) * ((j : ℝ) ^ 10 * (1 / 8 : ℝ) ^ j)
        = (sigPolyVal sig j : ℝ) * (j : ℝ) ^ 10 * (1 / 8 : ℝ) ^ j := by ring
    _ ≤ ((j + S : ℕ) : ℝ) ^ S * ((j + S : ℕ) : ℝ) ^ 10 * (1 / 8 : ℝ) ^ j := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hP hj10 (by positivity) (by positivity)

/-! ### 五、多项式求值恒等与重数提取：∀ j ≥ 1, P_a(j) = P_b(j) → sig a = sig b -/

/-- 素数签名对应的有理系数多项式 -/
private noncomputable def sigPoly (sig : Multiset ℕ) : Polynomial ℚ :=
  (sig.map fun e =>
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))).prod

private lemma eval_prod_range_add (e j : ℕ) (hj : 1 ≤ j) :
    (∏ i ∈ Finset.range e, ((j : ℚ) + (i : ℚ))) =
      (e.factorial : ℚ) * ((e + j - 1).choose e : ℚ) := by
  have hnat :
      ∏ i ∈ Finset.range e, (j + i) = (e + j - 1).descFactorial e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (e + 1 + j - 1).descFactorial (e + 1) =
          (e + j - 1).descFactorial e * (j + e) := by
        have hstep := Nat.descFactorial_succ (e + j) e
        -- (e + j).descFactorial (e + 1) = (e + j - e) * (e + j).descFactorial e
        -- 用倒序下降阶乘更容易：直接对 e 归纳证明 (e + j).descFactorial (e + 1) = (e + j) * (e + j - 1).descFactorial e
        rw [show e + 1 + j - 1 = e + j by omega]
        have hsucc := Nat.succ_descFactorial_succ (e + j - 1) e
        rw [show e + j - 1 + 1 = e + j by omega] at hsucc
        -- Nat.succ_descFactorial_succ : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k
        rw [hsucc, mul_comm]
        congr 1; omega
      exact h1.symm
  have hchoose := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
  rw [hchoose] at hnat
  have hq : ((∏ i ∈ Finset.range e, (j + i) : ℕ) : ℚ) =
      ((e.factorial * (e + j - 1).choose e : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_mul] using hq

private lemma sigPoly_eval_nat (sig : Multiset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (sigPoly sig).eval (j : ℚ) = (sigPolyVal sig j : ℚ) := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly, sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    unfold sigPoly
    rw [Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul]
    have hih : (sigPoly s).eval (j : ℚ) = (sigPolyVal s j : ℚ) := ih
    rw [show (Multiset.map (fun e => C (↑e.factorial)⁻¹ * ∏ i ∈ Finset.range e, (X + C ↑i)) s).prod =
        sigPoly s from rfl, hih]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [eval_prod_range_add e j hj]
    have hfac0 : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
    push_cast
    field_simp

private lemma sigPoly_eq_of_eval_eq {s₁ s₂ : Multiset ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    sigPoly s₁ = sigPoly s₂ := by
  by_contra hne
  let P : Polynomial ℚ := sigPoly s₁ - sigPoly s₂
  have hPne : P ≠ 0 := sub_ne_zero.mpr hne
  let R : Finset ℚ := (Finset.Icc 1 (P.natDegree + 1)).image (fun j : ℕ => (j : ℚ))
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) (Finset.Icc 1 (P.natDegree + 1) : Set ℕ) :=
    fun _ _ _ _ heq => Nat.cast_injective heq
  have hRcard : R.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot, Polynomial.eval_sub,
      sigPoly_eval_nat s₁ hj1, sigPoly_eval_nat s₂ hj1, h j hj1, sub_self]
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma factor_ne_zero (e : ℕ) :
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ)) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h

private lemma sigPoly_ne_zero (sig : Multiset ℕ) : sigPoly sig ≠ 0 := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    unfold sigPoly at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (factor_ne_zero e) ih

private lemma rootMultiplicity_X_add_C_neg (i r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      if i = r then 1 else 0 := by
  have heq : Polynomial.X + Polynomial.C (i : ℚ) = Polynomial.X - Polynomial.C (-(i : ℚ)) := by
    simp [sub_neg_eq_add]
  rw [heq]
  by_cases hir : i = r
  · subst hir
    rw [if_pos rfl, Polynomial.rootMultiplicity_X_sub_C_self]
  · rw [if_neg hir, Polynomial.rootMultiplicity_X_sub_C]
    have hne : -(r : ℚ) ≠ -(i : ℚ) := by
      intro h
      have h1 : (r : ℚ) = (i : ℚ) := neg_inj.mp h
      exact hir (Nat.cast_injective h1).symm
    simp [hne]

private lemma rootMultiplicity_factor (e r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ))
      (Polynomial.C ((e.factorial : ℚ)⁻¹) *
        ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) =
      if r < e then 1 else 0 := by
  have hc_ne : Polynomial.C ((e.factorial : ℚ)⁻¹) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  have hprod_ne : (∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne hprod_ne),
    Polynomial.rootMultiplicity_C, zero_add]
  have hsum : ∀ n : ℕ,
      Polynomial.rootMultiplicity (-(r : ℚ))
        (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) =
      ∑ i ∈ Finset.range n,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 : (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
        simpa [sub_neg_eq_add] using h
      have h2 : (Polynomial.X + Polynomial.C (n : ℚ)) ≠ 0 := by
        have h := Polynomial.X_sub_C_ne_zero (-(n : ℚ))
        simpa [sub_neg_eq_add] using h
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2), ih]
  rw [hsum e]
  have hcongr :
      ∑ i ∈ Finset.range e,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      ∑ i ∈ Finset.range e, if i = r then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => rootMultiplicity_X_add_C_neg i r
  rw [hcongr]
  simp [Finset.sum_ite_eq']

private lemma rootMultiplicity_sigPoly (sig : Multiset ℕ) (r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (sigPoly sig) =
      (sig.filter (fun e => r < e)).card := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    have hcons : sigPoly (e ::ₘ s) =
        (Polynomial.C ((e.factorial : ℚ)⁻¹) *
          ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) * sigPoly s := by
      unfold sigPoly
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [hcons, Polynomial.rootMultiplicity_mul (mul_ne_zero (factor_ne_zero e) (sigPoly_ne_zero s)),
      rootMultiplicity_factor e r, ih, Multiset.filter_cons]
    by_cases hre : r < e
    · simp [hre, add_comm]
    · simp [hre]

private lemma signature_eq_of_sigPolyVal_eq {s₁ s₂ : Multiset ℕ}
    (hp₁ : ∀ e ∈ s₁, 1 ≤ e) (hp₂ : ∀ e ∈ s₂, 1 ≤ e)
    (heval : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    s₁ = s₂ := by
  have hpoly : sigPoly s₁ = sigPoly s₂ := sigPoly_eq_of_eval_eq heval
  have htail : ∀ r : ℕ, (s₁.filter (fun e => r < e)).card = (s₂.filter (fun e => r < e)).card := by
    intro r
    rw [← rootMultiplicity_sigPoly s₁ r, ← rootMultiplicity_sigPoly s₂ r, hpoly]
  ext e
  cases e with
  | zero =>
    have h1 : 0 ∉ s₁ := fun h => by have := hp₁ 0 h; omega
    have h2 : 0 ∉ s₂ := fun h => by have := hp₂ 0 h; omega
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  | succ e =>
    have hsplit : ∀ s : Multiset ℕ,
        (s.filter (fun x => e < x)).card = s.count (e + 1) + (s.filter (fun x => e + 1 < x)).card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
        by_cases hx1 : e + 1 < x
        · have hx0 : e < x := by omega
          have hne : e + 1 ≠ x := by omega
          simp [hx1, hx0, hne, ih]; omega
        · by_cases hx0 : e < x
          · have heq : e + 1 = x := by omega
            simp [← heq, ih]; omega
          · have hne : e + 1 ≠ x := by omega
            simp [hx1, hx0, hne, ih]
    have h1 := hsplit s₁
    have h2 := hsplit s₂
    have ht0 := htail e
    have ht1 := htail (e + 1)
    omega

/-! ### 六、主定理前向证明（拆分为 3 个独立引理以避免单声明心跳超限） -/

/-- 子引理 6.1：沿 k = 5t 的 u t 满足基本方程及一致上界 u t * 4^t ≤ 2 -/
private lemma u_seq_props {sa sb : Multiset ℕ} {m n : ℕ → ℕ}
    (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (hsm : ∀ k, signature (m k) = sa + Multiset.replicate k 1)
    (hsn : ∀ k, signature (n k) = sb + Multiset.replicate k 1)
    (hb_eq : ∀ k, OMA.S_oeis_a275345.b (m k) = OMA.S_oeis_a275345.b (n k)) :
    let u : ℕ → ℝ := fun t => (OMA.S_oeis_a275345.b (m (5 * t)))⁻¹
    (∀ t : ℕ, 1 ≤ t →
      0 < u t ∧ u t < 4 / 5 ∧ u t * (4 : ℝ) ^ t ≤ 2 ∧
      (∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) = (u t * (1 - u t))⁻¹ ∧
      (∑' j : ℕ, (sigPolyVal sb j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) = (u t * (1 - u t))⁻¹) := by
  intro u t ht
  have hm_ne1 : m (5 * t) ≠ 1 := by
    intro h1
    have hcard := congrArg Multiset.card (hsm (5 * t))
    rw [h1, signature_one] at hcard
    simp at hcard
    omega
  have hn_ne1 : n (5 * t) ≠ 1 := by
    intro h1
    have hcard := congrArg Multiset.card (hsn (5 * t))
    rw [h1, signature_one] at hcard
    simp at hcard
    omega
  have hm2 : 2 ≤ m (5 * t) := by have := hm (5 * t); omega
  have hn2 : 2 ≤ n (5 * t) := by have := hn (5 * t); omega
  have hsm_ne : signature (m (5 * t)) ≠ 0 := fun h0 => hm_ne1 ((signature_eq_zero_iff (hm _)).mp h0)
  have hsn_ne : signature (n (5 * t)) ≠ 0 := fun h0 => hn_ne1 ((signature_eq_zero_iff (hn _)).mp h0)
  obtain ⟨u₁, ⟨hu1_0, hu1_1, hHR1⟩, _⟩ := exists_unique_HR_root (fun _ => signature_pos) hsm_ne
  obtain ⟨u₂, ⟨hu2_0, hu2_1, hHR2⟩, _⟩ := exists_unique_HR_root (fun _ => signature_pos) hsn_ne
  have hbm : OMA.S_oeis_a275345.b (m (5 * t)) = u₁⁻¹ := b_eq_inv_of_HR_eq_one hm2 hu1_0 hu1_1 hHR1
  have hbn : OMA.S_oeis_a275345.b (n (5 * t)) = u₂⁻¹ := b_eq_inv_of_HR_eq_one hn2 hu2_0 hu2_1 hHR2
  have hu_eq1 : u t = u₁ := by dsimp [u]; rw [hbm, inv_inv]
  have hu_eq2 : u t = u₂ := by dsimp [u]; rw [hb_eq (5 * t), hbn, inv_inv]
  have hu0 : 0 < u t := hu_eq1 ▸ hu1_0
  have hu_lt45 : u t < 4 / 5 := by
    rw [hu_eq1]
    by_contra hge
    push Not at hge
    have h1 : 1 < HR (signature (m (5 * t))) (4 / 5) :=
      HR_four_fifths_gt_one (fun _ => signature_pos) hsm_ne
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at h1; linarith
    · have := HR_strictMono (fun _ => signature_pos) hsm_ne (by norm_num) hgt hu1_1
      linarith
  have hts1 := tsum_sigPolyVal_of_HR_eq_one (fun _ => signature_pos) hsm_ne hu1_0 hu1_1 hHR1
  have hts2 := tsum_sigPolyVal_of_HR_eq_one (fun _ => signature_pos) hsn_ne hu2_0 hu2_1 hHR2
  have hrw1 :
      (∑' j : ℕ, (sigPolyVal (signature (m (5 * t))) j : ℝ) * u₁ ^ j) =
        ∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
    refine tsum_congr fun j => ?_
    rw [hsm (5 * t), sigPolyVal_add, sigPolyVal_replicate_one, hu_eq1]
    push_cast; ring
  have hrw2 :
      (∑' j : ℕ, (sigPolyVal (signature (n (5 * t))) j : ℝ) * u₂ ^ j) =
        ∑' j : ℕ, (sigPolyVal sb j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
    refine tsum_congr fun j => ?_
    rw [hsn (5 * t), sigPolyVal_add, sigPolyVal_replicate_one, hu_eq2]
    push_cast; ring
  rw [hrw1, ← hu_eq1] at hts1
  rw [hrw2, ← hu_eq2] at hts2
  have hu_upper : u t * (4 : ℝ) ^ t ≤ 2 := by
    have hsum1 : Summable (fun j : ℕ => (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
      have hs := summable_sigPolyVal_norm (signature (m (5 * t))) (le_of_lt hu0) (lt_trans hu_lt45 (by norm_num))
      refine hs.congr fun j => ?_
      rw [hsm (5 * t), sigPolyVal_add, sigPolyVal_replicate_one]
      push_cast; ring
    have hterm4 :
        (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 ≤ (u t * (1 - u t))⁻¹ := by
      rw [← hts1]
      exact hsum1.le_tsum 4 fun j _ => by positivity
    have hPa4 : (1 : ℝ) ≤ (sigPolyVal sa 4 : ℝ) := by exact_mod_cast sigPolyVal_pos (sig := sa) (by omega)
    have hinv_le : (u t * (1 - u t))⁻¹ ≤ 5 / u t := by
      rw [div_eq_mul_inv, mul_inv]
      have h5 : (1 - u t)⁻¹ ≤ 5 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc
        (u t)⁻¹ * (1 - u t)⁻¹ ≤ (u t)⁻¹ * 5 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 5 * (u t)⁻¹ := mul_comm _ _
    have hpow5 : (u t * (4 : ℝ) ^ t) ^ 5 ≤ 5 := by
      have hle : (4 : ℝ) ^ (5 * t) * (u t) ^ 4 ≤ 5 / u t := by
        calc
          (4 : ℝ) ^ (5 * t) * (u t) ^ 4 = 1 * ((4 : ℝ) ^ (5 * t) * (u t) ^ 4) := (one_mul _).symm
          _ ≤ (sigPolyVal sa 4 : ℝ) * ((4 : ℝ) ^ (5 * t) * (u t) ^ 4) :=
            mul_le_mul_of_nonneg_right hPa4 (by positivity)
          _ = (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 := by ring
          _ ≤ (u t * (1 - u t))⁻¹ := hterm4
          _ ≤ 5 / u t := hinv_le
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hu0)
      have hlhs : u t * ((4 : ℝ) ^ (5 * t) * (u t) ^ 4) = (u t * (4 : ℝ) ^ t) ^ 5 := by
        rw [mul_pow, ← pow_mul, mul_comm t 5]; ring
      have hrhs : u t * (5 / u t) = 5 := mul_div_cancel₀ 5 (ne_of_gt hu0)
      linarith
    by_contra hgt
    push Not at hgt
    have h32 : (32 : ℝ) < (u t * (4 : ℝ) ^ t) ^ 5 := by
      calc
        (32 : ℝ) = 2 ^ 5 := by norm_num
        _ < (u t * (4 : ℝ) ^ t) ^ 5 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  exact ⟨hu0, hu_lt45, hu_upper, hts1, hts2⟩

/-- 辅助求和可加性：P_s(j) * j^(5t) * u^j 在 0 ≤ u < 1 时可和 -/
private lemma summable_sig_pow5t (s : Multiset ℕ) (t : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigPolyVal s j : ℝ) * (j : ℝ) ^ (5 * t) * r ^ j) := by
  have hs := summable_sigPolyVal_norm (s + Multiset.replicate (5 * t) 1) hr0 hr1
  refine hs.congr fun j => ?_
  rw [sigPolyVal_add, sigPolyVal_replicate_one]
  push_cast; ring

/-- 子引理 6.2：证 u t * 4^t → α > 0 -/
private lemma u_mul_four_pow_tendsto (sa : Multiset ℕ) (u : ℕ → ℝ)
    (hu_props : ∀ t : ℕ, 1 ≤ t →
      0 < u t ∧ u t < 4 / 5 ∧ u t * (4 : ℝ) ^ t ≤ 2 ∧
      (∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) = (u t * (1 - u t))⁻¹) :
    ∃ α : ℝ, 0 < α ∧ Tendsto (fun t => u t * (4 : ℝ) ^ t) atTop (𝓝 α) := by
  have hu_tendsto_zero : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 2 * ((4 : ℝ)⁻¹) ^ t) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨hu0, _, hu2, _⟩ := hu_props t ht
      rw [Real.norm_of_nonneg (le_of_lt hu0), inv_pow]
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
      calc
        u t = (u t * (4 : ℝ) ^ t) * ((4 : ℝ) ^ t)⁻¹ := by field_simp
        _ ≤ 2 * ((4 : ℝ) ^ t)⁻¹ := mul_le_mul_of_nonneg_right hu2 (by positivity)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul 2
  have hPa4_pos : (0 : ℝ) < (sigPolyVal sa 4 : ℝ) := by
    exact_mod_cast sigPolyVal_pos (sig := sa) (by omega)
  let Ca : ℝ := ∑' j : ℕ, (sigPolyVal sa j : ℝ) * (rho j) ^ 2 * (2 : ℝ) ^ j
  have hCa_sum := summable_tail_weight sa
  have hrho3_nn : 0 ≤ rho 3 := le_of_lt (rho_pos (by omega))
  have herr_lim :
      Tendsto (fun t : ℕ =>
        u t * ∑' j : ℕ, if j = 4 then (0 : ℝ) else
          (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => (2 * Ca / (4 : ℝ) ^ 2) * (rho 3 / 4) ^ (t - 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with t ht
      obtain ⟨hu0, hu45, hu2, _⟩ := hu_props t (by omega)
      have hsum_main := summable_sig_pow5t sa t (le_of_lt hu0) (lt_trans hu45 (by norm_num))
      have hsum_err :
          Summable (fun j : ℕ => if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
        refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [positivity; exact le_rfl]) hsum_main
      have htsum_nonneg :
          0 ≤ ∑' j : ℕ, if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j :=
        tsum_nonneg fun j => by split_ifs <;> positivity
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hu0) htsum_nonneg)]
      have hterm_le : ∀ j : ℕ,
          (if j = 4 then (0 : ℝ) else (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) ≤
            (rho 3) ^ (t - 2) * ((sigPolyVal sa j : ℝ) * (rho j) ^ 2 * (2 : ℝ) ^ j) := by
        intro j
        by_cases hj4 : j = 4
        · rw [if_pos hj4]
          exact mul_nonneg (pow_nonneg hrho3_nn _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity))
        · rw [if_neg hj4]
          cases j with
          | zero =>
            have h5t : 5 * t ≠ 0 := by omega
            simp only [Nat.cast_zero, zero_pow h5t, mul_zero, zero_mul]
            exact mul_nonneg (pow_nonneg hrho3_nn _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by positivity))
          | succ j =>
            have hrle : rho (j + 1) ≤ rho 3 := rho_le_rho3_of_ne_four (Nat.succ_pos j) hj4
            have hrnn : 0 ≤ rho (j + 1) := le_of_lt (rho_pos (Nat.succ_pos j))
            have hsplit_t : (rho (j + 1)) ^ t = (rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel ht]
            have hrewrite :
                ((j + 1 : ℕ) : ℝ) ^ (5 * t) * (u t) ^ (j + 1) =
                  (rho (j + 1)) ^ t * (u t * (4 : ℝ) ^ t) ^ (j + 1) := by
              unfold rho
              rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              have hcomm : (4 : ℝ) ^ (t * (j + 1)) = (4 : ℝ) ^ ((j + 1) * t) := by rw [mul_comm]
              rw [hcomm]
              have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((j + 1) * t) := by positivity
              field_simp
            rw [mul_assoc, hrewrite, hsplit_t]
            have hu_pow : (u t * (4 : ℝ) ^ t) ^ (j + 1) ≤ (2 : ℝ) ^ (j + 1) :=
              pow_le_pow_left₀ (by positivity) hu2 (j + 1)
            have hr_pow : (rho (j + 1)) ^ (t - 2) ≤ (rho 3) ^ (t - 2) :=
              pow_le_pow_left₀ hrnn hrle (t - 2)
            calc
              (sigPolyVal sa (j + 1) : ℝ) *
                  ((rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 * (u t * (4 : ℝ) ^ t) ^ (j + 1))
                  ≤ (sigPolyVal sa (j + 1) : ℝ) *
                      ((rho 3) ^ (t - 2) * (rho (j + 1)) ^ 2 * (2 : ℝ) ^ (j + 1)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                    have h1 : (rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 ≤
                        (rho 3) ^ (t - 2) * (rho (j + 1)) ^ 2 :=
                      mul_le_mul_of_nonneg_right hr_pow (sq_nonneg _)
                    exact mul_le_mul h1 hu_pow (by positivity) (mul_nonneg (pow_nonneg hrho3_nn _) (sq_nonneg _))
              _ = (rho 3) ^ (t - 2) *
                    ((sigPolyVal sa (j + 1) : ℝ) * (rho (j + 1)) ^ 2 * (2 : ℝ) ^ (j + 1)) := by ring
      have hsum_le :
          (∑' j : ℕ, if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) ≤
            (rho 3) ^ (t - 2) * Ca := by
        rw [← tsum_mul_left]
        exact hsum_err.tsum_le_tsum hterm_le (hCa_sum.mul_left _)
      have hu_div : u t ≤ 2 / (4 : ℝ) ^ t := (le_div_iff₀ (by positivity)).mpr hu2
      have h4split : (4 : ℝ) ^ t = (4 : ℝ) ^ 2 * (4 : ℝ) ^ (t - 2) := by
        rw [← pow_add, add_comm, Nat.sub_add_cancel ht]
      calc
        u t * ∑' j : ℕ, (if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j)
            ≤ (2 / (4 : ℝ) ^ t) * ((rho 3) ^ (t - 2) * Ca) :=
              mul_le_mul hu_div hsum_le htsum_nonneg (by positivity)
        _ = (2 * Ca / (4 : ℝ) ^ 2) * (rho 3 / 4) ^ (t - 2) := by
          rw [h4split, div_pow]
          have h1 : (4 : ℝ) ^ (t - 2) ≠ 0 := by positivity
          field_simp
    · have hratio_lt1 : rho 3 / 4 < 1 := by have := rho_vals; linarith
      have hratio_nn : 0 ≤ rho 3 / 4 := by positivity
      have hpow0 : Tendsto (fun t : ℕ => (rho 3 / 4) ^ (t - 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1).comp (tendsto_sub_atTop_nat 2)
      simpa using hpow0.const_mul (2 * Ca / (4 : ℝ) ^ 2)
  have hmain_eq : ∀ᶠ t : ℕ in atTop,
      (u t * (4 : ℝ) ^ t) ^ 5 =
        (sigPolyVal sa 4 : ℝ)⁻¹ *
          ((1 - u t)⁻¹ - u t * ∑' j : ℕ, if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨hu0, hu45, _, hts1⟩ := hu_props t ht
    have hsum1 := summable_sig_pow5t sa t (le_of_lt hu0) (lt_trans hu45 (by norm_num))
    have hsplit4 :
        (∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) =
          (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 +
          ∑' j : ℕ, if j = 4 then (0 : ℝ) else
            (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
      have hsum_s : Summable (fun j : ℕ => if j = 4 then (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 else 0) :=
        summable_of_ne_finset_zero (s := {4}) fun j hj => by simp [show j ≠ 4 by simpa using hj]
      have hsum_e : Summable (fun j : ℕ => if j = 4 then (0 : ℝ) else
          (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
        refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [positivity; exact le_rfl]) hsum1
      have hsingle4 :
          (∑' j : ℕ, if j = 4 then (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 else 0) =
            (sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4 := by
        rw [tsum_eq_single 4]
        · simp
        · intro j hj; simp [hj]
      rw [← hsingle4, ← hsum_s.tsum_add hsum_e]
      refine tsum_congr fun j => ?_
      by_cases hj : j = 4
      · subst hj; simp
      · simp [hj]
    rw [hsplit4] at hts1
    have hmul := congrArg (fun x => u t * x) hts1
    have hu_ne : u t ≠ 0 := ne_of_gt hu0
    have h1u_ne : 1 - u t ≠ 0 := by linarith
    have hrhs : u t * (u t * (1 - u t))⁻¹ = (1 - u t)⁻¹ := by
      rw [mul_inv]; field_simp
    rw [hrhs, mul_add] at hmul
    have hterm : u t * ((sigPolyVal sa 4 : ℝ) * (4 : ℝ) ^ (5 * t) * (u t) ^ 4) =
        (sigPolyVal sa 4 : ℝ) * (u t * (4 : ℝ) ^ t) ^ 5 := by
      rw [mul_pow, ← pow_mul, mul_comm t 5]; ring
    rw [hterm] at hmul
    have hsol : (sigPolyVal sa 4 : ℝ) * (u t * (4 : ℝ) ^ t) ^ 5 =
        (1 - u t)⁻¹ - u t * ∑' j : ℕ, if j = 4 then (0 : ℝ) else
          (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
      linarith
    have hPa4_ne : (sigPolyVal sa 4 : ℝ) ≠ 0 := ne_of_gt hPa4_pos
    rw [← hsol, inv_mul_cancel_left₀ hPa4_ne]
  have h1u_lim : Tendsto (fun t => (1 - u t)⁻¹) atTop (𝓝 1) := by
    have hsub : Tendsto (fun t => 1 - u t) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hu_tendsto_zero
    simpa using hsub.inv₀ (by norm_num)
  have hpow5_lim : Tendsto (fun t => (u t * (4 : ℝ) ^ t) ^ 5) atTop (𝓝 ((sigPolyVal sa 4 : ℝ)⁻¹)) := by
    have hrhs_lim :
        Tendsto (fun t =>
          (sigPolyVal sa 4 : ℝ)⁻¹ *
            ((1 - u t)⁻¹ - u t * ∑' j : ℕ, if j = 4 then (0 : ℝ) else
              (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j))
          atTop (𝓝 ((sigPolyVal sa 4 : ℝ)⁻¹)) := by
      simpa using (h1u_lim.sub herr_lim).const_mul ((sigPolyVal sa 4 : ℝ)⁻¹)
    exact hrhs_lim.congr' (hmain_eq.mono fun _ h => h.symm)
  let α : ℝ := ((sigPolyVal sa 4 : ℝ)⁻¹) ^ ((1 : ℝ) / 5)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (inv_pos.mpr hPa4_pos) _
  refine ⟨α, hα_pos, ?_⟩
  have hcont : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 5)) ((sigPolyVal sa 4 : ℝ)⁻¹) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (inv_pos.mpr hPa4_pos)))
  have hcomp := hcont.tendsto.comp hpow5_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨hu0, _, _, _⟩ := hu_props t ht
  have hnn : 0 ≤ u t * (4 : ℝ) ^ t := by positivity
  dsimp [Function.comp]
  rw [← Real.rpow_natCast (u t * (4 : ℝ) ^ t) 5, ← Real.rpow_mul hnn]
  norm_num

/-- 子引理 6.3：指数支配分离，证 ∀ j ≥ 1, sigPolyVal sa j = sigPolyVal sb j -/
private lemma sigPolyVal_eq_of_tsum_eq (sa sb : Multiset ℕ) (u : ℕ → ℝ) (α : ℝ) (hα_pos : 0 < α)
    (hu4_lim : Tendsto (fun t => u t * (4 : ℝ) ^ t) atTop (𝓝 α))
    (hu_props : ∀ t : ℕ, 1 ≤ t →
      0 < u t ∧ u t < 4 / 5 ∧ u t * (4 : ℝ) ^ t ≤ 2 ∧
      (∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) =
      (∑' j : ℕ, (sigPolyVal sb j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j)) :
    ∀ j : ℕ, 1 ≤ j → sigPolyVal sa j = sigPolyVal sb j := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₁, hj₁, hne₁⟩ := hnot
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp rho_tendsto_zero) (rho j₁) (rho_pos hj₁)
  let Jmax := max J j₁
  let diffs : Finset ℕ := (Finset.Icc 1 Jmax).filter (fun j => sigPolyVal sa j ≠ sigPolyVal sb j)
  have hdiffs_ne : diffs.Nonempty :=
    ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁, le_max_right _ _⟩, hne₁⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image diffs rho hdiffs_ne
  have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1).1
  have hj₀_ne : sigPolyVal sa j₀ ≠ sigPolyVal sb j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_global : ∀ j : ℕ, 1 ≤ j → j ≠ j₀ → sigPolyVal sa j ≠ sigPolyVal sb j →
      rho j < rho j₀ := by
    intro j hj hne hdiff
    have hle : rho j ≤ rho j₀ := by
      by_cases hleJ : j ≤ Jmax
      · exact hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hleJ⟩, hdiff⟩)
      · have hgeJ : J ≤ j := le_trans (le_max_left J j₁) (by omega)
        have hdist := hJ j hgeJ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (rho_pos hj))] at hdist
        have hj1_le : rho j₁ ≤ rho j₀ :=
          hj₀_max j₁ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁, le_max_right _ _⟩, hne₁⟩)
        linarith
    exact lt_of_le_of_ne hle fun heq => hne (rho_inj_pos hj hj₀_1 heq)
  obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_atTop.mp rho_tendsto_zero) (rho j₀ / 2) (half_pos (rho_pos hj₀_1))
  let others : Finset ℕ :=
    ((Finset.Icc 1 J₂).filter (fun j => sigPolyVal sa j ≠ sigPolyVal sb j)).erase j₀
  let r_sub : ℝ :=
    if hne_o : others.Nonempty then max (rho j₀ / 2) (others.sup' hne_o rho) else rho j₀ / 2
  have hr_sub_lt : r_sub < rho j₀ := by
    dsimp [r_sub]
    split_ifs with hne_o
    · rw [max_lt_iff]
      refine ⟨half_lt_self (rho_pos hj₀_1), ?_⟩
      rw [Finset.sup'_lt_iff]
      intro j hj
      have hje := Finset.mem_erase.mp hj
      have hjf := Finset.mem_filter.mp hje.2
      exact hj₀_global j (Finset.mem_Icc.mp hjf.1).1 hje.1 hjf.2
    · exact half_lt_self (rho_pos hj₀_1)
  have hr_sub_nn : 0 ≤ r_sub := by
    dsimp [r_sub]
    split_ifs
    · exact le_trans (le_of_lt (half_pos (rho_pos hj₀_1))) (le_max_left _ _)
    · exact le_of_lt (half_pos (rho_pos hj₀_1))
  have hother_le : ∀ j : ℕ, 1 ≤ j → j ≠ j₀ → sigPolyVal sa j ≠ sigPolyVal sb j →
      rho j ≤ r_sub := by
    intro j hj hne hdiff
    by_cases hj2 : j ≤ J₂
    · have hmem : j ∈ others :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hj2⟩, hdiff⟩⟩
      have hne_o : others.Nonempty := ⟨j, hmem⟩
      dsimp [r_sub]
      rw [dif_pos hne_o]
      exact le_trans (Finset.le_sup' rho hmem) (le_max_right _ _)
    · have hge2 : J₂ ≤ j := by omega
      have hdist := hJ₂ j hge2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (rho_pos hj))] at hdist
      have hle_half : rho j ≤ rho j₀ / 2 := le_of_lt hdist
      dsimp [r_sub]
      split_ifs
      · exact le_trans hle_half (le_max_left _ _)
      · exact hle_half
  let D : ℕ → ℝ := fun j => (sigPolyVal sa j : ℝ) - (sigPolyVal sb j : ℝ)
  have hD0_ne : D j₀ ≠ 0 := by
    dsimp [D]
    intro h0
    exact hj₀_ne (Nat.cast_injective (sub_eq_zero.mp h0))
  let Ctot : ℝ :=
    ∑' j : ℕ, ((sigPolyVal sa j : ℝ) + (sigPolyVal sb j : ℝ)) * (rho j) ^ 2 * (2 : ℝ) ^ j
  have hCtot_sum :
      Summable (fun j : ℕ => ((sigPolyVal sa j : ℝ) + (sigPolyVal sb j : ℝ)) * (rho j) ^ 2 * (2 : ℝ) ^ j) := by
    have := (summable_tail_weight sa).add (summable_tail_weight sb)
    refine this.congr fun j => ?_; ring
  have hmain_lim :
      Tendsto (fun t : ℕ => D j₀ * (u t * (4 : ℝ) ^ t) ^ j₀) atTop (𝓝 (D j₀ * α ^ j₀)) :=
    (hu4_lim.pow j₀).const_mul (D j₀)
  have hmain_eq_zero_lim :
      Tendsto (fun t : ℕ => D j₀ * (u t * (4 : ℝ) ^ t) ^ j₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun t => (Ctot / (rho j₀) ^ 2) * (r_sub / rho j₀) ^ (t - 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with t ht
      obtain ⟨hu0, hu45, hu2, htseq⟩ := hu_props t (by omega)
      have hsumA := summable_sig_pow5t sa t (le_of_lt hu0) (lt_trans hu45 (by norm_num))
      have hsumB := summable_sig_pow5t sb t (le_of_lt hu0) (lt_trans hu45 (by norm_num))
      have htsD : (∑' j : ℕ, D j * (j : ℝ) ^ (5 * t) * (u t) ^ j) = 0 := by
        have hsub : (∑' j : ℕ, D j * (j : ℝ) ^ (5 * t) * (u t) ^ j) =
            (∑' j : ℕ, (sigPolyVal sa j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) -
            (∑' j : ℕ, (sigPolyVal sb j : ℝ) * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
          rw [← hsumA.tsum_sub hsumB]
          refine tsum_congr fun j => ?_; dsimp [D]; ring
        rw [hsub, htseq, sub_self]
      have hsum_rest :
          Summable (fun j : ℕ => if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j) := by
        refine Summable.of_norm_bounded (g := fun j =>
          ((sigPolyVal sa j : ℝ) + (sigPolyVal sb j : ℝ)) * (j : ℝ) ^ (5 * t) * (u t) ^ j)
          (by have := hsumA.add hsumB; refine this.congr fun j => ?_; ring) fun j => ?_
        by_cases hj : j = j₀
        · rw [if_pos hj, norm_zero]; positivity
        · rw [if_neg hj, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ (5 * t)),
            abs_of_nonneg (by positivity : 0 ≤ (u t) ^ j)]
          have hDabs : |D j| ≤ (sigPolyVal sa j : ℝ) + (sigPolyVal sb j : ℝ) := by
            dsimp [D]
            exact le_trans (abs_sub _ _)
              (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDabs (by positivity)) (by positivity)
      have hsplit0 :
          D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ =
            - ∑' j : ℕ, if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
        have hsum_s : Summable (fun j : ℕ => if j = j₀ then D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ else 0) :=
          summable_of_ne_finset_zero (s := {j₀}) fun j hj => by simp [show j ≠ j₀ by simpa using hj]
        have hsingle0 :
            (∑' j : ℕ, if j = j₀ then D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ else 0) =
              D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ := by
          rw [tsum_eq_single j₀]
          · simp
          · intro j hj; simp [hj]
        have htot :
            D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ +
              ∑' j : ℕ, (if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j) = 0 := by
          rw [← hsingle0, ← hsum_s.tsum_add hsum_rest]
          calc (∑' j : ℕ, ((if j = j₀ then D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀ else 0) +
                if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j))
              = ∑' j : ℕ, D j * (j : ℝ) ^ (5 * t) * (u t) ^ j := by
                refine tsum_congr fun j => ?_
                by_cases hj : j = j₀
                · subst hj; simp
                · simp [hj]
            _ = 0 := htsD
        linarith
      have hrewrite0 :
          D j₀ * (u t * (4 : ℝ) ^ t) ^ j₀ =
            (D j₀ * (j₀ : ℝ) ^ (5 * t) * (u t) ^ j₀) / (rho j₀) ^ t := by
        unfold rho
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h1 : (j₀ : ℝ) ^ (5 * t) ≠ 0 := by
          have : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.mpr hj₀_1
          positivity
        have h2 : (4 : ℝ) ^ (j₀ * t) ≠ 0 := by positivity
        have hcomm : (4 : ℝ) ^ (t * j₀) = (4 : ℝ) ^ (j₀ * t) := by rw [mul_comm]
        rw [hcomm]
        field_simp
      rw [hrewrite0, hsplit0, norm_div, norm_neg, Real.norm_of_nonneg (pow_nonneg (le_of_lt (rho_pos hj₀_1)) t)]
      have hrest_norm :
          ‖∑' j : ℕ, if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j‖ ≤
            r_sub ^ (t - 2) * Ctot := by
        have h1 := norm_tsum_le_tsum_norm hsum_rest.norm
        refine le_trans h1 ?_
        rw [← tsum_mul_left]
        refine hsum_rest.norm.tsum_le_tsum (fun j => ?_) (hCtot_sum.mul_left _)
        have hnn_rhs :
            0 ≤ r_sub ^ (t - 2) *
              (((sigPolyVal sa j : ℝ) + (sigPolyVal sb j : ℝ)) * (rho j) ^ 2 * (2 : ℝ) ^ j) :=
          mul_nonneg (pow_nonneg hr_sub_nn _)
            (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) (by positivity))
        by_cases hj : j = j₀
        · rw [if_pos hj, norm_zero]; exact hnn_rhs
        · rw [if_neg hj]
          by_cases hdeq : sigPolyVal sa j = sigPolyVal sb j
          · have hDj0 : D j = 0 := by dsimp [D]; rw [hdeq, sub_self]
            rw [hDj0, zero_mul, zero_mul, norm_zero]; exact hnn_rhs
          · cases j with
            | zero =>
              have h5t : 5 * t ≠ 0 := by omega
              simp only [Nat.cast_zero, zero_pow h5t, mul_zero, zero_mul, norm_zero]
              exact hnn_rhs
            | succ j =>
              have hrle : rho (j + 1) ≤ r_sub := hother_le (j + 1) (Nat.succ_pos j) hj hdeq
              have hrnn : 0 ≤ rho (j + 1) := le_of_lt (rho_pos (Nat.succ_pos j))
              have hsplit_t : (rho (j + 1)) ^ t = (rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 := by
                rw [← pow_add, Nat.sub_add_cancel ht]
              have hrewrite :
                  ((j + 1 : ℕ) : ℝ) ^ (5 * t) * (u t) ^ (j + 1) =
                    (rho (j + 1)) ^ t * (u t * (4 : ℝ) ^ t) ^ (j + 1) := by
                unfold rho
                rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
                have hcomm : (4 : ℝ) ^ (t * (j + 1)) = (4 : ℝ) ^ ((j + 1) * t) := by rw [mul_comm]
                rw [hcomm]
                have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((j + 1) * t) := by positivity
                field_simp
              rw [Real.norm_eq_abs, mul_assoc, hrewrite, abs_mul,
                abs_of_nonneg (by positivity : 0 ≤ (rho (j + 1)) ^ t * (u t * (4 : ℝ) ^ t) ^ (j + 1)),
                hsplit_t]
              have hDabs : |D (j + 1)| ≤ (sigPolyVal sa (j + 1) : ℝ) + (sigPolyVal sb (j + 1) : ℝ) := by
                dsimp [D]
                exact le_trans (abs_sub _ _)
                  (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
              have hu_pow : (u t * (4 : ℝ) ^ t) ^ (j + 1) ≤ (2 : ℝ) ^ (j + 1) :=
                pow_le_pow_left₀ (by positivity) hu2 (j + 1)
              have hr_pow : (rho (j + 1)) ^ (t - 2) ≤ r_sub ^ (t - 2) :=
                pow_le_pow_left₀ hrnn hrle (t - 2)
              calc
                |D (j + 1)| * ((rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 * (u t * (4 : ℝ) ^ t) ^ (j + 1))
                    ≤ ((sigPolyVal sa (j + 1) : ℝ) + (sigPolyVal sb (j + 1) : ℝ)) *
                        (r_sub ^ (t - 2) * (rho (j + 1)) ^ 2 * (2 : ℝ) ^ (j + 1)) := by
                      refine mul_le_mul hDabs ?_ (by positivity) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                      have h1 : (rho (j + 1)) ^ (t - 2) * (rho (j + 1)) ^ 2 ≤
                          r_sub ^ (t - 2) * (rho (j + 1)) ^ 2 :=
                        mul_le_mul_of_nonneg_right hr_pow (sq_nonneg _)
                      exact mul_le_mul h1 hu_pow (by positivity) (mul_nonneg (pow_nonneg hr_sub_nn _) (sq_nonneg _))
                _ = r_sub ^ (t - 2) *
                      (((sigPolyVal sa (j + 1) : ℝ) + (sigPolyVal sb (j + 1) : ℝ)) *
                        (rho (j + 1)) ^ 2 * (2 : ℝ) ^ (j + 1)) := by ring
      have hrho_split : (rho j₀) ^ t = (rho j₀) ^ 2 * (rho j₀) ^ (t - 2) := by
        rw [← pow_add, add_comm, Nat.sub_add_cancel ht]
      calc
        ‖∑' j : ℕ, if j = j₀ then (0 : ℝ) else D j * (j : ℝ) ^ (5 * t) * (u t) ^ j‖ / (rho j₀) ^ t
            ≤ (r_sub ^ (t - 2) * Ctot) / (rho j₀) ^ t :=
              div_le_div_of_nonneg_right hrest_norm (pow_nonneg (le_of_lt (rho_pos hj₀_1)) t)
        _ = (Ctot / (rho j₀) ^ 2) * (r_sub / rho j₀) ^ (t - 2) := by
          rw [hrho_split, div_pow]
          have h1 : (rho j₀) ^ 2 ≠ 0 := ne_of_gt (pow_pos (rho_pos hj₀_1) 2)
          have h2 : (rho j₀) ^ (t - 2) ≠ 0 := ne_of_gt (pow_pos (rho_pos hj₀_1) (t - 2))
          field_simp
    · have hratio_lt1 : r_sub / rho j₀ < 1 := (div_lt_one (rho_pos hj₀_1)).mpr hr_sub_lt
      have hratio_nn : 0 ≤ r_sub / rho j₀ := div_nonneg hr_sub_nn (le_of_lt (rho_pos hj₀_1))
      have hpow0 : Tendsto (fun t : ℕ => (r_sub / rho j₀) ^ (t - 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1).comp (tendsto_sub_atTop_nat 2)
      simpa using hpow0.const_mul (Ctot / (rho j₀) ^ 2)
  have hlim_eq : D j₀ * α ^ j₀ = 0 := tendsto_nhds_unique hmain_lim hmain_eq_zero_lim
  exact mul_ne_zero hD0_ne (ne_of_gt (pow_pos hα_pos j₀)) hlim_eq

private lemma forward_direction {a b : ℕ} {m n : ℕ → ℕ} (_ha : 0 < a) (_hb : 0 < b)
    (hm : ∀ k, 0 < m k) (hn : ∀ k, 0 < n k)
    (hsm : ∀ k, signature (m k) = signature a + Multiset.replicate k 1)
    (hsn : ∀ k, signature (n k) = signature b + Multiset.replicate k 1)
    (hb_eq : ∀ k, OMA.S_oeis_a275345.b (m k) = OMA.S_oeis_a275345.b (n k)) :
    signature a = signature b := by
  let u : ℕ → ℝ := fun t => (OMA.S_oeis_a275345.b (m (5 * t)))⁻¹
  have hu := u_seq_props hm hn hsm hsn hb_eq
  obtain ⟨α, hα_pos, hu4_lim⟩ :=
    u_mul_four_pow_tendsto (signature a) u (fun t ht => by
      obtain ⟨h1, h2, h3, h4, _⟩ := hu t ht; exact ⟨h1, h2, h3, h4⟩)
  have heval := sigPolyVal_eq_of_tsum_eq (signature a) (signature b) u α hα_pos hu4_lim
    (fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hu t ht; exact ⟨h1, h2, h3, h4.trans h5.symm⟩)
  exact signature_eq_of_sigPolyVal_eq (fun _ => signature_pos) (fun _ => signature_pos) heval

end OeisA275345H2Proof

theorem OMA.solution : OMA.R_oeis_a275345_R2.H2 := by
  intro a b m n ha hb hm hn hsm hsn
  constructor
  · exact OeisA275345H2Proof.forward_direction ha hb hm hn hsm hsn
  · intro hsig k
    apply OeisA275345H2Proof.b_eq_of_signature_eq (hm k) (hn k)
    rw [hsm k, hsn k, hsig]

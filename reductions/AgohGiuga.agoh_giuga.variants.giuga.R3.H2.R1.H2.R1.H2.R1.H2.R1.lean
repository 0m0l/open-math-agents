import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H2_R1

/-!
# Cofactor cyclic-totient and 3-adic / 2-adic LCM reduction (R3.H2.R1.H2.R1.H2.R1.H2.R1)

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R3.H2.R1.H2.R1.H2.R1.H2.R1`.

From the cofactor Korselt divisibility `M ∣ h * (p * q) - 1` (where `M = h.primeFactors.lcm (fun r => r - 1)`),
we establish unconditionally `0 < M`, `2 ∣ M`, `Nat.Coprime h M`, `Nat.Coprime h h.totient`,
`2 ^ h.primeFactors.card ∣ h.totient`, `h.primeFactors.card ≤ (M / 2).divisors.card`,
`∀ r ∈ h.primeFactors, r ≤ M + 1`, and the normal-set condition on `h.primeFactors`,
then split 4 ways along `(3 ∣ h)`, `(3 ∣ M)`, `(¬ 3 ∣ h ∧ ¬ 3 ∣ M ∧ 4 ∣ M)`, and
`(¬ 3 ∣ h ∧ ¬ 3 ∣ M ∧ Odd (M / 2))`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Nat

def H1 : Prop :=
  ∀ h j : ℕ, 1 < h → Odd h → Squarefree h → 887038347 ≤ h.primeFactors.card + 2 → 0 < j →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R+A*M*j
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    h ≤ L → h < 2*A^3 → S < 2*h →
    (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1) →
    0 < M → 2 ∣ M → Nat.Coprime h M → Nat.Coprime h h.totient →
    2 ^ h.primeFactors.card ∣ h.totient →
    h.primeFactors.card ≤ (M / 2).divisors.card →
    (∀ r ∈ h.primeFactors, r ≤ M + 1) →
    (∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ h → ¬ (3 ∣ M) → ¬ (3 ∣ h.totient) → (∀ r ∈ h.primeFactors, r = 3 ∨ r % 3 = 2) →
    False

def H2 : Prop :=
  ∀ h j : ℕ, 1 < h → Odd h → Squarefree h → 887038347 ≤ h.primeFactors.card + 2 → 0 < j →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R+A*M*j
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    h ≤ L → h < 2*A^3 → S < 2*h →
    (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1) →
    0 < M → 2 ∣ M → Nat.Coprime h M → Nat.Coprime h h.totient →
    2 ^ h.primeFactors.card ∣ h.totient →
    h.primeFactors.card ≤ (M / 2).divisors.card →
    (∀ r ∈ h.primeFactors, r ≤ M + 1) →
    (∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ M → ¬ (3 ∣ h) → (h * (p * q)) % 6 = 1 → (∃ r ∈ h.primeFactors, r % 6 = 1) →
    False

def H3 : Prop :=
  ∀ h j : ℕ, 1 < h → Odd h → Squarefree h → 887038347 ≤ h.primeFactors.card + 2 → 0 < j →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R+A*M*j
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    h ≤ L → h < 2*A^3 → S < 2*h →
    (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1) →
    0 < M → 2 ∣ M → Nat.Coprime h M → Nat.Coprime h h.totient →
    2 ^ h.primeFactors.card ∣ h.totient →
    h.primeFactors.card ≤ (M / 2).divisors.card →
    (∀ r ∈ h.primeFactors, r ≤ M + 1) →
    (∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1)) →
    ¬ (3 ∣ h) → ¬ (3 ∣ M) → (∀ r ∈ h.primeFactors, r % 6 = 5) →
    4 ∣ M → (h * (p * q)) % 4 = 1 → (∃ r ∈ h.primeFactors, r % 4 = 1) →
    False

def H4 : Prop :=
  ∀ h j : ℕ, 1 < h → Odd h → Squarefree h → 887038347 ≤ h.primeFactors.card + 2 → 0 < j →
    let L := ∑ r ∈ h.primeFactors, h / r
    let A := h - L % h
    let M := h.primeFactors.lcm (fun r => r - 1)
    let R := ((((h : ZMod (A*M))^2)⁻¹ * (h+A : ℕ)).val)
    let S := R+A*M*j
    let T := (h*S-1)/A
    let D := (S^2-4*T).sqrt
    let p := (S-D)/2
    let q := (S+D)/2
    h ≤ L → h < 2*A^3 → S < 2*h →
    (p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ h.primeFactors, r < p) ∧
      h < A*p ∧ A*p < 2*h ∧ A*p*q+1 = h*(p+q) ∧
      (p - 1 ∣ A*q-h) ∧ (q - 1 ∣ A*p-h) ∧ M ∣ h*p*q-1) →
    0 < M → 2 ∣ M → Nat.Coprime h M → Nat.Coprime h h.totient →
    2 ^ h.primeFactors.card ∣ h.totient →
    h.primeFactors.card ≤ (M / 2).divisors.card →
    (∀ r ∈ h.primeFactors, r ≤ M + 1) →
    (∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1)) →
    ¬ (3 ∣ h) → ¬ (3 ∣ M) → Odd (M / 2) → (∀ r ∈ h.primeFactors, r % 12 = 11) →
    False

lemma prod_primeFactors_of_sqf {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hsq_dvd : p * p ∣ n := by
        rw [← sq]
        exact (pow_dvd_pow p h2).trans (n.ordProj_dvd p)
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp_prime) hsq_dvd
    omega
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [h1 p hp, pow_one]

lemma totient_eq_prod_of_sqf {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hs
      have ha_p : a.Prime := hs a (Finset.mem_insert_self a t)
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp))).mpr
          (fun hEq => ha (hEq ▸ hp))
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime ha_p, ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
  conv_lhs => rw [← prod_primeFactors_of_sqf hn0 hsq]
  exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma prime_dvd_finset_lcm {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ s.lcm f) : ∃ r ∈ s, p ∣ f r := by
  induction s using Finset.induction with
  | empty => simp at h; exact absurd h hp.ne_one
  | @insert a t ha ih =>
    rw [Finset.lcm_insert] at h
    change p ∣ (f a).lcm (t.lcm f) at h
    have hmul : p ∣ f a * t.lcm f := dvd_trans h (Nat.lcm_dvd_mul (f a) (t.lcm f))
    rcases hp.dvd_mul.mp hmul with hfa | ht
    · exact ⟨a, Finset.mem_insert_self a t, hfa⟩
    · obtain ⟨r, hrt, hfr⟩ := ih ht
      exact ⟨r, Finset.mem_insert_of_mem hrt, hfr⟩

lemma cofactor_lcm_split {h N : ℕ} (hh1 : 1 < h) (hodd : Odd h) (hsqf : Squarefree h)
    (hN0 : 0 < N) (hMdvd : h.primeFactors.lcm (fun r => r - 1) ∣ h * N - 1) :
    let M := h.primeFactors.lcm (fun r => r - 1)
    0 < M ∧ 2 ∣ M ∧ Nat.Coprime h M ∧ Nat.Coprime h h.totient ∧
    2 ^ h.primeFactors.card ∣ h.totient ∧
    h.primeFactors.card ≤ (M / 2).divisors.card ∧
    (∀ r ∈ h.primeFactors, r ≤ M + 1) ∧
    (∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1)) ∧
    ((3 ∣ h ∧ ¬ (3 ∣ M) ∧ ¬ (3 ∣ h.totient) ∧ (∀ r ∈ h.primeFactors, r = 3 ∨ r % 3 = 2)) ∨
     (3 ∣ M ∧ ¬ (3 ∣ h) ∧ (h * N) % 6 = 1 ∧ (∃ r ∈ h.primeFactors, r % 6 = 1)) ∨
     (¬ (3 ∣ h) ∧ ¬ (3 ∣ M) ∧ (∀ r ∈ h.primeFactors, r % 6 = 5) ∧
       4 ∣ M ∧ (h * N) % 4 = 1 ∧ (∃ r ∈ h.primeFactors, r % 4 = 1)) ∨
     (¬ (3 ∣ h) ∧ ¬ (3 ∣ M) ∧ Odd (M / 2) ∧ (∀ r ∈ h.primeFactors, r % 12 = 11))) := by
  dsimp only
  set M := h.primeFactors.lcm (fun r => r - 1)
  have hh0 : 0 < h := by omega
  have hhN1 : 1 ≤ h * N := Nat.mul_pos hh0 hN0
  have hMpos : 0 < M := by
    have haux : ∀ s : Finset ℕ, (∀ r ∈ s, 0 < r - 1) → 0 < s.lcm (fun r => r - 1) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.lcm_insert]
        exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (hs a (Finset.mem_insert_self a t)).ne'
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr)).ne')
    exact haux h.primeFactors fun r hr => by
      have := (Nat.prime_of_mem_primeFactors hr).two_le; omega
  have h2M : 2 ∣ M := by
    obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hh1
    have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
    have h2r : 2 ∣ r - 1 := by rcases hro with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact dvd_trans h2r (Finset.dvd_lcm hr)
  have hcop_hM : Nat.Coprime h M := by
    refine Nat.coprime_of_dvd fun r hr hrh hrM => ?_
    have hr1 : r ∣ 1 := by
      have h1 : r ∣ h * N := dvd_mul_of_dvd_left hrh N
      have h2 : r ∣ h * N - 1 := dvd_trans hrM hMdvd
      have hadd : h * N - 1 + 1 = h * N := Nat.sub_add_cancel hhN1
      exact (Nat.dvd_add_right h2).mp (hadd.symm ▸ h1)
    exact hr.not_dvd_one hr1
  have hnorm : ∀ r ∈ h.primeFactors, ∀ s ∈ h.primeFactors, ¬ (r ∣ s - 1) := by
    intro r hr s hs hdvd
    have hr1 : r ∣ 1 :=
      hcop_hM.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) (dvd_trans hdvd (Finset.dvd_lcm hs))
    exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one hr1
  have htot_eq : h.totient = ∏ r ∈ h.primeFactors, (r - 1) :=
    totient_eq_prod_of_sqf hh0.ne' hsqf
  have hcop_htot : Nat.Coprime h h.totient := by
    rw [htot_eq]
    refine Nat.coprime_of_dvd fun r hr hrh hrtot => ?_
    have hrm : r ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrh, hh0.ne'⟩
    obtain ⟨s, hsm, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrtot
    exact hnorm r hrm s hsm hrs
  have h2pow : 2 ^ h.primeFactors.card ∣ h.totient := by
    rw [htot_eq]
    have haux : ∀ s : Finset ℕ, (∀ r ∈ s, 2 ∣ r - 1) → 2 ^ s.card ∣ ∏ r ∈ s, (r - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_dvd_mul (hs a (Finset.mem_insert_self a t))
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
    exact haux h.primeFactors fun r hr => by
      rcases hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr) with ⟨t, ht⟩
      exact ⟨t, by omega⟩
  have hM2_ne : M / 2 ≠ 0 := by rcases h2M with ⟨t, ht⟩; omega
  have hcard_div : h.primeFactors.card ≤ (M / 2).divisors.card := by
    refine Finset.card_le_card_of_injOn (fun r => (r - 1) / 2) ?_ ?_
    · intro r hr
      rw [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, hM2_ne⟩
      have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
      have hrd : r - 1 ∣ M := Finset.dvd_lcm hr
      rcases hro with ⟨a, ha⟩
      rcases h2M with ⟨b, hb⟩
      have h1 : 2 * a ∣ 2 * b := by
        have ha1 : r - 1 = 2 * a := by omega
        rwa [ha1, hb] at hrd
      have h2 : a ∣ b := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
      have ha_eq : (r - 1) / 2 = a := by omega
      have hb_eq : M / 2 = b := by omega
      dsimp only; rwa [ha_eq, hb_eq]
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe] at hr₁ hr₂
      dsimp only at heq
      have h1 : Odd r₁ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr₁)
      have h2 : Odd r₂ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr₂)
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
  have hr_le : ∀ r ∈ h.primeFactors, r ≤ M + 1 := by
    intro r hr
    have hle := Nat.le_of_dvd hMpos (Finset.dvd_lcm hr)
    have := (Nat.prime_of_mem_primeFactors hr).one_le
    omega
  refine ⟨hMpos, h2M, hcop_hM, hcop_htot, h2pow, hcard_div, hr_le, hnorm, ?_⟩
  by_cases h3h : 3 ∣ h
  · left
    have h3_mem : 3 ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3h, hh0.ne'⟩
    have hnot3M : ¬ (3 ∣ M) := fun h3M =>
      Nat.prime_three.not_dvd_one (hcop_hM.gcd_eq_one ▸ Nat.dvd_gcd h3h h3M)
    have hnot3tot : ¬ (3 ∣ h.totient) := fun h3tot =>
      Nat.prime_three.not_dvd_one (hcop_htot.gcd_eq_one ▸ Nat.dvd_gcd h3h h3tot)
    have hmod3 : ∀ r ∈ h.primeFactors, r = 3 ∨ r % 3 = 2 := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      by_cases hr3 : r = 3
      · exact Or.inl hr3
      · right
        have hnot3r : ¬ (3 ∣ r) := fun h3r =>
          hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r).symm
        have hnot3r1 : ¬ (3 ∣ r - 1) := hnorm 3 h3_mem r hr
        have h1 : r % 3 ≠ 0 := fun hm => hnot3r (Nat.dvd_of_mod_eq_zero hm)
        have h2 : (r - 1) % 3 ≠ 0 := fun hm => hnot3r1 (Nat.dvd_of_mod_eq_zero hm)
        have := hrp.two_le; omega
    exact ⟨h3h, hnot3M, hnot3tot, hmod3⟩
  · right
    by_cases h3M : 3 ∣ M
    · left
      have h6M : 6 ∣ M := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2M h3M
      have hmod6 : (h * N) % 6 = 1 := by
        rcases dvd_trans h6M hMdvd with ⟨t, ht⟩; omega
      have hex6 : ∃ r ∈ h.primeFactors, r % 6 = 1 := by
        obtain ⟨r, hr, h3r⟩ := prime_dvd_finset_lcm Nat.prime_three h3M
        have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
        rcases hro with ⟨a, ha⟩
        rcases h3r with ⟨b, hb⟩
        exact ⟨r, hr, by omega⟩
      exact ⟨h3M, h3h, hmod6, hex6⟩
    · right
      have hall5 : ∀ r ∈ h.primeFactors, r % 6 = 5 := by
        intro r hr
        have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
        have hnot3r : ¬ (3 ∣ r) := fun h3r => h3h (dvd_trans h3r (Nat.dvd_of_mem_primeFactors hr))
        have hnot3r1 : ¬ (3 ∣ r - 1) := fun h3r1 => h3M (dvd_trans h3r1 (Finset.dvd_lcm hr))
        have hr_m3 : r % 3 ≠ 0 := fun hm => hnot3r (Nat.dvd_of_mod_eq_zero hm)
        have hr1_m3 : (r - 1) % 3 ≠ 0 := fun hm => hnot3r1 (Nat.dvd_of_mod_eq_zero hm)
        rcases hro with ⟨a, ha⟩
        have ha_mod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases ha_mod with h0 | h1 | h2 <;> omega
      by_cases h4M : 4 ∣ M
      · left
        have hmod4 : (h * N) % 4 = 1 := by
          rcases dvd_trans h4M hMdvd with ⟨t, ht⟩; omega
        have hex4 : ∃ r ∈ h.primeFactors, r % 4 = 1 := by
          let L2 := h.primeFactors.lcm (fun r => (r - 1) / 2)
          have hM_dvd_2L2 : M ∣ 2 * L2 := Finset.lcm_dvd fun r hr => by
            have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
            have hr2 : r - 1 = 2 * ((r - 1) / 2) := by rcases hro with ⟨t, ht⟩; omega
            rw [hr2]; exact Nat.mul_dvd_mul_left 2 (Finset.dvd_lcm hr)
          have h2L2 : 2 ∣ L2 := by
            rcases dvd_trans h4M hM_dvd_2L2 with ⟨t, ht⟩; exact ⟨t, by omega⟩
          obtain ⟨r, hr, h2r⟩ := prime_dvd_finset_lcm Nat.prime_two h2L2
          have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
          rcases hro with ⟨a, ha⟩
          rcases h2r with ⟨b, hb⟩
          exact ⟨r, hr, by omega⟩
        exact ⟨h3h, h3M, hall5, h4M, hmod4, hex4⟩
      · right
        have hoddM : Odd (M / 2) := by
          rcases h2M with ⟨t, ht⟩
          have hnot2t : ¬ (2 ∣ t) := fun ⟨u, hu⟩ => h4M ⟨u, by omega⟩
          have hteq : M / 2 = t := by omega
          rw [hteq]
          exact Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ => hnot2t ⟨u, by omega⟩
        have hall11 : ∀ r ∈ h.primeFactors, r % 12 = 11 := by
          intro r hr
          have hr6 := hall5 r hr
          have hnot4r : ¬ (4 ∣ r - 1) := fun h4r => h4M (dvd_trans h4r (Finset.dvd_lcm hr))
          have hr1_m4 : (r - 1) % 4 ≠ 0 := fun hm => hnot4r (Nat.dvd_of_mod_eq_zero hm)
          omega
        exact ⟨h3h, h3M, hoddM, hall11⟩


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H2_R1.H2]
  intro h j hh1 hodd hsqf hcard hj0 hhL hh2A hS hconj
  obtain ⟨hMpos, h2M, hcop_hM, hcop_htot, h2pow, hcard_div, hr_le, hnorm, hsplit⟩ :=
    cofactor_lcm_split hh1 hodd hsqf (Nat.mul_pos hconj.1.pos hconj.2.1.pos) (by simpa [mul_assoc] using hconj.2.2.2.2.2.2.2.2.2)
  rcases hsplit with ⟨h3h, hnot3M, hnot3tot, hmod3⟩ | ⟨h3M, h3h, hmod6, hex6⟩ | ⟨h3h, h3M, hall5, h4M, hmod4, hex4⟩ | ⟨h3h, h3M, hoddM, hall11⟩
  · exact h1 h j hh1 hodd hsqf hcard hj0 hhL hh2A hS hconj hMpos h2M hcop_hM hcop_htot h2pow hcard_div hr_le hnorm h3h hnot3M hnot3tot hmod3
  · exact h2 h j hh1 hodd hsqf hcard hj0 hhL hh2A hS hconj hMpos h2M hcop_hM hcop_htot h2pow hcard_div hr_le hnorm h3M h3h hmod6 hex6
  · exact h3 h j hh1 hodd hsqf hcard hj0 hhL hh2A hS hconj hMpos h2M hcop_hM hcop_htot h2pow hcard_div hr_le hnorm h3h h3M hall5 h4M hmod4 hex4
  · exact h4 h j hh1 hodd hsqf hcard hj0 hhL hh2A hS hconj hMpos h2M hcop_hM hcop_htot h2pow hcard_div hr_le hnorm h3h h3M hoddM hall11

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R3_H2_R1_H2_R1_H2_R1_H2_R1

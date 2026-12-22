import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proof of Erdos1052.erdos_1052.R6.H3.R2.H3.R3.H1.R1.H2

For a positive integer `n` satisfying the unitary-perfect product equation
`∏_{p ∣ n} (1 + p^{e_p}) = 2 n`, with `4 ∣ v₂(n)`, `50 ≤ v₂(n)`,
`p^{e_p} ≡ 1 (mod 3)` for every odd prime `p ∣ n`, `5 ∤ n`, and a repeated prime
`q ≥ 17` (`q ≡ 5 (mod 12)`, `q² ∣ n`), we prove that the set `S` of odd repeated
prime divisors (`e_p ≥ 2`) satisfies:

* `11 / 9 < E`, where `E = ∏_{p ∈ S} p / (p - 1)`,
* `7 ∈ S → 27 / 20 < E`, and
* `3 ≤ S.card`.

Taking logarithms of the unitary-perfect equation yields
`log 2 ≤ 1 / 2^{v₂(n)} + ∑_{p ∈ S} 1 / p^{e_p} + ∑_{p ∈ T} 1 / p`,
where `T` is the set of odd squarefree prime factors (`e_p = 1`).
Every `p ∈ T` satisfies `p ≡ 1 (mod 6)` and `p + 1 = 2^{b_p} s_p t_p` with `s_p`
being `S`-smooth and `t_p` squarefree `T`-smooth; because `v_r(2n) = 1` for each
`r ∈ T`, each `r ∈ T` divides `t_p` for at most one `p ∈ T`. Bounding the finite
`S`-smooth reciprocal sum by `E - 1`, splitting `T` into `t_p = 1` and `t_p > 1`,
and separating the small primes `7` and `13` contradicts `Real.log_two_gt_d9`
whenever `E ≤ 27 / 20` (if `7 ∈ S`) or `E ≤ 11 / 9` (if `7 ∉ S`). Finally,
`q ∈ S` with `q ≥ 17` forces `3 ≤ S.card`.
-/

open scoped BigOperators Classical

namespace OMA.S_Erdos1052_R6_H3_R2_H3_R3_H1_R1_H2

private lemma geom_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ k ∈ Finset.range K, r ^ k = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := by linarith
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  rw [le_div_iff₀ hpos]
  linarith

private lemma sum_inv_pow_two_odd_ge_five (B : Finset ℕ) (hB : ∀ b ∈ B, Odd b ∧ 5 ≤ b) :
    ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b ≤ 1 / 24 := by
  let φ : ℕ → ℕ := fun b => (b - 5) / 2
  let M : ℕ := 1 + B.sup φ
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨⟨k₁, hk₁⟩, h51⟩ := hB b₁ hb₁
    obtain ⟨⟨k₂, hk₂⟩, h52⟩ := hB b₂ hb₂
    dsimp [φ] at heq
    omega
  have hsub : B.image φ ⊆ Finset.range M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
    rw [Finset.mem_range]
    have hle : φ b ≤ B.sup φ := Finset.le_sup (f := φ) hb
    omega
  have hrew : ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b =
      ∑ b ∈ B, (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ (φ b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨⟨k, hk⟩, h5⟩ := hB b hb
    have hbeq : b = 2 * φ b + 5 := by dsimp [φ]; omega
    conv_lhs => rw [hbeq]
    rw [pow_add, pow_mul, one_div_pow]
    norm_num
  rw [hrew, ← Finset.sum_image (f := fun k => (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k) hinj]
  have hle1 : ∑ k ∈ B.image φ, (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range M, (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 := geom_sum_le (1 / 4 : ℝ) (by norm_num) (by norm_num) M
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hle1
  linarith

private lemma sum_inv_pow_two_odd_ge_one (B : Finset ℕ) (hB : ∀ b ∈ B, Odd b ∧ 1 ≤ b) :
    ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b ≤ 2 / 3 := by
  let φ : ℕ → ℕ := fun b => (b - 1) / 2
  let M : ℕ := 1 + B.sup φ
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨⟨k₁, hk₁⟩, h11⟩ := hB b₁ hb₁
    obtain ⟨⟨k₂, hk₂⟩, h12⟩ := hB b₂ hb₂
    dsimp [φ] at heq
    omega
  have hsub : B.image φ ⊆ Finset.range M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
    rw [Finset.mem_range]
    have hle : φ b ≤ B.sup φ := Finset.le_sup (f := φ) hb
    omega
  have hrew : ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b =
      ∑ b ∈ B, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (φ b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨⟨k, hk⟩, h1⟩ := hB b hb
    have hbeq : b = 2 * φ b + 1 := by dsimp [φ]; omega
    conv_lhs => rw [hbeq]
    rw [pow_add, pow_mul, one_div_pow]
    norm_num
  rw [hrew, ← Finset.sum_image (f := fun k => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) hinj]
  have hle1 : ∑ k ∈ B.image φ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 := geom_sum_le (1 / 4 : ℝ) (by norm_num) (by norm_num) M
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hle1
  linarith

private lemma sum_inv_pow_two_even_ge_two (B : Finset ℕ) (hB : ∀ b ∈ B, Even b ∧ 2 ≤ b) :
    ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b ≤ 1 / 3 := by
  let φ : ℕ → ℕ := fun b => (b - 2) / 2
  let M : ℕ := 1 + B.sup φ
  have hinj : Set.InjOn φ (B : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨⟨k₁, hk₁⟩, h21⟩ := hB b₁ hb₁
    obtain ⟨⟨k₂, hk₂⟩, h22⟩ := hB b₂ hb₂
    dsimp [φ] at heq
    omega
  have hsub : B.image φ ⊆ Finset.range M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
    rw [Finset.mem_range]
    have hle : φ b ≤ B.sup φ := Finset.le_sup (f := φ) hb
    omega
  have hrew : ∑ b ∈ B, (1 : ℝ) / (2 : ℝ) ^ b =
      ∑ b ∈ B, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (φ b) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨⟨k, hk⟩, h2⟩ := hB b hb
    have hbeq : b = 2 * φ b + 2 := by dsimp [φ]; omega
    conv_lhs => rw [hbeq]
    rw [pow_add, pow_mul, one_div_pow]
    norm_num
  rw [hrew, ← Finset.sum_image (f := fun k => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) hinj]
  have hle1 : ∑ k ∈ B.image φ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤
      ∑ k ∈ Finset.range M, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 := geom_sum_le (1 / 4 : ℝ) (by norm_num) (by norm_num) M
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hle1
  linarith

private lemma sum_inv_smooth_le_euler (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ U : Finset ℕ, (∀ s ∈ U, 0 < s ∧ s.primeFactors ⊆ S) →
      ∑ s ∈ U, (1 : ℝ) / (s : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro U hU
    have hsub : U ⊆ ({1} : Finset ℕ) := by
      intro s hs
      obtain ⟨hpos, hpf⟩ := hU s hs
      have hemp : s.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hs1 : s = 0 ∨ s = 1 := Nat.primeFactors_eq_empty.mp hemp
      rw [Finset.mem_singleton]
      omega
    calc ∑ s ∈ U, (1 : ℝ) / (s : ℝ)
        ≤ ∑ s ∈ ({1} : Finset ℕ), (1 : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∏ p ∈ (∅ : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) := by simp
  | insert q S hqS ih =>
    intro U hU
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod_nonneg : 0 ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : 2 ≤ p := (hS' p hp).two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    let K : ℕ := 1 + U.sup (fun s => s.factorization q)
    have hmaps : ∀ s ∈ U, s.factorization q ∈ Finset.range K := by
      intro s hs
      rw [Finset.mem_range]
      have hle : s.factorization q ≤ U.sup (fun s => s.factorization q) :=
        Finset.le_sup (f := fun s => s.factorization q) hs
      omega
    have hfib : ∑ s ∈ U, (1 : ℝ) / (s : ℝ) =
        ∑ k ∈ Finset.range K,
          ∑ s ∈ U.filter (fun s => s.factorization q = k), (1 : ℝ) / (s : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun s => (1 : ℝ) / (s : ℝ))).symm
    rw [hfib]
    have hstep : ∀ k ∈ Finset.range K,
        ∑ s ∈ U.filter (fun s => s.factorization q = k), (1 : ℝ) / (s : ℝ) ≤
          (1 / (q : ℝ)) ^ k * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      intro k _
      let Uk := U.filter (fun s => s.factorization q = k)
      let Mk := Uk.image (fun s => s / q ^ k)
      have hdvd_mem : ∀ s ∈ Uk, q ^ k ∣ s := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsU, hsk⟩
        have hs0 : s ≠ 0 := (hU s hsU).1.ne'
        exact (hq.pow_dvd_iff_le_factorization hs0).mpr (by omega)
      have hinj : Set.InjOn (fun s => s / q ^ k) (Uk : Set ℕ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1 : q ^ k * (s₁ / q ^ k) = s₁ := Nat.mul_div_cancel' (hdvd_mem s₁ hs₁)
        have h2 : q ^ k * (s₂ / q ^ k) = s₂ := Nat.mul_div_cancel' (hdvd_mem s₂ hs₂)
        rw [← h1, ← h2, heq]
      have hMk : ∀ m ∈ Mk, 0 < m ∧ m.primeFactors ⊆ S := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsU, hsk⟩
        obtain ⟨hspos, hspf⟩ := hU s hsU
        have hdvd := hdvd_mem s hs
        have hmul : q ^ k * (s / q ^ k) = s := Nat.mul_div_cancel' hdvd
        have hmpos : 0 < s / q ^ k := by
          by_contra h0
          have hm0 : s / q ^ k = 0 := Nat.eq_zero_of_not_pos h0
          rw [hm0, mul_zero] at hmul
          omega
        refine ⟨hmpos, ?_⟩
        intro r hr
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd_m : r ∣ s / q ^ k := Nat.dvd_of_mem_primeFactors hr
        have hr_dvd_s : r ∣ s := dvd_trans hr_dvd_m (Nat.div_dvd_of_dvd hdvd)
        have hr_ins : r ∈ insert q S := hspf (Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_s, hspos.ne'⟩)
        rcases Finset.mem_insert.mp hr_ins with hrq | hrS
        · exfalso
          rw [hrq] at hr_dvd_m
          have hq1 : q ^ (k + 1) ∣ s := by
            rw [pow_succ, ← hmul]
            exact mul_dvd_mul_left (q ^ k) hr_dvd_m
          have hle := (hq.pow_dvd_iff_le_factorization hspos.ne').mp hq1
          omega
        · exact hrS
      have hrew_Uk : ∑ s ∈ Uk, (1 : ℝ) / (s : ℝ) =
          (1 / (q : ℝ)) ^ k * ∑ s ∈ Uk, (1 : ℝ) / ((s / q ^ k : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hmul : q ^ k * (s / q ^ k) = s := Nat.mul_div_cancel' (hdvd_mem s hs)
        have hsR : (s : ℝ) = (q : ℝ) ^ k * ((s / q ^ k : ℕ) : ℝ) := by exact_mod_cast hmul.symm
        rw [hsR, one_div_pow, one_div_mul_one_div]
      rw [hrew_Uk, ← Finset.sum_image (g := fun s => s / q ^ k) (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
      exact mul_le_mul_of_nonneg_left (ih hS' Mk hMk) (by positivity)
    calc ∑ k ∈ Finset.range K,
            ∑ s ∈ U.filter (fun s => s.factorization q = k), (1 : ℝ) / (s : ℝ)
        ≤ ∑ k ∈ Finset.range K,
            (1 / (q : ℝ)) ^ k * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range K, (1 / (q : ℝ)) ^ k) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [Finset.sum_mul]
      _ ≤ ((q : ℝ) / ((q : ℝ) - 1)) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
          have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
          have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          have hr1 : (1 / (q : ℝ)) < 1 := by
            rw [div_lt_one hq0]
            linarith
          have hgeom := geom_sum_le (1 / (q : ℝ)) (by positivity) hr1 K
          have hsimp : (1 : ℝ) / (1 - 1 / (q : ℝ)) = (q : ℝ) / ((q : ℝ) - 1) := by
            field_simp
          rw [hsimp] at hgeom
          exact mul_le_mul_of_nonneg_right hgeom hprod_nonneg
      _ = ∏ p ∈ insert q S, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [Finset.prod_insert hqS]

private lemma sum_inv_smooth_gt_one_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (U : Finset ℕ) (hU : ∀ s ∈ U, 1 < s ∧ s.primeFactors ⊆ S) :
    ∑ s ∈ U, (1 : ℝ) / (s : ℝ) ≤ (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) - 1 := by
  have h1not : (1 : ℕ) ∉ U := by
    intro h1
    have := (hU 1 h1).1
    omega
  have hins : ∀ s ∈ insert 1 U, 0 < s ∧ s.primeFactors ⊆ S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsU
    · exact ⟨by decide, by simp⟩
    · exact ⟨by have := (hU s hsU).1; omega, (hU s hsU).2⟩
  have hbound := sum_inv_smooth_le_euler S hS (insert 1 U) hins
  rw [Finset.sum_insert h1not] at hbound
  rw [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num] at hbound
  linarith

private lemma prod_factorization_eq {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm

private lemma pow_two_mod_three (b : ℕ) :
    (Even b → 2 ^ b % 3 = 1) ∧ (Odd b → 2 ^ b % 3 = 2) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [show k + k = 2 * k by omega, pow_mul]
    norm_num [Nat.pow_mod]
  · rintro ⟨k, rfl⟩
    rw [pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]

private lemma prime_ge_seven_of_not_2_3_5 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : 7 ≤ p := by
  by_contra hlt
  have hle : p ≤ 6 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | simp_all

private lemma prime_ge_eleven_of_not_2_3_5_7 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra hlt
  have hle : p ≤ 10 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | simp_all

private lemma prime_mod3_eq1_ge13 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (h7 : p ≠ 7) :
    13 ≤ p := by
  by_contra hlt
  have hle : p ≤ 12 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | simp_all

private lemma prime_mod3_eq1_ge19 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (h7 : p ≠ 7) (h13 : p ≠ 13) : 19 ≤ p := by
  by_contra hlt
  have hle : p ≤ 18 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | simp_all

private lemma rat_div_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) / ((b : ℝ) - 1)) ≤ ((a : ℝ) / ((a : ℝ) - 1)) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ hb1 ha1]
  nlinarith

private lemma euler_t0_bound (S T T' : Finset ℕ) (c : ℝ) (sPart tPart : ℕ → ℕ)
    (hS_props : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 7 ≤ p)
    (hT_props : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1)
    (hp1_fac : ∀ p ∈ T, p + 1 = 2 ^ ((p + 1).factorization 2) * sPart p * tPart p)
    (hsPart_props : ∀ p ∈ T, 0 < sPart p ∧ (sPart p).primeFactors ⊆ S)
    (hT'sub : T' ⊆ T) (h7notT' : 7 ∉ T')
    (hc_case : (7 ∈ S ∧ c = 28 / 39) ∨ (7 ∉ S ∧ c = 52 / 75)) :
    ∑ p ∈ T'.filter (fun p => tPart p = 1), (1 : ℝ) / (p : ℝ) ≤
      4 / 93 + c * ((∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) - 1) := by
  let b : ℕ → ℕ := fun p => (p + 1).factorization 2
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS_props p hp).1
  let T0 := T'.filter (fun p => tPart p = 1)
  let T0_one := T0.filter (fun p => sPart p = 1)
  let T0_gt := T0.filter (fun p => 1 < sPart p)
  have hT0_split : ∑ p ∈ T0, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ T0_one, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ T0_gt, (1 : ℝ) / (p : ℝ)) := by
    have hdis : Disjoint T0_one T0_gt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    have hun : T0 = T0_one ∪ T0_gt := by
      ext p
      simp only [Finset.mem_union, T0_one, T0_gt, Finset.mem_filter]
      constructor
      · intro hp
        have hpT : p ∈ T := hT'sub (Finset.mem_filter.mp hp).1
        have hspos := (hsPart_props p hpT).1
        by_cases hs1 : sPart p = 1
        · exact Or.inl ⟨hp, hs1⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hun, Finset.sum_union hdis]
  rw [hT0_split]
  have hpart_one : ∑ p ∈ T0_one, (1 : ℝ) / (p : ℝ) ≤ 4 / 93 := by
    have hp_eq : ∀ p ∈ T0_one, p + 1 = 2 ^ (b p) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp0, hs1⟩
      rcases Finset.mem_filter.mp hp0 with ⟨hpT', ht1⟩
      have hfac := hp1_fac p (hT'sub hpT')
      rw [hs1, ht1, mul_one, mul_one] at hfac
      exact hfac
    have hb_props : ∀ p ∈ T0_one, Odd (b p) ∧ 5 ≤ b p := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp0, _⟩
      rcases Finset.mem_filter.mp hp0 with ⟨hpT', _⟩
      have hpT := hT'sub hpT'
      have hp_neq7 : p ≠ 7 := fun h => h7notT' (h ▸ hpT')
      have hp13 : 13 ≤ p := prime_mod3_eq1_ge13 (hT_props p hpT).1 (hT_props p hpT).2.2 hp_neq7
      have heq := hp_eq p hp
      have hmod2 : 2 ^ (b p) % 3 = 2 := by
        have hp3 := (hT_props p hpT).2.2
        omega
      have hodd : Odd (b p) := by
        rcases Nat.even_or_odd (b p) with hev | hod
        · have := (pow_two_mod_three (b p)).1 hev
          omega
        · exact hod
      have hge5 : 5 ≤ b p := by
        obtain ⟨k, hk⟩ := hodd
        by_contra hlt
        have hk1 : k ≤ 1 := by omega
        interval_cases k
        · rw [hk] at heq; omega
        · rw [hk] at heq; omega
      exact ⟨hodd, hge5⟩
    have hterm : ∑ p ∈ T0_one, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ T0_one, (32 / 31 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have heq := hp_eq p hp
      have hb5 := (hb_props p hp).2
      have h2ge32 : 32 ≤ 2 ^ (b p) :=
        le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hb5)
      have hp31 : 31 ≤ p := by omega
      have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (b p) := by positivity
      have heqR : (p : ℝ) + 1 = (2 : ℝ) ^ (b p) := by exact_mod_cast heq
      have hp31R : (31 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp31
      rw [mul_one_div, div_le_div_iff₀ hpR_pos (by positivity)]
      nlinarith
    have hinj_b : Set.InjOn b (T0_one : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hp_eq p₁ hp₁
      have h2 := hp_eq p₂ hp₂
      rw [heq] at h1
      omega
    rw [← Finset.mul_sum] at hterm
    have himg : ∑ p ∈ T0_one, (1 : ℝ) / (2 : ℝ) ^ (b p) =
        ∑ k ∈ T0_one.image b, (1 : ℝ) / (2 : ℝ) ^ k :=
      (Finset.sum_image (f := fun k => (1 : ℝ) / (2 : ℝ) ^ k) hinj_b).symm
    rw [himg] at hterm
    have hB : ∀ k ∈ T0_one.image b, Odd k ∧ 5 ≤ k := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      exact hb_props p hp
    have hsum_b := sum_inv_pow_two_odd_ge_five (T0_one.image b) hB
    linarith
  have hpart_gt : ∑ p ∈ T0_gt, (1 : ℝ) / (p : ℝ) ≤
      c * ((∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) - 1) := by
    let U := T0_gt.image sPart
    have hU_props : ∀ s ∈ U, 1 < s ∧ s.primeFactors ⊆ S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      have hs1 := (Finset.mem_filter.mp hp).2
      have hpT := hT'sub (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact ⟨hs1, (hsPart_props p hpT).2⟩
    have hmaps : ∀ p ∈ T0_gt, sPart p ∈ U := fun p hp => Finset.mem_image_of_mem sPart hp
    rw [(Finset.sum_fiberwise_of_maps_to hmaps (fun p => (1 : ℝ) / (p : ℝ))).symm]
    have hfiber : ∀ s ∈ U,
        ∑ p ∈ T0_gt.filter (fun p => sPart p = s), (1 : ℝ) / (p : ℝ) ≤ c * ((1 : ℝ) / (s : ℝ)) := by
      intro s hsU
      let Fs := T0_gt.filter (fun p => sPart p = s)
      obtain ⟨hs1, hspf⟩ := hU_props s hsU
      have hs_pos : 0 < s := by omega
      have hs_minfac_in : s.minFac ∈ S := by
        have hmf_p : s.minFac.Prime := Nat.minFac_prime (by omega)
        have hmf_dvd : s.minFac ∣ s := Nat.minFac_dvd s
        exact hspf (Nat.mem_primeFactors.mpr ⟨hmf_p, hmf_dvd, hs_pos.ne'⟩)
      have hs_ge7 : 7 ≤ s :=
        le_trans (hS_props s.minFac hs_minfac_in).2.2.2.2 (Nat.le_of_dvd hs_pos (Nat.minFac_dvd s))
      have hs_not3 : ¬ 3 ∣ s := by
        intro h3s
        have h3in : 3 ∈ S := hspf (Nat.mem_primeFactors.mpr ⟨by decide, h3s, hs_pos.ne'⟩)
        exact (hS_props 3 h3in).2.2.1 rfl
      have hp_eq_s : ∀ p ∈ Fs, p + 1 = 2 ^ (b p) * s := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_gt, hseq⟩
        rcases Finset.mem_filter.mp hp_gt with ⟨hp0, _⟩
        rcases Finset.mem_filter.mp hp0 with ⟨hpT', ht1⟩
        have hfac := hp1_fac p (hT'sub hpT')
        rw [hseq, ht1, mul_one] at hfac
        exact hfac
      have hinj_b : Set.InjOn b (Fs : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := hp_eq_s p₁ hp₁
        have h2 := hp_eq_s p₂ hp₂
        rw [heq] at h1
        omega
      have hs_mod : s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hs_mod with hs_mod1 | hs_mod2
      · have hb_odd : ∀ p ∈ Fs, Odd (b p) ∧ 1 ≤ b p := by
          intro p hp
          have hpT := hT'sub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          have hp3 := (hT_props p hpT).2.2
          have heq := hp_eq_s p hp
          have h2mod : 2 ^ (b p) % 3 = 2 := by
            have hm : (2 ^ (b p) * s) % 3 = 2 := by omega
            rw [Nat.mul_mod, hs_mod1, mul_one, Nat.mod_mod] at hm
            exact hm
          have hodd : Odd (b p) := by
            rcases Nat.even_or_odd (b p) with hev | hod
            · have := (pow_two_mod_three (b p)).1 hev; omega
            · exact hod
          obtain ⟨k, hk⟩ := hodd
          exact ⟨⟨k, hk⟩, by omega⟩
        have hsum_b : ∑ p ∈ Fs, (1 : ℝ) / (2 : ℝ) ^ (b p) ≤ 2 / 3 := by
          rw [← Finset.sum_image (f := fun k => (1 : ℝ) / (2 : ℝ) ^ k) hinj_b]
          refine sum_inv_pow_two_odd_ge_one (Fs.image b) fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          exact hb_odd p hp
        rcases hc_case with ⟨_, rfl⟩ | ⟨h7notS, rfl⟩
        · have hterm : ∑ p ∈ Fs, (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ Fs, ((14 / 13 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have heq := hp_eq_s p hp
            have hb1 := (hb_odd p hp).2
            have h2b_ge2 : 2 ≤ 2 ^ (b p) :=
              le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb1)
            have hprod_ge14 : 14 ≤ 2 ^ (b p) * s := by nlinarith
            have heqR : (p : ℝ) + 1 = (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast heq
            have h14R : (14 : ℝ) ≤ (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast hprod_ge14
            have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
            have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (b p) := by positivity
            have hrew_rhs : ((14 / 13 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) =
                14 / (13 * ((2 : ℝ) ^ (b p) * (s : ℝ))) := by field_simp
            rw [hrew_rhs, div_le_div_iff₀ hpR_pos (by positivity)]
            nlinarith
          rw [← Finset.mul_sum] at hterm
          have hnonneg : (0 : ℝ) ≤ (14 / 13 : ℝ) * ((1 : ℝ) / (s : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsum_b hnonneg
          linarith
        · have hs_ge13 : 13 ≤ s := by
            have hmf_ge11 : 11 ≤ s.minFac :=
              prime_ge_eleven_of_not_2_3_5_7
                (hS_props s.minFac hs_minfac_in).1
                (hS_props s.minFac hs_minfac_in).2.1
                (hS_props s.minFac hs_minfac_in).2.2.1
                (hS_props s.minFac hs_minfac_in).2.2.2.1
                (fun h => h7notS (h ▸ hs_minfac_in))
            have hs_ge11 : 11 ≤ s := le_trans hmf_ge11 (Nat.le_of_dvd hs_pos (Nat.minFac_dvd s))
            omega
          have hterm : ∑ p ∈ Fs, (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ Fs, ((26 / 25 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have heq := hp_eq_s p hp
            have hb1 := (hb_odd p hp).2
            have h2b_ge2 : 2 ≤ 2 ^ (b p) :=
              le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb1)
            have hprod_ge26 : 26 ≤ 2 ^ (b p) * s := by nlinarith
            have heqR : (p : ℝ) + 1 = (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast heq
            have h26R : (26 : ℝ) ≤ (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast hprod_ge26
            have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
            have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
            have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (b p) := by positivity
            have hrew_rhs : ((26 / 25 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) =
                26 / (25 * ((2 : ℝ) ^ (b p) * (s : ℝ))) := by field_simp
            rw [hrew_rhs, div_le_div_iff₀ hpR_pos (by positivity)]
            nlinarith
          rw [← Finset.mul_sum] at hterm
          have hnonneg : (0 : ℝ) ≤ (26 / 25 : ℝ) * ((1 : ℝ) / (s : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsum_b hnonneg
          linarith
      · have hb_even : ∀ p ∈ Fs, Even (b p) ∧ 2 ≤ b p := by
          intro p hp
          have hpT := hT'sub (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          have hp3 := (hT_props p hpT).2.2
          have heq := hp_eq_s p hp
          have h2mod : 2 ^ (b p) % 3 = 1 := by
            have hm : (2 ^ (b p) * s) % 3 = 2 := by omega
            rw [Nat.mul_mod, hs_mod2] at hm
            have hlt := Nat.mod_lt (2 ^ (b p)) (by decide : 0 < 3)
            omega
          have hev : Even (b p) := by
            rcases Nat.even_or_odd (b p) with hev | hod
            · exact hev
            · have := (pow_two_mod_three (b p)).2 hod; omega
          have h2dvd : 2 ∣ p + 1 := by
            obtain ⟨k, hk⟩ := (hT_props p hpT).1.odd_of_ne_two (hT_props p hpT).2.1
            exact ⟨k + 1, by omega⟩
          have hb_pos : 1 ≤ b p := Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
          obtain ⟨k, hk⟩ := hev
          exact ⟨⟨k, hk⟩, by omega⟩
        have hsum_b : ∑ p ∈ Fs, (1 : ℝ) / (2 : ℝ) ^ (b p) ≤ 1 / 3 := by
          rw [← Finset.sum_image (f := fun k => (1 : ℝ) / (2 : ℝ) ^ k) hinj_b]
          refine sum_inv_pow_two_even_ge_two (Fs.image b) fun k hk => ?_
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          exact hb_even p hp
        have hterm : ∑ p ∈ Fs, (1 : ℝ) / (p : ℝ) ≤
            ∑ p ∈ Fs, ((28 / 27 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have heq := hp_eq_s p hp
          have hb2 := (hb_even p hp).2
          have h2b_ge4 : 4 ≤ 2 ^ (b p) :=
            le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hb2)
          have hprod_ge28 : 28 ≤ 2 ^ (b p) * s := by nlinarith
          have heqR : (p : ℝ) + 1 = (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast heq
          have h28R : (28 : ℝ) ≤ (2 : ℝ) ^ (b p) * (s : ℝ) := by exact_mod_cast hprod_ge28
          have hpR_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ (b p) := by positivity
          have hrew_rhs : ((28 / 27 : ℝ) * ((1 : ℝ) / (s : ℝ))) * ((1 : ℝ) / (2 : ℝ) ^ (b p)) =
              28 / (27 * ((2 : ℝ) ^ (b p) * (s : ℝ))) := by field_simp
          rw [hrew_rhs, div_le_div_iff₀ hpR_pos (by positivity)]
          nlinarith
        rw [← Finset.mul_sum] at hterm
        have hnonneg : (0 : ℝ) ≤ (28 / 27 : ℝ) * ((1 : ℝ) / (s : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsum_b hnonneg
        have h28_le_c : (28 / 81 : ℝ) ≤ c := by
          rcases hc_case with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
        have hinv_s_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (s : ℝ) := by positivity
        have hcmp := mul_le_mul_of_nonneg_right h28_le_c hinv_s_nonneg
        linarith
    calc ∑ s ∈ U, ∑ p ∈ T0_gt.filter (fun p => sPart p = s), (1 : ℝ) / (p : ℝ)
        ≤ ∑ s ∈ U, c * ((1 : ℝ) / (s : ℝ)) := Finset.sum_le_sum hfiber
      _ = c * ∑ s ∈ U, (1 : ℝ) / (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ c * ((∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) - 1) := by
          have hc_nonneg : (0 : ℝ) ≤ c := by
            rcases hc_case with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
          exact mul_le_mul_of_nonneg_left (sum_inv_smooth_gt_one_le S hS_prime U hU_props) hc_nonneg
  linarith

private lemma euler_t1_self_bound (T T' : Finset ℕ) (tPart f : ℕ → ℕ) (rmin : ℕ)
    (hT_pos : ∀ p ∈ T, 0 < p)
    (hf_le : ∀ p ∈ T, 1 < tPart p → 2 * f p ≤ p + 1)
    (hf_inj : Set.InjOn f ((T.filter (fun p => 1 < tPart p)) : Set ℕ))
    (hT'sub : T' ⊆ T) (hrmin2 : 2 ≤ rmin) (hrmin : ∀ r ∈ T', rmin ≤ r) :
    ∑ p ∈ T'.filter (fun p => 1 < tPart p ∧ f p ∈ T'), (1 : ℝ) / (p : ℝ) ≤
      ((rmin : ℝ) / (2 * (rmin : ℝ) - 1)) * ∑ r ∈ T', (1 : ℝ) / (r : ℝ) := by
  let A := T'.filter (fun p => 1 < tPart p ∧ f p ∈ T')
  have hinjA : Set.InjOn f (A : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁ ∈ T.filter (fun p => 1 < tPart p) :=
      Finset.mem_filter.mpr ⟨hT'sub (Finset.mem_filter.mp hp₁).1, (Finset.mem_filter.mp hp₁).2.1⟩
    have h2 : p₂ ∈ T.filter (fun p => 1 < tPart p) :=
      Finset.mem_filter.mpr ⟨hT'sub (Finset.mem_filter.mp hp₂).1, (Finset.mem_filter.mp hp₂).2.1⟩
    exact hf_inj h1 h2 heq
  have hsubA : A.image f ⊆ T' := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2
  have hterm : ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ A, ((rmin : ℝ) / (2 * (rmin : ℝ) - 1)) * ((1 : ℝ) / ((f p : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpT', ht1, hfpT'⟩
    have h2f := hf_le p (hT'sub hpT') ht1
    have hrf : rmin ≤ f p := hrmin (f p) hfpT'
    have hp_pos : 0 < p := hT_pos p (hT'sub hpT')
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hfR : (rmin : ℝ) ≤ (f p : ℝ) := by exact_mod_cast hrf
    have hrminR : (2 : ℝ) ≤ (rmin : ℝ) := by exact_mod_cast hrmin2
    have h2fR : 2 * (f p : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast h2f
    have hden_pos : (0 : ℝ) < (2 * (rmin : ℝ) - 1) * (f p : ℝ) := by nlinarith
    have hrew_rhs : ((rmin : ℝ) / (2 * (rmin : ℝ) - 1)) * ((1 : ℝ) / (f p : ℝ)) =
        (rmin : ℝ) / ((2 * (rmin : ℝ) - 1) * (f p : ℝ)) := by field_simp
    rw [hrew_rhs, div_le_div_iff₀ hpR hden_pos]
    nlinarith
  rw [← Finset.mul_sum, ← Finset.sum_image (g := f) (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) hinjA] at hterm
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) hsubA
    (fun _ _ _ => by positivity)
  have hcoeff_nonneg : (0 : ℝ) ≤ (rmin : ℝ) / (2 * (rmin : ℝ) - 1) := by
    have hrminR : (2 : ℝ) ≤ (rmin : ℝ) := by exact_mod_cast hrmin2
    have : (0 : ℝ) < 2 * (rmin : ℝ) - 1 := by linarith
    positivity
  exact le_trans hterm (mul_le_mul_of_nonneg_left hle hcoeff_nonneg)

theorem h2_main : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1.H2 := by
  intro n ⟨hn_pos, hprod⟩ _ h50 hmod hn5 ⟨q, hq_prime, hq17, _, _, hq2, _⟩
  dsimp only
  set S : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
  set T : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
  set E : ℚ := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)
  set E_R : ℝ := ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
  have hE_cast : (E : ℝ) = E_R := by
    dsimp [E, E_R]
    push_cast
    rfl
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hfac2_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have hfac2_ge50 : 50 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn_ne⟩
    have h1 : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn_ne).mpr (by omega)
    simpa using h1
  have hn3 : ¬ 3 ∣ n := by
    intro h3
    have h3p : Nat.Prime 3 := by decide
    have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3p, h3, hn_ne⟩
    have hm3 := hmod 3 h3mem (by decide)
    have hpos : 0 < n.factorization 3 := h3p.factorization_pos_of_dvd hn_ne h3
    have hdvd3 : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 hpos.ne'
    omega
  have hodd_props : ∀ p ∈ n.primeFactors.erase 2,
      p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 7 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp2, hpPF⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpPF
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpPF
    have hp3 : p ≠ 3 := fun h => hn3 (h ▸ hpdvd)
    have hp5 : p ≠ 5 := fun h => hn5 (h ▸ hpdvd)
    have hp7 : 7 ≤ p := prime_ge_seven_of_not_2_3_5 hpp hp2 hp3 hp5
    have hpos : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn_ne hpdvd
    exact ⟨hpp, hp2, hp3, hp5, hp7, hpos⟩
  have hS_props : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 7 ≤ p ∧ 2 ≤ n.factorization p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hge2⟩
    obtain ⟨hpp, hp2, hp3, hp5, hp7, _⟩ := hodd_props p hpE
    exact ⟨hpp, hp2, hp3, hp5, hp7, hge2⟩
  have hT_props : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 7 ≤ p ∧ p % 3 = 1 ∧
      n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, heq1⟩
    obtain ⟨hpp, hp2, hp3, hp5, hp7, _⟩ := hodd_props p hpE
    have hpPF : p ∈ n.primeFactors := Finset.mem_of_mem_erase hpE
    have hm3 := hmod p hpPF hp2
    rw [heq1, pow_one] at hm3
    exact ⟨hpp, hp2, hp3, hp5, hp7, hm3, heq1⟩
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS_props p hp).1
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    have h1 := (hS_props p hpS).2.2.2.2.2
    have h2 := (hT_props p hpT).2.2.2.2.2.2
    omega
  have herase_eq : n.primeFactors.erase 2 = S ∪ T := by
    ext p
    simp only [Finset.mem_union, S, T, Finset.mem_filter]
    constructor
    · intro hp
      have hpos := (hodd_props p hp).2.2.2.2.2
      by_cases h2le : 2 ≤ n.factorization p
      · exact Or.inl ⟨hp, h2le⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hPF_eq : n.primeFactors = insert 2 (S ∪ T) := by
    rw [← herase_eq, Finset.insert_erase h2mem]
  have h2notST : 2 ∉ S ∪ T := by
    rw [← herase_eq]
    exact Finset.notMem_erase 2 n.primeFactors
  -- Step 1: Logarithm inequality from the unitary-perfect product equation
  have h_log_bound : Real.log 2 ≤
      (1 : ℝ) / (2 : ℝ) ^ (n.factorization 2) +
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) +
        (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) := by
    have hn_fac : ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) = (n : ℝ) := by
      exact_mod_cast prod_factorization_eq hn_ne
    have hprod_R : ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (n.factorization p)) = 2 * (n : ℝ) := by
      exact_mod_cast hprod
    have hratio : ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) = 2 := by
      have hrew : ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) =
          ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ (n.factorization p)) / (p : ℝ) ^ (n.factorization p)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        have hpow_ne : (p : ℝ) ^ (n.factorization p) ≠ 0 := by positivity
        field_simp
        ring
      rw [hrew, Finset.prod_div_distrib, hprod_R, hn_fac]
      have hnR_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_ne
      field_simp
    have hlog2 : Real.log 2 =
        ∑ p ∈ n.primeFactors, Real.log (1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p)) := by
      rw [← hratio, Real.log_prod]
      intro p hp
      have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    have hsum_le : Real.log 2 ≤
        ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) ^ (n.factorization p) := by
      rw [hlog2]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have hpos : (0 : ℝ) < 1 + (1 : ℝ) / (p : ℝ) ^ (n.factorization p) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      linarith
    rw [hPF_eq, Finset.sum_insert h2notST, Finset.sum_union hdisj] at hsum_le
    have hT_simp : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ^ (n.factorization p) =
        ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hT_props p hp).2.2.2.2.2.2, pow_one]
    rw [hT_simp] at hsum_le
    linarith
  have h2pow_le : (1 : ℝ) / (2 : ℝ) ^ (n.factorization 2) ≤ 1 / 1000000 := by
    have hge : (1000000 : ℕ) ≤ 2 ^ (n.factorization 2) :=
      le_trans (by decide : 1000000 ≤ 2 ^ 50) (Nat.pow_le_pow_right (by decide) hfac2_ge50)
    have hgeR : (1000000 : ℝ) ≤ (2 : ℝ) ^ (n.factorization 2) := by exact_mod_cast hge
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact hgeR
  -- Step 2: Bound ∑_{p ∈ S} 1 / p^{e_p} in terms of E_R - 1
  have hS_bound : ∀ pmin : ℕ, 1 ≤ pmin → (∀ p ∈ S, pmin ≤ p) →
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (n.factorization p) ≤ (1 / (pmin : ℝ)) * (E_R - 1) := by
    intro pmin hpmin1 hpmin
    have hU_S : ∀ p ∈ S, 1 < p ∧ p.primeFactors ⊆ S := by
      intro p hp
      have hpp := (hS_props p hp).1
      refine ⟨hpp.one_lt, ?_⟩
      rw [hpp.primeFactors]
      exact Finset.singleton_subset_iff.mpr hp
    have hinv_S := sum_inv_smooth_gt_one_le S hS_prime S hU_S
    have hterm : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (n.factorization p) ≤
        ∑ p ∈ S, (1 / (pmin : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (hS_props p hp).1
      have he2 := (hS_props p hp).2.2.2.2.2
      have hpm : pmin ≤ p := hpmin p hp
      have hnat : pmin * p ≤ p ^ (n.factorization p) :=
        le_trans (Nat.mul_le_mul_right p hpm)
          (by rw [← sq]; exact Nat.pow_le_pow_right hpp.pos he2)
      have hR : (pmin : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ (n.factorization p) := by exact_mod_cast hnat
      have hpminR : (0 : ℝ) < (pmin : ℝ) := by exact_mod_cast hpmin1
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (n.factorization p) := by positivity
      rw [one_div_mul_one_div, one_div_le_one_div hpow_pos (mul_pos hpminR hpR)]
      exact hR
    rw [← Finset.mul_sum] at hterm
    have hpminR : (0 : ℝ) ≤ 1 / (pmin : ℝ) := by positivity
    exact le_trans hterm (mul_le_mul_of_nonneg_left hinv_S hpminR)
  -- Step 3: Factor p + 1 = 2^{b p} * sPart p * tPart p for p ∈ T
  let b : ℕ → ℕ := fun p => (p + 1).factorization 2
  let sPart : ℕ → ℕ := fun p => ∏ r ∈ S, r ^ ((p + 1).factorization r)
  let tPart : ℕ → ℕ := fun p => ∏ r ∈ T, r ^ ((p + 1).factorization r)
  have hp1_dvd_2n : ∀ p ∈ T, p + 1 ∣ 2 * n := by
    intro p hp
    have hpPF : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
    have h1 := (hT_props p hp).2.2.2.2.2.2
    rw [← hprod]
    have hdvd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hpPF
    rwa [h1, pow_one, add_comm] at hdvd
  have hp1_pf_sub : ∀ p ∈ T, (p + 1).primeFactors ⊆ insert 2 (S ∪ T) := by
    intro p hp r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) (hp1_dvd_2n p hp)
    rw [← hPF_eq]
    rcases hrp.dvd_mul.mp hrdvd with hr2 | hrn
    · have hr_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2
      rwa [hr_eq]
    · exact Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn_ne⟩
  have hp1_fac : ∀ p ∈ T, p + 1 = 2 ^ (b p) * sPart p * tPart p := by
    intro p hp
    have hp1_ne : p + 1 ≠ 0 := by omega
    have hself := prod_factorization_eq hp1_ne
    have hfull : ∏ r ∈ insert 2 (S ∪ T), r ^ ((p + 1).factorization r) =
        ∏ r ∈ (p + 1).primeFactors, r ^ ((p + 1).factorization r) := by
      refine (Finset.prod_subset (hp1_pf_sub p hp) ?_).symm
      intro r hr_ins hrnot
      have hrp : r.Prime := by
        rw [← hPF_eq] at hr_ins
        exact Nat.prime_of_mem_primeFactors hr_ins
      have hzero : (p + 1).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
          hrnot (Nat.mem_primeFactors.mpr ⟨hrp, hdvd, hp1_ne⟩))
      rw [hzero, pow_zero]
    rw [← hself, ← hfull, Finset.prod_insert h2notST, Finset.prod_union hdisj, mul_assoc]
  have hsPart_props : ∀ p ∈ T, 0 < sPart p ∧ (sPart p).primeFactors ⊆ S := by
    intro p hp
    have hs_pos : 0 < sPart p := by
      refine Finset.prod_pos fun r hr => pow_pos (hS_prime r hr).pos _
    refine ⟨hs_pos, ?_⟩
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrdvd : r ∣ ∏ x ∈ S, x ^ ((p + 1).factorization x) := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨x, hxS, hrx⟩ := (hrp.prime.dvd_finsetProd_iff _).mp hrdvd
    have hrx' : r ∣ x := hrp.dvd_of_dvd_pow hrx
    have hreq : r = x := (Nat.prime_dvd_prime_iff_eq hrp (hS_prime x hxS)).mp hrx'
    rwa [hreq]
  have hT_unique : ∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ p₁ + 1 → r ∣ p₂ + 1 → p₁ = p₂ := by
    intro r hr p₁ hp₁ p₂ hp₂ hd₁ hd₂
    by_contra hne
    have hsub : ({p₁, p₂} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hp₁).1
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hp₂).1
    have hprod_dvd : (∏ x ∈ ({p₁, p₂} : Finset ℕ), (1 + x ^ n.factorization x)) ∣ 2 * n := by
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hne, (hT_props p₁ hp₁).2.2.2.2.2.2, (hT_props p₂ hp₂).2.2.2.2.2.2,
      pow_one, pow_one, add_comm 1 p₁, add_comm 1 p₂] at hprod_dvd
    have hr2 : r ^ 2 ∣ 2 * n := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hd₁ hd₂) hprod_dvd
    have hrp := (hT_props r hr).1
    have hr2_ne : r ≠ 2 := (hT_props r hr).2.1
    have h2n_ne : 2 * n ≠ 0 := by omega
    have hle : 2 ≤ (2 * n).factorization r := (hrp.pow_dvd_iff_le_factorization h2n_ne).mp hr2
    have h2fac_zero : (2 : ℕ).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h =>
        hr2_ne ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h))
    rw [Nat.factorization_mul (by decide) hn_ne, Finsupp.add_apply, h2fac_zero, zero_add] at hle
    have hr1 := (hT_props r hr).2.2.2.2.2.2
    omega
  -- Define f p := (tPart p).minFac for p ∈ T with 1 < tPart p
  let f : ℕ → ℕ := fun p => (tPart p).minFac
  have hf_props : ∀ p ∈ T, 1 < tPart p → f p ∈ T ∧ f p ∣ p + 1 ∧ 2 * f p ≤ p + 1 := by
    intro p hp ht1
    have hfp : (f p).Prime := Nat.minFac_prime (by omega)
    have hfdvd_t : f p ∣ tPart p := Nat.minFac_dvd (tPart p)
    obtain ⟨r, hrT, hfr⟩ := (hfp.prime.dvd_finsetProd_iff _).mp hfdvd_t
    have hfeq : f p = r := (Nat.prime_dvd_prime_iff_eq hfp (hT_props r hrT).1).mp (hfp.dvd_of_dvd_pow hfr)
    have hfT : f p ∈ T := hfeq ▸ hrT
    have hfdvd_p1 : f p ∣ p + 1 := by
      rw [hp1_fac p hp]
      exact dvd_mul_of_dvd_right hfdvd_t _
    have h2dvd_p1 : 2 ∣ p + 1 := by
      have hop := (hT_props p hp).1.odd_of_ne_two (hT_props p hp).2.1
      obtain ⟨k, hk⟩ := hop
      exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime 2 (f p) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
        (hT_props (f p) hfT).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hfp).mp h).symm)
    have h2f_dvd : 2 * f p ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd_p1 hfdvd_p1
    have h2f_le : 2 * f p ≤ p + 1 := Nat.le_of_dvd (by omega) h2f_dvd
    exact ⟨hfT, hfdvd_p1, h2f_le⟩
  have hf_inj : Set.InjOn f ((T.filter (fun p => 1 < tPart p)) : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁T, ht₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂T, ht₂⟩
    obtain ⟨hfT, hfd₁, _⟩ := hf_props p₁ hp₁T ht₁
    obtain ⟨_, hfd₂, _⟩ := hf_props p₂ hp₂T ht₂
    rw [← heq] at hfd₂
    exact hT_unique (f p₁) hfT p₁ hp₁T p₂ hp₂T hfd₁ hfd₂
  -- Step 4: Bound ∑_{p ∈ T', tPart p = 1} 1 / p and self-map bound via helper lemmas
  have hT0_bound : ∀ (T' : Finset ℕ) (c : ℝ), T' ⊆ T → 7 ∉ T' →
      ((7 ∈ S ∧ c = 28 / 39) ∨ (7 ∉ S ∧ c = 52 / 75)) →
      ∑ p ∈ T'.filter (fun p => tPart p = 1), (1 : ℝ) / (p : ℝ) ≤ 4 / 93 + c * (E_R - 1) := by
    intro T' c hT'sub h7notT' hc_case
    exact euler_t0_bound S T T' c sPart tPart
      (fun p hp => ⟨(hS_props p hp).1, (hS_props p hp).2.1, (hS_props p hp).2.2.1,
        (hS_props p hp).2.2.2.1, (hS_props p hp).2.2.2.2.1⟩)
      (fun p hp => ⟨(hT_props p hp).1, (hT_props p hp).2.1, (hT_props p hp).2.2.2.2.2.1⟩)
      hp1_fac hsPart_props hT'sub h7notT' hc_case
  have hT1_self_bound : ∀ (T' : Finset ℕ) (rmin : ℕ), T' ⊆ T → 2 ≤ rmin →
      (∀ r ∈ T', rmin ≤ r) →
      ∑ p ∈ T'.filter (fun p => 1 < tPart p ∧ f p ∈ T'), (1 : ℝ) / (p : ℝ) ≤
        ((rmin : ℝ) / (2 * (rmin : ℝ) - 1)) * ∑ r ∈ T', (1 : ℝ) / (r : ℝ) := by
    intro T' rmin hT'sub hrmin2 hrmin
    exact euler_t1_self_bound T T' tPart f rmin
      (fun p hp => (hT_props p hp).1.pos)
      (fun p hp ht1 => (hf_props p hp ht1).2.2)
      hf_inj hT'sub hrmin2 hrmin
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by
    have h9 := Real.log_two_gt_d9
    linarith
  -- Step 5: Prove 7 ∈ S → 27 / 20 < E_R
  have h_case7S : 7 ∈ S → (27 / 20 : ℝ) < E_R := by
    intro h7S
    by_contra hle
    push Not at hle
    have h7notT : 7 ∉ T := Finset.disjoint_left.mp hdisj h7S
    have hT_ge13 : ∀ r ∈ T, 13 ≤ r := fun r hr =>
      prime_mod3_eq1_ge13 (hT_props r hr).1 (hT_props r hr).2.2.2.2.2.1 (fun h => h7notT (h ▸ hr))
    have hT0 := hT0_bound T (28 / 39) (Finset.Subset.refl T) h7notT (Or.inl ⟨h7S, rfl⟩)
    have hT1 := hT1_self_bound T 13 (Finset.Subset.refl T) (by decide) hT_ge13
    have hT_split : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ T.filter (fun p => tPart p = 1), (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ T.filter (fun p => 1 < tPart p ∧ f p ∈ T), (1 : ℝ) / (p : ℝ)) := by
      have hdis : Disjoint (T.filter (fun p => tPart p = 1))
          (T.filter (fun p => 1 < tPart p ∧ f p ∈ T)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hun : T = T.filter (fun p => tPart p = 1) ∪
          T.filter (fun p => 1 < tPart p ∧ f p ∈ T) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have ht_pos : 0 < tPart p := Finset.prod_pos fun r hr => pow_pos (hT_props r hr).1.pos _
          by_cases ht1 : tPart p = 1
          · exact Or.inl ⟨hp, ht1⟩
          · exact Or.inr ⟨hp, by omega, (hf_props p hp (by omega)).1⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hun]
      exact Finset.sum_union hdis
    have hS_le := hS_bound 7 (by decide) (fun p hp => (hS_props p hp).2.2.2.2.1)
    rw [show (1 : ℝ) / ((7 : ℕ) : ℝ) = 1 / 7 by norm_num] at hS_le
    rw [show ((13 : ℕ) : ℝ) / (2 * ((13 : ℕ) : ℝ) - 1) = 13 / 25 by norm_num] at hT1
    linarith only [h_log_bound, h2pow_le, hS_le, hT_split, hT0, hT1, hle, hlog2_gt]
  -- Step 6: Prove 11 / 9 < E_R (splits into 7 ∈ S vs 7 ∉ S)
  have h_E_gt : (11 / 9 : ℝ) < E_R := by
    by_cases h7S : 7 ∈ S
    · have h27 := h_case7S h7S
      linarith only [h27]
    · by_contra hle
      push Not at hle
      have hS_ge11 : ∀ p ∈ S, 11 ≤ p := fun p hp =>
        prime_ge_eleven_of_not_2_3_5_7 (hS_props p hp).1 (hS_props p hp).2.1
          (hS_props p hp).2.2.1 (hS_props p hp).2.2.2.1 (fun h => h7S (h ▸ hp))
      have hS_le := hS_bound 11 (by decide) hS_ge11
      rw [show (1 : ℝ) / ((11 : ℕ) : ℝ) = 1 / 11 by norm_num] at hS_le
      by_cases h7T : 7 ∈ T
      · by_cases h13T : 13 ∈ T
        · -- Subcase 4: 7 ∉ S, 7 ∈ T, 13 ∈ T
          let T'' := (T.erase 7).erase 13
          have hT''sub : T'' ⊆ T :=
            Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
          have h7notT'' : 7 ∉ T'' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          have h13notT'' : 13 ∉ T'' := fun h => (Finset.mem_erase.mp h).1 rfl
          have hT''_ge19 : ∀ r ∈ T'', 19 ≤ r := fun r hr =>
            prime_mod3_eq1_ge19 (hT_props r (hT''sub hr)).1 (hT_props r (hT''sub hr)).2.2.2.2.2.1
              (fun h => h7notT'' (h ▸ hr)) (fun h => h13notT'' (h ▸ hr))
          have hT_decomp : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) =
              (1 : ℝ) / 7 + (1 : ℝ) / 13 + ∑ p ∈ T'', (1 : ℝ) / (p : ℝ) := by
            have h13er : 13 ∈ T.erase 7 := Finset.mem_erase.mpr ⟨by decide, h13T⟩
            have h1 := Finset.add_sum_erase T (fun p => (1 : ℝ) / (p : ℝ)) h7T
            have h2 := Finset.add_sum_erase (T.erase 7) (fun p => (1 : ℝ) / (p : ℝ)) h13er
            rw [show (1 : ℝ) / ((7 : ℕ) : ℝ) = 1 / 7 by norm_num] at h1
            rw [show (1 : ℝ) / ((13 : ℕ) : ℝ) = 1 / 13 by norm_num] at h2
            linarith only [h1, h2]
          -- No p ∈ T'' can have f p = 7 (since 7 ∣ 13 + 1 and 13 ∈ T, 13 ∉ T'')
          have hno7 : ∀ p ∈ T'', 1 < tPart p → f p ≠ 7 := by
            intro p hp ht1 hfp7
            have h7dvd : 7 ∣ p + 1 := hfp7 ▸ (hf_props p (hT''sub hp) ht1).2.1
            have hpeq := hT_unique 7 h7T p (hT''sub hp) 13 h13T h7dvd (by decide)
            exact h13notT'' (hpeq ▸ hp)
          let A0 := T''.filter (fun p => tPart p = 1)
          let A13 := T''.filter (fun p => 1 < tPart p ∧ f p = 13)
          let Agt := T''.filter (fun p => 1 < tPart p ∧ f p ∈ T'')
          have hT''_split : ∑ p ∈ T'', (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ A0, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ A13, (1 : ℝ) / (p : ℝ)) +
              (∑ p ∈ Agt, (1 : ℝ) / (p : ℝ)) := by
            have hd01 : Disjoint A0 A13 := by
              rw [Finset.disjoint_left]; intro p h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
            have hd02 : Disjoint (A0 ∪ A13) Agt := by
              rw [Finset.disjoint_left]; intro p h1 h2
              rcases Finset.mem_union.mp h1 with ha | hb
              · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp h2).2.1; omega
              · have hfp13 := (Finset.mem_filter.mp hb).2.2
                have hfpT'' := (Finset.mem_filter.mp h2).2.2
                exact h13notT'' (hfp13 ▸ hfpT'')
            have hun : T'' = (A0 ∪ A13) ∪ Agt := by
              ext p
              simp only [Finset.mem_union, A0, A13, Agt, Finset.mem_filter]
              constructor
              · intro hp
                have hpT := hT''sub hp
                have ht_pos : 0 < tPart p := Finset.prod_pos fun r hr => pow_pos (hT_props r hr).1.pos _
                by_cases ht1 : tPart p = 1
                · exact Or.inl (Or.inl ⟨hp, ht1⟩)
                · have hgt1 : 1 < tPart p := by omega
                  have hfT := (hf_props p hpT hgt1).1
                  have hfne7 := hno7 p hp hgt1
                  by_cases hf13 : f p = 13
                  · exact Or.inl (Or.inr ⟨hp, hgt1, hf13⟩)
                  · exact Or.inr ⟨hp, hgt1,
                      Finset.mem_erase.mpr ⟨hf13, Finset.mem_erase.mpr ⟨hfne7, hfT⟩⟩⟩
              · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
            conv_lhs => rw [hun]
            rw [Finset.sum_union hd02, Finset.sum_union hd01]
          have hA13_bound : ∑ p ∈ A13, (1 : ℝ) / (p : ℝ) ≤ 1 / 51 := by
            have hcard : A13.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
              rcases Finset.mem_filter.mp hp₁ with ⟨h1T'', ht1, hf1⟩
              rcases Finset.mem_filter.mp hp₂ with ⟨h2T'', ht2, hf2⟩
              exact hf_inj
                (Finset.mem_filter.mpr ⟨hT''sub h1T'', ht1⟩)
                (Finset.mem_filter.mpr ⟨hT''sub h2T'', ht2⟩) (by omega)
            have hterm : ∀ p ∈ A13, (1 : ℝ) / (p : ℝ) ≤ 1 / 51 := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpT'', ht1, hfp13⟩
              have hpT := hT''sub hpT''
              have h13dvd : 13 ∣ p + 1 := hfp13 ▸ (hf_props p hpT ht1).2.1
              have h2dvd : 2 ∣ p + 1 := by
                obtain ⟨k, hk⟩ := (hT_props p hpT).1.odd_of_ne_two (hT_props p hpT).2.1
                exact ⟨k + 1, by omega⟩
              have h26dvd : 26 ∣ p + 1 :=
                (by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2dvd h13dvd
              obtain ⟨k, hk⟩ := h26dvd
              have hp51 : 51 ≤ p := by
                by_contra hlt
                have hk1 : k ≤ 1 := by omega
                interval_cases k
                · omega
                · have hp25 : p = 25 := by omega
                  have hprime25 : Nat.Prime 25 := hp25 ▸ (hT_props p hpT).1
                  exact absurd hprime25 (by decide)
              have hp51R : (51 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp51
              rw [one_div_le_one_div (by linarith) (by norm_num)]
              exact hp51R
            calc ∑ p ∈ A13, (1 : ℝ) / (p : ℝ)
                ≤ ∑ _p ∈ A13, (1 / 51 : ℝ) := Finset.sum_le_sum hterm
              _ = (A13.card : ℝ) * (1 / 51 : ℝ) := by simp
              _ ≤ 1 * (1 / 51 : ℝ) := by
                  have hcR : (A13.card : ℝ) ≤ 1 := by exact_mod_cast hcard
                  linarith
              _ = 1 / 51 := one_mul _
          have hA0 := hT0_bound T'' (52 / 75) hT''sub h7notT'' (Or.inr ⟨h7S, rfl⟩)
          have hAgt := hT1_self_bound T'' 19 hT''sub (by decide) hT''_ge19
          rw [show ((19 : ℕ) : ℝ) / (2 * ((19 : ℕ) : ℝ) - 1) = 19 / 37 by norm_num] at hAgt
          change ∑ p ∈ A0, (1 : ℝ) / (p : ℝ) ≤ 4 / 93 + 52 / 75 * (E_R - 1) at hA0
          change ∑ p ∈ Agt, (1 : ℝ) / (p : ℝ) ≤ 19 / 37 * ∑ r ∈ T'', (1 : ℝ) / (r : ℝ) at hAgt
          linarith only [h_log_bound, h2pow_le, hS_le, hT_decomp, hT''_split, hA0, hA13_bound, hAgt, hle, hlog2_gt]
        · -- Subcase 3: 7 ∉ S, 7 ∈ T, 13 ∉ T
          let T'' := T.erase 7
          have hT''sub : T'' ⊆ T := Finset.erase_subset 7 T
          have h7notT'' : 7 ∉ T'' := Finset.notMem_erase 7 T
          have h13notT'' : 13 ∉ T'' := fun h => h13T (hT''sub h)
          have hT''_ge19 : ∀ r ∈ T'', 19 ≤ r := fun r hr =>
            prime_mod3_eq1_ge19 (hT_props r (hT''sub hr)).1 (hT_props r (hT''sub hr)).2.2.2.2.2.1
              (fun h => h7notT'' (h ▸ hr)) (fun h => h13notT'' (h ▸ hr))
          have hT_decomp : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) =
              (1 : ℝ) / 7 + ∑ p ∈ T'', (1 : ℝ) / (p : ℝ) := by
            have h1 := Finset.add_sum_erase T (fun p => (1 : ℝ) / (p : ℝ)) h7T
            rw [show (1 : ℝ) / ((7 : ℕ) : ℝ) = 1 / 7 by norm_num] at h1
            linarith only [h1]
          let A0 := T''.filter (fun p => tPart p = 1)
          let A7 := T''.filter (fun p => 1 < tPart p ∧ f p = 7)
          let Agt := T''.filter (fun p => 1 < tPart p ∧ f p ∈ T'')
          have hT''_split : ∑ p ∈ T'', (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ A0, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ A7, (1 : ℝ) / (p : ℝ)) +
              (∑ p ∈ Agt, (1 : ℝ) / (p : ℝ)) := by
            have hd01 : Disjoint A0 A7 := by
              rw [Finset.disjoint_left]; intro p h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
            have hd02 : Disjoint (A0 ∪ A7) Agt := by
              rw [Finset.disjoint_left]; intro p h1 h2
              rcases Finset.mem_union.mp h1 with ha | hb
              · have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp h2).2.1; omega
              · have hfp7 := (Finset.mem_filter.mp hb).2.2
                have hfpT'' := (Finset.mem_filter.mp h2).2.2
                exact h7notT'' (hfp7 ▸ hfpT'')
            have hun : T'' = (A0 ∪ A7) ∪ Agt := by
              ext p
              simp only [Finset.mem_union, A0, A7, Agt, Finset.mem_filter]
              constructor
              · intro hp
                have hpT := hT''sub hp
                have ht_pos : 0 < tPart p := Finset.prod_pos fun r hr => pow_pos (hT_props r hr).1.pos _
                by_cases ht1 : tPart p = 1
                · exact Or.inl (Or.inl ⟨hp, ht1⟩)
                · have hgt1 : 1 < tPart p := by omega
                  have hfT := (hf_props p hpT hgt1).1
                  by_cases hf7 : f p = 7
                  · exact Or.inl (Or.inr ⟨hp, hgt1, hf7⟩)
                  · exact Or.inr ⟨hp, hgt1, Finset.mem_erase.mpr ⟨hf7, hfT⟩⟩
              · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
            conv_lhs => rw [hun]
            rw [Finset.sum_union hd02, Finset.sum_union hd01]
          have hA7_bound : ∑ p ∈ A7, (1 : ℝ) / (p : ℝ) ≤ 1 / 27 := by
            have hcard : A7.card ≤ 1 := by
              refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
              rcases Finset.mem_filter.mp hp₁ with ⟨h1T'', ht1, hf1⟩
              rcases Finset.mem_filter.mp hp₂ with ⟨h2T'', ht2, hf2⟩
              exact hf_inj
                (Finset.mem_filter.mpr ⟨hT''sub h1T'', ht1⟩)
                (Finset.mem_filter.mpr ⟨hT''sub h2T'', ht2⟩) (by omega)
            have hterm : ∀ p ∈ A7, (1 : ℝ) / (p : ℝ) ≤ 1 / 27 := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpT'', ht1, hfp7⟩
              have hpT := hT''sub hpT''
              have h7dvd : 7 ∣ p + 1 := hfp7 ▸ (hf_props p hpT ht1).2.1
              have h2dvd : 2 ∣ p + 1 := by
                obtain ⟨k, hk⟩ := (hT_props p hpT).1.odd_of_ne_two (hT_props p hpT).2.1
                exact ⟨k + 1, by omega⟩
              have h14dvd : 14 ∣ p + 1 :=
                (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2dvd h7dvd
              obtain ⟨k, hk⟩ := h14dvd
              have hp27 : 27 ≤ p := by
                by_contra hlt
                have hk1 : k ≤ 1 := by omega
                interval_cases k
                · omega
                · have hp13 : p = 13 := by omega
                  exact h13notT'' (hp13 ▸ hpT'')
              have hp27R : (27 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp27
              rw [one_div_le_one_div (by linarith) (by norm_num)]
              exact hp27R
            calc ∑ p ∈ A7, (1 : ℝ) / (p : ℝ)
                ≤ ∑ _p ∈ A7, (1 / 27 : ℝ) := Finset.sum_le_sum hterm
              _ = (A7.card : ℝ) * (1 / 27 : ℝ) := by simp
              _ ≤ 1 * (1 / 27 : ℝ) := by
                  have hcR : (A7.card : ℝ) ≤ 1 := by exact_mod_cast hcard
                  linarith
              _ = 1 / 27 := one_mul _
          have hA0 := hT0_bound T'' (52 / 75) hT''sub h7notT'' (Or.inr ⟨h7S, rfl⟩)
          have hAgt := hT1_self_bound T'' 19 hT''sub (by decide) hT''_ge19
          rw [show ((19 : ℕ) : ℝ) / (2 * ((19 : ℕ) : ℝ) - 1) = 19 / 37 by norm_num] at hAgt
          change ∑ p ∈ A0, (1 : ℝ) / (p : ℝ) ≤ 4 / 93 + 52 / 75 * (E_R - 1) at hA0
          change ∑ p ∈ Agt, (1 : ℝ) / (p : ℝ) ≤ 19 / 37 * ∑ r ∈ T'', (1 : ℝ) / (r : ℝ) at hAgt
          linarith only [h_log_bound, h2pow_le, hS_le, hT_decomp, hT''_split, hA0, hA7_bound, hAgt, hle, hlog2_gt]
      · -- Subcase 2: 7 ∉ S, 7 ∉ T
        have hT_ge13 : ∀ r ∈ T, 13 ≤ r := fun r hr =>
          prime_mod3_eq1_ge13 (hT_props r hr).1 (hT_props r hr).2.2.2.2.2.1 (fun h => h7T (h ▸ hr))
        have hT0 := hT0_bound T (52 / 75) (Finset.Subset.refl T) h7T (Or.inr ⟨h7S, rfl⟩)
        have hT1 := hT1_self_bound T 13 (Finset.Subset.refl T) (by decide) hT_ge13
        have hT_split : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) =
            (∑ p ∈ T.filter (fun p => tPart p = 1), (1 : ℝ) / (p : ℝ)) +
            (∑ p ∈ T.filter (fun p => 1 < tPart p ∧ f p ∈ T), (1 : ℝ) / (p : ℝ)) := by
          have hdis : Disjoint (T.filter (fun p => tPart p = 1))
              (T.filter (fun p => 1 < tPart p ∧ f p ∈ T)) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2.1
            omega
          have hun : T = T.filter (fun p => tPart p = 1) ∪
              T.filter (fun p => 1 < tPart p ∧ f p ∈ T) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hp
              have ht_pos : 0 < tPart p := Finset.prod_pos fun r hr => pow_pos (hT_props r hr).1.pos _
              by_cases ht1 : tPart p = 1
              · exact Or.inl ⟨hp, ht1⟩
              · exact Or.inr ⟨hp, by omega, (hf_props p hp (by omega)).1⟩
            · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
          conv_lhs => rw [hun]
          exact Finset.sum_union hdis
        rw [show ((13 : ℕ) : ℝ) / (2 * ((13 : ℕ) : ℝ) - 1) = 13 / 25 by norm_num] at hT1
        linarith only [h_log_bound, h2pow_le, hS_le, hT_split, hT0, hT1, hle, hlog2_gt]
  -- Step 7: Deduce 3 ≤ S.card using q ∈ S (q ≥ 17)
  have hq_in_S : q ∈ S := by
    have hq_dvd_n : q ∣ n := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
    have hq_PF : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, hn_ne⟩
    have hq_fac2 : 2 ≤ n.factorization q := (hq_prime.pow_dvd_iff_le_factorization hn_ne).mp hq2
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hq_PF⟩, hq_fac2⟩
  have hS_card3 : 3 ≤ S.card := by
    by_contra hlt
    have hq_ratio : ((q : ℝ) / ((q : ℝ) - 1)) ≤ 17 / 16 := by
      have h := rat_div_mono (by decide : 2 ≤ 17) hq17
      norm_num at h
      exact h
    have hS_er_le1 : (S.erase q).card ≤ 1 := by
      have hcard_er := Finset.card_erase_of_mem hq_in_S
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_er_le1 with h0 | h1
    · have hS_eq : S = {q} := by
        have hemp : S.erase q = ∅ := Finset.card_eq_zero.mp h0
        rw [← Finset.insert_erase hq_in_S, hemp]
        rfl
      have hE_eq : E_R = (q : ℝ) / ((q : ℝ) - 1) := by
        dsimp [E_R]
        rw [hS_eq, Finset.prod_singleton]
      linarith only [h_E_gt, hE_eq, hq_ratio]
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_er : p ∈ S.erase q := by rw [hp_eq]; exact Finset.mem_singleton_self p
      rcases Finset.mem_erase.mp hp_er with ⟨hpq, hpS⟩
      have hS_eq : S = {q, p} := by
        rw [← Finset.insert_erase hq_in_S, hp_eq]
      have hE_eq : E_R = ((q : ℝ) / ((q : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) := by
        dsimp [E_R]
        rw [hS_eq, Finset.prod_pair (Ne.symm hpq)]
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        have hqR : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq17
        have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        positivity
      by_cases hp7 : p = 7
      · have h7S : 7 ∈ S := hp7 ▸ hpS
        have h27 := h_case7S h7S
        rw [hp7] at hE_eq
        rw [show ((7 : ℕ) : ℝ) / (((7 : ℕ) : ℝ) - 1) = 7 / 6 by norm_num] at hE_eq
        linarith only [h27, hE_eq, hq_ratio]
      · have hp11 : 11 ≤ p :=
          prime_ge_eleven_of_not_2_3_5_7 (hS_props p hpS).1 (hS_props p hpS).2.1
            (hS_props p hpS).2.2.1 (hS_props p hpS).2.2.2.1 hp7
        have hp_ratio : ((p : ℝ) / ((p : ℝ) - 1)) ≤ 11 / 10 := by
          have h := rat_div_mono (by decide : 2 ≤ 11) hp11
          norm_num at h
          exact h
        have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
          have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        have hprod_le : ((q : ℝ) / ((q : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) ≤
            (17 / 16 : ℝ) * (11 / 10 : ℝ) :=
          mul_le_mul hq_ratio hp_ratio hp_nonneg (by norm_num)
        linarith only [h_E_gt, hE_eq, hprod_le]
  refine ⟨?_, ?_, hS_card3⟩
  · have h1 : ((11 / 9 : ℚ) : ℝ) < (E : ℝ) := by
      rw [hE_cast]
      push_cast
      exact h_E_gt
    exact_mod_cast h1
  · intro h7S
    have h2 : ((27 / 20 : ℚ) : ℝ) < (E : ℝ) := by
      rw [hE_cast]
      push_cast
      exact h_case7S h7S
    exact_mod_cast h2

end OMA.S_Erdos1052_R6_H3_R2_H3_R3_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H1_R1.H2 :=
  OMA.S_Erdos1052_R6_H3_R2_H3_R3_H1_R1_H2.h2_main

import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1`
(Brun–Titchmarsh inequality: `π(B) - π(A) ≤ C * (B - A) / log (B - A)` for `2 ≤ A`, `2 ≤ B - A`)

100% elementary proof via Selberg's upper bound sieve with optimal weights `λ_d` (`d ≤ z = (B - A)^{1/4}`):
1. `∑_{d ∣ n, d ≤ z} λ_d = 1` for primes `n > z`.
2. Diagonalization `∑_{d₁, d₂ ≤ z} λ_{d₁} λ_{d₂} / lcm(d₁, d₂) = ∑_{r ≤ z} φ(r) ξ_r^2 = 1 / G(z)`.
3. `|λ_d| ≤ 1` for all `d ≤ z` via `∑_{k ∣ d} 1 / φ(k) = d / φ(d)` for squarefree `d`.
4. `G(z) = ∑_{r ≤ z, sqfree} 1 / φ(r) ≥ ∑_{n ≤ z} 1 / n ≥ log z`.
-/

open Finset Real
open scoped ArithmeticFunction.Moebius Classical

namespace BrunTitchmarsh

/-- For squarefree `d ≥ 1`, `∑_{k ∣ d} 1 / φ(k) = d / φ(d)`. -/
lemma sum_inv_totient_divisors_sqfree {d : ℕ} (hd : Squarefree d) :
    ∑ k ∈ d.divisors, (1 : ℝ) / (Nat.totient k : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hd0 : d ≠ 0 := hd.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      rcases hpd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hd0
      have hm_sq : Squarefree m := hd.of_mul_right
      have hpm : ¬ p ∣ m := by
        intro h
        have hsq : p * p ∣ p * m := mul_dvd_mul_left p h
        exact hp.not_isUnit (hd p hsq)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.2 hpm
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have ihm := ih m hm_lt hm_sq
      -- Divisors of `p * m` are `m.divisors` ∪ `m.divisors.image (p * ·)` (disjoint!)
      have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
        rw [Finset.disjoint_left]
        intro x hxm hxpm
        rcases Finset.mem_image.1 hxpm with ⟨k, _, rfl⟩
        exact hpm (dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors hxm))
      have hdiv : (p * m).divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
        ext x; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hx, _⟩
          by_cases hpx : p ∣ x
          · rcases hpx with ⟨k, rfl⟩
            right; refine ⟨k, ⟨?_, hm0⟩, rfl⟩
            exact (mul_dvd_mul_iff_left hp.ne_zero).1 hx
          · left
            have hcopx : Nat.Coprime p x := hp.coprime_iff_not_dvd.2 hpx
            exact ⟨(hcopx.symm.dvd_of_dvd_mul_left hx), hm0⟩
        · rintro (⟨hx, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hx p, hd0⟩
          · exact ⟨mul_dvd_mul_left p hk, hd0⟩
      rw [hdiv, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
      have hphi_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.pos]; simp
      have hphi_p0 : (0 : ℝ) < (Nat.totient p : ℝ) := by exact_mod_cast Nat.totient_pos.2 hp.pos
      have hsum_img : ∑ k ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * k) : ℝ) =
          (1 / (Nat.totient p : ℝ)) * ∑ k ∈ m.divisors, (1 : ℝ) / (Nat.totient k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpk : Nat.Coprime p k := hp.coprime_iff_not_dvd.2 fun h => hpm (dvd_trans h (Nat.dvd_of_mem_divisors hk))
        rw [Nat.totient_mul hpk, Nat.cast_mul]; ring
      rw [hsum_img, ← one_add_mul, ihm, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
      have hphim0 : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hm0)).ne'
      rw [hphi_p] at hphi_p0 ⊢
      field_simp [hphi_p0.ne', hphim0]; ring

/-- Harmonic lower bound `Real.log (N : ℝ) ≤ ∑_{n=1}^N 1 / n` for `N ≥ 1`. -/
lemma log_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div (by positivity) hk0.ne']
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by push_cast; field_simp [hk0.ne']; ring
      linarith
    -- Wait: we need `1 / (k + 1)`, not `1 / k`! Use `Real.log (N + 1) ≤ ∑_{n=1}^N 1 / n` instead!
    have hstrong : ∀ m : ℕ, 1 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
        norm_num
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      | succ j hj ihj =>
        have hIcc' : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp)]
        have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hst : Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) hj1.ne']
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))
          have h2 : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = 1 / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hj1.ne']; ring
          linarith
        linarith
    have hle : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hs := hstrong (k + 1) (by omega)
    rw [hIcc, Finset.sum_insert (by simp)] at hs
    linarith

/-- Selberg's `G(Z) = ∑_{r ≤ Z, sqfree} 1 / φ(r)` dominates the harmonic sum `∑_{n ≤ Z} 1 / n`. -/
lemma harmonic_le_selbergG (Z : ℕ) (hZ : 1 ≤ Z) :
    ∑ n ∈ Finset.Icc 1 Z, (1 : ℝ) / (n : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 Z).filter Squarefree, (1 : ℝ) / (Nat.totient r : ℝ) := by
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_sq : ∀ n ∈ Finset.Icc 1 Z, Squarefree (rad n) := fun n _ => by
    have hprod_sq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [squarefree_one]
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hp := hs p (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).2 (fun h => hps (h ▸ hq))
        exact (Nat.squarefree_mul hcop).2 ⟨hp.squarefree, ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩
    exact hprod_sq n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  have hrad_dvd : ∀ n ∈ Finset.Icc 1 Z, rad n ∣ n := fun n hn => by
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    exact Nat.prod_primeFactors_dvd n
  have hrad_mem : ∀ n ∈ Finset.Icc 1 Z, rad n ∈ (Finset.Icc 1 Z).filter Squarefree := fun n hn => by
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnZ := (Finset.mem_Icc.1 hn).2
    have hpos : 0 < rad n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hle : rad n ≤ n := Nat.le_of_dvd (by omega) (hrad_dvd n hn)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, hle.trans hnZ⟩, hrad_sq n hn⟩
  -- Group `Icc 1 Z` by `rad n`
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr_mem := Finset.mem_filter.1 hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr_mem.1).1
  have hr_sq : Squarefree r := hr_mem.2
  -- For every `n` with `rad n = r`, `n = ∏_{p ∈ r.primeFactors} p^(n.factorization p)` with `1 ≤ n.factorization p ≤ Z`
  let F : ℕ → (r.primeFactors → Fin (Z + 1)) := fun n p =>
    ⟨min (n.factorization p.1) Z, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hF_inj : Set.InjOn F ((Finset.Icc 1 Z).filter (fun n => rad n = r) : Set ℕ) := by
    intro a ha b hb hab
    have ha1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
    have haZ := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
    have har : rad a = r := (Finset.mem_filter.1 ha).2
    have hb1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1
    have hbZ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2
    have hbr : rad b = r := (Finset.mem_filter.1 hb).2
    have hpf_a : a.primeFactors = r.primeFactors := by
      rw [← har]; simp only [rad]
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.prod_eq_zero_iff]
      constructor
      · intro ⟨hp, hpa, _⟩
        refine ⟨hp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpa, by omega⟩), ?_⟩
        intro ⟨q, hq, hq0⟩; exact hq.1.ne_zero hq0
      · intro ⟨hp, hpd, _⟩
        rcases (hp.prime.dvd_finset_prod_iff id).1 hpd with ⟨q, hq, hpq⟩
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).1 hpq
        subst hqp; exact Nat.mem_primeFactors.1 hq
    have hpf_b : b.primeFactors = r.primeFactors := by
      rw [← hbr]; simp only [rad]
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.prod_eq_zero_iff]
      constructor
      · intro ⟨hp, hpb, _⟩
        refine ⟨hp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpb, by omega⟩), ?_⟩
        intro ⟨q, hq, hq0⟩; exact hq.1.ne_zero hq0
      · intro ⟨hp, hpd, _⟩
        rcases (hp.prime.dvd_finset_prod_iff id).1 hpd with ⟨q, hq, hpq⟩
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).1 hpq
        subst hqp; exact Nat.mem_primeFactors.1 hq
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hpr : p ∈ r.primeFactors
    · have hfa_le : a.factorization p ≤ Z := by
        have h1 : 2 ^ (a.factorization p) ≤ p ^ (a.factorization p) :=
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hpr).two_le _
        have h2 : p ^ (a.factorization p) ≤ a :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)
        have h3 : a.factorization p < 2 ^ (a.factorization p) := Nat.lt_two_pow_self
        omega
      have hfb_le : b.factorization p ≤ Z := by
        have h1 : 2 ^ (b.factorization p) ≤ p ^ (b.factorization p) :=
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hpr).two_le _
        have h2 : p ^ (b.factorization p) ≤ b :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b p)
        have h3 : b.factorization p < 2 ^ (b.factorization p) := Nat.lt_two_pow_self
        omega
      have heq := congr_arg (fun f : r.primeFactors → Fin (Z + 1) => (f ⟨p, hpr⟩).1) hab
      simp only [F, min_eq_left hfa_le, min_eq_left hfb_le] at heq
      exact heq
    · have ha0 : a.factorization p = 0 := Finsupp.notMem_support_iff.1 (by rw [Nat.support_factorization, hpf_a]; exact hpr)
      have hb0 : b.factorization p = 0 := Finsupp.notMem_support_iff.1 (by rw [Nat.support_factorization, hpf_b]; exact hpr)
      rw [ha0, hb0]
  -- Evaluate `1 / n = ∏_{p ∈ r.primeFactors} (1 / p)^(F n p)` for `n` in the fiber
  have hval : ∀ n ∈ (Finset.Icc 1 Z).filter (fun n => rad n = r),
      (1 : ℝ) / (n : ℝ) = ∏ p : r.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (F n p).1 := by
    intro n hn
    have hn1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    have hnZ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).2
    have hnr : rad n = r := (Finset.mem_filter.1 hn).2
    have hpf_n : n.primeFactors = r.primeFactors := by
      rw [← hnr]; simp only [rad]
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.prod_eq_zero_iff]
      constructor
      · intro ⟨hp, hpn, _⟩
        refine ⟨hp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩), ?_⟩
        intro ⟨q, hq, hq0⟩; exact hq.1.ne_zero hq0
      · intro ⟨hp, hpd, _⟩
        rcases (hp.prime.dvd_finset_prod_iff id).1 hpd with ⟨q, hq, hpq⟩
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).1 hpq
        subst hqp; exact Nat.mem_primeFactors.1 hq
    have hfn : (n : ℝ) = ∏ p : r.primeFactors, (p.1 : ℝ) ^ (F n p).1 := by
      have hnat : n = ∏ p ∈ r.primeFactors, p ^ (n.factorization p) := by
        rw [← hpf_n]; exact (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)).symm
      conv_lhs => rw [hnat]
      rw [Nat.cast_prod, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hle : n.factorization p.1 ≤ Z := by
        have h1 : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors p.2).two_le _
        have h2 : p.1 ^ (n.factorization p.1) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
        have h3 : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
        omega
      simp [F, min_eq_left hle]
    rw [hfn, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [one_div, inv_pow]
  -- Every `n` in the fiber has `(F n p).1 ≥ 1` for every `p : r.primeFactors`
  have hge1 : ∀ n ∈ (Finset.Icc 1 Z).filter (fun n => rad n = r), ∀ p : r.primeFactors, 1 ≤ (F n p).1 := by
    intro n hn p
    have hn1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
    have hnr : rad n = r := (Finset.mem_filter.1 hn).2
    have hpr : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpd : p.1 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors p.2) (hnr ▸ hrad_dvd n (Finset.mem_filter.1 hn).1)
    have hpos : 0 < n.factorization p.1 := hpr.factorization_pos_of_dvd (by omega) hpd
    simp only [F]; omega
  -- Sum over `Finset.univ` of `f : r.primeFactors → Fin (Z + 1)` with `∀ p, 1 ≤ (f p).1`
  let S_idx : Finset (r.primeFactors → Fin (Z + 1)) :=
    Finset.univ.filter (fun f => ∀ p : r.primeFactors, 1 ≤ (f p).1)
  calc ∑ n ∈ (Finset.Icc 1 Z).filter (fun n => rad n = r), (1 : ℝ) / (n : ℝ)
      = ∑ n ∈ (Finset.Icc 1 Z).filter (fun n => rad n = r),
          ∏ p : r.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (F n p).1 := Finset.sum_congr rfl hval
    _ = ∑ f ∈ ((Finset.Icc 1 Z).filter (fun n => rad n = r)).image F,
          ∏ p : r.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).1 :=
        (Finset.sum_image (f := fun f : r.primeFactors → Fin (Z + 1) =>
          ∏ p : r.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).1) hF_inj).symm
    _ ≤ ∑ f ∈ S_idx, ∏ p : r.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p).1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        rcases Finset.mem_image.1 hf with ⟨n, hn, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hge1 n hn⟩
    _ = ∏ p : r.primeFactors, ∑ e ∈ (Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1),
          ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 := by
        have hrhs : ∏ p : r.primeFactors, ∑ e ∈ (Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1),
              ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 =
            ∏ p : r.primeFactors, ∑ e : Fin (Z + 1), if 1 ≤ e.1 then ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 else 0 :=
          Finset.prod_congr rfl fun p _ => Finset.sum_filter _ _
        rw [hrhs, Fintype.prod_sum, show S_idx = Finset.univ.filter (fun f : r.primeFactors → Fin (Z + 1) => ∀ p, 1 ≤ (f p).1) from rfl,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : ∀ p : r.primeFactors, 1 ≤ (f p).1
        · rw [if_pos hf]; exact Finset.prod_congr rfl fun p _ => (if_pos (hf p)).symm
        · rw [if_neg hf]; push_neg at hf; rcases hf with ⟨p₀, hp₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ p₀) (if_neg (not_le.2 hp₀))
    _ ≤ ∏ p : r.primeFactors, ((1 : ℝ) / ((p.1 : ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
        have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
        have hq_pos : 0 < (1 : ℝ) / (p.1 : ℝ) := by positivity
        have hq_lt1 : (1 : ℝ) / (p.1 : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hsum_le : ∑ e ∈ (Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1),
            ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 ≤ ∑ k ∈ Finset.range Z, ((1 : ℝ) / (p.1 : ℝ)) ^ (k + 1) := by
          have hinj : Set.InjOn (fun e : Fin (Z + 1) => e.1 - 1)
              (((Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1) : Finset (Fin (Z + 1))) : Set (Fin (Z + 1))) := by
            intro a ha b hb hab
            have ha1 : 1 ≤ a.1 := (Finset.mem_filter.1 ha).2
            have hb1 : 1 ≤ b.1 := (Finset.mem_filter.1 hb).2
            dsimp only at hab
            exact Fin.ext (by omega)
          have heq : ∑ e ∈ (Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1),
              ((1 : ℝ) / (p.1 : ℝ)) ^ e.1 =
              ∑ k ∈ ((Finset.univ : Finset (Fin (Z + 1))).filter (fun e => 1 ≤ e.1)).image (fun e => e.1 - 1),
                ((1 : ℝ) / (p.1 : ℝ)) ^ (k + 1) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun e he => ?_
            have he1 : 1 ≤ e.1 := (Finset.mem_filter.1 he).2
            rw [Nat.sub_add_cancel he1]
          rw [heq]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          rcases Finset.mem_image.1 hk with ⟨e, he, rfl⟩
          have he1 : 1 ≤ e.1 := (Finset.mem_filter.1 he).2
          exact Finset.mem_range.2 (by omega)
        have hgeom : ∑ k ∈ Finset.range Z, ((1 : ℝ) / (p.1 : ℝ)) ^ (k + 1) ≤ 1 / ((p.1 : ℝ) - 1) := by
          have hpull : ∑ k ∈ Finset.range Z, ((1 : ℝ) / (p.1 : ℝ)) ^ (k + 1) =
              ((1 : ℝ) / (p.1 : ℝ)) * ∑ k ∈ Finset.range Z, ((1 : ℝ) / (p.1 : ℝ)) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
          rw [hpull, geom_sum_eq hq_lt1.ne]
          have h1 : 0 < 1 - (1 : ℝ) / (p.1 : ℝ) := by linarith
          have h2 : ((1 : ℝ) / (p.1 : ℝ)) ^ Z - 1 ≤ 0 := by
            have := pow_le_one₀ hq_pos.le hq_lt1.le (n := Z); linarith
          have h3 : (((1 : ℝ) / (p.1 : ℝ)) ^ Z - 1) / ((1 : ℝ) / (p.1 : ℝ) - 1) ≤
              1 / (1 - (1 : ℝ) / (p.1 : ℝ)) := by
            rw [show (((1 : ℝ) / (p.1 : ℝ)) ^ Z - 1) / ((1 : ℝ) / (p.1 : ℝ) - 1) =
              (1 - ((1 : ℝ) / (p.1 : ℝ)) ^ Z) / (1 - (1 : ℝ) / (p.1 : ℝ)) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le Z]) h1.le
          calc ((1 : ℝ) / (p.1 : ℝ)) * ((((1 : ℝ) / (p.1 : ℝ)) ^ Z - 1) / ((1 : ℝ) / (p.1 : ℝ) - 1))
              ≤ ((1 : ℝ) / (p.1 : ℝ)) * (1 / (1 - (1 : ℝ) / (p.1 : ℝ))) :=
                mul_le_mul_of_nonneg_left h3 hq_pos.le
            _ = 1 / ((p.1 : ℝ) - 1) := by field_simp [(by linarith : (p.1 : ℝ) ≠ 0), (by linarith : (p.1 : ℝ) - 1 ≠ 0)]
        exact hsum_le.trans hgeom
    _ = (1 : ℝ) / (Nat.totient r : ℝ) := by
        -- For squarefree `r`, `φ(r) = ∏_{p ∈ r.primeFactors} (p - 1)`!
        have hphi : (Nat.totient r : ℝ) = ∏ p : r.primeFactors, ((p.1 : ℝ) - 1) := by
          have hr_prod : r = ∏ p ∈ r.primeFactors, p := by
            have h1 := (Nat.factorization_prod_pow_eq_self hr_sq.ne_zero).symm
            conv_lhs => rw [h1]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hle1 : r.factorization p ≤ 1 := by
              by_contra hgt; push_neg at hgt
              have hsq : p * p ∣ r := by
                rw [← pow_two]
                exact dvd_trans (pow_dvd_pow p hgt) (Nat.ordProj_dvd r p)
              exact hpr.not_isUnit (hr_sq p hsq)
            have hge1 : 1 ≤ r.factorization p :=
              hpr.factorization_pos_of_dvd hr_sq.ne_zero (Nat.dvd_of_mem_primeFactors hp)
            have heq1 : r.factorization p = 1 := by omega
            dsimp only; rw [heq1, pow_one]
          have htot := Nat.totient_eq_mul_prod_factors r
          have htotR : (Nat.totient r : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)) := by
            have := congr_arg (Rat.cast : ℚ → ℝ) htot
            simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
              Rat.cast_inv] at this
            simpa [one_div] using this
          rw [htotR]
          conv_lhs => arg 1; rw [hr_prod, Nat.cast_prod]
          rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
          refine Finset.prod_congr rfl fun p _ => ?_
          have hp0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).ne_zero
          field_simp [hp0]
        rw [hphi, one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => by rw [one_div]

/-- Selberg upper bound sieve on an interval `[A, B]` (`2 ≤ A`, `2 ≤ B - A`):
for `Z ≥ 1`, `#(primes ∈ [A, B]) ≤ Z + (B - A) / log Z + 2 * Z^2`. -/
lemma selberg_prime_interval_bound {A B : ℝ} (hA : 2 ≤ A) (hBA : 2 ≤ B - A) {Z : ℕ} (hZ : 2 ≤ Z) :
    (((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) ≤
      (Z : ℝ) + (B - A) / Real.log (Z : ℝ) + 2 * (Z : ℝ) ^ 2 := by
  set I := Finset.Icc ⌈A⌉₊ ⌊B⌋₊
  set S_sq := (Finset.Icc 1 Z).filter Squarefree
  set G : ℝ := ∑ r ∈ S_sq, (1 : ℝ) / (Nat.totient r : ℝ)
  have hG_ge : Real.log (Z : ℝ) ≤ G :=
    (log_le_harmonic Z (by omega)).trans (harmonic_le_selbergG Z (by omega))
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hG_pos : 0 < G := lt_of_lt_of_le hlogZ_pos hG_ge
  -- Optimal Selberg weights `y_r` and `lam_d`
  let y : ℕ → ℝ := fun r => if r ∈ S_sq then (μ r : ℝ) / ((Nat.totient r : ℝ) * G) else 0
  let lam : ℕ → ℝ := fun d => if d ∈ Finset.Icc 1 Z then
    (d : ℝ) * ∑ m ∈ Finset.Icc 1 (Z / d), (μ m : ℝ) * y (d * m) else 0
  -- Key identity 1: `∑_{d ≤ Z, r ∣ d} lam d / d = y r` for `r ∈ Icc 1 Z`
  have hxi : ∀ r ∈ Finset.Icc 1 Z,
      ∑ d ∈ (Finset.Icc 1 Z).filter (fun d => r ∣ d), lam d / (d : ℝ) = y r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hrZ : r ≤ Z := (Finset.mem_Icc.1 hr).2
    -- Substitute `d = r * k` (`1 ≤ k ≤ Z / r`)
    have hmap : (Finset.Icc 1 Z).filter (fun d => r ∣ d) = (Finset.Icc 1 (Z / r)).image (fun k => r * k) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd1, hdZ⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩, rfl⟩
        by_contra hk0; have : k = 0 := by omega
        subst this; simp at hd1
      · rintro ⟨k, ⟨hk1, hkZ⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hkZ⟩, dvd_mul_right r k⟩
    rw [hmap, Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (by omega : r ≠ 0) hab)]
    have hsimp : ∑ k ∈ Finset.Icc 1 (Z / r), lam (r * k) / ((r * k : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (Z / r), ∑ m ∈ Finset.Icc 1 (Z / (r * k)), (μ m : ℝ) * y (r * (k * m)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Icc.1 hk).1
      have hkZ := (Finset.mem_Icc.1 hk).2
      have hrk_mem : r * k ∈ Finset.Icc 1 Z :=
        Finset.mem_Icc.2 ⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hkZ⟩
      have hrk0 : ((r * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by nlinarith : r * k ≠ 0)
      simp only [lam, if_pos hrk_mem, mul_div_cancel_left₀ _ hrk0]
      refine Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
    rw [hsimp]
    -- Reindex by `n = k * m` (`1 ≤ n ≤ Z / r`): `∑_{n=1}^{Z/r} y (r * n) * ∑_{m ∣ n} μ m = y r`!
    have hreindex : ∑ k ∈ Finset.Icc 1 (Z / r), ∑ m ∈ Finset.Icc 1 (Z / (r * k)), (μ m : ℝ) * y (r * (k * m)) =
        ∑ n ∈ Finset.Icc 1 (Z / r), y (r * n) * ∑ m ∈ n.divisors, (μ m : ℝ) := by
      -- Both sides equal the sum over `{(k, m) | 1 ≤ k ∧ 1 ≤ m ∧ k * m ≤ Z / r}` of `(μ m : ℝ) * y (r * (k * m))`
      let P := (Finset.Icc 1 (Z / r) ×ˢ Finset.Icc 1 (Z / r)).filter (fun p => p.1 * p.2 ≤ Z / r)
      have hlhs : ∑ k ∈ Finset.Icc 1 (Z / r), ∑ m ∈ Finset.Icc 1 (Z / (r * k)), (μ m : ℝ) * y (r * (k * m)) =
          ∑ p ∈ P, (μ p.2 : ℝ) * y (r * (p.1 * p.2)) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]
        have hk1 := (Finset.mem_Icc.1 hk).1
        constructor
        · intro ⟨hm1, hmZ⟩
          have h1 : m * (r * k) ≤ Z := (Nat.le_div_iff_mul_le (by nlinarith)).1 hmZ
          have h2 : k * m ≤ Z / r := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
          exact ⟨⟨hm1, le_trans (Nat.le_mul_of_pos_left m (by omega)) h2⟩, h2⟩
        · intro ⟨⟨hm1, _⟩, hkm⟩
          have h1 : k * m * r ≤ Z := (Nat.le_div_iff_mul_le (by omega)).1 hkm
          exact ⟨hm1, (Nat.le_div_iff_mul_le (by nlinarith)).2 (by linarith)⟩
      have hrhs : ∑ n ∈ Finset.Icc 1 (Z / r), y (r * n) * ∑ m ∈ n.divisors, (μ m : ℝ) =
          ∑ p ∈ P, (μ p.2 : ℝ) * y (r * (p.1 * p.2)) := by
        have h1 : ∑ n ∈ Finset.Icc 1 (Z / r), y (r * n) * ∑ m ∈ n.divisors, (μ m : ℝ) =
            ∑ n ∈ Finset.Icc 1 (Z / r), ∑ m ∈ n.divisors, (μ m : ℝ) * y (r * n) := by
          refine Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [h1]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) (t := Finset.Icc 1 (Z / r))]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 := (Finset.mem_Icc.1 hn).1
          have hnZ := (Finset.mem_Icc.1 hn).2
          have hbij : P.filter (fun p => p.1 * p.2 = n) = n.divisors.image (fun m => (n / m, m)) := by
            ext ⟨k, m⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_image, Nat.mem_divisors, Prod.mk.injEq, P]
            constructor
            · rintro ⟨⟨⟨⟨hk1, _⟩, ⟨hm1, _⟩⟩, _⟩, hkm⟩
              refine ⟨m, ⟨⟨k, by linarith⟩, by omega⟩, ?_, rfl⟩
              rw [← hkm, Nat.mul_div_cancel k (by omega)]
            · rintro ⟨m', ⟨hdvd, _⟩, rfl, rfl⟩
              have hm1 : 1 ≤ m' := Nat.pos_of_dvd_of_pos hdvd (by omega)
              have hk1 : 1 ≤ n / m' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm1
              have hprod : n / m' * m' = n := Nat.div_mul_cancel hdvd
              refine ⟨⟨⟨⟨hk1, (Nat.div_le_self n m').trans hnZ⟩, ⟨hm1, (Nat.le_of_dvd (by omega) hdvd).trans hnZ⟩⟩,
                by linarith⟩, hprod⟩
          rw [hbij, Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).2)]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm)]
        · intro p hp
          have hpf := Finset.mem_filter.1 hp
          have hpm := Finset.mem_product.1 hpf.1
          exact Finset.mem_Icc.2 ⟨by nlinarith [(Finset.mem_Icc.1 hpm.1).1, (Finset.mem_Icc.1 hpm.2).1], hpf.2⟩
      rw [hlhs, hrhs]
    rw [hreindex]
    have hmu_div : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ n.divisors, (μ m : ℝ) = if n = 1 then 1 else 0 := by
      intro n hn
      have hZ_eq : ∑ m ∈ n.divisors, (μ m : ℤ) = if n = 1 then 1 else 0 := by
        have h := ArithmeticFunction.moebius_mul_coe_zeta
        have h' := congr_fun (congr_arg DFunLike.coe h) n
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, mul_ite, mul_one, mul_zero] at h'
        have hsum : ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * ↑(if x.2 = 0 then (0 : ℕ) else 1) = ∑ m ∈ n.divisors, μ m := by
          rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => μ a)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := by
            intro h0; have := (Nat.mem_divisorsAntidiagonal.1 hx).1; rw [h0, mul_zero] at this; omega
          simp [hx2]
        rw [← hsum]; exact h'
      have := congr_arg (Int.cast : ℤ → ℝ) hZ_eq
      simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at this
      exact this
    have h1_mem : 1 ∈ Finset.Icc 1 (Z / r) := Finset.mem_Icc.2 ⟨le_rfl, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩
    rw [Finset.sum_eq_single 1]
    · rw [hmu_div 1 le_rfl, if_pos rfl, mul_one, mul_one]
    · intro n hn hn1
      rw [hmu_div n (Finset.mem_Icc.1 hn).1, if_neg hn1, mul_zero]
    · intro h; exact absurd h1_mem h
  -- Key identity 2: `lam 1 = 1`
  have hlam1 : lam 1 = 1 := by
    have h1_mem : 1 ∈ Finset.Icc 1 Z := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    simp only [lam, if_pos h1_mem, Nat.cast_one, one_mul, Nat.div_one, one_mul]
    have hsum : ∑ m ∈ Finset.Icc 1 Z, (μ m : ℝ) * y m =
        (1 / G) * ∑ m ∈ S_sq, (1 : ℝ) / (Nat.totient m : ℝ) := by
      rw [Finset.mul_sum, show S_sq = (Finset.Icc 1 Z).filter Squarefree from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hmsq : Squarefree m
      · have hmS : m ∈ S_sq := Finset.mem_filter.2 ⟨hm, hmsq⟩
        simp only [y, if_pos hmS, if_pos hmsq]
        have hmu2 : (μ m : ℝ) * (μ m : ℝ) = 1 := by
          have : μ m * μ m = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hmsq, ← pow_two, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact_mod_cast this
        have hmul : (μ m : ℝ) * ((μ m : ℝ) / ((Nat.totient m : ℝ) * G)) =
            ((μ m : ℝ) * (μ m : ℝ)) / ((Nat.totient m : ℝ) * G) := by ring
        rw [hmul, hmu2]; ring
      · have hmS : m ∉ S_sq := fun h => hmsq (Finset.mem_filter.1 h).2
        simp [y, hmS, hmsq]
    rw [hsum, one_div_mul_cancel hG_pos.ne']
  -- Key identity 3: `|lam d| ≤ 1` for every `d ∈ Icc 1 Z`
  have hlam_bd : ∀ d ∈ Finset.Icc 1 Z, |lam d| ≤ 1 := by
    intro d hd
    have hd1 := (Finset.mem_Icc.1 hd).1
    have hdZ := (Finset.mem_Icc.1 hd).2
    by_cases hdsq : Squarefree d
    · simp only [lam, if_pos hd]
      -- For `m ≤ Z / d`, `y (d * m) ≠ 0` only when `Squarefree (d * m)` (which implies `Coprime d m` and `Squarefree m`),
      -- and then `μ m * μ (d * m) = μ d * μ m ^ 2 = μ d`!
      have hterm : ∀ m ∈ Finset.Icc 1 (Z / d),
          (μ m : ℝ) * y (d * m) =
            if Squarefree m ∧ Nat.Coprime d m then
              ((μ d : ℝ) / ((Nat.totient d : ℝ) * G)) * (1 / (Nat.totient m : ℝ))
            else 0 := by
        intro m hm
        have hm1 := (Finset.mem_Icc.1 hm).1
        have hmZ := (Finset.mem_Icc.1 hm).2
        have hdm_le : d * m ≤ Z := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hmZ
        have hdm_mem : d * m ∈ Finset.Icc 1 Z := Finset.mem_Icc.2 ⟨by nlinarith, hdm_le⟩
        by_cases hcond : Squarefree m ∧ Nat.Coprime d m
        · have hdm_sq : Squarefree (d * m) := (Nat.squarefree_mul hcond.2).2 ⟨hdsq, hcond.1⟩
          have hdmS : d * m ∈ S_sq := Finset.mem_filter.2 ⟨hdm_mem, hdm_sq⟩
          simp only [if_pos hcond, y, if_pos hdmS, Nat.totient_mul hcond.2, Nat.cast_mul]
          have hmu_mul : (μ (d * m) : ℝ) = (μ d : ℝ) * (μ m : ℝ) := by
            exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcond.2
          have hmu2 : (μ m : ℝ) * (μ m : ℝ) = 1 := by
            have : μ m * μ m = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hcond.1, ← pow_two, ← pow_mul, mul_comm, pow_mul]
              norm_num
            exact_mod_cast this
          rw [hmu_mul]
          have hre : (μ m : ℝ) * ((μ d : ℝ) * (μ m : ℝ) / ((Nat.totient d : ℝ) * (Nat.totient m : ℝ) * G)) =
              ((μ m : ℝ) * (μ m : ℝ)) * ((μ d : ℝ) / ((Nat.totient d : ℝ) * G) * (1 / (Nat.totient m : ℝ))) := by ring
          rw [hre, hmu2, one_mul]
        · have hnot : ¬ Squarefree (d * m) := fun hsq => by
            apply hcond
            refine ⟨hsq.of_mul_right, ?_⟩
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
            have hpp : p * p ∣ d * m := mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left d m)) (dvd_trans hpg (Nat.gcd_dvd_right d m))
            exact hp.not_isUnit (hsq p hpp)
          have hdmS : d * m ∉ S_sq := fun h => hnot (Finset.mem_filter.1 h).2
          simp [if_neg hcond, y, hdmS]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      set S_m := (Finset.Icc 1 (Z / d)).filter (fun m => Squarefree m ∧ Nat.Coprime d m)
      have habs_mu : |(μ d : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
        simp
      have hphi_d0 : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hsum_nn : 0 ≤ ∑ m ∈ S_m, (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have habs_eq : |(d : ℝ) * ((μ d : ℝ) / ((Nat.totient d : ℝ) * G) * ∑ m ∈ S_m, (1 : ℝ) / (Nat.totient m : ℝ))| =
          ((d : ℝ) / (Nat.totient d : ℝ) * ∑ m ∈ S_m, (1 : ℝ) / (Nat.totient m : ℝ)) / G := by
        rw [abs_mul, abs_mul, abs_div, habs_mu, abs_of_pos (by exact_mod_cast (by omega : 0 < d)),
          abs_of_pos (mul_pos hphi_d0 hG_pos), abs_of_nonneg hsum_nn]
        ring
      rw [habs_eq, div_le_one hG_pos, ← sum_inv_totient_divisors_sqfree hdsq, Finset.sum_mul_sum]
      -- Map `(k, m) ∈ d.divisors ×ˢ S_m` injectively to `k * m ∈ S_sq`!
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((d.divisors ×ˢ S_m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨k₁, m₁⟩ h₁ ⟨k₂, m₂⟩ h₂ heq
        have hk₁ : k₁ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.1 h₁).1
        have hm₁ : Nat.Coprime d m₁ := (Finset.mem_filter.1 (Finset.mem_product.1 h₁).2).2.2
        have hk₂ : k₂ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.1 h₂).1
        have hm₂ : Nat.Coprime d m₂ := (Finset.mem_filter.1 (Finset.mem_product.1 h₂).2).2.2
        have hc₁ : Nat.Coprime k₁ m₂ := hm₂.coprime_dvd_left hk₁
        have hc₂ : Nat.Coprime k₂ m₁ := hm₁.coprime_dvd_left hk₂
        have hd1 : k₁ ∣ k₂ := hc₁.dvd_of_dvd_mul_right (by dsimp only at heq; rw [← heq]; exact dvd_mul_right k₁ m₁)
        have hd2 : k₂ ∣ k₁ := hc₂.dvd_of_dvd_mul_right (by dsimp only at heq; rw [heq]; exact dvd_mul_right k₂ m₂)
        have hk_eq : k₁ = k₂ := Nat.dvd_antisymm hd1 hd2
        subst hk_eq
        have hk0 : k₁ ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hk₁ (by omega))
        exact Prod.ext rfl (mul_left_cancel₀ hk0 heq)
      have hprod_eq : ∑ p ∈ d.divisors ×ˢ S_m, (1 : ℝ) / (Nat.totient p.1 : ℝ) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) =
          ∑ p ∈ d.divisors ×ˢ S_m, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
        refine Finset.sum_congr rfl fun ⟨k, m⟩ hkm => ?_
        have hk : k ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.1 hkm).1
        have hm : Nat.Coprime d m := (Finset.mem_filter.1 (Finset.mem_product.1 hkm).2).2.2
        rw [Nat.totient_mul (hm.coprime_dvd_left hk), Nat.cast_mul]; ring
      rw [← Finset.sum_product', hprod_eq, ← Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_image.1 hr with ⟨⟨k, m⟩, hkm, rfl⟩
      have hk : k ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_product.1 hkm).1
      have hm_f := Finset.mem_filter.1 (Finset.mem_product.1 hkm).2
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk (by omega)
      have hk_le : k ≤ d := Nat.le_of_dvd (by omega) hk
      have hm1 := (Finset.mem_Icc.1 hm_f.1).1
      have hmZ : m ≤ Z / d := (Finset.mem_Icc.1 hm_f.1).2
      have hkm_le : k * m ≤ Z := le_trans (Nat.mul_le_mul_right m hk_le) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hmZ)
      have hkm_sq : Squarefree (k * m) :=
        (Nat.squarefree_mul (hm_f.2.2.coprime_dvd_left hk)).2 ⟨hdsq.squarefree_of_dvd hk, hm_f.2.1⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by nlinarith, hkm_le⟩, hkm_sq⟩
    · -- Non-squarefree `d` has `y (d * m) = 0` for all `m`, so `lam d = 0`!
      have hzero : lam d = 0 := by
        simp only [lam, if_pos hd]
        suffices h : ∑ m ∈ Finset.Icc 1 (Z / d), (μ m : ℝ) * y (d * m) = 0 by rw [h, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hnot : ¬ Squarefree (d * m) := fun h => hdsq h.of_mul_left
        have hdmS : d * m ∉ S_sq := fun h => hnot (Finset.mem_filter.1 h).2
        simp [y, hdmS]
      rw [hzero, abs_zero]; norm_num
  -- Step 4: Primes in `[A, B]` are either `≤ Z` or `> Z` (where `(∑_{d ∣ p, d ≤ Z} lam d)^2 = 1`)
  have hprime_le : ((I.filter Nat.Prime).card : ℝ) ≤
      (Z : ℝ) + ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 := by
    have hsplit : (I.filter Nat.Prime).card =
        ((I.filter Nat.Prime).filter (fun p => p ≤ Z)).card +
        ((I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1),
        Finset.filter_union_filter_not_eq]
    rw [hsplit, Nat.cast_add]
    have hc1 : (((I.filter Nat.Prime).filter (fun p => p ≤ Z)).card : ℝ) ≤ (Z : ℝ) := by
      have hsub : (I.filter Nat.Prime).filter (fun p => p ≤ Z) ⊆ Finset.Icc 1 Z := fun p hp => by
        have hp1 := Finset.mem_filter.1 hp
        have hpr := (Finset.mem_filter.1 hp1.1).2
        exact Finset.mem_Icc.2 ⟨hpr.pos, hp1.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hc2 : (((I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z)).card : ℝ) ≤
        ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 := by
      have h1 : (((I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z)).card : ℝ) =
          ∑ n ∈ (I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z),
            (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 := by
        calc (((I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z)).card : ℝ)
            = ∑ _p ∈ (I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z), (1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ n ∈ (I.filter Nat.Prime).filter (fun p => ¬ p ≤ Z),
                (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 := by
                refine Finset.sum_congr rfl fun p hp => ?_
                have hp1 := Finset.mem_filter.1 hp
                have hpr := (Finset.mem_filter.1 hp1.1).2
                have hpgt : Z < p := Nat.lt_of_not_ge hp1.2
                have hfilt : (Finset.Icc 1 Z).filter (fun d => d ∣ p) = {1} := by
                  ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨_, hdZ⟩, hdp⟩
                    rcases hpr.eq_one_or_self_of_dvd d hdp with rfl | rfl
                    · rfl
                    · omega
                  · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, one_dvd p⟩
                rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1)
        (fun _ _ _ => sq_nonneg _)
    linarith
  -- Step 5: Expand the square and count multiples of `L = lcm d₁ d₂` in `I = Icc ⌈A⌉₊ ⌊B⌋₊`
  have hmult_count : ∀ L : ℕ, 1 ≤ L →
      (((I.filter (fun n => L ∣ n)).card : ℝ)) ≤ (B - A) / (L : ℝ) + 1 := by
    intro L hL
    have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    by_cases hne : (I.filter (fun n => L ∣ n)).Nonempty
    · -- Map `n ↦ n / L` into `Icc (⌈A⌉₊ / L) (⌊B⌋₊ / L)`? Even cleaner: `n = L * k` with `⌈A / L⌉₊ ≤ k ≤ ⌊B / L⌋₊`!
      have hsub : I.filter (fun n => L ∣ n) ⊆
          (Finset.Icc ⌈A / (L : ℝ)⌉₊ ⌊B / (L : ℝ)⌋₊).image (fun k => L * k) := by
        intro n hn
        have hnf := Finset.mem_filter.1 hn
        rcases hnf.2 with ⟨k, rfl⟩
        have h1 : A ≤ ((L * k : ℕ) : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hnf.1).1
        have h2 : ((L * k : ℕ) : ℝ) ≤ B :=
          (by exact_mod_cast (Finset.mem_Icc.1 hnf.1).2 : ((L * k : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
        push_cast at h1 h2
        exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ((div_le_iff₀ hL0).2 (by linarith)),
          Nat.le_floor ((le_div_iff₀ hL0).2 (by linarith))⟩, rfl⟩
      have hc1 : (I.filter (fun n => L ∣ n)).card ≤ (Finset.Icc ⌈A / (L : ℝ)⌉₊ ⌊B / (L : ℝ)⌋₊).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Nat.card_Icc] at hc1
      by_cases hle : ⌈A / (L : ℝ)⌉₊ ≤ ⌊B / (L : ℝ)⌋₊
      · have hc2 : ((⌊B / (L : ℝ)⌋₊ + 1 - ⌈A / (L : ℝ)⌉₊ : ℕ) : ℝ) =
            (⌊B / (L : ℝ)⌋₊ : ℝ) + 1 - (⌈A / (L : ℝ)⌉₊ : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hfl : (⌊B / (L : ℝ)⌋₊ : ℝ) ≤ B / (L : ℝ) := Nat.floor_le (div_nonneg (by linarith) hL0.le)
        have hcl : A / (L : ℝ) ≤ (⌈A / (L : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hdiv : B / (L : ℝ) - A / (L : ℝ) = (B - A) / (L : ℝ) := (sub_div B A _).symm
        have hc1R : ((I.filter (fun n => L ∣ n)).card : ℝ) ≤ ((⌊B / (L : ℝ)⌋₊ + 1 - ⌈A / (L : ℝ)⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast hc1
        linarith
      · have : ⌊B / (L : ℝ)⌋₊ + 1 - ⌈A / (L : ℝ)⌉₊ = 0 := by omega
        rw [this] at hc1; simp [Nat.eq_zero_of_le_zero hc1]; positivity
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp; positivity
  -- Expand `∑_{n ∈ I} (∑_{d ∣ n} lam d)^2`
  have hexpand : ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
        lam d₁ * lam d₂ * ((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    calc ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2
        = ∑ n ∈ I, ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
            if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : d₁ ∣ n
          · rw [if_pos h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h2 : d₂ ∣ n
            · simp [h2, Nat.lcm_dvd h1 h2]
            · have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
              simp [h2, hnot]
          · rw [if_neg h1]
            symm; refine Finset.sum_eq_zero fun d₂ _ => ?_
            have hnot : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
            simp [hnot]
      _ = ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
            ∑ n ∈ I, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split `card = (B - A) / lcm + err` with `|err| ≤ 1` (since `0 ≤ card ≤ (B - A)/L + 1` and actually `(B-A)/L - 1 ≤ card`!)
  have hmult_err : ∀ L : ℕ, 1 ≤ L →
      |((I.filter (fun n => L ∣ n)).card : ℝ) - (B - A) / (L : ℝ)| ≤ 2 := by
    intro L hL
    have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    rw [abs_le]; constructor
    · -- Lower bound: `card ≥ (B - A) / L - 2`
      have hsup : (Finset.Icc ⌈A / (L : ℝ)⌉₊ ⌊B / (L : ℝ)⌋₊).image (fun k => L * k) ⊆ I.filter (fun n => L ∣ n) := by
        intro n hn
        rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
        have h1 : A / (L : ℝ) ≤ (k : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hk).1
        have h2 : (k : ℝ) ≤ B / (L : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.1 hk).2 : (k : ℝ) ≤ (⌊B / (L : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (div_nonneg (by linarith) hL0.le))
        have hA' : A ≤ ((L * k : ℕ) : ℝ) := by push_cast; exact (div_le_iff₀ hL0).1 h1 |> fun h => by linarith
        have hB' : ((L * k : ℕ) : ℝ) ≤ B := by push_cast; exact (le_div_iff₀ hL0).1 h2 |> fun h => by linarith
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hA', Nat.le_floor hB'⟩, dvd_mul_right L k⟩
      have hc1 : (Finset.Icc ⌈A / (L : ℝ)⌉₊ ⌊B / (L : ℝ)⌋₊).card ≤ (I.filter (fun n => L ∣ n)).card := by
        rw [← Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ (by omega : L ≠ 0) hab)]
        exact Finset.card_le_card hsup
      rw [Nat.card_Icc] at hc1
      have hfl : B / (L : ℝ) - 1 < (⌊B / (L : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hcl : (⌈A / (L : ℝ)⌉₊ : ℝ) < A / (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv : B / (L : ℝ) - A / (L : ℝ) = (B - A) / (L : ℝ) := (sub_div B A _).symm
      by_cases hle : ⌈A / (L : ℝ)⌉₊ ≤ ⌊B / (L : ℝ)⌋₊
      · have hc2 : ((⌊B / (L : ℝ)⌋₊ + 1 - ⌈A / (L : ℝ)⌉₊ : ℕ) : ℝ) =
            (⌊B / (L : ℝ)⌋₊ : ℝ) + 1 - (⌈A / (L : ℝ)⌉₊ : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hc1R : ((⌊B / (L : ℝ)⌋₊ + 1 - ⌈A / (L : ℝ)⌉₊ : ℕ) : ℝ) ≤ ((I.filter (fun n => L ∣ n)).card : ℝ) := by
          exact_mod_cast hc1
        linarith
      · have hgt : (⌊B / (L : ℝ)⌋₊ : ℝ) < (⌈A / (L : ℝ)⌉₊ : ℝ) := by exact_mod_cast (by omega : ⌊B / (L : ℝ)⌋₊ < ⌈A / (L : ℝ)⌉₊)
        have hnn : (0 : ℝ) ≤ ((I.filter (fun n => L ∣ n)).card : ℝ) := Nat.cast_nonneg _
        linarith
    · linarith [hmult_count L hL]
  -- Diagonalize the main term: `∑_{d₁, d₂ ≤ Z} lam d₁ * lam d₂ / lcm d₁ d₂ = 1 / G`!
  have hmain : ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
      lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / G := by
    have hlcm_id : ∀ d₁ ∈ Finset.Icc 1 Z, ∀ d₂ ∈ Finset.Icc 1 Z,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          ∑ r ∈ Finset.Icc 1 Z, if r ∣ d₁ ∧ r ∣ d₂ then
            (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁1 := (Finset.mem_Icc.1 hd₁).1
      have hd₁Z := (Finset.mem_Icc.1 hd₁).2
      have hd₂1 := (Finset.mem_Icc.1 hd₂).1
      have h1 : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hgcd : (Nat.gcd d₁ d₂ : ℝ) = ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
      have hlcm0 : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_ne_zero (by omega) (by omega))
      have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
      have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
      have hd12 : (d₁ : ℝ) * (d₂ : ℝ) ≠ 0 := mul_ne_zero hd10 hd20
      have hrat : lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) := by
        field_simp [hlcm0, hd10, hd20]; linear_combination -lam d₁ * lam d₂ * h1
      rw [hrat, hgcd, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hne⟩
        have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hr1 (by omega)
        have hr_le : r ≤ Z := (Nat.le_of_dvd (by omega) hr1).trans hd₁Z
        exact ⟨⟨hr_pos, hr_le⟩, hr1, hr2⟩
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left (by omega)⟩
    calc ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z, ∑ r ∈ Finset.Icc 1 Z,
            if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hlcm_id d₁ hd₁ d₂ hd₂
      _ = ∑ d₁ ∈ Finset.Icc 1 Z, ∑ r ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
            if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.Icc 1 Z, ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
            if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.Icc 1 Z, (Nat.totient r : ℝ) * (y r) ^ 2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [← hxi r hr, sq, Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          by_cases h1 : r ∣ d₁
          · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h2 : r ∣ d₂
            · simp [h1, h2]; ring
            · simp [h1, h2]
          · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      _ = 1 / G := by
          have hsum : ∑ r ∈ Finset.Icc 1 Z, (Nat.totient r : ℝ) * (y r) ^ 2 =
              (1 / G ^ 2) * ∑ r ∈ S_sq, (1 : ℝ) / (Nat.totient r : ℝ) := by
            rw [Finset.mul_sum, show S_sq = (Finset.Icc 1 Z).filter Squarefree from rfl, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r hr => ?_
            by_cases hrsq : Squarefree r
            · have hrS : r ∈ S_sq := Finset.mem_filter.2 ⟨hr, hrsq⟩
              have hphir0 : (Nat.totient r : ℝ) ≠ 0 := by
                exact_mod_cast (Nat.totient_pos.2 (Finset.mem_Icc.1 hr).1).ne'
              have hmu2 : (μ r : ℝ) ^ 2 = 1 := by
                have : μ r * μ r = 1 := by
                  rw [ArithmeticFunction.moebius_apply_of_squarefree hrsq, ← pow_two, ← pow_mul, mul_comm, pow_mul]
                  norm_num
                have h2 : (μ r : ℝ) * (μ r : ℝ) = 1 := by exact_mod_cast this
                linarith [sq (μ r : ℝ)]
              simp only [y, if_pos hrS, if_pos hrsq, div_pow, mul_pow, hmu2]
              field_simp [hphir0, hG_pos.ne']
            · have hrS : r ∉ S_sq := fun h => hrsq (Finset.mem_filter.1 h).2
              simp [y, hrS, hrsq]
          rw [hsum, show ∑ r ∈ S_sq, (1 : ℝ) / (Nat.totient r : ℝ) = G from rfl]
          field_simp [hG_pos.ne']
  -- Combine main term + remainder term
  have hsum_bd : ∑ n ∈ I, (∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ∣ n), lam d) ^ 2 ≤
      (B - A) / G + 2 * (Z : ℝ) ^ 2 := by
    rw [hexpand]
    have hsplit : ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
          lam d₁ * lam d₂ * ((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
        (B - A) * (∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
          lam d₁ * lam d₂ * (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (B - A) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hsplit, hmain]
    have herr_bd : ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
          lam d₁ * lam d₂ * (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (B - A) / (Nat.lcm d₁ d₂ : ℝ)) ≤
        2 * (Z : ℝ) ^ 2 := by
      calc _ ≤ ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z, (2 : ℝ) := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
              (by have := (Finset.mem_Icc.1 hd₁).1; omega) (by have := (Finset.mem_Icc.1 hd₂).1; omega))
            calc _ ≤ |lam d₁ * lam d₂ * (((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (B - A) / (Nat.lcm d₁ d₂ : ℝ))| :=
                  le_abs_self _
              _ = |lam d₁| * |lam d₂| * |((I.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) - (B - A) / (Nat.lcm d₁ d₂ : ℝ)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * 2 := by
                  have h1 := hlam_bd d₁ hd₁; have h2 := hlam_bd d₂ hd₂; have h3 := hmult_err _ hlcm1
                  have h12 : |lam d₁| * |lam d₂| ≤ 1 := mul_le_one₀ h1 (abs_nonneg _) h2
                  exact mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
              _ = 2 := by norm_num
        _ = 2 * (Z : ℝ) ^ 2 := by simp [sq]; ring
    have hdiv : (B - A) * (1 / G) = (B - A) / G := by ring
    linarith
  have hinvG : (B - A) / G ≤ (B - A) / Real.log (Z : ℝ) :=
    div_le_div_of_nonneg_left (by linarith) hlogZ_pos hG_ge
  linarith

theorem main_proof : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  refine ⟨100, by norm_num, fun A B hA hBA => ?_⟩
  set y := B - A
  have hy2 : 2 ≤ y := hBA
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  by_cases hsmall : y ≤ 10000
  · -- Trivial bound `≤ y + 1 ≤ 100 * y / log y` since `log y ≤ log 10000 < 10`
    have hcard : (((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) ≤ y + 1 := by
      have h1 : ((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card ≤ (Finset.Icc ⌈A⌉₊ ⌊B⌋₊).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at h1
      by_cases hle : ⌈A⌉₊ ≤ ⌊B⌋₊
      · have h2 : ((⌊B⌋₊ + 1 - ⌈A⌉₊ : ℕ) : ℝ) = (⌊B⌋₊ : ℝ) + 1 - (⌈A⌉₊ : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hfl : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
        have hcl : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
        have h1R : (((Finset.Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) ≤ ((⌊B⌋₊ + 1 - ⌈A⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast h1
        linarith
      · have : ⌊B⌋₊ + 1 - ⌈A⌉₊ = 0 := by omega
        rw [this] at h1; simp [Nat.eq_zero_of_le_zero h1]; linarith
    have hlogy10 : Real.log y ≤ 10 := by
      have h1 : Real.log y ≤ Real.log 10000 := Real.log_le_log (by linarith) hsmall
      have h2 : (10000 : ℝ) ≤ Real.exp 10 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h10 : (10000 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
        -- Use `sum_le_exp_of_nonneg` with n=5 for `exp 10 ≥ 10^5/120`? `10^4/24 = 416`, `10^5/120 = 833`, `10^6/720 = 1388`, `10^7/5040 = 1984`, `10^8/40320 = 2480`, sum > 10000!
        -- Even simpler: `2.5 ≤ exp 1`, `2.5^10 = 9536`... `2.7 ≤ exp 1` (`Real.exp_one_gt_d9`), `2.7^10 = 20589 > 10000`!
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (10000 : ℝ) ≤ (2.7 : ℝ) ^ (10 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he27 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.log 10000 ≤ 10 := by
        rw [← Real.log_exp 10]; exact Real.log_le_log (by norm_num) h2
      linarith
    rw [le_div_iff₀ hlogy_pos]; nlinarith
  · push_neg at hsmall
    set Z : ℕ := ⌊y ^ (1 / 4 : ℝ)⌋₊
    have hy14 : 10 ≤ y ^ (1 / 4 : ℝ) := by
      calc (10 : ℝ) = (10000 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hsmall.le (by norm_num)
    have hZ10 : 10 ≤ Z := Nat.le_floor hy14
    have hZ2 : 2 ≤ Z := by omega
    have hsel := selberg_prime_interval_bound hA hBA hZ2
    have hZ_le : (Z : ℝ) ≤ y ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hZ_ge : y ^ (1 / 4 : ℝ) / 2 ≤ (Z : ℝ) := by
      have := Nat.sub_one_lt_floor (y ^ (1 / 4 : ℝ)); linarith
    have hlogZ_ge : Real.log y / 8 ≤ Real.log (Z : ℝ) := by
      have h1 : Real.log (y ^ (1 / 4 : ℝ) / 2) ≤ Real.log (Z : ℝ) :=
        Real.log_le_log (by positivity) hZ_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogy8 : 8 ≤ Real.log y := by
        have he8 : Real.exp 8 ≤ 10000 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (3 : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le he3 8
            _ ≤ 10000 := by norm_num
        rw [← Real.log_exp 8]; exact Real.log_le_log (Real.exp_pos 8) (by linarith)
      linarith
    have hterm1 : y / Real.log (Z : ℝ) ≤ 8 * y / Real.log y := by
      calc y / Real.log (Z : ℝ) ≤ y / (Real.log y / 8) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hlogZ_ge
        _ = 8 * y / Real.log y := by ring
    have hZ2_le : (Z : ℝ) ^ 2 ≤ y ^ (1 / 2 : ℝ) := by
      calc (Z : ℝ) ^ 2 ≤ (y ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_le 2
        _ = y ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hsq_le : y ^ (1 / 2 : ℝ) ≤ 4 * y / Real.log y := by
      rw [le_div_iff₀ hlogy_pos]
      have h1 : Real.log y ≤ 4 * y ^ (1 / 2 : ℝ) := by
        have h2 : Real.log (y ^ (1 / 2 : ℝ)) ≤ y ^ (1 / 2 : ℝ) := by
          have := Real.add_one_le_exp (Real.log (y ^ (1 / 2 : ℝ)))
          rw [Real.exp_log (by positivity)] at this; linarith
        rw [Real.log_rpow (by linarith)] at h2; linarith
      have hsq : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ y) (1 / 2 : ℝ)]
    have hZ_le_Z2 : (Z : ℝ) ≤ (Z : ℝ) ^ 2 := by nlinarith
    have h100 : 8 * y / Real.log y + 3 * (4 * y / Real.log y) ≤ 100 * y / Real.log y := by
      have : 0 ≤ y / Real.log y := by positivity
      linarith [show 8 * y / Real.log y + 3 * (4 * y / Real.log y) = 20 * (y / Real.log y) by ring,
        show 100 * y / Real.log y = 100 * (y / Real.log y) by ring]
    linarith

end BrunTitchmarsh

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  BrunTitchmarsh.main_proof

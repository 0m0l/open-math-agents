import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib

open Finset Real
open scoped Classical ArithmeticFunction.Moebius

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1`
(Brun–Titchmarsh prime upper bound in short intervals `(u, u + h]` via Selberg's upper-bound sieve)
-/

namespace SelbergBT

private lemma harmonic_ge_log_succ (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) := by
  induction z with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog : Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
    rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
    have hdiff : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
      field_simp [hm1_pos.ne']; ring
    push_cast
    have hadd : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hadd]
    linarith

private def rad (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p

private lemma rad_one : rad 1 = 1 := by simp [rad]

private lemma rad_pos {k : ℕ} : 0 < rad k := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_dvd {k : ℕ} (hk : k ≠ 0) : rad k ∣ k := by
  unfold rad
  exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    (fun p hp => Nat.dvd_of_mem_primeFactors hp)

private lemma rad_squarefree (k : ℕ) : Squarefree (rad k) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hsq : ∀ q ∈ k.primeFactors, Squarefree q := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).squarefree
  -- A product of distinct primes is squarefree
  have hprod_sf : ∀ s : Finset ℕ, (∀ q ∈ s, Nat.Prime q) → Squarefree (∏ q ∈ s, q) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_pr : Nat.Prime a := hs a (Finset.mem_insert_self a s)
      have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr := hs_pr q hq
        exact (Nat.coprime_primes ha_pr hq_pr).2 (fun h => ha (h ▸ hq))
      exact (Nat.squarefree_mul hcop).2 ⟨ha_pr.squarefree, ih hs_pr⟩
  exact (Nat.squarefree_iff_prime_squarefree.1
    (hprod_sf k.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq))) p hp hdvd

private lemma rad_eq_one_iff {k : ℕ} (hk : 1 ≤ k) : rad k = 1 ↔ k = 1 := by
  constructor
  · intro h
    by_contra hne
    have hmf : Nat.Prime k.minFac := Nat.minFac_prime hne
    have hmem : k.minFac ∈ k.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hmf, Nat.minFac_dvd k, by omega⟩
    have hdvd : k.minFac ∣ rad k := Finset.dvd_prod_of_mem _ hmem
    rw [h] at hdvd
    exact hmf.not_dvd_one hdvd
  · rintro rfl; exact rad_one

private lemma rad_mul_prime_pow {p e k' : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hk' : 1 ≤ k')
    (hndvd : ¬ p ∣ k') :
    rad (p ^ e * k') = p * rad k' := by
  have hpf : (p ^ e * k').primeFactors = insert p k'.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hqdvd, -⟩
      rcases hq.dvd_mul.1 hqdvd with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h1)
      · right; exact ⟨hq, h2, by omega⟩
    · rintro (rfl | ⟨hq, hqdvd, -⟩)
      · refine ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 he)) k', (Nat.mul_pos (pow_pos hp.pos e) hk').ne'⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hqdvd _, (Nat.mul_pos (pow_pos hp.pos e) hk').ne'⟩
  have hnotmem : p ∉ k'.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
  unfold rad
  rw [hpf, Finset.prod_insert hnotmem]

private lemma sum_rad_fiber_le (z : ℕ) (m : ℕ) (hm_pos : 1 ≤ m) (hm_sf : Squarefree m) :
    ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = m), (1 : ℝ) / (k : ℝ) ≤
      1 / (Nat.totient m : ℝ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hsub : (Finset.Icc 1 z).filter (fun k => rad k = 1) ⊆ {1} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hk ⊢
        exact (rad_eq_one_iff hk.1.1).1 hk.2
      calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = 1), (1 : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 / (Nat.totient 1 : ℝ) := by simp
    · set p := m.minFac with hp_def
      have hp_pr : Nat.Prime p := Nat.minFac_prime hm1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      set m' := m / p with hm'_def
      have hm_eq : m = p * m' := (Nat.mul_div_cancel' hp_dvd).symm
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm_pos hp_dvd) hp_pr.pos
      have hm'_lt : m' < m := Nat.div_lt_self hm_pos hp_pr.one_lt
      have hcop : Nat.Coprime p m' := by
        rw [hp_pr.coprime_iff_not_dvd]
        intro hpm'
        have hpsq : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul_left p hpm'
        exact hp_pr.ne_one (Nat.isUnit_iff.1 (hm_sf p hpsq))
      have hm'_sf : Squarefree m' := ((Nat.squarefree_mul hcop).1 (hm_eq ▸ hm_sf)).2
      -- Every k ∈ Icc 1 z with rad k = m has k = p^e * k' with e = k.factorization p ∈ Icc 1 z and rad k' = m'
      have hprod_le : ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = m), (1 : ℝ) / (k : ℝ) ≤
          (∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e)) *
          (∑ k' ∈ (Finset.Icc 1 z).filter (fun k' => rad k' = m'), (1 : ℝ) / (k' : ℝ)) := by
        rw [Finset.sum_mul_sum]
        let g : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ (k.factorization p))
        have hinj : Set.InjOn g (((Finset.Icc 1 z).filter (fun k => rad k = m)) : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [g, Prod.mk.injEq] at heq
          have hd₁ : p ^ (k₁.factorization p) ∣ k₁ := Nat.ordProj_dvd k₁ p
          have hd₂ : p ^ (k₂.factorization p) ∣ k₂ := Nat.ordProj_dvd k₂ p
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq.2, heq.1]
        have hmaps : (((Finset.Icc 1 z).filter (fun k => rad k = m)).image g) ⊆
            Finset.Icc 1 z ×ˢ (Finset.Icc 1 z).filter (fun k' => rad k' = m') := by
          intro ek' hek'
          rcases Finset.mem_image.1 hek' with ⟨k, hk, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          simp only [g, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
          have hk_ne : k ≠ 0 := by omega
          have hp_dvd_k : p ∣ k := by
            have := rad_dvd hk_ne; rw [hk.2] at this; exact hp_dvd.trans this
          have he1 : 1 ≤ k.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
              ((Nat.support_factorization k ▸ Nat.mem_primeFactors.2 ⟨hp_pr, hp_dvd_k, hk_ne⟩)))
          have hez : k.factorization p ≤ z := by
            have h1 : k.factorization p ≤ 2 ^ (k.factorization p) := Nat.lt_two_pow_self.le
            have h2 : 2 ^ (k.factorization p) ≤ p ^ (k.factorization p) := Nat.pow_le_pow_left hp_pr.two_le _
            have h3 : p ^ (k.factorization p) ≤ k := Nat.le_of_dvd hk.1.1 (Nat.ordProj_dvd k p)
            omega
          have hdvd_k : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
          set k' := k / p ^ (k.factorization p) with hk'_def
          have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd hk.1.1 hdvd_k) (pow_pos hp_pr.pos _)
          have hk'_le : k' ≤ z := (Nat.div_le_self k _).trans hk.1.2
          have hndvd_k' : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp_pr hk_ne
          have hrad_k' : rad k' = m' := by
            have hmul : p ^ (k.factorization p) * k' = k := Nat.mul_div_cancel' hdvd_k
            have hrad := rad_mul_prime_pow hp_pr he1 hk'_pos hndvd_k'
            rw [hmul, hk.2, hm_eq] at hrad
            exact Nat.eq_of_mul_eq_mul_left hp_pr.pos hrad.symm
          exact ⟨⟨he1, hez⟩, ⟨hk'_pos, hk'_le⟩, hrad_k'⟩
        have hrew : ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = m), (1 : ℝ) / (k : ℝ) =
            ∑ ek' ∈ ((Finset.Icc 1 z).filter (fun k => rad k = m)).image g,
              (1 : ℝ) / ((p : ℝ) ^ ek'.1) * ((1 : ℝ) / (ek'.2 : ℝ)) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hdvd_k : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
          have hmul : ((p ^ (k.factorization p) * (k / p ^ (k.factorization p)) : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd_k
          simp only [g]
          rw [← hmul]; push_cast; ring
        rw [hrew, ← Finset.sum_product']
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      have hgeom : ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) - 1) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have hrew : ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e) =
            (1 / (p : ℝ)) * ∑ j ∈ Finset.range z, ((1 : ℝ) / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
          · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
          · intro e₁ he₁ e₂ he₂ heq; simp only [Finset.mem_Icc] at he₁ he₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro e he
            simp only [Finset.mem_Icc] at he
            have he_eq : e = 1 + (e - 1) := by omega
            conv_lhs => rw [he_eq, pow_add, pow_one]
            rw [one_div_pow]; field_simp [hp_pos.ne']
        rw [hrew, geom_sum_eq (by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
          linarith)]
        have h1 : (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
          have hrew2 : (((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
              (1 - ((1 : ℝ) / (p : ℝ)) ^ z) / (1 - (1 : ℝ) / (p : ℝ)) := by
            have h1p : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
            have hne1 : (1 : ℝ) / (p : ℝ) - 1 ≠ 0 := by linarith
            have hne2 : 1 - (1 : ℝ) / (p : ℝ) ≠ 0 := by linarith
            rw [div_eq_div_iff hne1 hne2]; ring
          rw [hrew2]
          have hden : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
            linarith
          have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ z := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        have h2 : (1 / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) = 1 / ((p : ℝ) - 1) := by
          have hden : 1 - (1 : ℝ) / (p : ℝ) ≠ 0 := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
            linarith
          field_simp [hp_pos.ne', hden, (by linarith : (p : ℝ) - 1 ≠ 0)]
        calc (1 / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ z - 1) / ((1 : ℝ) / (p : ℝ) - 1))
            ≤ (1 / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / ((p : ℝ) - 1) := h2
      have hih := ih m' hm'_lt hm'_pos hm'_sf
      have hphi_mul : (Nat.totient m : ℝ) = ((p : ℝ) - 1) * (Nat.totient m' : ℝ) := by
        rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime hp_pr]
        push_cast [Nat.cast_sub hp_pr.one_le]; ring
      calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = m), (1 : ℝ) / (k : ℝ)
          ≤ (∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / ((p : ℝ) ^ e)) *
            (∑ k' ∈ (Finset.Icc 1 z).filter (fun k' => rad k' = m'), (1 : ℝ) / (k' : ℝ)) := hprod_le
        _ ≤ (1 / ((p : ℝ) - 1)) * (1 / (Nat.totient m' : ℝ)) :=
            mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity) (by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
              exact div_nonneg zero_le_one (by linarith))
        _ = 1 / (Nat.totient m : ℝ) := by rw [hphi_mul, one_div_mul_one_div]

private lemma sum_inv_totient_ge_log_succ (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient m : ℝ) := by
  calc Real.log ((z : ℝ) + 1)
      ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) := harmonic_ge_log_succ z
    _ = ∑ m ∈ (Finset.Icc 1 z).filter Squarefree,
          ∑ k ∈ (Finset.Icc 1 z).filter (fun k => rad k = m), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro k hk
        simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
        exact ⟨⟨rad_pos, (Nat.le_of_dvd hk.1 (rad_dvd (by omega))).trans hk.2⟩, rad_squarefree k⟩
    _ ≤ ∑ m ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient m : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        exact sum_rad_fiber_le z m hm.1.1 hm.2

private lemma div_totient_eq_sum_divisors (d : ℕ) (hd_pos : 1 ≤ d) (hd_sf : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ a ∈ d.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · set p := d.minFac with hp_def
      have hp_pr : Nat.Prime p := Nat.minFac_prime hd1
      have hp_dvd : p ∣ d := Nat.minFac_dvd d
      set d' := d / p with hd'_def
      have hd_eq : d = p * d' := (Nat.mul_div_cancel' hp_dvd).symm
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp_pr.pos
      have hd'_lt : d' < d := Nat.div_lt_self hd_pos hp_pr.one_lt
      have hcop : Nat.Coprime p d' := by
        rw [hp_pr.coprime_iff_not_dvd]
        intro hpd'
        exact hp_pr.ne_one (Nat.isUnit_iff.1 (hd_sf p (by rw [hd_eq]; exact mul_dvd_mul_left p hpd')))
      have hd'_sf : Squarefree d' := ((Nat.squarefree_mul hcop).1 (hd_eq ▸ hd_sf)).2
      have hih := ih d' hd'_lt hd'_pos hd'_sf
      have hdiv_eq : d.divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
        rw [hd_eq]
        ext a
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨ha, hne⟩
          by_cases hpa : p ∣ a
          · right
            rcases hpa with ⟨b, rfl⟩
            exact ⟨b, ⟨Nat.dvd_of_mul_dvd_mul_left hp_pr.pos ha, by omega⟩, rfl⟩
          · left
            exact ⟨(hp_pr.coprime_iff_not_dvd.2 hpa).symm.dvd_of_dvd_mul_left ha, by omega⟩
        · rintro (⟨ha, -⟩ | ⟨b, ⟨hb, -⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right ha p, (Nat.mul_pos hp_pr.pos hd'_pos).ne'⟩
          · exact ⟨mul_dvd_mul_left p hb, (Nat.mul_pos hp_pr.pos hd'_pos).ne'⟩
      have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rcases Finset.mem_image.1 ha2 with ⟨b, _, rfl⟩
        have hpd' : p ∣ d' := (dvd_mul_right p b).trans (Nat.dvd_of_mem_divisors ha1)
        exact (hp_pr.coprime_iff_not_dvd.1 hcop) hpd'
      rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pr.pos h)]
      have himg_eq : ∑ a ∈ d'.divisors, (1 : ℝ) / (Nat.totient (p * a) : ℝ) =
          (1 / ((p : ℝ) - 1)) * ∑ a ∈ d'.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hcop_pa : Nat.Coprime p a := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ha)
        rw [Nat.totient_mul hcop_pa, Nat.totient_prime hp_pr, Nat.cast_mul, Nat.cast_sub hp_pr.one_le, Nat.cast_one, one_div_mul_one_div]
      rw [himg_eq, ← hih]
      have hphi_d : (Nat.totient d : ℝ) = ((p : ℝ) - 1) * (Nat.totient d' : ℝ) := by
        rw [hd_eq, Nat.totient_mul hcop, Nat.totient_prime hp_pr]
        push_cast [Nat.cast_sub hp_pr.one_le]; ring
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hphi_d'_pos : (0 : ℝ) < (Nat.totient d' : ℝ) := by
        exact_mod_cast Nat.totient_pos.2 hd'_pos
      rw [hphi_d, hd_eq]; push_cast
      field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), hphi_d'_pos.ne']; ring

private lemma count_multiples_Ioc_le (u h : ℝ) (hu : 0 ≤ u) (hh : 0 ≤ h) (L : ℕ) (hL : 1 ≤ L) :
    |(((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => L ∣ n)).card : ℝ) - h / (L : ℝ)| ≤ 2 := by
  have hcard : ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => L ∣ n)).card =
      ⌊u + h⌋₊ / L - ⌊u⌋₊ / L := by
    have hbij : ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => L ∣ n)).card =
        (Finset.Ioc (⌊u⌋₊ / L) (⌊u + h⌋₊ / L)).card := by
      refine Finset.card_bij (fun n _ => n / L) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
        refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
        by_contra hle
        push_neg at hle
        have h1 : n / L * L ≤ ⌊u⌋₊ / L * L := Nat.mul_le_mul_right L hle
        rw [Nat.div_mul_cancel hn.2] at h1
        have h2 : ⌊u⌋₊ / L * L ≤ ⌊u⌋₊ := Nat.div_mul_le_self ⌊u⌋₊ L
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro m hm
        simp only [Finset.mem_Ioc] at hm
        refine ⟨L * m, ?_, Nat.mul_div_cancel_left m hL⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, (Nat.mul_le_mul_left L hm.2).trans (Nat.mul_div_le ⌊u + h⌋₊ L)⟩, dvd_mul_right L m⟩
        have h1 : ⌊u⌋₊ < (⌊u⌋₊ / L + 1) * L := by have := Nat.lt_div_mul_add (a := ⌊u⌋₊) hL; linarith
        have h2 : (⌊u⌋₊ / L + 1) * L ≤ m * L := Nat.mul_le_mul_right L hm.1
        linarith [mul_comm L m]
    rw [hbij]; simp
  rw [hcard, Nat.cast_sub (Nat.div_le_div_right (Nat.floor_mono (by linarith)))]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h1 : (⌊u + h⌋₊ / L : ℕ) ≤ (u + h) / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊u + h⌋₊ L : ((⌊u + h⌋₊ / L : ℕ) : ℝ) * (L : ℝ) ≤ (⌊u + h⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
  have h2 : (u + h) / (L : ℝ) - 2 ≤ (⌊u + h⌋₊ / L : ℕ) := by
    have ha : (u + h) - 1 < (⌊u + h⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (u + h)]
    have hb : (⌊u + h⌋₊ : ℝ) < ((⌊u + h⌋₊ / L : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) := by
      have := Nat.lt_div_mul_add (a := ⌊u + h⌋₊) hL
      have hcast : (⌊u + h⌋₊ : ℝ) < ((⌊u + h⌋₊ / L * L + L : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hdiv : (u + h - 1) / (L : ℝ) < ((⌊u + h⌋₊ / L : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hL_pos]; linarith
    have h1L : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_pos]; exact_mod_cast hL
    have : (u + h - 1) / (L : ℝ) = (u + h) / (L : ℝ) - 1 / (L : ℝ) := by ring
    linarith
  have h3 : (⌊u⌋₊ / L : ℕ) ≤ u / (L : ℝ) := by
    rw [le_div_iff₀ hL_pos]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊u⌋₊ L : ((⌊u⌋₊ / L : ℕ) : ℝ) * (L : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans
      (Nat.floor_le hu)
  have h4 : u / (L : ℝ) - 2 ≤ (⌊u⌋₊ / L : ℕ) := by
    have ha : u - 1 < (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
    have hb : (⌊u⌋₊ : ℝ) < ((⌊u⌋₊ / L : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) := by
      have := Nat.lt_div_mul_add (a := ⌊u⌋₊) hL
      have hcast : (⌊u⌋₊ : ℝ) < ((⌊u⌋₊ / L * L + L : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hdiv : (u - 1) / (L : ℝ) < ((⌊u⌋₊ / L : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hL_pos]; linarith
    have h1L : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_pos]; exact_mod_cast hL
    have : (u - 1) / (L : ℝ) = u / (L : ℝ) - 1 / (L : ℝ) := by ring
    linarith
  have hrew : (u + h) / (L : ℝ) - u / (L : ℝ) = h / (L : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
private lemma selberg_sieve_bound (u h : ℝ) (hu : 2 ≤ u) (hh : 256 < h) :
    (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
      16 * h / Real.log h := by
  set z := ⌊h ^ (1 / 4 : ℝ)⌋₊ with hz_def
  have hh_pos : 0 < h := by linarith
  have hq_gt4 : 4 < h ^ (1 / 4 : ℝ) := by
    calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
          have : (256 : ℝ) = 4 ^ (4 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
      _ < h ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by norm_num) hh (by norm_num)
  have hz4 : 4 ≤ z := Nat.le_floor hq_gt4.le
  have hz_le : (z : ℝ) ≤ h ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hz_gt : h ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  set D := (Finset.Icc 1 z).filter Squarefree with hD_def
  set G : ℝ := ∑ m ∈ D, (1 : ℝ) / (Nat.totient m : ℝ) with hG_def
  have hG_ge : (1 / 4 : ℝ) * Real.log h ≤ G := by
    have h1 := sum_inv_totient_ge_log_succ z
    have h2 : (1 / 4 : ℝ) * Real.log h ≤ Real.log ((z : ℝ) + 1) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hh_pos _) hz_gt.le
      rwa [Real.log_rpow hh_pos] at this
    linarith
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_ge
  -- Define Selberg weights lam d
  let lam : ℕ → ℝ := fun d =>
    ((μ d : ℤ) : ℝ) * ((d : ℝ) / (Nat.totient d : ℝ)) *
      (∑ m ∈ D.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ)) / G
  have hlam1 : lam 1 = 1 := by
    simp only [lam, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one,
      Nat.totient_one, div_one, one_mul, Nat.div_one, Nat.coprime_one_right_eq_true, and_true]
    have hfilt : D.filter (fun m => m ≤ z) = D :=
      Finset.filter_true_of_mem fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    rw [hfilt]
    exact div_self hG_pos.ne'
  -- |lam d| ≤ 1 for all d ∈ D
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd.1.1
    have hmu_abs : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      have : |μ d| ≤ 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd.2]
        simp
      exact_mod_cast this
    have hprod_le_G : ((d : ℝ) / (Nat.totient d : ℝ)) *
        (∑ m ∈ D.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ)) ≤ G := by
      rw [div_totient_eq_sum_divisors d hd.1.1 hd.2, Finset.sum_mul_sum]
      set S := d.divisors ×ˢ D.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d)
      let f : ℕ × ℕ → ℕ := fun am => am.1 * am.2
      have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
        intro am₁ ham₁ am₂ ham₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, D, Finset.mem_filter] at ham₁ ham₂
        have hg1 : Nat.gcd (am₁.1 * am₁.2) d = am₁.1 :=
          Nat.dvd_antisymm
            ((ham₁.2.2.2.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd (dvd_mul_right _ _) ham₁.1.1)
        have hg2 : Nat.gcd (am₂.1 * am₂.2) d = am₂.1 :=
          Nat.dvd_antisymm
            ((ham₂.2.2.2.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd (dvd_mul_right _ _) ham₂.1.1)
        dsimp only [f] at heq
        have ha_eq : am₁.1 = am₂.1 := by rw [← hg1, ← hg2]; exact congrArg (fun t => Nat.gcd t d) heq
        have ha_pos : 0 < am₁.1 := Nat.pos_of_dvd_of_pos ham₁.1.1 hd.1.1
        have hm_eq : am₁.2 = am₂.2 := Nat.eq_of_mul_eq_mul_left ha_pos (ha_eq ▸ heq)
        exact Prod.ext ha_eq hm_eq
      have hmaps : S.image f ⊆ D := by
        intro n hn
        rcases Finset.mem_image.1 hn with ⟨am, ham, rfl⟩
        simp only [S, Finset.mem_product, Nat.mem_divisors, D, Finset.mem_filter, Finset.mem_Icc] at ham ⊢
        have ha_pos : 0 < am.1 := Nat.pos_of_dvd_of_pos ham.1.1 hd.1.1
        have ha_le : am.1 ≤ d := Nat.le_of_dvd hd.1.1 ham.1.1
        have hcop_am : Nat.Coprime am.1 am.2 := (ham.2.2.2.coprime_dvd_right ham.1.1).symm
        have ha_sf : Squarefree am.1 := hd.2.squarefree_of_dvd ham.1.1
        refine ⟨⟨Nat.mul_pos ha_pos ham.2.1.1.1, ?_⟩, (Nat.squarefree_mul hcop_am).2 ⟨ha_sf, ham.2.1.2⟩⟩
        calc am.1 * am.2 ≤ d * (z / d) := Nat.mul_le_mul ha_le ham.2.2.1
          _ ≤ z := Nat.mul_div_le z d
      have hrew : ∑ am ∈ S, (1 : ℝ) / (Nat.totient am.1 : ℝ) * ((1 : ℝ) / (Nat.totient am.2 : ℝ)) =
          ∑ n ∈ S.image f, (1 : ℝ) / (Nat.totient n : ℝ) := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        refine Finset.sum_congr rfl fun am ham => ?_
        simp only [S, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at ham
        have hcop_am : Nat.Coprime am.1 am.2 := (ham.2.2.2.coprime_dvd_right ham.1.1).symm
        simp only [f, Nat.totient_mul hcop_am]; push_cast; ring
      rw [← Finset.sum_product', hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
    have hnn : 0 ≤ ((d : ℝ) / (Nat.totient d : ℝ)) *
        (∑ m ∈ D.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ)) := by
      have : 0 ≤ ∑ m ∈ D.filter (fun m => m ≤ z / d ∧ Nat.Coprime m d), (1 : ℝ) / (Nat.totient m : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      positivity
    simp only [lam]
    rw [abs_div, mul_assoc, abs_mul, abs_of_nonneg hnn, abs_of_pos hG_pos, div_le_one hG_pos]
    calc |((μ d : ℤ) : ℝ)| * (((d : ℝ) / (Nat.totient d : ℝ)) * _)
        ≤ 1 * (((d : ℝ) / (Nat.totient d : ℝ)) * _) := mul_le_mul_of_nonneg_right hmu_abs hnn
      _ = ((d : ℝ) / (Nat.totient d : ℝ)) * _ := one_mul _
      _ ≤ G := hprod_le_G
  -- Selberg diagonalization: y_r := ∑_{d ∈ D, r | d} lam d / d = μ r / (G * φ r)
  have hy_eval : ∀ r ∈ D,
      ∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ) = ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)) := by
    intro r hr
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hr
    have hr_pos : 0 < r := hr.1.1
    -- Reindex d = r * k with k ∈ D, k ≤ z / r, Coprime k r
    set Kr := D.filter (fun k => k ≤ z / r ∧ Nat.Coprime k r)
    have hbij_k : ∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ) =
        ∑ k ∈ Kr, lam (r * k) / ((r * k : ℕ) : ℝ) := by
      refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Kr, D, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
        have hk_pos : 1 ≤ d / r := Nat.div_pos (Nat.le_of_dvd hd.1.1.1 hd.2) hr_pos
        have hk_le : d / r ≤ z / r := Nat.div_le_div_right hd.1.1.2
        have hdmul : r * (d / r) = d := Nat.mul_div_cancel' hd.2
        have hcop_kr : Nat.Coprime (d / r) r := by
          rw [Nat.coprime_comm]
          exact Nat.coprime_of_squarefree_mul (hdmul.symm ▸ hd.1.2)
        have hk_sf : Squarefree (d / r) := hd.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hd.2)
        exact ⟨⟨⟨hk_pos, hk_le.trans (Nat.div_le_self z r)⟩, hk_sf⟩, hk_le, hcop_kr⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
      · intro k hk
        simp only [Kr, D, Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨r * k, ?_, Nat.mul_div_cancel_left k hr_pos⟩
        simp only [D, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨⟨Nat.mul_pos hr_pos hk.1.1.1, (Nat.mul_le_mul_left r hk.2.1).trans (Nat.mul_div_le z r)⟩,
          (Nat.squarefree_mul hk.2.2.symm).2 ⟨hr.2, hk.1.2⟩⟩, dvd_mul_right r k⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        rw [Nat.mul_div_cancel' hd.2]
    rw [hbij_k]
    -- Expand lam (r * k) / (r * k) and combine k * m = n
    have hexp : ∑ k ∈ Kr, lam (r * k) / ((r * k : ℕ) : ℝ) =
        (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) *
          ∑ k ∈ Kr, ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)),
            ((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * (Nat.totient m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Kr, D, Finset.mem_filter, Finset.mem_Icc] at hk
      have hcop_rk : Nat.Coprime r k := hk.2.2.symm
      have hrk_ne : ((r * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr_pos hk.1.1.1).ne'
      have hphi_rk : (Nat.totient (r * k) : ℝ) = (Nat.totient r : ℝ) * (Nat.totient k : ℝ) := by
        rw [Nat.totient_mul hcop_rk]; push_cast; ring
      have hmu_rk : ((μ (r * k) : ℤ) : ℝ) = ((μ r : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_rk]; push_cast; ring
      simp only [lam, hphi_rk, hmu_rk]
      have hsimp : (((μ r : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) * (((r * k : ℕ) : ℝ) / ((Nat.totient r : ℝ) * (Nat.totient k : ℝ))) *
          ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)), (1 : ℝ) / (Nat.totient m : ℝ)) /
          G / ((r * k : ℕ) : ℝ) =
          (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) *
          ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)),
            ((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * (Nat.totient m : ℝ)) := by
        have h1 : (((μ r : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) * (((r * k : ℕ) : ℝ) / ((Nat.totient r : ℝ) * (Nat.totient k : ℝ))) *
            ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)), (1 : ℝ) / (Nat.totient m : ℝ)) /
            G / ((r * k : ℕ) : ℝ) =
            ((((μ r : ℤ) : ℝ) * ((μ k : ℤ) : ℝ)) / (G * (Nat.totient r : ℝ) * (Nat.totient k : ℝ))) *
            ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)), (1 : ℝ) / (Nat.totient m : ℝ) := by
          field_simp [hrk_ne, hG_pos.ne',
            (show (Nat.totient r : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.2 hr_pos).ne'),
            (show (Nat.totient k : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.2 hk.1.1.1).ne')]
        rw [h1, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      exact hsimp
    rw [hexp]
    -- Show the double sum over (k, m) equals 1 by grouping by n = k * m ∈ Kr!
    have hdouble : ∑ k ∈ Kr, ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)),
        ((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * (Nat.totient m : ℝ)) = 1 := by
      have hswap : ∑ k ∈ Kr, ∑ m ∈ D.filter (fun m => m ≤ z / (r * k) ∧ Nat.Coprime m (r * k)),
          ((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * (Nat.totient m : ℝ)) =
          ∑ n ∈ Kr, (1 / (Nat.totient n : ℝ)) * ∑ k ∈ n.divisors, ((μ k : ℤ) : ℝ) := by
        -- Bijection between Σ k ∈ Kr, {m ∈ D | m ≤ z/(r*k), (m, r*k) = 1} and Σ n ∈ Kr, n.divisors
        conv_lhs => rw [Finset.sum_sigma']
        conv_rhs =>
          rw [Finset.sum_congr rfl (fun n _ => Finset.mul_sum n.divisors _ _)]
          rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun km _ => ⟨km.1 * km.2, km.1⟩) ?_ ?_ ?_ ?_
        · intro km hkm
          simp only [Finset.mem_sigma, Kr, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hkm ⊢
          have hcop_mk : Nat.Coprime km.2 km.1 := hkm.2.2.2.coprime_dvd_right (dvd_mul_left km.1 r)
          have hcop_mr : Nat.Coprime km.2 r := hkm.2.2.2.coprime_dvd_right (dvd_mul_right r km.1)
          have hle_zr : km.1 * km.2 ≤ z / r := by
            have h1 : km.2 ≤ (z / r) / km.1 := by rw [Nat.div_div_eq_div_mul]; exact hkm.2.2.1
            exact (Nat.mul_le_mul_left km.1 h1).trans (Nat.mul_div_le (z / r) km.1)
          refine ⟨⟨⟨⟨Nat.mul_pos hkm.1.1.1.1 hkm.2.1.1.1, hle_zr.trans (Nat.div_le_self z r)⟩,
            (Nat.squarefree_mul hcop_mk.symm).2 ⟨hkm.1.1.2, hkm.2.1.2⟩⟩,
            hle_zr, hkm.1.2.2.mul_left hcop_mr⟩, dvd_mul_right km.1 km.2, (Nat.mul_pos hkm.1.1.1.1 hkm.2.1.1.1).ne'⟩
        · intro km₁ hkm₁ km₂ hkm₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨hprod, hk_eq⟩
          simp only [Finset.mem_sigma, Kr, D, Finset.mem_filter, Finset.mem_Icc] at hkm₁
          have hm_eq : km₁.2 = km₂.2 := Nat.eq_of_mul_eq_mul_left hkm₁.1.1.1.1 (hk_eq ▸ hprod)
          cases km₁; cases km₂; simp only at hk_eq hm_eq; subst hk_eq; subst hm_eq; rfl
        · intro nk hnk
          simp only [Finset.mem_sigma, Kr, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hnk
          have hk_pos : 1 ≤ nk.2 := Nat.pos_of_dvd_of_pos hnk.2.1 hnk.1.1.1.1
          have hm_pos : 1 ≤ nk.1 / nk.2 := Nat.div_pos (Nat.le_of_dvd hnk.1.1.1.1 hnk.2.1) hk_pos
          have hmul : nk.2 * (nk.1 / nk.2) = nk.1 := Nat.mul_div_cancel' hnk.2.1
          have hcop_km : Nat.Coprime nk.2 (nk.1 / nk.2) :=
            Nat.coprime_of_squarefree_mul (hmul.symm ▸ hnk.1.1.2)
          refine ⟨⟨nk.2, nk.1 / nk.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Kr, D, Finset.mem_filter, Finset.mem_Icc]
            have hk_le_n : nk.2 ≤ nk.1 := Nat.le_of_dvd hnk.1.1.1.1 hnk.2.1
            have hm_le : nk.1 / nk.2 ≤ z / (r * nk.2) := by
              rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hnk.1.2.1
            refine ⟨⟨⟨⟨hk_pos, hk_le_n.trans hnk.1.1.1.2⟩, hnk.1.1.2.squarefree_of_dvd hnk.2.1⟩,
              hk_le_n.trans hnk.1.2.1, hnk.1.2.2.coprime_dvd_left hnk.2.1⟩,
              ⟨⟨hm_pos, (Nat.div_le_self nk.1 nk.2).trans hnk.1.1.1.2⟩,
                hnk.1.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hnk.2.1)⟩,
              hm_le, (hnk.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hnk.2.1)).mul_right hcop_km.symm⟩
          · simp only [hmul]
        · intro km hkm
          simp only [Finset.mem_sigma, Finset.mem_filter] at hkm
          have hcop_mk : Nat.Coprime km.1 km.2 := (hkm.2.2.2.coprime_dvd_right (dvd_mul_left km.1 r)).symm
          rw [Nat.totient_mul hcop_mk]; push_cast; ring
      rw [hswap]
      have h1_mem : 1 ∈ Kr := by
        simp only [Kr, D, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, Nat.div_pos hr.1.2 hr_pos, Nat.coprime_one_left r⟩
      rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1
        have hmu_sum : ∑ k ∈ n.divisors, (μ k : ℤ) = 0 := by
          have := ArithmeticFunction.moebius_mul_coe_zeta
          have h := congrFun (congrArg DFunLike.coe this) n
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg hn1] at h
          have h1 : ∀ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) x.2 = μ x.1 := by
            intro x hx
            have hx2 : x.2 ≠ 0 := by
              intro h0
              have hm := (Nat.mem_divisorsAntidiagonal.1 hx).1
              rw [h0, mul_zero] at hm
              exact (Nat.mem_divisorsAntidiagonal.1 hx).2 hm.symm
            rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hx2]
            simp
          rw [Finset.sum_congr rfl h1, Nat.sum_divisorsAntidiagonal (f := fun a _ => (μ a : ℤ))] at h
          exact h
        have hmu_r : ∑ k ∈ n.divisors, ((μ k : ℤ) : ℝ) = 0 := by exact_mod_cast hmu_sum
        rw [hmu_r, mul_zero]
      · intro h; exact absurd h1_mem h
    rw [hdouble, mul_one]
  -- Quadratic form Q = ∑ d₁, d₂ ∈ D, lam d₁ * lam d₂ / lcm(d₁, d₂) = 1 / G
  have hQ_eq : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / G := by
    have hrew : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ r ∈ D, (Nat.totient r : ℝ) * (∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
      have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
          lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
            ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
        intro d₁ hd₁ d₂ hd₂
        simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
        have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁.1.1
        have hlcm_eq : ((Nat.gcd d₁ d₂ : ℕ) : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
        have hsum_phi : (Nat.gcd d₁ d₂ : ℝ) = ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
        have hsub : (Nat.gcd d₁ d₂).divisors = D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
          ext r
          simp only [Nat.mem_divisors, D, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hrg, -⟩
            have hr1 : r ∣ d₁ := hrg.trans (Nat.gcd_dvd_left d₁ d₂)
            have hr2 : r ∣ d₂ := hrg.trans (Nat.gcd_dvd_right d₁ d₂)
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 hd₁.1.1, (Nat.le_of_dvd hd₁.1.1 hr1).trans hd₁.1.2⟩,
              hd₁.2.squarefree_of_dvd hr1⟩, hr1, hr2⟩
          · rintro ⟨-, hr1, hr2⟩
            exact ⟨Nat.dvd_gcd hr1 hr2, hg_pos.ne'⟩
        rw [← Finset.sum_filter, ← hsub, ← Finset.sum_mul, ← Finset.sum_mul, ← hsum_phi]
        have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
        have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
        have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by
          have : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁.1.1 hd₂.1.1
          positivity
        field_simp [hd1_ne, hd2_ne, hlcm_ne]
        calc lam d₁ * lam d₂ * (d₁ : ℝ) * (d₂ : ℝ)
            = lam d₁ * lam d₂ * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
          _ = lam d₁ * lam d₂ * (((Nat.gcd d₁ d₂ : ℕ) : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) := by rw [← hlcm_eq]
          _ = lam d₁ * lam d₂ * (Nat.lcm d₁ d₂ : ℝ) * ((Nat.gcd d₁ d₂ : ℕ) : ℝ) := by ring
      calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
              if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
            refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
        _ = ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
              if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
            Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        _ = ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 :=
            Finset.sum_comm
        _ = ∑ r ∈ D, (Nat.totient r : ℝ) * (∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            conv_rhs => rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            split_ifs with h1
            · conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : r ∣ d₂ <;> simp [h1, h2]; ring
            · simp [h1]
    rw [hrew]
    calc ∑ r ∈ D, (Nat.totient r : ℝ) * (∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2
        = ∑ r ∈ D, (Nat.totient r : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) ^ 2 :=
          Finset.sum_congr rfl fun r hr => by rw [hy_eval r hr]
      _ = (1 / G ^ 2) * ∑ r ∈ D, (1 : ℝ) / (Nat.totient r : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          simp only [D, Finset.mem_filter, Finset.mem_Icc] at hr
          have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hr.2]
            push_cast; simp [← pow_mul, mul_comm 2]
          have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hr.1.1).ne'
          rw [div_pow, hmu_sq]
          field_simp [hG_pos.ne', hphi_ne]
      _ = (1 / G ^ 2) * G := rfl
      _ = 1 / G := by field_simp [hG_pos.ne']
  -- Now bound the prime count in (u, u + h]!
  set P_all := (Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))
  set P_sm := P_all.filter (fun p => p ≤ z)
  set P_lg := P_all.filter (fun p => z < p)
  have hcard_split : (P_all.card : ℝ) = (P_sm.card : ℝ) + (P_lg.card : ℝ) := by
    have : P_all.card = P_sm.card + P_lg.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      congr 1; ext p; simp only [P_sm, P_lg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases hpz : p ≤ z
        · exact Or.inl ⟨hp, hpz⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    exact_mod_cast this
  have hsm_le : (P_sm.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P_sm ⊆ Finset.Icc 1 z := fun p hp => by
      simp only [P_sm, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    have := Finset.card_le_card hsub
    simpa using (Nat.cast_le.2 this : (P_sm.card : ℝ) ≤ ((Finset.Icc 1 z).card : ℝ))
  have hlg_le : (P_lg.card : ℝ) ≤
      ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 := by
    have hsub : P_lg ⊆ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
      intro p hp
      simp only [P_lg, P_all, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      exact ⟨Nat.floor_lt (by linarith) |>.2 hp.1.2.2, hp.1.1.2⟩
    calc (P_lg.card : ℝ) = ∑ _p ∈ P_lg, (1 : ℝ) := by simp
      _ = ∑ p ∈ P_lg, (∑ d ∈ D.filter (fun d => d ∣ p), lam d) ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [P_lg, P_all, Finset.mem_filter] at hp
          have hfilt1 : D.filter (fun d => d ∣ p) = {1} := by
            ext d
            simp only [D, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨_, hdz⟩, _⟩, hdp⟩
              rcases (Nat.dvd_prime hp.1.2.1).1 hdp with rfl | rfl
              · rfl
              · omega
            · rintro rfl; exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, one_dvd p⟩
          rw [hfilt1, Finset.sum_singleton, hlam1, one_pow]
      _ ≤ ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Expand the Selberg square sum
  have hexpand : ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (∑ d ∈ D.filter (fun d => d ∣ n), lam d) ^ 2 =
        ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      split_ifs with h1
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
      · symm; refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [if_neg (fun h3 => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h3))]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hmain_err : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) ≤
      h * (1 / G) + 2 * (z : ℝ) ^ 2 := by
    rw [← hQ_eq, Finset.mul_sum]
    have hdiff : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          (((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
        ∑ d₁ ∈ D, h * ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) ≤
        2 * (z : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ d₁ ∈ D, (∑ d₂ ∈ D, lam d₁ * lam d₂ *
                (((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
              h * ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ))
          = ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
              ((((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                h / (Nat.lcm d₁ d₂ : ℝ)) := by
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
        _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (2 : ℝ) := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have hlcm1 : 1 ≤ Nat.lcm d₁ d₂ :=
              Nat.lcm_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
            have hc := count_multiples_Ioc_le u h (by linarith) hh_pos.le (Nat.lcm d₁ d₂) hlcm1
            calc lam d₁ * lam d₂ * ((((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter _).card : ℝ) - h / (Nat.lcm d₁ d₂ : ℝ))
                ≤ |lam d₁ * lam d₂ * ((((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter _).card : ℝ) - h / (Nat.lcm d₁ d₂ : ℝ))| :=
                  le_abs_self _
              _ = |lam d₁| * |lam d₂| * |(((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter _).card : ℝ) - h / (Nat.lcm d₁ d₂ : ℝ)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * 1 * 2 := by gcongr; exact hlam_abs d₁ hd₁; exact hlam_abs d₂ hd₂
              _ = 2 := by norm_num
        _ = 2 * (D.card : ℝ) ^ 2 := by simp [sq]; ring
        _ ≤ 2 * (z : ℝ) ^ 2 := by
            have hD_le : (D.card : ℝ) ≤ (z : ℝ) := by
              have := Finset.card_le_card (Finset.filter_subset Squarefree (Finset.Icc 1 z))
              simpa using (Nat.cast_le.2 this : (D.card : ℝ) ≤ ((Finset.Icc 1 z).card : ℝ))
            gcongr
    linarith
  -- Combine: P_all.card ≤ z + h / G + 2 * z^2 ≤ 16 * h / log h
  have hG_inv : h * (1 / G) ≤ 4 * h / Real.log h := by
    rw [mul_one_div, div_le_div_iff₀ hG_pos hlogh_pos]
    nlinarith
  have hz_sq_le : (z : ℝ) ^ 2 ≤ h / Real.log h := by
    have h1 : (z : ℝ) ^ 2 ≤ (h ^ (1 / 4 : ℝ)) ^ 2 := sq_le_sq' (by linarith) hz_le
    have h2 : (h ^ (1 / 4 : ℝ)) ^ 2 = h ^ (1 / 2 : ℝ) := by
      rw [sq, ← Real.rpow_add hh_pos]; norm_num
    have hlog_le_sq : Real.log h ≤ h ^ (1 / 2 : ℝ) := by
      have ha : Real.log (h ^ (1 / 4 : ℝ)) ≤ h ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hh_pos (1 / 4 : ℝ))]
      rw [Real.log_rpow hh_pos] at ha
      have hb : h ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) = h ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hh_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hh_pos (1 / 4 : ℝ)]
    have h3 : h ^ (1 / 2 : ℝ) ≤ h / Real.log h := by
      rw [le_div_iff₀ hlogh_pos]
      have hb : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
        rw [← Real.rpow_add hh_pos]; norm_num
      calc h ^ (1 / 2 : ℝ) * Real.log h ≤ h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
        _ = h := hb
    linarith
  have hz_le_sq : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    nlinarith
  have h4div : 4 * h / Real.log h = 4 * (h / Real.log h) := by ring
  have h16div : 16 * h / Real.log h = 16 * (h / Real.log h) := by ring
  have hdiv_nn : 0 ≤ h / Real.log h := by positivity
  linarith [hcard_split, hsm_le, hlg_le, hexpand, hmain_err, hG_inv, hz_sq_le, hz_le_sq, h4div, h16div, hdiv_nn]

end SelbergBT

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  refine ⟨16, by norm_num, fun u h hu hh => ?_⟩
  by_cases h256 : h ≤ 256
  · have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
    have hlogh_le : Real.log h ≤ 8 := by
      have h1 : Real.log h ≤ Real.log 256 := Real.log_le_log (by linarith) h256
      have h2 : (256 : ℝ) = 2 ^ 8 := by norm_num
      rw [h2, Real.log_pow] at h1
      push_cast at h1
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsub : (Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ)) ⊆
        Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      exact ⟨(Nat.floor_lt (by linarith)).2 hp.2.2, hp.1.2⟩
    have hcard : (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤ h + 1 := by
      have h1 : ((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card ≤
          ⌊u + h⌋₊ - ⌊u⌋₊ := by
        simpa using Finset.card_le_card hsub
      have h2 : (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
          (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by
        rw [← Nat.cast_sub (Nat.floor_mono (by linarith))]; exact_mod_cast h1
      linarith [Nat.floor_le (by linarith : 0 ≤ u + h), Nat.lt_floor_add_one u]
    rw [le_div_iff₀ hlogh_pos]
    nlinarith
  · push_neg at h256
    exact SelbergBT.selberg_sieve_bound u h hu h256

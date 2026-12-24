import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Bang/Zsigmondy Prime-Factor Criterion for Cyclotomic Values

If every prime factor `r` of `|Φ_n(q)|` (`2 ≤ q`, `3 ≤ n`) already divides `q^k - 1`
for some `0 < k < n`, then in `ZMod r`, `q` is a primitive `m`-th root of unity where
`m = ordCompl[r] n`. Hence `r ∣ n` and `m = orderOf (q : ZMod r) < r`.
Consequently `|Φ_n(q)|` can have at most one prime factor `r` (the largest prime factor
of `n`), and local lifting bounds `v_r(Φ_n(q)) ≤ 1`, so `|Φ_n(q)| ∣ r`.
-/

-- Credit: @longvvy

open Polynomial

private lemma prime_dvd_cyclotomic_props {q n r : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n)
    (hr : r.Prime) (hrv : r ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs)
    (hsmall : ∃ k : ℕ, 0 < k ∧ k < n ∧ r ∣ q ^ k - 1) :
    r ∣ n ∧ ordCompl[r] n = orderOf (q : ZMod r) ∧ ordCompl[r] n < r := by
  have : Fact r.Prime := ⟨hr⟩
  have hn0 : n ≠ 0 := by omega
  let t := n.factorization r
  let m := ordCompl[r] n
  have hm_mul : r ^ t * m = n := Nat.ordProj_mul_ordCompl_eq_self n r
  have hm_not_dvd : ¬ r ∣ m := Nat.not_dvd_ordCompl hr hn0
  have : NeZero (m : ZMod r) := NeZero.of_not_dvd (ZMod r) hm_not_dvd
  have hroot_n : IsRoot (cyclotomic n (ZMod r)) (q : ZMod r) := by
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod r), eval_map,
      ← map_natCast (Int.castRingHom (ZMod r)) q, eval₂_hom, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast hrv)
  rw [← hm_mul] at hroot_n
  have hprim : IsPrimitiveRoot (q : ZMod r) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R := ZMod r)).mp hroot_n
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm_mul; exact hn0 hm_mul.symm)
  have hord : orderOf (q : ZMod r) = m := hprim.eq_orderOf.symm
  have hq0 : (q : ZMod r) ≠ 0 := hprim.ne_zero hm_pos.ne'
  obtain ⟨k, hk0, hkn, hkdvd⟩ := hsmall
  have hpow1 : (q : ZMod r) ^ k = 1 := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    have hz : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hkdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hm_dvd_k : m ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  have hm_lt_n : m < n := (Nat.le_of_dvd hk0 hm_dvd_k).trans_lt hkn
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht' : t = 0 := by omega
    rw [ht', pow_zero, one_mul] at hm_mul
    omega
  have hr_dvd_n : r ∣ n := (dvd_pow_self r ht_pos.ne').trans ⟨m, hm_mul.symm⟩
  have hm_dvd_pred : m ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have hr_sub_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hm_lt_r : m < r := (Nat.le_of_dvd hr_sub_pos hm_dvd_pred).trans_lt (Nat.sub_lt hr.pos Nat.zero_lt_one)
  exact ⟨hr_dvd_n, hord.symm, hm_lt_r⟩

private lemma modEq_geom_sum_of_odd_prime {r u : ℕ} (hr : r.Prime) (hrodd : r ≠ 2) :
    ∑ i ∈ Finset.range r, (1 + r * u) ^ i ≡ r [MOD r ^ 2] := by
  have hpow : ∀ i : ℕ, (1 + r * u) ^ i ≡ 1 + i * r * u [MOD r ^ 2] := by
    intro i
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      have hmul := ih.mul_right (1 + r * u)
      have hid : (1 + i * r * u) * (1 + r * u) = (1 + (i + 1) * r * u) + r ^ 2 * (i * u ^ 2) := by
        ring
      have hmod : (1 + (i + 1) * r * u) + r ^ 2 * (i * u ^ 2) ≡ 1 + (i + 1) * r * u [MOD r ^ 2] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨-(i * u ^ 2 : ℤ), ?_⟩
        push_cast
        ring
      rw [pow_succ]
      exact (hmul.trans (by rw [hid])).trans hmod
  have hsum := Finset.sum_nat_mod (Finset.range r) (r ^ 2) (fun i => (1 + r * u) ^ i)
  have hsum2 : ∑ i ∈ Finset.range r, (1 + r * u) ^ i ≡ ∑ i ∈ Finset.range r, (1 + i * r * u) [MOD r ^ 2] := by
    rw [Nat.ModEq, hsum]
    have hcongr : ∑ i ∈ Finset.range r, ((1 + r * u) ^ i) % r ^ 2 =
        ∑ i ∈ Finset.range r, (1 + i * r * u) % r ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hpow i)
    rw [hcongr, ← Finset.sum_nat_mod]
  have hsum_eq : ∑ i ∈ Finset.range r, (1 + i * r * u) = r + (∑ i ∈ Finset.range r, i) * r * u := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, ← Finset.sum_mul]
  have htri : ∑ i ∈ Finset.range r, i = r * (r - 1) / 2 := Finset.sum_range_id r
  have heven_pred : 2 ∣ r - 1 := by
    have hodd : Odd r := hr.odd_of_ne_two hrodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  obtain ⟨t, ht⟩ := heven_pred
  have htri_eq : ∑ i ∈ Finset.range r, i = r * t := by
    rw [htri, ht, show r * (2 * t) = 2 * (r * t) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv : r ^ 2 ∣ (∑ i ∈ Finset.range r, i) * r * u := by
    rw [htri_eq]
    refine ⟨t * u, by ring⟩
  have hfin : r + (∑ i ∈ Finset.range r, i) * r * u ≡ r [MOD r ^ 2] := by
    rw [Nat.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨-(c : ℤ), ?_⟩
    push_cast [hc]
    ring
  exact hsum2.trans (by rw [hsum_eq]; exact hfin)

private lemma cyclotomic_dvd_geom_sum_quot {n r : ℕ} (hn : 0 < n) (hr : r.Prime) (hdvd : r ∣ n) :
    cyclotomic n ℤ ∣ ∑ i ∈ Finset.range r, (X ^ (n / r)) ^ i := by
  let u := n / r
  have hu_mul : u * r = n := Nat.div_mul_cancel hdvd
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hu_mul; omega)
  have hprod_n := prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have hprod_u := prod_cyclotomic_eq_X_pow_sub_one hu_pos ℤ
  have hsub : u.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' ⟨r, hu_mul.symm⟩
  have hsdiff := Finset.prod_sdiff hsub (f := fun d => cyclotomic d ℤ)
  rw [hprod_n, hprod_u] at hsdiff
  have hgeom : (∑ i ∈ Finset.range r, (X ^ u : ℤ[X]) ^ i) * (X ^ u - 1) = X ^ n - 1 := by
    rw [geom_sum_mul, ← pow_mul, hu_mul]
  have hne0 : (X ^ u - (1 : ℤ[X])) ≠ 0 := by
    intro h
    have hdeg : (X ^ u - (1 : ℤ[X])).natDegree = u := by
      rw [← C_1, natDegree_X_pow_sub_C]
    rw [h, natDegree_zero] at hdeg
    omega
  have heq : (∑ i ∈ Finset.range r, (X ^ u : ℤ[X]) ^ i) =
      ∏ d ∈ n.divisors \ u.divisors, cyclotomic d ℤ :=
    mul_right_cancel₀ hne0 (hgeom.trans hsdiff.symm)
  rw [heq]
  refine Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩, ?_⟩)
  intro hmem
  have hle := Nat.le_of_dvd hu_pos (Nat.dvd_of_mem_divisors hmem)
  have hu_lt : u < n := by
    have hr1 : 1 < r := hr.one_lt
    calc u = u * 1 := (mul_one u).symm
      _ < u * r := mul_lt_mul_of_pos_left hr1 hu_pos
      _ = n := hu_mul
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro q n hq hn hsmall
  let v := ((cyclotomic n ℤ).eval (q : ℤ)).natAbs
  have hv_pos : 0 < v := by
    have hpos := cyclotomic_pos (by omega : 2 < n) (q : ℤ)
    exact Int.natAbs_pos.mpr hpos.ne'
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv_pos) with hv1 | hv_gt1
  · let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    refine ⟨p, hp, Nat.minFac_dvd n, ?_⟩
    change v ∣ p
    rw [← hv1]
    exact one_dvd p
  · let r := v.minFac
    have hr : r.Prime := Nat.minFac_prime hv_gt1.ne'
    have hr_dvd_v : r ∣ v := Nat.minFac_dvd v
    obtain ⟨hr_dvd_n, hr_ord, hr_m_lt⟩ := prime_dvd_cyclotomic_props hq hn hr hr_dvd_v (hsmall r hr hr_dvd_v)
    have hunique : ∀ s : ℕ, s.Prime → s ∣ v → s = r := by
      intro s hs hs_dvd_v
      obtain ⟨hs_dvd_n, _, hs_m_lt⟩ := prime_dvd_cyclotomic_props hq hn hs hs_dvd_v (hsmall s hs hs_dvd_v)
      by_contra hne
      rcases lt_or_gt_of_ne hne with _ | _
      · have hr_dvd_ord : r ∣ ordCompl[s] n := by
          have hcop : Nat.Coprime r s := (hr.coprime_iff_not_dvd.mpr fun h =>
            hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp h).symm)
          have hdvd_mul : r ∣ s ^ n.factorization s * ordCompl[s] n := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]
            exact hr_dvd_n
          exact (hcop.pow_right _).dvd_of_dvd_mul_left hdvd_mul
        have hpos_ord : 0 < ordCompl[s] n := Nat.pos_of_ne_zero fun h => by
          have := Nat.ordProj_mul_ordCompl_eq_self n s
          rw [h, mul_zero] at this
          omega
        have := Nat.le_of_dvd hpos_ord hr_dvd_ord
        omega
      · have hs_dvd_ord : s ∣ ordCompl[r] n := by
          have hcop : Nat.Coprime s r := (hs.coprime_iff_not_dvd.mpr fun h =>
            hne ((Nat.prime_dvd_prime_iff_eq hs hr).mp h))
          have hdvd_mul : s ∣ r ^ n.factorization r * ordCompl[r] n := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]
            exact hs_dvd_n
          exact (hcop.pow_right _).dvd_of_dvd_mul_left hdvd_mul
        have hpos_ord : 0 < ordCompl[r] n := Nat.pos_of_ne_zero fun h => by
          have := Nat.ordProj_mul_ordCompl_eq_self n r
          rw [h, mul_zero] at this
          omega
        have := Nat.le_of_dvd hpos_ord hs_dvd_ord
        omega
    have hnot_sq : ¬ r ^ 2 ∣ v := by
      by_cases hr2 : r = 2
      · rw [hr2] at hr_m_lt ⊢
        have hm_eq : ordCompl[2] n = 1 := by
          have hpos_ord : 0 < ordCompl[2] n := Nat.pos_of_ne_zero fun h => by
            have := Nat.ordProj_mul_ordCompl_eq_self n 2
            rw [h, mul_zero] at this
            omega
          omega
        have hn_eq : n = 2 ^ n.factorization 2 := by
          have h := Nat.ordProj_mul_ordCompl_eq_self n 2
          rw [hm_eq, mul_one] at h
          exact h.symm
        have ht2 : 2 ≤ n.factorization 2 := by
          by_contra h
          have : n.factorization 2 ≤ 1 := by omega
          have : 2 ^ n.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
          omega
        let k := n.factorization 2 - 1
        have hk_pos : 1 ≤ k := by omega
        have hn_succ : n = 2 ^ (k + 1) := by
          rw [hn_eq, show k + 1 = n.factorization 2 by omega]
        have hcyc_2 : cyclotomic (2 ^ (k + 1)) ℤ = 1 + X ^ (2 ^ k) := by
          rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
            Finset.sum_range_one, pow_zero, pow_one]
        have heval_2 : (cyclotomic n ℤ).eval (q : ℤ) = 1 + (q : ℤ) ^ (2 ^ k) := by
          rw [hn_succ, hcyc_2]
          simp
        have hk_even : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        obtain ⟨j, hj⟩ := hk_even
        have hsq_plus : (1 + (q : ℤ) ^ (2 ^ k)) = ((q : ℤ) ^ j) ^ 2 + 1 := by
          rw [hj, pow_mul]
          ring
        intro h4
        have h4z : (4 : ℤ) ∣ ((q : ℤ) ^ j) ^ 2 + 1 := by
          have h4v : (4 : ℤ) ∣ (cyclotomic n ℤ).eval (q : ℤ) := Int.natCast_dvd.mpr h4
          rwa [heval_2, hsq_plus] at h4v
        obtain ⟨c, hc⟩ := h4z
        have hmod4 : (((q : ℤ) ^ j) ^ 2 + 1) % 4 = 0 := by omega
        have hsq_mod : ((q : ℤ) ^ j % 4) * ((q : ℤ) ^ j % 4) % 4 = (((q : ℤ) ^ j) ^ 2) % 4 := by
          rw [sq, ← Int.mul_emod]
        have hrem0 : 0 ≤ (q : ℤ) ^ j % 4 := Int.emod_nonneg _ (by decide)
        have hrem4 : (q : ℤ) ^ j % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
        have hadd : ((((q : ℤ) ^ j) ^ 2) + 1) % 4 = ((((q : ℤ) ^ j) ^ 2) % 4 + 1) % 4 := by omega
        rw [← hsq_mod] at hadd
        interval_cases hq_rem : ((q : ℤ) ^ j % 4) <;> omega
      · have hdvd_sum := cyclotomic_dvd_geom_sum_quot (by omega : 0 < n) hr hr_dvd_n
        have hev_dvd : (cyclotomic n ℤ).eval (q : ℤ) ∣
            (∑ i ∈ Finset.range r, (X ^ (n / r) : ℤ[X]) ^ i).eval (q : ℤ) :=
          eval_dvd hdvd_sum
        have hev_nat : v ∣ ∑ i ∈ Finset.range r, (q ^ (n / r)) ^ i := by
          have h1 : (∑ i ∈ Finset.range r, (X ^ (n / r) : ℤ[X]) ^ i).eval (q : ℤ) =
              ((∑ i ∈ Finset.range r, (q ^ (n / r)) ^ i : ℕ) : ℤ) := by
            simp only [eval_finsetSum, eval_pow, eval_X]
            push_cast
            rfl
          rw [h1] at hev_dvd
          have hpos_ev : 0 ≤ (cyclotomic n ℤ).eval (q : ℤ) :=
            (cyclotomic_pos (by omega : 2 < n) (q : ℤ)).le
          have hv_eq : (v : ℤ) = (cyclotomic n ℤ).eval (q : ℤ) := Int.natAbs_of_nonneg hpos_ev
          rw [← hv_eq] at hev_dvd
          exact Int.natCast_dvd.mp hev_dvd
        have hord_dvd_div : orderOf (q : ZMod r) ∣ n / r := by
          rw [← hr_ord]
          have ht1 : 1 ≤ n.factorization r :=
            Nat.succ_le_of_lt (hr.factorization_pos_of_dvd (by omega) hr_dvd_n)
          have hmul : r ^ n.factorization r * ordCompl[r] n = n :=
            Nat.ordProj_mul_ordCompl_eq_self n r
          have hdiv_eq : n / r = r ^ (n.factorization r - 1) * ordCompl[r] n := by
            let m := ordCompl[r] n
            have hm_eq : r ^ n.factorization r * m = n := hmul
            have hk1 : n.factorization r = n.factorization r - 1 + 1 := (Nat.sub_add_cancel ht1).symm
            have hpow : r ^ n.factorization r = r * r ^ (n.factorization r - 1) := by
              conv_lhs => rw [hk1, pow_succ']
            change n / r = r ^ (n.factorization r - 1) * m
            conv_lhs => rw [← hm_eq, hpow, mul_assoc]
            exact Nat.mul_div_cancel_left _ hr.pos
          rw [hdiv_eq]
          exact dvd_mul_left _ _
        have hq_mod1 : r ∣ q ^ (n / r) - 1 := by
          have hp1 : (q : ZMod r) ^ (n / r) = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
          rw [← ZMod.natCast_eq_zero_iff]
          have hle1 : 1 ≤ q ^ (n / r) := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_one, hp1, sub_self]
        obtain ⟨u, hu⟩ := hq_mod1
        have hq_eq : q ^ (n / r) = 1 + r * u := by
          have hle1 : 1 ≤ q ^ (n / r) := Nat.one_le_pow _ _ (by omega)
          omega
        intro hr2_dvd
        have hsum_dvd : r ^ 2 ∣ ∑ i ∈ Finset.range r, (1 + r * u) ^ i := by
          rw [← hq_eq]
          exact hr2_dvd.trans hev_nat
        have hmod := modEq_geom_sum_of_odd_prime (u := u) hr hr2
        have hrem0 : (∑ i ∈ Finset.range r, (1 + r * u) ^ i) % r ^ 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp hsum_dvd
        rw [Nat.ModEq, hrem0] at hmod
        have hr_lt_sq : r < r ^ 2 := by
          have := hr.one_lt
          nlinarith
        rw [Nat.mod_eq_of_lt hr_lt_sq] at hmod
        exact hr.ne_zero hmod.symm
    have hv_dvd_r : v ∣ r := by
      refine (Nat.factorization_le_iff_dvd hv_pos.ne' hr.ne_zero).mp fun s => ?_
      by_cases hs : s = r
      · subst hs
        rw [hr.factorization_self]
        by_contra h
        have h2 : 2 ≤ v.factorization r := by omega
        exact hnot_sq ((hr.pow_dvd_iff_le_factorization hv_pos.ne').mpr h2)
      · have hs0 : v.factorization s = 0 := by
          by_contra hne0
          have hmem : s ∈ v.primeFactors := Nat.support_factorization v ▸ Finsupp.mem_support_iff.mpr hne0
          exact hs (hunique s (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem))
        rw [hs0]
        exact Nat.zero_le _
    exact ⟨r, hr, hr_dvd_n, hv_dvd_r⟩

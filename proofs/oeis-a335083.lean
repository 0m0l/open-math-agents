import OMAStatements.S_oeis_a335083

open scoped BigOperators
open OMA.S_oeis_a335083

private lemma primePower_gt_one {M p : ℕ} (hp : p ∈ M.primeFactors) :
    1 < p ^ M.factorization p := by
  obtain ⟨hpp, hpd, hM⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.one_lt_pow (hpp.factorization_pos_of_dvd hM hpd).ne' hpp.one_lt

private lemma primePower_complement {M p : ℕ} (hM : M ≠ 0) (hp : p ∈ M.primeFactors) :
    M / p ^ M.factorization p = ∏ r ∈ M.primeFactors.erase p, r ^ M.factorization r := by
  have h := Finset.prod_erase_mul M.primeFactors (fun r => r ^ M.factorization r) hp
  rw [← Nat.prod_primeFactors_pow_factorization hM] at h
  exact (congrArg (· / p ^ M.factorization p) h.symm).trans
    (Nat.mul_div_cancel _ (by have := primePower_gt_one hp; omega))

private lemma basis_image {M : ℕ} (hM : M ≠ 0) (e : ℕ → ℕ)
    (he : ∀ p ∈ M.primeFactors, e p < M ∧
      e p ≡ 1 [MOD p ^ M.factorization p] ∧ (M / p ^ M.factorization p) ∣ e p) :
    spectralBasis M = M.primeFactors.image e ∧ Set.InjOn e ↑M.primeFactors := by
  have hdiv {p r : ℕ} (hp : p ∈ M.primeFactors) (hr : r ∈ M.primeFactors) (hne : p ≠ r) :
      p ^ M.factorization p ∣ M / r ^ M.factorization r := by
    rw [primePower_complement hM hr]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, hp⟩)
  constructor
  · ext x
    simp only [spectralBasis, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, p, hp, hxmod, hxdvd⟩
      rcases he p hp with ⟨hep, hemod, hedvd⟩
      have hq := primePower_gt_one hp
      have hmod : x ≡ e p [MOD p ^ M.factorization p] := by
        exact hxmod.trans ((Nat.mod_eq_of_lt hq).symm.trans hemod.symm)
      have hcop : (p ^ M.factorization p).Coprime (M / p ^ M.factorization p) := by
        rw [primePower_complement hM hp]
        refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
        obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hr)).mpr hrp.symm).pow _ _
      have hMmod : x ≡ e p [MOD M] := by
        have hprod := Finset.prod_erase_mul M.primeFactors (fun r => r ^ M.factorization r) hp
        have hcombined := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨hmod, hxdvd.modEq_zero_nat.trans hedvd.zero_modEq_nat⟩
        rwa [mul_comm, primePower_complement hM hp, hprod,
          ← Nat.prod_primeFactors_pow_factorization hM] at hcombined
      exact ⟨p, hp, (hMmod.eq_of_lt_of_lt hx hep).symm⟩
    · rintro ⟨p, hp, rfl⟩
      rcases he p hp with ⟨hlt, hmod, hdvd⟩
      exact ⟨hlt, p, hp, Eq.trans hmod (Nat.mod_eq_of_lt (primePower_gt_one hp)), hdvd⟩
  · intro p hp r hr hpr
    by_contra hne
    have hz := ((hdiv hp hr hne).trans (he r hr).2.2).modEq_zero_nat
    rw [← hpr] at hz
    have h01 := hz.symm.trans (he p hp).2.1
    exact (by decide : (0 : ℕ) ≠ 1)
      (h01.eq_of_lt_of_lt (by have := primePower_gt_one hp; omega) (primePower_gt_one hp))

-- An integer congruent to 1 modulo p can approximate the desired fraction of u*p.
private lemma coefficient_bounds {m u p : ℕ} (hp : 0 < p) (hu : (m + 1)^2 ≤ u) :
    let d := m + 1
    let a := (u / d) * p + 1
    m * (u * p) ≤ d^2 * a ∧ d^2 * a ≤ (d + 1) * (u * p) := by
  dsimp only
  let d := m + 1
  let a := (u / d) * p + 1
  change m * (u * p) ≤ d^2 * a ∧ d^2 * a ≤ (d + 1) * (u * p)
  have hd : 0 < d := Nat.succ_pos _
  have hlow : u * p ≤ d * a + d * p := by
    have h := Nat.mul_le_mul_right p (Nat.lt_div_mul_add (a := u) hd).le
    dsimp [a]
    nlinarith
  have hupp : d * a ≤ u * p + d := by
    have h := Nat.mul_le_mul_right p (Nat.div_mul_le_self u d)
    dsimp [a]
    nlinarith
  have hpower : d^2 * p ≤ u * p := Nat.mul_le_mul_right p hu
  have hpower' : d^2 ≤ u * p :=
    hu.trans (by simpa using Nat.mul_le_mul_left u (show 1 ≤ p by omega))
  constructor
  · have h := Nat.mul_le_mul_left d hlow
    have heq : d * (u * p) = m * (u * p) + u * p := by dsimp [d]; ring
    nlinarith
  · have h := Nat.mul_le_mul_left d hupp
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a335083.main := by
  intro n hn
  obtain ⟨s₀, hs₀, hcard₀⟩ :=
    Nat.infinite_setOfPred_prime.exists_subset_card_eq (2 * n)
  let s := s₀ ∪ n.factorial.primeFactors
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hs₀ hp
    · exact Nat.prime_of_mem_primeFactors hp
  let m := s.card
  let d := m + 1
  have hm : 2 * n ≤ m := hcard₀ ▸ Finset.card_le_card Finset.subset_union_left
  have hd : 1 < d := by dsimp [d]; omega
  let b := d^2 + n
  let q (p : ℕ) := p ^ (b + 1)
  let a (p : ℕ) := (p ^ b / d) * p + 1
  let A := ∏ p ∈ s, q p
  let t (p : ℕ) := ∏ r ∈ s.erase p, q r
  let w (p : ℕ) := t p * a p
  let T := ∑ p ∈ s, w p
  have hA : 0 < A := Finset.prod_pos fun p hp => pow_pos (hs p hp).pos _
  have hsplit (p : ℕ) (hp : p ∈ s) : t p * q p = A := Finset.prod_erase_mul s q hp

  -- The ratio w p / A lies within 1 / (m + 1)^2 of 1 / (m + 1).
  have hscaled (p : ℕ) (hp : p ∈ s) :
      m * A ≤ d^2 * w p ∧ d^2 * w p ≤ (d + 1) * A := by
    have hu : d^2 ≤ p ^ b :=
      (Nat.le_add_right _ _).trans (Nat.lt_pow_self (n := b) (hs p hp).one_lt).le
    obtain ⟨hl, hh⟩ := coefficient_bounds (m := m) (hs p hp).pos hu
    change m * (p ^ b * p) ≤ d^2 * a p at hl
    change d^2 * a p ≤ (d + 1) * (p ^ b * p) at hh
    rw [← pow_succ] at hl hh
    change m * q p ≤ d^2 * a p at hl
    change d^2 * a p ≤ (d + 1) * q p at hh
    rw [← hsplit p hp]
    exact ⟨by simpa only [w, mul_left_comm] using Nat.mul_le_mul_left (t p) hl,
      by simpa only [w, mul_left_comm] using Nat.mul_le_mul_left (t p) hh⟩
  have hTlower : m * (m * A) ≤ d^2 * T := by
    have h := Finset.sum_le_sum (s := s) fun p hp => (hscaled p hp).1
    rwa [Finset.sum_const_nat (fun _ _ => rfl), ← Finset.mul_sum] at h
  have hTupper : d^2 * T ≤ m * ((d + 1) * A) := by
    have h := Finset.sum_le_sum (s := s) fun p hp => (hscaled p hp).2
    rwa [Finset.sum_const_nat (fun _ _ => rfl), ← Finset.mul_sum] at h
  have hT : T < A := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < d^2)).mp
    calc
      d^2 * T ≤ m * ((d + 1) * A) := hTupper
      _ = (m * (d + 1)) * A := by ring
      _ < d^2 * A := Nat.mul_lt_mul_of_pos_right (by dsimp [d]; nlinarith) hA
  have hsmall {z c : ℕ} (hz : d^2 * z ≤ c * A) (hc : c < 2 * d) : n * z < A := by
    have hcoef : n * c < d^2 := calc
      n * c < n * (2 * d) := Nat.mul_lt_mul_of_pos_left hc hn
      _ = (2 * n) * d := by ring
      _ ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right d (hm.trans (Nat.le_succ m))
    apply (Nat.mul_lt_mul_left (by positivity : 0 < d^2)).mp
    calc
      d^2 * (n * z) = n * (d^2 * z) := by ring
      _ ≤ n * (c * A) := Nat.mul_le_mul_left _ hz
      _ = (n * c) * A := by ring
      _ < d^2 * A := Nat.mul_lt_mul_of_pos_right hcoef hA
  have hwsmall (p : ℕ) (hp : p ∈ s) : n * w p < A :=
    hsmall (hscaled p hp).2 (by omega)
  have hresidual : n * (A - T) < A := by
    apply hsmall (c := 2 * m + 1) _ (by dsimp [d]; omega)
    have hsum : d^2 * (A - T) + d^2 * T = d^2 * A := by
      rw [← mul_add, Nat.sub_add_cancel hT.le]
    have heq : d^2 * A = (2 * m + 1) * A + m * (m * A) := by dsimp [d]; ring
    omega

  have hwmod (p : ℕ) (hp : p ∈ s) : T ≡ w p [MOD q p] := by
    have hdiv : q p ∣ ∑ r ∈ s.erase p, w r := by
      apply Finset.dvd_sum
      intro r hr
      obtain ⟨hrp, _⟩ := Finset.mem_erase.mp hr
      exact (Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hrp.symm, hp⟩)).mul_right _
    change (∑ r ∈ s, w r) ≡ w p [MOD q p]
    rw [← Finset.sum_erase_add s w hp]
    simpa only [zero_add] using hdiv.modEq_zero_nat.add_right (w p)
  have hTc : T.Coprime A := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hpc : p.Coprime (w p) := by
      apply Nat.Coprime.mul_right
      · apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hr
        exact ((Nat.coprime_primes (hs p hp) (hs r hr)).mpr hrp.symm).pow_right _
      · apply (hs p hp).coprime_iff_not_dvd.mpr
        intro hade
        have ha : a p ≡ 1 [MOD p] := by
          unfold a
          rw [mul_comm]
          exact Nat.ModEq.modulus_mul_add
        exact (hs p hp).not_dvd_one
          (Nat.modEq_zero_iff_dvd.mp (ha.symm.trans hade.modEq_zero_nat))
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (hs p hp).coprime_iff_not_dvd.mpr
    intro hpd
    have hmod := (hwmod p hp).of_dvd (show p ∣ q p from dvd_pow_self p (Nat.succ_ne_zero _))
    exact (hs p hp).coprime_iff_not_dvd.mp hpc
      (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hpd.modEq_zero_nat))

  -- Dirichlet supplies a final prime in the inverse residue class of T.
  let u := ZMod.unitOfCoprime T hTc
  let : NeZero A := ⟨hA.ne'⟩
  obtain ⟨Q, hQ, hQprime, hQu⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (u⁻¹).isUnit (max n A)
  have hQn : n < Q := (le_max_left _ _).trans_lt hQ
  have hQA : A < Q := (le_max_right _ _).trans_lt hQ
  have hQnot : Q ∉ s := by
    intro hQs
    have hqd : Q ∣ A :=
      (dvd_pow_self Q (Nat.succ_ne_zero b)).trans (Finset.dvd_prod_of_mem q hQs)
    exact (not_lt_of_ge (Nat.le_of_dvd hA hqd)) hQA
  have hQT : Q * T ≡ 1 [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, hQu, Nat.cast_one, ← ZMod.coe_unitOfCoprime T hTc]
    exact Units.inv_mul u

  let M := A * Q
  let e (p : ℕ) := if p = Q then Q * (A - T) + 1 else Q * w p
  have hM : 0 < M := Nat.mul_pos hA hQprime.pos
  have hfacA (p : ℕ) : A.factorization p = if p ∈ s then b + 1 else 0 := by
    have hq₀ (r : ℕ) (hr : r ∈ s) : q r ≠ 0 := pow_ne_zero _ (hs r hr).ne_zero
    change (∏ r ∈ s, q r).factorization p = _
    rw [Nat.factorization_prod_apply hq₀]
    calc
      _ = ∑ r ∈ s, if p = r then b + 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        change (r ^ (b + 1)).factorization p = _
        rw [(hs r hr).factorization_pow, Finsupp.single_apply]
        by_cases hrp : r = p
        · subst r
          rfl
        · rw [if_neg hrp, if_neg (Ne.symm hrp)]
      _ = _ := by simp
  have hAF : A.primeFactors = s := by
    ext p
    change p ∈ A.factorization.support ↔ p ∈ s
    rw [Finsupp.mem_support_iff, hfacA]
    by_cases hp : p ∈ s <;> simp [hp]
  have hMF : M.primeFactors = insert Q s := by
    change (A * Q).primeFactors = insert Q s
    rw [Nat.primeFactors_mul hA.ne' hQprime.ne_zero, hAF, hQprime.primeFactors,
      Finset.union_comm, Finset.singleton_union]
  have hfacM (p : ℕ) :
      M.factorization p = (if p ∈ s then b + 1 else 0) + (if p = Q then 1 else 0) := by
    change (A * Q).factorization p = _
    rw [Nat.factorization_mul hA.ne' hQprime.ne_zero, Finsupp.add_apply, hfacA,
      hQprime.factorization, Finsupp.single_apply]
    by_cases hp : p = Q
    · simp [hp]
    · simp [hp, Ne.symm hp]

  -- The last coordinate makes the total exactly M + 1.
  have htotal : Q * (A - T) + 1 + Q * T = M + 1 := calc
    _ = Q * (A - T + T) + 1 := by ring
    _ = M + 1 := by rw [Nat.sub_add_cancel hT.le]; exact congrArg (· + 1) (mul_comm Q A)
  have heQdvd : A ∣ Q * (A - T) + 1 := by
    have hmd : A ∣ M := dvd_mul_right A Q
    have hm : Q * (A - T) + 1 + Q * T ≡ 0 + Q * T [MOD A] := by
      rw [htotal, zero_add]
      exact (hmd.modEq_zero_nat.add_right 1).trans hQT.symm
    exact Nat.modEq_zero_iff_dvd.mp (hm.add_right_cancel' _)
  have heQsize : n * (Q * (A - T) + 1) < M := calc
    _ = Q * (n * (A - T)) + n := by ring
    _ < Q * (n * (A - T)) + Q := Nat.add_lt_add_left hQn _
    _ = Q * (n * (A - T) + 1) := by ring
    _ ≤ Q * A := Nat.mul_le_mul_left _ hresidual
    _ = M := mul_comm _ _
  have hesize (p : ℕ) (hp : p ∈ M.primeFactors) : n * e p < M := by
    rw [hMF, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simpa only [e, if_pos rfl] using heQsize
    · have hpQ : p ≠ Q := fun heq => hQnot (heq ▸ hp)
      simpa only [e, if_neg hpQ, M, mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_lt_mul_of_pos_left (hwsmall p hp) hQprime.pos
  have hrep (p : ℕ) (hp : p ∈ M.primeFactors) :
      e p < M ∧ e p ≡ 1 [MOD p ^ M.factorization p] ∧ (M / p ^ M.factorization p) ∣ e p := by
    refine ⟨(Nat.le_mul_of_pos_left _ hn).trans_lt (hesize p hp), ?_⟩
    rw [hMF, Finset.mem_insert] at hp
    rcases hp with hpQ | hp
    · subst p
      have hfac : M.factorization Q = 1 := by simp [hfacM, hQnot]
      simp only [hfac, pow_one, e, if_pos rfl, M, Nat.mul_div_cancel _ hQprime.pos]
      exact ⟨Nat.ModEq.modulus_mul_add, heQdvd⟩
    · have hpQ : p ≠ Q := fun heq => hQnot (heq ▸ hp)
      have hfac : M.factorization p = b + 1 := by simp [hfacM, hp, hpQ]
      simp only [hfac, e, if_neg hpQ]
      change Q * w p ≡ 1 [MOD q p] ∧ M / q p ∣ Q * w p
      refine ⟨((hwmod p hp).symm.mul_left Q).trans
        (hQT.of_dvd (Finset.dvd_prod_of_mem q hp)), ?_⟩
      have hMul : M = (Q * t p) * q p := by rw [mul_assoc, hsplit p hp]; exact mul_comm _ _
      rw [hMul, Nat.mul_div_cancel _ (pow_pos (hs p hp).pos _)]
      exact ⟨a p, by dsimp [w]; ring⟩
  have hBasisM := basis_image hM.ne' e hrep
  have hSum : spectralSum M = M + 1 := by
    unfold spectralSum
    rw [hBasisM.1, Finset.sum_image hBasisM.2, hMF, Finset.sum_insert hQnot]
    have hsum : (∑ p ∈ s, e p) = Q * T := by
      change (∑ p ∈ s, e p) = Q * ∑ p ∈ s, w p
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpQ : p ≠ Q := fun heq => hQnot (heq ▸ hp)
      simp [e, hpQ]
    change e Q + (∑ p ∈ s, e p) = M + 1
    rw [hsum]
    simpa only [e, if_pos rfl] using htotal

  -- Dividing by k leaves at least one copy of each prime in the modulus.
  let B := ∏ p ∈ s, p ^ b
  let C := ∏ p ∈ s, p
  have hMProd : M = B * (C * Q) := by
    have hABC : A = B * C := by
      change (∏ p ∈ s, p ^ (b + 1)) = (∏ p ∈ s, p ^ b) * (∏ p ∈ s, p)
      simp only [pow_succ, Finset.prod_mul_distrib]
    change A * Q = _
    rw [hABC, mul_assoc]

  refine ⟨fun k => M / k, ?_⟩
  intro k hk hkn
  have hkB : k ∣ B := by
    have hsubset : k.primeFactors ⊆ s :=
      (Nat.primeFactors_mono (Nat.dvd_factorial hk hkn)
        (Nat.factorial_ne_zero _)).trans Finset.subset_union_right
    apply (Nat.dvd_prod_primeFactors_pow_self (Nat.ne_of_gt hk)).trans
    rw [← Finset.prod_pow]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsubset).trans
      (Finset.prod_dvd_prod_of_dvd _ _ fun p _ =>
        Nat.pow_dvd_pow p (hkn.trans (Nat.le_add_left _ _)))
  have hkM : k ∣ M := hMProd ▸ hkB.mul_right (C * Q)
  have hdivide : k * (M / k) = M := Nat.mul_div_cancel' hkM
  have hD : 0 < M / k := Nat.div_pos (Nat.le_of_dvd hM hkM) hk
  have hDdvd : M / k ∣ M := ⟨k, by rw [mul_comm, hdivide]⟩
  have hDC : C * Q ∣ M / k :=
    (Nat.dvd_div_iff_mul_dvd hkM).mpr (hMProd ▸ mul_dvd_mul hkB dvd_rfl)
  have hDF : (M / k).primeFactors = M.primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono hDdvd hM.ne')
    intro p hp
    have hpprime := Nat.prime_of_mem_primeFactors hp
    rw [hMF, Finset.mem_insert] at hp
    apply Nat.mem_primeFactors.mpr ⟨hpprime, ?_, hD.ne'⟩
    rcases hp with hpQ | hp
    · subst p
      exact (dvd_mul_left Q C).trans hDC
    · exact ((Finset.dvd_prod_of_mem id hp).mul_right Q).trans hDC
  have hDExp := (Nat.factorization_le_iff_dvd hD.ne' hM.ne').mpr hDdvd

  -- Each prescribed representative still lies in the canonical range.
  have hrepD (p : ℕ) (hp : p ∈ (M / k).primeFactors) :
      e p < M / k ∧ e p ≡ 1 [MOD p ^ (M / k).factorization p] ∧
        ((M / k) / p ^ (M / k).factorization p) ∣ e p := by
    have hmp : p ∈ M.primeFactors := hDF ▸ hp
    refine ⟨?_, (hrep p hmp).2.1.of_dvd (Nat.pow_dvd_pow p (hDExp p)), ?_⟩
    · apply (Nat.mul_lt_mul_left hk).mp
      rw [hdivide]
      exact (Nat.mul_le_mul_right _ hkn).trans_lt (hesize p hmp)
    · apply Dvd.dvd.trans _ (hrep p hmp).2.2
      rw [primePower_complement hD.ne' hp, primePower_complement hM.ne' hmp, hDF]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ => Nat.pow_dvd_pow r (hDExp r)
  have hBasis : spectralBasis (M / k) = spectralBasis M :=
    (basis_image hD.ne' e hrepD).1.trans (by rw [hDF, ← hBasisM.1])
  refine ⟨by simpa only [Nat.div_one] using hdivide.symm, ?_, ?_⟩
  · simpa only [Nat.div_one] using hBasis
  · refine ⟨?_, hk, ?_⟩
    · rw [hDF, hMF, Finset.card_insert_of_notMem hQnot]
      change 2 ≤ m + 1
      omega
    · change spectralSum (M / k) = k * (M / k) + 1
      rw [hdivide, ← hSum]
      unfold spectralSum
      rw [hBasis]

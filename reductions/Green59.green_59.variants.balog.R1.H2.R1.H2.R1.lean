import OMAReductions.R_Green59_green_59_variants_balog_R1_H2_R1

/-!
# Nonemptiness of Jain's triple set from smooth numbers in progressions

Jain, *Sums of Integers with Small Prime Factors* (arXiv:2611.21136), Section 4,
equation (4.3). For a rough `N`, a triple `(ℓ, m, n)` of the box counts exactly one
integer `s = N - ℓmn ≡ N (mod ℓm)` in a short interval, so the number of triples is a
sum over moduli `q = ℓm` of smooth integers in the progression `N (mod q)`. Rough `N`
forces `gcd(q, N) = 1`, and the progression count is compared with the coprime
short-interval count divided by `φ(q)` (Lemmas 4 to 7).

The fibre bijection `n ↔ N - ℓmn`, the vanishing for `gcd(q, N) > 1`, the box bound
`ℓmn < N` and the final comparison are proved here. Two analytic inputs remain.
-/

namespace OMA.R_Green59_green_59_variants_balog_R1_H2_R1_H2_R1

open Filter Green59
open scoped Classical

/-- Main term (Jain, Lemmas 4 to 7): the coprime short-interval counts, divided by `φ(q)`
and summed over moduli `q = ℓm` coprime to `N`, total at least `c Ψ(N; y) / log log N`. -/
def H1 : Prop :=
  ∀ a : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < a → a < 4 / 9 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ (4 / 9 : ℝ)
      let L := (N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log N)
      let y := min Y ((Real.log N) ^ K)
      let J : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊).filter fun ℓ => (ℓ : ℝ) ≤ Y
      let cop := fun q : ℕ => ((Finset.Ico (N - ⌊2 * M⌋₊ * q) (N - ⌊M⌋₊ * q)).filter
        fun s => Nat.Coprime s q ∧ IsSmooth y s).card
      Y < (N.minFac : ℝ) →
        c * (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / Real.log (Real.log N) ≤
          ∑ p ∈ (J ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun p => Nat.Coprime (p.1 * p.2) N),
            (cop (p.1 * p.2) : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)

/-- Level of distribution (Jain, Theorem 2 with `k = 2`, `a₁ = N`, `a₂ = 1`): smooth integers
in the progression `N (mod q)` follow the coprime model, on average over `q = ℓm ≤ N^(5/9)`. -/
def H2 : Prop :=
  ∀ a : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < a → a < 4 / 9 →
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ (4 / 9 : ℝ)
      let L := (N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log N)
      let y := min Y ((Real.log N) ^ K)
      let J : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊).filter fun ℓ => (ℓ : ℝ) ≤ Y
      let ap := fun q : ℕ => ((Finset.Ico (N - ⌊2 * M⌋₊ * q) (N - ⌊M⌋₊ * q)).filter
        fun s => s ≡ N [MOD q] ∧ IsSmooth y s).card
      let cop := fun q : ℕ => ((Finset.Ico (N - ⌊2 * M⌋₊ * q) (N - ⌊M⌋₊ * q)).filter
        fun s => Nat.Coprime s q ∧ IsSmooth y s).card
      Y < (N.minFac : ℝ) →
        ∑ p ∈ (J ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun p => Nat.Coprime (p.1 * p.2) N),
          |(ap (p.1 * p.2) : ℝ) - (cop (p.1 * p.2) : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)| ≤
            (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / Real.log N

lemma ap_card (N lo hi q : ℕ) (y : ℝ) (hq : 0 < q) (hN : hi * q < N) :
    ((Finset.Ioc lo hi).filter fun n => q * n < N ∧ IsSmooth y (N - q * n)).card =
      ((Finset.Ico (N - hi * q) (N - lo * q)).filter
        fun s => s ≡ N [MOD q] ∧ IsSmooth y s).card := by
  apply Finset.card_bij (fun n _ => N - q * n)
  · intro n hn
    obtain ⟨hmem, hlt, hsm⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmem
    have a1 : lo * q < q * n := by rw [mul_comm lo q]; exact Nat.mul_lt_mul_of_pos_left h1 hq
    have a2 : q * n ≤ hi * q := by rw [mul_comm hi q]; exact Nat.mul_le_mul_left q h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, hsm⟩
    exact (Nat.modEq_iff_dvd' (by omega)).mpr
      (by rw [Nat.sub_sub_self (by omega)]; exact dvd_mul_right q n)
  · intro a ha b hb hab
    obtain ⟨ha1, ha2, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2, _⟩ := Finset.mem_filter.mp hb
    have a2 : q * a ≤ hi * q := by
      rw [mul_comm hi q]; exact Nat.mul_le_mul_left q (Finset.mem_Ioc.mp ha1).2
    have b2 : q * b ≤ hi * q := by
      rw [mul_comm hi q]; exact Nat.mul_le_mul_left q (Finset.mem_Ioc.mp hb1).2
    have : q * a = q * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hq this
  · intro s hs
    obtain ⟨hmem, hmod, hsm⟩ := Finset.mem_filter.mp hs
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hmem
    have hsN : s ≤ N := by omega
    obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hsN).mp hmod
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · by_contra hc
      have : q * n ≤ lo * q := by rw [mul_comm lo q]; exact Nat.mul_le_mul_left q (not_lt.mp hc)
      omega
    · by_contra hc
      have : hi * q < q * n := by
        rw [mul_comm hi q]; exact Nat.mul_lt_mul_of_pos_left (not_le.mp hc) hq
      omega
    · omega
    · have : N - q * n = s := by omega
      rw [this]; exact hsm
    · omega

lemma ap_empty (N q : ℕ) (y : ℝ) (hy : y < (N.minFac : ℝ)) (hnc : ¬ Nat.Coprime q N)
    (s : ℕ) (hs0 : 0 < s) (hmod : s ≡ N [MOD q]) : ¬ IsSmooth y s := by
  intro hsm
  set p := (Nat.gcd q N).minFac with hp
  have hg : Nat.gcd q N ≠ 1 := hnc
  have pp : p.Prime := Nat.minFac_prime hg
  have pq : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left q N)
  have pN : p ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right q N)
  have ps : p ∣ s := ((hmod.of_dvd pq).dvd_iff (dvd_refl p)).mpr pN
  have hle : N.minFac ≤ p := Nat.minFac_le_of_dvd pp.two_le pN
  have hmem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, ps, hs0.ne'⟩
  have := hsm p hmem
  have h2 : (N.minFac : ℝ) ≤ p := by exact_mod_cast hle
  linarith

lemma T_card (N lo hi : ℕ) (y : ℝ) (J : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 0 < ℓ) (hbig : ∀ ℓ ∈ J, ∀ m ∈ Finset.Ioc lo hi, hi * (ℓ * m) < N)
    (hrough : y < (N.minFac : ℝ)) :
    (((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).card : ℝ) =
      ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_inj]
  have e1 : (((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).card) =
      ∑ p ∈ J ×ˢ Finset.Ioc lo hi,
        ((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [← Finset.card_filter, ← ap_card N lo hi (ℓ * m) y (Nat.mul_pos (hJ ℓ hℓ) hm0) (hbig ℓ hℓ m hm)]
    congr 1
    refine Finset.filter_congr fun n _ => ?_
    simp only [mul_assoc]
  rw [e1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpJ, hpI⟩ := Finset.mem_product.mp hp
  split_ifs with hc
  · rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hsm
    have hb := hbig p.1 hpJ p.2 hpI
    have : 0 < s := by have := (Finset.mem_Ico.mp hs).1; omega
    exact ap_empty N (p.1 * p.2) y hrough hc s this hsm.1 hsm.2


lemma core (N lo hi : ℕ) (y c ll lg : ℝ) (J : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 0 < ℓ) (hbig : ∀ ℓ ∈ J, ∀ m ∈ Finset.Ioc lo hi, hi * (ℓ * m) < N)
    (hrough : y < (N.minFac : ℝ)) (hN : 1 ≤ N) (hll : 0 < ll) (hlg : 0 < lg)
    (hcl : ll < c * lg)
    (hmain : c * (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / ll ≤
      ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ))
    (hdisp : ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        |(((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) -
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ)| ≤
      (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / lg) :
    ((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).Nonempty := by
  have hc : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hΨ : (1 : ℝ) ≤ (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) := by
    have : 0 < ((Finset.Icc 1 N).filter (IsSmooth y)).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩,
        fun p hp => by simp at hp⟩⟩
    exact_mod_cast this
  set Ψ : ℝ := (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) with hΨdef
  have hT := T_card N lo hi y J hJ hbig hrough
  have h3 : 1 / lg < c / ll := by
    rw [div_lt_div_iff₀ hlg hll]; linarith
  have h4 : Ψ * (1 / lg) < Ψ * (c / ll) := mul_lt_mul_of_pos_left h3 (by linarith)
  have e1 : c * Ψ / ll = Ψ * (c / ll) := by ring
  have e2 : Ψ / lg = Ψ * (1 / lg) := by ring
  have h5 : ∀ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
      (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ) -
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) ≤
      |(((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) -
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ)| := by
    intro p _
    rw [abs_sub_comm]
    exact le_abs_self _
  have h6 := Finset.sum_le_sum h5
  rw [Finset.sum_sub_distrib] at h6
  have hpos : (0 : ℝ) < ((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter
      fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).card := by
    rw [hT]
    linarith
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

lemma pow_facts (N : ℕ) (hN : 0 < (N : ℝ)) (ll : ℝ) (hll : 8 < ll) :
    8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ) / ll)) < N := by
  have h : (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) = N := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
  have hl : 0 < ll := by linarith
  calc 8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ) / ll))
      = 8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ)) / ll := by ring
    _ = 8 * N / ll := by rw [h]
    _ < N := by rw [div_lt_iff₀ hl]; nlinarith

theorem main : H1 → H2 → OMA.R_Green59_green_59_variants_balog_R1_H2_R1.H2 := by
  intro h1 h2 a ha hb
  obtain ⟨c, hc, hmain⟩ := h1 a ha hb
  have hdisp := h2 a ha hb
  filter_upwards [hmain, hdisp] with K hK1 hK2
  have gl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have gll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp gl
  have little : (fun N : ℕ => Real.log (Real.log (N : ℝ))) =o[atTop]
      (fun N : ℕ => Real.log (N : ℝ)) := Real.isLittleO_log_id_atTop.comp_tendsto gl
  have hsmall := little.bound (show 0 < c / 2 by positivity)
  filter_upwards [hK1, hK2, gll.eventually_gt_atTop 8, hsmall, eventually_ge_atTop 2]
    with N hN1 hN2 hN8 hNs hN2'
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
    linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
    linarith)
  have hlcl : Real.log (Real.log (N : ℝ)) < c * Real.log (N : ℝ) := by
    have h1' : Real.log (Real.log (N : ℝ)) ≤ c / 2 * Real.log (N : ℝ) := by
      have := hNs
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hlogN.le] at this
      exact this
    nlinarith
  intro Y M L I J T rough
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hMnn : 0 ≤ M := Real.rpow_nonneg hNpos.le _
  have hLnn : 0 ≤ L := div_nonneg (Real.rpow_nonneg hNpos.le _) hll.le
  have hyY : min Y ((Real.log N) ^ K) ≤ Y := min_le_left _ _
  have hbig : ∀ ℓ ∈ J, ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ⌊2 * M⌋₊ * (ℓ * m) < N := by
    intro ℓ hℓ m hm
    have hℓ1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).2
    have hm1 := (Finset.mem_Ioc.mp hm).2
    have r1 : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hℓ1).trans (Nat.floor_le (by linarith))
    have r2 : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hm1).trans (Nat.floor_le (by linarith))
    have r3 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
    have hpf := pow_facts N hNpos (Real.log (Real.log (N : ℝ))) hN8
    have hML : M * M * L = (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) *
        ((N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log (N : ℝ))) := rfl
    have : (((⌊2 * M⌋₊ * (ℓ * m) : ℕ)) : ℝ) < N := by
      push_cast
      have s1 : (ℓ : ℝ) * m ≤ 2 * L * (2 * M) :=
        mul_le_mul r1 r2 (Nat.cast_nonneg _) (by linarith)
      have s2 : ((⌊2 * M⌋₊ : ℕ) : ℝ) * ((ℓ : ℝ) * m) ≤ 2 * M * (2 * L * (2 * M)) :=
        mul_le_mul r3 s1 (by positivity) (by linarith)
      nlinarith
    exact_mod_cast this
  have hJpos : ∀ ℓ ∈ J, 0 < ℓ := by
    intro ℓ hℓ
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
    omega
  exact core N ⌊M⌋₊ ⌊2 * M⌋₊ (min Y ((Real.log N) ^ K)) c _ _ J hJpos hbig
    (lt_of_le_of_lt hyY rough) (by omega) hll hlogN hlcl (hN1 rough) (hN2 rough)

end OMA.R_Green59_green_59_variants_balog_R1_H2_R1_H2_R1

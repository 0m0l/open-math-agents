import OMAReductions.R_Green59_green_59_variants_balog_R1_H2_R1

/-!
# Prime-incidence mixing for Jain's triple set

Jain, *Sums of Integers with Small Prime Factors* (arXiv:2611.21136), Section 4,
equation (4.3). For a rough `N`, a triple `(ℓ, m, n)` of the box counts exactly one
integer `s = N - ℓmn ≡ N (mod ℓm)` in a short interval, so the number of triples is a
sum over moduli `q = ℓm` of smooth integers in the progression `N (mod q)`. Rough `N`
forces `gcd(q, N) = 1`, and the progression count is compared with the coprime
short-interval count divided by `φ(q)` (Lemmas 4 to 7).

Proved here: the fibre bijection `ap_card`, vanishing for non-coprime moduli `ap_empty`, the weighted
fibre identity `T_wsum`, the at-most-one-large-prime bound `wt_le_one`, and the error transfer
`alg`/`core3`.
-/

namespace OMA.R_Green59_green_59_variants_balog_R1_H2_R1_H3_R1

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

/-- Euler-product mixing (Jain, Lemmas 6 and 7 and equation (4.4)): weighting the coprime model by the
number of primes of `(Y, 2M]` dividing `m` gives the same proportion as counting those divisibilities
in the box `m ∼ M`. -/
def H3 : Prop :=
  ∀ a : ℝ, 4 / (9 * Real.sqrt (Real.exp 1)) < a → a < 4 / 9 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      let Y := (N : ℝ) ^ a
      let M := (N : ℝ) ^ (4 / 9 : ℝ)
      let L := (N : ℝ) ^ (1 / 9 : ℝ) / Real.log (Real.log N)
      let y := min Y ((Real.log N) ^ K)
      let J : Finset ℕ := (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊).filter fun ℓ => (ℓ : ℝ) ≤ Y
      let P := (Finset.Ioc ⌊Y⌋₊ ⌊2 * M⌋₊).filter Nat.Prime
      let cop := fun q : ℕ => ((Finset.Ico (N - ⌊2 * M⌋₊ * q) (N - ⌊M⌋₊ * q)).filter
        fun s => Nat.Coprime s q ∧ IsSmooth y s).card
      let S := ∑ p ∈ (J ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        (cop (p.1 * p.2) : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
      Y < (N.minFac : ℝ) →
        |(∑ p ∈ (J ×ˢ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter (fun p => Nat.Coprime (p.1 * p.2) N),
            ((P.filter fun r => r ∣ p.2).card : ℝ) * ((cop (p.1 * p.2) : ℝ) /
              (Nat.totient (p.1 * p.2) : ℝ))) * ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) -
          (∑ r ∈ P, (((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter fun m => r ∣ m).card : ℝ)) * S| ≤
            ε * S * ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ)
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



lemma T_wsum (N lo hi : ℕ) (y : ℝ) (J : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 0 < ℓ) (hbig : ∀ ℓ ∈ J, ∀ m ∈ Finset.Ioc lo hi, hi * (ℓ * m) < N)
    (hrough : y < (N.minFac : ℝ)) (g : ℕ → ℕ) :
    ∑ t ∈ (J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2)), g t.2.1 =
      ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        g p.2 * ((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card := by
  have e1 : (∑ t ∈ (J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
        t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2)), g t.2.1) =
      ∑ p ∈ J ×ˢ Finset.Ioc lo hi, g p.2 *
        ((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    rw [← ap_card N lo hi (ℓ * m) y (Nat.mul_pos (hJ ℓ hℓ) hm0) (hbig ℓ hℓ m hm)]
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    refine Finset.filter_congr fun n _ => ?_
    simp only [mul_assoc]
  rw [e1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpJ, hpI⟩ := Finset.mem_product.mp hp
  split_ifs with hc
  · rfl
  · rw [Finset.card_eq_zero.mpr, mul_zero]
    rw [Finset.filter_eq_empty_iff]
    intro s hs hsm
    have hb := hbig p.1 hpJ p.2 hpI
    have : 0 < s := by have := (Finset.mem_Ico.mp hs).1; omega
    exact ap_empty N (p.1 * p.2) y hrough hc s this hsm.1 hsm.2

lemma wt_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m B : ℕ) (hm : 0 < m)
    (hB : ∀ p ∈ P, ∀ q ∈ P, B < p * q) (hmB : m ≤ B) :
    (P.filter fun r => r ∣ m).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hne
  obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, hqd⟩ := Finset.mem_filter.mp hq
  have cop : Nat.Coprime p q := (Nat.coprime_primes (hP p hpP) (hP q hqP)).mpr hne
  have hdvd : p * q ∣ m := cop.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle : p * q ≤ m := Nat.le_of_dvd hm hdvd
  have := hB p hpP q hqP
  omega

lemma alg (A B W n T S E ε : ℝ) (hε : 0 < ε) (hn : 0 ≤ n) (hW0 : 0 ≤ W) (hW : W ≤ n)
    (hAB : |A - B| ≤ E) (hTS : |T - S| ≤ E) (hmix : |B * n - W * S| ≤ ε / 4 * S * n)
    (hE : E ≤ ε / 8 * S) (hE2 : E ≤ 1 / 2 * S) (hS : 0 ≤ S) :
    |A * n - W * T| ≤ ε * T * n := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hAB
  have p1 : |(A - B) * n| ≤ E * n := by
    rw [abs_mul, abs_of_nonneg hn]; exact mul_le_mul_of_nonneg_right hAB hn
  have p2 : |W * (S - T)| ≤ n * E := by
    rw [abs_mul, abs_of_nonneg hW0, abs_sub_comm]; exact mul_le_mul hW hTS (abs_nonneg _) hn
  have eq : A * n - W * T = (A - B) * n + (B * n - W * S) + W * (S - T) := by ring
  have h3 : |A * n - W * T| ≤ E * n + ε / 4 * S * n + n * E := by
    rw [eq]
    calc _ ≤ |(A - B) * n + (B * n - W * S)| + |W * (S - T)| := abs_add_le _ _
      _ ≤ |(A - B) * n| + |B * n - W * S| + |W * (S - T)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hST : S ≤ 2 * T := by
    have := abs_le.mp hTS
    linarith
  have hT0 : 0 ≤ T := by linarith
  have q1 : E * n ≤ ε / 8 * S * n := mul_le_mul_of_nonneg_right hE hn
  have q2 : n * E ≤ n * (ε / 8 * S) := mul_le_mul_of_nonneg_left hE hn
  have q3 : ε / 2 * S * n ≤ ε * T * n := by
    have : ε / 2 * S ≤ ε * T := by nlinarith
    exact mul_le_mul_of_nonneg_right this hn
  nlinarith


lemma Ebound (Ψ lg ll c κ : ℝ) (hΨ : 0 ≤ Ψ) (hlg : 0 < lg) (hll : 0 < ll)
    (h : ll ≤ c * κ * lg) : Ψ / lg ≤ κ * (c * Ψ / ll) := by
  have h1 : 1 / lg ≤ κ * c / ll := by
    rw [div_le_div_iff₀ hlg hll]; nlinarith
  calc Ψ / lg = Ψ * (1 / lg) := by ring
    _ ≤ Ψ * (κ * c / ll) := mul_le_mul_of_nonneg_left h1 hΨ
    _ = κ * (c * Ψ / ll) := by ring

lemma core3 (N lo hi : ℕ) (y c ll lg ε S B : ℝ) (J P : Finset ℕ)
    (hJ : ∀ ℓ ∈ J, 0 < ℓ) (hbig : ∀ ℓ ∈ J, ∀ m ∈ Finset.Ioc lo hi, hi * (ℓ * m) < N)
    (hrough : y < (N.minFac : ℝ)) (hN : 1 ≤ N) (hll : 0 < ll) (hlg : 0 < lg) (hc : 0 < c)
    (hε : 0 < ε) (hη : ll ≤ c * min (ε / 8) (1 / 2) * lg)
    (hwt : ∀ m ∈ Finset.Ioc lo hi, (P.filter fun r => r ∣ m).card ≤ 1)
    (hS : S = ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ))
    (hB : B = ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        ((P.filter fun r => r ∣ p.2).card : ℝ) *
          ((((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ)))
    (hmain : c * (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / ll ≤ S)
    (hdisp : ∑ p ∈ (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N),
        |(((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) -
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ)| ≤
      (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) / lg)
    (hmix : |B * ((Finset.Ioc lo hi).card : ℝ) -
        (∑ r ∈ P, (((Finset.Ioc lo hi).filter fun m => r ∣ m).card : ℝ)) * S| ≤
      ε / 4 * S * ((Finset.Ioc lo hi).card : ℝ)) :
    |(∑ p ∈ P, (((((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter
        fun t : ℕ × ℕ × ℕ => t.1 * (t.2.1 * t.2.2) < N ∧
          IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).filter fun t => p ∣ t.2.1).card : ℕ) : ℝ)) *
        ((Finset.Ioc lo hi).card : ℝ) -
      (∑ r ∈ P, (((Finset.Ioc lo hi).filter fun m => r ∣ m).card : ℝ)) *
        (((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
          t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).card : ℝ)| ≤
      ε * (((J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
          t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2))).card : ℝ) *
        ((Finset.Ioc lo hi).card : ℝ) := by
  have hΨ1 : (1 : ℝ) ≤ (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) := by
    have : 0 < ((Finset.Icc 1 N).filter (IsSmooth y)).card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩,
        fun p hp => by simp at hp⟩⟩
    exact_mod_cast this
  set Ψ : ℝ := (((Finset.Icc 1 N).filter (IsSmooth y)).card : ℝ) with hΨdef
  set Tf := (J ×ˢ (Finset.Ioc lo hi ×ˢ Finset.Ioc lo hi)).filter fun t : ℕ × ℕ × ℕ =>
          t.1 * (t.2.1 * t.2.2) < N ∧ IsSmooth y (N - t.1 * (t.2.1 * t.2.2)) with hTf
  set C := (J ×ˢ Finset.Ioc lo hi).filter (fun p => Nat.Coprime (p.1 * p.2) N) with hC
  have hT := T_card N lo hi y J hJ hbig hrough
  have hAn : ∑ p ∈ P, (Tf.filter fun t : ℕ × ℕ × ℕ => p ∣ t.2.1).card =
      ∑ p ∈ C, (P.filter fun r => r ∣ p.2).card *
        ((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card := by
    have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := Tf) (fun (p : ℕ) (t : ℕ × ℕ × ℕ) => p ∣ t.2.1)
    have h2 := T_wsum N lo hi y J hJ hbig hrough (fun m => (P.filter fun r => r ∣ m).card)
    exact h1.trans h2
  have hWn : ∑ r ∈ P, ((Finset.Ioc lo hi).filter fun m => r ∣ m).card =
      ∑ m ∈ Finset.Ioc lo hi, (P.filter fun r => r ∣ m).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := Finset.Ioc lo hi)
      (fun (p : ℕ) (m : ℕ) => p ∣ m)
  have hWle : (∑ r ∈ P, (((Finset.Ioc lo hi).filter fun m => r ∣ m).card : ℝ)) ≤
      ((Finset.Ioc lo hi).card : ℝ) := by
    have : ∑ r ∈ P, ((Finset.Ioc lo hi).filter fun m => r ∣ m).card ≤ (Finset.Ioc lo hi).card := by
      rw [hWn]
      calc _ ≤ ∑ m ∈ Finset.Ioc lo hi, 1 := Finset.sum_le_sum hwt
        _ = _ := by simp
    exact_mod_cast this
  have hW0 : 0 ≤ ∑ r ∈ P, (((Finset.Ioc lo hi).filter fun m => r ∣ m).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAreal : (∑ p ∈ P, ((Tf.filter fun t : ℕ × ℕ × ℕ => p ∣ t.2.1).card : ℝ)) =
      ∑ p ∈ C, ((P.filter fun r => r ∣ p.2).card : ℝ) *
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) := by
    exact_mod_cast hAn
  have hdiff : ∀ p ∈ C,
      |((P.filter fun r => r ∣ p.2).card : ℝ) *
        ((((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) -
         (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ))| ≤
      |(((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => s ≡ N [MOD p.1 * p.2] ∧ IsSmooth y s).card : ℝ) -
        (((Finset.Ico (N - hi * (p.1 * p.2)) (N - lo * (p.1 * p.2))).filter
          fun s => Nat.Coprime s (p.1 * p.2) ∧ IsSmooth y s).card : ℝ) /
            (Nat.totient (p.1 * p.2) : ℝ)| := by
    intro p hp
    have hp2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
    have h1 := hwt p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1' : ((P.filter fun r => r ∣ p.2).card : ℝ) ≤ 1 := by exact_mod_cast h1
    exact (mul_le_mul_of_nonneg_right h1' (abs_nonneg _)).trans (one_mul _).le
  have hAB : |(∑ p ∈ P, ((Tf.filter fun t : ℕ × ℕ × ℕ => p ∣ t.2.1).card : ℝ)) - B| ≤
      Ψ / lg := by
    rw [hAreal, hB, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) hdisp
    rw [← mul_sub]
    exact hdiff p hp
  have hTS : |(Tf.card : ℝ) - S| ≤ Ψ / lg := by
    rw [hT, hS, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hdisp
  have hκ : 0 < min (ε / 8) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
  have hE1 : Ψ / lg ≤ ε / 8 * S := by
    have h1 := Ebound Ψ lg ll c (min (ε / 8) (1 / 2)) (by linarith) hlg hll hη
    have h2 : min (ε / 8) (1 / 2 : ℝ) * (c * Ψ / ll) ≤ ε / 8 * (c * Ψ / ll) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have h3 : ε / 8 * (c * Ψ / ll) ≤ ε / 8 * S := mul_le_mul_of_nonneg_left hmain (by positivity)
    linarith
  have hE2 : Ψ / lg ≤ 1 / 2 * S := by
    have h1 := Ebound Ψ lg ll c (min (ε / 8) (1 / 2)) (by linarith) hlg hll hη
    have h2 : min (ε / 8) (1 / 2 : ℝ) * (c * Ψ / ll) ≤ 1 / 2 * (c * Ψ / ll) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    have h3 : 1 / 2 * (c * Ψ / ll) ≤ 1 / 2 * S := mul_le_mul_of_nonneg_left hmain (by norm_num)
    linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hmain
  exact alg _ _ _ _ _ _ _ _ hε (Nat.cast_nonneg _) hW0 hWle hAB hTS hmix hE1 hE2 hS0

lemma two_le_three : (2 : ℝ) ≤ 4 / (9 * Real.sqrt (Real.exp 1)) * 9 := by
  have he : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9; linarith
  have hs : Real.sqrt (Real.exp 1) ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hp : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  rw [mul_comm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith


lemma pow_facts (N : ℕ) (hN : 0 < (N : ℝ)) (ll : ℝ) (hll : 8 < ll) :
    8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ) / ll)) < N := by
  have h : (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ) = N := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
  have hl : 0 < ll := by linarith
  calc 8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * ((N : ℝ) ^ (1 / 9 : ℝ) / ll))
      = 8 * ((N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (4 / 9 : ℝ) * (N : ℝ) ^ (1 / 9 : ℝ)) / ll := by ring
    _ = 8 * N / ll := by rw [h]
    _ < N := by rw [div_lt_iff₀ hl]; nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Green59_green_59_variants_balog_R1_H2_R1.H3 := by
  intro h1 h2 h3 a ha hb ε hε K₀
  obtain ⟨c, hc, hmain⟩ := h1 a ha hb
  have hdisp := h2 a ha hb
  have hmix := h3 a ha hb (ε / 4) (by positivity)
  obtain ⟨K, ⟨hK1, hK2, hK3⟩, hKK⟩ :=
    ((hmain.and (hdisp.and hmix)).and (eventually_ge_atTop K₀)).exists
  refine ⟨K, hKK, ?_⟩
  have gl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have gll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp gl
  have little : (fun N : ℕ => Real.log (Real.log (N : ℝ))) =o[atTop]
      (fun N : ℕ => Real.log (N : ℝ)) := Real.isLittleO_log_id_atTop.comp_tendsto gl
  have hκ : 0 < c * min (ε / 8) (1 / 2 : ℝ) := mul_pos hc (lt_min (by positivity) (by norm_num))
  have hsmall := little.bound hκ
  have hexp : 0 < 2 * a - 4 / 9 := by
    have := two_le_three
    linarith
  have hY2ev : ∀ᶠ N : ℕ in atTop, 2 < (N : ℝ) ^ (2 * a - 4 / 9) :=
    ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
  filter_upwards [hK1, hK2, hK3, gll.eventually_gt_atTop 8, hsmall, eventually_ge_atTop 2, hY2ev]
    with N hN1 hN2 hN3 hN8 hNs hN2' hY2
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
    linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
    linarith)
  have hη : Real.log (Real.log (N : ℝ)) ≤ c * min (ε / 8) (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    have := hNs
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hlogN.le] at this
    exact this
  intro Y M L I J T P rough
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hMnn : 0 ≤ M := Real.rpow_nonneg hNpos.le _
  have hMpos : 0 < M := Real.rpow_pos_of_pos hNpos _
  have hLnn : 0 ≤ L := div_nonneg (Real.rpow_nonneg hNpos.le _) hll.le
  have hYnn : 0 ≤ Y := Real.rpow_nonneg hNpos.le _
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
  have hYY : 2 * M < Y * Y := by
    have e : Y * Y = M * (N : ℝ) ^ (2 * a - 4 / 9) := by
      calc Y * Y = (N : ℝ) ^ (a + a) := (Real.rpow_add hNpos a a).symm
        _ = (N : ℝ) ^ ((4 / 9 : ℝ) + (2 * a - 4 / 9)) := by ring_nf
        _ = M * (N : ℝ) ^ (2 * a - 4 / 9) := Real.rpow_add hNpos _ _
    rw [e]
    nlinarith
  have hwt : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, (P.filter fun r => r ∣ m).card ≤ 1 := by
    intro m hm
    have hm1 := Finset.mem_Ioc.mp hm
    refine wt_le_one P (fun p hp => (Finset.mem_filter.mp hp).2) m ⌊2 * M⌋₊ (by omega)
      (fun p hp q hq => ?_) hm1.2
    have hp' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hq' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have rp : Y < (p : ℝ) := by
      have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hp'
      linarith
    have rq : Y < (q : ℝ) := by
      have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast hq'
      linarith
    have r3 : ((⌊2 * M⌋₊ : ℕ) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
    have : ((⌊2 * M⌋₊ : ℕ) : ℝ) < (p : ℝ) * q := by nlinarith
    exact_mod_cast this
  exact core3 N ⌊M⌋₊ ⌊2 * M⌋₊ (min Y ((Real.log N) ^ K)) c _ _ ε _ _ J P hJpos hbig
    (lt_of_le_of_lt hyY rough) (by omega) hll hlogN hc hε hη hwt rfl rfl (hN1 rough)
    (hN2 rough) (hN3 rough)

end OMA.R_Green59_green_59_variants_balog_R1_H2_R1_H3_R1

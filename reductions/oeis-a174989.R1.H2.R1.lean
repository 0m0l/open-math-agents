-- Credit: @MBimrose
import OMAReductions.R_oeis_a174989_R1

/-!
# H2 decomposition: Selberg cover + main term + signed distribution

For `t = 2^k`, let `P(t^2)` be the primorial of primes below `t^2`, let
`D(t^2)` be its divisor set, and let `w(d) = mu(d)` be the Möbius function.
Define

`S(k) = sum_{n in [t^3, 2 t^3)} sum_{p prime in [t^2,t^3)}
             [p | a(n)] * (sum_{d | a(n)/p, d | P(t^2)} mu(d))^2`

and the expected main term

`M(k) = sum_{p prime in [t^2,t^3)} sum_{d,e | P(t^2)}
             mu(d) * mu(e) * t^3 / (p * lcm(d,e))`.

`H1` is the concrete Mertens main-term estimate `M(k) <= (1/5 - 1/100)t^3/k`
eventually.  `H2` is the single-family signed discrepancy
`|S(k) - M(k)| <= (1/100)t^3/k` eventually.  The elementary Selberg cover
(proved below) gives `C_k <= S(k)`; adding the two estimates gives `R1.H2`.
-/

namespace OMA.R_oeis_a174989_R1_H2_R1

open Finset OMA.S_oeis_a174989 OMA.R_oeis_a174989_R1

open scoped ArithmeticFunction.Moebius

/-- Concrete Mertens main-term bound for the Möbius Selberg weight family
`w(d) = mu(d)` on the divisor set of the primorial below `t^2`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let t : ℕ := 2 ^ k
    let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
    let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
    let w : ℕ → ℕ → ℝ := fun _ d => (μ d : ℝ)
    (∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      w p d * w p e * ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ))))
      ≤ (1 / 5 - 1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)

/-- Single-family signed discrepancy for the Möbius Selberg square sum. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let t : ℕ := 2 ^ k
    let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
    let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
    let w : ℕ → ℕ → ℝ := fun _ d => (μ d : ℝ)
    let M : ℝ := ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
      w p d * w p e * ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))
    let S : ℝ := ∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
      ∑ p ∈ ps, if p ∣ a174989 n then
        (∑ d ∈ Ds, if d ∣ a174989 n / p then w p d else 0) ^ 2 else 0
    |S - M| ≤ (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)

/-- The Selberg-square cover: the count of rough composite block values is at
most the block sum of the Selberg square weight. -/
theorem card_rough_le_S {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ℕ → ℝ}
    (hw : ∀ p ∈ (Ico ((2 ^ k) ^ 2) ((2 ^ k) ^ 3)).filter Nat.Prime, w p 1 = 1) :
    let t : ℕ := 2 ^ k
    let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
    let S : ℝ := ∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
      ∑ p ∈ (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime,
        if p ∣ a174989 n then
          (∑ d ∈ Ds, if d ∣ a174989 n / p then w p d else 0) ^ 2 else 0
    ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n =>
      t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime).card ≤ S := by
  let t : ℕ := 2 ^ k
  let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
  let Pk : ℕ → ℕ := fun u => ∏ r ∈ (range (u ^ 2)).filter Nat.Prime, r
  let Ds : Finset ℕ := (Pk t).divisors
  let inner : ℕ → (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun u ww p n =>
    ∑ d ∈ (Pk u).divisors, if d ∣ a174989 n / p then ww p d else 0
  let selberg : ℕ → (ℕ → ℕ → ℝ) → ℕ → ℝ := fun u ww n =>
    ∑ p ∈ (Ico (u ^ 2) (u ^ 3)).filter Nat.Prime,
      if p ∣ a174989 n then (inner u ww p n) ^ 2 else 0
  let I : Finset ℕ := Ico (t ^ 3) (2 * t ^ 3)
  let R : Finset ℕ := I.filter fun n => t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime
  dsimp only
  change (R.card : ℝ) ≤ ∑ n ∈ I, selberg t w n
  have hPk_ne : Pk t ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (mem_filter.mp hp).2.ne_zero
  have hdiv : ∀ d : ℕ, d ∈ (Pk t).divisors ↔ d ∣ Pk t := fun d =>
    Nat.mem_divisors.trans (by simp [hPk_ne])
  have memD : ∀ {d : ℕ}, d ∈ Ds ↔ d ∣ Pk t := fun {d} => hdiv d
  have prime_dvd : ∀ {p : ℕ}, p.Prime → (p ∣ Pk t ↔ p < t ^ 2) := by
    intro p hp
    constructor
    · intro h
      have hmem : p ∈ (Pk t).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hPk_ne⟩
      change p ∈ (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).primeFactors at hmem
      rw [Nat.primeFactors_prod (fun r hr => (mem_filter.mp hr).2)] at hmem
      exact mem_range.mp (mem_filter.mp hmem).1
    · intro h
      change p ∣ ∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r
      apply Finset.dvd_prod_of_mem
      exact mem_filter.mpr ⟨mem_range.mpr h, hp⟩
  have hterm : ∀ n ∈ R, (1 : ℝ) ≤ selberg t w n := by
    intro n hn
    obtain ⟨hnI, hr, hc⟩ := mem_filter.mp hn
    let a : ℕ := a174989 n
    let p : ℕ := a.minFac
    let q : ℕ := a / p
    have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hb := block_bounds (n := n) (t := t) ht (by simpa [t, I] using hnI)
    obtain ⟨hn0, ht2, hlo, hhi⟩ := hb
    have ha : 2 ≤ a := ht2.trans hlo
    obtain ⟨hp, hq, hle, hub, he⟩ := rough_composite (t := t) (a := a) ha hhi
      (by simpa [a] using hr) (by simpa [a] using hc)
    have hqeq : a / p = q := by
      rw [show a = p * q from he.symm, Nat.mul_div_cancel_left q hp.pos]
    have hpge : t ^ 2 ≤ p := by simpa [t, a, p] using hr
    have hp3 : p < t ^ 3 := by
      have hp2 : p * p ≤ p * q := Nat.mul_le_mul_left p hle
      have hplt : p * p < t ^ 6 := by nlinarith [hp2, he, hhi]
      by_contra hnot
      push_neg at hnot
      have hge : t ^ 3 * t ^ 3 ≤ p * p := Nat.mul_le_mul hnot hnot
      have hsq : t ^ 3 * t ^ 3 = t ^ 6 := by ring
      omega
    have hPset : p ∈ ps :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hpge, hp3⟩, hp⟩
    have hinner : inner t w p n = w p 1 := by
      change (∑ d ∈ Ds, if d ∣ a / p then w p d else 0) = w p 1
      rw [hqeq]
      have h1 : (if (1 : ℕ) ∣ q then w p 1 else 0) = w p 1 := by simp
      rw [← h1]
      apply Finset.sum_eq_single 1
      · intro d hd hne
        have hdP : d ∣ Pk t := memD.mp hd
        split_ifs with hdq
        · exfalso
          rcases (Nat.dvd_prime hq).mp hdq with h1 | hq_eq
          · exact hne h1
          · have hqP : q ∣ Pk t := by
              change a / p ∣ Pk t
              rw [← hq_eq]
              exact hdP
            have hq_lt : q < t ^ 2 := (prime_dvd hq).mp hqP
            have hq_lt' : a / a.minFac < t ^ 2 := hq_lt
            have hpge' : t ^ 2 ≤ a.minFac := by simpa [a] using hr
            have hle' : a.minFac ≤ a / a.minFac := hle
            omega
        · rfl
      · intro h1mem
        exact absurd (memD.mpr (one_dvd _)) h1mem
    have hterm_p : (if p ∣ a174989 n then (inner t w p n) ^ 2 else 0) = 1 := by
      have hpdiv : p ∣ a174989 n := by
        rw [show a174989 n = p * q from he.symm]
        exact dvd_mul_right p q
      simp [hpdiv, hinner, hw p (by simpa [t, ps] using hPset)]
    change (1 : ℝ) ≤ ∑ p ∈ ps,
      if p ∣ a174989 n then (inner t w p n) ^ 2 else 0
    have hnonneg : ∀ x ∈ ps,
        0 ≤ (if x ∣ a174989 n then (inner t w x n) ^ 2 else 0) := by
      intro x hx; split_ifs <;> positivity
    calc
      (1 : ℝ) = (if p ∣ a174989 n then (inner t w p n) ^ 2 else 0) := hterm_p.symm
      _ ≤ ∑ x ∈ ps, if x ∣ a174989 n then (inner t w x n) ^ 2 else 0 :=
          Finset.single_le_sum hnonneg hPset
  have hsum : (R.card : ℝ) = ∑ n ∈ R, (1 : ℝ) := by simp
  rw [hsum]
  calc
    ∑ n ∈ R, (1 : ℝ) ≤ ∑ n ∈ R, selberg t w n :=
      Finset.sum_le_sum fun n hn => hterm n hn
    _ ≤ ∑ n ∈ I, selberg t w n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn; exact (mem_filter.mp hn).1
      · intro n hnI hnR
        change 0 ≤ ∑ p ∈ (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime,
          if p ∣ a174989 n then (inner t w p n) ^ 2 else 0
        exact Finset.sum_nonneg fun p hp => by split_ifs <;> positivity

/-- The ordered prime-pair count of `R1.H2` equals the number of rough
composite block values. -/
theorem card_pairSet_eq_roughComposite (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ := 2 ^ k
    ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
        let m := z.1 * z.2
        let n := (Nat.sqrt (24 * m + 1) - 3) / 2
        n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
        6 * m = n ^ 2 + 3 * n +
          ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1)).card =
    ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n =>
        t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime).card := by
  let t : ℕ := 2 ^ k
  let I := Ico (t ^ 3) (2 * t ^ 3)
  let A := I.filter fun n => t ^ 2 ≤ (a174989 n).minFac
  let Q := I.filter fun n => (a174989 n).Prime
  let C := I.filter fun n => t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime
  let P := ((Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
        let m := z.1 * z.2
        let n := (Nat.sqrt (24 * m + 1) - 3) / 2
        n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
        6 * m = n ^ 2 + 3 * n +
          ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1))
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hB : (A.filter fun n => (a174989 n).Prime).card = Q.card := by
    congr 1
    ext n
    simp only [A, Q, mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, hp⟩; exact ⟨hn, hp⟩
    · rintro ⟨hn, hp⟩
      exact ⟨⟨hn, by rw [hp.minFac_eq]; exact (block_bounds ht hn).2.2.1⟩, hp⟩
  have hC : (A.filter fun n => ¬ (a174989 n).Prime).card = C.card := by
    congr 1
    ext n
    simp only [A, C, mem_filter]
    tauto
  have hA : (A.filter fun n => (a174989 n).Prime).card +
      (A.filter fun n => ¬ (a174989 n).Prime).card = A.card :=
    A.card_filter_add_card_filter_not (fun n => (a174989 n).Prime)
  have hsplit := split_count k hk
  change A.card = Q.card + P.card at hsplit
  rw [hB, hC] at hA
  change P.card = C.card
  omega

/-- Main reduction: `H1 → H2 → R_oeis_a174989_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a174989_R1.H2 := by
  intro hmain hdisc
  obtain ⟨K1, hK1⟩ := hmain
  obtain ⟨K2, hK2⟩ := hdisc
  refine ⟨max (max K1 K2) 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkK2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  let t : ℕ := 2 ^ k
  let ps : Finset ℕ := (Ico (t ^ 2) (t ^ 3)).filter Nat.Prime
  let Ds : Finset ℕ := (∏ r ∈ (range (t ^ 2)).filter Nat.Prime, r).divisors
  let w : ℕ → ℕ → ℝ := fun _ d => (μ d : ℝ)
  let M : ℝ := ∑ p ∈ ps, ∑ d ∈ Ds, ∑ e ∈ Ds,
    w p d * w p e * ((t ^ 3 : ℝ) / ((p : ℝ) * (Nat.lcm d e : ℝ)))
  let S : ℝ := ∑ n ∈ Ico (t ^ 3) (2 * t ^ 3),
    ∑ p ∈ ps, if p ∣ a174989 n then
      (∑ d ∈ Ds, if d ∣ a174989 n / p then w p d else 0) ^ 2 else 0
  let P : Finset (ℕ × ℕ) :=
    (Ico (t ^ 2) (t ^ 4) ×ˢ Ico (t ^ 2) (t ^ 4)).filter fun z : ℕ × ℕ =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
      let m := z.1 * z.2
      let n := (Nat.sqrt (24 * m + 1) - 3) / 2
      n ∈ Ico (t ^ 3) (2 * t ^ 3) ∧
      6 * m = n ^ 2 + 3 * n +
        ∑ j ∈ range (3 * k + 1), (n / 2 ^ j % 2) * (n / 2 ^ j + 1)
  have hMb : M ≤ (1 / 5 - 1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by
    have := hK1 k hkK1
    simpa only [t, ps, Ds, w, M] using this
  have hd : |S - M| ≤ (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by
    have := hK2 k hkK2
    simpa only [t, ps, Ds, w, M, S] using this
  have hS : S ≤ (1 / 5 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by
    have htri := le_abs_self (S - M)
    have hδ : S - M ≤ (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) :=
      htri.trans hd
    have hsum : M + (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)
        ≤ (1 / 5 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by
      have hcomb : (1 / 5 - 1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) +
          (1 / 100 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ)
          = (1 / 5 : ℝ) * (t ^ 3 : ℝ) / (k : ℝ) := by ring
      linarith
    linarith
  have hcard : (P.card : ℝ) ≤ S := by
    have hcp := card_pairSet_eq_roughComposite k hk1
    change P.card = ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n =>
      t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime).card at hcp
    have hadm : ∀ p ∈ ps, w p 1 = 1 := by
      intro p hp
      simp [w, ArithmeticFunction.moebius_apply_one]
    have hcov := card_rough_le_S hk1 (w := w) hadm
    change ((Ico (t ^ 3) (2 * t ^ 3)).filter fun n =>
      t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime).card ≤ S at hcov
    have hcpR : (P.card : ℝ) =
        (((Ico (t ^ 3) (2 * t ^ 3)).filter fun n =>
          t ^ 2 ≤ (a174989 n).minFac ∧ ¬ (a174989 n).Prime).card : ℝ) := by
      exact_mod_cast hcp
    rw [hcpR]
    exact hcov
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hSk : S * k ≤ (1 / 5 : ℝ) * (t ^ 3 : ℝ) := by
    have := (le_div_iff₀ hkpos).mp hS
    linarith
  have hP5 : (5 : ℝ) * (P.card : ℝ) * k ≤ (t ^ 3 : ℝ) := by
    have h1 : (5 : ℝ) * (P.card : ℝ) * k ≤ (5 : ℝ) * S * k := by
      nlinarith
    have h2 : (5 : ℝ) * S * k = 5 * (S * k) := by ring
    linarith
  have hnat : 5 * k * P.card ≤ t ^ 3 := by
    have hre : (5 : ℝ) * (k : ℝ) * (P.card : ℝ) ≤ ((t ^ 3 : ℕ) : ℝ) := by
      have h := hP5
      push_cast at h ⊢
      nlinarith
    exact_mod_cast hre
  exact hnat

end OMA.R_oeis_a174989_R1_H2_R1

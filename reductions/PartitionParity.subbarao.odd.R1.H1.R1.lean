import OMAReductions.R_PartitionParity_subbarao_odd_R1
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.subbarao.odd.R1.H1 (Ahlgren-Radu quantitative sqrt(X) / log X
lower bound for odd partition numbers in every arithmetic progression, Ahlgren 1999 Theorem 1(b) +
Radu 2012 Theorem 1.3):
1. Reduces directly to four foundational theorems: Radu's existence of an odd partition seed on
   24-divisible moduli M = 2^A * 3^B * u with gcd(u, 6) = 1 (H1), Jacobi's mod-2 triple product for
   pent^3 (H2), Ono-Ahlgren's non-lacunary cusp-form realization (H3), and the Deligne-Serre /
   Bellaiche-Nicolas prime-multiple lower bound for mod-2 cusp forms spanning infinitely many
   squarefree classes (H4).
2. Proves unconditionally in Lean 4:
   - Canonical 6-rough factorization t = 2^a * 3^b * u (gcd(u, 6) = 1) and progression lift to M;
   - Characteristic-2 Frobenius endomorphism on PowerSeries (ZMod 2) and X * pent^24 = sum X^((2j+1)^2);
   - Exact mod-2 support law, Cauchy odd-square convolution identity, and Nat.find seeded nonvanishing;
   - Injective prime-multiple transfer p -> (r_1 * p + 1) / 24 giving >= (c_0 / r_1) * X / log X
     odd-convolution indices;
   - Odd-summand Cauchy shift injection (m, i) -> m + d * (2i+1)^2 proving convCount <= oddCount * (2 * sqrt(X))
     and establishing (fun X => sqrt(X) / log X) =O[atTop] oddCount.
-/

namespace OMA.R_PartitionParity_subbarao_odd_R1_H1_R1

open Filter Asymptotics Real
open scoped Classical BigOperators

/-- Radu's theorem (J. Reine Angew. Math. 672 (2012), 161-175) on canonical 24-divisible moduli
M = 2^A * 3^B * u with A >= 3, B >= 1, and gcd(u, 6) = 1: every residue class r_0 < M contains at
least one n === r_0 [MOD M] with Odd (partitionNumber n). -/
def H1 : Prop :=
  ∀ (A B u r₀ : ℕ), 3 ≤ A → 1 ≤ B → u.Coprime 6 →
    r₀ < 2 ^ A * 3 ^ B * u →
    ∃ n : ℕ, n ≡ r₀ [MOD 2 ^ A * 3 ^ B * u] ∧ Odd (Nat.partitionNumber n)

/-- Jacobi's mod-2 triple product identity: the cube of Euler's pentagonal series in
PowerSeries (ZMod 2) is supported precisely on the triangular numbers j * (j + 1) / 2. -/
def H2 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  ∀ m : ℕ,
    PowerSeries.coeff m (pent ^ 3) =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then 1 else 0

/-- Ono-Ahlgren non-lacunary cusp-form realization (Ono 1996 Prop. 1; Ahlgren 1999 Lemma 4.2-4.3):
multiplying the progression-restricted partition series by a sufficiently high 2^K-th power of
Delta(24 * t * tau) produces an integer-coefficient cusp form F on Gamma_1(L) matching the formal
product modulo 2, whose odd-coefficient indices span infinitely many squarefree classes whenever
F is nonzero modulo 2. -/
def H3 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  ∀ (r₀ t : ℕ), 0 < t → r₀ < t →
    ∃ (K L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      0 < L ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      (∀ M : ℕ, 1 ≤ M →
        (b (M - 1) : ZMod 2) =
          PowerSeries.coeff M
            ((PowerSeries.mk fun m =>
                if m % (24 * t) = 24 * r₀ then
                  (Nat.partitionNumber (r₀ + t * (m / (24 * t))) : ZMod 2)
                else 0) *
              ((PowerSeries.mk fun m =>
                if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K)))) ∧
      ((∃ m₀ : ℕ, 1 ≤ m₀ ∧ Odd (b m₀)) →
        {q : ℕ | Squarefree q ∧ ∃ y : ℕ, 0 < y ∧ Odd (b (q * y ^ 2))}.Infinite)

/-- Deligne-Serre / Bellaiche-Nicolas prime-multiple quantitative lower bound for non-lacunary
mod-2 cusp forms (Serre 1976 Section 4.8; Bellaiche-Nicolas 2016 Theorem 1-2). -/
def H4 : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ),
    (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) →
    {q : ℕ | Squarefree q ∧ ∃ y : ℕ, 0 < y ∧ Odd (b (q * y ^ 2))}.Infinite →
    ∃ (r₁ : ℕ) (c₀ : ℝ), 1 ≤ r₁ ∧ 0 < c₀ ∧ ∀ᶠ Y : ℝ in atTop,
      c₀ * Y / Real.log Y ≤
        ({p : ℕ | (p : ℝ) ≤ Y ∧ Nat.Prime p ∧ Odd (b (r₁ * p))}.ncard : ℝ)

section Helpers

private lemma factor_two_three_coprime6 :
    ∀ t : ℕ, 0 < t → ∃ a b u : ℕ, t = 2 ^ a * 3 ^ b * u ∧ u.Coprime 6 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases h2 : 2 ∣ t
    · obtain ⟨q, rfl⟩ := h2
      obtain ⟨a, b, u, hq_eq, hcop⟩ := ih q (by omega) (by omega)
      exact ⟨a + 1, b, u, by rw [hq_eq, pow_succ']; ring, hcop⟩
    · by_cases h3 : 3 ∣ t
      · obtain ⟨q, rfl⟩ := h3
        obtain ⟨a, b, u, hq_eq, hcop⟩ := ih q (by omega) (by omega)
        exact ⟨a, b + 1, u, by rw [hq_eq, pow_succ']; ring, hcop⟩
      · refine ⟨0, 0, t, by simp, ?_⟩
        rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
        exact ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm,
               (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm⟩

private lemma exists_odd_of_odd_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hodd : Odd (∑ x ∈ s, f x)) : ∃ x ∈ s, Odd (f x) := by
  by_contra h
  push Not at h
  have hall : ∀ x ∈ s, Even (f x) := fun x hx => Nat.not_odd_iff_even.mp (h x hx)
  have heven : Even (∑ x ∈ s, f x) := by
    have aux : ∀ u : Finset α, (∀ x ∈ u, Even (f x)) → Even (∑ x ∈ u, f x) := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp
      | @insert a u ha ih =>
        intro hu
        rw [Finset.sum_insert ha]
        exact (hu a (Finset.mem_insert_self a u)).add
          (ih fun x hx => hu x (Finset.mem_insert_of_mem hx))
    exact aux s hall
  exact (Nat.not_odd_iff_even.mpr heven) hodd

private lemma thetaConv_card_le_odd_mul_sqrt (r t d : ℕ) (hd : 0 < d) (htd : t ∣ d)
    (X : ℝ) (hX : 1 ≤ X) :
    ({n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧
      Odd (∑ i ∈ (Finset.range (n + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n),
        Nat.partitionNumber (n - d * (2 * i + 1) ^ 2))}.ncard : ℝ) ≤
    ({m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}.ncard : ℝ) *
      (2 * Real.sqrt X) := by
  set S_conv : Set ℕ := {n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧
    Odd (∑ i ∈ (Finset.range (n + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n),
      Nat.partitionNumber (n - d * (2 * i + 1) ^ 2))}
  set S_odd : Set ℕ := {m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}
  set K : ℕ := ⌊Real.sqrt X⌋₊ + 1
  have hS_conv_fin : S_conv.Finite := (Set.finite_Iic ⌊X⌋₊).subset fun n hn => Nat.le_floor hn.1
  have hS_odd_fin : S_odd.Finite := (Set.finite_Iic ⌊X⌋₊).subset fun m hm => Nat.le_floor hm.1
  let F_conv : Finset ℕ := hS_conv_fin.toFinset
  let F_odd : Finset ℕ := hS_odd_fin.toFinset
  have hsub : F_conv ⊆ (F_odd ×ˢ Finset.range K).image (fun p => p.1 + d * (2 * p.2 + 1) ^ 2) := by
    intro n hn
    obtain ⟨hn_leX, hn_mod, hn_odd⟩ := hS_conv_fin.mem_toFinset.mp hn
    obtain ⟨i, hi_mem, hi_odd⟩ := exists_odd_of_odd_sum _ _ hn_odd
    have hi_le : d * (2 * i + 1) ^ 2 ≤ n := (Finset.mem_filter.mp hi_mem).2
    let m : ℕ := n - d * (2 * i + 1) ^ 2
    have hmn : m + d * (2 * i + 1) ^ 2 = n := Nat.sub_add_cancel hi_le
    have hm_leX : (m : ℝ) ≤ X := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n _
      linarith
    have hm_mod : m ≡ r [MOD t] := by
      have hdvd : t ∣ d * (2 * i + 1) ^ 2 := dvd_mul_of_dvd_left htd _
      have h1 : m + d * (2 * i + 1) ^ 2 ≡ m + 0 [MOD t] :=
        Nat.ModEq.add_left m (Nat.modEq_zero_iff_dvd.mpr hdvd)
      rw [hmn, add_zero] at h1
      exact h1.symm.trans hn_mod
    have hi_ltK : i < K := by
      have hi_sq : i ^ 2 ≤ n := by
        have h1 : i ^ 2 ≤ (2 * i + 1) ^ 2 := by nlinarith
        have h2 : (2 * i + 1) ^ 2 ≤ d * (2 * i + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd
        omega
      have hi_R : (i : ℝ) ^ 2 ≤ X := by
        have : ((i ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi_sq
        rw [Nat.cast_pow] at this
        linarith
      have hi_sqrt : (i : ℝ) ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg i)]
        exact Real.sqrt_le_sqrt hi_R
      have hi_fl : i ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor hi_sqrt
      dsimp [K]; omega
    exact Finset.mem_image.mpr ⟨(m, i), Finset.mem_product.mpr
      ⟨hS_odd_fin.mem_toFinset.mpr ⟨hm_leX, hm_mod, hi_odd⟩, Finset.mem_range.mpr hi_ltK⟩, hmn⟩
  have hcard_le : F_conv.card ≤ F_odd.card * K := by
    calc F_conv.card
        ≤ ((F_odd ×ˢ Finset.range K).image (fun p => p.1 + d * (2 * p.2 + 1) ^ 2)).card :=
          Finset.card_le_card hsub
      _ ≤ (F_odd ×ˢ Finset.range K).card := Finset.card_image_le
      _ = F_odd.card * K := by rw [Finset.card_product, Finset.card_range]
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt X := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt X := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hX
    have hfl : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
    dsimp [K]; push_cast; linarith
  rw [Set.ncard_eq_toFinset_card S_conv hS_conv_fin, Set.ncard_eq_toFinset_card S_odd hS_odd_fin]
  have hcardR : (F_conv.card : ℝ) ≤ (F_odd.card : ℝ) * (K : ℝ) := by exact_mod_cast hcard_le
  exact hcardR.trans (mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg _))

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma odd_nat_zmod2_eq_one {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma even_nat_zmod2_eq_zero {n : ℕ} (hn : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  exact zmod2_add_self _

private lemma odd_nat_iff_zmod2_eq_one {n : ℕ} : Odd n ↔ (n : ZMod 2) = 1 := by
  constructor
  · exact odd_nat_zmod2_eq_one
  · intro h1
    by_contra hnot
    have hev := Nat.not_odd_iff_even.mp hnot
    rw [even_nat_zmod2_eq_zero hev] at h1
    exact zero_ne_one h1

private lemma odd_int_iff_zmod2_eq_one {z : ℤ} : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro hz
    by_contra hnot
    rw [Int.not_odd_iff_even] at hnot
    obtain ⟨k, rfl⟩ := hnot
    have h0 : ((k + k : ℤ) : ZMod 2) = 0 := by
      push_cast
      exact zmod2_add_self _
    rw [hz] at h0
    exact one_ne_zero h0

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A := Finset.HasAntidiagonal.antidiagonal m
  let S_eq := A.filter (fun ab => ab.1 = ab.2)
  let S_lt := A.filter (fun ab => ab.1 < ab.2)
  let S_gt := A.filter (fun ab => ab.2 < ab.1)
  have hpart1 : A = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ab
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : ab.1 = ab.2
      · exact Or.inl ⟨h, heq⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_eq : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  change ∑ p ∈ A, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart1, Finset.sum_union hdisj_eq, Finset.sum_union hdisj_lt_gt]
  have hswap_sum : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hA, hgt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hgt⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro ab hab
      obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      refine ⟨Prod.swap ab, ?_, Prod.swap_swap ab⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro ab _
      exact mul_comm _ _
  rw [hswap_sum, zmod2_add_self, add_zero]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2]
    have hS_eq : S_eq = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hS_eq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hS_eq : S_eq = ∅ := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hS_eq, Finset.sum_empty]

private lemma coeff_pow_two_pow_zmod2 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (f ^ (2 ^ r)) =
      if 2 ^ r ∣ m then PowerSeries.coeff (m / 2 ^ r) f else 0 := by
  induction r with
  | zero =>
    intro m
    simp
  | succ r ih =>
    intro m
    have hpow : f ^ (2 ^ (r + 1)) = (f ^ (2 ^ r)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, coeff_sq_zmod2]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, ih (m / 2)]
      have hdvd_iff : (2 ^ r ∣ m / 2) ↔ (2 ^ (r + 1) ∣ m) := by
        obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), pow_succ']
        exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [hu]; ring⟩,
               fun ⟨u, hu⟩ => ⟨u, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩⟩
      by_cases hr : 2 ^ r ∣ m / 2
      · rw [if_pos hr, if_pos (hdvd_iff.mp hr), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ r), ← pow_succ]
      · rw [if_neg hr, if_neg (mt hdvd_iff.mpr hr)]
    · have hnr : ¬ (2 ^ (r + 1) ∣ m) := by
        intro hd
        apply h2
        rw [pow_succ'] at hd
        exact dvd_of_mul_right_dvd hd
      rw [if_neg h2, if_neg hnr]

private lemma coeff_X_mul_eq (g : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
  rw [PowerSeries.coeff_mul]
  rcases m with _ | m'
  · simp only [ite_true]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha0 : ab.1 = 0 := by omega
    rw [ha0, PowerSeries.coeff_zero_X, zero_mul]
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m' + 1),
        PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff p.2 g =
        PowerSeries.coeff 1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff m' g := by
      refine Finset.sum_eq_single (1, m') ?_ ?_
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_ne1 : ab.1 ≠ 1 := by
          intro h1
          apply hne
          ext <;> dsimp <;> omega
        rw [PowerSeries.coeff_X, if_neg ha_ne1, zero_mul]
      · intro hnot
        exfalso
        apply hnot
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
    rw [hsingle, PowerSeries.coeff_one_X, one_mul]

private lemma tri_iff_odd_sq {m' : ℕ} :
    (8 ∣ m' ∧ ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)) ↔ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := by
  constructor
  · rintro ⟨⟨q, rfl⟩, j, hj⟩
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)] at hj
    refine ⟨j, ?_⟩
    nlinarith
  · rintro ⟨j, hj⟩
    have hmul_even : Even (j * (j + 1)) := Nat.even_mul_succ_self j
    obtain ⟨q, hq⟩ := hmul_even
    have hm'_eq : m' = 8 * q := by nlinarith
    refine ⟨⟨q, hm'_eq⟩, j, ?_⟩
    rw [hm'_eq, Nat.mul_div_cancel_left q (by decide : 0 < 8)]
    omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_PartitionParity_subbarao_odd_R1.H1 := by
  intro hradu hjac hono hcheb r t ht
  -- Step 1: Canonical 6-rough factorization and seed extraction via H1
  obtain ⟨a₀, b₀, u, ht_eq, hu_cop⟩ := factor_two_three_coprime6 t ht
  have hu_pos : 0 < u := by
    by_contra hu0
    have hz : u = 0 := by omega
    rw [hz, mul_zero] at ht_eq; omega
  let A_exp : ℕ := max a₀ 3
  let B_exp : ℕ := max b₀ 1
  let M_mod : ℕ := 2 ^ A_exp * 3 ^ B_exp * u
  have hM_pos : 0 < M_mod := Nat.mul_pos (by positivity) hu_pos
  have ht_dvd_M : t ∣ M_mod := by
    rw [ht_eq]
    exact mul_dvd_mul
      (mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_left a₀ 3)) (Nat.pow_dvd_pow 3 (le_max_left b₀ 1)))
      dvd_rfl
  obtain ⟨n_seed, hn_seed_M, hn_seed_odd⟩ :=
    hradu A_exp B_exp u (r % M_mod) (le_max_right a₀ 3) (le_max_right b₀ 1) hu_cop
      (Nat.mod_lt r hM_pos)
  let r₀ : ℕ := r % t
  have hr₀_lt : r₀ < t := Nat.mod_lt r ht
  have hr₀_mod : r₀ ≡ r [MOD t] := Nat.mod_modEq r t
  have hex_seed_r0 : ∃ n : ℕ, n ≡ r₀ [MOD t] ∧ Odd (Nat.partitionNumber n) := by
    have h1 : n_seed ≡ r [MOD t] :=
      (hn_seed_M.of_dvd ht_dvd_M).trans ((Nat.mod_modEq r M_mod).of_dvd ht_dvd_M)
    exact ⟨n_seed, h1.trans hr₀_mod.symm, hn_seed_odd⟩
  -- Step 2: Ono-Ahlgren cusp-form convolution engine
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  have hdelta_coeff : ∀ m : ℕ,
      PowerSeries.coeff m delta = if ∃ j : ℕ, m = (2 * j + 1) ^ 2 then 1 else 0 := by
    intro m
    dsimp [delta]
    rw [coeff_X_mul_eq]
    rcases m with _ | m'
    · simp only [ite_true]
      have hno : ¬ ∃ j : ℕ, 0 = (2 * j + 1) ^ 2 := by
        rintro ⟨j, hj⟩; have : 0 < (2 * j + 1) ^ 2 := by positivity
        omega
      rw [if_neg hno]
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h24 : pent ^ 24 = (pent ^ 3) ^ (2 ^ 3) := by ring
      rw [h24, coeff_pow_two_pow_zmod2 (pent ^ 3) 3 m']
      norm_num only
      by_cases h8 : 8 ∣ m'
      · rw [if_pos h8, hjac (m' / 8)]
        by_cases hj : ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)
        · rw [if_pos hj, if_pos (tri_iff_odd_sq.mp ⟨h8, hj⟩)]
        · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => hj (tri_iff_odd_sq.mpr h).2
          rw [if_neg hj, if_neg hno]
      · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => h8 (tri_iff_odd_sq.mpr h).1
        rw [if_neg h8, if_neg hno]
  obtain ⟨K, L, k, F, b, hL, hqexp, hprod_eq, hnonlac⟩ := hono r₀ t ht hr₀_lt
  let dK : ℕ := 2 ^ K
  have hdK_pos : 0 < dK := pow_pos (by decide) K
  let d : ℕ := t * dK
  have hd_pos : 0 < d := Nat.mul_pos ht hdK_pos
  have htd : t ∣ d := dvd_mul_right t dK
  let P_ser : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if m % (24 * t) = 24 * r₀ then
      (Nat.partitionNumber (r₀ + t * (m / (24 * t))) : ZMod 2)
    else 0
  let D_ser : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun m => if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K)
  have hD_coeff : ∀ m₂ : ℕ,
      PowerSeries.coeff m₂ D_ser = if ∃ i : ℕ, m₂ = 24 * d * (2 * i + 1) ^ 2 then 1 else 0 := by
    intro m₂
    dsimp [D_ser]
    rw [coeff_pow_two_pow_zmod2]
    change (if dK ∣ m₂ then _ else 0) = _
    by_cases hd_m : dK ∣ m₂
    · rw [if_pos hd_m, PowerSeries.coeff_mk]
      by_cases h24t : 24 * t ∣ m₂ / dK
      · rw [if_pos h24t, hdelta_coeff]
        obtain ⟨q₁, hq₁⟩ := hd_m
        rw [hq₁, Nat.mul_div_cancel_left q₁ hdK_pos] at h24t ⊢
        obtain ⟨q₂, hq₂⟩ := h24t
        rw [hq₂, Nat.mul_div_cancel_left q₂ (by omega : 0 < 24 * t)]
        have hiff : (∃ i : ℕ, q₂ = (2 * i + 1) ^ 2) ↔
            (∃ i : ℕ, dK * (24 * t * q₂) = 24 * d * (2 * i + 1) ^ 2) := by
          refine exists_congr fun i => ?_
          constructor
          · intro h; dsimp [d]; rw [h]; ring
          · intro h
            exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24 * d) (by dsimp [d] at h ⊢; linarith)
        by_cases hex : ∃ i : ℕ, q₂ = (2 * i + 1) ^ 2
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (mt hiff.mpr hex)]
      · have hno : ¬ ∃ i : ℕ, m₂ = 24 * d * (2 * i + 1) ^ 2 := by
          rintro ⟨i, rfl⟩
          apply h24t
          have heq : 24 * d * (2 * i + 1) ^ 2 / dK = 24 * t * (2 * i + 1) ^ 2 := by
            dsimp [d]
            rw [show 24 * (t * dK) * (2 * i + 1) ^ 2 = dK * (24 * t * (2 * i + 1) ^ 2) by ring,
                Nat.mul_div_cancel_left _ hdK_pos]
          rw [heq]; exact dvd_mul_right _ _
        rw [if_neg h24t, if_neg hno]
    · have hno : ¬ ∃ i : ℕ, m₂ = 24 * d * (2 * i + 1) ^ 2 := by
        rintro ⟨i, rfl⟩
        exact hd_m ⟨24 * t * (2 * i + 1) ^ 2, by dsimp [d]; ring⟩
      rw [if_neg hd_m, if_neg hno]
  have hb_conv_iff : ∀ n : ℕ, 1 ≤ n → n ≡ r₀ [MOD t] →
      (Odd (b (24 * n - 1)) ↔
        Odd (∑ i ∈ (Finset.range (n + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n),
          Nat.partitionNumber (n - d * (2 * i + 1) ^ 2))) := by
    intro n hn1 hn_mod
    have hb_eq := hprod_eq (24 * n) (by omega)
    change (b (24 * n - 1) : ZMod 2) = PowerSeries.coeff (24 * n) (P_ser * D_ser) at hb_eq
    rw [PowerSeries.coeff_mul] at hb_eq
    let Jset := (Finset.range (n + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n)
    let phi (i : ℕ) : ℕ × ℕ :=
      (24 * (n - d * (2 * i + 1) ^ 2), 24 * d * (2 * i + 1) ^ 2)
    have hphi_sum : ∀ i : ℕ, d * (2 * i + 1) ^ 2 ≤ n → (phi i).1 + (phi i).2 = 24 * n := by
      intro i hle; dsimp [phi]; rw [mul_assoc 24 d, ← Nat.mul_add, Nat.sub_add_cancel hle]
    have hsum_eq : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (24 * n),
        PowerSeries.coeff ab.1 P_ser * PowerSeries.coeff ab.2 D_ser =
        ∑ i ∈ Jset, (Nat.partitionNumber (n - d * (2 * i + 1) ^ 2) : ZMod 2) := by
      have hsub : Jset.image phi ⊆ Finset.HasAntidiagonal.antidiagonal (24 * n) := by
        intro ab hab
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hab
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (hphi_sum i (Finset.mem_filter.mp hi).2)
      have hzero_out : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal (24 * n), ab ∉ Jset.image phi →
          PowerSeries.coeff ab.1 P_ser * PowerSeries.coeff ab.2 D_ser = 0 := by
        intro ab hab hnot
        have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hD_coeff ab.2]
        by_cases hex2 : ∃ i : ℕ, ab.2 = 24 * d * (2 * i + 1) ^ 2
        · rw [if_pos hex2, mul_one]
          obtain ⟨i, hi_eq⟩ := hex2
          have hle_n : d * (2 * i + 1) ^ 2 ≤ n := by
            have hi_eq' : ab.2 = 24 * (d * (2 * i + 1) ^ 2) := by rw [hi_eq, mul_assoc]
            omega
          exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle_n⟩, ?_⟩
          · have h1sq : i ≤ (2 * i + 1) ^ 2 := by nlinarith
            have hd_sq : (2 * i + 1) ^ 2 ≤ d * (2 * i + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd_pos
            omega
          · have hp := hphi_sum i hle_n
            change ab.2 = (phi i).2 at hi_eq
            ext
            · omega
            · exact hi_eq.symm
        · rw [if_neg hex2, mul_zero]
      rw [← Finset.sum_subset hsub hzero_out]
      have hinj : Set.InjOn phi (Jset : Set ℕ) := by
        intro i₁ _ i₂ _ heq
        have h2eq : 24 * d * (2 * i₁ + 1) ^ 2 = 24 * d * (2 * i₂ + 1) ^ 2 := congrArg Prod.snd heq
        have hsq_eq : (2 * i₁ + 1) ^ 2 = (2 * i₂ + 1) ^ 2 :=
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24 * d) h2eq
        nlinarith
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle_n : d * (2 * i + 1) ^ 2 ≤ n := (Finset.mem_filter.mp hi).2
      rw [hD_coeff, if_pos ⟨i, rfl⟩, mul_one]
      dsimp [P_ser, phi]; rw [PowerSeries.coeff_mk]
      set s := n - d * (2 * i + 1) ^ 2
      have hs_mod : s % t = r₀ := by
        have hdvd_shift : t ∣ d * (2 * i + 1) ^ 2 := dvd_mul_of_dvd_left htd _
        have hadd_mod : s + d * (2 * i + 1) ^ 2 ≡ s + 0 [MOD t] :=
          Nat.ModEq.add_left s (Nat.modEq_zero_iff_dvd.mpr hdvd_shift)
        rw [Nat.sub_add_cancel hle_n, add_zero] at hadd_mod
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] using hadd_mod.symm.trans hn_mod
      have hs_decomp : s = r₀ + t * (s / t) := by
        have hdiv := Nat.div_add_mod s t
        rw [hs_mod] at hdiv; linarith
      have h24s_mod : (24 * s) % (24 * t) = 24 * r₀ := by
        rw [hs_decomp, show 24 * (r₀ + t * (s / t)) = 24 * r₀ + (24 * t) * (s / t) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h24s_div : (24 * s) / (24 * t) = s / t :=
        Nat.mul_div_mul_left s t (by decide : 0 < 24)
      rw [if_pos h24s_mod, h24s_div, ← hs_decomp]
    rw [odd_int_iff_zmod2_eq_one, odd_nat_iff_zmod2_eq_one, hb_eq, hsum_eq, Nat.cast_sum]
  have hodd_b_support : ∀ m : ℕ, 1 ≤ m → Odd (b m) →
      24 ∣ m + 1 ∧ 1 ≤ (m + 1) / 24 ∧ ((m + 1) / 24) ≡ r₀ [MOD t] := by
    intro m _ hm_odd
    have hb_eq := hprod_eq (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hb_eq
    have hb1 : (b m : ZMod 2) ≠ 0 := by
      rw [odd_int_iff_zmod2_eq_one.mp hm_odd]; decide
    rw [hb_eq, PowerSeries.coeff_mul] at hb1
    obtain ⟨ab, hab_mem, hab_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb1
    have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab_mem
    have hP_nz := left_ne_zero_of_mul hab_nz
    have hD_nz := right_ne_zero_of_mul hab_nz
    rw [PowerSeries.coeff_mk] at hP_nz
    rw [hD_coeff] at hD_nz
    by_cases hmod1 : ab.1 % (24 * t) = 24 * r₀
    · by_cases hex2 : ∃ i : ℕ, ab.2 = 24 * d * (2 * i + 1) ^ 2
      · obtain ⟨i, hi_eq⟩ := hex2
        have hab1_eq : ab.1 = 24 * (r₀ + t * (ab.1 / (24 * t))) := by
          have hdiv := Nat.div_add_mod ab.1 (24 * t)
          rw [hmod1] at hdiv; linarith
        let n_val : ℕ := r₀ + t * (ab.1 / (24 * t)) + d * (2 * i + 1) ^ 2
        have hm1_eq : m + 1 = 24 * n_val := by
          dsimp [n_val]
          have hi_eq' : ab.2 = 24 * (d * (2 * i + 1) ^ 2) := by rw [hi_eq, mul_assoc]
          omega
        have hn_pos : 1 ≤ n_val := by
          dsimp [n_val]
          have h1sq : 1 ≤ (2 * i + 1) ^ 2 := Nat.one_le_pow 2 (2 * i + 1) (by omega)
          have : 1 ≤ d * (2 * i + 1) ^ 2 := Nat.mul_pos hd_pos h1sq
          omega
        have hdiv24 : (m + 1) / 24 = n_val := by
          rw [hm1_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 24)]
        refine ⟨⟨n_val, hm1_eq⟩, by omega, ?_⟩
        rw [hdiv24]; dsimp [n_val]
        have hdvd_rhs : t ∣ t * (ab.1 / (24 * t)) + d * (2 * i + 1) ^ 2 :=
          dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left htd _)
        simpa [add_assoc] using Nat.ModEq.add_left r₀ (Nat.modEq_zero_iff_dvd.mpr hdvd_rhs)
      · rw [if_neg hex2] at hD_nz; exact absurd rfl hD_nz
    · rw [if_neg hmod1] at hP_nz; exact absurd rfl hP_nz
  -- Step 3: Seeded nonvanishing at n_min + d
  let n_min : ℕ := Nat.find hex_seed_r0
  obtain ⟨hn_min_mod, hn_min_odd⟩ := Nat.find_spec hex_seed_r0
  let n₁ : ℕ := n_min + d
  have hn₁_pos : 1 ≤ n₁ := by omega
  have hn₁_mod : n₁ ≡ r₀ [MOD t] := by
    dsimp [n₁]
    simpa using hn_min_mod.add (Nat.modEq_zero_iff_dvd.mpr htd)
  have hn₁_conv_odd : Odd (∑ i ∈ (Finset.range (n₁ + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n₁),
      Nat.partitionNumber (n₁ - d * (2 * i + 1) ^ 2)) := by
    rw [odd_nat_iff_zmod2_eq_one, Nat.cast_sum]
    have h0_mem : 0 ∈ (Finset.range (n₁ + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n₁) := by
      simp [n₁]
    rw [Finset.sum_eq_single 0]
    · simp only [mul_zero, zero_add, one_pow, mul_one]
      rw [show n₁ - d = n_min by dsimp [n₁]; omega]
      exact odd_nat_zmod2_eq_one hn_min_odd
    · intro i hi hi_ne0
      have hi_le : d * (2 * i + 1) ^ 2 ≤ n₁ := (Finset.mem_filter.mp hi).2
      have hsq_gt : 1 < (2 * i + 1) ^ 2 := by
        have h1i : 1 ≤ i := by omega
        nlinarith
      have hmul_gt : d < d * (2 * i + 1) ^ 2 := by nlinarith
      let y : ℕ := n₁ - d * (2 * i + 1) ^ 2
      have hy_lt : y < n_min := by dsimp [y, n₁]; omega
      have hy_mod : y ≡ r₀ [MOD t] := by
        have hdvd_i : t ∣ d * (2 * i + 1) ^ 2 := dvd_mul_of_dvd_left htd _
        have hadd_mod : y + d * (2 * i + 1) ^ 2 ≡ y + 0 [MOD t] :=
          Nat.ModEq.add_left y (Nat.modEq_zero_iff_dvd.mpr hdvd_i)
        rw [Nat.sub_add_cancel hi_le, add_zero] at hadd_mod
        exact hadd_mod.symm.trans hn₁_mod
      have hy_not_odd : ¬ Odd (Nat.partitionNumber y) := fun ho =>
        Nat.find_min hex_seed_r0 hy_lt ⟨hy_mod, ho⟩
      exact even_nat_zmod2_eq_zero (Nat.not_odd_iff_even.mp hy_not_odd)
    · intro hnot; exact absurd h0_mem hnot
  have hb_n1_odd : Odd (b (24 * n₁ - 1)) :=
    (hb_conv_iff n₁ hn₁_pos hn₁_mod).mpr hn₁_conv_odd
  -- Step 4: Prime-multiple lower bound + Cauchy shift sqrt(X) transfer -> IsBigO
  obtain ⟨r₁, c₀, hr₁_ge1, hc₀_pos, hevY⟩ :=
    hcheb L hL k F b hqexp (hnonlac ⟨24 * n₁ - 1, by omega, hb_n1_odd⟩)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hevY
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast (by omega : 0 < r₁)
  have hr₁_one : (1 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr₁_ge1
  let c : ℝ := c₀ / (r₁ : ℝ)
  have hc_pos : 0 < c := div_pos hc₀_pos hr₁_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / c, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (2 * (r₁ : ℝ)) ((r₁ : ℝ) * max Y₀ 2), fun X hX => ?_⟩
  have hX_ge2r1 : 2 * (r₁ : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hX_geY0 : (r₁ : ℝ) * max Y₀ 2 ≤ X := le_trans (le_max_right _ _) hX
  have hX_ge2 : 2 ≤ X := by nlinarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  let Y : ℝ := X / (r₁ : ℝ)
  have hY_ge_max : max Y₀ 2 ≤ Y := by
    dsimp [Y]; rwa [le_div_iff₀ hr₁_pos, mul_comm]
  have hY_ge_Y₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) hY_ge_max
  have hY_ge2 : 2 ≤ Y := le_trans (le_max_right _ _) hY_ge_max
  have hY_le_X : Y ≤ X := div_le_self (by linarith) hr₁_one
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have hlog_le : Real.log Y ≤ Real.log X := Real.log_le_log (by linarith) hY_le_X
  have hprime_lb := hY₀ Y hY_ge_Y₀
  set S_p : Set ℕ := {p : ℕ | (p : ℝ) ≤ Y ∧ Nat.Prime p ∧ Odd (b (r₁ * p))}
  set S_c : Set ℕ := {n : ℕ | (n : ℝ) ≤ X ∧ n ≡ r [MOD t] ∧
    Odd (∑ i ∈ (Finset.range (n + 1)).filter (fun i => d * (2 * i + 1) ^ 2 ≤ n),
      Nat.partitionNumber (n - d * (2 * i + 1) ^ 2))}
  have hS_p_fin : S_p.Finite := (Set.finite_Iic ⌊Y⌋₊).subset fun p hp => Nat.le_floor hp.1
  have hS_c_fin : S_c.Finite := (Set.finite_Iic ⌊X⌋₊).subset fun n hn => Nat.le_floor hn.1
  let F_p : Finset ℕ := hS_p_fin.toFinset
  let F_c : Finset ℕ := hS_c_fin.toFinset
  let psi (p : ℕ) : ℕ := (r₁ * p + 1) / 24
  have hpsi_maps : F_p.image psi ⊆ F_c := by
    intro n hn
    obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hp_leY, hp_prime, hp_odd⟩ := hS_p_fin.mem_toFinset.mp hp_mem
    have hr1p_ge1 : 1 ≤ r₁ * p := Nat.mul_pos hr₁_ge1 hp_prime.pos
    obtain ⟨hdvd24, hpsi_ge1, hpsi_mod_r0⟩ := hodd_b_support (r₁ * p) hr1p_ge1 hp_odd
    have h24_psi : 24 * psi p = r₁ * p + 1 := Nat.mul_div_cancel' hdvd24
    have hpsi_leX : (psi p : ℝ) ≤ X := by
      have hr1p_leX : (r₁ : ℝ) * (p : ℝ) ≤ X := by
        have := (le_div_iff₀ hr₁_pos).mp hp_leY; linarith
      have h24_R : 24 * (psi p : ℝ) = (r₁ : ℝ) * (p : ℝ) + 1 := by exact_mod_cast h24_psi
      linarith
    have hb_at_psi : Odd (b (24 * psi p - 1)) := by
      rw [h24_psi, Nat.add_sub_cancel]; exact hp_odd
    exact hS_c_fin.mem_toFinset.mpr
      ⟨hpsi_leX, hpsi_mod_r0.trans hr₀_mod, (hb_conv_iff (psi p) hpsi_ge1 hpsi_mod_r0).mp hb_at_psi⟩
  have hpsi_inj : Set.InjOn psi (F_p : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, hp₁_prime, hp₁_odd⟩ := hS_p_fin.mem_toFinset.mp hp₁
    obtain ⟨_, hp₂_prime, hp₂_odd⟩ := hS_p_fin.mem_toFinset.mp hp₂
    obtain ⟨hdvd1, _, _⟩ := hodd_b_support (r₁ * p₁) (Nat.mul_pos hr₁_ge1 hp₁_prime.pos) hp₁_odd
    obtain ⟨hdvd2, _, _⟩ := hodd_b_support (r₁ * p₂) (Nat.mul_pos hr₁_ge1 hp₂_prime.pos) hp₂_odd
    have h1 := Nat.mul_div_cancel' hdvd1
    have h2 := Nat.mul_div_cancel' hdvd2
    change 24 * psi p₁ = r₁ * p₁ + 1 at h1
    change 24 * psi p₂ = r₁ * p₂ + 1 at h2
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r₁) (by omega)
  have hncard_le : (S_p.ncard : ℝ) ≤ (S_c.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card S_p hS_p_fin, Set.ncard_eq_toFinset_card S_c hS_c_fin]
    exact_mod_cast (show F_p.card ≤ F_c.card from
      (Finset.card_image_of_injOn hpsi_inj).symm ▸ Finset.card_le_card hpsi_maps)
  have hconv_lb : c * X / Real.log X ≤ (S_c.ncard : ℝ) := by
    have hnum_eq : c * X = c₀ * Y := by dsimp [c, Y]; ring
    have hlog_step : c * X / Real.log X ≤ c₀ * Y / Real.log Y := by
      rw [hnum_eq]
      exact div_le_div_of_nonneg_left (by positivity) hlogY_pos hlog_le
    exact hlog_step.trans (hprime_lb.trans hncard_le)
  have htrans : c * X / Real.log X ≤
      ({m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}.ncard : ℝ) *
        (2 * Real.sqrt X) :=
    hconv_lb.trans (thetaConv_card_le_odd_mul_sqrt r t d hd_pos htd X hX_ge1)
  have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hsqrtX_pos.le hlogX_pos.le),
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hmul : (c * (2 * Real.sqrt X)) * (Real.sqrt X / Real.log X) ≤
      (c * (2 * Real.sqrt X)) * ((2 / c) *
        ({m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}.ncard : ℝ)) := by
    have hL : (c * (2 * Real.sqrt X)) * (Real.sqrt X / Real.log X) = 2 * (c * X / Real.log X) := by
      have : (c * (2 * Real.sqrt X)) * (Real.sqrt X / Real.log X) =
          2 * (c * (Real.sqrt X * Real.sqrt X) / Real.log X) := by ring
      rw [this, hsq]
    have hR : (c * (2 * Real.sqrt X)) * ((2 / c) *
        ({m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}.ncard : ℝ)) =
        2 * (({m : ℕ | (m : ℝ) ≤ X ∧ m ≡ r [MOD t] ∧ Odd (Nat.partitionNumber m)}.ncard : ℝ) *
          (2 * Real.sqrt X)) := by
      field_simp [hc_pos.ne']
    rw [hL, hR]
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

end OMA.R_PartitionParity_subbarao_odd_R1_H1_R1

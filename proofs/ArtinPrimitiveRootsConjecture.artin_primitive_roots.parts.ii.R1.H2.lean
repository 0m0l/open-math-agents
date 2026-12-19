import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1
import Mathlib

/-!
# Brun–Titchmarsh for prime moduli

The sieve uses squarefree divisors at most `R) coprime to the modulus. Möbius inversion
gives weights whose reciprocal-lcm quadratic form is the reciprocal of the sum of
`1 / φ(d)`. Bounding the absolute value of each weight by `R` gives a counting error
at most `R ^ 4`.
-/

namespace OMA.ArtinH2

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

noncomputable section

private def sieveIndices (q R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter fun d => Squarefree d ∧ d.Coprime q

private lemma mem_sieveIndices {q R d : ℕ} :
    d ∈ sieveIndices q R ↔ 1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ d.Coprime q := by
  simp [sieveIndices, and_assoc]

private lemma sieveIndices_dvd {q R d r : ℕ} (hr : r ∈ sieveIndices q R) (hd : d ∣ r) :
    d ∈ sieveIndices q R := by
  obtain ⟨hr₁, hrR, hrs, hrq⟩ := mem_sieveIndices.mp hr
  exact mem_sieveIndices.mpr ⟨Nat.pos_of_dvd_of_pos hd hr₁,
    (Nat.le_of_dvd hr₁ hd).trans hrR, hrs.squarefree_of_dvd hd, hrq.coprime_dvd_left hd⟩

private def mobius (n : ℕ) : ℝ := (μ n : ℝ)

private lemma abs_mobius_le_one (n : ℕ) : |mobius n| ≤ 1 := by
  unfold mobius
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma abs_mobius_of_squarefree {n : ℕ} (hn : Squarefree n) : |mobius n| = 1 := by
  unfold mobius
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hn

private lemma mobius_sq_of_squarefree {n : ℕ} (hn : Squarefree n) : mobius n ^ 2 = 1 := by
  unfold mobius
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn

private lemma sum_mobius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, mobius d = if n = 1 then 1 else 0 := by
  simp only [mobius, ← ArithmeticFunction.intCoe_apply, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Möbius inversion for sums over multiples in a divisor-closed finite set. -/
private lemma mobius_interval {D : Finset ℕ}
    (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D) {r : ℕ} (hr : r ∈ D) (hr₀ : 0 < r) (l : ℕ) :
    ∑ d ∈ D, (if l ∣ d ∧ d ∣ r then mobius (r / d) else 0) = if l = r then 1 else 0 := by
  by_cases hl : l ∣ r
  · have hl₀ := Nat.pos_of_dvd_of_pos hl hr₀
    have hrl₀ : r / l ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hr₀ hl) hl₀).ne'
    rw [← Finset.sum_filter]
    calc
      ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), mobius (r / d) =
          ∑ k ∈ (r / l).divisors, mobius ((r / l) / k) := by
        refine Finset.sum_bij' (fun d _ => d / l) (fun k _ => l * k) ?_ ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hld, hdr⟩ := (mem_filter.mp hd).2
          exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hl).mpr (by
            rwa [mul_comm, Nat.div_mul_cancel hld]), hrl₀⟩
        · intro k hk
          have hkr := (Nat.dvd_div_iff_mul_dvd hl).mp (Nat.dvd_of_mem_divisors hk)
          exact mem_filter.mpr ⟨hD r hr _ hkr, dvd_mul_right _ _, hkr⟩
        · intro d hd
          rw [mul_comm, Nat.div_mul_cancel (mem_filter.mp hd).2.1]
        · intro k _
          exact Nat.mul_div_cancel_left k hl₀
        · intro d hd
          rw [Nat.div_div_eq_div_mul, mul_comm l, Nat.div_mul_cancel (mem_filter.mp hd).2.1]
      _ = if r / l = 1 then 1 else 0 := by
        rw [Nat.sum_div_divisors, sum_mobius_divisors]
      _ = if l = r then 1 else 0 := by
        congr 1
        apply propext
        constructor
        · intro h
          simpa [h] using Nat.div_mul_cancel hl
        · rintro rfl
          exact Nat.div_self hr₀
  · have h' : l ≠ r := fun h => hl (h ▸ dvd_rfl)
    rw [if_neg h']
    exact Finset.sum_eq_zero fun d _ => if_neg (fun h => hl (h.1.trans h.2))

private lemma sum_mobius_weights {D : Finset ℕ} (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D)
    (hpos : ∀ r ∈ D, 0 < r) (y : ℕ → ℝ) {l : ℕ} (hl : l ∈ D) :
    ∑ d ∈ D, (if l ∣ d then ∑ r ∈ D, (if d ∣ r then mobius (r / d) * y r else 0) else 0) = y l := by
  calc
    _ = ∑ r ∈ D, ∑ d ∈ D, (if l ∣ d ∧ d ∣ r then mobius (r / d) else 0) * y r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hld : l ∣ d
      · simp only [hld, if_true, true_and]
        apply Finset.sum_congr rfl
        intro r _
        split_ifs <;> simp
      · simp [hld]
    _ = y l := by
      simp_rw [← Finset.sum_mul]
      calc
        _ = ∑ r ∈ D, (if l = r then 1 else 0) * y r :=
          Finset.sum_congr rfl fun r hr => by rw [mobius_interval hD hr (hpos r hr)]
        _ = y l := by simp [ite_mul, hl]

/-- The reciprocal-lcm quadratic form diagonalizes by the totient divisor sum. -/
private lemma sieve_diagonal {D : Finset ℕ} (hD : ∀ r ∈ D, ∀ d, d ∣ r → d ∈ D)
    (hpos : ∀ r ∈ D, 0 < r) (v : ℕ → ℝ) :
    ∑ d ∈ D, ∑ e ∈ D, ((d : ℝ) * v d) * ((e : ℝ) * v e) / (d.lcm e : ℝ) =
      ∑ l ∈ D, (l.totient : ℝ) * (∑ d ∈ D, if l ∣ d then v d else 0) ^ 2 := by
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D,
        if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * v d * v e else 0 := by
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
      have hg : (d.gcd e).divisors = D.filter (fun l => l ∣ d ∧ l ∣ e) := by
        ext l
        rw [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        exact ⟨fun h => ⟨hD d hd l h.1.1, h.1⟩,
          fun h => ⟨h.2, (Nat.gcd_pos_of_pos_left e (hpos d hd)).ne'⟩⟩
      have hs : ∑ l ∈ (d.gcd e).divisors, (l.totient : ℝ) = (d.gcd e : ℝ) := by
        exact_mod_cast Nat.sum_totient (d.gcd e)
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← hg, hs]
      have hl : 0 < (d.lcm e : ℝ) := by exact_mod_cast Nat.lcm_pos (hpos d hd) (hpos e he)
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.gcd_mul_lcm d e)
      push_cast at h
      apply (div_eq_iff hl.ne').mpr
      linear_combination -(v d * v e) * h
    _ = ∑ l ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        if l ∣ d ∧ l ∣ e then (l.totient : ℝ) * v d * v e else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hd : l ∣ d <;> by_cases he : l ∣ e <;> simp [hd, he, mul_assoc, mul_comm (v d)]

private def sieveSum (q R : ℕ) : ℝ :=
  ∑ r ∈ sieveIndices q R, (r.totient : ℝ)⁻¹

private lemma sieveSum_pos (q : ℕ) {R : ℕ} (hR : 1 ≤ R) : 0 < sieveSum q R := by
  apply Finset.sum_pos
  · intro r hr
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (mem_sieveIndices.mp hr).1)
  · exact ⟨1, mem_sieveIndices.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left _⟩⟩

private lemma sum_sieve_square (A D : Finset ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((A.filter fun n => d.lcm e ∣ n).card : ℝ) := by
  calc
    _ = ∑ n ∈ A, ∑ d ∈ D, ∑ e ∈ D,
          if d.lcm e ∣ n then w d * w e else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul, Nat.lcm_dvd_iff]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [hd, he, mul_comm (w e)]
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ A,
          if d.lcm e ∣ n then w d * w e else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_boole, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp

/-- A square majorant with divisor weights bounded in absolute value by the divisor. -/
private lemma selberg_bound (q R : ℕ) (hR : 1 ≤ R) (A : Finset ℕ) (X : ℝ)
    (hcount : ∀ m : ℕ, 0 < m → m.Coprime q →
      |((A.filter fun n => m ∣ n).card : ℝ) - X / m| ≤ 1) :
    ((A.filter fun p => p.Prime ∧ R < p).card : ℝ) ≤ X / sieveSum q R + (R : ℝ) ^ 4 := by
  let D := sieveIndices q R
  let G := sieveSum q R
  have hD (r : ℕ) (hr : r ∈ D) (d : ℕ) (hd : d ∣ r) : d ∈ D := sieveIndices_dvd hr hd
  have hpos (r : ℕ) (hr : r ∈ D) : 0 < r := (mem_sieveIndices.mp hr).1
  have hG : 0 < G := sieveSum_pos q hR
  have hφ (r : ℕ) (hr : r ∈ D) : 0 < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (hpos r hr)
  let y (r : ℕ) : ℝ := mobius r * (r.totient : ℝ)⁻¹ / G
  let v (d : ℕ) : ℝ := ∑ r ∈ D, if d ∣ r then mobius (r / d) * y r else 0
  let w (d : ℕ) : ℝ := d * v d
  have hw1 : w 1 = 1 := by
    simp only [w, v, Nat.cast_one, one_mul, one_dvd, if_true, Nat.div_one, y]
    calc
      _ = ∑ r ∈ D, (r.totient : ℝ)⁻¹ / G := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [← mul_div_assoc, ← mul_assoc, ← sq, mobius_sq_of_squarefree (mem_sieveIndices.mp hr).2.2.1,
          one_mul]
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hG.ne'
  have hw (d : ℕ) (hd : d ∈ D) : |w d| ≤ R := by
    have hv : |v d| ≤ 1 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ r ∈ D, (r.totient : ℝ)⁻¹ / G := by
          refine Finset.sum_le_sum fun r hr => ?_
          split_ifs
          · have hnonneg : 0 ≤ (r.totient : ℝ)⁻¹ / G := by positivity
            rw [abs_mul, show |y r| = (r.totient : ℝ)⁻¹ / G by
              simp [y, abs_div, abs_mul, abs_mobius_of_squarefree (mem_sieveIndices.mp hr).2.2.1,
                abs_of_pos hG, abs_of_pos (inv_pos.mpr (hφ r hr))]]
            exact mul_le_of_le_one_left hnonneg (abs_mobius_le_one (r / d))
          · simp only [abs_zero]
            positivity
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hG.ne'
    change |(d : ℝ) * v d| ≤ R
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg d) hv).trans
      (Nat.cast_le.mpr (mem_sieveIndices.mp hd).2.1)
  have hmajorant : ((A.filter fun p => p.Prime ∧ R < p).card : ℝ) ≤
      ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then w d else 0) ^ 2 := by
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hp
    · have honly (d : ℕ) (hd : d ∈ D) : d ∣ p ↔ d = 1 := by
        refine ⟨fun h => ?_, fun h => h ▸ one_dvd p⟩
        rcases hp.1.eq_one_or_self_of_dvd d h with h | h
        · exact h
        · have := (mem_sieveIndices.mp hd).2.1
          omega
      have hone : 1 ∈ D := mem_sieveIndices.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left _⟩
      have hsum : ∑ d ∈ D, (if d ∣ p then w d else 0) = 1 := by
        calc
          _ = ∑ d ∈ D, (if d = 1 then w d else 0) :=
            Finset.sum_congr rfl fun d hd => by simp only [honly d hd]
          _ = 1 := by rw [Finset.sum_ite_eq', if_pos hone, hw1]
      rw [hsum, one_pow]
    · exact sq_nonneg _
  have hmain : ∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ) = 1 / G := by
    rw [show (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) =
        ∑ l ∈ D, (l.totient : ℝ) * (∑ d ∈ D, if l ∣ d then v d else 0) ^ 2 from
          sieve_diagonal hD hpos v]
    calc
      _ = ∑ r ∈ D, (r.totient : ℝ)⁻¹ / G ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [show (∑ d ∈ D, if r ∣ d then v d else 0) = y r from sum_mobius_weights hD hpos y hr]
        simp only [y, div_pow, mul_pow, mobius_sq_of_squarefree (mem_sieveIndices.mp hr).2.2.1,
          one_mul]
        field_simp [(hφ r hr).ne', hG.ne']
      _ = 1 / G := by
        rw [← Finset.sum_div]
        change G / G ^ 2 = 1 / G
        field_simp [hG.ne']
  have herror (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      w d * w e * ((A.filter fun n => d.lcm e ∣ n).card : ℝ) ≤
        X * (w d * w e / (d.lcm e : ℝ)) + (R : ℝ) ^ 2 := by
    have hcop := (Nat.Coprime.mul_left (mem_sieveIndices.mp hd).2.2.2
      (mem_sieveIndices.mp he).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have h := hcount (d.lcm e) (Nat.lcm_pos (hpos d hd) (hpos e he)) hcop
    let error := ((A.filter fun n => d.lcm e ∣ n).card : ℝ) - X / (d.lcm e : ℝ)
    have herr : |w d * w e * error| ≤ (R : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, pow_two]
      calc
        _ ≤ (|w d| * |w e|) * 1 := mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) (Nat.cast_nonneg _)
    calc
      _ = X * (w d * w e / (d.lcm e : ℝ)) + w d * w e * error := by dsimp [error]; ring
      _ ≤ _ := add_le_add_right ((le_abs_self _).trans herr) _
  have hcard : (D.card : ℝ) ≤ R := by
    have hsub : D ⊆ Icc 1 R := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  refine hmajorant.trans ?_
  rw [sum_sieve_square]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (X * (w d * w e / (d.lcm e : ℝ)) + (R : ℝ) ^ 2) :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => herror d hd e he
    _ = X / G + (D.card : ℝ) ^ 2 * (R : ℝ) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmain]
      ring
    _ ≤ _ := by
      change X / G + (D.card : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ X / G + (R : ℝ) ^ (2 + 2)
      rw [pow_add]
      gcongr

/-- In a half-open interval starting at zero, a residue class has counting error at most one. -/
private lemma abs_count_modEq_sub (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (· ≡ a [MOD m])).card : ℝ) - (N : ℝ) / m| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hm a, Nat.cast_add]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hremainder : (N : ℝ) / m = ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) / m := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod N m)
    push_cast at h
    apply (div_eq_iff hm'.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm ((N / m : ℕ) : ℝ)]
    exact h.symm
  have hnonneg : 0 ≤ ((N % m : ℕ) : ℝ) / m := by positivity
  have hlt : ((N % m : ℕ) : ℝ) / m < 1 := by
    rw [div_lt_iff₀ hm', one_mul]
    exact_mod_cast Nat.mod_lt N hm
  rw [hremainder, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

private lemma ap_divisibility_count (q N m : ℕ) (hq : 0 < q) (hm : 0 < m) (hc : m.Coprime q) :
    |((((range N).filter (· ≡ 1 [MOD q])).filter (fun n => m ∣ n)).card : ℝ) -
      (N : ℝ) / q / m| ≤ 1 := by
  let c := Nat.chineseRemainder hc.symm 1 0
  have heq (n : ℕ) : (n ≡ 1 [MOD q] ∧ m ∣ n) ↔ n ≡ c.val [MOD q * m] := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine ⟨fun h => Nat.chineseRemainder_modEq_unique hc.symm h.1 h.2, fun h => ?_⟩
    have ht := (Nat.modEq_and_modEq_iff_modEq_mul hc.symm).mpr h
    exact ⟨ht.1.trans c.property.1, ht.2.trans c.property.2⟩
  have hf : ((range N).filter (· ≡ 1 [MOD q])).filter (fun n => m ∣ n) =
      (range N).filter (· ≡ c.val [MOD q * m]) := by
    ext n
    simp only [Finset.mem_filter, and_assoc, heq]
  rw [hf]
  simpa only [Nat.cast_mul, div_div] using abs_count_modEq_sub N (q * m) c.val (Nat.mul_pos hq hm)

/-- Removing the multiples of a prime leaves at least half the harmonic sum. -/
private lemma harmonic_coprime (q R : ℕ) (hq : q.Prime) :
    (∑ n ∈ Icc 1 R, (n : ℝ)⁻¹) ≤
      2 * ∑ n ∈ (Icc 1 R).filter (fun n => n.Coprime q), (n : ℝ)⁻¹ := by
  have hc (n : ℕ) : n.Coprime q ↔ ¬ q ∣ n := Nat.coprime_comm.trans hq.coprime_iff_not_dvd
  have hadd := Finset.sum_filter_add_sum_filter_not (Icc 1 R) (fun n => n.Coprime q)
    (fun n => (n : ℝ)⁻¹)
  simp only [hc, not_not] at hadd
  have hsum : ∑ r ∈ (Icc 1 R).filter (fun r => q ∣ r), (r : ℝ)⁻¹ =
      ∑ n ∈ Icc 1 (R / q), (q : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    refine Finset.sum_bij' (fun r _ => r / q) (fun n _ => q * n) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrI, hdvd⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr₁, hrR⟩ := Finset.mem_Icc.mp hrI
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr₁ hdvd) hq.pos,
        Nat.div_le_div_right hrR⟩
    · intro n hn
      obtain ⟨hn₁, hnR⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq.pos hn₁, ?_⟩,
        dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq.pos).mp hnR
    · intro r hr
      rw [mul_comm, Nat.div_mul_cancel (Finset.mem_filter.mp hr).2]
    · intro n _
      exact Nat.mul_div_cancel_left n hq.pos
    · intro r hr
      rw [← mul_inv, ← Nat.cast_mul, mul_comm, Nat.div_mul_cancel (Finset.mem_filter.mp hr).2]
  have hsub : Icc 1 (R / q) ⊆ Icc 1 R := by
    intro n hn
    obtain ⟨hn₁, hnr⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn₁, hnr.trans (Nat.div_le_self _ _)⟩
  have hle : (∑ r ∈ (Icc 1 R).filter (fun r => q ∣ r), (r : ℝ)⁻¹) ≤
      (1 / 2 : ℝ) * ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
    rw [hsum, ← Finset.mul_sum]
    have hq' : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hq.two_le)
    exact mul_le_mul hq' (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  rw [show (∑ n ∈ (Icc 1 R).filter (fun n => n.Coprime q), (n : ℝ)⁻¹) =
      ∑ n ∈ (Icc 1 R).filter (fun n => ¬ q ∣ n), (n : ℝ)⁻¹ by simp only [hc]]
  linarith

private lemma sum_inv_squares_le_two {R : ℕ} (hR : 1 ≤ R) :
    ∑ i ∈ Icc 1 R, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rw [← Finset.sum_erase_add (Icc 1 R) _ (Finset.left_mem_Icc.mpr hR), Finset.Icc_erase_left]
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (1 : ℕ) ≠ 0) hR
  norm_num at h ⊢
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) R)]

/-- The factorisation `n = b²a` reduces the harmonic sum to squarefree indices. -/
private lemma harmonic_le_sieveSum (q R : ℕ) (hq : q.Prime) (hR : 1 ≤ R) :
    (harmonic R : ℝ) ≤ 4 * sieveSum q R := by
  let S := (Icc 1 R).filter fun n => n.Coprime q
  have hcop := harmonic_coprime q R hq
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply hcop.trans
  suffices (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 2 * sieveSum q R by
    change (2 : ℝ) * (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 4 * sieveSum q R
    linarith
  choose a b hab hsf using Nat.sq_mul_squarefree
  let f (n : ℕ) : ℕ × ℕ := (a n, b n)
  let weight (p : ℕ × ℕ) : ℝ := (p.1.totient : ℝ)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹
  have hinj : Function.Injective f := by
    intro m n he
    have h₁ : a m = a n := congrArg Prod.fst he
    have h₂ : b m = b n := congrArg Prod.snd he
    rw [← hab m, ← hab n, h₁, h₂]
  have hsub : S.image f ⊆ sieveIndices q R ×ˢ Icc 1 R := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hnI, hcop⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hnR⟩ := Finset.mem_Icc.mp hnI
    have ha : a n ∣ n := ⟨b n ^ 2, by rw [mul_comm, hab]⟩
    have hb : b n ∣ n := ⟨b n * a n, by rw [← mul_assoc, ← pow_two, hab]⟩
    refine Finset.mem_product.mpr ⟨mem_sieveIndices.mpr ⟨Nat.pos_of_dvd_of_pos ha hn₁,
      (Nat.le_of_dvd hn₁ ha).trans hnR, hsf n, hcop.coprime_dvd_left ha⟩, ?_⟩
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hb hn₁, (Nat.le_of_dvd hn₁ hb).trans hnR⟩
  calc
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤ ∑ n ∈ S, weight (f n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hc : (n : ℝ) = (b n : ℝ) ^ 2 * (a n : ℝ) := by exact_mod_cast (hab n).symm
      dsimp [weight, f]
      rw [hc, mul_inv]
      have ha : 0 < a n := (hsf n).ne_zero.bot_lt
      have hφ : 0 < ((a n).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha
      have hle : (a n : ℝ)⁻¹ ≤ ((a n).totient : ℝ)⁻¹ :=
        inv_anti₀ hφ (by exact_mod_cast Nat.totient_le (a n))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ∑ p ∈ S.image f, weight p := (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ p ∈ sieveIndices q R ×ˢ Icc 1 R, weight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [weight]; positivity)
    _ = sieveSum q R * ∑ b ∈ Icc 1 R, ((b : ℝ) ^ 2)⁻¹ := by
      simp only [Finset.sum_product, weight, ← Finset.mul_sum, ← Finset.sum_mul, sieveSum]
    _ ≤ 2 * sieveSum q R := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_inv_squares_le_two hR) (sieveSum_pos _ hR).le

private lemma prime_count_ap_le (q x : ℕ) (hq : q.Prime) (hqx : (q : ℝ) < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
      72 * (x : ℝ) / ((q - 1 : ℝ) * Real.log ((x : ℝ) / q)) := by
  let t : ℝ := (x : ℝ) / q
  let X : ℝ := ((x + 1 : ℕ) : ℝ) / q
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hq₂ : 2 ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hx₁ : 1 ≤ (x : ℝ) := by linarith
  have ht : 1 < t := (one_lt_div hq₀).mpr hqx
  have htX : t ≤ X := by
    dsimp [t, X]
    push_cast
    gcongr
    linarith
  have hX2 : X ≤ 2 * t := by
    dsimp [t, X]
    rw [← mul_div_assoc, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith
  have hX : 1 < X := ht.trans_le htX
  have hX₀ : 0 < X := zero_lt_one.trans hX
  have hlogX := Real.log_pos hX
  have hlogt := Real.log_pos ht
  let z := X ^ (1 / 8 : ℝ)
  let R := ⌊z⌋₊
  have hz : 1 ≤ z := Real.one_le_rpow hX.le (by norm_num)
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hz)
  have hRz : (R : ℝ) ≤ z := Nat.floor_le hz₀
  let A := (range (x + 1)).filter (· ≡ 1 [MOD q])
  let B := A.filter fun p => p.Prime ∧ R < p
  let P := (range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])
  have hsub : P ⊆ B ∪ Icc 1 R := by
    intro p hp
    obtain ⟨hpX, hpp, hpq⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_union.mpr
    by_cases h : R < p
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpX, hpq⟩, hpp, h⟩)
    · exact Or.inr (Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_of_not_gt h⟩)
  have hcard : (P.card : ℝ) ≤ (B.card : ℝ) + R := by
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le B (Icc 1 R))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  have hB : (B.card : ℝ) ≤ X / sieveSum q R + (R : ℝ) ^ 4 :=
    selberg_bound q R hR A X fun m hm hcop => ap_divisibility_count q (x + 1) m hq.pos hm hcop
  have hG := sieveSum_pos q hR
  have hlogG : Real.log X / 32 ≤ sieveSum q R := by
    have hh : Real.log z ≤ (harmonic R : ℝ) := log_le_harmonic_floor z hz₀
    have hlogz : Real.log z = (1 / 8 : ℝ) * Real.log X := Real.log_rpow hX₀ _
    rw [hlogz] at hh
    linarith only [hh, harmonic_le_sieveSum q R hq hR]
  have hmain : (X / sieveSum q R) * Real.log X ≤ 32 * X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hG]
    linarith only [mul_le_mul_of_nonneg_left hlogG hX₀.le]
  have hz4 : z ^ 4 = Real.sqrt X := by
    dsimp only [z]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hX₀.le]
    norm_num
  have hR4 : (R : ℝ) ^ 4 ≤ Real.sqrt X := by
    rw [← hz4]
    gcongr
  have hR1 : (R : ℝ) ≤ Real.sqrt X := by
    apply hRz.trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hL : Real.log X ≤ 2 * Real.sqrt X := by
    have h := Real.log_le_rpow_div hX₀.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have herr : ((R : ℝ) ^ 4 + R) * Real.log X ≤ 4 * X := by
    calc
      _ ≤ (2 * Real.sqrt X) * (2 * Real.sqrt X) := by
        apply mul_le_mul _ hL hlogX.le (by positivity)
        linarith
      _ = 4 * X := by nlinarith only [Real.sq_sqrt hX₀.le]
  have hscaled : (P.card : ℝ) * Real.log t ≤ 72 * t := by
    have hP : (P.card : ℝ) ≤ X / sieveSum q R + ((R : ℝ) ^ 4 + R) := by linarith only [hcard, hB]
    calc
      _ ≤ (P.card : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans ht) htX) (Nat.cast_nonneg _)
      _ ≤ (X / sieveSum q R + ((R : ℝ) ^ 4 + R)) * Real.log X :=
        mul_le_mul_of_nonneg_right hP hlogX.le
      _ ≤ 36 * X := by rw [add_mul]; linarith only [hmain, herr]
      _ ≤ 72 * t := by linarith only [hX2]
  change (P.card : ℝ) ≤ 72 * (x : ℝ) / (((q : ℝ) - 1) * Real.log t)
  apply (le_div_iff₀ (mul_pos (by linarith : 0 < (q : ℝ) - 1) hlogt)).mpr
  calc
    _ = ((P.card : ℝ) * Real.log t) * ((q : ℝ) - 1) := by ring
    _ ≤ (72 * t) * q := by
      apply mul_le_mul hscaled (by linarith) (by linarith)
      exact mul_nonneg (by norm_num) (zero_lt_one.trans ht).le
    _ = 72 * (x : ℝ) := by rw [mul_assoc, show t * q = (x : ℝ) from div_mul_cancel₀ _ hq₀.ne']

end
end OMA.ArtinH2

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1.H2 :=
  ⟨72, by norm_num, OMA.ArtinH2.prime_count_ap_le⟩

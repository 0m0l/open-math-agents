import OMAStatements.S_oeis_a195825
import Mathlib

-- Problem: oeis-a195825 (statement written in this run, statements/oeis-a195825.lean)
-- Credit: @julianibarz

namespace OMA.PolygonalRecurrence

open OMA.S_oeis_a195825 Filter PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

lemma twice_gen_even (k r : ℕ) : 2 * genPolygonal (2*r) k = (k+2)*r^2+k*r := by
  have h₁ : (2*r+1)/2 = r := by omega
  have h₂ : (2*r)%2 ≠ 1 := by omega
  unfold genPolygonal
  simp only [h₁, h₂, if_false]
  have he : r * ((k+2)*r+k) = (k+2)*(r*(r+1))-2*r := by
    rw [← Nat.add_sub_cancel (r*((k+2)*r+k)) (2*r)]
    congr 1
    ring
  have hd : 2 ∣ r*((k+2)*r+k) := by
    rw [he]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (r.two_dvd_mul_add_one) _) (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel' hd]
  ring

lemma twice_gen_odd (k r : ℕ) (hr : 0 < r) : 2 * genPolygonal (2*r-1) k + k*r = (k+2)*r^2 := by
  have h₁ : (2*r-1+1)/2 = r := by omega
  have h₂ : (2*r-1)%2 = 1 := by omega
  unfold genPolygonal
  simp only [h₁, h₂, if_true]
  have hr₁ : r - 1 + 1 = r := by omega
  have hh : (k+2)*r-k = (k+2)*(r-1)+2 := by
    have hm := congrArg ((k+2)*·) hr₁
    rw [mul_add, mul_one] at hm
    omega
  have hd : 2 ∣ r * ((k+2)*r-k) := by
    rw [hh, mul_add, mul_left_comm]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (r.two_dvd_mul_sub_one) _) (dvd_mul_left _ _)
  rw [Nat.mul_div_cancel' hd, Nat.mul_sub]
  have ht : (k+2)*r^2 = r*((k+2)*r) := by ring
  rw [ht, mul_comm k r, Nat.sub_add_cancel]
  exact Nat.mul_le_mul_left _ (by nlinarith)

lemma gen_ge_index (k j : ℕ) (hk : 1 ≤ k) : j ≤ genPolygonal j k := by
  set r := (j+1)/2
  by_cases hj : j % 2 = 0
  · have h : j = 2*r := by omega
    rw [h]
    have he := twice_gen_even k r
    by_cases hr : r = 0
    · omega
    · have hh : 4*r ≤ (k+2)*r^2+k*r := by
        nlinarith [Nat.mul_le_mul_left ((k+2)*r) (show 1 ≤ r by omega),
          Nat.mul_le_mul_right r (show 1 ≤ k by omega)]
      omega
  · have h : j = 2*r-1 := by omega
    have hr : 0 < r := by omega
    rw [h]
    have he := twice_gen_odd k r hr
    by_cases hr₁ : r = 1
    · have hone : genPolygonal 1 k = 1 := by simp [genPolygonal, show k + 2 - k = 2 by omega]
      rw [hr₁, show 2 * 1 - 1 = 1 by omega, hone]
    · have hh : 4*r ≤ (k+2)*r^2-k*r := by
        have hm := Nat.mul_le_mul_left ((k+2)*r) (show 2 ≤ r by omega)
        have h₀ : 4*r+k*r ≤ (k+2)*r^2 := by nlinarith
        omega
      omega

noncomputable def columnSeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => T n k

noncomputable def recurrenceTerm (k j : ℕ) : ℤ⟦X⟧ := C (signSeq j) * X ^ genPolygonal (j+1) k

noncomputable def denominator (k : ℕ) : ℤ⟦X⟧ := 1 - ∑' j, recurrenceTerm k j

lemma summable_recurrenceTerm (k : ℕ) (hk : 1 ≤ k) : Summable (recurrenceTerm k) := by
  apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  apply eventually_atTop.mpr
  refine ⟨n, fun j hj => ?_⟩
  have ho : (genPolygonal (j+1) k : ENat) ≤ (recurrenceTerm k j).order := by
    unfold recurrenceTerm
    rw [← order_X_pow (R := ℤ) (genPolygonal (j+1) k)]
    exact le_trans (by simp) (le_order_mul _ _)
  exact lt_of_lt_of_le (by exact_mod_cast (show n < genPolygonal (j+1) k by
    have := gen_ge_index k (j+1) hk
    omega)) ho

lemma recurrenceTerm_mul_coeff (k n j : ℕ) :
    (recurrenceTerm k j * columnSeries k).coeff n =
      if genPolygonal (j+1) k ≤ n then signSeq j * T (n-genPolygonal (j+1) k) k else 0 := by
  rw [recurrenceTerm, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp [columnSeries]

lemma coeff_recurrence (k n : ℕ) (hk : 1 ≤ k) (hn : n ≠ 0) :
    T n k = ∑ j ∈ Finset.range n, (recurrenceTerm k j * columnSeries k).coeff n := by
  conv_lhs => rw [T.eq_def]
  rw [if_neg hn]
  simp only [recurrenceTerm_mul_coeff]
  refine Finset.sum_bij (fun j _ => j.1-1) ?_ ?_ ?_ ?_
  · intro j _
    have h := Finset.mem_Icc.mp j.2
    exact Finset.mem_range.mpr (by omega)
  · intro a _ b _ hab
    have ha := (Finset.mem_Icc.mp a.2).1
    have hb := (Finset.mem_Icc.mp b.2).1
    exact Subtype.ext (by omega)
  · intro j hj
    refine ⟨⟨j+1, Finset.mem_Icc.mpr ⟨by omega, by simpa using Finset.mem_range.mp hj⟩⟩,
      Finset.mem_attach _ _, by simp⟩
  · intro j _
    have hj := (Finset.mem_Icc.mp j.2).1
    have hg := gen_ge_index k j.1 hk
    rw [Nat.sub_add_cancel hj]
    simp [show 1 ≤ genPolygonal j.1 k by omega]

lemma denominator_mul_column (k : ℕ) (hk : 1 ≤ k) : denominator k * columnSeries k = 1 := by
  have hs := summable_recurrenceTerm k hk
  have hs' := hs.mul_right (columnSeries k)
  ext n
  rw [denominator, sub_mul, one_mul, ← hs.tsum_mul_right, map_sub,
    hs'.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ n), coeff_one]
  have hfin : (∑' j, (recurrenceTerm k j * columnSeries k).coeff n) =
      ∑ j ∈ Finset.range n, (recurrenceTerm k j * columnSeries k).coeff n := by
    apply tsum_eq_sum
    intro j hj
    have hgen := gen_ge_index k (j+1) hk
    have hj' : n ≤ j := by simpa using hj
    rw [recurrenceTerm_mul_coeff, if_neg (by omega)]
  rw [hfin, show (columnSeries k).coeff n = T n k from coeff_mk _ _]
  by_cases hn : n = 0
  · subst n
    have hz : T 0 k = 1 := (T.eq_def 0 k).trans (if_pos rfl)
    rw [hz, Finset.range_zero, Finset.sum_empty, sub_zero, if_pos rfl]
  · rw [← coeff_recurrence k n hk hn, sub_self, if_neg hn]

lemma denominator_coeff (k n M : ℕ) (hk : 1 ≤ k) (hm : n ≤ M) :
    (denominator k).coeff n = ∑ j ∈ Finset.range (M+1),
      if genPolygonal j k = n then (-1 : ℤ)^((j+1)/2) else 0 := by
  rw [denominator, map_sub, coeff_one, (summable_recurrenceTerm k hk).map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff ℤ n), Finset.sum_range_succ']
  have h : (∑' j, (recurrenceTerm k j).coeff n) =
      ∑ j ∈ Finset.range M, (recurrenceTerm k j).coeff n := by
    apply tsum_eq_sum
    intro j hj
    have hg := gen_ge_index k (j+1) hk
    have hh : M ≤ j := by simpa using hj
    rw [recurrenceTerm, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  rw [h, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  have hz : genPolygonal 0 k = 0 := by simp [genPolygonal]
  simp only [hz, Nat.reduceAdd, Nat.reduceDiv, pow_zero, eq_comm (a := 0)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [recurrenceTerm, coeff_C_mul, coeff_X_pow]
  by_cases hj : genPolygonal (j+1) k = n
  · simp only [hj, if_true, mul_one, signSeq]
    rw [show (j+1+1)/2 = j/2+1 by omega, pow_succ, mul_neg_one]
  · simp [hj, Ne.symm hj]

end OMA.PolygonalRecurrence
-- The finite coefficient identity uses the symmetric polynomial product
-- from oeis-a386703.R1.H3.R1.H2.R1.H1.lean.
namespace OMA.PolygonalTriple

open scoped BigOperators

private abbrev QPoly := Polynomial ℤ
private abbrev ZPoly := Polynomial QPoly

private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev zVar : ZPoly := Polynomial.X

private noncomputable def P (N : ℕ) : ZPoly :=
  ∏ k ∈ Finset.range N,
    (1 + Polynomial.C (qVar ^ (2 * k + 1)) * zVar) *
      (zVar + Polynomial.C (qVar ^ (2 * k + 1)))

private noncomputable def sigma : ZPoly →+* ZPoly :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qVar ^ 2) * zVar)

private lemma sigma_C (a : QPoly) : sigma (Polynomial.C a) = Polynomial.C a := by
  simp [sigma]

private lemma sigma_zVar : sigma zVar = Polynomial.C (qVar ^ 2) * zVar := by
  simp [sigma, zVar]

private lemma sigma_coeff (f : ZPoly) (r : ℕ) :
    (sigma f).coeff r = qVar ^ (2 * r) * f.coeff r := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * zVar ^ n := by
      simp [zVar, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, map_mul, map_pow, sigma_C, sigma_zVar, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [← pow_mul]; ring
    · simp

private lemma P_func_eq (N : ℕ) :
    (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N) =
      Polynomial.C (qVar ^ (2 * N)) *
        (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N := by
  induction N with
  | zero =>
    simp [P]
    ring
  | succ N ih =>
    have hP : P (N + 1) = P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
        (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) := by
      unfold P
      rw [Finset.prod_range_succ]
    rw [hP, map_mul, map_mul, map_add, map_add, map_one, map_mul, sigma_C, sigma_zVar]
    have hq2 : Polynomial.C (qVar ^ 2) * zVar + Polynomial.C (qVar ^ (2 * N + 1)) =
        Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * N + 1) = qVar * qVar ^ (2 * N) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq1 : 1 + Polynomial.C (qVar ^ (2 * N + 1)) * (Polynomial.C (qVar ^ 2) * zVar) =
        1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar := by
      have h1 : qVar ^ (2 * (N + 1) + 1) = qVar ^ (2 * N + 1) * qVar ^ 2 := by ring
      rw [h1, Polynomial.C_mul]
      ring
    have hq3 : (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar =
        Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1))) := by
      have h1 : qVar ^ 2 = qVar * qVar := by ring
      have h2 : qVar ^ (2 * (N + 1)) = qVar * qVar ^ (2 * N + 1) := by ring
      rw [h1, h2, Polynomial.C_mul, Polynomial.C_mul]
      ring
    have hq4 : Polynomial.C (qVar ^ (2 * (N + 1))) =
        Polynomial.C (qVar ^ 2) * Polynomial.C (qVar ^ (2 * N)) := by
      have h1 : qVar ^ (2 * (N + 1)) = qVar ^ 2 * qVar ^ (2 * N) := by ring
      rw [h1, Polynomial.C_mul]
    rw [hq1, hq2]
    calc (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) *
            (sigma (P N) * ((1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
              (Polynomial.C qVar * (Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))))))
        = ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * (N + 1)))) * Polynomial.C qVar) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)) := by ring
      _ = (Polynomial.C (qVar ^ 2) * (zVar + Polynomial.C (qVar ^ (2 * N + 1)))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (Polynomial.C (qVar ^ (2 * N)) * (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N) := by
          rw [hq3, ih]
      _ = Polynomial.C (qVar ^ (2 * (N + 1))) *
            (1 + Polynomial.C (qVar ^ (2 * (N + 1) + 1)) * zVar) *
            (P N * ((1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) *
              (zVar + Polynomial.C (qVar ^ (2 * N + 1))))) := by
          rw [hq4]; ring

private lemma P_coeff_of_gt (N : ℕ) : ∀ r : ℕ, 2 * N < r → (P N).coeff r = 0 := by
  induction N with
  | zero =>
    intro r hr
    simp [P, Polynomial.coeff_one, Nat.ne_of_gt hr]
  | succ N ih =>
    intro r hr
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul_C, ih r (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul]
      rcases r with _ | r
      · omega
      · rw [Polynomial.coeff_mul_X, ih r (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff r = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [ih (r - 2) (by omega), mul_zero]
      · simp
    rw [h0, h1, h2, add_zero, add_zero]

private lemma P_coeff_top (N : ℕ) : (P N).coeff (2 * N) = qVar ^ (N ^ 2) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hP : P (N + 1) = P N * (Polynomial.C (qVar ^ (2 * N + 1)) +
        Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar +
        Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      rw [hsq, map_add, map_one, map_mul]
      ring
    rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have h0 : (P N * Polynomial.C (qVar ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_of_gt N _ (by omega), zero_mul]
    have h1 : (P N * (Polynomial.C (1 + qVar ^ (2 * (2 * N + 1))) * zVar)).coeff (2 * (N + 1)) = 0 := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Polynomial.coeff_mul_X, P_coeff_of_gt N _ (by omega), mul_zero]
    have h2 : (P N * (Polynomial.C (qVar ^ (2 * N + 1)) * zVar ^ 2)).coeff (2 * (N + 1)) =
        qVar ^ ((N + 1) ^ 2) := by
      rw [mul_left_comm, Polynomial.coeff_C_mul, show 2 * (N + 1) = 2 * N + 2 by omega,
        Polynomial.coeff_mul_X_pow, ih, ← pow_add]
      congr 1; ring
    rw [h0, h1, h2, zero_add, zero_add]

private lemma P_coeff_symm (N : ℕ) : ∀ r : ℕ, r ≤ 2 * N → (P N).coeff (2 * N - r) = (P N).coeff r := by
  induction N with
  | zero =>
    intro r hr
    have : r = 0 := by omega
    subst this; rfl
  | succ N ih =>
    intro r hr
    set a : QPoly := qVar ^ (2 * N + 1)
    set b : QPoly := 1 + qVar ^ (2 * (2 * N + 1))
    have hP : P (N + 1) = P N * (Polynomial.C a + Polynomial.C b * zVar + Polynomial.C a * zVar ^ 2) := by
      unfold P
      rw [Finset.prod_range_succ]
      have hsq : qVar ^ (2 * (2 * N + 1)) = qVar ^ (2 * N + 1) * qVar ^ (2 * N + 1) := by ring
      dsimp only [a, b]
      rw [hsq, map_add, map_one, map_mul]
      ring
    have hexpand : ∀ m : ℕ, (P (N + 1)).coeff m =
        a * (P N).coeff m + b * (if 1 ≤ m then (P N).coeff (m - 1) else 0) +
          a * (if 2 ≤ m then (P N).coeff (m - 2) else 0) := by
      intro m
      rw [hP, mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
      congr 1
      · congr 1
        · rw [Polynomial.coeff_mul_C, mul_comm]
        · rw [mul_left_comm, Polynomial.coeff_C_mul]
          congr 1
          change (P N * Polynomial.X).coeff m = _
          rcases m with _ | m
          · simp
          · simp
      · rw [mul_left_comm, Polynomial.coeff_C_mul]
        congr 1
        change (P N * Polynomial.X ^ 2).coeff m = _
        rw [Polynomial.coeff_mul_X_pow']
    rw [hexpand (2 * (N + 1) - r), hexpand r]
    have hterm1 : (P N).coeff (2 * (N + 1) - r) = if 2 ≤ r then (P N).coeff (r - 2) else 0 := by
      split_ifs with h2
      · have hle : r - 2 ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r = 2 * N - (r - 2) := by omega
        rw [heq, ih (r - 2) hle]
      · exact P_coeff_of_gt N _ (by omega)
    have hterm2 : (if 1 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 1) else 0) =
        if 1 ≤ r then (P N).coeff (r - 1) else 0 := by
      split_ifs with h1 h2
      · by_cases hle : r - 1 ≤ 2 * N
        · have heq : 2 * (N + 1) - r - 1 = 2 * N - (r - 1) := by omega
          rw [heq, ih (r - 1) hle]
        · rw [P_coeff_of_gt N (r - 1) (by omega), P_coeff_of_gt N _ (by omega)]
      · exact P_coeff_of_gt N _ (by omega)
      · exact (P_coeff_of_gt N _ (by omega)).symm
      · rfl
    have hterm3 : (if 2 ≤ 2 * (N + 1) - r then (P N).coeff (2 * (N + 1) - r - 2) else 0) =
        (P N).coeff r := by
      split_ifs with h2
      · have hle : r ≤ 2 * N := by omega
        have heq : 2 * (N + 1) - r - 2 = 2 * N - r := by omega
        rw [heq, ih r hle]
      · exact (P_coeff_of_gt N _ (by omega)).symm
    rw [hterm1, hterm2, hterm3]
    ring

private lemma P_coeff_recurrence (N m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)) =
      qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) * (P N).coeff (N + m - 1) := by
  have hfe := congrArg (fun f : ZPoly => f.coeff (N + m)) (P_func_eq N)
  have hsucc : N + m = (N + m - 1) + 1 := by omega
  have hlhs : ((Polynomial.C qVar * zVar + Polynomial.C (qVar ^ (2 * N))) * sigma (P N)).coeff (N + m) =
      qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) +
        qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by
    rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      sigma_coeff (P N) (N + m),
      show (zVar * sigma (P N)).coeff (N + m) = (sigma (P N)).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul],
      sigma_coeff (P N) (N + m - 1)]
  have hrhs : (Polynomial.C (qVar ^ (2 * N)) *
      (1 + Polynomial.C (qVar ^ (2 * N + 1)) * zVar) * P N).coeff (N + m) =
      qVar ^ (2 * N) * ((P N).coeff (N + m) + qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul,
      show (zVar * P N).coeff (N + m) = (P N).coeff (N + m - 1) by
        nth_rw 1 [hsucc]; rw [Polynomial.coeff_X_mul]]
  rw [hlhs, hrhs] at hfe
  have hq_ne : qVar ^ (2 * N) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hq_ne
  have he1 : qVar * qVar ^ (2 * (N + m - 1)) = qVar ^ (2 * N) * qVar ^ (2 * m - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have he2 : qVar ^ (2 * N) * qVar ^ (2 * (N + m)) = qVar ^ (2 * N) * qVar ^ (2 * N + 2 * m) := by
    congr 2; omega
  have he3 : qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2)) =
      qVar ^ (2 * N) * qVar ^ (2 * N + 1) := by
    rw [← pow_add]; congr 2; omega
  calc qVar ^ (2 * N) * ((P N).coeff (N + m) * (1 - qVar ^ (2 * N + 2 * m)))
      = qVar ^ (2 * N) * (P N).coeff (N + m) -
          (qVar ^ (2 * N) * qVar ^ (2 * N + 2 * m)) * (P N).coeff (N + m) := by ring
    _ = qVar ^ (2 * N) * (P N).coeff (N + m) -
          qVar ^ (2 * N) * (qVar ^ (2 * (N + m)) * (P N).coeff (N + m)) := by rw [← he2]; ring
    _ = qVar * (qVar ^ (2 * (N + m - 1)) * (P N).coeff (N + m - 1)) -
          qVar ^ (2 * N) * (qVar ^ (2 * N + 1) * (P N).coeff (N + m - 1)) := by
        linear_combination -hfe
    _ = (qVar ^ (2 * N) * qVar ^ (2 * m - 1)) * (P N).coeff (N + m - 1) -
          (qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * qVar ^ (2 * N - 2 * m + 2))) *
            (P N).coeff (N + m - 1) := by
        rw [← mul_assoc qVar, he1, he3]; ring
    _ = qVar ^ (2 * N) * (qVar ^ (2 * m - 1) * (1 - qVar ^ (2 * N - 2 * m + 2)) *
          (P N).coeff (N + m - 1)) := by ring

private lemma P_coeff_product (N t : ℕ) (ht : t ≤ N) :
    (P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) =
      qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) := by
  induction t with
  | zero =>
    simpa using P_coeff_top N
  | succ t ih =>
    have ht' : t ≤ N := by omega
    have hrec := P_coeff_recurrence N (N - t) (by omega) (by omega)
    have hidx1 : N + (N - t) = 2 * N - t := by omega
    have hidx2 : 2 * N - t - 1 = 2 * N - (t + 1) := by omega
    have hexp1 : 2 * N + 2 * (N - t) = 4 * N - 2 * t := by omega
    have hexp2 : 2 * N - 2 * (N - t) + 2 = 2 * (t + 1) := by omega
    rw [hidx1, hidx2, hexp1, hexp2] at hrec
    have hsq : (N - t) ^ 2 = (2 * (N - t) - 1) + (N - (t + 1)) ^ 2 := by
      have h1 : N - t = (N - (t + 1)) + 1 := by omega
      have h2 : 2 * (N - t) - 1 = 2 * (N - (t + 1)) + 1 := by omega
      rw [h2, h1]; ring
    have hq_ne : qVar ^ (2 * (N - t) - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_left_cancel₀ hq_ne
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc qVar ^ (2 * (N - t) - 1) *
            ((P N).coeff (2 * N - (t + 1)) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) * (1 - qVar ^ (2 * (t + 1)))))
        = (qVar ^ (2 * (N - t) - 1) * (1 - qVar ^ (2 * (t + 1))) * (P N).coeff (2 * N - (t + 1))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by ring
      _ = ((P N).coeff (2 * N - t) * (1 - qVar ^ (4 * N - 2 * t))) *
            (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1)))) := by rw [← hrec]
      _ = ((P N).coeff (2 * N - t) * (∏ j ∈ Finset.range t, (1 - qVar ^ (2 * (j + 1))))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by ring
      _ = (qVar ^ ((N - t) ^ 2) * (∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j)))) *
            (1 - qVar ^ (4 * N - 2 * t)) := by rw [ih ht']
      _ = qVar ^ (2 * (N - t) - 1) *
            (qVar ^ ((N - (t + 1)) ^ 2) *
              ((∏ j ∈ Finset.range t, (1 - qVar ^ (4 * N - 2 * j))) *
                (1 - qVar ^ (4 * N - 2 * t)))) := by
          rw [hsq, pow_add]; ring

/- ### Step 2: Coefficient matching and Gauss's identity in `ℤ⟦X⟧` -/

private lemma coeff_mul_prod_one_sub_q_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) (n : ℕ)
    (he : ∀ i ∈ s, n < e i) (g : QPoly) :
    (g * ∏ i ∈ s, (1 - qVar ^ (e i))).coeff n = g.coeff n := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_assoc]
    have hrest : ∀ j ∈ s, n < e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [ih hrest (g * (1 - qVar ^ e i)), mul_sub, mul_one, Polynomial.coeff_sub]
    have hgt : (g * qVar ^ e i).coeff n = 0 := by
      change (g * Polynomial.X ^ e i).coeff n = 0
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (not_le.mpr (he i (Finset.mem_insert_self i s)))]
    rw [hgt, sub_zero]

private noncomputable def evenFactors (N : ℕ) : QPoly :=
  ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * (j + 1)))

private lemma centered_coeff (N m k : ℕ) (hm : m < N) (hk : k ≤ N) :
    ((P N).coeff (N + k) * evenFactors N).coeff m = (qVar ^ (k ^ 2)).coeff m := by
  have hsplit : Finset.range N = Finset.range (N - k) ∪ Finset.Ico (N - k) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (N - k)) (Finset.Ico (N - k) N) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  unfold evenFactors
  rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  have hidx : N + k = 2 * N - (N - k) := by omega
  rw [hidx, P_coeff_product N (N - k) (by omega), show N - (N - k) = k by omega]
  by_cases hkn : k ^ 2 ≤ m
  · have hbound : 2 * k ≤ N + 1 := by
      by_cases hsmall : k ≤ 1
      · omega
      · have hh : 0 ≤ k * (k - 2) := Nat.zero_le _
        have he : k - 2 + 2 = k := by omega
        nlinarith [congrArg (k * ·) he]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.Ico (N - k) N) (fun j => 2 * (j + 1)) m
      (fun j hj => by simp only [Finset.mem_Ico] at hj; omega)]
    rw [coeff_mul_prod_one_sub_q_pow (Finset.range (N - k)) (fun j => 4 * N - 2 * j) m
      (fun j hj => by simp only [Finset.mem_range] at hj; omega)]
  · have hz : ∀ h : QPoly, (qVar ^ (k ^ 2) * h).coeff m = 0 := by
      intro h
      rw [Polynomial.coeff_X_pow_mul', if_neg hkn]
    rw [mul_assoc, hz]
    change 0 = (Polynomial.X ^ (k ^ 2) : QPoly).coeff m
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]

private lemma all_coeff (N m r : ℕ) (hm : m < N) (hr : r ≤ 2 * N) :
    ((P N).coeff r * evenFactors N).coeff m = (qVar ^ (max (r-N) (N-r) ^ 2)).coeff m := by
  by_cases h : N ≤ r
  · have he : N + (r - N) = r := by omega
    rw [← he] at hr ⊢
    simp only [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), max_zero]
    exact centered_coeff N m (r-N) hm (by omega)
  · rw [← P_coeff_symm N r hr]
    have he : 2 * N - r = N + (N - r) := by omega
    rw [he, Nat.sub_eq_zero_of_le (by omega : r ≤ N), zero_max]
    exact centered_coeff N m (N-r) hm (by omega)

def fMinus (q j : ℕ) : ℕ := q * (j + 1) - 1

def fPlus (q j : ℕ) : ℕ := q * j + 1

def fZero (q j : ℕ) : ℕ := q * (j + 1)

noncomputable def Q (q N : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range N, (1 - qVar ^ (2 * fZero q j)) *
    ((1 - qVar ^ (2 * fPlus q j)) * (1 - qVar ^ (2 * fMinus q j)))

private noncomputable def evalShift (q : ℕ) : ZPoly →+* QPoly :=
  Polynomial.eval₂RingHom (Polynomial.expand ℤ q).toRingHom (-qVar ^ (q - 2))

private lemma evalShift_P (q N : ℕ) (hq : 2 ≤ q) :
    evalShift q (P N) * Polynomial.expand ℤ q (evenFactors N) =
      (-qVar ^ (q-2)) ^ N * Q q N := by
  unfold P evenFactors Q
  have hpow : (-qVar ^ (q-2)) ^ N = ∏ _j ∈ Finset.range N, (-qVar ^ (q-2)) := by simp
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc (a : QPoly) : evalShift q (Polynomial.C a) = Polynomial.expand ℤ q a := by
    exact Polynomial.eval₂_C _ _
  have hx : evalShift q zVar = -qVar ^ (q-2) := by
    exact Polynomial.eval₂_X _ _
  simp only [map_mul, map_add, map_one, hc, hx, map_sub, map_pow, qVar,
    Polynomial.expand_X, ← pow_mul]
  have h₁ : q * (2 * j + 1) + (q - 2) = 2 * fMinus q j := by
    have hp : 0 < q * (j+1) := Nat.mul_pos (by omega) (by omega)
    have hh : q * (j+1) - 1 + 1 = q * (j+1) := Nat.sub_add_cancel hp
    unfold fMinus
    rw [Nat.mul_add q j 1, mul_one] at hh ⊢
    nlinarith only [hh, Nat.sub_add_cancel hq]
  have h₂ : q * (2 * j + 1) = (q - 2) + 2 * fPlus q j := by
    unfold fPlus
    nlinarith [Nat.sub_add_cancel hq]
  have h₃ : q * (2 * (j + 1)) = 2 * fZero q j := by unfold fZero; ring
  rw [h₃]
  have hh : (Polynomial.X : QPoly) ^ (q * (2 * j + 1)) * Polynomial.X ^ (q-2) =
      Polynomial.X ^ (2 * fMinus q j) := by rw [← pow_add, h₁]
  nth_rw 2 [h₂]
  rw [pow_add, mul_neg, hh]
  ring

private lemma evalShift_sum (q N : ℕ) :
    evalShift q (P N) * Polynomial.expand ℤ q (evenFactors N) =
      ∑ r ∈ Finset.range (2*N+1),
        Polynomial.expand ℤ q ((P N).coeff r * evenFactors N) * (-qVar ^ (q-2))^r := by
  have hd : (P N).natDegree < 2*N+1 := by
    apply Nat.lt_succ_of_le
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact P_coeff_of_gt N
  unfold evalShift
  change (P N).eval₂ (Polynomial.expand ℤ q).toRingHom (-qVar ^ (q-2)) * _ = _
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  change Polynomial.expand ℤ q ((P N).coeff r) * _ * _ = _
  rw [map_mul]
  ring

private lemma coeff_specialized (q N n r : ℕ) (hq : 2 ≤ q) (hn : n < N) (hr : r ≤ 2*N) :
    (Polynomial.expand ℤ q ((P N).coeff r * evenFactors N) * (-qVar ^ (q-2))^r).coeff
      ((q-2)*N + 2*n) =
    ((-1 : ℤ)^r) * (if q * (max (r-N) (N-r))^2 + (q-2)*r = (q-2)*N + 2*n then 1 else 0) := by
  set d := (q-2)*N + 2*n
  set s := (q-2)*r
  set m := max (r-N) (N-r) ^ 2
  have he : (-qVar ^ (q-2))^r = Polynomial.C ((-1 : ℤ)^r) * qVar^s := by
    dsimp only [s]
    rw [map_pow, map_neg, map_one, pow_mul, ← mul_pow, neg_one_mul]
  rw [he, ← mul_assoc, Polynomial.coeff_mul_X_pow']
  by_cases hs : s ≤ d
  · rw [if_pos hs, Polynomial.coeff_mul_C, Polynomial.coeff_expand (by omega)]
    have hv : d - s < q * N := by
      have hh : (q-2)*N + 2*N = q*N := by nlinarith [congrArg (· * N) (Nat.sub_add_cancel hq)]
      omega
    by_cases hd : q ∣ d-s
    · have hm : (d-s)/q < N := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hv)
      rw [if_pos hd, all_coeff N _ r hm hr, Polynomial.coeff_X_pow]
      have hiff : (d-s)/q = m ↔ q*m+s=d := by
        have heq := Nat.mul_div_cancel' hd
        constructor
        · intro h; rw [h] at heq; omega
        · intro h
          apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
          omega
      change (if (d-s)/q = m then 1 else 0) * _ = _
      simp only [hiff, mul_comm]
    · have hne : q * m + s ≠ d := fun h => hd ⟨m, by omega⟩
      rw [if_neg hd, if_neg hne, zero_mul, mul_zero]
  · have hne : q * m + s ≠ d := by omega
    simp [hs, hne]

def radius (N r : ℕ) : ℕ := max (r-N) (N-r)

private lemma sign_shift (N r : ℕ) : (-1 : ℤ)^r = (-1)^N * (-1)^radius N r := by
  unfold radius
  by_cases h : N ≤ r
  · rw [Nat.sub_eq_zero_of_le h, max_zero, ← pow_add, Nat.add_sub_cancel' h]
  · have h' : r ≤ N := by omega
    have ha : r + (N-r) = N := by omega
    rw [Nat.sub_eq_zero_of_le h', zero_max]
    conv_rhs => lhs; rw [← ha, pow_add]
    rw [mul_assoc, ← mul_pow]
    norm_num

lemma coeff_finite_triple (q N n : ℕ) (hq : 2 ≤ q) (hn : n < N) :
    (Q q N).coeff (2*n) = ∑ r ∈ Finset.range (2*N+1),
      if q * (radius N r)^2 + (q-2)*r = (q-2)*N + 2*n then (-1 : ℤ)^radius N r else 0 := by
  have h := congrArg (fun f : QPoly => f.coeff ((q-2)*N+2*n)) (evalShift_sum q N)
  rw [evalShift_P q N hq, Polynomial.finsetSum_coeff] at h
  have he : (-qVar ^ (q-2))^N = Polynomial.C ((-1 : ℤ)^N) * qVar^((q-2)*N) := by
    rw [map_pow, map_neg, map_one, pow_mul, ← mul_pow, neg_one_mul]
  have hsub : (q-2)*N + 2*n - (q-2)*N = 2*n := by omega
  rw [he, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    if_pos (by omega), hsub] at h
  apply mul_left_cancel₀ (pow_ne_zero N (by decide : (-1 : ℤ) ≠ 0))
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [coeff_specialized q N n r hq hn (by have := Finset.mem_range.mp hr; omega), sign_shift]
  change (-1 : ℤ)^N * (-1)^radius N r * (if q * (radius N r)^2 + (q-2)*r = _ then 1 else 0) = _
  split_ifs <;> simp

end OMA.PolygonalTriple

namespace OMA.PolygonalBridge

open OMA.S_oeis_a195825 OMA.PolygonalTriple OMA.PolygonalRecurrence PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

def index (N r : ℕ) : ℕ := if r < N then 2*(N-r)-1 else 2*(r-N)

lemma index_radius (N r : ℕ) : (index N r+1)/2 = radius N r := by
  unfold index radius
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ N), zero_max]
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ r), max_zero]
    omega

lemma index_exponent (k N n r : ℕ) :
    (k+2) * (radius N r)^2 + (k+2-2)*r = (k+2-2)*N + 2*n ↔
      genPolygonal (index N r) k = n := by
  rw [show k+2-2 = k by omega]
  unfold index radius
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le (by omega : r ≤ N), zero_max]
    have he := twice_gen_odd k (N-r) (by omega)
    have ha : k*(N-r) + k*r = k*N := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ r), max_zero]
    have he := twice_gen_even k (r-N)
    have ha : k*(r-N) + k*N = k*r := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    omega

lemma coeff_Q_denominator (k N n : ℕ) (hk : 1 ≤ k) (hn : n < N) :
    (Q (k+2) N).coeff (2*n) = (denominator k).coeff n := by
  rw [coeff_finite_triple _ _ _ (by omega) hn, denominator_coeff k n (2*N) hk (by omega)]
  refine Finset.sum_bij (fun r _ => index N r) ?_ ?_ ?_ ?_
  · intro r hr
    have hh := Finset.mem_range.mp hr
    apply Finset.mem_range.mpr
    unfold index
    split_ifs <;> omega
  · intro a _ b _ hab
    unfold index at hab
    split_ifs at hab <;> omega
  · intro j hj
    have hh := Finset.mem_range.mp hj
    by_cases hp : j % 2 = 0
    · refine ⟨N+j/2, Finset.mem_range.mpr (by omega), ?_⟩
      rw [index, if_neg (by omega)]
      omega
    · refine ⟨N-((j+1)/2), Finset.mem_range.mpr (by omega), ?_⟩
      rw [index, if_pos (by omega)]
      omega
  · intro r _
    simp only [index_exponent, index_radius]

def allowed (q a : ℕ) : Prop := a%q = 0 ∨ a%q = 1 ∨ a%q = q-1

instance (q a : ℕ) : Decidable (allowed q a) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

noncomputable def factor (q i : ℕ) : ℤ⟦X⟧ :=
  if allowed q (i+1) then 1-X^(i+1) else 1

noncomputable def tripleFactor (q j : ℕ) : ℤ⟦X⟧ :=
  (1 - X ^ fZero q j) * ((1 - X ^ fPlus q j) * (1 - X ^ fMinus q j))

lemma coeff_triple_prod (k N n : ℕ) (hk : 1 ≤ k) (hn : n < N) :
    (∏ j ∈ Finset.range N, tripleFactor (k+2) j).coeff n = (denominator k).coeff n := by
  let p : Polynomial ℤ := ∏ j ∈ Finset.range N, (1 - Polynomial.X ^ fZero (k+2) j) *
    ((1 - Polynomial.X ^ fPlus (k+2) j) * (1 - Polynomial.X ^ fMinus (k+2) j))
  have hp : Polynomial.expand ℤ 2 p = Q (k+2) N := by
    simp only [p, Q, map_prod, map_mul, map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
  have he : (p : ℤ⟦X⟧) = ∏ j ∈ Finset.range N, tripleFactor (k+2) j := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [p, tripleFactor, map_prod, map_mul, map_sub, map_one, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [← he, Polynomial.coeff_coe, ← Polynomial.coeff_expand_mul' (show 0 < 2 by decide), hp,
    coeff_Q_denominator k N n hk hn]

lemma factors_block (q N : ℕ) (hq : 3 ≤ q) :
    (∏ j ∈ Finset.range q, factor q (q*N+j)) = tripleFactor q N := by
  have hmod (j : ℕ) (hj : j < q) : (q*N+j+1)%q = (j+1)%q := by
    rw [show q*N+j+1 = (j+1)+q*N by ring, Nat.add_mul_mod_self_left]
  classical
  let s : Finset ℕ := {q-1, 0, q-2}
  have hs : s ⊆ Finset.range q := by
    intro j hj
    simp [s] at hj
    rcases hj with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [← Finset.prod_subset hs (fun j hj hjs => ?_)]
  · have hq₁ : q-1 ∉ ({0,q-2} : Finset ℕ) := by simp; omega
    have hq₂ : 0 ∉ ({q-2} : Finset ℕ) := by simp; omega
    unfold s tripleFactor
    rw [Finset.prod_insert hq₁, Finset.prod_insert hq₂, Finset.prod_singleton]
    have h₀ : (q*N+0+1)%q = 1 := by rw [hmod 0 (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₁ : (q*N+(q-1)+1)%q = 0 := by rw [hmod _ (by omega), show q-1+1=q by omega, Nat.mod_self]
    have h₂ : (q*N+(q-2)+1)%q = q-1 := by rw [hmod _ (by omega), show q-2+1=q-1 by omega,
      Nat.mod_eq_of_lt (by omega)]
    simp only [factor, allowed, h₀, h₁, h₂, true_or, or_true, if_true]
    have e₁ : q*N+(q-1)+1 = fZero q N := by unfold fZero; rw [mul_add, mul_one]; omega
    have e₂ : q*N+0+1 = fPlus q N := by simp [fPlus]
    have e₃ : q*N+(q-2)+1 = fMinus q N := by unfold fMinus; rw [mul_add, mul_one]; omega
    rw [e₁, e₂, e₃]
  · have hj' := Finset.mem_range.mp hj
    unfold factor
    rw [if_neg]
    intro h
    unfold allowed at h
    rw [hmod j hj'] at h
    apply hjs
    by_cases hz : j+1 = q
    · have : j = q-1 := by omega
      simp [s, this]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      simp [s]
      omega

lemma factors_prod (q N : ℕ) (hq : 3 ≤ q) :
    (∏ j ∈ Finset.range (q*N), factor q j) = ∏ j ∈ Finset.range N, tripleFactor q j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, factors_block q N hq, Finset.prod_range_succ]

end OMA.PolygonalBridge


namespace OMA.PolygonalBridge

open OMA.S_oeis_a195825 OMA.PolygonalRecurrence Filter PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

def admissible (q a : ℕ) : Prop := 2 ≤ a ∧ allowed q a

instance (q a : ℕ) : Decidable (admissible q a) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def restrictedSeries (q : ℕ) : ℤ⟦X⟧ :=
  Nat.Partition.genFun fun a _ => if admissible q a then 1 else 0

noncomputable def geom (q i : ℕ) : ℤ⟦X⟧ :=
  if admissible q (i+1) then ∑' j : ℕ, ((X : ℤ⟦X⟧) ^ (i+1)) ^ j else 1

lemma geom_prod (q : ℕ) : HasProd (geom q) (restrictedSeries q) := by
  have he : geom q = fun i : ℕ => (1 : ℤ⟦X⟧) + ∑' j : ℕ,
      (if admissible q (i+1) then (1 : ℤ) else 0) • X ^ ((i+1)*(j+1)) := by
    funext i
    unfold geom
    by_cases h : admissible q (i+1)
    · have hz : constantCoeff ((X : ℤ⟦X⟧) ^ (i+1)) = 0 := by simp [pow_succ]
      simp only [if_pos h, one_smul]
      rw [(PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hz).tsum_eq_zero_add, pow_zero]
      simp [pow_mul]
    · simp [h]
  unfold restrictedSeries
  rw [he]
  exact Nat.Partition.hasProd_genFun (R := ℤ) (fun a _ => if admissible q a then 1 else 0)

lemma factor_geom (q i : ℕ) (hq : 3 ≤ q) :
    factor q i * geom q i = if i = 0 then 1-X else 1 := by
  by_cases h₀ : i = 0
  · subst i
    have h : allowed q 1 := Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))
    have h' : ¬ admissible q 1 := fun hh => by have := hh.1; omega
    simp [factor, geom, h, h']
  · by_cases h : allowed q (i+1)
    · have ha : admissible q (i+1) := ⟨by omega, h⟩
      have hz : constantCoeff ((X : ℤ⟦X⟧) ^ (i+1)) = 0 := by simp [pow_succ]
      simp only [factor, geom, if_pos h, if_pos ha, if_neg h₀]
      exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hz
    · have ha : ¬ admissible q (i+1) := fun this => h this.2
      simp [factor, geom, h, ha, h₀]

lemma denominator_mul_restricted (k : ℕ) (hk : 1 ≤ k) :
    denominator k * restrictedSeries (k+2) = 1-X := by
  let q := k+2
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hlim : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range (q*N), factor q j) atTop (𝓝 (denominator k)) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    refine tendsto_atTop_of_eventually_const (fun N hN => ?_) (i₀ := n+1)
    rw [factors_prod q N hq, coeff_triple_prod k N n hk (by omega)]
  have hsize : Tendsto (q * · : ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N => N) _ tendsto_id
    intro N
    simpa using Nat.mul_le_mul_right N (show 1 ≤ q by omega)
  have hlim' := (geom_prod q).tendsto_prod_nat.comp hsize
  have hprod := hlim.mul hlim'
  have hc : (fun N : ℕ => (∏ j ∈ Finset.range (q*N), factor q j) *
      (∏ j ∈ Finset.range (q*N), geom q j)) =ᶠ[atTop] fun _ => (1-X : ℤ⟦X⟧) := by
    apply eventually_atTop.mpr
    refine ⟨1, fun N hN => ?_⟩
    dsimp only
    rw [← Finset.prod_mul_distrib]
    simp only [factor_geom q _ hq]
    rw [Finset.prod_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.mul_pos (by omega) (by omega)))
  exact tendsto_nhds_unique hprod (tendsto_const_nhds.congr' hc.symm)

lemma restricted_eq_diff (k : ℕ) (hk : 1 ≤ k) :
    restrictedSeries (k+2) = (1-X) * columnSeries k := by
  rw [← denominator_mul_restricted k hk]
  calc restrictedSeries (k+2) = (denominator k * columnSeries k) * restrictedSeries (k+2) := by
         rw [denominator_mul_column k hk, one_mul]
    _ = (denominator k * restrictedSeries (k+2)) * columnSeries k := by ring

lemma diff_coeff (k n : ℕ) (hk : 1 ≤ k) :
    (restrictedSeries (k+2)).coeff (n+1) = T (n+1) k-T n k := by
  rw [restricted_eq_diff k hk, sub_mul, one_mul, map_sub, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul]
  exact congrArg₂ (· - ·) (coeff_mk _ _) (coeff_mk _ _)

def good (q n : ℕ) (p : Nat.Partition n) : Prop := ∀ a ∈ p.parts, admissible q a

noncomputable def goodParts (q n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter (good q n)

lemma coeff_restricted (q n : ℕ) : (restrictedSeries q).coeff n = (goodParts q n).card := by
  classical
  rw [restrictedSeries, Nat.Partition.coeff_genFun, goodParts, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finsupp.prod, Multiset.toFinsupp_support]
  by_cases h : good q n p
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun a ha => if_pos (h a (Multiset.mem_toFinset.mp ha)))
  · rw [if_neg h]
    simp only [good, not_forall] at h
    obtain ⟨a, ha, h⟩ := h
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) (if_neg h)

end OMA.PolygonalBridge


namespace OMA.PolygonalPlateaus

open OMA.S_oeis_a195825

def plateauStart (k w : ℕ) : ℕ := (k + 3) * w

def plateauNext (k w : ℕ) : ℕ := (k + 1) * (w + 1)

def jump (k n : ℕ) : Prop := ∃ w : ℕ, (k + 1) * w ≤ n ∧ n ≤ (k + 3) * w

lemma jump_start (k w : ℕ) : jump k (plateauStart k w) := by
  refine ⟨w, ?_, le_rfl⟩
  unfold plateauStart
  gcongr
  omega

lemma jump_next (k w : ℕ) : jump k (plateauNext k w) := by
  refine ⟨w + 1, le_rfl, ?_⟩
  unfold plateauNext
  gcongr
  omega

lemma not_jump_iff (k n : ℕ) : ¬ jump k n ↔
    ∃ w, plateauStart k w < n ∧ n < plateauNext k w := by
  constructor
  · intro h
    let w := n / (k + 1)
    have h₁ : (k + 1) * w ≤ n := by
      simpa [w, Nat.mul_comm] using Nat.div_mul_le_self n (k + 1)
    have h₂ : n < (k + 1) * (w + 1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self w)
    exact ⟨w, Nat.lt_of_not_ge fun hn => h ⟨w, h₁, hn⟩, h₂⟩
  · rintro ⟨w, hlo, hhi⟩ ⟨v, hvlo, hvhi⟩
    by_cases hv : v ≤ w
    · exact (not_le_of_gt hlo) (hvhi.trans (Nat.mul_le_mul_left _ hv))
    · exact (not_le_of_gt hhi) ((Nat.mul_le_mul_left _ (show w + 1 ≤ v by omega)).trans hvlo)

lemma gap_width (k w : ℕ) : plateauNext k w + 2 * w = plateauStart k w + k + 1 := by
  unfold plateauNext plateauStart
  ring

lemma const_of_no_jumps {f : ℕ → ℤ} {a b : ℕ}
    (h : ∀ n, a ≤ n → n < b → f (n + 1) = f n) :
    ∀ n, a ≤ n → n ≤ b → f n = f a := by
  intro n
  induction n with
  | zero =>
    intro ha _
    have he : a = 0 := by omega
    rw [he]
  | succ n ih =>
    intro ha hb
    by_cases he : n + 1 = a
    · exact congrArg f he
    · exact (h n (by omega) (by omega)).trans (ih (by omega) (by omega))

lemma plateau_gap {k : ℕ} {f : ℕ → ℤ}
    (hj : ∀ n : ℕ, f (n + 1) ≠ f n ↔ jump k (n + 1))
    {w : ℕ} (hw : 2 * w < k) :
    isPlateau f (plateauStart k w) (plateauNext k w - 1) := by
  have hwidth := gap_width k w
  refine ⟨by omega, const_of_no_jumps ?_, ?_, ?_⟩
  · intro n hn hb
    exact not_ne_iff.mp fun h => (not_jump_iff k (n + 1)).mpr ⟨w, by omega, by omega⟩ ((hj n).mp h)
  · by_cases h : plateauStart k w = 0
    · exact Or.inl h
    · right
      have he : plateauStart k w - 1 + 1 = plateauStart k w := by omega
      have hj' := jump_start k w
      rw [← he] at hj'
      have hn := (hj _).mpr hj'
      rw [he] at hn
      exact hn.symm
  · apply (hj _).mpr
    have he : plateauNext k w - 1 + 1 = plateauNext k w := by omega
    rw [he]
    exact jump_next k w

lemma plateau_unique {f : ℕ → ℤ} {a b c d : ℕ}
    (h : isPlateau f a b) (h' : isPlateau f c d) (hab : a ≤ d) (hcd : c ≤ b) :
    (a, b) = (c, d) := by
  obtain ⟨hab', hcon, hleft, hright⟩ := h
  obtain ⟨hcd', hcon', hleft', hright'⟩ := h'
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have he := (hcon (c - 1) (by omega) (by omega)).trans (hcon c (by omega) hcd).symm
      exact (hleft'.resolve_left (by omega)) he
    · have he := (hcon' (a - 1) (by omega) (by omega)).trans (hcon' a (by omega) hab).symm
      exact (hleft.resolve_left (by omega)) he
  subst c
  have hbd : b = d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hright ((hcon' (b + 1) (by omega) (by omega)).trans (hcon b (by omega) le_rfl).symm)
    · exact hright' ((hcon (d + 1) (by omega) (by omega)).trans (hcon' d (by omega) le_rfl).symm)
  subst d
  rfl

lemma plateau_all {k : ℕ} {f : ℕ → ℤ}
    (hj : ∀ n : ℕ, f (n + 1) ≠ f n ↔ jump k (n + 1))
    {a b : ℕ} (hp : isPlateau f a b) :
    ∃ w, 2 * w < k ∧ (a, b) = (plateauStart k w, plateauNext k w - 1) := by
  have hab : a < b := hp.1
  have hn : ¬ jump k (a + 1) := fun h => (hj _).mpr h (hp.2.1 _ (by omega) hab)
  obtain ⟨w, hlo, hhi⟩ := (not_jump_iff k (a + 1)).mp hn
  have hwidth := gap_width k w
  have hw : 2 * w < k := by omega
  exact ⟨w, hw, plateau_unique hp (plateau_gap hj hw) (by omega) (by omega)⟩

lemma target_of_jumps_and_levels
    (hj : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T (n + 1) k ≠ T n k ↔ jump k (n + 1))
    (hl : ∀ k w : ℕ, 2 * w < k → T (plateauStart k w) k = (a210843 w : ℤ)) :
    type_of% @OMA.S_oeis_a195825.main := by
  intro k hk
  dsimp only
  have hm : (if k % 2 = 1 then (k + 1) / 2 else k / 2) = (k + 1) / 2 := by
    split <;> omega
  rw [hm]
  let ps : Fin ((k + 1) / 2) → ℕ × ℕ := fun i => (plateauStart k i, plateauNext k i - 1)
  refine ⟨ps, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h₁ : i.val + 1 ≤ j.val := by exact hij
    have h₂ : plateauNext k i ≤ plateauStart k j :=
      (Nat.mul_le_mul_left _ h₁).trans (by unfold plateauStart; gcongr; omega)
    have h₃ : 0 < plateauNext k i := by unfold plateauNext; positivity
    dsimp [ps]
    omega
  · intro a b
    constructor
    · intro hp
      obtain ⟨w, hw, h⟩ := plateau_all (hj k hk) hp
      exact ⟨⟨w, by omega⟩, h.symm⟩
    · rintro ⟨i, hi⟩
      have h := i.isLt
      have hp := plateau_gap (k := k) (f := fun n => T n k) (hj k hk) (w := i.val) (by omega)
      change (plateauStart k i, plateauNext k i - 1) = (a, b) at hi
      rw [Prod.mk.injEq] at hi
      simpa only [hi.1, hi.2] using hp
  · intro i
    have hi := i.isLt
    have hwidth := gap_width k i
    dsimp [ps]
    omega
  · intro i
    have hi := i.isLt
    exact hl k i (by omega)

end OMA.PolygonalPlateaus
namespace OMA.PolygonalBridge

open OMA.S_oeis_a195825 OMA.PolygonalPlateaus OMA.PolygonalRecurrence PowerSeries

def partWeight (q a : ℕ) : ℕ := (a+1)/q

lemma decode_part {q a : ℕ} (hq : 3 ≤ q) (ha : admissible q a) :
    ∃ w : ℕ, 1 ≤ w ∧ (a = q*w-1 ∨ a = q*w ∨ a = q*w+1) := by
  have hh := Nat.mod_add_div a q
  have ha₀ := ha.1
  rcases ha.2 with h | h | h
  · rw [h, zero_add] at hh
    refine ⟨a/q, ?_, Or.inr (Or.inl hh.symm)⟩
    by_cases hz : a/q = 0
    · rw [hz, mul_zero] at hh
      omega
    · exact Nat.pos_of_ne_zero hz
  · rw [h, add_comm] at hh
    refine ⟨a/q, ?_, Or.inr (Or.inr hh.symm)⟩
    by_cases hz : a/q = 0
    · rw [hz, mul_zero, zero_add] at hh
      omega
    · exact Nat.pos_of_ne_zero hz
  · rw [h] at hh
    refine ⟨a/q+1, Nat.succ_pos _, Or.inl ?_⟩
    rw [Nat.mul_succ]
    omega

lemma encode_part {q w c : ℕ} (hq : 3 ≤ q) (hw : 1 ≤ w) (hc : c ≤ 2) :
    admissible q (q*w+c-1) ∧ partWeight q (q*w+c-1) = w := by
  have hqw : q ≤ q*w := by simpa using Nat.mul_le_mul_left q hw
  have he : q*w+c-1+1 = q*w+c := by omega
  constructor
  · refine ⟨by omega, ?_⟩
    interval_cases c
    · right; right
      have h : q*w-1 = (q-1)+q*(w-1) := by
        have hh : q*(w-1)+q = q*w := by
          conv_lhs => rhs; rw [← mul_one q]
          rw [← mul_add, Nat.sub_add_cancel hw]
        omega
      rw [add_zero, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · left
      rw [Nat.add_sub_cancel, Nat.mul_mod_right]
    · right; left
      rw [show q*w+2-1 = 1+q*w by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  · unfold partWeight
    rw [he, add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < q), Nat.div_eq_of_lt (by omega), zero_add]

lemma part_weight_bounds {q a : ℕ} (hq : 3 ≤ q) (ha : admissible q a) :
    (q-1)*partWeight q a ≤ a ∧ a ≤ (q+1)*partWeight q a := by
  obtain ⟨w, hw, h | h | h⟩ := decode_part hq ha
  all_goals
    have hqw : q ≤ q*w := by simpa using Nat.mul_le_mul_left q hw
    have h₀ : (q-1)*w + w = q*w := by
      conv_lhs => rhs; rw [← one_mul w]
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 1 ≤ q by omega)]
    have h₁ : (q+1)*w = q*w + w := by rw [add_mul, one_mul]
    have he : ∃ c : ℕ, c ≤ 2 ∧ a = q*w+c-1 := by
      first | exact ⟨0, by omega, by simpa using h⟩ | exact ⟨1, by omega, by omega⟩ |
        exact ⟨2, by omega, by omega⟩
    obtain ⟨c, hc, he⟩ := he
    have hp : partWeight q a = w := by rw [he]; exact (encode_part hq hw hc).2
    rw [hp]
    omega

lemma multiset_weight_bounds {q : ℕ} (hq : 3 ≤ q) (s : Multiset ℕ)
    (h : ∀ a ∈ s, admissible q a) :
    (q-1)*(s.map (partWeight q)).sum ≤ s.sum ∧ s.sum ≤ (q+1)*(s.map (partWeight q)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha := part_weight_bounds hq (h a (Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
    omega

lemma support_of_partition {k n : ℕ} (hk : 1 ≤ k) (p : Nat.Partition n)
    (hp : good (k+2) n p) : jump k n := by
  have hb := multiset_weight_bounds (show 3 ≤ k+2 by omega) p.parts hp
  rw [p.parts_sum] at hb
  refine ⟨(p.parts.map (partWeight (k+2))).sum, ?_⟩
  simpa only [show k+2-1=k+1 by omega, show k+2+1=k+3 by omega] using hb

lemma partition_of_support {k n : ℕ} (hk : 1 ≤ k) (h : jump k n) : (goodParts (k+2) n).Nonempty := by
  classical
  obtain ⟨w, hlo, hhi⟩ := h
  let q := k+2
  let d := n - (k+1)*w
  have hd : d ≤ 2*w := by
    have he : (k+3)*w = (k+1)*w+2*w := by ring
    omega
  let v := d/2
  let u := d%2
  have hvu : v+u ≤ w := by omega
  let s : Multiset ℕ := Multiset.replicate (w-v-u) (k+1) + Multiset.replicate u q +
    Multiset.replicate v (k+3)
  have hsum : s.sum = n := by
    simp only [s, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
    have hev : w-v-u+u+v = w := by omega
    have hed : u+2*v = d := by omega
    have hm := congrArg (fun z : ℕ => z*(k+1)) hev
    simp only [add_mul] at hm
    dsimp only [q]
    nlinarith only [hed, hm, Nat.sub_add_cancel hlo, show d = n-(k+1)*w from rfl]
  have hadm : ∀ a ∈ s, admissible q a := by
    intro a ha
    have hh₀ := (encode_part (q := q) (w := 1) (c := 0) (by dsimp [q]; omega) (by omega) (by omega)).1
    have hh₁ := (encode_part (q := q) (w := 1) (c := 1) (by dsimp [q]; omega) (by omega) (by omega)).1
    have hh₂ := (encode_part (q := q) (w := 1) (c := 2) (by dsimp [q]; omega) (by omega) (by omega)).1
    simp only [s, Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · simpa [q, show k+2-1=k+1 by omega] using hh₀
    · simpa using hh₁
    · simpa [q, show k+2+2-1=k+3 by omega] using hh₂
  let p : Nat.Partition n := ⟨s, fun {a} ha => by have := (hadm a ha).1; omega, hsum⟩
  refine ⟨p, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm⟩

lemma column_jumps (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : T (n+1) k ≠ T n k ↔ jump k (n+1) := by
  classical
  have he := (diff_coeff k n hk).symm.trans (coeff_restricted (k+2) (n+1))
  rw [← sub_ne_zero, he, Nat.cast_ne_zero, Finset.card_ne_zero]
  constructor
  · rintro ⟨p, hp⟩
    exact support_of_partition hk p (Finset.mem_filter.mp hp).2
  · exact partition_of_support hk

end OMA.PolygonalBridge

namespace OMA.PolygonalBridge

open OMA.S_oeis_a195825 OMA.PolygonalPlateaus PowerSeries

def encode (q c w : ℕ) : ℕ := q*w+c-1

def residue (q a : ℕ) : ℕ := (a+1)%q

def splitParts (q c : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  (s.filter fun a => residue q a = c).map (partWeight q)

def combine (q : ℕ) (a b c : Multiset ℕ) : Multiset ℕ :=
  a.map (encode q 0) + b.map (encode q 1) + c.map (encode q 2)

lemma encode_residue {q c w : ℕ} (hq : 3 ≤ q) (hc : c ≤ 2) (hw : 0 < w) :
    residue q (encode q c w) = c := by
  have hqw := Nat.mul_pos (by omega : 0 < q) hw
  unfold encode residue
  rw [show q*w+c-1+1 = c+q*w by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma decode_encode {q : ℕ} (c d : ℕ) (hq : 3 ≤ q) (hc : c ≤ 2)
    (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    splitParts q d (s.map (encode q c)) = if c = d then s else 0 := by
  unfold splitParts
  rw [Multiset.filter_map]
  by_cases h : c = d
  · rw [if_pos h, Multiset.filter_eq_self.mpr, Multiset.map_map]
    · trans s.map id
      · exact Multiset.map_congr rfl fun a ha => (encode_part hq (hs a ha) hc).2
      · simp
    · intro a ha
      exact (encode_residue hq hc (hs a ha)).trans h
  · rw [if_neg h, Multiset.filter_eq_nil.mpr, Multiset.map_zero, Multiset.map_zero]
    intro a ha
    exact fun he => h ((encode_residue hq hc (hs a ha)).symm.trans he)

lemma split_combine (q : ℕ) (hq : 3 ≤ q) (a b c : Multiset ℕ)
    (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i) (hc : ∀ i ∈ c, 0 < i) :
    splitParts q 0 (combine q a b c) = a ∧ splitParts q 1 (combine q a b c) = b ∧
      splitParts q 2 (combine q a b c) = c := by
  have h (d : ℕ) : splitParts q d (combine q a b c) =
      splitParts q d (a.map (encode q 0)) + splitParts q d (b.map (encode q 1)) +
        splitParts q d (c.map (encode q 2)) := by
    simp only [combine, splitParts, Multiset.filter_add, Multiset.map_add]
  simp only [h, decode_encode 0 _ hq (by omega) a ha, decode_encode 1 _ hq (by omega) b hb,
    decode_encode 2 _ hq (by omega) c hc]
  simp

lemma combine_splits (q : ℕ) (hq : 3 ≤ q) (s : Multiset ℕ)
    (hs : ∀ a ∈ s, admissible q a) :
    combine q (splitParts q 0 s) (splitParts q 1 s) (splitParts q 2 s) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [combine, splitParts]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hi := ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    have henc : encode q (residue q a) (partWeight q a) = a := by
      unfold encode residue partWeight
      have h := Nat.mod_add_div (a+1) q
      omega
    have hr : residue q a ≤ 2 := by
      obtain ⟨w, hw, h | h | h⟩ := decode_part hq ha
      · rw [show a = encode q 0 w by simpa [encode] using h, encode_residue hq (by omega) hw]
        omega
      · rw [show a = encode q 1 w by simpa [encode] using h, encode_residue hq (by omega) hw]
        omega
      · rw [show a = encode q 2 w by unfold encode; omega, encode_residue hq (by omega) hw]
    interval_cases he : residue q a <;>
      simp [combine, splitParts, he,
        Multiset.cons_add, Multiset.add_cons, henc] at hi ⊢ <;> simp [hi]

lemma split_pos (q c : ℕ) (hq : 3 ≤ q) (s : Multiset ℕ) (hs : ∀ a ∈ s, admissible q a) :
    ∀ a ∈ splitParts q c s, 0 < a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  have hb' := hs b (Multiset.mem_filter.mp hb).1
  obtain ⟨w, hw, h₀ | h₁ | h₂⟩ := decode_part hq hb'
  · rw [show b = encode q 0 w by simpa [encode] using h₀]
    exact (encode_part hq hw (show 0 ≤ 2 by omega)).2.symm ▸ hw
  · rw [show b = encode q 1 w by simpa [encode] using h₁]
    exact (encode_part hq hw (show 1 ≤ 2 by omega)).2.symm ▸ hw
  · rw [show b = encode q 2 w by unfold encode; omega]
    exact (encode_part hq hw (show 2 ≤ 2 by omega)).2.symm ▸ hw

lemma combine_good (q : ℕ) (hq : 3 ≤ q) (a b c : Multiset ℕ)
    (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i) (hc : ∀ i ∈ c, 0 < i) :
    ∀ i ∈ combine q a b c, admissible q i := by
  intro i hi
  simp only [combine, Multiset.mem_add, Multiset.mem_map] at hi
  rcases hi with ((⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩)
  · exact (encode_part hq (ha j hj) (show 0 ≤ 2 by omega)).1
  · exact (encode_part hq (hb j hj) (show 1 ≤ 2 by omega)).1
  · exact (encode_part hq (hc j hj) (show 2 ≤ 2 by omega)).1

lemma combine_weight (q : ℕ) (hq : 3 ≤ q) (a b c : Multiset ℕ)
    (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i) (hc : ∀ i ∈ c, 0 < i) :
    ((combine q a b c).map (partWeight q)).sum = a.sum+b.sum+c.sum := by
  have h (d : ℕ) (hd : d ≤ 2) (s : Multiset ℕ) (hs : ∀ i ∈ s, 0 < i) :
      (s.map (partWeight q ∘ encode q d)) = s := by
    trans s.map id
    · exact Multiset.map_congr rfl fun i hi => (encode_part hq (hs i hi) hd).2
    · simp
  simp only [combine, Multiset.map_add, Multiset.map_map, Multiset.sum_add,
    h 0 (by omega) a ha, h 1 (by omega) b hb, h 2 (by omega) c hc]

abbrev ColorChoices (r : ℕ) :=
  Σ w : Fin (r+1), Σ a : Fin (w.val+1), Σ b : Fin (w.val+1-a.val),
    Nat.Partition a.val × Nat.Partition b.val × Nat.Partition (w.val-a.val-b.val)

abbrev GoodBelow (q L : ℕ) := Σ n : Fin (L+1), {p : Nat.Partition n.val // p ∈ goodParts q n.val}

lemma goodBelow_ext {q L : ℕ} {x y : GoodBelow q L} (h : x.2.val.parts = y.2.val.parts) : x = y := by
  rcases x with ⟨n,p,hp⟩
  rcases y with ⟨m,p',hp'⟩
  have hn : n = m := Fin.ext (p.parts_sum.symm.trans ((congrArg Multiset.sum h).trans p'.parts_sum))
  subst m
  have he : p = p' := Nat.Partition.ext h
  subst p'
  rfl

noncomputable def encodeChoice (k r : ℕ) (hk : 1 ≤ k) (x : ColorChoices r) :
    GoodBelow (k+2) ((k+3)*r) := by
  classical
  rcases x with ⟨w,a,b,p,p',p''⟩
  let s := combine (k+2) p.parts p'.parts p''.parts
  have hh := combine_good (k+2) (by omega) _ _ _ (fun _ => p.parts_pos) (fun _ => p'.parts_pos)
    (fun _ => p''.parts_pos)
  have hw := combine_weight (k+2) (by omega) _ _ _ (fun _ => p.parts_pos) (fun _ => p'.parts_pos)
    (fun _ => p''.parts_pos)
  have hs : (s.map (partWeight (k+2))).sum = w.val := by
    rw [show (s.map (partWeight (k+2))).sum = _ from hw, p.parts_sum, p'.parts_sum, p''.parts_sum]
    have ha := a.isLt
    have hb := b.isLt
    omega
  have hb := (multiset_weight_bounds (show 3 ≤ k+2 by omega) s hh).2
  rw [hs] at hb
  have hL := hb.trans (Nat.mul_le_mul_left (k+3) (show w.val ≤ r by have := w.isLt; omega))
  refine ⟨⟨s.sum, by omega⟩, ⟨⟨s, fun hi => by have := (hh _ hi).1; omega, rfl⟩, ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩

lemma encodeChoice_bij (k r : ℕ) (hr : 2*r < k) : Function.Bijective (encodeChoice k r (by omega)) := by
  classical
  have hk : 3 ≤ k+2 := by omega
  constructor
  · rintro ⟨w,a,b,p,p',p''⟩ ⟨w₁,a₁,b₁,q,q',q''⟩ he
    have hparts := congrArg (fun x : GoodBelow (k+2) ((k+3)*r) => x.2.val.parts) he
    change combine (k+2) p.parts p'.parts p''.parts = combine (k+2) q.parts q'.parts q''.parts at hparts
    have h₀ := split_combine (k+2) hk _ _ _ (fun _ => p.parts_pos) (fun _ => p'.parts_pos) (fun _ => p''.parts_pos)
    have h₁ := split_combine (k+2) hk _ _ _ (fun _ => q.parts_pos) (fun _ => q'.parts_pos) (fun _ => q''.parts_pos)
    rw [hparts] at h₀
    have e₀ := h₀.1.symm.trans h₁.1
    have e₁ := h₀.2.1.symm.trans h₁.2.1
    have e₂ := h₀.2.2.symm.trans h₁.2.2
    have hwa := congrArg Multiset.sum e₀
    have hwb := congrArg Multiset.sum e₁
    have hwc := congrArg Multiset.sum e₂
    rw [p.parts_sum, q.parts_sum] at hwa
    rw [p'.parts_sum, q'.parts_sum] at hwb
    rw [p''.parts_sum, q''.parts_sum] at hwc
    have hww : w = w₁ := by
      apply Fin.ext
      have := a.isLt; have := a₁.isLt; have := b.isLt; have := b₁.isLt
      omega
    subst w₁
    have haa : a = a₁ := Fin.ext hwa
    subst a₁
    have hbb : b = b₁ := Fin.ext hwb
    subst b₁
    rw [Nat.Partition.ext e₀, Nat.Partition.ext e₁, Nat.Partition.ext e₂]
  · rintro ⟨n,p,hp⟩
    have hg : good (k+2) n.val p := (Finset.mem_filter.mp hp).2
    let a := splitParts (k+2) 0 p.parts
    let b := splitParts (k+2) 1 p.parts
    let c := splitParts (k+2) 2 p.parts
    let w := a.sum+b.sum+c.sum
    have ha := split_pos (k+2) 0 hk p.parts hg
    have hb := split_pos (k+2) 1 hk p.parts hg
    have hc := split_pos (k+2) 2 hk p.parts hg
    have hcombine : combine (k+2) a b c = p.parts := combine_splits (k+2) hk p.parts hg
    have hw : (p.parts.map (partWeight (k+2))).sum = w := by
      rw [← hcombine, combine_weight _ hk _ _ _ ha hb hc]
    have hlo := (multiset_weight_bounds hk p.parts hg).1
    rw [p.parts_sum, hw, show k+2-1 = k+1 by omega] at hlo
    have hwr : w ≤ r := by
      by_contra! hh
      have hle := (Nat.mul_le_mul_left (k+1) (show r+1 ≤ w by omega)).trans hlo
      have hn := n.isLt
      have hgap := gap_width k r
      unfold plateauStart plateauNext at hgap
      omega
    let W : Fin (r+1) := ⟨w, by omega⟩
    let A : Fin (W.val+1) := ⟨a.sum, by change a.sum < w+1; dsimp only [w]; omega⟩
    let B : Fin (W.val+1-A.val) := ⟨b.sum, by change b.sum < w+1-a.sum; dsimp only [w]; omega⟩
    have hcs : c.sum = W.val-A.val-B.val := by change c.sum = w-a.sum-b.sum; dsimp only [w]; omega
    refine ⟨⟨W,A,B,⟨a,fun h => ha _ h,rfl⟩,⟨b,fun h => hb _ h,rfl⟩,⟨c,fun h => hc _ h,hcs⟩⟩, ?_⟩
    apply goodBelow_ext
    exact hcombine

lemma column_sum (k N : ℕ) (hk : 1 ≤ k) :
    T N k = ∑ n ∈ Finset.range (N+1), (restrictedSeries (k+2)).coeff n := by
  have hz : T 0 k = 1 := (T.eq_def 0 k).trans (if_pos rfl)
  induction N with
  | zero =>
    rw [Finset.sum_range_one, restricted_eq_diff k hk, sub_mul, one_mul, map_sub,
      ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', if_neg (by omega), sub_zero]
    exact (coeff_mk 0 (fun n => T n k)).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, diff_coeff k N hk]
    ring

lemma level_formula (k r : ℕ) (hr : 2*r < k) : T (plateauStart k r) k = (a210843 r : ℤ) := by
  classical
  have hc := Fintype.card_congr (Equiv.ofBijective _ (encodeChoice_bij k r hr))
  have hgood : Fintype.card (GoodBelow (k+2) ((k+3)*r)) =
      ∑ n ∈ Finset.range ((k+3)*r+1), (goodParts (k+2) n).card := by
    simp only [GoodBelow, Fintype.card_sigma, Fintype.card_coe]
    exact Fin.sum_univ_eq_sum_range (fun n => (goodParts (k+2) n).card) ((k+3)*r+1)
  have hcolors : Fintype.card (ColorChoices r) = a210843 r := by
    have hinner (w a : ℕ) :
        (∑ b : Fin (w+1-a), Fintype.card (Nat.Partition a) *
          (Fintype.card (Nat.Partition b.val) * Fintype.card (Nat.Partition (w-a-b.val)))) =
        ∑ b ∈ Finset.range (w+1-a), Fintype.card (Nat.Partition a) *
          Fintype.card (Nat.Partition b) * Fintype.card (Nat.Partition (w-a-b)) := by
      simp only [mul_assoc]
      exact Fin.sum_univ_eq_sum_range (fun b => Fintype.card (Nat.Partition a) *
        (Fintype.card (Nat.Partition b) * Fintype.card (Nat.Partition (w-a-b)))) (w+1-a)
    have hmiddle (w : ℕ) :
        (∑ a : Fin (w+1), ∑ b : Fin (w+1-a.val), Fintype.card (Nat.Partition a.val) *
          (Fintype.card (Nat.Partition b.val) * Fintype.card (Nat.Partition (w-a.val-b.val)))) = a000716 w := by
      simp_rw [hinner]
      exact Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range (w+1-a),
        Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition b) *
          Fintype.card (Nat.Partition (w-a-b))) (w+1)
    simp only [ColorChoices, Fintype.card_sigma, Fintype.card_prod, a210843]
    simp_rw [hmiddle]
    exact Fin.sum_univ_eq_sum_range a000716 (r+1)
  rw [column_sum k _ (by omega), plateauStart]
  simp_rw [coeff_restricted]
  push_cast [← Nat.cast_sum]
  exact_mod_cast hgood.symm.trans (hc.symm.trans hcolors)

end OMA.PolygonalBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a195825.main := by
  exact OMA.PolygonalPlateaus.target_of_jumps_and_levels OMA.PolygonalBridge.column_jumps
    OMA.PolygonalBridge.level_formula

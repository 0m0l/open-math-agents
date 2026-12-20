import OMAReductions.R_arxiv_2410_19186_R1_H2_R1

/-!
Reduce the classification of Cooper-Huber-Opoku (arXiv:2410.19186, Conjecture 5.1)
rational primitives to two elementary integer binomial sum nonvanishing statements:
H1 (single negative exponent with b >= 2) and H2 (two negative exponents a, d <= -2
with b, c >= 2). All other sign configurations and b in {0, 1} cases are eliminated
using the Klein four-group Mobius symmetry, exact polynomial/power-series residue
extraction, alternating-sum sign bounds, and 2-adic valuations.
-/

namespace RFTheory

open Polynomial

private noncomputable def rfP (a b c : ℤ) : Prop :=
  let k : RatFunc ℂ := RatFunc.X
  ∃ P Q : ℂ[X], Q ≠ 0 ∧ algebraMap ℂ[X] (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
    ((1 - k ^ 2) ^ a * (1 + k - k ^ 2) ^ b * (1 - 4 * k - k ^ 2) ^ c / k ^ (a + b + c + 1)) *
      algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2)

end RFTheory

namespace RFCommon

private def zbinom (b : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ b then (Nat.choose b.toNat k : ℤ)
  else (-1 : ℤ) ^ k * (Nat.choose (k + (-b).toNat - 1) k : ℤ)

private def resSum (n : ℕ) (b c : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
      ∑ k ∈ Finset.range (n - 2 * j + 1),
        zbinom b (n - 2 * j - k) * zbinom c k * (-4 : ℤ) ^ k

end RFCommon

namespace RFInd
open Polynomial

private lemma rfI_span_exists_antideriv (D : ℂ[X]) (B : ℕ) (h : ℂ[X])
    (hmem : h ∈ Submodule.span ℂ (Set.range fun i : Fin (B + 1) =>
      ((X : ℂ[X]) ^ (i : ℕ)).derivative * D - X ^ (i : ℕ) * D.derivative)) :
    ∃ A : ℂ[X], A.derivative * D - A * D.derivative = h := by
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact ⟨X ^ (i : ℕ), rfl⟩
  | zero =>
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Ax, hAx⟩
    rcases ihy with ⟨Ay, hAy⟩
    refine ⟨Ax + Ay, ?_⟩
    rw [derivative_add]
    linear_combination hAx + hAy
  | smul c x _ ihx =>
    rcases ihx with ⟨Ax, hAx⟩
    refine ⟨C c * Ax, ?_⟩
    rw [derivative_C_mul, Polynomial.smul_eq_C_mul]
    linear_combination C c * hAx

theorem span_to_rfP (a b c : ℤ) :
    let k : RatFunc ℂ := RatFunc.X
    let f := (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
      (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)
    let D := f.denom
    let B := max D.natDegree (f.num.natDegree + 1)
    f.num * D ∈ Submodule.span ℂ (Set.range fun i : Fin (B + 1) =>
      ((X : ℂ[X]) ^ (i : ℕ)).derivative * D - X ^ (i : ℕ) * D.derivative) →
    RFTheory.rfP a b c := by
  intro k f D B hmem
  obtain ⟨A, hA⟩ := rfI_span_exists_antideriv D B (f.num * D) hmem
  refine ⟨A, D, RatFunc.denom_ne_zero f, ?_⟩
  rw [hA, map_mul, map_pow]
  have hD0 : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hf : f = algebraMap ℂ[X] (RatFunc ℂ) f.num / algebraMap ℂ[X] (RatFunc ℂ) D :=
    (RatFunc.num_div_denom f).symm
  change algebraMap ℂ[X] (RatFunc ℂ) f.num * algebraMap ℂ[X] (RatFunc ℂ) D =
    f * algebraMap ℂ[X] (RatFunc ℂ) D ^ 2
  conv_rhs => rw [hf]
  field_simp [hD0]

private lemma rfI_X_dvd_of_coeff_zero {p : ℂ[X]} (hp : p.coeff 0 = 0) :
    (X : ℂ[X]) ∣ p := by
  rw [show (X : ℂ[X]) = X - C 0 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
      ← Polynomial.coeff_zero_eq_eval_zero]
  exact hp

private lemma rfI_factor_X_aux : ∀ d : ℕ, ∀ Q : ℂ[X], Q.natDegree ≤ d → Q ≠ 0 →
    ∃ (r : ℕ) (Q₀ : ℂ[X]), Q₀.coeff 0 ≠ 0 ∧ Q = X ^ r * Q₀ := by
  intro d
  induction d with
  | zero =>
    intro Q hd hQ
    refine ⟨0, Q, ?_, by simp⟩
    intro hc
    have hq := Polynomial.eq_C_of_natDegree_le_zero hd
    rw [hq] at hc hQ
    simp only [coeff_C_zero] at hc
    exact hQ (by simp [hc])
  | succ d ih =>
    intro Q hd hQ
    by_cases hc : Q.coeff 0 = 0
    · obtain ⟨Q', hQ'⟩ := rfI_X_dvd_of_coeff_zero hc
      have hQ'0 : Q' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ'
        exact hQ hQ'
      have hdeg : Q'.natDegree ≤ d := by
        have h1 : Q.natDegree = Q'.natDegree + 1 := by
          rw [hQ', Polynomial.natDegree_X_mul hQ'0]
        omega
      obtain ⟨r, Q₀, h0, heq⟩ := ih Q' hdeg hQ'0
      refine ⟨r + 1, Q₀, h0, ?_⟩
      rw [hQ', heq, pow_succ']
      ring
    · exact ⟨0, Q, hc, by simp⟩

private lemma rfI_mul_X_deriv (r : ℕ) (P Q₀ : ℂ[X]) :
    X * (P.derivative * (X ^ r * Q₀) - P * (X ^ r * Q₀).derivative) =
      X ^ r * (X * P.derivative * Q₀ - (r : ℂ[X]) * P * Q₀ - X * P * Q₀.derivative) := by
  cases r with
  | zero =>
    simp
    ring
  | succ k =>
    simp only [derivative_mul, derivative_pow, derivative_X, mul_one, Nat.add_sub_cancel,
      Nat.cast_succ, map_add, map_one, map_natCast]
    ring

private lemma rfI_geom_mul (A : ℂ[X]) (N : ℕ) :
    A * (∑ j ∈ Finset.range (N + 1), (1 - A) ^ j) = 1 - (1 - A) ^ (N + 1) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma rfI_coeff_eq_zero_of_X_pow_dvd {p : ℂ[X]} {m k : ℕ}
    (h : (X : ℂ[X]) ^ m ∣ p) (hk : k < m) : p.coeff k = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hk]

private lemma rfI_X_pow_dvd_of_coeff_zero_one {A : ℂ[X]} (hA : A.coeff 0 = 1) (m : ℕ) :
    (X : ℂ[X]) ^ m ∣ (1 - A) ^ m := by
  apply pow_dvd_pow_of_dvd
  apply rfI_X_dvd_of_coeff_zero
  simp [hA]

theorem basic {P Q F G : ℂ[X]} {n : ℕ} (hQ : Q ≠ 0) (hG : G.coeff 0 = 1)
    (h : (P.derivative * Q - P * Q.derivative) * (X ^ (n + 1) * G) = F * Q ^ 2) :
    (F * ∑ j ∈ Finset.range (n + 1), (1 - G) ^ j).coeff n = 0 := by
  obtain ⟨r, Q₀, hQ0c, rfl⟩ := rfI_factor_X_aux Q.natDegree Q le_rfl hQ
  set c : ℂ := (Q₀.coeff 0)⁻¹
  set Q₁ : ℂ[X] := C c * Q₀
  set P₁ : ℂ[X] := C c * P
  have hQ1c : Q₁.coeff 0 = 1 := by
    simp [Q₁, c, inv_mul_cancel₀ hQ0c]
  have h1 : (P₁.derivative * (X ^ r * Q₁) - P₁ * (X ^ r * Q₁).derivative) *
      (X ^ (n + 1) * G) = F * (X ^ r * Q₁) ^ 2 := by
    have hl : (P₁.derivative * (X ^ r * Q₁) - P₁ * (X ^ r * Q₁).derivative) =
        C (c ^ 2) * (P.derivative * (X ^ r * Q₀) - P * (X ^ r * Q₀).derivative) := by
      simp only [P₁, Q₁, derivative_mul, derivative_C, zero_mul, zero_add, map_pow]
      ring
    have hr : (X ^ r * Q₁) ^ 2 = C (c ^ 2) * (X ^ r * Q₀) ^ 2 := by
      simp only [Q₁, map_pow]
      ring
    rw [hl, hr]
    linear_combination C (c ^ 2) * h
  have h2 : X ^ r * (G * X ^ (n + 1) *
      (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative)) =
      X ^ r * (F * X ^ (r + 1) * Q₁ ^ 2) := by
    have hX := congrArg (fun p : ℂ[X] => X * p) h1
    have hmul : X * ((P₁.derivative * (X ^ r * Q₁) - P₁ * (X ^ r * Q₁).derivative) *
        (X ^ (n + 1) * G)) =
        (X * (P₁.derivative * (X ^ r * Q₁) - P₁ * (X ^ r * Q₁).derivative)) *
        (X ^ (n + 1) * G) := by ring
    rw [hmul, rfI_mul_X_deriv] at hX
    calc
      X ^ r * (G * X ^ (n + 1) *
          (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative))
          = X ^ r * (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative) *
            (X ^ (n + 1) * G) := by ring
      _ = X * (F * (X ^ r * Q₁) ^ 2) := hX
      _ = X ^ r * (F * X ^ (r + 1) * Q₁ ^ 2) := by ring
  have hXr0 : (X : ℂ[X]) ^ r ≠ 0 := pow_ne_zero r X_ne_zero
  have h3 : G * X ^ (n + 1) *
      (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative) =
      F * X ^ (r + 1) * Q₁ ^ 2 := mul_left_cancel₀ hXr0 h2
  set N : ℕ := n + r + 2
  set SG : ℂ[X] := ∑ j ∈ Finset.range (N + 1), (1 - G) ^ j
  set SQ : ℂ[X] := ∑ j ∈ Finset.range (N + 1), (1 - Q₁) ^ j
  have hGSG : G * SG - 1 = -((1 - G) ^ (N + 1)) := by
    rw [rfI_geom_mul G N]
    ring
  have hQSQ : Q₁ * SQ - 1 = -((1 - Q₁) ^ (N + 1)) := by
    rw [rfI_geom_mul Q₁ N]
    ring
  have hdGSG : (X : ℂ[X]) ^ (N + 1) ∣ (G * SG - 1) := by
    rw [hGSG, dvd_neg]
    exact rfI_X_pow_dvd_of_coeff_zero_one hG (N + 1)
  have hdQSQ : (X : ℂ[X]) ^ (N + 1) ∣ (Q₁ * SQ - 1) := by
    rw [hQSQ, dvd_neg]
    exact rfI_X_pow_dvd_of_coeff_zero_one hQ1c (N + 1)
  have hdQSQ' : (X : ℂ[X]) ^ N ∣ (Q₁.derivative * SQ + Q₁ * SQ.derivative) := by
    have hder := congrArg Polynomial.derivative (rfI_geom_mul Q₁ N)
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_pow,
      Nat.add_sub_cancel, zero_sub] at hder
    rw [hder]
    have hpow : (X : ℂ[X]) ^ N ∣ (1 - Q₁) ^ N := rfI_X_pow_dvd_of_coeff_zero_one hQ1c N
    have hrew : -(C ((N + 1 : ℕ) : ℂ) * (1 - Q₁) ^ N * -Q₁.derivative) =
        (1 - Q₁) ^ N * (C ((N + 1 : ℕ) : ℂ) * Q₁.derivative) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_left hpow _
  set H : ℂ[X] := P₁ * SQ
  have hH_id : SQ ^ 2 * (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative) =
      (Q₁ * SQ) * (X * H.derivative - (r : ℂ[X]) * H) -
        X * P₁ * SQ * (Q₁.derivative * SQ + Q₁ * SQ.derivative) := by
    simp only [H, derivative_mul]
    ring
  have hdiff_eq : F * SG * X ^ (r + 1) - X ^ (n + 1) * (X * H.derivative - (r : ℂ[X]) * H) =
      -(F * SG * X ^ (r + 1) * (Q₁ * SQ + 1)) * (Q₁ * SQ - 1) +
        (X ^ (n + 1) * SQ ^ 2 *
          (X * P₁.derivative * Q₁ - (r : ℂ[X]) * P₁ * Q₁ - X * P₁ * Q₁.derivative)) *
          (G * SG - 1) +
        (X ^ (n + 1) * (X * H.derivative - (r : ℂ[X]) * H)) * (Q₁ * SQ - 1) -
        (X ^ (n + 1) * P₁ * SQ) * (X * (Q₁.derivative * SQ + Q₁ * SQ.derivative)) := by
    have h3' := congrArg (fun p : ℂ[X] => SG * SQ ^ 2 * p) h3
    linear_combination -h3' + X ^ (n + 1) * hH_id
  have hd_diff : (X : ℂ[X]) ^ (N + 1) ∣
      (F * SG * X ^ (r + 1) - X ^ (n + 1) * (X * H.derivative - (r : ℂ[X]) * H)) := by
    rw [hdiff_eq]
    have hd4 : (X : ℂ[X]) ^ (N + 1) ∣ (X * (Q₁.derivative * SQ + Q₁ * SQ.derivative)) := by
      rw [pow_succ']
      exact mul_dvd_mul_left X hdQSQ'
    exact dvd_sub
      (dvd_add
        (dvd_add (dvd_mul_of_dvd_right hdQSQ _) (dvd_mul_of_dvd_right hdGSG _))
        (dvd_mul_of_dvd_right hdQSQ _))
      (dvd_mul_of_dvd_right hd4 _)
  have hcoeff_zero := rfI_coeff_eq_zero_of_X_pow_dvd hd_diff (k := n + r + 1) (by omega)
  rw [coeff_sub, sub_eq_zero] at hcoeff_zero
  have hlhs : (F * SG * X ^ (r + 1)).coeff (n + r + 1) = (F * SG).coeff n := by
    rw [show n + r + 1 = n + (r + 1) by omega, Polynomial.coeff_mul_X_pow]
  have hrhs : (X ^ (n + 1) * (X * H.derivative - (r : ℂ[X]) * H)).coeff (n + r + 1) = 0 := by
    have hXd : (X * H.derivative).coeff r = (r : ℂ) * H.coeff r := by
      cases r with
      | zero => simp
      | succ r =>
        simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        ring
    rw [show n + r + 1 = r + (n + 1) by omega, Polynomial.coeff_X_pow_mul,
      coeff_sub, hXd, show ((r : ℂ[X]) * H) = C (r : ℂ) * H by simp,
      coeff_C_mul]
    ring
  rw [hlhs, hrhs] at hcoeff_zero
  have htrunc : (F * SG).coeff n = (F * ∑ j ∈ Finset.range (n + 1), (1 - G) ^ j).coeff n := by
    have hsplit : SG = (∑ j ∈ Finset.range (n + 1), (1 - G) ^ j) +
        ∑ j ∈ Finset.Ico (n + 1) (N + 1), (1 - G) ^ j := by
      simp only [SG]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ N + 1)]
    rw [hsplit, mul_add, coeff_add]
    have htail : (F * ∑ j ∈ Finset.Ico (n + 1) (N + 1), (1 - G) ^ j).coeff n = 0 := by
      apply rfI_coeff_eq_zero_of_X_pow_dvd _ (by omega : n < n + 1)
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro j hj
      have hjge : n + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact dvd_trans (rfI_X_pow_dvd_of_coeff_zero_one hG (n + 1)) (pow_dvd_pow (1 - G) hjge)
    rw [htail, add_zero]
  exact htrunc.symm.trans hcoeff_zero

-- 2-adic and base lemmas on RFCommon.resSum

private lemma rfI_zbinom_zero_right (b : ℤ) : RFCommon.zbinom b 0 = 1 := by
  unfold RFCommon.zbinom
  split_ifs <;> simp

theorem resSum_zero (b c : ℤ) : RFCommon.resSum 0 b c = 1 := by
  unfold RFCommon.resSum
  simp [rfI_zbinom_zero_right]

private lemma rfI_zbinom_zero (k : ℕ) :
    RFCommon.zbinom 0 k = if k = 0 then 1 else 0 := by
  unfold RFCommon.zbinom
  simp only [le_refl, ↓reduceIte, Int.toNat_zero]
  cases k with
  | zero => simp
  | succ k => simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]

private lemma rfI_zbinom_one (k : ℕ) :
    RFCommon.zbinom 1 k = if k = 0 ∨ k = 1 then 1 else 0 := by
  unfold RFCommon.zbinom
  simp only [show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, Int.toNat_one]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have hlt : 1 < k + 2 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma rfI_zbinom_nat (b k : ℕ) :
    RFCommon.zbinom (b : ℤ) k = (Nat.choose b k : ℤ) := by
  unfold RFCommon.zbinom
  simp

private lemma rfI_resSum_b0_eq (n c : ℕ) :
    RFCommon.resSum n 0 (c : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
          ((Nat.choose c (n - 2 * j) : ℤ) * (-4 : ℤ) ^ (n - 2 * j)) := by
  unfold RFCommon.resSum
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Finset.sum_eq_single (n - 2 * j)]
  · simp [rfI_zbinom_zero, rfI_zbinom_nat]
  · intro k hk hne
    have hle : k ≤ n - 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpos : n - 2 * j - k ≠ 0 := by omega
    simp [rfI_zbinom_zero, hpos]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private lemma rfI_resSum_b1_eq (n c : ℕ) (hn : 1 ≤ n) :
    RFCommon.resSum n 1 (c : ℤ) =
      RFCommon.resSum n 0 (c : ℤ) + RFCommon.resSum (n - 1) 0 (c : ℤ) := by
  rw [rfI_resSum_b0_eq n c, rfI_resSum_b0_eq (n - 1) c]
  unfold RFCommon.resSum
  have h1 : ∀ j ∈ Finset.range (n / 2 + 1),
      (∑ k ∈ Finset.range (n - 2 * j + 1),
        RFCommon.zbinom 1 (n - 2 * j - k) * RFCommon.zbinom (c : ℤ) k * (-4 : ℤ) ^ k) =
      (Nat.choose c (n - 2 * j) : ℤ) * (-4 : ℤ) ^ (n - 2 * j) +
        if 2 * j < n then (Nat.choose c (n - 1 - 2 * j) : ℤ) * (-4 : ℤ) ^ (n - 1 - 2 * j) else 0 := by
    intro j hj
    have hjle : 2 * j ≤ n := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    by_cases hlt : 2 * j < n
    · rw [if_pos hlt]
      have hne : n - 2 * j ≠ n - 1 - 2 * j := by omega
      have hmem1 : n - 2 * j ∈ Finset.range (n - 2 * j + 1) :=
        Finset.mem_range.mpr (by omega)
      have hmem2 : n - 1 - 2 * j ∈ Finset.range (n - 2 * j + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset (s₁ := {n - 2 * j, n - 1 - 2 * j})]
      · rw [Finset.sum_pair hne]
        have he2 : n - 2 * j - (n - 1 - 2 * j) = 1 := by omega
        simp [he2, rfI_zbinom_one, rfI_zbinom_nat]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx hnot
        have hxle : x ≤ n - 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hd0 : n - 2 * j - x ≠ 0 := by omega
        have hd1 : n - 2 * j - x ≠ 1 := by omega
        simp [rfI_zbinom_one, hd0, hd1]
    · rw [if_neg hlt, add_zero]
      have heq : n - 2 * j = 0 := by omega
      rw [heq]
      simp [rfI_zbinom_one, rfI_zbinom_nat]
  rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj, mul_add]), Finset.sum_add_distrib]
  congr 1
  by_cases hpar : n % 2 = 0
  · have hr : n / 2 = (n - 1) / 2 + 1 := by omega
    rw [hr, Finset.sum_range_succ]
    have hlast : ¬ (2 * ((n - 1) / 2 + 1) < n) := by omega
    rw [if_neg hlast, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : 2 * j < n := by
      have := Finset.mem_range.mp hj
      omega
    rw [if_pos hjlt]
  · have hr : n / 2 = (n - 1) / 2 := by omega
    rw [hr]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : 2 * j < n := by
      have := Finset.mem_range.mp hj
      omega
    rw [if_pos hjlt]

theorem resSum_b0_c0 {a : ℕ} (h : RFCommon.resSum a 0 0 = 0) : ∃ m : ℕ, a = 2 * m + 1 := by
  have h' : RFCommon.resSum a 0 ((0 : ℕ) : ℤ) = 0 := h
  rw [rfI_resSum_b0_eq] at h'
  by_cases he : a % 2 = 0
  · exfalso
    set m := a / 2
    have ha : a = 2 * m := by omega
    rw [Finset.sum_eq_single m] at h'
    · have h0 : a - 2 * m = 0 := by omega
      rw [h0] at h'
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h'
      have hpos : (Nat.choose (2 * m) m : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
      have hsign : (-1 : ℤ) ^ m ≠ 0 := by positivity
      exact mul_ne_zero hsign hpos h'
    · intro j hj hne
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpos : 0 < a - 2 * j := by omega
      simp [Nat.choose_eq_zero_of_lt hpos]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · exact ⟨a / 2, by omega⟩

private lemma rfI_choose_mul_succ : ∀ n k : ℕ,
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hL : Nat.choose (n + 1 + 1) (k + 1 + 1) =
          Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      have hR : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      have h1 := ih (k + 1)
      have h2 := ih k
      calc (k + 1 + 1) * Nat.choose (n + 1 + 1) (k + 1 + 1)
          = (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) +
              (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) := by rw [hL]; ring
        _ = (n + 1) * Nat.choose n k + (Nat.choose n k + Nat.choose n (k + 1)) +
              (n + 1) * Nat.choose n (k + 1) := by rw [h2, hR, h1]
        _ = (n + 1 + 1) * (Nat.choose n k + Nat.choose n (k + 1)) := by ring
        _ = (n + 1 + 1) * Nat.choose (n + 1) (k + 1) := by rw [← hR]

private lemma rfI_central_step (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := rfI_choose_mul_succ (2 * k + 1) k
  have h2 := rfI_choose_mul_succ (2 * k) k
  have h3 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1
    omega
  rw [h3] at h2
  have hmul : (k + 1) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma rfI_v2_central_step (k : ℕ) :
    padicValNat 2 (Nat.choose (2 * (k + 1)) (k + 1)) ≤ padicValNat 2 (Nat.choose (2 * k) k) + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos1 : Nat.choose (2 * (k + 1)) (k + 1) ≠ 0 :=
    (Nat.choose_pos (by omega)).ne'
  have hpos0 : Nat.choose (2 * k) k ≠ 0 :=
    (Nat.choose_pos (by omega)).ne'
  have hodd : padicValNat 2 (2 * k + 1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    omega
  have heq := congrArg (padicValNat 2) (rfI_central_step k)
  rw [padicValNat.mul (Nat.succ_ne_zero k) hpos1,
      padicValNat.mul (by positivity) hpos0,
      padicValNat.mul (by decide) (by omega),
      padicValNat.self (by decide : 1 < 2), hodd, add_zero] at heq
  omega

private lemma rfI_v2_central_le_add (j r : ℕ) :
    padicValNat 2 (Nat.choose (2 * (j + r)) (j + r)) ≤ padicValNat 2 (Nat.choose (2 * j) j) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := rfI_v2_central_step (j + r)
    have heq : j + (r + 1) = (j + r) + 1 := by omega
    rw [heq]
    omega

private lemma rfI_v2_choose_odd (c r : ℕ) (hc : 1 ≤ c) :
    padicValNat 2 c ≤ padicValNat 2 (Nat.choose c (2 * r + 1)) ∨ Nat.choose c (2 * r + 1) = 0 := by
  by_cases hz : Nat.choose c (2 * r + 1) = 0
  · exact Or.inr hz
  · left
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmul : (2 * r + 1) * Nat.choose c (2 * r + 1) = c * Nat.choose (c - 1) (2 * r) := by
      have h := rfI_choose_mul_succ (c - 1) (2 * r)
      have hc1 : c - 1 + 1 = c := by omega
      simpa [hc1] using h
    have hch0 : Nat.choose (c - 1) (2 * r) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact (mul_ne_zero (by omega) hz) hmul
    have heq := congrArg (padicValNat 2) hmul
    rw [padicValNat.mul (by omega) hz, padicValNat.mul (by omega) hch0] at heq
    have hodd : padicValNat 2 (2 * r + 1) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      omega
    omega

private lemma rfI_pow_dvd_int_of_le {a : ℤ} {n k : ℕ}
    (h : k ≤ padicValNat 2 n) (ha : a = (n : ℤ) ∨ a = -(n : ℤ)) :
    ((2 : ℤ) ^ k) ∣ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 2 ^ k ∣ n := dvd_trans (pow_dvd_pow 2 h) (pow_padicValNat_dvd)
  have hdZ : ((2 : ℤ) ^ k) ∣ (n : ℤ) := by exact_mod_cast hd
  rcases ha with rfl | rfl
  · exact hdZ
  · exact dvd_neg.mpr hdZ

private lemma rfI_not_pow_dvd_int_succ {a : ℤ} {n : ℕ} (hn : n ≠ 0)
    (ha : a = (n : ℤ) ∨ a = -(n : ℤ)) :
    ¬ (((2 : ℤ) ^ (padicValNat 2 n + 1)) ∣ a) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hd
  have hdZ : ((2 : ℤ) ^ (padicValNat 2 n + 1)) ∣ (n : ℤ) := by
    rcases ha with rfl | rfl
    · exact hd
    · exact dvd_neg.mp hd
  have hdN : 2 ^ (padicValNat 2 n + 1) ∣ n := by exact_mod_cast hdZ
  exact pow_succ_padicValNat_not_dvd hn hdN

private lemma rfI_v2_resSum_b0_even (m c : ℕ) :
    ((2 : ℤ) ^ padicValNat 2 (Nat.choose (2 * m) m)) ∣ RFCommon.resSum (2 * m) 0 (c : ℤ) ∧
    ¬ (((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣ RFCommon.resSum (2 * m) 0 (c : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 (Nat.choose (2 * m) m)
  rw [rfI_resSum_b0_eq, show (2 * m) / 2 = m by omega, Finset.sum_range_succ]
  have hmain_eq : (-1 : ℤ) ^ m * (Nat.choose (2 * m) m : ℤ) *
      ((Nat.choose c (2 * m - 2 * m) : ℤ) * (-4 : ℤ) ^ (2 * m - 2 * m)) =
      (-1 : ℤ) ^ m * (Nat.choose (2 * m) m : ℤ) := by simp
  rw [hmain_eq]
  have htail_dvd : ((2 : ℤ) ^ (v + 1)) ∣
      ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ((Nat.choose c (2 * m - 2 * j) : ℤ) * (-4 : ℤ) ^ (2 * m - 2 * j)) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    set r := m - j
    have hr : 1 ≤ r := by omega
    have h2r : 2 * m - 2 * j = 2 * r := by omega
    have hjr : j + r = m := by omega
    rw [h2r]
    have hvj : v ≤ padicValNat 2 (Nat.choose (2 * j) j) + r := by
      simpa [v, hjr] using rfI_v2_central_le_add j r
    have hdj : ((2 : ℤ) ^ padicValNat 2 (Nat.choose (2 * j) j)) ∣ (Nat.choose (2 * j) j : ℤ) := by
      exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := Nat.choose (2 * j) j))
    have hd4 : ((2 : ℤ) ^ (4 * r)) ∣ ((-4 : ℤ) ^ (2 * r)) := by
      have h4 : (-4 : ℤ) ^ (2 * r) = (2 : ℤ) ^ (4 * r) := by
        rw [show (-4 : ℤ) ^ (2 * r) = ((-4 : ℤ) ^ 2) ^ r by rw [← pow_mul],
            show (-4 : ℤ) ^ 2 = (2 : ℤ) ^ 4 by decide, ← pow_mul]
      rw [h4]
    have hdprod : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * j) j) + 4 * r)) ∣
        ((Nat.choose (2 * j) j : ℤ) * (-4 : ℤ) ^ (2 * r)) := by
      rw [pow_add]
      exact mul_dvd_mul hdj hd4
    have hdterm : ((2 : ℤ) ^ (v + 1)) ∣
        ((Nat.choose (2 * j) j : ℤ) * (-4 : ℤ) ^ (2 * r)) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdprod
    have hrearr : (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ((Nat.choose c (2 * r) : ℤ) * (-4 : ℤ) ^ (2 * r)) =
        ((-1 : ℤ) ^ j * (Nat.choose c (2 * r) : ℤ)) *
        ((Nat.choose (2 * j) j : ℤ) * (-4 : ℤ) ^ (2 * r)) := by ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right hdterm _
  have hm_ne : Nat.choose (2 * m) m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm_pm : (-1 : ℤ) ^ m * (Nat.choose (2 * m) m : ℤ) = (Nat.choose (2 * m) m : ℤ) ∨
      (-1 : ℤ) ^ m * (Nat.choose (2 * m) m : ℤ) = -(Nat.choose (2 * m) m : ℤ) := by
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]
  constructor
  · exact dvd_add (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) htail_dvd)
      (rfI_pow_dvd_int_of_le le_rfl hm_pm)
  · intro hbad
    have hm_dvd := (dvd_add_right htail_dvd).mp hbad
    exact rfI_not_pow_dvd_int_succ hm_ne hm_pm hm_dvd

private lemma rfI_v2_resSum_b0_odd (m c : ℕ) (hc : 1 ≤ c) :
    ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + padicValNat 2 c + 2)) ∣
      RFCommon.resSum (2 * m + 1) 0 (c : ℤ) ∧
    ¬ (((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + padicValNat 2 c + 3)) ∣
      RFCommon.resSum (2 * m + 1) 0 (c : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M := Nat.choose (2 * m) m * c * 4
  have hMne : M ≠ 0 := by
    have h1 : Nat.choose (2 * m) m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    positivity
  have hvM : padicValNat 2 M = padicValNat 2 (Nat.choose (2 * m) m) + padicValNat 2 c + 2 := by
    have h1 : Nat.choose (2 * m) m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have h4 : padicValNat 2 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, padicValNat.prime_pow]
    simp only [M]
    rw [padicValNat.mul (mul_ne_zero h1 (by omega)) (by decide),
        padicValNat.mul h1 (by omega), h4]
  set v := padicValNat 2 M
  rw [← hvM]
  rw [rfI_resSum_b0_eq, show (2 * m + 1) / 2 = m by omega, Finset.sum_range_succ]
  have hmain_eq : (-1 : ℤ) ^ m * (Nat.choose (2 * m) m : ℤ) *
      ((Nat.choose c (2 * m + 1 - 2 * m) : ℤ) * (-4 : ℤ) ^ (2 * m + 1 - 2 * m)) =
      -((-1 : ℤ) ^ m * (M : ℤ)) := by
    have h1 : 2 * m + 1 - 2 * m = 1 := by omega
    rw [h1, Nat.choose_one_right]
    simp only [M, pow_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hmain_eq]
  have htail_dvd : ((2 : ℤ) ^ (v + 1)) ∣
      ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ((Nat.choose c (2 * m + 1 - 2 * j) : ℤ) * (-4 : ℤ) ^ (2 * m + 1 - 2 * j)) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    set r := m - j
    have hr : 1 ≤ r := by omega
    have h2r : 2 * m + 1 - 2 * j = 2 * r + 1 := by omega
    have hjr : j + r = m := by omega
    rw [h2r]
    rcases rfI_v2_choose_odd c r hc with hvc | hch0
    · have hvj : padicValNat 2 (Nat.choose (2 * m) m) ≤ padicValNat 2 (Nat.choose (2 * j) j) + r := by
        simpa [hjr] using rfI_v2_central_le_add j r
      have hdj : ((2 : ℤ) ^ padicValNat 2 (Nat.choose (2 * j) j)) ∣ (Nat.choose (2 * j) j : ℤ) := by
        exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := Nat.choose (2 * j) j))
      have hdc : ((2 : ℤ) ^ padicValNat 2 c) ∣ (Nat.choose c (2 * r + 1) : ℤ) := by
        exact_mod_cast dvd_trans (pow_dvd_pow 2 hvc) (pow_padicValNat_dvd (p := 2))
      have hd4 : ((2 : ℤ) ^ (4 * r + 2)) ∣ ((-4 : ℤ) ^ (2 * r + 1)) := by
        have h4 : (-4 : ℤ) ^ (2 * r + 1) = -((2 : ℤ) ^ (4 * r + 2)) := by
          rw [pow_succ, show (-4 : ℤ) ^ (2 * r) = ((-4 : ℤ) ^ 2) ^ r by rw [← pow_mul],
              show (-4 : ℤ) ^ 2 = (2 : ℤ) ^ 4 by decide, ← pow_mul]
          ring
        rw [h4]
        exact dvd_neg.mpr dvd_rfl
      have hdprod : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * j) j) + padicValNat 2 c + (4 * r + 2))) ∣
          ((Nat.choose (2 * j) j : ℤ) * (Nat.choose c (2 * r + 1) : ℤ) * (-4 : ℤ) ^ (2 * r + 1)) := by
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul hdj hdc) hd4
      have hdterm : ((2 : ℤ) ^ (v + 1)) ∣
          ((Nat.choose (2 * j) j : ℤ) * (Nat.choose c (2 * r + 1) : ℤ) * (-4 : ℤ) ^ (2 * r + 1)) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdprod
      have hrearr : (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
          ((Nat.choose c (2 * r + 1) : ℤ) * (-4 : ℤ) ^ (2 * r + 1)) =
          (-1 : ℤ) ^ j *
            ((Nat.choose (2 * j) j : ℤ) * (Nat.choose c (2 * r + 1) : ℤ) * (-4 : ℤ) ^ (2 * r + 1)) := by
        ring
      rw [hrearr]
      exact dvd_mul_of_dvd_right hdterm _
    · simp [hch0]
  have hM_pm : -((-1 : ℤ) ^ m * (M : ℤ)) = (M : ℤ) ∨ -((-1 : ℤ) ^ m * (M : ℤ)) = -(M : ℤ) := by
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]
  constructor
  · exact dvd_add (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) htail_dvd)
      (rfI_pow_dvd_int_of_le le_rfl hM_pm)
  · intro hbad
    rw [show padicValNat 2 (Nat.choose (2 * m) m) + padicValNat 2 c + 3 = v + 1 by omega] at hbad
    have hM_dvd := (dvd_add_right htail_dvd).mp hbad
    exact rfI_not_pow_dvd_int_succ hMne hM_pm hM_dvd

theorem resSum_b0_ne_zero {n c : ℕ} (hc : 1 ≤ c) :
    RFCommon.resSum n 0 (c : ℤ) ≠ 0 := by
  intro hz
  by_cases hp : n % 2 = 0
  · set m := n / 2
    have h2 : n = 2 * m := by omega
    rw [h2] at hz
    have hnot := (rfI_v2_resSum_b0_even m c).2
    rw [hz] at hnot
    exact hnot (dvd_zero _)
  · set m := n / 2
    have h2 : n = 2 * m + 1 := by omega
    rw [h2] at hz
    have hnot := (rfI_v2_resSum_b0_odd m c hc).2
    rw [hz] at hnot
    exact hnot (dvd_zero _)

theorem resSum_b1_ne_zero {n c : ℕ} (hn : 1 ≤ n) :
    RFCommon.resSum n 1 (c : ℤ) ≠ 0 := by
  rw [rfI_resSum_b1_eq n c hn]
  by_cases hc : c = 0
  · subst hc
    by_cases hp : n % 2 = 0
    · set m := n / 2
      have h1 : n = 2 * m := by omega
      have hodd : RFCommon.resSum (n - 1) 0 ((0 : ℕ) : ℤ) = 0 := by
        rw [rfI_resSum_b0_eq]
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        have hpos : 0 < n - 1 - 2 * j := by omega
        simp [Nat.choose_eq_zero_of_lt hpos]
      rw [hodd, add_zero, h1]
      intro hz
      have hnot := (rfI_v2_resSum_b0_even m 0).2
      rw [hz] at hnot
      exact hnot (dvd_zero _)
    · set m := n / 2
      have h2 : n - 1 = 2 * m := by omega
      have hodd : RFCommon.resSum n 0 ((0 : ℕ) : ℤ) = 0 := by
        rw [rfI_resSum_b0_eq]
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        have hpos : 0 < n - 2 * j := by omega
        simp [Nat.choose_eq_zero_of_lt hpos]
      rw [hodd, zero_add, h2]
      intro hz
      have hnot := (rfI_v2_resSum_b0_even m 0).2
      rw [hz] at hnot
      exact hnot (dvd_zero _)
  · have hc1 : 1 ≤ c := by omega
    intro hz
    by_cases hp : n % 2 = 0
    · set m := n / 2
      have hm1 : 1 ≤ m := by omega
      have h1 : n = 2 * m := by omega
      have h2 : n - 1 = 2 * (m - 1) + 1 := by omega
      rw [h2, h1] at hz
      have hev := (rfI_v2_resSum_b0_even m c).2
      have hod := (rfI_v2_resSum_b0_odd (m - 1) c hc1).1
      have hstep : padicValNat 2 (Nat.choose (2 * m) m) ≤
          padicValNat 2 (Nat.choose (2 * (m - 1)) (m - 1)) + 1 := by
        simpa [show m - 1 + 1 = m by omega] using rfI_v2_central_step (m - 1)
      have hod' : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * (m - 1) + 1) 0 (c : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hod
      have h0 : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * m) 0 (c : ℤ) + RFCommon.resSum (2 * (m - 1) + 1) 0 (c : ℤ) := by
        rw [hz]
        exact dvd_zero _
      have hbad : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * m) 0 (c : ℤ) :=
        (dvd_add_left hod').mp h0
      exact hev hbad
    · set m := n / 2
      have h1 : n = 2 * m + 1 := by omega
      have h2 : n - 1 = 2 * m := by omega
      rw [h2, h1] at hz
      have hev := (rfI_v2_resSum_b0_even m c).2
      have hod := (rfI_v2_resSum_b0_odd m c hc1).1
      have hod' : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * m + 1) 0 (c : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hod
      have h0 : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * m + 1) 0 (c : ℤ) + RFCommon.resSum (2 * m) 0 (c : ℤ) := by
        rw [hz]
        exact dvd_zero _
      have hbad : ((2 : ℤ) ^ (padicValNat 2 (Nat.choose (2 * m) m) + 1)) ∣
          RFCommon.resSum (2 * m) 0 (c : ℤ) :=
        (dvd_add_right hod').mp h0
      exact hev hbad

end RFInd

namespace RFComp
open Polynomial
noncomputable section

private def node (a b c : ℤ) : ℤ[X] :=
  (1-X^2)^a.toNat * (1+X-X^2)^b.toNat * (1-4*X-X^2)^c.toNat

private def res (a b c : ℤ) (n : ℕ) : ℤ :=
  (node a b c * ∑ j ∈ Finset.range (n+1), (1-node (-a) (-b) (-c))^j).coeff n

private lemma unitNode (a b c : ℤ) :
    ((node a b c).map (Int.castRingHom ℂ)).coeff 0 = 1 := by
  rw [coeff_map, coeff_zero_eq_eval_zero]
  simp [node]

private lemma shift {x : RatFunc ℂ} (hx : x ≠ 0) (a : ℤ) :
    x ^ a * x ^ (-a).toNat = x ^ a.toNat := by
  rw [← zpow_natCast, ← zpow_add₀ hx, ← zpow_natCast]
  congr 1
  omega

private lemma paired (a b c : ℤ) :
    let k : RatFunc ℂ := RatFunc.X
    (1-k^2)^a * (1+k-k^2)^b * (1-4*k-k^2)^c *
      algebraMap ℂ[X] (RatFunc ℂ) ((node (-a) (-b) (-c)).map (Int.castRingHom ℂ)) =
      algebraMap ℂ[X] (RatFunc ℂ) ((node a b c).map (Int.castRingHom ℂ)) := by
  have nz (p : ℂ[X]) (h : p.eval 0 = 1) :
      algebraMap ℂ[X] (RatFunc ℂ) p ≠ 0 :=
    RatFunc.algebraMap_ne_zero (fun e => by simp [e] at h)
  have h₁ := nz (1-X^2) (by simp)
  have h₂ := nz (1+X-X^2) (by simp)
  have h₃ := nz (1-4*X-X^2) (by simp)
  rw [_root_.map_sub, _root_.map_one, _root_.map_pow, RatFunc.algebraMap_X] at h₁
  rw [_root_.map_sub, _root_.map_add, _root_.map_one, _root_.map_pow,
      RatFunc.algebraMap_X] at h₂
  rw [_root_.map_sub, _root_.map_sub, _root_.map_one, _root_.map_pow,
      _root_.map_mul, _root_.map_ofNat, RatFunc.algebraMap_X] at h₃
  dsimp only
  simp [node, Polynomial.map_ofNat, _root_.map_ofNat]
  rw [← shift h₁ a, ← shift h₂ b, ← shift h₃ c]
  ring

theorem residual
    (basic : ∀ {P Q F G : ℂ[X]} {n : ℕ}, Q ≠ 0 → G.coeff 0 = 1 →
      (P.derivative * Q - P * Q.derivative) * (X^(n+1) * G) = F * Q^2 →
      (F * ∑ j ∈ Finset.range (n+1), (1-G)^j).coeff n = 0)
    {a b c : ℤ} {n : ℕ} (he : a + b + c = (n:ℤ)) (h : RFTheory.rfP a b c) :
    res a b c n = 0 := by
  obtain ⟨P,Q,hQ,h⟩ := h
  let k : RatFunc ℂ := RatFunc.X
  let ι := Int.castRingHom ℂ
  let F := (node a b c).map ι
  let G := (node (-a) (-b) (-c)).map ι
  have hk : k ≠ 0 := RatFunc.X_ne_zero
  have hh : (P.derivative * Q - P * Q.derivative) * (X^(n+1) * G) = F * Q^2 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [_root_.map_mul, h, _root_.map_mul, _root_.map_pow _ (X : ℂ[X]) (n+1), RatFunc.algebraMap_X,
      _root_.map_mul, he, ← Nat.cast_succ, zpow_natCast]
    let A := algebraMap ℂ[X] (RatFunc ℂ)
    let L := (1-k^2)^a * (1+k-k^2)^b * (1-4*k-k^2)^c
    change L / k^(n+1) * A (Q^2) * (k^(n+1) * A G) = A F * A (Q^2)
    calc
      _ = (L / k^(n+1) * k^(n+1)) * A G * A (Q^2) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hk)]
        exact congrArg (fun y => y * A (Q^2)) (paired a b c)
  have key := basic hQ (unitNode (-a) (-b) (-c)) hh
  have eq : ι (res a b c n) = 0 := by
    unfold res
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_sum]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one]
    exact key
  simpa [ι] using eq

end
end RFComp


namespace RFComp
noncomputable section
open RFCommon

private lemma zb_zero (b : ℤ) : zbinom b 0 = 1 := by
  simp [zbinom]

private lemma zb_pascal (b : ℤ) (k : ℕ) :
    zbinom (b+1) (k+1) = zbinom b k + zbinom b (k+1) := by
  by_cases hb : 0 ≤ b
  · have h : (b+1).toNat = b.toNat + 1 := by omega
    simp [zbinom, hb, show 0 ≤ b+1 by omega, h, Nat.choose_succ_succ]
  by_cases hb' : b = -1
  · subst b
    simp [zbinom, pow_succ]
  have h : ¬ 0 ≤ b+1 := by omega
  have he : k+1+(- (b+1)).toNat-1 = k+(-b).toNat-1 := by omega
  have hf : k+1+(-b).toNat-1 = (k+(-b).toNat-1)+1 := by omega
  rw [zbinom, if_neg h, zbinom, if_neg hb, zbinom, if_neg hb, he, hf,
    Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

private def binS (b h : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => zbinom b n * h^n)

private def cent (n : ℕ) : ℤ :=
  if 2 ∣ n then (-1 : ℤ)^(n/2) * (n.choose (n/2) : ℤ) else 0

private def model (b c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk cent * (binS c (-4) * binS b 1)

private lemma binS_step (b h : ℤ) : binS (b+1) h =
    binS b h + PowerSeries.C h * (binS b h * PowerSeries.X) := by
  ext n
  rw [map_add, PowerSeries.coeff_C_mul, ← pow_one PowerSeries.X,
    PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => simp [binS, zb_zero]
  | succ k =>
    rw [if_pos (by omega), Nat.add_sub_cancel]
    simp only [binS, PowerSeries.coeff_mk, zb_pascal, pow_succ]
    ring

private lemma binS_base (h : ℤ) : binS 0 h = 1 := by
  ext n
  cases n <;> simp [binS, zbinom, PowerSeries.coeff_one]

private lemma model_step_b (b c : ℤ) :
    model (b+1) c = model b c + model b c * PowerSeries.X := by
  unfold model
  rw [binS_step, map_one]
  ring

private lemma model_step_c (b c : ℤ) :
    model b (c+1) = model b c + PowerSeries.C (-4) * (model b c * PowerSeries.X) := by
  unfold model
  rw [binS_step]
  ring

private lemma model_coeff (n : ℕ) (b c : ℤ) :
    PowerSeries.coeff n (model b c) = resSum n b c := by
  have cv (m : ℕ) :
      PowerSeries.coeff m (binS c (-4) * binS b 1) =
      ∑ k ∈ Finset.range (m+1),
        zbinom b (m-k) * zbinom c k * (-4 : ℤ)^k := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k _
    simp only [binS, PowerSeries.coeff_mk, one_pow, mul_one]
    ring
  unfold model resSum
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, cv, cent, ite_mul, zero_mul,
    ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => 2*j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro i _ j _ eq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨k,rfl⟩ := hj.2
    exact ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  · intro j _
    simp

theorem sum_step_b (n : ℕ) (b c : ℤ) :
    resSum (n+1) (b+1) c = resSum (n+1) b c + resSum n b c := by
  simp only [← model_coeff]
  rw [model_step_b, _root_.map_add, ← pow_one (PowerSeries.X : PowerSeries ℤ),
    PowerSeries.coeff_mul_X_pow]

theorem sum_step_c (n : ℕ) (b c : ℤ) :
    resSum (n+1) b (c+1) = resSum (n+1) b c + (-4) * resSum n b c := by
  simp only [← model_coeff]
  rw [model_step_c, _root_.map_add, PowerSeries.coeff_C_mul,
    ← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_mul_X_pow]

end
end RFComp

namespace RFComp
open Polynomial
noncomputable section

private def psunit (p : ℤ[X]) (h : p.eval 0 = 1) : (PowerSeries ℤ)ˣ :=
  ((PowerSeries.isUnit_iff_constantCoeff (φ := (p : PowerSeries ℤ))).mpr
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
            coeff_zero_eq_eval_zero, h]; exact isUnit_one)).unit

private lemma psunit_val (p : ℤ[X]) (h : p.eval 0 = 1) :
    (psunit p h : PowerSeries ℤ) = ↑p := by
  simp [psunit]

private def A := psunit (1-X^2) (by simp)
private def B := psunit (1+X-X^2) (by simp)
private def D := psunit (1-4*X-X^2) (by simp)

private def prodPS (a b c : ℤ) : PowerSeries ℤ := ↑(A^a * B^b * D^c)

private lemma psC (a b c : ℤ) :
    (node a b c : PowerSeries ℤ) = ↑(A^a.toNat * B^b.toNat * D^c.toNat) := by
  simp only [A, B, D, node, Units.val_mul, Units.val_pow_eq_pow_val, psunit_val,
    Polynomial.coe_mul, Polynomial.coe_pow]

private lemma shiftUnit (x : (PowerSeries ℤ)ˣ) (a : ℤ) :
    x ^ a * x ^ (-a).toNat = x ^ a.toNat := by
  rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]
  congr 1
  omega

private lemma ps_eq (a b c : ℤ) :
    prodPS a b c * (node (-a) (-b) (-c) : PowerSeries ℤ) =
    (node a b c : PowerSeries ℤ) := by
  rw [psC, psC, prodPS, ← Units.val_mul]
  congr 1
  rw [← shiftUnit A a, ← shiftUnit B b, ← shiftUnit D c]
  ac_rfl

private lemma ps_step_b (a b c : ℤ) :
    prodPS a (b+1) c = prodPS (a+1) b c + prodPS a b c * PowerSeries.X := by
  have eq : (B : PowerSeries ℤ) = (A : PowerSeries ℤ) + PowerSeries.X := by
    simp only [B,A, psunit_val, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_X]
    ring
  unfold prodPS
  simp only [zpow_add, zpow_one, Units.val_mul, eq]
  ring

private lemma ps_step_c (a b c : ℤ) :
    prodPS a b (c+1) = prodPS (a+1) b c +
       PowerSeries.C (-4) * (prodPS a b c * PowerSeries.X) := by
  have eq : (D : PowerSeries ℤ) = (A : PowerSeries ℤ) + PowerSeries.C (-4) * PowerSeries.X := by
    have e : (4 : ℤ[X]) = C 4 := by simp
    simp only [D,A,psunit_val,e,Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, _root_.map_neg]
    ring
  unfold prodPS
  simp only [zpow_add, zpow_one, Units.val_mul, eq]
  ring

private lemma residualCoeff (a b c : ℤ) (n : ℕ) :
    res a b c n = PowerSeries.coeff n (prodPS a b c) := by
  let V := node (-a) (-b) (-c)
  let S := ∑ j ∈ Finset.range (n+1), (1-V)^j
  have h : V*S = 1-(1-V)^(n+1) := by
    have e : ((1-V)-1)*S = (1-V)^(n+1)-1 := mul_geom_sum (1-V) _
    linear_combination -e
  have hd : (X : ℤ[X]) ∣ (1-V) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [V,node]
  obtain ⟨W,hw⟩ := hd
  have eq : (↑(node a b c * S) : PowerSeries ℤ) = prodPS a b c -
        (prodPS a b c * (↑(W^(n+1)) : PowerSeries ℤ)) * PowerSeries.X^(n+1) := by
    rw [Polynomial.coe_mul, ← ps_eq, mul_assoc]
    change prodPS a b c * ((V : PowerSeries ℤ) * (S : PowerSeries ℤ)) = _
    rw [← Polynomial.coe_mul, h, hw, mul_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  change (node a b c * S).coeff n = _
  rw [← Polynomial.coeff_coe, eq, _root_.map_sub, PowerSeries.coeff_mul_X_pow',
    if_neg (by omega), sub_zero]

end
end RFComp

namespace RFComp
open Polynomial
noncomputable section

private lemma centralCoeff (n : ℕ) :
    ((1-X^2 : ℤ[X])^n).coeff n = cent n := by
  have eq : ((1-X^2 : ℤ[X])^n) = expand ℤ 2 ((1-X)^n) := by
    simp
  rw [eq, coeff_expand (by decide : 0 < 2)]
  unfold cent
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := h
    have e : (1-X : ℤ[X])^(2*j) = (X+C (-1))^(2*j) := by
      rw [show (1-X : ℤ[X]) = -(X+C (-1)) by simp [sub_eq_add_neg], neg_pow, pow_mul]
      norm_num
    rw [e, coeff_X_add_C_pow]
    simp [show 2*j-j = j by omega]
  · rfl

private lemma model_base (n : ℕ) :
    PowerSeries.coeff n (prodPS n 0 0) = PowerSeries.coeff n (model 0 0) := by
  have h : prodPS n 0 0 = (↑((1-X^2 : ℤ[X])^n) : PowerSeries ℤ) := by
    simp only [prodPS, zpow_zero, mul_one, zpow_natCast, Units.val_pow_eq_pow_val,
      A, psunit_val, Polynomial.coe_pow]
  rw [h, Polynomial.coeff_coe, centralCoeff, model, binS_base, binS_base, one_mul, mul_one,
    PowerSeries.coeff_mk]

private lemma extendInt {p : ℤ → Prop} (h : p 0) (step : ∀ z, p (z+1) ↔ p z) :
    ∀ z, p z := by
  intro z
  induction z using Int.induction_on with
  | zero => exact h
  | succ i ih => exact (step _).mpr ih
  | pred i ih => exact (step _).mp (by simpa using ih)

private def agrees (n : ℕ) (b c : ℤ) : Prop :=
  PowerSeries.coeff n (prodPS (n-b-c) b c) = PowerSeries.coeff n (model b c)

private lemma transfer (n : ℕ)
    (tailEq : ∀ b c : ℤ,
      PowerSeries.coeff n (prodPS (n-b-c-1) b c * PowerSeries.X) =
      PowerSeries.coeff n (model b c * PowerSeries.X)) :
    ∀ b c, agrees n b c := by
  intro b c
  have origin : agrees n 0 0 := by
    simpa [agrees] using model_base n
  have col : ∀ y, agrees n 0 y := by
    apply extendInt origin
    intro y
    unfold agrees
    rw [ps_step_c,model_step_c, _root_.map_add, _root_.map_add,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul, sub_add_eq_sub_sub,
      tailEq,sub_add_cancel, add_left_inj]
  refine extendInt (p := fun y => agrees n y c) (col c) ?_ b
  intro y
  unfold agrees
  rw [ps_step_b,model_step_b,_root_.map_add,_root_.map_add,
    show (n:ℤ)-(y+1)-c = (n:ℤ)-y-c-1 by ring, tailEq,
    sub_add_cancel, add_left_inj]

private lemma diagonal (n : ℕ) : ∀ b c, agrees n b c := by
  induction n with
  | zero =>
    apply transfer
    intro b c
    rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow', if_neg (by decide), if_neg (by decide)]
  | succ n ih =>
    apply transfer
    intro b c
    rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_mul_X_pow,
      PowerSeries.coeff_mul_X_pow, Nat.cast_succ,
      show (n:ℤ)+1-b-c-1 = (n:ℤ)-b-c by ring]
    exact ih b c

theorem poly_res_eq_resSum {a b c : ℤ} {n : ℕ} (he : a + b + c = (n : ℤ)) :
    res a b c n = RFCommon.resSum n b c := by
  rw [residualCoeff, ← model_coeff, show a = (n:ℤ)-b-c by omega]
  exact diagonal n b c

end
end RFComp

namespace RFCompSigns
open RFCommon RFComp

private lemma moment_bound (n : ℕ) :
    -(2:ℤ)^n ≤ resSum n 0 0 := by
  rw [← RFComp.model_coeff, RFComp.model, RFComp.binS_base, RFComp.binS_base, mul_one,
    mul_one, PowerSeries.coeff_mk, RFComp.cent]
  split
  · have hh : |(-1:ℤ)^(n/2) * (n.choose (n/2) : ℤ)| ≤ (2:ℤ)^n := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_natCast]
      exact_mod_cast Nat.choose_le_two_pow n (n/2)
    exact (abs_le.mp hh).1
  · simp

private lemma geo_pos (n : ℕ) : (2:ℤ)^n ≤ resSum n 0 (-1) := by
  induction n with
  | zero => rw [RFInd.resSum_zero, pow_zero]
  | succ n ih =>
    have h := sum_step_c n 0 (-1)
    rw [show (-1:ℤ)+1 = 0 by decide] at h
    have q := moment_bound (n+1)
    rw [pow_succ] at q ⊢
    linarith

private lemma left_pos (n C : ℕ) : 0 < resSum n 0 (-((C:ℤ)+1)) := by
  induction C generalizing n with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    exact lt_of_lt_of_le (by positivity) (geo_pos n)
  | succ C ih =>
    induction n with
    | zero => rw [RFInd.resSum_zero]; decide
    | succ n hn =>
      have h := sum_step_c n 0 (-(((C+1:ℕ):ℤ)+1))
      rw [show -(((C+1:ℕ):ℤ)+1)+1 = -((C:ℤ)+1) by omega] at h
      linarith [ih (n+1)]

theorem resSum_pos_negC (n b C : ℕ) (h : 1 ≤ C) :
    0 < resSum n (b:ℤ) (-(C:ℤ)) := by
  induction b generalizing n with
  | zero =>
    obtain ⟨C,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_zero,Nat.add_comm,Nat.cast_succ]
    exact left_pos n C
  | succ b ih =>
    cases n with
    | zero => rw [RFInd.resSum_zero]; decide
    | succ n =>
      rw [Nat.cast_succ, sum_step_b]
      exact add_pos (ih _) (ih _)

private lemma alt_pos (m : ℕ) (f : ℕ → ℤ)
    (hp : ∀ i ≤ m, 0 < f i) (hd : ∀ i < m, f (i+1) < f i) :
    0 < ∑ i ∈ Finset.range (m+1), (-1:ℤ)^i * f i := by
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    match m with
    | 0 => simpa using hp 0 le_rfl
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp
      linarith [hd 0 (by decide)]
    | k+2 =>
      have tail := ih k (by omega) (fun i => f (i+2))
        (fun i hi => hp _ (by omega)) (fun i hi => hd (i+2) (by omega))
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ∀ i, (-1:ℤ)^(i+1+1) = (-1:ℤ)^i by intro i; rw [pow_succ, pow_succ]; ring,
        zero_add, pow_one, pow_zero, neg_one_mul, one_mul]
      linarith [hd 0 (by omega)]

private lemma choose_bound (B h : ℕ) (hB : h < B) (hh : 2 ≤ h) :
    4 * (h-2+B-1).choose (h-2) < (h+B-1).choose h := by
  have grow (k : ℕ) (hk : k+1 < B) :
      2 * (k+B-1).choose k ≤ (k+1+B-1).choose (k+1) := by
    have h1 := RFInd.rfI_choose_mul_succ (k+B-1) k
    rw [show k+B-1+1 = k+1+B-1 by omega] at h1
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [h1, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have g : 2 * (h-1+B-1).choose (h-1) ≤ (h+B-1).choose h := by
    simpa only [show h-1+1=h by omega] using grow (h-1) (by omega)
  have more : 2 * (h-2+B-1).choose (h-2) < (h-1+B-1).choose (h-1) := by
    have h1 := RFInd.rfI_choose_mul_succ (h-2+B-1) (h-2)
    rw [show h-2+B-1+1 = h-1+B-1 by omega, show h-2+1=h-1 by omega] at h1
    have h2 : (h-1)*(2 * (h-2+B-1).choose (h-2)) <
        (h-1)*(h-1+B-1).choose (h-1) := by
      rw [h1, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))
    exact Nat.lt_of_mul_lt_mul_left h2
  omega



private def term (n B j : ℕ) : ℤ :=
  ((2*j).choose j : ℤ) * ((n-2*j+B-1).choose (n-2*j) : ℤ)

private lemma base_neg (n B : ℕ) (h : n < B) :
    0 < (-1:ℤ)^n * resSum n (-(B:ℤ)) 0 := by
  have eq : (-1:ℤ)^n * resSum n (-(B:ℤ)) 0 =
      ∑ j ∈ Finset.range (n/2+1), (-1:ℤ)^j * term n B j := by
    unfold resSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : 2*j ≤ n := by simp at hj; omega
    rw [Finset.sum_eq_single 0]
    · have hp : (-1:ℤ)^n * (-1:ℤ)^(n-2*j) = 1 := by
        rw [← pow_add, show n+(n-2*j) = 2*(n-j) by omega, pow_mul]
        norm_num
      rw [Nat.sub_zero, RFComp.zb_zero, zbinom, if_neg (by omega), neg_neg,
        Int.toNat_natCast]
      unfold term
      linear_combination (-1:ℤ)^j * ((2*j).choose j : ℤ) *
        ((n-2*j+B-1).choose (n-2*j) : ℤ) * hp
    · intro k hk hk0
      rw [RFInd.rfI_zbinom_zero, if_neg hk0]
      simp
    · simp
  rw [eq]
  apply alt_pos
  · intro j hj
    unfold term
    exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2*j))
      (by exact_mod_cast Nat.choose_pos (by omega : n-2*j ≤ n-2*j+B-1))
  · intro j hj
    have h1 := choose_bound B (n-2*j) (by omega) (by omega)
    rw [show n-2*j-2 = n-2*(j+1) by omega] at h1
    have h2 : (2*(j+1)).choose (j+1) ≤ 4 * (2*j).choose j := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      rw [RFInd.rfI_central_step, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have h3 := Nat.mul_lt_mul_of_pos_left h1 (Nat.choose_pos (by omega : j ≤ 2*j))
    rw [← mul_assoc, mul_comm ((2*j).choose j) 4] at h3
    have h4 := lt_of_le_of_lt (Nat.mul_le_mul_right _ h2) h3
    unfold term
    exact_mod_cast h4

theorem resSum_ne_zero_negB (n B c : ℕ) (h : n < B) :
    resSum n (-(B:ℤ)) (c:ℤ) ≠ 0 := by
  suffices hh : 0 < (-1:ℤ)^n * resSum n (-(B:ℤ)) (c:ℤ) by
    exact right_ne_zero_of_mul hh.ne'
  induction c generalizing n with
  | zero => rw [Nat.cast_zero]; exact base_neg n B h
  | succ c ih =>
    cases n with
    | zero => simp [RFInd.resSum_zero]
    | succ n =>
      rw [Nat.cast_succ, sum_step_c, mul_add]
      apply add_pos (ih _ h)
      have hh := ih n (by omega)
      rw [pow_succ]
      nlinarith

end RFCompSigns

section
open Polynomial
noncomputable section
namespace RFTheory

private abbrev F := RatFunc ℂ
private abbrev emb := algebraMap ℂ[X] F
private abbrev K : F := RatFunc.X
private abbrev ct := algebraMap ℂ F

/-- A quotient and its derivative, expressed without a choice of reduced numerator. -/
private def Jet (f g : F) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ emb p = f * emb q ∧
    emb p.derivative = g * emb q + f * emb q.derivative

private theorem constJet (a : ℂ) : Jet (ct a) 0 := by
  refine ⟨C a, 1, one_ne_zero, ?_, ?_⟩
  · simp [ct, emb, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  · simp

private theorem varJet : Jet K 1 := by
  exact ⟨X, 1, one_ne_zero, by rw [map_one, mul_one, RatFunc.algebraMap_X],
    by simp⟩

private theorem addJet {f g x y : F} (h : Jet f g) (j : Jet x y) :
    Jet (f+x) (g+y) := by
  obtain ⟨p,q,hq,hp,hg⟩ := h
  obtain ⟨s,t,ht,hs,hy⟩ := j
  refine ⟨p*t+s*q,q*t,mul_ne_zero hq ht,?_,?_⟩ <;>
    simp only [derivative_mul, map_add, map_mul, hp, hs, hg, hy] <;> ring

private theorem mulJet {f g x y : F} (h : Jet f g) (j : Jet x y) :
    Jet (f*x) (g*x+f*y) := by
  obtain ⟨p,q,hq,hp,hg⟩ := h
  obtain ⟨s,t,ht,hs,hy⟩ := j
  refine ⟨p*s,q*t,mul_ne_zero hq ht,?_,?_⟩ <;>
    simp only [derivative_mul, map_add, map_mul, hp, hs, hg, hy] <;> ring

private theorem divJet {f g x y : F} (h : Jet f g) (j : Jet x y) (hx : x ≠ 0) :
    Jet (f/x) ((g*x-f*y)/x^2) := by
  obtain ⟨p,q,hq,hp,hg⟩ := h
  obtain ⟨s,t,ht,hs,hy⟩ := j
  have hn : s ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hs
    exact mul_ne_zero hx (RatFunc.algebraMap_ne_zero ht) hs.symm
  refine ⟨p*t,q*s,mul_ne_zero hq hn,?_,?_⟩
  · simp only [map_mul, hp, hs]
    field_simp
  · simp only [derivative_mul, map_add, map_mul, hp, hs, hg, hy]
    field_simp
    ring

private theorem evalJet {f g : F} (h : Jet f g) (p : ℂ[X]) :
    Jet (aeval f p) (aeval f p.derivative * g) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using constJet a
  | add p q hp hq =>
    rw [map_add, derivative_add, map_add, add_mul]
    exact addJet hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, map_mul, map_add, derivative_X, mul_one,
      map_mul (aeval f) _ X, aeval_X]
    convert mulJet ih h using 1
    ring

private def HasP (f : F) : Prop :=
  ∃ p q : ℂ[X], q ≠ 0 ∧ emb (p.derivative*q-p*q.derivative) = f * emb (q^2)

private theorem primJet {f g : F} (h : Jet f g) : HasP g := by
  obtain ⟨p,q,hq,hp,hg⟩ := h
  refine ⟨p,q,hq,?_⟩
  rw [map_sub, map_mul, map_mul, hp, hg, map_pow]
  ring

private theorem pull {f x y : F} (hf : HasP f) (j : Jet x y)
    (ht : Transcendental ℂ x) :
    ∃ φ : F →+* F, φ K = x ∧ HasP (φ f * y) := by
  let ψ := (aeval (R := ℂ) x).toRingHom
  have hi : Function.Injective ψ := transcendental_iff_injective.mp ht
  let hψ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ψ hi
  let φ := RatFunc.liftRingHom ψ hψ
  have he (p : ℂ[X]) : φ (emb p) = aeval x p := RatFunc.liftRingHom_algebraMap ψ hψ p
  refine ⟨φ, ?_, ?_⟩
  · rw [show K = emb X from RatFunc.algebraMap_X.symm, he, aeval_X]
  obtain ⟨p,q,hq,h⟩ := hf
  have hne : aeval x q ≠ 0 := fun hz => ht ⟨q,hq,hz⟩
  have hp := congrArg φ h
  rw [map_mul, he, he, map_sub, map_mul, map_mul, map_pow] at hp
  have H := primJet (divJet (evalJet j p) (evalJet j q) hne)
  convert H using 1
  apply (eq_div_iff (pow_ne_zero 2 hne)).2
  linear_combination -y * hp


private theorem subJet {f g x y : F} (h : Jet f g) (j : Jet x y) :
    Jet (f-x) (g-y) := by
  simpa [sub_eq_add_neg] using addJet h (mulJet (constJet (-1)) j)

private theorem mobius (s r : ℂ) (hs : s ≠ 0) (hr : r ≠ 0) (hn : 1+r^2 ≠ 0) :
    let S := ct s
    let R := ct r
    let D := 1-R*K
    let x := S*(K+R)/D
    D ≠ 0 ∧ Transcendental ℂ x ∧ Jet x (S*(1+R^2)/D^2) := by
  intro S R D x
  have ha (a : ℂ) : IsAlgebraic ℂ (ct a) := isAlgebraic_algebraMap a
  have h1 : IsAlgebraic ℂ (1 : F) := by simpa using ha 1
  have hR : R ≠ 0 := by simpa [R] using hr
  have hD : D ≠ 0 := by
    intro he
    have eq : K = R⁻¹ := by
      apply mul_left_cancel₀ hR
      rw [mul_inv_cancel₀ hR]
      exact (sub_eq_zero.mp he).symm
    apply RatFunc.transcendental_X (K := ℂ)
    change IsAlgebraic ℂ K
    rw [eq]
    exact (ha r).inv
  refine ⟨hD, ?_, ?_⟩
  · have hs' : S ≠ 0 := by simpa [S] using hs
    have hn' : 1+R^2 ≠ 0 := by
      have H : ct (1+r^2) ≠ 0 := (map_ne_zero_iff ct ct.injective).mpr hn
      simpa only [map_add, map_one, map_pow, R] using H
    have hden : S+x*R ≠ 0 := by
      intro hz
      have E : (S+x*R)*D = S*(1+R^2) := by
        dsimp [x]
        field_simp
        dsimp [D]
        ring
      rw [hz, zero_mul] at E
      exact mul_ne_zero hs' hn' E.symm
    have E : K = (x-S*R)/(S+x*R) := by
      apply (eq_div_iff hden).mpr
      dsimp [x]
      field_simp
      dsimp [D]
      ring
    intro H
    apply RatFunc.transcendental_X (K := ℂ)
    rw [show (RatFunc.X : F) = K by rfl, E, div_eq_mul_inv]
    exact (H.sub ((ha s).mul (ha r))).mul ((ha s).add (H.mul (ha r))).inv
  · have hj : Jet D (-R) := by
      simpa [D, R] using subJet (constJet 1) (mulJet (constJet r) varJet)
    have hp : Jet (S*(K+R)) S := by
      simpa [S,R] using mulJet (constJet s) (addJet varJet (constJet r))
    convert divJet hp hj hD using 1
    dsimp [D]
    ring

private theorem scale {f : F} (h : HasP f) (c : ℂ) : HasP (ct c * f) := by
  obtain ⟨p,q,hq,hp⟩ := h
  refine ⟨C c*p,q,hq,?_⟩
  rw [map_sub, map_mul, map_mul] at hp
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_sub, map_mul,
    RatFunc.algebraMap_C, ct, RatFunc.algebraMap_eq_C]
  linear_combination RatFunc.C c * hp

private def body (x : F) (a b c d : ℤ) : F :=
  (1-x^2)^a * (1+x-x^2)^b * (1-4*x-x^2)^c * x^d

private theorem body_iff {a b c d : ℤ} (he : a+b+c+d = -1) :
    rfP a b c ↔ HasP (body K a b c d) := by
  have ed : d = -(a+b+c+1) := by omega
  unfold rfP HasP body
  rw [ed, zpow_neg, ← div_eq_mul_inv]

private theorem transfer {a b c d : ℤ} (he : a+b+c+d = -1)
    (h : rfP a b c) (x D : F) (ht : Transcendental ℂ x) (hD : D ≠ 0)
    (u v w z δ : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hd : δ ≠ 0)
    (j : Jet x (ct δ / D)) (A B C₁ E : F)
    (hA : 1-x^2 = ct u * A / D)
    (hB : 1+x-x^2 = ct v * B / D)
    (hC : 1-4*x-x^2 = ct w * C₁ / D)
    (hE : x = ct z * E / D) :
    HasP (A^a * B^b * C₁^c * E^d) := by
  obtain ⟨φ,hφ,hp⟩ := pull ((body_iff he).mp h) j ht
  let m := u^a*v^b*w^c*z^d*δ
  have hm : m ≠ 0 := by unfold m; positivity
  have eq : φ (body K a b c d) * (ct δ / D) =
      ct m * (A^a * B^b * C₁^c * E^d) := by
    simp only [body, map_mul, map_zpow₀, map_sub, map_add, map_one, map_pow,
      map_ofNat, hφ, hA, hB, hC]
    rw [hE]
    simp only [m, div_zpow, mul_zpow, map_mul, map_zpow₀]
    have hpow : D^a * D^b * D^c * D^d = D⁻¹ := by
      rw [← zpow_add₀ hD, ← zpow_add₀ hD, ← zpow_add₀ hD, he, zpow_neg_one]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hpow]
    field_simp
  rw [eq] at hp
  have hq := scale hp m⁻¹
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul] at hq

private theorem permS {a b c d : ℤ} (he : a+b+c+d = -1)
    (h : rfP a b c) : rfP d c b := by
  have hm := mobius 1 1 (by norm_num) (by norm_num) (by norm_num)
  simp only [map_one, one_mul, one_pow] at hm
  obtain ⟨hD,ht,hj⟩ := hm
  have hp := transfer he h _ ((1-K)^2) ht (pow_ne_zero 2 hD)
    (-4) 1 (-4) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [map_ofNat]; norm_num at hj; exact hj) K (1-4*K-K^2) (1+K-K^2) (1-K^2)
    (by simp only [map_neg, map_ofNat]; field_simp; ring)
    (by rw [map_one]; field_simp; ring)
    (by simp only [map_neg, map_ofNat]; field_simp; ring)
    (by rw [map_one]; field_simp; ring)
  apply (body_iff (show d+c+b+a = -1 by omega)).mpr
  unfold body
  convert hp using 1
  ring

private theorem permT {a b c d : ℤ} (he : a+b+c+d = -1)
    (h : rfP a b c) : rfP b a d := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ) (show 0 < 2 by decide)
  let r := t+2
  have er : r^2 = 4*r+1 := by unfold r; linear_combination ht
  have hr : r ≠ 0 := by
    intro hz
    rw [hz] at er
    norm_num at er
  have hn : 1+r^2 ≠ 0 := by
    intro hz
    have e : r = -(1/2) := by linear_combination (hz-er)/4
    rw [e] at er
    norm_num at er
  let R := ct r
  have eR : R^2 = 4*R+1 := by
    simpa only [R, map_pow, map_add, map_mul, map_one, map_ofNat] using congrArg ct er
  have hm := mobius (-1) r (by norm_num) hr hn
  simp only [map_neg, map_one, neg_one_mul] at hm
  obtain ⟨hD,hx,hj⟩ := hm
  have hp := transfer he h _ ((1-R*K)^2) hx (pow_ne_zero 2 hD)
    (-4*r) (-5*r) (-20*r) (-r) (-(1+r^2)) (by simp [hr]) (by simp [hr])
    (by simp [hr]) (neg_ne_zero.mpr hr) (neg_ne_zero.mpr hn)
    (by simpa only [R, map_neg, map_add, map_one, map_pow] using hj) (1+K-K^2) (1-K^2) K (1-4*K-K^2)
    (by
      simp only [map_mul, map_neg, map_ofNat]
      dsimp only [R]
      apply (eq_div_iff (pow_ne_zero 2 hD)).mpr
      rw [sub_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ hD]
      linear_combination (K^2-1)*eR)
    (by
      simp only [map_mul, map_neg, map_ofNat]
      dsimp only [R]
      apply (eq_div_iff (pow_ne_zero 2 hD)).mpr
      rw [sub_mul, add_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ hD,
        pow_two (1-ct r*K), ← mul_assoc, div_mul_cancel₀ _ hD]
      linear_combination (K^2+K-1)*eR)
    (by
      simp only [map_mul, map_neg, map_ofNat]
      dsimp only [R]
      apply (eq_div_iff (pow_ne_zero 2 hD)).mpr
      rw [sub_mul, sub_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ hD,
        pow_two (1-ct r*K), mul_assoc (4:F), ← mul_assoc _ (1-ct r*K), div_mul_cancel₀ _ hD]
      linear_combination (K^2-4*K-1)*eR)
    (by
      rw [map_neg]
      dsimp only [R]
      apply (eq_div_iff (pow_ne_zero 2 hD)).mpr
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hD]
      linear_combination K*eR)
  apply (body_iff (show b+a+d+c = -1 by omega)).mpr
  unfold body
  convert hp using 1
  ring

theorem orbit {a b c d : ℤ} (he : a+b+c+d = -1) (h : rfP a b c) :
    rfP d c b ∧ rfP b a d ∧ rfP c d a :=
  ⟨permS he h, permT he h, permS (show b+a+d+c = -1 by omega) (permT he h)⟩

end RFTheory
end

end

namespace RFGlue

private def rfGoal (a b c : ℤ) : Prop :=
  (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
    (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
    (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
  ∃ m : ℕ, let t := (m : ℤ)
    (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
    (a, b, c) = (2 * t + 1, 0, 0) ∨
    (a, b, c) = (-2 * t - 2, 0, 0) ∨
    (a, b, c) = (0, 2 * t + 1, -2 * t - 2)

private lemma rf_resSum_nat (n b c : ℕ) :
    RFCommon.resSum n (b : ℤ) (c : ℤ) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
          ∑ k ∈ Finset.range (n - 2 * j + 1),
            (Nat.choose b (n - 2 * j - k) : ℤ) *
              (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k := by
  simp [RFCommon.resSum, RFCommon.zbinom]

private lemma rfGoal_S {a b c d : ℤ} (he : a + b + c + d = -1) (h : rfGoal d c b) :
    rfGoal a b c := by
  have ha : a = -1 - b - c - d := by omega
  rcases h with hl | ⟨m, hm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · rw [ha]; left; decide
  · right
    refine ⟨m, ?_⟩
    rcases hm with h | h | h | h
    · refine Or.inr (Or.inr (Or.inr ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inl ?_)
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inl ?_
      simp only [Prod.mk.injEq] at h ⊢
      omega

private lemma rfGoal_T {a b c d : ℤ} (he : a + b + c + d = -1) (h : rfGoal b a d) :
    rfGoal a b c := by
  have hc : c = -1 - a - b - d := by omega
  rcases h with hl | ⟨m, hm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · rw [hc]; left; decide
  · right
    refine ⟨m, ?_⟩
    rcases hm with h | h | h | h
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inr (Or.inr ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inl ?_
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inl ?_)
      simp only [Prod.mk.injEq] at h ⊢
      omega

private lemma rfGoal_ST {a b c d : ℤ} (he : a + b + c + d = -1) (h : rfGoal c d a) :
    rfGoal a b c := by
  have hb : b = -1 - a - c - d := by omega
  rcases h with hl | ⟨m, hm⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · rw [hb]; left; decide
  · right
    refine ⟨m, ?_⟩
    rcases hm with h | h | h | h
    · refine Or.inr (Or.inl ?_)
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inl ?_
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inr (Or.inr ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [Prod.mk.injEq] at h ⊢
      omega

private lemma rf_res_eq_zero {a b c : ℤ} {n : ℕ} (he : a + b + c = (n : ℤ))
    (h : RFTheory.rfP a b c) : RFCommon.resSum n b c = 0 := by
  rw [← RFComp.poly_res_eq_resSum he]
  exact RFComp.residual RFInd.basic he h

private lemma rf_kill_negC {a b c : ℤ} (d : ℤ) (he : a + b + c + d = -1)
    (hd : d < 0) (hb : 0 ≤ b) (hc : c < 0) (h : RFTheory.rfP a b c) : False := by
  set n := (-1 - d).toNat
  set b₀ := b.toNat
  set C := (-c).toNat
  have hn : a + b + c = (n : ℤ) := by omega
  have hb' : b = (b₀ : ℤ) := by omega
  have hc' : c = -(C : ℤ) := by omega
  have hC : 1 ≤ C := by omega
  have h0 := rf_res_eq_zero hn h
  rw [hb', hc'] at h0
  have hpos := RFCompSigns.resSum_pos_negC n b₀ C hC
  omega

private lemma rf_kill_negB_le {a b c : ℤ} (d : ℤ) (he : a + b + c + d = -1)
    (hd : d < 0) (hb : b < 0) (hc : 0 ≤ c) (hle : b ≤ d) (h : RFTheory.rfP a b c) : False := by
  set n := (-1 - d).toNat
  set B := (-b).toNat
  set c₀ := c.toNat
  have hn : a + b + c = (n : ℤ) := by omega
  have hb' : b = -(B : ℤ) := by omega
  have hc' : c = (c₀ : ℤ) := by omega
  have hlt : n < B := by omega
  have h0 := rf_res_eq_zero hn h
  rw [hb', hc'] at h0
  exact RFCompSigns.resSum_ne_zero_negB n B c₀ hlt h0

end RFGlue

namespace OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 2 ≤ b →
    (∑ j ∈ Finset.range ((a + b + c) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ Finset.range (a + b + c - 2 * j + 1),
          (Nat.choose b (a + b + c - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) = 0 →
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 0)

def H2 : Prop :=
  ∀ A D b c : ℕ, 2 ≤ A → 2 ≤ D → 2 ≤ b → 2 ≤ c → A + D = b + c + 1 →
    (∑ j ∈ Finset.range ((D - 1) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ Finset.range (D - 1 - 2 * j + 1),
          (Nat.choose b (D - 1 - 2 * j - k) : ℤ) *
            (Nat.choose c k : ℤ) * (-4 : ℤ) ^ k) ≠ 0 ∨
    (∑ j ∈ Finset.range ((A - 1) / 2 + 1),
      (-1 : ℤ) ^ j * (Nat.choose (2 * j) j : ℤ) *
        ∑ k ∈ Finset.range (A - 1 - 2 * j + 1),
          (Nat.choose c (A - 1 - 2 * j - k) : ℤ) *
            (Nat.choose b k : ℤ) * (-4 : ℤ) ^ k) ≠ 0

theorem main : H1 → H2 → OMA.R_arxiv_2410_19186_R1_H2_R1.H2 := by
  intro hH1 hH2 a b c
  dsimp only
  intro hspan
  have hP : RFTheory.rfP a b c := RFInd.span_to_rfP a b c hspan
  set d : ℤ := -1 - a - b - c
  have he : a + b + c + d = -1 := by omega
  have horb := RFTheory.orbit he hP
  have hS : RFTheory.rfP d c b := horb.1
  have hT : RFTheory.rfP b a d := horb.2.1
  have hST : RFTheory.rfP c d a := horb.2.2
  have hOne : ∀ {x y z : ℤ} (w : ℤ), x + y + z + w = -1 → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      RFTheory.rfP x y z → RFGlue.rfGoal x y z := by
    intro x y z w hsum hx hy hz hrf
    set x₀ := x.toNat
    set y₀ := y.toNat
    set z₀ := z.toNat
    have hx' : x = (x₀ : ℤ) := by omega
    have hy' : y = (y₀ : ℤ) := by omega
    have hz' : z = (z₀ : ℤ) := by omega
    have hn : x + y + z = ((x₀ + y₀ + z₀ : ℕ) : ℤ) := by omega
    have h0 := RFGlue.rf_res_eq_zero hn hrf
    rw [hy', hz'] at h0
    rcases Nat.eq_zero_or_pos y₀ with hy0 | hypos
    · rw [hy0] at h0
      rcases Nat.eq_zero_or_pos z₀ with hz0 | hzpos
      · rw [hz0] at h0
        have h0' : RFCommon.resSum x₀ 0 0 = 0 := by
          simpa [hy0, hz0] using h0
        obtain ⟨m, hm⟩ := RFInd.resSum_b0_c0 h0'
        right
        refine ⟨m, Or.inr (Or.inl ?_)⟩
        simp only [Prod.mk.injEq]
        omega
      · exact False.elim (RFInd.resSum_b0_ne_zero (n := x₀ + 0 + z₀) (c := z₀) hzpos (by simpa using h0))
    · by_cases hy1 : y₀ = 1
      · rw [hy1] at h0
        exact False.elim (RFInd.resSum_b1_ne_zero (n := x₀ + 1 + z₀) (c := z₀) (by omega) (by simpa using h0))
      · have hy2 : 2 ≤ y₀ := by omega
        rw [RFGlue.rf_resSum_nat] at h0
        rcases hH1 x₀ y₀ z₀ hy2 h0 with ⟨hx0, hy2', hz1⟩ | ⟨hx1, hy3, hz0⟩
        · have hx'' : x = 0 := by omega
          have hy'' : y = 2 := by omega
          have hz'' : z = 1 := by omega
          subst hx'' hy'' hz''
          left; decide
        · have hx'' : x = 1 := by omega
          have hy'' : y = 3 := by omega
          have hz'' : z = 0 := by omega
          subst hx'' hy'' hz''
          left; decide
  have hTwoAD : ∀ {x y z : ℤ} (w : ℤ), x + y + z + w = -1 → x < 0 → w < 0 → 0 ≤ y → 0 ≤ z →
      RFTheory.rfP x y z → False := by
    intro x y z w hsum hx hw hy hz hrf
    have hrfS : RFTheory.rfP w z y := (RFTheory.orbit hsum hrf).1
    set A := (-x).toNat
    set D := (-w).toNat
    set y₀ := y.toNat
    set z₀ := z.toNat
    have hA1 : 1 ≤ A := by omega
    have hD1 : 1 ≤ D := by omega
    have hAD : A + D = y₀ + z₀ + 1 := by omega
    have hD0 : RFCommon.resSum (D - 1) (y₀ : ℤ) (z₀ : ℤ) = 0 := by
      have hn : x + y + z = ((D - 1 : ℕ) : ℤ) := by omega
      have h0 := RFGlue.rf_res_eq_zero hn hrf
      rwa [show y = (y₀ : ℤ) by omega, show z = (z₀ : ℤ) by omega] at h0
    have hA0 : RFCommon.resSum (A - 1) (z₀ : ℤ) (y₀ : ℤ) = 0 := by
      have hn : w + z + y = ((A - 1 : ℕ) : ℤ) := by omega
      have h0 := RFGlue.rf_res_eq_zero hn hrfS
      rwa [show z = (z₀ : ℤ) by omega, show y = (y₀ : ℤ) by omega] at h0
    by_cases hD_eq : D = 1
    · rw [hD_eq] at hD0
      change RFCommon.resSum 0 (y₀ : ℤ) (z₀ : ℤ) = 0 at hD0
      have := RFInd.resSum_zero (y₀ : ℤ) (z₀ : ℤ)
      omega
    · by_cases hA_eq : A = 1
      · rw [hA_eq] at hA0
        change RFCommon.resSum 0 (z₀ : ℤ) (y₀ : ℤ) = 0 at hA0
        have := RFInd.resSum_zero (z₀ : ℤ) (y₀ : ℤ)
        omega
      · by_cases hy0 : y₀ = 0
        · rw [hy0] at hD0
          exact RFInd.resSum_b0_ne_zero (n := D - 1) (c := z₀) (by omega) (by simpa using hD0)
        · by_cases hz0 : z₀ = 0
          · rw [hz0] at hA0
            exact RFInd.resSum_b0_ne_zero (n := A - 1) (c := y₀) (by omega) (by simpa using hA0)
          · by_cases hy1 : y₀ = 1
            · rw [hy1] at hD0
              exact RFInd.resSum_b1_ne_zero (n := D - 1) (c := z₀) (by omega) (by simpa using hD0)
            · by_cases hz1 : z₀ = 1
              · rw [hz1] at hA0
                exact RFInd.resSum_b1_ne_zero (n := A - 1) (c := y₀) (by omega) (by simpa using hA0)
              · rw [RFGlue.rf_resSum_nat] at hD0 hA0
                rcases hH2 A D y₀ z₀ (by omega) (by omega) (by omega) (by omega) hAD with h1 | h2
                · exact h1 hD0
                · exact h2 hA0
  change RFGlue.rfGoal a b c
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c <;> by_cases hd : 0 ≤ d
  · omega
  · exact hOne d he ha hb hc hP
  · exact RFGlue.rfGoal_T he (hOne c (by omega) hb ha hd hT)
  · exact False.elim (RFGlue.rf_kill_negC d he (by omega) hb (by omega) hP)
  · exact RFGlue.rfGoal_ST he (hOne b (by omega) hc hd ha hST)
  · by_cases hle : b ≤ d
    · exact False.elim (RFGlue.rf_kill_negB_le d he (by omega) (by omega) hc hle hP)
    · exact False.elim (RFGlue.rf_kill_negB_le b (by omega) (by omega) (by omega) ha (by omega) hST)
  · exact False.elim (hTwoAD c (by omega) (by omega) (by omega) ha hd hT)
  · exact False.elim (RFGlue.rf_kill_negC c (by omega) (by omega) ha (by omega) hT)
  · exact RFGlue.rfGoal_S he (hOne a (by omega) hd hc hb hS)
  · exact False.elim (hTwoAD d he (by omega) (by omega) hb hc hP)
  · by_cases hle : c ≤ a
    · exact False.elim (RFGlue.rf_kill_negB_le a (by omega) (by omega) (by omega) hb hle hS)
    · exact False.elim (RFGlue.rf_kill_negB_le c (by omega) (by omega) (by omega) hd (by omega) hT)
  · exact False.elim (RFGlue.rf_kill_negC d he (by omega) hb (by omega) hP)
  · exact False.elim (RFGlue.rf_kill_negC a (by omega) (by omega) hc (by omega) hS)
  · exact False.elim (RFGlue.rf_kill_negC a (by omega) (by omega) hc (by omega) hS)
  · exact False.elim (RFGlue.rf_kill_negC b (by omega) (by omega) hd (by omega) hST)
  · omega

end OMA.R_arxiv_2410_19186_R1_H2_R1_H2_R1

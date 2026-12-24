import OMAStatements.S_mo_290645
import Mathlib
-- Credit: @pankajarm
-- Proof strategy: the classical Furedi-Komlos perturbation argument (variational upper/lower
-- bounds for the top eigenvalue, second-moment estimates via coordinate reflections, and the
-- Mathlib central limit theorem for the total edge sum). Written from scratch for this file.

open Filter MeasureTheory
open scoped BigOperators

namespace OMA.P290645

open OMA.S_mo_290645

/-! Part A: deterministic linear algebra. -/

section Det

variable {n : ℕ}

/-- quadratic form -/
def qf (w : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, v i * w i j * v j

def rr (w : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, w i j

def ssum (w : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, w i j

def qsum (w : Fin n → Fin n → ℝ) : ℝ := ∑ i, (rr w i) ^ 2

def Pm (w : Fin n → Fin n → ℝ) (i k : Fin n) : ℝ := ∑ j, w i j * w j k

def Tsum (w : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ k, (Pm w i k) ^ 2

lemma sum_rr (w : Fin n → Fin n → ℝ) : ∑ i, rr w i = ssum w := rfl

lemma qf_sq_le (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i) (g : Fin n → ℝ) :
    (qf w g) ^ 4 ≤ (∑ i, g i ^ 2) ^ 4 * Tsum w := by
  set Wg : Fin n → ℝ := fun i => ∑ j, w i j * g j with hWg
  have h1 : qf w g = ∑ i, g i * Wg i := by
    unfold qf; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hWg, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have h2 : (qf w g) ^ 2 ≤ (∑ i, g i ^ 2) * (∑ i, Wg i ^ 2) := by
    rw [h1]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, Wg i ^ 2 = ∑ j, ∑ k, (g j * g k) * Pm w j k := by
    simp only [hWg, sq, Finset.sum_mul_sum]
    simp only [Pm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i j]; ring
  have h4 : (∑ i, Wg i ^ 2) ^ 2 ≤ (∑ i, g i ^ 2) ^ 2 * Tsum w := by
    rw [h3]
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun x : Fin n × Fin n => g x.1 * g x.2) (fun x => Pm w x.1 x.2)
    simp only [Finset.sum_product] at this
    calc _ ≤ _ := this
      _ = _ := by
        congr 1
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
  have hA : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, Wg i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (qf w g) ^ 4 = ((qf w g) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, g i ^ 2) * (∑ i, Wg i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = (∑ i, g i ^ 2) ^ 2 * (∑ i, Wg i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i, g i ^ 2) ^ 2 * ((∑ i, g i ^ 2) ^ 2 * Tsum w) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

lemma abs_qf_le (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i) {L : ℝ} (hL : 0 ≤ L)
    (hT : Tsum w ≤ L ^ 4) (g : Fin n → ℝ) : |qf w g| ≤ L * ∑ i, g i ^ 2 := by
  have hA : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := qf_sq_le w hw g
  have h' : |qf w g| ^ 4 ≤ (L * ∑ i, g i ^ 2) ^ 4 := by
    rw [show |qf w g| ^ 4 = (qf w g) ^ 4 by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    calc _ ≤ _ := h
      _ ≤ (∑ i, g i ^ 2) ^ 4 * L ^ 4 := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h'


noncomputable def Amat (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := (if i = j then 0 else 1 / 2) + w i j

lemma form_split (w : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ∑ i, ∑ j, v i * Amat w i j * v j =
      (1 / 2) * ((∑ i, v i) ^ 2 - ∑ i, v i ^ 2) + qf w v := by
  have h : ∀ i j, v i * Amat w i j * v j = (1 / 2) * (v i * v j) -
      (if i = j then (1 / 2) * v i ^ 2 else 0) + v i * w i j * v j := by
    intro i j; unfold Amat; split_ifs with h
    · subst h; ring
    · ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  unfold qf
  rw [sq (∑ i, v i), Finset.sum_mul_sum]
  simp only [← Finset.mul_sum]
  ring

lemma qf_shift (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i) (c : ℝ) (g : Fin n → ℝ) :
    qf w (fun i => c + g i) = c ^ 2 * ssum w + 2 * c * ∑ i, rr w i * g i + qf w g := by
  have e1 : ∑ i, ∑ j, w i j * g j = ∑ j, rr w j * g j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    unfold rr; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i j]
  have e2 : ∑ x, g x * ∑ i, w x i = ∑ x, rr w x * g x :=
    Finset.sum_congr rfl fun x _ => by unfold rr; ring
  have h : ∀ i j, (c + g i) * w i j * (c + g j) =
      c ^ 2 * w i j + c * (w i j * g j) + c * (g i * w i j) + g i * w i j * g j := by
    intro i j; ring
  unfold qf ssum
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, e1]
  rw [e2]
  ring

lemma upper_bound (hn : 0 < n) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (L : ℝ) (hL : ∀ g : Fin n → ℝ, qf w g ≤ L * ∑ i, g i ^ 2)
    (hD : 0 < (n : ℝ) / 2 + ssum w / n - L)
    (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, v i * Amat w i j * v j ≤
      ((n : ℝ) - 1) / 2 + ssum w / n + qsum w / (n * ((n : ℝ) / 2 + ssum w / n - L)) := by
  set D := (n : ℝ) / 2 + ssum w / n - L with hDdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set σ := ∑ i, v i with hσ
  set c := σ / n with hc
  set g : Fin n → ℝ := fun i => v i - c with hg
  have hvg : v = fun i => c + g i := by funext i; simp [hg]
  have hsg : ∑ i, g i = 0 := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hc]
    field_simp; ring
  set B := ∑ i, g i ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBv : B = 1 - σ ^ 2 / n := by
    have : ∀ i, g i ^ 2 = v i ^ 2 - 2 * c * v i + c ^ 2 := by intro i; simp only [hg]; ring
    simp only [hB, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hσ, hc]
    field_simp; ring
  set X := ∑ i, rr w i * g i with hX
  set q := qsum w with hq
  set s := ssum w with hs
  have hX2 : X ^ 2 ≤ q * B := by
    have e : X = ∑ i, (rr w i - s / n) * g i := by
      simp only [hX, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsg, mul_zero, sub_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => rr w i - s / n) g
    have hrr : ∑ i, (rr w i - s / n) ^ 2 = q - s ^ 2 / n := by
      have : ∀ i, (rr w i - s / n) ^ 2 = rr w i ^ 2 - 2 * (s / n) * rr w i + (s / n) ^ 2 := by
        intro i; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_rr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hq, ← hs]
      rw [show ∑ x, rr w x ^ 2 = q from rfl]; field_simp; ring
    rw [e]
    calc _ ≤ _ := hcs
      _ = (q - s ^ 2 / n) * B := by rw [hrr]
      _ ≤ q * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have : 0 ≤ s ^ 2 / n := by positivity
        linarith
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsplit := form_split w v
  rw [hvg] at hsplit
  rw [qf_shift w hw c g] at hsplit
  rw [show (fun i => c + g i) = v from hvg.symm] at hsplit
  rw [hsplit, ← hσ, hv]
  have hqg := hL g
  rw [← hB] at hqg
  have hσ2 : σ ^ 2 = n * (1 - B) := by rw [hBv]; field_simp; ring
  have hc2 : c ^ 2 = (1 - B) / n := by rw [hc, div_pow, hσ2]; field_simp
  have h1B : 0 ≤ 1 - B := by
    have : 1 - B = σ ^ 2 / n := by rw [hBv]; ring
    rw [this]; positivity
  have hY : (2 * c * X) ^ 2 ≤ (B * D + q / (n * D)) ^ 2 := by
    have e1 : (2 * c * X) ^ 2 = 4 * c ^ 2 * X ^ 2 := by ring
    have e2 : 4 * c ^ 2 * X ^ 2 ≤ 4 * ((1 - B) / n) * (q * B) := by
      rw [hc2]; apply mul_le_mul_of_nonneg_left hX2; positivity
    have e3 : 4 * ((1 - B) / n) * (q * B) ≤ 4 * (q * B / n) := by
      rw [show 4 * ((1 - B) / n) * (q * B) = 4 * (q * B / n) - 4 * (B * (q * B) / n) by ring]
      have : 0 ≤ B * (q * B) / n := by positivity
      linarith
    have e4 : (B * D + q / (n * D)) ^ 2 - 4 * (q * B / n) = (B * D - q / (n * D)) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (B * D - q / (n * D))]
  have hZ : 0 ≤ B * D + q / (n * D) := by positivity
  have hYZ : 2 * c * X ≤ B * D + q / (n * D) := by
    exact (abs_le_of_sq_le_sq' hY hZ).2
  have hc2' : c ^ 2 * s = (1 - B) * s / n := by rw [hc2]; ring
  have : (1 / 2 : ℝ) * (σ ^ 2 - 1) + (c ^ 2 * s + 2 * c * X + qf w g) ≤
      (1 / 2) * (n * (1 - B) - 1) + ((1 - B) * s / n + (B * D + q / (n * D)) + L * B) := by
    rw [hσ2, hc2']; linarith
  calc _ ≤ _ := this
    _ = _ := by rw [hDdef]; ring

lemma qf_smul (w : Fin n → Fin n → ℝ) (a : ℝ) (g : Fin n → ℝ) :
    qf w (fun i => a * g i) = a ^ 2 * qf w g := by
  unfold qf; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

lemma bdd_set (M : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {t | ∃ v : Fin n → ℝ, (∑ i, (v i) ^ 2) = 1 ∧ t = ∑ i, ∑ j, v i * M i j * v j} := by
  refine ⟨∑ i, ∑ j, |M i j|, ?_⟩
  rintro t ⟨v, hv, rfl⟩
  have hvi : ∀ i, |v i| ≤ 1 := by
    intro i
    have : v i ^ 2 ≤ 1 := by
      rw [← hv]; exact Finset.single_le_sum (f := fun i => v i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← sq_le_one_iff_abs_le_one]; exact this
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc v i * M i j * v j ≤ |v i * M i j * v j| := le_abs_self _
    _ = |v i| * |v j| * |M i j| := by rw [abs_mul, abs_mul]; ring
    _ ≤ 1 * 1 * |M i j| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_mul (hvi i) (hvi j) (abs_nonneg _) zero_le_one
    _ = |M i j| := by ring

lemma le_largest (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hV : 0 < ∑ i, v i ^ 2) :
    (∑ i, ∑ j, v i * M i j * v j) / (∑ i, v i ^ 2) ≤ largestEigenvalue M := by
  unfold largestEigenvalue
  apply le_csSup (bdd_set M)
  set V := ∑ i, v i ^ 2 with hVdef
  refine ⟨fun i => v i / Real.sqrt V, ?_, ?_⟩
  · simp only [div_pow, Real.sq_sqrt hV.le, ← Finset.sum_div, ← hVdef]; field_simp
  · have hs : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV.le
    have hs0 : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    field_simp; rw [Real.sq_sqrt hV.le]

lemma lower_bound (hn : 0 < n) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i) (c : ℝ)
    (hpos : 0 < (n : ℝ) + 4 * (ssum w / n) + 4 * (qsum w / n ^ 2))
    (hdiff : c * ((n : ℝ) + 4 * (ssum w / n) + 4 * (qsum w / n ^ 2)) ≤
      (1 / 2) * (((n : ℝ) + 2 * (ssum w / n)) ^ 2 - (n + 4 * (ssum w / n) + 4 * (qsum w / n ^ 2)))
        + n * (ssum w / n) + 4 * n * (qsum w / n ^ 2) + 4 * qf w (rr w) / n ^ 2) :
    c ≤ largestEigenvalue (Amat w) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := 2 / n with ha
  set v : Fin n → ℝ := fun i => 1 + a * rr w i with hv
  have h1 : ∑ i, v i = n + 2 * (ssum w / n) := by
    simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ha]
    ring
  have h2 : ∑ i, v i ^ 2 = n + 4 * (ssum w / n) + 4 * (qsum w / n ^ 2) := by
    have : ∀ i, v i ^ 2 = 1 + 2 * a * rr w i + a ^ 2 * rr w i ^ 2 := by intro i; simp only [hv]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ha]
    rw [show ∑ i, rr w i ^ 2 = qsum w from rfl]
    field_simp; ring
  have h3 : qf w v = n * (ssum w / n) + 4 * n * (qsum w / n ^ 2) + 4 * qf w (rr w) / n ^ 2 := by
    rw [hv, qf_shift w hw 1 (fun i => a * rr w i), qf_smul]
    have : ∑ i, rr w i * (a * rr w i) = a * qsum w := by
      unfold qsum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, ha]; field_simp; ring
  have key := le_largest (Amat w) v (by rw [h2]; exact hpos)
  rw [form_split, h1, h2, h3] at key
  refine le_trans ?_ key
  rw [le_div_iff₀ hpos]
  linarith

theorem det_core {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 100 / δ ≤ (n : ℝ))
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (c1 : (ssum w / n) ^ 2 ≤ δ / 44 * n) (c2 : |qsum w / n ^ 2 - 1 / 12| ≤ δ / 44)
    (c3 : Tsum w ≤ (δ / 44 * n) ^ 4) :
    |largestEigenvalue (Amat w) - ((n : ℝ) / 2 - 1 / 3) - ssum w / n| ≤ 2 * δ := by
  have hnδ : 100 ≤ (n : ℝ) * δ := by rwa [div_le_iff₀ hδ0] at hn
  have hnR : (0 : ℝ) < n := by
    have : (0 : ℝ) < 100 / δ := by positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast hnR
  set η := δ / 44 with hη
  set S := ssum w / n with hS
  set Q := qsum w / n ^ 2 with hQ
  have hη0 : 0 < η := by positivity
  have hL0 : 0 ≤ η * n := by positivity
  have hLabs := abs_qf_le w hw hL0 c3
  have hL : ∀ g : Fin n → ℝ, qf w g ≤ η * n * ∑ i, g i ^ 2 :=
    fun g => (le_abs_self _).trans (hLabs g)
  have hSabs : |S| ≤ 1 + η * n := by
    nlinarith [sq_nonneg (|S| - 1), sq_abs S, abs_nonneg S]
  have hSl : -(1 + η * n) ≤ S := by linarith [neg_abs_le S]
  have hQl : 1 / 12 - η ≤ Q := by linarith [neg_abs_le (Q - 1 / 12)]
  have hQu : Q ≤ 1 / 12 + η := by linarith [le_abs_self (Q - 1 / 12)]
  have hηn : η * n = n * δ / 44 := by rw [hη]; ring
  have hnδn : (n : ℝ) * δ ≤ n := mul_le_of_le_one_right hnR.le hδ1
  have hδηn : δ * (η * n) ≤ η * n := mul_le_of_le_one_left hL0 hδ1
  -- upper
  have hup : largestEigenvalue (Amat w) ≤ ((n : ℝ) / 2 - 1 / 3) + S + δ := by
    unfold largestEigenvalue
    apply csSup_le
    · refine ⟨_, fun i => if i = ⟨0, hn0⟩ then 1 else 0, ?_, rfl⟩
      simp
    · rintro t ⟨v, hv, rfl⟩
      have hD : 0 < (n : ℝ) / 2 + ssum w / n - η * n := by
        rw [← hS]; linarith
      refine (upper_bound hn0 w hw (η * n) hL hD v hv).trans ?_
      rw [← hS]
      have hqd : qsum w / (n * ((n : ℝ) / 2 + S - η * n)) ≤ 1 / 6 + δ := by
        rw [← hS] at hD
        rw [div_le_iff₀ (by positivity)]
        have hq : qsum w = n ^ 2 * Q := by rw [hQ]; field_simp
        rw [hq]
        have h1 : (n : ℝ) ^ 2 * Q ≤ n ^ 2 * (1 / 12 + η) :=
          mul_le_mul_of_nonneg_left hQu (by positivity)
        have h2 : (1 / 6 + δ) * ((n : ℝ) / 2 - (1 + η * n) - η * n) ≤
            (1 / 6 + δ) * ((n : ℝ) / 2 + S - η * n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : (n : ℝ) * (1 / 12 + η) ≤ (1 / 6 + δ) * ((n : ℝ) / 2 - (1 + η * n) - η * n) := by
          have ex : (1 / 6 + δ) * ((n : ℝ) / 2 - (1 + η * n) - η * n) =
              n / 12 - 1 / 6 - (η * n) / 3 + (n * δ) / 2 - δ - 2 * (δ * (η * n)) := by ring
          rw [ex]; linarith
        calc (n : ℝ) ^ 2 * Q ≤ n ^ 2 * (1 / 12 + η) := h1
          _ = n * (n * (1 / 12 + η)) := by ring
          _ ≤ n * ((1 / 6 + δ) * ((n : ℝ) / 2 + S - η * n)) :=
              mul_le_mul_of_nonneg_left (h3.trans h2) hnR.le
          _ = _ := by ring
      have : ((n : ℝ) - 1) / 2 + S + 1 / 6 = (n : ℝ) / 2 - 1 / 3 + S := by ring
      linarith
  -- lower
  have hlo : ((n : ℝ) - 1) / 2 + S + 2 * Q - δ ≤ largestEigenvalue (Amat w) := by
    have hpos : 0 < (n : ℝ) + 4 * S + 4 * Q := by linarith
    apply lower_bound hn0 w hw _ hpos
    have hR : -(η * n * qsum w) ≤ qf w (rr w) := by
      have := hLabs (rr w)
      rw [show ∑ i, rr w i ^ 2 = qsum w from rfl] at this
      linarith [neg_abs_le (qf w (rr w))]
    have hR' : -(4 * η * n * Q) ≤ 4 * qf w (rr w) / n ^ 2 := by
      rw [hQ, le_div_iff₀ (by positivity)]
      have : -(4 * η * n * (qsum w / n ^ 2)) * n ^ 2 = 4 * (-(η * n * qsum w)) := by
        field_simp
      rw [this]; linarith
    have hQ0 : 0 ≤ Q := by linarith
    have hQ6 : Q ≤ 1 / 6 := by linarith
    have hSQ : S * Q ≤ |S| / 6 := by
      have : |S * Q| ≤ |S| / 6 := by
        rw [abs_mul, abs_of_nonneg hQ0]
        have := mul_le_mul_of_nonneg_left hQ6 (abs_nonneg S)
        linarith
      linarith [le_abs_self (S * Q)]
    have hSd : -|S| ≤ S * δ := by
      have : |S * δ| ≤ |S| := by
        rw [abs_mul, abs_of_pos hδ0]
        have := mul_le_mul_of_nonneg_left hδ1 (abs_nonneg S)
        linarith
      linarith [neg_abs_le (S * δ)]
    have hQn : 4 * η * n * Q ≤ η * n := by
      calc 4 * η * n * Q = (η * n) * (4 * Q) := by ring
        _ ≤ (η * n) * 1 := mul_le_mul_of_nonneg_left (by linarith) hL0
        _ = η * n := by ring
    have hiden : (1 / 2) * (((n : ℝ) + 2 * S) ^ 2 - (n + 4 * S + 4 * Q)) + n * S + 4 * n * Q -
        (((n : ℝ) - 1) / 2 + S + 2 * Q - δ) * ((n : ℝ) + 4 * S + 4 * Q) =
        n * δ - 2 * S ^ 2 - 12 * (S * Q) + 4 * (S * δ) - 8 * Q ^ 2 + 4 * Q * δ := by ring
    have hQQ : Q ^ 2 ≤ 1 / 36 := by
      calc Q ^ 2 = Q * Q := sq Q
        _ ≤ (1 / 6) * (1 / 6) := mul_le_mul hQ6 hQ6 hQ0 (by norm_num)
        _ = 1 / 36 := by norm_num
    have : 0 ≤ (n : ℝ) * δ - 2 * S ^ 2 - 12 * (S * Q) + 4 * (S * δ) - 8 * Q ^ 2 + 4 * Q * δ
        - 4 * η * n * Q := by
      have h4 : 0 ≤ 4 * Q * δ := by positivity
      rw [hηn] at hSabs c1 hQn
      linarith
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith

end Det

section Link

variable {n : ℕ}

def edge (i j : Fin n) (h : i ≠ j) : UpperPair n :=
  if h' : i < j then ⟨(i, j), h'⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.1 h') (Ne.symm h)⟩

noncomputable def Wu (u : UpperPair n → ℝ) (i j : Fin n) : ℝ :=
  if h : i = j then 0 else u (edge i j h) - 1 / 2

def SameEdge (a b c d : Fin n) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

instance (a b c d : Fin n) : Decidable (SameEdge a b c d) := by unfold SameEdge; infer_instance

lemma edge_eq_iff {a b c d : Fin n} (h : a ≠ b) (h' : c ≠ d) :
    edge a b h = edge c d h' ↔ SameEdge a b c d := by
  have h1 : a.val ≠ b.val := fun e => h (Fin.ext e)
  have h2 : c.val ≠ d.val := fun e => h' (Fin.ext e)
  unfold edge SameEdge
  split_ifs with h3 h4 h4 <;> simp only [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff] <;>
    simp only [Fin.lt_def] at * <;> omega

lemma edge_symm {a b : Fin n} (h : a ≠ b) : edge a b h = edge b a (Ne.symm h) :=
  (edge_eq_iff h (Ne.symm h)).2 (Or.inr ⟨rfl, rfl⟩)

lemma Wu_self (u : UpperPair n → ℝ) (i : Fin n) : Wu u i i = 0 := by simp [Wu]

lemma Wu_symm (u : UpperPair n → ℝ) (i j : Fin n) : Wu u i j = Wu u j i := by
  unfold Wu
  by_cases h : i = j
  · subst h; rfl
  · rw [dif_neg h, dif_neg (Ne.symm h), edge_symm h]

lemma sym_eq (u : UpperPair n → ℝ) : symmetricMatrix u = Amat (Wu u) := by
  funext i j
  unfold symmetricMatrix Amat Wu edge
  by_cases h1 : i < j
  · have : i ≠ j := ne_of_lt h1
    simp [h1, this]
  · by_cases h2 : j < i
    · have : i ≠ j := Ne.symm (ne_of_lt h2)
      simp [h1, h2, this]
    · have : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst this; simp

/-- reflection of one coordinate -/
noncomputable def refl (e : UpperPair n) (u : UpperPair n → ℝ) : UpperPair n → ℝ :=
  fun p => if p = e then 1 - u p else u p

lemma refl_refl (e : UpperPair n) (u : UpperPair n → ℝ) : refl e (refl e u) = u := by
  funext p; unfold refl; split_ifs <;> ring

lemma Wu_refl {c d : Fin n} (hcd : c ≠ d) (u : UpperPair n → ℝ) (a b : Fin n) :
    Wu (refl (edge c d hcd) u) a b = (if SameEdge a b c d then -1 else 1) * Wu u a b := by
  unfold Wu
  by_cases hab : a = b
  · simp [hab]
  · rw [dif_neg hab, dif_neg hab]
    unfold refl
    by_cases hs : SameEdge a b c d
    · rw [if_pos ((edge_eq_iff hab hcd).2 hs), if_pos hs]; ring
    · rw [if_neg (fun h => hs ((edge_eq_iff hab hcd).1 h)), if_neg hs]; ring

lemma measurable_Wu (i j : Fin n) : Measurable (fun u : UpperPair n → ℝ => Wu u i j) := by
  unfold Wu
  by_cases h : i = j
  · simp only [h, dif_pos]; exact measurable_const
  · simp only [h, dif_neg, not_false_eq_true]
    exact (measurable_pi_apply _).sub measurable_const

lemma measurable_refl (e : UpperPair n) : Measurable (refl e) := by
  unfold refl
  refine measurable_pi_lambda _ fun p => ?_
  by_cases h : p = e
  · simp only [h, if_true]; exact measurable_const.sub (measurable_pi_apply _)
  · simp only [h, if_false]; exact measurable_pi_apply _

end Link

section Prob

variable {n : ℕ}

noncomputable abbrev μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ0 := ⟨by simp⟩

noncomputable def Pn (n : ℕ) : Measure (UpperPair n → ℝ) := Measure.pi (fun _ => μ0)

instance : IsProbabilityMeasure (Pn n) := by unfold Pn; infer_instance

def cube (n : ℕ) : Set (UpperPair n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

lemma Pn_eq : Pn n = (volume : Measure (UpperPair n → ℝ)).restrict (cube n) := by
  unfold Pn cube
  rw [volume_pi, Measure.restrict_pi_pi]

lemma cdf_eq (x : ℝ) : centeredCDF n x = (Pn n {u | largestEigenvalue (symmetricMatrix u) -
    ((n : ℝ) / 2 - 1 / 3) ≤ x}).toReal := by
  unfold centeredCDF
  rw [Pn_eq, cube, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
    Set.inter_comm]

lemma ae_cube : ∀ᵐ u ∂(Pn n), u ∈ cube n := by
  rw [Pn_eq]; exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

lemma Wu_bound {u : UpperPair n → ℝ} (hu : u ∈ cube n) (i j : Fin n) : |Wu u i j| ≤ 1 / 2 := by
  unfold Wu
  split_ifs with h
  · norm_num
  · have := hu (edge i j h) (Set.mem_univ _)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma refl_mp_one : MeasurePreserving (fun x : ℝ => 1 - x) μ0 μ0 := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have e : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2]
  rw [e] at h; exact h

lemma refl_mp (e : UpperPair n) : MeasurePreserving (refl e) (Pn n) (Pn n) := by
  have h := measurePreserving_pi (fun _ : UpperPair n => μ0) (fun _ => μ0)
    (f := fun p => if p = e then (fun x : ℝ => 1 - x) else id)
    (fun p => by
      by_cases hp : p = e
      · simp only [hp, if_true]; exact refl_mp_one
      · simp only [hp, if_false]; exact MeasurePreserving.id _)
  have : (fun (a : UpperPair n → ℝ) (i : UpperPair n) =>
      (if i = e then (fun x : ℝ => 1 - x) else id) (a i)) = refl e := by
    funext a i; unfold refl; split_ifs <;> rfl
  rw [this] at h; exact h

noncomputable def reflEquiv (e : UpperPair n) : (UpperPair n → ℝ) ≃ᵐ (UpperPair n → ℝ) where
  toFun := refl e
  invFun := refl e
  left_inv := refl_refl e
  right_inv := refl_refl e
  measurable_toFun := measurable_refl e
  measurable_invFun := measurable_refl e

lemma integral_odd (e : UpperPair n) (F : (UpperPair n → ℝ) → ℝ)
    (hF : ∀ u, F (refl e u) = -F u) : ∫ u, F u ∂(Pn n) = 0 := by
  have h := (refl_mp e).integral_comp' (f := reflEquiv e) F
  simp only [reflEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hF, integral_neg] at h
  linarith

end Prob

section Moments

variable {n : ℕ}

lemma integrable_cube {F : (UpperPair n → ℝ) → ℝ} (hF : Measurable F) (C : ℝ)
    (h : ∀ u ∈ cube n, |F u| ≤ C) : Integrable F (Pn n) :=
  Integrable.of_bound hF.aestronglyMeasurable C
    (ae_cube.mono fun u hu => by rw [Real.norm_eq_abs]; exact h u hu)

lemma abs_integral_cube {F : (UpperPair n → ℝ) → ℝ} (C : ℝ)
    (h : ∀ u ∈ cube n, |F u| ≤ C) : |∫ u, F u ∂(Pn n)| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := Pn n) (f := F) (C := C)
    (ae_cube.mono fun u hu => by rw [Real.norm_eq_abs]; exact h u hu)
  simpa [Real.norm_eq_abs] using this

lemma integral_sum_bound {ι : Type*} [Fintype ι] (F : ι → (UpperPair n → ℝ) → ℝ)
    (hm : ∀ t, Measurable (F t)) (C : ℝ) (hC : ∀ t, ∀ u ∈ cube n, |F t u| ≤ C)
    (B : ι → ℝ) (hB : ∀ t, |∫ u, F t u ∂(Pn n)| ≤ B t) :
    |∫ u, ∑ t, F t u ∂(Pn n)| ≤ ∑ t, B t := by
  rw [integral_finsetSum _ (fun t _ => integrable_cube (hm t) C (hC t))]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hB t)

lemma W2_bound {u : UpperPair n → ℝ} (hu : u ∈ cube n) (a b c d : Fin n) :
    |Wu u a b * Wu u c d| ≤ 1 / 4 := by
  rw [abs_mul]
  have h1 := Wu_bound hu a b; have h2 := Wu_bound hu c d
  calc |Wu u a b| * |Wu u c d| ≤ (1 / 2) * (1 / 2) := mul_le_mul h1 h2 (abs_nonneg _)
          (by norm_num)
    _ = 1 / 4 := by norm_num

lemma W4_bound {u : UpperPair n → ℝ} (hu : u ∈ cube n) (a b c d e f g h : Fin n) :
    |Wu u a b * Wu u c d * Wu u e f * Wu u g h| ≤ 1 / 16 := by
  rw [show Wu u a b * Wu u c d * Wu u e f * Wu u g h =
    (Wu u a b * Wu u c d) * (Wu u e f * Wu u g h) by ring, abs_mul]
  calc _ ≤ (1 / 4) * (1 / 4) := mul_le_mul (W2_bound hu _ _ _ _) (W2_bound hu _ _ _ _)
          (abs_nonneg _) (by norm_num)
    _ = 1 / 16 := by norm_num

lemma prod2_zero {i j : Fin n} (h : i ≠ j) (a b : Fin n) (hs : ¬ SameEdge a b i j) :
    ∫ u, Wu u i j * Wu u a b ∂(Pn n) = 0 := by
  apply integral_odd (edge i j h)
  intro u
  rw [Wu_refl h, Wu_refl h, if_pos (show SameEdge i j i j from Or.inl ⟨rfl, rfl⟩), if_neg hs]; ring

lemma prod4_zero {i j k i' j' k' : Fin n} (hik : i ≠ k) (hik' : i' ≠ k')
    (hc : ¬ (j = j' ∧ ((i = i' ∧ k = k') ∨ (i = k' ∧ k = i')))) :
    ∫ u, Wu u i j * Wu u j k * Wu u i' j' * Wu u j' k' ∂(Pn n) = 0 := by
  by_cases h1 : i = j
  · subst h1; simp [Wu_self]
  by_cases h2 : j = k
  · subst h2; simp [Wu_self]
  by_cases h3 : i' = j'
  · subst h3; simp [Wu_self]
  by_cases h4 : j' = k'
  · subst h4; simp [Wu_self]
  have hv : i.val ≠ k.val := fun e => hik (Fin.ext e)
  have hv' : i'.val ≠ k'.val := fun e => hik' (Fin.ext e)
  have hv1 : i.val ≠ j.val := fun e => h1 (Fin.ext e)
  have hv2 : j.val ≠ k.val := fun e => h2 (Fin.ext e)
  have hv3 : i'.val ≠ j'.val := fun e => h3 (Fin.ext e)
  have hv4 : j'.val ≠ k'.val := fun e => h4 (Fin.ext e)
  have hcv : ¬ (j.val = j'.val ∧ ((i.val = i'.val ∧ k.val = k'.val) ∨
      (i.val = k'.val ∧ k.val = i'.val))) := by
    intro hh; apply hc; simp only [Fin.ext_iff]; exact hh
  have key : (¬ SameEdge i' j' i j ∧ ¬ SameEdge j' k' i j) ∨
      (¬ SameEdge i' j' j k ∧ ¬ SameEdge j' k' j k) := by
    simp only [SameEdge, Fin.ext_iff]; omega
  have nA : ¬ SameEdge j k i j := by simp only [SameEdge, Fin.ext_iff]; omega
  have nB : ¬ SameEdge i j j k := by simp only [SameEdge, Fin.ext_iff]; omega
  rcases key with ⟨a3, a4⟩ | ⟨b3, b4⟩
  · apply integral_odd (edge i j h1)
    intro u
    rw [Wu_refl h1, Wu_refl h1, Wu_refl h1, Wu_refl h1, if_pos (show SameEdge i j i j from Or.inl ⟨rfl, rfl⟩),
      if_neg nA, if_neg a3, if_neg a4]; ring
  · apply integral_odd (edge j k h2)
    intro u
    rw [Wu_refl h2, Wu_refl h2, Wu_refl h2, Wu_refl h2,
      if_pos (show SameEdge j k j k from Or.inl ⟨rfl, rfl⟩),
      if_neg nB, if_neg b3, if_neg b4]; ring

lemma integral_indep {p p' : UpperPair n} (hp : p ≠ p') (f g : ℝ → ℝ) :
    ∫ u, f (u p) * g (u p') ∂(Pn n) = (∫ x, f x ∂μ0) * (∫ x, g x ∂μ0) := by
  classical
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun q : UpperPair n => if q = p then f else if q = p' then g else fun _ => (1 : ℝ))
    (μ := fun _ => μ0)
  have e1 : ∀ u : UpperPair n → ℝ, (∏ q, (if q = p then f else if q = p' then g
      else fun _ => (1 : ℝ)) (u q)) = f (u p) * g (u p') := by
    intro u
    rw [Fintype.prod_eq_mul p p' hp]
    · simp [Ne.symm hp]
    · intro x hx; simp [hx.1, hx.2]
  have e2 : (∏ q, ∫ x, (if q = p then f else if q = p' then g
      else fun _ => (1 : ℝ)) x ∂μ0) = (∫ x, f x ∂μ0) * (∫ x, g x ∂μ0) := by
    rw [Fintype.prod_eq_mul p p' hp]
    · simp [Ne.symm hp]
    · intro x hx; simp [hx.1, hx.2]
  simp only [e1, e2] at h
  exact h

lemma integral_centered_sq : ∫ x, ((x - 1 / 2) ^ 2 - 1 / 12) ∂μ0 = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_comp_sub_right (fun x => x^2)]
  · norm_num [integral_pow]
  · exact (continuous_pow 2 |>.comp (continuous_sub_right _)).intervalIntegrable _ _
  · exact intervalIntegrable_const

noncomputable def dd (u : UpperPair n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else Wu u i j ^ 2 - 1 / 12

lemma measurable_dd (i j : Fin n) : Measurable (fun u : UpperPair n → ℝ => dd u i j) := by
  unfold dd; split_ifs
  · exact measurable_const
  · exact ((measurable_Wu i j).pow_const 2).sub measurable_const

lemma dd_bound {u : UpperPair n → ℝ} (hu : u ∈ cube n) (i j : Fin n) : |dd u i j| ≤ 1 / 6 := by
  unfold dd; split_ifs
  · norm_num
  · have := Wu_bound hu i j
    have h2 : Wu u i j ^ 2 ≤ 1 / 4 := by
      have := sq_abs (Wu u i j)
      nlinarith [abs_nonneg (Wu u i j)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Wu u i j)]

lemma dd_zero {i j a b : Fin n} (hs : ¬ SameEdge a b i j) :
    ∫ u, dd u i j * dd u a b ∂(Pn n) = 0 := by
  by_cases h1 : i = j
  · simp [dd, h1]
  by_cases h2 : a = b
  · simp [dd, h2]
  have hne : edge i j h1 ≠ edge a b h2 := by
    intro e; rw [edge_eq_iff] at e; apply hs
    rcases e with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact Or.inl ⟨r1.symm, r2.symm⟩
    · exact Or.inr ⟨r2.symm, r1.symm⟩
  have : ∀ u : UpperPair n → ℝ, dd u i j * dd u a b =
      ((fun x => (x - 1 / 2) ^ 2 - 1 / 12) (u (edge i j h1))) *
      ((fun x => (x - 1 / 2) ^ 2 - 1 / 12) (u (edge a b h2))) := by
    intro u; simp [dd, Wu, h1, h2]
  simp only [this]
  rw [integral_indep hne (fun x => (x - 1 / 2) ^ 2 - 1 / 12) (fun x => (x - 1 / 2) ^ 2 - 1 / 12),
    integral_centered_sq]; simp

end Moments

section Expect

variable {n : ℕ}

lemma sum_integrable {ι : Type*} [Fintype ι] (F : ι → (UpperPair n → ℝ) → ℝ)
    (hm : ∀ t, Measurable (F t)) (C : ℝ) (hC : ∀ t, ∀ u ∈ cube n, |F t u| ≤ C) :
    Integrable (fun u => ∑ t, F t u) (Pn n) :=
  integrable_finsetSum _ fun t _ => integrable_cube (hm t) C (hC t)

lemma mW2 (a b c d : Fin n) : Measurable (fun u : UpperPair n → ℝ => Wu u a b * Wu u c d) :=
  (measurable_Wu a b).mul (measurable_Wu c d)

lemma mW4 (a b c d e f g h : Fin n) : Measurable (fun u : UpperPair n → ℝ =>
    Wu u a b * Wu u c d * Wu u e f * Wu u g h) :=
  (((measurable_Wu a b).mul (measurable_Wu c d)).mul (measurable_Wu e f)).mul (measurable_Wu g h)


lemma cnt2 (n : ℕ) : ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
    ((if a = i then (1:ℝ) else 0) * (if b = j then 1 else 0) +
      (if a = j then (1:ℝ) else 0) * (if b = i then 1 else 0)) = 2 * n ^ 2 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, mul_one]
  simp
  ring

lemma cnt3 (n : ℕ) : ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ j' : Fin n,
    ((if i = k then (1:ℝ) else 0) + (if j = j' then 1 else 0)) = 2 * n ^ 3 := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp
  ring

lemma cnt6 (n : ℕ) : ∑ i : Fin n, ∑ i' : Fin n, ∑ k : Fin n, ∑ k' : Fin n, ∑ j : Fin n,
    ∑ j' : Fin n, ((if j = j' then (1:ℝ) else 0) * (if i = i' then 1 else 0) *
      (if k = k' then 1 else 0) + (if j = j' then (1:ℝ) else 0) * (if i = k' then 1 else 0) *
      (if k = i' then 1 else 0)) = 2 * n ^ 3 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
  simp
  ring

abbrev I4 (n : ℕ) := Fin n × Fin n × Fin n × Fin n

noncomputable def FS (t : I4 n) (u : UpperPair n → ℝ) : ℝ :=
  Wu u t.1 t.2.2.1 * Wu u t.2.1 t.2.2.2

lemma ssum_sq (u : UpperPair n → ℝ) : ssum (Wu u) ^ 2 = ∑ t : I4 n, FS t u := by
  unfold ssum FS
  simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

lemma ES : ∫ u, ssum (Wu u) ^ 2 ∂(Pn n) ≤ (n : ℝ) ^ 2 / 2 := by
  simp only [ssum_sq]
  have h := integral_sum_bound (n := n) FS (fun t => mW2 _ _ _ _) (1 / 4)
    (fun t u hu => W2_bound hu _ _ _ _)
    (fun t => (1 / 4) * ((if t.2.1 = t.1 then 1 else 0) * (if t.2.2.2 = t.2.2.1 then 1 else 0) +
      (if t.2.1 = t.2.2.1 then 1 else 0) * (if t.2.2.2 = t.1 then 1 else 0)))
    (by
      rintro ⟨i, a, j, b⟩
      simp only [FS]
      by_cases hs : SameEdge a b i j
      · have := abs_integral_cube (n := n) (F := fun u => Wu u i j * Wu u a b) (1 / 4)
          (fun u hu => W2_bound hu _ _ _ _)
        refine this.trans ?_
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> norm_num
      · have h0 : (0 : ℝ) ≤ (1 / 4) * ((if a = i then 1 else 0) * (if b = j then 1 else 0) +
            (if a = j then 1 else 0) * (if b = i then 1 else 0)) := by
          split_ifs <;> norm_num
        by_cases hij : i = j
        · subst hij; simpa [Wu_self] using h0
        · rw [prod2_zero hij a b hs, abs_zero]; exact h0)
  have hsum : ∑ t : I4 n, (1 / 4 : ℝ) * ((if t.2.1 = t.1 then 1 else 0) *
      (if t.2.2.2 = t.2.2.1 then 1 else 0) +
      (if t.2.1 = t.2.2.1 then 1 else 0) * (if t.2.2.2 = t.1 then 1 else 0)) = (n : ℝ) ^ 2 / 2 := by
    rw [← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [cnt2]; ring
  rw [hsum] at h
  exact (le_abs_self _).trans h

noncomputable def FT (t : I4 n) (u : UpperPair n → ℝ) : ℝ :=
  Wu u t.1 t.2.2.1 * Wu u t.2.2.1 t.2.1 * Wu u t.1 t.2.2.2 * Wu u t.2.2.2 t.2.1

lemma Tsum_eq (u : UpperPair n → ℝ) : Tsum (Wu u) = ∑ t : I4 n, FT t u := by
  unfold Tsum Pm FT
  simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

lemma ET : ∫ u, Tsum (Wu u) ∂(Pn n) ≤ (n : ℝ) ^ 3 / 8 := by
  simp only [Tsum_eq]
  have h := integral_sum_bound (n := n) FT (fun t => mW4 _ _ _ _ _ _ _ _) (1 / 16)
    (fun t u hu => W4_bound hu _ _ _ _ _ _ _ _)
    (fun t => (1 / 16) * ((if t.1 = t.2.1 then 1 else 0) +
      (if t.2.2.1 = t.2.2.2 then 1 else 0)))
    (by
      rintro ⟨i, k, j, j'⟩
      simp only [FT]
      by_cases hc : i = k ∨ j = j'
      · have := abs_integral_cube (n := n)
          (F := fun u => Wu u i j * Wu u j k * Wu u i j' * Wu u j' k) (1 / 16)
          (fun u hu => W4_bound hu _ _ _ _ _ _ _ _)
        refine this.trans ?_
        rcases hc with h | h
        · rw [if_pos h]
          have : (0 : ℝ) ≤ if j = j' then 1 else 0 := by split_ifs <;> norm_num
          linarith
        · rw [if_pos h]
          have : (0 : ℝ) ≤ if i = k then 1 else 0 := by split_ifs <;> norm_num
          linarith
      · push Not at hc
        rw [prod4_zero hc.1 hc.1 (by tauto), abs_zero]; positivity)
  have hsum : ∑ t : I4 n, (1 / 16 : ℝ) * ((if t.1 = t.2.1 then 1 else 0) +
      (if t.2.2.1 = t.2.2.2 then 1 else 0)) = (n : ℝ) ^ 3 / 8 := by
    rw [← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [cnt3]; ring
  rw [hsum] at h
  exact (le_abs_self _).trans h

abbrev I6 (n : ℕ) := Fin n × Fin n × Fin n × Fin n × Fin n × Fin n

lemma mite (c : Prop) [Decidable c] {f : (UpperPair n → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (fun u => if c then 0 else f u) := by
  split_ifs
  · exact measurable_const
  · exact hf

noncomputable def Cs (u : UpperPair n → ℝ) : ℝ :=
  ∑ i, ∑ k, ∑ j, (if i = k then 0 else Wu u i j * Wu u j k)

noncomputable def FC (t : I6 n) (u : UpperPair n → ℝ) : ℝ :=
  (if t.1 = t.2.2.1 then 0 else Wu u t.1 t.2.2.2.2.1 * Wu u t.2.2.2.2.1 t.2.2.1) *
  (if t.2.1 = t.2.2.2.1 then 0 else Wu u t.2.1 t.2.2.2.2.2 * Wu u t.2.2.2.2.2 t.2.2.2.1)

lemma Cs_sq (u : UpperPair n → ℝ) : Cs u ^ 2 = ∑ t : I6 n, FC t u := by
  unfold Cs FC
  simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

lemma ite_bound {c : Prop} [Decidable c] {x : ℝ} (h : |x| ≤ 1 / 4) :
    |(if c then 0 else x)| ≤ 1 / 4 := by
  split_ifs
  · norm_num
  · exact h

lemma EC : ∫ u, Cs u ^ 2 ∂(Pn n) ≤ (n : ℝ) ^ 3 / 8 := by
  simp only [Cs_sq]
  have h := integral_sum_bound (n := n) FC
    (fun t => (mite _ (mW2 _ _ _ _)).mul (mite _ (mW2 _ _ _ _))) (1 / 16)
    (fun t u hu => by
      unfold FC; rw [abs_mul]
      calc _ ≤ (1 / 4) * (1 / 4) := mul_le_mul (ite_bound (W2_bound hu _ _ _ _))
              (ite_bound (W2_bound hu _ _ _ _)) (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num)
    (fun t => (1 / 16) * ((if t.2.2.2.2.1 = t.2.2.2.2.2 then 1 else 0) *
      (if t.1 = t.2.1 then 1 else 0) * (if t.2.2.1 = t.2.2.2.1 then 1 else 0) +
      (if t.2.2.2.2.1 = t.2.2.2.2.2 then 1 else 0) * (if t.1 = t.2.2.2.1 then 1 else 0) *
      (if t.2.2.1 = t.2.1 then 1 else 0)))
    (by
      rintro ⟨i, i', k, k', j, j'⟩
      simp only [FC]
      have h0 : (0 : ℝ) ≤ (1 / 16) * ((if j = j' then 1 else 0) * (if i = i' then 1 else 0) *
          (if k = k' then 1 else 0) + (if j = j' then 1 else 0) * (if i = k' then 1 else 0) *
          (if k = i' then 1 else 0)) := by
        split_ifs <;> norm_num
      by_cases hik : i = k
      · simpa [hik] using h0
      by_cases hik' : i' = k'
      · simpa [hik'] using h0
      simp only [hik, hik', if_false]
      have e : ∀ u : UpperPair n → ℝ, Wu u i j * Wu u j k * (Wu u i' j' * Wu u j' k') =
          Wu u i j * Wu u j k * Wu u i' j' * Wu u j' k' := fun u => by ring
      simp only [e]
      by_cases hc : j = j' ∧ ((i = i' ∧ k = k') ∨ (i = k' ∧ k = i'))
      · refine (abs_integral_cube (n := n) (1 / 16) (fun u hu => W4_bound hu _ _ _ _ _ _ _ _)).trans ?_
        rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp <;> split_ifs <;> norm_num
      · rw [prod4_zero hik hik' hc, abs_zero]; exact h0)
  have hsum : ∑ t : I6 n, (1 / 16 : ℝ) * ((if t.2.2.2.2.1 = t.2.2.2.2.2 then 1 else 0) *
      (if t.1 = t.2.1 then 1 else 0) * (if t.2.2.1 = t.2.2.2.1 then 1 else 0) +
      (if t.2.2.2.2.1 = t.2.2.2.2.2 then 1 else 0) * (if t.1 = t.2.2.2.1 then 1 else 0) *
      (if t.2.2.1 = t.2.1 then 1 else 0)) = (n : ℝ) ^ 3 / 8 := by
    rw [← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [cnt6]; ring
  rw [hsum] at h
  exact (le_abs_self _).trans h

noncomputable def Ds (u : UpperPair n → ℝ) : ℝ := ∑ i, ∑ j, dd u i j

noncomputable def FD (t : I4 n) (u : UpperPair n → ℝ) : ℝ :=
  dd u t.1 t.2.2.1 * dd u t.2.1 t.2.2.2

lemma Ds_sq (u : UpperPair n → ℝ) : Ds u ^ 2 = ∑ t : I4 n, FD t u := by
  unfold Ds FD
  simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

lemma ED : ∫ u, Ds u ^ 2 ∂(Pn n) ≤ (n : ℝ) ^ 2 / 18 := by
  simp only [Ds_sq]
  have h := integral_sum_bound (n := n) FD
    (fun t => (measurable_dd _ _).mul (measurable_dd _ _)) (1 / 36)
    (fun t u hu => by
      unfold FD; rw [abs_mul]
      calc _ ≤ (1 / 6) * (1 / 6) := mul_le_mul (dd_bound hu _ _) (dd_bound hu _ _)
              (abs_nonneg _) (by norm_num)
        _ = 1 / 36 := by norm_num)
    (fun t => (1 / 36) * ((if t.2.1 = t.1 then 1 else 0) * (if t.2.2.2 = t.2.2.1 then 1 else 0) +
      (if t.2.1 = t.2.2.1 then 1 else 0) * (if t.2.2.2 = t.1 then 1 else 0)))
    (by
      rintro ⟨i, a, j, b⟩
      simp only [FD]
      by_cases hs : SameEdge a b i j
      · refine (abs_integral_cube (n := n) (1 / 36) (fun u hu => by
          rw [abs_mul]
          calc _ ≤ (1 / 6) * (1 / 6) := mul_le_mul (dd_bound hu _ _) (dd_bound hu _ _)
                  (abs_nonneg _) (by norm_num)
            _ = 1 / 36 := by norm_num)).trans ?_
        rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> norm_num
      · rw [dd_zero hs, abs_zero]
        split_ifs <;> norm_num)
  have hsum : ∑ t : I4 n, (1 / 36 : ℝ) * ((if t.2.1 = t.1 then 1 else 0) *
      (if t.2.2.2 = t.2.2.1 then 1 else 0) +
      (if t.2.1 = t.2.2.1 then 1 else 0) * (if t.2.2.2 = t.1 then 1 else 0)) = (n : ℝ) ^ 2 / 18 := by
    rw [← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [cnt2]; ring
  rw [hsum] at h
  exact (le_abs_self _).trans h

lemma qsum_eq (u : UpperPair n → ℝ) :
    qsum (Wu u) = Ds u + Cs u + (n : ℝ) * (n - 1) / 12 := by
  have h1 : qsum (Wu u) = ∑ i, ∑ k, ∑ j, Wu u i j * Wu u j k := by
    unfold qsum rr
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Wu_symm u j i]
  have h2 : ∀ i k j, Wu u i j * Wu u j k = (if i = k then Wu u i j * Wu u j k else 0) +
      (if i = k then 0 else Wu u i j * Wu u j k) := by
    intro i k j; split_ifs <;> ring
  have h3 : ∑ i, ∑ k, ∑ j, (if i = k then Wu u i j * Wu u j k else 0) =
      ∑ i, ∑ j, Wu u i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]; simp [sq, Wu_symm u j i]
  have h4 : ∀ i j, Wu u i j ^ 2 = dd u i j + (if i = j then 0 else 1 / 12) := by
    intro i j; unfold dd; split_ifs with h
    · subst h; simp [Wu_self]
    · ring
  have h5 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else 1 / 12) =
      (n : ℝ) * (n - 1) / 12 := by
    have : ∀ i j : Fin n, (if i = j then (0 : ℝ) else 1 / 12) =
        1 / 12 - (if i = j then 1 / 12 else 0) := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2' : ∑ i, ∑ k, ∑ j, Wu u i j * Wu u j k =
      ∑ i, ∑ k, ∑ j, (if i = k then Wu u i j * Wu u j k else 0) + Cs u := by
    unfold Cs; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h2 i k j
  have h4' : ∑ i, ∑ j, Wu u i j ^ 2 = Ds u + ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else 1 / 12) := by
    unfold Ds; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h4 i j
  rw [h1, h2', h3, h4', h5]
  ring

end Expect

section Bad

variable {n : ℕ}

def bad1 (n : ℕ) (η : ℝ) : Set (UpperPair n → ℝ) := {u | η * n ^ 3 ≤ ssum (Wu u) ^ 2}
def bad2 (n : ℕ) (η : ℝ) : Set (UpperPair n → ℝ) :=
  {u | η ^ 2 * n ^ 4 / 4 ≤ 2 * Ds u ^ 2 + 2 * Cs u ^ 2}
def bad3 (n : ℕ) (η : ℝ) : Set (UpperPair n → ℝ) := {u | η ^ 4 * n ^ 4 ≤ Tsum (Wu u)}

lemma int_S2 : Integrable (fun u => ssum (Wu u) ^ 2) (Pn n) := by
  simp only [ssum_sq]
  exact sum_integrable FS (fun t => mW2 _ _ _ _) (1 / 4) (fun t u hu => W2_bound hu _ _ _ _)

lemma int_T : Integrable (fun u => Tsum (Wu u)) (Pn n) := by
  simp only [Tsum_eq]
  exact sum_integrable FT (fun t => mW4 _ _ _ _ _ _ _ _) (1 / 16)
    (fun t u hu => W4_bound hu _ _ _ _ _ _ _ _)

lemma int_C2 : Integrable (fun u => Cs u ^ 2) (Pn n) := by
  simp only [Cs_sq]
  exact sum_integrable FC (fun t => (mite _ (mW2 _ _ _ _)).mul (mite _ (mW2 _ _ _ _))) (1 / 16)
    (fun t u hu => by
      unfold FC; rw [abs_mul]
      calc _ ≤ (1 / 4) * (1 / 4) := mul_le_mul (ite_bound (W2_bound hu _ _ _ _))
              (ite_bound (W2_bound hu _ _ _ _)) (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := by norm_num)

lemma int_D2 : Integrable (fun u => Ds u ^ 2) (Pn n) := by
  simp only [Ds_sq]
  exact sum_integrable FD (fun t => (measurable_dd _ _).mul (measurable_dd _ _)) (1 / 36)
    (fun t u hu => by
      unfold FD; rw [abs_mul]
      calc _ ≤ (1 / 6) * (1 / 6) := mul_le_mul (dd_bound hu _ _) (dd_bound hu _ _)
              (abs_nonneg _) (by norm_num)
        _ = 1 / 36 := by norm_num)

lemma P_bad1 (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    (Pn n (bad1 n η)).toReal ≤ 1 / (2 * η * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Pn n) (f := fun u => ssum (Wu u) ^ 2)
    (ae_of_all _ fun u => sq_nonneg _) int_S2 (η * n ^ 3)
  have h2 := h.trans (ES (n := n))
  rw [← measureReal_def]
  unfold bad1
  rw [le_div_iff₀ (by positivity)]
  have e : (η * n ^ 3) * (Pn n).real {u | η * n ^ 3 ≤ ssum (Wu u) ^ 2} =
      ((Pn n).real {u | η * n ^ 3 ≤ ssum (Wu u) ^ 2} * (2 * η * n)) * (n ^ 2 / 2) := by ring
  rw [e] at h2
  have := le_of_mul_le_mul_right (a := (n : ℝ) ^ 2 / 2)
    (h2.trans_eq (one_mul _).symm) (by positivity)
  exact this

lemma P_bad3 (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    (Pn n (bad3 n η)).toReal ≤ 1 / (8 * η ^ 4 * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Pn n) (f := fun u => Tsum (Wu u))
    (ae_of_all _ fun u => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    int_T (η ^ 4 * n ^ 4)
  have h2 := h.trans (ET (n := n))
  rw [← measureReal_def]
  unfold bad3
  rw [le_div_iff₀ (by positivity)]
  have e : (η ^ 4 * n ^ 4) * (Pn n).real {u | η ^ 4 * n ^ 4 ≤ Tsum (Wu u)} =
      ((Pn n).real {u | η ^ 4 * n ^ 4 ≤ Tsum (Wu u)} * (8 * η ^ 4 * n)) * (n ^ 3 / 8) := by ring
  rw [e] at h2
  exact le_of_mul_le_mul_right (h2.trans_eq (one_mul _).symm) (by positivity)

lemma P_bad2 (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    (Pn n (bad2 n η)).toReal ≤ 2 / (η ^ 2 * n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hint : Integrable (fun u => 2 * Ds u ^ 2 + 2 * Cs u ^ 2) (Pn n) :=
    (int_D2.const_mul 2).add (int_C2.const_mul 2)
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Pn n)
    (f := fun u => 2 * Ds u ^ 2 + 2 * Cs u ^ 2)
    (ae_of_all _ fun u => by positivity) hint (η ^ 2 * n ^ 4 / 4)
  have hI : ∫ u, (2 * Ds u ^ 2 + 2 * Cs u ^ 2) ∂(Pn n) ≤ (n : ℝ) ^ 3 / 2 := by
    rw [integral_add (int_D2.const_mul 2) (int_C2.const_mul 2), integral_const_mul,
      integral_const_mul]
    have h1 := ED (n := n); have h2 := EC (n := n)
    have : (n : ℝ) ^ 2 ≤ n ^ 3 := by nlinarith
    have : (0 : ℝ) ≤ n ^ 3 := by positivity
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))) ?_
    linarith
  have h2 := h.trans hI
  rw [← measureReal_def]
  unfold bad2
  rw [le_div_iff₀ (by positivity)]
  have e : (η ^ 2 * n ^ 4 / 4) * (Pn n).real {u | η ^ 2 * n ^ 4 / 4 ≤ 2 * Ds u ^ 2 + 2 * Cs u ^ 2} =
      ((Pn n).real {u | η ^ 2 * n ^ 4 / 4 ≤ 2 * Ds u ^ 2 + 2 * Cs u ^ 2} * (η ^ 2 * n)) *
        (n ^ 3 / 4) := by ring
  rw [e] at h2
  have h3 : (Pn n).real {u | η ^ 2 * n ^ 4 / 4 ≤ 2 * Ds u ^ 2 + 2 * Cs u ^ 2} * (η ^ 2 * n) * (n ^ 3 / 4)
      ≤ 2 * (n ^ 3 / 4) := by linarith
  exact le_of_mul_le_mul_right h3 (by positivity)

lemma good_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn : 100 / δ ≤ (n : ℝ))
    (u : UpperPair n → ℝ) (hu : u ∉ bad1 n (δ / 44) ∪ bad2 n (δ / 44) ∪ bad3 n (δ / 44)) :
    |largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) - ssum (Wu u) / n| ≤ 2 * δ := by
  have hnR : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hnδ : 100 ≤ (n : ℝ) * δ := by rwa [div_le_iff₀ hδ0] at hn
  simp only [Set.mem_union, not_or, bad1, bad2, bad3, Set.mem_ofPred_eq, not_le] at hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  rw [sym_eq]
  apply det_core hδ0 hδ1 hn (Wu u) (Wu_symm u)
  · rw [div_pow, div_le_iff₀ (by positivity)]
    have : δ / 44 * n * n ^ 2 = δ / 44 * n ^ 3 := by ring
    rw [this]; exact h1.le
  · have hDC : (Ds u + Cs u) ^ 2 < (δ / 44 * n ^ 2 / 2) ^ 2 := by
      have : (Ds u + Cs u) ^ 2 ≤ 2 * Ds u ^ 2 + 2 * Cs u ^ 2 := by
        nlinarith [sq_nonneg (Ds u - Cs u)]
      have e : (δ / 44 * n ^ 2 / 2) ^ 2 = (δ / 44) ^ 2 * n ^ 4 / 4 := by ring
      rw [e]; linarith
    have hab : |Ds u + Cs u| < δ / 44 * n ^ 2 / 2 :=
      abs_lt_of_sq_lt_sq hDC (by positivity)
    rw [qsum_eq]
    have e : (Ds u + Cs u + (n : ℝ) * (n - 1) / 12) / n ^ 2 - 1 / 12 =
        (Ds u + Cs u) / n ^ 2 - 1 / (12 * n) := by field_simp; ring
    rw [e]
    have h12 : 1 / (12 * (n : ℝ)) ≤ δ / 88 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hq : |(Ds u + Cs u) / n ^ 2| ≤ δ / 88 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < n ^ 2), div_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ |(Ds u + Cs u) / n ^ 2| + |1 / (12 * (n : ℝ))| := abs_sub _ _
      _ ≤ δ / 88 + δ / 88 := by
          rw [abs_of_pos (by positivity : (0:ℝ) < 1 / (12 * n))]; linarith
      _ = δ / 44 := by ring
  · have e : (δ / 44 * n) ^ 4 = (δ / 44) ^ 4 * n ^ 4 := by ring
    rw [e]; exact h3.le

end Bad

section Limits

lemma sand (F : ℕ → ℝ → ℝ) (Φ : ℝ → ℝ) (x : ℝ)
    (hF : ∀ t, Tendsto (fun n => F n t) atTop (nhds (Φ t))) (hΦ : ContinuousAt Φ x)
    (a : ℕ → ℝ)
    (h : ∀ δ > 0, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ᶠ n in atTop, F n (x - δ) - b n ≤ a n ∧ a n ≤ F n (x + δ) + b n) :
    Tendsto a atTop (nhds (Φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 hΦ (ε / 3) (by positivity)
  obtain ⟨b, hb, hev⟩ := h (δ / 2) (by positivity)
  have e1 := (Metric.tendsto_nhds.1 (hF (x - δ / 2))) (ε / 3) (by positivity)
  have e2 := (Metric.tendsto_nhds.1 (hF (x + δ / 2))) (ε / 3) (by positivity)
  have e3 := (Metric.tendsto_nhds.1 hb) (ε / 3) (by positivity)
  have p1 := @hδΦ (x - δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have p2 := @hδΦ (x + δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (e1.and (e2.and e3)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨q1, q2⟩, r1, r2, r3⟩ := hN n hn
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, p1.1, p1.2, p2.1, p2.2]

lemma gauss_int : Integrable (fun t : ℝ => Real.sqrt (3 / Real.pi) * Real.exp (-3 * t ^ 2)) := by
  have := (integrable_exp_neg_mul_sq (b := 3) (by norm_num)).const_mul (Real.sqrt (3 / Real.pi))
  simpa [neg_mul] using this

lemma gaussianCDF_cont : Continuous gaussianCDF := by
  have hI := gauss_int
  have e : gaussianCDF = fun y => (∫ t in Set.Iic 0,
      Real.sqrt (3 / Real.pi) * Real.exp (-3 * t ^ 2)) +
      ∫ t in (0 : ℝ)..y, Real.sqrt (3 / Real.pi) * Real.exp (-3 * t ^ 2) := by
    funext y
    unfold gaussianCDF
    rw [← intervalIntegral.integral_Iic_sub_Iic hI.integrableOn hI.integrableOn]
    ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hI.intervalIntegrable) 0)

lemma gaussianCDF_eq (y : ℝ) :
    ((ProbabilityTheory.gaussianReal 0 (1 / 6 : ℝ).toNNReal) (Set.Iic y)).toReal =
      gaussianCDF y := by
  have hv : (1 / 6 : ℝ).toNNReal ≠ 0 := by simp
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
    (integral_nonneg fun x => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianCDF
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ProbabilityTheory.gaussianPDFReal]
  have h6 : ((1 / 6 : ℝ).toNNReal : ℝ) = 1 / 6 := by
    rw [Real.coe_toNNReal _ (by norm_num)]
  rw [h6]
  congr 1
  · rw [← Real.sqrt_inv]; congr 1; field_simp; ring
  · congr 1; field_simp; ring

end Limits

section CLT

open ProbabilityTheory

noncomputable def Pinf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ0)

instance : IsProbabilityMeasure Pinf := by unfold Pinf; infer_instance

noncomputable def fX (x : ℝ) : ℝ := Real.sqrt 2 * (x - 1 / 2)

lemma measurable_fX : Measurable fX := by unfold fX; fun_prop

noncomputable def Xs (k : ℕ) (ω : ℕ → ℝ) : ℝ := fX (ω k)

lemma map_eval (k : ℕ) : Pinf.map (fun ω => ω k) = μ0 :=
  Measure.infinitePi_map_eval (fun _ : ℕ => μ0) k

lemma Xs_law (k : ℕ) : Pinf.map (Xs k) = μ0.map fX := by
  rw [show Xs k = fX ∘ (fun ω => ω k) from rfl,
    ← Measure.map_map measurable_fX (measurable_pi_apply k), map_eval]

lemma mXs (k : ℕ) : Measurable (Xs k) := measurable_fX.comp (measurable_pi_apply k)

lemma Xs_ident (i : ℕ) : IdentDistrib (Xs i) (Xs 0) Pinf Pinf :=
  ⟨(mXs i).aemeasurable, (mXs 0).aemeasurable, by rw [Xs_law, Xs_law]⟩

lemma Xs_indep : iIndepFun Xs Pinf :=
  iIndepFun_infinitePi (P := fun _ : ℕ => μ0) (X := fun _ => fX) (fun _ => measurable_fX)

lemma integral_Xs0 (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, g (Xs 0 ω) ∂Pinf = ∫ x, g (fX x) ∂μ0 := by
  have := integral_map (μ := Pinf) (φ := fun ω => ω 0) (measurable_pi_apply 0).aemeasurable
    (f := fun x => g (fX x)) (hg.comp measurable_fX).aestronglyMeasurable
  rw [map_eval] at this
  exact this.symm

lemma mean_Xs : Pinf[Xs 0] = 0 := by
  have h := integral_Xs0 (fun x => x) measurable_id
  rw [h]
  unfold fX
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
  norm_num

lemma var_Xs : Var[Xs 0; Pinf] = 1 / 6 := by
  rw [variance_eq_integral (mXs 0).aemeasurable, mean_Xs]
  have h := integral_Xs0 (fun x => (x - 0) ^ 2) (by fun_prop)
  rw [h]
  unfold fX
  have e : ∀ x : ℝ, (Real.sqrt 2 * (x - 1 / 2) - 0) ^ 2 = 2 * (x - 1 / 2) ^ 2 := by
    intro x; rw [sub_zero, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [e]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2)]
  norm_num [integral_pow]

lemma memLp_Xs : MemLp (Xs 0) 2 Pinf := by
  refine MemLp.of_bound (mXs 0).aestronglyMeasurable (Real.sqrt 2) ?_
  have hae : ∀ᵐ y ∂(Pinf.map (fun ω => ω 0)), y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [map_eval]; exact ae_restrict_mem measurableSet_Icc
  have := ae_of_ae_map (measurable_pi_apply 0).aemeasurable hae
  filter_upwards [this] with ω hω
  unfold Xs fX
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2))]
  have : |ω 0 - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hω.1, hω.2]
  calc _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = _ := mul_one _

noncomputable def Zs (N : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * (∑ k ∈ Finset.range N, Xs k ω - N * Pinf[Xs 0])

lemma mZs (N : ℕ) : Measurable (Zs N) := by
  unfold Zs
  exact measurable_const.mul ((Finset.measurable_sum _ fun k _ => mXs k).sub measurable_const)

lemma clt_cdf (t : ℝ) :
    Tendsto (fun N : ℕ => ((Pinf.map (Zs N)) (Set.Iic t)).toReal) atTop
      (nhds (gaussianCDF t)) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := gaussianReal 0 (Var[Xs 0; Pinf]).toNNReal) (Y := id) HasLaw.id memLp_Xs Xs_indep
    Xs_ident
  have hv : (Var[Xs 0; Pinf]).toNNReal ≠ 0 := by rw [var_Xs]; simp
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have key := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hclt.tendsto (E := Set.Iic t) (by simp)
  have key2 := (ENNReal.tendsto_toReal (by simp)).comp key
  rw [← gaussianCDF_eq t, ← var_Xs]
  convert key2 using 2
  · rfl
  · simp

end CLT

section Final

open ProbabilityTheory

variable {n : ℕ}

lemma ssum_eq (u : UpperPair n → ℝ) : ssum (Wu u) = 2 * ∑ p, (u p - 1 / 2) := by
  have h0 : ssum (Wu u) = ∑ x : Fin n × Fin n, Wu u x.1 x.2 := by
    unfold ssum; rw [Fintype.sum_prod_type]
  have h1 : ∀ x : Fin n × Fin n, Wu u x.1 x.2 = (if x.1 < x.2 then Wu u x.1 x.2 else 0) +
      (if x.2 < x.1 then Wu u x.1 x.2 else 0) := by
    intro x
    by_cases a : x.1 < x.2
    · simp [a, not_lt.2 a.le]
    · by_cases b : x.2 < x.1
      · simp [a, b]
      · have : x.1 = x.2 := le_antisymm (not_lt.1 b) (not_lt.1 a)
        simp [a, b, this, Wu_self]
  have h2 : ∑ x : Fin n × Fin n, (if x.2 < x.1 then Wu u x.1 x.2 else 0) =
      ∑ x : Fin n × Fin n, (if x.1 < x.2 then Wu u x.1 x.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [Wu_symm u x.1 x.2]
    by_cases hc : x.2 < x.1 <;> simp [hc]
  have h3 : ∑ x : Fin n × Fin n, (if x.1 < x.2 then Wu u x.1 x.2 else 0) =
      ∑ p : UpperPair n, (u p - 1 / 2) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun x : Fin n × Fin n => x.1 < x.2) _ (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold Wu
    rw [dif_neg (ne_of_lt p.2)]
    congr 2
    unfold edge
    rw [dif_pos p.2]
  rw [h0]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, h2, h3]
  ring

lemma card_eq : (Fintype.card (UpperPair n) : ℝ) = n * (n - 1) / 2 := by
  have h := ssum_eq (n := n) (fun _ => 1)
  have h1 : ssum (Wu (n := n) (fun _ => 1)) = ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (0 : ℝ) else 1 / 2) := by
    unfold ssum; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold Wu; split_ifs <;> norm_num
  have h5 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else 1 / 2) =
      (n : ℝ) * (n - 1) / 2 := by
    have : ∀ i j : Fin n, (if i = j then (0 : ℝ) else 1 / 2) =
        1 / 2 - (if i = j then 1 / 2 else 0) := by
      intro i j; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h5] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

noncomputable def Zp (n : ℕ) (u : UpperPair n → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card (UpperPair n)))⁻¹ *
    (∑ p, fX (u p) - (Fintype.card (UpperPair n)) * Pinf[Xs 0])

lemma mZp : Measurable (Zp n) := by
  unfold Zp
  exact measurable_const.mul ((Finset.measurable_sum _ fun p _ =>
    measurable_fX.comp (measurable_pi_apply p)).sub measurable_const)

lemma transfer : Pinf.map (Zs (Fintype.card (UpperPair n))) = (Pn n).map (Zp n) := by
  set N := Fintype.card (UpperPair n) with hN
  have hc : Fintype.card (UpperPair n) = Fintype.card ↥(Finset.range N) := by simp [hN]
  let e : UpperPair n ≃ ↥(Finset.range N) := Fintype.equivOfCardEq hc
  let h : (↥(Finset.range N) → ℝ) → ℝ := fun y =>
    (Real.sqrt N)⁻¹ * (∑ k, fX (y k) - N * Pinf[Xs 0])
  have mh : Measurable h := measurable_const.mul ((Finset.measurable_sum _ fun p _ =>
    measurable_fX.comp (measurable_pi_apply p)).sub measurable_const)
  have e1 : Zs N = h ∘ (Finset.range N).restrict := by
    funext ω
    simp only [Zs, h, Function.comp, Finset.restrict, Xs]
    congr 2
    exact (Finset.sum_coe_sort (Finset.range N) (fun k => fX (ω k))).symm
  have e2 : Zp n = h ∘ (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range N) => ℝ) e) := by
    funext u
    simp only [Zp, h, Function.comp, ← hN]
    congr 2
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [e1, e2, ← Measure.map_map mh (Finset.measurable_restrict _),
    ← Measure.map_map mh (MeasurableEquiv.measurable _)]
  unfold Pinf Pn
  rw [Measure.infinitePi_map_restrict,
    (measurePreserving_piCongrLeft (fun _ : ↥(Finset.range N) => μ0) e).map_eq]

end Final

section Assemble

open ProbabilityTheory

lemma card_tendsto : Tendsto (fun n : ℕ => Fintype.card (UpperPair n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sub_atTop_nat 1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := card_eq (n := n)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : ((n - 1 : ℕ) : ℝ) ≤ (Fintype.card (UpperPair n) : ℝ) := by
    rw [h, Nat.cast_sub (by omega)]; push_cast; nlinarith
  exact_mod_cast this

noncomputable def Fc (n : ℕ) (t : ℝ) : ℝ :=
  ((Pinf.map (Zs (Fintype.card (UpperPair n)))) (Set.Iic t)).toReal

lemma Fc_mono (n : ℕ) {t t' : ℝ} (h : t ≤ t') : Fc n t ≤ Fc n t' := by
  unfold Fc
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.2 h))

noncomputable def kap (n : ℕ) : ℝ := Real.sqrt 2 * Real.sqrt (Fintype.card (UpperPair n)) / n

lemma kap_eq {n : ℕ} (hn : 1 ≤ n) : kap n = Real.sqrt (1 - 1 / n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ kap n := by unfold kap; positivity
  rw [← Real.sqrt_sq h0]
  congr 1
  unfold kap
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), card_eq]
  field_simp

lemma kap_tendsto : Tendsto kap atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 - 1 / (n : ℝ))) atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).sqrt
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (kap_eq hn).symm

lemma Fs_eq {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    (Pn n {u | ssum (Wu u) / n ≤ y}).toReal = Fc n (y / kap n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0 : ℝ) < Fintype.card (UpperPair n) := by rw [card_eq]; nlinarith
  have hk : 0 < kap n := by unfold kap; positivity
  unfold Fc
  rw [transfer, Measure.map_apply mZp measurableSet_Iic]
  congr 2
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
  rw [le_div_iff₀ hk]
  have e : ssum (Wu u) / n = Zp n u * kap n := by
    rw [ssum_eq]
    unfold Zp kap
    rw [mean_Xs]
    have hs : Real.sqrt (Fintype.card (UpperPair n)) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hf : ∑ p, fX (u p) = Real.sqrt 2 * ∑ p, (u p - 1 / 2) := by
      unfold fX; rw [Finset.mul_sum]
    rw [hf, mul_zero, sub_zero]
    have e2 : (Real.sqrt (Fintype.card (UpperPair n)))⁻¹ * (Real.sqrt 2 * ∑ p, (u p - 1 / 2)) *
        (Real.sqrt 2 * Real.sqrt (Fintype.card (UpperPair n)) / n) =
        (Real.sqrt 2 * Real.sqrt 2) * (∑ p, (u p - 1 / 2)) *
        (Real.sqrt (Fintype.card (UpperPair n)) * (Real.sqrt (Fintype.card (UpperPair n)))⁻¹)
        / n := by ring
    rw [e2, h2, mul_inv_cancel₀ hs]; ring
  rw [e]

lemma Fs_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => (Pn n {u | ssum (Wu u) / n ≤ y}).toReal) atTop
      (nhds (gaussianCDF y)) := by
  apply sand Fc gaussianCDF y (fun t => (clt_cdf t).comp card_tendsto)
    gaussianCDF_cont.continuousAt
  intro δ hδ
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  have hk : Tendsto (fun n => y / kap n) atTop (nhds y) := by
    have := (tendsto_const_nhds (x := y)).div kap_tendsto one_ne_zero
    rw [div_one] at this; exact this
  have hev := (Metric.tendsto_nhds.1 hk) δ hδ
  filter_upwards [hev, eventually_ge_atTop 2] with n h1 h2
  rw [Real.dist_eq, abs_lt] at h1
  rw [Fs_eq h2]
  constructor
  · simp only [sub_zero]; exact Fc_mono n (by linarith)
  · simp only [add_zero]; exact Fc_mono n (by linarith)

lemma toReal_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {A B C : Set α} (h : A ⊆ B ∪ C) : (μ A).toReal ≤ (μ B).toReal + (μ C).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono h).trans (measure_union_le _ _))

theorem final (x : ℝ) :
    Tendsto (fun n : ℕ => centeredCDF n x) atTop (nhds (gaussianCDF x)) := by
  apply sand (fun n y => (Pn n {u | ssum (Wu u) / n ≤ y}).toReal) gaussianCDF x Fs_tendsto
    gaussianCDF_cont.continuousAt
  intro δ hδ
  set δ' := min δ 1 / 2 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := by
    have := min_le_right δ 1; rw [hδ']; linarith
  have hδ'δ : 2 * δ' ≤ δ := by
    have := min_le_left δ 1; rw [hδ']; linarith
  set η := δ' / 44 with hη
  have hη0 : 0 < η := by positivity
  set Cη := 1 / (2 * η) + 2 / η ^ 2 + 1 / (8 * η ^ 4) with hCη
  refine ⟨fun n => Cη * (1 / (n : ℝ)), ?_, ?_⟩
  · have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := h0.const_mul Cη
    rw [mul_zero] at this; exact this
  · filter_upwards [eventually_ge_atTop (⌈100 / δ'⌉₊ + 1)] with n hn
    have hnR : 100 / δ' ≤ (n : ℝ) := by
      have := Nat.le_ceil (100 / δ')
      have h2 : ((⌈100 / δ'⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2; linarith
    have hn0 : 0 < n := by omega
    set bad := bad1 n η ∪ bad2 n η ∪ bad3 n η with hbad
    have hbadP : (Pn n bad).toReal ≤ Cη * (1 / (n : ℝ)) := by
      have ec : Cη * (1 / (n : ℝ)) =
          1 / (2 * η * n) + 2 / (η ^ 2 * n) + 1 / (8 * η ^ 4 * n) := by rw [hCη]; ring
      rw [ec]
      have a1 := toReal_le_add (μ := Pn n) (A := bad) (B := bad1 n η ∪ bad2 n η)
        (C := bad3 n η) subset_rfl
      have a2 := toReal_le_add (μ := Pn n) (A := bad1 n η ∪ bad2 n η) (B := bad1 n η)
        (C := bad2 n η) subset_rfl
      have := P_bad1 hn0 hη0; have := P_bad2 hn0 hη0; have := P_bad3 hn0 hη0
      linarith
    have hg : ∀ u, u ∉ bad → |largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) -
        ssum (Wu u) / n| ≤ 2 * δ' := fun u hu => good_bound hδ'0 hδ'1 hnR u hu
    rw [cdf_eq]
    constructor
    · have hsub : {u | ssum (Wu u) / n ≤ x - δ} ⊆ {u | largestEigenvalue (symmetricMatrix u) -
          ((n : ℝ) / 2 - 1 / 3) ≤ x} ∪ bad := by
        intro u hu
        by_cases hb : u ∈ bad
        · exact Or.inr hb
        · left
          have := hg u hb
          rw [abs_le] at this
          simp only [Set.mem_ofPred_eq] at hu ⊢
          linarith [this.2]
      have := toReal_le_add (μ := Pn n) hsub
      linarith
    · have hsub : {u | largestEigenvalue (symmetricMatrix u) - ((n : ℝ) / 2 - 1 / 3) ≤ x} ⊆
          {u | ssum (Wu u) / n ≤ x + δ} ∪ bad := by
        intro u hu
        by_cases hb : u ∈ bad
        · exact Or.inr hb
        · left
          have := hg u hb
          rw [abs_le] at this
          simp only [Set.mem_ofPred_eq] at hu ⊢
          linarith [this.1]
      have := toReal_le_add (μ := Pn n) hsub
      linarith

end Assemble

end OMA.P290645

theorem OMA.solution : type_of% @OMA.S_mo_290645.main := OMA.P290645.final


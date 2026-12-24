import OMAStatements.S_mo_508239
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_508239

namespace OMA.P_mo_508239

open PowerSeries Finset
open scoped BigOperators

noncomputable def lin (a : ℤ) : PowerSeries ℤ := 1 + C a * X
noncomputable def geo (a : ℤ) : PowerSeries ℤ := mk fun n => (-a)^n
noncomputable def num {f : ℕ} (b : Fin f → ℤ) := ∏ i, lin (b i)
noncomputable def den {e : ℕ} (a : Fin e → ℤ) := ∏ j, geo (a j)
noncomputable def rho {e f : ℕ} (n : ℕ) (a : Fin e → ℤ) (b : Fin f → ℤ) :=
  coeff n (num b * den a)

lemma lin_geo (a : ℤ) : lin a * geo a = 1 := by
  ext n
  cases n with
  | zero => simp [lin, geo]
  | succ n =>
    rw [lin, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]
    simp [geo, coeff_one, pow_succ]
    ring

lemma num_eq {f : ℕ} (b : Fin f → ℤ) : num b = (chernPoly b : PowerSeries ℤ) := by
  simp only [num, chernPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [lin, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

lemma trunc_den {e : ℕ} (a : Fin e → ℤ) (n : ℕ) :
    trunc (n + 1) (segreSeries a n : PowerSeries ℤ) = trunc (n + 1) (den a) := by
  induction e with
  | zero => simp [segreSeries, den]
  | succ e ih =>
    have hg : (∑ r ∈ range (n + 1), Polynomial.C ((-a 0)^r) * Polynomial.X^r) =
        trunc (n + 1) (geo (a 0)) := by
      simp only [trunc_apply, Nat.Ico_zero_eq_range, geo, coeff_mk, Polynomial.C_mul_X_pow_eq_monomial]
    rw [segreSeries, den, Fin.prod_univ_succ, Fin.prod_univ_succ, hg, Polynomial.coe_mul,
      trunc_trunc_mul]
    change trunc (n + 1) (geo (a 0) * (segreSeries (a ∘ Fin.succ) n : PowerSeries ℤ)) = _
    rw [← trunc_mul_trunc, ih, trunc_mul_trunc]
    rfl

lemma coeff_den {e : ℕ} (a : Fin e → ℤ) (n : ℕ) : coeff n (den a) = segreClass a n := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff n) (trunc_den a n)
  simpa [coeff_trunc, Polynomial.coeff_coe, segreClass] using h.symm

lemma rho_sum {e f : ℕ} (n : ℕ) (a : Fin e → ℤ) (b : Fin f → ℤ) :
    rho n a b = ∑ p ∈ range (n + 1), (chernPoly b).coeff p * segreClass a (n - p) := by
  rw [rho, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (num b) * coeff q (den a))]
  simp [num_eq, coeff_den, Polynomial.coeff_coe]

lemma rho_zero {e f : ℕ} (a : Fin e → ℤ) (b : Fin f → ℤ) : rho 0 a b = 1 := by
  simp [rho, coeff_zero_eq_constantCoeff_apply, num, den, lin, geo]

lemma rho_empty {n f : ℕ} (a : Fin 0 → ℤ) (b : Fin f → ℤ) (h : f < n) :
    rho n a b = 0 := by
  simp only [rho, den, univ_eq_empty, prod_empty, mul_one, num_eq, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) (lt_of_le_of_lt ?_ h)
  calc
    _ ≤ ∑ _ : Fin f, 1 := sum_le_sum fun i _ =>
      (Polynomial.natDegree_add_le _ _).trans (by
        have hf : (Polynomial.C (b i) * Polynomial.X).natDegree ≤ 1 := by
          simpa only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] using
            (Polynomial.natDegree_mul_le (p := Polynomial.C (b i)) (q := Polynomial.X))
        simpa only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and] using hf)
    _ = f := by simp

lemma rho_step {n e f : ℕ} (a : Fin (e + 1) → ℤ) (b : Fin (f + 1) → ℤ) :
    rho (n + 1) a b = rho (n + 1) (a ∘ Fin.succ) (b ∘ Fin.succ) +
      (b 0 - a 0) * rho n a (b ∘ Fin.succ) := by
  have h : lin (b 0) = lin (a 0) + C (b 0 - a 0) * X := by
    simp only [lin, map_sub]
    ring
  have h' : num b * den a = num (b ∘ Fin.succ) * den (a ∘ Fin.succ) +
      C (b 0 - a 0) * (X * (num (b ∘ Fin.succ) * den a)) := by
    conv_lhs =>
      rw [num, Fin.prod_univ_succ, den, Fin.prod_univ_succ, h]
    have ha : den a = geo (a 0) * den (a ∘ Fin.succ) := by
      simp only [den, Fin.prod_univ_succ, Function.comp_apply]
    rw [ha]
    change (lin (a 0) + C (b 0 - a 0) * X) * num (b ∘ Fin.succ) *
      (geo (a 0) * den (a ∘ Fin.succ)) = _
    rw [add_mul, add_mul, show lin (a 0) * num (b ∘ Fin.succ) *
      (geo (a 0) * den (a ∘ Fin.succ)) =
      (lin (a 0) * geo (a 0)) * (num (b ∘ Fin.succ) * den (a ∘ Fin.succ)) by ring,
      lin_geo, one_mul]
    ring
  simp only [rho, h', map_add, coeff_C_mul, coeff_succ_X_mul]

lemma rho_props (n e f : ℕ) (a : Fin e → ℤ) (b : Fin f → ℤ) (h : f + 1 = n + e) :
    (∀ c : ℤ, rho n (fun j => a j + c) (fun i => b i + c) = rho n a b) ∧
    ((∀ i j, a j < b i) → 0 ≤ rho n a b ∧ (0 < e → 0 < rho n a b)) := by
  induction n generalizing e f with
  | zero => simp [rho_zero]
  | succ n ih =>
    induction e generalizing f with
    | zero => simp [rho_empty _ _ (show f < n + 1 by omega)]
    | succ e je =>
      cases f with
      | zero => omega
      | succ f =>
        have hs := je f (a ∘ Fin.succ) (b ∘ Fin.succ) (by omega)
        have ht := ih (e + 1) f a (b ∘ Fin.succ) (by omega)
        refine ⟨fun c => ?_, fun hb => ?_⟩
        · rw [rho_step (fun j => a j + c) (fun i => b i + c), rho_step a b]
          change rho _ (fun j => (a ∘ Fin.succ) j + c) (fun i => (b ∘ Fin.succ) i + c) +
            (b 0 + c - (a 0 + c)) * rho _ (fun j => a j + c) (fun i => (b ∘ Fin.succ) i + c) = _
          rw [hs.1 c, ht.1 c]
          congr 2
          ring
        · rw [rho_step]
          have hp := add_pos_of_nonneg_of_pos (hs.2 (fun i j => hb i.succ j.succ)).1
            (mul_pos (sub_pos.mpr (hb 0 0)) ((ht.2 (fun i j => hb i.succ j)).2 (by omega)))
          exact ⟨hp.le, fun _ => hp⟩

lemma incidence (n e : ℕ) (he : 1 ≤ e) (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) :
    kernelIncidenceDeg n a b = porteousCorank1 n a b := by
  unfold kernelIncidenceDeg porteousCorank1
  rw [← sum_subset (s₁ := range (n + 1)) (fun p hp => mem_range.mpr (by
    have := mem_range.mp hp
    omega)) (fun p hp hq => by
      simp only [mem_range] at hp hq
      rw [if_pos (by omega), mul_zero])]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hp
  rw [if_neg (by omega), show n + e - 1 - p - (e - 1) = n - p by omega]

lemma sample : porteousCorank1 2 (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 1) = 3 := by
  rw [porteousCorank1, ← rho_sum]
  have hz : geo 0 = 1 := by simpa [lin] using lin_geo 0
  rw [rho, den, show (∏ _ : Fin 2, geo 0) = 1 by simp [hz], mul_one, num_eq,
    Polynomial.coeff_coe, chernPoly]
  simpa using (Polynomial.coeff_one_add_X_pow ℤ 3 2)

end OMA.P_mo_508239

open OMA.P_mo_508239

theorem OMA.solution : type_of% @OMA.S_mo_508239.main := by
  refine ⟨?_, incidence, ?_, ?_, sample, ?_⟩
  · intro e a m
    rw [← rho_sum, rho, num, den, ← Finset.prod_mul_distrib]
    simp [lin_geo, PowerSeries.coeff_one]
  · intro n e hn he a b c
    simp only [porteousCorank1, ← rho_sum]
    exact (rho_props n e _ a b (by omega)).1 c
  · intro n e hn he a b hb
    rw [porteousCorank1, ← rho_sum]
    exact ((rho_props n e _ a b (by omega)).2 hb).2 (by omega)
  · intro K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨x,y,z⟩
      simp [rankLeOne32, transMat32, mul_eq_zero]
      tauto
    · rintro ⟨x,y,z⟩
      simp [rankLeOne32, excessMat32, mul_eq_zero]
      tauto
    · intro v
      simp [inKernel32, Fin.forall_fin_succ, excessMat32]
    · intro x y h v
      simp [inKernel32, Fin.forall_fin_succ, excessMat32, mul_eq_zero]
      tauto

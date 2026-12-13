import OMAStatements.S_mo_419714

/-! The finite-dimensional assignment certificate and its sharp two-item gap.
Source: https://mathoverflow.net/questions/419714. Credit: @thomasharvey94. -/
open OMA.S_mo_419714
namespace AssignmentCertificate

private theorem perm_feasible (n : ℕ) (σ : Equiv.Perm (Fin n)) : Feasible (permPlan σ) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · unfold permPlan
    split <;> norm_num
  · simp [permPlan]
  · change (∑ i, (fun x : Fin n => if x = j then (1:ℝ) else 0) (σ i)) = 1
    rw [Equiv.sum_comp σ (fun x : Fin n => if x = j then (1:ℝ) else 0)]
    simp

private theorem linear_budget {n k : ℕ} (Y Z : Table n k) (X : Plan n) (Ω : Feature k → ℝ) (t : ℝ) :
    Fits Y Z X Ω t ↔ 0 ≤ t ∧ ∀ f, Ω f - t ≤ cross Y Z X f ∧ cross Y Z X f ≤ Ω f + t := by
  constructor <;> rintro ⟨ht,h⟩ <;> refine ⟨ht,fun f => ?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (h f)
    constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := h f
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem lower_bound {n k : ℕ} (Y Z : Table n k) (X : Plan n) (Ω H : Feature k → ℝ)
    (r s : Fin n → ℝ) (t : ℝ) (hX : Feasible X) (hf : Fits Y Z X Ω t)
    (hH : (∑ f, |H f|) ≤ 1) (hprice : ∀ i j, r i+s j ≤ prices Y Z H i j) :
    certificate r s H Ω ≤ t := by
  have marg : (∑ i, r i) + ∑ j, s j = ∑ i, ∑ j, X i j * (r i+s j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp [← Finset.sum_mul, hX.2.1]
    · rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hX.2.2]
  have hsw : (∑ i, ∑ j, X i j * prices Y Z H i j) = ∑ f, H f * cross Y Z X f := by
    unfold prices cross
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ f, ∑ j, X i j * (H f * (Y i f.1 * Z j f.2)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ f, ∑ i, ∑ j, X i j * (H f * (Y i f.1 * Z j f.2)) := Finset.sum_comm
      _ = _ := by simp only [mul_left_comm]
  have hdual : (∑ i, r i) + ∑ j, s j ≤ ∑ f, H f * cross Y Z X f :=
    marg.trans_le ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hprice i j) (hX.1 i j)).trans_eq hsw)
  have hres : (∑ f, H f * (cross Y Z X f - Ω f)) ≤ t := calc
    _ ≤ ∑ f, |H f| * t := Finset.sum_le_sum fun f _ => calc
      _ ≤ |H f * (cross Y Z X f - Ω f)| := le_abs_self _
      _ = |H f| * |cross Y Z X f - Ω f| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf.2 f) (abs_nonneg _)
    _ = (∑ f, |H f|)*t := (Finset.sum_mul ..).symm
    _ ≤ 1*t := mul_le_mul_of_nonneg_right hH hf.1
    _ = t := one_mul t
  simp only [mul_sub, Finset.sum_sub_distrib] at hres
  unfold certificate
  linarith

end AssignmentCertificate

open AssignmentCertificate in
theorem OMA.solution : type_of% @OMA.S_mo_419714.main := by
  refine ⟨perm_feasible, fun _ _ => linear_budget, fun _ _ => lower_bound, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [demo, Fin.sum_univ_two]
  · norm_num [demo, Fin.sum_univ_two]
  · refine ⟨by intros; norm_num, by intros; norm_num [Fin.sum_univ_two],
      by intros; norm_num [Fin.sum_univ_two]⟩
  · exact ⟨le_rfl, fun f => by norm_num [cross, demo, Fin.sum_univ_two]⟩
  · intro σ t
    have distinct : σ 0 ≠ σ 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (σ.injective h)
    have cases2 (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases cases2 (σ 0) with h₀ | h₀ <;> rcases cases2 (σ 1) with h₁ | h₁ <;>
      simp_all [Fits, cross, permPlan, demo, Fin.sum_univ_two] <;> norm_num <;>
      (intro h; linarith)
  · intro n a b σ ha hb
    have h (i : Fin n) : (2*a i-1)*(2*b (σ i)-1) =
        4*(a i*b (σ i)) - 2*a i - 2*b (σ i) + 1 := by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Equiv.sum_comp σ b, ha, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring

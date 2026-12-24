import OMAStatements.S_mo_313543
import Mathlib

namespace OMA.P_mo_313543
open OMA.S_mo_313543

def A : G := ⟨!![-2, -1; -1, -1], by simp [Matrix.det_fin_two_of]⟩
def B : G := ⟨!![-2, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
def H : G := ⟨!![-1, -2; 1, 1], by simp [Matrix.det_fin_two_of]⟩

lemma g_val : ((comm A B : G) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 1, 2] := by
  simp only [OMA.S_mo_313543.comm, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  simp only [A, B]
  rw [Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of]
  simp

lemma conj_g : H * comm A B * H⁻¹ = (comm A B)⁻¹ := by
  apply Subtype.ext
  show ((H * comm A B * H⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ) = (((comm A B)⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℤ)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, g_val]
  simp only [H]
  rw [Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of]
  simp

lemma even_pow (k : ℕ) : comm ((comm A B) ^ k) H = (comm A B) ^ (2 * k) := by
  have h1 : H * (comm A B) ^ k * H⁻¹ = ((comm A B) ^ k)⁻¹ := by
    have := map_pow (MulAut.conj H) (comm A B) k
    simp only [MulAut.conj_apply] at this
    rw [this, conj_g, inv_pow]
  have h2 : H * ((comm A B) ^ k)⁻¹ * H⁻¹ = (comm A B) ^ k := by
    have : H * ((comm A B) ^ k)⁻¹ * H⁻¹ = (H * (comm A B) ^ k * H⁻¹)⁻¹ := by group
    rw [this, h1, inv_inv]
  show (comm A B) ^ k * H * ((comm A B) ^ k)⁻¹ * H⁻¹ = (comm A B) ^ (2 * k)
  calc (comm A B) ^ k * H * ((comm A B) ^ k)⁻¹ * H⁻¹
      = (comm A B) ^ k * (H * ((comm A B) ^ k)⁻¹ * H⁻¹) := by group
    _ = (comm A B) ^ (2 * k) := by rw [h2, ← pow_add, two_mul]

lemma exists_list (n : ℕ) : ∃ l : List (G × G), l.length ≤ 2 ∧ product l = (comm A B) ^ n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨[((comm A B) ^ k, H)], by simp, by simp [product, even_pow]⟩
  · refine ⟨[((comm A B) ^ k, H), (A, B)], by simp, ?_⟩
    simp [product, even_pow, pow_succ]

end OMA.P_mo_313543

open OMA.S_mo_313543 OMA.P_mo_313543 in
theorem OMA.solution : type_of% @OMA.S_mo_313543.main := by
  classical
  refine ⟨comm A B, ?_, ?_⟩
  · rw [g_val]; simp [Matrix.trace_fin_two]
  have hex : ∀ n, ∃ m, ∃ l : List (G × G), l.length = m ∧ product l = (comm A B) ^ n :=
    fun n => let ⟨l, _, hl⟩ := exists_list n; ⟨l.length, l, rfl, hl⟩
  refine ⟨fun n => Nat.find (hex n), fun n => ⟨Nat.find_spec (hex n), fun l hl =>
    Nat.find_min' (hex n) ⟨l, rfl, hl⟩⟩, ?_⟩
  have hle : ∀ n, Nat.find (hex n) ≤ 2 := fun n => by
    obtain ⟨l, hl2, hl⟩ := exists_list n
    exact le_trans (Nat.find_min' (hex n) ⟨l, rfl, hl⟩) hl2
  have hlim : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => ?_) (fun n => ?_)
  · positivity
  · simp only
    have h := hle (n + 1)
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h

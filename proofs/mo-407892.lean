import OMAStatements.S_mo_407892
import Mathlib

namespace OMA.P_mo_407892

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma summable_inv_sq : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine h.congr (fun n => ?_)
  push_cast
  rw [div_pow, one_pow]

lemma not_summable_inv : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  intro h
  have h' : Summable (fun n : ℕ => (fun m : ℕ => 1 / (m : ℝ)) (n + 1)) :=
    h.congr (fun n => by simp)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h')

noncomputable def u : L2 :=
  ⟨fun n => 1 / ((n : ℝ) + 1), show Memℓp (fun n : ℕ => 1 / ((n : ℝ) + 1)) 2 by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    refine summable_inv_sq.congr (fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    norm_num⟩

noncomputable def b : HilbertBasis ℕ ℝ L2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ L2)

lemma inner_b (x : L2) (n : ℕ) : inner ℝ x (b n) = x n := by
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
  rfl

end OMA.P_mo_407892

open OMA.P_mo_407892 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro hmain
  have hu0 : u ≠ 0 := by
    intro h
    have := congrArg (fun v : L2 => v 0) h
    simp [u] at this
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  let w : L2 := ‖u‖ • b 0
  have hw : ‖w‖ = ‖u‖ := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos hnu, b.orthonormal.1 0, mul_one]
  let Rf := Submodule.reflection (Submodule.span ℝ {w - u})ᗮ
  have hR : Rf w = u := Submodule.reflection_sub hw
  let e : HilbertBasis ℕ ℝ L2 := HilbertBasis.ofRepr (Rf.symm.trans b.repr)
  have he : ∀ n, e n = Rf (b n) := by
    intro n
    rw [← HilbertBasis.repr_symm_single e, ← HilbertBasis.repr_symm_single b]
    rfl
  let α : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hα : ∀ n, 0 < α n := fun n => by positivity
  obtain ⟨β, hβ, hβs, Rr, hRr, hsub⟩ := hmain L2 e b α hα summable_inv_sq 1 one_pos
  let x : L2 := e 0
  have hx : x ∈ OMA.S_mo_407892.ellipsoid e α 1 := by
    have hcoef : (fun n => (inner ℝ x (e n)) ^ 2 / (α n) ^ 2) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst hn
        simp only [x, real_inner_self_eq_norm_sq, e.orthonormal.1 0, α]
        norm_num
      · simp only [x, if_neg hn]
        rw [e.orthonormal.2 (Ne.symm hn)]
        simp
    refine ⟨?_, ?_⟩
    · rw [hcoef]
      exact summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
    · rw [hcoef, tsum_ite_eq]
  have hx2 := (hsub hx).1
  have hxval : ∀ n, x n = ‖u‖⁻¹ * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hR' : ‖u‖ • Rf (b 0) = u := by
      rw [← map_smul]; exact hR
    have h1 : x = ‖u‖⁻¹ • u := by
      calc x = Rf (b 0) := he 0
        _ = ‖u‖⁻¹ • (‖u‖ • Rf (b 0)) := by rw [smul_smul, inv_mul_cancel₀ hnu.ne', one_smul]
        _ = ‖u‖⁻¹ • u := by rw [hR']
    rw [h1]
    rfl
  -- |x n| ≤ (x n² / β n² + β n²) / 2
  have habs : Summable (fun n => |x n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      ((hx2.add (hβs)).div_const 2)
    have hb := hβ n
    simp only [inner_b] at *
    have key : 2 * |x n| * β n ^ 2 ≤ x n ^ 2 + (β n ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (|x n| - β n ^ 2), sq_abs (x n)]
    have hb2 : 0 < β n ^ 2 := by positivity
    have hq : x n ^ 2 / β n ^ 2 * β n ^ 2 = x n ^ 2 := div_mul_cancel₀ _ hb2.ne'
    nlinarith [key, hq, hb2]
  apply not_summable_inv
  have := habs.mul_left ‖u‖
  refine this.congr (fun n => ?_)
  rw [hxval, abs_mul, abs_of_pos (inv_pos.2 hnu), abs_of_pos (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))]
  field_simp

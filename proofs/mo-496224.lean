import OMAStatements.S_mo_496224

open OMA.S_mo_496224
open scoped ContDiff Laplacian RealInnerProductSpace
open Set InnerProductSpace

namespace OMA.P_mo_496224

lemma lap_sq (n : ℕ) (x : Space n) :
    (Δ (fun y : Space n => ‖y‖ ^ 2)) x = 2 * (n : ℝ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, fderiv_norm_sq]
  let L : Space n →L[ℝ] (Space n →L[ℝ] ℝ) := 2 • innerSL ℝ
  change (∑ i, fderiv ℝ L x (stdOrthonormalBasis ℝ (Space n) i)
    (stdOrthonormalBasis ℝ (Space n) i)) = _
  rw [L.fderiv]
  have h (i : Fin (Module.finrank ℝ (Space n))) :
      L (stdOrthonormalBasis ℝ (Space n) i)
        (stdOrthonormalBasis ℝ (Space n) i) = 2 := by
    simp [L]
    exact inner_self_eq_one_of_norm_eq_one ((stdOrthonormalBasis ℝ (Space n)).orthonormal.norm_eq_one i)
  simp_rw [h]
  simp [Space, finrank_euclideanSpace_fin, mul_comm]

lemma time_deriv (n : ℕ) (e t : ℝ) (x : Space n) :
    deriv (fun s : ℝ => (1+s-‖x‖^2)/(2*(n:ℝ)+e)) t = (2*(n:ℝ)+e)⁻¹ := by
  have h := (((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).sub_const
    (‖x‖^2)).div_const (2*(n:ℝ)+e)
  simpa using h.deriv

end OMA.P_mo_496224

open OMA.P_mo_496224

theorem OMA.solution : type_of% @OMA.S_mo_496224.main := by
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine ⟨fun e t x => (1+t-‖x‖^2)/(2*(n:ℝ)+e), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    change ContDiff ℝ ∞ (fun p : ℝ × Space n => (1+p.1-‖p.2‖^2)/(2*(n:ℝ)+e))
    exact ((contDiff_const.add contDiff_fst).sub (contDiff_snd.norm_sq ℝ)).div_const _
  · intro e he t ht x hx
    rw [time_deriv]
    have hcd : ContDiffAt ℝ 2 (fun y : Space n => ‖y‖^2) x :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hc : ContDiffAt ℝ 2 (fun _ : Space n => 1+t) x := contDiffAt_const
    have heq : (fun y : Space n => (1+t-‖y‖^2)/(2*(n:ℝ)+e)) =
        (2*(n:ℝ)+e)⁻¹ • ((fun _ : Space n => 1+t) - (fun y => ‖y‖^2)) := by
      ext y
      simp [div_eq_mul_inv, mul_comm]
    change e * (2*(n:ℝ)+e)⁻¹ - (Δ ((fun y : Space n => (1+t-‖y‖^2)/(2*(n:ℝ)+e)) : Space n → ℝ) : Space n → ℝ) x = 1
    rw [heq, InnerProductSpace.laplacian_smul (f := (fun _ : Space n => 1+t) - (fun y => ‖y‖^2)) _ (hc.sub hcd),
      hc.laplacian_sub hcd, lap_sq]
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_sub, smul_eq_mul]
    have hd : 2*(n:ℝ)+e ≠ 0 := by positivity
    field_simp
    <;> ring
  · intro e he t ht x hx
    simp [hx]
  · intro e he t ht x hx
    let a : ℝ := 1+t-‖x‖^2
    let b : ℝ := 2*(n:ℝ)
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have ha2 : a ≤ 2 := by dsimp [a]; nlinarith [ht.2, sq_nonneg ‖x‖]
    have hb : 2 ≤ b := by dsimp [b]; linarith
    have hbp : 0 < b := by linarith
    have hbe : 0 < b+e := by linarith [he.1]
    have hd : 0 < b*(b+e) := mul_pos hbp hbe
    change |a/(b+e)-a/(b+0)| ≤ e
    rw [add_zero]
    have eq : a/(b+e)-a/b = -(a*e/(b*(b+e))) := by
      field_simp
      <;> ring
    rw [eq, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg ha he.1) hd.le)]
    apply (div_le_iff₀ hd).2
    have hm : a ≤ b*(b+e) := by
      calc
        a ≤ 2 := ha2
        _ ≤ 2*2 := by norm_num
        _ ≤ b*(b+e) := mul_le_mul hb (by linarith [he.1]) (by norm_num) hbp.le
    simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right hm he.1
  · intro e he t ht
    rw [time_deriv]
    apply (inv_le_inv₀ (by positivity) (by linarith [he.1])).2
    linarith [he.2]
  · intro v hc hd h0 h1
    obtain ⟨t, ht, htv⟩ := exists_deriv_eq_slope v (by norm_num : (0:ℝ)<1) hc hd
    refine ⟨t, ht, ?_⟩
    rw [htv]
    norm_num at h0 h1 ⊢
    have h0' := (abs_le.mp h0).2
    have h1' := (abs_le.mp h1).1
    have heq : (2:ℝ)/(2*(n:ℝ)) = (n:ℝ)⁻¹ := by
      field_simp
      <;> ring
    rw [heq] at h1'
    linarith

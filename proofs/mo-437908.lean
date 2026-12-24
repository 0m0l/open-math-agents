import OMAStatements.S_mo_437908

open OMA.S_mo_437908
open scoped Matrix.Norms.Operator

namespace OMA.P_mo_437908

lemma norm2 (a : Mat) :
    ‖a‖ = max (‖a 0 0‖ + ‖a 0 1‖) (‖a 1 0‖ + ‖a 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  simp only [Fin.sum_univ_two, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]
  change ((max _ _ : NNReal) : ℝ) = _
  rw [NNReal.coe_max]
  simp [Finset.sum_pair, NNReal.coe_add]

lemma diag_iff (u : Matˣ) (hu : quasi u) :
    ((u : Mat) 0 1 = 0 ∧ (u : Mat) 1 0 = 0) ↔
    (‖((u⁻¹ : Matˣ) : Mat) 1 0‖ < ‖((u⁻¹ : Matˣ) : Mat) 0 0‖ ∧
     ‖((u⁻¹ : Matˣ) : Mat) 0 1‖ < ‖((u⁻¹ : Matˣ) : Mat) 1 1‖) := by
  let a : Mat := u
  let b : Mat := ↑(u⁻¹ : Matˣ)
  change (a 0 1 = 0 ∧ a 1 0 = 0) ↔ _
  have hab : a * b = 1 := u.val_inv
  have h00 := congrArg (fun m : Mat => m 0 0) hab
  have h01 := congrArg (fun m : Mat => m 0 1) hab
  have h10 := congrArg (fun m : Mat => m 1 0) hab
  have h11 := congrArg (fun m : Mat => m 1 1) hab
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  constructor
  · rintro ⟨ha, hb⟩
    simp [ha, hb] at h00 h01 h10 h11
    have na : a 0 0 ≠ 0 := by intro e; simp [e] at h00
    have nb : a 1 1 ≠ 0 := by intro e; simp [e] at h11
    have nc : b 0 0 ≠ 0 := by intro e; simp [e] at h00
    have nd : b 1 1 ≠ 0 := by intro e; simp [e] at h11
    have e01 := h01.resolve_left na
    have e10 := h10.resolve_left nb
    change ‖b 1 0‖ < ‖b 0 0‖ ∧ ‖b 0 1‖ < ‖b 1 1‖
    simpa [e01, e10] using And.intro (norm_pos_iff.mpr nc) (norm_pos_iff.mpr nd)
  · intro hh
    change ‖b 1 0‖ < ‖b 0 0‖ ∧ ‖b 0 1‖ < ‖b 1 1‖ at hh
    have q0 : ‖b * (!![1, 0; 0, 0] : Mat) * a‖ = 1 := by
      change ‖b * _ * a‖ = _
      rw [hu (!![1, 0; 0, 0] : Mat)]
      simp [norm2]
    have q1 : ‖b * (!![0, 0; 0, 1] : Mat) * a‖ = 1 := by
      rw [hu (!![0, 0; 0, 1] : Mat)]
      simp [norm2]
    have s0 := le_max_left
      (‖(b * (!![1, 0; 0, 0] : Mat) * a) 0 0‖ + ‖(b * (!![1, 0; 0, 0] : Mat) * a) 0 1‖)
      (‖(b * (!![1, 0; 0, 0] : Mat) * a) 1 0‖ + ‖(b * (!![1, 0; 0, 0] : Mat) * a) 1 1‖)
    have s1 := le_max_right
      (‖(b * (!![0, 0; 0, 1] : Mat) * a) 0 0‖ + ‖(b * (!![0, 0; 0, 1] : Mat) * a) 0 1‖)
      (‖(b * (!![0, 0; 0, 1] : Mat) * a) 1 0‖ + ‖(b * (!![0, 0; 0, 1] : Mat) * a) 1 1‖)
    rw [← norm2, q0] at s0
    rw [← norm2, q1] at s1
    simp [Matrix.mul_apply, Fin.sum_univ_two, norm_mul] at s0 s1
    have t0 := norm_add_le (a 0 0 * b 0 0) (a 0 1 * b 1 0)
    have t1 := norm_add_le (a 1 0 * b 0 1) (a 1 1 * b 1 1)
    rw [h00, norm_one, norm_mul, norm_mul] at t0
    rw [h11, norm_one, norm_mul, norm_mul] at t1
    constructor
    · by_contra hn
      have hp := mul_pos (norm_pos_iff.mpr hn) (sub_pos.mpr hh.1)
      nlinarith
    · by_contra hn
      have hp := mul_pos (norm_pos_iff.mpr hn) (sub_pos.mpr hh.2)
      nlinarith

noncomputable def rot (z : ℂ) : Matˣ where
  val := !![Complex.cos z, -Complex.sin z; Complex.sin z, Complex.cos z]
  inv := !![Complex.cos z, Complex.sin z; -Complex.sin z, Complex.cos z]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    have h := Complex.sin_sq_add_cos_sq (x := z)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | (linear_combination h <;> done) | (linear_combination -h <;> done) | ring
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    have h := Complex.sin_sq_add_cos_sq (x := z)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> first | (linear_combination h <;> done) | (linear_combination -h <;> done) | ring

lemma rot_cont : Continuous rot := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [rot, Function.comp_def] <;> fun_prop

lemma quasi_of_norm (u : Matˣ) (h : ‖(u : Mat)‖ = 1)
    (h' : ‖((u⁻¹ : Matˣ) : Mat)‖ = 1) : quasi u := by
  intro a
  let b : Mat := ↑(u⁻¹ : Matˣ)
  let c : Mat := u
  change ‖b * a * c‖ = ‖a‖
  have hh : c * b = 1 := u.val_inv
  have hh' : b * c = 1 := u.inv_val
  have le1 := norm_mul_le (b * a) c
  have le2 := norm_mul_le b a
  have le3 := norm_mul_le (c * (b * a * c)) b
  have le4 := norm_mul_le c (b * a * c)
  change ‖c‖ = 1 at h
  change ‖b‖ = 1 at h'
  simp only [h, h', one_mul, mul_one] at le1 le2 le3 le4
  have e : c * (b * a * c) * b = a := by
    calc
      _ = (c * b) * a * (c * b) := by simp only [mul_assoc]
      _ = a := by simp [hh]
  rw [e] at le3
  exact le_antisymm (le1.trans le2) (le3.trans le4)

end OMA.P_mo_437908

open OMA.P_mo_437908

theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  rintro ⟨H, hc, h0, h1, hf⟩
  let f : ℂ → Matˣ := fun z => H (1, rot z)
  have cf : Continuous f := hc.comp (continuous_const.prodMk rot_cont)
  have ca : Continuous (fun z => (f z : Mat)) := Units.continuous_val.comp cf
  have cb : Continuous (fun z => ((f z)⁻¹ : Matˣ) : ℂ → Mat) :=
    Units.continuous_coe_inv.comp cf
  let S : Set ℂ := {z | (f z : Mat) 0 1 = 0 ∧ (f z : Mat) 1 0 = 0}
  have hclosed : IsClosed S :=
    (isClosed_eq (ca.matrix_elem 0 1) continuous_const).inter
      (isClosed_eq (ca.matrix_elem 1 0) continuous_const)
  have hopen : IsOpen S := by
    have e : S = {z | ‖((f z)⁻¹ : Matˣ).val 1 0‖ < ‖((f z)⁻¹ : Matˣ).val 0 0‖} ∩
        {z | ‖((f z)⁻¹ : Matˣ).val 0 1‖ < ‖((f z)⁻¹ : Matˣ).val 1 1‖} := by
      ext z
      exact diag_iff (f z) (h1 (rot z))
    rw [e]
    exact (isOpen_lt (cb.matrix_elem 1 0).norm (cb.matrix_elem 0 0).norm).inter
      (isOpen_lt (cb.matrix_elem 0 1).norm (cb.matrix_elem 1 1).norm)
  have q0 : quasi (rot 0) := quasi_of_norm _ (by simp [rot, norm2]) (by simp [rot, norm2])
  have q1 : quasi (rot (Real.pi / 2 : ℂ)) := quasi_of_norm _
    (by simp [rot, norm2]) (by simp [rot, norm2])
  have hz : (0 : ℂ) ∈ S := by
    change (f 0 : Mat) 0 1 = 0 ∧ (f 0 : Mat) 1 0 = 0
    dsimp only [f]
    rw [hf 1 _ q0]
    simp [rot]
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hz⟩
  have hp : (Real.pi / 2 : ℂ) ∈ S := by simp [hall]
  change (f (Real.pi / 2) : Mat) 0 1 = 0 ∧ (f (Real.pi / 2) : Mat) 1 0 = 0 at hp
  dsimp only [f] at hp
  rw [hf 1 _ q1] at hp
  simp [rot] at hp

import OMAStatements.S_mo_373415
import Mathlib
open OMA.S_mo_373415 MvPolynomial Matrix
noncomputable section
private def liftU (k) : Q k →ₐ[ℂ] P k := aeval (fun a => X a.val)
private lemma diffmem {k} (p : P k) : p - liftU k (restrictP k p) ∈ equations k := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [liftU, restrictP]
  | add p q hp hq => simpa [map_add,add_sub_add_comm] using (equations k).add_mem hp hq
  | mul_X p a hp =>
    have hx : X a - liftU k (restrictP k (X a)) ∈ equations k := by
      rcases a with ⟨i,j⟩
      by_cases h : i < j
      · simp [liftU, restrictP, substU, h]
      · by_cases e : i = j
        · subst j; simp [liftU, restrictP, substU]; apply Ideal.subset_span; exact Or.inr ⟨i,rfl⟩
        · simp [restrictP, substU, h, e]; apply Ideal.subset_span; exact Or.inl ⟨i,j,by omega,rfl⟩
    simp only [map_mul]
    convert (equations k).add_mem ((equations k).mul_mem_left p hx) ((equations k).mul_mem_right (liftU k (restrictP k (X a))) hp) using 1 <;> ring
private lemma kills (k) : equations k ≤ RingHom.ker (restrictP k).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ (⟨i,j,h,rfl⟩ | ⟨i,rfl⟩)
  · change restrictP k (X (i,j)) = 0
    simp [restrictP, substU, not_lt.mpr h.le, ne_of_gt h]
  · change restrictP k (X (i,i) - 1) = 0
    simp [restrictP, substU]
private def upperG {k} (v : Upper k → ℂ) : G k := ⟨Matrix.of (fun i j => eval v (substU (i,j))), by
  rw [Matrix.det_of_upperTriangular]; · simp [substU]
  · intro i j h; change j < i at h; simp [substU, not_lt.mpr h.le, ne_of_gt h]⟩
private lemma compat {k} (v : Upper k → ℂ) (p : P k) : eval v (restrictP k p) = val p (upperG v) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictP,val]
  | add p q hp hq => simpa [val] using congrArg₂ (·+·) hp hq
  | mul_X p a hp => simp [restrictP,val] at *; rw [hp]; rfl
private def rowInv (j : Fin 3) : A := ⟨a 0 j, ⟨⟨X (0,j), by funext g; simp [a,val]⟩, by
  intro u hu g; change (u.1*g.1) 0 j = _; simp [Matrix.mul_apply, Fin.sum_univ_three,hu.2,hu.1 0 1 (by decide),hu.1 0 2 (by decide),a]⟩⟩
private def minorInv (i j : Fin 3) : A := ⟨d i j, ⟨⟨X (0,i)*X (1,j)-X (0,j)*X (1,i), by funext g; simp [val,d,a,Pi.sub_apply,Pi.mul_apply]⟩, by
  intro u hu g; change (u.1*g.1) 0 i * (u.1*g.1) 1 j - (u.1*g.1) 0 j * (u.1*g.1) 1 i = _
  simp [Matrix.mul_apply,Fin.sum_univ_three,hu.2,hu.1 0 1 (by decide),hu.1 0 2 (by decide),hu.1 1 2 (by decide),d,a,Pi.sub_apply,Pi.mul_apply]; ring⟩⟩
private def cycle₁ : G 3 := ⟨!![0,1,0;0,0,1;1,0,0],by norm_num [Matrix.det_fin_three]; change (1:ℂ)*1=1; norm_num⟩
private def cycle₂ : G 3 := ⟨!![0,0,1;1,0,0;0,1,0],by norm_num [Matrix.det_fin_three]; change (1:ℂ)*1=1; norm_num⟩
private lemma vanish (g : G 3) (h : a 0 0 g = 0) (h' : d 0 1 g = 0) : principal ≤ RingHom.ker ((Pi.evalRingHom _ g).comp (inv 3).val.toRingHom) := by
  apply Ideal.span_le.mpr
  rintro f (hf|hf) <;> change f.1 g = 0 <;> rw [hf] <;> assumption
theorem OMA.solution : type_of% @OMA.S_mo_373415.main := by
  refine ⟨?_, ⟨rowInv 0, Ideal.subset_span (Or.inl rfl), by change (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 ≠ 0; simp⟩, ⟨?_⟩⟩
  · intro k hk f p hp
    constructor
    · intro h; exact ⟨p,by simpa [h] using diffmem p,hp⟩
    · rintro ⟨q,hq,he⟩
      apply MvPolynomial.funext
      intro v
      have H : restrictP k q = 0 := kills k hq
      rw [compat, ← hp, he, ← compat, H]
  · intro e
    let m := Ideal.Quotient.mk principal
    have H : rowInv 1 * minorInv 0 2 = rowInv 0 * minorInv 1 2 + rowInv 2 * minorInv 0 1 := by
      apply Subtype.ext; funext g; change a 0 1 g * d 0 2 g = a 0 0 g * d 1 2 g + a 0 2 g * d 0 1 g; simp [d,Pi.mul_apply,Pi.sub_apply]; ring
    have hz : m (rowInv 1) * m (minorInv 0 2) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem,H]
      apply Ideal.add_mem
      · apply Ideal.mul_mem_right; exact Ideal.subset_span (Or.inl rfl)
      · apply Ideal.mul_mem_left; exact Ideal.subset_span (Or.inr rfl)
    have hz' := congrArg e hz
    rw [map_mul,map_zero,mul_eq_zero] at hz'
    rcases hz' with h|h
    · have hm := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans e.map_zero.symm))
      have hv := vanish cycle₁ (by rfl) (by change (0:ℂ)*0-1*0=0; norm_num) hm
      change (1:ℂ) = 0 at hv; exact one_ne_zero hv
    · have hm := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans e.map_zero.symm))
      have hv := vanish cycle₂ (by rfl) (by change (0:ℂ)*0-0*1=0; norm_num) hm
      change (0:ℂ)*0-1*1=0 at hv; norm_num at hv

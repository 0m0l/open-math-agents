-- Credit: @zhibuzhibu
import OMAStatements.S_mo_447180

namespace OMA.Work

theorem det_involution {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Involutive f) :
    f.det = (-1 : K) ^ Module.finrank K (V ⧸ (Module.End.eigenspace f 1)) := by
  let W := (Module.End.eigenspace f 1)
  have hw : W ≤ W.comap f := by
    intro v hv
    have hv' : f v = v := by
      simpa using (Module.End.mem_eigenspace_iff.mp hv)
    simpa [Submodule.mem_comap, hv'] using hv
  have hr : f.restrict hw = (LinearMap.id : W →ₗ[K] W) := by
    ext v
    simpa using (Module.End.mem_eigenspace_iff.mp v.property)
  have hq : W.mapQ W f hw = (-1 : K) • (LinearMap.id : (V ⧸ W) →ₗ[K] (V ⧸ W)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    change (Submodule.Quotient.mk (f v) : V ⧸ W) =
      (-1 : K) • Submodule.Quotient.mk v
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.eq W).2
    apply Module.End.mem_eigenspace_iff.mpr
    simp [hf v, add_comm]
  rw [f.det_eq_det_mul_det W hw, hr, hq]
  simp [W]

theorem det_with_dimensions {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (r : ℕ)
    (hf : Function.Involutive f) (hd : Module.finrank K V = (2 * r) ^ 2)
    (hp : Module.finrank K ((Module.End.eigenspace f 1)) = r * (2 * r - 1) ∨
      Module.finrank K ((Module.End.eigenspace f 1)) = r * (2 * r + 1)) :
    f.det = (-1 : K) ^ r := by
  by_cases hz : r = 0
  · subst r
    simpa using LinearMap.det_eq_one_of_finrank_eq_zero (by simpa using hd) f
  have ht : 2 * r - 1 + 1 = 2 * r := Nat.sub_add_cancel (by omega)
  have hm := congrArg (fun n : ℕ => r * n) ht
  simp only [Nat.mul_add, Nat.mul_one] at hm
  have hdim := ((Module.End.eigenspace f 1)).finrank_quotient_add_finrank
  rw [hd] at hdim
  rw [det_involution f hf]
  rcases hp with hp | hp
  · have hq : Module.finrank K (V ⧸ (Module.End.eigenspace f 1)) = r * (2 * r + 1) := by
      rw [hp] at hdim
      nlinarith
    rw [hq, Nat.mul_comm r, pow_mul]
    simp [pow_add, pow_mul]
  · have hq : Module.finrank K (V ⧸ (Module.End.eigenspace f 1)) = r * (2 * r - 1) := by
      rw [hp] at hdim
      nlinarith
    have ho : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    rw [hq, Nat.mul_comm r, pow_mul, ho.neg_one_pow]

theorem transpose_sign :
    Equiv.Perm.sign (Equiv.prodComm (Fin 6) (Fin 6)) = -1 := by
  have hp : (Equiv.prodComm (Fin 6) (Fin 6)) ^ 2 = 1 := by
    ext p <;> rfl
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp]
  have hc : Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin 6) (Fin 6))) = 6 := by
    decide
  rw [hc]
  norm_num

theorem transpose_det :
    (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap.det = -1 := by
  let b := Matrix.stdBasis ℚ (Fin 6) (Fin 6)
  let t := (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap
  have hb : t ∘ b = b ∘ Equiv.prodComm (Fin 6) (Fin 6) := by
    funext p
    rcases p with ⟨i, j⟩
    simp [t, b, Matrix.stdBasis_eq_single, Matrix.transpose_single]
  calc
    t.det = b.det (t ∘ b) := by simp [Module.Basis.det_self]
    _ = b.det (b ∘ Equiv.prodComm (Fin 6) (Fin 6)) := congrArg b.det hb
    _ = -1 := by
      rw [AlternatingMap.map_perm, transpose_sign]
      simp [Module.Basis.det_self]

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_447180.main := by
  constructor
  · intro K V _ _ _ _ _ f r hf hd hp
    have hdet := OMA.Work.det_with_dimensions f r hf hd hp
    exact ⟨hdet, fun he => hdet.trans he.neg_one_pow⟩
  · refine ⟨?_, ?_, OMA.Work.transpose_det⟩
    · intro X
      exact Matrix.transpose_transpose X
    · intro X Y
      exact Matrix.transpose_mul X Y

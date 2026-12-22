import OMAStatements.S_mo_338621

open OMA.S_mo_338621

namespace OMA.P_mo_338621

lemma charEq (N : ℕ) [NeZero N] (j k : ZMod N) :
    fourierChar N j k = ZMod.stdAddChar (j * k) := by
  calc
    fourierChar N j k = ZMod.stdAddChar (↑(j.val * k.val) : ZMod N) := by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, fourierChar]
    _ = _ := by rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma convDFT (N d : ℕ) [NeZero N] (U V : ZMod N → Fin d → ℂ) (k : ZMod N) :
    dftMat (vecConv U V) k = Matrix.of (fun a b => dftVec U k a * dftVec V k b) := by
  ext a b
  simp only [dftMat, vecConv, Matrix.of_apply, dftVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ ?_
  intro t
  change U j a * V (t - j) b * fourierChar N t (-k) =
    U j a * fourierChar N j (-k) * (V (t - j) b * fourierChar N (t - j) (-k))
  simp only [charEq]
  have he : t * -k = j * -k + (t - j) * -k := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

lemma invMat (N d : ℕ) [NeZero N] (M : ZMod N → Matrix (Fin d) (Fin d) ℂ)
    (t : ZMod N) : idftMat (dftMat M) t = M t := by
  ext a b
  let f : ZMod N → ℂ := fun j => M j a b
  have hd (k : ZMod N) : dftMat M k a b = ZMod.dft f k := by
    simp only [dftMat, Matrix.of_apply, ZMod.dft_apply, smul_eq_mul, charEq, mul_neg]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  calc
    idftMat (dftMat M) t a b = (ZMod.dft.symm (ZMod.dft f)) t := by
      simp only [idftMat, Matrix.of_apply, hd, charEq, ZMod.invDFT_apply, smul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_comm t k, mul_comm]
    _ = M t a b := congrFun (LinearEquiv.symm_apply_apply ZMod.dft f) t

end OMA.P_mo_338621

theorem OMA.solution : type_of% @OMA.S_mo_338621.main := by
  intro N d inst U V
  have h := OMA.P_mo_338621.convDFT N d U V
  refine ⟨h, ?_⟩
  intro t
  have he : (fun k => Matrix.of (fun a b => dftVec U k a * dftVec V k b)) =
      dftMat (vecConv U V) := funext fun k => (h k).symm
  rw [he]
  exact OMA.P_mo_338621.invMat N d (vecConv U V) t

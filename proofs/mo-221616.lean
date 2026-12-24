import OMAStatements.S_mo_221616

open Matrix

namespace OMA.Aux

lemma bp_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) (n : ℕ) :
    fromBlocks (OMA.S_mo_221616.blockPowers A B C D n).1
      (OMA.S_mo_221616.blockPowers A B C D n).2.1
      (OMA.S_mo_221616.blockPowers A B C D n).2.2.1
      (OMA.S_mo_221616.blockPowers A B C D n).2.2.2 = (fromBlocks A B C D) ^ n := by
  induction n with
  | zero => simp [OMA.S_mo_221616.blockPowers, fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ← ih, fromBlocks_multiply]
    rfl

lemma exp_posDef {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hH : H.IsHermitian) : (NormedSpace.exp H).PosDef := by
  set K := NormedSpace.exp ((1/2 : ℝ) • H) with hK
  have hKh : K.IsHermitian := by
    apply Matrix.IsHermitian.exp
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hH.eq]; simp
  have hE : NormedSpace.exp H = Kᴴ * K := by
    rw [hKh.eq, ← pow_two, hK, ← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  rw [hE]
  apply PosDef.conjTranspose_mul_self
  have hu : IsUnit K := Matrix.isUnit_exp _
  intro u v huv
  have := congrArg (fun w => K⁻¹ *ᵥ w) huv
  simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det K).mp hu)] using this

lemma elim_eq_iff {a b : Type*} (f f' : a → ℝ) (g g' : b → ℝ) :
    Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma pivot {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (P : Matrix a a ℝ) (Q : Matrix a b ℝ) (R : Matrix b a ℝ) (S : Matrix b b ℝ)
    (hP : IsUnit P.det) (x : a → ℝ) (y : b → ℝ) (z : a → ℝ) (w : b → ℝ) :
    (fromBlocks P Q R S *ᵥ Sum.elim x y = Sum.elim z w) ↔
      (fromBlocks P⁻¹ (-(P⁻¹ * Q)) (R * P⁻¹) (S - R * P⁻¹ * Q) *ᵥ Sum.elim z y =
        Sum.elim x w) := by
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hP
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  rw [fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [elim_eq_iff, elim_eq_iff]
  have k1 : ∀ v, P⁻¹ *ᵥ P *ᵥ v = v := fun v => by rw [mulVec_mulVec, h1, one_mulVec]
  have k2 : ∀ v, P *ᵥ P⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, h2, one_mulVec]
  constructor
  · rintro ⟨hz, hw⟩
    subst hz hw
    refine ⟨?_, ?_⟩
    · simp only [mulVec_add, neg_mulVec, ← mulVec_mulVec, k1]
      abel
    · simp only [mulVec_add, sub_mulVec, ← mulVec_mulVec, k1]
      abel
  · rintro ⟨hx, hw⟩
    subst hx hw
    refine ⟨?_, ?_⟩
    · simp only [mulVec_add, neg_mulVec, mulVec_neg, ← mulVec_mulVec, k2]
      abel
    · simp only [mulVec_add, neg_mulVec, mulVec_neg, sub_mulVec, ← mulVec_mulVec]
      abel

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_221616.main := by
  intro a b _ _ _ _ A B C D H hH M N
  have hMN : M = N := by
    show (∑' n : ℕ, _) = NormedSpace.exp H
    rw [NormedSpace.exp_eq_tsum ℝ]
    congr 1; funext n
    rw [← OMA.Aux.bp_eq]
  have hN : N = NormedSpace.exp H := rfl
  clear_value M N
  subst hMN
  subst hN
  have hpd := OMA.Aux.exp_posDef H hH
  have hdet : IsUnit (NormedSpace.exp H).toBlocks₁₁.det := by
    have h := (hpd.submatrix Sum.inl_injective).det_pos
    exact (ne_of_gt h).isUnit
  refine ⟨hdet, fun x y z w => ?_⟩
  have := OMA.Aux.pivot (NormedSpace.exp H).toBlocks₁₁ (NormedSpace.exp H).toBlocks₁₂
    (NormedSpace.exp H).toBlocks₂₁ (NormedSpace.exp H).toBlocks₂₂ hdet x y z w
  rw [fromBlocks_toBlocks] at this
  exact this

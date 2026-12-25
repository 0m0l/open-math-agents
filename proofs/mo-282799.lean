import OMAStatements.S_mo_282799

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace OMA_Helpers

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

lemma root (h : A.PosDef) : (CFC.sqrt A).PosDef ∧ CFC.sqrt A * CFC.sqrt A = A := by
  have e := CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  refine ⟨(CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr ?_, e⟩
  rw [← isUnit_mul_self_iff, e]
  exact h.isUnit

lemma gram (u : IsUnit A) : (Aᴴ * A).PosDef :=
  (posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr
    (((isUnit_conjTranspose A).mpr u).mul u)

lemma polar (ha : Aᴴ = -A) (u : IsUnit A) :
    ∃ L, L * L = -1 ∧ (A * L).PosDef ∧ ∀ B, Commute A B → Commute L B := by
  let P := CFC.sqrt (Aᴴ * A)
  obtain ⟨hp, hs⟩ := root (gram u)
  let L := A⁻¹ * P
  have e : A * L = P := by
    unfold L
    rw [← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp u), one_mul]
  have c : ∀ B, Commute A B → Commute L B := by
    intro B h
    have d : Commute (Aᴴ * A) B := by rw [ha]; exact h.neg_left.mul_left h
    have f : Commute P B := d.cfcₙ_nnreal NNReal.sqrt
    show L * B = B * L
    apply u.mul_left_cancel
    rw [← mul_assoc, e, f.eq, ← mul_assoc, h.eq, mul_assoc, e]
  refine ⟨L, ?_, e.symm ▸ hp, c⟩
  apply (u.mul u).mul_left_cancel
  have t : A * A * (L * L) = P * P := by
    rw [← e, mul_assoc A L, ← mul_assoc L A L, (c A (Commute.refl A)).eq]
    simp only [mul_assoc]
  rw [t, show P * P = Aᴴ * A from hs, ha, neg_mul, mul_neg, mul_one]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_282799.main := by
  intro n Ω skew unit K _ _ ρ inv
  have ur (k : K) : IsUnit (ρ k) := (Group.isUnit k).map ρ
  let G := ∑ k : K, (ρ k)ᴴ * ρ k
  have g : G.PosDef := posDef_sum Finset.univ_nonempty fun k _ => gram (ur k)
  have gi (k : K) : (ρ k)ᴴ * G * ρ k = G := by
    unfold G
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulRight k)
    intro i
    simp [map_mul, mul_assoc]
  let S := CFC.sqrt G
  let T := S⁻¹
  obtain ⟨ps, ss⟩ := root g
  have us : IsUnit S := ps.isUnit
  have ut : IsUnit T := isUnit_nonsing_inv_iff.mpr us
  have st : S * T = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp us)
  have ts : T * S = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp us)
  have sh : Sᴴ = S := ps.isHermitian.eq
  have th : Tᴴ = T := by unfold T; rw [conjTranspose_nonsing_inv, sh]
  have oh : Ωᴴ = -Ω := by simpa using skew
  have oi (k : K) : (ρ k)ᴴ * Ω * ρ k = Ω := by simpa using inv k
  have st' (X) : S * (T * X) = X := by rw [← mul_assoc, st, one_mul]
  have ts' (X) : T * (S * X) = X := by rw [← mul_assoc, ts, one_mul]
  let A := T * Ω * T
  have ah : Aᴴ = -A := by
    simp only [A, conjTranspose_mul, th, oh, neg_mul, mul_neg, mul_assoc]
  have au : IsUnit A := (ut.mul ((isUnit_iff_isUnit_det Ω).mpr unit)).mul ut
  obtain ⟨L, ll, pl, cl⟩ := polar ah au
  let J := T * L * S
  have jj : J * J = -1 := by
    simp only [J, mul_assoc, st']
    rw [← mul_assoc L L S, ll, neg_mul, one_mul, mul_neg, ts]
  have pj : (Ω * J).PosDef := by
    have e : Ω * J = Sᴴ * (A * L) * S := by
      simp only [sh, A, J, mul_assoc, st']
    rw [e]
    exact (pl.posSemidef.conjTranspose_mul_mul_same S).posDef_iff_isUnit.mpr
      ((((isUnit_conjTranspose S).mpr us).mul pl.isUnit).mul us)
  refine ⟨J, jj, ?_, ?_, pj⟩
  · intro k
    let B := S * ρ k * T
    have ub : IsUnit B := (us.mul (ur k)).mul ut
    have bo : Bᴴ * B = 1 := by
      have q := gi k
      rw [← ss] at q
      change (ρ k)ᴴ * (S * S) * ρ k = S * S at q
      have d := congrArg (fun X => T * X * T) q
      simpa only [B, conjTranspose_mul, sh, th, mul_assoc, st, mul_one, ts] using d
    have ba : Bᴴ * A * B = A := by
      have q := oi k
      simp only [mul_assoc] at q
      simp only [B, A, conjTranspose_mul, sh, th, mul_assoc, st', ts']
      rw [← mul_assoc Ω, ← mul_assoc (ρ k)ᴴ, q]
    have ab : Commute A B := by
      show A * B = B * A
      apply ((isUnit_conjTranspose B).mpr ub).mul_left_cancel
      rw [← mul_assoc, ba, ← mul_assoc, bo, one_mul]
    have d := congrArg (fun X => T * X * S) (cl B ab).eq
    simpa only [B, J, mul_assoc, ts', ts, mul_one] using d
  · have e := pj.isHermitian.eq
    rw [conjTranspose_mul, oh, mul_neg, neg_eq_iff_eq_neg] at e
    have f : Jᴴ * Ω * J = Ω := by
      rw [e, neg_mul, mul_assoc, jj, mul_neg, mul_one, neg_neg]
    simpa using f

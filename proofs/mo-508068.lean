import OMAStatements.S_mo_508068
import Mathlib

/-!
Evaluate on the tuple of the first r basis vectors. Polynomial density allows
singular matrices, so deleting a coordinate forces every surviving term to
contain it. The resulting permutation coefficients determine all columns.
-/

open OMA.S_mo_508068 in
theorem OMA.solution : type_of% @OMA.S_mo_508068.main := by
  intro K _ _ n r hr
  classical
  let E : Fin r → Fin n := Fin.castLE hr
  have he : Function.Injective E := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  let P := permOp K n r
  let L := fun σ : Equiv.Perm (Fin r) => E ∘ ⇑σ⁻¹
  have hl : Function.Injective L := by
    intro σ τ h
    apply inv_injective
    ext i
    exact congrArg Fin.val (he (congrFun h i))
  let S := fun c : Equiv.Perm (Fin r) → K => ∑ σ, c σ • P σ
  have readCol (c : Equiv.Perm (Fin r) → K) (σ : Equiv.Perm (Fin r)) :
      S c (L σ) E = c σ := by
    unfold S
    rw [Matrix.sum_apply, Finset.sum_eq_single σ]
    · simp [P, permOp, L]
    · intro τ _ h
      have hn : L σ ≠ E ∘ ⇑(Equiv.symm τ) := hl.ne h.symm
      simp [P, permOp, hn]
    · simp
  have comm (c : Equiv.Perm (Fin r) → K) (g : Matrix (Fin n) (Fin n) K) :
      tensorPow r g * S c = S c * tensorPow r g := by
    unfold S
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    ext I J
    have hh (A : Fin r → Fin n) : I = A ∘ ⇑σ⁻¹ ↔ A = I ∘ σ := by
      constructor
      · rintro rfl
        funext t
        simp
      · rintro rfl
        funext t
        simp
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [P, permOp, Matrix.of_apply, hh, mul_ite, ite_mul, mul_one, one_mul,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (∏ t, g (I t) (J (σ.symm t))) = ∏ t, g (I (σ t)) (J t)
    simpa using (σ.symm.prod_comp (fun t => g (I (σ t)) (J t)))
  constructor
  · intro φ
    constructor
    · intro h
      let c := fun σ => φ (L σ) E
      let ψ := φ - S c
      have allComm (g : Matrix (Fin n) (Fin n) K) :
          tensorPow r g * ψ = ψ * tensorPow r g := by
        ext I J
        let p : MvPolynomial (Fin n × Fin n) K := ∑ A : Fin r → Fin n,
          (∏ t, MvPolynomial.X (I t, A t)) * MvPolynomial.C (ψ A J)
        let q : MvPolynomial (Fin n × Fin n) K := ∑ A : Fin r → Fin n,
          MvPolynomial.C (ψ I A) * (∏ t, MvPolynomial.X (A t, J t))
        have ev (m : Matrix (Fin n) (Fin n) K) :
            MvPolynomial.eval (fun ij => m ij.1 ij.2) p =
              MvPolynomial.eval (fun ij => m ij.1 ij.2) q ↔
            (tensorPow r m * ψ) I J = (ψ * tensorPow r m) I J := by
          simp [p, q, map_sum, map_prod, Matrix.mul_apply, tensorPow]
        apply (ev g).mp
        have hp : p = q := by
          apply MvPolynomial.eq_of_eval_eq_on_gl
          intro u
          apply (ev u.val).mpr
          unfold ψ
          rw [mul_sub, sub_mul, h u, comm]
        rw [hp]
      have col (A : Fin r → Fin n) : ψ A E = 0 := by
        by_cases ha : ∀ i, ∃ j, A j = E i
        · choose f hf using ha
          have hi : Function.Injective f := by
            intro i j hij
            apply he
            rw [← hf, ← hf, hij]
          let σ := Equiv.ofBijective f ⟨hi, Finite.injective_iff_surjective.mp hi⟩
          have heq : A = L σ := by
            funext i
            exact (congrArg A (σ.apply_symm_apply i)).symm.trans (hf (σ.symm i))
          rw [heq]
          exact sub_eq_zero.mpr (readCol c σ).symm
        · push Not at ha
          obtain ⟨i, hi⟩ := ha
          let d : Matrix (Fin n) (Fin n) K :=
            Matrix.of fun x y => if x = y ∧ x ≠ E i then 1 else 0
          have row (B : Fin r → Fin n) : tensorPow r d A B = if A = B then 1 else 0 := by
            simp [tensorPow, d, hi, Fintype.prod_boole, funext_iff]
          have kill (B : Fin r → Fin n) : tensorPow r d B E = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [d]
          have hd := congrArg (fun M => M A E) (allComm d)
          simpa [Matrix.mul_apply, row, kill] using hd
      refine ⟨c, sub_eq_zero.mp (show ψ = 0 from ?_)⟩
      ext I J
      let m : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun x y => if ∃ t, y = E t ∧ x = J t then 1 else 0
      have cell (x : Fin n) (t : Fin r) : m x (E t) = if x = J t then 1 else 0 := by
        simp [m, he.eq_iff]
      have send (B : Fin r → Fin n) : tensorPow r m B E = if B = J then 1 else 0 := by
        simp [tensorPow, cell, Fintype.prod_boole, funext_iff]
      have hm := congrArg (fun M => M I E) (allComm m)
      simpa [Matrix.mul_apply, col, send] using hm.symm
    · rintro ⟨c, rfl⟩ g
      exact comm c g.val
  · intro c hc σ
    change S c = 0 at hc
    rw [← readCol c σ, hc]
    rfl

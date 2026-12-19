import OMAStatements.S_mo_403284
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  -- two points with different values
  have hxy : ∃ x y : Fin n → K, MvPolynomial.eval x f ≠ MvPolynomial.eval y f := by
    by_contra h
    push Not at h
    apply hf (MvPolynomial.eval 0 f)
    apply MvPolynomial.funext
    intro x
    rw [h x 0, MvPolynomial.eval_C]
  obtain ⟨x, y, hxy⟩ := hxy
  set L := AlgebraicClosure K
  let p' : Fin n → K[X] := fun i => C (x i) + C (y i - x i) * X
  let F : K[X] := MvPolynomial.aeval p' f
  have hFc : ∀ c : K, F.eval c = MvPolynomial.eval (fun i => x i + (y i - x i) * c) f := by
    intro c
    have := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval (R := K) p' (Polynomial.aeval c))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at this
    rw [this]
    simp [p']
  have hFdeg : 1 ≤ F.natDegree := by
    by_contra h
    have h0 : F.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨a, ha⟩ := h0
    apply hxy
    have e0 := hFc 0
    have e1 := hFc 1
    rw [← ha] at e0 e1
    simp at e0 e1
    rw [← e0, ← e1]
  let q : Fin n → K[X] := fun i => (p' i).comp (X ^ 2)
  let G : K[X] := F.comp (X ^ 2)
  have hG : MvPolynomial.aeval q f = G := by
    have := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval (R := K) p' (Polynomial.aeval ((X : K[X]) ^ 2)))
    simp only [AlgHom.comp_apply] at this
    simp only [G, F, q, Polynomial.comp_eq_aeval]
    exact this.symm
  have hGdeg : G.natDegree = 2 * F.natDegree := by
    simp only [G, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]; ring
  let i0 : Fin n := ⟨0, by omega⟩
  let u : Fin n → MvPolynomial (Fin n) K := fun i => Polynomial.aeval (MvPolynomial.X i0) (q i)
  refine ⟨u, ?_⟩
  let GLp : L[X] := G.map (algebraMap K L)
  have hGLpdeg : GLp.natDegree = 2 * F.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hGdeg]
  have hv : MvPolynomial.map (algebraMap K L) (MvPolynomial.eval₂Hom MvPolynomial.C u f)
      = GLp.eval₂ MvPolynomial.C (MvPolynomial.X i0) := by
    have h1 : MvPolynomial.eval₂Hom MvPolynomial.C u f = MvPolynomial.aeval u f := by
      rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]; rfl
    have h2 : MvPolynomial.aeval u f = Polynomial.aeval (MvPolynomial.X i0) G := by
      have := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval (R := K) q
        (Polynomial.aeval (R := K) (MvPolynomial.X i0 : MvPolynomial (Fin n) K)))
      simp only [AlgHom.comp_apply] at this
      rw [← hG]; exact this.symm
    rw [h1, h2, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    · ext a : 1
      simp [MvPolynomial.algebraMap_eq]
    · simp
  let ψ : MvPolynomial (Fin n) L →+* L[X] := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hψ : ∀ P : L[X], ψ (P.eval₂ MvPolynomial.C (MvPolynomial.X i0)) = P := by
    intro P
    rw [Polynomial.hom_eval₂]
    have : ψ.comp MvPolynomial.C = Polynomial.C := by
      ext a : 1; simp [ψ]
    rw [this]
    simp [ψ]
  let φ : L[X] →+* MvPolynomial (Fin n) L := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i0)
  have hφ : ∀ P, ψ (φ P) = P := hψ
  show _ ≠ 0 ∧ ¬ IsUnit _ ∧ ¬ Irreducible _
  rw [hv]
  change φ GLp ≠ 0 ∧ ¬ IsUnit (φ GLp) ∧ ¬ Irreducible (φ GLp)
  have hGL0 : GLp ≠ 0 := by
    intro h; rw [h] at hGLpdeg; simp at hGLpdeg; omega
  have hGLu : ¬ IsUnit GLp := by
    intro h
    have := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hGL0; rw [← hφ GLp, h, map_zero]
  · intro h; apply hGLu; rw [← hφ GLp]; exact h.map ψ
  · intro h
    have hirr : Irreducible GLp := by
      refine ⟨hGLu, ?_⟩
      intro a b hab
      have := h.isUnit_or_isUnit (show φ GLp = φ a * φ b by rw [hab, map_mul])
      rcases this with ha | hb
      · left; rw [← hφ a]; exact ha.map ψ
      · right; rw [← hφ b]; exact hb.map ψ
    have := IsAlgClosed.degree_eq_one_of_irreducible L hirr
    have h1 : GLp.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some this
    omega


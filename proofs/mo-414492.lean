import OMAStatements.S_mo_414492

open OMA.S_mo_414492 MvPolynomial

namespace OMA.P_mo_414492

private lemma eval_products {F I : Type} [Field F] [Fintype I] {d k : ℕ}
    (r : I → Fin (k + 1)) (z : Params d r → F) (i : I) (a b : Fin d) :
    eval z (products r X i a b) = products r z i a b := by
  simp [products, Matrix.mul_apply]

private lemma map_eval_pencil_products {F I : Type} [Field F] [Fintype I] {d k : ℕ}
    (r : I → Fin (k + 1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (pencil (d := d) (products r X)) = pencil (products r z) := by
  simp only [pencil, RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.of_apply, map_sum, map_mul, map_X, map_C, eval_products]

private lemma map_eval_discrepancy {F I : Type} [Field F] [Fintype I] {d k : ℕ}
    (f : MvPolynomial I F) (r : I → Fin (k + 1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) = pencil (products r z) - f := by
  rw [discrepancy, map_sub, map_eval_pencil_products, MvPolynomial.map_map]
  have hcomp : (eval z).comp C = RingHom.id F := by
    ext c
    simp
  rw [hcomp, MvPolynomial.map_id]

private lemma eval_eq_zero_of_pencil_eq {F I : Type} [Field F] [Fintype I] {d k : ℕ}
    (f : MvPolynomial I F) (r : I → Fin (k + 1)) (z : Params d r → F)
    (h : pencil (products r z) = f) :
    ∀ g ∈ testIdeal f d r, eval z g = 0 := by
  intro g hg
  rw [testIdeal] at hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨m, _, rfl⟩
    rw [← coeff_map, map_eval_discrepancy, h, sub_self, coeff_zero]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

private lemma pencil_eq_of_eval_eq_zero {F I : Type} [Field F] [Fintype I] {d k : ℕ}
    (f : MvPolynomial I F) (r : I → Fin (k + 1)) (z : Params d r → F)
    (h : ∀ g ∈ testIdeal f d r, eval z g = 0) :
    pencil (products r z) = f := by
  rw [← sub_eq_zero, ← map_eval_discrepancy f r z]
  ext m
  rw [coeff_map, coeff_zero]
  by_cases hm : m ∈ (discrepancy f d r).support
  · exact h _ (Ideal.subset_span ⟨m, hm, rfl⟩)
  · simp [notMem_support_iff.mp hm]

private lemma exists_factorization {F : Type} [Field F] {d : ℕ} (M : Sq d F) :
    ∃ (B : Matrix (Fin d) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin d) F),
      B * C = M := by
  let e : Module.Basis (Fin M.rank) F (LinearMap.range M.mulVecLin) :=
    Module.finBasis F (LinearMap.range M.mulVecLin)
  refine ⟨Matrix.of fun a j => (e j).val a,
    Matrix.of fun j b => e.repr ⟨M.mulVec (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩ j, ?_⟩
  ext a b
  have hrepr := congrArg (fun v : LinearMap.range M.mulVecLin => v.val a)
    (e.sum_repr ⟨M.mulVec (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hrepr
  rw [Matrix.mul_apply]
  calc ∑ j : Fin M.rank, (e j).val a *
          e.repr ⟨M.mulVec (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩ j
      = ∑ j : Fin M.rank,
          e.repr ⟨M.mulVec (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩ j * (e j).val a :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = M.mulVec (Pi.single b 1) a := hrepr
    _ = M a b := by simp [Matrix.mulVec_single, Matrix.col_apply]

end OMA.P_mo_414492

theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  constructor
  · rintro ⟨A, hrank, hpencil⟩
    let r : I → Fin (k + 1) := fun i => ⟨(A i).rank, Nat.lt_succ_of_le (hrank i)⟩
    have hfac : ∀ i : I, ∃ (B : Matrix (Fin d) (Fin (r i).val) F)
        (C : Matrix (Fin (r i).val) (Fin d) F), B * C = A i :=
      fun i => OMA.P_mo_414492.exists_factorization (A i)
    choose B C hBC using hfac
    let z : Params d r → F := fun p =>
      match p.2 with
      | .inl (a, j) => B p.1 a j
      | .inr (j, b) => C p.1 j b
    have hprod : products r z = A := by
      funext i
      ext a b
      have hi := congrFun (congrFun (hBC i) a) b
      simpa [products, z, Matrix.mul_apply] using hi
    refine ⟨r, fun h1 => ?_⟩
    have h0 := OMA.P_mo_414492.eval_eq_zero_of_pencil_eq f r z (by rw [hprod, hpencil]) 1 h1
    simp at h0
  · rintro ⟨r, hnot⟩
    have hne : testIdeal f d r ≠ ⊤ := fun htop => hnot (htop.symm ▸ Submodule.mem_top)
    obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (testIdeal f d r) hne
    obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal F hMmax
    have heval : ∀ g ∈ testIdeal f d r, eval z g = 0 := by
      intro g hg
      have hgM : g ∈ MvPolynomial.vanishingIdeal F {z} := hz ▸ hle hg
      simpa [MvPolynomial.mem_vanishingIdeal_singleton_iff] using hgM
    refine ⟨products r z, fun i => ?_, OMA.P_mo_414492.pencil_eq_of_eval_eq_zero f r z heval⟩
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans (by
        simpa [Fintype.card_fin] using Nat.le_of_lt_succ (r i).isLt))

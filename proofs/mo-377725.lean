import OMAStatements.S_mo_377725

open OMA.S_mo_377725
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_377725.main := by
  classical
  intro ι _ _ A _ _ b N σ i0 h0 hm hs hn ha
  letI : FiniteDimensional ℂ A := b.finiteDimensional_of_finite
  have hc (i j k : ι) : b.repr (b i * b j) k = (N i j k : ℂ) := by
    rw [hm]
    simp [Module.Basis.repr_self_apply, Finsupp.single_apply, eq_comm]
  have hcyc (i j k : ι) : N i j k = N j (σ k) (σ i) := by
    have h := congrArg (fun x : A => b.repr x i0) (mul_assoc (b i) (b j) (b (σ k)))
    have hl : b.repr ((b i * b j) * b (σ k)) i0 = (N i j k : ℂ) := by
      rw [hm, Finset.sum_mul]
      simp [smul_mul_assoc, hc, hn, hs]
    have hr : b.repr (b i * (b j * b (σ k))) i0 = (N j (σ k) (σ i) : ℂ) := by
      rw [hm, Finset.mul_sum]
      have hh (l : ι) : i = σ l ↔ l = σ i := by
        constructor
        · intro h
          rw [h, hs]
        · rintro rfl
          rw [hs]
      simp [mul_smul_comm, hc, hn, hh]
    rw [hl, hr] at h
    exact_mod_cast h
  have ht (i j k : ι) : N i j k = N (σ i) k j := by
    calc
      N i j k = N j (σ k) (σ i) := hcyc i j k
      _ = N k (σ j) i := by rw [ha j (σ k) (σ i), hs, hs]
      _ = N (σ i) k j := by simpa only [hs] using (hcyc (σ i) k j).symm
  let e : A ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  letI : NormedAddCommGroup A := NormedAddCommGroup.induced A _ e e.injective
  letI : InnerProductSpace ℂ A := InnerProductSpace.induced e.toLinearMap
  have hi (x y : A) : inner ℂ x y = ∑ k, b.repr y k * conj (b.repr x k) := by
    change inner ℂ (e x) (e y) = _
    rw [PiLp.inner_apply]
    rfl
  have hb (i j k : ι) :
      inner ℂ (b j) (b i * b k) = inner ℂ (b (σ i) * b j) (b k) := by
    rw [hi, hi]
    simp [hc, Module.Basis.repr_self_apply, Finsupp.single_apply, eq_comm, ht i k j]
  have hadj (i : ι) (x y : A) :
      inner ℂ x (b i * y) = inner ℂ (b (σ i) * x) y := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, inner_sum, inner_smul_right,
      Finset.mul_sum, sum_inner, smul_mul_assoc, inner_smul_left, hb]
  have hsemi : IsSemisimpleRing A := by
    apply (isSemisimpleModule_iff A A).mpr
    constructor
    intro I
    let K := (I.restrictScalars ℂ)ᗮ
    have hstable (a x : A) (hx : x ∈ K) : a * x ∈ K := by
      rw [← b.sum_repr a, Finset.sum_mul]
      apply K.sum_mem
      intro i _
      rw [smul_mul_assoc]
      apply K.smul_mem
      change _ ∈ (I.restrictScalars ℂ)ᗮ
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [hadj]
      exact (Submodule.mem_orthogonal _ _).mp hx _ (I.smul_mem (b (σ i)) hy)
    let J : Submodule A A :=
      { K.toAddSubmonoid with
        carrier := K
        smul_mem' := hstable }
    refine ⟨J, ?_⟩
    apply (Submodule.isCompl_restrictScalars_iff (S := ℂ)).mp
    change IsCompl (I.restrictScalars ℂ) K
    exact (I.restrictScalars ℂ).isCompl_orthogonal
  letI := hsemi
  refine ⟨hsemi, ?_⟩
  obtain ⟨n, d, hd, he⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  exact ⟨n, d, fun i => Nat.pos_of_ne_zero (hd i).out, he⟩

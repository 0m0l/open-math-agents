import OMAStatements.S_mo_377725

open OMA.S_mo_377725

namespace FusAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A] [Algebra ℂ A]

noncomputable def st (b : Module.Basis ι ℂ A) (σ : ι → ι) (x : A) : A :=
  ∑ i, starRingEnd ℂ (b.repr x (σ i)) • b i

omit [DecidableEq ι] in
lemma repr_st (b : Module.Basis ι ℂ A) (σ : ι → ι) (x : A) (i : ι) :
    b.repr (st b σ x) i = starRingEnd ℂ (b.repr x (σ i)) := by
  unfold st
  rw [b.repr_sum_self]

lemma repr_mul (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k) (x y : A) (k : ι) :
    b.repr (x * y) k = ∑ i, ∑ j, b.repr x i * b.repr y j * (N i j k : ℂ) := by
  have h : x * y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • ∑ k, (N i j k : ℂ) • b k := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, hmul]
  rw [h]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

lemma tau_st_mul (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ) (σ : ι → ι) (i0 : ι)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k)
    (hσ : ∀ i, σ (σ i) = i)
    (hN0 : ∀ i j, N i j i0 = if i = σ j then 1 else 0) (x y : A) :
    b.repr (st b σ x * y) i0 = ∑ j, starRingEnd ℂ (b.repr x j) * b.repr y j := by
  rw [repr_mul b N hmul]
  simp only [repr_st, hN0]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hσ]

lemma eq_zero_of_tau (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ) (σ : ι → ι) (i0 : ι)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k)
    (hσ : ∀ i, σ (σ i) = i)
    (hN0 : ∀ i j, N i j i0 = if i = σ j then 1 else 0) (x : A)
    (h : b.repr (st b σ x * x) i0 = 0) : x = 0 := by
  rw [tau_st_mul b N σ i0 hmul hσ hN0] at h
  have h2 : ∑ j, ((Complex.normSq (b.repr x j) : ℝ) : ℂ) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj]
  have h3 : ∑ j, Complex.normSq (b.repr x j) = 0 := by
    exact_mod_cast h2
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).1 h3
  apply b.repr.injective
  ext j
  have := h4 j (Finset.mem_univ j)
  simpa using this

omit [DecidableEq ι] in
lemma st_st (b : Module.Basis ι ℂ A) (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i) (x : A) :
    st b σ (st b σ x) = x := by
  apply b.repr.injective
  ext i
  simp [repr_st, hσ]

lemma st_mul (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k) (σ : ι → ι)
    (hσ : ∀ i, σ (σ i) = i) (hanti : ∀ i j k, N i j k = N (σ j) (σ i) (σ k)) (x y : A) :
    st b σ (x * y) = st b σ y * st b σ x := by
  apply b.repr.injective
  ext i
  rw [repr_st, repr_mul b N hmul, repr_mul b N hmul, map_sum]
  let e : ι ≃ ι := Function.Involutive.toPerm σ hσ
  have he : ∀ i, e i = σ i := fun _ => rfl
  simp only [map_sum, map_mul, map_natCast, repr_st]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  refine Fintype.sum_equiv e _ _ (fun c => ?_)
  simp only [he, hσ]
  rw [hanti c a (σ i), hσ]
  ring

lemma st_pow (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k) (σ : ι → ι)
    (hσ : ∀ i, σ (σ i) = i) (hanti : ∀ i j k, N i j k = N (σ j) (σ i) (σ k)) (y : A)
    (hy : st b σ y = y) (m : ℕ) : st b σ (y ^ (m + 1)) = y ^ (m + 1) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ' y (m + 1), st_mul b N hmul σ hσ hanti, ih, hy]
    exact (pow_succ y (m + 1)).symm.trans (pow_succ' y (m + 1))

lemma herm_nil (b : Module.Basis ι ℂ A) (N : ι → ι → ι → ℕ) (σ : ι → ι) (i0 : ι)
    (hmul : ∀ i j, b i * b j = ∑ k, (N i j k : ℂ) • b k)
    (hσ : ∀ i, σ (σ i) = i)
    (hN0 : ∀ i j, N i j i0 = if i = σ j then 1 else 0)
    (hanti : ∀ i j k, N i j k = N (σ j) (σ i) (σ k)) (y : A)
    (hy : st b σ y = y) (m : ℕ) (h : y ^ (m + 1) = 0) : y = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    have hz : st b σ (y ^ (m + 1)) = y ^ (m + 1) := st_pow b N hmul σ hσ hanti y hy m
    have h2 : y ^ (m + 1) = 0 := by
      apply eq_zero_of_tau b N σ i0 hmul hσ hN0
      rw [hz, ← pow_add]
      have : y ^ (m + 1 + (m + 1)) = y ^ (m + 2) * y ^ m := by
        rw [show m + 1 + (m + 1) = (m + 1 + 1) + m by ring, pow_add]
      rw [this, h, zero_mul, map_zero]
      rfl
    exact h2

end FusAux

open FusAux in
theorem OMA.solution : type_of% @OMA.S_mo_377725.main := by
  intro ι _ _ A _ _ b N σ i0 hone hmul hσ hN0 hanti
  have hfin : Module.Finite ℂ A := Module.Finite.of_basis b
  have hart : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have hJ : Ring.jacobson A = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    have hy : st b σ x * x ∈ Ring.jacobson A := Ideal.mul_mem_left _ _ hx
    have hyn := Ideal.pow_mem_pow hy n
    rw [hn] at hyn
    have hyn0 : (st b σ x * x) ^ n = 0 := by simpa using hyn
    have hherm : st b σ (st b σ x * x) = st b σ x * x := by
      rw [st_mul b N hmul σ hσ hanti, st_st b σ hσ]
    have hy0 : st b σ x * x = 0 := by
      cases n with
      | zero =>
        have h1 : (1 : A) = 0 := by simpa using hyn0
        rw [← mul_one (st b σ x * x), h1, mul_zero]
      | succ n =>
        exact herm_nil b N σ i0 hmul hσ hN0 hanti _ hherm n hyn0
    have hx0 : x = 0 := by
      apply eq_zero_of_tau b N σ i0 hmul hσ hN0
      rw [hy0, map_zero]
      rfl
    rw [hx0]
    exact Submodule.zero_mem _
  have hss : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  refine ⟨hss, ?_⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  exact ⟨n, d, fun i => Nat.pos_of_ne_zero (hd i).out, ⟨e⟩⟩

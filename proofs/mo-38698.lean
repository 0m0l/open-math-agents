import OMAStatements.S_mo_38698

/-!
Proof of `OMA.S_mo_38698.main` (MathOverflow 38698, Denis Serre; related answer by J.J. Green,
https://mathoverflow.net/a/41265, on topological nilpotence).
Strategy: Gram–Schmidt reduces to pairwise orthogonal inputs of norm ≤ 1 (alternation);
Cauchy–Schwarz bounds ‖r!·T‖² by r!·Σ_words ‖W‖²; the word energy is bounded via the map
X ↦ Σ vₖ X vₖᴴ, whose Hilbert–Schmidt norm is ≤ √r, giving Σ ≤ r²·√r^(r-2); Stirling-type
bound r! ≥ (r/e)^r finishes.
-/

open scoped Matrix.Norms.Frobenius

namespace OMA.S_mo_38698.Aux

open Matrix

lemma ns_eq {r n : ℕ} (A : Fin r → Mat n) :
    normalizedStandard A = (Nat.factorial r : ℂ)⁻¹ •
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ r (Mat n)) A := by
  rw [normalizedStandard, MultilinearMap.alternatization_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply,
    Units.smul_def, Int.cast_smul_eq_zsmul]

/-- Euclidean model of matrices. -/
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)

def eqv (n : ℕ) : E n ≃ₗ[ℂ] Mat n where
  toFun x := Matrix.of fun i j => x (i, j)
  invFun A := WithLp.toLp 2 (fun p => A p.1 p.2)
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp
  left_inv x := by ext p; simp
  right_inv A := by ext i j; simp

lemma eqv_apply (n : ℕ) (x : E n) (i j : Fin n) : eqv n x i j = x (i, j) := rfl

lemma norm_eqv (n : ℕ) (x : E n) : ‖eqv n x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, frobenius_norm_def, Fintype.sum_prod_type, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eqv_apply]; norm_cast

lemma inner_eqv (n : ℕ) (x y : E n) :
    inner ℂ x y = ∑ a, ∑ b, star (eqv n x a b) * eqv n y a b := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [eqv_apply, mul_comm]


lemma alt_eq_of_span {r : ℕ} {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M [⋀^Fin r]→ₗ[ℂ] N) (x g : Fin r → M)
    (h : ∀ i, x i - g i ∈ Submodule.span ℂ (g '' Set.Iio i)) : f x = f g := by
  let w : ℕ → Fin r → M := fun k i => if (i : ℕ) < k then g i else x i
  have hw0 : w 0 = x := by funext i; simp [w]
  have hwr : w r = g := by funext i; simp [w, i.isLt]
  have step : ∀ k, f (w k) = f (w (k+1)) := by
    intro k
    by_cases hk : k < r
    · set i0 : Fin r := ⟨k, hk⟩
      set W := w (k+1)
      have hW : w k = Function.update W i0 (g i0 + (x i0 - g i0)) := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp [w, i0]
        · rw [Function.update_of_ne hi]
          have : (i : ℕ) ≠ k := fun h' => hi (Fin.ext h')
          simp only [W, w]
          by_cases h1 : (i : ℕ) < k
          · simp [h1, Nat.lt_succ_of_lt h1]
          · have h2 : ¬ (i : ℕ) < k + 1 := by omega
            simp [h1, h2]
      have hWi : W i0 = g i0 := by simp [W, w, i0]
      rw [hW, f.map_update_add]
      have h1 : Function.update W i0 (g i0) = W := by
        rw [← hWi, Function.update_eq_self]
      rw [h1]
      suffices f (Function.update W i0 (x i0 - g i0)) = 0 by rw [this, add_zero]
      let L := f.toMultilinearMap.toLinearMap W i0
      have hspan : Submodule.span ℂ (g '' Set.Iio i0) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker]
        show f (Function.update W i0 (g j)) = 0
        have hj' : j < i0 := hj
        apply f.map_eq_zero_of_eq _ (i := j) (j := i0)
        · rw [Function.update_of_ne (ne_of_lt hj'), Function.update_self]
          simp only [W, w]
          have : (j : ℕ) < k + 1 := by
            have := Fin.lt_def.mp hj'; simp [i0] at this; omega
          simp [this]
        · exact ne_of_lt hj'
      have := hspan (h i0)
      simpa [L] using this
    · have : w k = w (k+1) := by
        funext i
        have h1 : (i : ℕ) < k := by have := i.isLt; omega
        have h2 : (i : ℕ) < k + 1 := by omega
        simp [w, h1, h2]
      rw [this]
  have : ∀ k, f (w 0) = f (w k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [ih, step]
  rw [← hw0, ← hwr, this r]

open InnerProductSpace in
lemma gs_props {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : Fin r → F) (i : Fin r) :
    x i - gramSchmidt ℂ x i ∈ Submodule.span ℂ (gramSchmidt ℂ x '' Set.Iio i) ∧
    ‖gramSchmidt ℂ x i‖ ≤ ‖x i‖ := by
  have hdef := gramSchmidt_def'' ℂ x i
  set g := gramSchmidt ℂ x
  set y := ∑ j ∈ Finset.Iio i, (inner ℂ (g j) (x i) / (‖g j‖ : ℂ) ^ 2) • g j
  have hxy : x i - g i = y := by rw [hdef]; abel
  refine ⟨?_, ?_⟩
  · rw [hxy]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨j, by simpa using hj, rfl⟩
  · have horth : inner ℂ (g i) y = 0 := by
      simp only [y, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : j ≠ i := ne_of_lt (by simpa using hj)
      rw [gramSchmidt_orthogonal ℂ x this.symm, mul_zero]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (g i) y horth
    have hx : g i + y = x i := by rw [← hxy]; abel
    rw [hx] at h2
    have : ‖g i‖ * ‖g i‖ ≤ ‖x i‖ * ‖x i‖ := by nlinarith [mul_self_nonneg ‖y‖]
    exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 this

lemma frob_sq {m m' : Type*} [Fintype m] [Fintype m'] (A : Matrix m m' ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def]
  simp_rw [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

lemma frob_sq_trace {m m' : Type*} [Fintype m] [Fintype m'] (A : Matrix m m' ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = trace (A * Aᴴ) := by
  rw [frob_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

lemma cs {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    ‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ ^ 2) * (∑ i, ‖g i‖ ^ 2) := by
  have h1 : ‖∑ i, f i * g i‖ ≤ ∑ i, ‖f i‖ * ‖g i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖∑ i, f i * g i‖ ^ 2 ≤ (∑ i, ‖f i‖ * ‖g i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma cs2 {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℂ) :
    ‖∑ a, ∑ b, f a b * g a b‖ ^ 2 ≤
      (∑ a, ∑ b, ‖f a b‖ ^ 2) * (∑ a, ∑ b, ‖g a b‖ ^ 2) := by
  simpa only [Fintype.sum_prod_type] using cs (fun p : α × β => f p.1 p.2) (fun p => g p.1 p.2)

section words
variable {n r : ℕ}

def Phi (v : Fin r → Mat n) (X : Mat n) : Mat n := ∑ k, v k * X * (v k)ᴴ

def VV (v : Fin r → Mat n) : Matrix (Fin n × Fin n) (Fin r) ℂ := Matrix.of fun p k => v k p.1 p.2

lemma Phi_apply (v : Fin r → Mat n) (X : Mat n) (a b : Fin n) :
    Phi v X a b = ∑ c, ∑ d, X c d * (VV v * (VV v)ᴴ) (a, c) (b, d) := by
  simp only [Phi, Matrix.sum_apply, Matrix.mul_apply, VV, Matrix.conjTranspose_apply,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma gram_norm (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (v k a b) * v l a b = 0) :
    ‖(VV v)ᴴ * VV v‖ ^ 2 ≤ r := by
  have hentry : ∀ k l, ((VV v)ᴴ * VV v) k l = ∑ a, ∑ b, star (v k a b) * v l a b := by
    intro k l
    simp [Matrix.mul_apply, VV, Fintype.sum_prod_type]
  rw [frob_sq]
  calc ∑ k, ∑ l, ‖((VV v)ᴴ * VV v) k l‖ ^ 2 ≤ ∑ _k : Fin r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · rw [hentry]
          have : ∑ a, ∑ b, star (v k a b) * v k a b = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
            rw [frob_sq]
            simp only [Complex.ofReal_sum, Complex.ofReal_pow]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj']
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h0 := norm_nonneg (v k)
          have := hv1 k
          have : ‖v k‖ ^ 2 ≤ 1 := by nlinarith
          nlinarith
        · intro l _ hl
          rw [hentry, horth k l (Ne.symm hl)]; simp
        · simp
    _ = r := by simp

lemma Phi_norm_sq (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (v k a b) * v l a b = 0) (X : Mat n) :
    ‖Phi v X‖ ^ 2 ≤ r * ‖X‖ ^ 2 := by
  set G := VV v * (VV v)ᴴ
  have hG : ‖G‖ ^ 2 = ‖(VV v)ᴴ * VV v‖ ^ 2 := by
    have h1 := frob_sq_trace G
    have h2 := frob_sq_trace ((VV v)ᴴ * VV v)
    have h3 : trace (G * Gᴴ) = trace ((VV v)ᴴ * VV v * ((VV v)ᴴ * VV v)ᴴ) := by
      simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h3, ← h2] at h1
    exact_mod_cast h1
  have hGsum : ‖G‖ ^ 2 = ∑ a, ∑ b, ∑ c, ∑ d, ‖G (a, c) (b, d)‖ ^ 2 := by
    rw [frob_sq]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  rw [frob_sq (Phi v X)]
  calc ∑ a, ∑ b, ‖Phi v X a b‖ ^ 2
      ≤ ∑ a, ∑ b, (∑ c, ∑ d, ‖X c d‖ ^ 2) * (∑ c, ∑ d, ‖G (a, c) (b, d)‖ ^ 2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [Phi_apply]
        exact cs2 _ _
    _ = ‖X‖ ^ 2 * ‖G‖ ^ 2 := by
        rw [hGsum, frob_sq X, Finset.mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ ‖X‖ ^ 2 * r := by
        rw [hG]; exact mul_le_mul_of_nonneg_left (gram_norm v hv1 horth) (by positivity)
    _ = r * ‖X‖ ^ 2 := by ring

def word (v : Fin r → Mat n) {m : ℕ} (w : Fin m → Fin r) : Mat n :=
  (List.ofFn fun i => v (w i)).prod

def Rm (v : Fin r → Mat n) (m : ℕ) : Mat n := ∑ w : Fin m → Fin r, word v w * (word v w)ᴴ

def Qm (v : Fin r → Mat n) : Mat n := ∑ k, (v k)ᴴ * v k

lemma word_cons (v : Fin r → Mat n) {m : ℕ} (k : Fin r) (w : Fin m → Fin r) :
    word v (Fin.cons k w : Fin (m+1) → Fin r) = v k * word v w := by
  simp [word, List.ofFn_succ]

lemma Rm_succ (v : Fin r → Mat n) (m : ℕ) : Rm v (m+1) = Phi v (Rm v m) := by
  rw [Rm, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, word_cons, Phi, Rm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma Rm_zero (v : Fin r → Mat n) : Rm v 0 = 1 := by
  simp [Rm, word]

lemma trace_Phi (v : Fin r → Mat n) (Y : Mat n) : trace (Phi v Y) = trace (Qm v * Y) := by
  simp only [Phi, Qm, Matrix.trace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_mul_cycle]

lemma trace_bound (Q Y : Mat n) : ‖trace (Q * Y)‖ ≤ ‖Q‖ * ‖Y‖ := by
  have h : trace (Q * Y) = ∑ a, ∑ c, Q a c * Y c a := by
    simp [Matrix.trace, Matrix.mul_apply]
  have h2 := cs2 (fun a c => Q a c) (fun a c => Y c a)
  rw [← h, ← frob_sq, Finset.sum_comm, ← frob_sq, ← mul_pow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

lemma sum_sq_norm_le (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1) (f : Fin r → Mat n)
    (hf : ∀ k, ‖f k‖ ≤ ‖v k‖ * ‖v k‖) : ‖∑ k, f k‖ ≤ r := by
  calc ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        have := hf k; have := hv1 k; have := norm_nonneg (v k); nlinarith
    _ = r := by simp

lemma Qm_norm (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1) : ‖Qm v‖ ≤ r :=
  sum_sq_norm_le v hv1 _ fun k => by
    refine (frobenius_norm_mul _ _).trans ?_
    rw [frobenius_norm_conjTranspose]

lemma Rm_one_norm (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1) : ‖Rm v 1‖ ≤ r := by
  rw [Rm_succ, Rm_zero]
  refine sum_sq_norm_le v hv1 _ fun k => ?_
  rw [Matrix.mul_one]
  refine (frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_conjTranspose]

lemma Phi_norm (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (v k a b) * v l a b = 0) (X : Mat n) :
    ‖Phi v X‖ ≤ √r * ‖X‖ := by
  have h := Phi_norm_sq v hv1 horth X
  rw [← Real.sqrt_sq (norm_nonneg (Phi v X)), ← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul
    (Nat.cast_nonneg r)]
  exact Real.sqrt_le_sqrt h

lemma Rm_norm (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (v k a b) * v l a b = 0) (j : ℕ) :
    ‖Rm v (j+1)‖ ≤ √r ^ j * r := by
  induction j with
  | zero => simpa using Rm_one_norm v hv1
  | succ j ih =>
    rw [Rm_succ]
    calc ‖Phi v (Rm v (j+1))‖ ≤ √r * ‖Rm v (j+1)‖ := Phi_norm v hv1 horth _
      _ ≤ √r * (√r ^ j * r) := mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
      _ = √r ^ (j+1) * r := by ring

lemma word_sum_bound (v : Fin r → Mat n) (hv1 : ∀ k, ‖v k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (v k a b) * v l a b = 0) (j : ℕ) :
    ∑ w : Fin (j+2) → Fin r, ‖word v w‖ ^ 2 ≤ r * (√r ^ j * r) := by
  have h1 : ((∑ w : Fin (j+2) → Fin r, ‖word v w‖ ^ 2 : ℝ) : ℂ) = trace (Rm v (j+2)) := by
    rw [Rm, Matrix.trace_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w _ => frob_sq_trace _
  have h2 : ∑ w : Fin (j+2) → Fin r, ‖word v w‖ ^ 2
      = ‖((∑ w : Fin (j+2) → Fin r, ‖word v w‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [h2, h1, Rm_succ, trace_Phi]
  refine (trace_bound _ _).trans ?_
  exact mul_le_mul (Qm_norm v hv1) (Rm_norm v hv1 horth j) (norm_nonneg _) (Nat.cast_nonneg r)

end words

lemma perm_bound {n r : ℕ} (v : Fin r → Mat n) :
    ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • word v ⇑σ‖ ^ 2 ≤
      (Nat.factorial r) * ∑ w : Fin r → Fin r, ‖word v w‖ ^ 2 := by
  have h1 : ‖∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) • word v ⇑σ‖ ≤
      ∑ σ : Equiv.Perm (Fin r), 1 * ‖word v ⇑σ‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Equiv.Perm (Fin r) => (1 : ℝ))
    (fun σ => ‖word v ⇑σ‖)
  have h3 : ∑ σ : Equiv.Perm (Fin r), ‖word v ⇑σ‖ ^ 2 ≤ ∑ w : Fin r → Fin r, ‖word v w‖ ^ 2 := by
    have := Finset.sum_map Finset.univ ⟨fun σ : Equiv.Perm (Fin r) => (⇑σ : Fin r → Fin r),
      DFunLike.coe_injective⟩ (fun w => ‖word v w‖ ^ 2)
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hc : ∑ _σ : Equiv.Perm (Fin r), (1 : ℝ) ^ 2 = Nat.factorial r := by
    simp [Fintype.card_perm]
  rw [hc] at h2
  calc _ ≤ (∑ σ : Equiv.Perm (Fin r), 1 * ‖word v ⇑σ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

lemma asym (ε : ℝ) (hε : 0 < ε) : ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀,
    (r : ℝ) * (√r ^ (r - 2) * r) ≤ (ε ^ r) ^ 2 * Nat.factorial r := by
  set N := ⌈(2 * Real.exp 1 / ε ^ 2) ^ 2⌉₊
  refine ⟨max 2 N, le_max_left _ _, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hrN : N ≤ r := le_trans (le_max_right _ _) hr
  set s := √(r : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < r by omega))
  have hss : s ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
  have hsbig : 2 * Real.exp 1 ≤ ε ^ 2 * s := by
    have h1 : (2 * Real.exp 1 / ε ^ 2) ^ 2 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hrN)
    have h2 : 2 * Real.exp 1 / ε ^ 2 ≤ s := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * Real.exp 1 / ε ^ 2)]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hfac : (r : ℝ) ^ r ≤ Real.exp r * Nat.factorial r := by
    have := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
    rwa [div_le_iff₀ (by positivity)] at this
  have h2r : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self).le
  have key : s ^ 2 * Real.exp r ≤ (ε ^ 2 * s) ^ r := by
    calc s ^ 2 * Real.exp r ≤ 2 ^ r * Real.exp 1 ^ r := by
          rw [hss, Real.exp_one_pow]; exact mul_le_mul_of_nonneg_right h2r (by positivity)
      _ = (2 * Real.exp 1) ^ r := by rw [mul_pow]
      _ ≤ (ε ^ 2 * s) ^ r := pow_le_pow_left₀ (by positivity) hsbig r
  have hL : (r : ℝ) * (s ^ (r - 2) * r) = s ^ (r + 2) := by
    rw [← hss]
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    rw [show j + 2 - 2 = j by omega]
    ring
  rw [hL]
  have hrr : (r : ℝ) ^ r = s ^ (2 * r) := by rw [pow_mul, hss]
  have : s ^ (r + 2) * s ^ r ≤ (ε ^ r) ^ 2 * Nat.factorial r * s ^ r := by
    calc s ^ (r + 2) * s ^ r = s ^ 2 * s ^ (2 * r) := by ring
      _ ≤ s ^ 2 * (Real.exp r * Nat.factorial r) := by
          rw [← hrr]; exact mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (s ^ 2 * Real.exp r) * Nat.factorial r := by ring
      _ ≤ (ε ^ 2 * s) ^ r * Nat.factorial r :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = (ε ^ r) ^ 2 * Nat.factorial r * s ^ r := by ring
  exact le_of_mul_le_mul_right this (by positivity)

open InnerProductSpace in
lemma reduce {n r : ℕ} (A : Fin r → Mat n) (hA : ∀ i, ‖A i‖ ≤ 1) :
    ∃ u : Fin r → Mat n, (∀ k, ‖u k‖ ≤ 1) ∧
      (∀ k l, k ≠ l → ∑ a, ∑ b, star (u k a b) * u l a b = 0) ∧
      normalizedStandard A = normalizedStandard u := by
  set M := MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ r (Mat n))
  set x : Fin r → E n := fun i => (eqv n).symm (A i)
  set f := M.compLinearMap (eqv n).toLinearMap
  set g := gramSchmidt ℂ x
  have hfx : f x = M A := by
    simp [f, x]
  have hfg := alt_eq_of_span f x g (fun i => (gs_props x i).1)
  refine ⟨fun k => eqv n (g k), fun k => ?_, fun k l hkl => ?_, ?_⟩
  · rw [norm_eqv]
    refine (gs_props x k).2.trans ?_
    have := norm_eqv n (x k)
    simp only [x, LinearEquiv.apply_symm_apply] at this
    rw [← this]; exact hA k
  · rw [← inner_eqv]; exact gramSchmidt_orthogonal ℂ x hkl
  · rw [ns_eq, ns_eq, ← hfx, hfg]
    rfl

lemma ns_sq_bound {n j : ℕ} (u : Fin (j+2) → Mat n) (hu : ∀ k, ‖u k‖ ≤ 1)
    (horth : ∀ k l, k ≠ l → ∑ a, ∑ b, star (u k a b) * u l a b = 0) :
    ‖normalizedStandard u‖ ^ 2 * Nat.factorial (j+2) ≤
      ((j+2 : ℕ) : ℝ) * (√((j+2 : ℕ) : ℝ) ^ j * ((j+2 : ℕ) : ℝ)) := by
  have hP := perm_bound u
  have hW := word_sum_bound u hu horth j
  have hfpos : (0 : ℝ) < Nat.factorial (j+2) := by exact_mod_cast Nat.factorial_pos _
  have hN : ‖normalizedStandard u‖ = (Nat.factorial (j+2) : ℝ)⁻¹ *
      ‖∑ σ : Equiv.Perm (Fin (j+2)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • word u ⇑σ‖ := by
    rw [normalizedStandard, norm_smul, norm_inv]
    simp [word]
  rw [hN, mul_pow]
  set T := ‖∑ σ : Equiv.Perm (Fin (j+2)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • word u ⇑σ‖ ^ 2
  have : T ≤ Nat.factorial (j+2) * ((j+2 : ℕ) * (√((j+2 : ℕ) : ℝ) ^ j * ((j+2 : ℕ) : ℝ))) :=
    hP.trans (mul_le_mul_of_nonneg_left hW hfpos.le)
  calc (Nat.factorial (j+2) : ℝ)⁻¹ ^ 2 * T * Nat.factorial (j+2)
      = T / Nat.factorial (j+2) := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ hfpos]; linarith

end OMA.S_mo_38698.Aux

theorem OMA.solution : type_of% @OMA.S_mo_38698.main := by
  intro ε hε
  obtain ⟨r₀, hr₀2, hr₀⟩ := OMA.S_mo_38698.Aux.asym ε hε
  refine ⟨r₀, fun r hr n A hA => ?_⟩
  obtain ⟨u, hu, horth, hEq⟩ := OMA.S_mo_38698.Aux.reduce A hA
  rw [hEq]
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  have h1 := OMA.S_mo_38698.Aux.ns_sq_bound u hu horth
  have h2 := hr₀ (j+2) hr
  rw [show j + 2 - 2 = j by omega] at h2
  have hfpos : (0 : ℝ) < Nat.factorial (j+2) := by exact_mod_cast Nat.factorial_pos _
  have h3 : ‖OMA.S_mo_38698.normalizedStandard u‖ ^ 2 ≤ (ε ^ (j+2)) ^ 2 :=
    le_of_mul_le_mul_right (h1.trans h2) hfpos
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

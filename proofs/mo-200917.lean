import OMAStatements.S_mo_200917

-- Problem: prescribed spherical representations of the compact symplectic group (MathOverflow 200917)
-- Answer: NO for n = 2. If a closed subgroup K had spherical highest weights exactly k e1, the
-- irreducible with highest weight e1 (shown here to be C^4) would have a K-fixed vector v, and then
-- v ^ J(conj v), projected to the 5-dimensional irreducible Lambda^2_0, is a K-fixed vector of highest
-- weight e1 + e2, which is not of the form k e1.

namespace OMA.P200917

open OMA.S_mo_200917 Matrix ComplexConjugate

abbrev ι := Fin 2 ⊕ Fin 2
abbrev G := CompactSp 2
noncomputable abbrev JJ : Matrix ι ι ℂ := Matrix.J (Fin 2) ℂ

noncomputable local instance instTopG : TopologicalSpace G :=
  TopologicalSpace.induced (matrixOf (n := 2)) inferInstance

lemma continuous_matrixOf : Continuous (matrixOf (n := 2)) := continuous_induced_dom

/-! ## Group elements -/

lemma star_mem_symp {A : Matrix ι ι ℂ} (hs : A * JJ * Aᵀ = JJ) (hu : star A * A = 1) :
    star A * JJ * (star A)ᵀ = JJ := by
  calc star A * JJ * (star A)ᵀ = star A * (A * JJ * Aᵀ) * (star A)ᵀ := by rw [hs]
    _ = (star A * A) * JJ * (star A * A)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = JJ := by rw [hu]; simp

lemma circ_conj (z : Circle) : conj (z : ℂ) = (z : ℂ)⁻¹ := by
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

noncomputable def mkG (A : Matrix ι ι ℂ) (hs : A * JJ * Aᵀ = JJ) (hu : star A * A = 1) : G where
  val := ⟨A, Submonoid.mem_inf.mpr ⟨SymplecticGroup.mem_iff.mpr hs, mem_unitaryGroup_iff'.mpr hu⟩⟩
  inv := ⟨star A, Submonoid.mem_inf.mpr ⟨SymplecticGroup.mem_iff.mpr (star_mem_symp hs hu),
    mem_unitaryGroup_iff'.mpr (by rw [star_star]; exact mul_eq_one_comm.mp hu)⟩⟩
  val_inv := Subtype.ext (mul_eq_one_comm.mp hu)
  inv_val := Subtype.ext hu

@[simp] lemma matrixOf_mkG (A : Matrix ι ι ℂ) (hs) (hu) : matrixOf (mkG A hs hu) = A := rfl

lemma matrixOf_mul (g h : G) : matrixOf (g * h) = matrixOf g * matrixOf h := rfl

lemma matrixOf_one : matrixOf (1 : G) = 1 := rfl

lemma ext_G {g h : G} (e : matrixOf g = matrixOf h) : g = h := Units.ext (Subtype.ext e)

lemma mem_symp (g : G) : matrixOf g * JJ * (matrixOf g)ᵀ = JJ :=
  SymplecticGroup.mem_iff.mp (Submonoid.mem_inf.mp g.val.2).1

lemma mem_unit (g : G) : star (matrixOf g) * matrixOf g = 1 :=
  mem_unitaryGroup_iff'.mp (Submonoid.mem_inf.mp g.val.2).2

lemma mem_unit' (g : G) : matrixOf g * star (matrixOf g) = 1 :=
  mul_eq_one_comm.mp (mem_unit g)

lemma matrixOf_inv (g : G) : matrixOf g⁻¹ = star (matrixOf g) := by
  have h1 : matrixOf g⁻¹ * matrixOf g = 1 := by rw [← matrixOf_mul, inv_mul_cancel]; rfl
  calc matrixOf g⁻¹ = matrixOf g⁻¹ * (matrixOf g * star (matrixOf g)) := by rw [mem_unit', mul_one]
    _ = star (matrixOf g) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma mem_symp_t (g : G) : (matrixOf g)ᵀ * JJ * matrixOf g = JJ := by
  have h := SymplecticGroup.transpose_mem (SymplecticGroup.mem_iff.mpr (mem_symp g))
  have h2 := SymplecticGroup.mem_iff.mp h
  rwa [transpose_transpose] at h2

/-- The Sp(1) × Sp(1) family: blocks act on the planes (e0, f0) and (e1, f1). -/
noncomputable def spM (a0 b0 a1 b1 : ℂ) : Matrix ι ι ℂ :=
  fromBlocks !![a0, 0; 0, a1] !![-conj b0, 0; 0, -conj b1] !![b0, 0; 0, b1]
    !![conj a0, 0; 0, conj a1]

/-- The SU(2) family acting on (e0, e1) and conjugately on (f0, f1). -/
noncomputable def suM (a b : ℂ) : Matrix ι ι ℂ :=
  fromBlocks !![a, -conj b; b, conj a] 0 0 !![conj a, -b; conj b, a]

lemma spM_symp {a0 b0 a1 b1 : ℂ} (h0 : a0 * conj a0 + b0 * conj b0 = 1)
    (h1 : a1 * conj a1 + b1 * conj b1 = 1) : spM a0 b0 a1 b1 * JJ * (spM a0 b0 a1 b1)ᵀ = JJ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, JJ, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h0 | linear_combination h1 | linear_combination -h0 | linear_combination -h1

lemma spM_unit {a0 b0 a1 b1 : ℂ} (h0 : a0 * conj a0 + b0 * conj b0 = 1)
    (h1 : a1 * conj a1 + b1 * conj b1 = 1) : star (spM a0 b0 a1 b1) * spM a0 b0 a1 b1 = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] <;>
    first | ring1 | linear_combination h0 | linear_combination h1 | linear_combination -h0 | linear_combination -h1

lemma suM_symp {a b : ℂ} (h : a * conj a + b * conj b = 1) : suM a b * JJ * (suM a b)ᵀ = JJ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [suM, JJ, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma suM_unit {a b : ℂ} (h : a * conj a + b * conj b = 1) : star (suM a b) * suM a b = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [suM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply] <;>
    first | ring1 | linear_combination h | linear_combination -h

noncomputable def sp (a0 b0 a1 b1 : ℂ) (h0 : a0 * conj a0 + b0 * conj b0 = 1)
    (h1 : a1 * conj a1 + b1 * conj b1 = 1) : G :=
  mkG (spM a0 b0 a1 b1) (spM_symp h0 h1) (spM_unit h0 h1)

noncomputable def su (a b : ℂ) (h : a * conj a + b * conj b = 1) : G :=
  mkG (suM a b) (suM_symp h) (suM_unit h)

lemma circ_norm (z : Circle) : (z : ℂ) * conj (z : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

/-- The torus element with parameters t. -/
noncomputable def tor (t : Fin 2 → Circle) : G :=
  sp (t 0) 0 (t 1) 0 (by simpa using circ_norm (t 0)) (by simpa using circ_norm (t 1))

lemma matrixOf_tor (t : Fin 2 → Circle) : matrixOf (tor t) = torusDiagonal t := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [tor, sp, spM, torusDiagonal, circ_conj]

lemma eq_tor {g : G} {t : Fin 2 → Circle} (h : matrixOf g = torusDiagonal t) : g = tor t :=
  ext_G (by rw [h, matrixOf_tor])

/-! ## Characters of the torus -/

noncomputable def chi (w : Fin 2 → ℤ) (t : Fin 2 → Circle) : ℂ := ∏ i : Fin 2, (t i : ℂ) ^ w i

lemma chi_two (w : Fin 2 → ℤ) (t : Fin 2 → Circle) :
    chi w t = (t 0 : ℂ) ^ (w 0) * (t 1 : ℂ) ^ (w 1) := Fin.prod_univ_two _

lemma zpow_circle_eq_one {m : ℤ} (h : ∀ z : Circle, (z : ℂ) ^ m = 1) : m = 0 := by
  by_contra hm
  have hpos : (0 : ℝ) < |(m : ℝ)| + 1 := by positivity
  set θ : ℝ := Real.pi / (|(m : ℝ)| + 1) with hθ
  have hθpos : 0 < θ := div_pos Real.pi_pos hpos
  have h1 := h (Circle.exp θ)
  rw [Circle.coe_exp, ← Complex.exp_int_mul] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hk' : (m : ℝ) * θ = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hbound : |(m : ℝ) * θ| < Real.pi := by
    rw [abs_mul, abs_of_pos hθpos, hθ, mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos, abs_nonneg (m : ℝ)]
  have hk0 : k = 0 := by
    by_contra hk0
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    rw [hk', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hbound
    nlinarith [Real.pi_pos]
  rw [hk0] at hk'
  simp at hk'
  rcases hk' with h' | h'
  · exact hm (by exact_mod_cast h')
  · exact absurd h' hθpos.ne'

lemma zpow_circle_inj {a b : ℤ} (h : ∀ z : Circle, (z : ℂ) ^ a = (z : ℂ) ^ b) : a = b := by
  have : a - b = 0 := zpow_circle_eq_one (fun z => by
    rw [zpow_sub₀ (Circle.coe_ne_zero z), h z, div_self (zpow_ne_zero _ (Circle.coe_ne_zero z))])
  omega

lemma chi_inj {w w' : Fin 2 → ℤ} (h : ∀ t, chi w t = chi w' t) : w = w' := by
  have h0 : w 0 = w' 0 := zpow_circle_inj (fun z => by
    have := h ![z, 1]; simpa [chi_two] using this)
  have h1 : w 1 = w' 1 := zpow_circle_inj (fun z => by
    have := h ![1, z]; simpa [chi_two] using this)
  funext i; fin_cases i
  · exact h0
  · exact h1

/-! ## The representation Λ²₀ on Fin 5 → ℂ -/

noncomputable def embL (x : Fin 5 → ℂ) : Matrix ι ι ℂ :=
  fromBlocks !![0, x 0; -x 0, 0] !![x 1, x 2; x 3, -x 1] (-(!![x 1, x 2; x 3, -x 1])ᵀ)
    !![0, x 4; -x 4, 0]

def crdL (M : Matrix ι ι ℂ) : Fin 5 → ℂ :=
  ![M (Sum.inl 0) (Sum.inl 1), M (Sum.inl 0) (Sum.inr 0), M (Sum.inl 0) (Sum.inr 1),
    M (Sum.inl 1) (Sum.inr 0), M (Sum.inr 0) (Sum.inr 1)]

noncomputable def actL (A : Matrix ι ι ℂ) (x : Fin 5 → ℂ) : Fin 5 → ℂ := crdL (A * embL x * Aᵀ)

lemma embL_transpose (x : Fin 5 → ℂ) : (embL x)ᵀ = -embL x := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embL]

lemma trace_embL (x : Fin 5 → ℂ) : (JJᵀ * embL x).trace = 0 := by
  simp [embL, JJ, Matrix.J, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma embL_crdL {N : Matrix ι ι ℂ} (hN : Nᵀ = -N) (ht : (JJᵀ * N).trace = 0) :
    embL (crdL N) = N := by
  have hs : ∀ i j, N j i = -N i j := fun i j => by
    have := congrFun (congrFun hN i) j; simpa using this
  have hd : ∀ i, N i i = 0 := fun i => by have := hs i i; linear_combination this / 2
  have htr : N (Sum.inl 1) (Sum.inr 1) = -N (Sum.inl 0) (Sum.inr 0) := by
    simp [JJ, Matrix.J, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
      at ht
    linear_combination (-1/2 : ℂ) * ht + (1/2 : ℂ) * hs (Sum.inl 0) (Sum.inr 0)
      + (1/2 : ℂ) * hs (Sum.inl 1) (Sum.inr 1)
  have e1 : N (Sum.inr 1) (Sum.inl 1) = -N (Sum.inr 0) (Sum.inl 0) := by
    rw [hs (Sum.inl 1) (Sum.inr 1), hs (Sum.inl 0) (Sum.inr 0), htr]
  have e2 : N (Sum.inr 1) (Sum.inl 1) = N (Sum.inl 0) (Sum.inr 0) := by
    rw [e1, hs (Sum.inl 0) (Sum.inr 0), neg_neg]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embL, crdL]
  all_goals first | exact e2.symm | exact e2 | exact e1.symm | rfl | exact (hd _).symm | exact (hs _ _).symm | exact htr.symm | (rw [hs (Sum.inl 0) (Sum.inr 0), hs (Sum.inl 1) (Sum.inr 1), htr]) | (rw [hs, htr]; ring1) | (rw [hs]; ring1) | (rw [hs]; simp [htr]; done) | done

lemma conj_skew (A : Matrix ι ι ℂ) (x : Fin 5 → ℂ) : (A * embL x * Aᵀ)ᵀ = -(A * embL x * Aᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, embL_transpose]
  simp [Matrix.mul_assoc]

lemma conj_trace (g : G) (x : Fin 5 → ℂ) :
    (JJᵀ * (matrixOf g * embL x * (matrixOf g)ᵀ)).trace = 0 := by
  have h := mem_symp_t g
  have h2 : (matrixOf g)ᵀ * JJᵀ * matrixOf g = JJᵀ := by
    have := congrArg Matrix.transpose h
    simpa [transpose_mul, Matrix.mul_assoc] using this
  calc (JJᵀ * (matrixOf g * embL x * (matrixOf g)ᵀ)).trace
      = ((JJᵀ * matrixOf g * embL x) * (matrixOf g)ᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((matrixOf g)ᵀ * (JJᵀ * matrixOf g * embL x)).trace := Matrix.trace_mul_comm _ _
    _ = ((matrixOf g)ᵀ * JJᵀ * matrixOf g * embL x).trace := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h2, trace_embL]

lemma actL_mul (g h : G) (x : Fin 5 → ℂ) :
    actL (matrixOf g * matrixOf h) x = actL (matrixOf g) (actL (matrixOf h) x) := by
  unfold actL
  rw [embL_crdL (conj_skew _ _) (conj_trace h x)]
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

lemma actL_add (A : Matrix ι ι ℂ) (x y : Fin 5 → ℂ) : actL A (x + y) = actL A x + actL A y := by
  have : embL (x + y) = embL x + embL y := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embL] <;> ring
  unfold actL; rw [this, Matrix.mul_add, Matrix.add_mul]
  funext k; fin_cases k <;> simp [crdL]

lemma actL_smul (A : Matrix ι ι ℂ) (c : ℂ) (x : Fin 5 → ℂ) : actL A (c • x) = c • actL A x := by
  have : embL (c • x) = c • embL x := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embL]
  unfold actL; rw [this, Matrix.mul_smul, Matrix.smul_mul]
  funext k; fin_cases k <;> simp [crdL]

lemma actL_one (x : Fin 5 → ℂ) : actL 1 x = x := by
  funext k; fin_cases k <;> simp [actL, crdL, embL]

noncomputable def repL : Representation ℂ G (Fin 5 → ℂ) where
  toFun g := { toFun := actL (matrixOf g), map_add' := actL_add _, map_smul' := actL_smul _ }
  map_one' := LinearMap.ext fun x => actL_one x
  map_mul' g h := LinearMap.ext fun x => actL_mul g h x

lemma repL_apply (g : G) (x : Fin 5 → ℂ) : repL g x = actL (matrixOf g) x := rfl

lemma repL_continuous (x : Fin 5 → ℂ) : Continuous (fun g : G => repL g x) := by
  have hM : Continuous (fun g : G => matrixOf g * embL x * (matrixOf g)ᵀ) :=
    (continuous_matrixOf.matrix_mul continuous_const).matrix_mul continuous_matrixOf.matrix_transpose
  have hE : ∀ p q : ι, Continuous (fun g : G => (matrixOf g * embL x * (matrixOf g)ᵀ) p q) :=
    fun p q => (continuous_apply q).comp ((continuous_apply p).comp hM)
  apply continuous_pi; intro k
  fin_cases k
  · exact hE (Sum.inl 0) (Sum.inl 1)
  · exact hE (Sum.inl 0) (Sum.inr 0)
  · exact hE (Sum.inl 0) (Sum.inr 1)
  · exact hE (Sum.inl 1) (Sum.inr 0)
  · exact hE (Sum.inr 0) (Sum.inr 1)

/-- The weights of the five coordinates of Λ²₀. -/
def wtL : Fin 5 → (Fin 2 → ℤ) := ![![1, 1], ![0, 0], ![1, -1], ![-1, 1], ![-1, -1]]

lemma repL_tor (t : Fin 2 → Circle) (x : Fin 5 → ℂ) (k : Fin 5) :
    repL (tor t) x k = chi (wtL k) t * x k := by
  have h0 := Circle.coe_ne_zero (t 0)
  have h1 := Circle.coe_ne_zero (t 1)
  rw [repL_apply, matrixOf_tor]
  fin_cases k <;>
    simp [actL, crdL, embL, torusDiagonal, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      chi_two, wtL, diagonal_apply] <;> field_simp <;> ring


/-! ## Λ²₀ is irreducible with highest weight e1 + e2 -/

noncomputable def eL (j : Fin 5) : Fin 5 → ℂ := Pi.single j 1

noncomputable def cI : Circle := Circle.exp (Real.pi / 2)

lemma cI_coe : (cI : ℂ) = Complex.I := by
  rw [cI, Circle.coe_exp]
  have : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

noncomputable def t2 : Fin 2 → Circle := ![cI, cI]
noncomputable def t3 : Fin 2 → Circle := ![cI, -cI]
noncomputable def t23 : Fin 2 → Circle := ![-1, 1]
noncomputable def t4 : Fin 2 → Circle := ![cI, 1]

lemma chi_t2 (k : Fin 5) : chi (wtL k) t2 = ![-1, 1, 1, 1, -1] k := by
  fin_cases k <;> simp [chi_two, wtL, t2, cI_coe]

lemma chi_t3 (k : Fin 5) : chi (wtL k) t3 = ![1, 1, -1, -1, 1] k := by
  fin_cases k <;> simp [chi_two, wtL, t3, cI_coe]

lemma chi_t23 (k : Fin 5) : chi (wtL k) t23 = ![-1, 1, -1, -1, -1] k := by
  fin_cases k <;> simp [chi_two, wtL, t23]

lemma chi_t4 (k : Fin 5) :
    chi (wtL k) t4 = ![Complex.I, 1, Complex.I, -Complex.I, -Complex.I] k := by
  fin_cases k <;> simp [chi_two, wtL, t4, cI_coe]

lemma rep_mem (W : Subrepresentation repL) (g : G) {v : Fin 5 → ℂ} (hv : v ∈ W) :
    repL g v ∈ W := W.apply_mem_toSubmodule g hv

lemma proj_mem (W : Subrepresentation repL) {v : Fin 5 → ℂ} (hv : v ∈ W) (j : Fin 5)
    (hj : v j ≠ 0) : eL j ∈ W := by
  have hW : ∀ u : Fin 5 → ℂ, u ∈ W ↔ u ∈ W.toSubmodule := fun u => Iff.rfl
  have h2 := rep_mem W (tor t2) hv
  have h3 := rep_mem W (tor t3) hv
  have h23 := rep_mem W (tor t23) hv
  have hP : (1/4 : ℂ) • (v + repL (tor t2) v + repL (tor t3) v + repL (tor t23) v) ∈ W := by
    rw [hW] at *
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem (W.toSubmodule.add_mem
      (W.toSubmodule.add_mem hv h2) h3) h23)
  have hQ : (1/4 : ℂ) • (v + repL (tor t2) v - repL (tor t3) v - repL (tor t23) v) ∈ W := by
    rw [hW] at *
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem (W.toSubmodule.sub_mem
      (W.toSubmodule.add_mem hv h2) h3) h23)
  have hR : (1/4 : ℂ) • (v - repL (tor t2) v + repL (tor t3) v - repL (tor t23) v) ∈ W := by
    rw [hW] at *
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem (W.toSubmodule.add_mem
      (W.toSubmodule.sub_mem hv h2) h3) h23)
  have hS : ∀ u : Fin 5 → ℂ, u ∈ W → ∀ c : ℂ,
      (1/2 : ℂ) • (u + c • repL (tor t4) u) ∈ W := by
    intro u hu c
    have h4 := rep_mem W (tor t4) hu
    rw [hW] at *
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem hu (W.toSubmodule.smul_mem _ h4))
  have hfin : ∀ u : Fin 5 → ℂ, u ∈ W → u = v j • eL j → eL j ∈ W := by
    intro u hu he
    have : eL j = (v j)⁻¹ • u := by rw [he, smul_smul, inv_mul_cancel₀ hj, one_smul]
    rw [this, hW]; rw [hW] at hu; exact W.toSubmodule.smul_mem _ hu
  fin_cases j
  · refine hfin _ (hS _ hR (-Complex.I)) ?_
    funext k; fin_cases k <;>
      simp [repL_tor, chi_t2, chi_t3, chi_t23, chi_t4, eL] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · refine hfin _ hP ?_
    funext k; fin_cases k <;> simp [repL_tor, chi_t2, chi_t3, chi_t23, eL] <;> ring
  · refine hfin _ (hS _ hQ (-Complex.I)) ?_
    funext k; fin_cases k <;>
      simp [repL_tor, chi_t2, chi_t3, chi_t23, chi_t4, eL] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · refine hfin _ (hS _ hQ Complex.I) ?_
    funext k; fin_cases k <;>
      simp [repL_tor, chi_t2, chi_t3, chi_t23, chi_t4, eL] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · refine hfin _ (hS _ hR Complex.I) ?_
    funext k; fin_cases k <;>
      simp [repL_tor, chi_t2, chi_t3, chi_t23, chi_t4, eL] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

noncomputable def n0 : G := sp 0 1 1 0 (by simp) (by simp)
noncomputable def n1 : G := sp 1 0 0 1 (by simp) (by simp)

lemma rot_ok : (3/5 : ℂ) * conj (3/5 : ℂ) + (4/5 : ℂ) * conj (4/5 : ℂ) = 1 := by
  simp only [map_div₀, map_ofNat]; norm_num

noncomputable def rR : G := su (3/5) (4/5) rot_ok

lemma move (W : Subrepresentation repL) {j : Fin 5} (g : G) (hj : eL j ∈ W) (k : Fin 5)
    (hk : repL g (eL j) k ≠ 0) : eL k ∈ W := proj_mem W (rep_mem W g hj) k hk

lemma all_mem (W : Subrepresentation repL) (h0 : eL 0 ∈ W) (x : Fin 5 → ℂ) : x ∈ W := by
  have h2 : eL 2 ∈ W := move W n1 h0 2 (by
    simp [repL_apply, actL, crdL, embL, eL, n1, sp, spM, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.single_apply])
  have h3 : eL 3 ∈ W := move W n0 h0 3 (by
    simp [repL_apply, actL, crdL, embL, eL, n0, sp, spM, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.single_apply])
  have h4 : eL 4 ∈ W := move W n0 h2 4 (by
    simp [repL_apply, actL, crdL, embL, eL, n0, sp, spM, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.single_apply])
  have h1 : eL 1 ∈ W := move W rR h2 1 (by
    simp [repL_apply, actL, crdL, embL, eL, rR, su, suM, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Pi.single_apply, map_div₀, map_ofNat] <;> norm_num)
  have hx : x = ∑ j, x j • eL j := by
    funext k; simp [Finset.sum_apply, eL, Pi.single_apply]
  rw [hx]
  refine W.toSubmodule.sum_mem (fun j _ => W.toSubmodule.smul_mem _ ?_)
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma repL_irred : repL.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h1 : eL 0 ∈ (⊤ : Subrepresentation repL) :=
      show eL 0 ∈ (⊤ : Submodule ℂ (Fin 5 → ℂ)) from Submodule.mem_top
    rw [← h] at h1
    have h2 : eL 0 = 0 := (Submodule.mem_bot ℂ).mp h1
    have h3 := congrFun h2 0
    simp [eL] at h3
  · intro W
    by_cases hW : ∃ v ∈ W, v ≠ 0
    · right
      obtain ⟨v, hv, hv0⟩ := hW
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hv0 (funext hc)
      have hj' := proj_mem W hv j hj
      have h0 : eL 0 ∈ W := by
        fin_cases j
        · exact hj'
        · have h2 : eL 2 ∈ W := move W rR hj' 2 (by
            simp [repL_apply, actL, crdL, embL, eL, rR, su, suM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply, map_div₀, map_ofNat] <;> norm_num)
          exact move W n1 h2 0 (by
            simp [repL_apply, actL, crdL, embL, eL, n1, sp, spM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply])
        · exact move W n1 hj' 0 (by
            simp [repL_apply, actL, crdL, embL, eL, n1, sp, spM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply])
        · exact move W n0 hj' 0 (by
            simp [repL_apply, actL, crdL, embL, eL, n0, sp, spM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply])
        · have h3 : eL 3 ∈ W := move W n1 hj' 3 (by
            simp [repL_apply, actL, crdL, embL, eL, n1, sp, spM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply])
          exact move W n0 h3 0 (by
            simp [repL_apply, actL, crdL, embL, eL, n0, sp, spM, Matrix.mul_apply,
              Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply])
      exact Subrepresentation.ext (eq_top_iff.mpr (fun x _ => all_mem W h0 x))
    · left
      push Not at hW
      exact Subrepresentation.ext
        (eq_bot_iff.mpr (fun x hx => (Submodule.mem_bot ℂ).mpr (hW x hx)))

def hwL : Fin 2 → ℤ := epsilon 0 + epsilon 1

lemma repL_tw {w : Fin 2 → ℤ} (hw : IsTorusWeight repL w) : ∃ k, w = wtL k := by
  obtain ⟨v, hv0, hv⟩ := hw
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  refine ⟨k, chi_inj (fun t => ?_)⟩
  have h := congrFun (hv t (tor t) (matrixOf_tor t)) k
  rw [repL_tor] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact (mul_right_cancel₀ hk h).symm

lemma repL_hw : IsHighestWeight repL hwL := by
  refine ⟨⟨eL 0, ?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h 0; simp [eL] at this
  · intro t g hg
    rw [eq_tor hg]
    funext k
    rw [repL_tor]
    fin_cases k <;> simp [eL, hwL, wtL, chi_two, epsilon]
  · intro other ho
    obtain ⟨k, rfl⟩ := repL_tw ho
    fin_cases k
    · exact ⟨![0, 0], by funext i; fin_cases i <;> simp [hwL, wtL, epsilon, simpleRoot]⟩
    · exact ⟨![1, 1], by funext i; fin_cases i <;> simp [hwL, wtL, epsilon, simpleRoot]⟩
    · exact ⟨![0, 1], by funext i; fin_cases i <;> simp [hwL, wtL, epsilon, simpleRoot]⟩
    · exact ⟨![2, 1], by funext i; fin_cases i <;> simp [hwL, wtL, epsilon, simpleRoot]⟩
    · exact ⟨![2, 2], by funext i; fin_cases i <;> simp [hwL, wtL, epsilon, simpleRoot]⟩


/-! ## Torus group laws -/

lemma tor_mul (s t : Fin 2 → Circle) : tor (s * t) = tor s * tor t := by
  apply ext_G
  rw [matrixOf_mul, matrixOf_tor, matrixOf_tor, matrixOf_tor]
  unfold torusDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  rcases p with i | i
  · show (((s * t) i : Circle) : ℂ) = ((s i : Circle) : ℂ) * ((t i : Circle) : ℂ)
    rw [Pi.mul_apply, Circle.coe_mul]
  · show ((((s * t) i)⁻¹ : Circle) : ℂ) = (((s i)⁻¹ : Circle) : ℂ) * (((t i)⁻¹ : Circle) : ℂ)
    rw [Pi.mul_apply, mul_inv, Circle.coe_mul]

lemma tor_one : tor 1 = 1 := by
  apply ext_G
  rw [matrixOf_tor, matrixOf_one]
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp [torusDiagonal, Matrix.diagonal_apply, Matrix.one_apply]

lemma tor_comm (s t : Fin 2 → Circle) : tor s * tor t = tor t * tor s := by
  rw [← tor_mul, ← tor_mul, mul_comm]

lemma continuous_tor : Continuous (fun t : Fin 2 → Circle => tor t) := by
  apply continuous_induced_rng.mpr
  show Continuous (fun t => matrixOf (tor t))
  simp_rw [matrixOf_tor]
  unfold torusDiagonal
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro p
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := by exact continuous_subtype_val
  rcases p with i | i
  · exact hcoe.comp (continuous_apply i)
  · exact hcoe.comp ((continuous_apply i).inv)

/-! ## Characters of the circle -/

lemma circle_char (ψ : Circle → ℂ) (hψc : Continuous ψ) (hψm : ∀ z w, ψ (z * w) = ψ z * ψ w)
    (hψ1 : ψ 1 = 1) : ∃ m : ℤ, ∀ z, ψ z = (z : ℂ) ^ m := by
  set F : ℝ → ℂ := fun s => ψ (Circle.exp s) with hF
  have hFc : Continuous F := hψc.comp Circle.exp.continuous
  have hFadd : ∀ s t, F (s + t) = F s * F t := by
    intro s t; simp only [hF, Circle.exp_add, hψm]
  have hF0 : F 0 = 1 := by simp only [hF, Circle.exp_zero, hψ1]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hFc 0 (1/2) (by norm_num)
  set δ' : ℝ := δ / 2 with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hnear : ∀ s ∈ Set.uIoc 0 δ', ‖F s - 1‖ ≤ 1/2 := by
    intro s hs
    rw [Set.uIoc_of_le hδ'pos.le] at hs
    have : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]
    have h := hball s this
    rw [dist_eq_norm, hF0] at h
    exact h.le
  set c : ℂ := ∫ s in (0:ℝ)..δ', F s with hcdef
  have hint : IntervalIntegrable F MeasureTheory.volume 0 δ' := hFc.intervalIntegrable _ _
  have hc : c ≠ 0 := by
    intro hc0
    have h1 : ‖∫ s in (0:ℝ)..δ', (F s - 1)‖ ≤ 1/2 * |δ' - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hnear
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, ← hcdef, hc0,
      intervalIntegral.integral_const, zero_sub, norm_neg, sub_zero, abs_of_pos hδ'pos] at h1
    simp at h1
    rw [abs_of_pos hδ'pos] at h1
    linarith
  have hshift : ∀ t, F t * c = (∫ s in (0:ℝ)..(t + δ'), F s) - ∫ s in (0:ℝ)..t, F s := by
    intro t
    rw [hcdef, ← intervalIntegral.integral_const_mul]
    have : (fun s => F t * F s) = fun s => F (t + s) := by funext s; rw [hFadd]
    rw [this, intervalIntegral.integral_comp_add_left, add_zero,
      intervalIntegral.integral_interval_sub_left (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _)]
  have hG : ∀ x, HasDerivAt (fun x => ∫ s in (0:ℝ)..x, F s) (F x) x :=
    fun x => (hFc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFeq : F = fun t => c⁻¹ * ((∫ s in (0:ℝ)..(t + δ'), F s) - ∫ s in (0:ℝ)..t, F s) := by
    funext t; rw [← hshift]; field_simp
  set a : ℂ := c⁻¹ * (F δ' - 1) with ha
  have hFd : ∀ t, HasDerivAt F (a * F t) t := by
    intro t
    have h1 : HasDerivAt (fun t => c⁻¹ * ((∫ s in (0:ℝ)..(t + δ'), F s) - ∫ s in (0:ℝ)..t, F s))
        (c⁻¹ * (F (t + δ') - F t)) t := by
      apply HasDerivAt.const_mul
      exact ((hG (t + δ')).comp_add_const t δ').sub (hG t)
    rw [← hFeq] at h1
    convert h1 using 1
    rw [hFadd, ha]; ring
  have hexp : ∀ t, F t = Complex.exp (a * t) := by
    have hd : ∀ t, HasDerivAt (fun t : ℝ => F t * Complex.exp (-(a * t))) 0 t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(a * t))) (Complex.exp (-(a * t)) * (-a)) t := by
        have h3 : HasDerivAt (fun t : ℝ => -(a * (t : ℂ))) (-a) t := by
          have := ((hasDerivAt_id (t : ℂ)).const_mul a).neg.comp_ofReal (z := t)
          simpa using this
        exact h3.cexp
      exact ((hFd t).mul h2).congr_deriv (by ring)
    have hconst : ∀ t, F t * Complex.exp (-(a * t)) = F 0 * Complex.exp (-(a * (0:ℝ))) := by
      intro t
      exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv) t 0
    intro t
    have h := hconst t
    rw [hF0] at h
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h
    have h' : F t = Complex.exp (a * t) * (F t * Complex.exp (-(a * t))) := by
      rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [h', h, mul_one]
  have h2pi : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [← hexp]; simp only [hF, Circle.exp_two_pi, hψ1]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2pi
  have ham : a = m * Complex.I := by
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have : a * ((2 * Real.pi : ℝ) : ℂ) = (m * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) := by
      rw [hm]; push_cast; ring
    exact mul_right_cancel₀ hpi this
  refine ⟨m, fun z => ?_⟩
  have hz : ψ z = F (Complex.arg z) := by simp only [hF, Circle.exp_arg]
  rw [hz, hexp, ham]
  conv_rhs => rw [← Circle.exp_arg z, Circle.coe_exp]
  rw [← Complex.exp_int_mul]
  ring_nf

/-! ## Weight spaces of an abstract representation -/

section Weights

variable {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ))

lemma rho_mul (g h : G) (v : Fin d → ℂ) : ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]; rfl

lemma rho_one (v : Fin d → ℂ) : ρ 1 v = v := by rw [map_one]; rfl

lemma rho_inv_left (g : G) (v : Fin d → ℂ) : ρ g⁻¹ (ρ g v) = v := by
  rw [← rho_mul, inv_mul_cancel, rho_one]

lemma rho_inv_right (g : G) (v : Fin d → ℂ) : ρ g (ρ g⁻¹ v) = v := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

noncomputable def Vs (w : Fin 2 → ℤ) : Submodule ℂ (Fin d → ℂ) :=
  ⨅ t, Module.End.eigenspace (ρ (tor t)) (chi w t)

lemma mem_Vs {w : Fin 2 → ℤ} {v : Fin d → ℂ} : v ∈ Vs ρ w ↔ ∀ t, ρ (tor t) v = chi w t • v := by
  simp [Vs, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

lemma tw_iff {w : Fin 2 → ℤ} :
    IsTorusWeight ρ w ↔ ∃ v, v ≠ 0 ∧ ∀ t, ρ (tor t) v = chi w t • v := by
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, fun t => h t (tor t) (matrixOf_tor t)⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, fun t g hg => by rw [eq_tor hg]; exact h t⟩

variable (hc : ∀ v, Continuous fun g => ρ g v)
include hc

lemma orbit_bdd (v : Fin d → ℂ) : ∃ B, ∀ s, ‖ρ (tor s) v‖ ≤ B := by
  have hcont : Continuous (fun s : Fin 2 → Circle => ρ (tor s) v) := (hc v).comp continuous_tor
  obtain ⟨B, hB⟩ := (isCompact_univ.image hcont).isBounded.exists_norm_le
  exact ⟨B, fun s => hB _ ⟨s, trivial, rfl⟩⟩

lemma rho_tor_pow (t : Fin 2 → Circle) (k : ℕ) (v : Fin d → ℂ) :
    ((ρ (tor t)) ^ k) v = ρ (tor (t ^ k)) v := by
  induction k generalizing v with
  | zero => simp [tor_one, rho_one]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ← rho_mul, ← tor_mul, ← pow_succ]

lemma norm_eigen_one (t : Fin 2 → Circle) (μ : ℂ) (w : Fin d → ℂ) (hw0 : w ≠ 0)
    (hw : ρ (tor t) w = μ • w) : ‖μ‖ = 1 := by
  have hpow : ∀ k : ℕ, ρ (tor (t ^ k)) w = μ ^ k • w := by
    intro k
    rw [← rho_tor_pow ρ hc]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hw, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hw
    apply hw0
    rw [← rho_inv_left ρ (tor t) w, hw, map_zero]
  have hinv : ρ (tor t⁻¹) w = μ⁻¹ • w := by
    have h1 : ρ (tor t⁻¹) (ρ (tor t) w) = w := by
      rw [← rho_mul, ← tor_mul, inv_mul_cancel, tor_one, rho_one]
    rw [hw, map_smul] at h1
    calc ρ (tor t⁻¹) w = μ⁻¹ • (μ • ρ (tor t⁻¹) w) := by
          rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • w := by rw [h1]
  have hpow' : ∀ k : ℕ, ρ (tor ((t⁻¹) ^ k)) w = μ⁻¹ ^ k • w := by
    intro k
    rw [← rho_tor_pow ρ hc]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hinv, map_smul, ih, smul_smul, pow_succ, mul_comm]
  obtain ⟨B, hB⟩ := orbit_bdd ρ hc w
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hle : ‖μ‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / ‖w‖) hgt
    have := hB (t ^ k)
    rw [hpow, norm_smul, norm_pow] at this
    rw [div_lt_iff₀ hwpos] at hk
    linarith
  have hge : ‖μ⁻¹‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / ‖w‖) hgt
    have := hB ((t⁻¹) ^ k)
    rw [hpow', norm_smul, norm_pow] at this
    rw [div_lt_iff₀ hwpos] at hk
    linarith
  rw [norm_inv] at hge
  have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  have : 1 ≤ ‖μ‖ := by
    by_contra h; push Not at h
    have : 1 < ‖μ‖⁻¹ := one_lt_inv_iff₀.mpr ⟨hpos, h⟩
    linarith
  linarith

lemma semisimple_step (t : Fin 2 → Circle) (μ : ℂ) (u : Fin d → ℂ)
    (h2 : ρ (tor t) (ρ (tor t) u - μ • u) - μ • (ρ (tor t) u - μ • u) = 0) :
    ρ (tor t) u - μ • u = 0 := by
  set w := ρ (tor t) u - μ • u with hwdef
  by_contra hw0
  have hw : ρ (tor t) w = μ • w := sub_eq_zero.mp h2
  have hμ1 := norm_eigen_one ρ hc t μ w hw0 hw
  have hμ0 : μ ≠ 0 := by intro h; rw [h, norm_zero] at hμ1; exact zero_ne_one hμ1
  set w' := μ⁻¹ • w with hw'
  have hw'w : w = μ • w' := by rw [hw', smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have hfw' : ρ (tor t) w' = μ • w' := by rw [hw', map_smul, hw, smul_comm]
  have hfu : ρ (tor t) u = μ • u + w := by rw [hwdef]; abel
  have hformula : ∀ k : ℕ, ((ρ (tor t)) ^ k) u = μ ^ k • u + ((k : ℂ) * μ ^ k) • w' := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, map_smul, hfu, hfw', hw'w]
      simp only [smul_add, smul_smul]
      push_cast
      module
  obtain ⟨B, hB⟩ := orbit_bdd ρ hc u
  have hw'0 : w' ≠ 0 := by
    intro h; apply hw0; rw [hw'w, h, smul_zero]
  have hw'pos : 0 < ‖w'‖ := norm_pos_iff.mpr hw'0
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + ‖u‖) / ‖w'‖)
  have h1 := hB (t ^ k)
  rw [← rho_tor_pow ρ hc, hformula] at h1
  have h2 : ‖((k : ℂ) * μ ^ k) • w'‖ ≤ B + ‖u‖ := by
    have := norm_sub_le (μ ^ k • u + ((k : ℂ) * μ ^ k) • w') (μ ^ k • u)
    rw [add_sub_cancel_left] at this
    rw [norm_smul (μ ^ k) u, norm_pow, hμ1, one_pow, one_mul] at this
    linarith
  rw [norm_smul, norm_mul, norm_pow, hμ1, one_pow, mul_one, Complex.norm_natCast] at h2
  rw [div_lt_iff₀ hw'pos] at hk
  linarith

lemma maxGen_eigen (t : Fin 2 → Circle) (μ : ℂ) (v : Fin d → ℂ)
    (hv : v ∈ Module.End.maxGenEigenspace (ρ (tor t)) μ) : ρ (tor t) v = μ • v := by
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  have key : ∀ k : ℕ, ∀ v : Fin d → ℂ, ((ρ (tor t) - μ • (1 : Module.End ℂ (Fin d → ℂ))) ^ k) v = 0 →
      ρ (tor t) v - μ • v = 0 := by
    intro k
    induction k with
    | zero => intro v hv; simp at hv; simp [hv]
    | succ k ih =>
      intro v hv
      rw [pow_succ, Module.End.mul_apply] at hv
      have h := ih _ hv
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h
      exact semisimple_step ρ hc t μ v h
  exact sub_eq_zero.mp (key k v hk)

lemma char_of_eigen {χ : (Fin 2 → Circle) → ℂ} {v : Fin d → ℂ} (hv0 : v ≠ 0)
    (hv : ∀ t, ρ (tor t) v = χ t • v) : ∃ w, ∀ t, χ t = chi w t := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  have hχ : ∀ t, χ t = (ρ (tor t) v) j / v j := by
    intro t; rw [hv t]; simp [hj]
  have hχc : Continuous χ := by
    have : χ = fun t => (ρ (tor t) v) j / v j := funext hχ
    rw [this]
    exact (((continuous_apply j).comp ((hc v).comp continuous_tor)).div_const _)
  have hmul : ∀ s t, χ (s * t) = χ s * χ t := by
    intro s t
    have h1 : ρ (tor (s * t)) v = (χ s * χ t) • v := by
      rw [tor_mul, rho_mul, hv t, map_smul, hv s, smul_smul, mul_comm]
    rw [hv] at h1
    have := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hj this
  have h1 : χ 1 = 1 := by
    have h := hv 1
    rw [tor_one, rho_one] at h
    have := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : χ 1 * v j = 1 * v j := by rw [← this, one_mul]
    exact mul_right_cancel₀ hj this
  set e0 : Circle → (Fin 2 → Circle) := fun z => ![z, 1] with he0
  set e1 : Circle → (Fin 2 → Circle) := fun z => ![1, z] with he1
  have he0c : Continuous e0 := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_id
    · exact continuous_const
  have he1c : Continuous e1 := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_const
    · exact continuous_id
  have he0m : ∀ z w, e0 (z * w) = e0 z * e0 w := by
    intro z w; funext i; fin_cases i <;> simp [he0]
  have he1m : ∀ z w, e1 (z * w) = e1 z * e1 w := by
    intro z w; funext i; fin_cases i <;> simp [he1]
  have he01 : e0 1 = 1 := by funext i; fin_cases i <;> simp [he0]
  have he11 : e1 1 = 1 := by funext i; fin_cases i <;> simp [he1]
  obtain ⟨m0, hm0⟩ := circle_char (χ ∘ e0) (hχc.comp he0c)
    (fun z w => by simp only [Function.comp, he0m, hmul]) (by simp only [Function.comp, he01, h1])
  obtain ⟨m1, hm1⟩ := circle_char (χ ∘ e1) (hχc.comp he1c)
    (fun z w => by simp only [Function.comp, he1m, hmul]) (by simp only [Function.comp, he11, h1])
  refine ⟨![m0, m1], fun t => ?_⟩
  have ht : t = e0 (t 0) * e1 (t 1) := by
    funext i; fin_cases i <;> simp [he0, he1]
  rw [ht, hmul, chi_two]
  have a0 := hm0 (t 0)
  have a1 := hm1 (t 1)
  simp only [Function.comp] at a0 a1
  rw [a0, a1]
  simp [he0, he1]

end Weights


/-! ## Weyl symmetry, dominance and the weight decomposition -/

noncomputable def ns : G := su 0 1 (by simp)

lemma weyl0 (t : Fin 2 → Circle) : tor t * n0 = n0 * tor ![(t 0)⁻¹, t 1] := by
  apply ext_G
  simp only [matrixOf_mul, tor, n0, sp, matrixOf_mkG]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, circ_conj]

lemma weyl1 (t : Fin 2 → Circle) : tor t * n1 = n1 * tor ![t 0, (t 1)⁻¹] := by
  apply ext_G
  simp only [matrixOf_mul, tor, n1, sp, matrixOf_mkG]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, circ_conj]

lemma weyls (t : Fin 2 → Circle) : tor t * ns = ns * tor ![t 1, t 0] := by
  apply ext_G
  simp only [matrixOf_mul, tor, ns, sp, su, matrixOf_mkG]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, suM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, circ_conj]

lemma chi_neg0 (w : Fin 2 → ℤ) (t : Fin 2 → Circle) :
    chi w ![(t 0)⁻¹, t 1] = chi ![-w 0, w 1] t := by
  simp [chi_two, _root_.inv_zpow, _root_.zpow_neg]

lemma chi_neg1 (w : Fin 2 → ℤ) (t : Fin 2 → Circle) :
    chi w ![t 0, (t 1)⁻¹] = chi ![w 0, -w 1] t := by
  simp [chi_two, _root_.inv_zpow, _root_.zpow_neg]

lemma chi_swap (w : Fin 2 → ℤ) (t : Fin 2 → Circle) :
    chi w ![t 1, t 0] = chi ![w 1, w 0] t := by
  simp [chi_two, mul_comm]

def wS : Fin 4 → (Fin 2 → ℤ) := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

def Pa (a b z : ℂ) : ℂ := (z - a) * (z - b)

lemma Pa_left (a b : ℂ) : Pa a b a = 0 := by simp [Pa]
lemma Pa_right (a b : ℂ) : Pa a b b = 0 := by simp [Pa]
lemma Pa_ne {a b z : ℂ} (ha : z ≠ a) (hb : z ≠ b) : Pa a b z ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

lemma I_ne_one : Complex.I ≠ 1 := by intro h; have := congrArg Complex.im h; simp at this
lemma I_ne_negI : Complex.I ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this; norm_num at this
lemma one_ne_I : (1 : ℂ) ≠ Complex.I := fun h => I_ne_one h.symm
lemma one_ne_negI : (1 : ℂ) ≠ -Complex.I := by intro h; have := congrArg Complex.im h; simp at this
lemma negI_ne_one : -Complex.I ≠ 1 := fun h => one_ne_negI h.symm
lemma negI_ne_I : -Complex.I ≠ Complex.I := fun h => I_ne_negI h.symm

lemma chiS (ts : Fin 2 → Circle) :
    chi (wS 0) ts = (ts 0 : ℂ) ∧ chi (wS 1) ts = (ts 1 : ℂ) ∧
      chi (wS 2) ts = (ts 0 : ℂ)⁻¹ ∧ chi (wS 3) ts = (ts 1 : ℂ)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [chi_two, wS]

section Weights2

variable {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ))

lemma Vs_map (n : G) (tf : (Fin 2 → Circle) → (Fin 2 → Circle))
    (hn : ∀ t, tor t * n = n * tor (tf t)) {w w' : Fin 2 → ℤ}
    (hww : ∀ t, chi w (tf t) = chi w' t) {v : Fin d → ℂ} (hv : v ∈ Vs ρ w) :
    ρ n v ∈ Vs ρ w' := by
  rw [mem_Vs] at hv ⊢
  intro t
  rw [← rho_mul, hn, rho_mul, hv, map_smul, hww]

lemma tw_map (n : G) (tf : (Fin 2 → Circle) → (Fin 2 → Circle))
    (hn : ∀ t, tor t * n = n * tor (tf t)) {w w' : Fin 2 → ℤ}
    (hww : ∀ t, chi w (tf t) = chi w' t) (hw : IsTorusWeight ρ w) : IsTorusWeight ρ w' := by
  rw [tw_iff] at hw ⊢
  obtain ⟨v, hv0, hv⟩ := hw
  refine ⟨ρ n v, fun h => hv0 ?_, ?_⟩
  · rw [← rho_inv_left ρ n v, h, map_zero]
  · have : v ∈ Vs ρ w := (mem_Vs ρ).mpr hv
    exact (mem_Vs ρ).mp (Vs_map ρ n tf hn hww this)

lemma dom_eq {w : Fin 2 → ℤ}
    (h : ∃ coeff : Fin 2 → ℕ, (epsilon 0 : Fin 2 → ℤ) - w = ∑ i : Fin 2, coeff i • simpleRoot i) :
    ∃ c0 c1 : ℕ, w 0 = 1 - c0 ∧ w 1 = c0 - 2 * c1 := by
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_two, simpleRoot, epsilon] at h0 h1
  exact ⟨c 0, c 1, by omega, by omega⟩

variable (hc : ∀ v, Continuous fun g => ρ g v) (hhw : IsHighestWeight ρ (epsilon 0))
include hc hhw

lemma tw_mem {w : Fin 2 → ℤ} (hw : IsTorusWeight ρ w) : ∃ m, w = wS m := by
  have hw0 : IsTorusWeight ρ ![-w 0, w 1] := tw_map ρ n0 _ weyl0 (chi_neg0 w) hw
  have hw1 : IsTorusWeight ρ ![w 0, -w 1] := tw_map ρ n1 _ weyl1 (chi_neg1 w) hw
  have hw01 : IsTorusWeight ρ ![-w 0, -w 1] := by
    have := tw_map ρ n1 _ weyl1 (chi_neg1 _) hw0
    simpa using this
  obtain ⟨a0, a1, ha0, ha1⟩ := dom_eq (hhw.2 w hw)
  obtain ⟨b0, b1, hb0, hb1⟩ := dom_eq (hhw.2 _ hw0)
  obtain ⟨c0, c1, hc0, hc1⟩ := dom_eq (hhw.2 _ hw1)
  obtain ⟨d0, d1, hd0, hd1⟩ := dom_eq (hhw.2 _ hw01)
  simp at hb0 hb1 hc0 hc1 hd0 hd1
  have key : (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) ∨ (w 0 = -1 ∧ w 1 = 0) ∨
      (w 0 = 0 ∧ w 1 = -1) := by omega
  rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨0, by funext i; fin_cases i <;> simp [wS, h0, h1]⟩
  · exact ⟨1, by funext i; fin_cases i <;> simp [wS, h0, h1]⟩
  · exact ⟨2, by funext i; fin_cases i <;> simp [wS, h0, h1]⟩
  · exact ⟨3, by funext i; fin_cases i <;> simp [wS, h0, h1]⟩

lemma decomp : ⨆ m : Fin 4, Vs ρ (wS m) = ⊤ := by
  have hcomm : Pairwise fun s t : Fin 2 → Circle => Commute (ρ (tor s)) (ρ (tor t)) := by
    intro s t _
    show ρ (tor s) * ρ (tor t) = ρ (tor t) * ρ (tor s)
    rw [← map_mul, ← map_mul, tor_comm]
  have key := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun t => ρ (tor t)) hcomm (fun t => Module.End.iSup_maxGenEigenspace_eq_top _)
  rw [eq_top_iff, ← key]
  refine iSup_le (fun χ => ?_)
  by_cases hE : ∃ v ∈ ⨅ t, Module.End.maxGenEigenspace (ρ (tor t)) (χ t), v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := hE
    have hv' : ∀ t, ρ (tor t) v = χ t • v := fun t =>
      maxGen_eigen ρ hc t (χ t) v ((Submodule.mem_iInf _).mp hv t)
    obtain ⟨w, hw⟩ := char_of_eigen ρ hc hv0 hv'
    have htw : IsTorusWeight ρ w := (tw_iff ρ).mpr ⟨v, hv0, fun t => by rw [hv', hw]⟩
    obtain ⟨m, rfl⟩ := tw_mem ρ hc hhw htw
    intro x hx
    have hx' : x ∈ Vs ρ (wS m) := (mem_Vs ρ).mpr (fun t => by
      rw [maxGen_eigen ρ hc t (χ t) x ((Submodule.mem_iInf _).mp hx t), hw])
    exact Submodule.mem_iSup_of_mem m hx'
  · push Not at hE
    intro x hx
    rw [hE x hx]
    exact Submodule.zero_mem _

lemma decomp_vec (v : Fin d → ℂ) :
    ∃ c : Fin 4 → (Fin d → ℂ), (∀ m, c m ∈ Vs ρ (wS m)) ∧ v = ∑ m, c m := by
  have hv : v ∈ ⨆ m, Vs ρ (wS m) := by rw [decomp ρ hc hhw]; trivial
  refine Submodule.iSup_induction (fun m => Vs ρ (wS m))
    (motive := fun v => ∃ c : Fin 4 → (Fin d → ℂ), (∀ m, c m ∈ Vs ρ (wS m)) ∧ v = ∑ m, c m)
    hv ?_ ?_ ?_
  · intro m x hx
    refine ⟨fun m' => if m' = m then x else 0, fun m' => ?_, ?_⟩
    · show (if m' = m then x else 0) ∈ Vs ρ (wS m')
      split_ifs with h
      · subst h; exact hx
      · exact Submodule.zero_mem _
    · simp
  · exact ⟨0, fun m => Submodule.zero_mem _, by simp⟩
  · rintro x y ⟨c, hc1, rfl⟩ ⟨c', hc1', rfl⟩
    exact ⟨c + c', fun m => Submodule.add_mem _ (hc1 m) (hc1' m), by
      simp [Finset.sum_add_distrib]⟩

/-- Polynomial filter: a quadratic polynomial in one torus operator acts on each weight component
by a scalar. -/
lemma filt (ts : Fin 2 → Circle) (lam : ℂ) (u : Fin d → ℂ) (hu : ρ (tor ts) u = lam • u)
    (a b : ℂ) :
    ∃ c : Fin 4 → (Fin d → ℂ), (∀ m, c m ∈ Vs ρ (wS m)) ∧ u = ∑ m, c m ∧
      Pa a b lam • u = ∑ m, Pa a b (chi (wS m) ts) • c m := by
  obtain ⟨c, hcm, hsum⟩ := decomp_vec ρ hc hhw u
  refine ⟨c, hcm, hsum, ?_⟩
  set M := ρ (tor ts)
  have hQ : ∀ y : Fin d → ℂ, ∀ μ : ℂ, M y = μ • y →
      M (M y) - (a + b) • M y + (a * b) • y = Pa a b μ • y := by
    intro y μ hy
    rw [hy, map_smul, hy, smul_smul, Pa]
    module
  have h1 := hQ u lam hu
  rw [← h1]
  have h2 : ∀ m, M (M (c m)) - (a + b) • M (c m) + (a * b) • c m = Pa a b (chi (wS m) ts) • c m :=
    fun m => hQ (c m) _ (((mem_Vs ρ).mp (hcm m)) ts)
  simp_rw [← h2]
  rw [hsum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- First-circle weight 1 forces weight e1. -/
lemma filtE0 (u : Fin d → ℂ) (hu : ∀ z : Circle, ρ (tor ![z, 1]) u = (z : ℂ) • u) :
    u ∈ Vs ρ (wS 0) := by
  obtain ⟨c, hcm, hsum, hP⟩ := filt ρ hc hhw ![cI, 1] Complex.I u (by rw [hu, cI_coe]) 1 (-Complex.I)
  obtain ⟨h0, h1, h2, h3⟩ := chiS ![cI, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cI_coe, Circle.coe_one, inv_one,
    Complex.inv_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, Pa_left, Pa_right] at hP
  simp only [zero_smul, add_zero, zero_add] at hP
  rw [smul_right_injective _ (Pa_ne I_ne_one I_ne_negI) hP]
  exact hcm 0

/-- Second-circle weight 1 forces weight e2. -/
lemma filtE1 (u : Fin d → ℂ) (hu : ∀ z : Circle, ρ (tor ![1, z]) u = (z : ℂ) • u) :
    u ∈ Vs ρ (wS 1) := by
  obtain ⟨c, hcm, hsum, hP⟩ := filt ρ hc hhw ![1, cI] Complex.I u (by rw [hu, cI_coe]) 1 (-Complex.I)
  obtain ⟨h0, h1, h2, h3⟩ := chiS ![1, cI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cI_coe, Circle.coe_one, inv_one,
    Complex.inv_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, Pa_left, Pa_right] at hP
  simp only [zero_smul, add_zero, zero_add] at hP
  rw [smul_right_injective _ (Pa_ne I_ne_one I_ne_negI) hP]
  exact hcm 1

/-- Second-circle weight -1 forces weight -e2. -/
lemma filtEm1 (u : Fin d → ℂ) (hu : ∀ z : Circle, ρ (tor ![1, z]) u = (z : ℂ)⁻¹ • u) :
    u ∈ Vs ρ (wS 3) := by
  obtain ⟨c, hcm, hsum, hP⟩ :=
    filt ρ hc hhw ![1, cI] (-Complex.I) u (by rw [hu, cI_coe, Complex.inv_I]) 1 Complex.I
  obtain ⟨h0, h1, h2, h3⟩ := chiS ![1, cI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cI_coe, Circle.coe_one, inv_one,
    Complex.inv_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, Pa_left, Pa_right] at hP
  simp only [zero_smul, add_zero, zero_add] at hP
  rw [smul_right_injective _ (Pa_ne negI_ne_one negI_ne_I) hP]
  exact hcm 3

/-- Second-circle weight 0 forces weights +-e1. -/
lemma filtZ1 (u : Fin d → ℂ) (hu : ∀ z : Circle, ρ (tor ![1, z]) u = u) :
    ∃ c0 c2, c0 ∈ Vs ρ (wS 0) ∧ c2 ∈ Vs ρ (wS 2) ∧ u = c0 + c2 := by
  obtain ⟨c, hcm, hsum, hP⟩ :=
    filt ρ hc hhw ![1, cI] 1 u (by rw [hu, one_smul]) Complex.I (-Complex.I)
  obtain ⟨h0, h1, h2, h3⟩ := chiS ![1, cI]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cI_coe, Circle.coe_one, inv_one,
    Complex.inv_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, Pa_left, Pa_right] at hP
  simp only [zero_smul, add_zero, zero_add] at hP
  rw [← smul_add] at hP
  exact ⟨c 0, c 2, hcm 0, hcm 2, smul_right_injective _ (Pa_ne one_ne_I one_ne_negI) hP⟩

/-- First-circle weight 0 forces weights +-e2. -/
lemma filtZ0 (u : Fin d → ℂ) (hu : ∀ z : Circle, ρ (tor ![z, 1]) u = u) :
    ∃ c1 c3, c1 ∈ Vs ρ (wS 1) ∧ c3 ∈ Vs ρ (wS 3) ∧ u = c1 + c3 := by
  obtain ⟨c, hcm, hsum, hP⟩ :=
    filt ρ hc hhw ![cI, 1] 1 u (by rw [hu, one_smul]) Complex.I (-Complex.I)
  obtain ⟨h0, h1, h2, h3⟩ := chiS ![cI, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cI_coe, Circle.coe_one, inv_one,
    Complex.inv_I] at h0 h1 h2 h3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, Pa_left, Pa_right] at hP
  simp only [zero_smul, add_zero, zero_add] at hP
  rw [← smul_add] at hP
  exact ⟨c 1, c 3, hcm 1, hcm 3, smul_right_injective _ (Pa_ne one_ne_I one_ne_negI) hP⟩

end Weights2


/-! ## SU(2) subgroups and the action on a weight vector -/

abbrev SU2 := {p : ℂ × ℂ // p.1 * conj p.1 + p.2 * conj p.2 = 1}

lemma su2_mul_ok (p q : SU2) :
    (p.1.1 * q.1.1 - conj p.1.2 * q.1.2) * conj (p.1.1 * q.1.1 - conj p.1.2 * q.1.2) +
      (p.1.2 * q.1.1 + conj p.1.1 * q.1.2) * conj (p.1.2 * q.1.1 + conj p.1.1 * q.1.2) = 1 := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨⟨a', b'⟩, hq⟩ := q
  simp only [map_sub, map_mul, map_add, Complex.conj_conj] at hp hq ⊢
  linear_combination (a' * conj a' + b' * conj b') * hp + hq

def smul2 (p q : SU2) : SU2 :=
  ⟨(p.1.1 * q.1.1 - conj p.1.2 * q.1.2, p.1.2 * q.1.1 + conj p.1.1 * q.1.2), su2_mul_ok p q⟩

noncomputable def dS (z : Circle) : SU2 := ⟨((z : ℂ), 0), by simpa using circ_norm z⟩

noncomputable def rS (β : ℝ) : SU2 := ⟨(((Real.cos β : ℝ) : ℂ), ((Real.sin β : ℝ) : ℂ)), by
  simp only [Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [show Real.cos β * Real.cos β + Real.sin β * Real.sin β = 1 by
    nlinarith [Real.cos_sq_add_sin_sq β]]
  simp⟩

noncomputable def kS : SU2 := ⟨((1 - Complex.I) / 2, (-1 - Complex.I) / 2), by
  apply Complex.ext <;> simp [map_div₀, map_ofNat] <;> norm_num⟩

def nS : SU2 := ⟨(0, 1), by simp⟩

lemma nS_eq : nS = rS (Real.pi / 2) := by
  apply Subtype.ext
  simp [nS, rS, Real.cos_pi_div_two, Real.sin_pi_div_two]

lemma coe_cexp (β : ℝ) :
    ((Circle.exp β : Circle) : ℂ) = ((Real.cos β : ℝ) : ℂ) + ((Real.sin β : ℝ) : ℂ) * Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma krot (β : ℝ) : smul2 kS (dS (Circle.exp β)) = smul2 (rS β) kS := by
  apply Subtype.ext
  simp only [smul2, kS, dS, rS, coe_cexp, Complex.conj_ofReal, map_zero, map_div₀, map_sub,
    map_neg, map_one, map_ofNat, Complex.conj_I, zero_mul, sub_zero, mul_zero, add_zero]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma dnS (z : Circle) : smul2 (dS z) nS = smul2 nS (dS z⁻¹) := by
  apply Subtype.ext
  simp [smul2, dS, nS, circ_conj]

lemma euler (p : SU2) : ∃ (l m : Circle) (β : ℝ), p = smul2 (smul2 (dS l) (rS β)) (dS m) := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  have hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    dsimp only at hp
    have h := congrArg Complex.re hp
    simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    linarith
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  refine ⟨Circle.exp ((Complex.arg a - Complex.arg b) / 2),
    Circle.exp ((Complex.arg a + Complex.arg b) / 2), Real.arccos ‖a‖, ?_⟩
  have hcos : Real.cos (Real.arccos ‖a‖) = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) ha1
  have hsin : Real.sin (Real.arccos ‖a‖) = ‖b‖ := by
    rw [Real.sin_arccos]
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg b)
  set l := Circle.exp ((Complex.arg a - Complex.arg b) / 2) with hl
  set m := Circle.exp ((Complex.arg a + Complex.arg b) / 2) with hm
  have hlm : (l : ℂ) * (m : ℂ) = Complex.exp (Complex.arg a * Complex.I) := by
    rw [hl, hm, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hclm : conj (l : ℂ) * (m : ℂ) = Complex.exp (Complex.arg b * Complex.I) := by
    rw [circ_conj, hl, hm, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  apply Subtype.ext
  simp only [smul2, dS, rS, map_zero, zero_mul, sub_zero, mul_zero, add_zero, zero_add, hcos, hsin]
  refine Prod.ext ?_ ?_
  · simp only
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [← hlm]; ring
  · simp only
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
    rw [← hclm]; ring

noncomputable def φs (p : SU2) : G := su p.1.1 p.1.2 p.2
noncomputable def φ0 (p : SU2) : G := sp p.1.1 p.1.2 1 0 p.2 (by simp)
noncomputable def φ1 (p : SU2) : G := sp 1 0 p.1.1 p.1.2 (by simp) p.2

lemma φs_mul (p q : SU2) : φs (smul2 p q) = φs p * φs q := by
  apply ext_G
  simp only [matrixOf_mul, φs, su, matrixOf_mkG, smul2]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [suM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma φ0_mul (p q : SU2) : φ0 (smul2 p q) = φ0 p * φ0 q := by
  apply ext_G
  simp only [matrixOf_mul, φ0, sp, matrixOf_mkG, smul2]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma φ1_mul (p q : SU2) : φ1 (smul2 p q) = φ1 p * φ1 q := by
  apply ext_G
  simp only [matrixOf_mul, φ1, sp, matrixOf_mkG, smul2]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma φs_d (z : Circle) : φs (dS z) = tor ![z, z⁻¹] := by
  apply ext_G
  simp only [φs, su, tor, sp, matrixOf_mkG, dS]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [suM, spM, circ_conj]

lemma φ0_d (z : Circle) : φ0 (dS z) = tor ![z, 1] := by
  apply ext_G
  simp only [φ0, tor, sp, matrixOf_mkG, dS]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [spM]

lemma φ1_d (z : Circle) : φ1 (dS z) = tor ![1, z] := by
  apply ext_G
  simp only [φ1, tor, sp, matrixOf_mkG, dS]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [spM]

lemma φ1_comm (p : SU2) (z : Circle) : φ1 p * tor ![z, 1] = tor ![z, 1] * φ1 p := by
  apply ext_G
  simp only [matrixOf_mul, φ1, tor, sp, matrixOf_mkG]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma φ0_comm (p : SU2) (z : Circle) : φ0 p * tor ![1, z] = tor ![1, z] * φ0 p := by
  apply ext_G
  simp only [matrixOf_mul, φ0, tor, sp, matrixOf_mkG]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [spM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

section SU2act

variable {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (φ : SU2 → G)
  (hφ : ∀ p q, φ (smul2 p q) = φ p * φ q) (T : Circle → (Fin 2 → Circle))
  (hT : ∀ z, φ (dS z) = tor (T z))
include hφ hT

lemma rot_conj (β : ℝ) : φ (rS β) = φ kS * tor (T (Circle.exp β)) * (φ kS)⁻¹ := by
  have h := congrArg φ (krot β)
  rw [hφ, hφ, hT] at h
  rw [h, mul_inv_cancel_right]

lemma su2_act (x zp zm : Fin d → ℂ) (hx : ∀ z, ρ (tor (T z)) x = (z : ℂ) • x)
    (hz : ρ (φ kS)⁻¹ x = zp + zm) (hzp : ∀ z, ρ (tor (T z)) zp = (z : ℂ) • zp)
    (hzm : ∀ z, ρ (tor (T z)) zm = (z : ℂ)⁻¹ • zm) (p : SU2) :
    ρ (φ p) x = p.1.1 • x + p.1.2 • ρ (φ nS) x := by
  have hx' : x = ρ (φ kS) (zp + zm) := by rw [← hz, rho_inv_right]
  set J := Complex.I • ρ (φ kS) (zp - zm) with hJ
  have key : ∀ β : ℝ, ρ (φ (rS β)) x = ((Real.cos β : ℝ) : ℂ) • x + ((Real.sin β : ℝ) : ℂ) • J := by
    intro β
    rw [rot_conj φ hφ T hT, rho_mul, rho_mul, hz, map_add, hzp, hzm, hx', hJ]
    have he := coe_cexp β
    have he' : ((Circle.exp β : Circle) : ℂ)⁻¹ = ((Real.cos β : ℝ) : ℂ) - ((Real.sin β : ℝ) : ℂ) * Complex.I := by
      rw [← circ_conj, he, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [he', he]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    module
  have hn : ρ (φ nS) x = J := by
    rw [nS_eq, key]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  obtain ⟨l, m, β, rfl⟩ := euler p
  have hdn : ρ (tor (T l)) (ρ (φ nS) x) = (l : ℂ)⁻¹ • ρ (φ nS) x := by
    have h := congrArg φ (dnS l)
    rw [hφ, hφ, hT, hT] at h
    rw [← rho_mul, h, rho_mul, hx, map_smul, Circle.coe_inv]
  rw [hφ, hφ, hT, hT, rho_mul, rho_mul, hx, map_smul, key, ← hn]
  rw [map_smul, map_add, map_smul, map_smul, hx, hdn]
  simp only [smul2, dS, rS, map_zero, zero_mul, sub_zero, mul_zero, add_zero, zero_add, circ_conj,
    smul_add, smul_smul]
  module

lemma su2_triv (x : Fin d → ℂ) (hx : ∀ z, ρ (tor (T z)) x = x)
    (hz : ∀ z, ρ (tor (T z)) (ρ (φ kS)⁻¹ x) = ρ (φ kS)⁻¹ x) (p : SU2) : ρ (φ p) x = x := by
  have key : ∀ β : ℝ, ρ (φ (rS β)) x = x := by
    intro β
    rw [rot_conj φ hφ T hT, rho_mul, rho_mul, hz, rho_inv_right]
  obtain ⟨l, m, β, rfl⟩ := euler p
  rw [hφ, hφ, hT, hT, rho_mul, rho_mul, hx, key, hx]

end SU2act


/-! ## The standard representation inside an irreducible of highest weight e1 -/

lemma comm_rho_inv {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (g h : G) (hgh : g * h = h * g)
    (v : Fin d → ℂ) : ρ h (ρ g⁻¹ v) = ρ g⁻¹ (ρ h v) := by
  have : g⁻¹ * h = h * g⁻¹ := (Commute.inv_left hgh)
  rw [← rho_mul, ← rho_mul, this]

lemma SJ (g : G) : matrixOf g * JJ = JJ * (matrixOf g).map (starRingEnd ℂ) := by
  have h : (star (matrixOf g))ᵀ = (matrixOf g).map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.star_apply]
  have hT1 : (matrixOf g)ᵀ * (matrixOf g).map (starRingEnd ℂ) = 1 := by
    rw [← h, ← transpose_mul, mem_unit, transpose_one]
  calc matrixOf g * JJ = matrixOf g * JJ * ((matrixOf g)ᵀ * (matrixOf g).map (starRingEnd ℂ)) := by
        rw [hT1, Matrix.mul_one]
    _ = (matrixOf g * JJ * (matrixOf g)ᵀ) * (matrixOf g).map (starRingEnd ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = JJ * (matrixOf g).map (starRingEnd ℂ) := by rw [mem_symp]

lemma stab (s : G) (hs : ∀ i, matrixOf s i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0) :
    ∃ p : SU2, s = φ1 p := by
  set S := matrixOf s with hSdef
  have hu := mem_unit s
  have hJ := SJ s
  rw [← hSdef] at hu hJ
  have r0 : ∀ j, S (Sum.inl 0) j = if j = Sum.inl 0 then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hu (Sum.inl 0)) j
    simp [Matrix.mul_apply, Matrix.star_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hs,
      Matrix.one_apply] at h
    rw [h]; exact if_congr eq_comm rfl rfl
  have cf : ∀ i, S i (Sum.inr 0) = if i = Sum.inr 0 then 1 else 0 := by
    intro i
    have h := congrFun (congrFun hJ i) (Sum.inl 0)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hs, JJ, Matrix.J] at h
    rw [h]
    rcases i with i | i <;> fin_cases i <;> simp
  have rf : ∀ j, S (Sum.inr 0) j = if j = Sum.inr 0 then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hu (Sum.inr 0)) j
    simp [Matrix.mul_apply, Matrix.star_apply, Fintype.sum_sum_type, Fin.sum_univ_two, cf,
      Matrix.one_apply] at h
    rw [h]; exact if_congr eq_comm rfl rfl
  have e13 : S (Sum.inl 1) (Sum.inr 1) = -conj (S (Sum.inr 1) (Sum.inl 1)) := by
    have h := congrFun (congrFun hJ (Sum.inl 1)) (Sum.inl 1)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, JJ, Matrix.J] at h
    exact h
  have e33 : S (Sum.inr 1) (Sum.inr 1) = conj (S (Sum.inl 1) (Sum.inl 1)) := by
    have h := congrFun (congrFun hJ (Sum.inr 1)) (Sum.inl 1)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, JJ, Matrix.J] at h
    exact h
  have hnorm : S (Sum.inl 1) (Sum.inl 1) * conj (S (Sum.inl 1) (Sum.inl 1)) +
      S (Sum.inr 1) (Sum.inl 1) * conj (S (Sum.inr 1) (Sum.inl 1)) = 1 := by
    have h := congrFun (congrFun hu (Sum.inl 1)) (Sum.inl 1)
    simp [Matrix.mul_apply, Matrix.star_apply, Fintype.sum_sum_type, Fin.sum_univ_two, r0, rf,
      Matrix.one_apply] at h
    linear_combination h
  refine ⟨⟨(S (Sum.inl 1) (Sum.inl 1), S (Sum.inr 1) (Sum.inl 1)), hnorm⟩, ext_G ?_⟩
  rw [← hSdef]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [φ1, sp, spM, r0, cf, rf, hs, e13, e33]

def col (g : G) : ι → ℂ := fun i => matrixOf g i (Sum.inl 0)

lemma col_apply (g : G) (i : ι) : col g i = matrixOf g i (Sum.inl 0) := rfl

lemma col_mul (g h : G) : col (g * h) = matrixOf g *ᵥ col h := by
  funext i; simp [col, matrixOf_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma phase (u v : ℂ) : ∃ p : SU2,
    ((Real.sqrt (Complex.normSq u + Complex.normSq v) : ℝ) : ℂ) * p.1.1 = u ∧
    ((Real.sqrt (Complex.normSq u + Complex.normSq v) : ℝ) : ℂ) * p.1.2 = v := by
  set r := Real.sqrt (Complex.normSq u + Complex.normSq v) with hr
  have hnn : 0 ≤ Complex.normSq u + Complex.normSq v :=
    add_nonneg (Complex.normSq_nonneg u) (Complex.normSq_nonneg v)
  by_cases h0 : r = 0
  · have hs : Complex.normSq u + Complex.normSq v = 0 := by
      rw [hr, Real.sqrt_eq_zero hnn] at h0; exact h0
    have hu : Complex.normSq u = 0 := by
      linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v]
    have hv : Complex.normSq v = 0 := by
      linarith [Complex.normSq_nonneg u, Complex.normSq_nonneg v]
    rw [Complex.normSq_eq_zero] at hu hv
    exact ⟨⟨(1, 0), by simp⟩, by simp [h0, hu], by simp [h0, hv]⟩
  · have hr2 : (r : ℂ) ^ 2 = (Complex.normSq u : ℂ) + (Complex.normSq v : ℂ) := by
      rw [← Complex.ofReal_pow, hr, Real.sq_sqrt hnn]; push_cast; ring
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast h0
    refine ⟨⟨(u / r, v / r), ?_⟩, ?_, ?_⟩
    · simp only [map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, Complex.mul_conj, Complex.mul_conj,
        ← sq, hr2]
      exact div_self (by rw [← hr2]; exact pow_ne_zero 2 hrc)
    · simp only; field_simp
    · simp only; field_simp

lemma unit_of_ne (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∑ i, ((r : ℂ)⁻¹ * v i) * conj ((r : ℂ)⁻¹ * v i) = 1 := by
  set s := ∑ i, Complex.normSq (v i) with hs
  have hpos : 0 < s := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j))
      (Finset.mem_univ i))
  refine ⟨Real.sqrt s, Real.sqrt_pos.mpr hpos, ?_⟩
  have hr : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have h2 : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  have : ∀ i, ((Real.sqrt s : ℝ) : ℂ)⁻¹ * v i * (((Real.sqrt s : ℝ) : ℂ)⁻¹ * conj (v i)) =
      (Complex.normSq (v i) : ℂ) / (s : ℂ) := by
    intro i; rw [← h2, ← Complex.mul_conj]; field_simp
  simp_rw [this]
  rw [← Finset.sum_div, ← Complex.ofReal_sum, ← hs, div_self]
  exact_mod_cast hpos.ne'

section Main

variable {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (hc : ∀ v, Continuous fun g => ρ g v)
  (hhw : IsHighestWeight ρ (epsilon 0)) (x : Fin d → ℂ) (hx : x ∈ Vs ρ (wS 0))

noncomputable def Phi (v : ι → ℂ) : Fin d → ℂ :=
  v (Sum.inl 0) • x + v (Sum.inl 1) • ρ (φs nS) x + v (Sum.inr 0) • ρ (φ0 nS) x +
    v (Sum.inr 1) • ρ (φ1 nS) (ρ (φs nS) x)

noncomputable def PhiL : (ι → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun := Phi ρ x
  map_add' u v := by simp only [Phi, Pi.add_apply, add_smul]; abel
  map_smul' r v := by simp only [Phi, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

include hc hhw hx

lemma y1_mem : ρ (φs nS) x ∈ Vs ρ (wS 1) :=
  Vs_map ρ (φs nS) (fun t => ![t 1, t 0]) (fun t => weyls t) (fun t => by simp [chi_two, wS]) hx

lemma x2_mem : ρ (φ0 nS) x ∈ Vs ρ (wS 2) :=
  Vs_map ρ (φ0 nS) (fun t => ![(t 0)⁻¹, t 1]) (fun t => weyl0 t)
    (fun t => by simp [chi_two, wS, _root_.inv_zpow, _root_.zpow_neg]) hx

lemma y3_mem : ρ (φ1 nS) (ρ (φs nS) x) ∈ Vs ρ (wS 3) :=
  Vs_map ρ (φ1 nS) (fun t => ![t 0, (t 1)⁻¹]) (fun t => weyl1 t)
    (fun t => by simp [chi_two, wS, _root_.inv_zpow, _root_.zpow_neg]) (y1_mem ρ hc hhw x hx)

lemma f1 (p : SU2) : ρ (φs p) x = p.1.1 • x + p.1.2 • ρ (φs nS) x := by
  obtain ⟨c, hcm, hsum⟩ := decomp_vec ρ hc hhw (ρ (φs kS)⁻¹ x)
  refine su2_act ρ φs φs_mul (fun z => ![z, z⁻¹]) φs_d x (c 0 + c 3) (c 1 + c 2) ?_ ?_ ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hx]; simp [chi_two, wS]
  · rw [hsum, Fin.sum_univ_four]; abel
  · intro z
    rw [map_add, (mem_Vs ρ).mp (hcm 0), (mem_Vs ρ).mp (hcm 3)]
    simp [chi_two, wS, smul_add]
  · intro z
    rw [map_add, (mem_Vs ρ).mp (hcm 1), (mem_Vs ρ).mp (hcm 2)]
    simp [chi_two, wS, smul_add]

lemma f2 (p : SU2) : ρ (φ1 p) x = x := by
  refine su2_triv ρ φ1 φ1_mul (fun z => ![1, z]) φ1_d x ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hx]; simp [chi_two, wS]
  · have hz : ρ (φ1 kS)⁻¹ x ∈ Vs ρ (wS 0) := by
      apply filtE0 ρ hc hhw
      intro μ
      rw [comm_rho_inv ρ _ _ (φ1_comm kS μ), (mem_Vs ρ).mp hx, map_smul]
      simp [chi_two, wS]
    intro z; rw [(mem_Vs ρ).mp hz]; simp [chi_two, wS]

lemma f3 (p : SU2) : ρ (φ1 p) (ρ (φs nS) x) =
    p.1.1 • ρ (φs nS) x + p.1.2 • ρ (φ1 nS) (ρ (φs nS) x) := by
  have hy := y1_mem ρ hc hhw x hx
  obtain ⟨c1, c3, hc1, hc3, hsum⟩ := filtZ0 ρ hc hhw (ρ (φ1 kS)⁻¹ (ρ (φs nS) x)) (by
    intro μ
    rw [comm_rho_inv ρ _ _ (φ1_comm kS μ), (mem_Vs ρ).mp hy, map_smul]
    simp [chi_two, wS])
  refine su2_act ρ φ1 φ1_mul (fun z => ![1, z]) φ1_d _ c1 c3 ?_ hsum ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hy]; simp [chi_two, wS]
  · intro z; rw [(mem_Vs ρ).mp hc1]; simp [chi_two, wS]
  · intro z; rw [(mem_Vs ρ).mp hc3]; simp [chi_two, wS]

lemma f4 (p : SU2) : ρ (φ0 p) x = p.1.1 • x + p.1.2 • ρ (φ0 nS) x := by
  obtain ⟨c0, c2, hc0, hc2, hsum⟩ := filtZ1 ρ hc hhw (ρ (φ0 kS)⁻¹ x) (by
    intro μ
    rw [comm_rho_inv ρ _ _ (φ0_comm kS μ), (mem_Vs ρ).mp hx, map_smul]
    simp [chi_two, wS])
  refine su2_act ρ φ0 φ0_mul (fun z => ![z, 1]) φ0_d x c0 c2 ?_ hsum ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hx]; simp [chi_two, wS]
  · intro z; rw [(mem_Vs ρ).mp hc0]; simp [chi_two, wS]
  · intro z; rw [(mem_Vs ρ).mp hc2]; simp [chi_two, wS]

lemma f5 (p : SU2) : ρ (φ0 p) (ρ (φs nS) x) = ρ (φs nS) x := by
  have hy := y1_mem ρ hc hhw x hx
  refine su2_triv ρ φ0 φ0_mul (fun z => ![z, 1]) φ0_d _ ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hy]; simp [chi_two, wS]
  · have hz : ρ (φ0 kS)⁻¹ (ρ (φs nS) x) ∈ Vs ρ (wS 1) := by
      apply filtE1 ρ hc hhw
      intro μ
      rw [comm_rho_inv ρ _ _ (φ0_comm kS μ), (mem_Vs ρ).mp hy, map_smul]
      simp [chi_two, wS]
    intro z; rw [(mem_Vs ρ).mp hz]; simp [chi_two, wS]

lemma f6 (p : SU2) : ρ (φ0 p) (ρ (φ1 nS) (ρ (φs nS) x)) = ρ (φ1 nS) (ρ (φs nS) x) := by
  have hy := y3_mem ρ hc hhw x hx
  refine su2_triv ρ φ0 φ0_mul (fun z => ![z, 1]) φ0_d _ ?_ ?_ p
  · intro z; rw [(mem_Vs ρ).mp hy]; simp [chi_two, wS]
  · have hz : ρ (φ0 kS)⁻¹ (ρ (φ1 nS) (ρ (φs nS) x)) ∈ Vs ρ (wS 3) := by
      apply filtEm1 ρ hc hhw
      intro μ
      rw [comm_rho_inv ρ _ _ (φ0_comm kS μ), (mem_Vs ρ).mp hy, map_smul]
      simp [chi_two, wS]
    intro z; rw [(mem_Vs ρ).mp hz]; simp [chi_two, wS]

lemma exists_gc (c : ι → ℂ) (hcu : ∑ i, c i * conj (c i) = 1) :
    ∃ g : G, (∀ i, matrixOf g i (Sum.inl 0) = c i) ∧ ρ g x = Phi ρ x c := by
  set a := Real.sqrt (Complex.normSq (c (Sum.inl 0)) + Complex.normSq (c (Sum.inr 0))) with ha
  set b := Real.sqrt (Complex.normSq (c (Sum.inl 1)) + Complex.normSq (c (Sum.inr 1))) with hb
  have hsum : Complex.normSq (c (Sum.inl 0)) + Complex.normSq (c (Sum.inl 1)) +
      Complex.normSq (c (Sum.inr 0)) + Complex.normSq (c (Sum.inr 1)) = 1 := by
    have h := congrArg Complex.re hcu
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, Complex.mul_conj] at h
    linarith
  have hab : a * a + b * b = 1 := by
    rw [ha, hb, Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
      Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    linarith
  obtain ⟨pS, hpS1, hpS2⟩ : ∃ pS : SU2, pS.1.1 = (a : ℂ) ∧ pS.1.2 = (b : ℂ) :=
    ⟨⟨((a : ℂ), (b : ℂ)), by
      simp only [Complex.conj_ofReal]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, hab]; simp⟩, rfl, rfl⟩
  obtain ⟨p0, h00, h02⟩ := phase (c (Sum.inl 0)) (c (Sum.inr 0))
  obtain ⟨p1, h11, h13⟩ := phase (c (Sum.inl 1)) (c (Sum.inr 1))
  rw [← ha] at h00 h02
  rw [← hb] at h11 h13
  refine ⟨φ0 p0 * φ1 p1 * φs pS, ?_, ?_⟩
  · intro i
    simp only [matrixOf_mul, φ0, φ1, φs, sp, su, matrixOf_mkG]
    rcases i with i | i <;> fin_cases i <;>
      simp [spM, suM, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, hpS1, hpS2] <;>
      first | linear_combination h00 | linear_combination h02 | linear_combination h11 | linear_combination h13
  · rw [rho_mul, rho_mul, f1 ρ hc hhw x hx pS]
    simp only [map_add, map_smul]
    rw [f2 ρ hc hhw x hx p1, f3 ρ hc hhw x hx p1]
    simp only [map_add, map_smul]
    rw [f4 ρ hc hhw x hx p0, f5 ρ hc hhw x hx p0, f6 ρ hc hhw x hx p0, hpS1, hpS2]
    simp only [Phi]
    rw [← h00, ← h02, ← h11, ← h13]
    simp only [smul_add, smul_smul]
    module

lemma orbit (g : G) : ρ g x = Phi ρ x (col g) := by
  set c : ι → ℂ := col g with hcdef
  have hcu : ∑ i, c i * conj (c i) = 1 := by
    have h := congrFun (congrFun (mem_unit g) (Sum.inl 0)) (Sum.inl 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hcdef, col_apply, mul_comm]
  obtain ⟨gc, hcol, hρ⟩ := exists_gc ρ hc hhw x hx c hcu
  have hs : ∀ i, matrixOf (gc⁻¹ * g) i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0 := by
    intro i
    have h1 : matrixOf (gc⁻¹ * g) i (Sum.inl 0) = (star (matrixOf gc) * matrixOf gc) i (Sum.inl 0) := by
      rw [matrixOf_mul, matrixOf_inv, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hcol k, hcdef, col_apply]
    rw [h1, mem_unit, Matrix.one_apply]
  obtain ⟨p, hp⟩ := stab (gc⁻¹ * g) hs
  have hg : g = gc * (gc⁻¹ * g) := by rw [mul_inv_cancel_left]
  rw [hg, rho_mul, hp, f2 ρ hc hhw x hx, hρ]

lemma equivar (g : G) (v : ι → ℂ) : Phi ρ x (matrixOf g *ᵥ v) = ρ g (Phi ρ x v) := by
  by_cases hv : v = 0
  · subst hv; simp [Phi]
  obtain ⟨r, hr, hu⟩ := unit_of_ne v hv
  set c : ι → ℂ := fun i => (r : ℂ)⁻¹ * v i with hcdef
  obtain ⟨gc, hcol, hρ⟩ := exists_gc ρ hc hhw x hx c hu
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hvc : v = (r : ℂ) • col gc := by
    funext i; simp [col_apply, hcol, hcdef, ← mul_assoc, mul_inv_cancel₀ hrc]
  have h1 := orbit ρ hc hhw x hx (g * gc)
  rw [col_mul] at h1
  have hlin : ∀ (w : ι → ℂ) (t : ℂ), Phi ρ x (t • w) = t • Phi ρ x w := fun w t =>
    (PhiL ρ x).map_smul t w
  have hcolc : col gc = c := funext hcol
  rw [hvc, Matrix.mulVec_smul, hlin, hlin, ← h1, rho_mul, hcolc, ← hρ, map_smul]

lemma inj (v : ι → ℂ) (h : Phi ρ x v = 0) (hx0 : x ≠ 0) : v = 0 := by
  by_contra hv
  obtain ⟨r, hr, hu⟩ := unit_of_ne v hv
  obtain ⟨gc, hcol, hρ⟩ := exists_gc ρ hc hhw x hx _ hu
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcolv : col gc = (r : ℂ)⁻¹ • v := by
    funext i; simp [col_apply, hcol]
  have h0 : Phi ρ x (col gc) = 0 := by
    rw [hcolv]; exact ((PhiL ρ x).map_smul _ v).trans (by
      show (r : ℂ)⁻¹ • Phi ρ x v = 0
      rw [h, smul_zero])
  have h1 := orbit ρ hc hhw x hx (gc⁻¹ * gc)
  rw [col_mul, equivar ρ hc hhw x hx, h0, map_zero, inv_mul_cancel, rho_one] at h1
  exact hx0 h1

end Main

/-! ## The K-fixed vector in Λ²₀ -/

noncomputable def sig (v : ι → ℂ) : ι → ℂ := JJ *ᵥ (fun i => conj (v i))

lemma sig_fix (g : G) (v : ι → ℂ) (hv : matrixOf g *ᵥ v = v) : matrixOf g *ᵥ sig v = sig v := by
  unfold sig
  rw [Matrix.mulVec_mulVec, SJ, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  have := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
  rw [← this, map_sum]
  simp [map_mul]

lemma sig_sig (v : ι → ℂ) : sig (sig v) = -v := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [sig, JJ, Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

lemma conj_vmv (A : Matrix ι ι ℂ) (v w : ι → ℂ) :
    A * vecMulVec v w * Aᵀ = vecMulVec (A *ᵥ v) (A *ᵥ w) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

lemma fixedL (K : Subgroup G) (v : ι → ℂ) (hv0 : v ≠ 0) (hv : ∀ k ∈ K, matrixOf k *ᵥ v = v) :
    HasFixedVector K repL := by
  set w := sig v with hw
  set M0 := vecMulVec v w - vecMulVec w v with hM0
  set c : ℂ := (JJᵀ * M0).trace / 4 with hcd
  set N := M0 - c • JJ with hN
  have hM0t : M0ᵀ = -M0 := by
    rw [hM0]; ext i j; simp [vecMulVec_apply]; ring
  have hNt : Nᵀ = -N := by
    rw [hN, transpose_sub, hM0t, transpose_smul]
    simp [JJ, Matrix.J_transpose]; abel
  have hJJ : (JJᵀ * JJ).trace = 4 := by
    simp [JJ, Matrix.J, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      norm_num
  have hNtr : (JJᵀ * N).trace = 0 := by
    rw [hN, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hJJ, hcd]
    simp <;> ring
  refine ⟨crdL N, ?_, ?_⟩
  · intro h0
    have hN0 : N = 0 := by
      rw [← embL_crdL hNt hNtr, h0]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embL]
    -- Plücker relation forces c = 0, hence M0 = 0
    have hent : ∀ i j, M0 i j = c * JJ i j := by
      intro i j
      have := congrFun (congrFun hN0 i) j
      simp only [hN, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      linear_combination this
    have pl : M0 (Sum.inl 0) (Sum.inl 1) * M0 (Sum.inr 0) (Sum.inr 1) -
        M0 (Sum.inl 0) (Sum.inr 0) * M0 (Sum.inl 1) (Sum.inr 1) +
        M0 (Sum.inl 0) (Sum.inr 1) * M0 (Sum.inl 1) (Sum.inr 0) = 0 := by
      simp only [hM0, Matrix.sub_apply, vecMulVec_apply]; ring
    rw [hent, hent, hent, hent, hent, hent] at pl
    simp [JJ, Matrix.J] at pl
    have hc0 : c = 0 := by simpa using pl
    have hM00 : ∀ i j, v i * w j = w i * v j := by
      intro i j
      have := hent i j
      rw [hc0, zero_mul] at this
      simp only [hM0, Matrix.sub_apply, vecMulVec_apply] at this
      linear_combination this
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    set l := w i / v i with hl
    have hwl : w = l • v := by
      funext j
      have := hM00 i j
      simp only [Pi.smul_apply, smul_eq_mul, hl]
      field_simp
      linear_combination this
    have hss := sig_sig v
    rw [← hw, hwl] at hss
    have hsig : sig (l • v) = conj l • sig v := by
      funext j
      simp only [sig, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_mul,
        Fintype.sum_sum_type, Fin.sum_univ_two]
      ring
    rw [hsig, ← hw, hwl, smul_smul] at hss
    have hz : ((conj l * l) + 1) • v = 0 := by rw [add_smul, hss, one_smul, neg_add_cancel]
    have hne : (conj l * l) + 1 ≠ 0 := by
      rw [mul_comm, Complex.mul_conj]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [Complex.normSq_nonneg l]
    exact hv0 (smul_eq_zero.mp hz |>.resolve_left hne)
  · intro k hk
    rw [repL_apply]
    unfold actL
    rw [embL_crdL hNt hNtr]
    congr 1
    have hkv := hv k hk
    have hkw : matrixOf k *ᵥ w = w := sig_fix k v hkv
    rw [hN, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mem_symp, hM0,
      Matrix.mul_sub, Matrix.sub_mul, conj_vmv, conj_vmv, hkv, hkw]

end OMA.P200917

open OMA.P200917 OMA.S_mo_200917 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200917.main) := by
  intro hmain
  obtain ⟨K, _hKc, hK⟩ := hmain 2 le_rfl
  have hA : ¬ HasFixedVector K repL := by
    intro hfix
    obtain ⟨k, hk⟩ := (hK hwL).mp ⟨5, repL, repL_continuous,
      (Representation.irreducible_iff_isSimpleModule_asModule repL).mp repL_irred, hfix, repL_hw⟩
    have := congrFun hk 1
    simp [hwL, epsilon] at this
  obtain ⟨d, ρ, hc, hsimple, ⟨u, hu0, hu⟩, hhw0⟩ := (hK _).mpr ⟨1, rfl⟩
  have hhw : IsHighestWeight ρ (epsilon 0) := by
    have he : (1 : ℕ) • epsilon (⟨0, Nat.lt_of_succ_lt (le_refl 2)⟩ : Fin 2) = epsilon (0 : Fin 2) := by
      rw [one_smul]; rfl
    rw [he] at hhw0; exact hhw0
  have hirr : ρ.IsIrreducible := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr hsimple
  obtain ⟨x, hx0, hxw⟩ := hhw.1
  have hwS : wS 0 = epsilon 0 := by funext i; fin_cases i <;> simp [wS, epsilon]
  have hx : x ∈ Vs ρ (wS 0) := by
    rw [hwS, mem_Vs]; intro t; exact hxw t (tor t) (matrixOf_tor t)
  -- the range of Phi is a subrepresentation
  let R : Subrepresentation ρ := ⟨LinearMap.range (PhiL ρ x), by
    rintro g v ⟨w, rfl⟩
    exact ⟨matrixOf g *ᵥ w, equivar ρ hc hhw x hx g w⟩⟩
  have hR : R = ⊤ := by
    rcases hirr.eq_bot_or_eq_top R with h | h
    · exfalso
      have hmem : x ∈ R := ⟨Pi.single (Sum.inl 0) 1, by simp [PhiL, Phi]⟩
      rw [h] at hmem
      exact hx0 ((Submodule.mem_bot ℂ).mp hmem)
    · exact h
  have humem : u ∈ R := by rw [hR]; exact Submodule.mem_top
  obtain ⟨v0, hv0⟩ := humem
  have hv0' : Phi ρ x v0 = u := hv0
  have hv0ne : v0 ≠ 0 := by
    intro h; apply hu0; rw [← hv0', h]; simp [Phi]
  apply hA
  refine fixedL K v0 hv0ne (fun k hk => ?_)
  have h1 : Phi ρ x (matrixOf k *ᵥ v0 - v0) = 0 := by
    have := (PhiL ρ x).map_sub (matrixOf k *ᵥ v0) v0
    change Phi ρ x (matrixOf k *ᵥ v0 - v0) = Phi ρ x (matrixOf k *ᵥ v0) - Phi ρ x v0 at this
    rw [this, equivar ρ hc hhw x hx, hv0', hu k hk, sub_self]
  exact sub_eq_zero.mp (inj ρ hc hhw x hx _ h1 hx0)

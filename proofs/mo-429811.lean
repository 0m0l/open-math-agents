import OMAStatements.S_mo_429811
open scoped TensorProduct BigOperators
open OMA.S_mo_429811
open scoped RealInnerProductSpace
namespace OMA.CliffordProof

noncomputable section

open scoped TensorProduct

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private abbrev A (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  ComplexClifford H

private abbrev Q (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ (F := H))

private def g : H →ₗ[ℝ] A H :=
  (Algebra.TensorProduct.includeRight : CliffordAlgebra (Q H) →ₐ[ℝ] A H).toLinearMap ∘ₗ
    CliffordAlgebra.ι (Q H)

private theorem g_sq (x : H) :
    g x * g x = (inner ℝ x x) • (1 : A H) := by
  let f : CliffordAlgebra (Q H) →ₐ[ℝ] A H := Algebra.TensorProduct.includeRight
  change f (CliffordAlgebra.ι (Q H) x) * f (CliffordAlgebra.ι (Q H) x) = _
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rfl

private theorem g_anti (x y : H) :
    g x * g y + g y * g x = (2 * inner ℝ x y) • (1 : A H) := by
  have h := g_sq (x + y)
  have hxy : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  rw [map_add, add_mul, mul_add, mul_add, g_sq, g_sq] at h
  simp only [inner_add_left, inner_add_right, hxy, add_smul] at h
  rw [two_mul, add_smul]
  apply add_left_cancel (a := (inner ℝ x x) • (1 : A H) + (inner ℝ y y) • 1)
  convert h using 1 <;> abel

private def extend (l : H →ₗ[ℝ] A H)
    (h : ∀ x, l x * l x = (inner ℝ x x) • (1 : A H)) : A H →ₐ[ℂ] A H :=
  Algebra.TensorProduct.lift (S := ℂ) (A := ℂ) (Algebra.ofId ℂ (A H))
    (CliffordAlgebra.lift (Q H) ⟨l, by
      intro x
      rw [h, Algebra.algebraMap_eq_smul_one]
      rfl⟩)
    (fun z _ => Algebra.commute_algebraMap_left (R := ℂ) z _)

private theorem extend_g (l : H →ₗ[ℝ] A H) (h) (x : H) : extend l h (g x) = l x := by
  change extend l h (1 ⊗ₜ[ℝ] CliffordAlgebra.ι (Q H) x) = l x
  unfold extend
  erw [Algebra.TensorProduct.lift_tmul]
  change (1 : A H) * _ = _
  rw [one_mul, CliffordAlgebra.lift_ι_apply]

private theorem hom_ext_g {f k : A H →ₐ[ℂ] A H} (h : ∀ x : H, f (g x) = k (g x)) :
    f = k := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply CliffordAlgebra.hom_ext
    ext x
    exact h x


private def flip {ι : Type} (e : ι ≃ ι × Bool) : ι ≃ ι :=
  (e.trans (Equiv.prodCongr (Equiv.refl ι) (Equiv.swap false true))).trans e.symm

private def sign {ι : Type} (e : ι ≃ ι × Bool) (i : ι) : ℝ :=
  if (e i).2 then 1 else -1

private theorem flip_at {ι : Type} (e : ι ≃ ι × Bool) (i : ι) (b : Bool) :
    flip e (e.symm (i, b)) = e.symm (i, !b) := by
  classical
  cases b <;> simp [flip]

private theorem sign_at {ι : Type} (e : ι ≃ ι × Bool) (i : ι) (b : Bool) :
    sign e (e.symm (i, b)) = if b then 1 else -1 := by simp [sign]

private def rotate {ι : Type} (e : ι ≃ ι × Bool) :
    lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2 := by
  let f (x : lp (fun _ : ι => ℝ) 2) (i : ι) := sign e i * x (flip e i)
  have hn (x : lp (fun _ : ι => ℝ) 2) (i : ι) : ‖f x i‖ = ‖x (flip e i)‖ := by
    simp only [f, sign, norm_mul]
    split <;> simp
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hf (x : lp (fun _ : ι => ℝ) 2) : Memℓp (f x) 2 := by
    rw [memℓp_gen_iff hp]
    simp_rw [hn]
    exact (flip e).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))
  refine { toFun := fun x => ⟨f x, hf x⟩, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro x y
    apply Subtype.ext
    funext i
    change sign e i * (x (flip e i) + y (flip e i)) = _
    exact mul_add _ _ _
  · intro c x
    apply Subtype.ext
    funext i
    change sign e i * (c * x (flip e i)) = c * (sign e i * x (flip e i))
    ring
  · intro x
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
    change (∑' i, ‖f x i‖ ^ _) ^ _ = _
    simp_rw [hn]
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
      ((flip e).tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))

private theorem rotate_apply {ι : Type} (e : ι ≃ ι × Bool)
    (x : lp (fun _ : ι => ℝ) 2) (i : ι) :
    rotate e x i = sign e i * x (flip e i) := rfl

private theorem rotate_sq {ι : Type} (e : ι ≃ ι × Bool)
    (x : lp (fun _ : ι => ℝ) 2) : rotate e (rotate e x) = -x := by
  apply Subtype.ext
  funext k
  obtain ⟨⟨i, b⟩, rfl⟩ := e.symm.surjective k
  change rotate e (rotate e x) (e.symm (i, b)) = -x (e.symm (i, b))
  cases b <;> simp [rotate_apply, sign_at, flip_at]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def J {ι : Type} (b : HilbertBasis ι ℝ H) (e : ι ≃ ι × Bool) : H →ₗᵢ[ℝ] H :=
  b.repr.symm.toLinearIsometry.comp ((rotate e).comp b.repr.toLinearIsometry)

private theorem J_sq {ι : Type} (b : HilbertBasis ι ℝ H) (e : ι ≃ ι × Bool) (x : H) :
    J b e (J b e x) = -x := by
  change b.repr.symm (rotate e (b.repr (b.repr.symm (rotate e (b.repr x))))) = -x
  rw [b.repr.apply_symm_apply, rotate_sq, map_neg, b.repr.symm_apply_apply]

private theorem J_basis {ι : Type} (b : HilbertBasis ι ℝ H) (e : ι ≃ ι × Bool)
    (i : ι) : J b e (b (e.symm (i, false))) = b (e.symm (i, true)) := by
  classical
  apply b.repr.injective
  change b.repr (b.repr.symm (rotate e (b.repr (b (e.symm (i, false)))))) = _
  rw [b.repr.apply_symm_apply, b.repr_self, b.repr_self]
  apply Subtype.ext
  funext k
  obtain ⟨⟨j, c⟩, rfl⟩ := e.symm.surjective k
  change rotate e (lp.single 2 (e.symm (i, false)) 1) (e.symm (j, c)) =
    lp.single (E := fun _ : ι => ℝ) 2 (e.symm (i, true)) 1 (e.symm (j, c))
  cases c <;> by_cases hij : i = j <;>
    simp [rotate_apply, sign_at, flip_at, lp.single_apply, hij]

private theorem infinite_index {ι : Type} (b : HilbertBasis ι ℝ H)
    (h : ¬ FiniteDimensional ℝ H) : Infinite ι := by
  by_contra! hι
  let : Fintype ι := Fintype.ofFinite ι
  exact h (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

private def pairIndex (ι : Type) [Infinite ι] : ι ≃ ι × Bool := by
  have h := Cardinal.aleph0_le_mk ι
  have h' : Cardinal.mk Bool ≤ Cardinal.mk ι := by
    calc
      Cardinal.mk Bool ≤ Cardinal.aleph0 := by simp
      _ ≤ _ := h
  exact (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_left h h' (by simp)])).some.symm


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def mix (T : H →ₗᵢ[ℝ] H) (a z : ℂ) : H →ₗ[ℝ] A H :=
  a • g + z • (g.comp T.toLinearMap)

private theorem mix_apply (T : H →ₗᵢ[ℝ] H) (a z : ℂ) (x : H) :
    mix T a z x = a • g x + z • g (T x) := rfl

private theorem mix_sq (T : H →ₗᵢ[ℝ] H) (hT : ∀ x, T (T x) = -x)
    (a z : ℂ) (h : a * a + z * z = 1) (x : H) :
    mix T a z x * mix T a z x = (inner ℝ x x) • (1 : A H) := by
  have hx : inner ℝ x (T x) = 0 := by
    have hh := T.inner_map_map x (T x)
    rw [hT, inner_neg_right] at hh
    have hs : inner ℝ (T x) x = inner ℝ x (T x) := real_inner_comm _ _
    rw [hs] at hh
    linarith
  rw [mix_apply]
  calc
    _ = (a*a) • (g x * g x) + (z*z) • (g (T x) * g (T x)) +
        (a*z) • (g x * g (T x) + g (T x) * g x) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      rw [mul_comm z a]
      abel
    _ = _ := by
      rw [g_sq, g_sq, T.inner_map_map, g_anti, hx, mul_zero, zero_smul, smul_zero,
        add_zero, smul_comm (a*a) (inner ℝ x x), smul_comm (z*z) (inner ℝ x x),
        ← smul_add, ← add_smul, h, one_smul]

private def morph (T : H →ₗᵢ[ℝ] H) (hT : ∀ x, T (T x) = -x)
    (a z : ℂ) (h : a * a + z * z = 1) : A H →ₐ[ℂ] A H :=
  extend (mix T a z) (mix_sq T hT a z h)

private theorem morph_g (T : H →ₗᵢ[ℝ] H) (hT) (a z : ℂ) (h) (x : H) :
    morph T hT a z h (g x) = a • g x + z • g (T x) :=
  extend_g _ _ _

private theorem morph_inv (T : H →ₗᵢ[ℝ] H) (hT : ∀ x, T (T x) = -x)
    (a z w : ℂ) (h : a * a + z * z = 1) (hw : a * a + w * w = 1)
    (hz : w = -z) :
    (morph T hT a z h).comp (morph T hT a w hw) = AlgHom.id ℂ (A H) := by
  apply hom_ext_g
  intro x
  simp only [AlgHom.comp_apply, AlgHom.id_apply, morph_g, map_add, map_smul,
    smul_add, smul_smul, hT, map_neg, smul_neg]
  calc
    _ = (a*a - w*z) • g x + (a*z + w*a) • g (T x) := by module
    _ = _ := by
      rw [hz, neg_mul, sub_neg_eq_add, h, one_smul, neg_mul, mul_comm z a,
        add_neg_cancel, zero_smul, add_zero]

private theorem scale_coefficients :
    (5/4 : ℂ) * (5/4) + ((3/4 : ℂ) * Complex.I) * ((3/4 : ℂ) * Complex.I) = 1 := by
  rw [mul_mul_mul_comm, Complex.I_mul_I]
  norm_num

private def scaleAut (T : H →ₗᵢ[ℝ] H) (hT : ∀ x, T (T x) = -x) :
    A H ≃ₐ[ℂ] A H := by
  let a : ℂ := 5/4
  let z : ℂ := (3/4) * Complex.I
  have h : a*a + z*z = 1 := scale_coefficients
  have h' : a*a + (-z)*(-z) = 1 := by simpa only [neg_mul_neg] using h
  exact AlgEquiv.ofAlgHom (morph T hT a z h) (morph T hT a (-z) h')
    (morph_inv T hT a z (-z) h h' rfl)
    (morph_inv T hT a (-z) z h' h (neg_neg z).symm)

private theorem scaleAut_g (T : H →ₗᵢ[ℝ] H) (hT) (x : H) :
    scaleAut T hT (g x) = (5/4 : ℂ) • g x + ((3/4 : ℂ) * Complex.I) • g (T x) := by
  unfold scaleAut
  exact morph_g T hT _ _ scale_coefficients x

private def plus (x y : H) : A H := g x + Complex.I • g y
private def minus (x y : H) : A H := g x - Complex.I • g y

private theorem scaleAut_plus (T : H →ₗᵢ[ℝ] H) (hT : ∀ x, T (T x) = -x)
    (x y : H) (hxy : T x = y) :
    scaleAut T hT (plus x y) = (2 : ℂ) • plus x y := by
  have hy : T y = -x := hxy ▸ hT x
  simp only [plus, map_add, map_smul, scaleAut_g, hxy, hy, map_neg, smul_neg,
    smul_add, smul_smul]
  rw [mul_left_comm Complex.I, Complex.I_mul_I]
  module


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem pair_anti (x y v w : H) (a b : ℂ) :
    (g x + a • g y) * (g v + b • g w) + (g v + b • g w) * (g x + a • g y) =
      (2 * inner ℝ x v) • (1 : A H) +
      b • ((2 * inner ℝ x w) • (1 : A H)) +
      a • ((2 * inner ℝ y v) • (1 : A H)) +
      (a*b) • ((2 * inner ℝ y w) • (1 : A H)) := by
  simp only [← g_anti, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  rw [mul_comm b a]
  abel

private def word (u : ℕ → A H) : ℕ → A H
  | 0 => 1
  | n+1 => u n * word u n

private theorem move_across (u : ℕ → A H) (v : A H) (n : ℕ)
    (h : ∀ j < n, v * u j = -(u j * v)) :
    ∃ c : ℂ, v * word u n = c • (word u n * v) := by
  induction n with
  | zero => exact ⟨1, by simp [word]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    refine ⟨-c, ?_⟩
    change v * (u n * word u n) = (-c) • ((u n * word u n) * v)
    rw [← mul_assoc v, h n (Nat.lt_succ_self n)]
    have hn : -(u n * v) * word u n = -((u n * v) * word u n) :=
      neg_mul (u n * v) (word u n)
    rw [hn, mul_assoc (u n) v, hc, mul_smul_comm, ← mul_assoc, neg_smul]

private theorem word_nonzero [Nontrivial (A H)] (u v : ℕ → A H)
    (h : ∀ i j, v i * u j + u j * v i = if i = j then (4 : ℝ) • (1 : A H) else 0)
    (n : ℕ) : word u n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih =>
    intro he
    change u n * word u n = 0 at he
    obtain ⟨c, hc⟩ := move_across u (v n) n (fun j hj =>
      eq_neg_of_add_eq_zero_left (by simpa [Nat.ne_of_gt hj] using h n j))
    have hz : (v n * u n + u n * v n) * word u n = 0 := by
      rw [add_mul, mul_assoc, mul_assoc, he, mul_zero, hc, mul_smul_comm,
        ← mul_assoc, he, zero_mul, smul_zero, zero_add]
    rw [h, if_pos rfl, smul_mul_assoc, one_mul] at hz
    exact (smul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) ih) hz

private theorem word_eigen (α : A H ≃ₐ[ℂ] A H) (u : ℕ → A H)
    (hu : ∀ n, α (u n) = (2 : ℂ) • u n) (n : ℕ) :
    α (word u n) = (2 : ℂ)^n • word u n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word, map_mul, hu, ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

private theorem tensor_nontrivial : Nontrivial (A H) := by
  have h : Function.Injective (Algebra.TensorProduct.includeRight :
      CliffordAlgebra (Q H) →ₐ[ℝ] A H) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℝ ℂ).injective
  exact h.nontrivial

end
end OMA.CliffordProof

open OMA.CliffordProof in
theorem OMA.solution : type_of% @OMA.S_mo_429811.main := by
  classical
  intro H _ _ _ _ hH K _ _ _ ρ hρ _
  let : Nontrivial (A H) := tensor_nontrivial
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  let : Infinite ι := infinite_index b hH
  let e := pairIndex ι
  let s := Infinite.natEmbedding ι
  let f (i : ℕ) (c : Bool) := b (e.symm (s i, c))
  have hf (i j : ℕ) (c d : Bool) :
      inner ℝ (f i c) (f j d) = if i = j ∧ c = d then 1 else 0 := by
    rw [orthonormal_iff_ite.mp b.orthonormal]
    simp [Prod.mk.injEq, s.injective.eq_iff]
  let α := scaleAut (J b e) (J_sq b e)
  let u (i : ℕ) := plus (f i false) (f i true)
  let v (i : ℕ) := minus (f i false) (f i true)
  have he (i : ℕ) : α (u i) = (2 : ℂ) • u i :=
    scaleAut_plus (J b e) (J_sq b e) _ _ (J_basis b e (s i))
  have ha (i j : ℕ) :
      v i * u j + u j * v i = if i = j then (4 : ℝ) • (1 : A H) else 0 := by
    simp only [u, v, plus, minus, sub_eq_add_neg, ← neg_smul, pair_anti, hf]
    have hi : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hi]
    by_cases hij : i = j <;> norm_num [hij, ← add_smul]
  refine ⟨α, ?_⟩
  intro C
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hp : 0 < ‖ρ (word u n)‖ :=
    norm_pos_iff.mpr (fun hz => word_nonzero u v ha n (hρ (by simpa using hz)))
  refine ⟨word u n, ?_⟩
  rw [word_eigen α u he, map_smul, norm_smul, norm_pow, Complex.norm_ofNat]
  exact mul_lt_mul_of_pos_right hn hp

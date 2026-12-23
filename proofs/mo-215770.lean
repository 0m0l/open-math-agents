-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_215770

open OMA.S_mo_215770

namespace MO215770

open scoped Matrix BigOperators MonoidAlgebra CategoryTheory.MonoidalCategory

/-! ### Part 1: Finite group representation theory and character tables -/

section MatrixAndAlgHelpers

lemma center_matrix_eq_smul {k : ℕ} [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ)
    (hA : ∀ B : Matrix (Fin k) (Fin k) ℂ, B * A = A * B) :
    A = A 0 0 • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext i j
  have h := congr_fun (congr_fun (hA (Matrix.single j 0 (1 : ℂ))) i) 0
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h ⊢
  have hL : (∑ x : Fin k, (if j = i ∧ (0 : Fin k) = x then (1 : ℂ) else 0) * A x 0) =
      if i = j then A 0 0 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hR : (∑ x : Fin k, if j = x then A i x else 0) = A i j := by
    simp
  have h' : (∑ x : Fin k, (if j = i ∧ (0 : Fin k) = x then (1 : ℂ) else 0) * A x 0) =
      ∑ x : Fin k, if j = x then A i x else 0 := by
    simpa only [and_true] using h
  rw [hL, hR] at h'
  exact h'.symm

lemma algHom_pi_complex_exists_unique {n : ℕ} (φ : (Fin n → ℂ) →ₐ[ℂ] ℂ) :
    ∃! i : Fin n, φ = Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i := by
  let e : Fin n → (Fin n → ℂ) := fun i => Pi.single i 1
  have he_idem : ∀ i, φ (e i) = 0 ∨ φ (e i) = 1 := fun i => by
    have hmul : e i * e i = e i := by
      ext j; by_cases h : j = i <;> simp [e, h]
    have h := congr_arg φ hmul
    rw [map_mul] at h
    have h0 : φ (e i) * (φ (e i) - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h2)
  have hsum : ∑ i : Fin n, φ (e i) = 1 := by
    rw [← map_sum]
    have h1 : (∑ i : Fin n, e i) = 1 := by
      ext j; simp [e]
    rw [h1, map_one]
  have hex : ∃ i : Fin n, φ (e i) = 1 := by
    by_contra h
    push Not at h
    have h0 : ∀ i, φ (e i) = 0 := fun i => (he_idem i).resolve_right (h i)
    simp [h0] at hsum
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_, ?_⟩
  · ext f
    have hf : f = ∑ j : Fin n, f j • e j := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hzero : ∀ j : Fin n, j ≠ i → φ (e j) = 0 := fun j hji => by
      have hmul : e j * e i = 0 := by
        ext k
        by_cases h1 : k = j
        · subst h1; simp [e, hji]
        · simp [e, h1]
      have h := congr_arg φ hmul
      rw [map_mul, map_zero, hi, mul_one] at h
      exact h
    conv_lhs => rw [hf]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Pi.evalAlgHom_apply]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji; simp [hzero j hji]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · intro j hj
    have h := congr_arg (fun ψ : (Fin n → ℂ) →ₐ[ℂ] ℂ => ψ (e i)) hj
    simp only [hi, Pi.evalAlgHom_apply, e, Pi.single_apply] at h
    by_contra hji
    simp [hji] at h

lemma matrix_mul_eq_one_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (hAB : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet_sq : A.det * A.det = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      simp [hA]
  let C : Matrix (Fin n) (Fin n) ℤ := A.det • A.adjugate
  have hCA : C * A = 1 := by
    dsimp [C]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  have hBC : B = C := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (C * A) * B := by rw [hCA]
      _ = C * (A * B) := Matrix.mul_assoc C A B
      _ = C * 1 := by rw [hAB]
      _ = C := Matrix.mul_one C
  rw [hBC]
  exact hCA

end MatrixAndAlgHelpers

section FourierRoots

lemma star_exp_root_eq_inv {m : ℕ} :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    star ζ = ζ⁻¹ := by
  intro ζ
  have hnorm : ‖ζ‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (m : ℂ)) =
        ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have hmul : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)

lemma end_pow_eq_one_trace_roots {m : ℕ} (hm : 0 < m)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hfm : f ^ m = 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    ∃ c : Fin m → ℕ,
      (∑ t : Fin m, c t = Module.finrank ℂ V) ∧
      (LinearMap.trace ℂ V f = ∑ t : Fin m, (c t : ℂ) * ζ ^ t.val) ∧
      (LinearMap.trace ℂ V (f ^ (m - 1)) = star (LinearMap.trace ℂ V f)) := by
  intro ζ
  have hm_ne : m ≠ 0 := hm.ne'
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_ne
  have hζ_pow : ζ ^ m = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hstar : star ζ = ζ⁻¹ := star_exp_root_eq_inv
  have hm_cast_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hinv_pow : (ζ⁻¹) ^ m = 1 := by rw [inv_pow, hζ_pow, inv_one]
  let P : Fin m → Module.End ℂ V := fun t =>
    (m : ℂ)⁻¹ • ∑ k : Fin m, ((ζ⁻¹) ^ (t.val * k.val)) • (f ^ k.val)
  have hf_mod : ∀ n : ℕ, f ^ (n % m) = f ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hfm, one_pow, one_mul]
  have hζinv_mod : ∀ n : ℕ, (ζ⁻¹) ^ (n % m) = (ζ⁻¹) ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hinv_pow, one_pow, one_mul]
  have hfP : ∀ t : Fin m, f * P t = (ζ ^ t.val) • P t := fun t => by
    dsimp only [P]
    rw [Algebra.mul_smul_comm, smul_comm]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    let σ : Fin m ≃ Fin m :=
      { toFun := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
        invFun := fun k => ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
        left_inv := fun k => by
          ext; dsimp
          rw [Nat.mod_add_mod, show k.val + 1 + (m - 1) = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun k => by
          ext; dsimp
          rw [Nat.mod_add_mod, show k.val + (m - 1) + 1 = k.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
    refine Fintype.sum_equiv σ
      (fun k : Fin m => f * ((ζ⁻¹) ^ (t.val * k.val) • f ^ k.val))
      (fun k : Fin m => ζ ^ t.val • ((ζ⁻¹) ^ (t.val * k.val) • f ^ k.val)) fun k => ?_
    rw [Algebra.mul_smul_comm, smul_smul, ← pow_succ']
    have h1 : f ^ (k.val + 1) = f ^ (σ k).val := (hf_mod (k.val + 1)).symm
    have h2 : (ζ⁻¹) ^ (t.val * k.val) = ζ ^ t.val * (ζ⁻¹) ^ (t.val * (σ k).val) := by
      have hmod : (ζ⁻¹) ^ (t.val * (σ k).val) = (ζ⁻¹) ^ (t.val * (k.val + 1)) := by
        rw [← hζinv_mod (t.val * (σ k).val), ← hζinv_mod (t.val * (k.val + 1))]
        congr 1
        dsimp [σ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod, mul_add, mul_one, pow_add, ← mul_assoc, mul_comm (ζ ^ t.val),
        mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, mul_one]
    rw [h1, h2]
  have hfpowP : ∀ (t : Fin m) (n : ℕ), f ^ n * P t = (ζ ^ (t.val * n)) • P t := fun t n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, hfP t, smul_smul,
        ← pow_add, mul_add, mul_one, add_comm]
  have hP_idem : ∀ t : Fin m, P t * P t = P t := fun t => by
    have h1 : P t * P t =
        (m : ℂ)⁻¹ • ∑ k : Fin m, ((ζ⁻¹) ^ (t.val * k.val) • f ^ k.val) * P t := by
      dsimp only [P]
      rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    rw [h1]
    have hterm : ∀ k : Fin m, ((ζ⁻¹) ^ (t.val * k.val) • f ^ k.val) * P t = P t := fun k => by
      rw [Algebra.smul_mul_assoc, hfpowP t k.val, smul_smul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_smul]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm_cast_ne, one_smul]
  have hP_sum : ∑ t : Fin m, P t = 1 := by
    dsimp only [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ k : Fin m,
        ∑ t : Fin m, ((ζ⁻¹) ^ (t.val * k.val)) • f ^ k.val =
        if k.val = 0 then (m : ℂ) • (1 : Module.End ℂ V) else 0 := fun k => by
      rw [← Finset.sum_smul]
      by_cases hk : k.val = 0
      · simp only [hk, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ↓reduceIte]
      · simp only [hk, ↓reduceIte]
        have hzero : (∑ t : Fin m, (ζ⁻¹) ^ (t.val * k.val)) = 0 := by
          let w : ℂ := (ζ⁻¹) ^ k.val
          have hw_eq : (∑ t : Fin m, (ζ⁻¹) ^ (t.val * k.val)) = ∑ t ∈ Finset.range m, w ^ t := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [w]; rw [← pow_mul, mul_comm]
          rw [hw_eq]
          have hwm : w ^ m = 1 := by
            dsimp [w]; rw [← pow_mul, mul_comm, pow_mul, hinv_pow, one_pow]
          have hw_ne : w ≠ 1 := by
            intro h1
            have h1' : ζ ^ k.val = 1 := by
              dsimp [w] at h1
              rw [inv_pow, inv_eq_one] at h1
              exact h1
            have hdvd : m ∣ k.val := hprim.dvd_of_pow_eq_one k.val h1'
            exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd) (not_le.mpr k.isLt)
          have hgeom := mul_geom_sum w m
          rw [hwm, sub_self] at hgeom
          exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)
        rw [hzero, zero_smul]
    simp only [hinner]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp [smul_smul, inv_mul_cancel₀ hm_cast_ne]
    · intro k _ hk; simp [Fin.ext_iff.not.mp hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have htrace_P : ∀ t : Fin m,
      LinearMap.trace ℂ V (P t) = (Module.finrank ℂ (LinearMap.range (P t)) : ℂ) := fun t => by
    have hproj : LinearMap.IsProj (LinearMap.range (P t)) (P t) :=
      ⟨fun x => LinearMap.mem_range_self (P t) x, fun x hx => by
        rcases hx with ⟨y, rfl⟩
        exact LinearMap.congr_fun (hP_idem t) y⟩
    exact hproj.trace
  have hf_tr : LinearMap.trace ℂ V f =
      ∑ t : Fin m, (Module.finrank ℂ (LinearMap.range (P t)) : ℂ) * ζ ^ t.val := by
    have hf_eq : f = ∑ t : Fin m, (ζ ^ t.val) • P t := by
      calc f = f * 1 := (mul_one f).symm
        _ = f * ∑ t : Fin m, P t := by rw [hP_sum]
        _ = ∑ t : Fin m, f * P t := Finset.mul_sum _ _ _
        _ = ∑ t : Fin m, (ζ ^ t.val) • P t := Finset.sum_congr rfl fun t _ => hfP t
    conv_lhs => rw [hf_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, smul_eq_mul, htrace_P t, mul_comm]
  refine ⟨fun t => Module.finrank ℂ (LinearMap.range (P t)), ?_, hf_tr, ?_⟩
  · have hsum_tr := congr_arg (LinearMap.trace ℂ V) hP_sum
    rw [map_sum, LinearMap.trace_one] at hsum_tr
    simp only [htrace_P] at hsum_tr
    exact_mod_cast hsum_tr
  · have hfm1_eq : f ^ (m - 1) = ∑ t : Fin m, (star (ζ ^ t.val)) • P t := by
      calc f ^ (m - 1) = f ^ (m - 1) * 1 := (mul_one _).symm
        _ = f ^ (m - 1) * ∑ t : Fin m, P t := by rw [hP_sum]
        _ = ∑ t : Fin m, f ^ (m - 1) * P t := Finset.mul_sum _ _ _
        _ = ∑ t : Fin m, (star (ζ ^ t.val)) • P t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hfpowP t (m - 1)]
          congr 1
          rw [star_pow, hstar, inv_pow]
          have h1 : ζ ^ (t.val * (m - 1)) * ζ ^ t.val = 1 := by
            rw [← pow_add, show t.val * (m - 1) + t.val = m * t.val by
              have := Nat.sub_add_cancel hm; nlinarith, pow_mul, hζ_pow, one_pow]
          exact eq_inv_of_mul_eq_one_left h1
    rw [hfm1_eq, hf_tr, map_sum, star_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, smul_eq_mul, htrace_P t, star_mul', star_natCast, mul_comm]

end FourierRoots

section GroupCenterAndIrreps

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

noncomputable def monoidAlgebraEquivFun : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G → ℂ) where
  toFun x g := x.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ∑ g : G, MonoidAlgebra.single g (f g)
  left_inv x := by
    apply MonoidAlgebra.coeff_injective
    ext g
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hhg; simp [hhg]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  right_inv f := by
    ext g
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hhg; simp [hhg]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma monoidAlgebra_sum_single (x : MonoidAlgebra ℂ G) :
    x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
  apply MonoidAlgebra.coeff_injective
  ext h
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh; simp [hgh]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

noncomputable def classSum (c : ConjClasses G) : MonoidAlgebra ℂ G :=
  ∑ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = c), MonoidAlgebra.single g (1 : ℂ)

lemma classSum_coeff (c : ConjClasses G) (g : G) :
    (classSum G c).coeff g = if ConjClasses.mk g = c then 1 else 0 := by
  classical
  simp only [classSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : ConjClasses.mk g = c
  · rw [if_pos h, Finset.sum_eq_single g]
    · simp
    · intro x _ hxg; simp [hxg]
    · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · rw [if_neg h, Finset.sum_eq_zero]
    intro x hx
    have hxc : ConjClasses.mk x = c := (Finset.mem_filter.mp hx).2
    have hxg : x ≠ g := fun heq => h (heq ▸ hxc)
    simp [hxg]

lemma mem_center_iff_conj_inv (x : MonoidAlgebra ℂ G) :
    x ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ↔ ∀ g h : G, x.coeff (g * h * g⁻¹) = x.coeff h := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hx g h
    have hcomm := congr_arg (fun a : MonoidAlgebra ℂ G => a.coeff (h * g⁻¹))
      (hx (MonoidAlgebra.single g⁻¹ (1 : ℂ)))
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one, inv_inv] at hcomm
    simpa [mul_assoc] using hcomm
  · intro hconj a
    rw [monoidAlgebra_sum_single G a, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    congr 1
    apply MonoidAlgebra.coeff_injective
    ext y
    rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
      one_mul, mul_one]
    have := hconj g (g⁻¹ * y)
    simpa [mul_assoc] using this.symm

lemma classSum_mem_center (c : ConjClasses G) :
    classSum G c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [mem_center_iff_conj_inv]
  intro g h
  rw [classSum_coeff, classSum_coeff]
  have hmk : ConjClasses.mk (g * h * g⁻¹) = ConjClasses.mk h := by
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨g⁻¹, by simp [mul_assoc]⟩
  rw [hmk]

noncomputable def centerLinearEquivClassFun :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (ConjClasses G → ℂ) := by
  classical
  let rep : ConjClasses G → G := fun c => Quotient.out c
  have hrep : ∀ c : ConjClasses G, ConjClasses.mk (rep c) = c := fun c => Quotient.out_eq c
  exact
    { toFun := fun z c => z.1.coeff (rep c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨∑ c : ConjClasses G, f c • classSum G c,
          Subalgebra.sum_mem _ fun c _ => Subalgebra.smul_mem _ (classSum_mem_center G c) _⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply MonoidAlgebra.coeff_injective
        ext g
        simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, classSum_coeff]
        rw [Finset.sum_eq_single (ConjClasses.mk g)]
        · simp only [↓reduceIte, mul_one]
          have hconj : IsConj (rep (ConjClasses.mk g)) g := by
            rw [← ConjClasses.mk_eq_mk_iff_isConj, hrep]
          rcases isConj_iff.mp hconj with ⟨h, hh⟩
          calc z.1.coeff (rep (ConjClasses.mk g))
              = z.1.coeff (h * rep (ConjClasses.mk g) * h⁻¹) :=
                ((mem_center_iff_conj_inv G z.1).mp z.2 h (rep (ConjClasses.mk g))).symm
            _ = z.1.coeff g := by rw [hh]
        · intro c _ hcg; simp [Ne.symm hcg]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      right_inv := fun f => by
        ext c
        simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, classSum_coeff, hrep]
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; simp [Ne.symm hdc]
        · intro hm; exact False.elim (hm (Finset.mem_univ _)) }

lemma finrank_center_eq_card_conjClasses :
    Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
      Fintype.card (ConjClasses G) := by
  classical
  rw [(centerLinearEquivClassFun G).finrank_eq, Module.finrank_pi]

lemma classSum_one :
    classSum G (ConjClasses.mk (1 : G)) = 1 := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [classSum_coeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hg : g = 1
  · subst hg; simp
  · have hne : ConjClasses.mk g ≠ ConjClasses.mk (1 : G) := by
      intro heq
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq) with ⟨h, hh⟩
      simp at hh
      exact hg hh
    simp [hne, Ne.symm hg]

lemma classSum_mul_coeff (c₁ c₂ : ConjClasses G) (h : G) :
    (classSum G c₁ * classSum G c₂).coeff h =
      ((Finset.univ.filter fun p : G × G =>
        ConjClasses.mk p.1 = c₁ ∧ ConjClasses.mk p.2 = c₂ ∧ p.1 * p.2 = h).card : ℂ) := by
  classical
  rw [classSum, classSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product', Finset.sum_boole, Nat.cast_inj]
  congr 1
  ext p
  simp [and_assoc]

lemma classSum_mul (c₁ c₂ : ConjClasses G) (rep : ConjClasses G → G)
    (hrep : ∀ c, ConjClasses.mk (rep c) = c) :
    classSum G c₁ * classSum G c₂ =
      ∑ c₃ : ConjClasses G,
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = c₁ ∧ ConjClasses.mk p.2 = c₂ ∧ p.1 * p.2 = rep c₃).card : ℂ) •
        classSum G c₃ := by
  have hmem : classSum G c₁ * classSum G c₂ ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    Subalgebra.mul_mem _ (classSum_mem_center G c₁) (classSum_mem_center G c₂)
  apply MonoidAlgebra.coeff_injective
  ext g
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, classSum_coeff]
  rw [Finset.sum_eq_single (ConjClasses.mk g)]
  · simp only [↓reduceIte, mul_one, ← classSum_mul_coeff]
    have hconj : IsConj (rep (ConjClasses.mk g)) g := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, hrep]
    rcases isConj_iff.mp hconj with ⟨h, hh⟩
    calc (classSum G c₁ * classSum G c₂).coeff g
        = (classSum G c₁ * classSum G c₂).coeff (h * rep (ConjClasses.mk g) * h⁻¹) := by rw [hh]
      _ = (classSum G c₁ * classSum G c₂).coeff (rep (ConjClasses.mk g)) :=
          (mem_center_iff_conj_inv G _).mp hmem h (rep (ConjClasses.mk g))
  · intro c _ hcg; simp [Ne.symm hcg]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma card_conjClass_mul_centralizer (g : G) :
    (Finset.univ.filter fun x : G => ConjClasses.mk x = ConjClasses.mk g).card *
      (Finset.univ.filter fun h : G => h * g = g * h).card = Fintype.card G := by
  have hfib : (Finset.univ : Finset G).card =
      ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk g),
        (Finset.univ.filter fun h : G => h * g * h⁻¹ = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun h : G => h * g * h⁻¹)]
    intro h _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.mpr ⟨h⁻¹, by simp [mul_assoc]⟩
  rw [Finset.card_univ] at hfib
  rw [hfib]
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk g),
      (Finset.univ.filter fun h : G => h * g * h⁻¹ = x).card =
        (Finset.univ.filter fun h : G => h * g = g * h).card := by
    intro x hx
    have hx' : ConjClasses.mk x = ConjClasses.mk g := (Finset.mem_filter.mp hx).2
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx'.symm) with ⟨h₀, hh₀⟩
    refine Finset.card_bij (fun h _ => h₀⁻¹ * h) ?_ ?_ ?_
    · intro h hh
      have hhh : h * g * h⁻¹ = x := (Finset.mem_filter.mp hh).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : h * g * h⁻¹ = h₀ * g * h₀⁻¹ := hhh.trans hh₀.symm
      have h2 : h₀⁻¹ * h * g = g * (h₀⁻¹ * h) := by
        have h3 := congr_arg (fun a => h₀⁻¹ * a * h) h1
        simpa [mul_assoc] using h3
      simpa [mul_assoc] using h2
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro k hk
      have hkk : k * g = g * k := (Finset.mem_filter.mp hk).2
      refine ⟨h₀ * k, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc h₀ * k * g * (h₀ * k)⁻¹ = h₀ * (k * g) * (k⁻¹ * h₀⁻¹) := by simp [mul_assoc]
        _ = h₀ * (g * k) * (k⁻¹ * h₀⁻¹) := by rw [hkk]
        _ = h₀ * g * h₀⁻¹ := by simp [mul_assoc]
        _ = x := hh₀
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- Bundled Wedderburn-Artin and character data for a finite group `G`. -/
structure GroupCharData where
  n : ℕ
  hn : n = Fintype.card (ConjClasses G)
  d : Fin n → ℕ
  hd : ∀ i, NeZero (d i)
  hd_le : ∀ i, d i ≤ Fintype.card G
  V : Fin n → FDRep ℂ G
  hSimple : ∀ i, CategoryTheory.Simple (V i)
  hCharOne : ∀ i, (V i).character 1 = (d i : ℂ)
  hOrthonorm : ∀ i j,
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (V i).character g * (V j).character g⁻¹ =
      if i = j then 1 else 0
  hIrredEquiv : Fin n ≃ irreducibleCharacters G
  hIrredEquiv_apply : ∀ i, (hIrredEquiv i).val = (V i).character
  zEquiv : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₐ[ℂ] (Fin n → ℂ)
  hzEquiv_classSum : ∀ (c : ConjClasses G) (g : G), ConjClasses.mk g = c → ∀ i : Fin n,
    zEquiv ⟨classSum G c, classSum_mem_center G c⟩ i * (d i : ℂ) =
      ((Finset.univ.filter fun x : G => ConjClasses.mk x = c).card : ℂ) * (V i).character g
  hCharSpan : ∀ W : FDRep ℂ G,
    W.character = ∑ i : Fin n, (Module.finrank ℂ (V i ⟶ W) : ℕ) • (V i).character

lemma nonempty_groupCharData : Nonempty (GroupCharData G) := by
  classical
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr hcard_pos.ne'⟩
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    (monoidAlgebraEquivFun G).symm.finiteDimensional
  have : IsSemisimpleRing (MonoidAlgebra ℂ G) := inferInstance
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  have : ∀ i, NeZero (d i) := hd
  let projAlg : ∀ i : Fin n, MonoidAlgebra ℂ G →ₐ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    fun i => (Pi.evalAlgHom ℂ (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i).comp e.toAlgHom
  have hcenter_mat : ∀ (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (i : Fin n),
      e z.1 i = (e z.1 i 0 0) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) := fun z i => by
    apply center_matrix_eq_smul
    intro B
    let y : MonoidAlgebra ℂ G := e.symm (Pi.single i B)
    have hcomm := Subalgebra.mem_center_iff.mp z.2 y
    have he := congr_fun (congr_arg e hcomm) i
    simpa [y] using he
  let zEquiv : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₐ[ℂ] (Fin n → ℂ) :=
    { toFun := fun z i => (e z.1 i) 0 0
      invFun := fun f =>
        ⟨e.symm (fun i => f i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)), by
          rw [Subalgebra.mem_center_iff]
          intro a
          apply e.injective
          ext i p q
          simp⟩
      left_inv := fun z => by
        apply Subtype.ext
        apply e.injective
        ext i p q
        simp only [AlgEquiv.apply_symm_apply]
        have h := hcenter_mat z i
        exact (congr_fun (congr_fun h p) q).symm
      right_inv := fun f => by
        ext i
        simp
      map_mul' := fun z₁ z₂ => by
        ext i
        have h1 := hcenter_mat z₁ i
        have h2 := hcenter_mat z₂ i
        have hm : e (z₁.1 * z₂.1) i = (e z₁.1 i 0 0 * e z₂.1 i 0 0) • 1 := by
          conv_lhs => rw [map_mul, Pi.mul_apply, h1, h2]
          rw [smul_mul_smul_comm, mul_one]
        simpa using congr_fun (congr_fun hm 0) 0
      map_add' := fun z₁ z₂ => by
        ext i; simp
      commutes' := fun c => by
        ext i
        change (e (algebraMap ℂ (MonoidAlgebra ℂ G) c) i) 0 0 = c
        rw [AlgEquiv.commutes]
        simp [Algebra.algebraMap_eq_smul_one] }
  have hn : n = Fintype.card (ConjClasses G) := by
    have h1 := zEquiv.toLinearEquiv.finrank_eq
    rw [finrank_center_eq_card_conjClasses G, Module.finrank_pi] at h1
    simpa using h1.symm
  have hn_pos : 0 < n := by
    rw [hn]; exact Fintype.card_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hd_le : ∀ i, d i ≤ Fintype.card G := fun i => by
    have hfr : Fintype.card G = ∑ j : Fin n, d j * d j := by
      have h1 : Module.finrank ℂ (MonoidAlgebra ℂ G) = Fintype.card G := by
        rw [(monoidAlgebraEquivFun G).finrank_eq, Module.finrank_pi]
      have h2 := e.toLinearEquiv.finrank_eq
      rw [h1, Module.finrank_pi_fintype] at h2
      simpa [Module.finrank_matrix] using h2
    have hsq : d i * d i ≤ ∑ j : Fin n, d j * d j :=
      Finset.single_le_sum (f := fun j => d j * d j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hle1 : d i ≤ d i * d i := Nat.le_mul_self (d i)
    omega
  let repOf : ∀ i : Fin n, Representation ℂ G (Fin (d i) → ℂ) := fun i =>
    { toFun := fun g => Matrix.toLin' (projAlg i (MonoidAlgebra.single g (1 : ℂ)))
      map_one' := by
        rw [← MonoidAlgebra.one_def, map_one, Matrix.toLin'_one]; rfl
      map_mul' := fun g h => by
        rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← map_mul,
          MonoidAlgebra.single_mul_single, one_mul] }
  let V : Fin n → FDRep ℂ G := fun i => FDRep.of (repOf i)
  have hchar_eq : ∀ i g, (V i).character g = (projAlg i (MonoidAlgebra.single g (1 : ℂ))).trace :=
    fun i g => by
      simp only [V, FDRep.character, FDRep.of_ρ', repOf, MonoidHom.coe_mk, OneHom.coe_mk]
      exact Matrix.trace_toLin'_eq _
  have hCharOne : ∀ i, (V i).character 1 = (d i : ℂ) := fun i => by
    rw [hchar_eq, ← MonoidAlgebra.one_def, map_one, Matrix.trace_one, Fintype.card_fin]
  have hSimple : ∀ i, CategoryTheory.Simple (V i) := fun i => by
    rw [FDRep.simple_iff_end_is_rank_one]
    have hcomm_mat : ∀ f : V i ⟶ V i,
        LinearMap.toMatrix' f.hom.hom.hom =
          (LinearMap.toMatrix' f.hom.hom.hom 0 0) • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) :=
      fun f => by
        apply center_matrix_eq_smul
        intro B
        let x : MonoidAlgebra ℂ G := e.symm (Pi.single i B)
        have hprojB : projAlg i x = B := by
          simp [projAlg, x]
        have hcomm_g : ∀ g : G,
            projAlg i (MonoidAlgebra.single g 1) * LinearMap.toMatrix' f.hom.hom.hom =
            LinearMap.toMatrix' f.hom.hom.hom * projAlg i (MonoidAlgebra.single g 1) := fun g => by
          have hfg := congr_arg (fun m => m.hom.hom) (f.comm g)
          have hlin : f.hom.hom.hom.comp (repOf i g) = (repOf i g).comp f.hom.hom.hom := hfg
          have hmat := congr_arg LinearMap.toMatrix' hlin
          rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at hmat
          have hrep_mat : LinearMap.toMatrix' (repOf i g) = projAlg i (MonoidAlgebra.single g 1) :=
            LinearMap.toMatrix'_toLin' _
          rw [hrep_mat] at hmat
          exact hmat.symm
        rw [← hprojB, monoidAlgebra_sum_single G x, map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm_g g]
    let endEquiv : (V i ⟶ V i) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => LinearMap.toMatrix' f.hom.hom.hom 0 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun c =>
          { hom := CategoryTheory.InducedCategory.homMk
              (ModuleCat.ofHom (c • (LinearMap.id : (Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))))
            comm := fun g => by
              ext1
              apply LinearMap.ext
              intro v
              exact (map_smul (repOf i g) c v).symm }
        left_inv := fun f => by
          ext1
          ext1
          apply LinearMap.ext
          intro v
          have h := hcomm_mat f
          have hlin := congr_arg Matrix.toLin' h
          rw [Matrix.toLin'_toMatrix', map_smul, Matrix.toLin'_one] at hlin
          exact (LinearMap.congr_fun hlin v).symm
        right_inv := fun c => by
          change LinearMap.toMatrix'
            (c • (LinearMap.id : (Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))) 0 0 = c
          simp }
    rw [endEquiv.finrank_eq, Module.finrank_self]
  have hNonIso : ∀ i j, i ≠ j → IsEmpty (V i ≅ V j) := fun i j hij => by
    refine ⟨fun φ => ?_⟩
    let u : MonoidAlgebra ℂ G := e.symm (Pi.single i 1)
    let φlin : (Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin (d j) → ℂ) := FDRep.isoToLinearEquiv φ
    have hconj : ∀ g : G, φlin.toLinearMap.comp ((V i).ρ g) = ((V j).ρ g).comp φlin.toLinearMap :=
      fun g => by
        apply LinearMap.ext
        intro v
        have h := FDRep.Iso.conj_ρ φ g
        have hv := LinearMap.congr_fun h (φlin v)
        dsimp only [φlin] at hv ⊢
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply] at hv ⊢
        exact hv.symm
    have hsum : φlin.toLinearMap.comp (∑ g : G, u.coeff g • (V i).ρ g) =
        (∑ g : G, u.coeff g • (V j).ρ g).comp φlin.toLinearMap := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      exact LinearMap.congr_fun (hconj g) v
    have hL : (∑ g : G, u.coeff g • (V i).ρ g) = LinearMap.id := by
      have h1 : (∑ g : G, u.coeff g • (V i).ρ g) = Matrix.toLin' (projAlg i u) := by
        conv_rhs => rw [monoidAlgebra_sum_single G u, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, map_smul]; rfl
      rw [h1]
      have hpu : projAlg i u = 1 := by simp [projAlg, u]
      rw [hpu, Matrix.toLin'_one]
    have hR : (∑ g : G, u.coeff g • (V j).ρ g) = 0 := by
      have h1 : (∑ g : G, u.coeff g • (V j).ρ g) = Matrix.toLin' (projAlg j u) := by
        conv_rhs => rw [monoidAlgebra_sum_single G u, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, map_smul]; rfl
      rw [h1]
      have hpu : projAlg j u = 0 := by
        simp [projAlg, u, Pi.single_eq_of_ne (Ne.symm hij)]
      rw [hpu, map_zero]
    rw [hL, hR, LinearMap.comp_id, LinearMap.zero_comp] at hsum
    have hv0 : φlin (Pi.single 0 (1 : ℂ)) = 0 := LinearMap.congr_fun hsum (Pi.single 0 1)
    have hne : (Pi.single 0 (1 : ℂ) : Fin (d i) → ℂ) ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp at this
    exact hne (φlin.injective (by rw [hv0, map_zero]))
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have hOrthonorm : ∀ i j,
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (V i).character g * (V j).character g⁻¹ =
        if i = j then 1 else 0 := fun i j => by
    have := hSimple i
    have := hSimple j
    have h := FDRep.char_orthonormal (V i) (V j)
    rw [Nat.card_eq_fintype_card] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp [Nonempty.intro (CategoryTheory.Iso.refl _)]
    · have hne : ¬ Nonempty (V i ≅ V j) := not_nonempty_iff.mpr (hNonIso i j hij)
      simp [hij, hne]
  have hzEquiv_classSum : ∀ (c : ConjClasses G) (g : G), ConjClasses.mk g = c → ∀ i : Fin n,
      zEquiv ⟨classSum G c, classSum_mem_center G c⟩ i * (d i : ℂ) =
        ((Finset.univ.filter fun x : G => ConjClasses.mk x = c).card : ℂ) * (V i).character g := by
    intro c g hgc i
    have hmat := hcenter_mat ⟨classSum G c, classSum_mem_center G c⟩ i
    have htr := congr_arg Matrix.trace hmat
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at htr
    change (e (classSum G c) i 0 0) * (d i : ℂ) = _
    rw [mul_comm, ← htr]
    have hproj : e (classSum G c) i = projAlg i (classSum G c) := rfl
    rw [hproj, classSum, map_sum, Matrix.trace_sum]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
        (projAlg i (MonoidAlgebra.single x (1 : ℂ))).trace = (V i).character g := fun x hx => by
      rw [← hchar_eq]
      have hxc : ConjClasses.mk x = ConjClasses.mk g := (Finset.mem_filter.mp hx).2.trans hgc.symm
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxc.symm) with ⟨h, hh⟩
      rw [← hh]
      exact FDRep.char_conj (V i) g h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  let repC : ConjClasses G → G := fun c => Quotient.out c
  have hrepC : ∀ c : ConjClasses G, ConjClasses.mk (repC c) = c := fun c => Quotient.out_eq c
  let eC : Fin n ≃ ConjClasses G := (finCongr hn).trans (Fintype.equivFin (ConjClasses G)).symm
  let evalMat : Fin n → (Fin n → ℂ) := fun i k => (V i).character (repC (eC k))
  have hlinInd : LinearIndependent ℂ evalMat := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have hfun : ∀ g : G, ∑ i : Fin n, α i * (V i).character g = 0 := fun g => by
      let k := eC.symm (ConjClasses.mk g)
      have hek : eC k = ConjClasses.mk g := Equiv.apply_symm_apply eC _
      have hk := congr_fun hα k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalMat, hek] at hk
      convert hk using 2 with i
      have hconj : ConjClasses.mk g = ConjClasses.mk (repC (ConjClasses.mk g)) := by
        rw [hrepC]
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj.symm) with ⟨h, hh⟩
      have hch : (V i).character g = (V i).character (repC (ConjClasses.mk g)) := by
        conv_lhs => rw [← hh]
        exact FDRep.char_conj (V i) _ _
      rw [hch]
    have hsum0 : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin n, α i * (V i).character g) * (V j).character g⁻¹ = 0 := by
      simp [hfun]
    have hswap : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin n, α i * (V i).character g) * (V j).character g⁻¹ = α j := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i : Fin n,
          (Fintype.card G : ℂ)⁻¹ * ∑ g : G, α i * ((V i).character g * (V j).character g⁻¹) =
          if i = j then α i else 0 := fun i => by
        rw [← Finset.mul_sum, mul_left_comm, hOrthonorm i j]
        split_ifs <;> ring
      simp [hterm]
    rw [hswap] at hsum0
    exact hsum0
  let evalBasis : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hlinInd (by simp)
  have hevalBasis_apply : ∀ i : Fin n, evalBasis i = evalMat i := fun i => by
    simp [evalBasis]
  have hClassFunExpand : ∀ (f : G → ℂ), (∀ g h : G, f (h * g * h⁻¹) = f g) →
      f = ∑ i : Fin n,
        ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * (V i).character g⁻¹) • (V i).character := by
    intro f hf
    let v : Fin n → ℂ := fun k => f (repC (eC k))
    have hv : v = ∑ i : Fin n, (evalBasis.repr v i) • evalMat i := by
      simpa only [hevalBasis_apply] using (evalBasis.sum_repr v).symm
    have hf_eq : f = ∑ i : Fin n, (evalBasis.repr v i) • (V i).character := by
      ext g
      let k := eC.symm (ConjClasses.mk g)
      have hconj : ConjClasses.mk (repC (eC k)) = ConjClasses.mk g := by
        simp [k, hrepC]
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj) with ⟨h, hh⟩
      have hfg : f g = v k := by
        dsimp [v]; conv_lhs => rw [← hh]; exact hf _ _
      have hVg : ∀ i, (V i).character g = evalMat i k := fun i => by
        dsimp [evalMat]; conv_lhs => rw [← hh]; exact FDRep.char_conj (V i) _ _
      conv_lhs => rw [hfg, hv]
      simp [hVg]
    have hcoeff : ∀ j : Fin n,
        evalBasis.repr v j = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * (V j).character g⁻¹ := by
      intro j
      conv_rhs => rw [hf_eq]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i : Fin n,
          (Fintype.card G : ℂ)⁻¹ *
            ∑ g : G, evalBasis.repr v i * ((V i).character g * (V j).character g⁻¹) =
          if i = j then evalBasis.repr v i else 0 := fun i => by
        rw [← Finset.mul_sum, mul_left_comm, hOrthonorm i j]
        split_ifs <;> ring
      simp [hterm]
    conv_lhs => rw [hf_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeff i]
  have hCharSpan : ∀ W : FDRep ℂ G,
      W.character = ∑ i : Fin n, (Module.finrank ℂ (V i ⟶ W) : ℕ) • (V i).character := fun W => by
    have h := hClassFunExpand W.character (fun g k => FDRep.char_conj W g k)
    conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp := FDRep.scalar_product_char_eq_finrank_equivariant (V i) W
    rw [Nat.card_eq_fintype_card] at hsp
    rw [hsp, Nat.cast_smul_eq_nsmul]
  have hIrredInj : Function.Injective (fun i : Fin n =>
      (⟨(V i).character, ⟨V i, hSimple i, rfl⟩⟩ : irreducibleCharacters G)) := by
    intro i j hij
    have hch : (V i).character = (V j).character := congr_arg Subtype.val hij
    have h1 : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (V j).character g * (V j).character g⁻¹ = 1 := by
      simpa using hOrthonorm j j
    have h2 := hOrthonorm i j
    rw [hch, h1] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  have hIrredSurj : Function.Surjective (fun i : Fin n =>
      (⟨(V i).character, ⟨V i, hSimple i, rfl⟩⟩ : irreducibleCharacters G)) := by
    rintro ⟨χ, W, hSW, rfl⟩
    have hW := hCharSpan W
    have hnorm : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, W.character g * W.character g⁻¹ = 1 := by
      have := hSW
      have h := FDRep.char_orthonormal W W
      rw [Nat.card_eq_fintype_card, if_pos ⟨CategoryTheory.Iso.refl W⟩] at h
      exact h
    have hex : ∃ i : Fin n, Nonempty (V i ≅ W) := by
      by_contra hno
      push Not at hno
      have h0 : ∀ i : Fin n, Module.finrank ℂ (V i ⟶ W) = 0 := fun i => by
        have := hSimple i
        have := hSW
        rw [FDRep.finrank_hom_simple_simple, if_neg (not_nonempty_iff.mpr (hno i))]
      have hW0 : W.character = 0 := by simpa [h0] using hW
      rw [hW0] at hnorm
      simp at hnorm
    obtain ⟨i, ⟨iso⟩⟩ := hex
    refine ⟨i, Subtype.ext ?_⟩
    exact FDRep.char_iso iso
  let hIrredEquiv : Fin n ≃ irreducibleCharacters G :=
    Equiv.ofBijective _ ⟨hIrredInj, hIrredSurj⟩
  exact ⟨{
    n := n
    hn := hn
    d := d
    hd := hd
    hd_le := hd_le
    V := V
    hSimple := hSimple
    hCharOne := hCharOne
    hOrthonorm := hOrthonorm
    hIrredEquiv := hIrredEquiv
    hIrredEquiv_apply := fun _ => rfl
    zEquiv := zEquiv
    hzEquiv_classSum := hzEquiv_classSum
    hCharSpan := hCharSpan }⟩

noncomputable def buildGroupCharData : GroupCharData G :=
  Classical.choice (nonempty_groupCharData G)

omit [Fintype G] [DecidableEq G] in
lemma virtualCharacterRing_isClassFun (f : virtualCharacterRing G) (g h : G) :
    f.1 (h * g * h⁻¹) = f.1 g := by
  let S : Subring (G → ℂ) :=
    { carrier := {φ : G → ℂ | ∀ g h : G, φ (h * g * h⁻¹) = φ g}
      mul_mem' := fun ha hb g h => by simp [ha g h, hb g h]
      one_mem' := fun _ _ => rfl
      add_mem' := fun ha hb g h => by simp [ha g h, hb g h]
      zero_mem' := fun _ _ => rfl
      neg_mem' := fun ha g h => by simp [ha g h] }
  have hle : virtualCharacterRing G ≤ S := by
    apply Subring.closure_le.mpr
    rintro _ ⟨W, rfl⟩ g h
    exact FDRep.char_conj W g h
  exact hle f.2 g h

lemma virtualCharacterRing_basis_data (D : GroupCharData G) :
    ∃ (b : Module.Basis (Fin D.n) ℤ (virtualCharacterRing G)),
      (∀ i, (b i).1 = (D.V i).character) ∧
      (∀ (rep : Fin D.n → G), Function.Bijective (fun k => ConjClasses.mk (rep k)) →
        ∃ (pts : Fin D.n ≃ (virtualCharacterRing G →+* ℂ)),
          ∀ k f, pts k f = f.1 (rep k)) := by
  classical
  have hn_pos : 0 < D.n := by
    rw [D.hn]; exact Fintype.card_pos
  have : Nonempty (Fin D.n) := ⟨⟨0, hn_pos⟩⟩
  let gen : Fin D.n → virtualCharacterRing G := fun i =>
    ⟨(D.V i).character, Subring.subset_closure ⟨D.V i, rfl⟩⟩
  have hli : LinearIndependent ℤ gen := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have hfun : ∀ g : G, ∑ i : Fin D.n, (α i : ℂ) * (D.V i).character g = 0 := fun g => by
      have h1 := congr_fun (congr_arg Subtype.val hα) g
      simpa [gen, zsmul_eq_mul] using h1
    have h0 : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin D.n, (α i : ℂ) * (D.V i).character g) * (D.V j).character g⁻¹ = 0 := by
      simp [hfun]
    have hswap : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin D.n, (α i : ℂ) * (D.V i).character g) * (D.V j).character g⁻¹ =
        (α j : ℂ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i : Fin D.n,
          (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (α i : ℂ) * ((D.V i).character g * (D.V j).character g⁻¹) =
          if i = j then (α i : ℂ) else 0 := fun i => by
        rw [← Finset.mul_sum, mul_left_comm, D.hOrthonorm i j]
        split_ifs <;> ring
      simp [hterm]
    rw [hswap] at h0
    exact_mod_cast h0
  have hspan : Submodule.span ℤ (Set.range gen) = ⊤ := by
    let A : Submodule ℤ (G → ℂ) := Submodule.span ℤ (Set.range fun i : Fin D.n => (D.V i).character)
    have hW_mem : ∀ W : FDRep ℂ G, W.character ∈ A := fun W => by
      rw [D.hCharSpan W]
      refine Submodule.sum_mem A fun i _ => ?_
      exact Submodule.smul_of_tower_mem A _ (Submodule.subset_span ⟨i, rfl⟩)
    have hone : (1 : G → ℂ) ∈ A := by
      let triv : FDRep ℂ G := FDRep.of (Representation.trivial ℂ G ℂ)
      have htriv : triv.character = (1 : G → ℂ) := by
        ext g
        simp [triv, FDRep.character, Representation.trivial]
      rw [← htriv]
      exact hW_mem triv
    have hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩ y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩
          rw [← FDRep.char_tensor (D.V i) (D.V j)]
          exact hW_mem (D.V i ⊗ D.V j)
        · simp
        · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem A hu hv
        · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem A c hu
      · intro y _; simp
      · intro u v _ _ hu hv y hy; rw [add_mul]; exact Submodule.add_mem A (hu y hy) (hv y hy)
      · intro c u _ hu y hy; rw [smul_mul_assoc]; exact Submodule.smul_mem A c (hu y hy)
    let S : Subring (G → ℂ) :=
      { carrier := A
        mul_mem' := fun hx hy => hmul _ hx _ hy
        one_mem' := hone
        add_mem' := fun hx hy => Submodule.add_mem A hx hy
        zero_mem' := Submodule.zero_mem A
        neg_mem' := fun hx => Submodule.neg_mem A hx }
    have hle : virtualCharacterRing G ≤ S := by
      apply Subring.closure_le.mpr
      rintro _ ⟨W, rfl⟩
      exact hW_mem W
    have hA_le : ∀ u ∈ A, u ∈ virtualCharacterRing G := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩; exact Subring.subset_closure ⟨D.V i, rfl⟩
      · exact zero_mem _
      · intro _ _ _ _ ha hb; exact add_mem ha hb
      · intro c _ _ ha; exact zsmul_mem ha c
    rw [eq_top_iff]
    intro f _
    have hfA : f.1 ∈ A := hle f.2
    refine Submodule.span_induction (p := fun x hx =>
        ∀ (hmem : x ∈ virtualCharacterRing G), (⟨x, hmem⟩ : virtualCharacterRing G) ∈
          Submodule.span ℤ (Set.range gen)) ?_ ?_ ?_ ?_ hfA f.2
    · rintro _ ⟨i, rfl⟩ hmem
      exact Submodule.subset_span ⟨i, rfl⟩
    · intro hmem
      exact Submodule.zero_mem _
    · intro u v hu hv ihu ihv hmem
      exact Submodule.add_mem _ (ihu (hA_le u hu)) (ihv (hA_le v hv))
    · intro c u hu ihu hmem
      exact Submodule.smul_mem _ c (ihu (hA_le u hu))
  let b : Module.Basis (Fin D.n) ℤ (virtualCharacterRing G) := Module.Basis.mk hli hspan.ge
  have hb_apply : ∀ i : Fin D.n, (b i).1 = (D.V i).character := fun i => by
    simp [b, gen]
  refine ⟨b, hb_apply, ?_⟩
  intro rep hbij
  let evalMat : Fin D.n → (Fin D.n → ℂ) := fun i k => (D.V i).character (rep k)
  have hliC : LinearIndependent ℂ evalMat := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have hfun : ∀ g : G, ∑ i : Fin D.n, α i * (D.V i).character g = 0 := fun g => by
      obtain ⟨k, hk⟩ := hbij.2 (ConjClasses.mk g)
      have hval := congr_fun hα k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalMat] at hval
      convert hval using 2 with i
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hk) with ⟨h, hh⟩
      rw [← hh, FDRep.char_conj]
    have h0 : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin D.n, α i * (D.V i).character g) * (D.V j).character g⁻¹ = 0 := by
      simp [hfun]
    have hswap : (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ i : Fin D.n, α i * (D.V i).character g) * (D.V j).character g⁻¹ = α j := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ i : Fin D.n,
          (Fintype.card G : ℂ)⁻¹ * ∑ g : G, α i * ((D.V i).character g * (D.V j).character g⁻¹) =
          if i = j then α i else 0 := fun i => by
        rw [← Finset.mul_sum, mul_left_comm, D.hOrthonorm i j]
        split_ifs <;> ring
      simp [hterm]
    rw [hswap] at h0
    exact h0
  let evalBasis : Module.Basis (Fin D.n) ℂ (Fin D.n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hliC (by simp)
  have hevalBasis_apply : ∀ i : Fin D.n, evalBasis i = evalMat i := fun i => by
    simp [evalBasis]
  let evHom : Fin D.n → (virtualCharacterRing G →+* ℂ) := fun k =>
    { toFun := fun f => f.1 (rep k)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev_inj : Function.Injective evHom := by
    intro k₁ k₂ hk
    have hagree : ∀ i : Fin D.n, evalMat i k₁ = evalMat i k₂ := fun i => by
      have h := congr_arg (fun φ : virtualCharacterRing G →+* ℂ => φ (b i)) hk
      simpa [evHom, hb_apply, evalMat] using h
    have hall : ∀ v : Fin D.n → ℂ, v k₁ = v k₂ := fun v => by
      have hv := (evalBasis.sum_repr v).symm
      rw [hv]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hevalBasis_apply, hagree]
    have h1 := hall (Pi.single k₁ 1)
    by_contra hne
    simp [hne] at h1
  have hev_surj : Function.Surjective evHom := by
    intro φ
    let ψlin : (Fin D.n → ℂ) →ₗ[ℂ] ℂ :=
      evalBasis.constr ℂ (fun i => φ (b i))
    have hres : ∀ x : virtualCharacterRing G,
        (fun k => x.1 (rep k)) = ∑ i : Fin D.n, ((b.repr x i : ℤ) : ℂ) • evalMat i := fun x => by
      ext k
      have hx := (b.sum_repr x).symm
      have hxk := congr_arg (fun y : virtualCharacterRing G => y.1 (rep k)) hx
      simpa [hb_apply, evalMat, zsmul_eq_mul] using hxk
    have hψ_eval : ∀ x : virtualCharacterRing G, ψlin (fun k => x.1 (rep k)) = φ x := fun x => by
      rw [hres x, map_sum]
      have hx := (b.sum_repr x).symm
      conv_rhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hevalBasis_apply i, show ψlin (evalBasis i) = φ (b i) from
        Module.Basis.constr_basis evalBasis ℂ _ i, smul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hψ_one : ψlin 1 = 1 := by
      have h := hψ_eval 1
      rw [map_one] at h
      exact h
    let ψ : (Fin D.n → ℂ) →ₐ[ℂ] ℂ :=
      { toFun := ψlin
        map_one' := hψ_one
        map_zero' := ψlin.map_zero
        map_add' := ψlin.map_add
        map_mul' := fun u v => by
          have hu := (evalBasis.sum_repr u).symm
          have hv := (evalBasis.sum_repr v).symm
          rw [hu, hv, Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_smul_comm]
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hi : ψlin (evalBasis i) = φ (b i) := Module.Basis.constr_basis evalBasis ℂ _ i
          have hj : ψlin (evalBasis j) = φ (b j) := Module.Basis.constr_basis evalBasis ℂ _ j
          have hprod : evalBasis i * evalBasis j = fun k => (b i * b j).1 (rep k) := by
            ext k; simp [hevalBasis_apply, evalMat, hb_apply]
          simp only [map_smul, smul_eq_mul, hi, hj]
          rw [hprod, hψ_eval (b i * b j), map_mul]
          ring
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ_one, smul_eq_mul, mul_one]
          rfl }
    obtain ⟨k, hk, -⟩ := algHom_pi_complex_exists_unique ψ
    refine ⟨k, ?_⟩
    ext x
    have h := congr_arg (fun α : (Fin D.n → ℂ) →ₐ[ℂ] ℂ => α (fun j => x.1 (rep j))) hk
    simp only [Pi.evalAlgHom_apply] at h
    have h' : ψlin (fun j => x.1 (rep j)) = x.1 (rep k) := by simpa [ψ] using h
    rw [hψ_eval x] at h'
    exact h'.symm
  exact ⟨Equiv.ofBijective evHom ⟨hev_inj, hev_surj⟩, fun _ _ => rfl⟩

lemma characterTable_unique_of_equations (D : GroupCharData G)
    (rep : Fin D.n → G) (hbij : Function.Bijective (fun k => ConjClasses.mk (rep k)))
    (h0 : 0 < D.n) (hrep0 : rep ⟨0, h0⟩ = 1)
    (invIdx : Fin D.n → Fin D.n)
    (hinv : ∀ k, ConjClasses.mk (rep (invIdx k)) = ConjClasses.mk (rep k)⁻¹)
    (X : Fin D.n → Fin D.n → ℂ) (d' : Fin D.n → ℕ)
    (hdeg : ∀ j, 0 < d' j ∧ X j ⟨0, h0⟩ = (d' j : ℂ))
    (hcentral : ∀ j k₁ k₂ : Fin D.n,
      let s := fun k : Fin D.n =>
        ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)).card : ℂ)
      let a := fun k₁ k₂ k₃ : Fin D.n =>
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
          ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
          p.1 * p.2 = rep k₃).card : ℂ)
      (s k₁ * X j k₁) * (s k₂ * X j k₂) =
        (d' j : ℂ) * ∑ k₃ : Fin D.n, a k₁ k₂ k₃ * (s k₃ * X j k₃))
    (hnorm : ∀ j : Fin D.n,
      ∑ k : Fin D.n,
        ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)).card : ℂ) *
          X j k * X j (invIdx k) = (Fintype.card G : ℂ))
    (horth : ∀ j₁ j₂ : Fin D.n, j₁ ≠ j₂ →
      ∑ k : Fin D.n,
        ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)).card : ℂ) *
          X j₁ k * X j₂ (invIdx k) = 0) :
    ∃ π : Equiv.Perm (Fin D.n), ∀ j k : Fin D.n, X j k = (D.V (π j)).character (rep k) := by
  classical
  let eC : Fin D.n ≃ ConjClasses G := Equiv.ofBijective (fun k => ConjClasses.mk (rep k)) hbij
  let s : Fin D.n → ℂ := fun k =>
    ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)).card : ℂ)
  have hs_ne : ∀ k : Fin D.n, s k ≠ 0 := fun k => by
    dsimp [s]
    have hpos : 0 < (Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)).card :=
      Finset.card_pos.mpr ⟨rep k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hs0 : s ⟨0, h0⟩ = 1 := by
    dsimp [s]
    rw [hrep0]
    have hfilt : (Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (1 : G)) = {1} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ConjClasses.mk_eq_mk_iff_isConj]
      constructor
      · intro hc; rcases isConj_iff.mp hc with ⟨h, hh⟩; simp at hh; exact hh
      · rintro rfl; exact IsConj.refl 1
    rw [hfilt]; simp
  let K : Fin D.n → Subalgebra.center ℂ (MonoidAlgebra ℂ G) := fun k =>
    ⟨classSum G (eC k), classSum_mem_center G (eC k)⟩
  have hK0 : K ⟨0, h0⟩ = 1 := by
    apply Subtype.ext
    change classSum G (ConjClasses.mk (rep ⟨0, h0⟩)) = 1
    rw [hrep0, classSum_one]
  have hK_mul : ∀ k₁ k₂ : Fin D.n,
      K k₁ * K k₂ = ∑ k₃ : Fin D.n,
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
          ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
          p.1 * p.2 = rep k₃).card : ℂ) • K k₃ := fun k₁ k₂ => by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    change classSum G (eC k₁) * classSum G (eC k₂) = _
    have h := classSum_mul G (eC k₁) (eC k₂) (fun c => rep (eC.symm c)) (fun c => by
      change eC (eC.symm c) = c; exact Equiv.apply_symm_apply eC c)
    rw [h]
    refine Fintype.sum_equiv eC.symm
      (fun c : ConjClasses G =>
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = eC k₁ ∧ ConjClasses.mk p.2 = eC k₂ ∧
          p.1 * p.2 = rep (eC.symm c)).card : ℂ) • classSum G c)
      (fun k₃ : Fin D.n =>
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
          ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
          p.1 * p.2 = rep k₃).card : ℂ) • classSum G (eC k₃)) fun c => ?_
    rw [Equiv.apply_symm_apply]
    rfl
  let eLin : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (Fin D.n → ℂ) :=
    { toFun := fun z k => z.1.coeff (rep k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ∑ k : Fin D.n, f k • K k
      left_inv := fun z => by
        apply Subtype.ext
        apply MonoidAlgebra.coeff_injective
        ext g
        dsimp only
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [SetLike.val_smul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, K, classSum_coeff]
        let k := eC.symm (ConjClasses.mk g)
        rw [Finset.sum_eq_single k]
        · have hk : eC k = ConjClasses.mk g := Equiv.apply_symm_apply eC _
          rw [if_pos hk.symm, mul_one]
          rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hk) with ⟨h, hh⟩
          calc z.1.coeff (rep k) = z.1.coeff (h * rep k * h⁻¹) :=
                ((mem_center_iff_conj_inv G z.1).mp z.2 h (rep k)).symm
            _ = z.1.coeff g := by rw [hh]
        · intro l _ hlk
          have hne : ConjClasses.mk g ≠ eC l := fun heq => hlk (by
            apply eC.injective; rw [← heq]; exact (Equiv.apply_symm_apply eC _).symm)
          simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      right_inv := fun f => by
        ext k
        dsimp only
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [SetLike.val_smul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          MonoidAlgebra.coeff_smul_apply, smul_eq_mul, K, classSum_coeff]
        rw [Finset.sum_eq_single k]
        · change f k * (if eC k = eC k then 1 else 0) = f k
          simp
        · intro l _ hlk
          have hne : eC k ≠ eC l := fun heq => hlk (eC.injective heq).symm
          change f l * (if eC k = eC l then 1 else 0) = 0
          simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ _)) }
  let zBasis : Module.Basis (Fin D.n) ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :=
    Module.Basis.ofRepr (eLin.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin D.n)).symm)
  have hzBasis_apply : ∀ k : Fin D.n, zBasis k = K k := fun k => by
    change ∑ l : Fin D.n, (Finsupp.single k (1 : ℂ) l) • K l = K k
    simp [Finsupp.single_apply]
  have hrow_match : ∀ j : Fin D.n, ∃ t : Fin D.n, ∀ k : Fin D.n, X j k = (D.V t).character (rep k) := by
    intro j
    have hd_pos : 0 < d' j := (hdeg j).1
    have hd_ne : (d' j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let ωlin : Subalgebra.center ℂ (MonoidAlgebra ℂ G) →ₗ[ℂ] ℂ :=
      zBasis.constr ℂ (fun k => s k * X j k / (d' j : ℂ))
    have hωK : ∀ k : Fin D.n, ωlin (K k) = s k * X j k / (d' j : ℂ) := fun k => by
      rw [← hzBasis_apply k, Module.Basis.constr_basis]
    have hω1 : ωlin 1 = 1 := by
      rw [← hK0, hωK, hs0, (hdeg j).2, one_mul, div_self hd_ne]
    let ω : Subalgebra.center ℂ (MonoidAlgebra ℂ G) →ₐ[ℂ] ℂ :=
      { toFun := ωlin
        map_one' := hω1
        map_zero' := ωlin.map_zero
        map_add' := ωlin.map_add
        map_mul' := fun x y => by
          have hx := (zBasis.sum_repr x).symm
          have hy := (zBasis.sum_repr y).symm
          rw [hx, hy, Finset.sum_mul]
          simp_rw [Finset.mul_sum, smul_mul_smul_comm]
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          simp only [map_smul, smul_eq_mul, hzBasis_apply]
          rw [hK_mul k₁ k₂, map_sum]
          simp only [map_smul, smul_eq_mul, hωK]
          have hc := hcentral j k₁ k₂
          have hdiv : (s k₁ * X j k₁ / (d' j : ℂ)) * (s k₂ * X j k₂ / (d' j : ℂ)) =
              ∑ k₃ : Fin D.n,
                ((Finset.univ.filter fun p : G × G =>
                  ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
                  ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
                  p.1 * p.2 = rep k₃).card : ℂ) * (s k₃ * X j k₃ / (d' j : ℂ)) := by
            calc (s k₁ * X j k₁ / (d' j : ℂ)) * (s k₂ * X j k₂ / (d' j : ℂ))
                = ((s k₁ * X j k₁) * (s k₂ * X j k₂)) / ((d' j : ℂ) * (d' j : ℂ)) := by ring
              _ = ((d' j : ℂ) * ∑ k₃ : Fin D.n,
                    ((Finset.univ.filter fun p : G × G =>
                      ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
                      ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
                      p.1 * p.2 = rep k₃).card : ℂ) * (s k₃ * X j k₃)) /
                  ((d' j : ℂ) * (d' j : ℂ)) := by rw [hc]
              _ = (∑ k₃ : Fin D.n,
                    ((Finset.univ.filter fun p : G × G =>
                      ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
                      ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
                      p.1 * p.2 = rep k₃).card : ℂ) * (s k₃ * X j k₃)) / (d' j : ℂ) := by
                  rw [mul_div_mul_left _ _ hd_ne]
              _ = _ := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun k₃ _ => by ring
          rw [← hdiv]
          ring
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hω1, smul_eq_mul, mul_one]
          rfl }
    obtain ⟨t, ht, -⟩ := algHom_pi_complex_exists_unique (ω.comp D.zEquiv.symm.toAlgHom)
    have hscale : ∀ k : Fin D.n, X j k = ((d' j : ℂ) / (D.d t : ℂ)) * (D.V t).character (rep k) := by
      intro k
      have htk := congr_arg (fun α : (Fin D.n → ℂ) →ₐ[ℂ] ℂ => α (D.zEquiv (K k))) ht
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
        Pi.evalAlgHom_apply] at htk
      have hωeval : ω (K k) = s k * X j k / (d' j : ℂ) := hωK k
      rw [hωeval] at htk
      have hzk := D.hzEquiv_classSum (eC k) (rep k) rfl t
      have hdt_ne : (D.d t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.hd t).out
      have hsk_ne : s k ≠ 0 := hs_ne k
      have hzk' : D.zEquiv (K k) t = s k * (D.V t).character (rep k) / (D.d t : ℂ) :=
        eq_div_of_mul_eq hdt_ne hzk
      rw [hzk'] at htk
      field_simp [hsk_ne, hd_ne, hdt_ne] at htk ⊢
      linear_combination htk
    have hV_norm : ∑ k : Fin D.n, s k * (D.V t).character (rep k) * (D.V t).character (rep (invIdx k)) =
        (Fintype.card G : ℂ) := by
      have h1 := D.hOrthonorm t t
      rw [if_pos rfl] at h1
      have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : ∑ g : G, (D.V t).character g * (D.V t).character g⁻¹ = (Fintype.card G : ℂ) := by
        rw [inv_mul_eq_one₀ hcard_ne] at h1
        exact h1.symm
      rw [← h2]
      have hpart : (∑ g : G, (D.V t).character g * (D.V t).character g⁻¹) =
          ∑ k : Fin D.n, ∑ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)),
            (D.V t).character g * (D.V t).character g⁻¹ := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext g
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          obtain ⟨k, hk⟩ := hbij.2 (ConjClasses.mk g)
          exact ⟨k, hk.symm⟩
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g hg₁ hg₂
          have h1' := (Finset.mem_filter.mp hg₁).2
          have h2' := (Finset.mem_filter.mp hg₂).2
          exact hne (hbij.1 (h1'.symm.trans h2'))
      rw [hpart]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k)),
          (D.V t).character g * (D.V t).character g⁻¹ =
            (D.V t).character (rep k) * (D.V t).character (rep (invIdx k)) := fun g hg => by
        have hgk : ConjClasses.mk g = ConjClasses.mk (rep k) := (Finset.mem_filter.mp hg).2
        rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgk.symm) with ⟨h, hh⟩
        have hinv_conj : ConjClasses.mk g⁻¹ = ConjClasses.mk (rep (invIdx k)) := by
          rw [hinv k, ConjClasses.mk_eq_mk_iff_isConj]
          rw [← hh]
          refine isConj_iff.mpr ⟨h⁻¹, ?_⟩
          simp [mul_assoc]
        rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hinv_conj.symm) with ⟨h', hh'⟩
        have hc1 : (D.V t).character g = (D.V t).character (rep k) := by
          rw [← hh, FDRep.char_conj]
        have hc2 : (D.V t).character g⁻¹ = (D.V t).character (rep (invIdx k)) := by
          rw [← hh', FDRep.char_conj]
        rw [hc1, hc2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hratio : ((d' j : ℂ) / (D.d t : ℂ)) ^ 2 = 1 := by
      have hn := hnorm j
      have hn' : ∑ k : Fin D.n, s k * X j k * X j (invIdx k) =
          ((d' j : ℂ) / (D.d t : ℂ)) ^ 2 *
            ∑ k : Fin D.n, s k * (D.V t).character (rep k) * (D.V t).character (rep (invIdx k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hscale k, hscale (invIdx k)]
        ring
      rw [hn', hV_norm] at hn
      have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_right_cancel₀ hcard_ne (by simpa using hn)
    have hdeq : d' j = D.d t := by
      have hdt_ne : (D.d t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.hd t).out
      have hsq : ((d' j : ℕ) : ℂ) ^ 2 = ((D.d t : ℕ) : ℂ) ^ 2 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hdt_ne)] at hratio
        exact hratio
      have hsqN : d' j * d' j = D.d t * D.d t := by
        have : ((d' j * d' j : ℕ) : ℂ) = ((D.d t * D.d t : ℕ) : ℂ) := by
          simpa [pow_two] using hsq
        exact_mod_cast this
      nlinarith
    refine ⟨t, fun k => ?_⟩
    rw [hscale k, hdeq, div_self (Nat.cast_ne_zero.mpr (D.hd t).out), one_mul]
  choose π hπ using hrow_match
  have hπ_inj : Function.Injective π := by
    intro j₁ j₂ h12
    by_contra hne
    have h0' := horth j₁ j₂ hne
    have hEq : ∀ k, X j₂ k = X j₁ k := fun k => by rw [hπ j₂ k, hπ j₁ k, h12]
    have h1' : ∑ k : Fin D.n, s k * X j₁ k * X j₂ (invIdx k) = (Fintype.card G : ℂ) := by
      convert hnorm j₁ using 2 with k
      rw [hEq (invIdx k)]
    rw [h1'] at h0'
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero h0'
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj), hπ⟩

end GroupCenterAndIrreps

/-! ### Part 2: Landau bound and realizability characterization -/

section LandauAndRealizability

lemma landau_egyptian {r : ℕ} (x : Fin r → ℕ) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i : Fin r, (1 : ℚ) / (x i : ℚ) = 1) :
    ∀ i : Fin r, x i ≤ r ^ (2 ^ (r - 1)) := by
  have hr_pos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hsum
  let σ : Equiv.Perm (Fin r) := Tuple.sort x
  let y : Fin r → ℕ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hy_pos : ∀ i, 0 < y i := fun i => hx (σ i)
  have hy_sum : ∑ i : Fin r, (1 : ℚ) / (y i : ℚ) = 1 :=
    (Equiv.sum_comp σ (fun i => (1 : ℚ) / (x i : ℚ))).trans hsum
  have hbound : ∀ k : ℕ, (hk : k < r) → y ⟨k, hk⟩ ≤ r ^ (2 ^ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let P : ℕ := ∏ j : Fin k, y ⟨j.val, lt_trans j.isLt hk⟩
      have hP_pos : 0 < P := Finset.prod_pos fun j _ => hy_pos _
      have hP_le : P ≤ r ^ (2 ^ k - 1) := by
        have h1 : P ≤ ∏ j : Fin k, r ^ (2 ^ j.val) :=
          Finset.prod_le_prod' fun j _ => ih j.val j.isLt (lt_trans j.isLt hk)
        have h2 : ∏ j : Fin k, r ^ (2 ^ j.val) = r ^ (∑ j : Fin k, 2 ^ j.val) := by
          rw [Finset.prod_pow_eq_pow_sum]
        have h3 : ∑ j : Fin k, 2 ^ j.val = 2 ^ k - 1 := by
          rw [Fin.sum_univ_eq_sum_range]
          clear h1 h2 P hP_pos ih hk
          induction k with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
        rw [h2, h3] at h1
        exact h1
      let tailFin : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => k ≤ j.val)
      let headFin : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < k)
      have hsplit : ∑ j ∈ headFin, (1 : ℚ) / (y j : ℚ) +
          ∑ j ∈ tailFin, (1 : ℚ) / (y j : ℚ) = 1 := by
        refine Eq.trans ?_ hy_sum
        rw [← Finset.sum_union]
        · congr 1
          ext j
          simp only [Finset.mem_union, headFin, tailFin, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact lt_or_ge j.val k
        · rw [Finset.disjoint_left]
          intro j hj1 hj2
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          omega
      let S : ℚ := ∑ j ∈ tailFin, (1 : ℚ) / (y j : ℚ)
      have hS_pos : 0 < S := by
        refine Finset.sum_pos' (fun j _ => by positivity) ⟨⟨k, hk⟩, ?_, ?_⟩
        · simp [tailFin]
        · have := hy_pos ⟨k, hk⟩; positivity
      have hPS_ge_one : (1 : ℚ) ≤ (P : ℚ) * S := by
        have hhead_eq : ∑ j ∈ headFin, (1 : ℚ) / (y j : ℚ) =
            ∑ j : Fin k, (1 : ℚ) / (y ⟨j.val, lt_trans j.isLt hk⟩ : ℚ) := by
          refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
          · intro j _; exact ⟨⟨j.val, lt_trans j.isLt hk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          · intro _ _; rfl
        have hPS_eq : (P : ℚ) * S =
            (P : ℚ) - ∑ j : Fin k, ((P / y ⟨j.val, lt_trans j.isLt hk⟩ : ℕ) : ℚ) := by
          have hS_sub : S = 1 - ∑ j : Fin k, (1 : ℚ) / (y ⟨j.val, lt_trans j.isLt hk⟩ : ℚ) := by
            linarith [hsplit, hhead_eq]
          rw [hS_sub, mul_sub, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdvd : y ⟨j.val, lt_trans j.isLt hk⟩ ∣ P :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          have hpos : (y ⟨j.val, lt_trans j.isLt hk⟩ : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (hy_pos _).ne'
          rw [mul_one_div, div_eq_iff hpos]
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        let M : ℕ := ∑ j : Fin k, P / y ⟨j.val, lt_trans j.isLt hk⟩
        have hPS_pos : (0 : ℚ) < (P : ℚ) - (M : ℚ) := by
          have hM : (M : ℚ) = ∑ j : Fin k, ((P / y ⟨j.val, lt_trans j.isLt hk⟩ : ℕ) : ℚ) := by
            push_cast [M]; rfl
          rw [← hM] at hPS_eq
          rw [← hPS_eq]
          positivity
        have hMP : M < P := by
          have : (M : ℚ) < (P : ℚ) := sub_pos.mp hPS_pos
          exact_mod_cast this
        have hge : (1 : ℕ) ≤ P - M := by omega
        have hPS_nat : (P : ℚ) * S = ((P - M : ℕ) : ℚ) := by
          rw [Nat.cast_sub (le_of_lt hMP), hPS_eq]
          push_cast [M]; rfl
        rw [hPS_nat]
        exact_mod_cast hge
      have hS_le : S ≤ (r : ℚ) / (y ⟨k, hk⟩ : ℚ) := by
        have h1 : S ≤ ∑ _j ∈ tailFin, (1 : ℚ) / (y ⟨k, hk⟩ : ℚ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : (⟨k, hk⟩ : Fin r) ≤ j := (Finset.mem_filter.mp hj).2
          have hyle : (y ⟨k, hk⟩ : ℚ) ≤ (y j : ℚ) := Nat.cast_le.mpr (hy_mono hjk)
          have hyk_pos : (0 : ℚ) < (y ⟨k, hk⟩ : ℚ) := Nat.cast_pos.mpr (hy_pos _)
          exact one_div_le_one_div_of_le hyk_pos hyle
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h1
        have hcard : tailFin.card ≤ r := by
          calc tailFin.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
            _ = r := Fintype.card_fin r
        have h2 : (tailFin.card : ℚ) / (y ⟨k, hk⟩ : ℚ) ≤ (r : ℚ) / (y ⟨k, hk⟩ : ℚ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        exact h1.trans h2
      have hmul_le : (y ⟨k, hk⟩ : ℚ) ≤ (P : ℚ) * (r : ℚ) := by
        have hyk_pos : (0 : ℚ) < (y ⟨k, hk⟩ : ℚ) := Nat.cast_pos.mpr (hy_pos _)
        have h1 : (1 : ℚ) ≤ (P : ℚ) * ((r : ℚ) / (y ⟨k, hk⟩ : ℚ)) :=
          hPS_ge_one.trans (mul_le_mul_of_nonneg_left hS_le (by positivity))
        rw [mul_div_assoc', le_div_iff₀ hyk_pos, one_mul] at h1
        exact h1
      have hmul_nat : y ⟨k, hk⟩ ≤ r * P := by
        have : (y ⟨k, hk⟩ : ℚ) ≤ ((r * P : ℕ) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      calc y ⟨k, hk⟩ ≤ r * P := hmul_nat
        _ ≤ r * r ^ (2 ^ k - 1) := Nat.mul_le_mul_left r hP_le
        _ = r ^ (1 + (2 ^ k - 1)) := by rw [pow_add, pow_one]
        _ = r ^ (2 ^ k) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [show 1 + (2 ^ k - 1) = 2 ^ k by omega]
  intro i
  let j := σ.symm i
  have hle : y j ≤ y ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ :=
    hy_mono (show j.val ≤ r - 1 by omega)
  have htop := hbound (r - 1) (Nat.sub_lt hr_pos Nat.one_pos)
  have hxi : x i = y j := by simp [y, j]
  rw [hxi]
  exact hle.trans htop

lemma landau_group_bound (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    0 < Fintype.card G ∧
      Fintype.card G ≤ (Fintype.card (ConjClasses G)) ^ (2 ^ (Fintype.card (ConjClasses G) - 1)) := by
  classical
  refine ⟨Fintype.card_pos, ?_⟩
  let r := Fintype.card (ConjClasses G)
  let eC : Fin r ≃ ConjClasses G := (Fintype.equivFin (ConjClasses G)).symm
  let rep : Fin r → G := fun i => Quotient.out (eC i)
  have hrep : ∀ i, ConjClasses.mk (rep i) = eC i := fun i => Quotient.out_eq (eC i)
  let x : Fin r → ℕ := fun i => (Finset.univ.filter fun h : G => h * rep i = rep i * h).card
  have hx_pos : ∀ i, 0 < x i := fun i =>
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hsum_card : ∑ i : Fin r,
      (Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep i)).card =
      Fintype.card G := by
    rw [← Finset.card_biUnion]
    · rw [show (Finset.univ.biUnion fun i : Fin r =>
          Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep i)) =
          Finset.univ from by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        refine ⟨eC.symm (ConjClasses.mk g), ?_⟩
        rw [hrep, Equiv.apply_symm_apply]]
      exact Finset.card_univ
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hgi hgj
      have h1 := (Finset.mem_filter.mp hgi).2
      have h2 := (Finset.mem_filter.mp hgj).2
      rw [hrep i] at h1
      rw [hrep j] at h2
      exact hij (eC.injective (h1.symm.trans h2))
  have hsum_q : ∑ i : Fin r, (1 : ℚ) / (x i : ℚ) = 1 := by
    have hcard_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hterm : ∀ i : Fin r, (1 : ℚ) / (x i : ℚ) =
        ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep i)).card : ℚ) /
          (Fintype.card G : ℚ) := fun i => by
      have hcm := card_conjClass_mul_centralizer G (rep i)
      have hxne : (x i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hx_pos i).ne'
      rw [div_eq_div_iff hxne hcard_ne, one_mul]
      exact_mod_cast hcm.symm
    simp_rw [hterm]
    rw [← Finset.sum_div, div_eq_one_iff_eq hcard_ne]
    exact_mod_cast hsum_card
  let i0 : Fin r := eC.symm (ConjClasses.mk (1 : G))
  have hrep0 : rep i0 = 1 := by
    have h1 : ConjClasses.mk (rep i0) = ConjClasses.mk (1 : G) := by
      rw [hrep i0, Equiv.apply_symm_apply]
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h1) with ⟨h, hh⟩
    simp at hh
    exact hh
  have hx0 : x i0 = Fintype.card G := by
    dsimp [x]
    rw [hrep0]
    simp
  rw [← hx0]
  exact landau_egyptian x hx_pos hsum_q i0

noncomputable def virtualCharacterRingEquivOfMulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : virtualCharacterRing G ≃+* virtualCharacterRing H := by
  let pushRing : (G → ℂ) ≃+* (H → ℂ) :=
    { toFun := fun f h => f (e.symm h)
      invFun := fun f g => f (e g)
      left_inv := fun f => by ext g; simp
      right_inv := fun f => by ext h; simp
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hmap_char : ∀ V : FDRep ℂ G,
      ∃ W : FDRep ℂ H, W.character = pushRing V.character := fun V => by
    let ρ' : Representation ℂ H V := V.ρ.comp e.symm.toMonoidHom
    refine ⟨FDRep.of ρ', ?_⟩
    ext h
    rfl
  have hmap_char_symm : ∀ W : FDRep ℂ H,
      ∃ V : FDRep ℂ G, V.character = pushRing.symm W.character := fun W => by
    let ρ' : Representation ℂ G W := W.ρ.comp e.toMonoidHom
    refine ⟨FDRep.of ρ', ?_⟩
    ext g
    rfl
  have hmem : ∀ f ∈ virtualCharacterRing G, pushRing f ∈ virtualCharacterRing H := by
    intro f hf
    have hle : virtualCharacterRing G ≤
        (virtualCharacterRing H).comap pushRing.toRingHom := by
      apply Subring.closure_le.mpr
      rintro _ ⟨V, rfl⟩
      obtain ⟨W, hW⟩ := hmap_char V
      change pushRing V.character ∈ virtualCharacterRing H
      rw [← hW]
      exact Subring.subset_closure ⟨W, rfl⟩
    exact hle hf
  have hmem_symm : ∀ f ∈ virtualCharacterRing H, pushRing.symm f ∈ virtualCharacterRing G := by
    intro f hf
    have hle : virtualCharacterRing H ≤
        (virtualCharacterRing G).comap pushRing.symm.toRingHom := by
      apply Subring.closure_le.mpr
      rintro _ ⟨W, rfl⟩
      obtain ⟨V, hV⟩ := hmap_char_symm W
      change pushRing.symm W.character ∈ virtualCharacterRing G
      rw [← hV]
      exact Subring.subset_closure ⟨V, rfl⟩
    exact hle hf
  exact
    { toFun := fun f => ⟨pushRing f.1, hmem f.1 f.2⟩
      invFun := fun f => ⟨pushRing.symm f.1, hmem_symm f.1 f.2⟩
      left_inv := fun f => Subtype.ext (pushRing.symm_apply_apply f.1)
      right_inv := fun f => Subtype.ext (pushRing.apply_symm_apply f.1)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

lemma characterTableMatch_iff_ringEquiv {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) (G : Type) [Group G] [Fintype G] :
    characterTableMatch b G ↔ Nonempty (R ≃+* virtualCharacterRing G) := by
  classical
  let D := buildGroupCharData G
  obtain ⟨bG, hbG_val, hbG_pts⟩ := virtualCharacterRing_basis_data G D
  constructor
  · rintro ⟨points, representatives, characters, hbij, σ, hspan⟩
    have hrn : r = D.n := by
      have h1 : Fintype.card (Fin r) = Fintype.card (Fin D.n) :=
        Fintype.card_congr (characters.trans D.hIrredEquiv.symm)
      simpa using h1
    let resG : virtualCharacterRing G →+* (Fin r → ℂ) :=
      { toFun := fun f i => f.1 (representatives i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hresG_inj : Function.Injective resG := by
      intro f₁ f₂ h12
      apply Subtype.ext
      ext g
      obtain ⟨i, hi⟩ := hbij.2 (ConjClasses.mk g)
      rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hi) with ⟨h, hh⟩
      have h1 := virtualCharacterRing_isClassFun G f₁ (representatives i) h
      have h2 := virtualCharacterRing_isClassFun G f₂ (representatives i) h
      rw [hh] at h1 h2
      rw [h1, h2]
      exact congr_fun h12 i
    let evalR : R →+* (Fin r → ℂ) :=
      { toFun := fun x i => points (σ i) x
        map_one' := by ext i; exact map_one _
        map_mul' := fun x y => by ext i; exact map_mul _ x y
        map_zero' := by ext i; exact map_zero _
        map_add' := fun x y => by ext i; exact map_add _ x y }
    have hrange_evalR : Set.range evalR =
        (Submodule.span ℤ (Set.range fun j : Fin r => fun i : Fin r => points (σ i) (b j)) :
          Set (Fin r → ℂ)) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        rw [← b.sum_repr x, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [map_zsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩
        · exact ⟨0, map_zero evalR⟩
        · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add evalR x y⟩
        · rintro c _ _ ⟨x, rfl⟩; exact ⟨c • x, map_zsmul evalR c x⟩
    have hrange_resG : Set.range resG =
        (Submodule.span ℤ (Set.range fun j : Fin r => fun i : Fin r =>
          (characters j).val (representatives i)) : Set (Fin r → ℂ)) := by
      ext v
      constructor
      · rintro ⟨f, rfl⟩
        rw [← bG.sum_repr f, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_zsmul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨characters.symm (D.hIrredEquiv t), ?_⟩
        ext i
        simp [resG, hbG_val t, D.hIrredEquiv_apply t]
      · intro hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          let t := D.hIrredEquiv.symm (characters j)
          refine ⟨bG t, ?_⟩
          ext i
          have hch : (bG t).1 = (characters j).val := by
            rw [hbG_val t, ← D.hIrredEquiv_apply t]
            simp [t]
          exact congr_fun hch (representatives i)
        · exact ⟨0, map_zero resG⟩
        · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add resG x y⟩
        · rintro c _ _ ⟨x, rfl⟩; exact ⟨c • x, map_zsmul resG c x⟩
    have hrange_eq : Set.range evalR = Set.range resG := by
      rw [hrange_evalR, hrange_resG, hspan]
    have hlift : ∀ x : R, ∃ f : virtualCharacterRing G, resG f = evalR x := fun x => by
      have hx : evalR x ∈ Set.range resG := hrange_eq ▸ ⟨x, rfl⟩
      exact hx
    choose φ_fn hφ_fn using hlift
    let φ : R →+* virtualCharacterRing G :=
      { toFun := φ_fn
        map_one' := hresG_inj (by rw [hφ_fn, map_one, map_one])
        map_mul' := fun x y => hresG_inj (by rw [hφ_fn, map_mul, map_mul, hφ_fn, hφ_fn])
        map_zero' := hresG_inj (by rw [hφ_fn, map_zero, map_zero])
        map_add' := fun x y => hresG_inj (by rw [hφ_fn, map_add, map_add, hφ_fn, hφ_fn]) }
    have hφ_surj : Function.Surjective φ := fun f => by
      have hf : resG f ∈ Set.range evalR := hrange_eq.symm ▸ ⟨f, rfl⟩
      rcases hf with ⟨x, hx⟩
      exact ⟨x, hresG_inj (by rw [show φ x = φ_fn x from rfl, hφ_fn x, hx])⟩
    have hφ_inj : Function.Injective φ := by
      let bG' : Module.Basis (Fin r) ℤ (virtualCharacterRing G) := bG.reindex (finCongr hrn.symm)
      let fEq : (Fin r →₀ ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)
      let φLin : R →ₗ[ℤ] virtualCharacterRing G := φ.toAddMonoidHom.toIntLinearMap
      let T : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
        fEq.toLinearMap.comp (bG'.repr.toLinearMap.comp (φLin.comp (b.repr.symm.toLinearMap.comp fEq.symm.toLinearMap)))
      have hT_surj : Function.Surjective T := fun w => by
        obtain ⟨x, hx⟩ := hφ_surj (bG'.repr.symm (fEq.symm w))
        refine ⟨fEq (b.repr x), ?_⟩
        simp [T, φLin, hx]
      choose s_vec hs_vec using fun j : Fin r => hT_surj ((Pi.basisFun ℤ (Fin r)) j)
      let S : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
        (Pi.basisFun ℤ (Fin r)).constr ℤ s_vec
      have hTS : T.comp S = LinearMap.id := by
        apply (Pi.basisFun ℤ (Fin r)).ext
        intro j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, S, Module.Basis.constr_basis]
        exact hs_vec j
      have hM : LinearMap.toMatrix' T * LinearMap.toMatrix' S = 1 := by
        rw [← LinearMap.toMatrix'_comp, hTS, LinearMap.toMatrix'_id]
      have hM' : LinearMap.toMatrix' S * LinearMap.toMatrix' T = 1 :=
        matrix_mul_eq_one_comm _ _ hM
      have hST : S.comp T = LinearMap.id := by
        apply LinearMap.toMatrix'.injective
        rw [LinearMap.toMatrix'_comp, hM', LinearMap.toMatrix'_id]
      have hT_inj : Function.Injective T := fun u v huv => by
        have h := congr_arg S huv
        have h1 := LinearMap.congr_fun hST u
        have h2 := LinearMap.congr_fun hST v
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
        rw [← h1, ← h2, h]
      intro x y hxy
      have hTxy : T (fEq (b.repr x)) = T (fEq (b.repr y)) := by
        simp [T, φLin, hxy]
      exact b.repr.injective (fEq.injective (hT_inj hTxy))
    exact ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩
  · rintro ⟨eR⟩
    let eLin : R ≃ₗ[ℤ] virtualCharacterRing G := eR.toAddEquiv.toIntLinearEquiv
    have hrn : r = D.n := by
      have h1 : Module.finrank ℤ R = r := by
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      have h2 : Module.finrank ℤ (virtualCharacterRing G) = D.n := by
        rw [Module.finrank_eq_card_basis bG, Fintype.card_fin]
      rw [← h1, eLin.finrank_eq, h2]
    let eC : Fin D.n ≃ ConjClasses G :=
      (finCongr D.hn).trans (Fintype.equivFin (ConjClasses G)).symm
    let repD : Fin D.n → G := fun i => Quotient.out (eC i)
    have hbijD : Function.Bijective (fun i => ConjClasses.mk (repD i)) := by
      have h : (fun i => ConjClasses.mk (repD i)) = eC := by
        ext i; exact Quotient.out_eq (eC i)
      rw [h]; exact eC.bijective
    obtain ⟨ptsG, hptsG⟩ := hbG_pts repD hbijD
    let eqr : Fin r ≃ Fin D.n := finCongr hrn
    let points : Fin r ≃ (R →+* ℂ) :=
      { toFun := fun i => (ptsG (eqr i)).comp eR.toRingHom
        invFun := fun φ => eqr.symm (ptsG.symm (φ.comp eR.symm.toRingHom))
        left_inv := fun i => by
          dsimp only
          have hcomp : ((ptsG (eqr i)).comp eR.toRingHom).comp eR.symm.toRingHom = ptsG (eqr i) := by
            ext x; simp
          rw [hcomp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        right_inv := fun φ => by
          ext x; simp }
    let representatives : Fin r → G := fun i => repD (eqr i)
    let characters : Fin r ≃ irreducibleCharacters G := eqr.trans D.hIrredEquiv
    have hbij : Function.Bijective (fun i => ConjClasses.mk (representatives i)) :=
      hbijD.comp eqr.bijective
    refine ⟨points, representatives, characters, hbij, Equiv.refl (Fin r), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have he : eR (b j) = ∑ t : Fin D.n, bG.repr (eR (b j)) t • bG t :=
        (bG.sum_repr (eR (b j))).symm
      have hvec : (fun i : Fin r => points (Equiv.refl (Fin r) i) (b j)) =
          ∑ t : Fin D.n, bG.repr (eR (b j)) t •
            (fun i : Fin r => (characters (eqr.symm t)).val (representatives i)) := by
        ext i
        simp only [Equiv.refl_apply, points, Equiv.coe_fn_mk, RingHom.comp_apply,
          hptsG, Finset.sum_apply, zsmul_eq_mul, characters, Equiv.trans_apply,
          Equiv.apply_symm_apply, D.hIrredEquiv_apply, representatives]
        change (eR (b j)).1 (repD (eqr i)) = _
        conv_lhs => rw [he]
        simp [hbG_val, zsmul_eq_mul]
      rw [hvec]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨eqr.symm t, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      let x : R := eR.symm (bG (eqr j))
      have hx : x = ∑ k : Fin r, b.repr x k • b k := (b.sum_repr x).symm
      have hvec : (fun i : Fin r => (characters j).val (representatives i)) =
          ∑ k : Fin r, b.repr x k • (fun i : Fin r => points (Equiv.refl (Fin r) i) (b k)) := by
        ext i
        simp only [Equiv.refl_apply, points, Equiv.coe_fn_mk, RingHom.comp_apply,
          hptsG, Finset.sum_apply, zsmul_eq_mul, characters, Equiv.trans_apply,
          D.hIrredEquiv_apply, representatives]
        have h1 : (D.V (eqr j)).character (repD (eqr i)) = (eR x).1 (repD (eqr i)) := by
          simp [x, hbG_val]
        rw [h1]
        conv_lhs => rw [hx, map_sum]
        simp [zsmul_eq_mul]
      rw [hvec]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨k, rfl⟩

lemma exists_boundedMatch_of_group {R : Type*} [CommRing R] {G : Type} [Group G] [Fintype G]
    (eR : R ≃+* virtualCharacterRing G) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b := by
  classical
  let m := Fintype.card G
  let eqG : G ≃ Fin m := Fintype.equivFin G
  let grpFin : Group (Fin m) := Equiv.group eqG.symm
  have hmul : ∀ a b : G, eqG (a * b) = grpFin.mul (eqG a) (eqG b) := fun a b => by
    change eqG (a * b) = eqG (eqG.symm (eqG a) * eqG.symm (eqG b))
    simp
  let mulEq : @MulEquiv G (Fin m) _ grpFin.toMul := @MulEquiv.mk G (Fin m) _ grpFin.toMul eqG hmul
  let eR' : R ≃+* @virtualCharacterRing (Fin m) grpFin :=
    eR.trans (@virtualCharacterRingEquivOfMulEquiv G (Fin m) _ grpFin mulEq)
  let D := @buildGroupCharData (Fin m) grpFin inferInstance inferInstance
  obtain ⟨bG, -, -⟩ := @virtualCharacterRing_basis_data (Fin m) grpFin inferInstance inferInstance D
  let b : Module.Basis (Fin D.n) ℤ R :=
    bG.map eR'.symm.toAddEquiv.toIntLinearEquiv
  have hland := @landau_group_bound (Fin m) grpFin inferInstance inferInstance
  rw [Fintype.card_fin, ← D.hn] at hland
  refine ⟨D.n, b, m, hland.1, hland.2, grpFin, ?_⟩
  exact (@characterTableMatch_iff_ringEquiv D.n R _ b (Fin m) grpFin inferInstance).mpr ⟨eR'⟩

lemma realizable_iff_exists_boundedMatch (R : Type*) [CommRing R] :
    realizable R ↔ ∃ (r : ℕ) (b : Module.Basis (Fin r) ℤ R), boundedMatch b := by
  constructor
  · rintro ⟨G, hG, hF, ⟨eR⟩⟩
    exact @exists_boundedMatch_of_group R _ G hG hF eR
  · rintro ⟨r, b, m, -, -, grpFin, hmatch⟩
    obtain ⟨eR⟩ := (@characterTableMatch_iff_ringEquiv r R _ b (Fin m) grpFin inferInstance).mp hmatch
    exact ⟨Fin m, grpFin, inferInstance, ⟨eR⟩⟩

end LandauAndRealizability

/-! ### Part 3: Primitive recursive arithmetic and cyclotomic polynomials -/

section PrimrecHelpers

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  ((Primrec.nat_iff.mpr Nat.Primrec.pow).comp Primrec₂.natPair).to₂.of_eq fun a b => by
    simp [Nat.unpaired]

lemma primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂.of_eq
    fun a b => by
      dsimp
      by_cases h : a ≤ b
      · rw [if_pos h, max_eq_right h]
      · rw [if_neg h, max_eq_left (le_of_not_ge h)]

lemma primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.mp <| Primrec.nat_double.of_eq fun n => by
    change 2 * n = Equiv.intEquivNat (Int.ofNat n)
    rfl

lemma primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp <| Primrec.nat_double_succ.of_eq fun n => by
    change 2 * n + 1 = Equiv.intEquivNat (Int.negSucc n)
    rfl

lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

lemma primrec_int_isNeg : Primrec (fun z : ℤ => (Encodable.encode z).bodd) :=
  Primrec.nat_bodd.comp Primrec.encode

lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.cond primrec_int_isNeg
    (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
    (Primrec.nat_div2.comp Primrec.encode)).of_eq fun z => by
      cases z with
      | ofNat n =>
        rw [encode_int_ofNat]
        simp [Nat.bodd_mul, Nat.div2_val]
      | negSucc n =>
        rw [encode_int_negSucc]
        simp [Nat.bodd_mul, Nat.div2_val]

lemma primrec_int_neg : Primrec (fun z : ℤ => -z) :=
  (Primrec.cond primrec_int_isNeg
    (primrec_int_ofNat.comp (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode)))
    (Primrec.nat_casesOn (Primrec.nat_div2.comp Primrec.encode) (Primrec.const (0 : ℤ))
      (primrec_int_negSucc.comp Primrec.snd).to₂)).of_eq fun z => by
      cases z with
      | ofNat n =>
        rw [encode_int_ofNat]
        cases n with
        | zero => simp [Nat.div2_val]
        | succ k =>
          simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, cond_false, Nat.div2_val,
            Nat.mul_div_right _ (by omega : 0 < 2)]
          rfl
      | negSucc n =>
        rw [encode_int_negSucc]
        simp [Nat.bodd_mul, Nat.div2_val]

lemma primrec_int_signedNat : Primrec₂ (fun (neg : Bool) (n : ℕ) =>
    if neg then -(n : ℤ) else (n : ℤ)) :=
  (Primrec.cond Primrec.fst
    (primrec_int_neg.comp (primrec_int_ofNat.comp Primrec.snd))
    (primrec_int_ofNat.comp Primrec.snd)).to₂.of_eq fun neg n => by
      cases neg <;> rfl

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    let sa := (Encodable.encode p.1).bodd
    let sb := (Encodable.encode p.2).bodd
    let na := p.1.natAbs
    let nb := p.2.natAbs
    if sa = sb then
      (if sa then -((na + nb : ℕ) : ℤ) else ((na + nb : ℕ) : ℤ))
    else if nb ≤ na then
      (if sa then -((na - nb : ℕ) : ℤ) else ((na - nb : ℕ) : ℤ))
    else
      (if sb then -((nb - na : ℕ) : ℤ) else ((nb - na : ℕ) : ℤ))
  have hf : Primrec f := by
    have hsa : Primrec (fun p : ℤ × ℤ => (Encodable.encode p.1).bodd) :=
      primrec_int_isNeg.comp Primrec.fst
    have hsb : Primrec (fun p : ℤ × ℤ => (Encodable.encode p.2).bodd) :=
      primrec_int_isNeg.comp Primrec.snd
    have hna : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
    have hnb : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp hsa hsb)
      (primrec_int_signedNat.comp hsa (Primrec.nat_add.comp hna hnb))
      (Primrec.ite (Primrec.nat_le.comp hnb hna)
        (primrec_int_signedNat.comp hsa (Primrec.nat_sub.comp hna hnb))
        (primrec_int_signedNat.comp hsb (Primrec.nat_sub.comp hnb hna)))
  refine hf.to₂.of_eq fun a b => ?_
  dsimp only [f]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      rw [encode_int_ofNat, encode_int_ofNat]
      simp [Nat.bodd_mul]
    | negSucc n =>
      rw [encode_int_ofNat, encode_int_negSucc]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      by_cases h : n + 1 ≤ m <;> simp [h] <;> omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [encode_int_negSucc, encode_int_ofNat]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, Bool.true_eq_false, ↓reduceIte, Int.ofNat_eq_natCast, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      by_cases h : n ≤ m + 1 <;> simp [h] <;> omega
    | negSucc n =>
      rw [encode_int_negSucc, encode_int_negSucc]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, ↓reduceIte, Int.natAbs_negSucc]
      omega

lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp₂ Primrec₂.left (primrec_int_neg.comp₂ Primrec₂.right)).of_eq fun a b => by
    simp [sub_eq_add_neg]

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hsa : Primrec (fun p : ℤ × ℤ => (Encodable.encode p.1).bodd) :=
    primrec_int_isNeg.comp Primrec.fst
  have hsb : Primrec (fun p : ℤ × ℤ => (Encodable.encode p.2).bodd) :=
    primrec_int_isNeg.comp Primrec.snd
  have hna : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hnb : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hxor : Primrec (fun p : ℤ × ℤ => decide ((Encodable.encode p.1).bodd ≠ (Encodable.encode p.2).bodd)) :=
    (PrimrecPred.not (Primrec.eq.comp hsa hsb)).decide
  refine (primrec_int_signedNat.comp hxor (Primrec.nat_mul.comp hna hnb)).to₂.of_eq fun a b => ?_
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      rw [encode_int_ofNat, encode_int_ofNat]
      simp [Nat.bodd_mul]
    | negSucc n =>
      rw [encode_int_ofNat, encode_int_negSucc, Int.ofNat_eq_natCast, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, ne_eq, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte,
        Int.negSucc_eq]
      push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [encode_int_negSucc, encode_int_ofNat, Int.ofNat_eq_natCast, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, ne_eq, Bool.true_eq_false, not_false_eq_true, decide_true, ↓reduceIte,
        Int.negSucc_eq]
      push_cast; ring
    | negSucc n =>
      rw [encode_int_negSucc, encode_int_negSucc, Int.natAbs_negSucc, Int.natAbs_negSucc]
      simp only [Nat.bodd_mul, Nat.bodd_two, Bool.false_and, Nat.bodd_add, Nat.bodd_one,
        Bool.false_xor, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Int.negSucc_eq]
      push_cast; ring

def listSumNat (l : List ℕ) : ℕ := l.foldl (· + ·) 0

def listSumInt (l : List ℤ) : ℤ := l.foldl (· + ·) 0

lemma listSumNat_eq_sum (l : List ℕ) : listSumNat l = l.sum := by
  unfold listSumNat
  have h : ∀ (l : List ℕ) (acc : ℕ), l.foldl (· + ·) acc = acc + l.sum := fun l => by
    induction l with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, add_assoc]
  simpa using h l 0

lemma listSumInt_eq_sum (l : List ℤ) : listSumInt l = l.sum := by
  unfold listSumInt
  have h : ∀ (l : List ℤ) (acc : ℤ), l.foldl (· + ·) acc = acc + l.sum := fun l => by
    induction l with
    | nil => intro acc; simp
    | cons a t ih => intro acc; simp [ih, add_assoc]
  simpa using h l 0

lemma listSumInt_map_range (n : ℕ) (f : ℕ → ℤ) :
    listSumInt ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  rw [listSumInt_eq_sum]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma listSumNat_map_range (n : ℕ) (f : ℕ → ℕ) :
    listSumNat ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  rw [listSumNat_eq_sum]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) :
    ((List.range n).map f).getD k d = if k < n then f k else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < n
  · rw [if_pos hk, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  · rw [if_neg hk, List.getElem?_eq_none (by simpa using le_of_not_gt hk)]
    rfl

lemma getD_reverse {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.reverse.getD k d = if k < l.length then l.getD (l.length - 1 - k) d else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hk : k < l.length
  · rw [if_pos hk, List.getElem?_reverse hk]
  · rw [if_neg hk, List.getElem?_eq_none (by simpa using le_of_not_gt hk)]
    rfl

lemma primrec_listSumNat : Primrec listSumNat :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_listSumInt : Primrec listSumInt :=
  Primrec.list_foldl Primrec.id (Primrec.const (0 : ℤ))
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma primrecPred_exists_lt {α : Type*} [Primcodable α]
    {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec b) (hP : PrimrecPred (fun p : α × ℕ => P p.1 p.2)) :
    PrimrecPred (fun a => ∃ x < b a, P a x) := by
  have hswap : PrimrecRel (fun n a => P a n) :=
    hP.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact (hswap.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun a => by
    simp

lemma primrecPred_forall_lt {α : Type*} [Primcodable α]
    {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : Primrec b) (hP : PrimrecPred (fun p : α × ℕ => P p.1 p.2)) :
    PrimrecPred (fun a => ∀ x < b a, P a x) := by
  have hswap : PrimrecRel (fun n a => P a n) :=
    hP.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact (hswap.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun a => by
    simp

lemma primrecPred_imp {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred (fun a => P a → Q a) :=
  (hP.not.or hQ).of_eq fun _ => imp_iff_not_or.symm

end PrimrecHelpers

section PolyListAndCyclotomic

noncomputable def toPolyAsc (p : List ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range p.length, Polynomial.C (p.getD k 0) * Polynomial.X ^ k

lemma coeff_toPolyAsc (p : List ℤ) (k : ℕ) :
    (toPolyAsc p).coeff k = p.getD k 0 := by
  unfold toPolyAsc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < p.length
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hk))
  · rw [Finset.sum_eq_zero]
    · have hget : p.getD k 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hk)]
      exact hget.symm
    · intro i hi
      have hik : i ≠ k := (lt_of_lt_of_le (Finset.mem_range.mp hi) (le_of_not_gt hk)).ne
      simp [Ne.symm hik]

lemma toPolyAsc_nil : toPolyAsc [] = 0 := by
  ext k; simp [coeff_toPolyAsc]

lemma toPolyAsc_singleton (a : ℤ) : toPolyAsc [a] = Polynomial.C a := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_C]
  cases k <;> simp

lemma toPolyAsc_cons (a : ℤ) (l : List ℤ) :
    toPolyAsc (a :: l) = Polynomial.C a + Polynomial.X * toPolyAsc l := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_add, Polynomial.coeff_C]
  cases k with
  | zero => simp
  | succ n => simp [Polynomial.coeff_X_mul, coeff_toPolyAsc]

lemma toPolyAsc_append_singleton (l : List ℤ) (a : ℤ) :
    toPolyAsc (l ++ [a]) = toPolyAsc l + Polynomial.C a * Polynomial.X ^ l.length := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_add, coeff_toPolyAsc, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < l.length
  · have hne : k ≠ l.length := hk.ne
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, hne]
  · by_cases heq : k = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · have hgt : l.length + 1 ≤ k := by omega
      have hlen : (l ++ [a]).length ≤ k := by simpa using hgt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hk),
        List.getElem?_eq_none hlen, heq]

lemma natDegree_toPolyAsc_lt {p : List ℤ} {d : ℕ} (hlen : p.length ≤ d) (hd : 0 < d) :
    (toPolyAsc p).natDegree < d := by
  by_cases h0 : toPolyAsc p = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hd
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_toPolyAsc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hlen.trans hk)]

def polyAdd (p q : List ℤ) : List ℤ :=
  (List.range (max p.length q.length)).map (fun k => p.getD k 0 + q.getD k 0)

def polySub (p q : List ℤ) : List ℤ :=
  (List.range (max p.length q.length)).map (fun k => p.getD k 0 - q.getD k 0)

def polyScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (fun a => c * a)

def polyMul (p q : List ℤ) : List ℤ :=
  (List.range (p.length + q.length)).map fun k =>
    listSumInt ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0)

def polyMulMonic (p q : List ℤ) : List ℤ :=
  (List.range (p.length + q.length - 1)).map fun k =>
    listSumInt ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0)

def polyXpowSubOne (n : ℕ) : List ℤ :=
  (List.range (n + 1)).map fun k => if k = n then (1 : ℤ) else if k = 0 then -1 else 0

def polySumList (l : List (List ℤ)) : List ℤ :=
  l.foldl polyAdd []

lemma toPolyAsc_polyAdd (p q : List ℤ) :
    toPolyAsc (polyAdd p q) = toPolyAsc p + toPolyAsc q := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_add, coeff_toPolyAsc, coeff_toPolyAsc]
  unfold polyAdd
  rw [getD_map_range]
  by_cases hk : k < max p.length q.length
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hp : p.length ≤ k := (le_max_left _ _).trans (le_of_not_gt hk)
    have hq : q.length ≤ k := (le_max_right _ _).trans (le_of_not_gt hk)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, List.getElem?_eq_none hq]

lemma toPolyAsc_polySub (p q : List ℤ) :
    toPolyAsc (polySub p q) = toPolyAsc p - toPolyAsc q := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_sub, coeff_toPolyAsc, coeff_toPolyAsc]
  unfold polySub
  rw [getD_map_range]
  by_cases hk : k < max p.length q.length
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hp : p.length ≤ k := (le_max_left _ _).trans (le_of_not_gt hk)
    have hq : q.length ≤ k := (le_max_right _ _).trans (le_of_not_gt hk)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, List.getElem?_eq_none hq]

lemma toPolyAsc_polyScale (c : ℤ) (p : List ℤ) :
    toPolyAsc (polyScale c p) = Polynomial.C c * toPolyAsc p := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_C_mul, coeff_toPolyAsc]
  unfold polyScale
  by_cases hk : k < p.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hk)]

lemma toPolyAsc_polySumList_map_range (n : ℕ) (f : ℕ → List ℤ) :
    toPolyAsc (polySumList ((List.range n).map f)) = ∑ i ∈ Finset.range n, toPolyAsc (f i) := by
  unfold polySumList
  induction n with
  | zero => simp [toPolyAsc_nil]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, toPolyAsc_polyAdd, ih, Finset.sum_range_succ]

lemma coeff_mul_toPolyAsc (p q : List ℤ) (k : ℕ) :
    (toPolyAsc p * toPolyAsc q).coeff k =
      listSumInt ((List.range (k + 1)).map fun i => p.getD i 0 * q.getD (k - i) 0) := by
  rw [Polynomial.coeff_mul, listSumInt_map_range,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (toPolyAsc p).coeff i * (toPolyAsc q).coeff j) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_toPolyAsc, coeff_toPolyAsc]

lemma toPolyAsc_polyMul (p q : List ℤ) :
    toPolyAsc (polyMul p q) = toPolyAsc p * toPolyAsc q := by
  ext k
  rw [coeff_toPolyAsc, coeff_mul_toPolyAsc]
  unfold polyMul
  rw [getD_map_range]
  by_cases hk : k < p.length + q.length
  · rw [if_pos hk]
  · rw [if_neg hk, listSumInt_map_range]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i < k + 1 := Finset.mem_range.mp hi
    by_cases h1 : i < p.length
    · have h2 : q.length ≤ k - i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt h1)]

lemma toPolyAsc_polyMulMonic {p q : List ℤ} (hp : 0 < p.length) (hq : 0 < q.length) :
    toPolyAsc (polyMulMonic p q) = toPolyAsc p * toPolyAsc q := by
  ext k
  rw [coeff_toPolyAsc, coeff_mul_toPolyAsc]
  unfold polyMulMonic
  rw [getD_map_range]
  by_cases hk : k < p.length + q.length - 1
  · rw [if_pos hk]
  · rw [if_neg hk, listSumInt_map_range]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i < k + 1 := Finset.mem_range.mp hi
    by_cases h1 : i < p.length
    · have h2 : q.length ≤ k - i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt h1)]

lemma toPolyAsc_polyXpowSubOne {n : ℕ} (hn : 0 < n) :
    toPolyAsc (polyXpowSubOne n) = Polynomial.X ^ n - 1 := by
  ext k
  rw [coeff_toPolyAsc, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  unfold polyXpowSubOne
  rw [getD_map_range]
  by_cases hk : k < n + 1
  · rw [if_pos hk]
    by_cases hkn : k = n
    · subst hkn; simp [hn.ne']
    · by_cases hk0 : k = 0
      · subst hk0; simp [Ne.symm hn.ne']
      · simp [hkn, hk0]
  · rw [if_neg hk]
    have hne1 : k ≠ n := by omega
    have hne0 : k ≠ 0 := by omega
    simp [hne1, hne0]

def polyDivModDesc (qTail : List ℤ) (rDesc : List ℤ) : List ℤ × List ℤ :=
  rDesc.foldl
    (fun st a =>
      let ext := st.2 ++ [a]
      let c := ext.getD 0 0
      let tl := ext.tail
      (st.1 ++ [c], (List.range qTail.length).map (fun k => tl.getD k 0 - c * qTail.getD k 0)))
    ([], (List.range qTail.length).map (fun _ => (0 : ℤ)))

def polyDivModMonic (p q : List ℤ) : List ℤ × List ℤ :=
  let res := polyDivModDesc q.reverse.tail p.reverse
  (res.1.reverse, res.2.reverse)

lemma polyDivModDesc_spec (qTail rDesc : List ℤ) :
    let res := polyDivModDesc qTail rDesc
    res.2.length = qTail.length ∧
      toPolyAsc rDesc.reverse =
        toPolyAsc (1 :: qTail).reverse * toPolyAsc res.1.reverse + toPolyAsc res.2.reverse := by
  let step : (List ℤ × List ℤ) → ℤ → (List ℤ × List ℤ) := fun st a =>
    let ext := st.2 ++ [a]
    let c := ext.getD 0 0
    let tl := ext.tail
    (st.1 ++ [c], (List.range qTail.length).map (fun k => tl.getD k 0 - c * qTail.getD k 0))
  have hinv : ∀ (l : List ℤ) (st0 : List ℤ × List ℤ),
      st0.2.length = qTail.length →
      let res := l.foldl step st0
      res.2.length = qTail.length ∧
        Polynomial.X ^ l.length * (toPolyAsc (1 :: qTail).reverse * toPolyAsc st0.1.reverse +
            toPolyAsc st0.2.reverse) + toPolyAsc l.reverse =
          toPolyAsc (1 :: qTail).reverse * toPolyAsc res.1.reverse + toPolyAsc res.2.reverse := by
    intro l
    induction l with
    | nil =>
      intro st0 hlen
      simp [toPolyAsc_nil, hlen]
    | cons a t ih =>
      intro st0 hlen
      simp only [List.foldl_cons]
      have hst1_len : (step st0 a).2.length = qTail.length := by
        simp [step]
      obtain ⟨hfin_len, hfin_eq⟩ := ih (step st0 a) hst1_len
      refine ⟨hfin_len, ?_⟩
      have hstep_eq :
          Polynomial.X * (toPolyAsc (1 :: qTail).reverse * toPolyAsc st0.1.reverse +
              toPolyAsc st0.2.reverse) + Polynomial.C a =
            toPolyAsc (1 :: qTail).reverse * toPolyAsc (step st0 a).1.reverse +
              toPolyAsc (step st0 a).2.reverse := by
        let ext := st0.2 ++ [a]
        let c := ext.getD 0 0
        let tl := ext.tail
        have hext_len : ext.length = qTail.length + 1 := by simp [ext, hlen]
        have hext_cons : ext = c :: tl := by
          cases h : ext with
          | nil => simp [h] at hext_len
          | cons hd rest =>
            simp [c, tl, h]
        have htl_len : tl.length = qTail.length := by
          have := congr_arg List.length hext_cons
          simp at this
          omega
        have hQ : toPolyAsc (1 :: qTail).reverse =
            toPolyAsc qTail.reverse + Polynomial.X ^ qTail.length := by
          rw [List.reverse_cons, toPolyAsc_append_singleton]
          simp
        have h1 : Polynomial.X * toPolyAsc st0.2.reverse + Polynomial.C a =
            toPolyAsc ext.reverse := by
          rw [show ext = st0.2 ++ [a] from rfl, List.reverse_append, List.reverse_singleton,
            List.singleton_append, toPolyAsc_cons, add_comm]
        have h2 : toPolyAsc ext.reverse =
            toPolyAsc tl.reverse + Polynomial.C c * Polynomial.X ^ qTail.length := by
          rw [hext_cons, List.reverse_cons, toPolyAsc_append_singleton, List.length_reverse, htl_len]
        have h3 : toPolyAsc (step st0 a).1.reverse =
            Polynomial.C c + Polynomial.X * toPolyAsc st0.1.reverse := by
          change toPolyAsc (st0.1 ++ [c]).reverse = _
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append, toPolyAsc_cons]
        have h4 : toPolyAsc (step st0 a).2.reverse =
            toPolyAsc tl.reverse - Polynomial.C c * toPolyAsc qTail.reverse := by
          ext k
          rw [coeff_toPolyAsc, Polynomial.coeff_sub, coeff_toPolyAsc, Polynomial.coeff_C_mul,
            coeff_toPolyAsc]
          change (((List.range qTail.length).map (fun j => tl.getD j 0 - c * qTail.getD j 0)).reverse).getD k 0 = _
          rw [getD_reverse, getD_reverse, getD_reverse, List.length_map, List.length_range, htl_len]
          by_cases hk : k < qTail.length
          · rw [if_pos hk, if_pos hk, if_pos hk, getD_map_range, if_pos (by omega)]
          · rw [if_neg hk, if_neg hk, if_neg hk]; ring
        calc Polynomial.X * (toPolyAsc (1 :: qTail).reverse * toPolyAsc st0.1.reverse +
                toPolyAsc st0.2.reverse) + Polynomial.C a
            = toPolyAsc (1 :: qTail).reverse * (Polynomial.X * toPolyAsc st0.1.reverse) +
                (Polynomial.X * toPolyAsc st0.2.reverse + Polynomial.C a) := by ring
          _ = toPolyAsc (1 :: qTail).reverse * (Polynomial.X * toPolyAsc st0.1.reverse) +
                (toPolyAsc tl.reverse + Polynomial.C c * Polynomial.X ^ qTail.length) := by
              rw [h1, h2]
          _ = toPolyAsc (1 :: qTail).reverse * (Polynomial.C c + Polynomial.X * toPolyAsc st0.1.reverse) +
                (toPolyAsc tl.reverse - Polynomial.C c * toPolyAsc qTail.reverse) := by
              rw [hQ]; ring
          _ = toPolyAsc (1 :: qTail).reverse * toPolyAsc (step st0 a).1.reverse +
                toPolyAsc (step st0 a).2.reverse := by rw [h3, h4]
      rw [← hfin_eq]
      have hrev : toPolyAsc (a :: t).reverse = toPolyAsc t.reverse + Polynomial.C a * Polynomial.X ^ t.length := by
        rw [List.reverse_cons, toPolyAsc_append_singleton, List.length_reverse]
      rw [List.length_cons, pow_succ, hrev]
      linear_combination Polynomial.X ^ t.length * hstep_eq
  have hinit_len : ((List.range qTail.length).map (fun _ => (0 : ℤ))).length = qTail.length := by
    simp
  have hinit_zero : toPolyAsc ((List.range qTail.length).map (fun _ => (0 : ℤ))).reverse = 0 := by
    ext k
    rw [coeff_toPolyAsc, Polynomial.coeff_zero, getD_reverse, List.length_map, List.length_range]
    by_cases hk : k < qTail.length
    · rw [if_pos hk, getD_map_range, if_pos (by omega)]
    · rw [if_neg hk]
  obtain ⟨hlen, heq⟩ := hinv rDesc ([], (List.range qTail.length).map (fun _ => (0 : ℤ))) hinit_len
  refine ⟨hlen, ?_⟩
  rw [List.reverse_nil, toPolyAsc_nil, mul_zero, zero_add, hinit_zero, mul_zero, zero_add] at heq
  exact heq

lemma polyDivModMonic_spec (p q : List ℤ) (hq_pos : 0 < q.length)
    (hq_monic : q.getD (q.length - 1) 0 = 1) :
    let res := polyDivModMonic p q
    res.2.length = q.length - 1 ∧
      toPolyAsc p = toPolyAsc q * toPolyAsc res.1 + toPolyAsc res.2 := by
  have hq_rev : q.reverse = 1 :: q.reverse.tail := by
    cases h : q.reverse with
    | nil =>
      have hlen := congr_arg List.length h
      rw [List.length_reverse, List.length_nil] at hlen
      omega
    | cons hd tl =>
      have hhd : hd = 1 := by
        have h0 : q.reverse.getD 0 0 = hd := by simp [h]
        have h1 : q.reverse.getD 0 0 = q.getD (q.length - 1) 0 := by
          rw [getD_reverse, if_pos hq_pos, Nat.sub_zero]
        rw [← h0, h1, hq_monic]
      subst hhd
      rfl
  obtain ⟨hlen, heq⟩ := polyDivModDesc_spec q.reverse.tail p.reverse
  have hq_tail_len : q.reverse.tail.length = q.length - 1 := by simp
  have h1 : (1 :: q.reverse.tail).reverse = q := by
    rw [← hq_rev, List.reverse_reverse]
  dsimp only [polyDivModMonic]
  refine ⟨?_, ?_⟩
  · rw [List.length_reverse, hlen, hq_tail_len]
  · rw [List.reverse_reverse, h1] at heq
    exact heq

def cyclotomicStep (prev : List (List ℤ)) : List (List ℤ) :=
  let n := prev.length
  if n = 0 then [[]]
  else
    let D := (List.range n).foldl
      (fun acc d => if 0 < d ∧ n % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc)
      [1]
    let qFull := (polyDivModMonic (polyXpowSubOne n) D).1
    let phi := (List.range (n + 2 - D.length)).map (fun k => qFull.getD k 0)
    prev ++ [phi]

def cyclotomicList (m : ℕ) : List (List ℤ) :=
  Nat.rec [[]] (fun _ prev => cyclotomicStep prev) m

def cyclotomicPolyList (m : ℕ) : List ℤ :=
  (cyclotomicList m).getD m []

lemma cyclotomicList_spec : ∀ m : ℕ,
    (cyclotomicList m).length = m + 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ m →
        toPolyAsc ((cyclotomicList m).getD n []) = Polynomial.cyclotomic n ℤ ∧
        ((cyclotomicList m).getD n []).length = (Polynomial.cyclotomic n ℤ).natDegree + 1 := by
  intro m
  induction m with
  | zero =>
    refine ⟨rfl, fun n h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨hlen_k, hspec_k⟩ := ih
    have hstep : cyclotomicList (k + 1) = cyclotomicStep (cyclotomicList k) := rfl
    rw [hstep]
    unfold cyclotomicStep
    simp only [hlen_k, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    let n := k + 1
    let prev := cyclotomicList k
    have hprev_len : prev.length = k + 1 := hlen_k
    let stepD : List ℤ → ℕ → List ℤ := fun acc d =>
      if 0 < d ∧ n % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc
    let D := (List.range n).foldl stepD [1]
    have hD_inv : ∀ r ≤ n,
        let Dr := (List.range r).foldl stepD [1]
        0 < Dr.length ∧
          toPolyAsc Dr = ∏ d ∈ (Finset.range r).filter (fun d => 0 < d ∧ n % d = 0),
            Polynomial.cyclotomic d ℤ ∧
          Dr.length = (toPolyAsc Dr).natDegree + 1 ∧
          (toPolyAsc Dr).Monic := by
      intro r hr
      induction r with
      | zero =>
        simp [toPolyAsc_singleton]
      | succ j ihj =>
        have hj_lt : j < n := Nat.lt_of_succ_le hr
        obtain ⟨hpos, hpoly, hlen_eq, hmon⟩ := ihj (Nat.le_of_succ_le hr)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases hcond : 0 < j ∧ n % j = 0
        · have hj_ge1 : 1 ≤ j := hcond.1
          have hj_le_k : j ≤ k := by omega
          obtain ⟨hφ_poly, hφ_len⟩ := hspec_k j hj_ge1 hj_le_k
          have hget_eq : prev.getD j [1] = prev.getD j [] := by
            have hlt : j < prev.length := by omega
            simp [List.getD_eq_getElem?_getD, hlt]
          have hφ_pos : 0 < (prev.getD j [1]).length := by
            rw [hget_eq, hφ_len]; omega
          have hstep_val : stepD ((List.range j).foldl stepD [1]) j =
              polyMulMonic ((List.range j).foldl stepD [1]) (prev.getD j [1]) := by
            simp [stepD, hcond]
          rw [hstep_val]
          have hmul_poly : toPolyAsc (polyMulMonic ((List.range j).foldl stepD [1]) (prev.getD j [1])) =
              toPolyAsc ((List.range j).foldl stepD [1]) * Polynomial.cyclotomic j ℤ := by
            rw [toPolyAsc_polyMulMonic hpos hφ_pos, hget_eq, hφ_poly]
          have hmon_φ : (Polynomial.cyclotomic j ℤ).Monic := Polynomial.cyclotomic.monic j ℤ
          have hmon_prod : (toPolyAsc (polyMulMonic ((List.range j).foldl stepD [1]) (prev.getD j [1]))).Monic := by
            rw [hmul_poly]; exact hmon.mul hmon_φ
          have hlen_new : (polyMulMonic ((List.range j).foldl stepD [1]) (prev.getD j [1])).length =
              (toPolyAsc (polyMulMonic ((List.range j).foldl stepD [1]) (prev.getD j [1]))).natDegree + 1 := by
            rw [hmul_poly, hmon.natDegree_mul hmon_φ]
            simp only [polyMulMonic, List.length_map, List.length_range]
            rw [hlen_eq, hget_eq, hφ_len]
            omega
          refine ⟨by rw [hlen_new]; omega, ?_, hlen_new, hmon_prod⟩
          rw [hmul_poly, hpoly, Finset.range_add_one, Finset.filter_insert, if_pos hcond,
            Finset.prod_insert (by simp), mul_comm]
        · have hstep_val : stepD ((List.range j).foldl stepD [1]) j = (List.range j).foldl stepD [1] := by
            simp [stepD, hcond]
          rw [hstep_val]
          refine ⟨hpos, ?_, hlen_eq, hmon⟩
          rw [hpoly, Finset.range_add_one, Finset.filter_insert, if_neg hcond]
    obtain ⟨hD_pos, hD_poly, hD_len, hD_mon⟩ := hD_inv n le_rfl
    change 0 < D.length at hD_pos
    change toPolyAsc D = _ at hD_poly
    change D.length = (toPolyAsc D).natDegree + 1 at hD_len
    change (toPolyAsc D).Monic at hD_mon
    have hD_prod : toPolyAsc D = ∏ d ∈ n.properDivisors, Polynomial.cyclotomic d ℤ := by
      rw [hD_poly]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_properDivisors, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hlt, -, hmod⟩; exact ⟨hmod, hlt⟩
      · rintro ⟨hmod, hlt⟩
        refine ⟨hlt, ?_, hmod⟩
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        simp at hmod
    have hD_lead : D.getD (D.length - 1) 0 = 1 := by
      rw [← coeff_toPolyAsc, hD_len, Nat.add_sub_cancel]
      exact hD_mon.coeff_natDegree
    have hprod_eq : toPolyAsc D * Polynomial.cyclotomic n ℤ = Polynomial.X ^ n - 1 := by
      rw [hD_prod]
      have h1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos k) ℤ
      have hdiv : n.divisors = insert n n.properDivisors := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hd, hne⟩
          rcases lt_or_eq_of_le (Nat.le_of_dvd (Nat.succ_pos k) hd) with hlt | rfl
          · exact Or.inr ⟨hd, hlt⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hd, _⟩)
          · exact ⟨dvd_rfl, Nat.succ_ne_zero k⟩
          · exact ⟨hd, Nat.succ_ne_zero k⟩
      rw [hdiv, Finset.prod_insert (by simp), mul_comm] at h1
      exact h1
    obtain ⟨hrem_len, hdiv_eq⟩ := polyDivModMonic_spec (polyXpowSubOne n) D hD_pos hD_lead
    rw [toPolyAsc_polyXpowSubOne (Nat.succ_pos k)] at hdiv_eq
    have hdiv_eq' : Polynomial.X ^ n - 1 =
        toPolyAsc D * toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).1 +
          toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).2 := hdiv_eq
    have hq_eq : toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).1 = Polynomial.cyclotomic n ℤ := by
      have hsub : toPolyAsc D * (Polynomial.cyclotomic n ℤ -
          toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).1) =
          toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).2 := by
        linear_combination hprod_eq + hdiv_eq'
      by_contra hne
      have hdiff_ne : Polynomial.cyclotomic n ℤ -
          toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hdeg_ge : (toPolyAsc D).natDegree ≤
          (toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).2).natDegree := by
        rw [← hsub, hD_mon.natDegree_mul' hdiff_ne]
        omega
      have hrem_ne : toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).2 ≠ 0 := by
        intro h0
        rw [h0] at hsub
        exact hdiff_ne ((mul_eq_zero.mp hsub).resolve_left hD_mon.ne_zero)
      by_cases hD0 : (toPolyAsc D).natDegree = 0
      · have hlen0 : (polyDivModMonic (polyXpowSubOne n) D).2.length = 0 := by omega
        have hnil : (polyDivModMonic (polyXpowSubOne n) D).2 = [] := List.eq_nil_of_length_eq_zero hlen0
        rw [hnil, toPolyAsc_nil] at hrem_ne
        exact hrem_ne rfl
      · have hlt : (toPolyAsc (polyDivModMonic (polyXpowSubOne n) D).2).natDegree <
            (toPolyAsc D).natDegree :=
          natDegree_toPolyAsc_lt (by omega) (Nat.pos_of_ne_zero hD0)
        omega
    have hdeg_sum : (toPolyAsc D).natDegree + (Polynomial.cyclotomic n ℤ).natDegree = n := by
      have h := congr_arg Polynomial.natDegree hprod_eq
      rw [hD_mon.natDegree_mul (Polynomial.cyclotomic.monic n ℤ)] at h
      have hdegX : (Polynomial.X ^ n - 1 : Polynomial ℤ).natDegree = n := by
        simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
      rw [hdegX] at h
      exact h
    let qFull := (polyDivModMonic (polyXpowSubOne n) D).1
    let phi := (List.range (n + 2 - D.length)).map (fun j => qFull.getD j 0)
    have hphi_len : phi.length = (Polynomial.cyclotomic n ℤ).natDegree + 1 := by
      simp only [phi, List.length_map, List.length_range]
      omega
    have hphi_poly : toPolyAsc phi = Polynomial.cyclotomic n ℤ := by
      ext j
      rw [coeff_toPolyAsc]
      by_cases hj : j < n + 2 - D.length
      · have hget : phi.getD j 0 = qFull.getD j 0 := by
          simp only [phi, getD_map_range, if_pos hj]
        rw [hget, ← coeff_toPolyAsc, hq_eq]
      · have hge : phi.length ≤ j := by simp only [phi, List.length_map, List.length_range]; omega
        have hgt_deg : (Polynomial.cyclotomic n ℤ).natDegree < j := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt_deg]
    refine ⟨by simp [hlen_k], fun r hr1 hr2 => ?_⟩
    by_cases hrn : r = n
    · subst hrn
      have hget : (prev ++ [phi]).getD n [] = phi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : prev.length ≤ n)]
        simp [hprev_len, n]
      change toPolyAsc ((prev ++ [phi]).getD n []) = _ ∧ ((prev ++ [phi]).getD n []).length = _
      rw [hget]
      exact ⟨hphi_poly, hphi_len⟩
    · have hr_le : r ≤ k := by omega
      have hget : (prev ++ [phi]).getD r [] = prev.getD r [] := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : r < prev.length)]
      change toPolyAsc ((prev ++ [phi]).getD r []) = _ ∧ ((prev ++ [phi]).getD r []).length = _
      rw [hget]
      exact hspec_k r hr1 hr_le

def polyZeroMod (m : ℕ) (p : List ℤ) : Prop :=
  let rem := (polyDivModMonic p (cyclotomicPolyList m)).2
  ∀ k < rem.length, rem.getD k 0 = 0

lemma polyZeroMod_iff_aeval_eq_zero {m : ℕ} (hm : 0 < m) (p : List ℤ) :
    polyZeroMod m p ↔
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m)) (toPolyAsc p) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨hφ_poly, hφ_len⟩ := (cyclotomicList_spec m).2 m hm le_rfl
  have hφ_pos : 0 < (cyclotomicPolyList m).length := by
    unfold cyclotomicPolyList; rw [hφ_len]; omega
  have hφ_mon : (Polynomial.cyclotomic m ℤ).Monic := Polynomial.cyclotomic.monic m ℤ
  have hφ_lead : (cyclotomicPolyList m).getD ((cyclotomicPolyList m).length - 1) 0 = 1 := by
    rw [← coeff_toPolyAsc]
    unfold cyclotomicPolyList
    rw [hφ_poly, hφ_len, Nat.add_sub_cancel]
    exact hφ_mon.coeff_natDegree
  obtain ⟨hrem_len, hdiv⟩ := polyDivModMonic_spec p (cyclotomicPolyList m) hφ_pos hφ_lead
  have hφ_eq : toPolyAsc (cyclotomicPolyList m) = Polynomial.cyclotomic m ℤ := hφ_poly
  rw [hφ_eq] at hdiv
  let rem := (polyDivModMonic p (cyclotomicPolyList m)).2
  have hrem_len' : rem.length = (Polynomial.cyclotomic m ℤ).natDegree := by
    change (polyDivModMonic p (cyclotomicPolyList m)).2.length = _
    rw [hrem_len]; unfold cyclotomicPolyList; rw [hφ_len]; omega
  have hmin : Polynomial.cyclotomic m ℤ = minpoly ℤ ζ := Polynomial.cyclotomic_eq_minpoly hprim hm
  have hφ_root : Polynomial.aeval ζ (Polynomial.cyclotomic m ℤ) = 0 := by
    rw [hmin]; exact minpoly.aeval ℤ ζ
  have haeval_rem : Polynomial.aeval ζ (toPolyAsc p) = Polynomial.aeval ζ (toPolyAsc rem) := by
    rw [hdiv, map_add, map_mul, hφ_root, zero_mul, zero_add]
  rw [haeval_rem]
  unfold polyZeroMod
  dsimp only
  constructor
  · intro hzero
    have hrem0 : toPolyAsc rem = 0 := by
      ext k
      rw [coeff_toPolyAsc, Polynomial.coeff_zero]
      by_cases hk : k < rem.length
      · exact hzero k hk
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hk)]
    rw [hrem0, map_zero]
  · intro haeval
    have hdvd : Polynomial.cyclotomic m ℤ ∣ toPolyAsc rem := by
      rw [hmin]
      exact minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hm) haeval
    have hrem0 : toPolyAsc rem = 0 := by
      by_contra hne
      rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      have hdeg_ge : (Polynomial.cyclotomic m ℤ).natDegree ≤ (toPolyAsc rem).natDegree := by
        rw [hq, hφ_mon.natDegree_mul' hq_ne]; omega
      have hdeg_pos : 0 < (Polynomial.cyclotomic m ℤ).natDegree := by
        rw [Polynomial.natDegree_cyclotomic]
        exact Nat.totient_pos.mpr hm
      have hdeg_lt : (toPolyAsc rem).natDegree < (Polynomial.cyclotomic m ℤ).natDegree :=
        natDegree_toPolyAsc_lt (by omega) hdeg_pos
      omega
    intro k _
    change rem.getD k 0 = 0
    rw [← coeff_toPolyAsc, hrem0, Polynomial.coeff_zero]

lemma primrec_polyAdd : Primrec₂ polyAdd := by
  unfold polyAdd
  have hlen : Primrec (fun p : List ℤ × List ℤ => max p.1.length p.2.length) :=
    primrec_nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp hlen)
    (primrec_int_add.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

lemma primrec_polySub : Primrec₂ polySub := by
  unfold polySub
  have hlen : Primrec (fun p : List ℤ × List ℤ => max p.1.length p.2.length) :=
    primrec_nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp hlen)
    (primrec_int_sub.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂

lemma primrec_polyScale : Primrec₂ polyScale := by
  unfold polyScale
  exact (Primrec.list_map Primrec.snd
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma primrec_polySumList : Primrec polySumList :=
  Primrec.list_foldl Primrec.id (Primrec.const ([] : List ℤ))
    (primrec_polyAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_polyMul : Primrec₂ polyMul := by
  unfold polyMul
  have hinner : Primrec (fun x : (List ℤ × List ℤ) × ℕ =>
      listSumInt ((List.range (x.2 + 1)).map fun i => x.1.1.getD i 0 * x.1.2.getD (x.2 - i) 0)) :=
    primrec_listSumInt.comp <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
        (primrec_int_mul.comp
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)))
    hinner.to₂).to₂

lemma primrec_polyMulMonic : Primrec₂ polyMulMonic := by
  unfold polyMulMonic
  have hinner : Primrec (fun x : (List ℤ × List ℤ) × ℕ =>
      listSumInt ((List.range (x.2 + 1)).map fun i => x.1.1.getD i 0 * x.1.2.getD (x.2 - i) 0)) :=
    primrec_listSumInt.comp <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
        (primrec_int_mul.comp
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
      (Primrec.const 1)))
    hinner.to₂).to₂

lemma primrec_polyXpowSubOne : Primrec polyXpowSubOne := by
  unfold polyXpowSubOne
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.id))
    (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const (1 : ℤ))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (-1 : ℤ))
        (Primrec.const (0 : ℤ)))).to₂

lemma primrec_polyDivModDesc : Primrec₂ polyDivModDesc := by
  unfold polyDivModDesc
  have hinit : Primrec (fun p : List ℤ × List ℤ =>
      (([] : List ℤ), (List.range p.1.length).map (fun _ => (0 : ℤ)))) :=
    Primrec.pair (Primrec.const [])
      (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
        (Primrec.const (0 : ℤ)).to₂)
  have hstep : Primrec₂ (fun (p : List ℤ × List ℤ) (x : (List ℤ × List ℤ) × ℤ) =>
      let ext := x.1.2 ++ [x.2]
      let c := ext.getD 0 0
      let tl := ext.tail
      (x.1.1 ++ [c], (List.range p.1.length).map (fun k => tl.getD k 0 - c * p.1.getD k 0))) := by
    have hext : Primrec (fun y : (List ℤ × List ℤ) × ((List ℤ × List ℤ) × ℤ) =>
        y.2.1.2 ++ [y.2.2]) :=
      Primrec.list_concat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    have hc : Primrec (fun y : (List ℤ × List ℤ) × ((List ℤ × List ℤ) × ℤ) =>
        (y.2.1.2 ++ [y.2.2]).getD 0 0) :=
      (Primrec.list_getD (0 : ℤ)).comp hext (Primrec.const 0)
    have htl : Primrec (fun y : (List ℤ × List ℤ) × ((List ℤ × List ℤ) × ℤ) =>
        (y.2.1.2 ++ [y.2.2]).tail) :=
      Primrec.list_tail.comp hext
    have h1 : Primrec (fun y : (List ℤ × List ℤ) × ((List ℤ × List ℤ) × ℤ) =>
        y.2.1.1 ++ [(y.2.1.2 ++ [y.2.2]).getD 0 0]) :=
      Primrec.list_concat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) hc
    have h2 : Primrec (fun y : (List ℤ × List ℤ) × ((List ℤ × List ℤ) × ℤ) =>
        (List.range y.1.1.length).map fun k =>
          (y.2.1.2 ++ [y.2.2]).tail.getD k 0 -
            (y.2.1.2 ++ [y.2.2]).getD 0 0 * y.1.1.getD k 0) :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
        (primrec_int_sub.comp
          ((Primrec.list_getD (0 : ℤ)).comp (htl.comp Primrec.fst) Primrec.snd)
          (primrec_int_mul.comp (hc.comp Primrec.fst)
            ((Primrec.list_getD (0 : ℤ)).comp
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))).to₂
    exact (Primrec.pair h1 h2).to₂
  exact (Primrec.list_foldl Primrec.snd hinit hstep).to₂

lemma primrec_polyDivModMonic : Primrec₂ polyDivModMonic := by
  unfold polyDivModMonic
  have hres : Primrec (fun p : List ℤ × List ℤ =>
      polyDivModDesc p.2.reverse.tail p.1.reverse) :=
    primrec_polyDivModDesc.comp
      (Primrec.list_tail.comp (Primrec.list_reverse.comp Primrec.snd))
      (Primrec.list_reverse.comp Primrec.fst)
  exact (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp hres))
    (Primrec.list_reverse.comp (Primrec.snd.comp hres))).to₂

lemma primrec_cyclotomicStep : Primrec cyclotomicStep := by
  unfold cyclotomicStep
  have hn : Primrec (fun prev : List (List ℤ) => prev.length) := Primrec.list_length
  have hD : Primrec (fun prev : List (List ℤ) =>
      (List.range prev.length).foldl
        (fun acc d => if 0 < d ∧ prev.length % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc)
        [1]) := by
    have hcond : PrimrecPred (fun y : List (List ℤ) × (List ℤ × ℕ) =>
        0 < y.2.2 ∧ y.1.length % y.2.2 = 0) :=
      PrimrecPred.and
        (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
        (Primrec.eq.comp
          (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.fst)
            (Primrec.snd.comp Primrec.snd))
          (Primrec.const 0))
    exact Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const ([1] : List ℤ))
      (Primrec.ite hcond
        (primrec_polyMulMonic.comp (Primrec.fst.comp Primrec.snd)
          ((Primrec.list_getD ([1] : List ℤ)).comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd)).to₂
  have hqFull : Primrec (fun prev : List (List ℤ) =>
      (polyDivModMonic (polyXpowSubOne prev.length)
        ((List.range prev.length).foldl
          (fun acc d => if 0 < d ∧ prev.length % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc)
          [1])).1) :=
    Primrec.fst.comp (primrec_polyDivModMonic.comp (primrec_polyXpowSubOne.comp hn) hD)
  have hphi : Primrec (fun prev : List (List ℤ) =>
      (List.range (prev.length + 2 - ((List.range prev.length).foldl
        (fun acc d => if 0 < d ∧ prev.length % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc)
        [1]).length)).map
        (fun k => (polyDivModMonic (polyXpowSubOne prev.length)
          ((List.range prev.length).foldl
            (fun acc d => if 0 < d ∧ prev.length % d = 0 then polyMulMonic acc (prev.getD d [1]) else acc)
            [1])).1.getD k 0)) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp
        (Primrec.nat_add.comp hn (Primrec.const 2))
        (Primrec.list_length.comp hD)))
      ((Primrec.list_getD (0 : ℤ)).comp (hqFull.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0))
    (Primrec.const [[]])
    (Primrec.list_concat.comp Primrec.id hphi)

lemma primrec_cyclotomicList : Primrec cyclotomicList := by
  unfold cyclotomicList
  exact Primrec.nat_rec' Primrec.id (Primrec.const [[]])
    (primrec_cyclotomicStep.comp (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_cyclotomicPolyList : Primrec cyclotomicPolyList :=
  (Primrec.list_getD ([] : List ℤ)).comp primrec_cyclotomicList Primrec.id

lemma primrecRel_polyZeroMod : PrimrecRel polyZeroMod := by
  have hrem : Primrec (fun p : ℕ × List ℤ =>
      (polyDivModMonic p.2 (cyclotomicPolyList p.1)).2) :=
    Primrec.snd.comp (primrec_polyDivModMonic.comp Primrec.snd
      (primrec_cyclotomicPolyList.comp Primrec.fst))
  exact primrecPred_forall_lt (Primrec.list_length.comp hrem)
    (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℤ)).comp (hrem.comp Primrec.fst) Primrec.snd)
      (Primrec.const (0 : ℤ)))

end PolyListAndCyclotomic

/-! ### Part 4: Bounded recognizer, computability, and correctness -/

section RecognizerDefsAndPrimrec

def digitAt (code base idx : ℕ) : ℕ :=
  (code / base ^ idx) % base

lemma exists_base_code {L K : ℕ} (hK : 0 < K) (f : Fin L → ℕ) (hf : ∀ i, f i < K) :
    ∃ code < K ^ L, ∀ i : Fin L, digitAt code K i.val = f i := by
  induction L with
  | zero =>
    exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨c, hc_lt, hc_eq⟩ := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    let d := f ⟨n, Nat.lt_succ_self n⟩
    have hd : d < K := hf ⟨n, Nat.lt_succ_self n⟩
    refine ⟨c + d * K ^ n, ?_, ?_⟩
    · have h1 : d + 1 ≤ K := hd
      calc c + d * K ^ n < K ^ n + d * K ^ n := Nat.add_lt_add_right hc_lt _
        _ = (d + 1) * K ^ n := by ring
        _ ≤ K * K ^ n := Nat.mul_le_mul_right _ h1
        _ = K ^ (n + 1) := by rw [pow_succ']
    · intro i
      unfold digitAt
      by_cases hi : i.val < n
      · have hpow : K ^ n = K ^ (n - i.val) * K ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi)]
        have hpos : 0 < K ^ i.val := pow_pos hK i.val
        have hdiv : (c + d * K ^ n) / K ^ i.val = c / K ^ i.val + d * K ^ (n - i.val) := by
          rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ hpos]
        rw [hdiv]
        have hdvd : K ∣ d * K ^ (n - i.val) := by
          have hge : 1 ≤ n - i.val := by omega
          rw [show n - i.val = (n - i.val - 1) + 1 by omega, pow_succ]
          exact ⟨d * K ^ (n - i.val - 1), by ring⟩
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
        exact hc_eq ⟨i.val, hi⟩
      · have hin : i.val = n := by omega
        have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
        rw [hin, Nat.add_mul_div_right _ _ (pow_pos hK n),
          Nat.div_eq_of_lt hc_lt, zero_add, Nat.mod_eq_of_lt hd, hi_eq]

def unitCoord (code : List ℤ) (k : ℕ) : ℤ := code.getD k 0

def mulCoord (r : ℕ) (code : List ℤ) (i j k : ℕ) : ℤ :=
  code.getD (r + (i * r + j) * r + k) 0

def coeffBound (code : List ℤ) : ℕ := listSumNat (code.map Int.natAbs)

def invBound (r : ℕ) (code : List ℤ) : ℕ := r ^ r * (coeffBound code + 1) ^ r

def gMul (gCode m x y : ℕ) : ℕ := digitAt gCode m (x * m + y)

def isGroupCode (m gCode : ℕ) : Prop :=
  (∀ x < m, gMul gCode m 0 x = x ∧ gMul gCode m x 0 = x) ∧
  (∀ x < m, ∀ y < m, ∀ z < m,
    gMul gCode m (gMul gCode m x y) z = gMul gCode m x (gMul gCode m y z)) ∧
  (∀ x < m, ∃ y < m, gMul gCode m x y = 0 ∧ gMul gCode m y x = 0)

def gInv (gCode m x : ℕ) : ℕ :=
  (List.range m).foldl (fun acc y => if gMul gCode m x y = 0 then y else acc) 0

def gConj (gCode m g x : ℕ) : ℕ :=
  gMul gCode m (gMul gCode m g x) (gInv gCode m g)

def sameClassBool (gCode m x y : ℕ) : Bool :=
  (List.range m).foldl (fun acc g => acc || decide (gConj gCode m g x = y)) false

def classRep (gCode m x : ℕ) : ℕ :=
  (List.range m).foldl
    (fun acc y => if y < acc ∧ sameClassBool gCode m x y = true then y else acc) x

def classReps (gCode m : ℕ) : List ℕ :=
  (List.range m).foldl (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) []

def classRepAt (gCode m i : ℕ) : ℕ := (classReps gCode m).getD i 0

def classSizeAt (gCode m i : ℕ) : ℕ :=
  let rep := classRepAt gCode m i
  listSumNat ((List.range m).map fun x => if classRep gCode m x = rep then 1 else 0)

def invClassAt (gCode m r i : ℕ) : ℕ :=
  let target := classRep gCode m (gInv gCode m (classRepAt gCode m i))
  (List.range r).foldl (fun acc j => if classRepAt gCode m j = target then j else acc) 0

def classMulAt (gCode m i₁ i₂ i₃ : ℕ) : ℕ :=
  let r₁ := classRepAt gCode m i₁
  let r₂ := classRepAt gCode m i₂
  let r₃ := classRepAt gCode m i₃
  listSumNat ((List.range m).map fun x =>
    listSumNat ((List.range m).map fun y =>
      if classRep gCode m x = r₁ ∧ classRep gCode m y = r₂ ∧ gMul gCode m x y = r₃
      then 1 else 0))

def xPoly (xCode m r j i : ℕ) : List ℤ :=
  (List.range m).map fun t => (digitAt xCode (m + 1) ((j * r + i) * m + t) : ℤ)

def mEntry (mCode B r t j : ℕ) : ℤ :=
  (digitAt mCode (2 * B + 1) (t * r + j) : ℤ) - (B : ℤ)

def yPoly (xCode mCode B m r j i : ℕ) : List ℤ :=
  polySumList ((List.range r).map fun t =>
    polyScale (mEntry mCode B r t j) (xPoly xCode m r t i))

def charTableOk (m r gCode xCode : ℕ) : Prop :=
  (∀ j < r, 0 < digitAt xCode (m + 1) ((j * r + 0) * m + 0) ∧
    ∀ t < m, 0 < t → digitAt xCode (m + 1) ((j * r + 0) * m + t) = 0) ∧
  (∀ j < r, ∀ k₁ < r, ∀ k₂ < r,
    polyZeroMod m (polySub
      (polyMul (polyScale (classSizeAt gCode m k₁ : ℤ) (xPoly xCode m r j k₁))
               (polyScale (classSizeAt gCode m k₂ : ℤ) (xPoly xCode m r j k₂)))
      (polyScale (digitAt xCode (m + 1) ((j * r + 0) * m + 0) : ℤ)
        (polySumList ((List.range r).map fun k₃ =>
          polyScale ((classMulAt gCode m k₁ k₂ k₃ * classSizeAt gCode m k₃ : ℕ) : ℤ)
            (xPoly xCode m r j k₃)))))) ∧
  (∀ j < r,
    polyZeroMod m (polySub
      (polySumList ((List.range r).map fun k =>
        polyScale (classSizeAt gCode m k : ℤ)
          (polyMul (xPoly xCode m r j k) (xPoly xCode m r j (invClassAt gCode m r k)))))
      [(m : ℤ)])) ∧
  (∀ j₁ < r, ∀ j₂ < r, j₁ ≠ j₂ →
    polyZeroMod m
      (polySumList ((List.range r).map fun k =>
        polyScale (classSizeAt gCode m k : ℤ)
          (polyMul (xPoly xCode m r j₁ k) (xPoly xCode m r j₂ (invClassAt gCode m r k))))))

def ringIsoOk (inp : ℕ × List ℤ) (m _gCode xCode mCode invCode : ℕ) : Prop :=
  let r := inp.1
  let code := inp.2
  let B := coeffBound code
  let B' := invBound r code
  (∀ a < r, ∀ b < r,
    listSumInt ((List.range r).map fun k =>
      mEntry mCode B r a k * mEntry invCode B' r k b) =
    if a = b then 1 else 0) ∧
  (∀ i < r,
    polyZeroMod m (polySub
      (polySumList ((List.range r).map fun j =>
        polyScale (unitCoord code j) (yPoly xCode mCode B m r j i)))
      [(1 : ℤ)])) ∧
  (∀ j₁ < r, ∀ j₂ < r, ∀ i < r,
    polyZeroMod m (polySub
      (polyMul (yPoly xCode mCode B m r j₁ i) (yPoly xCode mCode B m r j₂ i))
      (polySumList ((List.range r).map fun k =>
        polyScale (mulCoord r code j₁ j₂ k) (yPoly xCode mCode B m r k i)))))

def validMatchPred (inp : ℕ × List ℤ) : Prop :=
  let r := inp.1
  let code := inp.2
  let B := coeffBound code
  let B' := invBound r code
  0 < r ∧
  ∃ m < r ^ (2 ^ (r - 1)) + 1,
    0 < m ∧
    ∃ gCode < m ^ (m * m),
      isGroupCode m gCode ∧
      (classReps gCode m).length = r ∧
      ∃ xCode < (m + 1) ^ (r * r * m),
        charTableOk m r gCode xCode ∧
        ∃ mCode < (2 * B + 1) ^ (r * r),
          ∃ invCode < (2 * B' + 1) ^ (r * r),
            ringIsoOk inp m gCode xCode mCode invCode

-- Primrec proofs for every building block in Part 4

lemma primrec_digitAt {α : Type*} [Primcodable α] {c b i : α → ℕ}
    (hc : Primrec c) (hb : Primrec b) (hi : Primrec i) :
    Primrec (fun a => digitAt (c a) (b a) (i a)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec_nat_pow.comp hb hi)) hb

lemma primrec_unitCoord {α : Type*} [Primcodable α] {code : α → List ℤ} {k : α → ℕ}
    (hcode : Primrec code) (hk : Primrec k) :
    Primrec (fun a => unitCoord (code a) (k a)) :=
  (Primrec.list_getD (0 : ℤ)).comp hcode hk

lemma primrec_mulCoord {α : Type*} [Primcodable α] {r i j k : α → ℕ} {code : α → List ℤ}
    (hr : Primrec r) (hcode : Primrec code) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun a => mulCoord (r a) (code a) (i a) (j a) (k a)) :=
  (Primrec.list_getD (0 : ℤ)).comp hcode
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp hr
        (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hr) hj) hr))
      hk)

lemma primrec_coeffBound : Primrec coeffBound :=
  primrec_listSumNat.comp (Primrec.list_map Primrec.id (primrec_int_natAbs.comp Primrec.snd).to₂)

lemma primrec_invBound : Primrec₂ invBound :=
  (Primrec.nat_mul.comp
    (primrec_nat_pow.comp Primrec.fst Primrec.fst)
    (primrec_nat_pow.comp (Primrec.succ.comp (primrec_coeffBound.comp Primrec.snd)) Primrec.fst)).to₂

lemma primrec_gMul {α : Type*} [Primcodable α] {gCode m x y : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => gMul (gCode a) (m a) (x a) (y a)) :=
  primrec_digitAt hg hm (Primrec.nat_add.comp (Primrec.nat_mul.comp hx hm) hy)

lemma primrec_gInv {α : Type*} [Primcodable α] {gCode m x : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hx : Primrec x) :
    Primrec (fun a => gInv (gCode a) (m a) (x a)) :=
  Primrec.list_foldl (Primrec.list_range.comp hm) (Primrec.const 0)
    (Primrec.ite
      (Primrec.eq.comp
        (primrec_gMul (hg.comp Primrec.fst) (hm.comp Primrec.fst)
          (hx.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).to₂

lemma primrec_gConj {α : Type*} [Primcodable α] {gCode m g x : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hgg : Primrec g) (hx : Primrec x) :
    Primrec (fun a => gConj (gCode a) (m a) (g a) (x a)) :=
  primrec_gMul hg hm (primrec_gMul hg hm hgg hx) (primrec_gInv hg hm hgg)

lemma primrec_sameClassBool {α : Type*} [Primcodable α] {gCode m x y : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => sameClassBool (gCode a) (m a) (x a) (y a)) := by
  unfold sameClassBool
  have hstep : Primrec₂ (fun (a : α) (p : Bool × ℕ) =>
      p.1 || decide (gConj (gCode a) (m a) p.2 (x a) = y a)) := by
    refine (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const true)
      ((Primrec.eq.comp
        (primrec_gConj (hg.comp Primrec.fst) (hm.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd) (hx.comp Primrec.fst))
        (hy.comp Primrec.fst)).decide)).to₂.of_eq fun a p => ?_
    cases p.1 <;> rfl
  exact Primrec.list_foldl (Primrec.list_range.comp hm) (Primrec.const false) hstep

lemma primrec_classRep {α : Type*} [Primcodable α] {gCode m x : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hx : Primrec x) :
    Primrec (fun a => classRep (gCode a) (m a) (x a)) :=
  Primrec.list_foldl (Primrec.list_range.comp hm) hx
    (Primrec.ite
      (PrimrecPred.and
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.eq.comp
          (primrec_sameClassBool (hg.comp Primrec.fst) (hm.comp Primrec.fst)
            (hx.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.const true)))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).to₂

lemma primrec_classReps {α : Type*} [Primcodable α] {gCode m : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) :
    Primrec (fun a => classReps (gCode a) (m a)) :=
  Primrec.list_foldl (Primrec.list_range.comp hm) (Primrec.const ([] : List ℕ))
    (Primrec.ite
      (Primrec.eq.comp
        (primrec_classRep (hg.comp Primrec.fst) (hm.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)).to₂

lemma primrec_classRepAt {α : Type*} [Primcodable α] {gCode m i : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hi : Primrec i) :
    Primrec (fun a => classRepAt (gCode a) (m a) (i a)) :=
  (Primrec.list_getD 0).comp (primrec_classReps hg hm) hi

lemma primrec_classSizeAt {α : Type*} [Primcodable α] {gCode m i : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hi : Primrec i) :
    Primrec (fun a => classSizeAt (gCode a) (m a) (i a)) :=
  primrec_listSumNat.comp <|
    Primrec.list_map (Primrec.list_range.comp hm)
      (Primrec.ite
        (Primrec.eq.comp
          (primrec_classRep (hg.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd)
          (primrec_classRepAt (hg.comp Primrec.fst) (hm.comp Primrec.fst) (hi.comp Primrec.fst)))
        (Primrec.const 1) (Primrec.const 0)).to₂

lemma primrec_invClassAt {α : Type*} [Primcodable α] {gCode m r i : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m) (hr : Primrec r) (hi : Primrec i) :
    Primrec (fun a => invClassAt (gCode a) (m a) (r a) (i a)) := by
  have htarget : Primrec (fun a => classRep (gCode a) (m a) (gInv (gCode a) (m a) (classRepAt (gCode a) (m a) (i a)))) :=
    primrec_classRep hg hm (primrec_gInv hg hm (primrec_classRepAt hg hm hi))
  exact Primrec.list_foldl (Primrec.list_range.comp hr) (Primrec.const 0)
    (Primrec.ite
      (Primrec.eq.comp
        (primrec_classRepAt (hg.comp Primrec.fst) (hm.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd))
        (htarget.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)).to₂

lemma primrec_classMulAt {α : Type*} [Primcodable α] {gCode m i₁ i₂ i₃ : α → ℕ}
    (hg : Primrec gCode) (hm : Primrec m)
    (hi₁ : Primrec i₁) (hi₂ : Primrec i₂) (hi₃ : Primrec i₃) :
    Primrec (fun a => classMulAt (gCode a) (m a) (i₁ a) (i₂ a) (i₃ a)) := by
  have hinner : Primrec (fun p : α × ℕ =>
      listSumNat ((List.range (m p.1)).map fun y =>
        if classRep (gCode p.1) (m p.1) p.2 = classRepAt (gCode p.1) (m p.1) (i₁ p.1) ∧
           classRep (gCode p.1) (m p.1) y = classRepAt (gCode p.1) (m p.1) (i₂ p.1) ∧
           gMul (gCode p.1) (m p.1) p.2 y = classRepAt (gCode p.1) (m p.1) (i₃ p.1)
        then 1 else 0)) :=
    primrec_listSumNat.comp <|
      Primrec.list_map (Primrec.list_range.comp (hm.comp Primrec.fst))
        (Primrec.ite
          (PrimrecPred.and
            (Primrec.eq.comp
              (primrec_classRep (hg.comp (Primrec.fst.comp Primrec.fst))
                (hm.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
              (primrec_classRepAt (hg.comp (Primrec.fst.comp Primrec.fst))
                (hm.comp (Primrec.fst.comp Primrec.fst)) (hi₁.comp (Primrec.fst.comp Primrec.fst))))
            (PrimrecPred.and
              (Primrec.eq.comp
                (primrec_classRep (hg.comp (Primrec.fst.comp Primrec.fst))
                  (hm.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
                (primrec_classRepAt (hg.comp (Primrec.fst.comp Primrec.fst))
                  (hm.comp (Primrec.fst.comp Primrec.fst)) (hi₂.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.eq.comp
                (primrec_gMul (hg.comp (Primrec.fst.comp Primrec.fst))
                  (hm.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd)
                (primrec_classRepAt (hg.comp (Primrec.fst.comp Primrec.fst))
                  (hm.comp (Primrec.fst.comp Primrec.fst)) (hi₃.comp (Primrec.fst.comp Primrec.fst))))))
          (Primrec.const 1) (Primrec.const 0)).to₂
  exact primrec_listSumNat.comp (Primrec.list_map (Primrec.list_range.comp hm) hinner.to₂)

lemma primrec_xPoly {α : Type*} [Primcodable α] {xCode m r j i : α → ℕ}
    (hx : Primrec xCode) (hm : Primrec m) (hr : Primrec r) (hj : Primrec j) (hi : Primrec i) :
    Primrec (fun a => xPoly (xCode a) (m a) (r a) (j a) (i a)) :=
  Primrec.list_map (Primrec.list_range.comp hm)
    (primrec_int_ofNat.comp
      (primrec_digitAt (hx.comp Primrec.fst) (Primrec.succ.comp (hm.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp (hj.comp Primrec.fst) (hr.comp Primrec.fst))
              (hi.comp Primrec.fst))
            (hm.comp Primrec.fst))
          Primrec.snd))).to₂

lemma primrec_mEntry {α : Type*} [Primcodable α] {mCode B r t j : α → ℕ}
    (hmc : Primrec mCode) (hB : Primrec B) (hr : Primrec r) (ht : Primrec t) (hj : Primrec j) :
    Primrec (fun a => mEntry (mCode a) (B a) (r a) (t a) (j a)) :=
  primrec_int_sub.comp
    (primrec_int_ofNat.comp
      (primrec_digitAt hmc
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hB))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp ht hr) hj)))
    (primrec_int_ofNat.comp hB)

lemma primrec_yPoly {α : Type*} [Primcodable α] {xCode mCode B m r j i : α → ℕ}
    (hx : Primrec xCode) (hmc : Primrec mCode) (hB : Primrec B)
    (hm : Primrec m) (hr : Primrec r) (hj : Primrec j) (hi : Primrec i) :
    Primrec (fun a => yPoly (xCode a) (mCode a) (B a) (m a) (r a) (j a) (i a)) :=
  primrec_polySumList.comp <|
    Primrec.list_map (Primrec.list_range.comp hr)
      (primrec_polyScale.comp
        (primrec_mEntry (hmc.comp Primrec.fst) (hB.comp Primrec.fst)
          (hr.comp Primrec.fst) Primrec.snd (hj.comp Primrec.fst))
        (primrec_xPoly (hx.comp Primrec.fst) (hm.comp Primrec.fst)
          (hr.comp Primrec.fst) Primrec.snd (hi.comp Primrec.fst))).to₂

lemma primrecPred_isGroupCode : PrimrecPred (fun p : ℕ × ℕ => isGroupCode p.1 p.2) := by
  have hm : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hg : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have h1 : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ x < p.1, gMul p.2 p.1 0 x = x ∧ gMul p.2 p.1 x 0 = x) :=
    primrecPred_forall_lt hm <|
      PrimrecPred.and
        (Primrec.eq.comp
          (primrec_gMul (hg.comp Primrec.fst) (hm.comp Primrec.fst) (Primrec.const 0) Primrec.snd)
          Primrec.snd)
        (Primrec.eq.comp
          (primrec_gMul (hg.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd (Primrec.const 0))
          Primrec.snd)
  have h2 : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ x < p.1, ∀ y < p.1, ∀ z < p.1,
        gMul p.2 p.1 (gMul p.2 p.1 x y) z = gMul p.2 p.1 x (gMul p.2 p.1 y z)) :=
    primrecPred_forall_lt hm <|
      primrecPred_forall_lt (hm.comp Primrec.fst) <|
        primrecPred_forall_lt (hm.comp (Primrec.fst.comp Primrec.fst)) <|
          let mF := hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          let gF := hg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          let xF := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
          let yF := Primrec.snd.comp Primrec.fst
          let zF := Primrec.snd
          Primrec.eq.comp
            (primrec_gMul gF mF (primrec_gMul gF mF xF yF) zF)
            (primrec_gMul gF mF xF (primrec_gMul gF mF yF zF))
  have h3 : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ x < p.1, ∃ y < p.1, gMul p.2 p.1 x y = 0 ∧ gMul p.2 p.1 y x = 0) :=
    primrecPred_forall_lt hm <|
      primrecPred_exists_lt (hm.comp Primrec.fst) <|
        let mF := hm.comp (Primrec.fst.comp Primrec.fst)
        let gF := hg.comp (Primrec.fst.comp Primrec.fst)
        let xF := Primrec.snd.comp Primrec.fst
        let yF := Primrec.snd
        PrimrecPred.and
          (Primrec.eq.comp (primrec_gMul gF mF xF yF) (Primrec.const 0))
          (Primrec.eq.comp (primrec_gMul gF mF yF xF) (Primrec.const 0))
  exact h1.and (h2.and h3)

lemma primrecPred_charTableOk :
    PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) => charTableOk p.1.1 p.1.2 p.2.1 p.2.2) := by
  let pm : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.1.1
  let pr : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.1.2
  let pg : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.2.1
  let px : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun p => p.2.2
  have hm : Primrec pm := Primrec.fst.comp Primrec.fst
  have hr : Primrec pr := Primrec.snd.comp Primrec.fst
  have hg : Primrec pg := Primrec.fst.comp Primrec.snd
  have hx : Primrec px := Primrec.snd.comp Primrec.snd
  have h1 : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ∀ j < pr p, 0 < digitAt (px p) (pm p + 1) ((j * pr p + 0) * pm p + 0) ∧
        ∀ t < pm p, 0 < t → digitAt (px p) (pm p + 1) ((j * pr p + 0) * pm p + t) = 0) :=
    primrecPred_forall_lt hr <|
      PrimrecPred.and
        (Primrec.nat_lt.comp (Primrec.const 0)
          (primrec_digitAt (hx.comp Primrec.fst) (Primrec.succ.comp (hm.comp Primrec.fst))
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp
                (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (hr.comp Primrec.fst))
                  (Primrec.const 0))
                (hm.comp Primrec.fst))
              (Primrec.const 0))))
        (primrecPred_forall_lt (hm.comp Primrec.fst) <|
          primrecPred_imp (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
            (Primrec.eq.comp
              (primrec_digitAt (hx.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.succ.comp (hm.comp (Primrec.fst.comp Primrec.fst)))
                (Primrec.nat_add.comp
                  (Primrec.nat_mul.comp
                    (Primrec.nat_add.comp
                      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
                        (hr.comp (Primrec.fst.comp Primrec.fst)))
                      (Primrec.const 0))
                    (hm.comp (Primrec.fst.comp Primrec.fst)))
                  Primrec.snd))
              (Primrec.const 0)))
  have h2 : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ∀ j < pr p, ∀ k₁ < pr p, ∀ k₂ < pr p,
        polyZeroMod (pm p) (polySub
          (polyMul (polyScale (classSizeAt (pg p) (pm p) k₁ : ℤ) (xPoly (px p) (pm p) (pr p) j k₁))
                   (polyScale (classSizeAt (pg p) (pm p) k₂ : ℤ) (xPoly (px p) (pm p) (pr p) j k₂)))
          (polyScale (digitAt (px p) (pm p + 1) ((j * pr p + 0) * pm p + 0) : ℤ)
            (polySumList ((List.range (pr p)).map fun k₃ =>
              polyScale ((classMulAt (pg p) (pm p) k₁ k₂ k₃ * classSizeAt (pg p) (pm p) k₃ : ℕ) : ℤ)
                (xPoly (px p) (pm p) (pr p) j k₃)))))) :=
    primrecPred_forall_lt hr <|
      primrecPred_forall_lt (hr.comp Primrec.fst) <|
        primrecPred_forall_lt (hr.comp (Primrec.fst.comp Primrec.fst)) <| by
          let T3 := ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ
          have base : Primrec (fun q : T3 => q.1.1.1) :=
            Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
          have mF : Primrec (fun q : T3 => pm q.1.1.1) := hm.comp base
          have rF : Primrec (fun q : T3 => pr q.1.1.1) := hr.comp base
          have gF : Primrec (fun q : T3 => pg q.1.1.1) := hg.comp base
          have xF : Primrec (fun q : T3 => px q.1.1.1) := hx.comp base
          have jF : Primrec (fun q : T3 => q.1.1.2) :=
            Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
          have k1F : Primrec (fun q : T3 => q.1.2) := Primrec.snd.comp Primrec.fst
          have k2F : Primrec (fun q : T3 => q.2) := Primrec.snd
          have hL : Primrec (fun q : T3 =>
              polyMul (polyScale (classSizeAt (pg q.1.1.1) (pm q.1.1.1) q.1.2 : ℤ)
                        (xPoly (px q.1.1.1) (pm q.1.1.1) (pr q.1.1.1) q.1.1.2 q.1.2))
                      (polyScale (classSizeAt (pg q.1.1.1) (pm q.1.1.1) q.2 : ℤ)
                        (xPoly (px q.1.1.1) (pm q.1.1.1) (pr q.1.1.1) q.1.1.2 q.2))) :=
            primrec_polyMul.comp
              (primrec_polyScale.comp (primrec_int_ofNat.comp (primrec_classSizeAt gF mF k1F))
                (primrec_xPoly xF mF rF jF k1F))
              (primrec_polyScale.comp (primrec_int_ofNat.comp (primrec_classSizeAt gF mF k2F))
                (primrec_xPoly xF mF rF jF k2F))
          have hd0 : Primrec (fun q : T3 =>
              (digitAt (px q.1.1.1) (pm q.1.1.1 + 1) ((q.1.1.2 * pr q.1.1.1 + 0) * pm q.1.1.1 + 0) : ℤ)) :=
            primrec_int_ofNat.comp <|
              primrec_digitAt xF (Primrec.succ.comp mF)
                (Primrec.nat_add.comp
                  (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp jF rF)
                    (Primrec.const 0)) mF)
                  (Primrec.const 0))
          have hRsum : Primrec (fun q : T3 =>
              polySumList ((List.range (pr q.1.1.1)).map fun k₃ =>
                polyScale ((classMulAt (pg q.1.1.1) (pm q.1.1.1) q.1.2 q.2 k₃ *
                    classSizeAt (pg q.1.1.1) (pm q.1.1.1) k₃ : ℕ) : ℤ)
                  (xPoly (px q.1.1.1) (pm q.1.1.1) (pr q.1.1.1) q.1.1.2 k₃))) :=
            primrec_polySumList.comp <|
              Primrec.list_map (Primrec.list_range.comp rF)
                (primrec_polyScale.comp
                  (primrec_int_ofNat.comp
                    (Primrec.nat_mul.comp
                      (primrec_classMulAt (gF.comp Primrec.fst) (mF.comp Primrec.fst)
                        (k1F.comp Primrec.fst) (k2F.comp Primrec.fst) Primrec.snd)
                      (primrec_classSizeAt (gF.comp Primrec.fst) (mF.comp Primrec.fst) Primrec.snd)))
                  (primrec_xPoly (xF.comp Primrec.fst) (mF.comp Primrec.fst)
                    (rF.comp Primrec.fst) (jF.comp Primrec.fst) Primrec.snd)).to₂
          exact primrecRel_polyZeroMod.comp mF
            (primrec_polySub.comp hL (primrec_polyScale.comp hd0 hRsum))
  have h3 : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ∀ j < pr p,
        polyZeroMod (pm p) (polySub
          (polySumList ((List.range (pr p)).map fun k =>
            polyScale (classSizeAt (pg p) (pm p) k : ℤ)
              (polyMul (xPoly (px p) (pm p) (pr p) j k)
                (xPoly (px p) (pm p) (pr p) j (invClassAt (pg p) (pm p) (pr p) k)))))
          [(pm p : ℤ)])) :=
    primrecPred_forall_lt hr <| by
      let T1 := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ
      have mF : Primrec (fun q : T1 => pm q.1) := hm.comp Primrec.fst
      have rF : Primrec (fun q : T1 => pr q.1) := hr.comp Primrec.fst
      have gF : Primrec (fun q : T1 => pg q.1) := hg.comp Primrec.fst
      have xF : Primrec (fun q : T1 => px q.1) := hx.comp Primrec.fst
      have jF : Primrec (fun q : T1 => q.2) := Primrec.snd
      have hL : Primrec (fun q : T1 =>
          polySumList ((List.range (pr q.1)).map fun k =>
            polyScale (classSizeAt (pg q.1) (pm q.1) k : ℤ)
              (polyMul (xPoly (px q.1) (pm q.1) (pr q.1) q.2 k)
                (xPoly (px q.1) (pm q.1) (pr q.1) q.2 (invClassAt (pg q.1) (pm q.1) (pr q.1) k))))) :=
        primrec_polySumList.comp <|
          Primrec.list_map (Primrec.list_range.comp rF)
            (primrec_polyScale.comp
              (primrec_int_ofNat.comp (primrec_classSizeAt (gF.comp Primrec.fst) (mF.comp Primrec.fst) Primrec.snd))
              (primrec_polyMul.comp
                (primrec_xPoly (xF.comp Primrec.fst) (mF.comp Primrec.fst) (rF.comp Primrec.fst)
                  (jF.comp Primrec.fst) Primrec.snd)
                (primrec_xPoly (xF.comp Primrec.fst) (mF.comp Primrec.fst) (rF.comp Primrec.fst)
                  (jF.comp Primrec.fst)
                  (primrec_invClassAt (gF.comp Primrec.fst) (mF.comp Primrec.fst)
                    (rF.comp Primrec.fst) Primrec.snd)))).to₂
      have hR : Primrec (fun q : T1 => [(pm q.1 : ℤ)]) :=
        Primrec.list_cons.comp (primrec_int_ofNat.comp mF) (Primrec.const [])
      exact primrecRel_polyZeroMod.comp mF (primrec_polySub.comp hL hR)
  have h4 : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      ∀ j₁ < pr p, ∀ j₂ < pr p, j₁ ≠ j₂ →
        polyZeroMod (pm p)
          (polySumList ((List.range (pr p)).map fun k =>
            polyScale (classSizeAt (pg p) (pm p) k : ℤ)
              (polyMul (xPoly (px p) (pm p) (pr p) j₁ k)
                (xPoly (px p) (pm p) (pr p) j₂ (invClassAt (pg p) (pm p) (pr p) k)))))) :=
    primrecPred_forall_lt hr <|
      primrecPred_forall_lt (hr.comp Primrec.fst) <|
        primrecPred_imp (PrimrecPred.not (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)) <| by
          let T2 := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ
          have base : Primrec (fun q : T2 => q.1.1) := Primrec.fst.comp Primrec.fst
          have mF : Primrec (fun q : T2 => pm q.1.1) := hm.comp base
          have rF : Primrec (fun q : T2 => pr q.1.1) := hr.comp base
          have gF : Primrec (fun q : T2 => pg q.1.1) := hg.comp base
          have xF : Primrec (fun q : T2 => px q.1.1) := hx.comp base
          have j1F : Primrec (fun q : T2 => q.1.2) := Primrec.snd.comp Primrec.fst
          have j2F : Primrec (fun q : T2 => q.2) := Primrec.snd
          have hL : Primrec (fun q : T2 =>
              polySumList ((List.range (pr q.1.1)).map fun k =>
                polyScale (classSizeAt (pg q.1.1) (pm q.1.1) k : ℤ)
                  (polyMul (xPoly (px q.1.1) (pm q.1.1) (pr q.1.1) q.1.2 k)
                    (xPoly (px q.1.1) (pm q.1.1) (pr q.1.1) q.2
                      (invClassAt (pg q.1.1) (pm q.1.1) (pr q.1.1) k))))) :=
            primrec_polySumList.comp <|
              Primrec.list_map (Primrec.list_range.comp rF)
                (primrec_polyScale.comp
                  (primrec_int_ofNat.comp (primrec_classSizeAt (gF.comp Primrec.fst) (mF.comp Primrec.fst) Primrec.snd))
                  (primrec_polyMul.comp
                    (primrec_xPoly (xF.comp Primrec.fst) (mF.comp Primrec.fst) (rF.comp Primrec.fst)
                      (j1F.comp Primrec.fst) Primrec.snd)
                    (primrec_xPoly (xF.comp Primrec.fst) (mF.comp Primrec.fst) (rF.comp Primrec.fst)
                      (j2F.comp Primrec.fst)
                      (primrec_invClassAt (gF.comp Primrec.fst) (mF.comp Primrec.fst)
                        (rF.comp Primrec.fst) Primrec.snd)))).to₂
          exact primrecRel_polyZeroMod.comp mF hL
  exact h1.and (h2.and (h3.and h4))

lemma primrecPred_ringIsoOk :
    PrimrecPred (fun p : ((ℕ × List ℤ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
      ringIsoOk p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let S := ((ℕ × List ℤ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))
  have hr : Primrec (fun p : S => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec (fun p : S => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun p : S => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hx : Primrec (fun p : S => p.2.1) := Primrec.fst.comp Primrec.snd
  have hmc : Primrec (fun p : S => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hinv : Primrec (fun p : S => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hB : Primrec (fun p : S => coeffBound p.1.1.2) := primrec_coeffBound.comp hcode
  have hB' : Primrec (fun p : S => invBound p.1.1.1 p.1.1.2) := primrec_invBound.comp hr hcode
  have h1 : PrimrecPred (fun p : S =>
      ∀ a < p.1.1.1, ∀ b < p.1.1.1,
        listSumInt ((List.range p.1.1.1).map fun k =>
          mEntry p.2.2.1 (coeffBound p.1.1.2) p.1.1.1 a k *
          mEntry p.2.2.2 (invBound p.1.1.1 p.1.1.2) p.1.1.1 k b) =
        if a = b then 1 else 0) :=
    primrecPred_forall_lt hr <|
      primrecPred_forall_lt (hr.comp Primrec.fst) <| by
        let S2 := (S × ℕ) × ℕ
        have base : Primrec (fun q : S2 => q.1.1) := Primrec.fst.comp Primrec.fst
        have rF : Primrec (fun q : S2 => q.1.1.1.1.1) := hr.comp base
        have mcF : Primrec (fun q : S2 => q.1.1.2.2.1) := hmc.comp base
        have invF : Primrec (fun q : S2 => q.1.1.2.2.2) := hinv.comp base
        have BF : Primrec (fun q : S2 => coeffBound q.1.1.1.1.2) := hB.comp base
        have B'F : Primrec (fun q : S2 => invBound q.1.1.1.1.1 q.1.1.1.1.2) := hB'.comp base
        have aF : Primrec (fun q : S2 => q.1.2) := Primrec.snd.comp Primrec.fst
        have bF : Primrec (fun q : S2 => q.2) := Primrec.snd
        have hsum : Primrec (fun q : S2 =>
            listSumInt ((List.range q.1.1.1.1.1).map fun k =>
              mEntry q.1.1.2.2.1 (coeffBound q.1.1.1.1.2) q.1.1.1.1.1 q.1.2 k *
              mEntry q.1.1.2.2.2 (invBound q.1.1.1.1.1 q.1.1.1.1.2) q.1.1.1.1.1 k q.2)) :=
          primrec_listSumInt.comp <|
            Primrec.list_map (Primrec.list_range.comp rF)
              (primrec_int_mul.comp
                (primrec_mEntry (mcF.comp Primrec.fst) (BF.comp Primrec.fst)
                  (rF.comp Primrec.fst) (aF.comp Primrec.fst) Primrec.snd)
                (primrec_mEntry (invF.comp Primrec.fst) (B'F.comp Primrec.fst)
                  (rF.comp Primrec.fst) Primrec.snd (bF.comp Primrec.fst))).to₂
        have hrhs : Primrec (fun q : S2 => if q.1.2 = q.2 then (1 : ℤ) else 0) :=
          Primrec.ite (Primrec.eq.comp aF bF)
            (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ))
        exact Primrec.eq.comp hsum hrhs
  have h2 : PrimrecPred (fun p : S =>
      ∀ i < p.1.1.1,
        polyZeroMod p.1.2.1 (polySub
          (polySumList ((List.range p.1.1.1).map fun j =>
            polyScale (unitCoord p.1.1.2 j)
              (yPoly p.2.1 p.2.2.1 (coeffBound p.1.1.2) p.1.2.1 p.1.1.1 j i)))
          [(1 : ℤ)])) :=
    primrecPred_forall_lt hr <| by
      let S1 := S × ℕ
      have rF : Primrec (fun q : S1 => q.1.1.1.1) := hr.comp Primrec.fst
      have codeF : Primrec (fun q : S1 => q.1.1.1.2) := hcode.comp Primrec.fst
      have mF : Primrec (fun q : S1 => q.1.1.2.1) := hm.comp Primrec.fst
      have xF : Primrec (fun q : S1 => q.1.2.1) := hx.comp Primrec.fst
      have mcF : Primrec (fun q : S1 => q.1.2.2.1) := hmc.comp Primrec.fst
      have BF : Primrec (fun q : S1 => coeffBound q.1.1.1.2) := hB.comp Primrec.fst
      have iF : Primrec (fun q : S1 => q.2) := Primrec.snd
      have hL : Primrec (fun q : S1 =>
          polySumList ((List.range q.1.1.1.1).map fun j =>
            polyScale (unitCoord q.1.1.1.2 j)
              (yPoly q.1.2.1 q.1.2.2.1 (coeffBound q.1.1.1.2) q.1.1.2.1 q.1.1.1.1 j q.2))) :=
        primrec_polySumList.comp <|
          Primrec.list_map (Primrec.list_range.comp rF)
            (primrec_polyScale.comp
              (primrec_unitCoord (codeF.comp Primrec.fst) Primrec.snd)
              (primrec_yPoly (xF.comp Primrec.fst) (mcF.comp Primrec.fst) (BF.comp Primrec.fst)
                (mF.comp Primrec.fst) (rF.comp Primrec.fst) Primrec.snd (iF.comp Primrec.fst))).to₂
      exact primrecRel_polyZeroMod.comp mF (primrec_polySub.comp hL (Primrec.const [(1 : ℤ)]))
  have h3 : PrimrecPred (fun p : S =>
      ∀ j₁ < p.1.1.1, ∀ j₂ < p.1.1.1, ∀ i < p.1.1.1,
        polyZeroMod p.1.2.1 (polySub
          (polyMul (yPoly p.2.1 p.2.2.1 (coeffBound p.1.1.2) p.1.2.1 p.1.1.1 j₁ i)
                   (yPoly p.2.1 p.2.2.1 (coeffBound p.1.1.2) p.1.2.1 p.1.1.1 j₂ i))
          (polySumList ((List.range p.1.1.1).map fun k =>
            polyScale (mulCoord p.1.1.1 p.1.1.2 j₁ j₂ k)
              (yPoly p.2.1 p.2.2.1 (coeffBound p.1.1.2) p.1.2.1 p.1.1.1 k i))))) :=
    primrecPred_forall_lt hr <|
      primrecPred_forall_lt (hr.comp Primrec.fst) <|
        primrecPred_forall_lt (hr.comp (Primrec.fst.comp Primrec.fst)) <| by
          let S3 := ((S × ℕ) × ℕ) × ℕ
          have base : Primrec (fun q : S3 => q.1.1.1) :=
            Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
          have rF : Primrec (fun q : S3 => q.1.1.1.1.1.1) := hr.comp base
          have codeF : Primrec (fun q : S3 => q.1.1.1.1.1.2) := hcode.comp base
          have mF : Primrec (fun q : S3 => q.1.1.1.1.2.1) := hm.comp base
          have xF : Primrec (fun q : S3 => q.1.1.1.2.1) := hx.comp base
          have mcF : Primrec (fun q : S3 => q.1.1.1.2.2.1) := hmc.comp base
          have BF : Primrec (fun q : S3 => coeffBound q.1.1.1.1.1.2) := hB.comp base
          have j1F : Primrec (fun q : S3 => q.1.1.2) :=
            Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
          have j2F : Primrec (fun q : S3 => q.1.2) := Primrec.snd.comp Primrec.fst
          have iF : Primrec (fun q : S3 => q.2) := Primrec.snd
          have hL : Primrec (fun q : S3 =>
              polyMul (yPoly q.1.1.1.2.1 q.1.1.1.2.2.1 (coeffBound q.1.1.1.1.1.2)
                        q.1.1.1.1.2.1 q.1.1.1.1.1.1 q.1.1.2 q.2)
                      (yPoly q.1.1.1.2.1 q.1.1.1.2.2.1 (coeffBound q.1.1.1.1.1.2)
                        q.1.1.1.1.2.1 q.1.1.1.1.1.1 q.1.2 q.2)) :=
            primrec_polyMul.comp
              (primrec_yPoly xF mcF BF mF rF j1F iF)
              (primrec_yPoly xF mcF BF mF rF j2F iF)
          have hR : Primrec (fun q : S3 =>
              polySumList ((List.range q.1.1.1.1.1.1).map fun k =>
                polyScale (mulCoord q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.2 q.1.2 k)
                  (yPoly q.1.1.1.2.1 q.1.1.1.2.2.1 (coeffBound q.1.1.1.1.1.2)
                    q.1.1.1.1.2.1 q.1.1.1.1.1.1 k q.2))) :=
            primrec_polySumList.comp <|
              Primrec.list_map (Primrec.list_range.comp rF)
                (primrec_polyScale.comp
                  (primrec_mulCoord (rF.comp Primrec.fst) (codeF.comp Primrec.fst)
                    (j1F.comp Primrec.fst) (j2F.comp Primrec.fst) Primrec.snd)
                  (primrec_yPoly (xF.comp Primrec.fst) (mcF.comp Primrec.fst) (BF.comp Primrec.fst)
                    (mF.comp Primrec.fst) (rF.comp Primrec.fst) Primrec.snd (iF.comp Primrec.fst))).to₂
          exact primrecRel_polyZeroMod.comp mF (primrec_polySub.comp hL hR)
  exact h1.and (h2.and h3)

lemma primrecPred_validMatchPred : PrimrecPred validMatchPred := by
  have hr : Primrec (fun inp : ℕ × List ℤ => inp.1) := Primrec.fst
  have hcode : Primrec (fun inp : ℕ × List ℤ => inp.2) := Primrec.snd
  have hmBound : Primrec (fun inp : ℕ × List ℤ => inp.1 ^ (2 ^ (inp.1 - 1)) + 1) :=
    Primrec.succ.comp (primrec_nat_pow.comp hr
      (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp hr (Primrec.const 1))))
  refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) hr) ?_
  refine primrecPred_exists_lt hmBound ?_
  -- state: (inp, m)
  have hm1 : Primrec (fun p : (ℕ × List ℤ) × ℕ => p.2) := Primrec.snd
  have hr1 : Primrec (fun p : (ℕ × List ℤ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hgBound : Primrec (fun p : (ℕ × List ℤ) × ℕ => p.2 ^ (p.2 * p.2)) :=
    primrec_nat_pow.comp hm1 (Primrec.nat_mul.comp hm1 hm1)
  refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) hm1) ?_
  refine primrecPred_exists_lt hgBound ?_
  -- state: ((inp, m), gCode)
  have hm2 : Primrec (fun p : ((ℕ × List ℤ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hg2 : Primrec (fun p : ((ℕ × List ℤ) × ℕ) × ℕ => p.2) := Primrec.snd
  have hr2 : Primrec (fun p : ((ℕ × List ℤ) × ℕ) × ℕ => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hxBound : Primrec (fun p : ((ℕ × List ℤ) × ℕ) × ℕ =>
      (p.1.2 + 1) ^ (p.1.1.1 * p.1.1.1 * p.1.2)) :=
    primrec_nat_pow.comp (Primrec.succ.comp hm2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hr2 hr2) hm2)
  refine PrimrecPred.and (primrecPred_isGroupCode.comp (Primrec.pair hm2 hg2)) ?_
  refine PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp (primrec_classReps hg2 hm2)) hr2) ?_
  refine primrecPred_exists_lt hxBound ?_
  -- state: (((inp, m), gCode), xCode)
  have hm3 : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hr3 : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hcode3 : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hg3 : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hx3 : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  have hmCodeBound : Primrec (fun p : (((ℕ × List ℤ) × ℕ) × ℕ) × ℕ =>
      (2 * coeffBound p.1.1.1.2 + 1) ^ (p.1.1.1.1 * p.1.1.1.1)) :=
    primrec_nat_pow.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_coeffBound.comp hcode3)))
      (Primrec.nat_mul.comp hr3 hr3)
  refine PrimrecPred.and
    (primrecPred_charTableOk.comp (Primrec.pair (Primrec.pair hm3 hr3) (Primrec.pair hg3 hx3))) ?_
  refine primrecPred_exists_lt hmCodeBound ?_
  -- state: ((((inp, m), gCode), xCode), mCode)
  have hr4 : Primrec (fun p : ((((ℕ × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hcode4 : Primrec (fun p : ((((ℕ × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hinvBound4 : Primrec (fun p : ((((ℕ × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ =>
      (2 * invBound p.1.1.1.1.1 p.1.1.1.1.2 + 1) ^ (p.1.1.1.1.1 * p.1.1.1.1.1)) :=
    primrec_nat_pow.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_invBound.comp hr4 hcode4)))
      (Primrec.nat_mul.comp hr4 hr4)
  refine primrecPred_exists_lt hinvBound4 ?_
  -- state: (((((inp, m), gCode), xCode), mCode), invCode)
  let S5 := (((((ℕ × List ℤ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ
  have base5 : Primrec (fun p : S5 => p.1.1) := Primrec.fst.comp Primrec.fst
  have hinp5 : Primrec (fun p : S5 => p.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp base5))
  have hm5 : Primrec (fun p : S5 => p.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp base5))
  have hg5 : Primrec (fun p : S5 => p.1.1.1.2) := Primrec.snd.comp (Primrec.fst.comp base5)
  have hx5 : Primrec (fun p : S5 => p.1.1.2) := Primrec.snd.comp base5
  have hmc5 : Primrec (fun p : S5 => p.1.2) := Primrec.snd.comp Primrec.fst
  have hinv5 : Primrec (fun p : S5 => p.2) := Primrec.snd
  exact primrecPred_ringIsoOk.comp
    (Primrec.pair (Primrec.pair hinp5 (Primrec.pair hm5 hg5))
      (Primrec.pair hx5 (Primrec.pair hmc5 hinv5)))

end RecognizerDefsAndPrimrec

section CorrectnessHelpers

lemma list_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (k : Fin n) (d : α) :
    (List.ofFn f).getD k.val d = f k := by
  simp [List.getD_eq_getElem?_getD, k.isLt]

lemma list_flatten_ofFn_getD {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α)
    (i : Fin m) (j : Fin n) (d : α) :
    ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => f a b).flatten).getD (i.val * n + j.val) d =
      f i j := by
  have hlen : ∀ (k : ℕ) (g : Fin k → Fin n → α),
      ((List.ofFn fun a : Fin k => List.ofFn fun b : Fin n => g a b).flatten).length = k * n := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a => g a.succ)]
      ring
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_ofFn]; exact j.isLt)]
      simp [j.isLt]
    · intro i'
      simp only [Fin.val_succ]
      have hge : (List.ofFn fun b : Fin n => f 0 b).length ≤ (i'.val + 1) * n + j.val := by
        rw [List.length_ofFn]; nlinarith
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn]
      have hsub : (i'.val + 1) * n + j.val - n = i'.val * n + j.val := by
        have : (i'.val + 1) * n = i'.val * n + n := by ring
        omega
      rw [hsub]
      simpa [List.getD_eq_getElem?_getD] using ih (fun a b => f a.succ b) i'

lemma tableCode_unitCoord {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) (k : Fin r) :
    unitCoord (tableCode b).2 k.val = b.repr 1 k := by
  unfold unitCoord tableCode
  dsimp only
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_ofFn]; exact k.isLt)]
  simp [k.isLt]

lemma tableCode_mulCoord {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) (i j k : Fin r) :
    mulCoord r (tableCode b).2 i.val j.val k.val = b.repr (b i * b j) k := by
  unfold mulCoord tableCode
  dsimp only
  have hge : (List.ofFn fun t : Fin r => b.repr 1 t).length ≤ r + (i.val * r + j.val) * r + k.val := by
    rw [List.length_ofFn]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.length_ofFn]
  have hsub : r + (i.val * r + j.val) * r + k.val - r = (i.val * r + j.val) * r + k.val := by omega
  rw [hsub]
  have hflat : ((List.ofFn fun i' : Fin r => List.ofFn fun j' : Fin r => List.ofFn fun k' : Fin r =>
      b.repr (b i' * b j') k').flatten) =
      List.ofFn fun p : Fin (r * r) =>
        List.ofFn fun k' : Fin r =>
          b.repr (b ⟨p.val / r, Nat.div_lt_of_lt_mul p.isLt⟩ *
                  b ⟨p.val % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩) k' := by
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    refine List.ext_getElem ?_ ?_
    · have hlen : ∀ (m : ℕ) (g : Fin m → Fin r → List ℤ),
          ((List.ofFn fun a : Fin m => List.ofFn fun c : Fin r => g a c).flatten).length = m * r := by
        intro m
        induction m with
        | zero => intro g; simp
        | succ m ihm =>
          intro g
          rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
            ihm (fun a => g a.succ)]
          ring
      rw [hlen, List.length_ofFn]
    · intro idx h1 h2
      rw [List.length_ofFn] at h2
      let a : Fin r := ⟨idx / r, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)⟩
      let c : Fin r := ⟨idx % r, Nat.mod_lt _ hr_pos⟩
      have hidx : idx = a.val * r + c.val := by
        dsimp [a, c]; rw [mul_comm]; exact (Nat.div_add_mod idx r).symm
      have hL := list_flatten_ofFn_getD
        (fun (a' : Fin r) (c' : Fin r) => List.ofFn fun k' : Fin r => b.repr (b a' * b c') k') a c []
      rw [← hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hL
      rw [hL, List.getElem_ofFn]
  rw [hflat]
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  let p : Fin (r * r) := ⟨i.val * r + j.val, by
    have h1 : i.val + 1 ≤ r := i.isLt
    calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right r h1⟩
  have hres := list_flatten_ofFn_getD
    (fun (p' : Fin (r * r)) (k' : Fin r) =>
      b.repr (b ⟨p'.val / r, Nat.div_lt_of_lt_mul p'.isLt⟩ *
              b ⟨p'.val % r, Nat.mod_lt _ hr_pos⟩) k') p k 0
  have hp_div : p.val / r = i.val := by
    dsimp [p]
    rw [mul_comm i.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hp_mod : p.val % r = j.val := by
    dsimp [p]
    rw [mul_comm i.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h1 : (⟨p.val / r, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin r) = i :=
    Fin.ext hp_div
  have h2 : (⟨p.val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = j := Fin.ext hp_mod
  rw [h1, h2] at hres
  simpa [p, List.getD_eq_getElem?_getD] using hres

lemma list_sum_map_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (g : α → ℕ) :
    ((List.ofFn f).map g).sum = ∑ i : Fin n, g (f i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, ih (fun i => f i.succ), Fin.sum_univ_succ]

lemma tableCode_sum_abs_le {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) (j : Fin r) :
    ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j * b i) k).natAbs ≤ coeffBound (tableCode b).2 := by
  unfold coeffBound
  rw [listSumNat_eq_sum]
  unfold tableCode
  dsimp only
  rw [List.map_append, List.sum_append]
  have hge : ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j * b i) k).natAbs ≤
      ∑ j' : Fin r, ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j' * b i) k).natAbs :=
    Finset.single_le_sum (f := fun j' : Fin r => ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j' * b i) k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have heq : (((((List.ofFn fun i' : Fin r => List.ofFn fun j' : Fin r =>
      List.ofFn fun k' : Fin r => b.repr (b i' * b j') k').flatten).flatten).map Int.natAbs).sum) =
      ∑ j' : Fin r, ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j' * b i) k).natAbs := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_flatten, List.sum_flatten,
      List.map_map]
    rw [list_sum_map_ofFn]
    refine Finset.sum_congr rfl fun j' _ => ?_
    dsimp only [Function.comp_apply]
    rw [list_sum_map_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    exact list_sum_map_ofFn (fun k => b.repr (b j' * b i) k) Int.natAbs
  rw [heq]
  omega

lemma complex_norm_intCast_eq_natAbs (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    have h : (Int.negSucc n : ℂ) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h, norm_neg, Complex.norm_natCast]
    rfl

lemma subring_zsmul_val {G : Type*} (S : Subring (G → ℂ)) (c : ℤ) (y : S) (g : G) :
    (c • y).1 g = (c : ℂ) * y.1 g := by
  simp [zsmul_eq_mul]

lemma iso_matrix_entry_bound {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R)
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (D : GroupCharData G) (bG : Module.Basis (Fin D.n) ℤ (virtualCharacterRing G))
    (hbG : ∀ t, (bG t).1 = (D.V t).character)
    (φ : R ≃+* virtualCharacterRing G) (hr : 0 < r) (t : Fin D.n) (j : Fin r) :
    (bG.repr (φ (b j)) t).natAbs ≤ coeffBound (tableCode b).2 := by
  let B_j : ℕ := ∑ i : Fin r, ∑ k : Fin r, (b.repr (b j * b i) k).natAbs
  have hBj_le : B_j ≤ coeffBound (tableCode b).2 := tableCode_sum_abs_le b j
  have hval_bound : ∀ g : G, ‖(φ (b j)).1 g‖ ≤ (B_j : ℝ) := by
    intro g
    let ψ : R →+* ℂ :=
      { toFun := fun x => (φ x).1 g
        map_one' := by rw [map_one]; rfl
        map_mul' := fun x y => by rw [map_mul]; rfl
        map_zero' := by rw [map_zero]; rfl
        map_add' := fun x y => by rw [map_add]; rfl }
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin r => ‖ψ (b i)‖) hne
    have hi₀_pos : 0 < ‖ψ (b i₀)‖ := by
      by_contra hle
      have h0 : ‖ψ (b i₀)‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
      have hall0 : ∀ i : Fin r, ψ (b i) = 0 := fun i => by
        have hle' : ‖ψ (b i)‖ ≤ 0 := h0 ▸ hi₀_max i (Finset.mem_univ i)
        exact norm_eq_zero.mp (le_antisymm hle' (norm_nonneg _))
      have h1 : ψ 1 = 0 := by
        rw [← b.sum_repr 1, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_zsmul, hall0 i, smul_zero]
      rw [map_one] at h1
      exact one_ne_zero h1
    have hmul : ‖ψ (b j)‖ * ‖ψ (b i₀)‖ ≤ (B_j : ℝ) * ‖ψ (b i₀)‖ := by
      have h1 : ψ (b j) * ψ (b i₀) = ∑ k : Fin r, (b.repr (b j * b i₀) k : ℂ) * ψ (b k) := by
        conv_lhs => rw [← map_mul, ← b.sum_repr (b j * b i₀), map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
      calc ‖ψ (b j)‖ * ‖ψ (b i₀)‖ = ‖ψ (b j) * ψ (b i₀)‖ := (norm_mul _ _).symm
        _ = ‖∑ k : Fin r, (b.repr (b j * b i₀) k : ℂ) * ψ (b k)‖ := by rw [h1]
        _ ≤ ∑ k : Fin r, ‖(b.repr (b j * b i₀) k : ℂ) * ψ (b k)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin r, ((b.repr (b j * b i₀) k).natAbs : ℝ) * ‖ψ (b i₀)‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, complex_norm_intCast_eq_natAbs]
          exact mul_le_mul_of_nonneg_left (hi₀_max k (Finset.mem_univ k)) (Nat.cast_nonneg _)
        _ = (∑ k : Fin r, ((b.repr (b j * b i₀) k).natAbs : ℝ)) * ‖ψ (b i₀)‖ := by
          rw [Finset.sum_mul]
        _ ≤ (B_j : ℝ) * ‖ψ (b i₀)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hle_sum : ∑ k : Fin r, (b.repr (b j * b i₀) k).natAbs ≤ B_j :=
            Finset.single_le_sum (f := fun i : Fin r => ∑ k : Fin r, (b.repr (b j * b i) k).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          exact_mod_cast hle_sum
    exact le_of_mul_le_mul_right hmul hi₀_pos
  have hchar_star : ∀ (s : Fin D.n) (g : G), (D.V s).character g⁻¹ = star ((D.V s).character g) := by
    intro s g
    have hm_pos : 0 < Fintype.card G := Fintype.card_pos
    have hg_pow : g ^ Fintype.card G = 1 := pow_card_eq_one
    have hginv : g⁻¹ = g ^ (Fintype.card G - 1) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hm_pos, hg_pow]
    have hf_pow : ((D.V s).ρ g) ^ Fintype.card G = 1 := by
      rw [← map_pow, hg_pow, map_one]
    obtain ⟨_, _, _, hst⟩ := end_pow_eq_one_trace_roots hm_pos ((D.V s).ρ g) hf_pow
    change LinearMap.trace ℂ (D.V s) ((D.V s).ρ g⁻¹) = star (LinearMap.trace ℂ (D.V s) ((D.V s).ρ g))
    rw [hginv, map_pow]
    exact hst
  let M : Fin D.n → ℤ := fun s => bG.repr (φ (b j)) s
  have hφ_expand : ∀ g : G, (φ (b j)).1 g = ∑ s : Fin D.n, (M s : ℂ) * (D.V s).character g := fun g => by
    have h := congr_arg (fun y : virtualCharacterRing G => y.1 g) (bG.sum_repr (φ (b j))).symm
    simpa [M, hbG, zsmul_eq_mul] using h
  have hφ_star : ∀ g : G, (φ (b j)).1 g⁻¹ = star ((φ (b j)).1 g) := fun g => by
    rw [hφ_expand g⁻¹, hφ_expand g, star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul', star_intCast, hchar_star s g, mul_comm]
  have hparseval_C :
      ∑ g : G, (φ (b j)).1 g * (φ (b j)).1 g⁻¹ =
        (Fintype.card G : ℂ) * ∑ s : Fin D.n, ((M s : ℂ) * (M s : ℂ)) := by
    have h1 : ∑ g : G, (φ (b j)).1 g * (φ (b j)).1 g⁻¹ =
        ∑ s : Fin D.n, ∑ u : Fin D.n,
          (M s : ℂ) * (M u : ℂ) * ∑ g : G, (D.V s).character g * (D.V u).character g⁻¹ := by
      simp_rw [hφ_expand]
      calc ∑ g : G, (∑ s : Fin D.n, (M s : ℂ) * (D.V s).character g) *
            (∑ u : Fin D.n, (M u : ℂ) * (D.V u).character g⁻¹)
          = ∑ g : G, ∑ s : Fin D.n, ∑ u : Fin D.n,
              (M s : ℂ) * (M u : ℂ) * ((D.V s).character g * (D.V u).character g⁻¹) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ s : Fin D.n, ∑ g : G, ∑ u : Fin D.n,
              (M s : ℂ) * (M u : ℂ) * ((D.V s).character g * (D.V u).character g⁻¹) := Finset.sum_comm
        _ = ∑ s : Fin D.n, ∑ u : Fin D.n, ∑ g : G,
              (M s : ℂ) * (M u : ℂ) * ((D.V s).character g * (D.V u).character g⁻¹) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have horth : ∀ u : Fin D.n,
        ∑ g : G, (D.V s).character g * (D.V u).character g⁻¹ =
          if s = u then (Fintype.card G : ℂ) else 0 := fun u => by
      have h := D.hOrthonorm s u
      have hmul := congr_arg ((Fintype.card G : ℂ) * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul
      simpa using hmul
    simp only [horth, mul_ite, mul_zero]
    rw [Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro u _ hus; simp [Ne.symm hus]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
  have hparseval_R :
      (Fintype.card G : ℝ) * ∑ s : Fin D.n, (M s : ℝ) ^ 2 = ∑ g : G, ‖(φ (b j)).1 g‖ ^ 2 := by
    have hre := congr_arg Complex.re hparseval_C
    have hL : (∑ g : G, (φ (b j)).1 g * (φ (b j)).1 g⁻¹).re = ∑ g : G, ‖(φ (b j)).1 g‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hφ_star g, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hR : ((Fintype.card G : ℂ) * ∑ s : Fin D.n, ((M s : ℂ) * (M s : ℂ))).re =
        (Fintype.card G : ℝ) * ∑ s : Fin D.n, (M s : ℝ) ^ 2 := by
      have hcast : ((Fintype.card G : ℂ) * ∑ s : Fin D.n, ((M s : ℂ) * (M s : ℂ))) =
          (((Fintype.card G : ℝ) * ∑ s : Fin D.n, (M s : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast [pow_two]; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hL, hR] at hre
    exact hre.symm
  have hsq_le : (M t : ℝ) ^ 2 ≤ (B_j : ℝ) ^ 2 := by
    have hsum_le : (Fintype.card G : ℝ) * ∑ s : Fin D.n, (M s : ℝ) ^ 2 ≤
        (Fintype.card G : ℝ) * (B_j : ℝ) ^ 2 := by
      rw [hparseval_R]
      calc ∑ g : G, ‖(φ (b j)).1 g‖ ^ 2
          ≤ ∑ _g : G, (B_j : ℝ) ^ 2 := Finset.sum_le_sum fun g _ =>
            sq_le_sq' (by linarith [norm_nonneg ((φ (b j)).1 g), hval_bound g]) (hval_bound g)
        _ = (Fintype.card G : ℝ) * (B_j : ℝ) ^ 2 := by simp
    have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_le' : ∑ s : Fin D.n, (M s : ℝ) ^ 2 ≤ (B_j : ℝ) ^ 2 :=
      le_of_mul_le_mul_left hsum_le hcard_pos
    have hsingle : (M t : ℝ) ^ 2 ≤ ∑ s : Fin D.n, (M s : ℝ) ^ 2 :=
      Finset.single_le_sum (fun s _ => sq_nonneg (M s : ℝ)) (Finset.mem_univ t)
    exact hsingle.trans hsum_le'
  have hnat_sq : (M t).natAbs * (M t).natAbs ≤ B_j * B_j := by
    have h1 : (((M t).natAbs * (M t).natAbs : ℕ) : ℝ) ≤ ((B_j * B_j : ℕ) : ℝ) := by
      have hmt : ((M t).natAbs : ℝ) ^ 2 = (M t : ℝ) ^ 2 := by
        simp
      simpa [pow_two, hmt] using hsq_le
    exact_mod_cast h1
  have hnat_le : (M t).natAbs ≤ B_j := by nlinarith
  exact hnat_le.trans hBj_le

lemma int_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ k ∈ s, f k).natAbs = ∏ k ∈ s, (f k).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

lemma inv_matrix_entry_bound {r B : ℕ} (M N : Matrix (Fin r) (Fin r) ℤ)
    (hMN : M * N = 1) (hM : ∀ i j, (M i j).natAbs ≤ B) :
    ∀ i j, (N i j).natAbs ≤ r ^ r * (B + 1) ^ r := by
  have hdet : M.det * N.det = 1 := by
    rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have hdet_sq : M.det * M.det = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hdet_abs : M.det.natAbs = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hN_eq : N = M.det • M.adjugate := by
    have hCA : (M.det • M.adjugate) * M = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
    calc N = 1 * N := (Matrix.one_mul N).symm
      _ = ((M.det • M.adjugate) * M) * N := by rw [hCA]
      _ = (M.det • M.adjugate) * (M * N) := Matrix.mul_assoc _ _ _
      _ = M.det • M.adjugate := by rw [hMN, Matrix.mul_one]
  intro i j
  rw [hN_eq, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, hdet_abs, one_mul, Matrix.adjugate_apply]
  let A : Matrix (Fin r) (Fin r) ℤ := M.updateRow j (Pi.single i 1)
  have hA : ∀ p q : Fin r, (A p q).natAbs ≤ B + 1 := fun p q => by
    dsimp [A]
    by_cases hp : p = j
    · subst hp
      rw [Matrix.updateRow_self]
      by_cases hq : q = i
      · subst hq; simp
      · simp [hq]
    · rw [Matrix.updateRow_ne hp]
      exact (hM p q).trans (Nat.le_succ B)
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ k : Fin r, A (σ k) k).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ • ∏ k : Fin r, A (σ k) k).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (B + 1) ^ r := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul]
        have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, int_natAbs_prod]
        calc ∏ k : Fin r, (A (σ k) k).natAbs
            ≤ ∏ _k : Fin r, (B + 1) := Finset.prod_le_prod' fun k _ => hA (σ k) k
          _ = (B + 1) ^ r := by simp
    _ = Nat.factorial r * (B + 1) ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    _ ≤ r ^ r * (B + 1) ^ r := Nat.mul_le_mul_right _ (Nat.factorial_le_pow r)

-- Group structure and conjugacy class properties from a valid group code

lemma gInv_spec {m gCode : ℕ} (_hm : 0 < m) (hg : isGroupCode m gCode) {x : ℕ} (hx : x < m) :
    gInv gCode m x < m ∧ gMul gCode m x (gInv gCode m x) = 0 ∧ gMul gCode m (gInv gCode m x) x = 0 := by
  obtain ⟨h1, hassoc, hinv⟩ := hg
  obtain ⟨y₀, hy₀_lt, hy₀_r, hy₀_l⟩ := hinv x hx
  have huniq : ∀ y < m, gMul gCode m x y = 0 → y = y₀ := fun y hy hxy => by
    have h0 : gMul gCode m 0 y = y := (h1 y hy).1
    have h0' : gMul gCode m y₀ 0 = y₀ := (h1 y₀ hy₀_lt).2
    calc y = gMul gCode m 0 y := h0.symm
      _ = gMul gCode m (gMul gCode m y₀ x) y := by rw [hy₀_l]
      _ = gMul gCode m y₀ (gMul gCode m x y) := hassoc y₀ hy₀_lt x hx y hy
      _ = gMul gCode m y₀ 0 := by rw [hxy]
      _ = y₀ := h0'
  have hfold : ∀ k ≤ m,
      (List.range k).foldl (fun acc y => if gMul gCode m x y = 0 then y else acc) 0 =
        if y₀ < k then y₀ else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
      by_cases hjeq : j = y₀
      · subst hjeq
        simp [hy₀_r]
      · have hjne : gMul gCode m x j ≠ 0 := fun h0 => hjeq (huniq j (by omega) h0)
        rw [if_neg hjne]
        by_cases hlt : y₀ < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  have heq : gInv gCode m x = y₀ := by
    unfold gInv
    rw [hfold m le_rfl, if_pos hy₀_lt]
  rw [heq]
  exact ⟨hy₀_lt, hy₀_r, hy₀_l⟩

structure CodeGroup (m : ℕ) where
  grp : Group (Fin m)

def groupOfCode (m gCode : ℕ) (hm : 0 < m) (hg : isGroupCode m gCode) : CodeGroup m :=
  ⟨{ mul := fun x y => ⟨gMul gCode m x.val y.val, Nat.mod_lt _ hm⟩
     one := ⟨0, hm⟩
     inv := fun x => ⟨gInv gCode m x.val, (gInv_spec hm hg x.isLt).1⟩
     div := fun x y => ⟨gMul gCode m x.val (gInv gCode m y.val), Nat.mod_lt _ hm⟩
     div_eq_mul_inv := fun _ _ => rfl
     mul_assoc := fun x y z => Fin.ext (hg.2.1 x.val x.isLt y.val y.isLt z.val z.isLt)
     one_mul := fun x => Fin.ext (hg.1 x.val x.isLt).1
     mul_one := fun x => Fin.ext (hg.1 x.val x.isLt).2
     inv_mul_cancel := fun x => Fin.ext (gInv_spec hm hg x.isLt).2.2 }⟩

lemma groupOfCode_conjClasses_spec {m gCode : ℕ} (hm : 0 < m) (hg : isGroupCode m gCode) :
    let G := (groupOfCode m gCode hm hg).grp
    (∀ x y : Fin m, sameClassBool gCode m x.val y.val = true ↔
      @ConjClasses.mk (Fin m) G.toMonoid x = @ConjClasses.mk (Fin m) G.toMonoid y) ∧
    (∀ x : Fin m, classRep gCode m x.val < m ∧
      (@ConjClasses.mk (Fin m) G.toMonoid x =
        @ConjClasses.mk (Fin m) G.toMonoid ⟨classRep gCode m x.val, by
          have : classRep gCode m x.val ≤ x.val := by
            unfold classRep
            have hle : ∀ (l : List ℕ) (acc : ℕ),
                l.foldl (fun a y => if y < a ∧ sameClassBool gCode m x.val y = true then y else a) acc ≤ acc := by
              intro l
              induction l with
              | nil => intro acc; exact le_rfl
              | cons a t ih =>
                intro acc
                simp only [List.foldl_cons]
                refine (ih _).trans ?_
                split_ifs with h
                · exact le_of_lt h.1
                · exact le_rfl
            exact hle _ _
          exact lt_of_le_of_lt this x.isLt⟩) ∧
      (∀ y : Fin m, @ConjClasses.mk (Fin m) G.toMonoid x = @ConjClasses.mk (Fin m) G.toMonoid y →
        classRep gCode m x.val ≤ y.val)) := by
  let G := (groupOfCode m gCode hm hg).grp
  have hsame : ∀ x y : Fin m, sameClassBool gCode m x.val y.val = true ↔
      @ConjClasses.mk (Fin m) G.toMonoid x = @ConjClasses.mk (Fin m) G.toMonoid y := by
    intro x y
    have hfold : ∀ (k : ℕ) (acc : Bool),
        (List.range k).foldl (fun a g => a || decide (gConj gCode m g x.val = y.val)) acc = true ↔
          acc = true ∨ ∃ g < k, gConj gCode m g x.val = y.val := by
      intro k
      induction k with
      | zero => intro acc; simp
      | succ j ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.or_eq_true,
          ih acc, decide_eq_true_eq]
        constructor
        · rintro ((h | ⟨g, hgj, hge⟩) | heq)
          · exact Or.inl h
          · exact Or.inr ⟨g, by omega, hge⟩
          · exact Or.inr ⟨j, Nat.lt_succ_self j, heq⟩
        · rintro (h | ⟨g, hgj, hge⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hgj' : g < j
            · exact Or.inl (Or.inr ⟨g, hgj', hge⟩)
            · have hgj_eq : g = j := by omega
              subst hgj_eq
              exact Or.inr hge
    unfold sameClassBool
    rw [hfold m false]
    simp only [Bool.false_eq_true, false_or]
    rw [@ConjClasses.mk_eq_mk_iff_isConj (Fin m) G.toMonoid, @isConj_iff (Fin m) G]
    constructor
    · rintro ⟨g, hgm, hge⟩
      refine ⟨⟨g, hgm⟩, Fin.ext ?_⟩
      exact hge
    · rintro ⟨g, hg_eq⟩
      refine ⟨g.val, g.isLt, ?_⟩
      exact congr_arg Fin.val hg_eq
  refine ⟨hsame, ?_⟩
  intro x
  have hinv : ∀ k ≤ m,
      let r := (List.range k).foldl
        (fun acc y => if y < acc ∧ sameClassBool gCode m x.val y = true then y else acc) x.val
      r ≤ x.val ∧ sameClassBool gCode m x.val r = true ∧
        ∀ y < k, sameClassBool gCode m x.val y = true → r ≤ y := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨le_rfl, (hsame x x).mpr rfl, fun y hy => by omega⟩
    | succ j ih =>
      obtain ⟨hle, hsam, hmin⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range j).foldl
        (fun acc y => if y < acc ∧ sameClassBool gCode m x.val y = true then y else acc) x.val
      by_cases hcond : j < cur ∧ sameClassBool gCode m x.val j = true
      · rw [if_pos hcond]
        refine ⟨(le_of_lt hcond.1).trans hle, hcond.2, fun y hy hsy => ?_⟩
        by_cases hyj : y < j
        · exact (le_of_lt hcond.1).trans (hmin y hyj hsy)
        · omega
      · rw [if_neg hcond]
        refine ⟨hle, hsam, fun y hy hsy => ?_⟩
        by_cases hyj : y < j
        · exact hmin y hyj hsy
        · have hy_eq : y = j := by omega
          subst hy_eq
          by_contra hgt
          exact hcond ⟨by omega, hsy⟩
  obtain ⟨hle, hsam, hmin⟩ := hinv m le_rfl
  refine ⟨lt_of_le_of_lt hle x.isLt, (hsame x ⟨classRep gCode m x.val, lt_of_le_of_lt hle x.isLt⟩).mp hsam,
    fun y hy => hmin y.val y.isLt ((hsame x y).mpr hy)⟩

lemma classReps_spec {m gCode : ℕ} (hm : 0 < m) (hg : isGroupCode m gCode) :
    let G := (groupOfCode m gCode hm hg).grp
    let L := classReps gCode m
    (∀ x ∈ L, x < m ∧ classRep gCode m x = x) ∧
    (∀ x < m, classRep gCode m x = x → x ∈ L) ∧
    L.Nodup ∧
    0 < L.length ∧
    classRepAt gCode m 0 = 0 ∧
    (Function.Bijective (fun k : Fin L.length =>
      @ConjClasses.mk (Fin m) G.toMonoid
        ⟨classRepAt gCode m k.val, by
          have hmem : classRepAt gCode m k.val ∈ L := by
            unfold classRepAt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
            exact List.getElem_mem k.isLt
          have hlt : ∀ a ∈ L, a < m := by
            unfold L classReps
            have hfold : ∀ (n : ℕ), ∀ a ∈ (List.range n).foldl
                (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) [], a < n := by
              intro n
              induction n with
              | zero => intro a ha; simp at ha
              | succ j ih =>
                intro a ha
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ha
                split_ifs at ha with h
                · rcases List.mem_append.mp ha with ha1 | ha2
                  · exact Nat.lt_succ_of_lt (ih a ha1)
                  · simp at ha2; omega
                · exact Nat.lt_succ_of_lt (ih a ha)
            exact hfold m
          exact hlt _ hmem⟩)) := by
  let G := (groupOfCode m gCode hm hg).grp
  obtain ⟨hsame, hcrep⟩ := groupOfCode_conjClasses_spec hm hg
  have hfold_spec : ∀ k ≤ m,
      let Lk := (List.range k).foldl
        (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) []
      (∀ x ∈ Lk, x < k ∧ classRep gCode m x = x) ∧
      (∀ x < k, classRep gCode m x = x → x ∈ Lk) ∧
      Lk.Nodup := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1, h2, hnd⟩ := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range j).foldl
        (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) []
      by_cases hcond : classRep gCode m j = j
      · rw [if_pos hcond]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · obtain ⟨hlt, hcr⟩ := h1 x hx1
            exact ⟨Nat.lt_succ_of_lt hlt, hcr⟩
          · rcases List.mem_singleton.mp hx2 with rfl
            exact ⟨Nat.lt_succ_self _, hcond⟩
        · intro x hxj hcr
          by_cases hlt : x < j
          · exact List.mem_append_left _ (h2 x hlt hcr)
          · have hxeq : x = j := by omega
            subst hxeq
            exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton j, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          exact (h1 a ha).1.ne
      · rw [if_neg hcond]
        refine ⟨fun x hx => ⟨Nat.lt_succ_of_lt (h1 x hx).1, (h1 x hx).2⟩, fun x hxj hcr => ?_, hnd⟩
        have hlt : x < j := by
          by_contra hge
          have hxeq : x = j := by omega
          subst hxeq
          exact hcond hcr
        exact h2 x hlt hcr
  obtain ⟨hmem_all, hall_mem, hnodup⟩ := hfold_spec m le_rfl
  have hrep0 : classRep gCode m 0 = 0 := by
    have hle := (hcrep ⟨0, hm⟩).2.2 ⟨0, hm⟩ rfl
    simp only at hle
    omega
  have h0_mem : 0 ∈ classReps gCode m := hall_mem 0 hm hrep0
  have hlen_pos : 0 < (classReps gCode m).length :=
    List.length_pos_of_mem h0_mem
  have hhead0 : classRepAt gCode m 0 = 0 := by
    have hstep0 : ∀ k, 1 ≤ k → k ≤ m →
        ((List.range k).foldl
          (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) []).getD 0 0 = 0 := by
      intro k hk1 hkm
      induction k with
      | zero => omega
      | succ j ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases j with
        | zero => simp [hrep0]
        | succ j' =>
          have ih' := ih (by omega) (by omega)
          have hne_nil : 0 < ((List.range (j' + 1)).foldl
              (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) []).length := by
            have h0m : 0 ∈ (List.range (j' + 1)).foldl
                (fun acc x => if classRep gCode m x = x then acc ++ [x] else acc) [] :=
              (hfold_spec (j' + 1) (by omega)).2.1 0 (by omega) hrep0
            exact List.length_pos_of_mem h0m
          split_ifs
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hne_nil]
            simpa [List.getD_eq_getElem?_getD] using ih'
          · exact ih'
    exact hstep0 m hm le_rfl
  refine ⟨hmem_all, hall_mem, hnodup, hlen_pos, hhead0, ?_, ?_⟩
  · intro k₁ k₂ h12
    have hx1_mem : classRepAt gCode m k₁.val ∈ classReps gCode m := by
      unfold classRepAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k₁.isLt, Option.getD_some]
      exact List.getElem_mem k₁.isLt
    have hx2_mem : classRepAt gCode m k₂.val ∈ classReps gCode m := by
      unfold classRepAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k₂.isLt, Option.getD_some]
      exact List.getElem_mem k₂.isLt
    let x₁ : Fin m := ⟨classRepAt gCode m k₁.val, (hmem_all _ hx1_mem).1⟩
    let x₂ : Fin m := ⟨classRepAt gCode m k₂.val, (hmem_all _ hx2_mem).1⟩
    have hcr1 : classRep gCode m x₁.val = x₁.val := (hmem_all _ hx1_mem).2
    have hcr2 : classRep gCode m x₂.val = x₂.val := (hmem_all _ hx2_mem).2
    have hle1 : x₁.val ≤ x₂.val := by
      rw [← hcr1]; exact (hcrep x₁).2.2 x₂ h12
    have hle2 : x₂.val ≤ x₁.val := by
      rw [← hcr2]; exact (hcrep x₂).2.2 x₁ h12.symm
    have hxeq : GetElem.getElem (classReps gCode m) k₁.val k₁.isLt =
        GetElem.getElem (classReps gCode m) k₂.val k₂.isLt := by
      have h1 : x₁.val = GetElem.getElem (classReps gCode m) k₁.val k₁.isLt := by
        dsimp [x₁, classRepAt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k₁.isLt, Option.getD_some]
      have h2 : x₂.val = GetElem.getElem (classReps gCode m) k₂.val k₂.isLt := by
        dsimp [x₂, classRepAt]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k₂.isLt, Option.getD_some]
      omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hxeq)
  · intro c
    let g : Fin m := Quotient.out c
    have hg_eq : @ConjClasses.mk (Fin m) G.toMonoid g = c := Quotient.out_eq c
    let rval := classRep gCode m g.val
    have hr_lt : rval < m := (hcrep g).1
    have hr_mk : @ConjClasses.mk (Fin m) G.toMonoid g =
        @ConjClasses.mk (Fin m) G.toMonoid ⟨rval, hr_lt⟩ := (hcrep g).2.1
    have hr_fix : classRep gCode m rval = rval := by
      have h1 : classRep gCode m rval ≤ rval := (hcrep ⟨rval, hr_lt⟩).2.2 ⟨rval, hr_lt⟩ rfl
      have h2 : rval ≤ classRep gCode m rval := by
        have hmk : @ConjClasses.mk (Fin m) G.toMonoid g =
            @ConjClasses.mk (Fin m) G.toMonoid ⟨classRep gCode m rval, (hcrep ⟨rval, hr_lt⟩).1⟩ :=
          hr_mk.trans (hcrep ⟨rval, hr_lt⟩).2.1
        exact (hcrep g).2.2 _ hmk
      omega
    have hr_mem : rval ∈ classReps gCode m := hall_mem rval hr_lt hr_fix
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr_mem
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    have hget : classRepAt gCode m idx = rval := by
      unfold classRepAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
    have hfin : (⟨classRepAt gCode m idx, by
        have := hmem_all (classRepAt gCode m idx) (by
          unfold classRepAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact List.getElem_mem hidx_lt)
        exact this.1⟩ : Fin m) = ⟨rval, hr_lt⟩ := Fin.ext hget
    dsimp only
    rw [hfin, ← hr_mk, hg_eq]

lemma groupCharData_central_eq {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (D : GroupCharData G) {r : ℕ} (rep : Fin r → G)
    (hbij : Function.Bijective (fun k : Fin r => ConjClasses.mk (rep k)))
    (j : Fin D.n) (k₁ k₂ : Fin r) :
    ((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k₁)).card : ℂ) *
      (D.V j).character (rep k₁) *
    (((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k₂)).card : ℂ) *
      (D.V j).character (rep k₂)) =
    (D.d j : ℂ) * ∑ k₃ : Fin r,
      ((Finset.univ.filter fun p : G × G =>
        ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
        ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
        p.1 * p.2 = rep k₃).card : ℂ) *
      (((Finset.univ.filter fun g : G => ConjClasses.mk g = ConjClasses.mk (rep k₃)).card : ℂ) *
        (D.V j).character (rep k₃)) := by
  let eRep : Fin r ≃ ConjClasses G := Equiv.ofBijective _ hbij
  have h1 := D.hzEquiv_classSum (ConjClasses.mk (rep k₁)) (rep k₁) rfl j
  have h2 := D.hzEquiv_classSum (ConjClasses.mk (rep k₂)) (rep k₂) rfl j
  have hmul_K := classSum_mul G (ConjClasses.mk (rep k₁)) (ConjClasses.mk (rep k₂))
    (fun c => rep (eRep.symm c)) (fun c => eRep.apply_symm_apply c)
  let K1 : Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    ⟨classSum G (ConjClasses.mk (rep k₁)), classSum_mem_center G _⟩
  let K2 : Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    ⟨classSum G (ConjClasses.mk (rep k₂)), classSum_mem_center G _⟩
  have hKprod : K1 * K2 = ∑ k₃ : Fin r,
      ((Finset.univ.filter fun p : G × G =>
        ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
        ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
        p.1 * p.2 = rep k₃).card : ℂ) •
      (⟨classSum G (ConjClasses.mk (rep k₃)), classSum_mem_center G _⟩ :
        Subalgebra.center ℂ (MonoidAlgebra ℂ G)) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    change classSum G (ConjClasses.mk (rep k₁)) * classSum G (ConjClasses.mk (rep k₂)) = _
    rw [hmul_K]
    refine Fintype.sum_equiv eRep.symm _ _ fun c => ?_
    have hc : ConjClasses.mk (rep (eRep.symm c)) = c := eRep.apply_symm_apply c
    rw [hc]
  have hz := congr_fun (congr_arg D.zEquiv hKprod) j
  rw [map_mul, Pi.mul_apply, map_sum, Finset.sum_apply] at hz
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hz
  have hmul_d : D.zEquiv K1 j * (D.d j : ℂ) * (D.zEquiv K2 j * (D.d j : ℂ)) =
      (D.d j : ℂ) * ∑ k₃ : Fin r,
        ((Finset.univ.filter fun p : G × G =>
          ConjClasses.mk p.1 = ConjClasses.mk (rep k₁) ∧
          ConjClasses.mk p.2 = ConjClasses.mk (rep k₂) ∧
          p.1 * p.2 = rep k₃).card : ℂ) *
        (D.zEquiv ⟨classSum G (ConjClasses.mk (rep k₃)), classSum_mem_center G _⟩ j * (D.d j : ℂ)) := by
    calc D.zEquiv K1 j * (D.d j : ℂ) * (D.zEquiv K2 j * (D.d j : ℂ))
        = (D.d j : ℂ) * ((D.zEquiv K1 j * D.zEquiv K2 j) * (D.d j : ℂ)) := by ring
      _ = (D.d j : ℂ) * ((∑ k₃ : Fin r, _) * (D.d j : ℂ)) := by rw [hz]
      _ = _ := by rw [Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun k₃ _ => by ring
  rw [h1, h2] at hmul_d
  rw [hmul_d]
  congr 1
  refine Finset.sum_congr rfl fun k₃ _ => ?_
  rw [D.hzEquiv_classSum (ConjClasses.mk (rep k₃)) (rep k₃) rfl j]

lemma validMatchPred_tableCode_iff {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) :
    validMatchPred (tableCode b) ↔ boundedMatch b := by
  classical
  let code := (tableCode b).2
  let B := coeffBound code
  let B' := invBound r code
  change validMatchPred (r, code) ↔ boundedMatch b
  constructor
  · rintro ⟨hr_pos, m, hm_le_succ, hm_pos, gCode, -, hg_code, hreps_len, xCode, -,
      ⟨hx_deg, hx_cent, hx_norm, hx_orth⟩, mCode, -, invCode, -, ⟨hMN_eq, hunit_eq, hmul_eq⟩⟩
    have hm_le : m ≤ r ^ (2 ^ (r - 1)) := Nat.lt_succ_iff.mp hm_le_succ
    let grp : Group (Fin m) := (groupOfCode m gCode hm_pos hg_code).grp
    let D := @buildGroupCharData (Fin m) grp inferInstance inferInstance
    obtain ⟨hsame, hcrep⟩ := groupOfCode_conjClasses_spec hm_pos hg_code
    obtain ⟨hmem_all, hall_mem, hnodup, hlen_pos, hhead0, hbij_reps⟩ :=
      classReps_spec hm_pos hg_code
    let rep : Fin r → Fin m := fun k =>
      ⟨classRepAt gCode m k.val, (hmem_all _ (by
        unfold classRepAt
        have hk : k.val < (classReps gCode m).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk)).1⟩
    have hrep_bij : Function.Bijective (fun k : Fin r => @ConjClasses.mk (Fin m) grp.toMonoid (rep k)) := by
      let eLen : Fin r ≃ Fin (classReps gCode m).length := finCongr hreps_len.symm
      have hcomp : (fun k : Fin r => @ConjClasses.mk (Fin m) grp.toMonoid (rep k)) =
          (fun k : Fin (classReps gCode m).length =>
            @ConjClasses.mk (Fin m) grp.toMonoid
              ⟨classRepAt gCode m k.val, (hmem_all _ (by
                unfold classRepAt
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
                exact List.getElem_mem k.isLt)).1⟩) ∘ eLen := by
        ext k; rfl
      rw [hcomp]
      exact hbij_reps.comp eLen.bijective
    have hrn : r = D.n := by
      rw [D.hn]
      have h1 := Fintype.card_congr (Equiv.ofBijective _ hrep_bij)
      simpa using h1
    have hclassRep_eq : ∀ x : Fin m, ∀ k : Fin r,
        classRep gCode m x.val = classRepAt gCode m k.val ↔
          @ConjClasses.mk (Fin m) grp.toMonoid x = @ConjClasses.mk (Fin m) grp.toMonoid (rep k) := by
      intro x k
      have hcrk : classRep gCode m (rep k).val = (rep k).val :=
        (hmem_all _ (by
          dsimp [rep, classRepAt]
          have hk : k.val < (classReps gCode m).length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk)).2
      constructor
      · intro heq
        have h1 : (⟨classRep gCode m x.val, (hcrep x).1⟩ : Fin m) = rep k := Fin.ext heq
        rw [(hcrep x).2.1, h1]
      · intro hmk
        have hle1 : classRep gCode m x.val ≤ (rep k).val := (hcrep x).2.2 (rep k) hmk
        have hle2 : (rep k).val ≤ classRep gCode m x.val := by
          rw [← hcrk]
          exact (hcrep (rep k)).2.2 ⟨classRep gCode m x.val, (hcrep x).1⟩
            (hmk.symm.trans (hcrep x).2.1)
        exact le_antisymm hle1 hle2
    have hclassSize_eq : ∀ k : Fin r,
        classSizeAt gCode m k.val =
          (Finset.univ.filter fun g : Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid g = @ConjClasses.mk (Fin m) grp.toMonoid (rep k)).card := by
      intro k
      unfold classSizeAt
      rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : classRep gCode m g.val = classRepAt gCode m k.val
      · rw [if_pos h, if_pos ((hclassRep_eq g k).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hclassRep_eq g k).mpr h'))]
    have hinvClass_spec : ∀ k : Fin r,
        invClassAt gCode m r k.val < r ∧
        @ConjClasses.mk (Fin m) grp.toMonoid (rep ⟨invClassAt gCode m r k.val, by
          unfold invClassAt
          have hlt : ∀ (n : ℕ) (acc : ℕ), acc < r → n ≤ r →
              (List.range n).foldl (fun a j =>
                if classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val))
                then j else a) acc < r := by
            intro n
            induction n with
            | zero => intro acc hacc _; exact hacc
            | succ l ihl =>
              intro acc hacc hlr
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              split_ifs
              · omega
              · exact ihl acc hacc (by omega)
          exact hlt r 0 hr_pos le_rfl⟩) =
          @ConjClasses.mk (Fin m) grp.toMonoid (grp.inv (rep k)) := by
      intro k
      obtain ⟨j₀, hj₀⟩ := hrep_bij.2 (@ConjClasses.mk (Fin m) grp.toMonoid (grp.inv (rep k)))
      have htarg : classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) = classRepAt gCode m j₀.val :=
        (hclassRep_eq (grp.inv (rep k)) j₀).mpr hj₀.symm
      have huniq : ∀ j : ℕ, j < r →
          classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) →
          j = j₀.val := fun j hj hjeq => by
        rw [htarg] at hjeq
        have hj1 : j < (classReps gCode m).length := by omega
        have hj2 : j₀.val < (classReps gCode m).length := by omega
        have hget : GetElem.getElem (classReps gCode m) j hj1 =
            GetElem.getElem (classReps gCode m) j₀.val hj2 := by
          unfold classRepAt at hjeq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hjeq
          exact hjeq
        exact (List.Nodup.getElem_inj_iff hnodup).mp hget
      have hfold : ∀ n ≤ r,
          (List.range n).foldl (fun acc j =>
            if classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val))
            then j else acc) 0 = if j₀.val < n then j₀.val else 0 := by
        intro n hn
        induction n with
        | zero => simp
        | succ l ihl =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihl (by omega)]
          by_cases hlj : l = j₀.val
          · subst hlj; simp [htarg]
          · have hne : classRepAt gCode m l ≠
                classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) :=
              fun heq => hlj (huniq l (by omega) heq)
            rw [if_neg hne]
            by_cases hlt : j₀.val < l
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
      have hval : invClassAt gCode m r k.val = j₀.val := by
        unfold invClassAt
        rw [hfold r le_rfl, if_pos j₀.isLt]
      refine ⟨by rw [hval]; exact j₀.isLt, ?_⟩
      have hfin : (⟨invClassAt gCode m r k.val, by rw [hval]; exact j₀.isLt⟩ : Fin r) = j₀ :=
        Fin.ext hval
      rw [hfin]
      exact hj₀
    have hclassMul_eq : ∀ k₁ k₂ k₃ : Fin r,
        classMulAt gCode m k₁.val k₂.val k₃.val =
          (Finset.univ.filter fun p : Fin m × Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid p.1 = @ConjClasses.mk (Fin m) grp.toMonoid (rep k₁) ∧
            @ConjClasses.mk (Fin m) grp.toMonoid p.2 = @ConjClasses.mk (Fin m) grp.toMonoid (rep k₂) ∧
            grp.mul p.1 p.2 = rep k₃).card := by
      intro k₁ k₂ k₃
      unfold classMulAt
      rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range]
      simp_rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range]
      rw [← Fintype.sum_prod_type', Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hiff :
          (classRep gCode m p.1.val = classRepAt gCode m k₁.val ∧
           classRep gCode m p.2.val = classRepAt gCode m k₂.val ∧
           gMul gCode m p.1.val p.2.val = classRepAt gCode m k₃.val) ↔
          (@ConjClasses.mk (Fin m) grp.toMonoid p.1 = @ConjClasses.mk (Fin m) grp.toMonoid (rep k₁) ∧
           @ConjClasses.mk (Fin m) grp.toMonoid p.2 = @ConjClasses.mk (Fin m) grp.toMonoid (rep k₂) ∧
           grp.mul p.1 p.2 = rep k₃) := by
        rw [hclassRep_eq p.1 k₁, hclassRep_eq p.2 k₂]
        exact and_congr_right fun _ => and_congr_right fun _ => by
          change (grp.mul p.1 p.2).val = (rep k₃).val ↔ _
          exact Fin.ext_iff.symm
      by_cases h : classRep gCode m p.1.val = classRepAt gCode m k₁.val ∧
           classRep gCode m p.2.val = classRepAt gCode m k₂.val ∧
           gMul gCode m p.1.val p.2.val = classRepAt gCode m k₃.val
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    let eqD : Fin D.n ≃ Fin r := finCongr hrn.symm
    let repD : Fin D.n → Fin m := fun k => rep (eqD k)
    let X : Fin D.n → Fin D.n → ℂ := fun j k =>
      Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r (eqD j).val (eqD k).val))
    let d' : Fin D.n → ℕ := fun j => digitAt xCode (m + 1) (((eqD j).val * r + 0) * m + 0)
    let invIdx : Fin D.n → Fin D.n := fun k =>
      eqD.symm ⟨invClassAt gCode m r (eqD k).val, (hinvClass_spec (eqD k)).1⟩
    have hD0 : 0 < D.n := by omega
    have hrepD0 : repD ⟨0, hD0⟩ = grp.one := by
      apply Fin.ext
      exact hhead0
    have hdeg_cond : ∀ j : Fin D.n, 0 < d' j ∧ X j ⟨0, hD0⟩ = (d' j : ℂ) := fun j => by
      obtain ⟨hpos, hzero⟩ := hx_deg (eqD j).val (eqD j).isLt
      refine ⟨hpos, ?_⟩
      have heqD0 : (eqD ⟨0, hD0⟩).val = 0 := rfl
      dsimp [X, d', xPoly, toPolyAsc]
      rw [heqD0, List.length_map, List.length_range, map_sum]
      rw [Finset.sum_eq_single 0]
      · simp [hm_pos]
      · intro t ht ht0
        have htm : t < m := Finset.mem_range.mp ht
        rw [getD_map_range, if_pos htm, hzero t htm (Nat.pos_of_ne_zero ht0)]
        simp
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm_pos))
    have hcentral_cond : ∀ j k₁ k₂ : Fin D.n,
        let s := fun k : Fin D.n =>
          ((Finset.univ.filter fun g : Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid g = @ConjClasses.mk (Fin m) grp.toMonoid (repD k)).card : ℂ)
        let a := fun k₁ k₂ k₃ : Fin D.n =>
          ((Finset.univ.filter fun p : Fin m × Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid p.1 = @ConjClasses.mk (Fin m) grp.toMonoid (repD k₁) ∧
            @ConjClasses.mk (Fin m) grp.toMonoid p.2 = @ConjClasses.mk (Fin m) grp.toMonoid (repD k₂) ∧
            grp.mul p.1 p.2 = repD k₃).card : ℂ)
        (s k₁ * X j k₁) * (s k₂ * X j k₂) =
          (d' j : ℂ) * ∑ k₃ : Fin D.n, a k₁ k₂ k₃ * (s k₃ * X j k₃) := by
      intro j k₁ k₂
      have h0 := (polyZeroMod_iff_aeval_eq_zero hm_pos _).mp
        (hx_cent (eqD j).val (eqD j).isLt (eqD k₁).val (eqD k₁).isLt (eqD k₂).val (eqD k₂).isLt)
      rw [toPolyAsc_polySub, toPolyAsc_polyMul, toPolyAsc_polyScale, toPolyAsc_polyScale,
        toPolyAsc_polyScale, toPolyAsc_polySumList_map_range] at h0
      simp only [map_sub, map_mul, map_sum, map_natCast,
        toPolyAsc_polyScale, sub_eq_zero] at h0
      rw [← Fin.sum_univ_eq_sum_range] at h0
      rw [← Equiv.sum_comp eqD] at h0
      simpa only [X, d', repD, ζ, ← hclassSize_eq, ← hclassMul_eq, Nat.cast_mul, mul_assoc] using h0
    have hnorm_cond : ∀ j : Fin D.n,
        ∑ k : Fin D.n,
          ((Finset.univ.filter fun g : Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid g = @ConjClasses.mk (Fin m) grp.toMonoid (repD k)).card : ℂ) *
            X j k * X j (invIdx k) = (Fintype.card (Fin m) : ℂ) := by
      intro j
      have h0 := (polyZeroMod_iff_aeval_eq_zero hm_pos _).mp (hx_norm (eqD j).val (eqD j).isLt)
      rw [toPolyAsc_polySub, toPolyAsc_polySumList_map_range, toPolyAsc_singleton] at h0
      simp only [map_sub, map_sum, toPolyAsc_polyScale, toPolyAsc_polyMul, map_mul,
        map_natCast, sub_eq_zero] at h0
      rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp eqD] at h0
      simpa only [X, repD, invIdx, ζ, Equiv.apply_symm_apply, ← hclassSize_eq, Fintype.card_fin,
        mul_assoc] using h0
    have horth_cond : ∀ j₁ j₂ : Fin D.n, j₁ ≠ j₂ →
        ∑ k : Fin D.n,
          ((Finset.univ.filter fun g : Fin m =>
            @ConjClasses.mk (Fin m) grp.toMonoid g = @ConjClasses.mk (Fin m) grp.toMonoid (repD k)).card : ℂ) *
            X j₁ k * X j₂ (invIdx k) = 0 := by
      intro j₁ j₂ hne
      have hne' : (eqD j₁).val ≠ (eqD j₂).val := fun h => hne (eqD.injective (Fin.ext h))
      have h0 := (polyZeroMod_iff_aeval_eq_zero hm_pos _).mp
        (hx_orth (eqD j₁).val (eqD j₁).isLt (eqD j₂).val (eqD j₂).isLt hne')
      rw [toPolyAsc_polySumList_map_range] at h0
      simp only [map_sum, toPolyAsc_polyScale, toPolyAsc_polyMul, map_mul,
        map_natCast] at h0
      rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp eqD] at h0
      simpa only [X, repD, invIdx, ζ, Equiv.apply_symm_apply, ← hclassSize_eq, mul_assoc] using h0
    obtain ⟨π, hπ⟩ := @characterTable_unique_of_equations (Fin m) grp inferInstance inferInstance
      D repD (hrep_bij.comp eqD.bijective) hD0 hrepD0 invIdx
      (fun k => by
        dsimp [repD, invIdx]
        rw [Equiv.apply_symm_apply]
        exact (hinvClass_spec (eqD k)).2)
      X d' hdeg_cond hcentral_cond hnorm_cond horth_cond
    -- Now construct the ring isomorphism φ : R ≃+* virtualCharacterRing (Fin m)
    obtain ⟨bG, hbG_val, -⟩ := @virtualCharacterRing_basis_data (Fin m) grp inferInstance inferInstance D
    let M : Matrix (Fin r) (Fin r) ℤ := fun t j => mEntry mCode B r t.val j.val
    let N : Matrix (Fin r) (Fin r) ℤ := fun t j => mEntry invCode B' r t.val j.val
    have hMN : M * N = 1 := by
      ext a c
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h := hMN_eq a.val a.isLt c.val c.isLt
      rw [listSumInt_map_range, ← Fin.sum_univ_eq_sum_range] at h
      simpa only [M, N, B, B', Fin.ext_iff] using h
    have hNM : N * M = 1 := matrix_mul_eq_one_comm M N hMN
    let φLin : R →ₗ[ℤ] @virtualCharacterRing (Fin m) grp :=
      b.constr ℤ (fun j => ∑ t : Fin r, M t j • bG (π (eqD.symm t)))
    let ψLin : @virtualCharacterRing (Fin m) grp →ₗ[ℤ] R :=
      bG.constr ℤ (fun s => ∑ j : Fin r, N j (eqD (π.symm s)) • b j)
    have hψφ : ψLin.comp φLin = LinearMap.id := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, φLin, Module.Basis.constr_basis,
        map_sum, map_zsmul, ψLin, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin r, ∑ t : Fin r, M t j • (N k t • b k) = (if k = j then (1 : ℤ) else 0) • b k := fun k => by
        simp_rw [smul_smul, ← Finset.sum_smul]
        congr 1
        have h := congr_fun (congr_fun hNM k) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [mul_comm] using h
      simp only [hterm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    have hφψ : φLin.comp ψLin = LinearMap.id := by
      apply bG.ext
      intro s
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ψLin, Module.Basis.constr_basis,
        map_sum, map_zsmul, φLin]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ t : Fin r,
          ∑ j : Fin r, N j (eqD (π.symm s)) • (M t j • bG (π (eqD.symm t))) =
            (if t = eqD (π.symm s) then (1 : ℤ) else 0) • bG (π (eqD.symm t)) := fun t => by
        simp_rw [smul_smul, ← Finset.sum_smul]
        congr 1
        have h := congr_fun (congr_fun hMN t) (eqD (π.symm s))
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simpa [mul_comm] using h
      simp only [hterm]
      rw [Finset.sum_eq_single (eqD (π.symm s))]
      · simp
      · intro t _ hts; simp [hts]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hφ_eval_basis : ∀ j i : Fin r,
        (φLin (b j)).1 (rep i) =
          Polynomial.aeval ζ (toPolyAsc (yPoly xCode mCode B m r j.val i.val)) := by
      intro j i
      simp only [φLin, Module.Basis.constr_basis, yPoly, toPolyAsc_polySumList_map_range, map_sum,
        toPolyAsc_polyScale, map_mul, eq_intCast, map_intCast]
      rw [← Fin.sum_univ_eq_sum_range, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [subring_zsmul_val, hbG_val]
      have ht := hπ (eqD.symm t) (eqD.symm i)
      simp only [X, repD, Equiv.apply_symm_apply] at ht
      rw [← ht]
    have hres_inj : ∀ f₁ f₂ : @virtualCharacterRing (Fin m) grp,
        (∀ i : Fin r, f₁.1 (rep i) = f₂.1 (rep i)) → f₁ = f₂ := by
      intro f₁ f₂ hagree
      apply Subtype.ext
      ext g
      obtain ⟨i, hi⟩ := hrep_bij.2 (@ConjClasses.mk (Fin m) grp.toMonoid g)
      rcases @isConj_iff (Fin m) grp _ _ |>.mp
        ((@ConjClasses.mk_eq_mk_iff_isConj (Fin m) grp.toMonoid _ _).mp hi) with ⟨h, hh⟩
      have h1 := @virtualCharacterRing_isClassFun (Fin m) grp f₁ (rep i) h
      have h2 := @virtualCharacterRing_isClassFun (Fin m) grp f₂ (rep i) h
      rw [hh] at h1 h2
      rw [h1, h2, hagree i]
    have hφ_one : φLin 1 = 1 := by
      apply hres_inj
      intro i
      have h0 := (polyZeroMod_iff_aeval_eq_zero hm_pos _).mp (hunit_eq i.val i.isLt)
      rw [toPolyAsc_polySub, toPolyAsc_polySumList_map_range, toPolyAsc_singleton] at h0
      simp only [map_sub, map_sum, toPolyAsc_polyScale, map_mul, eq_intCast, map_intCast,
        map_one, sub_eq_zero] at h0
      rw [← Fin.sum_univ_eq_sum_range] at h0
      rw [← b.sum_repr 1, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      change ∑ j : Fin r, (φLin (b.repr 1 j • b j)).1 (rep i) = 1
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, subring_zsmul_val, hφ_eval_basis, tableCode_unitCoord b j]
    have hφ_mul_basis : ∀ j₁ j₂ : Fin r, φLin (b j₁ * b j₂) = φLin (b j₁) * φLin (b j₂) := by
      intro j₁ j₂
      apply hres_inj
      intro i
      have h0 := (polyZeroMod_iff_aeval_eq_zero hm_pos _).mp
        (hmul_eq j₁.val j₁.isLt j₂.val j₂.isLt i.val i.isLt)
      rw [toPolyAsc_polySub, toPolyAsc_polyMul, toPolyAsc_polySumList_map_range] at h0
      simp only [map_sub, map_mul, map_sum, toPolyAsc_polyScale, eq_intCast, map_intCast,
        sub_eq_zero] at h0
      rw [← Fin.sum_univ_eq_sum_range] at h0
      rw [← b.sum_repr (b j₁ * b j₂), map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
        Subring.coe_mul, Pi.mul_apply, hφ_eval_basis j₁ i, hφ_eval_basis j₂ i]
      dsimp only [B, ζ]
      rw [h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, subring_zsmul_val, hφ_eval_basis k i, tableCode_mulCoord b j₁ j₂ k]
    have hφ_mul : ∀ x y : R, φLin (x * y) = φLin x * φLin y := by
      intro x y
      rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [map_zsmul, hφ_mul_basis, smul_mul_smul_comm]
    let eR : R ≃+* @virtualCharacterRing (Fin m) grp :=
      { toFun := φLin
        invFun := ψLin
        left_inv := fun x => by
          have h := LinearMap.congr_fun hψφ x
          exact h
        right_inv := fun y => by
          have h := LinearMap.congr_fun hφψ y
          exact h
        map_mul' := hφ_mul
        map_add' := φLin.map_add }
    refine ⟨m, hm_pos, hm_le, grp, ?_⟩
    exact (@characterTableMatch_iff_ringEquiv r R _ b (Fin m) grp inferInstance).mpr ⟨eR⟩
  · -- Backward direction: boundedMatch b → validMatchPred (tableCode b)
    rintro ⟨m, hm_pos, hm_le, grp0, hmatch⟩
    have hr_pos : 0 < r := by
      by_contra h
      have hr0 : r = 0 := by omega
      subst hr0
      simp at hm_le
      omega
    obtain ⟨eR0⟩ := (@characterTableMatch_iff_ringEquiv r R _ b (Fin m) grp0 inferInstance).mp hmatch
    -- Relabel grp0 so that 0 : Fin m is the identity element
    let sw : Fin m ≃ Fin m := Equiv.swap (⟨0, hm_pos⟩ : Fin m) grp0.one
    let grp : Group (Fin m) := @Equiv.group (Fin m) (Fin m) sw grp0
    have hgrp_one : grp.one = ⟨0, hm_pos⟩ := by
      change sw.symm grp0.one = ⟨0, hm_pos⟩
      simp [sw]
    have hsw_mul : ∀ x y : Fin m, sw (grp.mul x y) = grp0.mul (sw x) (sw y) := fun x y => by
      change sw (sw.symm (grp0.mul (sw x) (sw y))) = grp0.mul (sw x) (sw y)
      simp
    let mulEq0 : @MulEquiv (Fin m) (Fin m) grp0.toMul grp.toMul :=
      @MulEquiv.mk (Fin m) (Fin m) grp0.toMul grp.toMul sw.symm (fun a b => by
        change sw.symm (grp0.mul a b) = grp.mul (sw.symm a) (sw.symm b)
        apply sw.injective
        rw [hsw_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    let eR : R ≃+* @virtualCharacterRing (Fin m) grp :=
      eR0.trans (@virtualCharacterRingEquivOfMulEquiv (Fin m) (Fin m) grp0 grp mulEq0)
    -- Encode multiplication table of grp into gCode < m ^ (m * m)
    let mulTable : Fin (m * m) → ℕ := fun idx =>
      (grp.mul ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
               ⟨idx.val % m, Nat.mod_lt _ hm_pos⟩).val
    obtain ⟨gCode, hgCode_lt, hgCode_eq⟩ := exists_base_code hm_pos mulTable (fun idx => (grp.mul _ _).isLt)
    have hgMul_eq : ∀ x y : Fin m, gMul gCode m x.val y.val = (grp.mul x y).val := by
      intro x y
      let idx : Fin (m * m) := ⟨x.val * m + y.val, by
        have hx1 : x.val + 1 ≤ m := x.isLt
        calc x.val * m + y.val < x.val * m + m := Nat.add_lt_add_left y.isLt _
          _ = (x.val + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m hx1⟩
      have h := hgCode_eq idx
      have hdiv : idx.val / m = x.val := by
        dsimp [idx]; rw [mul_comm x.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt y.isLt, add_zero]
      have hmod : idx.val % m = y.val := by
        dsimp [idx]; rw [mul_comm x.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
      have hx' : (⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin m) = x :=
        Fin.ext hdiv
      have hy' : (⟨idx.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = y := Fin.ext hmod
      dsimp only [mulTable] at h
      rw [hx', hy'] at h
      exact h
    have hg_code : isGroupCode m gCode := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have h0 : (⟨0, hm_pos⟩ : Fin m) = grp.one := hgrp_one.symm
        constructor
        · rw [hgMul_eq ⟨0, hm_pos⟩ ⟨x, hx⟩, h0]
          exact congr_arg Fin.val (@one_mul (Fin m) grp.toMulOneClass ⟨x, hx⟩)
        · rw [hgMul_eq ⟨x, hx⟩ ⟨0, hm_pos⟩, h0]
          exact congr_arg Fin.val (@mul_one (Fin m) grp.toMulOneClass ⟨x, hx⟩)
      · intro x hx y hy z hz
        rw [hgMul_eq ⟨x, hx⟩ ⟨y, hy⟩, hgMul_eq (grp.mul ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩,
          hgMul_eq ⟨y, hy⟩ ⟨z, hz⟩, hgMul_eq ⟨x, hx⟩ (grp.mul ⟨y, hy⟩ ⟨z, hz⟩)]
        exact congr_arg Fin.val (@mul_assoc (Fin m) grp.toSemigroup ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
      · intro x hx
        let y := grp.inv ⟨x, hx⟩
        refine ⟨y.val, y.isLt, ?_, ?_⟩
        · rw [hgMul_eq ⟨x, hx⟩ y]
          have h := congr_arg Fin.val (@mul_inv_cancel (Fin m) grp ⟨x, hx⟩)
          exact h.trans (congr_arg Fin.val hgrp_one)
        · rw [hgMul_eq y ⟨x, hx⟩]
          have h := congr_arg Fin.val (@inv_mul_cancel (Fin m) grp ⟨x, hx⟩)
          exact h.trans (congr_arg Fin.val hgrp_one)
    let grpC : Group (Fin m) := (groupOfCode m gCode hm_pos hg_code).grp
    have hgrpC_eq : ∀ x y : Fin m, grpC.mul x y = grp.mul x y := fun x y => Fin.ext (hgMul_eq x y)
    let mulEqC : @MulEquiv (Fin m) (Fin m) grp.toMul grpC.toMul :=
      @MulEquiv.mk (Fin m) (Fin m) grp.toMul grpC.toMul (Equiv.refl (Fin m)) (fun x y => (hgrpC_eq x y).symm)
    let eRC : R ≃+* @virtualCharacterRing (Fin m) grpC :=
      eR.trans (@virtualCharacterRingEquivOfMulEquiv (Fin m) (Fin m) grp grpC mulEqC)
    let D := @buildGroupCharData (Fin m) grpC inferInstance inferInstance
    obtain ⟨bG, hbG_val, -⟩ := @virtualCharacterRing_basis_data (Fin m) grpC inferInstance inferInstance D
    have hrn : r = D.n := by
      have h1 : Module.finrank ℤ R = r := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
      have h2 : Module.finrank ℤ (@virtualCharacterRing (Fin m) grpC) = D.n := by
        rw [Module.finrank_eq_card_basis bG, Fintype.card_fin]
      rw [← h1, eRC.toAddEquiv.toIntLinearEquiv.finrank_eq, h2]
    obtain ⟨hsame, hcrep⟩ := groupOfCode_conjClasses_spec hm_pos hg_code
    obtain ⟨hmem_all, hall_mem, hnodup, hlen_pos, hhead0, hbij_reps⟩ :=
      classReps_spec hm_pos hg_code
    have hreps_len : (classReps gCode m).length = r := by
      rw [hrn, D.hn]
      have h1 := Fintype.card_congr (Equiv.ofBijective _ hbij_reps)
      simpa using h1
    let eqD : Fin r ≃ Fin D.n := finCongr hrn
    let rep : Fin r → Fin m := fun k =>
      ⟨classRepAt gCode m k.val, (hmem_all _ (by
        unfold classRepAt
        have hk : k.val < (classReps gCode m).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk)).1⟩
    have hrep_bij : Function.Bijective (fun k : Fin r => @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)) := by
      let eLen : Fin r ≃ Fin (classReps gCode m).length := finCongr hreps_len.symm
      have hcomp : (fun k : Fin r => @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)) =
          (fun k : Fin (classReps gCode m).length =>
            @ConjClasses.mk (Fin m) grpC.toMonoid
              ⟨classRepAt gCode m k.val, (hmem_all _ (by
                unfold classRepAt
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
                exact List.getElem_mem k.isLt)).1⟩) ∘ eLen := by
        ext k; rfl
      rw [hcomp]
      exact hbij_reps.comp eLen.bijective
    have hclassRep_eq : ∀ x : Fin m, ∀ k : Fin r,
        classRep gCode m x.val = classRepAt gCode m k.val ↔
          @ConjClasses.mk (Fin m) grpC.toMonoid x = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k) := by
      intro x k
      have hcrk : classRep gCode m (rep k).val = (rep k).val :=
        (hmem_all _ (by
          dsimp [rep, classRepAt]
          have hk : k.val < (classReps gCode m).length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk)).2
      constructor
      · intro heq
        have h1 : (⟨classRep gCode m x.val, (hcrep x).1⟩ : Fin m) = rep k := Fin.ext heq
        rw [(hcrep x).2.1, h1]
      · intro hmk
        have hle1 : classRep gCode m x.val ≤ (rep k).val := (hcrep x).2.2 (rep k) hmk
        have hle2 : (rep k).val ≤ classRep gCode m x.val := by
          rw [← hcrk]
          exact (hcrep (rep k)).2.2 ⟨classRep gCode m x.val, (hcrep x).1⟩
            (hmk.symm.trans (hcrep x).2.1)
        exact le_antisymm hle1 hle2
    have hclassSize_eq : ∀ k : Fin r,
        classSizeAt gCode m k.val =
          (Finset.univ.filter fun g : Fin m =>
            @ConjClasses.mk (Fin m) grpC.toMonoid g = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)).card := by
      intro k
      unfold classSizeAt
      rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : classRep gCode m g.val = classRepAt gCode m k.val
      · rw [if_pos h, if_pos ((hclassRep_eq g k).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hclassRep_eq g k).mpr h'))]
    have hinvClass_spec : ∀ k : Fin r,
        invClassAt gCode m r k.val < r ∧
        @ConjClasses.mk (Fin m) grpC.toMonoid (rep ⟨invClassAt gCode m r k.val, by
          unfold invClassAt
          have hlt : ∀ (n : ℕ) (acc : ℕ), acc < r → n ≤ r →
              (List.range n).foldl (fun a j =>
                if classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val))
                then j else a) acc < r := by
            intro n
            induction n with
            | zero => intro acc hacc _; exact hacc
            | succ l ihl =>
              intro acc hacc hlr
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              split_ifs
              · omega
              · exact ihl acc hacc (by omega)
          exact hlt r 0 hr_pos le_rfl⟩) =
          @ConjClasses.mk (Fin m) grpC.toMonoid (grpC.inv (rep k)) := by
      intro k
      obtain ⟨j₀, hj₀⟩ := hrep_bij.2 (@ConjClasses.mk (Fin m) grpC.toMonoid (grpC.inv (rep k)))
      have htarg : classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) = classRepAt gCode m j₀.val :=
        (hclassRep_eq (grpC.inv (rep k)) j₀).mpr hj₀.symm
      have huniq : ∀ j : ℕ, j < r →
          classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) →
          j = j₀.val := fun j hj hjeq => by
        rw [htarg] at hjeq
        have hj1 : j < (classReps gCode m).length := by omega
        have hj2 : j₀.val < (classReps gCode m).length := by omega
        have hget : GetElem.getElem (classReps gCode m) j hj1 =
            GetElem.getElem (classReps gCode m) j₀.val hj2 := by
          unfold classRepAt at hjeq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hjeq
          exact hjeq
        exact (List.Nodup.getElem_inj_iff hnodup).mp hget
      have hfold : ∀ n ≤ r,
          (List.range n).foldl (fun acc j =>
            if classRepAt gCode m j = classRep gCode m (gInv gCode m (classRepAt gCode m k.val))
            then j else acc) 0 = if j₀.val < n then j₀.val else 0 := by
        intro n hn
        induction n with
        | zero => simp
        | succ l ihl =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihl (by omega)]
          by_cases hlj : l = j₀.val
          · subst hlj; simp [htarg]
          · have hne : classRepAt gCode m l ≠
                classRep gCode m (gInv gCode m (classRepAt gCode m k.val)) :=
              fun heq => hlj (huniq l (by omega) heq)
            rw [if_neg hne]
            by_cases hlt : j₀.val < l
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
      have hval : invClassAt gCode m r k.val = j₀.val := by
        unfold invClassAt
        rw [hfold r le_rfl, if_pos j₀.isLt]
      refine ⟨by rw [hval]; exact j₀.isLt, ?_⟩
      have hfin : (⟨invClassAt gCode m r k.val, by rw [hval]; exact j₀.isLt⟩ : Fin r) = j₀ :=
        Fin.ext hval
      rw [hfin]
      exact hj₀
    have hclassMul_eq : ∀ k₁ k₂ k₃ : Fin r,
        classMulAt gCode m k₁.val k₂.val k₃.val =
          (Finset.univ.filter fun p : Fin m × Fin m =>
            @ConjClasses.mk (Fin m) grpC.toMonoid p.1 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k₁) ∧
            @ConjClasses.mk (Fin m) grpC.toMonoid p.2 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k₂) ∧
            grpC.mul p.1 p.2 = rep k₃).card := by
      intro k₁ k₂ k₃
      unfold classMulAt
      rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range]
      simp_rw [listSumNat_map_range, ← Fin.sum_univ_eq_sum_range]
      rw [← Fintype.sum_prod_type', Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hiff :
          (classRep gCode m p.1.val = classRepAt gCode m k₁.val ∧
           classRep gCode m p.2.val = classRepAt gCode m k₂.val ∧
           gMul gCode m p.1.val p.2.val = classRepAt gCode m k₃.val) ↔
          (@ConjClasses.mk (Fin m) grpC.toMonoid p.1 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k₁) ∧
           @ConjClasses.mk (Fin m) grpC.toMonoid p.2 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k₂) ∧
           grpC.mul p.1 p.2 = rep k₃) := by
        rw [hclassRep_eq p.1 k₁, hclassRep_eq p.2 k₂]
        exact and_congr_right fun _ => and_congr_right fun _ => by
          change (grpC.mul p.1 p.2).val = (rep k₃).val ↔ _
          exact Fin.ext_iff.symm
      by_cases h : classRep gCode m p.1.val = classRepAt gCode m k₁.val ∧
           classRep gCode m p.2.val = classRepAt gCode m k₂.val ∧
           gMul gCode m p.1.val p.2.val = classRepAt gCode m k₃.val
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    -- Encode character table of grpC into xCode < (m + 1) ^ (r * r * m)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hroots : ∀ (j i : Fin r),
        ∃ c : Fin m → ℕ,
          (∀ t : Fin m, c t ≤ m) ∧
          (i.val = 0 → c ⟨0, hm_pos⟩ = D.d (eqD j) ∧ ∀ t : Fin m, 0 < t.val → c t = 0) ∧
          ((D.V (eqD j)).character (rep i) = ∑ t : Fin m, (c t : ℂ) * ζ ^ t.val) := by
      intro j i
      by_cases hi0 : i.val = 0
      · refine ⟨fun t => if t.val = 0 then D.d (eqD j) else 0, ?_, ?_, ?_⟩
        · intro t
          dsimp only
          split_ifs
          · simpa [Fintype.card_fin] using D.hd_le (eqD j)
          · exact Nat.zero_le m
        · intro _
          exact ⟨by simp, fun t ht => if_neg ht.ne'⟩
        · let oneC : Fin m := @OfNat.ofNat (Fin m) 1 (@One.toOfNat1 (Fin m) grpC.toOne)
          have hrep0 : rep i = oneC := by
            apply Fin.ext; dsimp [rep, oneC]; rw [hi0, hhead0]; rfl
          rw [hrep0, D.hCharOne]
          rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
          · simp
          · intro t _ ht; simp [Fin.ext_iff.not.mp ht]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · let oneC : Fin m := @OfNat.ofNat (Fin m) 1 (@One.toOfNat1 (Fin m) grpC.toOne)
        have hg_pow : @HPow.hPow (Fin m) ℕ (Fin m) (@instHPow (Fin m) ℕ grpC.toMonoid.toPow) (rep i) m = oneC := by
          simpa [Fintype.card_fin] using @pow_card_eq_one (Fin m) grpC inferInstance (rep i)
        have hf_pow : ((D.V (eqD j)).ρ (rep i)) ^ m = 1 := by
          rw [← map_pow, hg_pow, map_one]
        obtain ⟨c, hcsum, hctr, -⟩ := end_pow_eq_one_trace_roots hm_pos ((D.V (eqD j)).ρ (rep i)) hf_pow
        refine ⟨c, fun t => ?_, fun h => absurd h hi0, hctr⟩
        have hle1 : c t ≤ ∑ s : Fin m, c s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        have hfinr : Module.finrank ℂ (D.V (eqD j)) = D.d (eqD j) := by
          have h := D.hCharOne (eqD j)
          rw [FDRep.char_one] at h
          exact_mod_cast h
        have hle2 : D.d (eqD j) ≤ m := by simpa [Fintype.card_fin] using D.hd_le (eqD j)
        omega
    choose cMat hc_le hc_zero hc_sum using hroots
    let xFlat : Fin (r * r * m) → ℕ := fun idx =>
      let ji := idx.val / m
      let t : Fin m := ⟨idx.val % m, Nat.mod_lt _ hm_pos⟩
      have hji : ji < r * r := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm (r * r) m))
      let j : Fin r := ⟨ji / r, Nat.div_lt_of_lt_mul hji⟩
      let i : Fin r := ⟨ji % r, Nat.mod_lt _ hr_pos⟩
      cMat j i t
    obtain ⟨xCode, hxCode_lt, hxCode_eq⟩ := exists_base_code (Nat.succ_pos m) xFlat (fun idx =>
      Nat.lt_succ_of_le (hc_le _ _ _))
    have hxDigit : ∀ (j i : Fin r) (t : Fin m),
        digitAt xCode (m + 1) ((j.val * r + i.val) * m + t.val) = cMat j i t := by
      intro j i t
      have hji_lt : j.val * r + i.val < r * r := by
        have hj1 : j.val + 1 ≤ r := j.isLt
        calc j.val * r + i.val < j.val * r + r := Nat.add_lt_add_left i.isLt _
          _ = (j.val + 1) * r := by ring
          _ ≤ r * r := Nat.mul_le_mul_right r hj1
      have hidx_lt : (j.val * r + i.val) * m + t.val < r * r * m := by
        have h1 : (j.val * r + i.val) + 1 ≤ r * r := hji_lt
        calc (j.val * r + i.val) * m + t.val < (j.val * r + i.val) * m + m := Nat.add_lt_add_left t.isLt _
          _ = ((j.val * r + i.val) + 1) * m := by ring
          _ ≤ r * r * m := Nat.mul_le_mul_right m h1
      let idx : Fin (r * r * m) := ⟨(j.val * r + i.val) * m + t.val, hidx_lt⟩
      have h := hxCode_eq idx
      have hdiv1 : idx.val / m = j.val * r + i.val := by
        dsimp [idx]; rw [mul_comm (j.val * r + i.val) m, Nat.mul_add_div hm_pos,
          Nat.div_eq_of_lt t.isLt, add_zero]
      have hmod1 : idx.val % m = t.val := by
        dsimp [idx]; rw [mul_comm (j.val * r + i.val) m, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hdiv2 : (idx.val / m) / r = j.val := by
        rw [hdiv1, mul_comm j.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt i.isLt, add_zero]
      have hmod2 : (idx.val / m) % r = i.val := by
        rw [hdiv1, mul_comm j.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hj' : (⟨(idx.val / m) / r,
          Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm (r * r) m)))⟩ : Fin r) = j :=
        Fin.ext hdiv2
      have hi' : (⟨(idx.val / m) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = i := Fin.ext hmod2
      have ht' : (⟨idx.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = t := Fin.ext hmod1
      dsimp only [xFlat] at h
      rw [hj', hi', ht'] at h
      exact h
    have hxPoly_eval : ∀ j i : Fin r,
        Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r j.val i.val)) =
          (D.V (eqD j)).character (rep i) := by
      intro j i
      rw [hc_sum j i]
      unfold xPoly toPolyAsc
      rw [List.length_map, List.length_range, map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [getD_map_range, if_pos t.isLt, hxDigit j i t, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
    -- Verify charTableOk m r gCode xCode
    have hchar_ok : charTableOk m r gCode xCode := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have h0 := hc_zero ⟨j, hj⟩ ⟨0, hr_pos⟩ rfl
        refine ⟨?_, fun t ht htp => ?_⟩
        · have hd := hxDigit ⟨j, hj⟩ ⟨0, hr_pos⟩ ⟨0, hm_pos⟩
          rw [hd, h0.1]
          exact Nat.pos_of_ne_zero (D.hd (eqD ⟨j, hj⟩)).out
        · have hd := hxDigit ⟨j, hj⟩ ⟨0, hr_pos⟩ ⟨t, ht⟩
          rw [hd]
          exact h0.2 ⟨t, ht⟩ htp
      · intro j hj k₁ hk₁ k₂ hk₂
        rw [polyZeroMod_iff_aeval_eq_zero hm_pos]
        rw [toPolyAsc_polySub, toPolyAsc_polyMul, toPolyAsc_polyScale, toPolyAsc_polyScale,
          toPolyAsc_polyScale, toPolyAsc_polySumList_map_range]
        simp only [map_sub, map_mul, map_sum, map_natCast,
          toPolyAsc_polyScale, sub_eq_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        let jf : Fin r := ⟨j, hj⟩
        let k1f : Fin r := ⟨k₁, hk₁⟩
        let k2f : Fin r := ⟨k₂, hk₂⟩
        have hd0 : digitAt xCode (m + 1) ((j * r + 0) * m + 0) = D.d (eqD jf) := by
          have := hxDigit jf ⟨0, hr_pos⟩ ⟨0, hm_pos⟩
          rw [this, (hc_zero jf ⟨0, hr_pos⟩ rfl).1]
        dsimp only [ζ] at hxPoly_eval
        rw [hd0, hxPoly_eval jf k1f, hxPoly_eval jf k2f, hclassSize_eq k1f, hclassSize_eq k2f]
        have hcent := @groupCharData_central_eq (Fin m) grpC inferInstance inferInstance
          D r rep hrep_bij (eqD jf) k1f k2f
        rw [hcent]
        congr 1
        refine Finset.sum_congr rfl fun k₃ _ => ?_
        rw [hxPoly_eval jf k₃, hclassMul_eq k1f k2f k₃, hclassSize_eq k₃]
        have hmul_eq' : ((Finset.univ.filter fun p : Fin m × Fin m =>
            @ConjClasses.mk (Fin m) grpC.toMonoid p.1 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k1f) ∧
            @ConjClasses.mk (Fin m) grpC.toMonoid p.2 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k2f) ∧
            @HMul.hMul (Fin m) (Fin m) (Fin m) (@instHMul (Fin m) grpC.toMul) p.1 p.2 = rep k₃).card : ℂ) =
            ((Finset.univ.filter fun p : Fin m × Fin m =>
            @ConjClasses.mk (Fin m) grpC.toMonoid p.1 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k1f) ∧
            @ConjClasses.mk (Fin m) grpC.toMonoid p.2 = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k2f) ∧
            grpC.mul p.1 p.2 = rep k₃).card : ℂ) := rfl
        rw [hmul_eq']
        push_cast; ring
      · intro j hj
        rw [polyZeroMod_iff_aeval_eq_zero hm_pos]
        rw [toPolyAsc_polySub, toPolyAsc_polySumList_map_range, toPolyAsc_singleton]
        simp only [map_sub, map_sum, toPolyAsc_polyScale, toPolyAsc_polyMul, map_mul,
          map_natCast, sub_eq_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        let jf : Fin r := ⟨j, hj⟩
        have hpart : ∑ k : Fin r,
            ((classSizeAt gCode m k.val : ℕ) : ℂ) *
              (Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r j k.val)) *
               Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r j (invClassAt gCode m r k.val)))) =
            ∑ g : Fin m, (D.V (eqD jf)).character g * (D.V (eqD jf)).character (grpC.inv g) := by
          have hsum_part : (∑ g : Fin m, (D.V (eqD jf)).character g * (D.V (eqD jf)).character (grpC.inv g)) =
              ∑ k : Fin r, ∑ g ∈ Finset.univ.filter (fun g : Fin m =>
                @ConjClasses.mk (Fin m) grpC.toMonoid g = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)),
                (D.V (eqD jf)).character g * (D.V (eqD jf)).character (grpC.inv g) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext g
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              obtain ⟨k, hk⟩ := hrep_bij.2 (@ConjClasses.mk (Fin m) grpC.toMonoid g)
              exact ⟨k, hk.symm⟩
            · intro k₁ _ k₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro g hg₁ hg₂
              exact hne (hrep_bij.1 ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2))
          rw [hsum_part]
          refine Finset.sum_congr rfl fun k _ => ?_
          let ik : Fin r := ⟨invClassAt gCode m r k.val, (hinvClass_spec k).1⟩
          rw [hclassSize_eq k, hxPoly_eval jf k, show xPoly xCode m r j (invClassAt gCode m r k.val) =
            xPoly xCode m r jf.val ik.val from rfl, hxPoly_eval jf ik]
          have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin m =>
              @ConjClasses.mk (Fin m) grpC.toMonoid g = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)),
              (D.V (eqD jf)).character g * (D.V (eqD jf)).character (grpC.inv g) =
                (D.V (eqD jf)).character (rep k) * (D.V (eqD jf)).character (rep ik) := fun g hg => by
            have hgk := (Finset.mem_filter.mp hg).2
            rcases (@isConj_iff (Fin m) grpC _ _).mp
              ((@ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid _ _).mp hgk.symm) with ⟨h, hh⟩
            have hinv_conj : @ConjClasses.mk (Fin m) grpC.toMonoid (grpC.inv g) =
                @ConjClasses.mk (Fin m) grpC.toMonoid (rep ik) := by
              rw [(hinvClass_spec k).2, @ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid, ← hh]
              refine (@isConj_iff (Fin m) grpC _ _).mpr ⟨grpC.inv h, ?_⟩
              simp [grpC.mul_assoc]
            rcases (@isConj_iff (Fin m) grpC _ _).mp
              ((@ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid _ _).mp hinv_conj.symm) with ⟨h', hh'⟩
            have hc1 : (D.V (eqD jf)).character g = (D.V (eqD jf)).character (rep k) := by
              rw [← hh]; exact @FDRep.char_conj ℂ _ (Fin m) grpC (D.V (eqD jf)) (rep k) h
            have hc2 : (D.V (eqD jf)).character (grpC.inv g) = (D.V (eqD jf)).character (rep ik) := by
              rw [← hh']; exact @FDRep.char_conj ℂ _ (Fin m) grpC (D.V (eqD jf)) (rep ik) h'
            rw [hc1, hc2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        dsimp only [ζ] at hpart
        rw [hpart]
        have horth := D.hOrthonorm (eqD jf) (eqD jf)
        rw [if_pos rfl, Fintype.card_fin] at horth
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        exact (inv_mul_eq_one₀ hm_ne).mp horth |>.symm
      · intro j₁ hj₁ j₂ hj₂ hne
        rw [polyZeroMod_iff_aeval_eq_zero hm_pos]
        rw [toPolyAsc_polySumList_map_range]
        simp only [map_sum, toPolyAsc_polyScale, toPolyAsc_polyMul, map_mul,
          map_natCast]
        rw [← Fin.sum_univ_eq_sum_range]
        let jf₁ : Fin r := ⟨j₁, hj₁⟩
        let jf₂ : Fin r := ⟨j₂, hj₂⟩
        have hpart : ∑ k : Fin r,
            ((classSizeAt gCode m k.val : ℕ) : ℂ) *
              (Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r j₁ k.val)) *
               Polynomial.aeval ζ (toPolyAsc (xPoly xCode m r j₂ (invClassAt gCode m r k.val)))) =
            ∑ g : Fin m, (D.V (eqD jf₁)).character g * (D.V (eqD jf₂)).character (grpC.inv g) := by
          have hsum_part : (∑ g : Fin m, (D.V (eqD jf₁)).character g * (D.V (eqD jf₂)).character (grpC.inv g)) =
              ∑ k : Fin r, ∑ g ∈ Finset.univ.filter (fun g : Fin m =>
                @ConjClasses.mk (Fin m) grpC.toMonoid g = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)),
                (D.V (eqD jf₁)).character g * (D.V (eqD jf₂)).character (grpC.inv g) := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext g
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              obtain ⟨k, hk⟩ := hrep_bij.2 (@ConjClasses.mk (Fin m) grpC.toMonoid g)
              exact ⟨k, hk.symm⟩
            · intro k₁ _ k₂ _ hne'
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro g hg₁ hg₂
              exact hne' (hrep_bij.1 ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2))
          rw [hsum_part]
          refine Finset.sum_congr rfl fun k _ => ?_
          let ik : Fin r := ⟨invClassAt gCode m r k.val, (hinvClass_spec k).1⟩
          rw [hclassSize_eq k, hxPoly_eval jf₁ k, show xPoly xCode m r j₂ (invClassAt gCode m r k.val) =
            xPoly xCode m r jf₂.val ik.val from rfl, hxPoly_eval jf₂ ik]
          have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin m =>
              @ConjClasses.mk (Fin m) grpC.toMonoid g = @ConjClasses.mk (Fin m) grpC.toMonoid (rep k)),
              (D.V (eqD jf₁)).character g * (D.V (eqD jf₂)).character (grpC.inv g) =
                (D.V (eqD jf₁)).character (rep k) * (D.V (eqD jf₂)).character (rep ik) := fun g hg => by
            have hgk := (Finset.mem_filter.mp hg).2
            rcases (@isConj_iff (Fin m) grpC _ _).mp
              ((@ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid _ _).mp hgk.symm) with ⟨h, hh⟩
            have hinv_conj : @ConjClasses.mk (Fin m) grpC.toMonoid (grpC.inv g) =
                @ConjClasses.mk (Fin m) grpC.toMonoid (rep ik) := by
              rw [(hinvClass_spec k).2, @ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid, ← hh]
              refine (@isConj_iff (Fin m) grpC _ _).mpr ⟨grpC.inv h, ?_⟩
              simp [grpC.mul_assoc]
            rcases (@isConj_iff (Fin m) grpC _ _).mp
              ((@ConjClasses.mk_eq_mk_iff_isConj (Fin m) grpC.toMonoid _ _).mp hinv_conj.symm) with ⟨h', hh'⟩
            have hc1 : (D.V (eqD jf₁)).character g = (D.V (eqD jf₁)).character (rep k) := by
              rw [← hh]; exact @FDRep.char_conj ℂ _ (Fin m) grpC (D.V (eqD jf₁)) (rep k) h
            have hc2 : (D.V (eqD jf₂)).character (grpC.inv g) = (D.V (eqD jf₂)).character (rep ik) := by
              rw [← hh']; exact @FDRep.char_conj ℂ _ (Fin m) grpC (D.V (eqD jf₂)) (rep ik) h'
            rw [hc1, hc2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        dsimp only [ζ] at hpart
        rw [hpart]
        have hneD : eqD jf₁ ≠ eqD jf₂ := fun heq => hne (congr_arg Fin.val (eqD.injective heq))
        have horth := D.hOrthonorm (eqD jf₁) (eqD jf₂)
        rw [if_neg hneD, Fintype.card_fin] at horth
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hm_ne)
    -- Encode M and N into mCode and invCode
    let M : Matrix (Fin r) (Fin r) ℤ := fun t j => bG.repr (eRC (b j)) (eqD t)
    let N : Matrix (Fin r) (Fin r) ℤ := fun j t => b.repr (eRC.symm (bG (eqD t))) j
    have hMN : M * N = 1 := by
      ext t₁ t₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hx := (b.sum_repr (eRC.symm (bG (eqD t₂)))).symm
      have he := congr_arg eRC hx
      rw [RingEquiv.apply_symm_apply, map_sum] at he
      have hrp := congr_arg (fun y => bG.repr y (eqD t₁)) he
      simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, eqD.injective.eq_iff] at hrp
      simpa only [M, N, mul_comm, eq_comm] using hrp.symm
    have hM_bound : ∀ t j : Fin r, (M t j).natAbs ≤ B := fun t j =>
      @iso_matrix_entry_bound r R _ b (Fin m) grpC inferInstance inferInstance D bG hbG_val eRC hr_pos (eqD t) j
    have hN_bound : ∀ j t : Fin r, (N j t).natAbs ≤ B' :=
      inv_matrix_entry_bound M N hMN hM_bound
    let mFlat : Fin (r * r) → ℕ := fun idx =>
      let t : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin r := ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩
      (M t j + (B : ℤ)).toNat
    let invFlat : Fin (r * r) → ℕ := fun idx =>
      let j : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
      let t : Fin r := ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩
      (N j t + (B' : ℤ)).toNat
    obtain ⟨mCode, hmCode_lt, hmCode_eq⟩ := exists_base_code (Nat.succ_pos (2 * B)) mFlat (fun idx => by
      let t : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
      let j : Fin r := ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩
      have hb : (M t j).natAbs ≤ B := hM_bound t j
      change (M t j + (B : ℤ)).toNat < (2 * B).succ
      omega)
    obtain ⟨invCode, hinvCode_lt, hinvCode_eq⟩ := exists_base_code (Nat.succ_pos (2 * B')) invFlat (fun idx => by
      let j : Fin r := ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
      let t : Fin r := ⟨idx.val % r, Nat.mod_lt _ hr_pos⟩
      have hb : (N j t).natAbs ≤ B' := hN_bound j t
      change (N j t + (B' : ℤ)).toNat < (2 * B').succ
      omega)
    have hmEntry_eq : ∀ t j : Fin r, mEntry mCode B r t.val j.val = M t j := by
      intro t j
      have hidx_lt : t.val * r + j.val < r * r := by
        have ht1 : t.val + 1 ≤ r := t.isLt
        calc t.val * r + j.val < t.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (t.val + 1) * r := by ring
          _ ≤ r * r := Nat.mul_le_mul_right r ht1
      let idx : Fin (r * r) := ⟨t.val * r + j.val, hidx_lt⟩
      have h := hmCode_eq idx
      have hdiv : idx.val / r = t.val := by
        dsimp [idx]; rw [mul_comm t.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : idx.val % r = j.val := by
        dsimp [idx]; rw [mul_comm t.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have ht' : (⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin r) = t := Fin.ext hdiv
      have hj' : (⟨idx.val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = j := Fin.ext hmod
      dsimp only [mFlat] at h
      rw [ht', hj'] at h
      unfold mEntry
      rw [h]
      have hb := hM_bound t j
      omega
    have hinvEntry_eq : ∀ j t : Fin r, mEntry invCode B' r j.val t.val = N j t := by
      intro j t
      have hidx_lt : j.val * r + t.val < r * r := by
        have hj1 : j.val + 1 ≤ r := j.isLt
        calc j.val * r + t.val < j.val * r + r := Nat.add_lt_add_left t.isLt _
          _ = (j.val + 1) * r := by ring
          _ ≤ r * r := Nat.mul_le_mul_right r hj1
      let idx : Fin (r * r) := ⟨j.val * r + t.val, hidx_lt⟩
      have h := hinvCode_eq idx
      have hdiv : idx.val / r = j.val := by
        dsimp [idx]; rw [mul_comm j.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt t.isLt, add_zero]
      have hmod : idx.val % r = t.val := by
        dsimp [idx]; rw [mul_comm j.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hj' : (⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩ : Fin r) = j := Fin.ext hdiv
      have ht' : (⟨idx.val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = t := Fin.ext hmod
      dsimp only [invFlat] at h
      rw [hj', ht'] at h
      unfold mEntry
      rw [h]
      have hb := hN_bound j t
      omega
    have hyPoly_eval : ∀ j i : Fin r,
        Polynomial.aeval ζ (toPolyAsc (yPoly xCode mCode B m r j.val i.val)) =
          (eRC (b j)).1 (rep i) := by
      intro j i
      unfold yPoly
      rw [toPolyAsc_polySumList_map_range, map_sum, ← Fin.sum_univ_eq_sum_range]
      have he := congr_arg (fun y : @virtualCharacterRing (Fin m) grpC => y.1 (rep i))
        (bG.sum_repr (eRC (b j))).symm
      rw [he, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, ← Equiv.sum_comp eqD]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [toPolyAsc_polyScale, map_mul, eq_intCast, map_intCast, hmEntry_eq t j,
        hxPoly_eval t i, subring_zsmul_val, hbG_val]
    have hring_ok : ringIsoOk (r, code) m gCode xCode mCode invCode := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha c hc
        rw [listSumInt_map_range, ← Fin.sum_univ_eq_sum_range]
        have h := congr_fun (congr_fun hMN ⟨a, ha⟩) ⟨c, hc⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        have hsum : ∑ k : Fin r, mEntry mCode B r a k.val * mEntry invCode B' r k.val c =
            ∑ k : Fin r, M ⟨a, ha⟩ k * N k ⟨c, hc⟩ :=
          Finset.sum_congr rfl fun k _ => by rw [hmEntry_eq ⟨a, ha⟩ k, hinvEntry_eq k ⟨c, hc⟩]
        dsimp only [B, B'] at hsum
        rw [hsum, h]
        by_cases hac : a = c
        · subst hac; simp
        · simp [hac, Fin.ext_iff]
      · intro i hi
        rw [polyZeroMod_iff_aeval_eq_zero hm_pos]
        rw [toPolyAsc_polySub, toPolyAsc_polySumList_map_range, toPolyAsc_singleton]
        simp only [map_sub, map_sum, toPolyAsc_polyScale, map_mul, eq_intCast, map_intCast,
          map_one, sub_eq_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        have h1 : (1 : @virtualCharacterRing (Fin m) grpC).1 (rep ⟨i, hi⟩) = 1 := rfl
        rw [← h1, ← map_one eRC, ← b.sum_repr 1, map_sum, AddSubmonoidClass.coe_finsetSum,
          Finset.sum_apply]
        dsimp only [B, ζ] at hyPoly_eval
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tableCode_unitCoord b j, hyPoly_eval j ⟨i, hi⟩, map_zsmul, subring_zsmul_val]
      · intro j₁ hj₁ j₂ hj₂ i hi
        rw [polyZeroMod_iff_aeval_eq_zero hm_pos]
        rw [toPolyAsc_polySub, toPolyAsc_polyMul, toPolyAsc_polySumList_map_range]
        simp only [map_sub, map_mul, map_sum, toPolyAsc_polyScale, eq_intCast, map_intCast,
          sub_eq_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        dsimp only [B, ζ] at hyPoly_eval
        rw [hyPoly_eval ⟨j₁, hj₁⟩ ⟨i, hi⟩, hyPoly_eval ⟨j₂, hj₂⟩ ⟨i, hi⟩]
        have hprod : (eRC (b ⟨j₁, hj₁⟩)).1 (rep ⟨i, hi⟩) * (eRC (b ⟨j₂, hj₂⟩)).1 (rep ⟨i, hi⟩) =
            (eRC (b ⟨j₁, hj₁⟩ * b ⟨j₂, hj₂⟩)).1 (rep ⟨i, hi⟩) := by
          rw [map_mul]; rfl
        rw [hprod, ← b.sum_repr (b ⟨j₁, hj₁⟩ * b ⟨j₂, hj₂⟩), map_sum,
          AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tableCode_mulCoord b ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ k, hyPoly_eval k ⟨i, hi⟩, map_zsmul,
          subring_zsmul_val]
    exact ⟨hr_pos, m, Nat.lt_succ_of_le hm_le, hm_pos, gCode, hgCode_lt, hg_code, hreps_len,
      xCode, hxCode_lt, hchar_ok, mCode, hmCode_lt, invCode, hinvCode_lt, hring_ok⟩

section Recognize
open scoped Classical

noncomputable def recognizeFn (inp : ℕ × List ℤ) : Bool :=
  decide (validMatchPred inp)

lemma computable_recognizeFn : Computable recognizeFn :=
  primrecPred_validMatchPred.decide.to_comp

lemma recognizeFn_tableCode_iff {r : ℕ} {R : Type*} [CommRing R]
    (b : Module.Basis (Fin r) ℤ R) :
    recognizeFn (tableCode b) = true ↔ boundedMatch b := by
  unfold recognizeFn
  rw [decide_eq_true_iff]
  exact validMatchPred_tableCode_iff b

end Recognize

end CorrectnessHelpers

end MO215770

theorem OMA.solution : type_of% @OMA.S_mo_215770.main := by
  refine ⟨fun R _ => MO215770.realizable_iff_exists_boundedMatch R, ?_⟩
  exact ⟨MO215770.recognizeFn, MO215770.computable_recognizeFn,
    fun r R _ b => MO215770.recognizeFn_tableCode_iff b⟩

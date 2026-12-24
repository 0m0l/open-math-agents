import OMAStatements.S_mo_462674

open OMA.S_mo_462674 MvPolynomial

namespace OMA.P_mo_462674

variable {ι L : Type*} [AddCommGroup L] [Module ℝ L]
variable (b : Module.Basis ι ℝ L)

@[simp] theorem coord_basis (i : ι) : linearCoordinate b (b i) = X i :=
  b.constr_basis ℝ X i

theorem coord_inj (x : L) (hx : x ≠ 0) : linearCoordinate b x ≠ 0 := by
  classical
  intro h
  apply hx
  apply b.repr.injective
  ext i
  have hc : (lcoeff ℝ (Finsupp.single i 1)).comp (linearCoordinate b) = b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, coord_basis, lcoeff_apply, coeff_X,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hij : j = i
    · subst j
      simp
    · simp [Finsupp.single_eq_single_iff, hij]
  have hh := LinearMap.congr_fun hc x
  simpa [h, Module.Basis.coord_apply] using hh.symm

theorem deriv_coord (T : Module.End ℝ L) (x : L) :
    linearDerivation b T (linearCoordinate b x) = linearCoordinate b (T x) := by
  have H : (linearDerivation b T).toLinearMap.comp (linearCoordinate b) =
      (linearCoordinate b).comp T := by
    apply b.ext
    intro i
    simp [linearDerivation, mkDerivation_X]
  exact LinearMap.congr_fun H x

theorem coord_hom [Finite ι] (x : L) : (linearCoordinate b x).IsHomogeneous 1 := by
  classical
  letI := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  apply IsHomogeneous.sum
  intro i hi
  rw [map_smul, coord_basis]
  exact (homogeneousSubmodule ι ℝ 1).smul_mem _ (isHomogeneous_X ℝ i)

theorem bracket_coord (T : Module.End ℝ L) (x y : L) :
    quadraticBracket b T (linearCoordinate b x) (linearCoordinate b y) =
      linearCoordinate b x * linearCoordinate b (T y) -
        linearCoordinate b (T x) * linearCoordinate b y := by
  simp [quadraticBracket, wedge, deriv_coord, LinearMap.id_apply]

theorem poisson (T : Module.End ℝ L) : IsPoisson (quadraticBracket b T) := by
  let D := linearDerivation b LinearMap.id
  let E := linearDerivation b T
  have hc : ⁅D, E⁆ = 0 := by
    apply derivation_ext
    intro i
    simp only [Derivation.commutator_apply, Derivation.zero_apply]
    change D (E (X i)) - E (D (X i)) = 0
    rw [← coord_basis b i]
    simp only [D, E, deriv_coord, LinearMap.id_apply, sub_self]
  have comm (f : Functions ι) : D (E f) = E (D f) := by
    have h := congrArg (fun d : Derivation ℝ (Functions ι) (Functions ι) => d f) hc
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  change IsPoisson (wedge D E)
  constructor
  · intro f g
    unfold wedge
    ring
  · intro f g h
    simp only [wedge, map_add]
    ring
  · intro r f g
    simp only [wedge, Derivation.map_smul, smul_mul_assoc, smul_sub]
  · intro f g h
    simp only [wedge, Derivation.leibniz, smul_eq_mul]
    ring
  · intro f g h
    simp only [wedge, map_sub, Derivation.leibniz, smul_eq_mul, comm]
    ring

theorem hom [Finite ι] (T : Module.End ℝ L) (x y : L) :
    (quadraticBracket b T (linearCoordinate b x) (linearCoordinate b y)).IsHomogeneous 2 := by
  rw [bracket_coord]
  exact (homogeneousSubmodule ι ℝ 2).sub_mem
    ((coord_hom b x).mul (coord_hom b (T y)))
    ((coord_hom b (T x)).mul (coord_hom b y))

noncomputable def bderiv {ι : Type*} (B : Functions ι → Functions ι → Functions ι)
    (h : IsPoisson B) (g : Functions ι) : Derivation ℝ (Functions ι) (Functions ι) :=
  Derivation.mk' { toFun := fun f => B f g,
                   map_add' := fun f f' => h.add_left f f' g,
                   map_smul' := fun r f => h.smul_left r f g }
    (fun f f' => by
      change B (f * f') g = f * B f' g + f' * B f g
      exact h.leibniz_left f f' g)

end OMA.P_mo_462674

open OMA.P_mo_462674

theorem OMA.solution : type_of% @OMA.S_mo_462674.main := by
  classical
  constructor
  · intro ι L _ _ _ _ _ b
    by_cases h : ∀ x y : L, ⁅x, y⁆ = 0
    · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      let T : Module.End ℝ L := b.constr ℝ (fun k => if k = j then b j else 0)
      have hi : T (b i) = 0 := by simp [T, Module.Basis.constr_basis, hij]
      have hj : T (b j) = b j := by simp [T, Module.Basis.constr_basis]
      refine ⟨T, poisson b T, hom b T, ⟨b i, b j, ?_⟩, Or.inl h⟩
      rw [bracket_coord, hi, hj]
      simpa using mul_ne_zero (X_ne_zero (R := ℝ) i) (X_ne_zero (R := ℝ) j)
    · push_neg at h
      obtain ⟨a, y, hy⟩ := h
      let T : Module.End ℝ L := LieAlgebra.ad ℝ L a
      have ha : a ≠ 0 := by
        intro hz
        subst a
        exact hy (zero_lie y)
      have hTa : T a = 0 := lie_self a
      have hTy : T y ≠ 0 := hy
      refine ⟨T, poisson b T, hom b T, ⟨a, y, ?_⟩, Or.inr ⟨a, rfl⟩⟩
      rw [bracket_coord, hTa, map_zero, zero_mul, sub_zero]
      exact mul_ne_zero (coord_inj b a ha) (coord_inj b (T y) hTy)
  · intro ι _ B h f g
    have hX (i : ι) : bderiv B h (X i) = 0 := by
      apply derivation_ext
      intro j
      rw [Subsingleton.elim j i]
      change B (X i) (X i) = 0
      exact CharZero.eq_neg_self_iff.mp (h.skew _ _)
    have hD : bderiv B h g = 0 := by
      apply derivation_ext
      intro i
      change B (X i) g = 0
      have hh := congrArg (fun d : Derivation ℝ (Functions ι) (Functions ι) => d g) (hX i)
      change B g (X i) = 0 at hh
      rw [h.skew, hh, neg_zero]
    exact congrArg (fun d : Derivation ℝ (Functions ι) (Functions ι) => d f) hD

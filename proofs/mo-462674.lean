import OMAStatements.S_mo_462674

namespace OMA.S_mo_462674

open MvPolynomial

private theorem wedge_poisson {ι : Type*}
    (D E : Derivation ℝ (Functions ι) (Functions ι))
    (commute : ∀ f, D (E f) = E (D f)) : IsPoisson (wedge D E) where
  skew f g := by
    unfold wedge
    ring
  add_left f g h := by
    simp only [wedge, map_add]
    ring
  smul_left r f g := by
    simp only [wedge, Derivation.map_smul, smul_mul_assoc, smul_sub]
  leibniz_left f g h := by
    simp only [wedge, Derivation.leibniz, smul_eq_mul]
    ring
  jacobi f g h := by
    simp only [wedge, map_sub, Derivation.leibniz, smul_eq_mul, commute]
    ring

section Coordinates

variable {ι L : Type*} [AddCommGroup L] [Module ℝ L]
variable (b : Module.Basis ι ℝ L)

private theorem derivation_coordinate (T : Module.End ℝ L) (x : L) :
    linearDerivation b T (linearCoordinate b x) = linearCoordinate b (T x) := by
  have h : (linearDerivation b T).toLinearMap.comp (linearCoordinate b) =
      (linearCoordinate b).comp T := by
    apply b.ext
    intro i
    simp [linearDerivation, linearCoordinate]
  exact LinearMap.congr_fun h x

private theorem euler_commutes (T : Module.End ℝ L) (f : Functions ι) :
    linearDerivation b LinearMap.id (linearDerivation b T f) =
      linearDerivation b T (linearDerivation b LinearMap.id f) := by
  have h : ⁅linearDerivation b LinearMap.id, linearDerivation b T⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    have hi : linearCoordinate b (b i) = X i := by simp [linearCoordinate]
    rw [← hi, derivation_coordinate, derivation_coordinate, LinearMap.id_apply,
      derivation_coordinate, LinearMap.id_apply, derivation_coordinate]
    simp
  have hf := congrArg (fun D : Derivation ℝ (Functions ι) (Functions ι) => D f) h
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using hf

private theorem on_coordinates (T : Module.End ℝ L) (x y : L) :
    quadraticBracket b T (linearCoordinate b x) (linearCoordinate b y) =
      linearCoordinate b x * linearCoordinate b (T y) -
        linearCoordinate b (T x) * linearCoordinate b y := by
  simp only [quadraticBracket, wedge, derivation_coordinate, LinearMap.id_apply]

private theorem linear_homogeneous (x : L) : (linearCoordinate b x).IsHomogeneous 1 := by
  have h : LinearMap.range (linearCoordinate b) = homogeneousSubmodule ι ℝ 1 := by
    rw [linearCoordinate, b.constr_range, homogeneousSubmodule_one_eq_span_X]
  change linearCoordinate b x ∈ homogeneousSubmodule ι ℝ 1
  rw [← h]
  exact ⟨x, rfl⟩

private theorem bracket_homogeneous (T : Module.End ℝ L) (x y : L) :
    (quadraticBracket b T (linearCoordinate b x) (linearCoordinate b y)).IsHomogeneous 2 := by
  rw [on_coordinates]
  exact (homogeneousSubmodule ι ℝ 2).sub_mem
    ((linear_homogeneous b x).mul (linear_homogeneous b (T y)))
    ((linear_homogeneous b (T x)).mul (linear_homogeneous b y))

private theorem bracket_ne_zero (T : Module.End ℝ L) {x y : L}
    (hx : x ≠ 0) (hTx : T x = 0) (hTy : T y ≠ 0) :
    quadraticBracket b T (linearCoordinate b x) (linearCoordinate b y) ≠ 0 := by
  have inj : Function.Injective (linearCoordinate b) :=
    b.injective_constr_of_linearIndependent (MvPolynomial.linearIndependent_X ι ℝ)
  rw [on_coordinates, hTx, map_zero, zero_mul, sub_zero]
  apply mul_ne_zero
  · exact fun h => hx (inj (h.trans (map_zero (linearCoordinate b)).symm))
  · exact fun h => hTy (inj (h.trans (map_zero (linearCoordinate b)).symm))

end Coordinates

private noncomputable def leftDerivation {ι : Type*} {B : Functions ι → Functions ι → Functions ι}
    (hB : IsPoisson B) (g : Functions ι) : Derivation ℝ (Functions ι) (Functions ι) :=
  Derivation.mk'
    { toFun := fun f => B f g
      map_add' := fun f h => hB.add_left f h g
      map_smul' := fun r f => hB.smul_left r f g }
    (fun f h => hB.leibniz_left f h g)

private theorem bracket_vanishes {ι : Type*} [Subsingleton ι]
    (B : Functions ι → Functions ι → Functions ι) (hB : IsPoisson B) (f g : Functions ι) :
    B f g = 0 := by
  have hXX (i j : ι) : B (X i) (X j) = 0 := by
    rw [Subsingleton.elim j i]
    have hs := hB.skew (X i) (X i)
    have hdouble : (2 : Functions ι) * B (X i) (X i) = 0 := by
      linear_combination hs
    exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)
  have hX (j : ι) : leftDerivation hB (X j) = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    exact hXX i j
  have hg : leftDerivation hB g = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    change B (X i) g = 0
    have hz : B g (X i) = 0 :=
      congrArg (fun D : Derivation ℝ (Functions ι) (Functions ι) => D g) (hX i)
    rw [hB.skew, hz, neg_zero]
  exact congrArg (fun D : Derivation ℝ (Functions ι) (Functions ι) => D f) hg

end OMA.S_mo_462674

open OMA.S_mo_462674 in
theorem OMA.solution : type_of% @OMA.S_mo_462674.main := by
  classical
  refine ⟨?_, fun ι _ B hB => bracket_vanishes B hB⟩
  intro ι L _ _ _ _ _ b
  by_cases h : ∃ x y : L, ⁅x, y⁆ ≠ 0
  · obtain ⟨x, y, hxy⟩ := h
    let T := LieAlgebra.ad ℝ L x
    have hx : x ≠ 0 := by
      intro hz
      exact hxy (by simp [hz])
    have hTx : T x = 0 := by simp [T]
    have hTy : T y ≠ 0 := hxy
    exact ⟨T, wedge_poisson _ _ (euler_commutes b T), bracket_homogeneous b T,
      ⟨x, y, bracket_ne_zero b T hx hTx hTy⟩, Or.inr ⟨x, rfl⟩⟩
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    let T : Module.End ℝ L := b.constr ℝ (fun k => if k = j then b j else 0)
    have hTi : T (b i) = 0 := by simp [T, hij]
    have hTj : T (b j) = b j := by simp [T]
    have hTj_ne : T (b j) ≠ 0 := by
      rw [hTj]
      exact b.ne_zero j
    have hab : ∀ x y : L, ⁅x, y⁆ = 0 := by
      intro x y
      by_contra hn
      exact h ⟨x, y, hn⟩
    exact ⟨T, wedge_poisson _ _ (euler_commutes b T), bracket_homogeneous b T,
      ⟨b i, b j, bracket_ne_zero b T (b.ne_zero i) hTi hTj_ne⟩, Or.inl hab⟩

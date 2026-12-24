import OMAStatements.S_mo_350820
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space

universe u v

namespace Mathoverflow350820
open _root_ renaming NormedAddCommGroup → NACG, CompleteSpace → CSp, VonNeumannAlgebra → VNA,
 Finset → Fs, Fintype → Ft, Subgroup → Sg, Matrix → Mx
open Complex VonNeumannAlgebra StarAlgEquiv Multiplicative
open Fintype (card)
open Finset (range univ)
open Matrix (single diagonal)
open Module (finrank)
open Submodule (span starProjection orthogonalProjection topologicalClosure)
open ContinuousLinearMap (adjoint IsPositive)
open VonNeumannAlgebra (commutant toStarSubalgebra)
open StarSubalgebra (toSubalgebra)
open Subalgebra (toSubmodule)
open TopologicalSpace (SeparableSpace)
open Function (Injective Surjective Bijective)
open Equiv (Perm swap)
open Real (sqrt pi)
open Set (Ico)
open Filter (Tendsto)
open Finsupp (domLCongr equivMapDomain)
open scoped ComplexOrder ComplexConjugate InnerProductSpace
private abbrev IPS (E : Type*) [NACG E] := InnerProductSpace ℂ E
private abbrev cj := starRingEnd ℂ
private abbrev SSa (A : Type*) [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] :=
 StarSubalgebra ℂ A
private abbrev Op (E : Type u) [NACG E] [IPS E] := E →L[ℂ] E
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private lemma J0 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (a : ι) {f : ι → M}
 (h : ∀ b, b ≠ a → f b = 0) : (∑ x, f x) = f a :=
 Finset.sum_eq_single a (fun b _ => h b) fun h => absurd (Finset.mem_univ a) h
private alias Ja := mul_assoc
private alias Jb := Finset.sum_eq_single
private alias Jc := Finset.sum_congr
private alias Jd := Finset.sum_eq_zero
private alias Je := congrArg
private alias Jf := Subtype.ext
private alias Jg := VonNeumannAlgebra.mem_commutant_iff
private lemma Jh {A : Type*} [Semiring A] [Algebra ℂ A] (r : ℂ) (x y : A) :
 r • x * y = r • (x * y) := Algebra.smul_mul_assoc r x y
private lemma Ji {A : Type*} [Semiring A] [Algebra ℂ A] (r : ℂ) (x y : A) :
 x * (r • y) = r • (x * y) := Algebra.mul_smul_comm r x y
private lemma Jj {E F : Type*} [NACG E] [NACG F] [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
 [CSp E] [CSp F] (A : E →L[ℂ] F) (x : E) (y : F) : ⟪x, A.adjoint y⟫_ℂ = ⟪A x, y⟫_ℂ :=
 ContinuousLinearMap.adjoint_inner_right A x y
private lemma Jk {E F : Type*} [NACG E] [NACG F] [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
 [CSp E] [CSp F] (A : E →L[ℂ] F) (x : F) (y : E) : ⟪A.adjoint x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
 ContinuousLinearMap.adjoint_inner_left A y x
private alias Jl := ContinuousLinearMap.opNorm_le_bound
private alias Jm := star_mul
private alias Jn := one_mul
private alias Jo := mul_one
private lemma Jp {M : Type*} [AddCommMonoid M] [Module ℂ M] (r s : ℂ) (x : M) :
 r • s • x = (r * s) • x := smul_smul r s x
private alias Jq := mul_comm
private alias Jr := zero_mul
private alias Js := mul_zero
private alias Jt := starRingEnd_apply
private alias Ju := Matrix.mul_apply
private alias Jv := Matrix.star_apply
private alias Jw := Matrix.single_apply
private alias Jx := Matrix.one_apply
private alias Jy := Finsupp.sum_single_index
private alias Jz := Finsupp.mem_support_iff
private alias J1 := Submodule.starProjection_eq_self_iff
private alias J2 := Submodule.mem_orthogonal
private alias J3 := StarAlgEquiv.trans_apply
private alias J4 := StarAlgEquiv.apply_symm_apply
private alias J5 := smul_left_injective
private alias J6 := Finset.mul_sum
private alias J7 := Finset.sum_mul
private alias J8 := Finset.sum_comm
private lemma J9 {ι M : Type*} [AddCommMonoid M] [Module ℂ M] {s : Fs ι} {f : ι → M} {a : ℂ} :
 a • ∑ x ∈ s, f x = ∑ x ∈ s, a • f x := Finset.smul_sum
private lemma Ka {ι M : Type*} [AddCommMonoid M] [Module ℂ M] {f : ι → ℂ} {s : Fs ι} {x : M} :
 (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := Finset.sum_smul
private lemma Kb {M : Type*} [AddCommMonoid M] [StarAddMonoid M] [Module ℂ M] [StarModule ℂ M]
 (r : ℂ) (x : M) : star (r • x) = star r • star x := star_smul r x
private lemma Kc {A : Type*} [Semiring A] [Algebra ℂ A] (r s : ℂ) (x y : A) :
 r • x * s • y = (r * s) • (x * y) := smul_mul_smul_comm r x s y
section
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
private lemma Kd (x y : E) (r : ℂ) : ⟪x, r • y⟫_ℂ = r * ⟪x, y⟫_ℂ := inner_smul_right x y r
private lemma Ke (x y : E) (r : ℂ) : ⟪r • x, y⟫_ℂ = cj r * ⟪x, y⟫_ℂ := inner_smul_left x y r
private lemma Kf (x y z : E) : ⟪x, y + z⟫_ℂ = ⟪x, y⟫_ℂ + ⟪x, z⟫_ℂ := inner_add_right x y z
private lemma Kg (x y z : E) : ⟪x + y, z⟫_ℂ = ⟪x, z⟫_ℂ + ⟪y, z⟫_ℂ := inner_add_left x y z
private lemma Kh (x y z : E) : ⟪x, y - z⟫_ℂ = ⟪x, y⟫_ℂ - ⟪x, z⟫_ℂ := inner_sub_right x y z
private lemma Ki (x y z : E) : ⟪x - y, z⟫_ℂ = ⟪x, z⟫_ℂ - ⟪y, z⟫_ℂ := inner_sub_left x y z
end
private alias Kj := AddSubmonoidClass.coe_finsetSum
private alias Kk := inv_mul_cancel
private alias Kl := mul_inv_cancel
private alias Km := Subsingleton.elim
private alias Kn := closure_minimal
private alias Ko := norm_nonneg
private alias Kp := Complex.normSq_eq_norm_sq
private alias Kq := Complex.mul_conj
private alias Kr := Finset.mem_univ
private alias Ks := Finset.mem_range
private alias Kt := Finset.mem_filter
section
variable {E : Type*} [NACG E] [InnerProductSpace ℂ E] [CSp E] {M : VNA E}
 (f : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
private lemma Ku (x y : M.toStarSubalgebra) : f (x * y) = f x * f y := f.map_mul' x y
private lemma Kv (x : M.toStarSubalgebra) : f (star x) = star (f x) := f.map_star' x
private lemma Kw : f 1 = 1 := f.toAlgEquiv.map_one
private lemma U1 : (1 : E →L[ℂ] E) * star 1 = 1 := by rw [star_one, mul_one]
private lemma U2 : star (1 : E →L[ℂ] E) * 1 = 1 := by rw [star_one, mul_one]
end
private alias Kx := map_smul
private alias Ky := map_add
private alias Kz := map_sum
private alias K0 := star_star
private lemma K1 {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : M) :
 (1 : ℂ) • x = x := one_smul ℂ x
private lemma K2 {M : Type*} [AddCommMonoid M] [Module ℂ M] (x : M) :
 (0 : ℂ) • x = 0 := zero_smul ℂ x
private alias K3 := one_mem
private alias K4 := zero_mem
private alias K5 := mul_mem
private alias K6 := add_mem
private alias K7 := sub_mem
private alias K8 := star_mem
private alias K9 := sum_mem
private alias La := Finset.sum_subset
private alias Lb := Finset.subset_univ
private alias Lc := Finset.sum_insert
private alias Ld := Finset.mem_insert_self
private alias Lf := Finset.mem_insert_of_mem
private alias Lg := Fintype.card_congr
private alias Lh := Fintype.card_prod
private alias Li := Fintype.card_fin
private alias Lj := Fintype.sum_prod_type
private alias Lk := Submodule.starProjection_apply_mem
private alias Ll := VonNeumannAlgebra.commutant_commutant
private alias Lm := Algebra.algebraMap_eq_smul_one
private alias Ln := Matrix.diagonal_mul_diagonal
private alias Lo := Matrix.smul_apply
private alias Lq := Matrix.of_apply
private alias Lr := Matrix.trace_mul_comm
private alias Ls := Complex.norm_exp_ofReal_mul_I
private alias Lu := Complex.ofReal_mul
private alias Lv := Complex.ofReal_one
private alias Lx := Finsupp.equivMapDomain_apply
private alias Ly := Function.iterate_succ_apply
private alias Lz := Function.iterate_succ_apply'
private alias L0 := Module.finrank_self
private alias L1 := SetLike.val_smul
private alias L2 := OneMemClass.coe_one
private alias L3 := inv_mul_eq_one
private alias L4 := inv_mul_cancel_left
private alias L5 := mul_inv_cancel_left
private alias L6 := mul_left_cancel
private alias L7 := mul_right_cancel
private alias L8 := le_antisymm
private alias L9 := lt_of_le_of_ne
private alias Na := sub_eq_zero
private alias Nb := one_ne_zero
private alias Nc := inner_eq_zero_symm
private alias Nd := continuous_const
private alias Nf := continuous_id
private alias Ng := isClosed_eq
private alias Nh := norm_pos_iff
private alias Ni := norm_smul
private alias Nj := norm_mul
private alias Nk := norm_pow
private alias Nl := add_zero
private alias Nm := zero_add
private alias Nn := sub_self
private alias Np := sub_zero
private alias Nq := pow_succ
private alias Nr := pow_succ'
private alias Ns := pow_zero
private alias Nt := pow_add
private alias Nu := pow_mul
private alias Nv := map_zero
private alias Nw := inv_one
private alias Nx := inv_inv
private alias Ny := mul_inv_rev
private alias Nz := mul_sub
private alias N0 := sub_mul
private alias N1 := mul_add
private alias N2 := add_mul
private alias N3 := add_smul
private alias N4 := smul_sub
private alias N5 := star_one
private alias N6 := eq_comm
private alias N7 := true_and
private alias N8 := and_self
private alias N9 := Finset.sum_add_distrib
private alias Oa := Finset.sum_eq_zero_iff_of_nonneg
private alias Ob := Finset.sum_nonneg
private alias Oc := Finset.card_univ
private alias Od := Finset.sum_const
private alias Oe := PiLp.inner_apply
private alias Og := Nat.cast_ne_zero
private lemma Oh {α : Type*} [One α] [Ft α] : 0 < card α := @Fintype.card_pos α _ ⟨1⟩
private alias Oi := Matrix.diagonal_apply
private alias Oj := Finset.mem_image
private alias Ok := Fintype.equivFin
private alias Ol := Matrix.diagonal_apply_eq
private alias Om := Matrix.sum_apply
private alias Oo := ContinuousLinearMap.comp_apply
private alias Oq := Fintype.one_lt_card_iff_nontrivial
private alias Os := Fintype.card_le_one_iff_subsingleton
private alias Ot := Fintype.bijective_iff_injective_and_card
private alias Ou := Finset.prod_mul_distrib
private alias Ov := Complex.ofReal_ne_zero
private alias Ow := Complex.conj_ofReal
private alias Ox := Complex.exp_nat_mul
private alias Oy := Real.mul_self_sqrt
private alias Oz := Real.pi_ne_zero
private alias O0 := mul_inv_cancel₀
private alias O1 := inv_mul_cancel₀
private alias O2 := inv_mul_cancel_right
private alias O3 := smul_eq_mul
private alias O4 := mul_ne_zero
private alias O5 := Nat.div_add_mod
private alias O6 := Ne.symm
private alias O7 := RingHom.id_apply
private alias O8 := Quotient.sound
private alias O9 := lp.single_apply
private alias Qa := Finset.induction_on
private alias Qb := Prod.ext
private alias Qc := ZMod.val_natCast_of_lt
private alias Qd := RCLike.ofReal_eq_complex_ofReal
private alias Qe := ContinuousLinearMap.ext
private alias Qf := RingHomIsometric.norm_map
private alias Qg := mul_div_cancel₀
private alias Qi := sq_nonneg
private alias Qj := sub_nonneg
private alias Qk := div_pos
private alias Ql := le_trans
private alias Qm := lt_trans
/-- The Loewner order `a ≤ b` on bounded Hilbert-space operators, defined by positivity of `b -
a`. -/
def OpLe {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H →L[ℂ] H) : Prop :=
  (b - a).IsPositive
/-- A von Neumann algebra `M` on a nonzero Hilbert space `H` is a factor if its center `M ∩ M'`
consists strictly of scalar multiples of the identity. -/
def IsFactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  Nontrivial H ∧ ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)
/-- A functional `τ : (H →L[ℂ] H) → ℂ` restricts to a faithful normal normalized tracial state on
`M` if it is normalized (`τ 1 = 1`), `ℂ`-linear, tracial, positive, faithful, and normal on
bounded directed families of positive elements of `M`. -/
def IsFaithfulNormalTracialState {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  τ 1 = 1 ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a + b) = τ a + τ b) ∧
  (∀ (c : ℂ), ∀ a ∈ M, τ (c • a) = c * τ a) ∧
  (∀ a ∈ M, ∀ b ∈ M, τ (a * b) = τ (b * a)) ∧
  (∀ a ∈ M, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a ∈ M, τ (star a * a) = 0 → a = 0) ∧
  (∀ (S : Set (H →L[ℂ] H)) (a : H →L[ℂ] H),
    S.Nonempty → DirectedOn OpLe S →
    (∀ b ∈ S, b ∈ M ∧ b.IsPositive) →
    a ∈ M → a.IsPositive →
    (∀ b ∈ S, OpLe b a) →
    (∀ c ∈ M, (∀ b ∈ S, OpLe b c) → OpLe a c) →
    IsLUB ((fun b => (τ b).re) '' S) (τ a).re)
/-- A von Neumann algebra `M` equipped with `τ` is a type `II₁` factor if it is an
infinite-dimensional factor and `τ` is a faithful normal normalized tracial state on `M`. -/
def IsII1Factor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  IsFactor M ∧
  ¬ FiniteDimensional ℂ (Subalgebra.toSubmodule M.toStarSubalgebra.toSubalgebra) ∧
  IsFaithfulNormalTracialState M τ
/-- A map `E` restricts to the `τ`-preserving positive conditional expectation from `M` onto a
von Neumann subalgebra `N ≤ M`. -/
def IsTraceConditionalExpectation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ x ∈ M, E x ∈ N) ∧
  (∀ y ∈ N, E y = y) ∧
  (∀ x ∈ M, ∀ y ∈ N, τ (E x * y) = τ (x * y)) ∧
  (∀ x ∈ M, x.IsPositive → (E x).IsPositive)
/-- An inclusion `N ≤ M` has finite Pimsner-Popa (Jones) index with respect to `τ` if it admits a
`τ`-preserving conditional expectation `E : M → N` satisfying the Pimsner-Popa inequality `c • x
≤ E x` for some `c > 0` and all positive `x ∈ M`. -/
def HasFinitePimsnerPopaIndex {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (c : ℝ),
    IsTraceConditionalExpectation N M τ E ∧
    0 < c ∧ ∀ x ∈ M, x.IsPositive → OpLe (c • x) (E x)
/-- The relative commutant `N' ∩ M` of a von Neumann subalgebra `N` inside `M`, as a unital
`⋆`-subalgebra of `H →L[ℂ] H`. -/
noncomputable def relCommutant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  N.commutant.toStarSubalgebra ⊓ M.toStarSubalgebra
/-- A subfactor `N ≤ M` is irreducible if `N' ∩ M = ℂ · 1`. -/
def IsIrreducibleSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x : H →L[ℂ] H, x ∈ relCommutant N M → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H)
/-- The relative commutant `N' ∩ M` is commutative (abelian). -/
def IsCommutativeRelCommutant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ relCommutant N M, ∀ y ∈ relCommutant N M, x * y = y * x
/-- A proper subfactor `N < M` is maximal if every intermediate von Neumann subalgebra `N ≤ P ≤
M` which is a factor coincides with either `N` or `M`. -/
def IsMaximalSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) : Prop :=
  N < M ∧ ∀ P : VonNeumannAlgebra H, N ≤ P → P ≤ M → IsFactor P → P = N ∨ P = M
/-- Standard GNS tracial data `(Ω, J)` for a von Neumann algebra `M` acting on `H`: `Ω` is a
cyclic unit trace vector and `J` is a conjugate-linear isometric involution implementing the
adjoint on `M Ω` and conjugating `M` into `M'`. -/
structure StandardTracialData {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) where
  /-- Cyclic and separating unit trace vector. -/
  omega : H
  /-- Modular conjugation involution. -/
  conjOp : H →ₗᵢ⋆[ℂ] H
  /-- Normalization `‖Ω‖ = 1`. -/
  norm_omega : ‖omega‖ = 1
  /-- Traciality of the vector state `x ↦ ⟪Ω, x Ω⟫_ℂ` on `M`. -/
  trace_mul_comm : ∀ a ∈ M, ∀ b ∈ M, ⟪omega, (a * b) omega⟫_ℂ = ⟪omega, (b * a) omega⟫_ℂ
  /-- Cyclicity: `M Ω` is dense in `H`. -/
  dense_orbit : Dense (Set.range (fun a : M => (a : H →L[ℂ] H) omega))
  /-- Involutivity `J (J ξ) = ξ`. -/
  conjOp_involutive : ∀ ξ : H, conjOp (conjOp ξ) = ξ
  /-- Implementation of the adjoint on the dense orbit `M Ω`. -/
  conjOp_orbit : ∀ a ∈ M, conjOp (a omega) = (star a) omega
  /-- Right-action commutation: `J a J` commutes with `M` for every `a ∈ M`. -/
  conjOp_commute : ∀ a ∈ M, ∀ b ∈ M, ∀ ξ : H,
    conjOp (a (conjOp (b ξ))) = b (conjOp (a (conjOp ξ)))
open Mathoverflow350820 renaming StandardTracialData → STD
/-- The vector state `τ(x) = ⟪Ω, x Ω⟫_ℂ` induced by `StandardTracialData`. -/
def StandardTracialData.trace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (D : StandardTracialData M)
    (x : H →L[ℂ] H) : ℂ :=
  ⟪D.omega, x D.omega⟫_ℂ
private lemma ar {H : Type u} [NACG H] [IPS H] [CSp H] (a : Op H) : star a = a.adjoint := rfl
private lemma aK {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (c : IsSelfAdjoint T) (a b : H) :
 ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ :=
 (T.isSelfAdjoint_iff_isSymmetric.mp c) a b
private lemma b4 {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (d : T.IsPositive) (a : H) :
 (⟪a, T a⟫_ℂ).im = 0 := by
 have c : ⟪T a, a⟫_ℂ = ⟪a, T a⟫_ℂ := d.1 a a
 have b : cj ⟪a, T a⟫_ℂ = ⟪a, T a⟫_ℂ := by
  rw [inner_conj_symm, c]
 exact Complex.conj_eq_iff_im.mp b
private lemma ak {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (c : T.IsPositive) (a : H) :
 0 ≤ (⟪a, T a⟫_ℂ).re := by
 have b : ⟪T a, a⟫_ℂ = ⟪a, T a⟫_ℂ := c.1 a a; have h := c.2 a
 simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at h; rwa [b] at h
private lemma a0 {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H}
 (b : IsSelfAdjoint T) (c : ∀ a : H, 0 ≤ (⟪a, T a⟫_ℂ).re) : T.IsPositive := by
 refine ⟨T.isSelfAdjoint_iff_isSymmetric.mp b, fun a => ?_⟩
 simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex]; rw [aK b a a]
 exact c a
private lemma bc {H : Type u} [NACG H] [IPS H] [CSp H] (a : Op H) : (star a * a).IsPositive := by
 refine a0 (IsSelfAdjoint.star_mul_self a) (fun b => ?_)
 have h : ⟪b, (star a * a) b⟫_ℂ = ⟪a b, a b⟫_ℂ := by
  change ⟪b, (star a) (a b)⟫_ℂ = ⟪a b, a b⟫_ℂ; rw [ar, Jj]
 rw [h, inner_self_eq_norm_sq_to_K]; exact_mod_cast Qi ‖a b‖
private lemma bl {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (c : T.IsPositive)
 (a : Op H) : (star a * T * a).IsPositive := by
 refine a0 ?_ (fun b => ?_)
 · rw [IsSelfAdjoint, Jm, Jm, K0, c.isSelfAdjoint.star_eq, Ja]
 · have h : ⟪b, (star a * T * a) b⟫_ℂ = ⟪a b, T (a b)⟫_ℂ := by
    change ⟪b, (star a) (T (a b))⟫_ℂ = ⟪a b, T (a b)⟫_ℂ; rw [ar, Jj]
   rw [h]; exact ak c (a b)
private lemma aZ {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (d : T.IsPositive)
 {c : ℝ} (e : 0 ≤ c) : ((c : ℂ) • T).IsPositive := by
 have a : IsSelfAdjoint ((c : ℂ) • T) := by
  change star ((c : ℂ) • T) = (c : ℂ) • T; rw [Kb, d.isSelfAdjoint.star_eq, Complex.star_def, Ow]
 refine a0 a (fun b => ?_)
 change 0 ≤ (⟪b, (c : ℂ) • T b⟫_ℂ).re
 rw [Kd, mul_re, ofReal_re, ofReal_im, Jr, Np]; exact mul_nonneg e (ak d b)
private lemma cH {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (h : ∀ e : H, ⟪e, T e⟫_ℂ = 0) : T
 = 0 := by
 refine Qe (fun e => (inner_self_eq_zero (𝕜 := ℂ)).mp ?_)
 have d : ∀ x y : H, ⟪x, T y⟫_ℂ = 0 := by
  intro x y; have j := h (x + y); have f := h (x - y); have g := h (x + I • y)
  have i := h (x - I • y)
  simp only [Ky, map_sub, Kx, Kg, Kf, Ki, Kh, Ke, Kd, Complex.conj_I, h x, h y] at j f g i
  have c : ⟪x, T y⟫_ℂ + ⟪y, T x⟫_ℂ = 0 := by linear_combination (j - f) / 2
  have b : I * (⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ) = 0 := by linear_combination (g - i) / 2
  have a : ⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ = 0 := (mul_eq_zero.mp b).resolve_left I_ne_zero
  linear_combination (c + a) / 2
 exact d (T e) e
private lemma dt {H : Type u} [NACG H] [IPS H] [CSp H] (a : Op H) : OpLe a a := by
 rw [OpLe, Nn]; exact ContinuousLinearMap.isPositive_zero
private lemma cU {H : Type u} [NACG H] [IPS H] [CSp H] {a b c : Op H} (d : OpLe a b) (e : OpLe b c)
 : OpLe a c := by
 rw [OpLe, show c - a = (c - b) + (b - a) by abel]
 exact e.add d
private lemma di {H : Type u} [NACG H] [IPS H] [CSp H] {a b : Op H} (d : OpLe a b) (f : OpLe b a) :
 a = b := by
 refine (Na.mp (cH (fun c => ?_))).symm
 have h := ak d c; have g := ak f c
 have e : (⟪c, (a - b) c⟫_ℂ).re = -(⟪c, (b - a) c⟫_ℂ).re := by
  rw [show a - b = -(b - a) by abel, neg_apply, inner_neg_right, neg_re]
 rw [e] at g
 exact Complex.ext (by simpa only [zero_re] using (L8 h (neg_nonneg.mp g)).symm) (b4 d c)
private lemma bG {H : Type u} [NACG H] [IPS H] [CSp H] {T : Op H} (k : T.IsPositive) (a : H) :
 ‖T a‖ ^ 2 ≤ ‖T‖ * (⟪a, T a⟫_ℂ).re := by
 by_cases n : ‖T a‖ = 0
 · rw [n, zero_pow two_ne_zero]; exact mul_nonneg (Ko T) (ak k a)
 · have o : ∀ (t : ℝ), 0 ≤ (⟪a - (t : ℂ) • T a, T (a - (t : ℂ) • T a)⟫_ℂ).re := fun t => ak k _
   have e : ∀ t : ℝ, (⟪a - (t : ℂ) • T a, T (a - (t : ℂ) • T a)⟫_ℂ).re =
    (⟪a, T a⟫_ℂ).re - 2 * t * ‖T a‖ ^ 2 + t ^ 2 * (⟪T a, T (T a)⟫_ℂ).re := by
    intro t
    have c : (⟪T a, T a⟫_ℂ).re = ‖T a‖ ^ 2 := by
     rw [inner_self_eq_norm_sq_to_K]; exact_mod_cast rfl
    have b : (⟪a, T (T a)⟫_ℂ).re = ‖T a‖ ^ 2 := by
     rw [← aK k.isSelfAdjoint a (T a), c]
    simp only [map_sub, Kx, Ki, Kh, Ke, Kd, Ow, sub_re, mul_re, ofReal_re, ofReal_im, Jr, Np]
    rw [b, c]; ring
   by_cases g : ‖T‖ = 0
   · simp [norm_eq_zero.mp g] at n
   · have i : 0 < ‖T‖ := L9 (Ko T) (O6 g)
     have l : (⟪T a, T (T a)⟫_ℂ).re ≤ ‖T‖ * ‖T a‖ ^ 2 := by
      calc (⟪T a, T (T a)⟫_ℂ).re
          ≤ ‖⟪T a, T (T a)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖T a‖ * ‖T (T a)‖ := norm_inner_le_norm _ _
        _ ≤ ‖T a‖ * (‖T‖ * ‖T a‖) := mul_le_mul_of_nonneg_left (T.le_opNorm (T a)) (Ko _)
        _ = ‖T‖ * ‖T a‖ ^ 2 := by ring
     have d := o (1 / ‖T‖); rw [e] at d
     have m : (1 / ‖T‖) ^ 2 * (⟪T a, T (T a)⟫_ℂ).re ≤ (1 / ‖T‖) * ‖T a‖ ^ 2 := by
      calc (1 / ‖T‖) ^ 2 * (⟪T a, T (T a)⟫_ℂ).re
          ≤ (1 / ‖T‖) ^ 2 * (‖T‖ * ‖T a‖ ^ 2) := mul_le_mul_of_nonneg_left l (Qi _)
        _ = (1 / ‖T‖) * ‖T a‖ ^ 2 := by field_simp
     have f : 0 ≤ (⟪a, T a⟫_ℂ).re - (1 / ‖T‖) * ‖T a‖ ^ 2 := by
      have h1 := add_le_add_right m ((⟪a, T a⟫_ℂ).re - 2 * (1 / ‖T‖) * ‖T a‖ ^ 2)
      have h2 : (⟪a, T a⟫_ℂ).re - 2 * (1 / ‖T‖) * ‖T a‖ ^ 2 + 1 / ‖T‖ * ‖T a‖ ^ 2 =
       (⟪a, T a⟫_ℂ).re - (1 / ‖T‖) * ‖T a‖ ^ 2 := by ring
      exact d.trans (h1.trans_eq h2)
     have j := mul_le_mul_of_nonneg_left f i.le
     have h : ‖T‖ * ((⟪a, T a⟫_ℂ).re - (1 / ‖T‖) * ‖T a‖ ^ 2) =
      ‖T‖ * (⟪a, T a⟫_ℂ).re - ‖T a‖ ^ 2 := by field_simp
     rw [Js, h] at j; exact sub_nonneg.mp j
private lemma cw {H : Type u} [NACG H] [IPS H] [CSp H] {a : Op H} (k : a.IsPositive)
 {C : ℝ} (t : 0 ≤ C) (m : ∀ b : H, (⟪b, a b⟫_ℂ).re ≤ C * ‖b‖ ^ 2) : ‖a‖ ≤ C := by
 refine Jl a t (fun b => ?_)
 by_cases n : ‖a b‖ = 0
 · rw [n]; positivity
 · have g : 0 < ‖a b‖ := L9 (Ko _) (O6 n)
   by_cases f : ‖b‖ = 0
   · simp [norm_eq_zero.mp f] at n
   · have d : 0 < ‖b‖ := L9 (Ko _) (O6 f); let u : H := ((‖b‖⁻¹ : ℝ) : ℂ) • b
     let v : H := ((‖a b‖⁻¹ : ℝ) : ℂ) • a b
     have s : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ d.ne']
     have w : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ g.ne']
     have h : (⟪v, a u⟫_ℂ).re = (⟪u, a v⟫_ℂ).re := by
      have : ⟪v, a u⟫_ℂ = cj ⟪u, a v⟫_ℂ := by
       rw [inner_conj_symm, aK k.isSelfAdjoint v u]
      rw [this, conj_re]
     have o : 4 * (⟪u, a v⟫_ℂ).re = (⟪u + v, a (u + v)⟫_ℂ).re - (⟪u - v, a (u - v)⟫_ℂ).re := by
      simp only [Ky, map_sub, Kg, Kf, Ki, Kh, add_re, sub_re, h]; ring
     have p : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      have r := parallelogram_law_with_norm ℂ u v; rw [s, w] at r; linear_combination r
     have i : 4 * (⟪u, a v⟫_ℂ).re ≤ 4 * C := by
      have h1 := m (u + v); have h2 := ak k (u - v)
      have h3 : ‖u + v‖ ^ 2 ≤ 4 := p ▸ le_add_of_nonneg_right (Qi ‖u - v‖)
      rw [o]; exact (sub_le_self _ h2).trans
       (h1.trans ((mul_le_mul_of_nonneg_left h3 t).trans_eq (Jq C 4)))
     have e : (⟪u, a v⟫_ℂ).re = ‖a b‖ / ‖b‖ := by
      have c : ⟪a b, a b⟫_ℂ = (‖a b‖ ^ 2 : ℝ) := by
       rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have l : ⟪b, a (a b)⟫_ℂ = ((‖a b‖ ^ 2 : ℝ) : ℂ) := by
       rw [← aK k.isSelfAdjoint b (a b), c]
      simp only [u, v, Ke, Ow]; rw [Kx, Kd, l]
      have q : (((‖b‖⁻¹ : ℝ) : ℂ) * (((‖a b‖⁻¹ : ℝ) : ℂ) * ((‖a b‖ ^ 2 : ℝ) : ℂ))).re = ‖b‖⁻¹ *
       (‖a b‖⁻¹ * ‖a b‖ ^ 2) := by norm_cast
      rw [q]
      field_simp
     rw [e] at i; have j : ‖a b‖ / ‖b‖ ≤ C := le_of_mul_le_mul_left i (by norm_num)
     exact (div_le_iff₀ d).mp j
private lemma bk {H : Type u} [NACG H] [IPS H] [CSp H] {a b : Op H} (f : a.IsPositive)
 (d : OpLe a b) : ‖a‖ ≤ ‖b‖ := by
 refine cw f (Ko b) (fun c => ?_)
 have h := ak d c; simp only [sub_apply, Kh, sub_re] at h
 have e : (⟪c, b c⟫_ℂ).re ≤ ‖b‖ * ‖c‖ ^ 2 := by
  calc (⟪c, b c⟫_ℂ).re ≤ ‖⟪c, b c⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖c‖ * ‖b c‖ := norm_inner_le_norm _ _
    _ ≤ ‖c‖ * (‖b‖ * ‖c‖) := mul_le_mul_of_nonneg_left (b.le_opNorm c) (Ko _)
    _ = ‖b‖ * ‖c‖ ^ 2 := by ring
 exact (sub_nonneg.mp h).trans e
private lemma dl {H : Type u} [NACG H] [IPS H] [CSp H] (M : VNA H) (S : Set (Op H)) (u : Op H)
 (U : S.Nonempty) (cb : DirectedOn OpLe S)
 (O : ∀ b ∈ S, b ∈ M ∧ b.IsPositive) (J : ∀ b ∈ S, OpLe b u) :
 ∃ e : Op H, e ∈ M ∧ e.IsPositive ∧ (∀ b ∈ S, OpLe b e) ∧ (∀ c : Op
  H, (∀ b ∈ S, OpLe b c) → OpLe e c) ∧
  (∀ a : H, IsLUB ((fun b => (⟪a, b a⟫_ℂ).re) '' S) (⟪a, e a⟫_ℂ).re) ∧
  (∀ a : H, ∀ ε : ℝ, 0 < ε → ∃ d ∈ S, ∀ b ∈ S, OpLe d b → ‖e a - b a‖ ≤ ε) := by
 have hu : u.IsPositive := by
  rcases U with ⟨b, o⟩; rw [show u = (u - b) + b by abel]
  exact (J b o).add (O b o).2
 have R : ∀ a : H, BddAbove ((fun b => (⟪a, b a⟫_ℂ).re) '' S) := by
  intro a
  refine ⟨(⟪a, u a⟫_ℂ).re, ?_⟩
  rintro _ ⟨b, o, rfl⟩; have h := ak (J b o) a; simp only [sub_apply, Kh, sub_re] at h
  exact Qj.mp h
 let q : H → ℝ := fun a => sSup ((fun b => (⟪a, b a⟫_ℂ).re) '' S)
 have j : ∀ a : H, IsLUB ((fun b => (⟪a, b a⟫_ℂ).re) '' S) (q a) :=
  fun a => isLUB_csSup (U.image _) (R a)
 let k : Op H := U.choose; have l : k ∈ S := U.choose_spec
 let F : Filter (Op H) := ⨅ d : S, Filter.principal {b ∈ S | OpLe (d : Op H) b}
 have am : F.NeBot := by
  have : Nonempty S := ⟨⟨k, l⟩⟩
  refine Filter.iInf_neBot_of_directed' ?_ ?_
  · rintro ⟨r, x⟩ ⟨s, B⟩; rcases cb r x s B with ⟨cf, ab, db, dw⟩
    exact ⟨⟨cf, ab⟩, Filter.principal_mono.mpr (fun b o => ⟨o.1, cU db o.2⟩),
     Filter.principal_mono.mpr (fun b o => ⟨o.1, cU dw o.2⟩)⟩
  · rintro ⟨d, i⟩; exact Filter.principal_neBot_iff.mpr ⟨d, i, dt d⟩
 have p : ∀ d ∈ S, {b ∈ S | OpLe d b} ∈ F :=
  fun d i => Filter.mem_iInf_of_mem ⟨d, i⟩ (Filter.mem_principal_self _)
 have t : ∀ (a : H) (d : Op H), d ∈ S →
  ∀ b ∈ S, OpLe d b → ‖b a - d a‖ ^ 2 ≤ ‖u‖ * (q a - (⟪a, d a⟫_ℂ).re) := by
  intro a d i b o V
  have E : OpLe (b - d) u := by
   rw [OpLe, show u - (b - d) = (u - b) + d by abel]
   exact (J b o).add (O d i).2
  have bi : ‖b - d‖ ≤ ‖u‖ := bk V E
  have an : (⟪a, (b - d) a⟫_ℂ).re ≤ q a - (⟪a, d a⟫_ℂ).re := by
   have c2 : (⟪a, b a⟫_ℂ).re ≤ q a := (j a).1 ⟨b, o, rfl⟩; simp only [sub_apply, Kh, sub_re]
   exact sub_le_sub_right c2 _
  calc ‖b a - d a‖ ^ 2 = ‖(b - d) a‖ ^ 2 := by rw [sub_apply]
    _ ≤ ‖b - d‖ * (⟪a, (b - d) a⟫_ℂ).re := bG V a
    _ ≤ ‖u‖ * (q a - (⟪a, d a⟫_ℂ).re) := mul_le_mul bi an (ak V a) (Ko u)
 have D : ∀ a : H, ∃ w : H, Tendsto (fun b : Op H => b a) F (nhds w) := by
  intro a
  refine cauchy_map_iff_exists_tendsto.mp ?_
  rw [Metric.cauchy_iff]
  refine ⟨am.map _, fun ε K => ?_⟩
  have as : 0 < (ε / 2) ^ 2 / (‖u‖ + 1) := Qk (sq_pos_of_pos (half_pos K)) (by positivity)
  rcases (lt_isLUB_iff (j a)).mp (sub_lt_self (q a) as) with ⟨_, ⟨d, i, rfl⟩, hlt⟩
  refine ⟨(fun b : Op H => b a) '' {b ∈ S | OpLe d b}, Filter.image_mem_map (p d i), ?_⟩
  rintro _ ⟨r, ⟨x, cs⟩, rfl⟩ _ ⟨s, ⟨B, dy⟩, rfl⟩
  have W : ∀ b ∈ S, OpLe d b → ‖b a - d a‖ < ε / 2 := by
   intro b o Y; have h1 := t a d i b o Y
   have Z : 0 ≤ q a - (⟪a, d a⟫_ℂ).re := Qj.mpr ((j a).1 ⟨d, i, rfl⟩)
   have h2 : ‖b a - d a‖ ^ 2 < (ε / 2) ^ 2 := by
    calc ‖b a - d a‖ ^ 2 ≤ ‖u‖ * (q a - (⟪a, d a⟫_ℂ).re) := h1
      _ ≤ (‖u‖ + 1) * (q a - (⟪a, d a⟫_ℂ).re) := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) Z
      _ < (‖u‖ + 1) * ((ε / 2) ^ 2 / (‖u‖ + 1)) := mul_lt_mul_of_pos_left (sub_lt_comm.mp hlt)
          (by positivity)
      _ = (ε / 2) ^ 2 := Qg _ (by positivity)
   exact lt_of_pow_lt_pow_left₀ 2 (half_pos K).le h2
  calc dist (r a) (s a) = ‖(r a - d a) - (s a - d a)‖ := by
        rw [dist_eq_norm]; congr 1; abel
    _ ≤ ‖r a - d a‖ + ‖s a - d a‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (W r x cs) (W s B dy)
    _ = ε := add_halves ε
 choose f hf using D
 have X : IsLinearMap ℂ f :=
  { map_add := fun C L => tendsto_nhds_unique (by simpa using (hf (C + L)))
     ((hf C).add (hf L))
    map_smul := fun c a => tendsto_nhds_unique (by simpa using (hf (c • a))) ((hf a).const_smul c) }
 have P : ∀ a : H, ‖f a‖ ≤ ‖u‖ * ‖a‖ := by
  intro a
  refine le_of_tendsto (hf a).norm ?_
  filter_upwards [p k l] with b o
  calc ‖b a‖ ≤ ‖b‖ * ‖a‖ := b.le_opNorm a
    _ ≤ ‖u‖ * ‖a‖ := mul_le_mul_of_nonneg_right (bk (O b o.1).2 (J b o.1)) (Ko a)
 let e : Op H :=
  LinearMap.mkContinuous { toFun := f, map_add' := X.map_add, map_smul' := X.map_smul } ‖u‖ P
 have m : ∀ a : H, Tendsto (fun b : Op H => b a) F (nhds (e a)) := hf
 have n : IsSelfAdjoint e := by
  rw [IsSelfAdjoint, ar]
  refine Qe (fun a => ext_inner_right ℂ (fun w => ?_))
  rw [Jk]
  have h1 : Tendsto (fun b : Op H => ⟪b a, w⟫_ℂ) F (nhds ⟪e a, w⟫_ℂ) := Tendsto.inner (m a)
   tendsto_const_nhds
  have h2 : Tendsto (fun b : Op H => ⟪a, b w⟫_ℂ) F (nhds ⟪a, e w⟫_ℂ) := Tendsto.inner
   tendsto_const_nhds (m w)
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  filter_upwards [p k l] with b o
  exact aK (O b o.1).2.isSelfAdjoint a w
 have g : ∀ a : H, (⟪a, e a⟫_ℂ).re = q a := by
  intro a
  have ht : Tendsto (fun b : Op H => (⟪a, b a⟫_ℂ).re) F (nhds (⟪a, e a⟫_ℂ).re) :=
   Complex.continuous_re.continuousAt.tendsto.comp (Tendsto.inner tendsto_const_nhds (m a))
  refine L8 ?_ ?_
  · refine le_of_tendsto ht ?_
    filter_upwards [p k l] with b o
    exact (j a).1 ⟨b, o.1, rfl⟩
  · refine (j a).2 ?_
    rintro _ ⟨d, i, rfl⟩
    refine ge_of_tendsto ht ?_
    filter_upwards [p d i] with b o
    have h := ak o.2 a; simp only [sub_apply, Kh, sub_re] at h; exact Qj.mp h
 have y : e ∈ M := by
  rw [← M.commutant_commutant, Jg]; intro z hz; ext a
  have h1 : Tendsto (fun b : Op H => z (b a)) F (nhds (z (e a))) :=
   (z.continuous.tendsto (e a)).comp (m a)
  have h2 : Tendsto (fun b : Op H => b (z a)) F (nhds (e (z a))) := m (z a)
  have da : z (e a) = e (z a) := by
   refine tendsto_nhds_unique h1 (h2.congr' ?_)
   filter_upwards [p k l] with b o
   have dv := (Jg.mp hz) b (O b o.1).1; exact Je (fun T : Op H => T a) dv
  exact da
 have A : e.IsPositive := by
  refine a0 n (fun a => ?_)
  rw [g a]; exact Ql (ak (O k l).2 a) ((j a).1 ⟨k, l, rfl⟩)
 refine ⟨e, y, A, ?_, ?_, ?_, ?_⟩
 · intro d i
   refine a0 (n.sub (O d i).2.isSelfAdjoint) (fun a => ?_)
   simp only [sub_apply, Kh, sub_re]
   rw [g a]; exact Qj.mpr ((j a).1 ⟨d, i, rfl⟩)
 · intro c hc
   have be : IsSelfAdjoint c := by
    have o := l; rw [show c = (c - k) + k by abel]
    exact (hc k o).isSelfAdjoint.add (O k o).2.isSelfAdjoint
   refine a0 (be.sub n) (fun a => ?_)
   simp only [sub_apply, Kh, sub_re]; rw [g a]
   have V : q a ≤ (⟪a, c a⟫_ℂ).re := by
    refine (j a).2 ?_
    rintro _ ⟨b, o, rfl⟩; have h := ak (hc b o) a; simp only [sub_apply, Kh, sub_re] at h
    exact Qj.mp h
   exact sub_nonneg.mpr V
 · intro a; rw [g a]; exact j a
 · intro a ε K; have as : 0 < ε ^ 2 / (‖u‖ + 1) := Qk (sq_pos_of_pos K) (by positivity)
   rcases (lt_isLUB_iff (j a)).mp (sub_lt_self (q a) as) with ⟨_, ⟨d, i, rfl⟩, hlt⟩
   refine ⟨d, i, fun b o Y => ?_⟩
   have G : OpLe b e := by
    refine a0 (n.sub (O b o).2.isSelfAdjoint) (fun w => ?_)
    simp only [sub_apply, Kh, sub_re, g w]; exact Qj.mpr ((j w).1 ⟨b, o, rfl⟩)
   have Q : OpLe (e - b) u := by
    have N : OpLe e u := by
     refine a0 (hu.isSelfAdjoint.sub n) (fun w => ?_)
     simp only [sub_apply, Kh, sub_re, g w]
     have : q w ≤ (⟪w, u w⟫_ℂ).re := (j w).2 (by
      rintro _ ⟨b', cl, rfl⟩; have h := ak (J b' cl) w
      simp only [sub_apply, Kh, sub_re] at h; exact Qj.mp h)
     exact sub_nonneg.mpr this
    rw [OpLe, show u - (e - b) = (u - e) + b by abel]
    exact N.add (O b o).2
   have an : (⟪a, (e - b) a⟫_ℂ).re ≤ q a - (⟪a, d a⟫_ℂ).re := by
    have h := ak Y a; simp only [sub_apply, Kh, sub_re] at h ⊢
    rw [g a]; exact sub_le_sub_left (sub_nonneg.mp h) _
   have dx : ‖e a - b a‖ ^ 2 ≤ ε ^ 2 := by
    calc ‖e a - b a‖ ^ 2 = ‖(e - b) a‖ ^ 2 := by rw [sub_apply]
      _ ≤ ‖e - b‖ * (⟪a, (e - b) a⟫_ℂ).re := bG G a
      _ ≤ ‖u‖ * (q a - (⟪a, d a⟫_ℂ).re) := mul_le_mul (bk G Q) an (ak G a) (Ko u)
      _ ≤ (‖u‖ + 1) * (ε ^ 2 / (‖u‖ + 1)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) (sub_lt_comm.mp hlt).le
            (Qj.mpr ((j a).1 ⟨d, i, rfl⟩)) (by positivity)
      _ = ε ^ 2 := Qg _ (by positivity)
   exact le_of_pow_le_pow_left₀ (by norm_num) K.le dx
private lemma cfcComm {H : Type u} [NACG H] [IPS H] [CSp H] {T z : Op H}
 (hT : IsSelfAdjoint T) (hz : z * T = T * z) (f : ℝ → ℝ) (hf : Continuous f) :
 z * cfc f T = cfc f T * z := by
 have h1 : Commute T z := hz.symm
 have hhom : ∀ g : C(spectrum ℝ T, ℝ), Commute (cfcHom hT g) z := fun g => by
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
   have hc : cfcHom hT (ContinuousMap.const _ r) = algebraMap ℝ (Op H) r :=
    AlgHomClass.commutes (cfcHom hT) r
   rw [hc]; exact Algebra.commute_algebraMap_left r z
  | id => rwa [cfcHom_id hT]
  | star_id => rw [map_star, cfcHom_id hT, hT.star_eq]; exact h1
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | frequently a ha =>
   exact (Ng (Nf.mul Nd) (Nd.mul Nf)).closure_subset
    (mem_closure_of_frequently_of_tendsto ha ((cfcHom_continuous hT).tendsto a))
 rw [cfc_apply f T hT hf.continuousOn]; exact (hhom ⟨_, hf.continuousOn.domRestrict⟩).symm.eq
private lemma ci {H : Type u} [NACG H] [IPS H] [CSp H] (M : VNA H) {T : Op H} (dN : T ∈ M)
 (hT : T.IsPositive) :
 ∃ R : Op H, R ∈ M ∧ R.IsPositive ∧ R * R = T ∧ ∀ z : Op H, z * T = T * z → z * R = R * z := by
 have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
 have hsp : ∀ c ∈ spectrum ℝ T, 0 ≤ c := fun c hc => by
  by_contra hlt; have hpos : 0 < -c := neg_pos.mpr (lt_of_not_ge hlt); refine hc ?_
  rw [spectrum.mem_resolventSet_iff, IsUnit.sub_iff, sub_eq_add_neg, ← map_neg]
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
   (c := ⟨-c, hpos.le⟩) hpos fun x => ?_
  have hre : ‖x‖ ^ 2 * (-c) = (⟪(algebraMap ℝ (Op H) (-c)) x, x⟫_ℂ).re := by
   rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ (-c) (1 : Op H), smul_apply,
    one_apply_eq_self, Ke, RCLike.algebraMap_eq_ofReal, Qd, conj_ofReal, re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, Qd]
   simp only [sq, mul_re, ofReal_re, ofReal_im, Js, Np]; exact Jq _ _
  have h0 : 0 ≤ (⟪T x, x⟫_ℂ).re := hT.re_inner_nonneg_left x
  refine hre.trans_le ((le_add_of_nonneg_left h0).trans ?_)
  rw [← add_re, ← Kg, ← add_apply]; exact Complex.re_le_norm _
 let q : ℝ → ℝ := fun x => Real.sqrt (Real.sqrt x)
 have hqc : Continuous q := Real.continuous_sqrt.comp Real.continuous_sqrt
 let R : Op H := cfc Real.sqrt T; let S : Op H := cfc q T
 have hSS : S * S = R :=
  (cfc_mul q q T hqc.continuousOn hqc.continuousOn).symm.trans
   (cfc_congr (f := fun x => q x * q x) (g := Real.sqrt) fun x _ =>
    Real.mul_self_sqrt (Real.sqrt_nonneg x))
 have hRP : R.IsPositive := by
  have hSsa : IsSelfAdjoint S := cfc_predicate q T
  rw [show R = S.adjoint.comp S by rw [← hSS]; exact Je (· * S) hSsa.star_eq.symm]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self S
 have hRR : R * R = T :=
  (cfc_mul Real.sqrt Real.sqrt T Real.continuous_sqrt.continuousOn
   Real.continuous_sqrt.continuousOn).symm.trans
   ((cfc_congr fun x hx => Real.mul_self_sqrt (hsp x hx)).trans (cfc_id' ℝ T hsa))
 have hc : ∀ z : Op H, z * T = T * z → z * R = R * z := fun z hz =>
  cfcComm hsa hz Real.sqrt Real.continuous_sqrt
 refine ⟨R, ?_, hRP, hRR, hc⟩
 rw [← M.commutant_commutant, Jg]; exact fun z hz => hc z (Jg.mp hz T dN).symm
private lemma extIso {H : Type u} [NACG H] [IPS H] [CSp H] {ι : Type u} [AddCommGroup ι]
 [Module ℂ ι] (e f : ι →ₗ[ℂ] H) (hfn : ∀ x, ‖f x‖ = ‖e x‖) :
 ∃ u₀ : (LinearMap.range e).topologicalClosure →L[ℂ] H,
  (∀ x, u₀ ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ = f x) ∧ ‖u₀‖ ≤ 1 := by
 have hge : ∀ {a b : ι}, e a = e b → f a = f b := fun hab =>
  Na.mp <| norm_eq_zero.mp <| by rw [← map_sub, hfn, map_sub, hab, sub_self, norm_zero]
 obtain ⟨g, hgx⟩ : ∃ g : LinearMap.range e → H, ∀ x, g ⟨e x, x, rfl⟩ = f x :=
  ⟨fun v => f (LinearMap.mem_range.mp v.2).choose, fun x =>
   hge (LinearMap.mem_range.mp (⟨x, rfl⟩ : e x ∈ LinearMap.range e)).choose_spec⟩
 have hgi : Isometry g := fun ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ => by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hgx, hgx, ← map_sub, hfn, map_sub]; rfl
 have hii : Isometry (Submodule.inclusion (LinearMap.range e).le_topologicalClosure) :=
  fun _ _ => rfl
 have hd : DenseRange (Submodule.inclusion (LinearMap.range e).le_topologicalClosure) :=
  fun ⟨y, hy⟩ => Metric.mem_closure_iff.mpr fun ε hε => by
   rcases Metric.mem_closure_iff.mp hy ε hε with ⟨_, ⟨x, rfl⟩, hx⟩
   exact ⟨⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩, ⟨⟨e x, x, rfl⟩, rfl⟩, hx⟩
 obtain ⟨fn, huc, hext⟩ : ∃ fn : (LinearMap.range e).topologicalClosure → H, Continuous fn ∧
  ∀ x, fn ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ = f x :=
  let hdi := hii.isUniformInducing.isDenseInducing hd
  ⟨hdi.extend g,
   (uniformContinuous_uniformly_extend hii.isUniformInducing hd hgi.uniformContinuous).continuous,
   fun x => (hdi.extend_eq hgi.continuous ⟨e x, x, rfl⟩).trans (hgx x)⟩
 have hcl1 : ∀ p : (LinearMap.range e).topologicalClosure → Prop, IsClosed {a | p a} →
  (∀ x, p ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩) → ∀ a, p a :=
  fun p hp hx a => Kn (by rintro _ ⟨⟨_, x, rfl⟩, rfl⟩; exact hx x) hp (hd a)
 refine ⟨LinearMap.mkContinuous
  { toFun := fn
    map_add' := fun a b => hcl1 (fun a => fn (a + b) = fn a + fn b)
     (Ng (huc.comp (Nf.add Nd)) (huc.add Nd)) (fun x =>
      hcl1 (fun b => fn (⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ + b) =
       fn ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ + fn b)
       (Ng (huc.comp (Nd.add Nf)) (Nd.add huc)) (fun y => by
        have hxy : (⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ +
         ⟨e y, (LinearMap.range e).le_topologicalClosure ⟨y, rfl⟩⟩ :
         (LinearMap.range e).topologicalClosure) =
         ⟨e (x + y), (LinearMap.range e).le_topologicalClosure ⟨x + y, rfl⟩⟩ :=
         Jf (map_add e x y).symm
        rw [hxy, hext, hext, hext, map_add]) b) a
    map_smul' := fun c a => hcl1 (fun a => fn (c • a) = c • fn a)
     (Ng (huc.comp (continuous_const_smul c)) ((continuous_const_smul c).comp huc)) (fun x => by
      have hcx : (c • ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩ :
       (LinearMap.range e).topologicalClosure) =
       ⟨e (c • x), (LinearMap.range e).le_topologicalClosure ⟨c • x, rfl⟩⟩ :=
       Jf (map_smul e c x).symm
      rw [hcx, hext, hext, map_smul]) a }
  1 (hcl1 (fun a => ‖fn a‖ ≤ 1 * ‖a‖) (isClosed_le huc.norm (Nd.mul continuous_norm)) fun x => by
   rw [Jn, hext, hfn]; rfl),
  hext, LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
private lemma cL {H : Type u} [NACG H] [IPS H] [CSp H] (M : VNA H) {b : Op H} (hb : b ∈ M) :
 ∃ u r : Op H, u ∈ M ∧ r ∈ M ∧ r.IsPositive ∧ ‖u‖ ≤ 1 ∧ r * r = star b * b ∧ b = u * r ∧
  star u * b = r := by
 rcases ci M (K5 (K8 hb) hb) (ContinuousLinearMap.isPositive_adjoint_comp_self b) with
  ⟨r, hrM, hrP, hrr, hrc⟩
 have hrsa : star r = r := hrP.isSelfAdjoint.star_eq
 have hnorm : ∀ x : H, ‖b.toLinearMap x‖ = ‖r.toLinearMap x‖ := fun x => by
  have hi : ⟪b x, b x⟫_ℂ = ⟪r x, r x⟫_ℂ :=
   (Jj b x (b x)).symm.trans <| (Je (⟪x, ·⟫_ℂ) (Je (· x) hrr.symm)).trans <| by
    have h := Jj r x (r x); change ⟪x, (star r) (r x)⟫_ℂ = _ at h; rwa [hrsa] at h
  exact (sq_eq_sq₀ (Ko (b x)) (Ko (r x))).mp <| by
   simpa only [inner_self_eq_norm_sq_to_K, Qd, sq, mul_re, ofReal_re, ofReal_im, Js, Np] using
    Je Complex.re hi
 let R₀ := LinearMap.range r.toLinearMap; let K := R₀.topologicalClosure
 have : CSp K := R₀.isClosed_topologicalClosure.completeSpace_coe
 rcases extIso r.toLinearMap b.toLinearMap hnorm with ⟨u₀, hu₀, hu₀n⟩
 let u : Op H := u₀.comp K.orthogonalProjectionOnto
 have hur : ∀ x : H, u (r x) = b x := fun x =>
  (Je u₀ (K.orthogonalProjectionOnto_mem_subspace_eq_self
   ⟨r x, R₀.le_topologicalClosure ⟨x, rfl⟩⟩)).trans (hu₀ x)
 have huo : ∀ w ∈ Kᗮ, u w = 0 := fun w hw => by
  change u₀ (K.orthogonalProjectionOnto w) = 0
  rw [K.orthogonalProjectionOnto_apply_of_mem_orthogonal hw, map_zero]
 have hun : ‖u‖ ≤ 1 := Jl _ zero_le_one fun x => by
  rw [Jn]
  have hp : ‖K.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
   let v := K.orthogonalProjectionOnto x
   have ho : ⟪(v : H), x - (v : H)⟫_ℂ = 0 :=
    (J2 K _).mp (K.sub_starProjection_mem_orthogonal x) v.1 v.2
   have hsq : ‖(v : H) + (x - (v : H))‖ ^ 2 = ‖(v : H)‖ ^ 2 + ‖x - (v : H)‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (v : H) (x - (v : H)); rw [ho, map_zero] at h
    exact h.trans (by ring)
   rw [add_sub_cancel] at hsq
   exact le_of_sq_le_sq (hsq ▸ le_add_of_nonneg_right (Qi _)) (Ko x)
  exact (u₀.le_opNorm _).trans
   (((mul_le_mul_of_nonneg_right hu₀n (Ko _)).trans_eq (Jn _)).trans hp)
 have hub : star u * b = r := Qe fun x => ext_inner_right ℂ fun y => by
  have hK : ∀ v : K, ⟪(star u * b) x, (v : H)⟫_ℂ = ⟪r x, (v : H)⟫_ℂ := fun ⟨v, hv⟩ =>
   Kn (by
    rintro _ ⟨w, rfl⟩; change ⟪u.adjoint (b x), r w⟫_ℂ = ⟪r x, r w⟫_ℂ; rw [Jk, hur]
    refine (Jj b x (b w)).symm.trans <| (Je (⟪x, ·⟫_ℂ) (Je (· w) hrr.symm)).trans ?_
    have h := Jj r x (r w); change ⟪x, (star r) (r w)⟫_ℂ = _ at h; rwa [hrsa] at h)
    (Ng (Nd.inner Nf) (Nd.inner Nf)) hv
  let v : K := K.orthogonalProjectionOnto y
  have hm : y - (v : H) ∈ Kᗮ := K.sub_starProjection_mem_orthogonal y
  have h1 : ⟪(star u * b) x, y - (v : H)⟫_ℂ = 0 := by
   change ⟪u.adjoint (b x), y - (v : H)⟫_ℂ = 0; rw [Jk, huo _ hm, inner_zero_right]
  have h2 : ⟪r x, y - (v : H)⟫_ℂ = 0 :=
   (J2 K _).mp hm (r x) (R₀.le_topologicalClosure ⟨x, rfl⟩)
  rw [show y = (v : H) + (y - (v : H)) from (add_sub_cancel _ _).symm, Kf, Kf, hK v, h1, h2]
 have huM : u ∈ M := by
  rw [← M.commutant_commutant, Jg]; intro z hz
  have hcomm : ∀ w ∈ M.commutant, w * r = r * w := fun w hw => hrc w (by
   change w * (star b * b) = star b * b * w
   rw [← Ja, ← Jg.mp hw _ (K8 hb), Ja, ← Jg.mp hw _ hb, Ja])
  have hzr := hcomm z hz; have hszr := hcomm (star z) (K8 hz)
  have hK : ∀ v : K, u (z (v : H)) = z (u (v : H)) := fun ⟨v, hv⟩ =>
   Kn (by
    rintro _ ⟨x, rfl⟩; change u ((z * r) x) = z (u (r x)); rw [hzr]
    change u (r (z x)) = z (u (r x)); rw [hur, hur]; exact Je (· x) (Jg.mp hz b hb))
    (Ng (u.continuous.comp z.continuous) (z.continuous.comp u.continuous)) hv
  have hO : ∀ w ∈ Kᗮ, z w ∈ Kᗮ := fun w hw t ht =>
   Kn (by
    rintro _ ⟨x, rfl⟩; change ⟪r x, z w⟫_ℂ = 0; rw [← Jk z (r x) w]
    change ⟪(star z * r) x, w⟫_ℂ = 0; rw [hszr]
    exact (J2 K w).mp hw _ (R₀.le_topologicalClosure ⟨_, rfl⟩))
    (Ng (Nf.inner Nd) Nd) ht
  refine Qe fun x => ?_
  let v : K := K.orthogonalProjectionOnto x
  have hm : x - (v : H) ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  symm; change u (z x) = z (u x)
  rw [show x = (v : H) + (x - (v : H)) from (add_sub_cancel _ _).symm,
   Ky, Ky, Ky, Ky, hK v, huo _ hm, map_zero, huo _ (hO _ hm)]
 exact ⟨u, r, huM, hrM, hrP, hun, hrr, Qe fun x => (hur x).symm, hub⟩
private lemma bj {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) {a : Op H}
 (i : a ∈ M) (j : a D.omega = 0) : a = 0 := by
 have c : ∀ b ∈ M, a (b D.omega) = 0 := by
  intro b e; have k := D.conjOp_commute (star b) (K8 e) a i D.omega
  have h : D.conjOp ((star b) (D.conjOp D.omega)) = b D.omega := by
   have g : D.conjOp D.omega = D.omega := by
    have := D.conjOp_orbit 1 (M.one_mem')
    simpa using this
   rw [g, D.conjOp_orbit (star b) (K8 e), K0]
  have d : D.conjOp ((star b) (D.conjOp (a D.omega))) = a (b D.omega) := by
   rw [← h]; exact k
  rw [← d, j, Nv, Nv, Nv]
 refine Qe (fun ξ => ?_)
 have f : IsClosed {w : H | a w = 0} := Ng a.continuous Nd
 refine Kn ?_ f (by rw [D.dense_orbit.closure_eq]; trivial)
 rintro _ ⟨⟨b, e⟩, rfl⟩; exact c b e
private lemma bX {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) : D.conjOp D.omega =
 D.omega := by
 have h := D.conjOp_orbit 1 (M.one_mem'); simpa using h
private lemma a7 {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) :
 IsFaithfulNormalTracialState M D.trace := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · change ⟪D.omega, D.omega⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, D.norm_omega]; norm_num
 · intro a _ b _; simp [StandardTracialData.trace, add_apply, inner_add_right]
 · intro c a _; simp [StandardTracialData.trace, smul_apply, inner_smul_right]
 · exact D.trace_mul_comm
 · intro a _
   have h : D.trace (star a * a) = ((‖a D.omega‖ : ℂ) ^ 2) := by
    change ⟪D.omega, (star a) (a D.omega)⟫_ℂ = _; rw [ar, Jj, inner_self_eq_norm_sq_to_K]; simp
   rw [h]; constructor
   · have : ((‖a D.omega‖ : ℂ) ^ 2).re = ‖a D.omega‖ ^ 2 := by simp [sq]
     rw [this]; exact Qi _
   · simp [sq]
 · intro a p q
   have h : ⟪a D.omega, a D.omega⟫_ℂ = 0 := by
    rw [← Jj, ← ar]; exact q
   exact bj D p ((inner_self_eq_zero (𝕜 := ℂ)).mp h)
 · intro S a n k o r _ j l; rcases dl M S a n k o j with ⟨i, g, _, f, e, d, _⟩
   have m : a = i := di (l i g f) (e a j); rw [m]; exact d D.omega
private noncomputable def bE {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M)
 (b : Op H) : Op H :=
 LinearMap.mkContinuous
  { toFun := fun a => D.conjOp (b (D.conjOp a))
    map_add' := fun a η => by simp
    map_smul' := fun c a => by simp [map_smulₛₗ] }
  ‖b‖ (fun a => by
   change ‖D.conjOp (b (D.conjOp a))‖ ≤ ‖b‖ * ‖a‖; rw [LinearIsometry.norm_map]
   calc ‖b (D.conjOp a)‖ ≤ ‖b‖ * ‖D.conjOp a‖ := b.le_opNorm _
     _ = ‖b‖ * ‖a‖ := by rw [LinearIsometry.norm_map])
private lemma cy {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) {b : Op H}
 (c : b ∈ M) :
 bE D b ∈ M.commutant := by
 rw [Jg]; intro a d; ext ξ; exact (D.conjOp_commute b c a d ξ).symm
private lemma cW {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) {b : Op H}
 (a : b ∈ M) :
 bE D b D.omega = (star b) D.omega := by
 change D.conjOp (b (D.conjOp D.omega)) = (star b) D.omega; rw [bX D, D.conjOp_orbit b a]
private lemma cR {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) (P : VNA H)
 (K : P ≤ M) :
 IsClosed {C : H | ∃ a ∈ P, ‖a‖ ≤ 1 ∧ a D.omega = C} := by
 rw [← isSeqClosed_iff_isClosed]; intro seq C A s; choose as q h j using A
 have o : ∀ (k : ℕ), ∀ b ∈ M, as k (b D.omega) = bE D (star b) (seq k) := by
  intro k b x
  have w := (Jg.mp (cy D (K8 x))) (as k) (K (q k)); have t := Je (fun L : Op H => L D.omega) w
  change as k (bE D (star b) D.omega) = bE D (star b) (as k D.omega) at t
  rw [cW D (K8 x), K0, j k] at t; exact t
 have g : ∀ b ∈ M, Tendsto (fun k => as k (b D.omega)) Filter.atTop (nhds (bE D (star b) C)) := by
  intro b x; simp_rw [o _ b x]; exact ((bE D (star b)).continuous.tendsto C).comp s
 have e : ∀ d : H, ∃ ζ : H, Tendsto (fun k => as k d) Filter.atTop (nhds ζ) := by
  intro d
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]; intro ε W
  rcases Metric.mem_closure_iff.mp (by
   rw [D.dense_orbit.closure_eq]; trivial :
   d ∈ closure (Set.range (fun b : M => (b : Op H) D.omega)))
   (ε / 3) (by positivity) with ⟨_, ⟨⟨b, x⟩, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist
  rcases Metric.cauchySeq_iff.mp (g b x).cauchySeq (ε / 3) (by positivity) with ⟨N, R⟩
  refine ⟨N, fun m Q n T => ?_⟩
  have O : ‖as m (d - b D.omega)‖ ≤ ‖d - b D.omega‖ := by
   calc ‖as m (d - b D.omega)‖ ≤ ‖as m‖ * ‖d - b D.omega‖ := (as m).le_opNorm _
     _ ≤ 1 * ‖d - b D.omega‖ := mul_le_mul_of_nonneg_right (h m) (Ko _)
     _ = ‖d - b D.omega‖ := Jn _
  have E : ‖as n (d - b D.omega)‖ ≤ ‖d - b D.omega‖ := by
   calc ‖as n (d - b D.omega)‖ ≤ ‖as n‖ * ‖d - b D.omega‖ := (as n).le_opNorm _
     _ ≤ 1 * ‖d - b D.omega‖ := mul_le_mul_of_nonneg_right (h n) (Ko _)
     _ = ‖d - b D.omega‖ := Jn _
  have F := R m Q n T; rw [dist_eq_norm] at F ⊢
  calc ‖as m d - as n d‖
      = ‖as m (d - b D.omega) + (as m (b D.omega) - as n (b D.omega)) - as n (d - b D.omega)‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ ‖as m (d - b D.omega) + (as m (b D.omega) - as n (b D.omega))‖ +
          ‖as n (d - b D.omega)‖ := norm_sub_le _ _
    _ ≤ ‖as m (d - b D.omega)‖ + ‖as m (b D.omega) - as n (b D.omega)‖ +
          ‖as n (d - b D.omega)‖ := by
        exact add_le_add_left (norm_add_le (as m (d - b D.omega))
          (as m (b D.omega) - as n (b D.omega))) _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (O.trans_lt hdist) F) (E.trans_lt hdist)
    _ = ε := by ring
 choose f p using e
 have r : IsLinearMap ℂ f :=
  { map_add := fun i l => tendsto_nhds_unique (by simpa using p (i + l))
     ((p i).add (p l))
    map_smul := fun c d => tendsto_nhds_unique (by simpa using p (c • d)) ((p d).const_smul c) }
 have B : ∀ d : H, ‖f d‖ ≤ 1 * ‖d‖ := fun d =>
  le_of_tendsto (p d).norm (Filter.Eventually.of_forall (fun k =>
   Ql ((as k).le_opNorm d) (mul_le_mul_of_nonneg_right (h k) (Ko d))))
 let a : Op H :=
  LinearMap.mkContinuous { toFun := f, map_add' := r.map_add, map_smul' := r.map_smul } 1 B
 have G : a ∈ P := by
  rw [← P.commutant_commutant, Jg]; intro z S; ext d
  have U : Tendsto (fun k => z (as k d)) Filter.atTop (nhds (z (a d))) :=
   (z.continuous.tendsto (a d)).comp (p d)
  have V : Tendsto (fun k => as k (z d)) Filter.atTop (nhds (a (z d))) := p (z d)
  refine tendsto_nhds_unique U (V.congr (fun k => ?_))
  exact Je (fun L : Op H => L d) ((Jg.mp S) (as k) (q k))
 have J : ‖a‖ ≤ 1 := Jl a zero_le_one B
 have y : a D.omega = C := tendsto_nhds_unique (p D.omega) (by simpa only [j] using s)
 exact ⟨a, G, J, y⟩
private lemma dg {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M)
 {x b u r : Op H} (o : x ∈ M) (p : u ∈ M) (q : r ∈ M)
 (a : r.IsPositive) (n : ‖u‖ ≤ 1) (i : b = u * r) :
 ‖⟪b D.omega, x D.omega⟫_ℂ‖ ≤ ‖x‖ * (D.trace r).re := by
 rcases ci M q a with ⟨s, k, c, e, _⟩
 have f : (D.trace r).re = ‖s D.omega‖ ^ 2 := by
  have h : D.trace r = ⟪s D.omega, s D.omega⟫_ℂ := by
   change ⟪D.omega, r D.omega⟫_ℂ = _; rw [← e]; change ⟪D.omega, s (s D.omega)⟫_ℂ = _
   rw [← aK c.isSelfAdjoint]
  rw [h, inner_self_eq_norm_sq_to_K]
  norm_cast
 have d : ⟪b D.omega, x D.omega⟫_ℂ = ⟪(u * s) D.omega, (x * s) D.omega⟫_ℂ := by
  have t : ⟪b D.omega, x D.omega⟫_ℂ = D.trace (star b * x) := by
   change ⟪b D.omega, x D.omega⟫_ℂ = ⟪D.omega, (star b) (x D.omega)⟫_ℂ; rw [ar, Jj]
  have m : star b = s * (s * star u) := by
   rw [i, Jm, a.isSelfAdjoint.star_eq, ← e, Ja]
  have g : s * star u ∈ M := K5 k (K8 p)
  have j : D.trace (s * (s * star u * x)) = D.trace (s * star u * x * s) := D.trace_mul_comm s k
   (s * star u * x) (K5 g o)
  rw [t, m, Ja, j]; change ⟪D.omega, (s * (star u) * (x * s)) D.omega⟫_ℂ = _
  have l : star (u * s) = s * star u := by rw [Jm, c.isSelfAdjoint.star_eq]
  rw [← l]; change ⟪D.omega, (star (u * s)) ((x * s) D.omega)⟫_ℂ = _; rw [ar, Jj]
 rw [d, f]
 calc ‖⟪(u * s) D.omega, (x * s) D.omega⟫_ℂ‖
     ≤ ‖u (s D.omega)‖ * ‖x (s D.omega)‖ := norm_inner_le_norm _ _
   _ ≤ (1 * ‖s D.omega‖) * (‖x‖ * ‖s D.omega‖) :=
       mul_le_mul (Ql (u.le_opNorm _) (mul_le_mul_of_nonneg_right n (Ko _))) (x.le_opNorm _) (Ko _)
         (by positivity)
   _ = ‖x‖ * ‖s D.omega‖ ^ 2 := by ring
private lemma cq {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) (P : VNA H)
 (e : P ≤ M) :
 ∃ E : (Op H) → (Op H), IsTraceConditionalExpectation P M D.trace E ∧ (∀ a ∈
  P, ∀ x ∈ M, ∀ b ∈ P, E (a * x * b) = a * E x * b) := by
 let S : Submodule ℂ H :=
  { carrier := Set.range (fun y : P => (y : Op H) D.omega)
    add_mem' := by
     rintro _ _ ⟨em, rfl⟩ ⟨ec, rfl⟩; exact ⟨em + ec, add_apply _ _ _⟩
    zero_mem' := ⟨0, rfl⟩
    smul_mem' := by
     rintro c _ ⟨y, rfl⟩
     exact ⟨⟨c • (y : Op H), P.toStarSubalgebra.smul_mem y.2 c⟩, smul_apply _ _ _⟩ }
 let K : Submodule ℂ H := S.topologicalClosure
 have _hKc : CSp K := S.isClosed_topologicalClosure.completeSpace_coe
 let eP : Op H := K.starProjection
 let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
 let B : Set H := {ξ : H | ∃ a ∈ P, ‖a‖ ≤ 1 ∧ a D.omega = ξ}
 have dN : B.Nonempty := ⟨0, 0, K4 P, by simp, by simp⟩
 have dK : IsClosed B := cR D P e
 have R : Convex ℝ B := by
  rintro _ ⟨cb, ew, e3, rfl⟩ _ ⟨cs, ev, ex, rfl⟩ V W ht₁ ht₂ hsum
  refine ⟨(V : ℂ) • cb + (W : ℂ) • cs,
   K6 (P.toStarSubalgebra.smul_mem ew _) (P.toStarSubalgebra.smul_mem ev _), ?_, ?_⟩
  · calc ‖(V : ℂ) • cb + (W : ℂ) • cs‖
        ≤ ‖(V : ℂ) • cb‖ + ‖(W : ℂ) • cs‖ := norm_add_le _ _
      _ = V * ‖cb‖ + W * ‖cs‖ := by
          rw [Ni, Ni, norm_real, norm_real, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
      _ ≤ V * 1 + W * 1 := add_le_add (mul_le_mul_of_nonneg_left e3 ht₁)
          (mul_le_mul_of_nonneg_left ex ht₂)
      _ = 1 := by rw [Jo, Jo]; exact hsum
  · simp only [add_apply, smul_apply]; rfl
 have Z : ∀ x ∈ M, ‖x‖ ≤ 1 → eP (x D.omega) ∈ B := by
  intro x g ey; let η : H := eP (x D.omega)
  rcases exists_norm_eq_iInf_of_complete_convex dN dK.isComplete R η with ⟨j, U, ej⟩
  have ed : ∀ w ∈ B, (⟪η - j, w - j⟫_ℂ).re ≤ 0 := by
   have dT := (norm_eq_iInf_iff_real_inner_le_zero R U).mp ej; intro w hw; exact dT w hw
  by_contra ez
  have dD : η - j ≠ 0 := fun h => ez (by
   have he : eP (x D.omega) = j := Na.mp h; rwa [he])
  let k : H := η - j
  have T : k ∈ K := by
   rcases U with ⟨cl, Q, _, rfl⟩
   exact K.sub_mem (K.orthogonalProjectionOnto (x D.omega)).2
    (S.le_topologicalClosure ⟨⟨cl, Q⟩, rfl⟩)
  have el : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (Nh.mpr dD)
  have d5 : ∀ w ∈ B, (⟪k, w⟫_ℂ).re ≤ (⟪k, x D.omega⟫_ℂ).re - ‖k‖ ^ 2 := by
   intro w hw; have hv := ed w hw
   have es : (⟪k, w - j⟫_ℂ).re = (⟪k, w⟫_ℂ).re - (⟪k, η⟫_ℂ).re + ‖k‖ ^ 2 := by
    have X : j = η - k := by simp [k]
    rw [X, show w - (η - k) = (w - η) + k by abel, Kf, Kh,
     add_re, sub_re, inner_self_eq_norm_sq_to_K]
    simp only [Qd, sq, mul_re, ofReal_re, ofReal_im, Js, Np]
   have O : ⟪k, x D.omega⟫_ℂ = ⟪k, η⟫_ℂ := by
    have d3 : x D.omega - η ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (x D.omega)
    have h0 : ⟪k, x D.omega - η⟫_ℂ = 0 := (J2 K _).mp d3 k T; rw [Kh, Na] at h0; exact h0
   rw [O]; rw [es] at hv
   exact le_sub_right_of_add_le (by rwa [sub_add_eq_add_sub, sub_le_iff_le_add, Nm] at hv)
  let δ : ℝ := ‖k‖ ^ 2 / (2 * (‖x‖ + 2)); have dB : 0 < δ := Qk el (by positivity)
  rcases Metric.mem_closure_iff.mp T δ dB with ⟨_, ⟨⟨b, Y⟩, rfl⟩, hdist⟩
  rw [dist_eq_norm] at hdist; rcases cL P Y with ⟨u, r, ee, e5, as, eb, _, ef, da⟩
  have e4 : u D.omega ∈ B := ⟨u, ee, eb, rfl⟩
  have hbu : (⟪b D.omega, u D.omega⟫_ℂ).re = (D.trace r).re := by
   have h : ⟪b D.omega, u D.omega⟫_ℂ = D.trace r := by
    rw [← da]; change ⟪b D.omega, u D.omega⟫_ℂ = ⟪D.omega, (star u) (b D.omega)⟫_ℂ
    rw [ar, Jj, ← inner_conj_symm]; have e0 : (⟪D.omega, r D.omega⟫_ℂ).im = 0 := b4 as D.omega
    have dQ : ⟪u D.omega, b D.omega⟫_ℂ = ⟪D.omega, r D.omega⟫_ℂ := by
     rw [← Jj, ← ar]; exact Je (fun L : Op H => ⟪D.omega, L D.omega⟫_ℂ) da
    rw [dQ, Complex.conj_eq_iff_im.mpr e0]
   rw [h]
  have e1 : (⟪b D.omega, x D.omega⟫_ℂ).re ≤ (D.trace r).re := by
   calc (⟪b D.omega, x D.omega⟫_ℂ).re
       ≤ ‖⟪b D.omega, x D.omega⟫_ℂ‖ := Complex.re_le_norm _
     _ ≤ ‖x‖ * (D.trace r).re := dg D g (e ee) (e e5) as eb ef
     _ ≤ 1 * (D.trace r).re := mul_le_mul_of_nonneg_right ey (ak as D.omega)
     _ = (D.trace r).re := Jn _
  have dU : ‖u D.omega‖ ≤ 1 := by
   calc ‖u D.omega‖ ≤ ‖u‖ * ‖D.omega‖ := u.le_opNorm _
     _ ≤ 1 * 1 := by rw [D.norm_omega]; exact mul_le_mul_of_nonneg_right eb zero_le_one
     _ = 1 := Jn 1
  have dL : ‖x D.omega‖ ≤ ‖x‖ := by
   calc ‖x D.omega‖ ≤ ‖x‖ * ‖D.omega‖ := x.le_opNorm _
     _ = ‖x‖ := by rw [D.norm_omega, Jo]
  have e2 : (⟪b D.omega, u D.omega⟫_ℂ).re - (⟪k, u D.omega⟫_ℂ).re ≤ δ := by
   calc (⟪b D.omega, u D.omega⟫_ℂ).re - (⟪k, u D.omega⟫_ℂ).re
       = (⟪b D.omega - k, u D.omega⟫_ℂ).re := by rw [← sub_re, ← Ki]
     _ ≤ ‖⟪b D.omega - k, u D.omega⟫_ℂ‖ := Complex.re_le_norm _
     _ ≤ ‖b D.omega - k‖ * ‖u D.omega‖ := norm_inner_le_norm _ _
     _ ≤ δ * 1 := by
         rw [norm_sub_rev]
         exact mul_le_mul hdist.le dU (Ko _) dB.le
     _ = δ := Jo δ
  have e8 : (⟪k, x D.omega⟫_ℂ).re - (⟪b D.omega, x D.omega⟫_ℂ).re ≤ δ * ‖x‖ := by
   calc (⟪k, x D.omega⟫_ℂ).re - (⟪b D.omega, x D.omega⟫_ℂ).re
       = (⟪k - b D.omega, x D.omega⟫_ℂ).re := by rw [← sub_re, ← Ki]
     _ ≤ ‖⟪k - b D.omega, x D.omega⟫_ℂ‖ := Complex.re_le_norm _
     _ ≤ ‖k - b D.omega‖ * ‖x D.omega‖ := norm_inner_le_norm _ _
     _ ≤ δ * ‖x‖ := mul_le_mul hdist.le dL (Ko _) dB.le
  have et := d5 (u D.omega) e4
  have eh : δ * (‖x‖ + 1) < ‖k‖ ^ 2 := by
   have : δ * (‖x‖ + 1) < δ * (2 * (‖x‖ + 2)) := mul_lt_mul_of_pos_left (by
     calc ‖x‖ + 1 < ‖x‖ + 2 := add_lt_add_right one_lt_two ‖x‖
      _ ≤ ‖x‖ + 2 + (‖x‖ + 2) := le_add_of_nonneg_right (add_nonneg (Ko x) zero_le_two)
      _ = 2 * (‖x‖ + 2) := (two_mul _).symm) dB
   rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hs : ‖k‖ ^ 2 ≤ δ * (‖x‖ + 1) := by
   have h1 := add_le_add (add_le_add et e2) (add_le_add e1 e8); rw [hbu] at h1
   have h2 := sub_nonneg.mpr h1
   have h3 : δ * (‖x‖ + 1) - ‖k‖ ^ 2 = ((⟪k, x D.omega⟫_ℂ).re - ‖k‖ ^ 2 + δ +
    ((D.trace r).re + δ * ‖x‖)) - ((⟪k, u D.omega⟫_ℂ).re +
    ((D.trace r).re - (⟪k, u D.omega⟫_ℂ).re) + ((⟪b D.omega, x D.omega⟫_ℂ).re +
    ((⟪k, x D.omega⟫_ℂ).re - (⟪b D.omega, x D.omega⟫_ℂ).re))) := by ring
   exact sub_nonneg.mp (h3 ▸ h2)
  exact (lt_self_iff_false _).mp (hs.trans_lt eh)
 have dC : ∀ x : Op H, ∃ a : Op H, a ∈ P ∧ (x ∈ M → a D.omega = eP (x D.omega)) := by
  intro x
  by_cases g : x ∈ M
  · let s : ℝ := ‖x‖ + 1; have hs : 0 < s := by positivity
    let bi : Op H := ((s⁻¹ : ℝ) : ℂ) • x; have d8 : bi ∈ M := M.toStarSubalgebra.smul_mem g _
    have dG : ‖bi‖ ≤ 1 := by
     rw [Ni, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs, Jo]
     exact le_add_of_nonneg_right zero_le_one
    rcases Z bi d8 dG with ⟨cl, Q, _, d2⟩
    refine ⟨(s : ℂ) • cl, P.toStarSubalgebra.smul_mem Q _, fun _ => ?_⟩
    change (s : ℂ) • cl D.omega = eP (x D.omega); rw [d2]; simp only [bi, smul_apply, Kx, Jp]
    have e7 : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast O0 hs.ne'
    rw [e7, K1]
  · exact ⟨0, K4 P, fun h => absurd h g⟩
 choose E m dH using dC
 have d1 : ∀ x ∈ M, ∀ a ∈ P, a D.omega = eP (x D.omega) → E x = a := by
  intro x g a t ha; have d3 : (E x - a) D.omega = 0 := by rw [sub_apply, dH x g, ha, Nn]
  exact Na.mp (bj D (K7 (e (m x)) (e t)) d3)
 have dV : ∀ y ∈ P, E y = y := by
  intro y i
  refine d1 y (e i) y i ?_
  have d4 : y D.omega ∈ K := S.le_topologicalClosure ⟨⟨y, i⟩, rfl⟩; exact (J1.mpr d4).symm
 have q : ∀ x ∈ M, ∀ y ∈ P, D.trace (E x * y) = D.trace (x * y) := by
  intro x g y i
  have dR : D.trace (E x * y) = D.trace (y * E x) := D.trace_mul_comm (E x) (e (m x)) y (e i)
  have dX : D.trace (x * y) = D.trace (y * x) := D.trace_mul_comm x g y (e i); rw [dR, dX]
  have h1 : D.trace (y * E x) = ⟪(star y) D.omega, E x D.omega⟫_ℂ := by
   change ⟪D.omega, y (E x D.omega)⟫_ℂ = ⟪(star y) D.omega, E x D.omega⟫_ℂ; rw [ar, Jk]
  have h2 : D.trace (y * x) = ⟪(star y) D.omega, x D.omega⟫_ℂ := by
   change ⟪D.omega, y (x D.omega)⟫_ℂ = ⟪(star y) D.omega, x D.omega⟫_ℂ; rw [ar, Jk]
  rw [h1, h2, dH x g]
  have d4 : (star y) D.omega ∈ K := S.le_topologicalClosure ⟨⟨star y, K8 i⟩, rfl⟩
  have O := (J2 K _).mp (K.sub_starProjection_mem_orthogonal (x D.omega)) ((star y) D.omega) d4
  rw [Kh, Na] at O; exact O.symm
 have o : ∀ x ∈ M, ∀ a ∈ P, (∀ y ∈ P, D.trace (a * y) = D.trace (x * y)) → E x = a := by
  intro x g a t e6; have hd : E x - a ∈ P := K7 (m x) t; have h0 := e6 (star (E x - a)) (K8 hd)
  have h1 := q x g (star (E x - a)) (K8 hd)
  have eu : D.trace ((E x - a) * star (E x - a)) = 0 := by
   have dI := a7 D; rw [N0]
   have er := dI.2.1 (E x * star (E x - a)) (K5 (e (m x)) (K8 (e hd)))
    (-(a * star (E x - a))) (neg_mem (K5 (e t) (K8 (e hd))))
   have c2 := dI.2.2.1 (-1) (a * star (E x - a)) (K5 (e t) (K8 (e hd)))
   simp only [neg_one_smul, neg_one_mul] at c2; rw [sub_eq_add_neg, er, c2, h0, h1, add_neg_cancel]
  have d9 := (a7 D).2.2.2.2.2.1 (star (E x - a)) (K8 (e hd)) (by rwa [K0])
  exact Na.mp (star_eq_zero.mp d9)
 have G : ∀ a ∈ P, ∀ x ∈ M, ∀ b ∈ P, E (a * x * b) = a * E x * b := by
  intro a t x g b Y
  refine o (a * x * b) (K5 (K5 (e t) g) (e Y)) (a * E x * b) (K5 (K5 t (m x)) Y) (fun y i => ?_)
  have en : b * y * a ∈ P := K5 (K5 Y i) t
  calc D.trace ((a * E x * b) * y)
      = D.trace (a * (E x * (b * y))) := by simp only [Ja]
    _ = D.trace (E x * (b * y * a)) := by
        have ht : D.trace (a * (E x * (b * y))) = D.trace (E x * (b * y) * a) :=
          D.trace_mul_comm a (e t) (E x * (b * y)) (K5 (e (m x)) (K5 (e Y) (e i)))
        rw [ht]
        simp only [Ja]
    _ = D.trace (x * (b * y * a)) := q x g (b * y * a) en
    _ = D.trace ((a * x * b) * y) := by
        have ht : D.trace (a * (x * (b * y))) = D.trace (x * (b * y) * a) :=
          D.trace_mul_comm a (e t) (x * (b * y)) (K5 g (K5 (e Y) (e i)))
        rw [show x * (b * y * a) = x * (b * y) * a by simp only [Ja], ← ht]
        simp only [Ja]
 have dz : ∀ x ∈ M, E (star x) = star (E x) := by
  intro x g
  refine o (star x) (K8 g) (star (E x)) (K8 (m x)) (fun y i => ?_)
  have J : ∀ w ∈ M, D.trace (star w) = cj (D.trace w) := by
   intro w _; change ⟪D.omega, (star w) D.omega⟫_ℂ = cj ⟪D.omega, w D.omega⟫_ℂ
   rw [ar, Jj, inner_conj_symm]
  have h1 : star (E x) * y = star (star y * E x) := by simp
  have h2 : star x * y = star (star y * x) := by simp
  have dR : D.trace (star y * E x) = D.trace (E x * star y) :=
   D.trace_mul_comm (star y) (K8 (e i)) (E x) (e (m x))
  have dX : D.trace (star y * x) = D.trace (x * star y) := D.trace_mul_comm (star y) (K8 (e i)) x g
  rw [h1, h2, J _ (K5 (K8 (e i)) (e (m x))), J _ (K5 (K8 (e i)) g), dR, dX, q x g (star y) (K8 i)]
 have dA : ∀ x ∈ M, x.IsPositive → (E x).IsPositive := by
  intro x g dy
  have dO : IsSelfAdjoint (E x) := by
   rw [IsSelfAdjoint, ← dz x g, dy.isSelfAdjoint.star_eq]
  have dW : ∀ z ∈ M, z.IsPositive → ∀ y ∈ P, 0 ≤ (⟪y D.omega, (E z) (y D.omega)⟫_ℂ).re := by
   intro z ea dM y i
   have h1 : ⟪y D.omega, (E z) (y D.omega)⟫_ℂ = D.trace (star y * E z * y) := by
    change ⟪y D.omega, (E z) (y D.omega)⟫_ℂ = ⟪D.omega, (star y) ((E z) (y D.omega))⟫_ℂ; rw [ar, Jj]
   have h2 : star y * E z * y = E (star y * z * y) := (G (star y) (K8 i) z ea y i).symm
   have h3 : D.trace (E (star y * z * y)) = D.trace (star y * z * y) := by
    simpa using q (star y * z * y) (K5 (K5 (K8 (e i)) ea) (e i)) 1 (K3 P)
   rw [h1, h2, h3]; exact ak (bl dM y) D.omega
  rcases ci P (K5 (K8 (m x)) (m x)) (bc (E x)) with ⟨ab, eq, p, N, d0⟩; rw [dO.star_eq] at N
  have f : E x * ab = ab * E x := d0 (E x) (by rw [dO.star_eq, Ja])
  let d : Op H := ((1 / 2 : ℝ) : ℂ) • (ab - E x)
  have cf : d ∈ P := P.toStarSubalgebra.smul_mem (K7 eq (m x)) _
  have l : IsSelfAdjoint d := by
   change star (((1 / 2 : ℝ) : ℂ) • (ab - E x)) = _
   rw [Kb, star_sub, p.isSelfAdjoint.star_eq, dO.star_eq, Complex.star_def, Ow]
  have dv : d * E x * d = -(d * d * d) := by
   have d7 : (ab - E x) * (ab + E x) = 0 := by
    rw [N1, N0, N0, f, N]
    abel
   have h1 : (ab - E x) * E x = -(((1 / 2 : ℝ) : ℂ) • ((ab - E x) * (ab - E x))) := by
    have h2 : (2 : ℂ) • ((ab - E x) * E x) = -((ab - E x) * (ab - E x)) := by
     have dJ : (ab - E x) * (ab + E x) - (ab - E x) * (ab - E x) = (2 : ℂ) • ((ab - E x) * E x)
      := by
      rw [← Nz, show (ab + E x) - (ab - E x) = (2 : ℂ) • E x by rw [two_smul]; abel,
       Ji]
     rw [d7, zero_sub] at dJ; exact dJ.symm
    calc (ab - E x) * E x
        = ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • ((ab - E x) * E x)) := by rw [Jp]; norm_num
      _ = -(((1 / 2 : ℝ) : ℂ) • ((ab - E x) * (ab - E x))) := by rw [h2, smul_neg]
   dsimp only [d]; simp only [Jh, Ji, h1, neg_mul, smul_neg]
  have F : d * d * d = star d * ab * d := by
   have dP : (ab - E x) * (ab - E x) = (2 : ℂ) • (ab * (ab - E x)) := by
    have h0 : (ab - E x) * (ab + E x) = 0 := by
     rw [N1, N0, N0, f, N]; abel
    calc (ab - E x) * (ab - E x)
        = (ab - E x) * (ab - E x) + (ab - E x) * (ab + E x) := by rw [h0, Nl]
      _ = (ab - E x) * ((2 : ℂ) • ab) := by
          rw [← N1, show (ab - E x) + (ab + E x) = (2 : ℂ) • ab by rw [two_smul]; abel]
      _ = (2 : ℂ) • (ab * (ab - E x)) := by
          rw [Ji, N0, Nz, f]
   have d6 : d * d = ab * d := by
    dsimp only [d]; rw [Kc, dP, Jp]; norm_num
   have dw : ab * d = d * ab := by
    simp only [d, Ji, Jh, Nz, N0, f]
   rw [d6, dw, l.star_eq]
  have C : 0 ≤ (D.trace (d * E x * d)).re := by
   have h := dW x g dy d cf
   have ei : ⟪d D.omega, (E x) (d D.omega)⟫_ℂ = D.trace (d * E x * d) := by
    change _ = ⟪D.omega, d ((E x) (d D.omega))⟫_ℂ; have eg : d.adjoint = d := l.star_eq
    rw [← Jj, eg]
   rwa [← ei]
  have dY : 0 ≤ (D.trace (d * d * d)).re := by
   rw [F]; exact ak (bl p d) D.omega
  have n : (D.trace (d * d * d)).re = 0 := by
   rw [dv] at C
   have c2 : (D.trace (-(d * d * d))).re = -(D.trace (d * d * d)).re := by
    change (⟪D.omega, -(d * d * d) D.omega⟫_ℂ).re = -(⟪D.omega, (d * d * d) D.omega⟫_ℂ).re
    rw [inner_neg_right, neg_re]
   rw [c2] at C; exact le_antisymm (neg_nonneg.mp C) dY
  have d6 : d * d = ab * d := by
   have dP : (ab - E x) * (ab - E x) = (2 : ℂ) • (ab * (ab - E x)) := by
    have h0 : (ab - E x) * (ab + E x) = 0 := by
     rw [N1, N0, N0, f, N]; abel
    rw [← Nl ((ab - E x) * (ab - E x)), ← h0, ← N1,
     show (ab - E x) + (ab + E x) = (2 : ℂ) • ab by rw [two_smul]; abel,
     Ji, N0, Nz, f]
   dsimp only [d]; rw [Kc, dP, Jp]; norm_num
  have eo : d * d * (d * d) = star d * (d * d * d) := by
   rw [l.star_eq]; simp only [Ja]
  have be : (d * d * d).IsPositive := by
   rw [F]; exact bl p d
  have A : (d * d * d) D.omega = 0 := by
   have db := bG be D.omega; change (⟪D.omega, (d * d * d) D.omega⟫_ℂ).re = 0 at n
   rw [n, Js] at db; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (L8 db (Qi _)))
  have an : d * d = 0 := by
   have ep : D.trace (star (d * d) * (d * d)) = 0 := by
    have dZ : star (d * d) = d * d := by rw [Jm, l.star_eq]
    rw [dZ, eo]; change ⟪D.omega, (star d) ((d * d * d) D.omega)⟫_ℂ = 0
    rw [A, Nv, inner_zero_right]
   exact (a7 D).2.2.2.2.2.1 (d * d) (K5 (e cf) (e cf)) ep
  have dx : d = 0 := by
   have ek : D.trace (star d * d) = 0 := by
    rw [l.star_eq, an]; simp [StandardTracialData.trace]
   exact (a7 D).2.2.2.2.2.1 d (e cf) ek
  have dF : E x = ab := by
   have h0 : ((1 / 2 : ℝ) : ℂ) • (ab - E x) = 0 := dx
   have h1 : ab - E x = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num); exact (Na.mp h1).symm
  rw [dF]; exact p
 exact ⟨E, ⟨fun x _ => m x, dV, q, dA⟩, G⟩
/-- A `⋆`-automorphism of a concrete von Neumann algebra `M` acting on `H`: a `ℂ`-linear
multiplicative `⋆`-preserving bijection of `H →L[ℂ] H` mapping `M` onto `M`. We bundle it on the
subtype `M` as a `StarAlgEquiv ℂ M M`. -/
abbrev VNAAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Type u :=
  M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra
open Mathoverflow350820 renaming VNAAut → VAt
/-- A `⋆`-automorphism `α` of `M` is trace-preserving for `τ` if `τ (α x) = τ x` for all `x ∈ M`. -/
def IsTracePreservingAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ) (α : VNAAut M) : Prop :=
  ∀ x : M.toStarSubalgebra, τ (α x : H →L[ℂ] H) = τ (x : H →L[ℂ] H)
open Mathoverflow350820 renaming IsTracePreservingAut → TPA
/-- A `⋆`-automorphism `α` of `M` is inner if `α x = u * x * star u` for some unitary `u ∈ M`. -/
def IsInnerAut {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (α : VNAAut M) : Prop :=
  ∃ u : H →L[ℂ] H, u ∈ M ∧ u * star u = 1 ∧ star u * u = 1 ∧
    ∀ x : M.toStarSubalgebra, (α x : H →L[ℂ] H) = u * (x : H →L[ℂ] H) * star u
/-- Two trace-preserving `⋆`-automorphisms `α, β` of `M` define the same class in `Out(M)` if
`α⁻¹.trans β` is inner (equivalently `β x = u * α x * star u` for a unitary `u ∈ M`). -/
def SameOutClass {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (α β : VNAAut M) : Prop :=
  ∃ u : H →L[ℂ] H, u ∈ M ∧ u * star u = 1 ∧ star u * u = 1 ∧
    ∀ x : M.toStarSubalgebra, (β x : H →L[ℂ] H) = u * (α x : H →L[ℂ] H) * star u
open Mathoverflow350820 renaming SameOutClass → SOC
/-- A trace-preserving group action `α : G → VNAAut M` is a (strictly) outer action if `α 1 =
refl`, `α (g₁ * g₂) = (α g₂).trans (α g₁)`, each `α g` preserves `τ`, and `α g` is non-inner for
every `g ≠ 1`. -/
def IsOuterAction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type v} [Group G] {M : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ)
    (α : G → VNAAut M) : Prop :=
  (∀ x : M.toStarSubalgebra, α 1 x = x) ∧
  (∀ (g₁ g₂ : G) (x : M.toStarSubalgebra), α (g₁ * g₂) x = α g₁ (α g₂ x)) ∧
  (∀ g : G, IsTracePreservingAut τ (α g)) ∧
  (∀ g : G, g ≠ 1 → ¬ IsInnerAut (α g))
open Mathoverflow350820 renaming IsOuterAction → IOA
private lemma bx {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (s : IsFactor M) {h : VAt M}
 (L : ¬ IsInnerAut h)
 {y : Op H} (Q : y ∈ M)
 (j : ∀ x : M.toStarSubalgebra, (x : Op H) * y = y * (h x : Op H)) : y = 0 := by
 have : Nontrivial H := s.1
 have n : y * star y ∈ M.commutant := by
  rw [Jg]; intro x A; have G := j ⟨x, A⟩; have E := Je star (j ⟨star x, K8 A⟩)
  simp only [Jm, K0] at E
  have w : star (h ⟨star x, K8 A⟩ : Op H) = (h ⟨x, A⟩ : Op H) := by
   have X : h (star (⟨x, A⟩ : M.toStarSubalgebra)) = star (h ⟨x, A⟩) := Kv h ⟨x, A⟩
   have J : (h ⟨star x, K8 A⟩ : Op H) = star (h ⟨x, A⟩ : Op H) := Je Subtype.val X; rw [J, K0]
  rw [w] at E
  calc x * (y * star y) = (x * y) * star y := (Ja _ _ _).symm
    _ = y * ((h ⟨x, A⟩ : Op H) * star y) := by rw [G, Ja]
    _ = (y * star y) * x := by rw [← E, Ja]
 have i : star y * y ∈ M.commutant := by
  rw [Jg]; intro z W; let x : M := h.symm ⟨z, W⟩
  have O : (h x : Op H) = z := Je Subtype.val (h.apply_symm_apply ⟨z, W⟩); have G := j x
  have E := Je star (j (star x))
  have w : (h (star x) : Op H) = star (h x : Op H) := Je Subtype.val (Kv h x)
  have V : ((star x : M.toStarSubalgebra) : Op H) = star (x : Op H) := rfl
  rw [w, V, Jm, Jm, K0, K0] at E; rw [O] at G E
  calc z * (star y * y) = (z * star y) * y := (Ja _ _ _).symm
    _ = star y * ((x : Op H) * y) := by rw [← E, Ja]
    _ = (star y * y) * z := by rw [G, Ja]
 rcases s.2 (y * star y) (K5 Q (K8 Q)) n with ⟨e, q⟩
 rcases s.2 (star y * y) (K5 (K8 Q) Q) i with ⟨a, g⟩; by_contra F
 have f : a = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  have N : ‖star y * y‖ = ‖y‖ ^ 2 := by rw [CStarRing.norm_star_mul_self (x := y), ← sq]
  obtain ⟨b, D⟩ := exists_ne (0 : H)
  have l : 0 ≤ a.re ∧ a.im = 0 := by
   have B : ⟪b, (star y * y) b⟫_ℂ = a * ((‖b‖ : ℂ) ^ 2) := by
    rw [g]; change ⟪b, a • b⟫_ℂ = _
    rw [Kd, inner_self_eq_norm_sq_to_K]; simp
   have o := ak (bc y) b; have p := b4 (bc y) b; rw [B] at o p
   have m : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (Nh.mpr D)
   have K : (a * ((‖b‖ : ℂ) ^ 2)).re = a.re * ‖b‖ ^ 2 := by
    have : ((‖b‖ : ℂ) ^ 2) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, mul_re, ofReal_re, ofReal_im, Js, Np]
   have R : (a * ((‖b‖ : ℂ) ^ 2)).im = a.im * ‖b‖ ^ 2 := by
    have : ((‖b‖ : ℂ) ^ 2) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, mul_im, ofReal_re, ofReal_im, Js, Nm]
   rw [K] at o; rw [R] at p
   exact ⟨nonneg_of_mul_nonneg_left o m, (mul_eq_zero.mp p).resolve_right m.ne'⟩
  have d : a = (a.re : ℂ) := Complex.ext rfl l.2
  rw [g, Ni, norm_one, Jo, d, norm_real, Real.norm_of_nonneg l.1] at N; rw [d, N]
 have r : e = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  have N : ‖y * star y‖ = ‖y‖ ^ 2 := by rw [CStarRing.norm_self_mul_star (x := y), ← sq]
  obtain ⟨b, D⟩ := exists_ne (0 : H)
  have k : (y * star y).IsPositive := by simpa using bc (star y)
  have l : 0 ≤ e.re ∧ e.im = 0 := by
   have B : ⟪b, (y * star y) b⟫_ℂ = e * ((‖b‖ : ℂ) ^ 2) := by
    rw [q]; change ⟪b, e • b⟫_ℂ = _
    rw [Kd, inner_self_eq_norm_sq_to_K]; simp
   have o := ak k b; have p := b4 k b; rw [B] at o p
   have m : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (Nh.mpr D)
   have t : ((‖b‖ : ℂ) ^ 2) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
   rw [t, mul_re, ofReal_re, ofReal_im, Js, Np] at o
   rw [t, mul_im, ofReal_re, ofReal_im, Js, Nm] at p
   exact ⟨nonneg_of_mul_nonneg_left o m, (mul_eq_zero.mp p).resolve_right m.ne'⟩
  have c : e = (e.re : ℂ) := Complex.ext rfl l.2
  rw [q, Ni, norm_one, Jo, c, norm_real, Real.norm_of_nonneg l.1] at N; rw [c, N]
 have Z : 0 < ‖y‖ := Nh.mpr F; let u : Op H := ((‖y‖⁻¹ : ℝ) : ℂ) • star y
 have U : u ∈ M := M.toStarSubalgebra.smul_mem (K8 Q) _
 have C : ((‖y‖⁻¹ : ℝ) : ℂ) * ((‖y‖⁻¹ : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have Y : ‖y‖⁻¹ * ‖y‖⁻¹ * ‖y‖ ^ 2 = 1 := by field_simp
  exact_mod_cast Y
 have S : u * star u = 1 := by
  simp only [u, Kb, K0, Complex.star_def, Ow, Kc, g, f, Jp, C, K1]
 have T : star u * u = 1 := by
  simp only [u, Kb, K0, Complex.star_def, Ow, Kc, q, r, Jp, C, K1]
 refine L ⟨u, U, S, T, fun x => ?_⟩
 have P : u * (x : Op H) * star u = (h x : Op H) := by
  have G : u * (x : Op H) * star u = (((‖y‖⁻¹ : ℝ) : ℂ) * ((‖y‖⁻¹ : ℝ) : ℂ)) • (star y * ((x : Op H)
   * y)) := by
   simp only [u, Kb, K0, Complex.star_def, Ow, Jh, Ji, Jp, Ja]
  rw [G, j x, ← Ja, g, f, Jh, Jn, Jp, C, K1]
 exact P.symm
private structure a4 (Γ : Type u) [AddCommGroup Γ] where
 val : Γ → Γ → ℂ
 norm_eq : ∀ a b : Γ, ‖val a b‖ = 1
 zero_left : ∀ a : Γ, val 0 a = 1
 zero_right : ∀ a : Γ, val a 0 = 1
 cocycle : ∀ a b c : Γ, val a b * val (a + b) c = val a (b + c) * val b c
private lemma aI {c : Type u} [AddCommGroup c] (b : a4 c) (a : c) : b.val a (-a) = b.val (-a) a
 := by
 have h := b.cocycle a (-a) a
 rw [add_neg_cancel, neg_add_cancel, b.zero_left, b.zero_right, Jo, Jn] at h; exact h
private lemma ax {d : Type u} [AddCommGroup d] (c : a4 d) (a b : d) : cj (c.val a b) * c.val a b = 1
 := by
 rw [Jq, Kq, Kp, c.norm_eq]; norm_num
private abbrev az (a : Type u) : Type u := lp (fun _ : a => ℂ) 2
private lemma ba1 {a : Type u} (e : a ≃ a) (d : a → ℂ) (i : ∀ x : a, ‖d x‖ = 1) (b : az a) :
 Memℓp (fun x : a => d x * (b : a → ℂ) (e.symm x)) 2 := by
 rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
 have m := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp b.2
 have h : (fun x : a => ‖d x * (b : a → ℂ) (e.symm x)‖ ^ (2 : ENNReal).toReal) =
  fun x : a => ‖(b : a → ℂ) (e.symm x)‖ ^ (2 : ENNReal).toReal := by ext x; rw [Nj, i x, Jn]
 rw [h]; exact (e.symm.summable_iff (f := fun y => ‖(b : a → ℂ) y‖ ^ (2 : ENNReal).toReal)).mpr m
private noncomputable def ba0 {a : Type u} (e : a ≃ a) (d : a → ℂ) (i : ∀ x : a, ‖d x‖ = 1) :
 az a →ₗ[ℂ] az a :=
 { toFun := fun b => ⟨fun x => d x * (b : a → ℂ) (e.symm x), ba1 e d i b⟩
   map_add' := fun b o => by
    ext x; exact N1 (d x) ((b : a → ℂ) (e.symm x)) ((o : a → ℂ) (e.symm x))
   map_smul' := fun c b => by ext x; exact mul_left_comm (d x) c ((b : a → ℂ) (e.symm x)) }
private lemma ba2 {a : Type u} (e : a ≃ a) (d : a → ℂ) (i : ∀ x : a, ‖d x‖ = 1) (b : az a) :
 ‖ba0 e d i b‖ ≤ 1 * ‖b‖ := by
 rw [Jn]; have g : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
 have r : ‖ba0 e d i b‖ ^ (2 : ℝ) = ∑' x : a, ‖(ba0 e d i b : a → ℂ) x‖ ^ (2 : ℝ) := by
  convert lp.norm_rpow_eq_tsum g (ba0 e d i b) <;> norm_num
 have q : ‖b‖ ^ (2 : ℝ) = ∑' x : a, ‖(b : a → ℂ) x‖ ^ (2 : ℝ) := by
  convert lp.norm_rpow_eq_tsum g b <;> norm_num
 have l : ‖ba0 e d i b‖ ^ (2 : ℕ) = ‖b‖ ^ (2 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]; push_cast; rw [r, q]
  have n : (fun x : a => ‖(ba0 e d i b : a → ℂ) x‖ ^ (2 : ℝ)) =
   fun x : a => ‖(b : a → ℂ) (e.symm x)‖ ^ (2 : ℝ) := by
   ext x; change ‖d x * (b : a → ℂ) (e.symm x)‖ ^ (2 : ℝ) = _; rw [Nj, i, Jn]
  rw [n]; exact Equiv.tsum_eq e.symm (fun y => ‖(b : a → ℂ) y‖ ^ (2 : ℝ))
 exact le_of_pow_le_pow_left₀ (by norm_num) (Ko b) l.le
private noncomputable def ba {a : Type u} (e : a ≃ a) (d : a → ℂ) (i : ∀ x : a, ‖d x‖ = 1) :
 az a →L[ℂ] az a := (ba0 e d i).mkContinuous 1 (ba2 e d i)
private lemma aG {a : Type u} (e : a ≃ a) (c : a → ℂ) (b : ∀ x : a, ‖c x‖ = 1) (d : az a) (x : a) :
 (ba e c b d : a → ℂ) x = c x * (d : a → ℂ) (e.symm x) :=
 rfl
private lemma bn {a : Type u} (e : a ≃ a) (b : a → ℂ) (d : ∀ x : a, ‖b x‖ = 1) : star (ba e b d) =
 ba e.symm (fun x => cj (b (e x))) (fun x => by rw [Qf, d]) := by
 classical
 refine Qe (fun f => ext_inner_left ℂ (fun g => ?_))
 rw [ar, Jj, lp.inner_eq_tsum, lp.inner_eq_tsum]
 have c : (fun x : a => inner ℂ (b x * (g : a → ℂ) (e.symm x)) ((f : a → ℂ) x)) =
  fun x : a => inner ℂ ((g : a → ℂ) (e.symm x))
   (cj (b (e (e.symm x))) * (f : a → ℂ) (e (e.symm x))) := by
  ext x; rw [e.apply_symm_apply]
  simp only [RCLike.inner_apply, Jt, Jm]; ring
 change ∑' x : a, inner ℂ (b x * (g : a → ℂ) (e.symm x)) ((f : a → ℂ) x) =
  ∑' y : a, inner ℂ ((g : a → ℂ) y) (cj (b (e y)) * (f : a → ℂ) (e y))
 rw [c]
 exact Equiv.tsum_eq e.symm (fun y => inner ℂ ((g : a → ℂ) y) (cj (b (e y)) * (f : a → ℂ) (e y)))
private noncomputable def aa {b : Type u} [AddCommGroup b] (c : a4 b) (a : b) : az b →L[ℂ] az b :=
 ba (Equiv.addLeft a) (fun x => c.val a (x - a)) (fun x => c.norm_eq a (x - a))
private noncomputable def au {a : Type u} [AddCommGroup a] (c : a4 a) (b : a) : az a →L[ℂ] az a :=
 ba (Equiv.addRight b) (fun x => c.val (x - b) b) (fun x => c.norm_eq (x - b) b)
private lemma av {b : Type u} [AddCommGroup b] (c : a4 b) (a : b) (d : az b) (x : b) :
 (aa c a d : b → ℂ) x = c.val a (x - a) * (d : b → ℂ) (x - a) := by
 simp [aa, aG, sub_eq_add_neg, add_comm]
private lemma bM {a : Type u} [AddCommGroup a] (c : a4 a) (b : a) (d : az a) (x : a) :
 (au c b d : a → ℂ) x = c.val (x - b) b * (d : a → ℂ) (x - b) := by
 simp [au, aG, sub_eq_add_neg]
private lemma aP {e : Type u} [AddCommGroup e] (c : a4 e) (a b : e) : aa c a * aa c b = c.val a b •
 aa c (a + b) := by
 ext h x
 change (aa c a (aa c b h) : e → ℂ) x = c.val a b * (aa c (a + b) h : e → ℂ) x; simp only [av]
 have f : x - a - b = x - (a + b) := by abel
 rw [f]; have d := c.cocycle a b (x - (a + b)); have g : b + (x - (a + b)) = x - a := by abel
 rw [g] at d
 calc c.val a (x - a) * (c.val b (x - (a + b)) * (h : e → ℂ) (x - (a + b)))
     = (c.val a (x - a) * c.val b (x - (a + b))) * (h : e → ℂ) (x - (a + b)) := by ring
   _ = (c.val a b * c.val (a + b) (x - (a + b))) * (h : e → ℂ) (x - (a + b)) := by rw [← d]
   _ = _ := by ring
private lemma aD {e : Type u} [AddCommGroup e] (b : a4 e) (a : e) : star (aa b a) =
 (cj (b.val a (-a))) • aa b (-a) := by
 rw [aa, bn]; ext g x
 simp only [aG, smul_apply, lp.coeFn_smul, Pi.smul_apply, O3, av, Equiv.symm_symm,
  Equiv.coe_addLeft]
 have i : a + x - a = x := by abel
 have h : x - -a = a + x := by abel
 rw [i, h]; have c := b.cocycle a (-a) (a + x)
 rw [add_neg_cancel, b.zero_left, Jo, show -a + (a + x) = x by abel] at c
 have d : cj (b.val a (-a)) * b.val (-a) (a + x) = cj (b.val a x) := by
  have f : cj (b.val a x) * (b.val a (-a) * cj (b.val a (-a))) = cj (b.val a (-a)) * (b.val (-a)
   (a + x) * (cj (b.val a x) * b.val a x)) := by
   calc cj (b.val a x) * (b.val a (-a) * cj (b.val a (-a)))
       = cj (b.val a (-a)) * (cj (b.val a x) * b.val a (-a)) := by
         ring
     _ = cj (b.val a (-a)) *
         (cj (b.val a x) * (b.val a x * b.val (-a) (a + x))) := by rw [c]
     _ = _ := by ring
  rw [Jq (b.val a (-a)), ax, ax, Jo, Jo] at f; exact f.symm
 calc cj (b.val a x) * (g : e → ℂ) (a + x)
     = (cj (b.val a (-a)) * b.val (-a) (a + x)) * (g : e → ℂ) (a + x) := by
       rw [d]
   _ = _ := by ring
private lemma cG {e : Type u} [AddCommGroup e] (c : a4 e) (a b : e) : aa c a * au c b = au c b * aa
 c a := by
 ext f x
 change (aa c a (au c b f) : e → ℂ) x = (au c b (aa c a f) : e → ℂ) x; simp only [av, bM]
 have g : x - b - a = x - a - b := by abel
 rw [g]; have d := c.cocycle a (x - a - b) b
 rw [show a + (x - a - b) = x - b by abel, show x - a - b + b = x - a by abel] at d
 calc c.val a (x - a) * (c.val (x - a - b) b * (f : e → ℂ) (x - a - b))
     = (c.val a (x - a) * c.val (x - a - b) b) * (f : e → ℂ) (x - a - b) := by ring
   _ = (c.val a (x - a - b) * c.val (x - b) b) * (f : e → ℂ) (x - a - b) := by rw [← d]
   _ = _ := by ring
private lemma ck {d : Type u} [AddCommGroup d] (b : a4 d) {z : az d →L[ℂ] az d}
 (f : z ∈ Set.centralizer (Set.range (aa b))) :
 star z ∈ Set.centralizer (Set.range (aa b)) := by
 rintro _ ⟨a, rfl⟩; have c := Je star (f (aa b (-a)) ⟨-a, rfl⟩)
 simp only [Jm, aD, neg_neg, Jh, Ji] at c
 have e : cj (b.val (-a) a) ≠ 0 := by
  intro g
  have := b.norm_eq (-a) a
  have c : ‖cj (b.val (-a) a)‖ = ‖b.val (-a) a‖ := Complex.norm_conj _
  rw [← c, g, norm_zero] at this; norm_num at this
 exact (smul_right_inj e).mp c.symm
private lemma bo {b : Type u} [AddCommGroup b] (a : a4 b) : Set.centralizer (Set.range (aa a)) ∪
 star (Set.centralizer (Set.range (aa a))) =
 Set.centralizer (Set.range (aa a)) := by
 ext z; simp only [Set.mem_union, Set.mem_star]
 exact ⟨fun h => h.elim id (fun c => by simpa using ck a c),
  Or.inl⟩
private noncomputable def ay {b : Type u} [AddCommGroup b] (a : a4 b) : VNA (az b) where
 toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.centralizer (Set.range (aa a)))
 centralizer_centralizer' := by
  change ((Set.centralizer (Set.range (aa a)) ∪
   star (Set.centralizer (Set.range (aa a)))).centralizer).centralizer.centralizer =
   (Set.centralizer (Set.range (aa a)) ∪ star (Set.centralizer (Set.range (aa a)))).centralizer
  exact Set.centralizer_centralizer_centralizer _
private lemma a2 {c : Type u} [AddCommGroup c] (b : a4 c) (a : c) : aa b a ∈ ay b := by
 intro z d; rw [bo] at d; exact (d (aa b a) ⟨a, rfl⟩).symm
private lemma aY {d : Type u} [AddCommGroup d] (c : a4 d) (b : d) : au c b ∈ (ay c).commutant := by
 rw [Jg]; intro T f
 have e : au c b ∈ Set.centralizer (Set.range (aa c)) := by
  rintro _ ⟨a, rfl⟩; exact cG c a b
 exact (f (au c b) (Or.inl e)).symm
private lemma cIℓp {a : Type u} [AddCommGroup a] (d : a4 a) (c : az a) :
 Memℓp (fun x => cj (d.val x (-x)) * cj ((c : a → ℂ) (-x))) 2 := by
 have b : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
 rw [memℓp_gen_iff b]; have e := (memℓp_gen_iff b).mp c.2
 have f : (fun x : a => ‖cj (d.val x (-x)) * cj ((c : a → ℂ) (-x))‖ ^ (2 : ENNReal).toReal) =
  fun x : a => ‖(c : a → ℂ) ((Equiv.neg a) x)‖ ^ (2 : ENNReal).toReal := by
  ext x; simp [d.norm_eq]
 rw [f]
 exact ((Equiv.neg a).summable_iff (f := fun y => ‖(c : a → ℂ) y‖ ^ (2 : ENNReal).toReal)).mpr e
private noncomputable def bz {a : Type u} [AddCommGroup a] (d : a4 a) : az a →ₗᵢ⋆[ℂ] az a where
 toFun b := ⟨fun x => cj (d.val x (-x)) * cj ((b : a → ℂ) (-x)), cIℓp d b⟩
 map_add' b g := by
  ext x
  have h : cj (d.val x (-x)) * cj ((b : a → ℂ) (-x) + (g : a → ℂ) (-x)) =
   cj (d.val x (-x)) * cj ((b : a → ℂ) (-x)) + cj (d.val x (-x)) * cj ((g : a → ℂ) (-x)) := by
   simp only [Ky]; ring
  exact h
 map_smul' c b := by
  ext x; change _ * cj (c * _) = cj c * (_ * _)
  simp only [RingHom.map_mul]; ring
 norm_map' b := by
  have e : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  let g : az a := ⟨fun x => cj (d.val x (-x)) * cj ((b : a → ℂ) (-x)), cIℓp d b⟩; change ‖g‖ = ‖b‖
  have i := lp.norm_rpow_eq_tsum e g; have j := lp.norm_rpow_eq_tsum e b
  have f : (∑' x : a, ‖cj (d.val x (-x)) * cj ((b : a → ℂ) (-x))‖ ^ (2 : ENNReal).toReal) =
   ∑' x : a, ‖(b : a → ℂ) x‖ ^ (2 : ENNReal).toReal := by
   simp_rw [Nj, Qf, d.norm_eq, Jn]
   exact Equiv.tsum_eq (Equiv.neg a) (fun y => ‖(b : a → ℂ) y‖ ^ (2 : ENNReal).toReal)
  rw [f, ← j] at i
  have k : ‖g‖ ^ (2 : ℕ) = ‖b‖ ^ (2 : ℕ) := by
   rw [← Real.rpow_natCast, ← Real.rpow_natCast]; simpa using i
  exact (pow_left_inj₀ (Ko g) (Ko b) two_ne_zero).mp k
private lemma cm {b : Type u} [AddCommGroup b] (a : a4 b) (c : az b) : bz a (bz a c) = c := by
 ext x
 change cj (a.val x (-x)) * cj (cj (a.val (-x) (- -x)) * cj ((c : b → ℂ) (- -x))) = (c : b → ℂ) x
 simp only [neg_neg, RingHom.map_mul, RingHomCompTriple.comp_apply, O7, ← aI a x, ← Ja, ax, Jn]
private lemma bC {d : Type u} [AddCommGroup d] (b : a4 d) (a : d) (e : az d) :
 bz b (aa b a (bz b e)) = (star (au b a)) e := by
 rw [au, bn]; ext x
 have i : (bz b (aa b a (bz b e)) : d → ℂ) x = cj (b.val x (-x)) * cj (b.val a (-x - a) * (cj (b.val
  (-x - a) (-(-x - a))) * cj ((e : d → ℂ) (-(-x - a))))) := by
  change cj (b.val x (-x)) * cj ((aa b a (bz b e) : d → ℂ) (-x)) = _
  rw [av]; rfl
 rw [i, aG]; simp only [Equiv.symm_symm, Equiv.coe_addRight]; have j : -(-x - a) = x + a := by abel
 have g : x + a - a = x := by abel
 have h : -x - a = -(x + a) := by abel
 rw [j, g, h]; simp only [RingHom.map_mul, RingHomCompTriple.comp_apply,
  O7]; have f := b.cocycle x a (-(x + a))
 rw [show a + -(x + a) = -x by abel] at f
 have c := Je cj f; simp only [RingHom.map_mul] at c; rw [← aI b (x + a)]
 calc cj (b.val x (-x)) *
       (cj (b.val a (-(x + a))) * (b.val (x + a) (-(x + a)) * (e : d → ℂ) (x + a)))
     = (cj (b.val x (-x)) * cj (b.val a (-(x + a)))) * b.val (x + a) (-(x + a)) * (e : d → ℂ)
         (x + a) := by ring
   _ = (cj (b.val x a) *
         (cj (b.val (x + a) (-(x + a))) * b.val (x + a) (-(x + a)))) *
         (e : d → ℂ) (x + a) := by rw [← c]; ring
   _ = cj (b.val x a) * (e : d → ℂ) (x + a) := by
       rw [ax, Jo]
private noncomputable abbrev a8o (d : Type u) [AddCommGroup d] [DecidableEq d] : az d :=
 lp.single 2 (0 : d) (1 : ℂ)
private lemma s1_aa0 {e : Type u} [AddCommGroup e] (c : a4 e) : aa c 0 = 1 :=
 Qe fun ξ => lp.ext (funext fun x => by rw [av, sub_zero, c.zero_left, Jn]; rfl)
private lemma s1_aaU {e : Type u} [AddCommGroup e] (c : a4 e) (b : e) :
 aa c b * star (aa c b) = 1 ∧ star (aa c b) * aa c b = 1 :=
 ⟨by rw [aD, Ji, aP, add_neg_cancel, Jp, ax, K1]; exact s1_aa0 c,
  by rw [aD, Jh, aP, neg_add_cancel, Jp, ← aI c b, ax, K1]; exact s1_aa0 c⟩
private lemma s1_aaL {e : Type u} [AddCommGroup e] (c : a4 e) (g : e) (w : az e) :
 ‖aa c g w‖ ≤ ‖w‖ := by
 have h1 : ‖aa c g‖ ≤ 1 := by delta aa ba; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
 exact ((aa c g).le_opNorm w).trans ((mul_le_mul_of_nonneg_right h1 (Ko w)).trans_eq (Jn _))
private lemma s1_aaN {e : Type u} [AddCommGroup e] (c : a4 e) (b : e) (v : az e) :
 ‖aa c b v‖ = ‖v‖ :=
 L8 (s1_aaL c b v) <| by
  have h : (star (aa c b)) (aa c b v) = v := Je (fun T : Op (az e) => T v) (s1_aaU c b).2
  have h2 : ‖(star (aa c b)) (aa c b v)‖ = ‖aa c (-b) (aa c b v)‖ := by
   rw [aD, smul_apply, norm_smul, RCLike.norm_conj, c.norm_eq, one_mul]
  exact ((Je norm h.symm).trans h2).trans_le (s1_aaL c (-b) (aa c b v))
private lemma s1_lpSm {e : Type u} [DecidableEq e] (a : e) (z : ℂ) :
 z • (lp.single 2 a (1 : ℂ) : az e) = lp.single 2 a z :=
 lp.ext <| funext fun x => by
  change z * (lp.single 2 a (1 : ℂ) : e → ℂ) x = (lp.single 2 a z : e → ℂ) x
  rw [O9, O9]; by_cases h : x = a
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, Jo]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Js]
private lemma s1_aaO {e : Type u} [AddCommGroup e] [DecidableEq e] (c : a4 e) (a : e) :
 aa c a (a8o e) = lp.single 2 a (1 : ℂ) :=
 lp.ext <| funext fun x => by
  rw [av, a8o, O9, O9]; by_cases h : x = a
  · subst h; rw [sub_self, Pi.single_eq_same, Pi.single_eq_same, c.zero_right, Jo]
  · rw [Pi.single_eq_of_ne (fun q => h (Na.mp q)), Pi.single_eq_of_ne h, Js]
private lemma s1_auO {e : Type u} [AddCommGroup e] [DecidableEq e] (c : a4 e) (a : e) :
 au c a (a8o e) = lp.single 2 a (1 : ℂ) :=
 lp.ext <| funext fun x => by
  rw [bM, a8o, O9, O9]; by_cases h : x = a
  · subst h; rw [sub_self, Pi.single_eq_same, Pi.single_eq_same, c.zero_left, Jo]
  · rw [Pi.single_eq_of_ne (fun q => h (Na.mp q)), Pi.single_eq_of_ne h, Js]
private lemma a8p {d : Type u} [AddCommGroup d] [DecidableEq d] (i : a4 d) :
 ‖a8o d‖ = 1 ∧ (∀ A ∈ ay i, ∀ B ∈ ay i, ⟪a8o d, (A * B) (a8o d)⟫_ℂ = ⟪a8o d, (B * A) (a8o d)⟫_ℂ) ∧
 Dense (Set.range fun T : ay i => (T : Op (az d)) (a8o d)) ∧
 (∀ T ∈ ay i, bz i (T (a8o d)) = (star T) (a8o d)) ∧
 ∀ A ∈ ay i, ∀ B ∈ ay i, ∀ g : az d, bz i (A (bz i (B g))) = B (bz i (A (bz i g))) := by
 let e : az d := a8o d; let J : az d →ₗᵢ⋆[ℂ] az d := bz i
 have r : ∀ a : d, aa i a e = lp.single 2 a (1 : ℂ) := s1_aaO i
 have N : J e = e := by
  ext x; change cj (i.val x (-x)) * cj ((e : d → ℂ) (-x)) = (e : d → ℂ) x; simp only [e, a8o, O9]
  by_cases h : x = 0
  · subst h; simp [i.zero_left]
  · have hn : -x ≠ 0 := neg_ne_zero.mpr h; simp [h, hn]
 have G : Dense (Set.range (fun T : ay i => (T : az d →L[ℂ] az d) e)) := by
  intro g
  have q : HasSum (fun a : d => lp.single 2 a ((g : d → ℂ) a)) g := lp.hasSum_single (by norm_num) g
  rw [Metric.mem_closure_iff]; intro ε ab
  rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp q ε ab) with ⟨F, hF⟩
  let R : az d →L[ℂ] az d := Finset.sum F (fun a => ((g : d → ℂ) a) • aa i a)
  have t : R ∈ ay i := K9 (fun a _ => (ay i).toStarSubalgebra.smul_mem (a2 i a) _)
  have H : R e = Finset.sum F (fun a => lp.single 2 a ((g : d → ℂ) a)) := by
   simp only [R, sum_apply, smul_apply, r]
   refine Jc rfl fun a _ => by
    exact s1_lpSm a ((g : d → ℂ) a)
  refine ⟨R e, ⟨⟨R, t⟩, rfl⟩, ?_⟩
  rw [dist_comm, H]; exact hF F le_rfl
 have l : ∀ g C : az d, ⟪J g, J C⟫_ℂ = ⟪C, g⟫_ℂ := by
  intro g C; rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have Z : ∀ a : d, ⟪(J g : d → ℂ) a, (J C : d → ℂ) a⟫_ℂ =
   ⟪(C : d → ℂ) (-a), (g : d → ℂ) (-a)⟫_ℂ := fun a => by
   change cj (i.val a (-a)) * cj ((C : d → ℂ) (-a)) * cj (cj (i.val a (-a)) *
    cj ((g : d → ℂ) (-a))) =
    (g : d → ℂ) (-a) * cj ((C : d → ℂ) (-a))
   simp only [RingHom.map_mul, RingHomCompTriple.comp_apply, O7]
   calc _ = (cj (i.val a (-a)) * i.val a (-a)) *
         ((g : d → ℂ) (-a) * cj ((C : d → ℂ) (-a))) := by ring
     _ = _ := by rw [ax, Jn]
  simp_rw [Z]; exact (Equiv.neg d).tsum_eq fun b => ⟪(C : d → ℂ) b, (g : d → ℂ) b⟫_ℂ
 have f : ∀ T ∈ ay i, J (T e) = (star T) e := by
  intro T hT
  refine ext_inner_left ℂ (fun C => ?_)
  have p : ∀ a : d, ⟪lp.single 2 a (1 : ℂ), J (T e)⟫_ℂ = ⟪lp.single 2 a (1 : ℂ), (star T) e⟫_ℂ := by
   intro a
   calc ⟪lp.single 2 a (1 : ℂ), J (T e)⟫_ℂ
       = ⟪J (J (T e)), J (aa i a e)⟫_ℂ := by
         rw [← r a]; exact (l (J (T e)) (aa i a e)).symm
     _ = ⟪T e, J (aa i a (J e))⟫_ℂ := by
         rw [cm, N]
     _ = ⟪T e, (star (au i a)) e⟫_ℂ := by
         rw [bC]
     _ = ⟪(au i a) (T e), e⟫_ℂ := by
         rw [ar, Jj]
     _ = ⟪T ((au i a) e), e⟫_ℂ := by
         have hc := (Jg.mp (aY i a)) T hT
         have X : (au i a) (T e) = T ((au i a) e) := Je (fun L : az d →L[ℂ] az d => L e) hc.symm
         rw [X]
     _ = ⟪(au i a) e, (star T) e⟫_ℂ := by rw [ar, Jj]
     _ = ⟪lp.single 2 a (1 : ℂ), (star T) e⟫_ℂ := by
         have P : au i a e = lp.single 2 a (1 : ℂ) := s1_auO i a
         rw [P]
  have Z : (J (T e) : d → ℂ) = ((star T) e : d → ℂ) := by
   ext a; have ha := p a; simp only [lp.inner_single_left, RCLike.inner_apply, RingHom.map_one,
    Jo] at ha
   exact ha
  exact Je (fun v : az d => ⟪C, v⟫_ℂ) (by ext a; exact congrFun Z a)
 have s : ∀ A ∈ ay i, ∀ B ∈ ay i, ⟪e, (A * B) e⟫_ℂ = ⟪e, (B * A) e⟫_ℂ := by
  intro A U B V
  calc ⟪e, (A * B) e⟫_ℂ = ⟪(star A) e, B e⟫_ℂ := by
        change ⟪e, A (B e)⟫_ℂ = _
        rw [ar, Jk]
    _ = ⟪J (A e), J ((star B) e)⟫_ℂ := by
        rw [f A U, f (star B) (K8 V), K0]
    _ = ⟪(star B) e, A e⟫_ℂ := l (A e) ((star B) e)
    _ = ⟪e, (B * A) e⟫_ℂ := by
        change _ = ⟪e, B (A e)⟫_ℂ
        rw [ar, Jk]
 have z : ∀ A ∈ ay i, ∀ B ∈ ay i, ∀ g : az d, J (A (J (B g))) = B (J (A (J g))) := by
  intro A U B V
  have m : ∀ c : d,
   J (A (J (B (lp.single 2 c (1 : ℂ))))) = B (J (A (J (lp.single 2 c (1 : ℂ))))) := by
   intro c; have K := a2 i c; rw [← r c]
   calc J (A (J (B (aa i c e))))
       = J ((A * star (B * aa i c)) e) := by
         change J (A (J ((B * aa i c) e))) = _
         rw [f _ (K5 V K)]; rfl
     _ = (B * aa i c * star A) e := by
         rw [f _ (K5 U (K8 (K5 V K))), Jm, K0]
     _ = B (J ((A * star (aa i c)) e)) := by
         rw [f _ (K5 U (K8 K)), Jm, K0]; rfl
     _ = B (J (A (J (aa i c e)))) := by
         rw [f _ K]; rfl
  let j : az d → az d := fun g => J (A (J (B g))); let k : az d → az d := fun g => B (J (A (J g)))
  have o : Continuous j := J.continuous.comp (A.continuous.comp (J.continuous.comp B.continuous))
  have n : Continuous k := B.continuous.comp (J.continuous.comp (A.continuous.comp J.continuous))
  have y : ∀ F : Fs d, ∀ g : az d, j (Finset.sum F (fun c => lp.single 2 c ((g : d → ℂ) c))) = k
   (Finset.sum F (fun c => lp.single 2 c ((g : d → ℂ) c))) := by
   intro F g
   induction F using Qa with
   | empty => simp [j, k]
   | @insert c F hc ih =>
    rw [Lc hc]
    have M : (lp.single 2 c ((g : d → ℂ) c) : az d) = ((g : d → ℂ) c) • (lp.single 2 c (1 : ℂ) : az
     d) := by
     exact (s1_lpSm c ((g : d → ℂ) c)).symm
    have Y : j (∑ x ∈ F, lp.single 2 x ((g : d → ℂ) x)) = k (∑ x ∈
     F, lp.single 2 x ((g : d → ℂ) x)) := ih
    have S : j (((g : d → ℂ) c) • lp.single 2 c (1 : ℂ) + ∑ x ∈ F, lp.single 2 x ((g : d → ℂ) x)) =
     ((g : d → ℂ) c) • j (lp.single 2 c (1 : ℂ)) + j (∑ x ∈ F, lp.single 2 x ((g : d → ℂ) x)) := by
     simp [j, map_add, map_smul, map_smulₛₗ]
    have Q : k (((g : d → ℂ) c) • lp.single 2 c (1 : ℂ) + ∑ x ∈ F, lp.single 2 x ((g : d → ℂ) x)) =
     ((g : d → ℂ) c) • k (lp.single 2 c (1 : ℂ)) + k (∑ x ∈ F, lp.single 2 x ((g : d → ℂ) x)) := by
     simp [k, map_add, map_smul, map_smulₛₗ]
    rw [M, S, Q, Y]; dsimp only [j, k]; rw [m c]
  intro g
  have q : HasSum (fun c : d => lp.single 2 c ((g : d → ℂ) c)) g := lp.hasSum_single (by norm_num) g
  exact tendsto_nhds_unique ((o.tendsto g).comp q)
   (((n.tendsto g).comp q).congr (fun F => (y F g).symm))
 exact ⟨by rw [a8o, lp.norm_single (by norm_num)]; norm_num, s, G, f, z⟩
private noncomputable def a8 {d : Type u} [AddCommGroup d] (i : a4 d) : STD (ay i) :=
 ⟨@a8o d _ (Classical.decEq d), bz i, (@a8p d _ (Classical.decEq d) i).1,
  (@a8p d _ (Classical.decEq d) i).2.1, (@a8p d _ (Classical.decEq d) i).2.2.1, cm i,
  (@a8p d _ (Classical.decEq d) i).2.2.2.1, (@a8p d _ (Classical.decEq d) i).2.2.2.2⟩
private lemma bF {a : Type u} [AddCommGroup a] (b : a4 a) (x : a) : ((a8 b).omega : a → ℂ) x =
 by classical exact if x = 0 then 1 else 0 := by
 classical
 change ((@lp.single a (fun _ => ℂ) _ (Classical.decEq a) 2 0 1) : a → ℂ) x = _
 rw [O9]; split_ifs with hx
 · subst hx; exact Pi.single_eq_same (M := fun _ : a => ℂ) 0 1
 · exact Pi.single_eq_of_ne (M := fun _ : a => ℂ) hx 1
private noncomputable def aq {c : Type u} [AddCommGroup c] (d : a4 c) (b a : c) : ℂ := d.val b a *
 cj (d.val a b)
private lemma s1_aaOm {e : Type u} [AddCommGroup e] (c : a4 e) (a : e) :
 aa c a (a8 c).omega = @lp.single e (fun _ => ℂ) _ (Classical.decEq e) 2 a (1 : ℂ) :=
 @s1_aaO e _ (Classical.decEq e) c a
private lemma s1_auOm {e : Type u} [AddCommGroup e] (c : a4 e) (a : e) :
 au c a (a8 c).omega = @lp.single e (fun _ => ℂ) _ (Classical.decEq e) 2 a (1 : ℂ) :=
 @s1_auO e _ (Classical.decEq e) c a
private lemma s1_trC {e : Type u} [AddCommGroup e] (c : a4 e) (S : Op (az e)) (a : e) :
 (S (a8 c).omega : e → ℂ) a = (a8 c).trace (star (aa c a) * S) := by
 classical
 change (S (a8 c).omega : e → ℂ) a = ⟪(a8 c).omega, (star (aa c a)) (S (a8 c).omega)⟫_ℂ
 rw [ar, Jj, s1_aaOm c a, lp.inner_single_left, RCLike.inner_apply, map_one, Jo]
private lemma bq {e : Type u} [AddCommGroup e] (c : a4 e) (b a : e) : aa c b * aa c a * star
 (aa c b) = aq c b a • aa c a := by
 have f : aa c b * aa c a = aq c b a • (aa c a * aa c b) := by
  rw [aP, aP, add_comm b a, Jp, aq]; refine Je (fun z : ℂ => z • aa c (a + b)) ?_
  have h := ax c a b; exact ((Jo _).symm.trans (Je (c.val b a * ·) h.symm)).trans (by ring)
 rw [f, Jh, Ja, (s1_aaU c b).1, Jo]
private lemma bY {e : Type u} [AddCommGroup e] [Infinite e] (d : a4 e)
 (l : ∀ a : e, a ≠ 0 → ∃ b : e, aq d b a ≠ 1) :
 IsII1Factor (ay d) (a8 d).trace := by
 classical
 let D := a8 d
 have F : IsFactor (ay d) := by
  have W : Nontrivial (az e) := ⟨⟨0, D.omega, fun h =>
   zero_ne_one ((norm_zero (E := az e)).symm.trans ((Je norm h).trans D.norm_omega))⟩⟩
  refine ⟨W, fun z hzm hzc => ?_⟩
  have hn : ∀ a : e, a ≠ 0 → (z D.omega : e → ℂ) a = 0 := fun a ha => by
   rcases l a ha with ⟨b, hb⟩
   have h1 : D.trace (star (aa d a) * z) =
    D.trace (aa d b * star (aa d a) * star (aa d b) * z) := by
    have hzb : z * aa d b = aa d b * z := (Jg.mp hzc _ (a2 d b)).symm
    symm; simp only [Ja]
    refine (D.trace_mul_comm (aa d b) (a2 d b) _ (K5 (K8 (a2 d a)) (K5 (K8 (a2 d b)) hzm))).trans ?_
    exact Je D.trace (by simp only [Ja, hzb]; rw [← Ja (star (aa d b)), (s1_aaU d b).2, Jn])
   have h2 : aa d b * star (aa d a) * star (aa d b) = cj (aq d b a) • star (aa d a) := by
    have h0 := Je star (bq d b a)
    rw [star_smul, RCLike.star_def, Jm, Jm, K0, ← Ja] at h0; exact h0
   rw [h2, Jh] at h1
   have h3 : (1 - cj (aq d b a)) * (z D.omega : e → ℂ) a = 0 := by
    rw [s1_trC d z a, sub_mul, Jn,
     ← (a7 D).2.2.1 (cj (aq d b a)) _ (K5 (K8 (a2 d a)) hzm), ← h1, sub_self]
   refine (mul_eq_zero.mp h3).resolve_left fun h0 => hb ?_
   have := Je cj (Na.mp h0).symm; rwa [map_one, RCLike.conj_conj] at this
  refine ⟨(z D.omega : e → ℂ) 0, Na.mp (bj D (K7 hzm ((ay d).toStarSubalgebra.smul_mem (K3 _) _))
   (lp.ext <| funext fun a => ?_))⟩
  change (z D.omega : e → ℂ) a - (z D.omega : e → ℂ) 0 * (a8o e : e → ℂ) a = 0
  rw [a8o, O9]; by_cases ha : a = 0
  · subst ha; rw [Pi.single_eq_same, Jo, sub_self]
  · rw [Pi.single_eq_of_ne ha, Js, Np]; exact hn a ha
 have hinf : ¬ FiniteDimensional ℂ (toSubmodule (ay d).toStarSubalgebra.toSubalgebra) := fun _ => by
  have hli : LinearIndependent ℂ (fun a : e =>
   (⟨aa d a, a2 d a⟩ : toSubmodule (ay d).toStarSubalgebra.toSubalgebra)) :=
   linearIndependent_iff'.mpr fun s cf h0 a ha => by
    have h1 : ((∑ g ∈ s, cf g • aa d g : Op (az e)) D.omega : e → ℂ) a = 0 := by
     have h2 := Je Subtype.val h0; rw [AddSubmonoidClass.coe_finsetSum] at h2
     exact Je (fun T : Op (az e) => (T D.omega : e → ℂ) a) h2
    simp only [D, sum_apply, smul_apply, s1_aaOm, lp.coeFn_sum, Finset.sum_apply] at h1
    rw [Jb a (fun g _ hg => by
     rw [lp.coeFn_smul, Pi.smul_apply, O9, Pi.single_eq_of_ne (O6 hg), O3, Js])
     (fun h => absurd ha h), lp.coeFn_smul, Pi.smul_apply, O9, Pi.single_eq_same, O3, Jo] at h1
    exact h1
  have := hli.finite; exact not_finite e
 exact ⟨F, hinf, a7 D⟩
private noncomputable abbrev bvu {l : Type u} [AddCommGroup l] (d : l ≃+ l) (j : l → ℂ)
 (e : ∀ a : l, ‖j a‖ = 1) : Op (az l) := ba d.toEquiv (fun x => j (d.symm x)) fun x => e (d.symm x)
private lemma bvp {l : Type u} [AddCommGroup l] (g : a4 l) (d : l ≃+ l)
 (N : ∀ a b : l, g.val (d a) (d b) = g.val a b) (j : l → ℂ) (e : ∀ a : l, ‖j a‖ = 1)
 (p : ∀ a b : l, j (a + b) = j a * j b) :
 let U := bvu d j e
 (∀ T ∈ ay g, U * T * star U ∈ ay g) ∧ (∀ T ∈ ay g, star U * T * U ∈ ay g) ∧
 star U * U = 1 ∧ U * star U = 1 := by
 let U : az l →L[ℂ] az l := bvu d j e
 have C : star U = ba d.toEquiv.symm (fun x => cj (j x)) (fun x => by rw [Qf, e]) := by
  simpa [U, bvu] using bn d.toEquiv (fun x => j (d.symm x)) (fun x => e (d.symm x))
 have i : U * star U = 1 := by
  ext y x; change (U ((star U) y) : l → ℂ) x = (y : l → ℂ) x; rw [C, aG, aG]
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.symm_symm, AddEquiv.coe_toEquiv,
   AddEquiv.coe_toEquiv_symm, AddEquiv.apply_symm_apply, ← Ja]
  rw [Kq, Kp, e, one_pow, Lv, Jn]
 have f : star U * U = 1 := by
  ext y x; change ((star U) (U y) : l → ℂ) x = (y : l → ℂ) x; rw [C, aG, aG]
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.symm_symm, AddEquiv.coe_toEquiv,
   AddEquiv.coe_toEquiv_symm, AddEquiv.symm_apply_apply, ← Ja]
  rw [Jq (cj _), Kq, Kp, e, one_pow, Lv, Jn]
 have k : ∀ a : l, U * aa g a * star U = j a • aa g (d a) := by
  intro a; ext y x; change (U (aa g a ((star U) y)) : l → ℂ) x = j a * (aa g (d a) y : l → ℂ) x
  rw [C, aG, av, aG, av]
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.symm_symm, AddEquiv.coe_toEquiv,
   AddEquiv.coe_toEquiv_symm]
  have A : d (d.symm x - a) = x - d a := by rw [map_sub, d.apply_symm_apply]
  have F : g.val a (d.symm x - a) = g.val (d a) (x - d a) := by
   rw [← N a (d.symm x - a), A]
  have G : j (d.symm x) * cj (j (d.symm x - a)) = j a := by
   have M : j (d.symm x) = j a * j (d.symm x - a) := by
    rw [← p, add_sub_cancel]
   rw [M, Ja, Kq, Kp, e, one_pow, Lv, Jo]
  rw [A, F]
  calc j (d.symm x) * (g.val (d a) (x - d a) *
        (cj (j (d.symm x - a)) * (y : l → ℂ) (x - d a)))
      = (j (d.symm x) * cj (j (d.symm x - a))) *
        (g.val (d a) (x - d a) * (y : l → ℂ) (x - d a)) := by ring
    _ = _ := by rw [G]
 have o : ∀ a : l, star U * aa g a * U = (cj (j (d.symm a))) • aa g (d.symm a) := by
  intro a; have h := k (d.symm a); rw [d.apply_symm_apply] at h
  calc star U * aa g a * U
      = (cj (j (d.symm a))) • (star U * (j (d.symm a) • aa g a) * U) := by
        rw [Ji, Jh, Jp, Jq, Kq, Kp, e, one_pow, Lv, K1]
    _ = (cj (j (d.symm a))) •
          (star U * (U * aa g (d.symm a) * star U) * U) := by rw [← h]
    _ = _ := by
        have J : star U * (U * aa g (d.symm a) * star U) * U = aa g (d.symm a) := by
          calc star U * (U * aa g (d.symm a) * star U) * U
              = (star U * U) * aa g (d.symm a) * (star U * U) := by simp only [Ja]
            _ = aa g (d.symm a) := by rw [f, Jn, Jo]
        rw [J]
 have s : ∀ T ∈ ay g, U * T * star U ∈ ay g := by
  intro T O z D
  have E : star U * z * U ∈ Set.centralizer (Set.range (aa g)) := by
   rintro _ ⟨a, rfl⟩; rw [bo] at D; have B := D (aa g (d a)) ⟨d a, rfl⟩
   have P : aa g a * star U = j a • (star U * aa g (d a)) := by
    have q := Je (fun L => star U * L) (k a); simpa only [← Ja, f, Jn, Ji] using q
   calc aa g a * (star U * z * U)
       = (aa g a * star U) * z * U := by simp only [Ja]
     _ = j a • (star U * (aa g (d a) * z) * U) := by
         rw [P]; simp only [Ja, Jh]
     _ = j a • (star U * z * (aa g (d a) * U)) := by
         rw [B]; simp only [Ja]
     _ = (star U * z * U) * aa g a := by
         have R : j a • (aa g (d a) * U) = U * aa g a := by
           have q := Je (fun L => L * U) (k a)
           simpa only [Ja, f, Jo, Jh] using q.symm
         rw [← Ji, R]; simp only [Ja]
  have S := O (star U * z * U) (Or.inl E); have q := Je (fun L => U * L * star U) S
  simp only [Ja] at q
  have w : U * (star U * (z * (U * (T * star U)))) = z * (U * T * star U) := by
   simp only [← Ja, i, Jn]
  have t : U * (T * (star U * (z * (U * star U)))) = (U * T * star U) * z := by
   rw [i, Jo]; simp only [Ja]
  rw [w, t] at q; exact q
 have r : ∀ T ∈ ay g, star U * T * U ∈ ay g := by
  intro T O z D
  have E : U * z * star U ∈ Set.centralizer (Set.range (aa g)) := by
   rintro _ ⟨a, rfl⟩; rw [bo] at D; have B := D (aa g (d.symm a)) ⟨d.symm a, rfl⟩; have H := o a
   have P : aa g a * U = cj (j (d.symm a)) • (U * aa g (d.symm a)) := by
    have q := Je (fun L => U * L) H
    simpa only [← Ja, i, Jn, Ji] using q
   have R : cj (j (d.symm a)) • (aa g (d.symm a) * star U) = star U * aa g a := by
    have q := Je (fun L => L * star U) H
    simpa only [Ja, i, Jo, Jh] using q.symm
   calc aa g a * (U * z * star U)
       = ((aa g a * U) * z) * star U := by simp only [Ja]
     _ = cj (j (d.symm a)) •
           (U * (aa g (d.symm a) * z) * star U) := by
         rw [P]; simp only [Ja, Jh]
     _ = U * z * (cj (j (d.symm a)) • (aa g (d.symm a) * star U)) := by
         rw [B]; simp [Ja]
     _ = (U * z * star U) * aa g a := by rw [R]; simp only [Ja]
  have q := Je (fun L => star U * L * U) (O (U * z * star U) (Or.inl E)); simp only [Ja] at q
  have w : star U * (U * (z * (star U * (T * U)))) = z * (star U * T * U) := by
   simp only [← Ja, f, Jn]
  have t : star U * (T * (U * (z * (star U * U)))) = (star U * T * U) * z := by
   rw [f, Jo]; simp only [Ja]
  rw [w, t] at q; exact q
 exact ⟨s, r, f, i⟩
private lemma bvm {l : Type u} [AddCommGroup l] (g : a4 l) (d : l ≃+ l)
 (N : ∀ a b : l, g.val (d a) (d b) = g.val a b) (j : l → ℂ) (e : ∀ a : l, ‖j a‖ = 1)
 (p : ∀ a b : l, j (a + b) = j a * j b) :
 let U := bvu d j e
 (∀ T : ay g, star U * (U * T.1 * star U) * U = T.1) ∧
 (∀ T : ay g, U * (star U * T.1 * U) * star U = T.1) ∧
 (∀ n m : ay g, U * (n.1 * m.1) * star U = (U * n.1 * star U) * (U * m.1 * star U)) ∧
 (∀ n m : ay g, U * (n.1 + m.1) * star U = U * n.1 * star U + U * m.1 * star U) ∧
 (∀ (c : ℂ) (T : ay g), U * (c • T.1) * star U = c • (U * T.1 * star U)) ∧
 ∀ T : ay g, U * star T.1 * star U = star (U * T.1 * star U) := by
 rcases bvp g d N j e p with ⟨_, _, f, i⟩
 refine ⟨fun T => ?_, fun T => ?_, fun n m => ?_, fun n m => by rw [N1, N2],
  fun c T => by rw [Ji, Jh], fun T => by simp only [Jm, K0, Ja]⟩
 · rw [← Ja, ← Ja, f, Jn, Ja, f, Jo]
 · rw [← Ja, ← Ja, i, Jn, Ja, i, Jo]
 · simp only [Ja]; rw [← Ja (star (bvu d j e)) (bvu d j e), f, Jn]
private noncomputable def bv {l : Type u} [AddCommGroup l] (g : a4 l) (d : l ≃+ l)
 (N : ∀ a b : l, g.val (d a) (d b) = g.val a b) (j : l → ℂ) (e : ∀ a : l, ‖j a‖ = 1)
 (p : ∀ a b : l, j (a + b) = j a * j b) : VAt (ay g) :=
 { toFun := fun T => ⟨bvu d j e * T.1 * star (bvu d j e), (bvp g d N j e p).1 T.1 T.2⟩
   invFun := fun T => ⟨star (bvu d j e) * T.1 * bvu d j e, (bvp g d N j e p).2.1 T.1 T.2⟩
   left_inv := fun T => Jf ((bvm g d N j e p).1 T)
   right_inv := fun T => Jf ((bvm g d N j e p).2.1 T)
   map_mul' := fun n m => Jf ((bvm g d N j e p).2.2.1 n m)
   map_add' := fun n m => Jf ((bvm g d N j e p).2.2.2.1 n m)
   map_smul' := fun c T => Jf ((bvm g d N j e p).2.2.2.2.1 c T)
   map_star' := fun T => Jf ((bvm g d N j e p).2.2.2.2.2 T) }
private lemma ch {g : Type u} [AddCommGroup g] (h : a4 g) (d : g ≃+ g) (l : ∀ a b :
 g, h.val (d a) (d b) = h.val a b)
 (f : g → ℂ) (c : ∀ a : g, ‖f a‖ = 1)
 (e : ∀ a b : g, f (a + b) = f a * f b) (a : g) :
 (bv h d l f c e ⟨aa h a, a2 h a⟩ : az g →L[ℂ] az g) = f a • aa h (d a) := by
 let U : az g →L[ℂ] az g := ba d.toEquiv (fun x => f (d.symm x)) (fun x => c (d.symm x))
 change U * aa h a * star U = f a • aa h (d a)
 have m : star U = ba d.toEquiv.symm (fun x => cj (f x)) (fun x => by rw [Qf, c]) := by
  simpa [U] using bn d.toEquiv (fun x => f (d.symm x)) (fun x => c (d.symm x))
 ext ξ x; change (U (aa h a ((star U) ξ)) : g → ℂ) x = f a * (aa h (d a) ξ : g → ℂ) x
 rw [m, aG, av, aG, av]
 simp only [AddEquiv.toEquiv_eq_coe, Equiv.symm_symm, AddEquiv.coe_toEquiv,
  AddEquiv.coe_toEquiv_symm]
 have i : d (d.symm x - a) = x - d a := by rw [map_sub, d.apply_symm_apply]
 have j : h.val a (d.symm x - a) = h.val (d a) (x - d a) := by
  rw [← l a (d.symm x - a), i]
 have k : f (d.symm x) * cj (f (d.symm x - a)) = f a := by
  rw [show f (d.symm x) = f a * f (d.symm x - a) by rw [← e, add_sub_cancel],
   Ja, Kq, Kp, c, one_pow,
   Lv, Jo]
 rw [i, j, ← k]; ring
private lemma b3 {g : Type u} [AddCommGroup g] (f : a4 g) (e : g ≃+ g) (m : ∀ a b :
 g, f.val (e a) (e b) = f.val a b)
 (i : g → ℂ) (c : ∀ a : g, ‖i a‖ = 1)
 (d : ∀ a b : g, i (a + b) = i a * i b) :
 TPA (a8 f).trace (bv f e m i c d) := by
 classical
 intro T; let U : az g →L[ℂ] az g := ba e.toEquiv (fun x => i (e.symm x)) (fun x => c (e.symm x))
 have l : i 0 = 1 := by
  have h := d 0 0; rw [Nl] at h
  have o : i 0 ≠ 0 := fun r => by
   have := c 0; rw [r, norm_zero] at this; norm_num
   at this
  exact mul_left_cancel₀ o (by rw [← h, Jo])
 have j : (star U) (a8 f).omega = (a8 f).omega := by
  have p := bn e.toEquiv (fun x => i (e.symm x)) (fun x => c (e.symm x))
  have q : (a8 f).omega = lp.single 2 (0 : g) (1 : ℂ) := rfl; rw [q]
  rw [show star U = _ from p]; ext x; rw [aG]
  simp only [AddEquiv.toEquiv_eq_coe, Equiv.symm_symm, AddEquiv.coe_toEquiv, O9]
  by_cases n : x = 0
  · subst n; simp [l]
  · have k : e x ≠ 0 := fun h => n (e.injective (by rwa [Nv])); simp [n, k]
 change ⟪(a8 f).omega, U (T.1 ((star U) (a8 f).omega))⟫_ℂ = ⟪(a8 f).omega, T.1 (a8 f).omega⟫_ℂ
 rw [← Jk, ← ar, j]
private lemma cg {i : Type u} [AddCommGroup i] (c : a4 i) (q : i ≃+ i) (cf : ∀ a b :
 i, c.val (q a) (q b) = c.val a b)
 (B : i → ℂ) (m : ∀ a : i, ‖B a‖ = 1)
 (z : ∀ a b : i, B (a + b) = B a * B b)
 (t : ∀ S : Fs i, ∃ a : i, (∀ s ∈ S, aq c s a = 1) ∧ (∀ s₁ ∈ S, ∀ s₂ ∈ S, q a - a ≠ s₁ - s₂)) :
 ¬ IsInnerAut (bv c q cf B m z) := by
 classical
 rintro ⟨W, dy, c2, Z, C⟩; let D := a8 c
 have X : ‖W D.omega‖ = 1 := by
  have h : ⟪W D.omega, W D.omega⟫_ℂ = 1 := by
   rw [← Jj, ← ar]; change ⟪D.omega, (star W * W) D.omega⟫_ℂ = 1
   rw [Z, one_apply_eq_self, inner_self_eq_norm_sq_to_K, D.norm_omega]; norm_num
  have w := Je Complex.re h; rw [inner_self_eq_norm_sq_to_K] at w
  have dw : ‖W D.omega‖ ^ 2 = 1 := by
   simpa [RCLike.ofReal_eq_complex_ofReal, sq] using w
  exact (sq_eq_sq₀ (Ko _) zero_le_one).mp (by simpa using dw)
 have Y : HasSum (fun s : i => lp.single 2 s ((W D.omega : i → ℂ) s)) (W D.omega) :=
  lp.hasSum_single (by norm_num) (W D.omega)
 rcases Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp Y (1 / 5 : ℝ) (by norm_num)) with ⟨S, hS⟩
 let f : az i := Finset.sum S (fun s => lp.single 2 s ((W D.omega : i → ℂ) s))
 have A : ‖W D.omega - f‖ < 1 / 5 := by
  rw [← dist_eq_norm, dist_comm]; exact hS S le_rfl
 let p : az i →L[ℂ] az i := Finset.sum S (fun s => ((W D.omega : i → ℂ) s) • aa c s)
 have K : ∀ g : i, aa c g D.omega = lp.single 2 g (1 : ℂ) := s1_aaOm c
 have o : p D.omega = f := by
  simp only [p, f, sum_apply, smul_apply, K]
  refine Jc rfl fun s _ => by
   exact s1_lpSm s ((W D.omega : i → ℂ) s)
 rcases t S with ⟨a, H, E⟩
 have r : p * aa c a = aa c a * p := by
  simp only [p, J7, J6, Jh, Ji]
  refine Jc rfl (fun s hs => ?_)
  congr 1; have Q := bq c s a; rw [H s hs, K1] at Q
  exact ((Je (· * aa c s) Q).symm.trans (by rw [Ja, (s1_aaU c s).2, Jo])).symm
 have l : ∀ (g : i) (v : az i), ‖aa c g v‖ ≤ ‖v‖ := s1_aaL c
 have n : ∀ T ∈ ay c, (T * aa c a) D.omega = au c a (T D.omega) := by
  intro T hT; have Q := Je (fun L : az i →L[ℂ] az i => L D.omega) ((Jg.mp (aY c a)) T hT)
  have am : au c a D.omega = aa c a D.omega := by
   exact (s1_auOm c a).trans (K a).symm
  change T (aa c a D.omega) = _; have hc' : T (au c a D.omega) = au c a (T D.omega) := Q; rwa [← am]
 have F : ∀ v : az i, ‖au c a v‖ ≤ ‖v‖ := fun v => by
  have db : ‖au c a‖ ≤ 1 := by
   delta au ba; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa using Ql ((au c a).le_opNorm v) (mul_le_mul_of_nonneg_right db (Ko v))
 have P : p ∈ ay c := K9 (fun s _ => (ay c).toStarSubalgebra.smul_mem (a2 c s) _)
 have hub : ‖(W * aa c a) D.omega - (aa c a * W) D.omega‖ < 2 / 5 := by
  have an : (p * aa c a) D.omega = (aa c a * p) D.omega := Je (fun L : az i →L[ℂ] az i => L D.omega)
   r
  have dv : ‖(W * aa c a) D.omega - (p * aa c a) D.omega‖ < 1 / 5 := by
   rw [← sub_apply, ← N0, n (W - p) (K7 dy P), sub_apply, o]; exact lt_of_le_of_lt (F _) A
  have be : ‖(aa c a * p) D.omega - (aa c a * W) D.omega‖ < 1 / 5 := by
   change ‖aa c a (p D.omega) - aa c a (W D.omega)‖ < 1 / 5; rw [← map_sub, o]
   refine lt_of_le_of_lt (l a _) ?_
   rwa [norm_sub_rev]
  calc ‖(W * aa c a) D.omega - (aa c a * W) D.omega‖
      = ‖((W * aa c a) D.omega - (p * aa c a) D.omega) + ((aa c a * p) D.omega - (aa c a * W)
          D.omega)‖ := by
        rw [an]; congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < 1 / 5 + 1 / 5 := add_lt_add dv be
    _ = 2 / 5 := by ring
 have G : W * aa c a = B a • (aa c (q a) * W) := by
  have Q := C ⟨aa c a, a2 c a⟩; rw [ch] at Q; have hm := Je (fun L => L * W) Q
  simp only [Ja, Z, Jo, Jh] at hm; exact hm.symm
 let e : az i := B a • aa c (q a) f; let d : az i := aa c a f
 have R : ⟪e, d⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  convert tsum_zero with x
  by_cases h1 : (e : i → ℂ) x = 0
  · simp [h1]
  · have h2 : (d : i → ℂ) x = 0 := by
     have cl : x - q a ∈ S := by
      by_contra as; apply h1
      simp only [e, f, lp.coeFn_smul, Pi.smul_apply, O3, av, lp.coeFn_sum, Finset.sum_apply, O9]
      have hz : (Finset.sum S fun s =>
       (Pi.single s ((W D.omega : i → ℂ) s) : i → ℂ) (x - q a)) = 0 :=
       Jd fun s hs => Pi.single_eq_of_ne' (fun N => as (by rwa [← N])) _
      rw [hz, Js, Js]
     have cs : x - a ∉ S := by
      intro dz; exact E (x - a) dz (x - q a) cl (by abel)
     simp only [d, f, av, lp.coeFn_sum, Finset.sum_apply, O9]
     have hz : (Finset.sum S fun s => (Pi.single s ((W D.omega : i → ℂ) s) : i → ℂ) (x - a)) = 0 :=
      Jd fun s hs => Pi.single_eq_of_ne' (fun N => cs (by rwa [← N])) _
     rw [hz, Js]
    simp [h2]
 have V : 4 / 5 ≤ ‖f‖ := by
  have ab : ‖W D.omega‖ ≤ ‖f‖ + ‖W D.omega - f‖ := by
   calc ‖W D.omega‖ = ‖f + (W D.omega - f)‖ := by congr 1; abel
     _ ≤ _ := norm_add_le _ _
  rw [X] at ab; exact (by norm_num : (4 : ℝ) / 5 = 1 - 1 / 5).trans_le
   ((sub_le_sub_left A.le 1).trans (sub_le_iff_le_add.mpr ab))
 have J : ‖f‖ ≤ ‖e - d‖ := by
  have dx : ‖e - d‖ ^ 2 = ‖e‖ ^ 2 + ‖d‖ ^ 2 := by
   have h := norm_sub_sq (𝕜 := ℂ) e d; simp only [R, Nv] at h; rw [h]; ring
  have U : ‖d‖ = ‖f‖ := s1_aaN c a f
  refine le_of_sq_le_sq ?_ (Ko (e - d)); rw [dx, U]; exact le_add_of_nonneg_left (Qi ‖e‖)
 have hlb : 2 / 5 < ‖(W * aa c a) D.omega - (aa c a * W) D.omega‖ := by
  rw [G]; let j : az i := B a • aa c (q a) (W D.omega); let k : az i := aa c a (W D.omega)
  change 2 / 5 < ‖j - k‖
  have he1 : ‖j - e‖ < 1 / 5 := by
   change ‖B a • aa c (q a) (W D.omega) - B a • aa c (q a) f‖ < 1 / 5
   rw [← N4, Ni, m, Jn, ← map_sub]; exact lt_of_le_of_lt (l (q a) _) A
  have he2 : ‖k - d‖ < 1 / 5 := by
   change ‖aa c a (W D.omega) - aa c a f‖ < 1 / 5; rw [← map_sub]; exact lt_of_le_of_lt (l a _) A
  have ab : ‖e - d‖ ≤ ‖j - k‖ + ‖j - e‖ + ‖k - d‖ := by
   calc ‖e - d‖ = ‖(j - k) - (j - e) + (k - d)‖ := by congr 1; abel
     _ ≤ ‖(j - k) - (j - e)‖ + ‖k - d‖ := norm_add_le _ _
     _ ≤ ‖j - k‖ + ‖j - e‖ + ‖k - d‖ := by
         exact add_le_add_left (norm_sub_le (j - k) (j - e)) _
  have h1 : (4 : ℝ) / 5 ≤ ‖j - k‖ + (‖j - e‖ + ‖k - d‖) :=
   (V.trans (J.trans ab)).trans_eq (add_assoc _ _ _)
  have h2 : ‖j - e‖ + ‖k - d‖ < 2 / 5 := (add_lt_add he1 he2).trans_eq (by norm_num)
  exact (by norm_num : (2 : ℝ) / 5 = 4 / 5 - 2 / 5).trans_lt
   ((sub_lt_sub_left h2 _).trans_le (sub_le_iff_le_add.mpr h1))
 exact (lt_self_iff_false _).mp (hlb.trans hub)
private abbrev aR (G : Type u) : Type u := (ℕ × G) →₀ (ZMod 2 × ZMod 2)
private noncomputable def bp (G : Type u) : a4 (aR G) where
 val x y := (-1 : ℂ) ^ (Finsupp.sum x (fun i p => (p.1 * (y i).2).val))
 norm_eq x y := by rw [Nk, norm_neg, norm_one, one_pow]
 zero_left _ := by simp
 zero_right x := by
  have g : Finsupp.sum x (fun i (p : ZMod 2 × ZMod 2) => (p.1 * (0 : ZMod 2)).val) = 0 := Jd
   (fun _ _ => by simp)
  change (-1 : ℂ) ^ Finsupp.sum x (fun i p => (p.1 * (0 : ZMod 2)).val) = 1
  rw [g, Ns]
 cocycle a b c := by
  classical
  have e : ∀ (u v : ZMod 2), (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val := by
   intro u v
   have hu := ZMod.val_lt u; have hv := ZMod.val_lt v; rw [ZMod.val_add]
   have g : u.val = 0 ∨ u.val = 1 := by omega
   have k : v.val = 0 ∨ v.val = 1 := by omega
   rcases g with g | g <;> rcases k with k | k <;> rw [g, k] <;> norm_num
  let S : Fs (ℕ × G) := a.support ∪ b.support ∪ c.support
  have d : ∀ (x y : aR G), x.support ⊆ S →
   (-1 : ℂ) ^ (Finsupp.sum x (fun i p => (p.1 * (y i).2).val)) =
    Finset.prod S (fun i => (-1 : ℂ) ^ ((x i).1 * (y i).2).val) := by
   intro x y l
   rw [Finsupp.sum, La l fun i _ m => by
    rw [Finsupp.notMem_support_iff.mp m]; simp]
   exact (Finset.prod_pow_eq_pow_sum _ _ _).symm
  have f : a.support ⊆ S := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have j : b.support ⊆ S := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have h : (a + b).support ⊆ S := Finset.Subset.trans Finsupp.support_add (Finset.union_subset f j)
  rw [d a b f, d (a + b) c h, d a (b + c) f, d b c j, ← Ou, ← Ou]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [Finsupp.add_apply, Prod.fst_add, Prod.snd_add, N2, N1, e]; ring
private noncomputable abbrev bH (G : Type u) : Type u := az (aR G)
private noncomputable abbrev b2 (G : Type u) : VNA (bH G) := ay (bp G)
private noncomputable abbrev bL (G : Type u) : STD (b2 G) := a8 (bp G)
private def dke (G : Type u) [Group G] (g : G) : ℕ × G ≃ ℕ × G :=
 Equiv.prodCongr (Equiv.refl ℕ) (Equiv.mulLeft g)
private lemma dki (G : Type u) [Group G] (g : G) (a b : aR G) :
 (bp G).val ((domLCongr (R := ℕ) (dke G g)).toAddEquiv a)
  ((domLCongr (R := ℕ) (dke G g)).toAddEquiv b) = (bp G).val a b := by
 change (-1 : ℂ) ^ (Finsupp.sum (equivMapDomain (dke G g) a)
  (fun i p => (p.1 * (equivMapDomain (dke G g) b i).2).val)) =
  (-1 : ℂ) ^ (Finsupp.sum a (fun i p => (p.1 * (b i).2).val))
 congr 1
 have c : (equivMapDomain (dke G g) a).support = a.support.map (dke G g).toEmbedding := by
  ext j; simp only [Jz, Lx, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨(dke G g).symm j, h, (dke G g).apply_symm_apply j⟩,
   by rintro ⟨i, k, rfl⟩; simpa using k⟩
 simp only [Finsupp.sum, c, Finset.sum_map, Equiv.coe_toEmbedding]
 exact Jc rfl fun _ _ => by simp
private noncomputable def dk (G : Type u) [Group G] (g : G) : VAt (b2 G) :=
 bv (bp G) (domLCongr (R := ℕ) (dke G g)).toAddEquiv (dki G g)
  (fun _ => 1) (fun _ => norm_one) (fun _ _ => (Jo 1).symm)
private noncomputable abbrev cz (G : Type u) [Group G] (g : G) : VAt (b2 G) := dk G g
private lemma cO (G : Type u) [Group G] : IsII1Factor (b2 G) (bL G).trace ∧
 IOA (bL G).trace (cz G) := by
 classical
 have be : Infinite (aR G) := Infinite.of_injective
  (fun k : ℕ => Finsupp.single (k, (1 : G)) ((1 : ZMod 2), (0 : ZMod 2)))
  (fun B Y h => by
   by_contra o; have m := Je (fun f : aR G => (f (B, (1 : G))).1) h
   have U : (Y, (1 : G)) ≠ (B, (1 : G)) := fun he => o (Prod.mk.inj he).1.symm
   simp [U] at m)
 have w : ∀ a : aR G, a ≠ 0 → ∃ b : aR G, aq (bp G) b a ≠ 1 := by
  intro a ha; rcases Finsupp.support_nonempty_iff.mpr ha with ⟨c, n⟩; have z : a c ≠ 0 := Jz.mp n
  let p : ZMod 2 × ZMod 2 := if (a c).2 ≠ 0 then (1, 0) else (0, 1)
  let b : aR G := Finsupp.single c p
  refine ⟨b, ?_⟩
  have J : (bp G).val b a = (-1 : ℂ) ^ (p.1 * (a c).2).val := by
   change (-1 : ℂ) ^ Finsupp.sum (Finsupp.single c p) (fun i q => (q.1 * (a i).2).val) = _
   rw [Jy (by simp)]
  have C : (bp G).val a b = (-1 : ℂ) ^ ((a c).1 * p.2).val := by
   change (-1 : ℂ) ^ Finsupp.sum a (fun i q => (q.1 * (b i).2).val) = _
   rw [Finsupp.sum, Jb c]
   · simp [b]
   · intro i _ hi; rw [Finsupp.single_eq_of_ne (b := p) hi]; simp
   · intro h; exact absurd n h
  simp only [aq, J, C, map_pow, map_neg, RingHom.map_one]
  by_cases A : (a c).2 ≠ 0
  · have M : (a c).2 = 1 := by
     have am := ZMod.val_lt (a c).2
     have ab : (a c).2.val ≠ 0 := fun X => A ((ZMod.val_eq_zero _).mp X)
     have l : (a c).2.val = 1 := by omega
     rw [← ZMod.natCast_zmod_val (a c).2, l]; rfl
    have l : (p.1 * (a c).2).val = 1 := by simp [p, M]; rfl
    have F : ((a c).1 * p.2).val = 0 := by simp [p, A]
    rw [l, F]; norm_num
  · have A := not_not.mp A; have Z : (a c).1 ≠ 0 := fun Z => z (Qb Z A)
    have W : (a c).1 = 1 := by
     have am := ZMod.val_lt (a c).1
     have ab : (a c).1.val ≠ 0 := fun X => Z ((ZMod.val_eq_zero _).mp X)
     have l : (a c).1.val = 1 := by omega
     rw [← ZMod.natCast_zmod_val (a c).1, l]; rfl
    have l : ((a c).1 * p.2).val = 1 := by simp [p, A, W]; rfl
    have F : (p.1 * (a c).2).val = 0 := by simp [p, A]
    rw [l, F]; norm_num
 have Q : IsII1Factor (b2 G) (bL G).trace := bY (bp G) w
 let d : G → (ℕ × G ≃ ℕ × G) := fun g =>
  { toFun := fun p => (p.1, g * p.2)
    invFun := fun p => (p.1, g⁻¹ * p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
 let e : G → (Op (bH G)) := fun g => ba ((domLCongr (R := ℕ) (d g)).toAddEquiv.toEquiv) (fun _ => 1)
  (fun _ => norm_one)
 have r : ∀ (g : G) (T : b2 G), (cz G g T : Op (bH G)) = e g * T.1 * star (e g) := fun _ _ => rfl
 have as : e 1 = 1 := by
  ext L x; change (1 : ℂ) * (L : aR G → ℂ) _ = (L : aR G → ℂ) x
  rw [Jn]; refine Je (L : aR G → ℂ) (Finsupp.ext fun ⟨k, h⟩ => ?_)
  simp [Finsupp.domLCongr_apply, d]
 have D : ∀ g₁ g₂ : G, e (g₁ * g₂) = e g₁ * e g₂ := by
  intro g₁ g₂; ext L x; change (1 : ℂ) * (L : aR G → ℂ) _ = (1 : ℂ) * ((1 : ℂ) * (L : aR G → ℂ) _)
  simp only [Jn]; refine Je (L : aR G → ℂ) (Finsupp.ext fun ⟨k, h⟩ => ?_)
  simp [Finsupp.domLCongr_apply, d, Ja]
 refine ⟨Q, ?_, ?_, ?_, ?_⟩
 · intro T; apply Jf; rw [r, as, N5, Jn, Jo]
 · intro g₁ g₂ T; apply Jf
   change e (g₁ * g₂) * T.1 * star (e (g₁ * g₂)) = e g₁ * (e g₂ * T.1 * star (e g₂)) * star (e g₁)
   rw [D, Jm]; simp only [Ja]
 · intro g
   exact b3 (bp G) _ (dki G g) (fun _ => 1) (fun _ => norm_one) (fun _ _ => (Jo 1).symm)
 · intro g hg
   refine cg (bp G) _ (dki G g) (fun _ => 1) (fun _ => norm_one)
    (fun _ _ => (Jo 1).symm) (fun S => ?_)
   let K : ℕ := 1 + Finset.sup S (fun s => Finset.sup s.support Prod.fst)
   have j : ∀ s ∈ S, ∀ h : G, s (K, h) = 0 := by
    intro s hs h; by_contra o; have V : (K, h) ∈ s.support := Jz.mpr o
    have bi : K ≤ Finset.sup s.support Prod.fst := Finset.le_sup (f := Prod.fst) V
    have cb : Finset.sup s.support Prod.fst ≤ Finset.sup S (fun t => Finset.sup t.support Prod.fst)
     :=
     Finset.le_sup (f := fun t : aR G => Finset.sup t.support Prod.fst) hs
    omega
   let a : aR G := Finsupp.single (K, (1 : G)) ((1 : ZMod 2), (0 : ZMod 2))
   refine ⟨a, ?_, ?_⟩
   · intro s hs
     have Z : (bp G).val s a = 1 := by
      change (-1 : ℂ) ^ Finsupp.sum s (fun i q => (q.1 * (a i).2).val) = 1
      have X : Finsupp.sum s (fun i q => (q.1 * (a i).2).val) = 0 := Jd (fun i _ => by
       by_cases hi : i = (K, (1 : G))
       · subst hi; simp [a]
       · have h0 : a i = 0 := Finsupp.single_eq_of_ne (b := ((1 : ZMod 2), (0 : ZMod 2))) hi
         simp [h0])
      rw [X, Ns]
     have A : (bp G).val a s = 1 := by
      change (-1 : ℂ) ^ Finsupp.sum a (fun i q => (q.1 * (s i).2).val) = 1
      simp [a, Finsupp.sum_single_index, j s hs 1]
     simp [aq, Z, A]
   · intro N E P H an; have m := Je (fun f : aR G => (f (K, g)).1) an
     simp only [Finsupp.coe_sub, Pi.sub_apply, Prod.fst_sub, j N E g, j P H g, Nn] at m
     have O : (a (K, g)).1 = 0 := by
      have o : (K, (1 : G)) ≠ (K, g) := fun he => hg (Prod.mk.inj he).2.symm
      have h0 : a (K, g) = 0 := Finsupp.single_eq_of_ne (b := ((1 : ZMod 2), (0 : ZMod 2))) o.symm
      simp [h0]
     have y : (((domLCongr (R := ℕ) (d g)).toAddEquiv a) (K, g)).1 = 1 := by
      simp [a, d, Finsupp.domLCongr_apply]
     change (((domLCongr (R := ℕ) (d g)).toAddEquiv a) (K, g)).1 - (a (K, g)).1 = 0 at m
     rw [y, O, Np] at m; exact Nb m
private abbrev bd (m : ℕ) : Type := Option (ZMod m × ℕ)
private def aC (m : ℕ) : bd m → bd m → ZMod m
 | none, some (_, 0) => 1
 | some (j₁, k₁), some (j₂, k₂) => if j₁ = j₂ ∧ k₂ = k₁ + 1 then 1 else 0
 | _, _ => 0
private noncomputable def a5 (m : ℕ) : ℂ := exp ((2 * pi / (m : ℝ) : ℝ) * I)
private lemma bQ (m : ℕ) : ‖a5 m‖ = 1 := Ls _
private lemma cS (m : ℕ) : a5 m ^ m = 1 := by
 by_cases a : m = 0
 · subst a; simp
 · rw [a5, ← Ox]
   have h : (m : ℂ) * (((2 * pi / (m : ℝ) : ℝ) : ℂ) * I) = 2 * pi * I := by
    have b : (m : ℂ) ≠ 0 := Og.mpr a
    push_cast; field_simp
   rw [h, Complex.exp_two_pi_mul_I]
private lemma bf {m : ℕ} [NeZero m] (a b : ZMod m) :
 a5 m ^ (a + b).val = a5 m ^ a.val * a5 m ^ b.val := by
 rw [← Nt, ZMod.val_add]
 have c : a.val + b.val = m * ((a.val + b.val) / m) + (a.val + b.val) % m := (O5 (a.val + b.val)
  m).symm
 conv_rhs => rw [c, Nt, Nu, cS, one_pow, Jn]
private lemma cM {m k : ℕ} (b : 0 < k) (f : k < m) : a5 m ^ k ≠ 1 := by
 rw [a5, ← Ox]; intro h; rw [exp_eq_one_iff] at h; rcases h with ⟨n, p⟩
 have a : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Qm b f)
 have i : (k : ℝ) * (2 * pi / (m : ℝ)) = (n : ℝ) * (2 * pi) := by
  have d : (((k : ℝ) * (2 * pi / (m : ℝ)) : ℝ) : ℂ) * I = (((n : ℝ) * (2 * pi) : ℝ) : ℂ) * I := by
   push_cast at p ⊢; linear_combination p
  exact_mod_cast mul_right_cancel₀ I_ne_zero d
 have o : (0 : ℝ) < 2 * pi := by positivity
 have e : (k : ℝ) / (m : ℝ) = (n : ℝ) := by
  have q : ((k : ℝ) / (m : ℝ)) * (2 * pi) = (n : ℝ) * (2 * pi) := by
   rw [← i]; ring
  exact mul_right_cancel₀ o.ne' q
 have g : (0 : ℝ) < (n : ℝ) := by rw [← e]; exact Qk (Nat.cast_pos.mpr b) a
 have c : (n : ℝ) < 1 := by
  rw [← e, div_lt_one a]; exact Nat.cast_lt.mpr f
 have j : (0 : ℤ) < n := by exact_mod_cast g
 have l : n < (1 : ℤ) := by exact_mod_cast c
 omega
private abbrev aw (m : ℕ) : Type := bd m →₀ ZMod m
private noncomputable def aO {m : ℕ} [NeZero m] (x y : aw m) : ZMod m :=
 Finsupp.sum x (fun v a => Finsupp.sum y (fun w b => a * b * aC m v w))
private lemma df {m : ℕ} [NeZero m] (c a y : aw m) : aO (c + a) y = aO c y + aO a y := by
 classical
 let S : Fs (bd m) := c.support ∪ a.support
 have d : ∀ z : aw m, z.support ⊆ S → aO z y = Finset.sum S (fun v =>
  Finsupp.sum y (fun w b => z v * b * aC m v w)) := by
  intro z e
  refine La e (fun v _ f => ?_)
  rw [Finsupp.notMem_support_iff.mp f]; exact Jd (fun _ _ => by simp)
 rw [d (c + a) Finsupp.support_add, d c Finset.subset_union_left, d a Finset.subset_union_right,
  ← N9]
 refine Jc rfl (fun v _ => ?_)
 simp only [Finsupp.sum, ← N9]
 refine Jc rfl (fun w _ => ?_)
 simp only [Finsupp.add_apply]; ring
private lemma cY {m : ℕ} [NeZero m] (x b c : aw m) : aO x (b + c) = aO x b + aO x c := by
 classical
 let S : Fs (bd m) := b.support ∪ c.support
 have d : ∀ z : aw m, z.support ⊆ S → aO x z = Finsupp.sum x (fun v a =>
  Finset.sum S (fun w => a * z w * aC m v w)) := by
  intro z e
  refine Jc rfl (fun v _ => La e (fun w _ f => ?_))
  rw [Finsupp.notMem_support_iff.mp f]; simp
 rw [d (b + c) Finsupp.support_add, d b Finset.subset_union_left, d c Finset.subset_union_right]
 change Finset.sum x.support _ = Finset.sum x.support _ + Finset.sum x.support _; rw [← N9]
 refine Jc rfl (fun v _ => ?_)
 rw [← N9]
 refine Jc rfl (fun w _ => ?_)
 simp only [Finsupp.add_apply]; ring
private noncomputable def al (m : ℕ) [NeZero m] : a4 (aw m) where
 val x y := a5 m ^ (aO x y).val
 norm_eq _ _ := by rw [Nk, bQ, one_pow]
 zero_left _ := by simp [aO]
 zero_right x := by
  have d : aO x 0 = 0 := Jd (fun _ _ => by simp)
  simp [d]
 cocycle a b c := by
  simp only [← bf, df, cY]
  congr 2; ring
private noncomputable abbrev aA (m : ℕ) : Type := az (aw m)
private noncomputable abbrev aL (m : ℕ) [NeZero m] : VNA (aA m) := ay (al m)
private noncomputable abbrev aW (m : ℕ) [NeZero m] : STD (aL m) := a8 (al m)
private noncomputable abbrev ae (m : ℕ) [NeZero m] : Op (aA m) := aa (al m) (Finsupp.single none 1)
private def a9 (m : ℕ) : bd m ≃ bd m where
 toFun
  | none => none
  | some (j, k) => some (j + 1, k)
 invFun
  | none => none
  | some (j, k) => some (j - 1, k)
 left_inv v := by rcases v with _ | ⟨j, k⟩ <;> simp
 right_inv v := by rcases v with _ | ⟨j, k⟩ <;> simp
private lemma cB (m : ℕ) (v w : bd m) : aC m (a9 m v) (a9 m w) = aC m v w := by
 rcases v with _ | ⟨c, d⟩ <;> rcases w with _ | ⟨b, a⟩
 · rfl
 · rcases a with _ | a <;> rfl
 · rfl
 · simp [a9, aC]
private lemma dqi (m : ℕ) [NeZero m] (a b : aw m) :
 (al m).val ((domLCongr (R := ℕ) (a9 m)).toAddEquiv a)
  ((domLCongr (R := ℕ) (a9 m)).toAddEquiv b) = (al m).val a b := by
 change a5 m ^ (aO (equivMapDomain (a9 m) a) (equivMapDomain (a9 m) b)).val = a5 m ^ (aO a b).val
 congr 2
 have f : ∀ c : aw m, (equivMapDomain (a9 m) c).support =
  c.support.map (a9 m).toEmbedding := fun c => by
  ext u; simp only [Jz, Lx, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨(a9 m).symm u, h, (a9 m).apply_symm_apply u⟩,
   by rintro ⟨v, k, rfl⟩; simpa using k⟩
 simp only [aO, Finsupp.sum, f, Finset.sum_map, Equiv.coe_toEmbedding, Lx, (a9 m).symm_apply_apply,
  cB]
private noncomputable def dqg (m : ℕ) (a : aw m) : ℂ := a5 m ^ (a none + a (some (0, 0))).val
private lemma dqd (m : ℕ) [NeZero m] (a : aw m) : ‖dqg m a‖ = 1 := by rw [dqg, Nk, bQ, one_pow]
private lemma dqe (m : ℕ) [NeZero m] (a b : aw m) : dqg m (a + b) = dqg m a * dqg m b := by
 simp only [dqg, Finsupp.add_apply, ← bf]; congr 2; ring
private noncomputable def aB (m : ℕ) [NeZero m] : VAt (aL m) :=
 bv (al m) (domLCongr (R := ℕ) (a9 m)).toAddEquiv (dqi m) (dqg m) (dqd m) (dqe m)
private lemma ct {E : Type u} [NACG E] [IPS E] [CSp E] {M : VNA E} (c : VAt M)
 (a b : M.toStarSubalgebra) (L : Op E) (z : ℂ)
 (f : ‖z‖ = 1) (e : (c a).1 = z • L) :
 star L * (c b).1 = (c (star (cj z • a) * b)).1 := by
 have d : (c (cj z • a)).1 = L := by
  rw [Kx]; change cj z • (c a).1 = L; rw [e, Jp, Jq, Kq, Kp, f, one_pow, Lv, K1]
 rw [Ku, Kv]; exact Je (fun S => star S * (c b).1) d.symm
private lemma cT (m : ℕ) (hm : 2 ≤ m) [NeZero m] (cf : TPA (aW m).trace (aB m)) (B : aw m ≃+ aw m)
 (h1 : ∀ a b, (al m).val (B a) (B b) = (al m).val a b)
 (l : ∀ (r : ℕ) (j : ZMod m) (k : ℕ) (c : ZMod m),
  (B^[r]) (Finsupp.single (some (j, k)) c) = Finsupp.single (some (j + (r : ZMod m), k)) c)
 (q : ∀ (r : ℕ) (a b : aw m), (B^[r]) (a + b) = (B^[r]) a + (B^[r]) b)
 (_hcomm_single : ∀ (a : aw m) (w : bd m), aq (al m) (Finsupp.single w 1) a = a5 m ^
  (Finsupp.sum a (fun v c => c * (aC m w v - aC m v w))).val)
 (p : ∀ (r : ℕ) (a : aw m), (((aB m) ^ r) ⟨aa (al m) a, a2 _ a⟩ : Op (aA m)) = (Finset.prod
  (range r) (fun t =>
   let b := (B^[t]) a
   a5 m ^ (b none + b (some (0, 0))).val)) • aa (al m) ((B^[r]) a)) :
 ∀ j : ℕ, 1 ≤ j → j < m → ¬ IsInnerAut ((aB m) ^ j) := by
 classical
 have : Infinite (aw m) := Infinite.of_injective
  (fun k : ℕ => Finsupp.single (some ((0 : ZMod m), k)) (1 : ZMod m)) fun as da h => by
   by_contra V; have C := Je (fun f : aw m => f (some (0, as))) h
   have U : (1 : ZMod m) ≠ 0 := fun hz => by
    have := (ZMod.val_eq_zero (1 : ZMod m)).mpr hz
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
   simp [Ne.symm V, U] at C
 let η : aw m → ℂ := fun a => a5 m ^ (a none + a (some (0, 0))).val
 let e : ℕ → aw m → ℂ := fun r a => Finset.prod (range r) (fun t => η ((B^[t]) a)); intro j hj1 cl
 let A : aw m ≃+ aw m :=
  { toFun := B^[j]
    invFun := B.symm^[j]
    left_inv := fun a => by
     have : ∀ r x, (B.symm^[r]) ((B^[r]) x) = x := fun r => by
      induction r with
      | zero => intro x; rfl
      | succ r ih => intro x; rw [Ly (B.symm),
        Lz B, B.symm_apply_apply, ih]
     exact this j a
    right_inv := fun a => by
     have : ∀ r x, (B^[r]) ((B.symm^[r]) x) = x := fun r => by
      induction r with
      | zero => intro x; rfl
      | succ r ih => intro x; rw [Ly B,
        Lz (B.symm), B.apply_symm_apply, ih]
     exact this j a
    map_add' := q j }
 have E : ∀ a b : aw m, (al m).val (A a) (A b) = (al m).val a b := by
  have : ∀ r a b, (al m).val ((B^[r]) a) ((B^[r]) b) = (al m).val a b := by
   intro r; induction r with
   | zero => simp
   | succ r ih => intro a b; rw [Lz, Lz,
     h1, ih]
  exact this j
 have g : ∀ a, ‖e j a‖ = 1 := fun a => by
  simp only [e, norm_prod]; exact Finset.prod_eq_one (fun _ _ => by simp [η, norm_pow, bQ])
 have o : ∀ a b, e j (a + b) = e j a * e j b := fun a b => by
  simp only [e, ← Ou]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  rw [q]
  simp only [η, Finsupp.add_apply, ← bf]; congr 2; ring
 let z := bv (al m) A E (e j) g o
 have db : ¬ IsInnerAut z := by
  refine cg (al m) A E (e j) g o (fun S => ?_)
  let n : bd m → ℕ := fun v => match v with | none => 0 | some (_, k) => k
  let K : ℕ := 2 + Finset.sup S (fun s => Finset.sup s.support n)
  have y : ∀ s ∈ S, ∀ (i : ZMod m) (d : ℕ), K - 1 ≤ d → s (some (i, d)) = 0 := by
   intro s hs i d hd; by_contra V; have Z : some (i, d) ∈ s.support := Jz.mpr V
   have h1 : d ≤ Finset.sup s.support n := Finset.le_sup (f := n) Z
   have h2 : Finset.sup s.support n ≤ Finset.sup S (fun t => Finset.sup t.support n) :=
    Finset.le_sup (f := fun t : aw m => Finset.sup t.support n) hs
   omega
  let a : aw m := Finsupp.single (some ((0 : ZMod m), K)) 1
  refine ⟨a, ?_, ?_⟩
  · intro s hs
    have h1 : aO s a = 0 := by
     refine Jd (fun v J => ?_)
     change (Finsupp.sum a fun w d => s v * d * aC m v w) = 0
     dsimp only [a]; rw [Jy (by simp)]; rcases v with _ | ⟨i, d⟩
     · have c2 : K ≠ 0 := by omega
       simp [aC, c2]
     · by_cases hd : K = d + 1
       · have : s (some (i, d)) = 0 := y s hs i d (by omega); exact absurd this (Jz.mp J)
       · simp [aC, hd]
    have h2 : aO a s = 0 := by
     simp only [aO, a]; rw [Jy (by simp)]
     refine Jd (fun v J => ?_)
     rcases v with _ | ⟨i, d⟩
     · simp [aC]
     · by_cases hd : d = K + 1
       · have : s (some (i, d)) = 0 := y s hs i d (by omega); exact absurd this (Jz.mp J)
       · simp [aC, hd]
    simp [aq, al, h1, h2]
  · intro X Q Y W cb; have C := Je (fun f : aw m => f (some ((j : ZMod m), K))) cb
    simp only [Finsupp.coe_sub, Pi.sub_apply, y X Q _ K (by omega), y Y W _ K (by omega), Nn] at C
    have M : (A a) = Finsupp.single (some ((j : ZMod m), K)) 1 := by
     have h0 := l j 0 K 1; rw [Nm] at h0; exact h0
    have L : (j : ZMod m) ≠ 0 := by
     intro hz; have J := Je ZMod.val hz
     rw [ZMod.val_natCast, Nat.mod_eq_of_lt cl, ZMod.val_zero] at J; omega
    have N : (some ((0 : ZMod m), K) : bd m) ≠ some ((j : ZMod m), K) := by
     simp [L.symm]
    rw [M] at C; simp only [a, Finsupp.single_eq_same, Finsupp.single_eq_of_ne N.symm] at C
    have U : (1 : ZMod m) ≠ 0 := by
     intro hz; have J := Je ZMod.val hz
     rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at J; omega
    rw [Np] at C; exact U C
 have H : (aB m) ^ j = z := by
  ext T
  have F : ∀ a : aw m, (((aB m) ^ j) ⟨aa (al m) a, a2 _ a⟩).1 = (z ⟨aa (al m) a, a2 _ a⟩).1 := by
   intro a; rw [p j a]; exact (ch (al m) A E (e j) g o a).symm
  let D := aW m
  have P : TPA D.trace ((aB m) ^ j) := by
   have : ∀ r : ℕ, TPA D.trace ((aB m) ^ r) := by
    intro r; induction r with
    | zero => intro S; rfl
    | succ r ih => intro S; rw [Nr]; exact (cf _).trans (ih S)
   exact this j
  have G : TPA D.trace z := b3 (al m) A E (e j) g o
  have O : ((((aB m) ^ j) T).1 - (z T).1) D.omega = 0 := by
   ext b
   have an : ∀ S ∈ aL m, (S D.omega : aw m → ℂ) b = D.trace (star (aa (al m) b) * S) := by
    intro S _
    exact s1_trC (al m) S b
   change (((((aB m) ^ j) T).1 D.omega : aw m → ℂ) b) - (((z T).1 D.omega : aw m → ℂ) b) = 0
   rw [an _ (((aB m) ^ j) T).2, an _ (z T).2, Na]; let a : aw m := (A.symm) b
   let ga : (aL m).toStarSubalgebra := ⟨aa (al m) a, a2 _ a⟩
   have am : (((aB m) ^ j) ga).1 = e j a • aa (al m) b := by
    rw [p j a, show (B^[j]) a = b from A.apply_symm_apply b]
   have cs : (z ga).1 = e j a • aa (al m) b := (F a).symm.trans am
   rw [ct ((aB m) ^ j) ga T _ _ (g a) am, ct z ga T _ _ (g a) cs, P, G]
  rw [Na.mp (bj D (K7 (((aB m) ^ j) T).2 (z T).2) O)]
 rwa [H]
private lemma cQ (m : ℕ) (hm : 2 ≤ m) :
 have : NeZero m := ⟨by omega⟩
 IsII1Factor (aL m) (aW m).trace ∧
 TPA (aW m).trace (aB m) ∧
 (ae m ∈ aL m ∧ ae m * star (ae m) = 1 ∧ star (ae m) * ae m = 1) ∧
 (∀ T : (aL m).toStarSubalgebra, (((aB m) ^ m) T : Op (aA m)) = ae m * (T : Op (aA m)) *
  star (ae m)) ∧
 ((aB m ⟨ae m, a2 (al m) _⟩ : Op (aA m)) = a5 m • ae m) ∧
 (∀ j : ℕ, 1 ≤ j → j < m → ¬ IsInnerAut ((aB m) ^ j)) := by
 classical
 have : NeZero m := ⟨by omega⟩; have dI : 0 < m := by omega
 have : Infinite (aw m) := Infinite.of_injective
  (fun k : ℕ => Finsupp.single (some ((0 : ZMod m), k)) (1 : ZMod m))
  (fun cl d7 h => by
   by_contra H; have dM := Je (fun f : aw m => f (some (0, cl))) h
   have d6 : (some ((0 : ZMod m), d7) : bd m) ≠ some (0, cl) := by simp [Ne.symm
    H]
   have dQ : (1 : ZMod m) ≠ 0 := by
    intro hz; have := (ZMod.val_eq_zero (1 : ZMod m)).mpr hz
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
   simp [d6, dQ] at dM)
 have g : ∀ (a : aw m) (w : bd m), aq (al m) (Finsupp.single w 1) a = a5 m ^
  (Finsupp.sum a (fun v c => c * (aC m w v - aC m v w))).val := by
  intro a w
  have h1 : aO (Finsupp.single w 1) a = Finsupp.sum a (fun v c => c * aC m w v) := by
   simp only [aO]; rw [Jy (by simp)]
   refine Jc rfl (fun v _ => by ring)
  have h2 : aO a (Finsupp.single w 1) = Finsupp.sum a (fun v c => c * aC m v w) := by
   simp only [aO]
   refine Jc rfl (fun v _ => ?_)
   change (Finsupp.single w (1 : ZMod m)).sum _ = _
   rw [Jy (by simp)]; ring
  have dz : ∀ z : ZMod m, cj (a5 m ^ z.val) = a5 m ^ (-z).val := by
   intro z
   have dy : a5 m ^ (-z).val * a5 m ^ z.val = 1 := by
    rw [← bf, neg_add_cancel, ZMod.val_zero, Ns]
   have dJ : cj (a5 m ^ z.val) * a5 m ^ z.val = 1 := by
    rw [Jq, Kq, Kp, Nk, bQ]; norm_num
   have dT : a5 m ^ z.val ≠ 0 := fun h0 => by
    have := Nk (a5 m) z.val; rw [h0, norm_zero, bQ,
    one_pow] at this; norm_num at this
   exact mul_right_cancel₀ dT (by rw [dJ, dy])
  simp only [aq, al, h1, h2, dz, ← bf]; congr 2
  change (Finset.sum a.support _) + -(Finset.sum a.support _) = Finset.sum a.support _
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Jc rfl (fun v _ => by ring)
 have G : ∀ z : ZMod m, z ≠ 0 → a5 m ^ z.val ≠ 1 :=
  fun z hz => cM (Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)) (ZMod.val_lt z)
 have ab : ∀ a : aw m, a ≠ 0 → ∃ b : aw m, aq (al m) b a ≠ 1 := by
  intro a ha; let A : Fs (bd m) := a.support.filter (fun v => v.isSome = true)
  by_cases P : A.Nonempty
  · let dv : bd m → ℕ := fun v => match v with | none => 0 | some (_, k) => k
    rcases Finset.exists_max_image A dv P with ⟨dB, N, dA⟩; have cb := (Kt.mp N).2
    rcases dB with _ | ⟨J, q⟩
    · simp at cb
    · have c2 : a (some (J, q)) ≠ 0 := Jz.mp (Kt.mp N).1
      refine ⟨Finsupp.single (some (J, q + 1)) 1, ?_⟩
      rw [g]
      refine G _ ?_
      rw [Finsupp.sum, Jb (some (J, q))]
      · have dO : q ≠ q + 1 + 1 := by omega
        simp [aC, dO, c2]
      · intro v db H; rcases v with _ | ⟨j, k⟩
        · simp [aC]
        · have hk : k ≤ q := dA (some (j, k)) (Kt.mpr ⟨db, rfl⟩)
          have h1 : ¬ (J = j ∧ k = q + 1 + 1) := by omega
          have h2 : ¬ (j = J ∧ q + 1 = k + 1) := by
           rintro ⟨rfl, he⟩; exact H (by simp [show k = q by omega])
          have dL : ¬ (j = J ∧ q = k) := fun ⟨hj, d4⟩ => H (by simp [hj, d4])
          simp only [aC, h1, ↓reduceIte]; rw [if_neg (fun ⟨hj, d4⟩ => dL ⟨hj, by omega⟩), Np, Js]
      · intro h; exact absurd (Kt.mp N).1 h
  · rw [Finset.not_nonempty_iff_eq_empty] at P
    have Y : a none ≠ 0 := by
     intro h0; apply ha; ext v; rcases v with _ | ⟨j, k⟩
     · exact h0
     · by_contra H; have : some (j, k) ∈ A := Kt.mpr ⟨Jz.mpr H, rfl⟩
       rw [P] at this; simp at this
    refine ⟨Finsupp.single (some (0, 0)) 1, ?_⟩
    rw [g]
    refine G _ ?_
    rw [Finsupp.sum, Jb none]
    · simp [aC, Y]
    · intro v db H; rcases v with _ | ⟨j, k⟩
      · exact absurd rfl H
      · have : some (j, k) ∈ A := Kt.mpr ⟨db, rfl⟩
        rw [P] at this; simp at this
    · intro h; exact absurd (Jz.mpr Y) h
 have d5 : IsII1Factor (aL m) (aW m).trace := bY (al m) ab
 have dw : TPA (aW m).trace (aB m) :=
  b3 (al m) (domLCongr (R := ℕ) (a9 m)).toAddEquiv (dqi m) (dqg m) (dqd m) (dqe m)
 have d : ae m ∈ aL m := a2 (al m) _
 have B : ae m * star (ae m) = 1 := (s1_aaU (al m) _).1
 have C : star (ae m) * ae m = 1 := (s1_aaU (al m) _).2
 let s : aw m ≃+ aw m := (domLCongr (R := ℕ) (a9 m)).toAddEquiv
 let η : aw m → ℂ := fun a => a5 m ^ (a none + a (some (0, 0))).val
 have M : ∀ a : aw m, (aB m ⟨aa (al m) a, a2 _ a⟩ : Op (aA m)) = η a • aa (al m) (s a) :=
  fun a => ch (al m) (domLCongr (R := ℕ) (a9 m)).toAddEquiv (dqi m) (dqg m) (dqd m) (dqe m) a
 have an : (aB m ⟨ae m, d⟩ : Op (aA m)) = a5 m • ae m := by
  have h := M (Finsupp.single none 1)
  have d2 : s (Finsupp.single none 1) = Finsupp.single none 1 := by
   simp [s, Finsupp.domLCongr_apply, a9]
  have dC : η (Finsupp.single none 1) = a5 m := by
   have h1 : (1 : ZMod m).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
   simp [η, h1]
  rw [d2, dC] at h; exact h
 have e : ∀ (r : ℕ) (j : ZMod m) (k : ℕ) (c : ZMod m), (s^[r]) (Finsupp.single (some (j, k)) c) =
  Finsupp.single (some (j + (r : ZMod m), k)) c := by
  intro r j k c
  induction r with
  | zero => simp
  | succ r ih =>
   rw [Lz, ih]; simp [s, Finsupp.domLCongr_apply, a9, Nat.cast_succ, add_assoc]
 have p : ∀ (r : ℕ) (c : ZMod m), (s^[r]) (Finsupp.single none c) = Finsupp.single none c := by
  intro r c
  induction r with
  | zero => simp
  | succ r ih =>
   rw [Lz, ih]; simp [s, Finsupp.domLCongr_apply, a9]
 have i : ∀ (r : ℕ) (a b : aw m), (s^[r]) (a + b) = (s^[r]) a + (s^[r]) b := by
  intro r; induction r with
  | zero => simp
  | succ r ih => intro a b; simp [Function.iterate_succ_apply', ih, map_add]
 let n : ℕ → aw m → ℂ := fun r a => Finset.prod (range r) (fun t => η ((s^[t]) a))
 have l : ∀ (r : ℕ) (a : aw m), (((aB m) ^ r) ⟨aa (al m) a, a2 _ a⟩ : Op (aA m)) = n r a • aa (al m)
  ((s^[r]) a) := by
  intro r; induction r with
  | zero => intro a; simp [n]
  | succ r ih =>
   intro a; rw [Nr]; change (aB m (((aB m) ^ r) ⟨aa _ a, _⟩) : Op (aA m)) = _
   have as : ((aB m) ^ r) ⟨aa (al m) a, a2 _ a⟩ = n r a • ⟨aa (al m) ((s^[r]) a), a2 _ _⟩ := Jf
    (ih a)
   rw [as, Kx]
   change n r a • (aB m ⟨aa _ ((s^[r]) a), _⟩ : Op (aA m)) = _; rw [M, Jp, ← Lz s r a]
   simp [n, Finset.prod_range_succ]
 have W : ∀ a : aw m, (s^[m]) a = a := by
  intro a
  refine Finsupp.induction a (by
   have : ∀ r, (s^[r]) 0 = 0 := fun r => by
    induction r with | zero => rfl | succ r ih => simp [Function.iterate_succ_apply', ih]
   exact this m) (fun v c b _ _ ih => ?_)
  rw [i, ih]; rcases v with _ | ⟨j, k⟩
  · rw [p]
  · rw [e]; simp
 have be : ∀ a : aw m, n m a = aq (al m) (Finsupp.single none 1) a := by
  intro a
  have O : n m a = a5 m ^ (Finset.sum (range m)
   (fun t => ((s^[t]) a) none + ((s^[t]) a) (some (0, 0)))).val := by
   have : ∀ r, Finset.prod (range r) (fun t => η ((s^[t]) a)) = a5 m ^ (Finset.sum (range r)
    (fun t => ((s^[t]) a) none + ((s^[t]) a) (some (0, 0)))).val := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
     rw [Finset.prod_range_succ, Finset.sum_range_succ, bf, ← ih]
   exact this m
  rw [O, g]; congr 2
  refine Finsupp.induction a (by
   have h0 : ∀ t, (s^[t]) (0 : aw m) = 0 := fun t => by
    induction t with | zero => rfl | succ t ih => simp [Function.iterate_succ_apply', ih]
   simp [h0]) (fun v c b hvb _ ih => ?_)
  simp_rw [i, Finsupp.add_apply]
  have bi : (Finset.sum (range m) fun t =>
   (((s^[t]) (Finsupp.single v c)) none + ((s^[t]) b) none) +
    (((s^[t]) (Finsupp.single v c)) (some (0, 0)) + ((s^[t]) b) (some (0, 0)))) =
   (Finset.sum (range m) fun t => ((s^[t]) (Finsupp.single v c)) none +
    ((s^[t]) (Finsupp.single v c)) (some (0, 0))) +
   (Finset.sum (range m) fun t => ((s^[t]) b) none + ((s^[t]) b) (some (0, 0))) := by
   rw [← N9]; exact Jc rfl (fun _ _ => by ring)
  rw [bi, ih, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  congr 1; rw [Jy (by simp)]; rcases v with _ | ⟨j, k⟩
  · simp_rw [p]; simp [aC]
  · simp_rw [e]; rcases k with _ | k
    · have dK : (-j).val ∈ range m := Ks.mpr (ZMod.val_lt (-j)); rw [Jb (-j).val]
      · simp [aC]
      · intro t ht H
        have dF : (some (j + (t : ZMod m), 0) : bd m) ≠ some (0, 0) := by
         simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, and_true]; intro dU
         have dG : (t : ZMod m) = -j := eq_neg_of_add_eq_zero_right dU; have hv := Je ZMod.val dG
         rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Ks.mp ht)] at hv; exact H hv
        simp [dF]
      · intro h; exact absurd dK h
    · simp [aC]
 have d0 : ∀ T : aL m, (((aB m) ^ m) T : Op (aA m)) = ae m * T.1 * star (ae m) := fun T => by
  have cf : ∀ a : aw m, (((aB m) ^ m) ⟨aa (al m) a, a2 _ a⟩ : Op (aA m)) =
   ae m * aa (al m) a * star (ae m) := fun a => by rw [l m a, W a, be a, ae, bq]
  have U : TPA (aW m).trace ((aB m) ^ m) := by
   have hp : ∀ r : ℕ, TPA (aW m).trace ((aB m) ^ r) := fun r => by
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih => exact fun S => by rw [Nr]; exact (dw _).trans (ih S)
   exact hp m
  let D := aW m; let Z : Op (aA m) := ae m * T.1 * star (ae m)
  have K : Z ∈ aL m := K5 (K5 d T.2) (K8 d)
  refine Na.mp (bj D (K7 (((aB m) ^ m) T).2 K) (lp.ext <| funext fun a => ?_))
  change (((((aB m) ^ m) T).1 D.omega : aw m → ℂ) a) - (Z D.omega : aw m → ℂ) a = 0
  rw [s1_trC (al m) _ a, s1_trC (al m) Z a, Na]
  let χ := aq (al m) (Finsupp.single none 1) a
  have hχ : cj χ * χ = 1 := by
   rw [Jq, Kq, Kp]; simp only [χ, aq, Nj, Qf, (al m).norm_eq, Jo, one_pow, Lv]
  let o : (aL m).toStarSubalgebra := ⟨aa (al m) a, a2 _ a⟩
  let Es : (aL m).toStarSubalgebra := ⟨star (ae m) * o.1 * ae m, K5 (K5 (K8 d) o.2) d⟩
  have hEo : ((aB m) ^ m) Es = o := by
   have h1 : Es = cj χ • o := Jf <| by
    have hm : ae m * o.1 * star (ae m) = χ • o.1 := by rw [ae]; exact bq _ _ a
    have h0 := Je (fun L => cj χ • (star (ae m) * L * ae m)) hm
    rw [Ji, Jh, Jp, hχ, K1] at h0; refine h0.symm.trans ?_
    exact Je (cj χ • ·) (by rw [Ja (ae m), ← Ja (star (ae m)), C, Jn, Ja, C, Jo])
   rw [h1, Kx]; exact Jf (by
    change cj χ • (((aB m) ^ m) o).1 = o.1; rw [cf a, ae, bq, Jp, hχ, K1])
  have htr : D.trace (star o.1 * (((aB m) ^ m) T).1) = D.trace (star Es.1 * T.1) := by
   rw [show star o.1 * (((aB m) ^ m) T).1 = (((aB m) ^ m) (star Es * T)).1 by
    rw [Ku, Kv, hEo]; rfl]
   exact U (star Es * T)
  have hEs : star Es.1 * T.1 = star (ae m) * (star o.1 * (ae m * T.1)) := by
   change star (star (ae m) * o.1 * ae m) * T.1 = _; simp only [Jm, K0, Ja]
  rw [htr, hEs]
  refine (D.trace_mul_comm (star (ae m)) (K8 d) _ (K5 (K8 o.2) (K5 d T.2))).trans ?_
  change _ = ⟪D.omega, (star o.1 * (ae m * T.1 * star (ae m))) D.omega⟫_ℂ
  exact Je (fun X : Op (aA m) => ⟪D.omega, X D.omega⟫_ℂ) (by simp only [Ja])
 have d3 := cT m hm dw s (dqi m) e i g l; exact ⟨d5, dw, ⟨d, B, C⟩, d0, an, d3⟩
/-- Existence of a standard type `II₁` factor `(R, D)` with a strictly outer action of `G`. -/
theorem bernoulli_ii1_outer_action (G : Type u) [Group G] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (D : StandardTracialData R) (α : G → VNAAut R),
      IsII1Factor R D.trace ∧ IsOuterAction D.trace α := by
 rcases cO G with ⟨a, b⟩
 exact ⟨bH G, inferInstance, inferInstance, inferInstance, b2 G, bL G, cz G, a, b⟩
/-- **Connes `m`-ray star clock system**: for every `m ≥ 2`, there exists a standard type `II₁`
factor `(R, D)` with a trace-preserving `⋆`-automorphism `β` of outer period `m` and a unitary
`u₀ ∈ R` such that `β^m = Ad(u₀)` and `β(u₀) = exp(2πi / m) • u₀` (realizing a faithful Connes
obstruction class of order `m` in `H³(ℤ/mℤ, 𝕋)`). -/
theorem connes_clock_factor_properties (m : ℕ) (hm : 2 ≤ m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : VonNeumannAlgebra H) (D : StandardTracialData R) (β : VNAAut R)
      (u₀ : R.toStarSubalgebra),
      IsII1Factor R D.trace ∧ IsTracePreservingAut D.trace β ∧
      (u₀ : H →L[ℂ] H) * star (u₀ : H →L[ℂ] H) = 1 ∧
      star (u₀ : H →L[ℂ] H) * (u₀ : H →L[ℂ] H) = 1 ∧
      (∀ T : R.toStarSubalgebra,
        ((β ^ m) T : H →L[ℂ] H) =
          (u₀ : H →L[ℂ] H) * (T : H →L[ℂ] H) * star (u₀ : H →L[ℂ] H)) ∧
      (β u₀ : H →L[ℂ] H) =
        Complex.exp (2 * pi * Complex.I / (m : ℂ)) • (u₀ : H →L[ℂ] H) ∧
      (∀ j : ℕ, 1 ≤ j → j < m → ¬ IsInnerAut (β ^ j)) := by
 have : NeZero m := ⟨by omega⟩; rcases cQ m hm with ⟨hfac, htr, ⟨c, b, a⟩, hpow, hrot, hout⟩
 exact ⟨aA m, inferInstance, inferInstance, inferInstance, aL m, aW m, aB m, ⟨ae m, c⟩,
  hfac, htr, b, a, hpow, by simpa [a5, mul_div_right_comm] using hrot, hout⟩
private lemma cn {H : Type u} [NACG H] [IPS H] [CSp H] {M : VNA H} (D : STD M) (p : VAt M)
 (P : TPA D.trace p) :
 ∃ U : Op H, U * star U = 1 ∧ star U * U = 1 ∧
  (∀ x : M.toStarSubalgebra, U ((x : Op H) D.omega) = (p x : Op H) D.omega) ∧
  (∀ x : M.toStarSubalgebra, (p x : Op H) = U * (x : Op H) * star U) := by
 have j : ∀ q : VAt M, TPA D.trace q →
  ∀ x : M.toStarSubalgebra, ‖(q x : Op H) D.omega‖ = ‖(x : Op H) D.omega‖ := fun q G x => by
  have T : ∀ y : M.toStarSubalgebra,
   ‖(y : Op H) D.omega‖ ^ 2 = (D.trace (star (y : Op H) * y)).re := fun y => by
   change _ = (⟪D.omega, (star (y : Op H)) ((y : Op H) D.omega)⟫_ℂ).re
   rw [ar, Jj, inner_self_eq_norm_sq_to_K]
   simp only [Qd, sq, mul_re, ofReal_re, ofReal_im, Js, Np]
  refine (sq_eq_sq₀ (Ko _) (Ko _)).mp ?_
  rw [T (q x), T x, show star (q x : Op H) * (q x : Op H) = (q (star x * x) : Op H) by
   rw [Ku, Kv]; rfl, G (star x * x)]; rfl
 let e : M.toStarSubalgebra →ₗ[ℂ] H :=
  { toFun := fun x => (x : Op H) D.omega
    map_add' := fun x y => add_apply (x : Op H) (y : Op H) D.omega
    map_smul' := fun _ _ => rfl }
 let K := (LinearMap.range e).topologicalClosure
 have : CSp K := (LinearMap.range e).isClosed_topologicalClosure.completeSpace_coe
 have cf : ∀ q : VAt M, TPA D.trace q →
  ∃ V : Op H, ∀ x : M.toStarSubalgebra, V ((x : Op H) D.omega) = (q x : Op H) D.omega :=
  fun q G => by
   rcases extIso e (e.comp q.toAlgEquiv.toLinearMap) (j q G) with ⟨v₀, hv₀, _⟩
   refine ⟨v₀.comp K.orthogonalProjectionOnto, fun x => ?_⟩
   exact (Je v₀ (K.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨e x, (LinearMap.range e).le_topologicalClosure ⟨x, rfl⟩⟩)).trans (hv₀ x)
 have hsym : TPA D.trace p.symm := fun x => by
  have h := P (p.symm x); rw [p.apply_symm_apply] at h; exact h.symm
 rcases cf p P with ⟨U, hU⟩; rcases cf p.symm hsym with ⟨V, hV⟩
 have g : ∀ A B : Op H, (∀ x : M.toStarSubalgebra,
  A ((x : Op H) D.omega) = B ((x : Op H) D.omega)) → A = B := fun A B h => Qe fun v => by
  refine Kn ?_ (Ng A.continuous B.continuous) (by rw [D.dense_orbit.closure_eq]; trivial)
  rintro _ ⟨⟨x, hx⟩, rfl⟩; exact h ⟨x, hx⟩
 have ab : U * V = 1 := g _ _ fun x => by
  change U (V ((x : Op H) D.omega)) = (x : Op H) D.omega; rw [hV, hU, p.apply_symm_apply]
 have am : V * U = 1 := g _ _ fun x => by
  change V (U ((x : Op H) D.omega)) = (x : Op H) D.omega; rw [hU, hV, p.symm_apply_apply]
 have F : star U = V := g _ _ fun y => ext_inner_left ℂ fun f => by
  refine Kn ?_ (Ng (Nf.inner Nd) (Nf.inner Nd)) (by rw [D.dense_orbit.closure_eq]; trivial)
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  let xs : M.toStarSubalgebra := ⟨x, hx⟩
  change ⟪(xs : Op H) D.omega, (star U) ((y : Op H) D.omega)⟫_ℂ =
   ⟪(xs : Op H) D.omega, V ((y : Op H) D.omega)⟫_ℂ
  rw [ar, Jj, hU, hV]
  have tr : ∀ a b : M.toStarSubalgebra,
   ⟪(a : Op H) D.omega, (b : Op H) D.omega⟫_ℂ = D.trace (star (a : Op H) * (b : Op H)) :=
   fun a b => by change _ = ⟪D.omega, (star (a : Op H)) ((b : Op H) D.omega)⟫_ℂ; rw [ar, Jj]
  rw [tr (p xs) y, tr xs (p.symm y),
   show star (p xs : Op H) * (y : Op H) = (p (star xs * p.symm y) : Op H) by
    rw [Ku, Kv, p.apply_symm_apply]; rfl, P]; rfl
 rw [← F] at ab am
 refine ⟨U, ab, am, hU, fun x => g _ _ fun y => ?_⟩
 change (p x : Op H) ((y : Op H) D.omega) = U ((x : Op H) ((star U) ((y : Op H) D.omega)))
 rw [F, hV]; refine ((hU (x * p.symm y)).trans ?_).symm
 exact Je (fun T : M.toStarSubalgebra => (T : Op H) D.omega)
  ((map_mul p x (p.symm y)).trans (Je (p x * ·) (p.apply_symm_apply y)))

section
open PiLp renaming ext → pE, norm_sq_eq_of_L2 → pN
open RCLike renaming star_def → sD, conj_conj → rC
open Finset renaming mem_image_of_mem → fI, sum_le_sum → fL, single_le_sum → fS, card_bij → fB,
 prod_eq_one → fO, prod_eq_zero → fZ
open WithLp renaming toLp → tL
open Nat renaming cast_injective → nI, pos_of_ne_zero → nP, eq_zero_of_not_pos → nZ, cast_pos → nC
open Set renaming range → sR
open Complex renaming ofReal_inv → oI, ofReal_natCast → oN
open Mathoverflow350820 renaming relCommutant → rK, IsFaithfulNormalTracialState → FN,
 IsII1Factor → IF
/-- Helper constructing the von Neumann algebra `(S ∪ star S)''` generated by any operator set
`S`. -/
noncomputable def vnaGenerate {H : Type u} [NormedAddCommGroup H]
 [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
 toStarSubalgebra := StarSubalgebra.centralizer ℂ ((S ∪ star S).centralizer)
 centralizer_centralizer' := Set.centralizer_centralizer_centralizer _
open Mathoverflow350820 renaming vnaGenerate → vG
private lemma aJ {H : Type u} [NACG H] [IPS H]
 [CSp H] (S : Set (Op H)) : S ⊆ (vnaGenerate S : Set (Op H)) :=
 fun x b _ a => a.elim (fun h => (h x (Or.inl b)).symm) fun h => by
  have z := Je star (h (star x) (Or.inr (Set.mem_star.mpr ((K0 x).symm ▸ b))))
  rwa [Jm, Jm, K0, K0] at z
private lemma aU {H : Type u} [NACG H] [IPS H] [CSp H] {S : Set (Op H)} {P : VNA H}
 (d : S ⊆ (P : Set (Op H))) : vnaGenerate S ≤ P :=
 fun _ g => (Ll P).le <| Jg.mpr fun z a => g z <| Or.inl fun y b =>
  Jg.mp a y (b.elim (fun e => d e) fun e => (K0 y) ▸ K8 (d e))
private alias c0 := zero_smul
private alias aE := if_pos
private alias aj := if_neg
private alias s2_f := nsmul_eq_mul
private alias c7 := star_zero
private alias c1 := one_smul
private alias bU := smul_mul_assoc
private alias s2_d := Finset.sum_sub_distrib
private alias s2_e := Finset.sum_empty
private alias bV := mul_smul_comm
private alias bs := smul_smul
private alias s2_q := smul_zero
private alias s2_r0 := mul_inv_cancel_right
private alias s2_m0 := mul_le_mul_of_nonneg_left
private alias s2_i0 := inv_nonneg
private lemma b0 {A : Type*} [Monoid A] {a b : A} (h : a * b = 1) (c : A) :
 a * (b * c) = c := by rw [← Ja, h, Jn]
private lemma s2_u {A : Type*} [Monoid A] {u v : A} (h : u * v = 1) (x : A) :
 u * (v * x * u) * v = x := by rw [Ja, Ja (v * x), h, Jo, ← Ja, h, Jn]
private lemma s2_v {A : Type*} [Monoid A] {u v m z : A} (h : v * u = 1)
 (e : u * z * v * m = m * (u * z * v)) : z * (v * m * u) = v * m * u * z := by
 have l := Je (fun L => v * L * u) e
 rwa [← Ja v (u * z * v), ← Ja v (u * z), ← Ja v u, h, Jn, Ja z v m, Ja z (v * m) u, ← Ja v m,
  ← Ja (v * m) (u * z), ← Ja (v * m) u z, Ja (v * m * u * z) v u, h, Jo] at l
section
variable {E : Type u} [NACG E] [InnerProductSpace ℂ E] [CSp E] {Q : VNA E}
private lemma aV {S : Set (Op E)} {x z : Op E} (d : x ∈ vG S)
 (c : ∀ s ∈ S, s * z = z * s) (b : ∀ s ∈ S, star s * z = z * star s) : z * x = x * z :=
 d z (Or.inl fun s e => e.elim (c s) fun a => (K0 s) ▸ b (star s) a)
private lemma cE (D : STD Q) {ι : Type*} (s : Fs ι) (f : ι → Op E) :
 D.trace (∑ a ∈ s, f a) = ∑ a ∈ s, D.trace (f a) := by
 dsimp only [StandardTracialData.trace]; rw [sum_apply, inner_sum]
private lemma c5 (D : STD Q) (p : VAt Q) (hp : TPA D.trace p) :
 ∃ U : Op E, U * star U = 1 ∧ star U * U = 1 ∧ (∀ x, (p x).1 = U * x.1 * star U) ∧
  (∀ {z}, z ∈ Q → star U * z * U ∈ Q) ∧ ∀ z, D.trace (star U * z * U) = D.trace z := by
 rcases cn D p hp with ⟨U, u1, V, uo, ua⟩
 have h1 : U D.omega = D.omega := by have z := uo 1; rwa [Kw, L2, one_apply_eq_self] at z
 exact ⟨U, u1, V, ua, fun {z} hz => by
   have h := ua (p.symm ⟨z, hz⟩); rw [J4] at h
   rw [show z = _ from h, s2_u V]; exact (p.symm ⟨z, hz⟩).2,
  fun z => by change ⟪D.omega, (star U) (z (U D.omega))⟫_ℂ = _; rw [ar, Jj, h1]; rfl⟩
end
private lemma bA {S B R : Type u} [AddCommGroup S] [Module ℂ S] [AddCommGroup B] [Module ℂ B]
 [SetLike R B] [AddSubgroupClass R B] [SMulMemClass R ℂ B] (T : R) (h : ¬ FiniteDimensional ℂ S)
 (f : S → B) (m : ∀ x, f x ∈ T) (a : ∀ x y, f (x + y) = f x + f y)
 (s : ∀ (c : ℂ) x, f (c • x) = c • f x) (i : Injective f) : ¬ FiniteDimensional ℂ T :=
 fun _ => h <| Module.Finite.of_injective
  ({ toFun := fun x => ⟨f x, m x⟩, map_add' := fun _ _ => Jf (a _ _),
     map_smul' := fun _ _ => Jf (s _ _) } : S →ₗ[ℂ] T) fun _ _ e => i (Je Subtype.val e)
/-- The `n`-fold Hilbert direct sum `H^n` equipped with the `ℓ²` inner product. -/
abbrev MatrixHilbert (H : Type u) (n : ℕ) : Type u :=
  PiLp 2 (fun _ : Fin n => H)
open Mathoverflow350820 renaming MatrixHilbert → MH
private lemma cd {H : Type u} [NACG H] {n : ℕ} {ι : Type*} (s : Fs ι) (f : ι → MH H n)
 (i : Fin n) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
 classical induction s using Qa with
 | empty => rw [s2_e, s2_e]; rfl
 | @insert a s ha ih => rw [Lc ha, Lc ha, PiLp.add_apply, ih]
/-- Coordinate projection `Ξ ↦ Ξ i` on `MatrixHilbert H n`. -/
noncomputable def matProj (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (n : ℕ) (i : Fin n) : MatrixHilbert H n →L[ℂ] H := LinearMap.mkContinuous
 { toFun := fun Ξ => Ξ i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
 1 (fun Ξ => (one_mul ‖Ξ‖).symm ▸ PiLp.norm_apply_le Ξ i)
/-- Coordinate inclusion `ξ ↦ (j ↦ if j = i then ξ else 0)` into `MatrixHilbert H n`. -/
noncomputable def matIncl (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (i : Fin n) : H →L[ℂ] MatrixHilbert H n := (matProj H n i).adjoint
private lemma bb {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (i : Fin n) (a : H) (j : Fin n) :
 (matIncl H n i a) j = if j = i then a else 0 :=
 congrFun (Je (WithLp.equiv 2 (Fin n → H)) <| ext_inner_left ℂ fun b => by
  change ⟪b, (matProj H n i).adjoint a⟫_ℂ = ⟪b, tL 2 fun k => if k = i then a else 0⟫_ℂ
  rw [Jj, Oe]; change ⟪b i, a⟫_ℂ = ∑ k, ⟪b k, if k = i then a else 0⟫_ℂ
  rw [J0 i fun _ c => by rw [aj c, inner_zero_right], aE rfl])
  j
/-- The `(i, j)` block entry of an operator on `MatrixHilbert H n`. -/
noncomputable def matEntry {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (X : MatrixHilbert H n →L[ℂ] MatrixHilbert H n) (i j : Fin n) :
 H →L[ℂ] H := (matProj H n i).comp (X.comp (matIncl H n j))
open Mathoverflow350820 renaming matEntry → mE
/-- Operator on `MatrixHilbert H n` assembled from an `n × n` block matrix of operators on `H`. -/
noncomputable def matOfBlocks {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (B : Fin n → Fin n → (H →L[ℂ] H)) :
 MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  ∑ i : Fin n, ∑ j : Fin n, (matIncl H n i).comp ((B i j).comp (matProj H n j))
private lemma bg {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (B : Fin n → Fin n → (H →L[ℂ] H))
 (b : MH H n) (i : Fin n) : (matOfBlocks B b) i = ∑ j, B i j (b j) := by
 rw [matOfBlocks, sum_apply, cd, J0 i fun k c => by
  rw [sum_apply, cd]; exact Jd fun _ _ => by
   change (matIncl H n k _) i = 0; rw [bb, aj (O6 c)], sum_apply, cd]
 exact Jc rfl fun _ _ => by change (matIncl H n i _) i = _; rw [bb, aE rfl]; rfl
private lemma ag {H : Type u} [NACG H] [IPS H]
 [CSp H] {n : ℕ} (B : Fin n → Fin n → (Op H)) (i j : Fin n) :
 mE (matOfBlocks B) i j = B i j := Qe fun ξ => by
 change (matOfBlocks B (matIncl H n j ξ)) i = _
 rw [bg, J0 j fun k a => by rw [bb, aj a, (B i k).map_zero], bb, aE rfl]
private lemma bT {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (X : Op (MH H n)) :
 matOfBlocks (mE X) = X := Qe fun b => pE fun i => by
 have eb : b = ∑ j, matIncl H n j (b j) := pE fun k => by
  rw [cd, J0 k fun _ h => by rw [bb, aj (O6 h)], bb, aE rfl]
 rw [bg]; (conv_rhs => rw [eb]); rw [map_sum X, cd]; rfl
private lemma af {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} {X Y : Op (MH H n)}
 (h : ∀ i j : Fin n, mE X i j = mE Y i j) : X = Y := by
 rw [← bT X, ← bT Y, show mE X = mE Y from funext fun i => funext (h i)]
private lemma ah {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (X Y : Op (MH H n)) (i k : Fin n) :
 mE (X * Y) i k = ∑ j : Fin n, mE X i j * mE Y j k :=
 Qe fun ξ => (show (X _) i = _ by conv_lhs => rw [← bT X, bg]).trans (by rw [sum_apply]; rfl)
private lemma aF {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (X : Op (MH H n)) (i j : Fin n) : mE
 (star X) i j = star (mE X j i) := by
 dsimp only [matEntry, matIncl, ar]
 rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
  ContinuousLinearMap.adjoint_adjoint]; rfl
private lemma bR {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (X Y : Op (MH H n)) (i j : Fin n) :
 mE (X + Y) i j = mE X i j + mE Y i j := rfl
private lemma bm {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (c : ℂ) (X : Op (MH H n))
 (i j : Fin n) : mE (c • X) i j = c • mE X i j := rfl
private lemma b5 {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (i j : Fin n) :
 mE (1 : Op (MH H n)) i j = if i = j then 1 else 0 := Qe fun ξ => by
 change (matIncl H n j ξ) i = _; rw [bb]; split_ifs <;> rfl
private lemma b7 {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (i j : Fin n) :
 mE (0 : Op (MH H n)) i j = 0 := rfl
private lemma bS {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} {ι : Type*} (s : Fs ι)
 (f : ι → (Op (MH H n))) (i j : Fin n) :
 mE (∑ a ∈ s, f a) i j = ∑ a ∈ s, mE (f a) i j := Qe fun ξ => by
 change ((∑ a ∈ s, f a) (matIncl H n j ξ)) i = (∑ a ∈ s, mE (f a) i j) ξ; rw [sum_apply,
  sum_apply, cd]; rfl
private noncomputable abbrev co {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ}
 (f : Fin n → H →L[ℂ] H) : MH H n →L[ℂ] MH H n := matOfBlocks fun i j => if i = j then f i else 0
section
variable {H : Type u} [NACG H] [InnerProductSpace ℂ H] [CSp H] {n : ℕ}
private lemma cP (f : Fin n → Op H) (X : Op (MH H n)) (i j : Fin n) :
 mE (co f * X) i j = f i * mE X i j := by
 rw [ah, J0 i fun _ h => by rw [co, ag, aj (O6 h), Jr], co, ag, aE rfl]
private lemma bN (X : MH H n →L[ℂ] MH H n) (f : Fin n → (H →L[ℂ] H)) (i j : Fin n) :
 mE (X * co f) i j = mE X i j * f j := by
 rw [ah, J0 j fun _ h => by rw [co, ag, aj h, Js], co, ag, aE rfl]
end
/-- Constant block-diagonal operator `diag(z, …, z)` on `MatrixHilbert H n`. -/
noncomputable def constDiag {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (z : H →L[ℂ] H) : MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  matOfBlocks (fun i j => if i = j then z else 0)
open Mathoverflow350820 renaming constDiag → cD
section
variable {E : Type u} [NACG E] [InnerProductSpace ℂ E] [CSp E] {n : ℕ}
private lemma bI (z : E →L[ℂ] E) (a : MH E n) (k : Fin n) : (cD n z a) k = z (a k) := by
 rw [cD, bg, J0 k fun _ e => by rw [aj (O6 e), zero_apply], aE rfl]
private lemma bw (x y : Op E) : cD n x * cD n y = cD n (x * y) := Qe fun a => pE fun k
 => by
 change (cD n x (cD n y a)) k = (cD n (x * y) a) k; rw [bI, bI, bI]; rfl
private lemma cC (x : Op E) : cD n (star x) = star (cD n x) := af fun i j => by
 rw [cD, aF, cD, ag, ag]; by_cases h : i = j; · subst h; rw [aE rfl, aE rfl]
 · rw [aj h, aj (O6 h), c7]
end
/-- Canonical `⋆`-embedding `C ↦ C ⊗ 1_H` of `M_n(ℂ)` into bounded operators on `H^n`. -/
noncomputable def scalarMat (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
 MatrixHilbert H n →L[ℂ] MatrixHilbert H n := matOfBlocks (fun i j => (C i j) • (1 : H →L[ℂ] H))
open Mathoverflow350820 renaming scalarMat → sM, matOfBlocks → oB, matIncl → mI, matProj → mP
private lemma ai {H : Type u} [NACG H] [IPS H] [CSp H] {n : ℕ} (C : Mat n) (i j : Fin n) : mE
 (sM H n C) i j = (C i j) • (1 : Op H) := ag _ i j
private lemma scalarMat_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} : scalarMat H n 1 = 1 :=
 af fun _ _ => by rw [ai, b5, Jx]; split_ifs; exacts [c1 ℂ _, c0 ℂ _]
private lemma scalarMat_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} : scalarMat H n 0 = 0 := af fun _ _ => (ai 0 _ _).trans (c0 ℂ _)
private lemma scalarMat_add {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
 scalarMat H n (A + B) = scalarMat H n A + scalarMat H n B :=
 af fun _ _ => by rw [ai, bR, ai, ai]; exact N3 _ _ 1
private lemma scalarMat_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
 scalarMat H n (c • A) = c • scalarMat H n A :=
 af fun _ _ => by rw [ai, bm, ai]; exact (bs _ _ 1).symm
private lemma scalarMat_mul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
 scalarMat H n (A * B) = scalarMat H n A * scalarMat H n B :=
 af fun _ _ => by rw [ai, ah, Ju, Ka]; exact Jc rfl fun _ _ => by rw [ai, ai, Kc, Jn]
private lemma scalarMat_star {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
 scalarMat H n (star A) = star (scalarMat H n A) := af fun _ _ => by rw [ai, aF, ai, Kb, N5]; rfl
/-- Canonical unital `⋆`-algebra homomorphism identities for `scalarMat H n : M_n(ℂ) → B(H^n)`. -/
theorem scalarMat_isStarAlgHom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) :
    scalarMat H n 1 = 1 ∧ scalarMat H n 0 = 0 ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (A + B) = scalarMat H n A + scalarMat H n B) ∧
    (∀ (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      scalarMat H n (c • A) = c • scalarMat H n A) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (A * B) = scalarMat H n A * scalarMat H n B) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      scalarMat H n (star A) = star (scalarMat H n A)) :=
  ⟨scalarMat_one, scalarMat_zero, scalarMat_add, scalarMat_smul, scalarMat_mul, scalarMat_star⟩
open Mathoverflow350820 renaming scalarMat_add → sA, scalarMat_smul → sC, scalarMat_mul → sX,
 scalarMat_star → sT
private lemma scalarMat_injective {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] [Nontrivial H] (n : ℕ) : Injective (scalarMat H n) := fun A B h => by
 obtain ⟨d, b⟩ := exists_ne (0 : H); ext i j
 have z := Je (fun X => mE X i j d) h; rw [ai, ai] at z; exact J5 ℂ b z
private alias sM1 := scalarMat_one
private lemma s2_r {E : Type u} [NACG E] [IPS E] [CSp E] {n : ℕ} (Y : MH E n →L[ℂ] MH E n)
 (a b i j : Fin n) : mE (Y * sM E n (single a b 1)) i j = if b = j then mE Y i a else 0 := by
 rw [ah, J0 a fun _ e => by rw [ai, Jw, aj fun c => e c.1.symm, c0 ℂ, Js], ai, Jw]
 by_cases e : b = j
 · rw [aE (⟨rfl, e⟩ : a = a ∧ b = j), aE e, c1 ℂ, Jo]
 · rw [aj (fun c : a = a ∧ b = j => e c.2), aj e, c0 ℂ, Js]
private lemma c6 {E : Type u} [NACG E] [IPS E] [CSp E] {n : ℕ} (t : 1 ≤ n) {T : MH E n →L[ℂ] MH E n}
 (h : ∀ a b, sM E n (single a b 1) * T = T * sM E n (single a b 1)) :
 T = cD n (mE T ⟨0, t⟩ ⟨0, t⟩) := af fun i j => by
 have f : ∀ a b r, (if r = a then mE T b b else 0) = mE T r a := fun a b r => by
  have u := Je (fun S => mE S r b) (h a b)
  rw [s2_r, aE rfl, ah, J0 b fun _ e => by rw [ai, Jw, aj fun c => e c.2.symm, c0 ℂ, Jr],
   ai, Jw] at u
  by_cases e : r = a
  · rw [aE (⟨e.symm, rfl⟩ : a = r ∧ b = b), c1 ℂ, Jn] at u; rwa [aE e]
  · rw [aj (fun c : a = r ∧ b = b => e c.1.symm), c0 ℂ, Jr] at u; rwa [aj e]
 rw [cD, ag]; by_cases e : i = j
 · rw [e, aE rfl]; have z := (f j ⟨0, t⟩ j).symm; rwa [aE rfl] at z
 · rw [aj e]; have z := (f j j i).symm; rwa [aj e] at z
/-- Helper constructing the commutant von Neumann algebra `S'` of a star-closed operator set `S`. -/
noncomputable def vnaCommutantSet {H : Type u} [NormedAddCommGroup H]
 [InnerProductSpace ℂ H] [CompleteSpace H] (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H :=
  (vnaGenerate S).commutant
/-- The `n × n` matrix amplification `M_n(Q) = Q ⊗ M_n(ℂ)` of a von Neumann algebra `Q`, realized
as a von Neumann algebra on `MatrixHilbert H n`. -/
noncomputable def matrixVNA {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (Q : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (MatrixHilbert H n) :=
  vnaCommutantSet (Set.range fun z : Q.commutant.toStarSubalgebra => constDiag n (z : H →L[ℂ] H))
open Mathoverflow350820 renaming matrixVNA → mV
private lemma ad {H : Type u} [NACG H] [IPS H] [CSp H] (Q : VNA H) (n : ℕ) (X : Op (MH H n)) : X ∈
 mV Q n ↔ ∀ i j : Fin n, mE X i j ∈ Q := by
 rw [matrixVNA, vnaCommutantSet, Jg]; refine ⟨fun h i j => (Ll Q).le <| Jg.mpr fun z a => by
   have u := Je (fun T => mE T i j) (h _ (aJ _ ⟨⟨z, a⟩, rfl⟩))
   dsimp only at u; rwa [cD, cP, bN] at u,
  fun h _ c => ?_⟩
 have hc : ∀ z : Q.commutant.toStarSubalgebra, cD n z.1 * X = X * cD n z.1 :=
  fun z => af fun i j => by rw [cD, cP, bN]; exact (Jg.mp z.2 _ (h i j)).symm
 exact (aV c (by rintro _ ⟨z, rfl⟩; exact hc z)
  (by rintro _ ⟨z, rfl⟩; rw [← cC]; exact hc (star z))).symm
private lemma ap {H : Type u} [NACG H] [IPS H] [CSp H] (Q : VNA H) (n : ℕ) (C : Mat n) : sM H n C ∈
 mV Q n := (ad Q n _).mpr fun i j => by
  rw [ai]; exact Q.toStarSubalgebra.smul_mem Q.toStarSubalgebra.one_mem' _
/-- Normalized matrix trace `(1/n) ∑_i τ(X_{ii})` on `M_n(Q)`. -/
noncomputable def matrixTrace {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (n : ℕ) (τ : (H →L[ℂ] H) → ℂ)
 (X : MatrixHilbert H n →L[ℂ] MatrixHilbert H n) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ i : Fin n, τ (matEntry X i i)
open Mathoverflow350820 renaming matrixTrace → mT
private noncomputable def b1 {E : Type u} [NACG E] [IPS E] [CSp E] (n : ℕ) (P : VNA E) :
 VNA (MH E n) := vG (sR fun X : P.toStarSubalgebra => cD n X.1)
section
variable {E : Type u} [NACG E] [InnerProductSpace ℂ E] [CSp E] {n : ℕ}
private lemma aX (hn : 1 ≤ n) (P : VNA E) (T : MH E n →L[ℂ] MH E n) :
 T ∈ b1 n P ↔ ∃ X ∈ P, T = cD n X := by
 refine ⟨fun o => ?_, by rintro ⟨X, l, rfl⟩; exact aJ _ ⟨⟨X, l⟩, rfl⟩⟩
 have hv : ∀ {S : MH E n →L[ℂ] MH E n}, (∀ X ∈ P, cD n X * S = S * cD n X) → S * T = T * S :=
  fun hc => aV o (by rintro _ ⟨X, rfl⟩; exact hc X.1 X.2)
   (by rintro _ ⟨X, rfl⟩; rw [← cC]; exact hc _ (K8 X.2))
 refine ⟨mE T ⟨0, hn⟩ ⟨0, hn⟩, (Ll P).le <| Jg.mpr fun z hz => ?_,
  c6 hn fun a b => hv fun X _ => af fun i j => by rw [cD, cP, bN, ai, bU, bV, Jn, Jo]⟩
 have u := Je (fun S => mE S ⟨0, hn⟩ ⟨0, hn⟩)
  (hv (S := cD n z) fun X hX => by rw [bw, bw, Jg.mp hz X hX])
 rwa [cD, cP, bN] at u
private lemma s2_w (t : 1 ≤ n) (x : E →L[ℂ] E) : (cD n x).IsPositive ↔ x.IsPositive :=
 ⟨fun h => a0 (show star x = x by
   have z := Je (fun T => mE T ⟨0, t⟩ ⟨0, t⟩) h.isSelfAdjoint.star_eq
   rwa [aF, cD, ag, aE rfl] at z) fun ξ => by
   have p := ak h (mI E n ⟨0, t⟩ ξ); rw [Oe, J0 ⟨0, t⟩ fun i c => by
    change ⟪(mI E n _ ξ) i, _⟫_ℂ = 0; rw [bb, aj c, inner_zero_left], bI,
    show (mI E n ⟨0, t⟩ ξ) ⟨0, t⟩ = ξ by rw [bb, aE rfl]] at p; exact p,
  fun h => a0 (show star (cD n x) = cD n x by rw [← cC, h.isSelfAdjoint.star_eq]) fun b => by
   rw [Oe, re_sum]; exact Ob fun i _ => (bI x b i).symm ▸ ak h (b i)⟩
private lemma ca (x y : Op E) : cD n (x + y) = cD n x + cD n y := Qe fun v => pE fun k => by
 change (cD n _ v) k = (cD n x v) k + (cD n y v) k; rw [bI, bI, bI]; rfl
private lemma a6 (c : ℂ) (x : Op E) : cD n (c • x) = c • cD n x :=
 Qe fun v => pE fun k => (bI _ v k).trans (Je (c • ·) (bI x v k).symm)
private lemma s2_i (t : 1 ≤ n) {x y : Op E} (h : cD n x = cD n y) : x = y := by
 have r := Je (fun T => mE T ⟨0, t⟩ ⟨0, t⟩) h; rwa [cD, cD, ag, ag, aE rfl] at r
private lemma aS (t : 1 ≤ n) {M : VNA E} (D : STD (b1 n M)) {τ : Op E → ℂ}
 (hτ : ∀ X, D.trace (cD n X) = τ X) : FN M τ := by
 rcases a7 D with ⟨f1, f2, f3, f4, V, f6, f7⟩
 have d : ∀ {X}, X ∈ M → cD n X ∈ b1 n M := fun h => aJ _ ⟨⟨_, h⟩, rfl⟩
 have p := s2_w (E := E) t
 have e : ∀ X Y : Op E, OpLe (cD n X) (cD n Y) ↔ OpLe X Y := fun X Y => by
  rw [OpLe, show cD n Y - cD n X = cD n (Y - X) from (eq_sub_of_add_eq
   ((ca _ _).symm.trans (Je (cD n) (sub_add_cancel Y X)))).symm]; exact p (Y - X)
 refine ⟨(hτ 1).symm.trans ((Je D.trace (Qe fun a => pE (bI 1 a))).trans f1),
  fun a ha b hb => (hτ _).symm.trans ((Je D.trace (ca a b)).trans
   ((f2 _ (d ha) _ (d hb)).trans (by rw [hτ, hτ]))),
  fun c a ha => (hτ _).symm.trans ((Je D.trace (a6 c a)).trans
   ((f3 c _ (d ha)).trans (Je (c * ·) (hτ a)))),
  fun a ha b hb => (hτ _).symm.trans ((Je D.trace (bw a b).symm).trans
   ((f4 _ (d ha) _ (d hb)).trans ((Je D.trace (bw b a)).trans (hτ _)))),
  fun a ha => by rw [← hτ, ← bw, cC]; exact V _ (d ha),
  fun a ha h0 => s2_i t
   ((f6 _ (d ha) (by rwa [← cC, bw, hτ])).trans (Qe fun v => pE (bI 0 v)).symm),
  fun S a u hF hS m q j hE => ?_⟩
 rw [show ((fun b => (τ b).re) '' S) = (fun b => (D.trace b).re) '' (cD n '' S) by
  rw [Set.image_image]; exact Set.image_congr fun x _ => Je re (hτ x).symm, ← hτ]
 exact f7 _ _ (u.image _)
  (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rcases hF x hx y hy with ⟨z, hz, h1, h2⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (e x z).mpr h1, (e y z).mpr h2⟩)
  (by rintro _ ⟨x, hx, rfl⟩; exact ⟨d (hS x hx).1, (p x).mpr (hS x hx).2⟩)
  (d m) ((p a).mpr q) (by rintro _ ⟨x, hx, rfl⟩; exact (e x a).mpr (j x hx))
  fun c hc hU => let ⟨w, hw, g⟩ := (aX t M c).mp hc
   g ▸ (e a w).mpr (hE w hw fun x hx => (e x w).mp (g ▸ hU _ ⟨x, hx, rfl⟩))
private lemma b9 (t : 1 ≤ n) {M P : VNA E} (D : STD (b1 n M)) {τ : Op E → ℂ}
 (hτ : ∀ X, D.trace (cD n X) = τ X) (z : P ≤ M) :
 ∃ E0 : Op E → Op E, IsTraceConditionalExpectation P M τ E0 ∧
  (∀ x ∈ M, ∀ a ∈ P, ∀ b ∈ P, E0 (a * x * b) = a * E0 x * b) ∧
  ∀ x ∈ M, ∀ y ∈ M, E0 (x + y) = E0 x + E0 y := by
 have c : ∀ {R : VNA E} {X}, X ∈ R → cD n X ∈ b1 n R := fun g => aJ _ ⟨⟨_, g⟩, rfl⟩
 have w : b1 n P ≤ b1 n M := aU (by rintro _ ⟨X, rfl⟩; exact c (z X.2))
 rcases cq D (b1 n P) w with ⟨m, ⟨e1, e2, e3, e4⟩, q⟩; let o : Fin n := ⟨0, t⟩
 let K := M.toStarSubalgebra; let L := (b1 n P).toStarSubalgebra
 let E0 (X : Op E) : Op E := mE (m (cD n X)) o o
 have f : ∀ {X}, X ∈ M → m (cD n X) = cD n (E0 X) ∧ E0 X ∈ P := fun {X} g =>
  let ⟨Y, hY, hs⟩ := (aX t P _).mp (e1 _ (c g))
  have hE : E0 X = Y := (Je (fun T => mE T o o) hs).trans ((ag _ o o).trans (aE rfl))
  ⟨hE ▸ hs, hE ▸ hY⟩
 refine ⟨E0, ⟨fun _ g => (f g).2, fun _ g => s2_i t ((f (z g)).1.symm.trans (e2 _ (c g))),
   fun _ g _ hY => (hτ _).symm.trans ((Je D.trace ((bw _ _).symm.trans (Je (· * _) (f g).1.symm))
    ).trans ((e3 _ (c g) _ (c hY)).trans ((Je D.trace (bw _ _)).trans (hτ _)))),
   fun _ g hS => (s2_w t _).mp ((f g).1 ▸ e4 _ (c g) ((s2_w t _).mpr hS))⟩,
  fun _ g _ hA _ b => s2_i t (by
   rw [← (f (K.mul_mem' (K.mul_mem' (z hA) g) (z b))).1, ← bw, ← bw,
    q _ (c hA) _ (c g) _ (c b), (f g).1, bw, bw]), fun X g Y s => ?_⟩
 have gs := K.add_mem' g s; let d := m (cD n (X + Y)) - (m (cD n X) + m (cD n Y))
 have hA : d ∈ b1 n P := L.sub_mem (e1 _ (c gs)) (L.add_mem' (e1 _ (c g)) (e1 _ (c s)))
 have V := L.star_mem' hA; have hl : ∀ u v y : Op (MH E n), D.trace ((u - (v + y)) * star d) =
  D.trace (u * star d) - (D.trace (v * star d) + D.trace (y * star d)) := fun _ _ _ =>
  (Kh D.omega _ _).trans (Je (_ - ·) (Kf D.omega _ _))
 have hF := Na.mp <| (a7 D).2.2.2.2.2.1 d (w hA) <| (D.trace_mul_comm _ (w V) _ (w hA)).trans <|
  (hl _ _ _).trans <| by
   rw [e3 _ (c gs) _ V, e3 _ (c g) _ V, e3 _ (c s) _ V, ← hl, ca, Nn, Jr]; exact inner_zero_right _
 rw [(f gs).1, (f g).1, (f s).1, ← ca] at hF; exact s2_i t hF
omit [CSp E] in
private lemma cu_q {W : Type u} [NACG W] [InnerProductSpace ℂ W] [CSp W] (F : Op E → Op W)
 (ω O : W) (hF0 : F 0 ω = 0) (hFa : ∀ x y, F (x + y) = F x + F y)
 (hFs : ∀ (c : ℂ) x, F (c • x) = c • F x) (hFm : ∀ x y, F x * F y = F (x * y))
 (SA : Set (Op E)) (h0 : 0 ∈ SA) (ha : ∀ {X Y}, X ∈ SA → Y ∈ SA → X + Y ∈ SA)
 (hs : ∀ (c : ℂ) {X}, X ∈ SA → c • X ∈ SA) (hp : ∀ Y ∈ SA, ⟪F Y ω, O⟫_ℂ = 0) :
 ∃ q : Op W, (∀ u v, ⟪q u, v⟫_ℂ = ⟪u, q v⟫_ℂ) ∧ (∀ X ∈ SA, q (F X ω) = F X ω) ∧
  (∀ u, ⟪q u, O⟫_ℂ = 0) ∧ ∀ T, (∀ X ∈ SA, T * X ∈ SA) → ∀ u, q (F T (q u)) = F T (q u) := by
 let b : Submodule ℂ W :=
  { carrier := {ξ | ∃ X ∈ SA, F X ω = ξ}
    zero_mem' := ⟨0, h0, hF0⟩
    add_mem' := by rintro _ _ ⟨x, o, rfl⟩ ⟨y, z, rfl⟩; exact ⟨_, ha o z, Je (· ω) (hFa x y)⟩
    smul_mem' := by rintro c _ ⟨x, o, rfl⟩; exact ⟨_, hs c o, Je (· ω) (hFs c x)⟩ }
 let f := b.topologicalClosure; have fc := b.isClosed_topologicalClosure
 have : CSp f := fc.completeSpace_coe; let q : Op W := f.starProjection
 have hcl : ∀ u, q u ∈ closure (b : Set W) := Lk f
 refine ⟨q, f.inner_starProjection_left_eq_right,
  fun X hX => J1.mpr (b.le_topologicalClosure ⟨X, hX, rfl⟩),
  fun u => Kn (by rintro _ ⟨Y, z, rfl⟩; exact hp Y z) (Ng (Nf.inner Nd) Nd) (hcl u),
  fun T hT u => J1.mpr (Kn
   (by rintro _ ⟨X, o, rfl⟩; exact b.le_topologicalClosure ⟨_, hT X o, Je (· ω) (hFm T X).symm⟩)
   (fc.preimage (F T).continuous) (hcl u))⟩
private lemma cu_c (q : Op (MH E n)) (V : ∀ u v, ⟪q u, v⟫_ℂ = ⟪u, q v⟫_ℂ) (S : Op E)
 (m1 : ∀ u, q (cD n S (q u)) = cD n S (q u))
 (m2 : ∀ u, q (cD n (star S) (q u)) = cD n (star S) (q u))
 (k l : Fin n) : S * mE q k l = mE q k l * S := by
 have r : ∀ (T : Op E) x y, ⟪cD n T x, y⟫_ℂ = ⟪x, cD n (star T) y⟫_ℂ := fun T x y =>
  (Jj (cD n T) x y).symm.trans (Je (fun A : Op (MH E n) => ⟪x, A y⟫_ℂ) (cC T).symm)
 have u := Je (fun T => mE T k l) (Qe (f := cD n S * q) (g := q * cD n S) fun u =>
  ext_inner_right ℂ fun v => (Je (⟪·, v⟫_ℂ) (m1 u)).symm.trans ((V _ v).trans ((r S _ _).trans
   ((V u _).trans ((Je (⟪u, ·⟫_ℂ) (m2 v)).trans ((r S u _).symm.trans (V _ v).symm))))))
 rwa [cD, cP, bN] at u
private lemma cu (ω O : MH E n) (SA Gen : Set (Op E)) (h0 : 0 ∈ SA) (h1 : 1 ∈ SA)
 (ha : ∀ {X Y}, X ∈ SA → Y ∈ SA → X + Y ∈ SA) (hs : ∀ (c : ℂ) {X}, X ∈ SA → c • X ∈ SA)
 (hd : ∀ G ∈ Gen, (∀ X ∈ SA, G * X ∈ SA) ∧ ∀ X ∈ SA, star G * X ∈ SA)
 {Z : Op E} (hZ : Z ∈ vG Gen) (hp : ∀ Y ∈ SA, ⟪cD n Y ω, O⟫_ℂ = 0) : ⟪cD n Z ω, O⟫_ℂ = 0 := by
 obtain ⟨q, V, p1, hO, m⟩ := cu_q (cD n) ω O (pE (bI 0 ω)) ca a6 bw SA h0 ha hs hp
 have j : cD n Z (q ω) = q (cD n Z ω) := Je (· ω) (af (X := cD n Z * q) (Y := q * cD n Z)
  fun k l => by
   rw [cD, cP, bN]; exact (aV hZ (fun G t => cu_c q V G (m G (hd G t).1) (m _ (hd G t).2) k l)
    fun G t => cu_c q V _ (m _ (hd G t).2) (m _ fun X o => (K0 G).symm ▸ (hd G t).1 X o) k l).symm)
 have hq1 : q ω = ω := (Je q (pE (bI 1 ω))).symm.trans ((p1 1 h1).trans (pE (bI 1 ω)))
 rw [← hq1, j]; exact hO _
end
section
variable {H : Type u} [NACG H] [InnerProductSpace ℂ H] [CSp H] {Q : VNA H}
private noncomputable def aM (D : STD Q) (n : ℕ) : MH (MH H n) n :=
 tL 2 fun k => tL 2 fun i => if i = k then (((sqrt n)⁻¹ : ℝ) : ℂ) • D.omega else 0
private lemma s2_o (D : STD Q) {n : ℕ} (X : Op (MH H n)) (k i : Fin n) :
 ((cD n X (aM D n)) k) i = (((sqrt n)⁻¹ : ℝ) : ℂ) • mE X i k D.omega := by
 rw [bI, show aM D n k = mI H n k _ from pE fun j => (bb k _ j).symm]; exact (mE X i k).map_smul _ _
private lemma ce (D : STD Q) {n : ℕ} (X : Op (MH H n)) :
 ⟪aM D n, cD n X (aM D n)⟫_ℂ = mT n D.trace X := by
 rw [Oe, mT, J6]; refine Jc rfl fun k _ => ?_
 rw [Oe, J0 k fun i h => by change ⟪if i = k then _ else _, _⟫_ℂ = 0; rw [aj h, inner_zero_left]]
 change ⟪if k = k then _ else _, ((cD n X (aM D n)) k) k⟫_ℂ = _
 rw [aE rfl, s2_o, Ke, Kd, ← Ja, Ow, ← Lu, ← mul_inv, Oy (Nat.cast_nonneg n), oI,
  oN]; rfl
private lemma s2_t (D : STD Q) {n : ℕ} (W : Op (MH H n)) (SA Gen : Set (Op (MH H n)))
 (h0 : 0 ∈ SA)
 (h1 : 1 ∈ SA) (ha : ∀ {X Y}, X ∈ SA → Y ∈ SA → X + Y ∈ SA)
 (hs : ∀ (c : ℂ) {X}, X ∈ SA → c • X ∈ SA)
 (hd : ∀ G ∈ Gen, (∀ X ∈ SA, G * X ∈ SA) ∧ ∀ X ∈ SA, star G * X ∈ SA)
 {Z : Op (MH H n)} (hZ : Z ∈ vG Gen)
 (hp : ∀ Y ∈ SA, mT n D.trace (star Y * W) = 0) : mT n D.trace (star Z * W) = 0 := by
 have a6 : ∀ A : Op (MH H n),
  ⟪cD n A (aM D n), cD n W (aM D n)⟫_ℂ = mT n D.trace (star A * W) := fun A => by
  rw [← ce D, ← bw, cC]; exact (Jj (cD n A) _ _).symm
 exact (a6 Z).symm.trans (cu (aM D n) (cD n W (aM D n)) SA Gen h0 h1 ha hs hd hZ
  fun Y hy => (a6 Y).trans (hp Y hy))
private noncomputable def aN (D : STD Q) {n : ℕ} (f : 1 ≤ n) : STD (b1 n (mV Q n)) where
 omega := aM D n
 conjOp :=
  { toFun := fun b => tL 2 fun k => tL 2 fun i => D.conjOp ((b i) k)
    map_add' := fun _ _ => pE fun _ => pE fun _ => D.conjOp.map_add _ _
    map_smul' := fun _ _ => pE fun _ => pE fun _ => D.conjOp.map_smulₛₗ _ _
    norm_map' := fun b => (sq_eq_sq₀ (Ko _) (Ko b)).mp <| by
     rw [pN, pN]; exact ((Jc rfl fun k _ => (pN (fun _ : Fin n => H) _).trans
      (Jc rfl fun i _ => Je (· ^ 2) (D.conjOp.norm_map ((b i) k)))).trans J8).trans
      (Jc rfl fun i _ => (pN (fun _ : Fin n => H) (b i)).symm) }
 norm_omega := (sq_eq_sq₀ (Ko _) zero_le_one).mp <| by
  have a : (0 : ℝ) < n := nC.mpr f
  rw [one_pow, pN, Jc rfl fun k _ => show ‖aM D n k‖ ^ 2 = (n : ℝ)⁻¹ by
   rw [pN, J0 k fun i h => by
      change ‖if i = k then _ else (0 : H)‖ ^ 2 = 0; rw [aj h, norm_zero, sq, Jr]]
   change ‖if k = k then _ else _‖ ^ 2 = _
   rw [aE rfl, Ni, D.norm_omega, Jo, norm_real, Real.norm_of_nonneg
    (s2_i0.mpr (Real.sqrt_nonneg n)), inv_pow, Real.sq_sqrt a.le],
   Od, Oc, Li, s2_f, O0 a.ne']
 trace_mul_comm A hA B hB := by
  rcases (aX f _ A).mp hA with ⟨X, hX, rfl⟩; rcases (aX f _ B).mp hB with ⟨Y, hY, rfl⟩
  have tr (U V : Op (MH H n)) k := (Je D.trace (ah U V k k)).trans (cE D _ _)
  rw [bw, bw, ce D, ce D, mT, mT]
  exact Je ((n : ℂ)⁻¹ * ·) <| (Jc rfl fun i _ => tr X Y i).trans <| J8.trans <|
   Jc rfl fun j _ => (Jc rfl fun i _ => D.trace_mul_comm _ ((ad Q n X).mp hX i j) _
    ((ad Q n Y).mp hY j i)).trans (tr Y X j).symm
 dense_orbit := Metric.dense_iff.mpr fun b ε hε => by
  have a : (0 : ℝ) < n := nC.mpr f; have a1 : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
  have g : 0 < ε / (n + 1) := Qk hε a1
  choose q hq hc using show ∀ k i, ∃ q ∈ Q, ‖q D.omega - (b k) i‖ < ε / (n + 1) from fun k i => by
   rcases Metric.dense_iff.mp D.dense_orbit ((b k) i) _ g with ⟨_, h1, r, rfl⟩
   rw [Metric.mem_ball, dist_eq_norm] at h1; exact ⟨r.1, r.2, h1⟩
  let X : Op (MH H n) := ((sqrt n : ℝ) : ℂ) • oB fun i k => q k i
  refine ⟨cD n X (aM D n), ?_, ⟨cD n X, aJ _ ⟨⟨X, (ad Q n X).mpr fun i k => by
   rw [bm, ag]; exact Q.toStarSubalgebra.smul_mem (hq k i) _⟩, rfl⟩⟩, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, ← Real.sqrt_sq (Ko _)]
  refine (Real.sqrt_le_iff.mpr ⟨mul_nonneg a.le g.le, ?_⟩).trans_lt ?_
  · have cs : (((sqrt n)⁻¹ : ℝ) : ℂ) * ((sqrt n : ℝ) : ℂ) = 1 := by
     rw [← Lu, O1 (Real.sqrt_pos.mpr a).ne', Lv]
    rw [pN]; refine (fL (g := fun _ : Fin n => ∑ _ : Fin n, (ε / (n + 1)) ^ 2)
     fun k _ => ?_).trans_eq ?_
    · rw [pN]; refine fL fun i _ => ?_
      change ‖((cD n X (aM D n)) k) i - (b k) i‖ ^ 2 ≤ (ε / (n + 1)) ^ 2
      rw [s2_o, bm, ag, smul_apply, bs, cs, c1 ℂ]
      exact pow_le_pow_left₀ (Ko _) (hc k i).le 2
    · rw [Od, Oc, Li, s2_f, Od, Oc, Li, s2_f, mul_pow, sq (n : ℝ), Ja]
  · rw [← mul_div_assoc, div_lt_iff₀ a1, mul_add_one, Jq ε]; exact lt_add_of_pos_right _ hε
 conjOp_involutive _ := pE fun _ => pE fun _ => D.conjOp_involutive _
 conjOp_orbit A hA := by
  rcases (aX f _ A).mp hA with ⟨X, hX, rfl⟩; rw [← cC]; exact pE fun k => pE fun i => by
   change D.conjOp (((cD n X (aM D n)) i) k) = ((cD n (star X) (aM D n)) k) i
   rw [s2_o, s2_o, aF, map_smulₛₗ, Ow, D.conjOp_orbit _ ((ad Q n X).mp hX k i)]
 conjOp_commute A hA B hB b := by
  rcases (aX f _ A).mp hA with ⟨X, hX, rfl⟩; rcases (aX f _ B).mp hB with ⟨Y, hY, rfl⟩
  let jf (v : MH (MH H n) n) : MH (MH H n) n := tL 2 fun k => tL 2 fun i => D.conjOp ((v i) k)
  refine pE fun k => pE fun i => ?_
  have ap (T : Op (MH H n)) (v : MH (MH H n) n) a r : ((cD n T v) a) r = ∑ s, mE T r s ((v a) s) :=
   by rw [bI]; conv_lhs => rw [← bT T, bg]
  have cj1 (T : Op (MH H n)) v a r := (Je D.conjOp (ap T v a r)).trans (map_sum D.conjOp _ _)
  change D.conjOp (((cD n X (jf (cD n Y b))) i) k) = ((cD n Y (jf (cD n X (jf b)))) k) i
  rw [cj1 X _ i k, ap Y _ k i]
  refine (Jc rfl fun j _ => ?_).trans (J8.trans (Jc rfl fun l _ => by
   change _ = mE Y i l (D.conjOp (((cD n X (jf b)) l) k)); rw [cj1 X _ l k, map_sum]))
  change D.conjOp (mE X k j (D.conjOp (((cD n Y b) j) i))) = _
  rw [cj1 Y b j i, map_sum (mE X k j), map_sum D.conjOp]
  exact Jc rfl fun l _ => D.conjOp_commute _ ((ad Q n X).mp hX k j) _ ((ad Q n Y).mp hY i l) _
private lemma s2_m (D : STD Q) {n : ℕ} (t : 1 ≤ n) : FN (mV Q n) (mT n D.trace) :=
 aS (M := mV Q n) t (aN D t) (ce D)
end
private lemma bD {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q) {n : ℕ} (t : 1 ≤ n)
 (P : VNA (MH H n)) (z : P ≤ mV Q n) :
 ∃ E : (Op (MH H n)) → (Op (MH H n)), IsTraceConditionalExpectation P (mV Q n) (mT n D.trace) E ∧ (∀
  x ∈ mV Q n, ∀ a ∈ P, ∀ b ∈ P, E (a * x * b) = a * E x * b) ∧
  (∀ x ∈ mV Q n, ∀ y ∈ mV Q n, E (x + y) = E x + E y) :=
 b9 (M := mV Q n) (P := P) t (aN D t) (ce D) z
/-- For every standard `II₁` factor `(Q, D)` and `n ≥ 1`, `M_n(Q)` is a `II₁` factor. -/
theorem matrixVNA_isII1Factor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
 (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 1 ≤ n) :
 IsII1Factor (matrixVNA Q n) (matrixTrace n D.trace) := by
 have : Nontrivial H := hQ.1.1; let o : Fin n := ⟨0, hn⟩; have : Nonempty (Fin n) := ⟨o⟩
 have cd : ∀ {q}, q ∈ Q → cD n q ∈ mV Q n := fun h => (ad Q n _).mpr fun _ _ => by
  rw [cD, ag]; split_ifs; exacts [h, Q.toStarSubalgebra.zero_mem']
 refine ⟨⟨inferInstance, fun Z hZ hZc => ?_⟩,
  bA (mV Q n).toStarSubalgebra hQ.2.1 (fun q => cD n q.1) (fun q => cd q.2)
   (fun x y => Qe fun a => pE fun k => show (cD n _ a) k = (cD n _ a) k + (cD n _ a) k by
    rw [bI, bI, bI]; rfl)
   (fun c x => Qe fun a => pE fun k => show (cD n _ a) k = c • (cD n _ a) k by
    rw [bI, bI]; rfl) (fun _ _ h => Jf (by
    have z := Je (fun T => mE T o o) h; dsimp only at z
    rwa [cD, cD, ag, ag, aE rfl] at z)),
  s2_m D hn⟩
 have hz : Z = cD n (mE Z o o) := c6 hn fun _ _ => Jg.mp hZc _ (ap Q n _)
 rcases hQ.1.2 (mE Z o o) ((ad Q n Z).mp hZ o o) (Jg.mpr fun q hq => by
  have u := Je (fun T => mE T o o) (Jg.mp hZc _ (cd hq)); rwa [cD, cP, bN] at u) with ⟨c, hc⟩
 exact ⟨c, hz.trans (Qe fun a => pE fun k => by
  change (cD n _ a) k = c • a k; rw [bI, hc]; rfl)⟩
private lemma b8 {E : Type u} [NACG E] [IPS E] [CSp E] {M P : VNA E} {τ : Op E → ℂ}
 (e : P ≤ M) : FN M τ → FN P τ
 | ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
  ⟨h1, fun a i b m => h2 a (e i) b (e m), fun c a i => h3 c a (e i),
   fun a i b m => h4 a (e i) b (e m), fun a i => h5 a (e i), fun a i => h6 a (e i),
   fun S a u v w _ _ o q => by
    rcases dl P S a u v w o with ⟨j, m, k, f, l, _, _⟩; cases di (q j m f) (l a o)
    exact h7 S a u v (fun b i => ⟨e (w b i).1, (w b i).2⟩) (e m) k f fun c _ => l c⟩
private lemma de {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q)
 (z : IsII1Factor Q D.trace) {n : ℕ} (B : 1 ≤ n) (P : VNA (MH H n)) (e : P ≤ mV Q n)
 (r : ¬ FiniteDimensional ℂ P.toStarSubalgebra) (p : IsFactor P) :
 IsII1Factor P (mT n D.trace) := let _ := z; ⟨p, r, b8 e (s2_m D B)⟩
/-- Block-diagonal embedding `x ↦ diag(α₀(x), …, α_{n-1}(x))` of `Q` into `matrixVNA Q n`. -/
noncomputable def diagEmbed {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} {n : ℕ} (α : Fin n → VNAAut Q)
 (x : Q.toStarSubalgebra) : MatrixHilbert H n →L[ℂ] MatrixHilbert H n :=
  matOfBlocks (fun i j => if i = j then (α i x : H →L[ℂ] H) else 0)
open Mathoverflow350820 renaming diagEmbed → dE
/-- The **Popa diagonal subfactor** `N(Q; α₀, …, α_{n-1}) ⊆ M_n(Q)`, defined as the von Neumann
algebra `{diag(α₀(x), …, α_{n-1}(x)) : x ∈ Q}` on `MatrixHilbert H n`. -/
noncomputable def diagonalSubfactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] (Q : VonNeumannAlgebra H) {n : ℕ} (α : Fin n → VNAAut Q) :
 VonNeumannAlgebra (MatrixHilbert H n) :=
  (vnaGenerate (Set.range (diagEmbed α))).commutant.commutant
open Mathoverflow350820 renaming diagonalSubfactor → dS
private lemma ac {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x : Q.toStarSubalgebra) (i j : Fin n) :
 mE (dE a x) i j = if i = j then (a i x : Op H) else 0 := ag _ i j
private lemma b6 {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q) : dE
 a 1 = 1 := af fun i _ => by rw [ac, b5, Kw (a i)]; rfl
private lemma bt {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q) : dE
 a 0 = 0 := af fun i _ => by
 rw [ac, show a i 0 = 0 from (a i).toAlgEquiv.toLinearMap.map_zero]; exact ite_self 0
private lemma dh {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x y : Q.toStarSubalgebra) : dE a (x + y) = dE a x + dE a y := af fun i j =>
 if h : i = j then by
  rw [ac, bR, ac, ac, aE h, aE h, aE h, show a i (x + y) = a i x + a i y from (a i).map_add' x y]
  rfl
 else by rw [ac, bR, ac, ac, aj h, aj h, aj h, Nl]
private lemma cc {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (c : ℂ) (x : Q.toStarSubalgebra) : dE a (c • x) = c • dE a x := af fun i j =>
 if h : i = j then by
  rw [ac, bm, ac, aE h, aE h, show a i (c • x) = c • a i x from (a i).map_smul' c x]; rfl
 else by rw [ac, bm, ac, aj h, aj h, s2_q]
private lemma aQ {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x y : Q.toStarSubalgebra) : dE a (x * y) = dE a x * dE a y := af fun i j =>
 if h : i = j then by rw [ac, dE, cP, dE, ag, aE h, aE h, Ku (a i)]; rfl
 else by rw [ac, dE, cP, dE, ag, aj h, aj h, Js]
private lemma bJ {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x : Q.toStarSubalgebra) : dE a (star x) = star (dE a x) := af fun i j =>
 if h : i = j then by subst h; rw [ac, aF, ac, aE rfl, aE rfl, Kv]; rfl
 else by rw [ac, aF, ac, aj h, aj (O6 h), c7]
private lemma aH {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x : Q.toStarSubalgebra) : dE a x ∈ mV Q n :=
 (ad Q n _).mpr fun i j => by rw [ac]; split_ifs; exacts [(a i x).2, Q.toStarSubalgebra.zero_mem']
private lemma bu {H : Type u} [NACG H] [IPS H] [CSp H] (Q : VNA H) {n : ℕ} (a : Fin n → VAt Q) :
 dS Q a = vnaGenerate (Set.range (dE a)) := Ll _
private lemma a1 {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q) {n : ℕ} (hn : 1 ≤ n)
 (t : Fin n → VAt Q) (E : ∀ i, TPA D.trace (t i)) (Y : Op (MH H n)) :
 Y ∈ dS Q t ↔ ∃ x : Q.toStarSubalgebra, Y = dE t x := by
 rw [bu]; refine ⟨fun K => ?_, by rintro ⟨x, rfl⟩; exact aJ _ ⟨x, rfl⟩⟩
 choose U y o _ e using fun i => cn D (t i) (E i)
 have uc : ∀ {A : Type u} [Monoid A] {a b c d x z : A}, b * a = 1 → d * c = 1 → z * x = x * z →
  a * x * b * (a * z * d) = a * z * d * (c * x * d) := fun {_ _ a _ c d x z} h1 h2 hx => by
   rw [Ja (a * x), Ja a z, b0 h1, Ja a x, ← Ja x z, ← hx, Ja z x, ← b0 h2 (x * d), ← Ja c x,
    ← Ja z d, ← Ja a (z * d), ← Ja a z]
 have ue : ∀ {A : Type u} [Monoid A] {u v w r p q : A}, u * v = 1 → w * r = 1 →
  p * (u * 1 * w) = u * 1 * w * q → p = u * (w * q * r) * v := fun {_ _ u v w r p q} h1 h2 m => by
   rw [Jo] at m; have l := Je (· * (r * v)) m
   rwa [Ja p, Ja u, ← Ja w r v, h2, Jn, h1, Jo, ← Ja (u * w * q) r v, Ja u w q, Ja u (w * q) r] at l
 let B i j z : Op (MH H n) := oB fun r s => if r = i ∧ s = j then U i * z * star (U j) else 0
 have f : ∀ i j {z}, z ∈ Q.commutant → ∀ r,
  (if r = i then U i * z * star (U j) * mE Y j j else 0) = mE Y r i * (U i * z * star (U j)) :=
  fun i j {z} hz r => by
   have p : ∀ x, dE t x * B i j z = B i j z * dE t x := fun x => af fun a b => by
    rw [dE, cP, bN, ag]; split_ifs with h
    · rw [h.1, h.2, e, e]; exact uc (o i) (o j) (Jg.mp hz x.1 x.2).symm
    · rw [Js, Jr]
   have u := Je (fun L => mE L r j) (aV K (by rintro _ ⟨x, rfl⟩; exact p x)
    (by rintro _ ⟨x, rfl⟩; rw [← bJ]; exact p (star x)))
   rw [ah, J0 j fun _ h => by rw [ag, aj fun c => h c.2, Jr], ah,
    J0 i fun _ h => by rw [ag, aj fun c => h c.1, Js], ag, ag,
    aE (⟨rfl, rfl⟩ : i = i ∧ j = j)] at u
   by_cases h : r = i
   · rw [aE (⟨h, rfl⟩ : r = i ∧ j = j)] at u; rwa [aE h]
   · rw [aj (fun c : r = i ∧ j = j => h c.1), Jr] at u; rwa [aj h]
 let c : Fin n := ⟨0, hn⟩
 refine ⟨⟨star (U c) * mE Y c c * U c, (Ll Q).le <| Jg.mpr fun z hz => by
  have l := f c c hz c; rw [aE rfl] at l; exact s2_v (o c) l⟩, af fun i j => ?_⟩
 rw [ac]; by_cases q : i = j
 · subst q; rw [aE rfl, e]; have l := (f i c (K3 _) i).symm; rw [aE rfl] at l
   exact ue (y i) (o c) l
 · rw [aj q]; have l := (f j j (K3 _) i).symm; rwa [aj q, Jo, y, Jo] at l
private lemma a3 {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} {n : ℕ} (a : Fin n → VAt Q)
 (x : Q.toStarSubalgebra) : dE a x ∈ dS Q a := (bu Q a).symm ▸ aJ _ ⟨x, rfl⟩
private lemma s2_l {n : ℕ} (hn : (0 : ℝ) < n) (a : Fin n → Fin n → ℝ) {s : ℝ}
 (h : ∀ i j, 0 ≤ a i i - a i j - (a j i - a j j)) (hs : ∑ i, a i i ≤ s) :
 ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, a i j ≤ (n : ℝ)⁻¹ * s := by
 have e : (∑ i, ∑ j, (a i i - a i j - (a j i - a j j))) =
  2 * ((n : ℝ) * ∑ i, a i i - ∑ i, ∑ j, a i j) := by
  rw [Jc rfl fun _ _ => (s2_d _ _).trans (Je (· - _) (s2_d _ _)), s2_d, s2_d,
   Jc rfl fun _ _ => s2_d _ _, s2_d, J8 (f := fun i j => a j i), J8 (f := fun i j => a j j),
   Jc rfl fun _ _ => by rw [Od, Oc, Li, s2_f], ← J6, sub_sub_eq_add_sub, sub_add_eq_add_sub,
   ← two_mul, sub_sub, ← two_mul, ← mul_sub]
 refine (s2_m0 (Qj.mp ((mul_nonneg_iff_of_pos_left zero_lt_two).mp
  (e ▸ Ob fun i _ => Ob fun j _ => h i j))) (s2_i0.mpr (Qi _))).trans ?_
 rw [sq, mul_inv, Ja (n : ℝ)⁻¹, ← Ja (n : ℝ)⁻¹ (n : ℝ), O1 hn.ne', Jn]
 exact s2_m0 hs (s2_i0.mpr hn.le)
private lemma aNp {E : Type u} [NACG E] [IPS E] [CSp E] {X : Op E} (h : X.IsPositive) (u v : E) :
 0 ≤ (⟪u, X u⟫_ℂ).re - (⟪u, X v⟫_ℂ).re - ((⟪v, X u⟫_ℂ).re - (⟪v, X v⟫_ℂ).re) := by
 have p := ak h (u - v); rwa [X.map_sub, Ki, Kh, Kh, sub_re, sub_re, sub_re] at p
private lemma cX {E : Type u} [NACG E] [IPS E] [CSp E] {X Y : Op E} {c : ℝ}
 (hX : X.IsPositive) (hY : IsSelfAdjoint Y) (hc : 0 ≤ c)
 (h : ∀ b, c * (⟪b, X b⟫_ℂ).re ≤ (⟪b, Y b⟫_ℂ).re) : OpLe (c • X) Y :=
 a0 (hY.sub (aZ hX hc).isSelfAdjoint) fun b => by
  rw [sub_apply, smul_apply, Kh, show c • X b = (c : ℂ) • X b from
   (RCLike.real_smul_eq_coe_smul c _).symm, Kd, sub_re, mul_re, ofReal_re, ofReal_im, Jr, Np, Qj]
  exact h b
private lemma cp {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q) {n : ℕ}
 (hn : 1 ≤ n) (α : Fin n → VAt Q) (hα : ∀ i, TPA D.trace (α i)) :
 HasFinitePimsnerPopaIndex (dS Q α) (mV Q n) (mT n D.trace) := by
 have A : (0 : ℝ) < n := nC.mpr hn; have d : (n : ℂ) ≠ 0 := Og.mpr (Nat.ne_of_gt hn)
 choose U u1 u2 ua uq ut using fun i => c5 D (α i) (hα i)
 let R := Q.toStarSubalgebra; have eN := a1 D hn α hα
 let v (X : Op (MH H n)) : Op H := (n : ℂ)⁻¹ • ∑ j, star (U j) * mE X j j * U j
 let E (X : Op (MH H n)) : Op (MH H n) := co fun i => U i * v X * star (U i)
 have uc {B : Type u} [Monoid B] {u w : B} (h : w * u = 1) (x y : B) :
  w * (u * x * w * (u * y * w)) * u = x * y ∧ w * x * u * y = w * (x * (u * y * w)) * u := ⟨by
   rw [Ja (u * x), Ja u y, b0 h, ← Ja (u * x), ← Ja w, Ja _ w u, h, Jo, ← Ja w, ← Ja w, h, Jn],
   by rw [← Ja w x, ← Ja (w * x), ← Ja (w * x), Ja _ w u, h, Jo]⟩
 let z (b : MH H n) i l := mI H n l (U l ((star (U i)) (b i)))
 have hp : ∀ {X : Op (MH H n)}, X.IsPositive → IsSelfAdjoint (E X) ∧ ∀ b : MH H n,
  (⟪b, E X b⟫_ℂ).re = (n : ℝ)⁻¹ * ∑ i, ∑ l, (⟪z b i l, X (z b i l)⟫_ℂ).re := fun {X} am =>
  ⟨show star (E X) = E X from af fun i j => by
    dsimp only [E]; rw [aF, ag, ag]; by_cases h : i = j
    · subst h; rw [aE rfl, Jm, Jm, K0, ← Ja, show star (v X) = v X by
       dsimp only [v]; rw [Kb, sD, ← oN, ← oI, Ow, star_sum,
        Jc rfl fun l _ => by rw [Jm, Jm, K0, ← aF, am.isSelfAdjoint.star_eq, ← Ja]]]
    · rw [aj (O6 h), aj h, c7],
   fun b => by
    have he : ⟪b, E X b⟫_ℂ = (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, ∑ l, ⟪z b i l, X (z b i l)⟫_ℂ := by
     rw [Oe, oI, oN, J6]; refine Jc rfl fun i _ => ?_
     dsimp only [E]; rw [bg, J0 i fun _ e => by rw [aj (O6 e), zero_apply], aE rfl]
     change ⟪b i, U i (v X ((star (U i)) (b i)))⟫_ℂ = _; dsimp only [v]
     rw [smul_apply, (U i).map_smul, Kd, sum_apply, map_sum (U i), inner_sum]
     exact Je ((n : ℂ)⁻¹ * ·) (Jc rfl fun l _ =>
      (Jk (U i) _ _).symm.trans ((Jj (U l) _ _).trans (Jk (mP H n l) _ _).symm))
    rw [he, mul_re, ofReal_re, ofReal_im, Jr, Np, re_sum, Jc rfl fun _ _ => re_sum _ _]⟩
 have ed : ∀ {X} (q : R), v X = q.1 → E X = dE α q := fun q h => af fun i k => by
  dsimp only [E]; rw [ag, ac]; by_cases e : i = k
  · rw [aE e, aE e, h, ua]
  · rw [aj e, aj e]
 refine ⟨E, ((n : ℝ) ^ 2)⁻¹, ⟨fun X hX =>
   (ed ⟨v X, R.smul_mem (R.sum_mem fun j _ => uq j ((ad Q n X).mp hX j j)) _⟩ rfl).symm ▸ a3 α _,
  fun Y hY => by
   rcases (eN Y).mp hY with ⟨x, rfl⟩; refine ed x ?_
   dsimp only [v]; rw [Jc rfl fun j _ => show star (U j) * mE (dE α x) j j * U j = x.1 by
    rw [ac, aE rfl, ua]; exact s2_u (u2 j) _,
    Od, Oc, Li, ← Nat.cast_smul_eq_nsmul ℂ, bs, O1 d, c1],
  fun X _ Y hY => by
   rcases (eN Y).mp hY with ⟨y, rfl⟩
   rw [mT, Jc rfl fun i _ => show D.trace (mE (E X * dE α y) i i) = D.trace (v X * y.1) by
    rw [dE, bN]; dsimp only [E]; rw [ag, aE rfl, ua, ← ut i]
    exact Je D.trace (uc (u2 i) (v X) y.1).1, Od, Oc, Li, s2_f, ← Ja, O1 d, Jn, mT]
   dsimp only [v]; rw [bU, show D.trace (_ • _) = _ * D.trace _ from Kd _ _ _, J7, cE D]
   exact Je ((n : ℂ)⁻¹ * ·) (Jc rfl fun j _ => by
    rw [dE, bN, ← ut j (mE X j j * (α j y).1), ua]; exact Je D.trace (uc (u2 j) _ y.1).2),
  fun _ _ am => a0 (hp am).1 fun b => by
   rw [(hp am).2]; exact mul_nonneg (s2_i0.mpr A.le) (Ob fun _ _ => Ob fun _ _ => ak am _)⟩,
  inv_pos.mpr (sq_pos_of_pos A), fun X _ am => ?_⟩
 rcases hp am with ⟨s0, V⟩; refine cX am s0 (s2_i0.mpr (Qi _)) fun b => ?_
 let w i := mI H n i (b i); have hX : (⟪b, X b⟫_ℂ).re = ∑ i, ∑ j, (⟪w i, X (w j)⟫_ℂ).re := by
  (conv_lhs => rw [← bT X, Oe]); rw [re_sum]; exact Jc rfl fun i _ => by
   rw [bg, inner_sum, re_sum]; exact Jc rfl fun j _ => Je re (Jk (mP H n i) _ _).symm
 rw [V, hX]; refine s2_l A _ (fun i j => aNp am (w i) (w j)) (fL fun i _ => ?_)
 have ui : U i ((star (U i)) (b i)) = b i := by change (U i * star (U i)) _ = _; rw [u1]; rfl
 have h1 := fS (f := fun l => (⟪z b i l, X (z b i l)⟫_ℂ).re)
  (fun _ _ => ak am _) (Kr i)
 dsimp only [z] at h1; rwa [ui] at h1
private lemma c3 {A : Type u} [AddCommGroup A] [Module ℂ A] (R : Submodule ℂ A) {n : ℕ}
 (φ : (Fin n → ℂ) → A) (ha : ∀ a b, φ (a + b) = φ a + φ b)
 (hs : ∀ (c : ℂ) a, φ (c • a) = c • φ a) (hi : Injective φ) (hr : ∀ y, y ∈ R ↔ ∃ d, y = φ d) :
 finrank ℂ R = n :=
 let L : (Fin n → ℂ) →ₗ[ℂ] R :=
  ⟨⟨fun d => ⟨φ d, (hr _).mpr ⟨d, rfl⟩⟩, fun _ _ => Jf (ha _ _)⟩, fun _ _ => Jf (hs _ _)⟩
 (LinearEquiv.ofBijective L ⟨fun _ _ e => hi (Je Subtype.val e),
  fun y => let ⟨d, e⟩ := (hr y.1).mp y.2; ⟨d, Jf e.symm⟩⟩).finrank_eq.symm.trans
  ((Module.finrank_pi ℂ).trans (Li n))
/-- Basic structure of `N(Q; α) ⊆ M_n(Q)`: `II₁` factoriality, finite index, and `N' ∩ M ≅ ℂ^n`. -/
theorem diagonalSubfactor_basic {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
 (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 1 ≤ n)
 (α : Fin n → VNAAut Q) (hα : ∀ i, IsTracePreservingAut D.trace (α i)) :
 let N := diagonalSubfactor Q α
 let M := matrixVNA Q n
 let τ := matrixTrace n D.trace
 N ≤ M ∧ IsII1Factor N τ ∧ IsII1Factor M τ ∧ HasFinitePimsnerPopaIndex N M τ ∧
 ((∀ i j : Fin n, SameOutClass (α i) (α j) → i = j) →
  (∀ Y : MatrixHilbert H n →L[ℂ] MatrixHilbert H n,
    Y ∈ relCommutant N M ↔ ∃ d : Fin n → ℂ, Y = scalarMat H n (diagonal d)) ∧
  IsCommutativeRelCommutant N M ∧ finrank ℂ (relCommutant N M) = n ∧
  (2 ≤ n → ¬ IsIrreducibleSubfactor N M)) := by
 intro N M τ; have : Nontrivial H := hQ.1.1; let f : Fin n := ⟨0, hn⟩
 have F : N ≤ M := by rw [show N = _ from bu Q α]; exact aU (by rintro _ ⟨x, rfl⟩; exact aH α x)
 have m := matrixVNA_isII1Factor D hQ hn; have k := a1 D hn α hα; have g := a3 α
 have w : Injective (dE α) := fun _ _ h => (α f).injective (Jf (by
  have z := Je (fun T => mE T f f) h; rwa [ac, ac, aE rfl] at z))
 refine ⟨F, de D hQ hn N F (bA N.toStarSubalgebra hQ.2.1 (dE α) g (dh α) (cc α) w)
  ⟨m.1.1, fun Z hZ hZc => by
   rcases (k Z).mp hZ with ⟨z, rfl⟩; rcases hQ.1.2 z.1 z.2 (Jg.mpr fun y hy => by
    have u := Jg.mp hZc _ (g ⟨y, hy⟩); rw [← aQ, ← aQ] at u; exact Je Subtype.val (w u))
    with ⟨c, hc⟩
   exact ⟨c, by rw [show z = c • 1 from Jf hc, cc, b6]⟩⟩, m, cp D hn α hα, fun dU => ?_⟩
 have V := scalarMat_injective (H := H) n
 have dy : ∀ Y, Y ∈ relCommutant N M ↔ ∃ d, Y = sM H n (diagonal d) := fun Y =>
  ⟨fun ⟨h1, h2⟩ => by
    have adY := (ad Q n Y).mp h2
    have han : ∀ i j x, (α i x).1 * mE Y i j = mE Y i j * (α j x).1 := fun i j x => by
     have u := Je (fun T => mE T i j) (Jg.mp h1 _ (g x)); rwa [dE, cP, bN] at u
    choose d hd using fun i => hQ.1.2 _ (adY i i) (Jg.mpr fun q hq => by
     have u := han i i ((α i).symm ⟨q, hq⟩); rwa [J4] at u)
    refine ⟨d, af fun i j => ?_⟩; rw [ai, Oi]; by_cases e : i = j
    · rw [aE e, ← e]; exact hd i
    · rw [aj e, c0 ℂ]; exact bx hQ.1 (h := (α i).symm.trans (α j))
       (fun ⟨u, m1, m2, m3, m4⟩ => e <| dU i j ⟨u, m1, m2, m3, fun x => by
        have h := m4 (α i x); rwa [J3, (α i).symm_apply_apply] at h⟩) (adY i j) fun z => by
        rw [J3]; have h := han i j ((α i).symm z); rwa [J4] at h,
   fun ⟨d, hY⟩ => hY ▸ ⟨Jg.mpr fun Z hZ => by
    rcases (k Z).mp hZ with ⟨x, rfl⟩; refine af fun i j => ?_
    rw [dE, cP, bN, ai, Oi]; by_cases e : i = j
    · rw [aE e, e, bU, Jn, bV, Jo]
    · rw [aj e, c0 ℂ, Jr, Js], ap Q n _⟩⟩
 refine ⟨dy, fun a x b y => by
   rcases (dy a).mp x with ⟨u, rfl⟩; rcases (dy b).mp y with ⟨v, rfl⟩
   rw [← sX, ← sX, Ln, Ln]; exact Je (fun d => sM H n (diagonal d))
    (funext fun i => Jq (u i) (v i)),
  c3 (relCommutant N M).toSubalgebra.toSubmodule (fun d => sM H n (diagonal d))
   (fun a b => (Je (sM H n) (Mx.ext fun i j => by
    rw [Mx.add_apply, Oi, Oi, Oi, Pi.add_apply]; exact if h : i = j then by rw [aE h, aE h, aE h]
     else by rw [aj h, aj h, aj h, Nl])).trans (sA _ _))
   (fun c d => (Je (sM H n) (Mx.ext fun i j => by
    rw [Lo, Oi, Oi, Pi.smul_apply, O3, O3, mul_ite, Js])).trans (sC c _))
   (fun _ _ h => funext fun i => by have z := Je (fun C => C i i) (V h); rwa [Ol, Ol] at z) dy,
  fun h2 hI => ?_⟩
 rcases hI _ ((dy _).mpr ⟨fun i => if i = f then 1 else 0, rfl⟩) with ⟨c, hc⟩
 rw [← sM1, ← sC] at hc
 have hm : ∀ i, (if i = f then (1 : ℂ) else 0) = c := fun i => by
  have z := Je (fun C => C i i) (V hc); rwa [Ol, Lo, Jx, aE rfl, O3, Jo] at z
 have h1 := hm f; have h0 := hm ⟨1, h2⟩
 rw [aE rfl] at h1; rw [aj (Fin.ne_of_val_ne Nb)] at h0; exact Nb (h1.trans h0.symm)
/-- The degree-`γ` homogeneous component of `C ∈ M_n(ℂ)` for the tuple grading `(g i)⁻¹ * g j`. -/
def gradedPart {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G) (γ : G)
 (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (g i)⁻¹ * g j = γ then C i j else 0
open Mathoverflow350820 renaming gradedPart → gP
private lemma cA {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G) (C : Mat n) :
 (∑ c ∈ univ.image (fun p : Fin n × Fin n => (g p.1)⁻¹ * g p.2), gP g c C) = C :=
 Mx.ext fun i j => by
  rw [Om, Jb ((g i)⁻¹ * g j) (fun _ _ b => by rw [gP, aj (O6 b)])
   fun h => (h (Oj.mpr ⟨(i, j), Kr _, rfl⟩)).elim, gradedPart, aE rfl]
/-- A unital `⋆`-subalgebra `A ⊆ M_n(ℂ)` is `g`-graded if it contains every homogeneous component
`gradedPart g γ C` of every `C ∈ A`. -/
def IsGradedStarSubalgebra {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G)
 (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop := ∀ C ∈ A, ∀ γ : G, gradedPart g γ C ∈ A
/-- A `g`-graded unital `⋆`-subalgebra `A ⊆ M_n(ℂ)` is a **graded factor subalgebra** if its
degree-`1` central elements are scalars: `Z(A) ∩ A_1 = ℂ · I_n`. -/
def IsGradedFactorSubalgebra {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (g : Fin n → G)
 (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop := IsGradedStarSubalgebra g A ∧
  ∀ Z ∈ A, (∀ B ∈ A, Z * B = B * Z) → gradedPart g 1 Z = Z → ∃ c : ℂ, Z = c • 1
/-- Scalar-matrix intersection `A(P) = {C ∈ M_n(ℂ) : C ⊗ 1_H ∈ P}` of an intermediate von Neumann
algebra `P`. -/
noncomputable def gradedOfIntermed {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {n : ℕ} (P : VonNeumannAlgebra (MatrixHilbert H n)) :
 StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
 carrier := {C | scalarMat H n C ∈ P}
 mul_mem' {a b} ha hb := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.2.2.1 a b) (mul_mem ha hb)
 one_mem' :=
  Set.mem_of_eq_of_mem (s := (P : Set _)) (scalarMat_isStarAlgHom (H := H) n).1 (one_mem P)
 add_mem' {a b} ha hb := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.1 a b) (add_mem ha hb)
 zero_mem' :=
  Set.mem_of_eq_of_mem (s := (P : Set _)) (scalarMat_isStarAlgHom (H := H) n).2.1 (zero_mem P)
 algebraMap_mem' r := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((congrArg (scalarMat H n) (Algebra.algebraMap_eq_smul_one r)).trans
   (((scalarMat_isStarAlgHom (H := H) n).2.2.2.1 r 1).trans
    (congrArg (r • ·) (scalarMat_isStarAlgHom (H := H) n).1)))
  (P.toStarSubalgebra.smul_mem (one_mem P) r)
 star_mem' {a} ha := Set.mem_of_eq_of_mem (s := (P : Set _))
  ((scalarMat_isStarAlgHom (H := H) n).2.2.2.2.2 a) (star_mem ha)
/-- Intermediate von Neumann algebra `P(A) = (N(Q; g) ∪ (A ⊗ 1_H))''` generated by the diagonal
subfactor and a `g`-graded unital `⋆`-subalgebra `A ⊆ M_n(ℂ)`. -/
noncomputable def intermedOfGraded {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {G : Type v} [Group G] (Q : VonNeumannAlgebra H) (act : G → VNAAut Q)
 {n : ℕ} (g : Fin n → G) (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
 VonNeumannAlgebra (MatrixHilbert H n) := (vnaGenerate (Set.range (diagEmbed (fun i => act (g i))) ∪
 (scalarMat H n '' (A : Set (Matrix (Fin n) (Fin n) ℂ))))).commutant.commutant
open Mathoverflow350820 renaming intermedOfGraded → iG, IsGradedStarSubalgebra → GS,
 gradedOfIntermed → gI
section
variable {H : Type u} [NACG H] [InnerProductSpace ℂ H] [CSp H] {G : Type v} [Group G]
 [DecidableEq G]
 {Q : VNA H} {n : ℕ}
open Mathoverflow350820 renaming gradedOfIntermed → gI
private lemma bO {act : G → VAt Q} (c : ∀ a b x, act (a * b) x = act a (act b x)) (g : Fin n → G)
 {e : G} {C : Mat n} (m : gP g e C = C) (x : Q.toStarSubalgebra) :
 sM H n C * dE (fun i => act (g i)) x = dE (fun i => act (g i)) (act e x) * sM H n C :=
 af fun i j => by
  rw [dE, bN, dE, cP, ai, bU, bV, Jn, Jo]; by_cases d : (g i)⁻¹ * g j = e
  · rw [show g j = g i * e by rw [← d, L5], c]
  · rw [← m, gP, aj d, c0 ℂ, c0 ℂ]
private def s2_P {R : Type u} [Ring R] [Module ℂ R] (g : Fin n → G) (A : SSa (Mat n))
 (u v : G → R) (F : Fin n → Fin n → R) : Prop := ∀ M : Mat n, (∀ E ∈ A, (star M * E).trace = 0) →
  (∑ i, ∑ j, cj (M i j) • (v (g i) * F i j * u (g i))) = 0
private lemma du {R : Type u} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
 (g : Fin n → G) {A : SSa (Mat n)} (o : GS g A) (u v : G → R) (w : ∀ a, v a * u a = 1) :
 s2_P g A u v (fun i j => if i = j then 1 else 0) ∧
 (∀ {F K}, s2_P g A u v F → s2_P g A u v K → s2_P g A u v fun i j => F i j + K i j) ∧
 (∀ (c : ℂ) {F}, s2_P g A u v F → s2_P g A u v fun i j => c • F i j) ∧
 (∀ (y : R) {F}, s2_P g A u v F → s2_P g A u v fun i j => u (g i) * y * v (g i) * F i j) ∧
 (∀ E ∈ A, ∀ {F}, (∀ L i k j, g i * L = g k →
   v (g i) * F k j * u (g i) = u L * (v (g k) * F k j * u (g k)) * v L) →
  s2_P g A u v F → s2_P g A u v fun i j => ∑ k, E i k • F k j) := ⟨fun M hM => by
   change (∑ i, ∑ j, cj (M i j) • (v (g i) * (if i = j then 1 else 0) * u (g i))) = 0
   rw [Jc rfl fun i _ => (J0 i fun j h => by rw [aj (O6 h), Js, Jr, s2_q]).trans
    (by rw [aE rfl, Jo, w]), ← Ka]
   have e := hM 1 A.one_mem'; rw [Jo, Mx.trace] at e; exact (Je (· • (1 : R)) e).trans (c0 ℂ 1),
  fun a b M m => by
   rw [show _ = _ + _ from ((Jc rfl fun _ _ => (Jc rfl fun _ _ => by
    rw [N1, N2, smul_add]).trans N9).trans N9), a M m, b M m, Nl],
  fun c {_} a M m => by
   rw [← s2_q c, ← a M m, J9]; refine Jc rfl fun _ _ => ?_; rw [J9]
   exact Jc rfl fun _ _ => by rw [bV, bU, smul_comm c],
  fun y {_} a M m => by
   rw [← Js y, ← a M m, J6]; refine Jc rfl fun i _ => ?_; rw [J6]; refine Jc rfl fun j _ => ?_
   rw [bV]; exact Je (cj (M i j) • ·) (by
    rw [← Ja (v (g i)), ← Ja (v (g i)), ← Ja (v (g i)), w, Jn, Ja y, Ja y]),
  fun E hE {F} he hx M hM => by
   have d : ∀ L, (∑ i, ∑ j, cj (M i j) • (v (g i) * (∑ k, gP g L E i k • F k j) * u (g i))) = 0 :=
    fun L => by
     have e : (∑ i, ∑ j, cj (M i j) • ∑ k, gP g L E i k • (v (g k) * F k j * u (g k))) =
      ∑ k, ∑ j, cj ((star (gP g L E) * M) k j) • (v (g k) * F k j * u (g k)) :=
      (Jc rfl fun i _ => (Jc rfl fun j _ => (show _ = ∑ k, (cj (M i j) * gP g L E i k) • _ by
       rw [J9]; exact Jc rfl fun k _ => bs _ _ _)).trans J8).trans
       (J8.trans (Jc rfl fun k _ => J8.trans (Jc rfl fun j _ => by
        rw [Ju, map_sum, Ka]; exact Jc rfl fun i _ => by
         rw [map_mul, Jv, sD, rC, Jq])))
     rw [Jc rfl fun i _ => (Jc rfl fun j _ => show _ =
       u L * (cj (M i j) • ∑ k, gP g L E i k • (v (g k) * F k j * u (g k))) * v L by
       rw [J6, J7, bV, bU, J6, J7]; refine Je (cj (M i j) • ·) (Jc rfl fun k _ => ?_)
       rw [bV, bU, bV, bU, gP]; by_cases z : (g i)⁻¹ * g k = L
       · rw [aE z]; exact Je (E i k • ·) (he L i k j (by rw [← z, L5]))
       · rw [aj z, c0, c0]).trans (by rw [← J7, ← J6]), ← J7, ← J6, e,
      hx _ fun N hN => by rw [Jm, K0, Ja]; exact hM _ (A.mul_mem' (o E hE L) hN), Js, Jr]
   change (∑ i, ∑ j, cj (M i j) • (v (g i) * (∑ k, E i k • F k j) * u (g i))) = 0
   exact (Jc rfl fun i _ => (Jc rfl fun j _ => by
    rw [show (∑ k, E i k • F k j) = ∑ L ∈ univ.image
      (fun p : Fin n × Fin n => (g p.1)⁻¹ * g p.2), ∑ k, gP g L E i k • F k j from
      (Jc rfl fun k _ => by
       conv_lhs => arg 1; rw [← cA g E]
       rw [Om, Ka]).trans J8, J6, J7, J9]).trans J8).trans (J8.trans (Jd fun L _ => d L))⟩
private lemma s2_k {A : SSa (Mat n)} {C : Mat n}
 (ho : ∀ B, (∀ E ∈ A, (star B * E).trace = 0) → (star B * C).trace = 0) : C ∈ A := by
 let P2 := PiLp 2 fun _ : Fin n × Fin n => ℂ; let V (X : Mat n) : P2 := tL 2 fun p => X p.1 p.2
 let T (v : P2) : Mat n := fun i j => v.ofLp (i, j)
 have hK : ∀ v E, ⟪v, V E⟫_ℂ = (star (T v) * E).trace := fun _ E => by
  rw [Oe, Lj]; exact J8.trans (Jc rfl fun j _ => Jc rfl fun i _ => Jq (E i j) _)
 let e : Submodule ℂ P2 :=
  ⟨⟨⟨{v | T v ∈ A}, A.add_mem'⟩, A.zero_mem'⟩, fun c _ h => A.smul_mem h c⟩
 have : CSp e := FiniteDimensional.complete ℂ e; let w := V C - e.starProjection (V C)
 have hR := (J2 e w).mp (e.sub_starProjection_mem_orthogonal (V C))
 exact show V C ∈ e from (Na.mp (inner_self_eq_zero.mp (show ⟪w, w⟫_ℂ = 0 by
  rw [Kh, hK w C, ho _ fun E hE => (hK w E).symm.trans (Nc.mp (hR (V E) hE)),
   Nc.mp (hR _ (Lk e _)), Np]))).symm ▸ Lk e (V C)
private lemma cV (D : STD Q) (hQ : IF Q D.trace) (act : G → VAt Q) (be : IOA D.trace act)
 (hn : 1 ≤ n) (g : Fin n → G) {A : SSa (Mat n)} (o : GS g A) :
 gI (iG Q act g A) = A := by
 let q i := act (g i); refine L8 (fun C c2 => s2_k fun B hB => ?_) fun C hC => by
  change sM H n C ∈ iG Q act g A; rw [intermedOfGraded, Ll]; exact aJ _ (Or.inr ⟨C, hC, rfl⟩)
 choose U u1 u2 ua uq ut using fun a => c5 D (act a) (be.2.2.1 a)
 rcases du g o U (fun a => star (U a)) u2 with ⟨p1, pa, ps, pm, pd⟩
 let K := (mV Q n).toStarSubalgebra; have a0 := ad Q n
 let S : Set (Op (MH H n)) := {X | X ∈ mV Q n ∧ ∀ M, (∀ E ∈ A, (star M * E).trace = 0) →
  (∑ i, ∑ j, cj (M i j) • (star (U (g i)) * mE X i j * U (g i))) = 0}
 have h0 : 0 ∈ S := ⟨K.zero_mem', fun _ _ => Jd fun _ _ => Jd fun _ _ => by rw [b7, Js, Jr, s2_q]⟩
 have h1 : 1 ∈ S := ⟨K.one_mem', fun M hM =>
  (Jc rfl fun i _ => Jc rfl fun j _ => by rw [b5]).trans (p1 M hM)⟩
 have ha : ∀ {X Y}, X ∈ S → Y ∈ S → X + Y ∈ S := fun ⟨x1, x2⟩ ⟨y1, y2⟩ =>
  ⟨K.add_mem' x1 y1, fun M m => (Jc rfl fun _ _ => Jc rfl fun _ _ => by rw [bR]).trans
   (pa x2 y2 M m)⟩
 have hm : ∀ y {X}, X ∈ S → dE q y * X ∈ S := fun y {X} ⟨x1, x2⟩ =>
  ⟨K.mul_mem' (aH q y) x1, fun M hM => (Jc rfl fun i _ => Jc rfl fun j _ => by
   rw [dE, cP, ua]).trans (pm y.1 x2 M hM)⟩
 have hr : ∀ {E}, E ∈ A → ∀ {X}, X ∈ S → sM H n E * X ∈ S := fun {E} hE {X} hx =>
  ⟨K.mul_mem' (ap Q n E) hx.1, fun M hM => (Jc rfl fun i _ => Jc rfl fun j _ => by
   rw [ah, Jc rfl fun k _ => by rw [ai, bU, Jn]]).trans <| pd E hE (fun L i k j hk => by
    have hw := Je Subtype.val (be.2.1 (g i) L ⟨_, uq (g k) ((a0 X).mp hx.1 k j)⟩).symm
    rw [hk, ua, ua, ua, s2_u (u1 _)] at hw
    exact (Je (fun z => star (U (g i)) * z * U (g i)) hw.symm).trans (s2_u (u2 _) _)) hx.2 M hM⟩
 have ts : ∀ x : Op H, D.trace (star x) = cj (D.trace x) := fun x =>
  (Jj x _ _).trans (inner_conj_symm _ _).symm
 have tc : ∀ (c : ℂ) (x : Op H), D.trace (c • x) = c * D.trace x := fun _ _ => Kd _ _ _
 have h0' := s2_t D (sM H n B) S (sR (dE q) ∪ sM H n '' (A : Set _)) h0 h1 ha
  (fun c {_} ⟨x1, x2⟩ => ⟨K.smul_mem x1 c, fun M m =>
   (Jc rfl fun _ _ => Jc rfl fun _ _ => by rw [bm]).trans (ps c x2 M m)⟩)
  (by rintro _ (⟨y, rfl⟩ | ⟨E, hE, rfl⟩)
      · exact ⟨fun _ => hm y, fun _ h => bJ q y ▸ hm (star y) h⟩
      · exact ⟨fun _ => hr hE, fun _ h => sT (H := H) E ▸ hr (A.star_mem' hE) h⟩)
  (by change sM H n C ∈ iG Q act g A at c2; rwa [intermedOfGraded, Ll] at c2)
  fun Y hy => by
   have t0 := Je (fun x => cj (D.trace x)) (hy.2 B hB)
   rw [show D.trace 0 = 0 from inner_zero_right _, Nv, cE D, map_sum] at t0
   rw [mT, show (∑ i, D.trace (mE (star Y * sM H n B) i i)) = 0 from
    (Jc rfl fun i _ => (show D.trace (mE (star Y * sM H n B) i i) =
     ∑ j, D.trace (mE (star Y) i j * mE (sM H n B) j i) by rw [ah, cE D]).trans
     (Jc rfl fun j _ => by
  rw [aF, ai, bV, Jo, tc, ts, ← ut (g j), ← rC (B j i), ← map_mul, ← tc])).trans
     (J8.trans ((Jc rfl fun j _ => by rw [cE D, map_sum]).symm.trans t0)), Js]
 rw [← sT, ← sX, mT,
  Jc rfl fun j _ => show D.trace (mE (sM H n (star C * B)) j j) = (star C * B) j j by
   rw [ai, tc, hQ.2.2.1, Jo]] at h0'
 have h1' := Je star ((mul_eq_zero.mp h0').resolve_left (inv_ne_zero (Og.mpr (Nat.ne_of_gt hn))))
 rw [c7, star_sum, Jc rfl fun j _ => (Jv _ j j).symm, Jm, K0] at h1'; exact h1'
private lemma s2_p (g : Fin n → G) (a : G) : gP g a 0 = 0 ∧
 (∀ (z : ℂ) C, gP g a (z • C) = z • gP g a C) ∧
 (∀ {b C}, gP g b C = C → gP g a C = if b = a then C else 0) ∧
 ∀ {ι : Type*} (s : Fs ι) (f : ι → Mat n), gP g a (∑ q ∈ s, f q) = ∑ q ∈ s, gP g a (f q) :=
 ⟨Mx.ext fun _ _ => ite_self 0,
  fun z _ => Mx.ext fun _ _ => by
   change (if _ then z * _ else 0) = z * if _ then _ else 0; rw [mul_ite, Js],
  fun {b C} hC => if h : b = a then (aE h).symm ▸ h ▸ hC else (aj h).symm ▸ Mx.ext fun i j => by
   dsimp only [gP]; exact if e : (g i)⁻¹ * g j = a then (aE e).trans
    (by rw [← hC, gP, aj fun c => h (c.symm.trans e)]; rfl) else aj e,
  fun s f => Mx.ext fun i j => by
   rw [gP, Om, Om]; exact if e : (g i)⁻¹ * g j = a then (aE e).trans
    (Jc rfl fun _ _ => (aE e).symm) else (aj e).trans (Jd fun _ _ => aj e).symm⟩
private lemma s2_j (g : Fin n → G) (A : SSa (Mat n)) (V : Fin n → Fin n → Mat n)
 (hL : ∀ r s, V r s ∈ A) (hE : ∀ r s, gP g ((g r)⁻¹ * g s) (V r s) = V r s) (C : Mat n)
 (hC : C = ∑ r, ∑ s, C r s • V r s) (U : G) : gP g U C ∈ A := by
 rcases s2_p g U with ⟨_, gc, gd, gs⟩; rw [Je (gP g U) hC, gs]
 refine A.sum_mem fun r _ => (gs _ _).symm ▸ A.sum_mem fun s _ => ?_
 rw [gc, gd (hE r s)]; split_ifs; exacts [A.smul_mem (hL r s) _, by rw [s2_q]; exact A.zero_mem']
private lemma cv [Nontrivial H] (D : STD Q) {act : G → VAt Q}
 (hmul : ∀ a b x, act (a * b) x = act a (act b x)) (hn : 1 ≤ n) (g : Fin n → G)
 (hm : ∀ U Y, Y ∈ mV Q n → (∀ x, Y * dE (fun i => act (g i)) x =
  dE (fun i => act (g i)) (act U x) * Y) → ∃ C, gP g U C = C ∧ Y = sM H n C)
 (P : VNA (MH H n)) (p1 : dS Q (fun i => act (g i)) ≤ P) (p2 : P ≤ mV Q n) :
 GS g (gI P) ∧ iG Q act g (gI P) = P := by
 let w i := act (g i); rcases bD D hn P p2 with ⟨K, cl, F, bi⟩
 let M := (mV Q n).toStarSubalgebra; let P0 := P.toStarSubalgebra; let A := gI P
 have p3 := ap Q n; have w0 := a3 w
 choose V hL hE ho using show ∀ r s, ∃ Dr ∈ A, gP g ((g r)⁻¹ * g s) Dr = Dr ∧
  K (sM H n (single r s 1)) = sM H n Dr from fun r s => by
  have hdP : gP g ((g r)⁻¹ * g s) (single r s 1) = single r s 1 := Mx.ext fun i j => by
   rw [gP, Jw]; exact if h : r = i ∧ s = j then by rw [h.1, h.2, aE rfl, aE ⟨rfl, rfl⟩]
    else by rw [aj h, ite_self]
  have ms := p3 (single r s 1); rcases hm _ _ (p2 (cl.1 _ ms)) fun x => by
   have a1 := F _ ms 1 P0.one_mem' _ (p1 (w0 x))
   have a2 := F _ ms _ (p1 (w0 (act ((g r)⁻¹ * g s) x))) 1 P0.one_mem'
   rw [Jn, Jn] at a1; rw [Jo, Jo] at a2; rw [← a1, ← a2, bO hmul g hdP x] with ⟨Dr, e1, e2⟩
  exact ⟨Dr, show sM H n Dr ∈ P from e2 ▸ cl.1 _ ms, e1, e2⟩
 have hl {B : Type u} [AddCommMonoid B] (E : B → B) (S : Set B) (e0 : E 0 = 0)
  (ea : ∀ {x y}, x ∈ S → y ∈ S → E (x + y) = E x + E y)
  (es : ∀ s : Fs (Fin n), ∀ {f : Fin n → B}, (∀ a, f a ∈ S) → ∑ a ∈ s, f a ∈ S)
  (s : Fs (Fin n)) (f : Fin n → B) (hf : ∀ a, f a ∈ S) : E (∑ a ∈ s, f a) = ∑ a ∈ s, E (f a) := by
   induction s using Qa with
   | empty => rw [s2_e, s2_e]; exact e0
   | @insert a s ha ih => rw [Lc ha, Lc ha, ea (hf a) (es s hf), ih]
 have hE2 (f : Fin n → Fin n → Op (MH H n)) (hf : ∀ r s, f r s ∈ P) :
  K (∑ r, ∑ s, f r s * sM H n (single r s 1)) = ∑ r, ∑ s, f r s * sM H n (V r s) := by
   have h1 := hl K (mV Q n) (cl.2.1 0 P0.zero_mem') (fun hx hy => bi _ hx _ hy)
    (fun s {_} h => M.sum_mem fun b _ => h b) univ
   refine (h1 _ fun r => M.sum_mem fun s _ => M.mul_mem' (p2 (hf r s)) (p3 _)).trans
    (Jc rfl fun r _ => (h1 _ fun s => M.mul_mem' (p2 (hf r s)) (p3 _)).trans
      (Jc rfl fun s _ => ?_))
   have hb := F _ (p3 (single r s 1)) _ (hf r s) 1 P0.one_mem'; rw [Jo, Jo] at hb; rw [hb, ho]
 have dec (Y) (f : Fin n → Fin n → Op (MH H n)) (d1 : ∀ i j, mE (f i j) i i = mE Y i j)
  (d0 : ∀ i j r, r ≠ i → mE (f r j) i r = 0) : Y = ∑ r, ∑ s, f r s * sM H n (single r s 1) :=
  (af fun i j => by
  rw [bS, J0 i fun r hr => (bS _ _ i j).trans (Jd fun s _ => by rw [s2_r, d0 i s r hr, ite_self]),
   bS, J0 j fun s hs => by rw [s2_r, aj hs], s2_r, aE rfl, d1]).symm
 refine ⟨fun C c2 U => ?_, L8 ((Ll _).le.trans <| aU <| by
   rintro _ (⟨x, rfl⟩ | ⟨_, hC, rfl⟩); exacts [p1 (w0 x), hC]) fun X x0 => ?_⟩
 · have hC : C = ∑ r, ∑ s, C r s • V r s := scalarMat_injective (H := H) n <| by
    rw [← cl.2.1 _ c2, dec (sM H n C) (fun r s => C r s • 1)
     (fun i j => by rw [bm, b5, aE rfl, ai])
     (fun i j r hr => by rw [bm, b5, aj (O6 hr), s2_q]),
     hE2 _ fun r s => P0.smul_mem P0.one_mem' (C r s)]
    refine af fun i j => ?_; rw [ai, bS, Om, Ka]; refine Jc rfl fun r _ => ?_
    rw [bS, Om, Ka]; exact Jc rfl fun s _ => by rw [bU, Jn, bm, ai, bs, Lo, O3]
   exact s2_j g A V hL hE C hC U
 · let f r s := dE w ((w r).symm ⟨mE X r s, (ad Q n X).mp (p2 x0) r s⟩)
   have hX := (cl.2.1 X x0).symm.trans ((Je K (dec X f
    (fun i j => by rw [ac, aE rfl, J4]) (fun i j r hr => by rw [ac, aj (O6 hr)]))).trans
    (hE2 f fun _ _ => p1 (w0 _)))
   let G0 := (vG (sR (dE w) ∪ sM H n '' (A : Set _))).toStarSubalgebra
   change X ∈ iG Q act g A; rw [intermedOfGraded, Ll, hX]
   exact G0.sum_mem fun r _ => G0.sum_mem fun s _ =>
    G0.mul_mem' (aJ _ (Or.inl ⟨_, rfl⟩)) (aJ _ (Or.inr ⟨_, hL r s, rfl⟩))
end
private lemma s2_g {E : Type u} [NACG E] [IPS E] [CSp E] [Nontrivial E] {G : Type v} [Group G]
 [DecidableEq G] {n : ℕ} (g : Fin n → G) {N M : VNA E}
 (IG : SSa (Mat n) → VNA E) (sm : Mat n → Op E)
 (s1 : sm 1 = 1) (sc : ∀ (c : ℂ) A, sm (c • A) = c • sm A)
 (mm : ∀ A B, sm (A * B) = sm A * sm B) (si : Injective sm)
 (hd : ∀ {A C}, C ∈ A → sm C ∈ IG A) (hm : ∀ {a b}, a ≤ b → IG a ≤ IG b)
 (hp : ∀ A, N ≤ IG A ∧ IG A ≤ M) (hcv : ∀ {A}, GS g A → ∀ C, sm C ∈ IG A ↔ C ∈ A)
 (hJ : ∀ Y, Y ∈ rK N M ↔ ∃ C, gP g 1 C = C ∧ Y = sm C)
 (hcm : ∀ {A Y Z}, Y ∈ N.commutant → (∀ B ∈ A, sm B * Y = Y * sm B) → Z ∈ IG A → Z * Y = Y * Z) :
 (∀ a b, GS g a → GS g b → (a ≤ b ↔ IG a ≤ IG b)) ∧
 (∀ A, GS g A → (∀ Y, Y ∈ rK N (IG A) ↔ ∃ C ∈ A, gP g 1 C = C ∧ Y = sm C) ∧
   (∀ Y, Y ∈ rK (IG A) M ↔ ∃ C, (∀ B ∈ A, B * C = C * B) ∧ gP g 1 C = C ∧ Y = sm C) ∧
   (IsFactor (IG A) ↔ IsGradedFactorSubalgebra g A)) :=
 ⟨fun _ _ _ h2 => ⟨hm, fun h _ hC => (hcv h2 _).mp (h (hd hC))⟩, fun A hA => by
  have gi := hcv hA; rcases hp A with ⟨p1, p2⟩
  have V : ∀ Y, Y ∈ rK (IG A) M ↔
   ∃ C, (∀ B ∈ A, B * C = C * B) ∧ gP g 1 C = C ∧ Y = sm C := fun Y =>
   ⟨fun ⟨h1, h2⟩ => by
     rcases (hJ Y).mp ⟨Jg.mpr fun Z hZ => Jg.mp h1 Z (p1 hZ), h2⟩ with ⟨C, hC, rfl⟩
     exact ⟨C, fun B hB => si (by rw [mm, mm]; exact Jg.mp h1 _ (hd hB)), hC, rfl⟩,
    fun ⟨C, hB, hC, hY⟩ => hY ▸ ⟨Jg.mpr fun _ => hcm ((hJ _).mpr ⟨C, hC, rfl⟩).1 (fun B hb => by
     rw [← mm, ← mm, hB B hb]), ((hJ _).mpr ⟨C, hC, rfl⟩).2⟩⟩
  exact ⟨fun Y => ⟨fun ⟨h1, h2⟩ => let ⟨C, hC, hY⟩ := (hJ Y).mp ⟨h1, p2 h2⟩
     ⟨C, (gi C).mp (hY ▸ h2), hC, hY⟩,
    fun ⟨C, hCA, hC, hY⟩ => hY ▸ ⟨((hJ _).mpr ⟨C, hC, rfl⟩).1, hd hCA⟩⟩, V,
   fun hF => ⟨hA, fun Z hZ hS h1 => by
    rcases hF.2 _ (hd hZ) ((V _).mpr ⟨Z, fun B hB => (hS B hB).symm, h1, rfl⟩).1 with ⟨c, hc⟩
    rw [← s1, ← sc] at hc; exact ⟨c, si hc⟩⟩,
   fun ⟨_, hv⟩ => ⟨inferInstance, fun Y hY hR => by
    rcases (V Y).mp ⟨hR, p2 hY⟩ with ⟨Z, hS, h1, rfl⟩
    rcases hv Z ((gi Z).mp hY) (fun B hB => (hS B hB).symm) h1 with ⟨c, rfl⟩
    exact ⟨c, by rw [sc, s1]⟩⟩⟩⟩
theorem diagonal_galois_correspondence {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {G : Type v} [Group G] [DecidableEq G]
 {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
 (act : G → VNAAut Q) (hout : IsOuterAction D.trace act) {n : ℕ} (hn : 1 ≤ n) (g : Fin n → G) :
 let N := diagonalSubfactor Q (fun i => act (g i))
 let M := matrixVNA Q n
 (∀ P : VonNeumannAlgebra (MatrixHilbert H n), N ≤ P → P ≤ M →
  IsGradedStarSubalgebra g (gradedOfIntermed P) ∧
  intermedOfGraded Q act g (gradedOfIntermed P) = P) ∧
 (∀ A : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ), IsGradedStarSubalgebra g A →
  N ≤ intermedOfGraded Q act g A ∧ intermedOfGraded Q act g A ≤ M ∧
  gradedOfIntermed (intermedOfGraded Q act g A) = A) ∧
 (∀ A₁ A₂ : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ),
  IsGradedStarSubalgebra g A₁ → IsGradedStarSubalgebra g A₂ →
  (A₁ ≤ A₂ ↔ intermedOfGraded Q act g A₁ ≤ intermedOfGraded Q act g A₂)) ∧
 (∀ A : StarSubalgebra ℂ (Mx (Fin n) (Fin n) ℂ), IsGradedStarSubalgebra g A →
  (∀ Y, Y ∈ relCommutant N (intermedOfGraded Q act g A) ↔
    ∃ C ∈ A, gradedPart g 1 C = C ∧ Y = scalarMat H n C) ∧
  (∀ Y, Y ∈ relCommutant (intermedOfGraded Q act g A) M ↔
    ∃ C : Mx (Fin n) (Fin n) ℂ, (∀ B ∈ A, B * C = C * B) ∧
      gradedPart g 1 C = C ∧ Y = scalarMat H n C) ∧
      (IsFactor (intermedOfGraded Q act g A) ↔ IsGradedFactorSubalgebra g A)) := by
 intro N M; have : Nontrivial H := hQ.1.1; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
 let w i := act (g i); have p0 := ap Q n; have w0 := a3 w
 have eN := a1 D hn w fun i => hout.2.2.1 (g i)
 have hm (U Y) (hY : Y ∈ M) (j0 : ∀ x, Y * dE w x = dE w (act U x) * Y) :
  ∃ C, gP g U C = C ∧ Y = sM H n C := by
  have y0 := (ad Q n Y).mp hY
  have d2 (i j x) : (act (g i * U) x).1 * mE Y i j = mE Y i j * (act (g j) x).1 := by
   have u := Je (fun T => mE T i j) (j0 x).symm; rwa [dE, cP, dE, bN, ← hout.2.1] at u
  choose c hc using show ∀ i j, ∃ c : ℂ, (g i)⁻¹ * g j = U → mE Y i j = c • 1 from fun i j =>
   if m0 : (g i)⁻¹ * g j = U then let ⟨c, e⟩ := hQ.1.2 _ (y0 i j) (Jg.mpr fun q hq => by
    have u := d2 i j ((act (g j)).symm ⟨q, hq⟩)
    rwa [show g i * U = g j by rw [← m0, L5], J4] at u); ⟨c, fun _ => e⟩
   else ⟨0, fun e => (m0 e).elim⟩
  exact ⟨gP g U c, Mx.ext fun i j => by
    dsimp only [gP]; exact if h : (g i)⁻¹ * g j = U then aE h else (aj h).trans (aj h).symm,
   af fun i j => by
    rw [ai]; dsimp only [gP]; by_cases m0 : (g i)⁻¹ * g j = U
    · rw [aE m0]; exact hc i j m0
    · rw [aj m0, c0]; exact bx hQ.1 (h := (act (g i * U)).symm.trans (act (g j)))
       (fun ⟨u, m1, m2, m3, m4⟩ => hout.2.2.2 (g j * (g i * U)⁻¹)
        (fun h => m0 (by rw [eq_of_mul_inv_eq_one h, L4]))
        ⟨u, m1, m2, m3, fun x => by
     rw [hout.2.1, show act (g i * U)⁻¹ x = (act (g i * U)).symm x from
      ((act _).symm_apply_eq.mpr (by rw [← hout.2.1, Kl, hout.1])).symm]; exact m4 x⟩)
       (y0 i j) fun z => by rw [J3]; have u := d2 i j ((act (g i * U)).symm z); rwa [J4] at u⟩
 have c2 : ∀ {A}, GS g A → _ = A := cV D hQ act hout hn g
 have V : ∀ A, iG Q act g A = vG (sR (dE w) ∪ sM H n '' (A : Set _)) := fun _ => Ll _
 have hp : ∀ A, N ≤ iG Q act g A ∧ iG Q act g A ≤ M := fun A => by
  change dS Q w ≤ _ ∧ _; rw [V, bu]; exact ⟨aU fun _ hx => aJ _ (Or.inl hx),
   aU (by rintro _ (⟨x, rfl⟩ | ⟨C, _, rfl⟩); exacts [aH w x, p0 C])⟩
 rcases s2_g g (iG Q act g) (sM H n) sM1 sC sX (scalarMat_injective n)
  (fun {A _} hC => (V A).symm ▸ aJ _ (Or.inr ⟨_, hC, rfl⟩))
  (fun h => by rw [V, V]; exact aU (by
   rintro _ (⟨x, rfl⟩ | ⟨C, hC, rfl⟩); exacts [aJ _ (Or.inl ⟨x, rfl⟩), aJ _ (Or.inr ⟨C, h hC,
    rfl⟩)]))
  hp (fun hA C => SetLike.ext_iff.mp (c2 hA) C)
  (fun Y => ⟨fun ⟨h1, h2⟩ => hm 1 Y h2 fun x => by rw [hout.1]; exact (Jg.mp h1 _ (w0 x)).symm,
   fun ⟨C, hC, hY⟩ => hY ▸ ⟨Jg.mpr fun Z hZ => by
    rcases (eN Z).mp hZ with ⟨x, rfl⟩
    have u := (bO hout.2.1 g hC x).symm; rwa [hout.1] at u, p0 C⟩⟩)
  (fun {A _ _} h1 h2 hZ => (aV ((V A) ▸ hZ)
   (by rintro _ (⟨x, rfl⟩ | ⟨B, hb, rfl⟩); exacts [Jg.mp h1 _ (w0 x), h2 B hb])
   (by rintro _ (⟨x, rfl⟩ | ⟨B, hb, rfl⟩)
       · rw [← bJ]; exact Jg.mp h1 _ (w0 _)
       · rw [← sT]; exact h2 _ (A.star_mem' hb))).symm) with ⟨g3, g4⟩
 exact ⟨cv D hout.2.1 hn g hm, fun A hA => ⟨(hp A).1, (hp A).2, c2 hA⟩, g3, g4⟩
/-- A tuple `g : Fin n → G` admits a nontrivial **double-product factorization** if its multiset
of entries can be reindexed as `k s * f * c t` over `Fin m × F × Fin d` for a finite subgroup `F
≤ G` with either `|F| ≥ 2` or `1 < d < n`. -/
def HasDoubleProductFactorization {G : Type v} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ (m d : ℕ) (F : Subgroup G) (_ : Fintype F) (k : Fin m → G) (c : Fin d → G)
 (e : Fin m × F × Fin d ≃ Fin n),
 (2 ≤ card F ∨ (1 < d ∧ d < n)) ∧
 ∀ (s : Fin m) (f : F) (t : Fin d), g (e (s, f, t)) = k s * (f : G) * c t
/-- A tuple `g : Fin n → G` is **bi-indecomposable** if it admits no nontrivial double-product
factorization. -/
def IsBiIndecomposable {G : Type v} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ¬ HasDoubleProductFactorization g
/-- A **lifted outer cocycle action** `(φ, u)` of a group `F` on `(Q, τ)` (equivalently, an outer
kernel `F ↪ Out(Q)` with vanishing Connes obstruction in `H³(F, 𝕋)`): `φ 1 = id`, `φ f` is
non-inner for `f ≠ 1`, each `u(f₁, f₂) ∈ U(Q)` is normalized with `φ_{f₁} ∘ φ_{f₂} = Ad(u(f₁,
f₂)) ∘ φ_{f₁ f₂}`, and `φ_{f₁}(u(f₂, f₃)) u(f₁, f₂ f₃) = u(f₁, f₂) u(f₁ f₂, f₃)`. -/
def IsLiftedCocycleAction {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ)
 (F : Type) [Group F] (φ : F → VNAAut Q) (u : F → F → Q.toStarSubalgebra) : Prop :=
  (∀ f : F, IsTracePreservingAut τ (φ f)) ∧
  (∀ x : Q.toStarSubalgebra, φ 1 x = x) ∧
  (∀ f : F, f ≠ 1 → ¬ IsInnerAut (φ f)) ∧
  (∀ f₁ f₂ : F,
 (u f₁ f₂ : H →L[ℂ] H) * star (u f₁ f₂ : H →L[ℂ] H) = 1 ∧
 star (u f₁ f₂ : H →L[ℂ] H) * (u f₁ f₂ : H →L[ℂ] H) = 1) ∧
  (∀ f : F, u 1 f = 1 ∧ u f 1 = 1) ∧
  (∀ (f₁ f₂ : F) (x : Q.toStarSubalgebra),
 (φ f₁ (φ f₂ x) : H →L[ℂ] H) =
  (u f₁ f₂ : H →L[ℂ] H) * (φ (f₁ * f₂) x : H →L[ℂ] H) * star (u f₁ f₂ : H →L[ℂ] H)) ∧
  (∀ f₁ f₂ f₃ : F,
 (φ f₁ (u f₂ f₃) : H →L[ℂ] H) * (u f₁ (f₂ * f₃) : H →L[ℂ] H) =
  (u f₁ f₂ : H →L[ℂ] H) * (u (f₁ * f₂) f₃ : H →L[ℂ] H))
/-- A tuple of trace-preserving automorphisms `α : Fin n → VNAAut Q` admits a nontrivial
**`H³`-liftable double-product factorization** if, up to inner perturbation (`SameOutClass`), it
reindexes as `κ s ∘ φ f ∘ γ t` over `Fin m × F × Fin d` for a finite group `F` with an outer
lifted cocycle action `(φ, u)` on `Q` and either `|F| ≥ 2` or `1 < d < n`. -/
def HasLiftableDoubleProduct {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] {Q : VonNeumannAlgebra H} (τ : (H →L[ℂ] H) → ℂ) {n : ℕ}
 (α : Fin n → VNAAut Q) : Prop := ∃ (m d : ℕ) (F : Type) (_ : Group F) (_ : Fintype F)
 (φ : F → VNAAut Q) (u : F → F → Q.toStarSubalgebra)
 (κ : Fin m → VNAAut Q) (γ : Fin d → VNAAut Q) (e : Fin m × F × Fin d ≃ Fin n),
 IsLiftedCocycleAction τ F φ u ∧
 (∀ s : Fin m, IsTracePreservingAut τ (κ s)) ∧
 (∀ t : Fin d, IsTracePreservingAut τ (γ t)) ∧
 (2 ≤ card F ∨ (1 < d ∧ d < n)) ∧
 ∀ (s : Fin m) (f : F) (t : Fin d), SameOutClass (α (e (s, f, t))) ((γ t).trans ((φ f).trans (κ s)))
private noncomputable def ao {n : ℕ} (A : Mat n) : MH ℂ n →ₗ[ℂ] MH ℂ n where
 toFun v := tL 2 fun i => ∑ j, A i j * v.ofLp j
 map_add' u v := pE fun i => by
  change (∑ j, A i j * (u.ofLp j + v.ofLp j)) = (∑ j, A i j * u.ofLp j) + ∑ j, A i j * v.ofLp j
  rw [← N9]; exact Jc rfl fun _ _ => N1 _ _ _
 map_smul' c v := pE fun i => by
  change (∑ j, A i j * (c * v.ofLp j)) = c * ∑ j, A i j * v.ofLp j
  rw [J6]; exact Jc rfl fun _ _ => mul_left_comm _ _ _
private lemma aT {n : ℕ} {A : Mat n} (f : A ≠ 0) :
 0 < (Matrix.trace (star A * A)).re ∧ (Matrix.trace (star A * A)).im = 0 := by
 have c : (star A * A).trace = ((∑ j, ∑ i, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Mx.trace, ofReal_sum]; exact Jc rfl fun _ _ => by
   rw [Mx.diag, Ju, ofReal_sum]; exact Jc rfl fun _ _ => by rw [Jv, Jq, ← Jt, Kq, Kp]
 rw [c, ofReal_re, ofReal_im]; exact ⟨L9 (Ob fun _ _ => Ob fun _ _ => Qi _) fun h => f <|
  Mx.ext fun i j => norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
   (Oa fun _ _ => Qi _).mp ((Oa fun _ _ => Ob fun _ _ => Qi _).mp h.symm j (Kr j)) i (Kr i), rfl⟩
private lemma s2_h {n : ℕ} {x : Mat n} (hx : star x = x)
 (W : Submodule ℂ (MH ℂ n)) (hW : ∀ v ∈ W, ao x v ∈ W) :
 ∃ (b : Fin (finrank ℂ W) → MH ℂ n) (μ : Fin (finrank ℂ W) → ℝ),
  (∀ i, b i ∈ W ∧ ‖b i‖ = 1 ∧ ao x (b i) = (μ i : ℂ) • b i) ∧
  ∀ v ∈ W, v = ∑ i, ⟪b i, v⟫_ℂ • b i := by
 have hS : @LinearMap.IsSymmetric ℂ ↥W _ _ _ ((ao x).restrict hW) := fun u v => by
  change ⟪ao x u.1, v.1⟫_ℂ = ⟪u.1, ao x v.1⟫_ℂ; conv_rhs => rw [← hx]
  rw [Oe, Oe, Jc rfl fun i _ => show ⟪(ao x u.1).ofLp i, v.1.ofLp i⟫_ℂ =
   ∑ j, cj (x i j) * v.1.ofLp i * cj (u.1.ofLp j) by
    rw [RCLike.inner_apply]; change v.1.ofLp i * cj (∑ j, x i j * u.1.ofLp j) = _
    rw [map_sum, J6]; exact Jc rfl fun j _ => by rw [map_mul, mul_left_comm, ← Ja], J8]
  exact Jc rfl fun j _ => by
   rw [RCLike.inner_apply]; change _ = (∑ i, (star x) j i * v.1.ofLp i) * cj (u.1.ofLp j)
   rw [J7]; exact Jc rfl fun i _ => by rw [Jv, Jt]
 have hk : finrank ℂ W = finrank ℂ W := rfl; let eb := hS.eigenvectorBasis hk
 exact ⟨fun i => (eb i).1, hS.eigenvalues hk, fun i => ⟨(eb i).2, eb.orthonormal.1 i, by
   have h := Je Subtype.val (hS.apply_eigenvectorBasis hk i); rwa [Qd] at h⟩,
  fun v hv => by have h := Je Subtype.val (eb.sum_repr' ⟨v, hv⟩).symm; rwa [Kj] at h⟩
private lemma bP {n : ℕ} {p : Mat n} (hp : p * p = p) (hs : star p = p) : ∃ r : ℕ, p.trace = r := by
 rcases s2_h hs ⊤ (fun _ _ => trivial) with ⟨b, d, t, V⟩
 have hd : ∀ a, d a = 0 ∨ d a = 1 := fun a => by
  have h0 : b a ≠ 0 := fun h => Nb (by rw [← (t a).2.1, h, norm_zero])
  have hr : d a * d a = d a := by
   refine ofReal_injective ?_; rw [Lu]
   exact J5 ℂ h0 (show ((d a : ℂ) * d a) • b a = (d a : ℂ) • b a by
    rw [← bs, ← (t a).2.2, ← (ao p).map_smul, ← (t a).2.2]
    refine (pE fun i => ?_).trans (Je (fun M => ao M (b a)) hp)
    change (∑ k, p i k * ∑ j, p k j * (b a).ofLp j) = ∑ j, (p * p) i j * (b a).ofLp j
    rw [Jc rfl fun _ _ => J6 _ _ _, J8]; exact Jc rfl fun _ _ => by
      rw [Ju, J7]; exact Jc rfl fun _ _ => (Ja _ _ _).symm)
  exact (mul_eq_zero.mp (show d a * (d a - 1) = 0 by rw [Nz, hr, Jo, Nn])).imp_right Na.mp
 let e (i : Fin n) : MH ℂ n := tL 2 fun j => if j = i then 1 else 0
 have he : ∀ (u : MH ℂ n) i, ⟪e i, u⟫_ℂ = u.ofLp i := fun u i => by
  rw [Oe, J0 i fun _ h => by change _ * cj (if _ then _ else _) = 0; rw [aj h, Nv, Js]]
  change _ * cj (if _ then _ else _) = _; rw [aE rfl, map_one, Jo]
 refine ⟨(univ.filter fun a => d a = 1).card, ?_⟩
 have h1 : p.trace = ∑ i, ∑ a, (d a : ℂ) * (‖(b a).ofLp i‖ ^ 2 : ℝ) := Jc rfl fun i _ => by
  have hi : p i i = ⟪e i, ao p (e i)⟫_ℂ := by
   rw [he]; change p i i = ∑ j, p i j * (e i).ofLp j
   exact ((J0 i fun j h => by change p i j * (if _ then _ else _) = 0; rw [aj h, Js]).trans
    (by change p i i * (if _ then _ else _) = _; rw [aE rfl, Jo])).symm
  rw [Mx.diag_apply, hi, show ao p (e i) = ∑ a, ⟪b a, e i⟫_ℂ • (d a : ℂ) • b a by
   conv_lhs => rw [V (e i) trivial]
   rw [map_sum]; exact Jc rfl fun a _ => by rw [(ao p).map_smul, (t a).2.2], inner_sum]
  exact Jc rfl fun a _ => by
   rw [Kd, Kd, he, ← inner_conj_symm, he, mul_left_comm, Jq (cj _), Kq, Kp]
 rw [h1, J8, Jc rfl fun a _ => by rw [← J6, ← ofReal_sum, ← pN, (t a).2.1, one_pow, Lv, Jo],
  Jc rfl fun a _ => show (d a : ℂ) = if d a = 1 then 1 else 0 by
   rcases hd a with h | h <;> rw [h]
   exacts [by rw [aj zero_ne_one, ofReal_zero], by rw [aE rfl, ofReal_one]],
  ← Fs.sum_filter, Od, s2_f, Jo]
private lemma c9 {n : ℕ} (hn : 1 ≤ n) (B : SSa (Mat n)) : ∃ (d : ℕ) (p : Fin d → Mat n), 1 ≤ d ∧
  (∀ t, p t ∈ B ∧ p t * p t = p t ∧ star (p t) = p t ∧ p t ≠ 0) ∧
  (∀ f l, f ≠ l → p f * p l = 0) ∧ (∑ t, p t) = 1 ∧
  ∀ t, ∀ b ∈ B, ∃ c : ℂ, p t * b * p t = c • p t := by
 let P (q : Mat n) := q ∈ B ∧ q * q = q ∧ star q = q ∧ q ≠ 0
 have hZ : ∀ {q}, P q → ∃ r : ℕ, 1 ≤ r ∧ q.trace = r := fun ⟨_, hq, hs, h0⟩ =>
  let ⟨r, ht⟩ := bP hq hs; ⟨r, nP fun hr => (lt_irrefl (0 : ℝ)) <| by
   have z := (aT h0).1; rwa [hs, hq, ht, hr, Nat.cast_zero, zero_re] at z, ht⟩
 have U : ∀ {q}, P q → (¬∀ b ∈ B, ∃ c : ℂ, q * b * q = c • q) →
  ∃ g, P g ∧ q * g = g ∧ g * q = g ∧ g ≠ q := fun {q} ⟨hq, Q, x9, q3⟩ hY => by
  have ⟨y, hy, hny⟩ : ∃ y ∈ B, ∀ c : ℂ, q * y * q + star (q * y * q) ≠ c • q := not_not.mp fun h =>
   hY fun b hb => by
    have H : ∀ y ∈ B, ∃ c : ℂ, q * y * q + star (q * y * q) = c • q :=
     fun y hy => not_not.mp fun hn => h ⟨y, hy, fun c e => hn ⟨c, e⟩⟩
    rcases H b hb with ⟨c₁, h1⟩; rcases H (I • b) (B.smul_mem hb I) with ⟨c₂, h2⟩
    rw [bV, bU, Kb, sD, conj_I, neg_smul, ← sub_eq_add_neg] at h2
    have h4 := Je ((2⁻¹ : ℂ) • ·) (show (2 : ℂ) • (q * b * q) = (c₁ - I * c₂) • q by
     rw [sub_smul, ← bs, ← h1, ← h2, N4, bs, bs, I_mul_I, neg_one_smul, neg_one_smul,
      sub_neg_eq_add, add_sub_add_right_eq_sub, sub_neg_eq_add, two_smul])
    rw [bs, bs, O1 (two_ne_zero : (2 : ℂ) ≠ 0), c1 ℂ] at h4; exact ⟨_, h4⟩
  have hu : q * y * q ∈ B := B.mul_mem' (B.mul_mem' hq hy) hq; let x := q * y * q + star (q * y * q)
  have hx : x ∈ B := B.add_mem' hu (B.star_mem' hu)
  have x1 : star x = x := by rw [star_add, K0, add_comm]
  have x2 : q * x = x := by
   dsimp only [x]; rw [N1, Jm, Jm, x9, ← Ja q (q * y), ← Ja q q, Q, ← Ja q q, Q]
  have x3 : x * q = x := by
   dsimp only [x]; rw [N2, Ja (q * y) q q, Q, Jm, Jm, x9, Ja q (star y * q) q, Ja (star y) q q, Q]
  have K (A C : Mat n) (v) : ao (A * C) v = ao A (ao C v) := pE fun r => by
   change (∑ k, (A * C) r k * v.ofLp k) = ∑ l, A r l * ∑ k, C l k * v.ofLp k
   exact ((Jc rfl fun k _ => by rw [Ju, J7]).trans J8).trans
    (Jc rfl fun l _ => (Jc rfl fun k _ => Ja (A r l) _ _).trans (J6 _ _ (A r l)).symm)
  let V := LinearMap.range (ao q)
  have z0 : ∀ v ∈ V, ao q v = v := by rintro _ ⟨_, rfl⟩; rw [← K, Q]
  rcases s2_h x1 V (by rintro _ ⟨_, rfl⟩; exact ⟨_, by rw [← K, x2]⟩) with ⟨b, G, hb, hs⟩
  have hb0 : ∀ i, b i ≠ 0 := fun i h => Nb (by rw [← (hb i).2.1, h, norm_zero])
  have y9 {A C : Mat n} (hA : A * q = A) (hC : C * q = C) (hi : ∀ i, ao A (b i) = ao C (b i)) :
   A = C := Mx.ext fun r s => by
    have z := Je (fun u => u.ofLp r) (show ao A (tL 2 fun k => if k = s then 1 else 0) = ao C _ by
     rw [← hA, ← hC, K, K, hs _ ⟨_, rfl⟩, map_sum (ao A), map_sum (ao C)]
     exact Jc rfl fun i _ => by rw [(ao A).map_smul, (ao C).map_smul, hi])
    have hk : ∀ M : Mat n, (∑ j, M r j * if j = s then (1 : ℂ) else 0) = M r s := fun M =>
     (J0 s fun _ h => by rw [aj h, Js]).trans (by rw [aE rfl, Jo])
    exact (hk A).symm.trans (z.trans (hk C))
  let i₀ : Fin (finrank ℂ V) := ⟨0,
   nP fun h0 => q3 (y9 Q (Jr q) fun i => (h0 ▸ i).elim0)⟩
  let d := G i₀
  have as (c : ℂ) (M : Mat n) (u) : ao (c • M) u = c • ao M u := pE fun r => by
   change (∑ j, c * M r j * u.ofLp j) = c * ∑ j, M r j * u.ofLp j
   exact (Jc rfl fun j _ => Ja c (M r j) (u.ofLp j)).trans (J6 _ _ c).symm
  have ⟨w, hw⟩ : ∃ i, G i ≠ d := not_not.mp fun h => hny d <| y9 x3 (by rw [bU, Q]) fun i => by
   rw [(hb i).2.2, show G i = d from not_not.mp fun hi => h ⟨i, hi⟩, as, z0 _ (hb i).1]
  let e (r : ℝ) : Mat n := (((d - r)⁻¹ : ℝ) : ℂ) • (x - (r : ℂ) • q)
  have z1 : ∀ r i, ao (e r) (b i) = (((d - r)⁻¹ * (G i - r) : ℝ) : ℂ) • b i := fun r i => by
   have sb (M N : Mat n) (u) : ao (M - N) u = ao M u - ao N u := pE fun r => by
    change (∑ j, (M r j - N r j) * u.ofLp j) = (∑ j, M r j * u.ofLp j) - ∑ j, N r j * u.ofLp j
    exact (Jc rfl fun j _ => N0 (M r j) (N r j) (u.ofLp j)).trans (s2_d _ _)
   rw [as, sb, as, (hb i).2.2, z0 _ (hb i).1, ← sub_smul, bs, Lu, ofReal_sub]
  classical
  let S : Fs ℝ := (univ.image G).erase d
  rcases (show ∀ T : Fs ℝ, ∃ g ∈ B, star g = g ∧ q * g = g ∧ g * q = g ∧
   ∀ i, ao g (b i) = (∏ r ∈ T, (((d - r)⁻¹ * (G i - r) : ℝ) : ℂ)) • b i from fun T => by
   induction T using Qa with
   | empty => exact ⟨q, hq, x9, Q, Q, fun i => by rw [Fs.prod_empty, c1 ℂ, z0 _ (hb i).1]⟩
   | @insert a T ha ih =>
    rcases ih with ⟨g, hg, gs, _, y3, y0⟩
    have h1 : q * e a = e a := by rw [bV, Nz, bV, x2, Q]
    have h2 : e a * q = e a := by rw [bU, N0, bU, x3, Q]
    refine ⟨e a * g, B.mul_mem' (B.smul_mem (B.sub_mem hx (B.smul_mem hq _)) _) hg, ?_,
     by rw [← Ja, h1], by rw [Ja, y3], fun i => by
      rw [K, y0, (ao _).map_smul, z1, bs, Fs.prod_insert ha, Jq]⟩
    rw [Jm, gs, show star (e a) = e a by rw [Kb, star_sub, Kb, x1, x9, sD, Ow, Ow]]
    exact y9 (by rw [Ja, h2]) (by rw [Ja, y3]) fun i => by
     rw [K, K, z1, y0, (ao _).map_smul, (ao _).map_smul, y0, z1, bs, bs, Jq]) S
   with ⟨g, hg, gs, l1, y3, y0⟩
  have hD (i) : (∏ r ∈ S, (((d - r)⁻¹ * (G i - r) : ℝ) : ℂ)) = if G i = d then 1 else 0 :=
   if hi : G i = d then by
     rw [aE hi, hi]; exact fO fun r hr => by
      rw [O1 (sub_ne_zero.mpr (O6 (Fs.ne_of_mem_erase hr))), Lv]
    else (aj hi).symm ▸ fZ (Fs.mem_erase.mpr ⟨hi, fI G (Kr i)⟩)
     (by rw [Nn, Js, ofReal_zero])
  refine ⟨g, ⟨hg, y9 (by rw [Ja, y3]) y3 fun i => ?_, gs, fun h => hb0 i₀ (by
    have z := y0 i₀; have r := as 0 0 (b i₀); rw [c0 ℂ, c0 ℂ] at r
    rw [h, r, hD, aE rfl, c1 ℂ] at z; exact z.symm)⟩, l1, y3,
   fun h => hb0 w (by have z := y0 w; rwa [h, z0 _ (hb w).1, hD, aj hw, c0 ℂ] at z)⟩
  rw [K, y0, (ao g).map_smul, y0, bs, hD]; by_cases h : G i = d
  · rw [aE h, Jn]
  · rw [aj h, Jr]
 have y5 {q g} : P q → P g → q * g = g → g * q = g → g ≠ q → P (q - g)
  | ⟨hq, Q, x9, _⟩, ⟨hg, hgg, hgs, _⟩, y8, y6, g3 =>
   ⟨B.sub_mem hq hg, by rw [N0, Nz, Nz, Q, y8, y6, hgg, Nn, Np],
    by rw [star_sub, x9, hgs], fun h => g3 (Na.mp h).symm⟩
 suffices ∀ (k : ℕ) q, P q → q.trace = k → ∃ (d : ℕ) (p : Fin d → Mat n), 1 ≤ d ∧
  (∀ t, P (p t)) ∧ (∀ f l, f ≠ l → p f * p l = 0) ∧ (∑ t, p t) = q ∧
  ∀ t, ∀ b ∈ B, ∃ c : ℂ, p t * b * p t = c • p t from
  this n 1 ⟨B.one_mem', Jn 1, N5 _, fun h => Nb (by
   have z := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩; rwa [Jx, aE rfl] at z)⟩
   (by rw [Mx.trace_one, Li])
 classical intro k; induction k using Nat.strong_induction_on with | h k ih =>
 intro q hq htr; have hex : ∃ r : ℕ, ∃ g, P g ∧ q * g = g ∧ g * q = g ∧ g.trace = r :=
  ⟨k, q, hq, hq.2.1, hq.2.1, htr⟩
 rcases Nat.find_spec hex with ⟨g, hg, y8, y6, t1⟩
 have had : ∀ {a b : Mat n} {u v s : ℕ}, a.trace = u → (b - a).trace = v → b.trace = s →
  u + v = s := fun u v w => nI (R := ℂ)
   (by rw [Nat.cast_add, ← u, ← v, ← Mx.trace_add, add_sub_cancel, w])
 have g1 : ∀ b ∈ B, ∃ c : ℂ, g * b * g = c • g := fun b hb => not_not.mp fun g2 => by
  rcases U hg fun H => g2 (H b hb) with ⟨w, hw, w1, w2, w3⟩
  rcases hZ hw with ⟨r₁, _, x8⟩; rcases hZ (y5 hg hw w1 w2 w3) with ⟨r₂, y4, x7⟩
  exact Nat.find_min hex (had x8 x7 t1 ▸ Nat.lt_add_of_pos_right y4)
   ⟨w, hw, by rw [← w1, ← Ja, y8], by rw [← w2, Ja, y6], x8⟩
 by_cases g3 : g = q
 · exact g3 ▸ ⟨1, fun _ => g, le_rfl, fun _ => hg, fun f l h => (h (Km f l)).elim,
   Fin.sum_univ_one _, fun _ => g1⟩
 · have ha := y5 hq hg y8 y6 g3
   rcases hZ hg with ⟨r₁, y7, x8⟩; rcases hZ ha with ⟨r₂, _, x7⟩
   rcases ih r₂ (had x8 x7 htr ▸ Nat.lt_add_of_pos_left y7) (q - g) ha x7
    with ⟨d, E, _, hE, o1, o2, o3⟩
   have g4 : ∀ j, g * E j = 0 := fun j => by
    rw [← show (q - g) * E j = E j by rw [← o2, J7, J0 j fun s h => o1 s j h, (hE j).2.1],
     ← Ja, Nz, y6, hg.2.1, Nn, Jr]
   exact ⟨d + 1, Fin.cons g E, Nat.succ_pos d, Fin.cases hg hE,
    Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => g4 j) fun i => Fin.cases
     (fun _ => by have z := Je star (g4 i); rwa [Jm, hg.2.2.1, (hE i).2.2.1, c7] at z)
     fun j h => o1 i j fun e => h (e ▸ rfl),
    by rw [Fin.sum_univ_succ]; exact (Je (g + ·) o2).trans (add_sub_cancel g q),
    Fin.cases g1 o3⟩
private lemma s2_s {R ι : Type*} [Semiring R] [Ft ι] (S : Fs ι) (p : ι → R) (T : ∑ a, p a = 1)
 (C : R) (h : ∀ a ∈ S, ∀ b ∉ S, p a * C * p b = 0 ∧ p b * C * p a = 0) :
 (∑ a ∈ S, p a) * C = C * ∑ a ∈ S, p a := by
 let Z := ∑ a ∈ S, p a
 have e1 : Z * C = ∑ b ∈ S, ∑ a ∈ S, p a * C * p b := by
  rw [← Jo (Z * C), ← T, J6, Jc rfl fun b _ => show Z * C * p b = ∑ a ∈ S, p a * C * p b by
   dsimp only [Z]; rw [J7, J7]]
  exact (La (Lb S) fun b _ hb => Jd fun a ha => (h a ha b hb).1).symm
 have e2 : C * Z = ∑ a ∈ S, ∑ b ∈ S, p a * C * p b := by
  rw [← Jn (C * Z), ← T, J7, Jc rfl fun a _ => show p a * (C * Z) = ∑ b ∈ S, p a * C * p b by
   dsimp only [Z]; rw [J6, J6]; exact Jc rfl fun _ _ => (Ja _ _ _).symm]
  exact (La (Lb S) fun a _ ha => Jd fun b hb => (h b hb a ha).2).symm
 exact e1.trans (J8.trans e2.symm)
private lemma s2_c {K : Type*} [Group K] [DecidableEq K] {n d : ℕ} (dU : 1 ≤ d) (g : Fin n → K)
 (qt : Fin d → K) (F : Sg K) (f1 : Set.Finite (F : Set K)) (r0 : K → ℕ)
 (z9 : ∀ x (f : F), r0 (x * f) = r0 x)
 (z5 : ∀ x, (univ.filter fun i => g i = x).card = ∑ t, r0 (x * (qt t)⁻¹)) :
 ∃ (m : ℕ) (_ : Ft F) (k : Fin m → K) (e : Fin m × F × Fin d ≃ Fin n),
  ∀ s f t, g (e (s, f, t)) = k s * f.1 * qt t := by
 have z5' : ∀ x, card {i // g i = x} = ∑ t, r0 (x * (qt t)⁻¹) := fun x =>
  (Ft.card_subtype _).trans (z5 x)
 classical
 let : Ft F := f1.fintype
 let sr : Setoid K := ⟨fun a b => a⁻¹ * b ∈ F, fun a => (Kk a).symm ▸ F.one_mem,
  fun h => by have z := F.inv_mem h; rwa [Ny, Nx] at z,
  fun h1 h2 => by have z := F.mul_mem h1 h2; rwa [← Ja, s2_r0] at z⟩
 let t₀ : Fin d := ⟨0, dU⟩
 let M0 := (univ.image fun p : Fin n × Fin d => g p.1 * (qt p.2)⁻¹).filter (0 < r0 ·)
 have s1 : ∀ x, 0 < r0 x → x ∈ M0 := fun x hx => Kt.mpr ⟨by
  have ⟨i, hi⟩ := Ft.card_pos_iff.mp (show 0 < card {i // g i = x * qt t₀} by
   rw [z5']; exact lt_of_lt_of_le (by rwa [s2_r0])
    (fS (fun _ _ => Nat.zero_le _) (Kr t₀)))
  exact Oj.mpr ⟨(i, t₀), Kr _, by rw [hi, s2_r0]⟩, hx⟩
 let R : Fs (Quotient sr) := M0.image (Quotient.mk sr)
 let I := Σ q : R, Fin (r0 q.1.out); let cc := (Ok I).symm; let k s := (cc s).1.1.out
 have c2 : ∀ (u : I) b (e : u.1 = b),
  (⟨b, u.2.cast (Je (fun v : R => r0 v.1.out) e)⟩ : I) = u := by rintro ⟨_, _⟩ _ rfl; rfl
 refine ⟨_, ‹Ft F›, k, Equiv.ofFiberEquiv (f := fun p : _ × F × Fin d => k p.1 * p.2.1 * qt p.2.2)
  (fun x => Ft.equivOfCardEq ?_), fun s f t => Equiv.ofFiberEquiv_map _ (s, f, t)⟩
 rw [Lg (show _ ≃ Σ t, {q : _ × F // k q.1 * q.2 = x * (qt t)⁻¹} from
  ⟨fun ⟨⟨s, f, t⟩, h⟩ => ⟨t, ⟨(s, f), eq_mul_inv_of_mul_eq h⟩⟩,
   fun ⟨t, ⟨⟨s, f⟩, h⟩⟩ => ⟨(s, f, t), mul_eq_of_eq_mul_inv h⟩,
   fun ⟨⟨_, _, _⟩, _⟩ => rfl, fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl⟩), Ft.card_sigma, z5']
 refine Jc rfl fun t _ => (Ft.card_subtype _).trans ?_; set y := x * (qt t)⁻¹
 by_cases hy : 0 < r0 y
 · let q : R := ⟨Quotient.mk sr y, fI _ (s1 y hy)⟩
   let f₀ : F := ⟨q.1.out⁻¹ * y, Quotient.exact (Quotient.out_eq q.1)⟩
   rw [show r0 y = (univ : Fs (Fin (r0 q.1.out))).card by
    rw [Oc, Li, ← z9 q.1.out f₀]; exact Je r0 (L5 q.1.out y).symm]
   exact (fB (fun j _ => (cc.symm ⟨q, j⟩, f₀))
    (fun j _ => Kt.mpr ⟨Kr _, by dsimp only [k, f₀]; rw [cc.apply_symm_apply, L5]⟩)
    (fun i _ j _ h => Fin.ext (Je (fun p : I => p.2.1) ((cc.apply_symm_apply _).symm.trans
     ((Je (fun p : _ × F => cc p.1) h).trans (cc.apply_symm_apply _))))) fun p hp => by
    rcases p with ⟨s, f⟩; have z6 : k s * f.1 = y := (Kt.mp hp).2
    have hq : (cc s).1 = q := Jf ((Quotient.out_eq _).symm.trans
     (O8 (show (k s)⁻¹ * y ∈ F by rw [← z6, L4]; exact f.2)))
    exact ⟨(cc s).2.cast (Je (fun v : R => r0 v.1.out) hq), Kr _, Qb
     (cc.symm_apply_eq.mpr (c2 (cc s) q hq)) (Jf (L6 (a := q.1.out)
      (by rw [L5, ← z6]; exact Je (fun v : R => v.1.out * f.1) hq)))⟩).symm
 · refine (nZ hy).symm ▸ Fs.card_eq_zero.mpr (Fs.filter_eq_empty_iff.mpr ?_)
   rintro ⟨s, f⟩ _ z6; rcases Oj.mp (cc s).1.2 with ⟨z, hz, z1⟩
   rw [← z6, z9, show k s = z * (⟨z⁻¹ * k s, Quotient.exact
    (z1.trans (Quotient.out_eq _).symm)⟩ : F).1 from (L5 z (k s)).symm, z9] at hy
   exact hy (Kt.mp hz).2
private lemma c8 {K : Type*} [Group K] [DecidableEq K] {n : ℕ} (e9 : 1 ≤ n)
 (g : Fin n → K) (B : K → Set (Mat n)) (U : ∀ {q C}, C ∈ B q → gP g q C = C)
 (E : SSa (Mat n)) (O : ∀ {C}, C ∈ E → C ∈ B 1) (eG : ∀ {q} (z : ℂ) {C}, C ∈ B q → z • C ∈ B q)
 (eh : ∀ {q A C}, A ∈ E → C ∈ B q → A * C ∈ B q) (eg : ∀ {q C A}, C ∈ B q → A ∈ E → C * A ∈ B q)
 (eE : ∀ {q w G}, w ∈ B q → G ∈ B q → star w * G ∈ E)
 (er : ∀ {q w G}, w ∈ B q → G ∈ B q → w * star G ∈ E)
 (ew : ∀ {cf q₂ w G}, w ∈ B cf → G ∈ B q₂ → ∃ r ∈ B (cf * q₂), (r = 0 ↔ w * G = 0) ∧ ∀ P₁
  P₂, gP g 1 P₁ = P₁ → gP g 1 P₂ = P₂ → P₁ * w = w → G * P₂ = G → P₁ * r * P₂ = r)
 (es : ∀ {q C}, C ∈ B q → ∃ C' ∈ B q⁻¹, ∀ P₁ P₂, gP g 1 P₁ = P₁ → gP g 1 P₂ = P₂ →
  star P₁ = P₁ → star P₂ = P₂ → (P₁ * C' * P₂ = 0 ↔ P₂ * C * P₁ = 0))
 (eA : ∀ Z ∈ E, (∀ q, ∀ C ∈ B q, Z * C = C * Z) → ∃ z : ℂ, Z = z • 1) :
 ∃ (m d : ℕ) (dU : 1 ≤ d) (p : Fin d → Mat n) (qt : Fin d → K) (Vt : Fin d → Mat n) (F : Sg K)
  (_ : Ft F) (Yf : F → Mat n) (k : Fin m → K) (e : Fin m × F × Fin d ≃ Fin n),
  let l : Fin d := ⟨0, dU⟩
  (∀ t, p t ∈ E ∧ p t * p t = p t ∧ star (p t) = p t ∧ p t ≠ 0) ∧
  (∀ s t, s ≠ t → p s * p t = 0) ∧ (∑ t, p t = 1) ∧
  (∀ t, ∀ x ∈ E, ∃ c : ℂ, p t * x * p t = c • p t) ∧
  (∀ t, Vt t ∈ B (qt t)) ∧ (∀ t, t = l → qt t = 1 ∧ Vt t = p l) ∧
  (∀ t, p l * Vt t = Vt t) ∧ (∀ t, Vt t * p t = Vt t) ∧
  (∀ t, Vt t * star (Vt t) = p l) ∧ (∀ t, star (Vt t) * Vt t = p t) ∧
  (∀ f, f ∈ F ↔ ∃ C ∈ B f, p l * C * p l ≠ 0) ∧
  (∀ f : F, Yf f ∈ B f.1) ∧ (∀ f : F, f = 1 → Yf f = p l) ∧
  (∀ f : F, p l * Yf f = Yf f) ∧ (∀ f : F, Yf f * p l = Yf f) ∧
  (∀ f : F, Yf f * star (Yf f) = p l) ∧ (∀ f : F, star (Yf f) * Yf f = p l) ∧
  (∀ s f t, g (e (s, f, t)) = k s * f.1 * qt t) := by
 rcases c9 e9 E with ⟨d, p, dU, o, W, T, Q⟩; let l : Fin d := ⟨0, dU⟩
 have z2 : ∀ t, gP g 1 (p t) = p t := fun t => U (O (o t).1)
 let M q a b (V : Mat n) := V ∈ B q ∧ p a * V = V ∧ V * p b = V ∧ V * star V = p a ∧
  star V * V = p b
 have z7 : M 1 l l (p l) := ⟨O (o l).1, (o l).2.1, (o l).2.1,
  by rw [(o l).2.2.1, (o l).2.1], by rw [(o l).2.2.1, (o l).2.1]⟩
 have z8 {q a b C} (hC : C ∈ B q) (h0 : p a * C * p b ≠ 0) : ∃ V, M q a b V := by
   let X := p a * C * p b; have hX : X ∈ B q := eg (eh (o a).1 hC) (o b).1
   have hL : p a * X = X := by rw [← Ja, ← Ja, (o a).2.1]
   have hR : X * p b = X := by rw [Ja, (o b).2.1]
   rcases Q a _ (er hX hX) with ⟨c₁, h1⟩; rcases Q b _ (eE hX hX) with ⟨D, h2⟩
   rw [← Ja (p a), hL, Ja X, show star X * p a = star X by rw [← (o a).2.2.1, ← Jm, hL]] at h1
   rw [← Ja (p b), show p b * star X = star X by rw [← (o b).2.2.1, ← Jm, hR], Ja, hR] at h2
   have hc : c₁ = D := J5 ℂ h0 (by have z := Ja X (star X) X; rwa [h1, h2, bU, bV, hL, hR] at z)
   have hK := aT h0; have z4 := aT (o b).2.2.2; rw [(o b).2.2.1, (o b).2.1] at z4
   have ht := Je Mx.trace h2; rw [Mx.trace_smul, O3] at ht
   have hi : D.im = 0 := (mul_eq_zero.mp (by
    have z := (Je im ht).symm.trans hK.2; rwa [mul_im, z4.2, Js, Nm] at z)).resolve_right
    z4.1.ne'
   have hr : 0 < D.re := pos_of_mul_pos_left (by
    have z := hK.1.trans_eq (Je re ht); rwa [mul_re, z4.2, Js, Np] at z) z4.1.le
   let s : ℂ := ((sqrt D.re)⁻¹ : ℝ); have hs : s * cj s * D = 1 := by
    rw [show D = (D.re : ℂ) from Complex.ext rfl hi, Ow, ← Lu, ← mul_inv, Oy hr.le, ← Lu,
     O1 hr.ne', Lv]
   exact ⟨s • X, eG s hX, by rw [bV, hL], by rw [bU, hR],
    by rw [Kb, Kc, ← Jt, h1, hc, bs, hs, c1 ℂ], by rw [Kb, Kc, ← Jt, h2, bs, Jq (cj s), hs, c1 ℂ]⟩
 have m1 : ∀ {q₁ q₂ b c w G}, w ∈ B q₁ → p l * w * p b ≠ 0 → G ∈ B q₂ → p b * G * p c ≠ 0 →
  ∃ r ∈ B (q₁ * q₂), p l * r * p c ≠ 0 := fun {_ _ _ c _ _} hw h1 hG h2 => by
  rcases z8 hw h1 with ⟨X, hX, hXL, hXR, hXu, _⟩; rcases z8 hG h2 with ⟨Y, hY, _, hYR, hYu, _⟩
  rcases ew hX hY with ⟨r, hr, hr0, hrP⟩
  exact ⟨r, hr, (hrP _ _ (z2 l) (z2 c) hXL hYR).symm ▸ mt hr0.mp fun h0 => (o l).2.2.2 <| by
   have z : X * Y * star (X * Y) = 0 := by rw [h0, Jr]
   rwa [Jm, Ja, ← Ja Y, hYu, ← Ja, hXR, hXu] at z⟩
 have l0 : p l * p l * p l ≠ 0 := by rw [(o l).2.1, (o l).2.1]; exact (o l).2.2.2
 have dZ : ∀ t, ∃ q, ∃ C ∈ B q, p l * C * p t ≠ 0 := by
  classical
  let S : Fs (Fin d) := univ.filter fun t => ∃ q, ∃ C ∈ B q, p l * C * p t ≠ 0
  have a1 : ∀ a ∈ S, ∀ b ∉ S, ∀ q, ∀ C ∈ B q, p a * C * p b = 0 ∧ p b * C * p a = 0 :=
   fun a ha b hb q C hC => by
    rcases (Kt.mp ha).2 with ⟨_, w, hw, hwa⟩
    have i0 : ∀ {a0 b0}, b0 ∈ B a0 → p a * b0 * p b = 0 := fun c3 =>
     not_not.mp fun h0 => let ⟨r, hr, hrn⟩ := m1 hw hwa c3 h0; hb (Kt.mpr ⟨Kr b, _, r, hr, hrn⟩)
    rcases es hC with ⟨C', hC', z3⟩
    exact ⟨i0 hC, (z3 _ _ (z2 a) (z2 b) (o a).2.2.1 (o b).2.2.1).mp (i0 hC')⟩
  rcases eA _ (E.sum_mem fun a _ => (o a).1) (fun q C hC => s2_s S p T C fun a ha b hb =>
   a1 a ha b hb q C hC) with ⟨z, hz⟩
  have p1 : ∀ t, z • p t = if t ∈ S then p t else 0 := fun t => by
   conv_lhs => rw [← Jn (p t), ← bU, ← hz, J7]
   split_ifs with ht
   · rw [Jb t (fun a _ ha => W a t ha) fun h => (h ht).elim, (o t).2.1]
   · exact Jd fun a ha => W a t fun e => ht (e ▸ ha)
  have hz1 : z = 1 := J5 ℂ (o l).2.2.2 <| by
   have h := p1 l; rw [aE (Kt.mpr ⟨Kr l, 1, p l, z7.1, l0⟩)] at h; exact h.trans (c1 ℂ _).symm
  exact fun t => not_not.mp fun ht => (o t).2.2.2 <| by
   have h := p1 t; rw [hz1, c1 ℂ, aj (show t ∉ S from fun e => ht (Kt.mp e).2)] at h; exact h
 choose q0 A v0 using show ∀ t, ∃ q V, M q l t V from fun t => by
  rcases dZ t with ⟨q, _, hC, h0⟩; rcases z8 hC h0 with ⟨V, hV⟩; exact ⟨q, V, hV⟩
 let qt t := if t = l then 1 else q0 t; let H t := if t = l then p l else A t
 have hv : ∀ t, M (qt t) l t (H t) := fun t =>
  if h : t = l then by dsimp only [qt, H]; rw [aE h, aE h, h]; exact z7
  else by dsimp only [qt, H]; rw [aj h, aj h]; exact v0 t
 let F : Sg K :=
  { carrier := {f | ∃ C ∈ B f, p l * C * p l ≠ 0}
    one_mem' := ⟨p l, z7.1, l0⟩
    mul_mem' := fun ⟨_, h1, n1⟩ ⟨_, h2, n2⟩ => m1 h1 n1 h2 n2
    inv_mem' := fun ⟨_, hC, hn⟩ => let ⟨C', hC', z3⟩ := es hC
     ⟨C', hC', mt (z3 _ _ (z2 l) (z2 l) (o l).2.2.1 (o l).2.2.1).mp hn⟩ }
 choose L y0 using fun f : F => let ⟨_, hC, hn⟩ := f.2; z8 hC hn
 let N (f : F) := if f = 1 then p l else L f
 have hy : ∀ f : F, M f.1 l l (N f) := fun f =>
  if h : f = 1 then by dsimp only [N]; rw [aE h, h]; exact z7
  else by dsimp only [N]; rw [aj h]; exact y0 f
 let J (x : K) : Mat n := diagonal fun i => if g i = x then 1 else 0
 have hM {q C} (x) (hC : gP g q C = C) : C * J (x * q) = J x * C :=
  Mx.ext fun i j => by
   rw [← hC, Mx.mul_diagonal, Mx.diagonal_mul, gP]; by_cases h1 : (g i)⁻¹ * g j = q
   · rw [aE h1, show g j = g i * q by rw [← h1, L5]]; by_cases e : g i = x
     · rw [aE (Je (· * q) e), aE e, Jo, Jn]
     · rw [aj fun h => e (L7 h), aj e, Js, Jr]
   · rw [aj h1, Js, Jr]
 choose rk hN using show ∀ t x, ∃ r : ℕ, (p t * J x).trace = r from fun t x => by
  have hc : p t * J x = J x * p t := by have z := hM x (z2 t); rwa [Jo] at z
  have h1 : J x * J x = J x := by
   rw [Ln]; exact Je diagonal (funext fun _ => by split_ifs <;> [exact Jn 1; exact Jr 0])
  have h2 : star (J x) = J x := Mx.ext fun i j => by
   dsimp only [J]; rw [Jv, Oi, Oi]; by_cases e : i = j
   · subst e; rw [aE rfl]; by_cases h : g i = x
     · rw [aE h, N5]
     · rw [aj h, c7]
   · rw [aj (O6 e), aj e, c7]
  exact bP (by rw [Ja, ← Ja (J x), ← hc, Ja, ← Ja (p t), (o t).2.1, h1])
   (by rw [Jm, h2, (o t).2.2.1, ← hc])
 have hL {q V a b} (x) : M q a b V → rk b (x * q) = rk a x := fun ⟨hV, _, _, h1, h2⟩ =>
  nI (R := ℂ) <| by
   have hc := (hM x (z2 a)).symm; rw [Jo] at hc
   rw [← hN, ← hN, ← h2, Ja, hM x (U hV), Lr (star _), Ja, h1, hc]
 have ⟨P, hP⟩ : ∃ P, 0 < rk l P := not_not.mp fun h => (lt_irrefl (0 : ℝ)) <| by
  have v2 : ∑ x ∈ univ.image g, J x = 1 := Mx.ext fun i j => by
   rw [Om, Jx]; by_cases e : i = j
   · subst e; rw [aE rfl, Jb (g i) (fun _ _ b => by dsimp only [J]; rw [Ol, aj (O6 b)])
      fun b => (b (fI g (Kr i))).elim]; dsimp only [J]; rw [Ol, aE rfl]
   · rw [aj e]; exact Jd fun _ _ => Mx.diagonal_apply_ne _ e
  have t1 : (p l).trace = 0 := by
   rw [← Jo (p l), ← v2, J6, Mx.trace_sum]
   exact Jd fun x _ => by rw [hN, nZ fun hp => h ⟨x, hp⟩, Nat.cast_zero]
  have z := (aT (o l).2.2.2).1; rwa [(o l).2.2.1, (o l).2.1, t1, zero_re] at z
 have f1 : Set.Finite (F : Set K) := ((univ.image g).image (P⁻¹ * ·)).finite_toSet.subset
  fun f hf => by
   have h0 : 0 < rk l (P * f) := (hL P (hy ⟨f, hf⟩)).symm ▸ hP
   have ⟨i, hi⟩ : ∃ i, g i = P * f := not_not.mp fun h => h0.ne' <| Nat.cast_eq_zero (R := ℂ).mp <|
    by rw [← hN, show J (P * f) = 0 from Mx.ext fun i j => by
       dsimp only [J]; rw [Oi, aj fun e => h ⟨i, e⟩, ite_self]; rfl, Js, Mx.trace_zero]
   exact Oj.mpr ⟨g i, fI g (Kr i), by rw [hi, L4]⟩
 let r0 := rk l; have z9 : ∀ (x : K) (f : F), r0 (x * f) = r0 x := fun x f => hL x (hy f)
 have z5 (x) : (univ.filter fun i => g i = x).card = ∑ t, r0 (x * (qt t)⁻¹) := nI (R := ℂ) <| by
   rw [show ((univ.filter fun i => g i = x).card : ℂ) = (J x).trace by
     rw [Fs.card_filter, Nat.cast_sum]; exact Jc rfl fun i _ => by
      dsimp only [J, Mx.diag]; rw [Ol]; split_ifs; exacts [Nat.cast_one, Nat.cast_zero],
    ← Jn (J x), ← T, J7, Mx.trace_sum, Nat.cast_sum]
   exact Jc rfl fun t _ => by dsimp only [r0]; rw [hN, ← hL (x * (qt t)⁻¹) (hv t), O2]
 rcases s2_c dU g qt F f1 r0 z9 z5 with ⟨m, hF, k, e, he⟩
 exact ⟨m, d, dU, p, qt, H, F, hF, N, k, e, o, W, T, Q, fun t => (hv t).1,
  fun _ h => ⟨aE h, aE h⟩,
  fun t => (hv t).2.1, fun t => (hv t).2.2.1, fun t => (hv t).2.2.2.1, fun t => (hv t).2.2.2.2,
  fun _ => Iff.rfl, fun f => (hy f).1, fun _ h => aE h, fun f => (hy f).2.1, fun f => (hy f).2.2.1,
  fun f => (hy f).2.2.2.1, fun f => (hy f).2.2.2.2, he⟩
/-- **Graded Artin-Wedderburn Structure Theorem**: every `g`-graded factor `⋆`-subalgebra `A ⊆
M_n(ℂ)` (`n ≥ 1`) is isomorphic to `M_d(ℂ) ⊗ ℂ_ω[F]` for a finite subgroup `F ≤ G` and a
normalized `𝕋`-valued 2-cocycle `ω : F → F → ℂ`, has complex dimension `d² · |F|`, and forces a
double-product factorization `g (e (s, f, t)) = k s * f * c t` (which is proper —
`HasDoubleProductFactorization g` — whenever `1 < finrank ℂ A < n²`). -/
theorem graded_factor_structure {G : Type v} [Group G] [DecidableEq G] {n : ℕ} (hn : 1 ≤ n)
 (g : Fin n → G) (A : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
 (hA : IsGradedFactorSubalgebra g A) : ∃ (m d : ℕ) (F : Subgroup G) (hF : Fintype F) (ω : F → F → ℂ)
  (k : Fin m → G) (c : Fin d → G) (e : Fin m × F × Fin d ≃ Fin n), 1 ≤ d ∧
  (∀ f₁ f₂ : F, ‖ω f₁ f₂‖ = 1) ∧ (∀ f : F, ω 1 f = 1 ∧ ω f 1 = 1) ∧
  (∀ f₁ f₂ f₃ : F, ω f₂ f₃ * ω f₁ (f₂ * f₃) = ω f₁ f₂ * ω (f₁ * f₂) f₃) ∧
  (finrank ℂ A = d ^ 2 * @card F hF) ∧
  (∀ (s : Fin m) (f : F) (t : Fin d), g (e (s, f, t)) = k s * (f : G) * c t) ∧
  ((1 < finrank ℂ A ∧ finrank ℂ A < n ^ 2) → HasDoubleProductFactorization g) := by
 have g1 : gP g 1 (1 : Mat n) = 1 := Mx.ext fun i j => by
  rw [gP, Jx]; exact if h : i = j then by rw [h, Kk, aE rfl] else by rw [aj h, ite_self]
 let B (q : G) : Set (Mat n) := {X ∈ A | gP g q X = X}
 have m1 {q} (z : ℂ) {C} (h : C ∈ B q) : z • C ∈ B q :=
  ⟨A.toSubalgebra.smul_mem h.1 z, ((s2_p.{v, 0} g q).2.1 z _).trans (Je (z • ·) h.2)⟩
 have m2 {q₁ q₂ X Y} (a : X ∈ B q₁) (b : Y ∈ B q₂) : X * Y ∈ B (q₁ * q₂) :=
  ⟨A.mul_mem' a.1 b.1, Mx.ext fun i j => by
  rw [gP]; split_ifs with h; · rfl
  rw [Ju]; exact (Jd fun l _ => if hl : (g i)⁻¹ * g l = q₁ then by
   rw [← b.2, gP, aj fun hr => h (by rw [← hl, ← hr, ← Ja, s2_r0]), Js]
   else by rw [← a.2, gP, aj hl, Jr]).symm⟩
 have u3 {q X} (h : X ∈ B q) : star X ∈ B q⁻¹ := ⟨A.star_mem' h.1, Mx.ext fun i j => by
  rw [gP]; split_ifs with e; · rfl
  rw [Jv, ← h.2, gP, aj fun c => e (by rw [← c, Ny, Nx]), c7]⟩
 let A1 : SSa (Mat n) :=
  { carrier := B 1, one_mem' := ⟨A.one_mem', g1⟩, zero_mem' := ⟨A.zero_mem', (s2_p.{v, 0} g 1).1⟩
    mul_mem' := fun a b => (Jn (1 : G)) ▸ m2 a b
    add_mem' := fun a b => ⟨A.add_mem' a.1 b.1, Mx.ext fun i j => by
     rw [gP]; split_ifs with h; · rfl
     rw [Mx.add_apply, ← a.2, ← b.2, gP, gP, aj h, aj h, Nl]⟩
    algebraMap_mem' := fun c => Lm (A := Mat n) c ▸ m1 c ⟨A.one_mem', g1⟩
    star_mem' := fun a => (Nw (G := G)) ▸ u3 a }
 have gp (γ) (X : Mat n) : gP g γ (gP g γ X) = gP g γ X := Mx.ext fun i j => by
  dsimp only [gP]; exact if h : (g i)⁻¹ * g j = γ then aE h else (aj h).trans (aj h).symm
 have sr : ∀ {a b c : Mat n}, star a = a → star b = b → a * c * b = 0 → b * star c * a = 0 :=
  fun s1 s2 h => by have z := Je star h; rwa [Jm, Jm, s1, s2, ← Ja, c7] at z
 rcases c8 hn g B (fun h => h.2) A1 id m1 (fun a c => by have z := m2 a c; rwa [Jn] at z)
  (fun c a => by have z := m2 c a; rwa [Jo] at z)
  (fun a b => by have z := m2 (u3 a) b; rwa [Kk] at z)
  (fun a b => by have z := m2 a (u3 b); rwa [Kl] at z)
  (fun a b => ⟨_, m2 a b, Iff.rfl, fun _ _ _ _ hL hR => by rw [← Ja, hL, Ja, hR]⟩)
  (fun hC => ⟨_, u3 hC, fun _ _ _ _ s1 s2 => ⟨fun h => by have z := sr s1 s2 h; rwa [K0] at z,
   sr s2 s1⟩⟩)
  (fun Z hZ dQ => hA.2 Z hZ.1 (fun X hX => by
   rw [← cA g X, J6, J7]; exact Jc rfl fun γ _ => dQ γ _ ⟨hA.1 X hX γ, gp γ X⟩) hZ.2)
  with ⟨m, d, hd, p, t, Vt, F, hF, V, k, e, h8⟩
 rcases h8 with ⟨hp, o1, hpS, m3, u8, _, l1, l2, l3, l4, f1, u4, y1, u7, y2, v2, u0, he⟩
 let : Ft F := hF; let L : Fin d := ⟨0, hd⟩
 have hV (f : F) {y} (hy : y ∈ B f.1) (u6 : p L * y = y) (u5 : y * p L = y) :
  ∃ c : ℂ, y = c • V f := by
   rcases m3 L _ (by have z := m2 (u3 (u4 f)) hy; rwa [Kk] at z) with ⟨c, K⟩
   rw [← Ja (p L), show p L * star (V f) = star (V f) by
    rw [← (hp L).2.2.1, ← Jm, y2], Ja, u5] at K
   exact ⟨c, by rw [← u6, ← v2 f, Ja, K, bV, y2]⟩
 choose ω w using fun a b : F => hV (a * b) (m2 (u4 a) (u4 b))
  (by rw [← Ja, u7]) (by rw [Ja, y2])
 have u9 : ∀ f, V f ≠ 0 := fun f h => (hp L).2.2.2 (by rw [← u0 f, h, Js])
 have hU : ∀ o r, Vt o * star (Vt r) = if o = r then p L else 0 := fun o r =>
  if h : o = r then (aE h).symm ▸ h ▸ l3 o else (aj h).symm ▸ by
   rw [← l2 o, ← l2 r, Jm, (hp r).2.2.1, Ja, ← Ja (p o), o1 o r h, Jr, Js]
 let cl (q : Fin d × Fin d × F) : A :=
  ⟨star (Vt q.1) * V q.2.2 * Vt q.2.1, (m2 (m2 (u3 (u8 q.1)) (u4 q.2.2)) (u8 q.2.1)).1⟩
 let Φ : (Fin d × Fin d × F → ℂ) →ₗ[ℂ] A :=
  { toFun := fun φ => ∑ q, φ q • cl q
    map_add' := fun _ _ => by rw [← N9]; exact Jc rfl fun _ _ => N3 _ _ _
    map_smul' := fun _ _ => by rw [J9]; exact Jc rfl fun _ _ => (bs _ _ _).symm }
 have v0 : Bijective Φ :=
  ⟨(injective_iff_map_eq_zero Φ).mpr fun φ h0 => funext fun ⟨o, r, f⟩ => by
   have K (a b f') : Vt o * (cl (a, b, f')).1 * star (Vt r) =
    if o = a ∧ b = r then V f' else 0 := by
    change Vt o * (star (Vt a) * V f' * Vt b) * star (Vt r) = _; rw [← Ja, ← Ja, hU, Ja _ (Vt b)]
    by_cases h1 : o = a
    · rw [aE h1, hU]; by_cases h2 : b = r
      · rw [aE h2, aE ⟨h1, h2⟩, u7, y2]
      · rw [aj h2, aj fun e => h2 e.2, Js]
    · rw [aj h1, aj fun e => h1 e.1, Jr, Jr]
   have h := Je (fun M : Mat n => gP g f.1 (Vt o * M * star (Vt r))) (Je Subtype.val h0)
   change gP g f.1 (Vt o * (∑ q, φ q • cl q).1 * star (Vt r)) = gP g f.1 (Vt o * 0 * _) at h
   rcases s2_p g f.1 with ⟨v1, gc, gd, gS⟩
   rw [Kj, J6, J7, gS, Jc rfl fun q _ => by rw [L1, bV, bU, gc], Js, Jr, v1,
    J0 (o, r, f) fun ⟨a, b, f'⟩ hq => by
     rw [K]; exact if e : o = a ∧ b = r then by
      rw [aE e, gd (u4 f').2, aj fun c => hq (by rw [e.1, e.2, Jf c]), s2_q]
     else by rw [aj e, v1, s2_q], K, aE ⟨rfl, rfl⟩, (u4 f).2] at h
   exact (smul_eq_zero.mp h).resolve_right (u9 f),
   LinearMap.range_eq_top.mp <| top_unique fun ⟨X, hX⟩ _ => by
    suffices ∀ γ o r, ∃ a ∈ LinearMap.range Φ, a.1 = p o * gP g γ X * p r by
     choose a ha he using this
     refine (show ∑ γ ∈ univ.image (fun q : Fin n × Fin n => (g q.1)⁻¹ * g q.2),
      ∑ o, ∑ r, a γ o r = ⟨X, hX⟩ from Jf ?_) ▸
      let R := LinearMap.range Φ
      R.sum_mem fun _ _ => R.sum_mem fun _ _ => R.sum_mem fun _ _ => ha _ _ _
     rw [Kj]; refine (Jc rfl fun γ _ => ?_).trans (cA g X)
     rw [Kj, Jc rfl fun o _ => (Kj _ _).trans ((Jc rfl fun r _ => he γ o r).trans
      (J6 _ _ (p o * gP g γ X)).symm), ← J7, ← J7, hpS, Jn, Jo]
    intro γ o r; let y := Vt o * gP g γ X * star (Vt r)
    have hy : y ∈ B _ := m2 (m2 (u8 o) ⟨hA.1 X hX γ, gp γ X⟩) (u3 (u8 r))
    have u6 : p L * y = y := by rw [← Ja, ← Ja, l1]
    have u5 : y * p L = y := by rw [Ja, ← (hp L).2.2.1, ← Jm, l1]
    have p1 : p o * gP g γ X * p r = star (Vt o) * y * Vt r := by
     dsimp only [y]; rw [← Ja, ← Ja, l4, Ja _ (star (Vt r)), l4]
    by_cases hf : t o * γ * (t r)⁻¹ ∈ F
    · rcases hV ⟨_, hf⟩ hy u6 u5 with ⟨c, K⟩
      exact ⟨c • cl (o, r, ⟨_, hf⟩), Submodule.smul_mem _ c ⟨Pi.single (o, r, ⟨_, hf⟩) 1,
       (J0 (o, r, ⟨_, hf⟩) fun _ h => by rw [Pi.single_eq_of_ne h, c0 ℂ]).trans
        (by rw [Pi.single_eq_same, c1 ℂ])⟩, by rw [p1, K, bV, bU]; rfl⟩
    · exact ⟨0, Submodule.zero_mem _, by
       rw [p1, show y = 0 from not_not.mp fun h0 => hf ((f1 _).mpr ⟨y, hy, by rwa [u6, u5]⟩),
        Js, Jr]; rfl⟩⟩
 have f2 : finrank ℂ A = d ^ 2 * card F := by
  rw [← (LinearEquiv.ofBijective Φ v0).finrank_eq, Module.finrank_pi, Lh, Lh, Li, sq, Ja]
 refine ⟨m, d, F, hF, ω, k, t, e, hd, fun a b => (sq_eq_sq₀ (Ko _) zero_le_one).mp ?_,
  fun f => ⟨J5 ℂ (u9 f) (by
    have z := (w 1 f).symm; rw [y1 1 rfl, Jn, u7] at z; exact z.trans (c1 ℂ _).symm),
   J5 ℂ (u9 f) (by
    have z := (w f 1).symm; rw [y1 1 rfl, Jo, y2] at z; exact z.trans (c1 ℂ _).symm)⟩,
  fun a b c => J5 ℂ (u9 _) (by
   have z := (Ja (V a) (V b) (V c)).symm; rwa [w, w, bU, bV, w, w, bs, bs, Ja a b c] at z),
  f2, he, fun ⟨h1, h2⟩ =>
   ⟨m, d, F, hF, k, t, e, (le_or_gt 2 (card F)).imp_right fun K => ?_, he⟩⟩
 · have h1 : (star (ω a b) * ω a b) • p L = (1 : ℂ) • p L := by
    conv_lhs => rw [← u0 (a * b), ← Kc, ← Kb, ← w a b]
    rw [c1 ℂ, Jm, Ja, ← Ja (star (V a)), u0, u7, u0]
   have h2 := J5 ℂ (hp L).2.2.2 h1; rw [sD, Jq, Kq, Kp] at h2
   rw [← Lv] at h2; rw [one_pow]; exact ofReal_injective h2
 · rw [f2, L8 (Nat.lt_succ_iff.mp K) Oh, Jo] at h1 h2
   exact ⟨Nat.lt_of_not_le fun h => h1.ne' (by rw [L8 h hd, one_pow]),
    Nat.lt_of_not_le fun h => h2.not_ge (Nat.pow_le_pow_left h 2)⟩
private lemma s2_y {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q) {n : ℕ} :
 (∀ A B : Op (MH H n), mT n D.trace (A - B) = mT n D.trace A - mT n D.trace B) ∧
 ∀ {ι : Type} [Ft ι] (fn : ι → Op (MH H n)) (S : Op (MH H n)),
  (∀ a, mT n D.trace (star (fn a) * S) = 0) → mT n D.trace (star (∑ a, fn a) * S) = 0 :=
 ⟨fun A B => by
   rw [mT, Jc rfl fun i _ => show D.trace (mE (A - B) i i) =
    D.trace (mE A i i) - D.trace (mE B i i) from Kh _ _ _, s2_d, Nz]; rfl,
  fun fn S h => by
   rw [star_sum, J7, mT, Jc rfl fun i _ => (Je D.trace (bS _ _ i i)).trans (cE D _ _), J8, J6]
   exact Jd fun a _ => h a⟩
private lemma dd {H : Type u} [NACG H] [IPS H] [CSp H] {Q : VNA H} (D : STD Q)
 (hQ : IsII1Factor Q D.trace) {n : ℕ} (be : 1 ≤ n)
 (m d : ℕ) (F : Type) [Group F] [Ft F] [DecidableEq F]
 (u : F → F → Q.toStarSubalgebra) (κ : Fin m → VAt Q) (e : Fin m × F × Fin d ≃ Fin n)
 (dv : ∀ ab an, (u ab an : Op H) * star (u ab an : Op H) = 1 ∧ star (u ab an : Op H) *
  (u ab an : Op H) = 1) (r : Fin n → VAt Q) (d0 : ∀ i, TPA D.trace (r i))
 (W : F → Fin d → Fin d → (Op (MH H n))) (am : ∀ f g o, W f g o = matOfBlocks fun i j =>
  if (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * f⁻¹ ∧
   (e.symm i).2.2 = g ∧ (e.symm j).2.2 = o
  then (κ (e.symm i).1 (u ((e.symm j).2.1 * f⁻¹) f) : Op H) else 0) (d4 : ∀ f g o, W f g o ∈ mV Q n)
 (Gen0 : Set (Op (MH H n))) (cf : Gen0 = Set.range (dE r) ∪ {Y | ∃ f g o, Y = W f g o})
 (O : VNA (MH H n)) (bi : O = vnaGenerate Gen0) (G : dS Q r ≤ O) (E : O ≤ mV Q n)
 (N : ∀ f g o, W f g o ∈ O) (Span0 : Set (Op (MH H n)))
 (U : ∀ q : F → Fin d → Fin d → Q.toStarSubalgebra, (∑ f : F, ∑ g : Fin d, ∑ o : Fin d,
  dE r (q f g o) * W f g o) ∈ Span0)
 (V : ∀ Y ∈ Span0, ∃ q : F → Fin d → Fin d → Q.toStarSubalgebra, Y = ∑ f : F, ∑ g : Fin d,
  ∑ o : Fin d, dE r (q f g o) * W f g o)
 (K : ∀ (q : F → Fin d → Fin d → Q.toStarSubalgebra) (s : Fin m) (R cs : F)
  (g o : Fin d), mE (∑ f : F, ∑ T : Fin d, ∑ P : Fin d, dE r (q f T P) * W f T P) (e (s, R,
   g)) (e (s, cs, o)) = (r (e (s, R, g)) (q (R⁻¹ * cs) g o) : Op H) * (κ s (u R (R⁻¹ * cs)) : Op H))
 (dy : 0 ∈ Span0) (d3 : 1 ∈ Span0) (d1 : ∀ {A B}, A ∈ Span0 → B ∈ Span0 → A + B ∈ Span0)
 (db : ∀ (c : ℂ) {A}, A ∈ Span0 → c • A ∈ Span0)
 (L : ∀ (y : Q.toStarSubalgebra) {A}, A ∈ Span0 → dE r y * A ∈ Span0)
 (d7 : ∀ f g o {A}, A ∈ Span0 → W f g o * A ∈ Span0)
 (dC : ∀ f g o, ∀ A ∈ Span0, star (W f g o) * A ∈ Span0) (X : Op (MH H n)) (dA : X ∈ O) :
 X ∈ Span0 := by
 have cl : X ∈ mV Q n := E dA; have _ := d4
 let Q0 := Q.toStarSubalgebra; let M := O.toStarSubalgebra; have a0 := ad Q n
 choose J _ u2 ua uq ut using fun i => c5 D (r i) (d0 i)
 have uc : ∀ {B : Type u} [Monoid B] [StarMul B] {v : B}, star v * v = 1 → ∀ a b : B,
  star v * (star (v * a * star v) * b) * v = star a * (star v * b * v) := fun {_ _ _ v} h a b => by
   rw [Jm, Jm, K0, Ja v, b0 h, Ja (star a), Ja (star a)]
 let cr (Z : Op (MH H n)) p g o s f : Op H := let C := e (s, f * p⁻¹, g)
  star (J C) * (mE Z C (e (s, f, o)) * star (κ s (u (f * p⁻¹) p)).1) * J C
 let x p g o : Op H := ((m * card F : ℕ) : ℂ)⁻¹ • ∑ s, ∑ f, cr X p g o s f
 let qS p g o : Q0 := ⟨x p g o, Q0.smul_mem (Q0.sum_mem fun s _ => Q0.sum_mem fun f _ =>
  uq _ (Q0.mul_mem' ((a0 X).mp cl _ _) (Q0.star_mem' (κ s _).2))) _⟩
 let w := ∑ p, ∑ g, ∑ o, dE r (qS p g o) * W p g o
 have hw : w ∈ mV Q n := E (M.sum_mem fun _ _ => M.sum_mem fun _ _ =>
  M.sum_mem fun _ _ => M.mul_mem' (G (a3 r _)) (N _ _ _))
 have z1 (p g o) (y : Q0) {Z} (hZ : Z ∈ mV Q n) : mT n D.trace (star (dE r y * W p g o) * Z) =
  (n : ℂ)⁻¹ * ∑ s, ∑ f, D.trace (star y.1 * cr Z p g o s f) := by
  let T := star (dE r y * W p g o); have z0 := (a0 Z).mp hZ
  rw [mT, ← e.sum_comp fun j => D.trace (mE (T * Z) j j), Lj]
  refine Je ((n : ℂ)⁻¹ * ·) (Jc rfl fun s _ => (Lj _).trans (Jc rfl fun f _ => ?_))
  let C := e (s, f * p⁻¹, g); have hE : ∀ t k, mE T (e (s, f, t)) k =
   if k = C ∧ t = o then star (κ s (u (f * p⁻¹) p)).1 * star (r C y).1 else 0 := fun t k => by
   rw [aF, dE, cP, am, ag, e.symm_apply_apply]; by_cases hc : k = C ∧ t = o
   · rcases hc with ⟨rfl, rfl⟩
     rw [aE (⟨rfl, rfl⟩ : C = C ∧ t = t), e.symm_apply_apply,
      aE (⟨rfl, rfl, rfl, rfl⟩ : s = s ∧ f * p⁻¹ = f * p⁻¹ ∧ g = g ∧ t = t), Jm]
   · rw [aj hc, aj fun h => hc ⟨e.symm.injective
      (by rw [e.symm_apply_apply]; exact Qb h.1 (Qb h.2.1 h.2.2.1)), h.2.2.2⟩, Js, c7]
  refine (J0 o fun t ht => ?_).trans ?_
  · rw [ah, Jd fun k _ => by rw [hE, aj fun h => ht h.2, Jr]]; exact inner_zero_right _
  · rw [ah, J0 C fun k hk => by rw [hE, aj fun h => hk h.1, Jr], hE, aE ⟨rfl, rfl⟩, Ja]
    refine (D.trace_mul_comm _ (Q0.star_mem' (κ s _).2) _
     (Q0.mul_mem' (Q0.star_mem' (r C y).2) (z0 _ _))).trans ((ut C _).symm.trans (Je D.trace ?_))
    rw [ua C y, Ja (star (_ * y.1 * _))]; exact uc (u2 C) y.1 _
 have hS (p g o s f) : cr w p g o s f = x p g o := by
  have h := Je (fun z : Q0 => (κ s z).1) (Jf (dv (f * p⁻¹) p).1 : u _ p * star (u _ p) = 1)
  rw [Ku, Kv, Kw] at h; change _ * star _ = 1 at h; dsimp only [cr, w]
  rw [K, show (f * p⁻¹)⁻¹ * f = p by rw [Ny, Nx, O2], Ja _ _ (star _), h, Jo, ua]
  exact s2_u (u2 _) _
 have m0 : ((m * card F : ℕ) : ℂ) ≠ 0 := Og.mpr (Nat.mul_ne_zero (fun hm =>
  (Nat.ne_of_gt be) (by have z := Lg e.symm; rwa [Lh, Lh, Li, Li, hm, Jr] at z))
  Ft.card_ne_zero)
 let S : Op (MH H n) := X - w; rcases s2_y D (n := n) with ⟨s0, t0⟩
 have cs : ∀ z : ℂ, (∑ _ : Fin m, ∑ _ : F, z) = ((m * card F : ℕ) : ℂ) * z := fun _ => by
  rw [Od, Od, Oc, Oc, Li, s2_f, s2_f, ← Ja, ← Nat.cast_mul]
 have c2 : ∀ Y ∈ Span0, mT n D.trace (star Y * S) = 0 := fun Y hY => by
  rcases V Y hY with ⟨qY, rfl⟩
  let fn (q : F × Fin d × Fin d) := dE r (qY q.1 q.2.1 q.2.2) * W q.1 q.2.1 q.2.2
  rw [Jc rfl fun p _ => (Lj fun q : Fin d × Fin d => fn (p, q)).symm, (Lj fn).symm]
  refine t0 fn S fun ⟨p, g, o⟩ => ?_
  rw [Nz, s0, z1 p g o _ cl, z1 p g o _ hw]; refine Na.mpr (Je ((n : ℂ)⁻¹ * ·) ?_).symm
  rw [Jc rfl fun s _ => Jc rfl fun f _ => by rw [hS], cs]; dsimp only [x]
  rw [bV, show D.trace (_ • _) = _ * D.trace _ from Kd _ _ _, ← Ja, O0 m0, Jn, J6, cE D]
  exact Jc rfl fun s _ => by rw [J6, cE D]
 have h2 := s2_t D S Span0 Gen0 dy d3 d1 db
  (by rw [cf]; rintro _ (⟨y, rfl⟩ | ⟨f, T, P, rfl⟩)
      · exact ⟨fun _ => L y, fun _ h => bJ r y ▸ L (star y) h⟩
      · exact ⟨fun _ => d7 f T P, dC f T P⟩) (bi ▸ dA) c2
 have _ := hQ; rw [Na.mp ((s2_m D be).2.2.2.2.2.1 _ ((mV Q n).toStarSubalgebra.sub_mem cl hw)
  (by rw [star_sub, N0, s0, h2, c2 w (U qS), Np]))]
 exact U qS
private noncomputable def dr {E : Type u} [NACG E] [IPS E] [CSp E] (U : Op E) (R : VNA E) : VNA E :=
 vnaGenerate {Y | ∃ X ∈ R, Y = U * X * star U}
private lemma cZ {E : Type u} [NACG E] [IPS E] [CSp E] {U : Op E} (f : U * star U = 1)
 (b : star U * U = 1) (R : VNA E) (Y : Op E) : Y ∈ dr U R ↔ star U * Y * U ∈ R := by
 refine ⟨fun d => (Ll R).le <| Jg.mpr fun Z hZ => ?_, fun d => aJ _ ⟨_, d, (s2_u f Y).symm⟩⟩
 have hc : ∀ {X}, X ∈ R → U * X * star U * (U * Z * star U) = U * Z * star U * (U * X * star U) :=
  fun {X} hX => by
   rw [Ja (U * X), Ja U Z, b0 b, Ja U X, ← Ja X Z, Jg.mp hZ _ hX, Ja Z X, ← b0 b (X * star U),
    ← Ja U X, ← Ja Z (star U), ← Ja U (Z * star U), ← Ja U Z]
 exact s2_v b (aV d (by rintro _ ⟨_, c, rfl⟩; exact hc c)
  (by rintro _ ⟨_, c, rfl⟩; rw [Jm, Jm, K0, ← Ja]; exact hc (K8 c)))
private lemma cN {E : Type u} [NACG E] [IPS E] [CSp E] {U : Op E} (e : U * star U = 1)
 (f : star U * U = 1) {R : VNA E} (g : IsFactor R) : IsFactor (dr U R) := ⟨g.1, fun Z d b => by
  rcases g.2 _ ((cZ e f R Z).mp d) (Jg.mpr fun X h => s2_v f (Jg.mp b _ (aJ _ ⟨X, h, rfl⟩)))
   with ⟨c, hc⟩
  refine ⟨c, ?_⟩; have z := Je (U * · * star U) hc; rwa [s2_u e, bV, bU, Jo, e] at z⟩
end
open Mathoverflow350820 renaming MatrixHilbert → MH, matEntry → mE, constDiag → cD, scalarMat → sM,
 matrixVNA → mV, matrixTrace → mT, diagEmbed → dE, diagonalSubfactor → dS, gradedPart → gP,
 intermedOfGraded → iG

private def s3_u {S : Type u} [Mul S] [One S] [Star S] (u : S) : Prop := u * star u = 1 ∧ star u * u
 = 1
private abbrev s3_E (S : Type u) [Add S] [Mul S] [SMul ℂ S] [Star S] := S ≃⋆ₐ[ℂ] S
private lemma s3_ei {a o : Ico (0 : ℝ) pi} (T : exp (((a.1 - o.1 : ℝ) : ℂ) * I) * exp (((a.1 - o.1 :
 ℝ) : ℂ) * I) = 1) : a = o := by
 rcases exp_eq_one_iff.mp (by rwa [Lu, ofReal_ofNat, two_mul, N2, exp_add] :
  exp (((2 * (a.1 - o.1) : ℝ) : ℂ) * I) = 1) with ⟨z, w⟩
 have K : a.1 - o.1 = z * pi := ofReal_injective (mul_left_cancel₀ (two_ne_zero' ℂ)
  (mul_right_cancel₀ I_ne_zero (by
   rw [Ja, show (2 : ℂ) * (↑(a.1 - o.1) * I) = ↑(2 * (a.1 - o.1)) * I by
    rw [Lu, ofReal_ofNat, Ja], w, Lu, ofReal_intCast, ← Ja (z : ℂ) _ I, ← Ja (z : ℂ) 2 pi,
    Jq (z : ℂ) 2, Ja (2 : ℂ) _ pi])))
 have bd : ∀ {k : ℤ} {x y : ℝ}, 0 ≤ x → y < pi → y - x = k * pi → k ≤ 0 := fun b c e =>
  Int.lt_add_one_iff.mp ((Int.cast_lt (R := ℝ)).mp (lt_of_mul_lt_mul_right (by
   rw [Int.cast_add, Int.cast_zero, Nm, Int.cast_one, Jn, ← e, sub_lt_iff_lt_add]
   exact c.trans_le (le_add_of_nonneg_right b)) Real.pi_pos.le))
 have z0 : z = 0 := L8 (bd o.2.1 a.2.2 K) (neg_nonpos.mp (bd a.2.1 o.2.2 (by rw [← neg_sub,
  K, Int.cast_neg, neg_mul])))
 exact Jf (Na.mp (by rwa [z0, Int.cast_zero, Jr] at K))
private lemma s3_z1 {z : ℂ} (h : ‖z‖ = 1) : z * cj z = 1 := (Kq z).trans ((Je ofReal ((Kp z).trans
 ((Je (· ^ 2) h).trans (one_pow 2)))).trans Lv)
section
variable {S : Type u} [Semiring S] [StarRing S]
private lemma s3_c1 (a : S) : 1 * a * star 1 = a := by rw [N5, Jo, Jn]
private lemma s3_I : s3_u (1 : S) := ⟨(Jn _).trans (@N5 S _ _), (Jo _).trans (@N5 S _ _)⟩
private lemma s3_S {u : S} (h : s3_u u) : s3_u (star u) := ⟨(Je (star u * ·) (K0 u)).trans h.2, (Je
 (· * star u) (K0 u)).trans h.1⟩
private lemma s3_U {u v : S} (g : s3_u u) (h : s3_u v) : s3_u (u * v) := ⟨by rw [Jm, ← Ja, Ja u,
 h.1, Jo, g.1], by rw [Jm, ← Ja, Ja (star v), g.2, Jo, h.2]⟩
private lemma s3_P {u : S} (h : s3_u u) : ∀ k : ℕ, s3_u (u ^ k)
 | 0 => (Ns u).symm ▸ s3_I
 | k + 1 => Nq u k ▸ s3_U (s3_P h k) h
private lemma s3_1 [SMul ℂ S] (f : s3_E S) : f 1 = 1 := map_one f
private lemma s3_Y [SMul ℂ S] (f : s3_E S) (u x : S) : f (u * x * star u) = f u * f x * star (f u)
 := (map_mul f _ _).trans ((Je (· * _) (map_mul f u x)).trans (Je (_ * ·) (map_star f u)))
private lemma s3_f [SMul ℂ S] (f : s3_E S) {u : S} (h : s3_u u) : s3_u (f u) := ⟨(Je (f u * ·)
 (map_star
 f u).symm).trans ((map_mul f u _).symm.trans ((Je f h.1).trans (s3_1 f))), (Je (· * f u) (map_star
  f
 u).symm).trans ((map_mul f _ u).symm.trans ((Je f h.2).trans (s3_1 f)))⟩
private lemma s3_n (h1 : (1 : S) ≠ 0) {u : S} (h : u * star u = 1) : u ≠ 0 := fun e => h1 ((Jr (star
 u)).symm.trans (e ▸ h)).symm
private lemma s3_k {u : S} (h : star u * u = 1) (a : S) : star u * (u * a * star u) * u = a := by
 rw [← Ja, ← Ja, h, Jn, Ja, h, Jo]
private lemma s3_r {u a b : S} (g : s3_u u) (h : a = u * b * star u) : u * b = a * u := ((h.symm ▸
 Ja (u * b) (star u) u).trans ((Je (u * b * ·) g.2).trans (Jo _))).symm
private lemma s3_l {u a b : S} (g : s3_u u) (h : a = u * b * star u) : star u * a = b * star u :=
 (Je (star u * ·) h).trans ((Ja _ (u * b) _).symm.trans (Je (· * star u) ((Ja _ u b).symm.trans ((Je
 (· * b) g.2).trans (Jn b)))))
private lemma s3_2 (u v a : S) : u * (v * a * star v) * star u = u * v * a * star (u * v) := by
 rw [Jm]; simp only [Ja]
end
section
variable {S : Type u} [Semiring S] [StarRing S] [Algebra ℂ S]
private def s3_O : s3_E S :=
 { RingEquiv.refl S with map_smul' := fun _ _ => rfl, map_star' := fun _ => rfl }
private def s3_c (a b : s3_E S) : Prop := ∃ u : S, s3_u u ∧ ∀ x, b x = u * a x * star u
private def s3_z (a : s3_E S) : Prop := s3_c s3_O a
private lemma s3_W {a b : s3_E S} (h : ∀ x, b x = a x) : s3_c a b := ⟨1, s3_I, fun x => (h x).trans
 (s3_c1 (a x)).symm⟩
private lemma br {a b : s3_E S} (h : s3_c a b) : s3_c b a := h.elim fun u ⟨g, f⟩ => ⟨star u, s3_S g,
 fun x => (s3_k g.2 (a x)).symm.trans ((Je (star u * · * u) (f x).symm).trans (Je (star u * b x * ·)
 (K0 u).symm))⟩
private lemma bh {a c b : s3_E S} (g : s3_c a c) (h : s3_c c b) : s3_c a b := g.elim fun u ⟨gu, fu⟩
 => h.elim fun v ⟨gv, fv⟩ => ⟨v * u, s3_U gv gu, fun x => (fv x).trans ((Je (v * · * star v) (fu
 x)).trans (s3_2 v u _))⟩
private lemma bZ {d a b e : s3_E S} (g : s3_c d a) (h : s3_c b e) : s3_c (b.trans d) (e.trans a) :=
 g.elim fun u ⟨gu, fu⟩ => h.elim fun v ⟨gv, fv⟩ => ⟨a v * u, s3_U (s3_f a gv) gu, fun x => (Je a (fv
 x)).trans ((s3_Y a v (b x)).trans ((Je (a v * · * star (a v)) (fu (b x))).trans (s3_2 (a v) u _)))⟩
private lemma cr {b a : s3_E S} (g : s3_c b a) : s3_c b.symm a.symm := (br g).elim fun u ⟨gu, fu⟩ =>
 ⟨a.symm u, s3_f a.symm gu, fun x => (Je a.symm ((b.apply_symm_apply x).symm.trans (fu (b.symm
 x)))).trans ((s3_Y a.symm u _).trans (Je (a.symm u * · * _) (a.symm_apply_apply _)))⟩
private def s3_L (S : Type u) [Semiring S] [StarRing S] [Algebra ℂ S] : Prop := (1 : S) ≠ 0 ∧ (∀ {x
 : S}, x ≠ 0 → Injective fun z : ℂ => z • x) ∧ ∀ z : S, (∀ x : S, x * z = z * x) → ∃ c : ℂ, z = c •
 1
private lemma s3_it (w : s3_L S) {u v : S} (k : s3_u v) (p : s3_E S) {f : S → S} (j : ∀ x, u * p x
 = f x * u) (hvf : ∀ x, f x = v * p x * star v) : ∃ c : ℂ, u = c • v := (w.2.2 (star v * u) fun a =>
  let b := p.symm a; have q := p.apply_symm_apply a
  ((Je (· * _) q.symm).trans ((Ja (p b) _ u).symm.trans (Je (· * u) ((Je (· * star v) (((Jn (p
   b)).symm.trans (Je (· * p b) k.2.symm)).trans (Ja (star v) v _))).trans ((Ja (star v) _ _).trans
   (Je (star v * ·) (hvf b).symm)))))).trans ((Ja (star v) _ u).trans ((Je (star v * ·) (j
   b).symm).trans ((Ja (star v) u _).symm.trans (Je (_ * ·) q))))).imp fun c z => (Jn u).symm.trans
   ((Je (· * u) k.1.symm).trans ((Ja v _ u).trans ((Je (v * ·) z).trans ((Ji c v 1).trans (Je (c •
   ·) (Jo v))))))
private def s3_C (t : S → ℂ) (F : Type) [Group F] (p : F → s3_E S) (u : F → F → S) : Prop := (∀ f x,
 t (p f x) = t x) ∧ (∀ x, p 1 x = x) ∧ (∀ f, f ≠ 1 → ¬ s3_z (p f)) ∧ (∀ a b, s3_u (u a b)) ∧ (∀ f, u
 1 f = 1 ∧ u f 1 = 1) ∧ (∀ a b x, p a (p b x) = u a b * p (a * b) x * star (u a b)) ∧ ∀ a b c, p a
 (u b c) * u a (b * c) = u a b * u (a * b) c
private def s3_H (y : S → ℂ) {n : ℕ} (a : Fin n → s3_E S) : Prop := ∃ (m d : ℕ) (F : Type) (_ :
 Group F) (_ : Ft F) (p : F → s3_E S) (u : F → F → S) (k : Fin m → s3_E S) (r : Fin d → s3_E S) (e :
 Fin m × F × Fin d ≃ Fin n), s3_C y F p u ∧ (∀ s x, y (k s x) = y x) ∧ (∀ t x, y (r t x) = y x) ∧ (2
 ≤ card F ∨ (1 < d ∧ d < n)) ∧ ∀ s f t, s3_c (a (e (s, f, t))) ((r t).trans ((p f).trans (k s)))
private def s3_s {K : Type u} [Group K] (b : K → s3_E S) (u : K → K → S) : Prop := b 1 = s3_O ∧ (∀
 q, q ≠ 1 → ¬ s3_z (b q)) ∧ ∀ p q, s3_u (u p q) ∧ (p = 1 → u p q = 1) ∧ (q = 1 → u p q = 1) ∧ ∀ x, b
 p (b q x) = u p q * b (p * q) x * star (u p q)
private lemma s3_Q (t : S → ℂ) {n : ℕ} (α : Fin n → s3_E S) (hα : ∀ i x, t (α i x) = t x) : ∃ (K :
 Type u) (_ : Group K) (β : K → s3_E S) (u : K → K → S) (g : Fin n → K),
  (∀ q x, t (β q x) = t x) ∧ s3_s β u ∧ (∀ i, s3_c (α i) (β (g i))) ∧ ∀ i a b c, g i = a * b * c →
  s3_c (α i) ((β c).trans ((β b).trans (β a))) :=
 let j := {β : s3_E S // ∀ x, t (β x) = t x}; let d8 : j := ⟨s3_O, fun _ => rfl⟩
 let se : Setoid j := ⟨fun a b => s3_c a.1 b.1, ⟨fun a => s3_W fun _ => rfl, br, bh⟩⟩
 let K := Quotient se; let _ := Classical.typeDecidableEq K
 let dy : K → K → K := Quotient.map₂ (fun a b : j => ⟨b.1.trans a.1, fun x => (a.2 (b.1 x)).trans
  (b.2 x)⟩) fun _ _ B _ _ C => bZ
   B C
 let R : Group K :=
  { mul := dy, one := Quotient.mk se d8
    inv := Quotient.map (fun a : j => ⟨a.1.symm, fun x => (a.2 (a.1.symm x)).symm.trans (Je t (J4
     a.1 x))⟩) fun _ _ => cr
    mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun _ _ _ => O8 (s3_W fun _ => rfl)
    one_mul := fun a => Quotient.inductionOn a fun _ => O8 (s3_W fun _ => rfl)
    mul_one := fun a => Quotient.inductionOn a fun _ => O8 (s3_W fun _ => rfl)
    inv_mul_cancel := fun a => Quotient.inductionOn a fun x => O8 (s3_W fun y =>
     (x.1.symm_apply_apply y).symm) }
 let _ := R; let r : K → j := fun q => if q = 1 then d8 else Quotient.out q
 let β : K → s3_E S := fun q => (r q).1
 have p : ∀ q : K, Quotient.mk se (r q) = q := fun q =>
  if h : q = 1 then (Je (Quotient.mk se) (if_pos h)).trans h.symm
  else (Je (Quotient.mk se) (if_neg h)).trans (Quotient.out_eq q)
 have be : β 1 = s3_O := Je Subtype.val (if_pos (rfl : (1 : K) = 1))
 have D : ∀ a b : K, ∃ u : S, s3_u u ∧ (a = 1 → u = 1) ∧ (b = 1 → u = 1) ∧ ∀ x, β a (β b x) = u * β
  (a * b) x * star u := fun a b =>
  if h1 : a = 1 then ⟨1, s3_I, fun _ => rfl, fun _ => rfl, fun x => h1.symm ▸ (Je (fun f : s3_E S =>
   f (β b x)) be).trans
    ((Je (fun q => β q x) (Jn b).symm).trans (s3_c1 _).symm)⟩
  else if h2 : b = 1 then ⟨1, s3_I, fun h => absurd h h1, fun _ => rfl, fun x => h2.symm ▸ (Je (β a)
   (Je (fun f : s3_E S => f x) be)).trans
    ((Je (fun q => β q x) (Jo a).symm).trans (s3_c1 _).symm)⟩
  else (Quotient.exact ((p (a * b)).trans ((Je (dy · b) (p a).symm).trans (Je (dy _) (p b).symm))) :
   s3_c (β (a * b)) ((β b).trans (β a))).elim fun u h => ⟨u, h.1, fun c => absurd c h1, fun c =>
   absurd c h2, h.2⟩
 let g (i : Fin n) : K := Quotient.mk se ⟨α i, hα i⟩
 by
  choose u w using D
  exact ⟨K, R, β, u, g, fun q => (r q).2, ⟨be, fun q k l => k ((p q).symm.trans (O8 l).symm),
   w⟩, fun i => br (Quotient.exact (p (g i))), fun i a b c er => Quotient.exact (er.trans ((Ja a b
   c).trans ((Je (dy · (b * c)) (p
    a).symm).trans (Je (dy _)
     ((Je (dy · c) (p b).symm).trans (Je (dy _) (p c).symm))))))⟩
private lemma s3_N {F : Type*} [One F] [Ft F] (h : 2 ≤ card F) : ∃ f : F, f ≠ 1 :=
 let _ : Nontrivial F := Oq.mp h; exists_ne 1
private lemma s3_c3 {m d n : ℕ} {F : Type*} [Ft F] (e : Fin m × F × Fin d ≃ Fin n) : m * (card F *
 d) = n := by have h := Lg e; rwa [Lh, Lh, Li, Li, Li] at h
private lemma s3_3 {m d n : ℕ} {F : Type*} [Ft F] (e : Fin m × F × Fin d ≃ Fin n) (p : 0 < n) : m *
 (card F * d) = n ∧ 0 < m ∧ 0 < d :=
 have c := s3_c3 e
 ⟨c, Nat.pos_of_ne_zero fun z => by rw [z, Jr] at c; exact p.ne' c.symm,
  Nat.pos_of_ne_zero fun z => by rw [z, Js, Js] at c; exact p.ne' c.symm⟩
private lemma s3_m2 {m d n : ℕ} {F : Type*} [One F] [Ft F] (e : Fin m × F × Fin d ≃ Fin n) (f : ¬ 2
 ≤ card F) (w : d < n) : card F = 1 ∧ 2 ≤ m :=
 have z : card F = 1 := L8 (Nat.le_of_lt_succ (Nat.not_le.mp f)) Oh
 have hm : m * d = n := (Je (m * ·) (Jn d).symm).trans (z ▸ s3_c3 e)
 ⟨z, match m, hm with
  | 0, h => absurd ((Jr d).symm.trans h) (Nat.lt_of_le_of_lt (Nat.zero_le d) w).ne
  | 1, h => absurd ((Jn d).symm.trans h) w.ne
  | _ + 2, _ => Nat.le_add_left 2 _⟩
private def s3_e1 {m d n : ℕ} (F : Type*) [One F] [Subsingleton F] (e : Fin m × Fin d ≃ Fin n) : Fin
 m × F × Fin d ≃ Fin n where
 toFun p := e (p.1, p.2.2)
 invFun i := ((e.symm i).1, 1, (e.symm i).2)
 left_inv := fun ⟨r, f, t⟩ => by simp only [e.symm_apply_apply]; exact Qb rfl (Qb (Km 1 f) rfl)
 right_inv := e.apply_symm_apply
private def s3_eF {F : Type*} {n : ℕ} (e : F ≃ Fin n) : Fin 1 × F × Fin 1 ≃ Fin n where
 toFun p := e p.2.1
 invFun i := (0, e.symm i, 0)
 left_inv := fun ⟨r, f, t⟩ => Qb (Km 0 r) (Qb (e.symm_apply_apply f) (Km 0 t))
 right_inv := e.apply_symm_apply
private lemma s3_sd {n : ℕ} (d : Fin n → ℂ) : star (diagonal d) = diagonal fun i => cj (d i) := by
 ext i j; simp only [Jv, Oi, Jt]; by_cases h : i = j
 · subst h; rw [if_pos rfl, if_pos rfl]
 · rw [if_neg (O6 h), if_neg h, star_zero]
private lemma s3_F {G : Type v} [Group G] {τ : S → ℂ} (f : G → s3_E S) (h1 : ∀ x, f 1 x = x) (hm
 : ∀ a b x, f (a * b) x = f a (f b x)) (B : ∀ a x, τ (f a x) = τ x) (ho : ∀ a, a ≠ 1 → ¬
 s3_z (f a)) {n : ℕ} {g : Fin n → G} (w : HasDoubleProductFactorization g) : s3_H τ (fun i => f
 (g i)) := by
 rcases w with ⟨m, d, F, q, k, c, e, r, A⟩; let := q; let j := Ok F
 let l := Fin (card F); let o := j.symm.group
 let p : Fin m × l × Fin d ≃ Fin n := (Equiv.prodCongr (.refl _) (Equiv.prodCongr j.symm (.refl
  _))).trans e
 exact ⟨m, d, l, o, inferInstance, fun a => f (j.symm a).1, fun _ _ => 1, fun s => f (k s), fun
  t => f (c t), p, ⟨fun _ => B _, fun x => by
   change f (j.symm (j (1 : F))).1 x = x; rw [j.symm_apply_apply]; exact h1 x,
   fun a z => ho _ fun h => z ((j.apply_symm_apply a).symm.trans (Je j (Jf h))),
   fun _ _ => s3_I, fun _ => ⟨rfl, rfl⟩,
   fun a b x => by
    change f (j.symm a).1 (f (j.symm b).1 x) = 1 * f (j.symm (j (j.symm a * j.symm b))).1 x *
     star 1
    rw [j.symm_apply_apply, Sg.coe_mul, hm, N5, Jn, Jo],
   fun _ _ _ => by rw [s3_1, Jo]⟩,
  fun _ => B _, fun _ => B _, by rwa [Li],
  fun s a t => s3_W fun x => by
   rw [J3, J3, ← hm, ← hm]; exact (Je (fun z => f z x) (A s _ t)).symm⟩
private lemma s3_ai {G : Type v} [Group G] {f : G → s3_E S} (h : ∀ a b x, f (a * b) x = f a
 (f b x)) (ho : ∀ a, a ≠ 1 → ¬ s3_z (f a)) {a b : G} (w : s3_c (f a) (f b)) : a = b := by
 by_contra ne; rcases w with ⟨v, c, fv⟩
 refine ho (b * a⁻¹) (fun e => ne (eq_of_mul_inv_eq_one e).symm) ⟨v, c, fun x => ?_⟩
 have e := fv ((f a).symm x); rw [J4] at e
 change f (b * a⁻¹) x = v * x * star v; rw [← e]; conv_lhs => rw [← J4 (f a) x, ← h, O2]
end
private lemma s3_v {A : Type u} [Semiring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {S :
 StarSubalgebra ℂ A} {u : S} : s3_u u ↔ s3_u u.1 := ⟨fun ⟨a, b⟩ => ⟨Je Subtype.val a, Je Subtype.val
 b⟩, fun ⟨a, b⟩ => ⟨Jf a, Jf b⟩⟩
private noncomputable def s3_sp {S M : Type u} [AddCommMonoid M] [Mul M] {F : Type} [Ft F] {k : ℕ}
 (dw : S → M) (W : F → Fin k → Fin k → M) (q : F → Fin k → Fin k → S) : M := ∑ f, ∑ l, ∑ o, dw (q f
 l o) * W f l o
private structure bB {S A M : Type u} [Semiring S] [StarRing S] [Algebra ℂ S]
 [Semiring A] [StarRing A] [Algebra ℂ A] [Semiring M] [StarRing M] [Module ℂ M] {n : ℕ}
 (v : S → A) (M0 : Set M) (E : M → Fin n → Fin n → A) (mk : (Fin n → Fin n → A) → M)
 (d : (Fin n → s3_E S) → S → M) (sm : Mat n → M) : Prop where
 i : Injective v
 o : v 1 = 1
 z : v 0 = 0
 m : ∀ x y, v (x * y) = v x * v y
 a : ∀ x y, v (x + y) = v x + v y
 s : ∀ (c : ℂ) x, v (c • x) = c • v x
 t : ∀ x, v (star x) = star (v x)
 x : ∀ {X Y}, (∀ i j, E X i j = E Y i j) → X = Y
 b : ∀ B i j, E (mk B) i j = B i j
 q : ∀ X Y i j, E (X * Y) i j = ∑ k, E X i k * E Y k j
 r : ∀ X i j, E (star X) i j = star (E X j i)
 p : ∀ X Y i j, E (X + Y) i j = E X i j + E Y i j
 l : ∀ (c : ℂ) X i j, E (c • X) i j = c • E X i j
 u : ∀ i j, E 1 i j = if i = j then 1 else 0
 e : ∀ i j, E 0 i j = 0
 f : ∀ {ι : Type} (s : Fs ι) (f : ι → M) i j, E (∑ a ∈ s, f a) i j = ∑ a ∈ s, E (f a) i j
 j : ∀ α x i j, E (d α x) i j = if i = j then v (α i x) else 0
 c : ∀ C i j, E (sm C) i j = C i j • 1
 w : ∀ {X Y}, X ∈ M0 → Y ∈ M0 → X * Y ∈ M0
 y : ∀ {X}, X ∈ M0 → star X ∈ M0
 g : ∀ C, sm C ∈ M0
 k : ∀ {B}, (∀ i j, ∃ x, v x = B i j) → mk B ∈ M0
 h : ∀ {X}, X ∈ M0 → ∀ i j, ∃ x, v x = E X i j
private structure s3_sa {M : Type u} [Semiring M] [StarRing M] [Module ℂ M] (G : Set M) : Prop where
 o : 1 ∈ G
 z : 0 ∈ G
 m : ∀ {a b}, a ∈ G → b ∈ G → a * b ∈ G
 a : ∀ {a b}, a ∈ G → b ∈ G → a + b ∈ G
 t : ∀ {a}, a ∈ G → star a ∈ G
 s : ∀ (c : ℂ) {a}, a ∈ G → c • a ∈ G
private def s3_5 (S : Type u) [Semiring S] [StarRing S] [Algebra ℂ S] : Prop := s3_L S ∧ ∀ {p : s3_E
 S}, ¬ s3_z p → ∀ z : S, (∀ x : S, x * z = z * p x) → z = 0
section
variable {S A M : Type u} [Semiring S] [StarRing S] [Algebra ℂ S] [Semiring A] [StarRing A] [Algebra
 ℂ A] [Semiring M] [StarRing M] [Module ℂ M] {n : ℕ} {v : S → A} {M0 : Set M} {E : M → Fin n → Fin n
 → A} {mk : (Fin n → Fin n → A) → M} {d : (Fin n → (S ≃⋆ₐ[ℂ] S)) → S → M} {sm : Mx (Fin n) (Fin n) ℂ
 → M}
private lemma cx (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) (x : S) (X : M) i j : E (d a x * X) i
 j = v (a i x) * E X i j := (h.q _ X i j).trans ((J0 i fun k r => (Je (· * _) ((h.j a x i k).trans
 (if_neg r.symm))).trans (Jr _)).trans (Je (· * _) ((h.j a x i i).trans (if_pos rfl))))
private lemma c4 (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) (X : M) (x : S) i j : E (X * d a x) i
 j = E X i j * v (a j x) := (h.q X _ i j).trans ((J0 j fun k r => (Je (_ * ·) ((h.j a x k j).trans
 (if_neg r))).trans (Js _)).trans (Je (_ * ·) ((h.j a x j j).trans (if_pos rfl))))
private lemma s3_zL (h : bB v M0 E mk d sm) (c : ℂ) (X Y : M) : (c • X) * Y = c • (X * Y) := h.x fun
 i j => by rw [h.q, h.l, h.q, J9]; exact Jc rfl fun k _ => by rw [h.l, Jh]
private lemma s3_zR (h : bB v M0 E mk d sm) (c : ℂ) (X Y : M) : X * (c • Y) = c • (X * Y) := h.x fun
 i j => by rw [h.q, h.l, h.q, J9]; exact Jc rfl fun k _ => by rw [h.l, Ji]
private lemma s3_8 (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) : d a 1 = 1 := h.x fun i j => by
 rw [h.j, h.u]; split_ifs <;> [exact (Je v (s3_1 _)).trans h.o; rfl]
private lemma s3_6 (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) : d a 0 = 0 := h.x fun i j => by
 rw [h.j, h.e]; split_ifs <;> [exact (Je v (Nv _)).trans h.z; rfl]
private lemma s3_da (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) (x y : S) : d a (x + y) = d a x + d
 a y := h.x fun i j => by
  rw [h.j, h.p, h.j, h.j]; split_ifs <;> [rw [Ky, h.a]; exact (Nl 0).symm]
private lemma s3_dz (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) (c : ℂ) (x : S) : d a (c • x) = c •
 d a x := h.x fun i j => by
  rw [h.j, h.l, h.j]; split_ifs <;> [rw [Kx, h.s]; exact (smul_zero c).symm]
private lemma s3_m (h : bB v M0 E mk d sm) (a : Fin n → s3_E S) (x y : S) : d a (x * y) = d a x * d
 a y := h.x fun i j => by
  rw [cx h, h.j, h.j]; split_ifs <;> [rw [map_mul, h.m]; exact (Js _).symm]
private lemma s3_dt (m : bB v M0 E mk d sm) (a : Fin n → s3_E S) (x : S) : d a (star x) = star (d a
 x) := m.x fun i j => by
  rw [m.j, m.r, m.j]; by_cases h : i = j
  exacts [by subst h; rw [if_pos rfl, if_pos rfl, map_star, m.t],
   by rw [if_neg h, if_neg (O6 h), star_zero]]
private lemma s3_s1 (h : bB v M0 E mk d sm) : sm 1 = 1 := h.x fun i j => by
 rw [h.c, h.u, Jx]; split_ifs <;> [exact K1 _; exact K2 _]
private lemma s3_sm (h : bB v M0 E mk d sm) (C D : Mat n) : sm (C * D) = sm C * sm D := h.x fun i j
 => by rw [h.c, h.q, Ju, Ka]; exact Jc rfl fun k _ => by rw [h.c, h.c, Kc, Jo]
private lemma s3_t [StarModule ℂ A] (h : bB v M0 E mk d sm) (C : Mat n) : sm (star C) = star (sm C)
 := h.x fun i j => by rw [h.c, h.r, h.c, Kb, N5]; rfl
private lemma s3_vc (m : bB v M0 E mk d sm) (w : s3_L S) {x : S} (y : x ≠ 0) {a b : ℂ} (h : a • v x
 = b • v x) : a = b := w.2.1 y (m.i ((m.s a x).trans (h.trans (m.s b x).symm)))
private lemma s3_j (m : bB v M0 E mk d sm) (w : s3_L S) : Injective sm := fun C D h => Mx.ext fun i
 j => s3_vc m w w.1 ((Je (_ • ·) m.o).trans ((m.c C i j).symm.trans ((Je (fun T => E T i j) h).trans
 ((m.c D i j).trans (Je (_ • ·) m.o.symm)))))
private lemma s3_dU (m : bB v M0 E mk d sm) {α b : Fin n → s3_E S} (h : ∀ i, s3_c (α i) (b i)) : ∃ V
 ∈ M0, s3_u V ∧ ∀ x : S, V * d α x * star V = d b x := by
 choose c w fv using h
 refine ⟨mk fun i j => if i = j then v (c i) else 0, m.k fun i j => if e : i = j then ⟨c i, (if_pos
  e).symm⟩ else ⟨0, m.z.trans (if_neg e).symm⟩, ⟨m.x fun i j => ?_, m.x fun i j => ?_⟩, fun x => m.x
  fun i j => ?_⟩
 · rw [m.q, m.u, J0 i fun k r => by rw [m.b, if_neg r.symm, Jr],
    m.b, m.r, m.b, if_pos rfl]
   by_cases e : i = j
   · subst e; rw [if_pos rfl, if_pos rfl, ← m.t, ← m.m, (w i).1, m.o]
   · rw [if_neg (O6 e), if_neg e, star_zero, Js]
 · rw [m.q, m.u, J0 i fun k r => by
    rw [m.r, m.b, if_neg r, star_zero, Jr], m.r, m.b, m.b, if_pos rfl]
   by_cases e : i = j
   · subst e; rw [if_pos rfl, if_pos rfl, ← m.t, ← m.m, (w i).2, m.o]
   · rw [if_neg e, if_neg e, Js]
 · rw [m.q, J0 j fun k r => by rw [m.r, m.b, if_neg r.symm, star_zero, Js],
    c4 m, m.r, m.b, m.b, if_pos rfl, m.j]
   by_cases e : i = j
   · subst e; rw [if_pos rfl, if_pos rfl, ← m.t, ← m.m, ← m.m]; exact Je v (fv i x).symm
   · rw [if_neg e, if_neg e, Jr, Jr]
private def s3_o {m k : ℕ} {F : Type} (p : F → s3_E S) (c : Fin m → s3_E S) (r : Fin k → (s3_E S))
 (e : Fin m × F × Fin k ≃ Fin n) (i : Fin n) : s3_E S := (r (e.symm i).2.2).trans ((p (e.symm
 i).2.1).trans (c (e.symm i).1))
private def dn (v : S → A) (mk : (Fin n → Fin n → A) → M) {m k : ℕ} {F : Type} [Group F]
 [DecidableEq F] (u : F → F → S) (c : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (f : F) (a b :
 Fin k) : M := mk fun i j => if (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * f⁻¹
 ∧ (e.symm i).2.2 = a ∧ (e.symm j).2.2 = b then v (c (e.symm i).1 (u ((e.symm j).2.1 * f⁻¹) f)) else
 0
private lemma s3_w (h : bB v M0 E mk d sm) {m k : ℕ} {F : Type} [Group F] [DecidableEq F] {u : F → F
 → S} (w : ∀ f, u 1 f = 1 ∧ u f 1 = 1) (c : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (s : Fin
 m) (f : F) (a b : Fin k) : E (dn v mk u c e f a b) (e (s, 1, a)) (e (s, f, b)) = 1 := by
 rw [dn, h.b, e.symm_apply_apply, e.symm_apply_apply, Kl, if_pos ⟨rfl, rfl, rfl, rfl⟩, (w f).1,
  s3_1, h.o]
private lemma s3_WL (hm : bB v M0 E mk d sm) {m k : ℕ} {F : Type} [Group F] [DecidableEq F] (u : F →
 F → S) (κ : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (f : F) (a b : Fin k) (X : M) (s : Fin
 m) (r : F) (c : Fin k) (j : Fin n) : E (dn v mk u κ e f a b * X) (e (s, r, c)) j =
  if c = a then v (κ s (u r f)) * E X (e (s, r * f, b)) j else 0 :=
 have p1 := e.symm_apply_apply (s, r, c); have p2 := e.symm_apply_apply (s, r * f, b)
 have w : r * f * f⁻¹ = r := mul_inv_cancel_right r f
 (hm.q _ X _ j).trans ((J0 (e (s, r * f, b)) fun q l => (Je (· * _) ((hm.b _ _ q).trans (if_neg fun
  h => l (e.symm.injective (by
   rcases h with ⟨h1, h2, _, h4⟩; rw [p1] at h1 h2; rw [p2]
   exact Qb h1.symm (Qb ((O2 (e.symm q).2.1 f).symm.trans (Je (· * f) h2.symm)) h4)))))).trans
   (Jr _)).trans
  (if h : c = a then (if_pos h).symm ▸ Je (· * _) ((hm.b _ _ _).trans (by
   rw [p1, p2, w, if_pos ⟨rfl, rfl, h, rfl⟩]))
  else (if_neg h).symm ▸ (Je (· * _) ((hm.b _ _ _).trans (if_neg fun z => h (by
   have z1 := z.2.2.1; rwa [p1] at z1)))).trans (Jr _)))
private lemma s3_WR (hm : bB v M0 E mk d sm) {m k : ℕ} {F : Type} [Group F] [DecidableEq F] (u : F →
 F → S) (κ : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (X : M) (f : F) (a b : Fin k) (i : Fin
 n) (s : Fin m) (r : F) (c : Fin k) : E (X * dn v mk u κ e f a b) i (e (s, r, c)) =
  if c = b then E X i (e (s, r * f⁻¹, a)) * v (κ s (u (r * f⁻¹) f)) else 0 :=
 have p1 := e.symm_apply_apply (s, r * f⁻¹, a); have p2 := e.symm_apply_apply (s, r, c)
 (hm.q X _ i _).trans ((J0 (e (s, r * f⁻¹, a)) fun q j => (Je (_ * ·) ((hm.b _ q _).trans (if_neg
  fun h => j (e.symm.injective (by
   rcases h with ⟨h1, h2, h3, _⟩; rw [p2] at h1 h2; rw [p1]; exact Qb h1 (Qb h2 h3)))))).trans
   (Js _)).trans
  (if h : c = b then (if_pos h).symm ▸ Je (_ * ·) ((hm.b _ _ _).trans (by
   rw [p1, p2, if_pos ⟨rfl, rfl, rfl, h⟩]))
  else (if_neg h).symm ▸ (Je (_ * ·) ((hm.b _ _ _).trans (if_neg fun z => h (by
   have z2 := z.2.2.2; rwa [p2] at z2)))).trans (Js _)))
private lemma s3_7 (hm : bB v M0 E mk d sm) {m k : ℕ} {F : Type} [Group F] [Ft F] [DecidableEq F] (u
 : F → F → S) (c : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (w : Fin n → s3_E S) (q : F → Fin
 k → Fin k → S) (s : Fin m) (p y : F) (a b : Fin k) : E (∑ f, ∑ l, ∑ o, d w (q f l o) * dn v mk u c
 e f l o)
  (e (s, p, a)) (e (s, y, b)) = v (w (e (s, p, a)) (q (p⁻¹ * y) a b)) * v (c s (u p (p⁻¹ * y))) :=
 have p1 := e.symm_apply_apply (s, p, a); have p2 := e.symm_apply_apply (s, y, b)
 have z0 : ∀ {f l o}, ¬ (s = s ∧ p = y * f⁻¹ ∧ a = l ∧ b = o) → E (d w (q f l o) * dn v mk u c e f l
  o) (e (s, p, a)) (e (s, y, b)) = 0 := fun h => (cx hm w _ _ _ _).trans ((Je (_ * ·) ((hm.b _ _
  _).trans (by rw [p1, p2, if_neg h]))).trans
   (Js _))
 have j : y * (p⁻¹ * y)⁻¹ = p := (Je (y * ·) ((Ny p⁻¹ y).trans (Je (y⁻¹ * ·) (Nx p)))).trans (L5 y
  p)
 (hm.f _ _ _ _).trans ((J0 (p⁻¹ * y) fun f r => (hm.f _ _ _ _).trans (Jd fun l _ => (hm.f _ _ _
  _).trans (Jd fun o _ => z0 fun h =>
   r (inv_injective (L6 (a := y) (h.2.1.symm.trans j.symm)))))).trans
  ((hm.f _ _ _ _).trans ((J0 a fun l hl => (hm.f _ _ _ _).trans (Jd fun o _ => z0 fun h => hl
   h.2.2.1.symm)).trans ((hm.f _ _ _ _).trans ((J0 b fun o ho => z0 fun h => ho h.2.2.2.symm).trans
    ((cx hm w _ _ _ _).trans (Je (_ * ·) ((hm.b _ _ _).trans (by rw [p1, p2, j, if_pos ⟨rfl,
    rfl, rfl, rfl⟩])))))))))
private lemma s3_Wa (hm : bB v M0 E mk d sm) {y : S → ℂ} {m k : ℕ} {F : Type} [Group F] [DecidableEq
 F] {f : F → s3_E S} {u : F → F → S} (κ : Fin m → s3_E S) (r : Fin k → s3_E S) (e : Fin
  m × F × Fin k ≃ Fin n) (G : s3_C y F f u) : let w := s3_o f κ r e; let W := dn v mk u κ e;
 (∀ g l o x, W g l o * d w x = d w ((r l).symm (f g (r o x))) * W g l o) ∧ (∀ b a g l p o, W b g l *
 W a p o = if l = p then d w ((r g).symm (u b a)) * W (b * a) g o else 0) ∧ (∀ g l o, star (W g l o)
 = d w ((r o).symm (star (u g⁻¹ g))) * W g⁻¹ o l) ∧ (∑ t, W 1 t t) = 1 := by
 refine ⟨fun g l o x => hm.x fun i j => ?_, fun b a g l p o => hm.x fun i j => ?_, fun g l o => hm.x
  fun i j => ?_, hm.x fun i j => ?_⟩
 · rw [c4 hm, cx hm, dn, hm.b]
   by_cases h : (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * g⁻¹ ∧ (e.symm i).2.2
    = l ∧ (e.symm j).2.2 = o
   · rw [if_pos h]; rcases h with ⟨L, N, hl, ho⟩; simp only [s3_o, J3, hl, ho, J4, L, N]
     have h1 := G.2.2.2.2.2.1 ((e.symm j).2.1 * g⁻¹) g (r o x); rw [O2] at h1
     rw [← hm.m, ← hm.m, ← map_mul, ← map_mul]; exact Je (fun z => v (κ _ z)) (s3_r (G.2.2.2.1 _ _)
      h1)
   · rw [if_neg h, Jr, Js]
 · conv_lhs => rw [← e.apply_symm_apply j]
   rw [s3_WR hm, dn, hm.b, e.symm_apply_apply]; by_cases q : l = p
   · subst q; rw [if_pos rfl, cx hm, dn, hm.b, Ny, ← Ja]; by_cases J : (e.symm j).2.2 = o
     · rw [if_pos J]
       by_cases h : (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * a⁻¹ * b⁻¹ ∧
        (e.symm i).2.2 = g
       · rw [if_pos ⟨h.1, h.2.1, h.2.2, rfl⟩, if_pos ⟨h.1, h.2.1, h.2.2, J⟩]
         rcases h with ⟨L, N, hg⟩; simp only [s3_o, J3, hg, J4, L, N]
         have h1 := (G.2.2.2.2.2.2 ((e.symm j).2.1 * a⁻¹ * b⁻¹) b a).symm; rw [O2] at h1
         rw [← hm.m, ← hm.m, ← map_mul, ← map_mul]; exact Je (fun z => v (κ _ z)) h1
       · rw [if_neg fun x => h ⟨x.1, x.2.1, x.2.2.1⟩, if_neg fun x => h ⟨x.1, x.2.1, x.2.2.1⟩, Jr,
          Js]
     · rw [if_neg J, if_neg fun h => J h.2.2.2, Js]
   · rw [if_neg q, hm.e]; by_cases J : (e.symm j).2.2 = o
     · rw [if_pos J, if_neg fun h => q h.2.2.2.symm, Jr]
     · rw [if_neg J]
 · rw [hm.r, cx hm]; dsimp only [dn]; rw [hm.b, hm.b, Nx]
   by_cases J : (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * g ∧ (e.symm i).2.2
    = o ∧ (e.symm j).2.2 = l
   · rcases J with ⟨L, N, C, hj⟩
     rw [if_pos ⟨L.symm, by rw [N, mul_inv_cancel_right], hj, C⟩, if_pos ⟨L, N, C, hj⟩]
     simp only [s3_o, J3, C, J4, L, N, mul_inv_cancel_right]; let z := (e.symm j).2.1
     have ei := G.2.2.2.2.2.2 g g⁻¹ g
     rw [Kk, Kl, (G.2.2.2.2.1 g).2, (G.2.2.2.2.1 g).1, Jo, Jo] at ei
     have h1 := G.2.2.2.2.2.1 z g (star (u g⁻¹ g)); rw [map_star, ei] at h1
     have h2 := G.2.2.2.2.2.2 z g g⁻¹; rw [Kl, (G.2.2.2.2.1 z).2, Jo] at h2
     have dG : u z g * (f (z * g) (star (u g⁻¹ g)) * u (z * g) g⁻¹) = 1 := by
      rw [← Ja, s3_r (G.2.2.2.1 z g) h1, Ja, ← h2, map_star, (s3_f (f z) (G.2.2.2.1 g g⁻¹)).2]
     rw [← hm.t, ← hm.m, ← map_star, ← map_mul]; exact Je (fun z => v (κ _ z)) (by rw [← Jo (star (u
      z
      g)), ← dG, ← Ja, (G.2.2.2.1 z g).2, Jn])
   · rw [if_neg fun ⟨a, b, c, d'⟩ => J ⟨a.symm, by rw [b, O2], d', c⟩, if_neg J, star_zero, Js]
 · rw [hm.f, hm.u]; simp only [dn, hm.b, Nw, Jo, (G.2.2.2.2.1 _).2, s3_1, hm.o]; by_cases h : i = j
   · subst h; rw [if_pos rfl, J0 (e.symm i).2.2 fun t B => if_neg fun c => B c.2.2.1.symm, if_pos
      ⟨rfl, rfl, rfl, rfl⟩]
   · rw [if_neg h]; exact Jd fun t _ => if_neg fun ⟨a, b, c, d'⟩ => h (e.symm.injective (Qb a (Qb b
      (c.trans d'.symm))))
private lemma dc (hm : bB v M0 E mk d sm) (L : s3_5 S) {y : S → ℂ} {m k : ℕ} (m0 : 0 < m) (k0 : 0 <
 k) {F : Type} [Group F] [Ft F] [DecidableEq F] {p : F → s3_E S} {u : F → F → S} {κ : Fin m → s3_E
 S} {r : Fin k → s3_E S} {e : Fin m × F × Fin k ≃ Fin n} (A : s3_C y F p u) (hS : ∑ t : Fin k, dn v
 mk u κ e 1 t t = 1) {G : Set M} (hd : ∀ x, d (s3_o p κ r e) x ∈ G) (hW : ∀ f a l, dn v mk u κ e f a
 l ∈ G) (hE : ∀ X ∈ G, ∃ q : F → Fin k → Fin k → S, X = ∑ f, ∑ a, ∑ l, d (s3_o p κ r e) (q f a l) *
 dn v mk u κ e f a l) {Z : M} (z : Z ∈ G) (hC : ∀ X ∈ G, X * Z = Z * X) : ∃ c : ℂ, Z = c • 1 := by
 let o := s3_o p κ r e; let W := dn v mk u κ e
 let b : Fin m := ⟨0, m0⟩; let w : Fin k := ⟨0, k0⟩; let g : Fin n := e (b, 1, w)
 rcases hE Z z with ⟨q, rfl⟩; set j := ∑ f, ∑ a, ∑ l, d o (q f a l) * W f a l
 have h1 : ∀ f a l, E j (e (b, 1, a)) (e (b, f, l)) = v (o (e (b, 1, a)) (q f a l)) := fun f a l =>
  by rw [s3_7 hm, Nw, Jn, (A.2.2.2.2.1 f).1, s3_1, hm.o, Jo]
 have P : ∀ f t, f ≠ 1 → q f t t = 0 := fun f t ne => (r t).injective ((Nv (r t)).symm ▸ L.2
  (A.2.2.1 f ne) (r t (q f t t)) fun x => (κ b).injective (by
   have C := Je (fun T => E T (e (b, 1, t)) (e (b, f, t))) (hC _ (hd ((r t).symm x)))
   simp only [cx hm, c4 hm, h1, o, s3_o, e.symm_apply_apply, J3, J4, A.2.1] at C
   rw [← hm.m, ← hm.m, ← map_mul, ← map_mul] at C; exact hm.i C))
 have J : ∀ f a l, a ≠ l → q f a l = 0 := fun f a l cb => (o (e (b, 1, a))).injective (by
  have C := Je (fun T => E T (e (b, 1, a)) (e (b, f, l))) (hC _ (hW 1 a a))
  rw [s3_WL hm, if_pos rfl, (A.2.2.2.2.1 1).2, s3_1, hm.o, Jn, Jo, s3_WR hm, if_neg cb.symm,
   h1] at C
  exact hm.i (C.trans ((Je v (Nv (o _))).trans hm.z).symm))
 rcases L.1.2.2 (q 1 w w) (fun x => (o g).injective (by
  have C := Je (fun T => E T g g) (hC _ (hd x))
  rw [cx hm, c4 hm, h1, ← hm.m, ← hm.m, ← map_mul, ← map_mul] at C; exact hm.i C)) with ⟨c, B⟩
 have O : ∀ t : Fin k, q 1 t t = c • 1 := fun t => (o (e (b, 1, t))).injective (by
  have C := Je (fun T => E T (e (b, 1, t)) g) (hC _ (hW 1 t w))
  rw [s3_WL hm, if_pos rfl, (A.2.2.2.2.1 1).2, s3_1, hm.o, Jn, Jo, s3_WR hm, if_pos rfl, Nw, Jo,
   (A.2.2.2.2.1 1).2, s3_1, hm.o, Jo] at C
  dsimp only [g] at C; rw [h1, h1, B, Kx, s3_1, ← s3_1 (o _), ← Kx] at C
  exact (hm.i C).symm)
 exact ⟨c, ((J0 (1 : F) fun f ne => Jd fun a _ => Jd fun l _ => by
   rw [if h : a = l then h ▸ P f a ne else J f a l h, s3_6 hm, Jr]).trans
   (Jc rfl fun a _ => (J0 a fun l hl => by rw [J 1 a l hl.symm, s3_6 hm, Jr]).trans (by rw [O a,
    s3_dz hm, s3_8 hm, s3_zL hm, Jn]))).trans (J9.symm.trans (Je (c • ·) hS))⟩
private lemma s3_4 [StarModule ℂ A] (hm : bB v M0 E mk d sm) (fr : s3_L S) {m k : ℕ} (m0 : 0 < m)
 (k0 : 0 < k) {α l : Fin n → s3_E S} {F : Type} [Group F] [Ft F] [DecidableEq F] {u : F → F → S} {c
 : Fin m → s3_E S} {e : Fin m × F × Fin k ≃ Fin n} (O : ∀ g, u 1 g = 1 ∧ u g 1 = 1) (d3 : ∀ a b,
 s3_u (u a b)) (d4 : 2 ≤ card F ∨ (1 < k ∧ k < n)) {V : M} (hV : s3_u V) (d0 : ∀ x, V * d l x * star
 V = d α x) {G : Set M} (N : ∀ f w r, dn v mk u c e f w r ∈ G) (as : ∀ X ∈ G, ∃ q : F → Fin k → Fin
 k → S, X = ∑ f, ∑ w, ∑ r, d l (q f w r) * dn v mk u c e f w r) : ∃ D : ℝ → Mat n, (∀ b, s3_u (V *
 sm (D b))) ∧ (∀ b x, V * sm (D b) * d l x * star (V * sm (D b)) = d α x) ∧ ∀ a o : Ico (0 : ℝ) pi,
 (∀ X ∈ G, star (V * sm (D o.1)) * (V * sm (D a.1) * X * star (V * sm (D a.1))) * (V * sm (D o.1)) ∈
 G) → a = o := by
 let s0 : Fin m := ⟨0, m0⟩; let B : Fin k := ⟨0, k0⟩; let t : Fin n := e (s0, 1, B)
 let C (z : ℂ) (i : Fin n) := if i = t then z else 1
 let D (b : ℝ) : Mat n := diagonal (C (exp ((b : ℂ) * I)))
 have J : ∀ g h : Fin n → ℂ, (∀ i, g i * h i = 1) → sm (diagonal g) * sm (diagonal h) = 1 := fun g
  h e => by rw [← s3_sm hm, Ln, show (fun i => g i * h i) = 1 from funext e]; exact (Je sm
   Mx.diagonal_one).trans (s3_s1 hm)
 have dU b : s3_u (sm (D b)) :=
  have z : ∀ i, ‖C (exp ((b : ℂ) * I)) i‖ = 1 := fun i => by
   dsimp only [C]; split_ifs <;> [exact Ls b; exact norm_one]
  ⟨by rw [← s3_t hm, s3_sd]; exact J _ _ fun i => s3_z1 (z i),
   by rw [← s3_t hm, s3_sd]; exact J _ _ fun i => (Jq _ _).trans (s3_z1 (z i))⟩
 refine ⟨D, fun b => s3_U hV (dU b), fun b x => ?_, fun a o b0 => ?_⟩
 · have cl : sm (D b) * d l x = d l x * sm (D b) := hm.x fun i j => by
    rw [c4 hm, cx hm, hm.c]; dsimp only [D]; rw [Oi]; by_cases h : i = j
    · subst h; rw [if_pos rfl, Jh, Ji, Jn, Jo]
    · rw [if_neg h, K2, Jr, Js]
   rw [← s3_2, cl, Ja (d l x), (dU b).1, Jo, d0]
 · let ζ := exp (((a.1 - o.1 : ℝ) : ℂ) * I); let U := sm (diagonal (C ζ))
   have dM : star (D o.1) * D a.1 = diagonal (C ζ) := by
    have Y : cj (exp ((o.1 : ℂ) * I)) * exp ((a.1 : ℂ) * I) = ζ := by
     rw [← exp_conj, map_mul, Ow, conj_I, mul_neg, ← exp_add, ← neg_mul, ← N2]
     exact Je (fun z => exp (z * I)) (by rw [ofReal_sub, sub_eq_add_neg, add_comm])
    rw [s3_sd, Ln]; refine Je diagonal (funext fun i => ?_); dsimp only [C]
    split_ifs; exacts [Y, by rw [map_one, Jn]]
   have bi : ∀ X ∈ G, U * X * star U ∈ G := fun X hX => by
    have Z := b0 X hX; simp only [U, ← dM, s3_sm hm, s3_t hm, Jm, K0, ← Ja] at Z ⊢
    simpa only [Ja, hV.2, Jn] using Z
   have P : ∀ X i j, E (U * X * star U) i j = (C ζ i * cj (C ζ j)) • E X i j := fun X i j => by
     have ai := hm.c
     rw [← s3_t hm, s3_sd, hm.q, J0 j fun r hr => by rw [ai, Oi, if_neg hr, K2, Js],
      hm.q, J0 i fun r hr => by rw [ai, Oi, if_neg hr.symm, K2, Jr], ai, ai, Ol, Ol,
      Jh, Jn, Ji, Jo, Jp, Jq]
   have o0 := fr.1
   have dT : ζ * ζ = 1 := by
    by_cases eb : 2 ≤ card F
    · rcases s3_N eb with ⟨r, d1⟩
      rcases as _ (bi _ (N r B B)) with ⟨q, W⟩; have Z := Je (fun T => E T t (e (s0, r, B))) W
      have h2 := Je (fun T => E T (e (s0, r⁻¹, B)) t) W
      have dz : e (s0, r, B) ≠ t := fun h => d1 (Je (fun p => p.2.1) (e.injective h))
      have d6 : e (s0, r⁻¹, B) ≠ t := fun h => d1 (inv_eq_one.mp (Je (fun p => p.2.1) (e.injective
       h)))
      rw [P, s3_w hm O, s3_7 hm] at Z; rw [P, s3_7 hm] at h2
      simp only [C, dz, d6, ↓reduceIte, hm.o, map_one, Jo, Jn, Nw, Nx, (O r).1] at Z h2
      rw [dn, hm.b, if_pos (by simp only [t, e.symm_apply_apply, Jn, N8])] at h2
      have L : ∀ i, v (l i (ζ • 1)) = ζ • 1 := fun i => by rw [Kx, s3_1, hm.s, hm.o]
      have R : q r B B = ζ • 1 := (l t).injective (hm.i (Z.symm.trans (L t).symm))
      rw [R, L, Jh, Jn] at h2
      have h2' : cj ζ • v (c s0 (u r⁻¹ r)) = ζ • v (c s0 (u r⁻¹ r)) := by
       simpa only [t, e.symm_apply_apply, Jn, Nw, Jo] using h2
      exact (Je (ζ * ·) (s3_vc hm fr (s3_n o0 (s3_f (c s0) (d3 r⁻¹ r)).1) h2').symm).trans (s3_z1
       (Ls _))
    · let be : Fin m := ⟨1, (s3_m2 e eb (d4.resolve_left eb).2).2⟩
      let w : Fin k := ⟨1, (d4.resolve_left eb).1⟩; rcases as _ (bi _ (N 1 B w)) with ⟨q, W⟩
      have Z := Je (fun T => E T t (e (s0, 1, w))) W
      have h2 := Je (fun T => E T (e (be, 1, B)) (e (be, 1, w))) W
      have dz : e (s0, 1, w) ≠ t := fun h => Nat.one_ne_zero (Je (fun p => p.2.2.1) (e.injective h))
      have d6 : e (be, 1, B) ≠ t := fun h => Nat.one_ne_zero (Je (fun p => p.1.1) (e.injective h))
      have dZ : e (be, 1, w) ≠ t := fun h => Nat.one_ne_zero (Je (fun p => p.1.1) (e.injective h))
      rw [P, s3_w hm O, s3_7 hm] at Z; rw [P, s3_w hm O, s3_7 hm] at h2
      simp only [C, dz, d6, dZ, ↓reduceIte, hm.o, map_one, Jo, K1, Nw, (O 1).1] at Z h2
      have ep : q 1 B w = 1 := (l _).injective (hm.i (h2.symm.trans ((Je v (s3_1 _)).trans
       hm.o).symm))
      rw [ep, s3_1, ← hm.o] at Z; rw [s3_vc hm fr o0 (Z.trans (K1 _).symm), Jo]
   exact s3_ei dT
private lemma s3_B (hm : bB v M0 E mk d sm) (o0 : (1 : S) ≠ 0) {τ : S → ℂ} {m k : ℕ} (m0 : 0 < m)
 (k0 : 0 < k) {F : Type} [Group F] [Ft F] [DecidableEq F] {z : F → s3_E S} {u : F → F → S} (κ : Fin
 m → s3_E S) (γ : Fin k → s3_E S) (e : Fin m × F × Fin k ≃ Fin n) (G : s3_C τ F z u) (c2 : 2 ≤ card
 F ∨ (1 < k ∧ k < n)) :
 let w := s3_o z κ γ e; let W := dn v mk u κ e; let J := {X | ∃ q, X = s3_sp (d w) W q}
 (∑ t, W 1 t t = 1) ∧ (0 : M) ∈ J ∧ (1 : M) ∈ J ∧
 (∀ {A B}, A ∈ J → B ∈ J → A + B ∈ J) ∧ (∀ (c : ℂ) {A}, A ∈ J → c • A ∈ J) ∧
 (∀ y {A}, A ∈ J → d w y * A ∈ J) ∧ (∀ f a b {A}, A ∈ J → W f a b * A ∈ J) ∧
 (∀ f a b, ∀ A ∈ J, star (W f a b) * A ∈ J) ∧
 (∃ f a b, ∀ x, W f a b ≠ d w x) ∧ ∃ C : Mat n, sm C ∉ J := by
 rcases s3_Wa hm κ γ e G with ⟨dx, dF, d2, j⟩; let w := s3_o z κ γ e; let W := dn v mk u κ e
 let J := {X | ∃ q, X = s3_sp (d w) W q}
 have bi : ∀ y {A}, A ∈ J → d w y * A ∈ J := by
  rintro y _ ⟨q, rfl⟩; refine ⟨fun f l o => y * q f l o, ?_⟩
  rw [s3_sp, s3_sp, J6]; refine Jc rfl fun _ _ => ?_; rw [J6]; refine Jc rfl fun _ _ => ?_
  rw [J6]; exact Jc rfl fun _ _ => by rw [← Ja, s3_m hm]
 have dA : ∀ g a b {A}, A ∈ J → W g a b * A ∈ J := by
  rintro g a b _ ⟨q, rfl⟩
  let r f' p o :=
   if p = a then (γ a).symm (z g (γ b (q (g⁻¹ * f') b o))) * (γ a).symm (u g (g⁻¹ * f')) else 0
  refine ⟨r, ?_⟩; simp only [s3_sp, J6]
  refine (Jc rfl fun f _ => (Jc rfl fun l _ => Jc rfl fun o _ => by
   rw [← Ja, dx, Ja, dF]).trans ((J0 b fun l hl => Jd fun o _ => by
    rw [if_neg hl.symm, Js]).trans (Jc rfl fun o _ => by
     rw [if_pos rfl, ← Ja, ← s3_m hm]))).trans
   ((Equiv.sum_comp (Equiv.mulLeft g) fun f' => ∑ p, ∑ o, d w (r f' p o) * W f' p o).symm.trans (Jc
    rfl fun f _ => (J0 a fun p hp => Jd fun o _ => by
     dsimp only [r]; rw [if_neg hp, s3_6 hm, Jr]).trans (Jc rfl fun o _ => by
      dsimp only [Equiv.coe_mulLeft, r]; rw [if_pos rfl, L4]))).symm
 let s0 : Fin m := ⟨0, m0⟩; let t0 : Fin k := ⟨0, k0⟩; let R : Fin n := e (s0, 1, t0)
 have ai := hm.c
 refine ⟨j, ⟨fun _ _ _ => 0, (Jd fun _ _ => Jd fun _ _ => Jd fun _ _ => by
   rw [s3_6 hm, Jr]).symm⟩,
  ⟨fun f l o => if f = 1 ∧ l = o then 1 else 0, j.symm.trans ((J0 (1 : F) fun f O => Jd fun l _ =>
   Jd fun o _ => by
     dsimp only; rw [if_neg fun h => O h.1, s3_6 hm, Jr]).trans
    (Jc rfl fun l _ => (J0 l fun o ho => by
     dsimp only; rw [if_neg fun h => ho h.2.symm, s3_6 hm, Jr]).trans
     (by dsimp only; rw [if_pos ⟨rfl, rfl⟩, s3_8 hm, Jn]))).symm⟩,
  by rintro _ _ ⟨q1, rfl⟩ ⟨q2, rfl⟩; exact ⟨fun f l o => q1 f l o + q2 f l o,
      by rw [s3_sp, s3_sp, s3_sp, ← N9]; exact Jc rfl fun _ _ => N9.symm.trans (Jc rfl fun _ _ =>
       N9.symm.trans (Jc rfl
       fun _ _ => by rw [s3_da hm, N2]))⟩,
  by rintro c _ ⟨q, rfl⟩; exact ⟨fun f l o => c • q f l o, by
      rw [s3_sp, s3_sp, J9]; exact Jc rfl fun _ _ => J9.trans (Jc rfl fun _ _ => J9.trans (Jc rfl
       fun _ _ => by
       rw [s3_dz hm, s3_zL hm]))⟩,
  bi, dA, fun f a b _ h => by rw [d2, Ja]; exact bi _ (dA _ _ _ h), ?_, ?_⟩
 · have ne : ∀ {f b}, R ≠ e (s0, f, b) → ∀ x, W f t0 b ≠ d w x := fun {f b} hne x V => o0 (by
    have c := Je (fun T => E T R (e (s0, f, b))) V
    rw [s3_w hm G.2.2.2.2.1, hm.j, if_neg hne, ← hm.o, ← hm.z] at c; exact hm.i c)
   rcases c2 with f2 | ⟨k1, _⟩
   · rcases s3_N f2 with ⟨f, O⟩
     exact ⟨f, t0, t0, ne fun h => O (Je (fun p => p.2.1) (e.injective h)).symm⟩
   · exact ⟨1, t0, ⟨1, k1⟩, ne fun h => Nat.zero_ne_one (Je (fun p => p.2.2.1) (e.injective h))⟩
 · by_cases f2 : 2 ≤ card F
   · rcases s3_N f2 with ⟨a, N⟩; refine ⟨single R (e (s0, a, t0)) 1, fun ⟨q, L⟩ => o0 ?_⟩
     have Z := Je (fun T => E T R (e (s0, a, t0))) L
     have h2 := Je (fun T => E T (e (s0, a⁻¹, t0)) R) L
     have U : R ≠ e (s0, a⁻¹, t0) := fun h => N (inv_eq_one.mp (Je (fun p => p.2.1) (e.injective
      h)).symm)
     rw [s3_sp, ai, Jw, if_pos ⟨rfl, rfl⟩, K1, s3_7 hm, Nw, Jn, (G.2.2.2.2.1 a).1, s3_1, hm.o, Jo]
      at Z
     rw [s3_sp, ai, Jw, if_neg fun h => U h.1, K2, s3_7 hm, Nx, Jo] at h2
     rw [← hm.m, ← hm.z] at h2; have h3 := Je (· * star (κ s0 (u a⁻¹ a))) (hm.i h2.symm)
     rw [Ja, (s3_f (κ s0) (G.2.2.2.1 a⁻¹ a)).1, Jo, Jr] at h3
     rw [(w _).injective (h3.trans (Nv _).symm), Nv, ← hm.o] at Z; exact hm.i Z
   · let x : Fin m := ⟨1, (s3_m2 e f2 (c2.resolve_left f2).2).2⟩
     refine ⟨single R (e (x, 1, t0)) 1, fun ⟨q, L⟩ => o0 ?_⟩
     have Z := Je (fun T => E T R (e (x, 1, t0))) L
     rw [s3_sp, ai, Jw, if_pos ⟨rfl, rfl⟩, K1, hm.f, Jd fun f _ => by
      rw [hm.f]; exact Jd fun l _ => by
       rw [hm.f]; exact Jd fun o _ => by
        simp only [cx hm, dn, hm.b, R, e.symm_apply_apply]
        rw [if_neg fun h => Nat.zero_ne_one (Je Fin.val h.1), Js], ← hm.o, ← hm.z] at Z
     exact hm.i Z
private lemma s3_bA [StarModule ℂ A] (hm : bB v M0 E mk d sm) (fd : s3_5 S) {t : S → ℂ} (hn : 2 ≤ n)
 (α : Fin n → s3_E S) (T : s3_H t α) {ι : Type u} (mem : ι → Set M) (gen : ∀ (m k : ℕ) (F : Type)
 [Group F] [Ft F] [DecidableEq F] (u : F → F → S) (κ : Fin m → s3_E S) (e : Fin m × F × Fin k ≃ Fin
 n), (∀ a b, s3_u (v (u a b))) → ∀ (w : Fin n → s3_E S), (∀ i x, t (w i x) = t
 x) → let W := dn v mk u κ e; let J := {X | ∃ q, X = s3_sp (d w) W q}; (∀ f g o, W f g o ∈ M0) → (∀
 q s r1 r2 g o, E (s3_sp (d w) W q) (e (s, r1, g)) (e (s, r2, o)) =
  v (w (e (s, r1, g)) (q (r1⁻¹ * r2) g o)) * v (κ s (u r1 (r1⁻¹ * r2)))) →
 0 ∈ J → 1 ∈ J → (∀ {B C}, B ∈ J → C ∈ J → B + C ∈ J) → (∀ (c : ℂ) {B}, B ∈ J → c • B ∈ J) → (∀ (y :
 S) {B}, B ∈ J → d w y * B ∈ J) → (∀ f g o {B}, B ∈ J → W f g o * B ∈ J) → (∀ f g o, ∀ B ∈ J, star
 (W f g o) * B ∈ J) → ∃ R : ι, (∀ x, d w x ∈ mem R) ∧ (∀ f a b, W f a b ∈ mem R) ∧ ∀ X, X ∈ mem R →
 X ∈ J) : ∃ (R : ι) (w
  : Fin n → s3_E S) (U : ℝ → M), (∀ i
 x, t (w i x) = t x) ∧ (∀ x, d w x ∈ mem R) ∧ (∃ Y, Y ∈ mem R ∧ ∀ x, Y ≠ d w x) ∧ (∃ Y ∈ M0, Y ∉ mem
 R) ∧ (∀ Z, Z ∈ mem R → (∀ X, X ∈ mem R → X * Z = Z * X) → ∃ c : ℂ, Z = c • 1) ∧ (∀ b, U b ∈ M0 ∧
 s3_u (U b) ∧ ∀ x, U b * d w x * star (U b) = d α x) ∧ ∀ a o : Ico (0 : ℝ) pi, (∀ X, X ∈ mem R →
 star (U o.1) * (U a.1 * X * star (U a.1)) * U o.1 ∈ mem R) → a = o := by
 rcases T with ⟨m, k, F, i1, i2, p, u, κ, r, e, G, l, L, c2, sc⟩
 let _ := i1; let _ := i2; let _ := Classical.typeDecidableEq F
 have cp := s3_3 e (Nat.zero_lt_of_lt hn); let w := s3_o p κ r e; let W := dn v mk u κ e
 have dv : ∀ i x, t (w i x) = t x := fun i x => ((l _ _).trans (G.1 _ _)).trans (L _ x)
 rcases s3_dU hm (α := w) (b := α) fun i => br (by
  have q := sc (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2
  rwa [e.apply_symm_apply] at q) with ⟨V, vM, vU, vD⟩
 rcases s3_B hm fd.1.1 cp.2.1 cp.2.2 κ r e G c2 with ⟨db, h0, h1, ha, hz, bi, dA, dC, ⟨f0, a0, b0,
  hw⟩, N, O⟩
 have hu a b : s3_u (v (u a b)) := ⟨by rw [← hm.t, ← hm.m, (G.2.2.2.1 a b).1, hm.o],
  by rw [← hm.t, ← hm.m, (G.2.2.2.1 a b).2,
   hm.o]⟩
 have wM f g o : W f g o ∈ M0 := hm.k fun i j => by
  by_cases h : (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 = (e.symm j).2.1 * f⁻¹ ∧ (e.symm i).2.2
   = g ∧ (e.symm j).2.2 = o
  exacts [⟨_, (if_pos h).symm⟩, ⟨0, hm.z.trans (if_neg h).symm⟩]
 rcases gen m k F u κ e hu w dv wM (s3_7 hm u κ e w) h0 h1 ha hz bi dA dC with ⟨R, dR, wR, am⟩
 rcases s3_4 hm fd.1 cp.2.1 cp.2.2 G.2.2.2.2.1 G.2.2.2.1 c2 vU vD wR am with ⟨Dm, dU, D, dI⟩
 exact ⟨R, w, fun b => V * sm (Dm b), dv, dR, ⟨W f0 a0 b0, wR f0 a0 b0, hw⟩, ⟨sm N, hm.g N, fun h
  => O (am _ h)⟩, fun Z z hc => dc hm fd cp.2.1 cp.2.2 G db dR wR am z hc, fun b => ⟨hm.w vM (hm.g
  _), dU b, D b⟩, dI⟩
end
private lemma cJ {n : ℕ} (pt : Mat n) (d : pt * pt = pt) (y : star pt = pt) (g : Mx.trace pt = 1) :
 ∃ c : Fin n, pt c c ≠ 0 ∧ ∀ i j : Fin n, pt i j = (pt c c)⁻¹ * pt i c * pt c j := by
 have ⟨c, f⟩ : ∃ c : Fin n, pt c c ≠ 0 := by_contra fun h => Nb (g.symm.trans (Jd fun i _ =>
  not_not.mp fun C => h ⟨i, C⟩))
 let e : Mat n := fun i j => (pt c c)⁻¹ * pt i c * pt c j
 have B : ∀ i j, (∑ k, pt i k * pt k j) = pt i j := fun i j => congrFun (congrFun d i) j
 have l : pt * e = e := Mx.ext fun i j => by
  change (∑ k, pt i k * ((pt c c)⁻¹ * pt k c * pt c j)) = (pt c c)⁻¹ * pt i c * pt c j
  rw [← B i c]; simp only [J6, J7, Ja]; exact Jc rfl fun k _ => by rw [mul_left_comm (pt i k)]
 have p : e * pt = e := Mx.ext fun i j => by
  change (∑ k, (pt c c)⁻¹ * pt i c * pt c k * pt k j) = _
  rw [Jc rfl fun k _ => Ja _ _ _, ← J6, B]
 have q : e * e = e := Mx.ext fun i j => by
  change (∑ k, (pt c c)⁻¹ * pt i c * pt c k * ((pt c c)⁻¹ * pt k c * pt c j)) = _
  rw [show (∑ k, (pt c c)⁻¹ * pt i c * pt c k * ((pt c c)⁻¹ * pt k c * pt c j)) = (pt c c)⁻¹ * pt i
   c * ((pt c c)⁻¹ * ∑ k, pt c k * pt k c) * pt c j by
    simp only [J6, J7, Ja]; exact Jc rfl fun k _ => by rw [mul_left_comm (pt c k)],
   B, O1 f, Jo]
 have t : star e = e := Mx.ext fun i j => by
  have z : ∀ a b, cj (pt a b) = pt b a := fun a b => congrFun (congrFun y b) a
  change cj ((pt c c)⁻¹ * pt j c * pt c i) = (pt c c)⁻¹ * pt i c * pt c j
  rw [map_mul, map_mul, map_inv₀, z, z, z, Ja, Jq (pt c j), ← Ja]
 have r : Mx.trace e = 1 := by
  change (∑ i, (pt c c)⁻¹ * pt i c * pt c i) = 1
  rw [Jc rfl fun i _ => by rw [Ja, Jq (pt i c)], ← J6, B, O1 f]
 have h0 : pt - e = 0 := by_contra fun F => by
  have w := (aT F).1
  rw [star_sub, y, t, N0, Nz, Nz, d, l, p, q, Nn, Np, Mx.trace_sub, g, r, Nn,
   zero_re] at w
  exact lt_irrefl (0 : ℝ) w
 exact ⟨c, f, fun i j => congrFun (congrFun (Na.mp h0) i) j⟩
private lemma s3_g {K : Type*} [Group K] [DecidableEq K] {n : ℕ} {g : Fin n → K} {q : K} {C : Mat n}
 (h : gP g q C = C) {i j : Fin n} (b : (g i)⁻¹ * g j ≠ q) : C i j = 0 := by
 rw [← h]; exact if_neg b
private lemma s3_G {K : Type*} [Group K] [DecidableEq K] {n : ℕ} (g : Fin n → K) : gP g 1 (1 : Mat
 n) = 1 := Mx.ext fun i j => by
 by_cases h : i = j; exacts [by subst h; simp only [gP, Jx, Kk, ↓reduceIte],
  by simp only [gP, Jx, if_neg h, ite_self]]
private lemma s3_p {K : Type*} [Group K] [DecidableEq K] {n : ℕ} {g : Fin n → K} {p q : K} {A B :
 Mat n} (a : gP g p A = A) (b : gP g q B = B) : gP g (p * q) (A * B) = A * B := Mx.ext fun i j => by
  by_cases h : (g i)⁻¹ * g j = p * q
  · exact if_pos h
  · change _ = ∑ k : Fin n, A i k * B k j; refine (if_neg h).trans (Jd fun k _ => ?_).symm
    by_cases r : (g i)⁻¹ * g k = p
    · rw [s3_g b fun h2 => h (by rw [← r, ← h2, Ja, L5]), Js]
    · rw [s3_g a r, Jr]
private lemma s3_q {K : Type*} [Group K] [DecidableEq K] {n : ℕ} {g : Fin n → K} {q : K} {C : Mat n}
 (c : gP g q C = C) : gP g q⁻¹ (star C) = star C := Mx.ext fun i j => by
 by_cases h : (g i)⁻¹ * g j = q⁻¹
 · exact if_pos h
 · exact (if_neg h).trans (by
    change 0 = star (C j i); rw [s3_g c fun h2 => h (by rw [← h2, Ny, Nx]), star_zero])
section
variable {S A M : Type u} [Semiring S] [StarRing S] [Algebra ℂ S] [Semiring A] [StarRing A] [Algebra
 ℂ A] [Semiring M] [StarRing M] [Module ℂ M] {K : Type u} [Group K] {n : ℕ} {v : S → A} {M0 : Set M}
 {E : M → Fin n → Fin n → A} {mk : (Fin n → Fin n → A) → M} {d : (Fin n → (S ≃⋆ₐ[ℂ] S)) → S → M} {sm
 : Mx (Fin n) (Fin n) ℂ → M}
section
variable [DecidableEq K] {β : K → (S ≃⋆ₐ[ℂ] S)} {u : K → K → S} {g : Fin n → K}
private def cK (v : S → A) (mk : (Fin n → Fin n → A) → M) (u : K → K → S) (g : Fin n → K) (q : K) (C
 : Mat n) : M := mk fun i j => if (g i)⁻¹ * g j = q then C i j • v (u (g i) q) else 0
private lemma s3_Z0 (m : bB v M0 E mk d sm) (u : K → K → S) (g : Fin n → K) (q : K) : cK v mk u g q
 0 = 0 := m.x fun i j => (m.b _ i j).trans ((if h : (g i)⁻¹ * g j = q then (if_pos h).trans (K2 _)
 else if_neg h).trans (m.e i j).symm)
private lemma s3_Z (m : bB v M0 E mk d sm) (w : s3_s β u) {C : Mat n} (c : gP g 1 C = C) : cK v mk u
 g 1 C = sm C := m.x fun i j => (m.b _ i j).trans ((if h : (g i)⁻¹ * g j = 1 then (if_pos h).trans
 (Je (C i j • ·) ((Je v ((w.2.2 (g i) 1).2.2.1 rfl)).trans m.o)) else (if_neg h).trans ((K2
 _).symm.trans (Je (· • (1 : A)) (s3_g c h).symm))).trans (m.c C i j).symm)
private lemma s3_Zs (m : bB v M0 E mk d sm) (u : K → K → S) (g : Fin n → K) (q : K) (z : ℂ) (C : Mat
 n) : cK v mk u g q (z • C) = z • cK v mk u g q C := m.x fun i j => (m.b _ i j).trans ((if h : (g
 i)⁻¹ * g j = q then (if_pos h).trans ((Jp z (C i j) _).symm.trans (Je (z • ·) ((m.b _ i j).trans
 (if_pos h)).symm)) else (if_neg h).trans ((smul_zero z).symm.trans (Je (z • ·) ((m.b _ i j).trans
 (if_neg h)).symm))).trans (m.l z _ i j).symm)
private lemma s3_Zi (m : bB v M0 E mk d sm) (fr : s3_L S) (w : s3_s β u) {q : K} {C D : Mat n} (c :
 gP g q C = C) (hD : gP g q D = D) (b : cK v mk u g q C = cK v mk u g q D) : C = D := Mx.ext fun i
 j => if h : (g i)⁻¹ * g j = q then s3_vc m fr (s3_n fr.1 (w.2.2 (g i) q).1.1) (((m.b _ i j).trans
 (if_pos h)).symm.trans ((Je (fun T => E T i j) b).trans ((m.b _ i j).trans (if_pos h))))
 else (s3_g c h).trans (s3_g hD h).symm
private lemma s3_9 (m : bB v M0 E mk d sm) {q : K} {B : Mat n} (C : Mat n) (b : gP g 1 B = B) : sm B
 * cK v mk u g q C = cK v mk u g q (B * C) := m.x fun i j => by
 rw [m.q]; dsimp only [cK]; rw [m.b]; by_cases h : (g i)⁻¹ * g j = q
 · rw [if_pos h, Ju, Ka]; refine Jc rfl fun k _ => ?_; rw [m.c, m.b]
   by_cases r : (g i)⁻¹ * g k = 1
   · have ek : g k = g i := (L3.mp r).symm; rw [ek, if_pos h, Jh, Jn, Jp]
   · rw [s3_g b r, K2, Jr, Jr, K2]
 · rw [if_neg h]; refine Jd fun k _ => ?_; rw [m.c, m.b]; by_cases r : (g i)⁻¹ * g k = 1
   · rw [(L3.mp r).symm, if_neg h, Js]
   · rw [s3_g b r, K2, Jr]
private lemma s3_Zr (m : bB v M0 E mk d sm) {q : K} (C : Mat n) {B : Mat n} (b : gP g 1 B = B) : cK
 v mk u g q C * sm B = cK v mk u g q (C * B) := m.x fun i j => by
 rw [m.q]; dsimp only [cK]; rw [m.b]; by_cases h : (g i)⁻¹ * g j = q
 · rw [if_pos h, Ju, Ka]; refine Jc rfl fun k _ => ?_; rw [m.b, m.c]
   by_cases r : (g k)⁻¹ * g j = 1
   · rw [L3.mp r, if_pos h, Ji, Jo, Jp, Jq (B _ _)]
   · rw [s3_g b r, K2, Js, Js, K2]
 · rw [if_neg h]; refine Jd fun k _ => ?_; rw [m.b, m.c]; by_cases r : (g k)⁻¹ * g j = 1
   · rw [L3.mp r, if_neg h, Jr]
   · rw [s3_g b r, K2, Js]
private lemma s3_x [StarModule ℂ A] (h : bB v M0 E mk d sm) (w : s3_s β u) {q : K} {B C : Mat n} (b
 : gP g q B = B) (c : gP g q C = C) : star (cK v mk u g q B) * cK v mk u g q C = sm (star B * C) :=
 h.x fun i j => by
 rw [h.q, h.c, Ju, Ka]; refine Jc rfl fun k _ => ?_
 rw [h.r]; dsimp only [cK]; rw [h.b, h.b]; by_cases h1 : (g k)⁻¹ * g i = q
 · by_cases h2 : (g k)⁻¹ * g j = q
   · rw [if_pos h1, if_pos h2, Kb, Kc, ← h.t, ← h.m, (w.2.2 (g k) q).1.2, h.o]; rfl
   · rw [if_neg h2, Js, s3_g c h2, Js, K2]
 · rw [if_neg h1, star_zero, Jr]; change 0 = (cj (B k i) * C k j) • (1 : A)
   rw [s3_g b h1, map_zero, Jr, K2]
private lemma s3_y [StarModule ℂ A] (h : bB v M0 E mk d sm) (w : s3_s β u) {q : K} {B C : Mat n} (b
 : gP g q B = B) (c : gP g q C = C) : cK v mk u g q B * star (cK v mk u g q C) = sm (B * star C) :=
 h.x fun i j => by
 rw [h.q, h.c, Ju, Ka]; refine Jc rfl fun k _ => ?_
 rw [h.r]; dsimp only [cK]; rw [h.b, h.b]; by_cases h1 : (g i)⁻¹ * g k = q
 · by_cases h2 : (g j)⁻¹ * g k = q
   · rw [if_pos h1, if_pos h2, inv_injective (L7 (h2.trans h1.symm)), Kb, Kc, ← h.t, ← h.m, (w.2.2
      (g i) q).1.1, h.o]; rfl
   · rw [if_neg h2, star_zero, Js]; change 0 = (B i k * cj (C j k)) • (1 : A)
     rw [s3_g c h2, map_zero, Js, K2]
 · rw [if_neg h1, Jr, s3_g b h1, Jr, K2]
private lemma s3_R (m : bB v M0 E mk d sm) (b : s3_s β u) (g : Fin n → K) (q : K) (C : Mat n) (x :
 S) : cK v mk u g q C * d (fun i => β (g i)) x = d (fun i => β (g i)) (β q x) * cK v mk u g q C :=
 let w (i : Fin n) : s3_E S := β (g i); let Z := cK v mk u g q C
 m.x fun i j => (c4 m w Z x i j).trans ((Je (· * _) (m.b _ i j)).trans ((if h : (g i)⁻¹ * g j = q
  then (Je (· * _) (if_pos h)).trans ((Jh _ _ _).trans ((Je (C i j • ·) (((m.m _ _).symm.trans
  (Je v ((Je (fun r => u (g i) q * β r x) ((L5 (g i) (g j)).symm.trans (Je (g i * ·) h))).trans
  (s3_r (b.2.2 (g i) q).1 ((b.2.2 (g i) q).2.2.2 x))))).trans (m.m _ _))).trans ((Ji (C i j) (v
  (w i (β q x))) _).symm.trans (Je (v (w i (β q x)) * ·) (if_pos h).symm)))) else (Je (· * _)
  (if_neg h)).trans ((Jr _).trans ((Js (v (w i (β q x)))).symm.trans (Je (v (w i (β q x)) * ·)
  (if_neg h).symm)))).trans ((Je (v (w i (β q x)) * ·) (m.b _ i j : E Z i j = _).symm).trans (cx
  m w (β q x) Z i j).symm)))
private lemma s3_Zc (m : bB v M0 E mk d sm) (w : s3_5 S) (p : s3_s β u) (g : Fin n → K) (q : K) {Y
 : M} (hY : Y ∈ M0) (eh : ∀ x, Y * d (fun i => β (g i)) x = d (fun i => β (g i)) (β q x) * Y) : ∃ C,
 gP g q C = C ∧ Y = cK v mk u g q C := by
 have J := p.2.2
 have ej : ∀ i j, ∃ z : ℂ, ((g i)⁻¹ * g j ≠ q → z = 0) ∧ E Y i j = if (g i)⁻¹ * g j = q then z • v
  (u (g i) q) else 0 := fun i j => by
  rcases m.h hY i j with ⟨y, t⟩
  have R : ∀ x, y * β (g j) x = β (g i) (β q x) * y := fun x => m.i (by
   have c := Je (fun T => E T i j) (eh x)
   rwa [c4 m, cx m, ← t, ← m.m, ← m.m] at c)
  by_cases k : (g i)⁻¹ * g j = q
  · rcases s3_it w.1 (u := y) (J (g i) q).1 (β (g i * q)) (fun x => by
     rw [show g i * q = g j by rw [← k, L5]]; exact R x) ((J (g i) q).2.2.2) with ⟨z, B⟩
    exact ⟨z, fun h => absurd k h, by rw [if_pos k, ← t, B, m.s]⟩
  · refine ⟨0, fun _ => rfl, (if_neg k).symm ▸ t ▸ m.z ▸ Je v ?_⟩
    have sc a b : s3_c (β (a * b)) ((β b).trans (β a)) := ⟨u a b, (J a b).1, (J a b).2.2.2⟩
    let r := g i * q * (g j)⁻¹
    have en : ¬ s3_z ((β (g j)).symm.trans ((β q).trans (β (g i)))) := fun l => p.2.1 r (fun e =>
     k (by rw [← eq_of_mul_inv_eq_one e, L4]))
      (bh l (bh (bZ (bh (br (sc (g i) q)) (O2 (g i * q) (g j) ▸ sc r (g j)))
       (s3_W fun _ => rfl)) (s3_W (b := β r) fun x => by simp only [J3, J4])))
    exact star_eq_zero.mp (w.2 en (star y) fun x => by
     have h0 := Je star (R ((β (g j)).symm (star x)))
     simpa only [Jm, J4, K0, J3, ← map_star] using h0)
 choose C es ew using ej
 exact ⟨Mx.of C, Mx.ext fun i j => by
  by_cases h : (g i)⁻¹ * g j = q; exacts [if_pos h, (if_neg h).trans (es i j h).symm],
  m.x fun i j => by rw [cK, m.b, Lq, ew i j]⟩
private lemma dj (hm : bB v M0 E mk d sm) (N : s3_5 S) (J : s3_s β u) {G : Set M} (hG : s3_sa G)
 (gM : G ⊆ M0) (dG : ∀ x, d (fun i => β (g i)) x ∈ G) {b c : K} {l D : Mat n} (h1 : gP g b l = l
 ∧ cK v mk u g b l ∈ G) (h2 : gP g c D = D ∧ cK v mk u g c D ∈ G) : ∃ C, (gP g (b * c) C = C ∧ cK v
 mk u g (b * c) C ∈ G) ∧ (C = 0 ↔ l * D = 0) ∧ ∀ r s : Mat n, gP g 1 r = r → gP g 1 s = s → r * l
 = l → D * s = D → r * C * s = C := by
 have f := J.2.2; let m i := β (g i)
 let Y := d m (star (u b c)) * cK v mk u g b l * cK v mk u g c D; have cb : Y ∈ G := hG.m (hG.m (dG
  _) h1.2) h2.2
 have q : ∀ x, star (u b c) * β b (β c x) = β (b * c) x * star (u b c) := fun x => s3_l (f b c).1
  ((f b c).2.2.2 x)
 rcases s3_Zc hm N J g (b * c) (gM cb) (fun x => by
  simp only [Y, m, Ja]; rw [s3_R hm J g, ← Ja (cK v mk u g b l), s3_R hm J g, Ja (d _ (β b _)), ←
   Ja (d _
   _), ← s3_m hm, q, s3_m hm, Ja]) with ⟨C, R, bi⟩
 have O : ∀ h : K, ∃ w : ℂ, w ≠ 0 ∧ β h (star (u b c)) * u h b * u (h * b) c = w • u h (b * c) :=
  fun h => by
  have u0 : s3_u (β h (star (u b c)) * u h b * u (h * b) c) := s3_U (s3_U (s3_f (β h) (s3_S (f b
   c).1)) (f h b).1) (f (h * b) c).1
  rcases s3_it N.1 (f h (b * c)).1 (β (h * b * c)) (f := fun x => β h (β (b * c) x)) (fun x => by
    have h3 : β h (star (u b c)) * β h (β b (β c x)) = β h (β (b * c) x) * β h (star (u b c)) := by
     rw [← map_mul, q, map_mul]
    rw [Ja (_ * u h b), s3_r (f (h * b) c).1 ((f (h * b) c).2.2.2 x), Ja (β h _), ← Ja (u h b), s3_r
     (f h b).1 ((f h b).2.2.2 (β c x)), ← Ja (β h _), ← Ja (β h _), h3, Ja (β h (β (b * c) x)), Ja
     (β h (β (b * c) x))])
   (fun x => by rw [(f h (b * c)).2.2.2 x, Ja h b c]) with ⟨w, y⟩
  exact ⟨w, fun h0 => s3_n N.1.1 u0.1 (by rw [h0, K2] at y; exact y), y⟩
 choose w L U using O
 have p : ∀ i j, C i j = w (g i) * (l * D) i j := fun i j => by
  by_cases P : (g i)⁻¹ * g j = b * c
  · have hL := Je (fun T => E T i j) bi
    rw [cK, hm.b, if_pos P] at hL; dsimp only [Y] at hL; rw [hm.q] at hL
    refine s3_vc hm N.1 (s3_n N.1.1 (f (g i) (b * c)).1.1) (hL.symm.trans ((Jc rfl fun k _ =>
     ?_).trans (by rw [Ju, J6, ← Ka])))
    rw [cx hm]; dsimp only [cK]; rw [hm.b, hm.b]; by_cases t : (g i)⁻¹ * g k = b
    · rw [if_pos t, if_pos (L6 (a := b) (by rw [← P, ← t, Ja, L5])),
       show g k = g i * b by rw [← t, L5], Ji (l i k), Kc, ← hm.m, ← hm.m, U (g i), hm.s, Jp,
        Jq _ (l i k * D k j)]
    · rw [if_neg t, s3_g h1.1 t, Js, Jr, Jr, Js, K2]
  · rw [s3_g R P, s3_g (s3_p h1.1 h2.1) P, Js]
 refine ⟨C, ⟨R, bi ▸ cb⟩, ⟨fun h0 => Mx.ext fun i j => (mul_eq_zero.mp ((p i j).symm.trans (congrFun
  (congrFun h0 i) j))).resolve_left (L (g i)),
   fun h0 => Mx.ext fun i j => by rw [p, h0, Mx.zero_apply, Js]⟩,
  fun r s B _ hrc hcs => ?_⟩
 have hrd : r * C = C := Mx.ext fun i j => by
  rw [Ju, p, Jc rfl fun k _ => show r i k * C k j = w (g i) * (r i k * (l * D) k j) by
   rw [p]; by_cases t : (g i)⁻¹ * g k = 1
   · rw [show g k = g i from (L3.mp t).symm, mul_left_comm]
   · rw [s3_g B t, Jr, Jr, Js], ← J6]
  change w (g i) * (r * (l * D)) i j = _; rw [← Ja, hrc]
 rw [hrd]; exact Mx.ext fun i j => by
  rw [Ju, p, Jc rfl fun k _ => by rw [p, Ja], ← J6]
  change w (g i) * (l * D * s) i j = _; rw [Ja, hcs]
private lemma dm [StarModule ℂ A] (m : bB v M0 E mk d sm) (w : s3_5 S) (k : s3_s β u) {G : Set M}
 (hG : s3_sa G) (gM : G ⊆ M0) (dG : ∀ x, d (fun i => β (g i)) x ∈ G) {q : K} {C : Mat n} (hC : gP g
 q C = C ∧ cK v mk u g q C ∈ G) : ∃ C', (gP g q⁻¹ C' = C' ∧ cK v mk u g q⁻¹ C' ∈ G) ∧ ∀ e b : Mat n,
 gP g 1 e = e → gP g 1 b = b → star e = e → star b = b → (e * C' * b = 0 ↔ b * C * e = 0) := by
 let c (i : Fin n) : s3_E S := β (g i); let F := k.2.2
 let Y := star (cK v mk u g q C) * d c (u q q⁻¹); have dx : Y ∈ G := hG.m (hG.t hC.2) (dG _)
 rcases s3_Zc m w k g q⁻¹ (gM dx) (fun x => by
  have h1 := Je star (s3_R m k g q C (star (β q⁻¹ x)))
  rw [Jm, Jm, ← s3_dt m, ← s3_dt m, K0, ← map_star, K0] at h1
  have z : β q (β q⁻¹ x) = u q q⁻¹ * x * star (u q q⁻¹) := by
   have h := (F q q⁻¹).2.2.2 x; rw [Kl, k.1] at h; exact h
  dsimp only [Y]
  rw [Ja, ← s3_m m, s3_r (F q q⁻¹).1 z, s3_m m, ← Ja, ← h1, Ja]) with ⟨C', U, cb⟩
 refine ⟨C', ⟨U, cb ▸ dx⟩, fun e b j y se sb => ?_⟩
 have d1 : sm b * d c (u q q⁻¹) = d c (u q q⁻¹) * sm b := by
  have h := s3_R m k g 1 b (u q q⁻¹); rwa [s3_Z m k y, k.1] at h
 have hs1 : sm e * star (cK v mk u g q C) * sm b = star (cK v mk u g q (b * C * e)) := by
  rw [← s3_Zr m _ j, ← s3_9 m _ y, Jm, Jm, ← s3_t m, ← s3_t m, sb, se, Ja]
 have T : cK v mk u g q⁻¹ (e * C' * b) = star (cK v mk u g q (b * C * e)) * d c (u q q⁻¹) := by
  rw [← s3_Zr m _ y, ← s3_9 m _ j, ← cb, ← hs1]; simp only [Y, Ja, d1]
 have h0 : ∀ {r D}, gP g r D = D → (cK v mk u g r D = 0 ↔ D = 0) := fun {r D} hD => ⟨fun h => s3_Zi
  m w.1 k
  hD (Mx.ext fun _ _ => ite_self 0) (h.trans (s3_Z0 m u g r).symm), fun h => h ▸ s3_Z0 m u g r⟩
 rw [← h0 (Jo q⁻¹ ▸ Jn q⁻¹ ▸ s3_p (s3_p j U) y), T, ← h0 (Jo q ▸ Jn q ▸ s3_p (s3_p y hC.1) j)]
 refine ⟨fun h => star_eq_zero.mp ?_, fun h => by rw [h, star_zero, Jr]⟩
 have h2 := Je (· * d c (star (u q q⁻¹))) h; rwa [Ja, ← s3_m m, (F q q⁻¹).1.1, s3_8 m, Jo, Jr] at h2
private lemma s3_cn [StarModule ℂ A] (hm : bB v M0 E mk d sm) {m k : ℕ} (n1 : 1 ≤ n) (k1 : 1 ≤ k)
 (hs : s3_s β u) {G : Set M} (hG : s3_sa G) (gM : G ⊆ M0) (dG : ∀ x, d (fun i => β (g i)) x ∈ G) (ed
 : ∃ X ∈ G, ∀ x, X ≠ d (fun i => β (g i)) x) (ec : ∃ X ∈ M0, X ∉ G) (U : ∀ X ∈ G, ∃ (a : Fin n →
 Fin n → S) (D : Fin n → Fin n → Mat n), (∀ r s, gP g ((g r)⁻¹ * g s) (D r s) = D r s ∧ cK v mk u g
 ((g r)⁻¹ * g s) (D r s) ∈ G) ∧ X = ∑ r, ∑ s, d (fun i => β (g i)) (a r s) * cK v mk u g ((g r)⁻¹ *
 g s) (D r s)) {p : Fin k → Mat n} {l : Fin k → K} {V : Fin k → Mat n} {F : Sg K} [Ft F] (e : Fin m
 × F × Fin k ≃ Fin n) (q : ∀ t, (gP g 1 (p t) = p t ∧ cK v mk u g 1 (p t) ∈ G) ∧ p t * p t = p t ∧
 star (p t) = p t ∧ p t ≠ 0) (ps : ∑ t, p t = 1) (pm : ∀ t x, gP g 1 x = x ∧ cK v mk u g 1 x ∈ G → ∃
 c : ℂ, p t * x * p t = c • p t) (vB : ∀ t, gP g (l t) (V t) = V t ∧ cK v mk u g (l t) (V t) ∈ G)
 (vL : ∀ t, p ⟨0, k1⟩ * V t = V t) (v1 : ∀ t, V t * star (V t) = p ⟨0, k1⟩) (v2 : ∀ t, star (V t) *
 V t = p t) (fM : ∀ f, f ∈ F ↔ ∃ C, (gP g f C = C ∧ cK v mk u g f C ∈ G) ∧ p ⟨0, k1⟩ * C * p ⟨0, k1⟩
 ≠ 0) : 2 ≤ card F ∨ (1 < k ∧ k < n) := by
 by_cases fq : 2 ≤ card F
 · exact Or.inl fq
 · right; let w i := β (g i); let y : Fin k := ⟨0, k1⟩
   have fi : card F = 1 := L8 (Nat.le_of_lt_succ (Nat.not_le.mp fq)) Oh; have J := s3_c3 e
   have es : 1 < k := by_contra fun ek => by
    have ez : p y = 1 := by
     rw [← ps, J0 y fun t ht => absurd (Fin.ext (Nat.lt_one_iff.mp (t.2.trans_le (Nat.not_lt.mp
      ek)))) ht]
    rcases ed with ⟨X, dI, nX⟩; rcases U X dI with ⟨B, Dr, R, hX⟩
    have q1 : ∀ r s, ∃ x : S, d w (B r s) * cK v mk u g ((g r)⁻¹ * g s) (Dr r s) = d w x := fun r s
     => by
      by_cases h0 : Dr r s = 0
      · exact ⟨0, by rw [h0, s3_Z0 hm u g, Js, s3_6 hm]⟩
      · by_cases Y : (g r)⁻¹ * g s = 1
        · rcases pm y (Dr r s) (Y ▸ R r s) with ⟨z, hz⟩; rw [ez, Jn, Jo] at hz
          exact ⟨z • B r s, by
           rw [Y, hz, s3_Zs hm u g, s3_Z hm hs (s3_G g), s3_s1 hm, s3_zR hm, Jo, s3_dz hm]⟩
        · exact absurd (Je Subtype.val ((Os.mp fi.le).elim ⟨_, (fM _).mpr ⟨Dr r s, R r s, by rwa
           [ez, Jn, Jo]⟩⟩ 1)) Y
    choose L x0 using q1
    have hds : ∀ f : Fin n → S, (∑ a, d w (f a)) = d w (∑ a, f a) := fun f => Qa (univ : Fs (Fin n))
     (s3_6 hm w).symm fun a t ha ih => (Lc (f := fun x => d w (f x)) ha).trans ((Je (d w (f a) + ·)
     ih).trans ((s3_da hm w _ _).symm.trans (Je (d w) (Lc ha).symm)))
    exact nX (∑ r, ∑ s, L r s) (hX.trans ((Jc rfl fun r _ => (Jc rfl fun s _ => x0 r s).trans (hds
     _)).trans (hds _)))
   refine ⟨es, L9 (Nat.le_of_dvd n1 ⟨m * card F, by rw [← J, ← Ja, Jq k]⟩) fun fp => ?_⟩
   have vs : ∀ f : Fin n → S, v (∑ a, f a) = ∑ a, v (f a) := fun f => Qa (univ : Fs (Fin n)) hm.z
    fun a t ha ih => (Je v (Lc ha)).trans ((hm.a _ _).trans ((Je (v (f a) + ·) ih).trans (Lc (f :=
    fun x => v (f x)) ha).symm))
   rcases ec with ⟨X, xM, nG⟩; refine nG ?_
   have ey : (∑ t, Mx.trace (p t)) = (n : ℂ) := by
    rw [← Mx.trace_sum, ps, Mx.trace_one, Li]
   have eu : ∀ t, Mx.trace (p t) = Mx.trace (p y) := fun t => by
    rw [← v2 t, Lr, v1 t]
   rw [Jc rfl fun t _ => eu t, Od, Oc, Li, fp, nsmul_eq_mul] at ey
   rcases cJ (p y) (q y).2.1 (q y).2.2.1 (mul_left_cancel₀ (Og.mpr (Nat.ne_of_gt n1)) (ey.trans (Jo
    _).symm)) with ⟨dw, _, cl⟩
   let P := sm (p y); have ai := hm.c
   have ef : ∀ Z ∈ M0, P * Z * P ∈ G := fun Z zM => by
    choose N z0 using hm.h zM
    let O := ∑ a, ∑ b, ((p y dw dw)⁻¹ * p y dw a * p y b dw) • N a b
    have dA : P * Z * P = d w ((w dw).symm O) * P := hm.x fun i j => by
     rw [cx hm, ai, hm.q]; by_cases h0 : p y i dw = 0
     · rw [show p y i j = 0 by rw [cl, h0, Js, Jr], K2, Js]
       exact Jd fun a _ => by
        rw [hm.q, ai, J7]; exact Jd fun b _ => by rw [ai, cl i b, h0, Js, Jr, K2, Jr, Jr]
     · have gi : g i = g dw := L3.mp (by_contra fun h1 => h0 (s3_g (q y).1.1 h1))
       simp only [w, gi, J4, O, vs, hm.s, z0, J7]; rw [J8]
       refine Jc rfl fun a _ => ?_; rw [hm.q, ai, J7]; refine Jc rfl fun b _ => ?_
       rw [ai, Jh, Jn, Ji, Jo, Ji, Jo, Jp, Jp, cl i b, cl a j, cl i j]
       exact Je (· • E Z b a) (by simp only [mul_comm, mul_left_comm])
    rw [dA]; exact hG.m (dG _) (by dsimp only [P]; rw [← s3_Z hm hs (q y).1.1]; exact (q y).1.2)
   let T (t : Fin k) : M := cK v mk u g (l t) (V t)
   have eT : ∀ t, P * T t = T t := fun t => (s3_9 hm _ (q y).1.1).trans (Je _ (vL t))
   have e4 : (∑ t, star (T t) * T t) = 1 := (Jc rfl fun t _ => (s3_x hm hs (vB t).1 (vB t).1).trans
    (Je sm (v2 t))).trans
     ((hm.x fun i j => by simp only [hm.f, ai, ← ps, Om, Ka]).trans (s3_s1 hm))
   have W : X = ∑ r, ∑ s, star (T r) * (P * (T r * X * star (T s)) * P) * T s := by
    conv_lhs => rw [← Jn X, ← Jo X, ← e4]
    rw [J7]; refine Jc rfl fun r _ => ?_; rw [J6, J6]; refine Jc rfl fun s _ => ?_
    have eW : star (T s) * P = star (T s) := by
     have h := Je star (eT s); rwa [Jm, ← s3_t hm, (q y).2.2.1] at h
    simp only [Ja]; rw [← Ja (star (T s)) P, eW, ← Ja P (T r), eT r]
   rw [W]; have sM0 : ∀ f : Fin k → M, (∀ a, f a ∈ G) → (∑ a, f a) ∈ G := fun f hf =>
    Fs.sum_induction f (· ∈ G) (fun _ _ => hG.a) hG.z fun a _ => hf a
   exact sM0 _ fun r => sM0 _ fun s => hG.m (hG.m (hG.t (vB r).2) (ef _ (hm.w (hm.w (gM (vB r).2)
    xM) (hm.y (gM (vB s).2))))) (vB s).2
end
private lemma s3_D [DecidableEq K] (m : bB v M0 E mk d sm) (hf : s3_5 S) {β : K → s3_E S} {u : K → K
 → S} (hs : s3_s β u) (g : Fin n → K) {G : Set M} (hG : s3_sa G) (gM : G ⊆ M0) (dG : ∀ x, d (fun i
 => β (g i)) x ∈ G) (O : M → M) (e8 : ∀ X ∈ M0, O X ∈ G) (eI : ∀ X ∈ G, O X = X) (d7 : ∀ X ∈ M0,
 ∀ a ∈ G, ∀ b ∈ G, O (a * X * b) = a * O X * b) (eg : ∀ X ∈ M0, ∀ Y ∈ M0, O (X + Y) = O X + O
 Y) {X : M} (dI : X ∈ G) : ∃ (a : Fin n → Fin n → S) (D : Fin n → Fin n → Mat n), (∀ r s, gP g ((g
 r)⁻¹ * g s) (D r s) = D r s ∧ cK v mk u g ((g r)⁻¹ * g s) (D r s) ∈ G) ∧ X = ∑ r, ∑ s, d (fun i =>
 β (g i)) (a r s) * cK v mk u g ((g r)⁻¹ * g s) (D r s) := by
 let w i := β (g i)
 have zM q C : cK v mk u g q C ∈ M0 := m.k fun i j =>
  if h : (g i)⁻¹ * g j = q then ⟨C i j • u (g i) q, (m.s _ _).trans (if_pos h).symm⟩
  else ⟨0, m.z.trans (if_neg h).symm⟩
 have z0 : (0 : M) ∈ M0 := gM hG.z
 have aM : ∀ {Y Z}, Y ∈ M0 → Z ∈ M0 → Y + Z ∈ M0 := fun {Y Z} y z => by
  rw [show Y + Z = mk fun i j => E (Y + Z) i j from m.x fun i j => (m.b _ i j).symm]
  refine m.k fun i j => ?_
  rcases m.h y i j with ⟨a, W⟩; rcases m.h z i j with ⟨b, hb⟩
  exact ⟨a + b, (m.a a b).trans (by rw [W, hb, ← m.p])⟩
 have N : ∀ f : Fin n → M, (∀ i, f i ∈ M0) → ∀ t : Fs (Fin n), O (∑ i ∈ t, f i) = (∑ i ∈ t, O (f
  i)) ∧ (∑ i ∈ t, f i) ∈ M0 := fun f k t => t.induction ⟨eI 0 hG.z, z0⟩ fun i _ V ih => ⟨(Je O
   (Lc
   V)).trans
  ((eg _ (k i) _ ih.2).trans ((Je (_ + ·) ih.1).trans (Lc (f := fun x => O (f x)) V).symm)),
  (Lc (f := f) V).symm ▸ aM (k i) ih.2⟩
 have dz : ∀ r s, ∃ p, (gP g ((g r)⁻¹ * g s) p = p ∧ cK v mk u g ((g r)⁻¹ * g s) p ∈ G) ∧ O
  (cK v mk u g ((g
  r)⁻¹ * g s) (single r s 1)) = cK v mk u g ((g r)⁻¹ * g s) p := fun r s => by
   let q := (g r)⁻¹ * g s; let L := cK v mk u g q (single r s 1); have fM := zM q (single r s 1)
   exact (s3_Zc m hf hs g q (gM (e8 L fM)) fun x => by
    have h1 := d7 L fM 1 hG.o (d w x) (dG _); have h2 := d7 L fM (d w (β q x)) (dG _) 1 hG.o
    rw [Jn, Jn] at h1; rw [Jo, Jo] at h2; rw [← h1, s3_R m hs g, ← h2]).imp
    fun p ⟨fs, A⟩ => ⟨⟨fs, A ▸ e8 L fM⟩, A⟩
 choose Dr R hE using dz; choose J x0 using m.h (gM dI)
 let B r s := (w r).symm (J r s * star (u (g r) ((g r)⁻¹ * g s)))
 have l r s : d w (B r s) * cK v mk u g ((g r)⁻¹ * g s) (single r s 1) ∈ M0 := m.w (gM (dG _))
  (zM _ _)
 have m2 r : (∑ s, d w (B r s) * cK v mk u g ((g r)⁻¹ * g s) (single r s 1)) ∈ M0 :=
  Fs.sum_induction _
  (· ∈ M0) (fun _ _ => aM) z0 fun s _ => l r s
 have z1 : ∀ {i j r s}, r ≠ i ∨ s ≠ j → E (d w (B r s) * cK v mk u g ((g r)⁻¹ * g s) (single r s
  1)) i j = 0
  := fun ne => by
   rw [cx m, cK, m.b]; split_ifs
   exacts [by rw [Jw, if_neg fun c => ne.elim (· c.1) (· c.2), K2, Js], Js _]
 have U : X = ∑ r, ∑ s, d w (B r s) * cK v mk u g ((g r)⁻¹ * g s) (single r s 1) := m.x fun i j =>
  by
  rw [m.f, J0 i fun r T => (m.f _ _ i j).trans (Jd fun s _ => z1 (Or.inl T)), m.f, J0 j fun s hs'
   => z1 (Or.inr hs'), cx m, cK, m.b, if_pos rfl, Jw, if_pos ⟨rfl, rfl⟩, K1, J4, ← m.m, Ja, (hs.2.2
    (g
   i) _).1.2, Jo, x0]
 refine ⟨B, Dr, R, ((eI X dI).symm.trans (Je O U)).trans ((N _ m2 univ).1.trans (Jc rfl fun r _ =>
  (N _ (l r) univ).1.trans (Jc rfl fun s _ => ?_)))⟩
 have h1 := d7 _ (zM ((g r)⁻¹ * g s) (single r s 1)) (d w (B r s)) (dG _) 1 hG.o
 rwa [Jo, Jo, hE r s] at h1
private lemma s3_X [StarModule ℂ S] [StarModule ℂ A] (hm : bB v M0 E mk d sm) (hf : s3_5 S) (n1 : 1
 ≤ n) {τ : S → ℂ} (α : Fin n → s3_E S) {β : K → s3_E S} (J : ∀ q x, τ (β q x) = τ x) {u : K → K → S}
 (hs : s3_s β u) (g : Fin n → K) (ep : ∀ i a b c, g i = a * b * c → s3_c (α i) ((β c).trans ((β
 b).trans (β a)))) {G : Set M} (hG : s3_sa G) (gM : G ⊆ M0) (dG : ∀ x, d (fun i => β (g i)) x ∈ G)
 (ed : ∃ X ∈ G, ∀ x, X ≠ d (fun i => β (g i)) x) (ec : ∃ X ∈ M0, X ∉ G) (V : ∀ Z ∈ G, (∀ X ∈ G, X *
 Z = Z * X) → ∃ c : ℂ, Z = c • 1) (EP : M → M) (e8 : ∀ X ∈ M0, EP X ∈ G) (eI : ∀ X ∈ G, EP X = X)
 (d7 : ∀ X ∈ M0, ∀ a ∈ G, ∀ b ∈ G, EP (a * X * b) = a * EP X * b) (eg : ∀ X ∈ M0, ∀ Y ∈ M0, EP (X +
 Y) = EP X + EP Y) : s3_H τ α := by
 let _ := Classical.typeDecidableEq K
 have am := hs.2.2; let w i := β (g i)
 let B (q : K) : Set (Mat n) := {C | gP g q C = C ∧ cK v mk u g q C ∈ G}
 have gS : ∀ {q} (z : ℂ) {C}, C ∈ B q → z • C ∈ B q := fun {q} z {C} h => ⟨Mx.ext fun i j => by
    by_cases hq : (g i)⁻¹ * g j = q
    · exact if_pos hq
    · change (if _ then _ else 0) = z * C i j; rw [if_neg hq, s3_g h.1 hq, Js],
   (s3_Zs hm u g q z C).symm ▸ hG.s z h.2⟩
 have oB : (1 : Mat n) ∈ B 1 := ⟨s3_G g, ((s3_Z hm hs (s3_G g)).trans (s3_s1 hm)).symm ▸ hG.o⟩
 let dv : SSa (Mat n) :=
  { carrier := B 1, one_mem' := oB
    mul_mem' := fun {a b} ha hb => by
     have h : gP g 1 (a * b) = a * b := Jo (1 : K) ▸ s3_p ha.1 hb.1; refine ⟨h, ?_⟩
     rw [s3_Z hm hs h, s3_sm hm, ← s3_Z hm hs ha.1, ← s3_Z hm hs hb.1]; exact hG.m ha.2 hb.2
    add_mem' := fun {a b} ha hb => ⟨Mx.ext fun i j => by
      by_cases h : (g i)⁻¹ * g j = 1; exacts [if_pos h,
       (if_neg h).trans (by change 0 = a i j + b i j; rw [s3_g ha.1 h, s3_g hb.1 h, Nl])],
     (show cK v mk u g 1 (a + b) = cK v mk u g 1 a + cK v mk u g 1 b from hm.x fun i j => by
      rw [hm.p]; dsimp only [cK]; rw [hm.b, hm.b, hm.b]; by_cases h : (g i)⁻¹ * g j = 1
      exacts [by rw [if_pos h, if_pos h, if_pos h]; exact N3 _ _ _,
       by rw [if_neg h, if_neg h, if_neg h, Nl]]).symm ▸ hG.a ha.2 hb.2⟩
    zero_mem' := ⟨Mx.ext fun _ _ => ite_self 0, (s3_Z0 hm u g 1).symm ▸ hG.z⟩
    algebraMap_mem' := fun z => by rw [Lm]; exact gS z oB
    star_mem' := fun {a} ha => by
     have h : gP g 1 (star a) = star a := Nw (G := K) ▸ s3_q ha.1
     exact ⟨h, by rw [s3_Z hm hs h, s3_t hm, ← s3_Z hm hs ha.1]; exact hG.t ha.2⟩ }
 have c0 := fun X (dI : X ∈ G) => s3_D hm hf hs g hG gM dG EP e8 eI d7 eg dI
 rcases c8 n1 g B (fun h => h.1) dv (fun h => h) gS (fun {q _ _} ha hc => ⟨Jn q ▸ s3_p ha.1 hc.1,
  ((Je (· * _) (s3_Z hm hs ha.1)).trans (s3_9 hm _ ha.1)) ▸ hG.m ha.2 hc.2⟩) (fun {q _ _} hc ha =>
  ⟨Jo q ▸ s3_p hc.1 ha.1, ((Je (_ * ·) (s3_Z hm hs ha.1)).trans (s3_Zr hm _ ha.1)) ▸ hG.m hc.2
  ha.2⟩) (fun {q _ _} h1 h2 => by
   have h := Kk q ▸ s3_p (s3_q h1.1) h2.1
   exact ⟨h, by rw [s3_Z hm hs h, ← s3_x hm hs h1.1 h2.1]; exact hG.m (hG.t h1.2) h2.2⟩)
  (fun {q _ _} h1 h2 => by
   have h := Kl q ▸ s3_p h1.1 (s3_q h2.1)
   exact ⟨h, by rw [s3_Z hm hs h, ← s3_y hm hs h1.1 h2.1]; exact hG.m h1.2 (hG.t h2.2)⟩)
  (dj hm hf hs hG gM dG) (dm hm hf hs hG gM dG)
  (fun Z0 hZ eB => by
   have fo : ∀ x, cK v mk u g 1 Z0 * d w x = d w x * cK v mk u g 1 Z0 := fun x => by
    have h := s3_R hm hs g 1 Z0 x; rwa [hs.1] at h
   rcases V _ hZ.2 (fun X dI => by
    rcases c0 X dI with ⟨_, Dr, R, hX⟩; conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    rw [J7, J6]; refine Jc rfl fun r _ => ?_; rw [J7, J6]; refine Jc rfl fun s _ => ?_
    rw [s3_Z hm hs hZ.1, Ja, s3_Zr hm _ hZ.1, ← eB _ _ (R r s), ← s3_9 hm _ hZ.1, ← Ja, ← s3_Z hm hs
     hZ.1, ← fo, Ja]) with ⟨z, hz⟩
   exact ⟨z, s3_j hm hf.1 ((s3_Z hm hs hZ.1).symm.trans (hz.trans (hm.x fun i j => by
    rw [hm.l, ← s3_s1 hm, hm.c, hm.c, Jp]; rfl)))⟩) with
   ⟨m, k, fa, p, qt, Vt, F, iF, Yf, kv, e, O⟩
 have hp := O.1; have a1 := O.2.2; have ps := a1.1; have pm := a1.2.1
 have a2 := a1.2.2; have vB := a2.1; have vL := a2.2.2.1; have a3 := a2.2.2.2.2
 have v1 := a3.1; have v2 := a3.2.1; have a4 := a3.2.2; have fM := a4.1
 have yB := a4.2.1; have a5 := a4.2.2; have y1 := a5.1; have yL := a5.2.1
 have a6 := a5.2.2; have yR := a6.1; have yU := a6.2.1; have yV := a6.2.2.1
 have he' := a6.2.2.2; let := iF; let y : Fin k := ⟨0, fa⟩; let P := sm (p y)
 let Uf (f : F) : M := cK v mk u g f.1 (Yf f)
 have L : Uf 1 = P := by dsimp only [Uf, P]; rw [y1 1 rfl]; exact s3_Z hm hs (hp y).1.1
 have H : ∀ f, Uf f * star (Uf f) = P := fun f => by
  rw [s3_y hm hs (yB f).1 (yB f).1, yU f]
 have ei : ∀ f, P * Uf f = Uf f := fun f => (s3_9 hm _ (hp y).1.1).trans (Je _ (yL f))
 have dX : ∀ f, Uf f * P = Uf f := fun f => (s3_Zr hm _ (hp y).1.1).trans (Je _ (yR f))
 have d0 : ∀ x, P * d w x = d w x * P := fun x => by
  have h := s3_R hm hs g 1 (p y) x; rwa [s3_Z hm hs (hp y).1.1, hs.1] at h
 have eq : ∀ l o : F, ∃ ω : ℂ, ‖ω‖ = 1 ∧ (l = 1 → ω = 1) ∧ (o = 1 → ω = 1) ∧ Uf l * Uf o = d w (ω •
  u l.1 o.1) * Uf (l * o) := fun l o => by
  by_cases h1 : l = 1
  · subst h1; exact ⟨1, norm_one, fun _ => rfl, fun _ => rfl, by rw [L2, K1, (am 1
     o.1).2.1 rfl, s3_8 hm, Jn, Jn, L, ei]⟩
  · by_cases h2 : o = 1
    · subst h2; exact ⟨1, norm_one, fun h => absurd h h1, fun _ => rfl, by rw [L2, K1,
       (am l.1 1).2.2.1 rfl, s3_8 hm, Jn, Jo, L, dX]⟩
    · let Z0 := d w (star (u l.1 o.1)) * Uf l * Uf o
      have Q : Z0 ∈ G := hG.m (hG.m (dG _) (yB l).2) (yB o).2
      rcases s3_Zc hm hf hs g (l * o).1 (gM Q) (fun x => by
       simp only [Z0, Uf, w, Ja]; rw [s3_R hm hs g, ← Ja (cK v mk u g l.1 _), s3_R hm hs g, Ja (d _
        (β l.1
        _)), ← Ja (d _ _), ← s3_m hm, s3_l (am l.1 o.1).1 ((am l.1 o.1).2.2.2 x), s3_m hm, ←
        Sg.coe_mul, Ja])
       with ⟨Cz, d8, dT⟩
      have N : p y * Cz = Cz := s3_Zi hm hf.1 hs (by simpa only [Jn] using s3_p (hp y).1.1 d8) d8
       (by
       rw [← s3_9 hm _ (hp y).1.1, ← dT]; dsimp only [Z0]
       rw [← Ja P, ← Ja P, d0, Ja (d w _), ei])
      have U : Cz * p y = Cz := s3_Zi hm hf.1 hs (by simpa only [Jo] using s3_p d8 (hp y).1.1) d8
       (by rw [← s3_Zr hm _ (hp y).1.1, ← dT]; dsimp only [Z0]; rw [Ja, dX])
      have eM := Kl (l * o).1 ▸ s3_p d8 (s3_q (yB (l * o)).1)
      rcases pm y (Cz * star (Yf (l * o))) ⟨eM, by
       rw [s3_Z hm hs eM, ← s3_y hm hs d8 (yB _).1, ← dT]; exact hG.m Q (hG.t (yB _).2)⟩
       with ⟨ω, eL⟩
      rw [← Ja, N, Ja, ← (hp y).2.2.1, ← Jm, yL] at eL
      have dY : Cz = ω • Yf (l * o) := by
       rw [← U, ← yV (l * o), ← Ja, eL, Jh, (hp y).2.2.1, yL]
      have eR : Z0 * star Z0 = P := by
       simp only [Z0, Jm, ← s3_dt hm, K0, Ja]
       rw [← Ja (Uf o), H, ← Ja (Uf l) P, dX, ← Ja (Uf l), H, d0, ← Ja, ← s3_m hm, (am l.1 o.1).1.2,
        s3_8 hm, Jn]
      have hω : (ω * cj ω) • p y = (1 : ℂ) • p y := s3_j hm hf.1 (by
       rw [K1]; change sm _ = P
       rw [← eR, dT, s3_y hm hs d8 d8, dY, Kb, Kc, yU, Jt])
      have hr : ‖ω‖ ^ 2 = 1 := Kp ω ▸ ofReal_injective (((Kq ω).symm.trans (J5 ℂ (hp y).2.2.2
       hω)).trans Lv.symm)
      refine ⟨ω, (sq_eq_one_iff.mp hr).resolve_right fun h => not_le_of_gt (neg_one_lt_zero : (-1 :
       ℝ) < 0) (h ▸ Ko ω), fun h => absurd h h1, fun h => absurd h h2, ?_⟩
      have hc := Je (d w (u l.1 o.1) * ·) dT
      rw [dY, s3_Zs hm u g, s3_zR hm, ← s3_zL hm, ← s3_dz hm] at hc
      simpa only [Z0, ← Ja, ← s3_m hm, (am l.1 o.1).1.1, s3_8 hm, Jn] using hc
 choose ω dC D e9 db using eq; let uF l o := ω l o • u l.1 o.1
 have ⟨i0, i1⟩ : ∃ i, p y i i ≠ 0 := by_contra fun h => by
  have em := (aT (hp y).2.2.2).1
  rw [(hp y).2.2.1, (hp y).2.1, show Mx.trace (p y) = 0 from Jd fun i _ => not_not.mp fun hi => h
   ⟨i, hi⟩, zero_re] at em
  exact lt_irrefl (0 : ℝ) em
 have e3 : ∀ l o r : F, β l.1 (uF o r) * uF l (o * r) = uF l o * uF (l * o) r := fun l o r => by
  have ew : d w (uF l o * uF (l * o) r) * Uf (l * o * r) = d w (β l.1 (uF o r) * uF l (o * r)) * Uf
   (l * o * r) := by
   rw [s3_m hm, Ja, ← db (l * o) r, ← Ja, ← db l o, Ja, db o r, ← Ja, s3_R hm hs g, Ja, db l (o *
    r), ← Ja, ← s3_m hm, Ja l o r]
  have ea := Je (fun T => (p y i0 i0)⁻¹ • E (T * star (Uf (l * o * r))) i0 i0) ew
  simp only [Ja, H, cx hm, P, hm.c, Ji, Jo, Jp, O1 i1, K1] at ea
  exact (w i0).injective (hm.i ea.symm)
 have eC := s3_cn hm n1 fa hs hG gM dG ed ec c0 e hp ps pm vB vL v1 v2 fM
 let W := Ok F; let cs := Fin (card F); let gr := W.symm.group
 let e2 : Fin m × cs × Fin k ≃ Fin n := (Equiv.prodCongr (.refl _) (Equiv.prodCongr W.symm (.refl
  _))).trans
  e
 exact ⟨m, k, cs, gr, inferInstance, fun a => β (W.symm a).1, fun a b => uF (W.symm a) (W.symm
  b), fun s => β (kv s), fun t => β (qt t), e2, ⟨fun _ => J _, fun x => (Je (fun t : F => β t.1 x)
  (W.symm_apply_apply 1)).trans (Je (fun f : s3_E S => f x) hs.1),
   fun a ha => hs.2.1 _ fun h => ha ((W.apply_symm_apply a).symm.trans (Je W (Jf h))), fun a b =>
    have z1 := s3_z1 (dC (W.symm a) (W.symm b)); have u1 := (am (W.symm a).1 (W.symm b).1).1
    ⟨by rw [Kb, Kc, ← Jt, z1, K1, u1.1], by rw [Kb, Kc, Jq, ← Jt, z1, K1, u1.2]⟩,
   fun a => ⟨by
    change uF (W.symm (W 1)) _ = 1; dsimp only [uF]
    rw [W.symm_apply_apply, D 1 _ rfl, K1, L2, (am _ _).2.1 rfl],
    by
     change uF _ (W.symm (W 1)) = 1; dsimp only [uF]
     rw [W.symm_apply_apply, e9 _ 1 rfl, K1, L2, (am _ _).2.2.1 rfl]⟩,
   fun a b x => by
    let r := W.symm a; let q := W.symm b
    change β r.1 (β q.1 x) = (ω r q • u r.1 q.1) * β (W.symm (W (r * q))).1 x * star (ω r q • u
     r.1 q.1)
    rw [W.symm_apply_apply, Kb, Jh, Kc, ← Jt, s3_z1 (dC r q), K1, Sg.coe_mul]; exact (am r.1
     q.1).2.2.2 x,
   fun a b c => by
    change β _ _ * uF _ (W.symm (W _)) = uF _ _ * uF (W.symm (W _)) _
    rw [W.symm_apply_apply, W.symm_apply_apply]; exact e3 _ _ _⟩,
  fun _ => J _, fun _ => J _, by rwa [Li],
  fun s a t => ep (e2 (s, a, t)) (kv s) (W.symm a).1 (qt t) (he' s (W.symm a) t)⟩
end
private lemma s3_mr {n : ℕ} (A : SSa (Mat n)) : ((∃ C, C ∉ A) → finrank ℂ A < n ^ 2) ∧ (¬ 1 <
 finrank ℂ A → (1 : Mat n) ≠ 0 → ∀ C ∈ A, ∃ z : ℂ, z • (1 : Mat n) = C) :=
 let A0 : Submodule ℂ (Mat n) := Subalgebra.toSubmodule A.toSubalgebra
 ⟨fun ⟨C, c⟩ => ((Module.finrank_matrix ℂ ℂ (Fin n) (Fin n)).trans ((Je (· * _) (congrArg₂ (· * ·)
   (Li n) (Li n))).trans
    ((Je (n * n * ·) (L0 ℂ)).trans ((Jo _).trans (sq n).symm)))) ▸
   Submodule.finrank_lt (s := A0) fun e => c ((SetLike.ext_iff.mp e C).mpr trivial),
  fun j o0 x y =>
   let f : ℂ →ₗ[ℂ] A0 :=
    { toFun := fun z => ⟨z • 1, A0.smul_mem z A.one_mem⟩
      map_add' := fun a b => Jf (N3 a b 1), map_smul' := fun a b => Jf (Jp a b 1).symm }
   have hrf : finrank ℂ (LinearMap.range f) = 1 := (LinearMap.finrank_range_of_inj fun _ _ h => J5 ℂ
    o0 (Je Subtype.val h)).trans
     (Module.finrank_self ℂ)
   have w : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (hrf.trans (L8 (Nat.le_of_not_lt
    j) (hrf ▸ Submodule.finrank_le _)).symm)
   ((w.symm ▸ Submodule.mem_top : (⟨x, y⟩ : A0) ∈ LinearMap.range f)).imp fun _ h => Je Subtype.val
    h⟩
section
variable {H : Type u} [NACG H] [InnerProductSpace ℂ H] [CSp H]
private lemma s3_mQ (Q : VNA H) (n : ℕ) :
 bB (Subtype.val : Q.toStarSubalgebra → Op H) {X | X ∈ mV Q n}
  mE matOfBlocks dE (sM H n) :=
 ⟨Subtype.val_injective, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun
  h => af h, ag, ah, aF, bR, bm, b5, b7, fun s f => bS s f, ac, ai, (mV Q n).mul_mem', (mV Q
  n).star_mem', ap Q n, fun h => (ad Q n _).mpr fun i j => (h i j).elim fun x e => (ag (H := H) _ i
  j).symm ▸ e ▸ x.2, fun h i j => ⟨⟨_, (ad Q n _).mp h i j⟩, rfl⟩⟩
private lemma s3_i {Q : VNA H} {a b : VAt Q} : s3_c a b ↔ SOC a b := ⟨fun h => h.elim fun u h =>
 ⟨u.1, u.2, (s3_v.mp h.1).1, (s3_v.mp h.1).2, fun x => Je Subtype.val (h.2 x)⟩, fun h => h.elim fun
 u h => ⟨⟨u, h.1⟩, s3_v.mpr ⟨h.2.1, h.2.2.1⟩, fun x => Jf (h.2.2.2 x)⟩⟩
private lemma s3_a {Q : VNA H} (q : IsFactor Q) : s3_L Q.toStarSubalgebra :=
 let _ : Nontrivial H := q.1
 ⟨fun e => Nb (Je Subtype.val e), fun h _ _ e => J5 ℂ (fun z => h (Jf z)) (Je Subtype.val e), fun z
  w => (q.2 z.1 z.2 (Jg.mpr fun x y => Je Subtype.val (w ⟨x, y⟩))).imp fun _ h => Jf h⟩
private lemma s3_b {Q : VNA H} (q : IsFactor Q) : s3_5 Q.toStarSubalgebra := ⟨s3_a q, fun p z w =>
 Jf (bx q (fun h => p (s3_i.mpr h)) z.2 fun x => Je Subtype.val (w x))⟩
private lemma s3_h {Q : VNA H} (τ : Op H → ℂ) {n : ℕ} (α : Fin n → VAt Q) : s3_H (fun x :
 Q.toStarSubalgebra => τ x.1) α ↔ HasLiftableDoubleProduct τ α := ⟨fun h => h.elim fun m h => h.elim
 fun d h => h.elim fun F h => h.elim fun a h => h.elim fun b h => h.elim fun φ h => h.elim fun u h
 => h.elim fun κ h => h.elim fun r h => h.elim fun e h =>
  have c := h.1; have p := c.2.2.2; have q := h.2
  ⟨m, d, F, a, b, φ, u, κ, r, e, ⟨c.1, c.2.1, fun f g k => c.2.2.1 f g (s3_i.mpr k), fun x y =>
   s3_v.mp (p.1 x y), p.2.1, fun x y z => Je Subtype.val (p.2.2.1 x y z), fun x y z => Je
   Subtype.val (p.2.2.2 x y z)⟩, q.1, q.2.1, q.2.2.1, fun s f t => s3_i.mp (q.2.2.2 s f t)⟩, fun h
   => h.elim fun m h => h.elim fun d h => h.elim fun F h => h.elim fun a h => h.elim fun b h =>
   h.elim fun φ h => h.elim fun u h => h.elim fun κ h => h.elim fun r h => h.elim fun e h =>
  have c := h.1; have p := c.2.2.2; have q := h.2
  ⟨m, d, F, a, b, φ, u, κ, r, e, ⟨c.1, c.2.1, fun f g k => c.2.2.1 f g (s3_i.mp k), fun x y =>
   s3_v.mpr (p.1 x y), p.2.1, fun x y z => Jf (p.2.2.1 x y z), fun x y z => Jf (p.2.2.2 x y z)⟩,
   q.1, q.2.1, q.2.2.1, fun s f t => s3_i.mpr (q.2.2.2 s f t)⟩⟩
private lemma s3_d {E : Type u} [NACG E] [IPS E] [CSp E] {U : Op E} (w : s3_u U) {G M : VNA E} (hU :
 U ∈ M) (K : G < M) (f : IsFactor G) : dr U G ≤ M ∧ dr U G < M ∧ IsFactor (dr U G) :=
 have m : dr U G ≤ M := aU fun _ ⟨_, x, e⟩ => e ▸ K5 (K5 hU (K.le x)) (K8 hU)
 ⟨m, L9 m fun e => (Set.not_subset.mp K.not_ge).elim fun X ⟨x, p⟩ => p (s3_k w.2 X ▸ (cZ w.1 w.2 G
  _).mp (e.symm ▸ K5 (K5 hU x) (K8 hU))), cN w.1 w.2 f⟩
private lemma s3_e {E : Type u} [NACG E] [IPS E] [CSp E] {A B : VNA E} (h : A ≤ B) (p : ¬
 FiniteDimensional ℂ A.toStarSubalgebra) : ¬ FiniteDimensional ℂ B.toStarSubalgebra := fun _ =>
 have l : toSubmodule A.toSubalgebra ≤ toSubmodule B.toSubalgebra := h
 p (Module.Finite.of_injective (Submodule.inclusion l) (Submodule.inclusion_injective l))
private lemma s3_dl {Q : VNA H} (D : STD Q) {n : ℕ} (p : 1 ≤ n) {a b : Fin n → VAt Q} (hβ : ∀ i, TPA
 D.trace (b i)) {U : Op (MH H n)} (u : U ∈ mV Q n) (c : s3_u U) (w : ∀ x, U * dE a x * star U = dE
 b x) {G : VNA (MH H n)} (h1 : dS Q a < G) (h2 : G < mV Q n) (f : IsFactor G) : dS Q b ≤ dr U G ∧ dS
 Q b < dr U G ∧ dr U G ≤ mV Q n ∧ dr U G < mV Q n ∧ IsFactor (dr U G) :=
 have hl : dS Q b ≤ dr U G := bu Q b ▸ aU fun _ ⟨x, e⟩ => e ▸ (w x).symm ▸ (cZ c.1 c.2 G _).mpr
  ((s3_k c.2 _).symm ▸ h1.le (a3 a x))
 have k := s3_d c u h2 f
 ⟨hl, L9 hl fun e => (Set.not_subset.mp h1.not_ge).elim fun X ⟨hX, nX⟩ => ((a1 D p b hβ _).mp
  (e.symm ▸ (aJ _ ⟨X, hX, rfl⟩ : U * X * star U ∈ dr U G))).elim fun x y => nX (Set.mem_of_eq_of_mem
  ((s3_k c.2 X).symm.trans ((Je (fun L => star U * L * U) (y.trans (w x).symm)).trans (s3_k c.2
  _))) (a3 a x)), k.1, k.2.1, k.2.2⟩
private lemma bK {Q : VNA H} (D : STD Q) (hQ : IsII1Factor Q D.trace) {n : ℕ} (p : 2 ≤ n) (α : Fin n
 → VAt Q) (hα : ∀ i, TPA D.trace (α i)) (T : HasLiftableDoubleProduct D.trace α) : ∃ P : Ico (0 : ℝ)
 pi → VNA (MH H n), Injective P ∧
  ∀ t, dS Q α < P t ∧ P t < mV Q n ∧ IsII1Factor (P t) (mT n D.trace) :=
 have n1 := Nat.one_le_of_lt p
 (s3_bA (s3_mQ Q n) (s3_b hQ.1) p α ((s3_h D.trace α).mpr T) (fun R : {R : VNA (MH H n) // R ≤
  mV Q n} => {Y | Y ∈ R.1}) fun m k F _ _ _ u c e N w j wM r h0 h1 J V bi A C =>
   let W := dn (Subtype.val : Q.toStarSubalgebra → Op H) matOfBlocks u c e
   let R := vnaGenerate (Set.range (dE w) ∪ {Y | ∃ f a b, Y = W f a b})
   have rM : R ≤ mV Q n := aU fun _ y => y.elim (fun ⟨x, ex⟩ => ex ▸ aH w x) fun ⟨f, a, b, ex⟩ => ex
    ▸ wM f a b
   have dR : dS Q w ≤ R := bu Q w ▸ aU fun _ y => aJ _ (Or.inl y)
   have wR f a b : W f a b ∈ R := aJ _ (Or.inr ⟨f, a, b, rfl⟩)
   ⟨⟨R, rM⟩, fun x => dR (a3 w x), wR, dd D hQ n1 m k F u c e N w j W (fun _ _ _ => rfl) wM _ rfl
    R rfl dR rM wR _ (fun q => ⟨q, rfl⟩) (fun _ h => h) r h0 h1 J V bi A C⟩).elim
  fun R h => h.elim fun w h => h.elim fun U h =>
  have h1 := h.2.2; have h2 := h1.2.2
  have l1 : dS Q w < R.1 := L9 (bu Q w ▸ aU fun _ ⟨x, e⟩ => e ▸ h.2.1 x) fun e => h1.1.elim fun _ O
   => ((a1 D n1 w h.1 _).mp (e ▸ O.1)).elim O.2
  have l2 : R.1 < mV Q n := L9 R.2 fun e => h1.2.1.elim fun _ O => O.2 (e.symm ▸ O.1)
  have l := diagonalSubfactor_basic D hQ n1 α hα
  have rF : IsFactor R.1 := ⟨l.2.2.1.1.1, fun Z z L => h2.1 Z z (Jg.mp L)⟩
  ⟨fun b => dr (U b.1) R.1, fun a o B => h2.2.2 a o fun X hX => (cZ (h2.2.1 o.1).2.1.1 (h2.2.1
   o.1).2.1.2 R.1 _).mp
    (by
    have y : U a.1 * X * star (U a.1) ∈ dr (U a.1) R.1 := aJ _ ⟨X, hX, rfl⟩
    change dr (U a.1) R.1 = _ at B; rwa [B] at y),
   fun b =>
    have u := h2.2.1 b.1; have k := s3_dl D n1 hα u.1 u.2.1 u.2.2 l1 l2 rF
    ⟨k.2.1, k.2.2.2.1, de D hQ n1 _ k.2.2.1 (s3_e k.1 l.2.1.2.1) k.2.2.2.2⟩⟩
private lemma bW {Q : VNA H} (D : STD Q) (q : IsII1Factor Q D.trace) {n : ℕ} (p : 2 ≤ n) (a : Fin n
 → VAt Q) (hα : ∀ i, TPA D.trace (a i)) (P : VNA (MH H n)) (eb : dS Q a < P) (ec : P < mV Q n) (ed :
 IsFactor P) : HasLiftableDoubleProduct D.trace a :=
 have n1 := Nat.one_le_of_lt p; have m := s3_mQ Q n
 (s3_Q (fun x : Q.toStarSubalgebra => D.trace x.1) a hα).elim fun _ h => h.elim fun b h => h.elim
  fun _ h => h.elim fun _ h => h.elim fun g h =>
   let _ := b
   (s3_dU m (h.2.2.1)).elim fun V v =>
    have k := s3_dl D n1 (fun i => h.1 (g i)) v.1 v.2.1 v.2.2 eb ec ed
    (Set.not_subset.mp k.2.1.not_ge).elim fun j h1 => (Set.not_subset.mp k.2.2.2.1.not_ge).elim fun
     l h2 => (bD D n1 (dr V P) k.2.2.1).elim fun r hE => (s3_h D.trace a).mp (s3_X m (s3_b q.1) n1
     a h.1 h.2.1 g h.2.2.2 ⟨(dr V P).one_mem', (dr V P).zero_mem', (dr V P).mul_mem', (dr V
     P).add_mem', (dr V P).star_mem', fun c {_} h => (dr V P).toSubalgebra.smul_mem h c⟩ k.2.2.1
     (fun x => k.1 (a3 _ x)) ⟨j, h1.1, fun x y => h1.2 (y ▸ a3 _ x)⟩ ⟨l, h2.1, h2.2⟩ (fun Z z t
     => k.2.2.2.2.2 Z z (Jg.mpr t)) r hE.1.1 hE.1.2.1 hE.2.1 hE.2.2)
end
/-- **General Diagonal Maximality and Universal Two-or-Continuum Dichotomy**: for any standard
type `II₁` factor `(Q, D)`, `n ≥ 2`, and trace-preserving automorphisms `α : Fin n → Aut(Q, τ)`,
the Popa diagonal subfactor `N(Q. -/
theorem general_diagonal_dichotomy {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : VonNeumannAlgebra H} (D : StandardTracialData Q)
    (hQ : IsII1Factor Q D.trace) {n : ℕ} (hn : 2 ≤ n)
    (α : Fin n → VNAAut Q) (hα : ∀ i, IsTracePreservingAut D.trace (α i)) :
    let N := diagonalSubfactor Q α
    let M := matrixVNA Q n
    let τ := matrixTrace n D.trace
    (IsMaximalSubfactor N M ↔ ¬ HasLiftableDoubleProduct D.trace α) ∧
    (IsMaximalSubfactor N M ∨ ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra (MatrixHilbert H n),
        Injective Pfam ∧
        ∀ θ, N < Pfam θ ∧ Pfam θ < M ∧ IsII1Factor (Pfam θ) τ) := by
 have j : 1 ≤ n := Nat.one_le_of_lt hn
 have f : dS Q α < mV Q n := L9 (diagonalSubfactor_basic D hQ j α hα).1 fun m => by
  have : Nontrivial H := hQ.1.1
  let c : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩; let b : Fin n := ⟨1, hn⟩
  rcases (a1 D j α hα _).mp (m.symm ▸ ap Q n (single c b 1)) with ⟨x, w⟩
  have t := Je (fun T => mE T c b) w
  rw [ai, Jw, if_pos ⟨rfl, rfl⟩, K1, ac, if_neg (Fin.ne_of_val_ne Nat.zero_ne_one)] at t; exact Nb t
 have g : IsMaximalSubfactor (dS Q α) (mV Q n) ↔ ¬ HasLiftableDoubleProduct D.trace α := ⟨fun hmax a
  => by
    rcases bK D hQ hn α hα a with ⟨Pf, _, z⟩; rcases z ⟨0, le_rfl, Real.pi_pos⟩ with ⟨r, s, y⟩
    exact (hmax.2 _ r.le s.le y.1).elim (fun e => r.ne e.symm) s.ne,
   fun l => ⟨f, fun P o q p => by
    by_cases e1 : P = dS Q α
    · exact Or.inl e1
    · exact Or.inr (by_contra fun e2 => l (bW D hQ hn α hα P (L9 o (O6 e1)) (L9 q e2) p))⟩⟩
 refine ⟨g, ?_⟩; by_cases a : HasLiftableDoubleProduct D.trace α
 exacts [Or.inr (bK D hQ hn α hα a), Or.inl (g.mpr a)]
private lemma cF {H : Type u} [NACG H] [IPS H] [CSp H] {G : Type v} [Group G] {Q : VNA H} {y : Op H
 → ℂ} (act : G → VAt Q) (f : IOA y act) {n : ℕ} {g : Fin n → G} (w : HasDoubleProductFactorization
 g) : HasLiftableDoubleProduct y (fun i => act (g i)) := (s3_h y _).mp (s3_F (S :=
 Q.toStarSubalgebra) (τ := fun x => y x.1) act f.1 f.2.1 (fun a x => f.2.2.1 a x) (fun a b h =>
 f.2.2.2 a b (s3_i.mp h)) w)
/-- **Bi-Indecomposability Maximality Theorem**: for any group `G`, standard type `II₁` factor
`(Q, D)`, strictly outer action `act : G → Aut(Q, τ)`, `n ≥ 2`, and `g : Fin n → G`, the Popa
diagonal subfactor `N(Q; act ∘ g) ⊆ M_n(Q)` is maximal if and only if `g` is bi-indecomposable. -/
theorem diagonal_isMaximal_iff_biIndecomposable {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : Type v} [Group G]
    {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
    (act : G → VNAAut Q) (hout : IsOuterAction D.trace act)
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    IsMaximalSubfactor (diagonalSubfactor Q (fun i => act (g i))) (matrixVNA Q n) ↔
      IsBiIndecomposable g :=
 let h := general_diagonal_dichotomy D hQ hn (fun i => act (g i)) fun _ => hout.2.2.1 _
 ⟨fun m d => h.1.mp m (cF act hout d), fun b => ⟨h.2.elim (fun m => m.1) fun ⟨_, _, f⟩ => (f ⟨0,
  le_rfl, Real.pi_pos⟩).1.trans
    (f ⟨0, le_rfl, Real.pi_pos⟩).2.1, fun P h1 h2 hF =>
   let _ : DecidableEq G := Classical.typeDecidableEq G
   have hn1 := Nat.one_le_of_lt hn; have gc := diagonal_galois_correspondence D hQ act hout hn1 g
   let A := gradedOfIntermed P; have gp := gc.1 P h1 h2; have rk := s3_mr A
   if hr : 1 < finrank ℂ A then Or.inr (by_contra fun ne => (graded_factor_structure hn1 g A
    ((gc.2.2.2 A gp.1).2.2.mp (gp.2.symm ▸ hF))).elim fun _ h =>
     h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
     h.elim fun _ h => h.elim fun _ h => b (h.2.2.2.2.2.2 ⟨hr, rk.1 (by_contra fun al => ne
      (gp.2.symm.trans ((Je (intermedOfGraded Q act g) (SetLike.ext fun C => ⟨fun _ => ap Q n C,
       fun _ => not_not.mp fun z => al ⟨C, z⟩⟩)).trans
       (gc.1 _ (diagonalSubfactor_basic D hQ hn1 _ fun i => hout.2.2.1 (g i)).1 le_rfl).2)))⟩))
   else Or.inl (L8 (gp.2 ▸ (Ll _).trans_le (aU fun _ hx => hx.elim (fun ⟨x, e⟩ => e ▸ a3 _ x) fun
    ⟨C, hC, e⟩ => (rk.2 hr (fun e : (1 : Mat n) = 0 => Nb (by
     let i : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
     have q := congrFun (congrFun e i) i; rwa [Jx, if_pos rfl] at q)) C hC).elim fun z hz => e ▸ hz
      ▸
      ((scalarMat_smul (H := H) z (1 : Mat n)).trans (Je (z • ·) (sM1 (H := H) (n := n)))).symm ▸
       (dS Q _).toSubalgebra.smul_mem (K3 _)
     z)) h1)⟩⟩
/-- **Sharp Two-or-Continuum Dichotomy for Group-Action Diagonal Subfactors**: for every group
`G`, standard `II₁` factor `(Q, D)`, strictly outer action `act : G → Aut(Q, τ)`, `n ≥ 2`, and `g
: Fin n → G`, either `N(Q; act ∘ g) ⊆ M_n(Q)` is maximal (when `IsBiIndecomposable g`) or there
is an injective `[0, π)`-continuum of proper intermediate type `II₁` subfactors. -/
theorem diagonal_intermediate_two_or_continuum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {G : Type v} [Group G]
    {Q : VonNeumannAlgebra H} (D : StandardTracialData Q) (hQ : IsII1Factor Q D.trace)
    (act : G → VNAAut Q) (hout : IsOuterAction D.trace act)
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) :
    IsMaximalSubfactor (diagonalSubfactor Q (fun i => act (g i))) (matrixVNA Q n) ∨
      ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra (MatrixHilbert H n),
        Injective Pfam ∧
        ∀ θ, diagonalSubfactor Q (fun i => act (g i)) < Pfam θ ∧
          Pfam θ < matrixVNA Q n ∧ IsII1Factor (Pfam θ) (matrixTrace n D.trace) :=
  (general_diagonal_dichotomy D hQ hn (fun i => act (g i)) (fun i => hout.2.2.1 (g i))).2
section
variable {S : Type} [Semiring S] [StarRing S] [Algebra ℂ S]
private lemma s3_cs (X : s3_L S) {m k : ℕ} (k1 : 1 ≤ k) (km : k < m) (β : s3_E S) (t : S) (u0 :
 s3_u t) (b0 : ∀ a b, (β ^ a) (t ^ b) = exp (2 * pi * I / m) ^ (a * b) • t ^ b) (p0 : ∀ l x, (β ^
 (l * m)) x = t ^ l * x * star (t ^ l)) {F : Type} [Group F] {A : F → s3_E S} {u' : F → F → S} {τ
 : S → ℂ} (L : s3_C τ F A u') {f : F} (T : s3_c (β ^ k) (A f)) : False := T.elim fun w ⟨j, y⟩
 =>
 have c' := L.2.2.2; let C := Nat.gcd k m; have K := Nat.gcd_pos_of_pos_left m k1
 let q := m / C; let l := k / C; have R := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
 have H := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
 have d1 : Nat.Coprime l q := (Nat.gcd_div (Nat.gcd_dvd_left k m) (Nat.gcd_dvd_right k m)).trans
  (Nat.div_self K)
 have d0 : q * k = l * m := (Je (q * ·) H.symm).trans ((Ja q C l).symm.trans ((Je (· * l) ((Jq q
  C).trans R)).trans (Jq m l)))
 let W : ℕ → S := Nat.rec 1 fun r p => w * (β ^ k) p
 have uW : ∀ r, s3_u (W r) := Nat.rec s3_I fun r ih => s3_U j (s3_f _ ih)
 have dz : ∀ r x, ((A f) ^ r) x = W r * ((β ^ (r * k)) x) * star (W r) := Nat.rec (fun x => by
   change x = 1 * (β ^ (0 * k)) x * star 1; rw [Jr]; exact (s3_c1 x).symm) fun r ih x => by
   change ((A f) ^ (r + 1)) x = (w * (β ^ k) (W r)) * ((β ^ ((r + 1) * k)) x) * _
   rw [Nr, mul_apply, ih, y, s3_Y, s3_2, add_one_mul, add_comm _ k, Nt]; rfl
 let ζ := exp (2 * pi * I / m); let V := W q * t ^ l; have vU : s3_u V := s3_U (uW q) (s3_P u0 l)
 have Y : ∀ x, ((A f) ^ q) x = V * x * star V := fun x => by
  rw [dz q, d0, p0 l, s3_2]
 have dI : A f V = ζ ^ (k * l) • V := by
  have h : ∀ r, w * (β ^ k) (W r) = ((A f) ^ r) w * W r := Nat.rec (by
    change w * (β ^ k) 1 = w * 1; rw [s3_1]) fun r ih => (s3_r j (y _)).trans
    ((Je (fun z => A f z * w) ih).trans (by rw [map_mul, Ja, ← s3_r j (y (W r)), Nr, mul_apply]))
  rw [y V, map_mul, b0 k l, ← Ja w, h q, Y w, Ji, Jh]
  exact Je (ζ ^ (k * l) • ·) (by
   rw [Ja (V * w * star V)]; change V * w * star V * V * star w = V
   rw [Ja (V * w), vU.2, Jo, Ja, j.1, Jo])
 let U : ℕ → S := Nat.rec 1 fun r p => p * u' (f ^ r) f
 have O : ∀ r, s3_u (U r) := Nat.rec s3_I fun r ih => s3_U ih (c'.1 _ _)
 have Z : ∀ r x, ((A f) ^ r) x = U r * A (f ^ r) x * star (U r) := Nat.rec (fun x => by
   change x = 1 * A (f ^ 0) x * star 1; rw [Ns, L.2.1]; exact (s3_c1 x).symm) fun r ih x => by
   change ((A f) ^ r) (A f x) = (U r * u' (f ^ r) f) * _ * _; rw [ih, c'.2.2.1, s3_2, Nq]
 have d7 : f ^ q = 1 := by_contra fun ne => L.2.2.1 _ ne ⟨star (U q) * V, s3_U (s3_S (O q)) vU, fun
  x => by
  change A (f ^ q) x = _ * x * _; rw [← s3_2, K0 (U q), ← Y, Z]; exact (s3_k (O q).2 _).symm⟩
 have B : ∀ r, A f (U r) * u' f (f ^ r) = U (r + 1) := Nat.rec (by
   change A f 1 * u' f (f ^ 0) = 1 * u' (f ^ 0) f; rw [Ns, s3_1, (c'.2.1 f).2, (c'.2.1 f).1]) fun r
    ih => by
    change A f (U r * _) * _ = U (r + 1) * _; rw [map_mul, Ja, Nq f r, c'.2.2.2, ← Nr, ← Ja, ih, Nq]
 have N : A f (U q) = U q := by
  have h := B q; change _ = U q * _ at h; rwa [d7, (c'.2.1 f).2, (c'.2.1 f).1, Jo, Jo] at h
 (s3_it X (O q) s3_O (f := fun x => ((A f) ^ q) x) (fun x => s3_r vU (Y x)) fun x => (Z q x).trans
  (by rw [d7, L.2.1]; rfl)).elim fun c L =>
  have an : ζ ^ (k * l) = 1 := X.2.1 (s3_n X.1 vU.1) ((dI.symm.trans (by rw [L, Kx, N])).trans (K1
   V).symm)
  (by
   rw [← Ox] at an; rcases exp_eq_one_iff.mp an with ⟨z, hz⟩
   have h1 := Je (· * (m : ℂ)) hz; rw [Ja ((k * l : ℕ) : ℂ), div_mul_cancel₀ _ (Og.mpr
    (Nat.zero_lt_of_lt km).ne')] at h1
   refine Int.natCast_dvd_natCast.mp ⟨z, (Int.cast_injective (α := ℂ)) ?_⟩
   rw [Int.cast_natCast]; refine mul_right_cancel₀ (O4 (O4 two_ne_zero (Ov.mpr Oz)) I_ne_zero) ?_
   rw [h1, Int.cast_mul, Int.cast_natCast, Jq (m : ℂ), mul_right_comm] : m ∣ k * l).elim fun r J =>
   have q1 : q = 1 := Nat.dvd_one.mp ((d1.mul_left d1).gcd_eq_one ▸ Nat.dvd_gcd ⟨r,
    Nat.eq_of_mul_eq_mul_left K (((Ja C l l).symm.trans (Je (· * l) H)).trans
     (J.trans ((Je (· * r) R.symm).trans (Ja C q r))))⟩ (dvd_refl q))
   ((Nat.le_of_dvd k1 (Nat.gcd_dvd_left k m)).trans_lt km).ne ((q1 ▸ Jo C).symm.trans R)
private lemma s3_cc (U : s3_L S) {τ : S → ℂ} {m : ℕ} (h : 2 ≤ m) (β : s3_E S) (C : S) (u0 : s3_u
 C) (b0 : ∀ a b : ℕ, (β ^ a) (C ^ b) = exp (2 * pi * I / (m : ℂ)) ^ (a * b) • C ^ b) (p0 : ∀ l :
 ℕ, ∀ x, (β ^ (l * m)) x = C ^ l * x * star (C ^ l)) {m' d : ℕ} {F : Type} [Group F] [Ft F] {φ : F
 → s3_E S} {u : F → F → S} {κ : Fin m' → s3_E S} {y : Fin d → s3_E S} (e : Fin m' × F × Fin d ≃ Fin
 m) (T : s3_C τ F φ u) (O : ∀ s f t, s3_c (β ^ (e (s, f, t)).1) ((y t).trans ((φ f).trans (κ
  s)))) : card F = 1 := by_contra fun en =>
 (s3_N (Nat.succ_le_of_lt (L9 Oh (O6 en)))).elim fun f X =>
  have N := s3_3 e (Nat.zero_lt_of_lt h); let r0 : Fin m' := ⟨0, N.2.1⟩
  let t0 : Fin d := ⟨0, N.2.2⟩; let B := e (r0, 1, t0); let M := e (r0, f, t0); let j := κ r0
  have d4 := T.2.1; have L := T.2.2.1; have c' := T.2.2.2
  let A (g : F) : s3_E S := j.symm.trans ((φ g).trans j)
  have P : ∀ g, g ≠ 1 → ¬ s3_z (A g) := fun g w ⟨v, V, fv⟩ => L g w ⟨j.symm v, s3_f _ V, fun x =>
   by
   have q := Je j.symm (fv (j x))
   rw [J3, J3, j.symm_apply_apply, j.symm_apply_apply, s3_Y] at q
   exact q.trans (Je (j.symm v * · * _) (j.symm_apply_apply x))⟩
  have J : ∀ t : ℕ, s3_c (β ^ t) (β ^ (t % m)) := fun t => br ⟨C ^ (t / m), s3_P u0 _, fun x => (Je
   (fun s => (β ^ s) x) ((O5 t m).symm.trans (Je (· + _) (Jq m _)))).trans
    ((by rw [Nt]; rfl : _ = (β ^ (t / m * m)) ((β ^ (t % m)) x)).trans (p0 (t / m) _))⟩
  have em : s3_c ((y t0).trans j) (β ^ B.1) := br (bh (O r0 1 t0) (s3_W (b := (y t0).trans j) fun x
   => Je j (d4 (y t0 x)).symm))
  have mM : s3_c (β ^ M.1) (β ^ (M.1 + m)) := bh (J M.1) (Nat.add_mod_right M.1 m ▸ br (J (M.1 +
   m)))
  let k := (M.1 + m - B.1) % m
  have ab : s3_c (β ^ k) (A f) := br (bh (s3_W (a := A f) (b := ((y t0).trans j).symm.trans ((y
   t0).trans ((φ f).trans j)))
    fun x => Je (fun z => j (φ f z)) (J4 (y t0) (j.symm x)))
   (bh (bZ (br (O r0 f t0)) (cr em)) (bh (bZ mM (s3_W fun _ => rfl)) (bh
    (s3_W (a := (β ^ B.1).symm.trans (β ^ (M.1 + m))) (b := β ^ (M.1 + m - B.1)) fun x => by
     conv_rhs =>
      change (β ^ (M.1 + m)) ((β ^ B.1).symm x)
      rw [← Nat.sub_add_cancel (B.2.le.trans (Nat.le_add_left m _)), Nt, mul_apply, J4]) (J _)))))
  have q := Nat.one_le_iff_ne_zero.mpr fun h0 : k = 0 => P f X (ab.elim fun v V =>
    ⟨v, V.1, fun x => (V.2 x).trans (by rw [h0]; rfl)⟩)
  s3_cs U q (Nat.mod_lt _ (Nat.zero_lt_of_lt h)) β C u0 b0 p0 (τ := fun _ => 0) ⟨fun _ _ => rfl,
   fun x => (Je j (d4 (j.symm x))).trans (J4 j x), P, fun p o => s3_f j (c'.1 p
    o), fun g => ⟨(Je j (c'.2.1 g).1).trans (s3_1 j), (Je j (c'.2.1 g).2).trans (s3_1 j)⟩, fun p o x
    => (Je j ((Je (φ p) (j.symm_apply_apply _)).trans (c'.2.2.1 p o _))).trans
     (s3_Y j _ _),
    fun p o r => (map_mul j _ _).symm.trans ((Je (fun z => j (φ p z * _)) (j.symm_apply_apply
     _)).trans ((Je j (c'.2.2.2 p o r)).trans (map_mul j _ _)))⟩ ab
private lemma s3_K (w : s3_L S) {τ : S → ℂ} {m : ℕ} (hm : 2 ≤ m) (o : s3_E S) (c : S) (dT : ∀ x, τ
 (o x) = τ x) (U : s3_u c) (as : ∀ x, (o ^ m) x = c * x * star c) (J : o c = exp (2 * pi * I / (m :
 ℂ)) • c) (z : ∀ k, 1 ≤ k → k < m → ¬ s3_z (o ^ k)) : let α : Fin m → s3_E S := fun i
  => o ^ i.1;
 (∀ i x, τ (α i x) = τ x) ∧ (∀ i j, s3_c (α i) (α j) → i = j) ∧ (s3_H τ α ↔ ¬ Nat.Prime m) := by
 let ζ := exp (2 * pi * I / (m : ℂ))
 have B : ∀ k x, τ ((o ^ k) x) = τ x := Nat.rec (fun _ => rfl) fun k ih x => Nr o k ▸ (dT _).trans
  (ih x)
 have h1 : ∀ r : ℕ, (o ^ r) c = ζ ^ r • c := Nat.rec (K1 c).symm fun r ih => by rw [Nr, mul_apply,
  ih, Kx, J, Jp, ← Nq]
 have O : ∀ a b : ℕ, (o ^ a) (c ^ b) = ζ ^ (a * b) • c ^ b := fun a => Nat.rec (by
   change (o ^ a) (c ^ 0) = ζ ^ (a * 0) • c ^ 0; rw [Ns c, Js, Ns, s3_1, K1]) fun b ih
   => by rw [Nq, map_mul, ih, h1 a, Kc, ← Nt, ← Nat.mul_succ, ← Nq]
 have y : ∀ l x, (o ^ (l * m)) x = c ^ l * x * star (c ^ l) := Nat.rec (fun x => by
   change (o ^ (0 * m)) x = c ^ 0 * x * star (c ^ 0); rw [Jr, Ns, Ns]; exact (s3_c1 x).symm) fun l
    ih x => by rw [Nat.succ_mul, Nt, mul_apply, ih, as, s3_2, ← Nq]
 let α : Fin m → s3_E S := fun i => o ^ i.1
 have C : ∀ a b : Fin m, a.1 < b.1 → ¬ s3_c (α a) (α b) := fun a b hl ⟨v, W, fv⟩ => z (b.1 - a.1)
  (Nat.sub_pos_of_lt hl) ((Nat.sub_le b.1 a.1).trans_lt b.2)
   ⟨(o ^ a.1).symm v, s3_f _ W, fun x => by
    have h := Je (o ^ a.1).symm (fv x)
    have N : α b x = (o ^ a.1) ((o ^ (b.1 - a.1)) x) := by
     conv_lhs => dsimp only [α]; rw [← Nat.add_sub_of_le hl.le, Nt, mul_apply]
    rw [N] at h; dsimp only [α] at h
    rw [symm_apply_apply, map_mul, map_mul, symm_apply_apply, map_star] at h; exact h⟩
 refine ⟨fun i => B i.1, fun i j V => by_contra fun ne => (lt_or_gt_of_ne (Fin.val_ne_of_ne
  ne)).elim (fun h => C i j h V) fun h => C j i h (br V), fun ⟨m', d, F, H, dF, f, u, κ, γ, e,
  dI, _, _, d4, L⟩ => by
   let := H; let := dF
   have Z : m' * card F * d = m := by rw [Ja, ← Li m, ← Lg e, Lh, Lh, Li, Li]
   have c2 := s3_cc w hm o c U O y e dI L
   refine d4.elim (fun h2 => absurd (h2.trans_eq c2) (Nat.not_succ_le_self 1)) fun ⟨d1, hdm⟩ q => ?_
   rw [c2, Jo] at Z; rcases q.eq_one_or_self_of_dvd d ⟨m', Z.symm.trans (Jq m' d)⟩ with rfl | rfl
   exacts [lt_irrefl 1 d1, lt_irrefl d hdm],
  fun d6 => ?_⟩
 let d := Nat.minFac m; have T := Nat.minFac_dvd m
 have E := Nat.minFac_prime (Nat.ne_of_gt hm); have dp := E.pos
 have K : d * (m / d) = m := Nat.mul_div_cancel' T
 let ev : Fin (m / d) × PUnit × Fin d ≃ Fin m :=
  { toFun := fun p => ⟨d * p.1.1 + p.2.2.1, (Nat.add_lt_add_left p.2.2.2 _).trans_le
     (by rw [← Nat.mul_succ]; exact (Nat.mul_le_mul_left d p.1.2).trans_eq K)⟩
    invFun := fun i => ⟨⟨i.1 / d, (Nat.div_lt_iff_lt_mul dp).mpr (by rw [Jq, K]; exact i.2)⟩, 1,
     ⟨i.1 % d, Nat.mod_lt _ dp⟩⟩
    left_inv := fun ⟨r, u, t⟩ => Qb (Fin.ext (by
      dsimp only; rw [Nat.mul_add_div dp, Nat.div_eq_zero_iff.mpr (Or.inr t.2), Nl]))
     (Qb (Km _ u) (Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.2])))
    right_inv := fun i => Fin.ext (O5 i.1 d) }
 exact ⟨m / d, d, PUnit, inferInstance, inferInstance, fun _ => s3_O, fun _ _ => 1, fun r => o ^ (d
  * r.1), fun t => o ^ t.1, ev, ⟨fun _ _ => rfl, fun _ => rfl, fun a h => absurd (Km a 1) h, fun _ _
  => s3_I,
   fun _ => ⟨rfl, rfl⟩, fun _ _ x => by rw [N5, Jn, Jo]; rfl, fun _ _ _ => rfl⟩,
  fun _ => B _, fun _ => B _, Or.inr ⟨E.one_lt, L9 (Nat.le_of_dvd (Nat.zero_lt_of_lt hm) T) fun h =>
  d6 (h ▸ E)⟩, fun r _ t => s3_W fun x => by
   change (o ^ (d * r.1)) ((o ^ t.1) x) = _; rw [← mul_apply, ← Nt]; rfl⟩
end
private lemma s3_V {H : Type} [NACG H] [IPS H] [CSp H] {R : VNA H} (D : STD R) (q : IsII1Factor R
 D.trace) {n : ℕ} (p : 2 ≤ n) (a : Fin n → VAt R) (hα : ∀ i, TPA D.trace (a i)) (w : ∀ i j, SOC (a
 i) (a j) → i = j) (P : Prop → Prop → Prop → ℕ → Prop → Prop) (fn : ∀ {cm mx ir : Prop} {rk : ℕ} {ct
 : Prop}, cm → rk = n → ¬ ir → (mx ↔ IsMaximalSubfactor (dS R a) (mV R n)) → (mx ↔ ¬
 HasLiftableDoubleProduct D.trace a) → (mx ∨ ct) → P cm mx ir rk ct) : ∃ (E : Type) (_ : NACG E) (_
 : IPS E) (_ : CSp E) (N M : VNA E) (y : Op E → ℂ), IsII1Factor M y ∧ IsII1Factor N y ∧ N ≤ M ∧
 HasFinitePimsnerPopaIndex N M y ∧ P (IsCommutativeRelCommutant N M) (IsMaximalSubfactor N M)
 (IsIrreducibleSubfactor N M) (finrank ℂ (relCommutant N M)) (∃ F : Ico (0 : ℝ) pi → VNA E,
 Injective F ∧ ∀ t, N < F t ∧ F t < M ∧ IsII1Factor (F t) y) :=
 have b := diagonalSubfactor_basic D q (Nat.one_le_of_lt p) a hα
 have r := b.2.2.2.2 w; have d := general_diagonal_dichotomy D q p a hα
 ⟨MH H n, inferInstance, inferInstance, inferInstance, dS R a, mV R n, mT n D.trace, b.2.2.1, b.2.1,
  b.1, b.2.2.2.1, fn r.2.1 r.2.2.1 (r.2.2.2 p) Iff.rfl d.1 d.2⟩
private lemma s3_A (G : Type) [Group G] {n : ℕ} (p : 2 ≤ n) {g : Fin n → G} (w : Injective g) (P :
 Prop → Prop → Prop → ℕ → Prop → Prop) (fn : ∀ {cm mx ir : Prop} {rk : ℕ} {ct : Prop}, cm → rk = n →
 ¬ ir → (mx ↔ IsBiIndecomposable g) → (HasDoubleProductFactorization g → ct) → P cm mx ir rk ct) : ∃
 (E : Type) (_ : NACG E) (_ : IPS E) (_ : CSp E) (N M : VNA E) (y : Op E → ℂ), IsII1Factor M y ∧
 IsII1Factor N y ∧ N ≤ M ∧ HasFinitePimsnerPopaIndex N M y ∧ P (IsCommutativeRelCommutant N M)
 (IsMaximalSubfactor N M) (IsIrreducibleSubfactor N M) (finrank ℂ (relCommutant N M)) (∃ F : Ico (0
 : ℝ) pi → VNA E, Injective F ∧ ∀ t, N < F t ∧ F t < M ∧ IsII1Factor (F t) y) :=
 (bernoulli_ii1_outer_action G).elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h
 => h.elim fun _ h => h.elim fun D h => h.elim fun f h => s3_V D h.1 p _ (fun i => h.2.2.2.1 (g
 i)) (fun _ _ k => w (s3_ai h.2.2.1 (fun a c z => h.2.2.2.2 a c (s3_i.mp z)) (s3_i.mpr k))) P fun cm
 b ni em d1 d2 => fn cm b ni (em.trans (diagonal_isMaximal_iff_biIndecomposable D h.1 f h.2 p
 g)) fun d0 => d2.resolve_left fun mx => d1.mp mx (cF f h.2 d0)
theorem connes_clock_diagonal_isMaximal_iff_prime (m : ℕ) (hm : 2 ≤ m) :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
        IsII1Factor M τ ∧ IsII1Factor N τ ∧ N ≤ M ∧ HasFinitePimsnerPopaIndex N M τ ∧
        IsCommutativeRelCommutant N M ∧ finrank ℂ (relCommutant N M) = m ∧
        ¬ IsIrreducibleSubfactor N M ∧
        (IsMaximalSubfactor N M ↔ Nat.Prime m) ∧
        (¬ Nat.Prime m → ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra H,
          Injective Pfam ∧ ∀ θ, N < Pfam θ ∧ Pfam θ < M ∧ IsII1Factor (Pfam θ) τ)) ∧
    (∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
        (N' M' : VonNeumannAlgebra H') (τ' : (H' →L[ℂ] H') → ℂ),
        IsII1Factor M' τ' ∧ IsII1Factor N' τ' ∧ N' ≤ M' ∧ HasFinitePimsnerPopaIndex N' M' τ' ∧
        IsCommutativeRelCommutant N' M' ∧ finrank ℂ (relCommutant N' M') = m ∧
        ¬ IsMaximalSubfactor N' M' ∧
        ∃ Pfam : Ico (0 : ℝ) pi → VonNeumannAlgebra H',
          Injective Pfam ∧
          ∀ θ, N' < Pfam θ ∧ Pfam θ < M' ∧ IsII1Factor (Pfam θ) τ') :=
 ⟨(connes_clock_factor_properties m hm).elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim
   fun _ h => h.elim fun _ h => h.elim fun D h => h.elim fun o h => h.elim fun c p =>
    have q := s3_K (s3_a p.1.1) (τ := fun x => D.trace x.1) hm o c p.2.1 (s3_v.mpr ⟨p.2.2.1,
     p.2.2.2.1⟩) (fun x => Jf (p.2.2.2.2.1 x)) (Jf p.2.2.2.2.2.1) fun k h1 h2 r => p.2.2.2.2.2.2 k
     h1 h2 (s3_i.mp r)
    have A := (s3_h D.trace _).symm.trans q.2.2
    s3_V D p.1 hm _ q.1 (fun _ _ k => q.2.1 _ _ (s3_i.mpr k)) (fun cm mx ir r ct => cm ∧ r = m ∧ ¬
      ir ∧ (mx ↔ Nat.Prime m) ∧ (¬ Nat.Prime m → ct)) fun cm hr ni _ d1 d2 => ⟨cm, hr, ni, d1.trans
      ((not_congr A).trans not_not), fun np =>
       d2.resolve_left fun mx => d1.mp mx (A.mpr np)⟩,
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  let M := Multiplicative (ZMod m); let g (i : Fin m) : M := ofAdd (i.1 : ZMod m)
  let eG : (⊤ : Sg M) ≃ Fin m :=
   { toFun := fun f => ⟨(toAdd f.1).val, ZMod.val_lt _⟩, invFun := fun i => ⟨g i, trivial⟩
     left_inv := fun _ => Jf (toAdd.injective (ZMod.natCast_zmod_val _))
     right_inv := fun i => Fin.ext (Qc i.2) }
  let am := Ft.ofEquiv _ eG.symm
  have hg : HasDoubleProductFactorization g := ⟨1, 1, ⊤, am, fun _ => 1, fun _ => 1, s3_eF eG,
   Or.inl (hm.trans_eq ((@Lg _ _ am _ eG).trans (Li m)).symm), fun _ f _ =>
    (toAdd.injective (ZMod.natCast_zmod_val (toAdd f.1))).trans ((Jn f.1).symm.trans (Jo _).symm)⟩
  s3_A M hm (fun i j h => Fin.ext ((Qc i.2).symm.trans ((Je ZMod.val (toAdd.injective h)).trans (Qc
   j.2)))) (fun cm mx _ r ct => cm ∧ r = m ∧ ¬ mx ∧ ct) fun cm hr _ mx ct => ⟨cm, hr, fun h => mx.mp
   h hg, ct hg⟩⟩
/-- **Index-4 (`n = 2`) criterion**: for `g : Fin 2 → G` with `g 0 ≠ g 1`, `g` is
bi-indecomposable if and only if `((g 0)⁻¹ * g 1) ^ 2 ≠ 1` (i.e., `(g 0)⁻¹ * g 1` is not an
involution). -/
theorem diagonal_two_biIndecomposable_iff {G : Type u} [Group G] (g : Fin 2 → G)
    (hne : g 0 ≠ g 1) :
    IsBiIndecomposable g ↔ ((g 0)⁻¹ * g 1) ^ 2 ≠ 1 :=
 let _ : DecidableEq G := Classical.typeDecidableEq G
 ⟨fun J H =>
   let x := (g 0)⁻¹ * g 1; have q : x ≠ 1 := fun h => hne (L3.mp h)
   have x2 : x * x = 1 := sq x ▸ H
   let F : Sg G :=
    { carrier := fun y => y = 1 ∨ y = x, one_mem' := Or.inl rfl
      mul_mem' := fun {_ _} ha hb => ha.elim
       (fun a => hb.elim (fun b => Or.inl (by rw [a, b, Jo])) fun b => Or.inr (by rw [a, b, Jn]))
       fun a => hb.elim (fun b => Or.inr (by rw [a, b, Jo])) fun b => Or.inl (by rw [a, b, x2])
      inv_mem' := fun {_} ha => ha.elim (fun a => Or.inl (by rw [a, Nw]))
       fun a => Or.inr (by rw [a]; exact L6 ((Kl x).trans x2.symm)) }
   let z : F ≃ Fin 2 :=
    { toFun := fun f => if f.1 = 1 then 0 else 1
      invFun := fun i => if i = 0 then ⟨1, Or.inl rfl⟩ else ⟨x, Or.inr rfl⟩
      left_inv := fun ⟨_, hy⟩ => hy.elim (fun h => by subst h; exact Jf (by dsimp only; rw [if_pos
       rfl, if_pos rfl])) fun h => by subst h; exact Jf (by dsimp only; rw [if_neg q, if_neg
       one_ne_zero])
      right_inv := fun
       | ⟨0, _⟩ => if_pos rfl
       | ⟨1, _⟩ => if_neg q }
   let L : Ft F := Ft.ofEquiv (Fin 2) z.symm
   J ⟨1, 1, F, L, fun _ => g 0, fun _ => 1, s3_eF z, Or.inl (((@Lg _ _ L _ z).trans (Li 2)).symm ▸
    le_rfl), fun _ ⟨_, hy⟩ _ => hy.elim
     (fun h => by subst h; change g (if (1 : G) = 1 then 0 else 1) = _; rw [if_pos rfl, Jo, Jo]) fun
     h => by subst h; change g (if x = 1 then 0 else 1) = _; rw [if_neg q, Jo, L5]⟩,
  fun hnsq ⟨m, d, F, D, k, c, e, w, K⟩ =>
   let _ := D; have l : card F * (m * d) = 2 := (mul_left_comm (card F) m d).trans (s3_c3 e)
   have hF : 2 ≤ card F := w.elim id fun ⟨a, b⟩ => absurd (Nat.succ_le_of_lt a) (Nat.not_le_of_gt b)
   have o : card F = 2 := L8 (Nat.le_of_dvd Nat.two_pos ⟨m * d, l.symm⟩) hF
   have md1 : m * d = 1 := Nat.eq_of_mul_eq_mul_left Nat.two_pos ((o ▸ l).trans (Jo 2).symm)
   have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right md1
   have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left md1
   have hgi : ∀ i, g i = k ⟨0, hm1.symm ▸ Nat.zero_lt_one⟩ * ((e.symm i).2.1 : G) * c ⟨0, hd1.symm ▸
    Nat.zero_lt_one⟩ := fun i => by
    subst hm1; subst hd1
    exact (Je g ((e.apply_symm_apply i).symm.trans (Je e (show e.symm i = (0, (e.symm i).2.1, 0)
     from Qb (Km _ _) (Qb rfl (Km _ _)))))).trans (K 0 _ 0)
   let s0 : Fin m := ⟨0, hm1.symm ▸ Nat.zero_lt_one⟩
   let t0 : Fin d := ⟨0, hd1.symm ▸ Nat.zero_lt_one⟩
   let b := (e.symm 0).2.1; let j := (e.symm 1).2.1
   have cg : ∀ u v : G, (k s0 * u * c t0)⁻¹ * (k s0 * v * c t0) = (c t0)⁻¹ * (u⁻¹ * v) * c t0 := fun
    u v => by rw [Ny, Ny, Ja, Ja, ← Ja (k s0)⁻¹, L4, ← Ja u⁻¹, ← Ja (c t0)⁻¹]
   have r : b.1⁻¹ * j.1 * (b.1⁻¹ * j.1) = 1 := sq (b.1⁻¹ * j.1) ▸ o ▸ (Je Subtype.val
    (@pow_card_eq_one F _ D (b⁻¹ * j)) : (b.1⁻¹ * j.1) ^ card F = 1)
   hnsq (by rw [hgi 0, hgi 1, cg, sq, Ja, ← Ja (c t0), ← Ja (c t0), Kl, Jn, Ja (c t0)⁻¹, ← Ja (b.1⁻¹
    * j.1), r, Jn, Kk])⟩
/-- **Prime-`p` criterion**: for a prime `p` and injective `g : Fin p → G`, `g` is
bi-indecomposable if and only if `range g` is not a left coset `k₀ F` of any order-`p` subgroup
`F ≤ G`; in particular, if `G` has no element of order `p`, every injective `p`-tuple is
bi-indecomposable. -/
theorem diagonal_prime_biIndecomposable_iff {G : Type u} [Group G] {p : ℕ} (hp : Nat.Prime p)
    (g : Fin p → G) (hinj : Injective g) :
    (IsBiIndecomposable g ↔
      ¬ ∃ (F : Subgroup G) (hF : Fintype F) (k₀ : G),
          @card F hF = p ∧ Set.range g = (fun f : F => k₀ * f.1) '' Set.univ) ∧
    ((∀ x : G, x ≠ 1 → x ^ p ≠ 1) → IsBiIndecomposable g) := by
 have _ := hinj
 have C : IsBiIndecomposable g ↔ ¬ ∃ (F : Sg G) (hF : Ft F) (k₀ : G), @card F hF = p ∧ Set.range g =
  (fun f : F => k₀ * f.1) '' Set.univ := ⟨fun bi ⟨F, l, k₀, D, A⟩ => by
    let := l
    have J : ∀ f : F, ∃ i, g i = k₀ * f.1 := fun f => by
     change k₀ * f.1 ∈ Set.range g; rw [A]; exact ⟨f, trivial, rfl⟩
    choose ix w using J
    refine bi ⟨1, 1, F, l, fun _ => k₀, fun _ => 1, s3_eF (.ofBijective ix ((Ot ix).mpr ⟨fun r o h
      => Jf (L6 ((w r).symm.trans ((Je g h).trans (w o)))), by rw [D, Li]⟩)),
     Or.inl (D.symm ▸ hp.two_le), fun _ f _ => (w f).trans (Jo _).symm⟩,
   fun nc ⟨m, d, F, l, k, c, e, z, Q⟩ => by
    let := l; have j : m * (card F * d) = p := s3_c3 e
    have E : d = 1 := (hp.eq_one_or_self_of_dvd d ⟨m * card F, by rw [← j, ← Ja, Jq
     d]⟩).resolve_right fun h => z.elim (fun hF => absurd (hF.trans_eq
     (Nat.eq_one_of_mul_eq_one_left
      (Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h, ← Ja] at j; exact j.trans (Jn p).symm))))
      (Nat.not_succ_le_self 1)) fun ⟨_, S⟩ => S.ne h
    rw [E, Jo] at j
    have H : card F = p := (hp.eq_one_or_self_of_dvd _ ⟨m, j.symm.trans (Jq m _)⟩).resolve_left fun
     h1 => z.elim (fun a => absurd (a.trans_eq h1) (Nat.not_succ_le_self 1)) fun ⟨a, _⟩ => absurd
     (a.trans_eq E) (lt_irrefl 1)
    have M : m = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [H] at j; exact j.trans (Jn p).symm)
    subst M; subst E; let t := c 0
    let F' : Sg G :=
     { carrier := fun x => t * x * t⁻¹ ∈ F
       one_mem' := by change t * 1 * t⁻¹ ∈ F; rw [Jo, Kl]; exact F.one_mem
       mul_mem' := fun {a b} ha hb => by
        change t * (a * b) * t⁻¹ ∈ F
        have N : t * a * t⁻¹ * (t * b * t⁻¹) = t * (a * b) * t⁻¹ := by
         rw [Ja (t * a), ← Ja t⁻¹, ← Ja t⁻¹, Kk, Jn, ← Ja, ← Ja]
        exact N ▸ F.mul_mem ha hb
       inv_mem' := fun {a} ha => by
        change t * a⁻¹ * t⁻¹ ∈ F
        have N : (t * a * t⁻¹)⁻¹ = t * a⁻¹ * t⁻¹ := by rw [Ny, Ny, Nx, Ja]
        exact N ▸ F.inv_mem ha }
    let B : F ≃ F' :=
     { toFun := fun f => ⟨t⁻¹ * f.1 * t, by
        change t * _ * t⁻¹ ∈ F; rw [Ja t, Ja (t⁻¹ * f.1), Kl, Jo, L5]; exact f.2⟩
       invFun := fun y => ⟨t * y.1 * t⁻¹, y.2⟩
       left_inv := fun f => Jf (by dsimp only; rw [Ja t, Ja (t⁻¹ * f.1), Kl, Jo, L5])
       right_inv := fun y => Jf (by dsimp only; rw [Ja t⁻¹, Ja (t * y.1), Kk, Jo, L4]) }
    let q : Ft F' := Ft.ofEquiv _ B
    exact nc ⟨F', q, k 0 * t, (@Lg _ _ q _ B.symm).trans H, Set.ext fun x => ⟨fun ⟨i, hi⟩ => ⟨B
     (e.symm i).2.1, trivial, by
       change k 0 * t * (t⁻¹ * ((e.symm i).2.1 : G) * t) = x; rw [← hi, Ja (k 0), ← Ja t (t⁻¹ * _),
        L5, ←
        Ja, ← Q 0 (e.symm i).2.1 0]
       exact Je g ((Je e (show (0, (e.symm i).2.1, 0) = e.symm i from Qb (Km _ _) (Qb rfl (Km _
        _)))).trans
        (e.apply_symm_apply i))⟩,
      fun ⟨y, _, hx⟩ => ⟨e (0, B.symm y, 0), by
       rw [Q 0 _ 0, ← hx]; change k 0 * (t * y.1 * t⁻¹) * t = _; rw [Ja (k 0), Ja (t * y.1), Kk,
        Jo, ← Ja]⟩⟩⟩⟩
 exact ⟨C, fun O => C.mpr fun ⟨F, l, _, D, _⟩ => let _ := l; (s3_N (F := F) (D.symm ▸
  hp.two_le)).elim fun f L =>
   have fp : f ^ p = 1 := D ▸ pow_card_eq_one; O f.1 (fun h => L (Jf h)) (Je Subtype.val fp)⟩
/-- A tuple `g : Fin n → G` is **asymmetric Sidon** if every solution to `(g a₁)⁻¹ * g a₂ = (g
b₁)⁻¹ * g b₂` is trivial (`a₁ = a₂` or `a₁ = b₁`). -/
def IsAsymmetricSidon {G : Type u} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin n, (g a₁)⁻¹ * g a₂ = (g b₁)⁻¹ * g b₂ → a₁ = a₂ ∨ a₁ = b₁
/-- Every asymmetric Sidon tuple `g : Fin n → G` (`n ≥ 1`) is bi-indecomposable. -/
theorem biIndecomposable_of_asymmetricSidon {G : Type u} [Group G] {n : ℕ} (hn : 1 ≤ n)
    {g : Fin n → G} (hsid : IsAsymmetricSidon g) : IsBiIndecomposable g := by
 refine fun ⟨m, d, F, x, k, c, e, t, E⟩ => ?_
 exact
 let _ := x; have cp := s3_3 e hn; let j : Fin m := ⟨0, cp.2.1⟩; let i : Fin d := ⟨0, cp.2.2⟩
 have l : ∀ a u v b : G, (a * u * b)⁻¹ * (a * v * b) = b⁻¹ * (u⁻¹ * v) * b := fun a u v b => by
  rw [Ny, Ny, Ja, Ja, ← Ja a⁻¹, L4, ← Ja u⁻¹, ← Ja b⁻¹]
 if s : 2 ≤ card F then (s3_N s).elim fun f H =>
  have e1 : (g (e (j, 1, i)))⁻¹ * g (e (j, f, i)) = (g (e (j, f, i)))⁻¹ * g (e (j, f * f, i)) := by
   rw [E, E, E, l, l, L2, Sg.coe_mul, Nw, Jn, L4]
  (hsid _ _ _ _ e1).elim (fun h => H (Je (fun p => p.2.1) (e.injective h)).symm) fun h => H (Je (fun
   p => p.2.1) (e.injective h)).symm
 else
  have B := t.resolve_left s; let q : Fin m := ⟨1, (s3_m2 e s B.2).2⟩; let r : Fin d := ⟨1, B.1⟩
  have e2 : (g (e (j, 1, i)))⁻¹ * g (e (j, 1, r)) = (g (e (q, 1, i)))⁻¹ * g (e (q, 1, r)) := by
   rw [E, E, E, E]; simp only [L2, Jo, Ny, Ja, L4]
  (hsid _ _ _ _ e2).elim (fun h => Nat.zero_ne_one (Je (fun p => p.2.2.1) (e.injective h))) fun h =>
   Nat.zero_ne_one (Je (fun p => p.1.1) (e.injective h))
private lemma s3_p2 {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) (j : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a
 = c ∧ b = d := by
 have f : ∀ {p q r s : ℕ}, p < r → p ≤ q → r ≤ s → 2 ^ p + 2 ^ q ≠ 2 ^ r + 2 ^ s := fun {p q r s}
  hpr hpq hrs hh => by
   have hr0 : r - p ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hpr)
   have hs0 : s - p ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (hpr.trans_le hrs))
   have Q : 1 + 2 ^ (q - p) = 2 ^ (r - p) + 2 ^ (s - p) := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (pow_ne_zero p two_ne_zero)) (by
     simp only [N1, Jo, ← Nt, Nat.add_sub_of_le hpq, Nat.add_sub_of_le hpr.le, Nat.add_sub_of_le
      (hpr.le.trans hrs), hh])
   by_cases hp : p = q
   · rw [hp, Nat.sub_self, Ns] at Q; subst hp
     exact Nat.not_lt.mpr (Nat.add_le_add (Nat.le_self_pow hr0 2) (Nat.le_self_pow hs0 2)) (Q ▸
      Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
   · have hd : 2 ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt (L9
      hpq hp))))).mpr (Q.symm ▸ dvd_add (dvd_pow_self 2 hr0) (dvd_pow_self 2 hs0))
     exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.one_pos hd) Nat.one_lt_two
 have hac : a = c := by_contra fun ne => (lt_or_gt_of_ne ne).elim (fun w => f w h1 h2 j) fun w => f
  w h2 h1 j.symm
 subst hac; exact ⟨rfl, Nat.pow_right_injective (le_refl 2) (Nat.add_left_cancel j)⟩
private lemma dp (n : ℕ) :
 IsAsymmetricSidon (fun i : Fin n => ofAdd (((2 ^ i.1 - 1 : ℕ) : ZMod (2 ^ n)))) :=
 fun e g f j M => by
 have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
 have m (i : Fin n) : 1 ≤ 2 ^ i.1 := Nat.one_le_pow i.1 2 Nat.two_pos
 have k (i : Fin n) : 2 ^ i.1 - 1 < 2 ^ (n - 1) := Nat.sub_lt_right_of_lt_add (m i)
  (Nat.lt_succ_of_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_pred_of_lt i.2)))
 have h2 (a b : Fin n) : 2 ^ a.1 - 1 + (2 ^ b.1 - 1) < 2 ^ n := (Nat.add_lt_add (k a)
  (k b)).trans_eq (by
   rw [← two_mul, ← Nr, Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => nomatch h ▸ e)])
 have R := Je toAdd M; rw [toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv] at R
 change -(_ : ZMod _) + _ = -_ + _ at R
 have G : ((2 ^ g.1 - 1 + (2 ^ f.1 - 1) : ℕ) : ZMod (2 ^ n)) = ((2 ^ j.1 - 1 + (2 ^ e.1 -
  1) : ℕ) : ZMod (2 ^ n)) := by
  rw [Nat.cast_add, Nat.cast_add, ← sub_eq_sub_iff_add_eq_add, ← neg_add_eq_sub, ← neg_add_eq_sub]
  exact R
 have Z := Je ZMod.val G; rw [Qc (h2 g f), Qc (h2 j e)] at Z
 have c (a b : Fin n) : 2 ^ a.1 - 1 + (2 ^ b.1 - 1) + 2 = 2 ^ a.1 + 2 ^ b.1 := by
   rw [show 2 = 1 + 1 from rfl, ← add_assoc, add_assoc (2 ^ a.1 - 1), Nat.sub_add_cancel
    (m b), add_right_comm, Nat.sub_add_cancel (m a)]
 have L : 2 ^ g.1 + 2 ^ f.1 = 2 ^ j.1 + 2 ^ e.1 := by rw [← c, ← c, Z]
 exact ((le_total g.1 f.1).elim (fun h1 => (le_total j.1 e.1).elim (fun h2 => Or.inr (s3_p2 h1 h2
  L).2.symm) fun h2 => Or.inl (s3_p2 h1 h2 (L.trans (add_comm _ _))).1.symm) fun h1 => (le_total j.1
  e.1).elim (fun h2 => Or.inl (s3_p2 h1 h2 ((add_comm _ _).trans L)).2.symm)
   fun h2 => Or.inr (s3_p2 h1 h2 ((add_comm _ _).trans (L.trans (add_comm _ _)))).1.symm).imp
  Fin.ext Fin.ext
/-- **Composite-`n` Phenomena** (arithmetic-progression separation and automatic non-maximality
at `n = p - 1` in `ℤ/pℤ`): 1. -/
theorem composite_and_small_group_phenomena :
    IsBiIndecomposable (fun i : Fin 4 =>
      Multiplicative.ofAdd (![(0 : ℤ), 1, 2, 4] i)) ∧
    ¬ IsBiIndecomposable (fun i : Fin 4 =>
      Multiplicative.ofAdd (![(0 : ℤ), 1, 2, 3] i)) ∧
    IsBiIndecomposable (fun i : Fin 3 =>
      Multiplicative.ofAdd (![(0 : ZMod 4), 1, 2] i)) ∧
    IsBiIndecomposable (![(1 : Perm (Fin 3)),
      swap 0 1, swap 0 2] : Fin 3 → Perm (Fin 3)) ∧
    (∀ (p : ℕ), Nat.Prime p → 5 ≤ p →
      ∀ g : Fin (p - 1) → Multiplicative (ZMod p), Injective g →
        ¬ IsBiIndecomposable g) := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · rintro ⟨m, d, F, V, k, c, e, Z, he⟩; let := V; have n := s3_c3 e
   have as : card F = 1 := by_contra fun cl => (s3_N (Nat.succ_le_of_lt (L9 Oh (O6 cl)))).elim fun f
    Y => by
    have hz := Je toAdd (Je Subtype.val (pow_card_eq_one : f ^ card F = 1))
    rw [Sg.coe_pow, L2, toAdd_pow, toAdd_one, nsmul_eq_mul] at hz
    exact Y (Jf (toAdd.injective ((mul_eq_zero.mp hz).resolve_left (Og.mpr Oh.ne'))))
   refine Z.elim (fun f2 => absurd (f2.trans_eq as) (Nat.not_succ_le_self 1)) fun ⟨B, d4⟩ => ?_
   rw [as, Jn] at n
   have be : d = 2 := L8 (by_contra fun h : ¬ d ≤ 2 => by
    have T := Nat.not_le.mp h
    have J : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => Nat.succ_ne_zero 3 ((Jr d ▸ h0 ▸ n : 0 =
     4).symm)
    exact (lt_or_eq_of_le J).elim (fun h2 => Nat.not_le_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self
     4)) ((Nat.mul_le_mul (Nat.succ_le_of_lt h2) T).trans_eq n)) fun h1 => d4.ne (by
      rw [← h1, Jn] at n; exact n)) B
   have db : m = 2 := Nat.eq_of_mul_eq_mul_right Nat.two_pos (by rwa [be] at n)
   subst db; subst be; have : Subsingleton F := Os.mp as.le; let v : Fin 4 → ℤ := ![0, 1, 2, 4]
   let e2 : Fin 2 × Fin 2 ≃ Fin 4 :=
    { toFun := fun p => e (p.1, 1, p.2), invFun := fun i => ((e.symm i).1, (e.symm i).2.2)
      left_inv := fun ⟨a, b⟩ => by dsimp only; rw [e.symm_apply_apply]
      right_inv := fun i => by dsimp only; rw [Km 1 (e.symm i).2.1]; exact e.apply_symm_apply i }
   have Q : ∀ s t, toAdd (k s) + toAdd (c t) = v (e2 (s, t)) := fun s t => by
    have h := Je toAdd (he s 1 t); rw [L2, Jo, toAdd_mul] at h; exact h.symm
   have bi : 2 * (toAdd (k 0) + toAdd (k 1) + toAdd (c 0) + toAdd (c 1)) = 7 := (show 2 * (toAdd (k
    0) + toAdd (k 1) + toAdd (c 0) + toAdd (c 1)) =
      ∑ s : Fin 2, ∑ t : Fin 2, (toAdd (k s) + toAdd (c t)) by
     let a := toAdd (k 0); let b := toAdd (k 1); let x := toAdd (c 0); let y := toAdd (c 1)
     rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, two_mul]
     change a + b + x + y + (a + b + x + y) = a + x + (a + y) + (b + x + (b + y))
     rw [add_add_add_comm a x a y, add_add_add_comm b x b y, add_add_add_comm (a + a) (x + y) (b +
      b) (x + y), add_add_add_comm a a b b, add_add_add_comm (a + b) (a + b) (x + y) (x + y), ←
      add_assoc (a + b) x y]).trans
     ((Jc rfl fun s _ => Jc rfl fun t _ => Q s t).trans ((Ft.sum_prod_type' _).symm.trans
       ((e2.sum_comp v).trans (by rw [Fin.sum_univ_four]; rfl))))
   have m2 := Je (· % 2) bi; rw [Int.mul_emod_right] at m2; nomatch m2
 · exact fun an => an ⟨2, 2, ⊥, inferInstance, fun s => ofAdd (2 * (s.1 : ℤ)), fun t => ofAdd
    (t.1 : ℤ), s3_e1 _ finProdFinEquiv, Or.inr ⟨Nat.lt_succ_self 1, Nat.lt_add_of_pos_right
    Nat.two_pos⟩, fun s f t => by
    rw [Km f 1]; match s, t with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl⟩
 · refine (diagonal_prime_biIndecomposable_iff Nat.prime_three _ fun i j h => ?_).2 fun x hx H => ?_
   · have ev : ∀ k : Fin 3, (![(0 : ZMod 4), 1, 2] k).val = k.1
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
     have h0 : (![(0 : ZMod 4), 1, 2] i).val = (![(0 : ZMod 4), 1, 2] j).val := Je (fun z => (toAdd
      z).val) h
     rw [ev i, ev j] at h0; exact Fin.ext h0
   · have n : x ^ (3 + 1) = 1 := pow_card_eq_one; rw [Nq, H, Jn] at n; exact hx n
 · refine (diagonal_prime_biIndecomposable_iff Nat.prime_three _ fun i j h => ?_).1.mpr ?_
   · have ev : ∀ k : Fin 3, (![1, swap 0 1, swap 0 2] k : Perm (Fin 3)) 0 = k
      | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
     have h0 := Equiv.congr_fun h 0; rwa [ev i, ev j] at h0
   · rintro ⟨F, V, O, n, L⟩; let := V
     have Q : (1 : Perm (Fin 3)) ∈ (fun f : F => O * f.1) '' Set.univ := L ▸ ⟨0, rfl⟩
     have h2 : swap (0 : Fin 3) 1 ∈ (fun f : F => O * f.1) '' Set.univ := L ▸ ⟨1, rfl⟩
     rcases Q with ⟨E, _, hE⟩; rcases h2 with ⟨N, _, hN⟩; let y := E⁻¹ * N
     have hy : y.1 = swap 0 1 := by
      dsimp only at hE hN; change E.1⁻¹ * N.1 = _; rw [L6 (a := O) (hE.trans (Kl O).symm), Nx, hN]
     have hc : y ^ @card F V = 1 := @pow_card_eq_one F _ V y
     have c2 : (swap (0 : Fin 3) 1) ^ 3 = 1 := by
      have h : (swap (0 : Fin 3) 1) ^ @card F V = 1 := by
       rw [← hy, ← Sg.coe_pow, hc, L2]
      rwa [n] at h
     rw [show (swap (0 : Fin 3) 1) ^ 3 = (swap 0 1 * swap 0 1) * swap 0 1 from rfl,
      Equiv.swap_mul_self, Jn] at c2
     exact Fin.zero_ne_one (Equiv.congr_fun c2 0).symm
 · intro p hp p5 g cf an; have : NeZero p := ⟨hp.ne_zero⟩
   let S := univ.image fun i => toAdd (g i)
   have K : (univ \ S).card = 1 := by
    rw [Fs.card_sdiff_of_subset (Lb _), Oc, ZMod.card, Fs.card_image_of_injective _ fun _ _
     h => cf (toAdd.injective h), Oc, Li]
    exact Nat.sub_sub_self hp.pos
   rcases Fs.card_eq_one.mp K with ⟨r, X⟩
   rcases hp.odd_of_ne_two (fun h => nomatch (h ▸ p5 : 5 ≤ 2)) with ⟨d, w⟩
   have d1 : 2 * d = p - 1 := by rw [w, Nat.add_sub_cancel]
   have d2 : 2 ≤ d := Nat.le_of_mul_le_mul_left (d1.symm ▸ Nat.sub_le_sub_right p5 1 : 2 * 2 ≤ 2 *
    d) Nat.two_pos
   have d0 := Nat.zero_lt_of_lt d2
   let vl (q : Fin 2 × Fin d) := r + ((1 + (d * q.1.1 + q.2.1) : ℕ) : ZMod p)
   have l : ∀ q : Fin 2 × Fin d, 1 + (d * q.1.1 + q.2.1) < p := fun ⟨s, t⟩ => by
    have hl : d * s.1 + d ≤ p - 1 := Nat.mul_succ d s.1 ▸ (Nat.mul_le_mul_left d s.2).trans_eq ((Jq
     d 2).trans d1)
    rw [w, add_comm 1]; exact Nat.add_lt_add_right ((Nat.add_lt_add_left t.2 _).trans_le
     (hl.trans_eq d1.symm)) 1
   have M : ∀ q, ∃ i, toAdd (g i) = vl q := fun q => (Oj.mp (by_contra fun ns => by
     have hr : vl q = r := Fs.mem_singleton.mp (X ▸ Fs.mem_sdiff.mpr ⟨Kr _, ns⟩)
     have hv := Je ZMod.val (add_left_cancel (hr.trans (Nl r).symm))
     rw [Qc (l q), ZMod.val_zero, add_comm 1] at hv; exact Nat.succ_ne_zero _ hv)).elim
     fun i hi => ⟨i, hi.2⟩
   choose ix G using M
   have dv : ∀ s : Fin 2, ∀ t : Fin d, (d * s.1 + t.1) / d = s.1 := fun s t => by
    rw [Nat.mul_add_div d0, Nat.div_eq_zero_iff.mpr (Or.inr t.2), Nl]
   have C : Injective ix := fun ⟨a, t1⟩ ⟨b, t2⟩ h => by
    have hv := Je ZMod.val (add_left_cancel ((G _).symm.trans ((Je (toAdd ∘ g) h).trans (G _))))
    rw [Qc (l _), Qc (l _)] at hv; have he := Nat.add_left_cancel hv
    have cs : a.1 = b.1 := (dv a t1).symm.trans ((Je (· / d) he).trans (dv b t2))
    exact Qb (Fin.ext cs) (Fin.ext (Nat.add_left_cancel (cs ▸ he)))
   refine an ⟨2, d, ⊥, inferInstance, fun s => ofAdd (r + ((1 + d * s.1 : ℕ) : ZMod p)), fun t =>
    ofAdd ((t.1 : ℕ) : ZMod p), s3_e1 _ (.ofBijective ix ((Ot ix).mpr ⟨C, by rw [Lh, Li, Li, Li,
    d1]⟩)), Or.inr ⟨d2, d1 ▸ (two_mul d).symm ▸ Nat.lt_add_of_pos_left d0⟩, fun s f t =>
    toAdd.injective ?_⟩
   rw [Km f 1, L2, Jo, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
   exact (G (s, t)).trans (by dsimp only [vl]; rw [← add_assoc 1, Nat.cast_add, ← add_assoc])
/-- **Infinite Family of Maximal Non-Irreducible Finite-Index Type `II₁` Subfactors**: for
**every** integer `n ≥ 3`, there exists a concrete finite-index type `II₁` subfactor `N ≤ M`
(realized as a finite-depth Popa diagonal subfactor over the finite cyclic group `ℤ/2^nℤ` via the
Sidon tuple `g_i = 2^i - 1 mod 2^n`) which is maximal, non-irreducible, and has commutative
relative commutant `N' ∩ M ≅ ℂ^n` of exact complex dimension `n` (strictly greater than `2`,
separating it from every two-sided Temperley-Lieb-Jones subfactor `A_∞^{(1)}` and `A_k^{(1)}` as
well as every depth-1 tensor amplification). -/
theorem infinite_family_maximal_nonirreducible_subfactors (n : ℕ) (hn : 3 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsII1Factor M τ ∧
      IsII1Factor N τ ∧
      N ≤ M ∧
      HasFinitePimsnerPopaIndex N M τ ∧
      IsMaximalSubfactor N M ∧
      ¬ IsIrreducibleSubfactor N M ∧
      IsCommutativeRelCommutant N M ∧
      finrank ℂ (relCommutant N M) = n :=
 let g (i : Fin n) := ofAdd (((2 ^ i.1 - 1 : ℕ) : ZMod (2 ^ n))); have hd := dp n
 s3_A _ (Nat.le_of_succ_le hn) (fun i j (h : g i = g j) => (hd i j j i (by
  change (g i)⁻¹ * g j = (g j)⁻¹ * g i; rw [h])).elim id id) (fun cm mx ir r _ => mx ∧ ¬ ir
   ∧ cm ∧ r = n) fun cm hr ni mx _ =>
   ⟨mx.mpr (biIndecomposable_of_asymmetricSidon (Nat.one_le_of_lt hn) hd), ni, cm, hr⟩
/-- **Affirmative Resolution of MathOverflow 350820** (Sebastien Palcoux, January 2020): there
exists a finite-index maximal type `II₁` subfactor `N ≤ M` whose relative commutant `N' ∩ M` is
commutative of finite complex dimension strictly greater than `2` (in particular, `N ≤ M` is
non-irreducible, not a depth-1 tensor amplification, and not a two-sided Temperley-Lieb-Jones
subfactor `A_∞^{(1)}` or `A_n^{(1)}`). -/
theorem mathoverflow_350820 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsII1Factor M τ ∧
      IsII1Factor N τ ∧
      N ≤ M ∧
      HasFinitePimsnerPopaIndex N M τ ∧
      IsMaximalSubfactor N M ∧
      IsCommutativeRelCommutant N M ∧
      2 < finrank ℂ (relCommutant N M) :=
 (infinite_family_maximal_nonirreducible_subfactors 3 le_rfl).elim fun H h => h.elim fun a h =>
  h.elim fun b h => h.elim fun c h => h.elim fun N h => h.elim fun M h => h.elim fun τ h => have p
  := h.2.2.2.2; ⟨H, a, b, c, N, M, τ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, p.1, p.2.2.1, p.2.2.2.symm ▸
   Nat.lt_succ_self 2⟩

end Mathoverflow350820

/-- Affirmative resolution of MathOverflow question 350820. -/
theorem OMA.solution : type_of% @OMA.S_mo_350820.main :=
  Mathoverflow350820.mathoverflow_350820

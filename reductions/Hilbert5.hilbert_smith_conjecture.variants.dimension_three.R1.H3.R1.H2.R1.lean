import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

-- Reduction Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R1.H2.R1 of step Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R1.H2
-- Credit: @TinchyStrydr

/-!
# Reduction of Pardon's local Euclidean `ℤ_[p]`-obstruction (§§4–5 of Pardon 2013)

Splits `Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R1.H2` (Pardon,
*The Hilbert–Smith conjecture for three-manifolds*, J. Amer. Math. Soc. 26 (2013), 879–899,
arXiv:1112.2324) along its natural geometric/algebraic seam:

* Inside `main`, we prove:
  1. **Euclidean normalization (§4.1)**: rescaling and translating `(Y, e, y₀, r)` to a connected
     open subset `M ⊆ ℝ³` satisfying `ball 0 1 ⊆ M ⊆ ball 0 (1 + 2⁻¹⁰)` with continuous `ℤ_[p]`-action
     moving every point by at most `2⁻¹⁰` and no `p^m` fixing a neighborhood of `0`.
  2. **Invariant metric (§4.2)**: existence of a `ℤ_[p]`-invariant metric `d_inv(x, y) = sup_{z ∈ ℤ_[p]} dist (z +ᵥ x) (z +ᵥ y)`
     inducing the subspace topology on `M`.
  3. **Symplectic mod-`p` rank contradiction (§5 endgame)**: for any `ℤ`-module `A`, period-`p`
     endomorphism `T`, and `T`-invariant bilinear form `ω : A →ₗ[ℤ] A →ₗ[ℤ] ℤ`, if `A^T / N(A)` is
     spanned by at most two `T`-fixed elements, then no four `T`-fixed elements can realize the
     symplectic matrix `J ⊕ J` (for every prime `p`, including `p = 2`).
* `H1` (**Pardon §§2–4 + Nielsen realization**): from normalized `(M, ℤ_[p], d_inv)` where no `p^m`
  fixes a neighborhood of `0`, produce a closed connected surface `F` embedded in `ℝ³`, a nontrivial
  orientation-preserving prime-order homeomorphism `φ : F ≃ₜ F` (`H₂(φ) = 𝟙`), and a `φ_*`-invariant
  integral bilinear form `ω` on `H₁(F; ℤ)` admitting four `φ_*`-fixed classes with pairing matrix
  `J ⊕ J`.
* `H2` (**Pardon §5 / Symonds / Nielsen**): for any closed connected surface `F` embedded in `ℝ³`
  and any nontrivial orientation-preserving prime-order homeomorphism `φ : F ≃ₜ F`, the Tate quotient
  `H₁(F; ℤ)^{ℤ/p} / N(H₁(F; ℤ))` is spanned by at most two `φ_*`-fixed elements.
-/

open Set Filter Topology Metric CategoryTheory AlgebraicTopology
open scoped BigOperators

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H2_R1

/- ### Part 1: Pardon §4.2 — `ℤ_[p]`-invariant metric on `M` -/

private lemma exists_invariant_metric {p : ℕ} [Fact p.Prime]
    {M : Set (EuclideanSpace ℝ (Fin 3))} [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M] :
    ∃ d : M → M → ℝ,
      (∀ x y, 0 ≤ d x y) ∧
      (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ (g : ℤ_[p]) (x y : M), d (g +ᵥ x) (g +ᵥ y) = d x y) ∧
      (∀ x y, dist x.1 y.1 ≤ d x y) ∧
      (∀ (x : M) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ y : M, dist y.1 x.1 < δ → d y x < ε) := by
  let f (x y : M) (g : ℤ_[p]) : ℝ := dist (g +ᵥ x).1 (g +ᵥ y).1
  have hf_cont (x y : M) : Continuous (f x y) := by
    have h1 : Continuous (fun g : ℤ_[p] => (g +ᵥ x : M).1) :=
      continuous_subtype_val.comp (continuous_id.vadd continuous_const)
    have h2 : Continuous (fun g : ℤ_[p] => (g +ᵥ y : M).1) :=
      continuous_subtype_val.comp (continuous_id.vadd continuous_const)
    exact h1.dist h2
  have hf_bdd (x y : M) : BddAbove (range (f x y)) :=
    (isCompact_range (hf_cont x y)).bddAbove
  have hf_ne (x y : M) : (range (f x y)).Nonempty := ⟨f x y 0, 0, rfl⟩
  let d (x y : M) : ℝ := sSup (range (f x y))
  have hd_ge (x y : M) (g : ℤ_[p]) : f x y g ≤ d x y :=
    le_csSup (hf_bdd x y) ⟨g, rfl⟩
  have hdist_le (x y : M) : dist x.1 y.1 ≤ d x y := by
    have h0 := hd_ge x y 0
    simpa [f] using h0
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, hdist_le, ?_⟩
  · intro x y
    exact dist_nonneg.trans (hdist_le x y)
  · intro x y
    constructor
    · intro h0
      have hle : dist x.1 y.1 ≤ 0 := h0 ▸ hdist_le x y
      exact Subtype.ext (dist_le_zero.mp hle)
    · rintro rfl
      apply le_antisymm
      · refine csSup_le (hf_ne x x) ?_
        rintro _ ⟨g, rfl⟩
        simp [f]
      · exact dist_nonneg.trans (hdist_le x x)
  · intro x y
    have hEq : range (f x y) = range (f y x) := by
      ext r
      simp [f, dist_comm]
    simp [d, hEq]
  · intro x y z
    refine csSup_le (hf_ne x z) ?_
    rintro _ ⟨g, rfl⟩
    calc
      f x z g ≤ f x y g + f y z g := dist_triangle _ _ _
      _ ≤ d x y + d y z := add_le_add (hd_ge x y g) (hd_ge y z g)
  · intro g x y
    have hEq : range (f (g +ᵥ x) (g +ᵥ y)) = range (f x y) := by
      ext r
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h + g, by simp [f, add_vadd]⟩
      · rintro ⟨h, rfl⟩
        refine ⟨h - g, ?_⟩
        simp [f, ← add_vadd]
    simp [d, hEq]
  · intro x ε hε
    let W : Set (ℤ_[p] × M) := {t | dist (t.1 +ᵥ t.2).1 (t.1 +ᵥ x).1 < ε / 2}
    have hW_open : IsOpen W := by
      have h1 : Continuous (fun t : ℤ_[p] × M => (t.1 +ᵥ t.2 : M).1) :=
        continuous_subtype_val.comp continuous_vadd
      have h2 : Continuous (fun t : ℤ_[p] × M => (t.1 +ᵥ x : M).1) :=
        continuous_subtype_val.comp (continuous_fst.vadd continuous_const)
      exact isOpen_lt (h1.dist h2) continuous_const
    have hsub : (univ : Set ℤ_[p]) ×ˢ {x} ⊆ W := by
      rintro ⟨g, y⟩ ⟨_, hy⟩
      obtain rfl : y = x := hy
      change dist (g +ᵥ y).1 (g +ᵥ y).1 < ε / 2
      rw [dist_self]
      linarith
    obtain ⟨U, V, hU, hV, hUuniv, hxV, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x (hxV rfl)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hyV : y ∈ V := hball hy
    have hle : d y x ≤ ε / 2 := by
      refine csSup_le (hf_ne y x) ?_
      rintro _ ⟨g, rfl⟩
      exact le_of_lt (@hUV (g, y) ⟨hUuniv (mem_univ g), hyV⟩)
    linarith

/- ### Part 2: Pardon §5 algebraic endgame — symplectic rank 4 vs. Tate `Ĥ⁰` rank ≤ 2 over `ZMod p` -/

private lemma norm_pair_left {p : ℕ} {A : Type*} [AddCommGroup A] [Module ℤ A]
    (T : A →ₗ[ℤ] A) (ω : A →ₗ[ℤ] A →ₗ[ℤ] ℤ)
    (hω : ∀ x y, ω (T x) (T y) = ω x y) (u y : A) (hy : T y = y) :
    ω (∑ k : Fin p, (T ^ k.1) u) y = (p : ℤ) * ω u y := by
  have hTpow : ∀ k : ℕ, ∀ x z : A, ω ((T ^ k) x) ((T ^ k) z) = ω x z := by
    intro k
    induction k with
    | zero => intro x z; simp
    | succ k ih =>
      intro x z
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hω, ih]
  have hy_pow : ∀ k : ℕ, (T ^ k) y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hy]
  rw [map_sum, LinearMap.sum_apply]
  have hterm : ∀ k : Fin p, ω ((T ^ k.1) u) y = ω u y := by
    intro k
    conv_lhs => rw [← hy_pow k.1]
    exact hTpow k.1 u y
  simp [hterm]

private lemma norm_pair_right {p : ℕ} {A : Type*} [AddCommGroup A] [Module ℤ A]
    (T : A →ₗ[ℤ] A) (ω : A →ₗ[ℤ] A →ₗ[ℤ] ℤ)
    (hω : ∀ x y, ω (T x) (T y) = ω x y) (x u : A) (hx : T x = x) :
    ω x (∑ k : Fin p, (T ^ k.1) u) = (p : ℤ) * ω x u := by
  have hTpow : ∀ k : ℕ, ∀ a b : A, ω ((T ^ k) a) ((T ^ k) b) = ω a b := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hω, ih]
  have hx_pow : ∀ k : ℕ, (T ^ k) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
  rw [map_sum]
  have hterm : ∀ k : Fin p, ω x ((T ^ k.1) u) = ω x u := by
    intro k
    conv_lhs => rw [← hx_pow k.1]
    exact hTpow k.1 x u
  simp [hterm]

private lemma symplectic_rank_contradiction {p : ℕ} [Fact p.Prime]
    {A : Type*} [AddCommGroup A] [Module ℤ A]
    (T : A →ₗ[ℤ] A) (ω : A →ₗ[ℤ] A →ₗ[ℤ] ℤ)
    (hω : ∀ x y, ω (T x) (T y) = ω x y)
    (v : Fin 4 → A) (hv_fix : ∀ i, T (v i) = v i)
    (hv_pair : ∀ i j : Fin 4, ω (v i) (v j) =
      (![![(0 : ℤ), 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] i j))
    (w₁ w₂ : A) (hw₁ : T w₁ = w₁) (hw₂ : T w₂ = w₂)
    (hspan : ∀ x : A, T x = x → ∃ (c₁ c₂ : ℤ) (u : A),
      x = c₁ • w₁ + c₂ • w₂ + ∑ k : Fin p, (T ^ k.1) u) :
    False := by
  have hrep : ∀ i : Fin 4, ∃ (c₁ c₂ : ℤ) (u : A),
      v i = c₁ • w₁ + c₂ • w₂ + ∑ k : Fin p, (T ^ k.1) u :=
    fun i => hspan (v i) (hv_fix i)
  choose c₁ c₂ u hu using hrep
  let J4 : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
  let C : Matrix (Fin 4) (Fin 2) (ZMod p) :=
    fun i a => if a = 0 then (c₁ i : ZMod p) else (c₂ i : ZMod p)
  let Ω : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ![![(ω w₁ w₁ : ZMod p), (ω w₁ w₂ : ZMod p)], ![(ω w₂ w₁ : ZMod p), (ω w₂ w₂ : ZMod p)]]
  let B : Matrix (Fin 2) (Fin 4) (ZMod p) := Ω * C.transpose
  have hfac : J4 = C * B := by
    ext i j
    have hmod : ((ω (v i) (v j) : ℤ) : ZMod p) = (C * (Ω * C.transpose)) i j := by
      have h1 : ω (v i) (v j) =
          c₁ i * ω w₁ (v j) + c₂ i * ω w₂ (v j) + (p : ℤ) * ω (u i) (v j) := by
        conv_lhs => rw [hu i]
        simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [norm_pair_left T ω hω (u i) (v j) (hv_fix j)]
      have h2a : ω w₁ (v j) =
          c₁ j * ω w₁ w₁ + c₂ j * ω w₁ w₂ + (p : ℤ) * ω w₁ (u j) := by
        conv_lhs => rw [hu j]
        simp only [map_add, map_zsmul, smul_eq_mul]
        rw [norm_pair_right T ω hω w₁ (u j) hw₁]
      have h2b : ω w₂ (v j) =
          c₁ j * ω w₂ w₁ + c₂ j * ω w₂ w₂ + (p : ℤ) * ω w₂ (u j) := by
        conv_lhs => rw [hu j]
        simp only [map_add, map_zsmul, smul_eq_mul]
        rw [norm_pair_right T ω hω w₂ (u j) hw₂]
      rw [h1, h2a, h2b]
      have hp0 : ((p : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_self]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      simp only [C, Ω, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        Int.cast_add, Int.cast_mul, hp0, zero_mul, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hJ : J4 i j = ((ω (v i) (v j) : ℤ) : ZMod p) := by
      rw [hv_pair i j]
      fin_cases i <;> fin_cases j <;> simp [J4]
    rw [hJ, hmod]
  have hinv : J4 * (-J4) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.neg_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [J4]
  have hsurj : Function.Surjective (Matrix.mulVecLin J4) := by
    intro y
    refine ⟨Matrix.mulVecLin (-J4) y, ?_⟩
    change J4.mulVec ((-J4).mulVec y) = y
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrange_top : LinearMap.range (Matrix.mulVecLin J4) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank4 : Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin J4)) = 4 := by
    rw [hrange_top, finrank_top, Module.finrank_fin_fun]
  have hcomp : Matrix.mulVecLin J4 = (Matrix.mulVecLin C).comp (Matrix.mulVecLin B) := by
    rw [hfac, Matrix.mulVecLin_mul]
  have hle1 : LinearMap.range (Matrix.mulVecLin J4) ≤ LinearMap.range (Matrix.mulVecLin C) := by
    rw [hcomp]
    exact LinearMap.range_comp_le_range _ _
  have hle2 : Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin J4)) ≤
      Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin C)) :=
    Submodule.finrank_mono hle1
  have hle3 : Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin C)) ≤ 2 := by
    calc
      Module.finrank (ZMod p) (LinearMap.range (Matrix.mulVecLin C))
          ≤ Module.finrank (ZMod p) (Fin 2 → ZMod p) := LinearMap.finrank_range_le _
      _ = 2 := Module.finrank_fin_fun (ZMod p)
  omega

/- ### Part 4: Reduction hypotheses `H1` and `H2` -/

/-- **Pardon (2013), Sections 2–4 + Nielsen realization**: from a normalized local continuous
`ℤ_[p]`-action on an open connected subset `M ⊆ ℝ³` (`ball 0 1 ⊆ M ⊆ ball 0 (1 + 2⁻¹⁰)`)
with displacement `≤ 2⁻¹⁰`, a `ℤ_[p]`-invariant metric `d` inducing the subspace topology,
and no `p^m` fixing a neighborhood of `0`, there exist a closed connected surface `F` embedded
in `ℝ³`, a nontrivial orientation-preserving prime-order homeomorphism `φ : F ≃ₜ F`, and a
`φ_*`-invariant integral bilinear form `ω` on `H₁(F; ℤ)` admitting four `φ_*`-fixed classes
with pairing matrix `J ⊕ J`. -/
def H1 : Prop :=
  ∀ (M : Set (EuclideanSpace ℝ (Fin 3))) (_ : IsOpen M) (_ : IsConnected M)
    (hinner : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ M)
    (_ : M ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + 1 / 1024))
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M]
    (d : M → M → ℝ),
    (∀ x y, 0 ≤ d x y) → (∀ x y, d x y = 0 ↔ x = y) → (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) → (∀ (g : ℤ_[p]) (x y : M), d (g +ᵥ x) (g +ᵥ y) = d x y) →
    (∀ x y, dist x.1 y.1 ≤ d x y) →
    (∀ x ε, 0 < ε → ∃ δ > 0, ∀ y, dist y.1 x.1 < δ → d y x < ε) →
    (∀ (z : ℤ_[p]) (x : M), dist (z +ᵥ x).1 x.1 ≤ 1 / 1024) →
    (∀ W : Set M, IsOpen W → (⟨0, hinner (mem_ball_self zero_lt_one)⟩ : M) ∈ W →
      ∀ m : ℕ, ∃ y ∈ W, (p : ℤ_[p]) ^ m +ᵥ y ≠ y) →
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ConnectedSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (eF : F → EuclideanSpace ℝ (Fin 3)), IsEmbedding eF ∧
      ∃ (φ : F ≃ₜ F), φ ≠ Homeomorph.refl F ∧ (∀ x : F, (φ : F → F)^[p] x = x) ∧
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom ⟨φ, φ.continuous⟩) = 𝟙 _ ∧
        let H1F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)
        let T := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom
        ∃ (ω : H1F →ₗ[ℤ] H1F →ₗ[ℤ] ℤ), (∀ x y, ω (T x) (T y) = ω x y) ∧
          ∃ v : Fin 4 → H1F, (∀ i, T (v i) = v i) ∧
            ∀ i j : Fin 4, ω (v i) (v j) =
              (![![(0 : ℤ), 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] i j)

/-- **Pardon (2013), Section 5 (Symonds / Nielsen)**: for every closed connected surface `F`
embedded in `ℝ³` and every nontrivial orientation-preserving prime-order homeomorphism
`φ : F ≃ₜ F`, the Tate quotient `H₁(F; ℤ)^{ℤ/p} / N(H₁(F; ℤ))` is spanned by at most two
`φ_*`-fixed classes. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F],
    (∃ eF : F → EuclideanSpace ℝ (Fin 3), IsEmbedding eF) →
    ∀ (φ : F ≃ₜ F), φ ≠ Homeomorph.refl F → (∀ x : F, (φ : F → F)^[p] x = x) →
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨φ, φ.continuous⟩) = 𝟙 _ →
    let H1F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)
    let T := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨φ, φ.continuous⟩)).hom
    ∃ w₁ w₂ : H1F, T w₁ = w₁ ∧ T w₂ = w₂ ∧
      ∀ x : H1F, T x = x → ∃ (c₁ c₂ : ℤ) (u : H1F),
        x = c₁ • w₁ + c₂ • w₂ + ∑ k : Fin p, (T ^ k.1) u

/- ### Part 5: Euclidean normalization and main reduction theorem -/

theorem main : H1 → H2 →
    OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1.H2 := by
  intro hPardon hSurf Y _ _ _ e he y₀ r hr hinner houter p _ _ _ hdisp _
  by_contra hnot
  push Not at hnot
  let σ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.subRight (e y₀)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hσ_apply (v : EuclideanSpace ℝ (Fin 3)) : σ v = r⁻¹ • (v - e y₀) := rfl
  have hσ_dist (u v : EuclideanSpace ℝ (Fin 3)) : dist (σ u) (σ v) = r⁻¹ * dist u v := by
    rw [hσ_apply, hσ_apply, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      dist_sub_right]
  have hσ_zero : σ (e y₀) = 0 := by simp [hσ_apply]
  let f : Y → EuclideanSpace ℝ (Fin 3) := σ ∘ e
  have hf_open : IsOpenEmbedding f := σ.isOpenEmbedding.comp he
  let M : Set (EuclideanSpace ℝ (Fin 3)) := range f
  have hMo : IsOpen M := hf_open.isOpen_range
  have hMc : IsConnected M := isConnected_range hf_open.continuous
  have hinnerM : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ M := by
    intro v hv
    have hv_dist : dist (σ.symm v) (e y₀) < r := by
      have h1 : dist v 0 < 1 := mem_ball.mp hv
      have h2 : dist (σ (σ.symm v)) (σ (e y₀)) < 1 := by simpa [hσ_zero] using h1
      rw [hσ_dist] at h2
      have := mul_lt_mul_of_pos_left h2 hr
      rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at this
    obtain ⟨y, hy⟩ := hinner (mem_ball.mpr hv_dist)
    exact ⟨y, by simp [f, hy]⟩
  have houterM : M ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) (1 + 1 / 1024) := by
    rintro _ ⟨y, rfl⟩
    have hy : dist (e y) (e y₀) < r + r / 1024 := mem_ball.mp (houter ⟨y, rfl⟩)
    rw [mem_ball, ← hσ_zero]
    change dist (σ (e y)) (σ (e y₀)) < 1 + 1 / 1024
    rw [hσ_dist]
    have h1 := mul_lt_mul_of_pos_left hy (inv_pos.mpr hr)
    have h2 : r⁻¹ * (r + r / 1024) = 1 + 1 / 1024 := by field_simp [hr.ne']
    linarith
  let e_eq : Y ≃ M := Equiv.ofInjective f hf_open.injective
  let eqv : Y ≃ₜ M :=
    { toEquiv := e_eq
      continuous_toFun := hf_open.continuous.subtype_mk (fun y => ⟨y, rfl⟩)
      continuous_invFun := by
        rw [continuous_def]
        intro s hs
        have hpre : e_eq.invFun ⁻¹' s = Subtype.val ⁻¹' (f '' s) := by
          ext ⟨_, y, rfl⟩
          have h1 : e_eq.invFun ⟨f y, ⟨y, rfl⟩⟩ = y := e_eq.left_inv y
          simp only [mem_preimage, h1, mem_image]
          exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨x, hx, hfx⟩ => hf_open.injective hfx ▸ hx⟩
        rw [hpre]
        exact (hf_open.isOpenMap s hs).preimage continuous_subtype_val }
  let _ : AddAction ℤ_[p] M := {
    vadd z x := eqv (z +ᵥ eqv.symm x)
    zero_vadd x := by
      change eqv ((0 : ℤ_[p]) +ᵥ eqv.symm x) = x
      simp
    add_vadd z₁ z₂ x := by
      change eqv ((z₁ + z₂) +ᵥ eqv.symm x) = eqv (z₁ +ᵥ eqv.symm (eqv (z₂ +ᵥ eqv.symm x)))
      simp [add_vadd]
  }
  have _ : ContinuousVAdd ℤ_[p] M := ⟨by
    change Continuous (fun t : ℤ_[p] × M => eqv (t.1 +ᵥ eqv.symm t.2))
    exact eqv.continuous.comp (continuous_vadd.comp
      (continuous_fst.prodMk (eqv.symm.continuous.comp continuous_snd)))⟩
  have hdispM : ∀ (z : ℤ_[p]) (x : M), dist (z +ᵥ x).1 x.1 ≤ 1 / 1024 := by
    intro z x
    obtain ⟨y, rfl⟩ := eqv.surjective x
    have hv1 : (z +ᵥ eqv y : M).1 = f (z +ᵥ y) := by
      change (eqv (z +ᵥ eqv.symm (eqv y)) : EuclideanSpace ℝ (Fin 3)) = f (z +ᵥ y)
      rw [eqv.symm_apply_apply]
      rfl
    rw [hv1]
    change dist (σ (e (z +ᵥ y))) (σ (e y)) ≤ 1 / 1024
    rw [hσ_dist]
    have h1 := mul_le_mul_of_nonneg_left (hdisp z y) (inv_nonneg.mpr hr.le)
    have h2 : r⁻¹ * (r / 1024) = 1 / 1024 := by field_simp [hr.ne']
    linarith
  have h0eq : eqv y₀ = ⟨0, hinnerM (mem_ball_self zero_lt_one)⟩ := Subtype.ext hσ_zero
  have hnofixM : ∀ W : Set M, IsOpen W → (⟨0, hinnerM (mem_ball_self zero_lt_one)⟩ : M) ∈ W →
      ∀ m : ℕ, ∃ x ∈ W, (p : ℤ_[p]) ^ m +ᵥ x ≠ x := by
    intro W hWo h0W m
    have hy₀W : y₀ ∈ eqv ⁻¹' W := by
      change eqv y₀ ∈ W
      rwa [h0eq]
    obtain ⟨y, hyW, hne⟩ := hnot (eqv ⁻¹' W) (hWo.preimage eqv.continuous) hy₀W m
    refine ⟨eqv y, hyW, ?_⟩
    intro heq
    apply hne
    have h1 : eqv ((p : ℤ_[p]) ^ m +ᵥ eqv.symm (eqv y)) = eqv y := heq
    simpa using eqv.injective h1
  obtain ⟨d, hd0, hdeq, hdsym, hdtri, hdinv, hdge, hdcont⟩ :=
    exists_invariant_metric (p := p) (M := M)
  obtain ⟨F, _, _, _, _, _, eF, heF, φ, hφne, hφp, hH2, ω, hω, v, hv_fix, hv_pair⟩ :=
    hPardon M hMo hMc hinnerM houterM p d hd0 hdeq hdsym hdtri hdinv hdge hdcont hdispM hnofixM
  obtain ⟨w₁, w₂, hw₁, hw₂, hspan⟩ := hSurf p F ⟨eF, heF⟩ φ hφne hφp hH2
  exact symplectic_rank_contradiction _ ω hω v hv_fix hv_pair w₁ w₂ hw₁ hw₂ hspan

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H2_R1

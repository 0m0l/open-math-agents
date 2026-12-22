import Mathlib

/-!
# Adelic functions of moderate growth

Source: https://mathoverflow.net/questions/444172

For a function from GL₂ of the rational adeles to ℂ, assume left GL₂(ℚ)-invariance,
right K-finiteness for the usual maximal compact subgroup, smoothness, and finiteness
under the center of the archimedean enveloping algebra. The question asks whether
the following three growth conditions are equivalent:

1. At each fixed finite adelic component there are positive real constants C and N
   bounding the function by C times the N-th power of the real local height.
2. There are positive real constants C and N bounding the function everywhere by
   C times the N-th power of the supremum of the local heights.
3. There are positive real constants C and N bounding the function everywhere by
   C times the N-th power of the product of the local heights.

The local height is the maximum of the absolute values of the entries of the matrix
and of its inverse. Finite places are indexed by primes with the normalization
|p|ₚ = 1/p. The adelic group is presented as the product of the real group and the
restricted product of the finite local groups relative to GL₂(ℤₚ). The product in
condition 3 is finite since the local height is 1 on GL₂(ℤₚ).

Here K is O(2) times the product of the GL₂(ℤₚ). The archimedean enveloping center
is expressed through its two generators for gl₂: the trace generator and the
quadratic Casimir ∑ᵢⱼ Eᵢⱼ Eⱼᵢ. The differential action differentiates
along right multiplication. The question about usage of terminology is separate
from the equivalence asserted by `main`.
-/

namespace OMA.S_mo_444172

open Matrix Filter
open scoped RestrictedProduct Matrix.Norms.Elementwise

noncomputable section

abbrev GL2 (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev Qp (p : Nat.Primes) := ℚ_[p.val]

def Kp (p : Nat.Primes) : Subgroup (GL2 (Qp p)) where
  carrier := { g | ∀ i j, ‖g i j‖ ≤ 1 ∧ ‖(g⁻¹) i j‖ ≤ 1 }
  one_mem' := by
    intro i j
    by_cases h : i = j <;> simp [h]
  mul_mem' := by
    intro a b ha hb
    have entry {u v : GL2 (Qp p)} (hu : ∀ i j, ‖u i j‖ ≤ 1)
        (hv : ∀ i j, ‖v i j‖ ≤ 1) (i j : Fin 2) : ‖(u * v) i j‖ ≤ 1 := by
      change ‖(u.val * v.val) i j‖ ≤ 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact (Padic.nonarchimedean _ _).trans (max_le
        (by rw [norm_mul]; exact mul_le_one₀ (hu _ _) (norm_nonneg _) (hv _ _))
        (by rw [norm_mul]; exact mul_le_one₀ (hu _ _) (norm_nonneg _) (hv _ _)))
    intro i j
    exact ⟨entry (fun i j => (ha i j).1) (fun i j => (hb i j).1) i j,
      by rw [_root_.mul_inv_rev]; exact entry (fun i j => (hb i j).2) (fun i j => (ha i j).2) i j⟩
  inv_mem' := by
    intro g hg i j
    simpa only [inv_inv] using (hg i j).symm

abbrev FiniteGL := Πʳ p : Nat.Primes, [GL2 (Qp p), Kp p]
abbrev AdelicGL := GL2 ℝ × FiniteGL

def diagonal (γ : GL2 ℚ) : AdelicGL :=
  (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) γ,
    ⟨fun p => Matrix.GeneralLinearGroup.map (Rat.castHom (Qp p)) γ, by
      classical
      have bound (q : ℚ) :
          ∀ᶠ p : Nat.Primes in cofinite, ‖(q : Qp p)‖ ≤ 1 := by
        apply Filter.Eventually.mono
          ((Set.finite_Iic q.den).preimage Subtype.val_injective.injOn).compl_mem_cofinite
        intro p hp
        let _ : Fact p.val.Prime := primeFact p
        exact Padic.norm_rat_le_one (p := p.val) (q := q)
          (fun hd => hp (Nat.le_of_dvd q.den_pos hd))
      have h : ∀ᶠ p : Nat.Primes in cofinite, ∀ i j : Fin 2,
          ‖((γ i j : ℚ) : Qp p)‖ ≤ 1 ∧ ‖(((γ⁻¹) i j : ℚ) : Qp p)‖ ≤ 1 := by
        simp only [Filter.eventually_all, Filter.eventually_and]
        exact fun i j => ⟨bound _, bound _⟩
      filter_upwards [h] with p hp
      let a := Matrix.GeneralLinearGroup.map (Rat.castHom (Qp p)) γ
      change ∀ i j, ‖a i j‖ ≤ 1 ∧ ‖(a⁻¹) i j‖ ≤ 1
      intro i j
      simpa only [a, ← Matrix.GeneralLinearGroup.map_inv, Matrix.GeneralLinearGroup.map_apply, Rat.coe_castHom]
        using hp i j⟩)

def entryHeight {R : Type} [CommRing R] [Norm R] (A : Matrix (Fin 2) (Fin 2) R) : ℝ :=
  max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖)

def height {R : Type} [CommRing R] [Norm R] (g : GL2 R) : ℝ :=
  max (entryHeight g.val) (entryHeight (g⁻¹).val)

def supHeight (g : AdelicGL) : ℝ :=
  max (height g.1) (⨆ p : Nat.Primes, height (g.2 p))

def prodHeight (g : AdelicGL) : ℝ :=
  height g.1 * ∏ᶠ p : Nat.Primes, height (g.2 p)

def ModerateSlice (f : AdelicGL → ℂ) : Prop :=
  ∀ x : FiniteGL, ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
    ∀ y : GL2 ℝ, ‖f (y, x)‖ ≤ C * height y ^ N

def ModerateSup (f : AdelicGL → ℂ) : Prop :=
  ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ g, ‖f g‖ ≤ C * supHeight g ^ N

def ModerateProd (f : AdelicGL → ℂ) : Prop :=
  ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ g, ‖f g‖ ≤ C * prodHeight g ^ N

def LeftInvariant (f : AdelicGL → ℂ) : Prop :=
  ∀ γ : GL2 ℚ, ∀ g, f (diagonal γ * g) = f g

def InK (k : AdelicGL) : Prop :=
  k.1.val.transpose * k.1.val = 1 ∧ ∀ p, k.2 p ∈ Kp p

def KFinite (f : AdelicGL → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ { h : AdelicGL → ℂ |
    ∃ k, InK k ∧ h = fun g => f (g * k) })

open Classical in
def extend (f : AdelicGL → ℂ) (x : FiniteGL) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if h : IsUnit A then f (h.unit, x) else 0

def Smooth (f : AdelicGL → ℂ) : Prop :=
  (∀ x, ContDiffOn ℝ ⊤ (extend f x) { A | IsUnit A }) ∧
  ∃ U : Subgroup FiniteGL, IsOpen (U : Set FiniteGL) ∧
    ∀ x y (u : FiniteGL), u ∈ U → f (y, x * u) = f (y, x)

def D (X : Matrix (Fin 2) (Fin 2) ℝ) (f : AdelicGL → ℂ) (g : AdelicGL) : ℂ :=
  deriv (fun t : ℝ => extend f g.2 (g.1.val * (1 + t • X))) 0

def E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single i j 1

def centralOp (b : Bool) (f : AdelicGL → ℂ) (g : AdelicGL) : ℂ :=
  if b then ∑ ij : Fin 2 × Fin 2, D (E ij.1 ij.2) (D (E ij.2 ij.1) f) g
  else ∑ i : Fin 2, D (E i i) f g

def ZFinite (f : AdelicGL → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun l : List Bool => l.foldr centralOp f)))

theorem main : ∀ f : AdelicGL → ℂ,
    LeftInvariant f → KFinite f → Smooth f → ZFinite f →
    (ModerateSlice f ↔ ModerateSup f) ∧ (ModerateSup f ↔ ModerateProd f) := by
  sorry

end

end OMA.S_mo_444172

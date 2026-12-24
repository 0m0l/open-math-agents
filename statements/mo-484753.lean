import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

namespace OMA.S_mo_484753

/-!
# Tornehave's theorem and tom Dieck's homomorphism (`mo-484753`)

Source: https://mathoverflow.net/questions/484753

MathOverflow question 484753 asks how Tornehave's theorem on orthogonal units of the Burnside
ring `A(G)^×` (represented via the equivariant `J`-homomorphism from `C_{O(V)}(G)` for real
orthogonal `G`-representations `V`) identifies explicitly with the tom Dieck homomorphism
`Θ : RO(G) → A(G)^×`, `V ↦ (H ↦ (-1)^{dim V^H})`, why `Θ` factors through `KO^{-1}_G(*)`, and
how to extract the real `G`-subrepresentation realizing a given orthogonal unit.

We formalize from first principles:
1. **Explicit identification of the equivariant `J`-homomorphism with tom Dieck's homomorphism**:
   For any finite-dimensional real orthogonal `G`-representation `V` and any `G`-equivariant
   orthogonal automorphism `T ∈ C_{O(V)}(G)`, the `(-1)`-eigenspace `V_- = ker(T + I)` is a
   `G`-invariant subspace of `V`, and for every subgroup `H ≤ G`, the fixed-point degree
   `det(T|_{V^H})` equals `(-1)^{dim_ℝ (V_-^H)} = Θ(V_-)(H)`.
2. **Converse realization**: For every orthogonal `G`-representation `V`, `-id_V ∈ C_{O(V)}(G)`
   has fixed-point determinant `Θ(V)(H)` for all `H ≤ G`.
3. **Homomorphism and `KO^{-1}_G(*)` factorization**: `Θ` is multiplicative under orthogonal
   direct sums, is `2`-torsion (`Θ(V ⊕ V) = 1`), and vanishes on every orthogonal
   `G`-representation admitting a `G`-equivariant complex structure `J` (`J² = -I`), explaining
   why `Θ` factors through the `𝔽₂`-space of real-type representations.
4. **Explicit surjectivity for `G = C₂`**: Every sign assignment `u : Subgroup C2 → {±1}`
   (i.e. every unit of the Burnside ring `A(C₂)^× ≅ (ℤ/2ℤ)²`) lies in the image of `Θ`.
-/

/-- A finite-dimensional real orthogonal representation of a group `G` on `Fin n → ℝ`
with the standard Euclidean inner product `dotProduct`. -/
structure OrthogonalRep (G : Type) [Group G] (n : ℕ) where
  ρ : G →* ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  isOrth : ∀ (g : G) (x y : Fin n → ℝ), dotProduct (ρ g x) (ρ g y) = dotProduct x y

/-- The `H`-fixed-point subspace `V^H` of an orthogonal `G`-representation `V`. -/
def fixedSubspace {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n) (H : Subgroup G) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := { x | ∀ h ∈ H, V.ρ h x = x }
  add_mem' {x y} hx hy h hh := by rw [map_add, hx h hh, hy h hh]
  zero_mem' h _ := map_zero (V.ρ h)
  smul_mem' c {x} hx h hh := by rw [map_smul, hx h hh]

/-- The tom Dieck homomorphism value `Θ(V)(H) = (-1)^{dim_ℝ V^H} ∈ {±1}`. -/
noncomputable def tomDieckSign {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (H : Subgroup G) : ℤ :=
  (-1 : ℤ) ^ Module.finrank ℝ (fixedSubspace V H)

/-- An element of `C_{O(V)}(G)`: a `G`-equivariant orthogonal automorphism of `V`. -/
structure EquivOrthAut {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n) where
  toLinearMap : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)
  isOrth : ∀ x y : Fin n → ℝ, dotProduct (toLinearMap x) (toLinearMap y) = dotProduct x y
  comm : ∀ (g : G) (x : Fin n → ℝ), toLinearMap (V.ρ g x) = V.ρ g (toLinearMap x)

/-- Restriction of a `G`-equivariant orthogonal automorphism `T` to the fixed-point subspace `V^H`. -/
def fixedRestriction {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (T : EquivOrthAut V) (H : Subgroup G) :
    fixedSubspace V H →ₗ[ℝ] fixedSubspace V H where
  toFun x := ⟨T.toLinearMap x.1, fun h hh => by rw [← T.comm h x.1, x.2 h hh]⟩
  map_add' x y := Subtype.ext (map_add T.toLinearMap x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul T.toLinearMap c x.1)

/-- The `(-1)`-eigenspace `V_- = ker(T + I)` of `T ∈ C_{O(V)}(G)`. -/
def negOneEigenspace {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (T : EquivOrthAut V) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (T.toLinearMap + LinearMap.id)

/-- The `H`-fixed-point subspace `(V_-)^H = ker(T + I) ∩ V^H`. -/
def negOneFixedSubspace {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n)
    (T : EquivOrthAut V) (H : Subgroup G) : Submodule ℝ (Fin n → ℝ) :=
  negOneEigenspace V T ⊓ fixedSubspace V H

/-- The central involution `-id_V ∈ C_{O(V)}(G)`. -/
def negIdAut {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n) : EquivOrthAut V where
  toLinearMap := -LinearMap.id
  isOrth x y := by
    simp only [LinearMap.neg_apply, LinearMap.id_apply, neg_dotProduct, dotProduct_neg, neg_neg]
  comm g x := by
    simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg]

/-- Orthogonal direct sum `V ⊕ W` of two orthogonal `G`-representations on `Fin (n + m) → ℝ`. -/
def directSumRep {G : Type} [Group G] {n m : ℕ}
    (V : OrthogonalRep G n) (W : OrthogonalRep G m) : OrthogonalRep G (n + m) where
  ρ :=
    { toFun := fun g =>
        { toFun := fun x i =>
            if h : i.1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨i.1, h⟩
            else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨i.1 - n, by omega⟩
          map_add' := fun x y => by
            ext i
            by_cases h : i.1 < n
            · simp only [h, ↓reduceDIte, Pi.add_apply]
              have hadd : (fun j : Fin n => x (Fin.castAdd m j) + y (Fin.castAdd m j)) =
                  (fun j => x (Fin.castAdd m j)) + (fun j => y (Fin.castAdd m j)) := rfl
              rw [hadd, map_add, Pi.add_apply]
            · simp only [h, ↓reduceDIte, Pi.add_apply]
              have hadd : (fun j : Fin m => x (Fin.natAdd n j) + y (Fin.natAdd n j)) =
                  (fun j => x (Fin.natAdd n j)) + (fun j => y (Fin.natAdd n j)) := rfl
              rw [hadd, map_add, Pi.add_apply]
          map_smul' := fun c x => by
            ext i
            by_cases h : i.1 < n
            · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
              have hsm : (fun j : Fin n => c • x (Fin.castAdd m j)) =
                  c • (fun j => x (Fin.castAdd m j)) := rfl
              rw [hsm, map_smul, Pi.smul_apply]
            · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
              have hsm : (fun j : Fin m => c • x (Fin.natAdd n j)) =
                  c • (fun j => x (Fin.natAdd n j)) := rfl
              rw [hsm, map_smul, Pi.smul_apply] }
      map_one' := by
        apply LinearMap.ext
        intro x
        funext i
        change (if h : i.1 < n then V.ρ 1 (fun j => x (Fin.castAdd m j)) ⟨i.1, h⟩
          else W.ρ 1 (fun j => x (Fin.natAdd n j)) ⟨i.1 - n, by omega⟩) = x i
        by_cases h : i.1 < n
        · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply]
          rfl
        · simp only [h, ↓reduceDIte, map_one, Module.End.one_apply]
          congr 1
          ext
          dsimp [Fin.natAdd]
          omega
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext
        intro x
        funext i
        change (if h : i.1 < n then V.ρ (g₁ * g₂) (fun j => x (Fin.castAdd m j)) ⟨i.1, h⟩
          else W.ρ (g₁ * g₂) (fun j => x (Fin.natAdd n j)) ⟨i.1 - n, by omega⟩) =
          (if h : i.1 < n then
            V.ρ g₁ (fun j =>
              if hj : (Fin.castAdd m j).1 < n then
                V.ρ g₂ (fun k => x (Fin.castAdd m k)) ⟨(Fin.castAdd m j).1, hj⟩
              else W.ρ g₂ (fun k => x (Fin.natAdd n k)) ⟨(Fin.castAdd m j).1 - n, by omega⟩) ⟨i.1, h⟩
          else
            W.ρ g₁ (fun j =>
              if hj : (Fin.natAdd n j).1 < n then
                V.ρ g₂ (fun k => x (Fin.castAdd m k)) ⟨(Fin.natAdd n j).1, hj⟩
              else W.ρ g₂ (fun k => x (Fin.natAdd n k)) ⟨(Fin.natAdd n j).1 - n, by omega⟩) ⟨i.1 - n, by omega⟩)
        by_cases h : i.1 < n
        · simp only [h, ↓reduceDIte, map_mul, Module.End.mul_apply]
          have h1 : (fun j : Fin n =>
              if hj : (Fin.castAdd m j).1 < n then
                V.ρ g₂ (fun k => x (Fin.castAdd m k)) ⟨(Fin.castAdd m j).1, hj⟩
              else W.ρ g₂ (fun k => x (Fin.natAdd n k)) ⟨(Fin.castAdd m j).1 - n, by omega⟩) =
              V.ρ g₂ (fun k => x (Fin.castAdd m k)) := by
            funext j
            simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
          rw [h1]
        · simp only [h, ↓reduceDIte, map_mul, Module.End.mul_apply]
          have h2 : (fun j : Fin m =>
              if hj : (Fin.natAdd n j).1 < n then
                V.ρ g₂ (fun k => x (Fin.castAdd m k)) ⟨(Fin.natAdd n j).1, hj⟩
              else W.ρ g₂ (fun k => x (Fin.natAdd n k)) ⟨(Fin.natAdd n j).1 - n, by omega⟩) =
              W.ρ g₂ (fun k => x (Fin.natAdd n k)) := by
            funext j
            have hnot : ¬ (Fin.natAdd n j).1 < n := by simp [Fin.natAdd]
            simp only [hnot, ↓reduceDIte]
            have heq : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin m) = j := by
              ext; simp [Fin.natAdd]
            rw [heq]
          rw [h2] }
  isOrth g x y := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hL : (∑ i : Fin n,
        (if h : (Fin.castAdd m i).1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨(Fin.castAdd m i).1, h⟩
         else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨(Fin.castAdd m i).1 - n, by omega⟩) *
        (if h : (Fin.castAdd m i).1 < n then V.ρ g (fun j => y (Fin.castAdd m j)) ⟨(Fin.castAdd m i).1, h⟩
         else W.ρ g (fun j => y (Fin.natAdd n j)) ⟨(Fin.castAdd m i).1 - n, by omega⟩)) =
        ∑ i : Fin n, x (Fin.castAdd m i) * y (Fin.castAdd m i) := by
      have h1 : ∀ i : Fin n,
          (if h : (Fin.castAdd m i).1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨(Fin.castAdd m i).1, h⟩
           else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨(Fin.castAdd m i).1 - n, by omega⟩) *
          (if h : (Fin.castAdd m i).1 < n then V.ρ g (fun j => y (Fin.castAdd m j)) ⟨(Fin.castAdd m i).1, h⟩
           else W.ρ g (fun j => y (Fin.natAdd n j)) ⟨(Fin.castAdd m i).1 - n, by omega⟩) =
          V.ρ g (fun j => x (Fin.castAdd m j)) i * V.ρ g (fun j => y (Fin.castAdd m j)) i := by
        intro i
        simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]
      simp_rw [h1]
      exact V.isOrth g _ _
    have hR : (∑ i : Fin m,
        (if h : (Fin.natAdd n i).1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨(Fin.natAdd n i).1, h⟩
         else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨(Fin.natAdd n i).1 - n, by omega⟩) *
        (if h : (Fin.natAdd n i).1 < n then V.ρ g (fun j => y (Fin.castAdd m j)) ⟨(Fin.natAdd n i).1, h⟩
         else W.ρ g (fun j => y (Fin.natAdd n j)) ⟨(Fin.natAdd n i).1 - n, by omega⟩)) =
        ∑ i : Fin m, x (Fin.natAdd n i) * y (Fin.natAdd n i) := by
      have h2 : ∀ i : Fin m,
          (if h : (Fin.natAdd n i).1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨(Fin.natAdd n i).1, h⟩
           else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨(Fin.natAdd n i).1 - n, by omega⟩) *
          (if h : (Fin.natAdd n i).1 < n then V.ρ g (fun j => y (Fin.castAdd m j)) ⟨(Fin.natAdd n i).1, h⟩
           else W.ρ g (fun j => y (Fin.natAdd n j)) ⟨(Fin.natAdd n i).1 - n, by omega⟩) =
          W.ρ g (fun j => x (Fin.natAdd n j)) i * W.ρ g (fun j => y (Fin.natAdd n j)) i := by
        intro i
        have hnot : ¬ (Fin.natAdd n i).1 < n := by simp [Fin.natAdd]
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨(Fin.natAdd n i).1 - n, by omega⟩ : Fin m) = i := by
          ext; simp [Fin.natAdd]
        rw [heq]
      simp_rw [h2]
      exact W.isOrth g _ _
    rw [hL, hR]

/-- A `G`-equivariant complex structure `J` (`J² = -I`) on an orthogonal `G`-representation `V`. -/
def HasEquivComplexStructure {G : Type} [Group G] {n : ℕ} (V : OrthogonalRep G n) : Prop :=
  ∃ J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
    J.comp J = -LinearMap.id ∧ ∀ (g : G) (x : Fin n → ℝ), J (V.ρ g x) = V.ρ g (J x)

/-- The cyclic group `C₂` of order 2. -/
inductive C2 : Type
  | one
  | neg
  deriving DecidableEq

instance : Group C2 where
  one := C2.one
  mul a b := match a, b with
    | C2.one, x => x
    | x, C2.one => x
    | C2.neg, C2.neg => C2.one
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- Main theorem for `mo-484753`:
1. For every orthogonal `G`-representation `V` and every `T ∈ C_{O(V)}(G)`, the `(-1)`-eigenspace
   `V_- = ker(T + I)` is `G`-invariant and `det(T|_{V^H}) = (-1)^{dim_ℝ (V_-^H)}` for all `H ≤ G`.
2. Conversely, `det((-id_V)|_{V^H}) = Θ(V)(H)` for all `H ≤ G`.
3. `Θ` is multiplicative under orthogonal direct sums, `2`-torsion (`Θ(V ⊕ V) = 1`), and trivial
   on every representation admitting a `G`-equivariant complex structure.
4. For `G = C₂`, `Θ` surjects onto all sign assignments `Subgroup C2 → {±1}` (`A(C₂)^×`). -/
theorem main :
    (∀ (G : Type) [Group G] (n : ℕ) (V : OrthogonalRep G n) (T : EquivOrthAut V),
      (∀ (g : G) (x : Fin n → ℝ), x ∈ negOneEigenspace V T → V.ρ g x ∈ negOneEigenspace V T) ∧
      (∀ (H : Subgroup G),
        LinearMap.det (fixedRestriction V T H) =
          (-1 : ℝ) ^ Module.finrank ℝ (negOneFixedSubspace V T H))) ∧
    (∀ (G : Type) [Group G] (n : ℕ) (V : OrthogonalRep G n) (H : Subgroup G),
      LinearMap.det (fixedRestriction V (negIdAut V) H) = ((tomDieckSign V H : ℤ) : ℝ)) ∧
    (∀ (G : Type) [Group G] (n m : ℕ) (V : OrthogonalRep G n) (W : OrthogonalRep G m)
      (H : Subgroup G),
      tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H) ∧
    (∀ (G : Type) [Group G] (n : ℕ) (V : OrthogonalRep G n) (H : Subgroup G),
      tomDieckSign (directSumRep V V) H = 1) ∧
    (∀ (G : Type) [Group G] (n : ℕ) (V : OrthogonalRep G n),
      HasEquivComplexStructure V → ∀ (H : Subgroup G), tomDieckSign V H = 1) ∧
    (∀ (u : Subgroup C2 → ℤ), (∀ H, u H = 1 ∨ u H = -1) →
      ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H : Subgroup C2, tomDieckSign V H = u H) := by
  sorry

end OMA.S_mo_484753

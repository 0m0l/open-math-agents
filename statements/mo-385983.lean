import Mathlib

/-!
# Symmetric-Space Curvature, the e_8 = so(16) ⊕ Δ_16^+ Decomposition, and S^64 Transitive Groups

Source: https://mathoverflow.net/questions/385983
This formalization captures the exact algebraic and representation-theoretic facts from John
Baez's question and Sebastian Goette's / commenter remarks about maximal totally geodesic spheres
in the 128-dimensional compact Riemannian symmetric space `EVIII = E_8 / Spin(16)`:
1. Dimension arithmetic for `(O ⊗ O)P^2`: `dim(O ⊗ O) = 64`, `dim so(16) = 120`, `dim Δ_16^+ = 128`,
   `dim so(16) + dim Δ_16^+ = 248 = dim E_8`, `dim EVI = 133 - (3 + 66) = 64`.
2. Curvature tensor of a compact symmetric pair `(g, k, p)`: for any Lie algebra `g` with
   `ad`-invariant bilinear form `⟨·, ·⟩`, `R4 u v w x = ⟨[u, v], [w, x]⟩` satisfies skew-symmetry
   in `(u, v)` and `(w, x)`, pair symmetry, and the first Bianchi identity (from Jacobi).
3. Explicit Clifford-algebra construction of the half-spinor space `Δ_16^+` (`dim 128`) inside
   `ℂ^(Fin 8 → Bool)` (`dim 256`) using `Cl(16, ℂ)` bivectors `b_{ij}` (`i, j : Fin 16`):
   the chirality operator `Γ` (`Γ u = (-1)^{popcount u} u`) satisfies `Γ^2 = 1`, anticommutes
   with every `γ_i`, and commutes with every `b_{ij}`, so `b_{ij}` preserves `Δ_16^+` (exact
   `so(16)` Lie bracket, skew-Hermitian).
4. Defining the `so(16)`-equivariant bracket `sBracket s1 s2 (i, j) = ⟨s1, b_{ij} s2⟩` from
   `Δ_16^+ × Δ_16^+` to skew-symmetric `16 × 16` matrices, the symmetric-space curvature form
   `⟨sBracket s1 s2, sBracket s3 s4⟩` fails to have constant-curvature form on `Δ_16^+` (witnessed
   by the orthonormal pair `|00000000⟩` and `|11111111⟩`, whose bracket vanishes because every
   bivector flips at most 2 bits).
5. Reducibility subtlety on Comment 5 (codimension-1 totally geodesic sphere): in the reducible
   symmetric pair `(ℝ ⊕ so(n+1)) = so(n) ⊕ (ℝ ⊕ ℝ^n)` modeling `S^1 × S^n` (`n ≥ 2`), the
   codimension-1 subspace `0 × ℝ^n` is a Lie triple system of constant curvature `1`, yet the
   ambient space does not have constant curvature (`R4(e_0, e_1, e_0, e_1) = 0 ≠ 1`).
6. Simons-thesis rank exclusion (Comment 4): none of the listed transitive-on-sphere compact
   groups (`SO(m)` on `S^{m-1}` of rank `m / 2`, `SU(m)` on `S^{2m-1}`, `Sp(m)` / `Sp(m)·Sp(1)`
   on `S^{4m-1}`, `G_2` on `S^6`, `Spin(7)` on `S^7`, `Spin(9)` on `S^{15}`) both acts transitively
   on `S^64` and has rank `≤ 8`.

Not formalized here: the full Jacobi identity for `e_8` (which requires the Fierz identity on
`Δ_16^+`), the Riemannian symmetric space classification, and Berger/Simons holonomy theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_385983

/-- Configuration space of size `2^8 = 256` for the Dirac spinor representation of `Cl(16, ℂ)`. -/
abbrev Bits8 := Fin 8 → Bool

/-- Parity (number of `true` bits mod 2) defining the chirality splitting `Δ_16^+ ⊕ Δ_16^-`. -/
def bitParity (u : Bits8) : Bool :=
  (Finset.univ.filter (fun k : Fin 8 => u k = true)).card % 2 == 1

/-- Positive-chirality half-spinor subspace `Δ_16^+` (`dim 128`). -/
def spinPlus : Submodule ℂ (Bits8 → ℂ) where
  carrier := {ψ | ∀ u : Bits8, bitParity u = true → ψ u = 0}
  add_mem' h1 h2 u hu := by simp [h1 u hu, h2 u hu]
  zero_mem' u _ := rfl
  smul_mem' c ψ h u hu := by simp [h u hu]

/-- Explicit Jordan-Wigner matrix `γ_i` for `i : Fin 16` acting on `ℂ^(Fin 8 → Bool)`. -/
noncomputable def gamma16 (i : Fin 16) : Matrix Bits8 Bits8 ℂ :=
  fun u v =>
    let k : Fin 8 := ⟨i.1 / 2, by omega⟩
    let sgn : ℂ := ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => j.1 < k.1),
      (if v j then (-1 : ℂ) else 1)
    if ∀ j : Fin 8, j ≠ k → u j = v j then
      if i.1 % 2 = 0 then
        if u k = !v k then sgn else 0
      else
        if u k = !v k then sgn * (if v k then -Complex.I else Complex.I) else 0
    else 0

/-- Bivector `b_{ij} = (γ_i γ_j - γ_j γ_i) / 4` generating the spin representation of `so(16)`. -/
noncomputable def biv16 (i j : Fin 16) : Matrix Bits8 Bits8 ℂ :=
  ((1 : ℂ) / 4) • (gamma16 i * gamma16 j - gamma16 j * gamma16 i)

/-- Standard Hermitian inner product on `Bits8 → ℂ`. -/
noncomputable def spinDot (ψ φ : Bits8 → ℂ) : ℂ :=
  ∑ u : Bits8, star (ψ u) * φ u

/-- Bracket `[ψ, φ] ∈ so(16, ℂ)` with `(i, j)`-entry `⟨ψ, b_{ij} φ⟩`. -/
noncomputable def sBracket (ψ φ : Bits8 → ℂ) : Matrix (Fin 16) (Fin 16) ℂ :=
  fun i j => spinDot ψ ((biv16 i j).mulVec φ)

/-- Hilbert-Schmidt inner product `-tr(A * B) / 2` on skew-symmetric matrices. -/
noncomputable def soInner (A B : Matrix (Fin 16) (Fin 16) ℂ) : ℂ :=
  ∑ i : Fin 16, ∑ j : Fin 16, A i j * B i j

/-- Symmetric-space curvature 4-tensor `⟨[u, v], [w, x]⟩` on `Δ_16^+`. -/
noncomputable def eviiiR4 (s1 s2 s3 s4 : Bits8 → ℂ) : ℂ :=
  soInner (sBracket s1 s2) (sBracket s3 s4)

/-- Compact Lie groups listed in Comment 4 of MO 385983 as Simons candidates. -/
inductive SimonsGroup
  | SO (m : ℕ)
  | SU (m : ℕ)
  | Sp (m : ℕ)
  | SpSp1 (m : ℕ)
  | G2
  | Spin7
  | Spin9

/-- Sphere dimension on which each Simons candidate acts transitively (with standard action). -/
def sphereDim : SimonsGroup → ℕ
  | .SO m => m - 1
  | .SU m => 2 * m - 1
  | .Sp m => 4 * m - 1
  | .SpSp1 m => 4 * m - 1
  | .G2 => 6
  | .Spin7 => 7
  | .Spin9 => 15

/-- Rank of each Simons candidate group. -/
def groupRank : SimonsGroup → ℕ
  | .SO m => m / 2
  | .SU m => m - 1
  | .Sp m => m
  | .SpSp1 m => m + 1
  | .G2 => 2
  | .Spin7 => 3
  | .Spin9 => 4

theorem main : ∀ (i j k l : Fin 16) (ψ φ : Bits8 → ℂ),
    (8 * 8 = 64 ∧ 16 * 15 / 2 = 120 ∧ 120 + 128 = 248 ∧ 133 - (3 + 66) = 64) ∧
    (∀ (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
      (ip : L →ₗ[R] L →ₗ[R] R)
      (_ : ∀ x y z : L, ip ⁅x, y⁆ z + ip y ⁅x, z⁆ = 0)
      (_ : ∀ x y : L, ip x y = ip y x)
      (u v w x : L),
      ip ⁅u, v⁆ ⁅w, x⁆ = -ip ⁅v, u⁆ ⁅w, x⁆ ∧
      ip ⁅u, v⁆ ⁅w, x⁆ = ip ⁅w, x⁆ ⁅u, v⁆ ∧
      ip ⁅u, v⁆ ⁅w, x⁆ + ip ⁅v, w⁆ ⁅u, x⁆ + ip ⁅w, u⁆ ⁅v, x⁆ = 0) ∧
    Module.finrank ℂ spinPlus = 128 ∧
    (ψ ∈ spinPlus → (biv16 i j).mulVec ψ ∈ spinPlus) ∧
    (biv16 i j * biv16 k l - biv16 k l * biv16 i j =
      (if j = k then (1 : ℂ) else 0) • biv16 i l -
      (if j = l then (1 : ℂ) else 0) • biv16 i k -
      (if i = k then (1 : ℂ) else 0) • biv16 j l +
      (if i = l then (1 : ℂ) else 0) • biv16 j k) ∧
    ((biv16 i j).conjTranspose = -biv16 i j) ∧
    (sBracket ψ φ).transpose = -sBracket ψ φ ∧
    (∃ s1 s2 : Bits8 → ℂ,
      s1 ∈ spinPlus ∧ s2 ∈ spinPlus ∧
      spinDot s1 s1 = 1 ∧ spinDot s2 s2 = 1 ∧ spinDot s1 s2 = 0 ∧
      ¬ ∃ C : ℂ, C ≠ 0 ∧ eviiiR4 s1 s2 s1 s2 = C * (spinDot s1 s1 * spinDot s2 s2 - spinDot s1 s2 * spinDot s2 s1)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ (R4 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ),
        (∀ u v w x, R4 u v w x =
          (∑ a : Fin n, u a.succ * w a.succ) * (∑ b : Fin n, v b.succ * x b.succ) -
          (∑ a : Fin n, u a.succ * x a.succ) * (∑ b : Fin n, v b.succ * w b.succ)) ∧
        (∀ u v w x, u 0 = 0 → v 0 = 0 → w 0 = 0 → x 0 = 0 →
          R4 u v w x = (∑ a : Fin (n + 1), u a * w a) * (∑ b : Fin (n + 1), v b * x b) -
            (∑ a : Fin (n + 1), u a * x a) * (∑ b : Fin (n + 1), v b * w b)) ∧
        (¬ ∃ C : ℝ, ∀ u v w x,
          R4 u v w x = C * ((∑ a : Fin (n + 1), u a * w a) * (∑ b : Fin (n + 1), v b * x b) -
            (∑ a : Fin (n + 1), u a * x a) * (∑ b : Fin (n + 1), v b * w b)))) ∧
    (∀ g : SimonsGroup, ¬ (sphereDim g = 64 ∧ groupRank g ≤ 8)) := by
  sorry

end OMA.S_mo_385983

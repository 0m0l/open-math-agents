import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Relative Reidemeister Torsion (MathOverflow 513380)

Formalizes the algebraic and simple-homotopy foundations of relative Reidemeister
torsion (Milnor 1961, Milnor 1966, Whitehead, Chapman 1974):
1. Well-definedness (contraction independence) and invertibility of Reidemeister
   torsion for 4-term acyclic based chain complexes over an arbitrary commutative ring.
2. Whitehead-Milnor multiplicativity in based short exact sequences
   `0 -> C' -> C -> C'' -> 0`.
3. Invariance under arbitrary finite sequences of elementary `(k, k+1)`-cell
   expansions and collapses modulo trivial units, and the resulting relative
   CW-pair invariance theorem (showing relative Reidemeister torsion is a
   simple-homotopy / topological invariant of finite CW-pairs).
4. Explicit separation of the homotopy-equivalent 3-dimensional lens spaces
   `L(7, 1)` and `L(7, 2)` via their twisted cellular chain complexes over
   `ZMod 29` at the primitive 7th root of unity `7`, proving that they are not
   simple-homotopy equivalent modulo trivial units `{± 7^k}`.
-/

namespace OMA.S_mo_513380

/-- A finite 4-term based chain complex `0 -> C₃ -> C₂ -> C₁ -> C₀ -> 0` of
finitely generated free `R`-modules with vanishing Euler characteristic
`n₀ + n₂ = n₁ + n₃`. -/
structure BasedComplex4 (R : Type*) [CommRing R] where
  n₀ : Nat
  n₁ : Nat
  n₂ : Nat
  n₃ : Nat
  hchi : n₀ + n₂ = n₁ + n₃
  d₁ : Matrix (Fin n₀) (Fin n₁) R
  d₂ : Matrix (Fin n₁) (Fin n₂) R
  d₃ : Matrix (Fin n₂) (Fin n₃) R
  d₁₂ : d₁ * d₂ = 0
  d₂₃ : d₂ * d₃ = 0

/-- A chain contraction `Γ` witnessing acyclicity of a 4-term based chain complex:
`d ∘ Γ + Γ ∘ d = id` in every degree. -/
structure ChainContraction {R : Type*} [CommRing R] (C : BasedComplex4 R) where
  Γ₀ : Matrix (Fin C.n₁) (Fin C.n₀) R
  Γ₁ : Matrix (Fin C.n₂) (Fin C.n₁) R
  Γ₂ : Matrix (Fin C.n₃) (Fin C.n₂) R
  h₀ : C.d₁ * Γ₀ = 1
  h₁ : Γ₀ * C.d₁ + C.d₂ * Γ₁ = 1
  h₂ : Γ₁ * C.d₂ + C.d₃ * Γ₂ = 1
  h₃ : Γ₂ * C.d₃ = 1

/-- Canonical bijection between the even-degree cell basis `Fin n₀ ⊕ Fin n₂` and
the odd-degree cell basis `Fin n₁ ⊕ Fin n₃` induced by `n₀ + n₂ = n₁ + n₃`. -/
def evenToOddEquiv {R : Type*} [CommRing R] (C : BasedComplex4 R) :
    (Fin C.n₀ ⊕ Fin C.n₂) ≃ (Fin C.n₁ ⊕ Fin C.n₃) :=
  (finSumFinEquiv.trans (Equiv.cast (congrArg Fin C.hchi))).trans finSumFinEquiv.symm

/-- The square odd-to-even contraction operator `(d + Γ)_odd : C_odd -> C_even`
reindexed to a square matrix on `Fin C.n₀ ⊕ Fin C.n₂`. -/
def torsionMatrix {R : Type*} [CommRing R] (C : BasedComplex4 R) (Γ : ChainContraction C) :
    Matrix (Fin C.n₀ ⊕ Fin C.n₂) (Fin C.n₀ ⊕ Fin C.n₂) R :=
  (Matrix.fromBlocks C.d₁ 0 Γ.Γ₁ C.d₃).submatrix id (evenToOddEquiv C)

/-- The Reidemeister torsion `τ(C, Γ) = det((d + Γ)_odd) ∈ R`. -/
noncomputable def reidemeisterTorsion {R : Type*} [CommRing R]
    (C : BasedComplex4 R) (Γ : ChainContraction C) : R :=
  (torsionMatrix C Γ).det

/-- A based short exact sequence `0 -> C' -> C -> C'' -> 0` of 4-term based chain
complexes with compatible bases `C_k = C'_k ⊕ C''_k` and upper-triangular
differentials `d_k = [[d'_k, φ_k], [0, d''_k]]`. -/
structure BasedSES {R : Type*} [CommRing R] (C' C'' : BasedComplex4 R) where
  φ₁ : Matrix (Fin C'.n₀) (Fin C''.n₁) R
  φ₂ : Matrix (Fin C'.n₁) (Fin C''.n₂) R
  φ₃ : Matrix (Fin C'.n₂) (Fin C''.n₃) R
  h₁₂ : C'.d₁ * φ₂ + φ₁ * C''.d₂ = 0
  h₂₃ : C'.d₂ * φ₃ + φ₂ * C''.d₃ = 0

/-- The total 4-term based chain complex `C` of a based short exact sequence
`0 -> C' -> C -> C'' -> 0`. -/
def BasedSES.total {R : Type*} [CommRing R] {C' C'' : BasedComplex4 R}
    (S : BasedSES C' C'') : BasedComplex4 R where
  n₀ := C'.n₀ + C''.n₀
  n₁ := C'.n₁ + C''.n₁
  n₂ := C'.n₂ + C''.n₂
  n₃ := C'.n₃ + C''.n₃
  hchi := by
    have h1 := C'.hchi
    have h2 := C''.hchi
    omega
  d₁ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₁ S.φ₁ 0 C''.d₁)
  d₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₂ S.φ₂ 0 C''.d₂)
  d₃ := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C'.d₃ S.φ₃ 0 C''.d₃)
  d₁₂ := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, C'.d₁₂, C''.d₁₂, S.h₁₂]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]; rfl
  d₂₃ := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, C'.d₂₃, C''.d₂₃, S.h₂₃]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromBlocks_zero]; rfl

/-- Elementary acyclic complex concentrated in adjacent degrees `(k, k+1)` with
boundary isomorphism given by a unit `u : Rˣ` (representing an elementary cellular
expansion attaching a `(k, k+1)`-cell pair). -/
def elemComplex (R : Type*) [CommRing R] (k : Fin 3) (u : Rˣ) : BasedComplex4 R :=
  match k with
  | ⟨0, _⟩ =>
    { n₀ := 1, n₁ := 1, n₂ := 0, n₃ := 0
      hchi := rfl
      d₁ := Matrix.of (fun _ _ => u.1)
      d₂ := 0
      d₃ := 0
      d₁₂ := Matrix.mul_zero _
      d₂₃ := Matrix.mul_zero _ }
  | ⟨1, _⟩ =>
    { n₀ := 0, n₁ := 1, n₂ := 1, n₃ := 0
      hchi := rfl
      d₁ := 0
      d₂ := Matrix.of (fun _ _ => u.1)
      d₃ := 0
      d₁₂ := Matrix.zero_mul _
      d₂₃ := Matrix.mul_zero _ }
  | ⟨2, _⟩ =>
    { n₀ := 0, n₁ := 0, n₂ := 1, n₃ := 1
      hchi := rfl
      d₁ := 0
      d₂ := 0
      d₃ := Matrix.of (fun _ _ => u.1)
      d₁₂ := Matrix.mul_zero _
      d₂₃ := Matrix.zero_mul _ }

/-- A subgroup of trivial units in `R` (containing `±1`, closed under
multiplication and unit inverses), modelling `± α(π₁(X)) ⊆ Rˣ`. -/
structure TrivialUnits (R : Type*) [CommRing R] where
  mem : R → Prop
  one_mem : mem 1
  neg_one_mem : mem (-1)
  mul_mem : ∀ {a b : R}, mem a → mem b → mem (a * b)
  inv_mem : ∀ (u : Rˣ), mem u.1 → mem u⁻¹.1

/-- Simple homotopy equivalence of 4-term based chain complexes modulo trivial
units `U`: the equivalence relation generated by elementary `(k, k+1)`-cell
expansions (and their inverses, elementary collapses) with incidence unit in `U`. -/
inductive SimpleHomotopyEquiv {R : Type*} [CommRing R] (U : TrivialUnits R) :
    BasedComplex4 R → BasedComplex4 R → Prop
  | refl (C : BasedComplex4 R) : SimpleHomotopyEquiv U C C
  | symm {C₁ C₂ : BasedComplex4 R} :
      SimpleHomotopyEquiv U C₁ C₂ → SimpleHomotopyEquiv U C₂ C₁
  | trans {C₁ C₂ C₃ : BasedComplex4 R} :
      SimpleHomotopyEquiv U C₁ C₂ → SimpleHomotopyEquiv U C₂ C₃ → SimpleHomotopyEquiv U C₁ C₃
  | expand (C : BasedComplex4 R) (k : Fin 3) (u : Rˣ) (hu : U.mem u.1)
      (S : BasedSES C (elemComplex R k u)) :
      SimpleHomotopyEquiv U C S.total

/-- The 4-term twisted cellular chain complex of the 3-dimensional lens space
`L(7, q)` under the nontrivial representation `α : Z/7Z -> (ZMod 29)ˣ` sending
the generator `t` to the primitive 7th root of unity `7 ∈ ZMod 29` (where the
norm `1 + 7 + 7² + 7³ + 7⁴ + 7⁵ + 7⁶ = 0` in `ZMod 29`). -/
def lensComplex (q : Nat) : BasedComplex4 (ZMod 29) where
  n₀ := 1
  n₁ := 1
  n₂ := 1
  n₃ := 1
  hchi := rfl
  d₁ := Matrix.of (fun _ _ => (7 : ZMod 29) ^ q - 1)
  d₂ := 0
  d₃ := Matrix.of (fun _ _ => (7 : ZMod 29) - 1)
  d₁₂ := Matrix.mul_zero _
  d₂₃ := Matrix.zero_mul _

/-- The trivial-unit subgroup `± ⟨7⟩ ⊆ (ZMod 29)ˣ` of order 14 generated by `-1`
and the primitive 7th root of unity `7 ∈ ZMod 29`. -/
def lensTrivialUnits : TrivialUnits (ZMod 29) where
  mem x := ∃ k : Fin 7, x = (7 : ZMod 29) ^ k.val ∨ x = -((7 : ZMod 29) ^ k.val)
  one_mem := ⟨⟨0, by decide⟩, Or.inl rfl⟩
  neg_one_mem := ⟨⟨0, by decide⟩, Or.inr rfl⟩
  mul_mem := by
    intro a b ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨⟨(k₁.val + k₂.val) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hpow : ∀ m n : Fin 7,
        (7 : ZMod 29) ^ m.val * (7 : ZMod 29) ^ n.val = (7 : ZMod 29) ^ ((m.val + n.val) % 7) := by
      decide
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
    · exact Or.inl (hpow k₁ k₂)
    · exact Or.inr (by rw [mul_neg, hpow k₁ k₂])
    · exact Or.inr (by rw [neg_mul, hpow k₁ k₂])
    · exact Or.inl (by rw [neg_mul_neg, hpow k₁ k₂])
  inv_mem := by
    intro u ⟨k, hk⟩
    refine ⟨⟨(7 - k.val) % 7, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hinv : ∀ m : Fin 7,
        (7 : ZMod 29) ^ m.val * (7 : ZMod 29) ^ ((7 - m.val) % 7) = 1 := by
      decide
    rcases hk with hpos | hneg
    · left
      have hmul : u.1 * (7 : ZMod 29) ^ ((7 - k.val) % 7) = 1 := by rw [hpos]; exact hinv k
      calc u⁻¹.1 = u⁻¹.1 * 1 := (mul_one _).symm
        _ = u⁻¹.1 * (u.1 * (7 : ZMod 29) ^ ((7 - k.val) % 7)) := by rw [hmul]
        _ = (u⁻¹.1 * u.1) * (7 : ZMod 29) ^ ((7 - k.val) % 7) := (mul_assoc _ _ _).symm
        _ = 1 * (7 : ZMod 29) ^ ((7 - k.val) % 7) := by rw [u.inv_mul]
        _ = (7 : ZMod 29) ^ ((7 - k.val) % 7) := one_mul _
    · right
      have hmul : u.1 * -((7 : ZMod 29) ^ ((7 - k.val) % 7)) = 1 := by
        rw [hneg, neg_mul_neg]; exact hinv k
      calc u⁻¹.1 = u⁻¹.1 * 1 := (mul_one _).symm
        _ = u⁻¹.1 * (u.1 * -((7 : ZMod 29) ^ ((7 - k.val) % 7))) := by rw [hmul]
        _ = (u⁻¹.1 * u.1) * -((7 : ZMod 29) ^ ((7 - k.val) % 7)) := (mul_assoc _ _ _).symm
        _ = 1 * -((7 : ZMod 29) ^ ((7 - k.val) % 7)) := by rw [u.inv_mul]
        _ = -((7 : ZMod 29) ^ ((7 - k.val) % 7)) := one_mul _

/-- Main theorem (Relative Reidemeister Torsion, MO-513380):
1. Contraction independence and invertibility of Reidemeister torsion over any
   commutative ring `R`.
2. Whitehead-Milnor multiplicativity in based short exact sequences
   `0 -> C' -> C -> C'' -> 0`.
3. Simple homotopy invariance under arbitrary sequences of elementary expansions
   and collapses modulo trivial units `U`, and the resulting relative CW-pair
   invariance theorem: if `L₁ ~_U L₂` and `K₁ ~_U K₂` in based short exact
   sequences `0 -> Lᵢ -> Kᵢ -> Qᵢ -> 0`, then `τ(Q₂) = u * τ(Q₁)` for some `u ∈ U`.
4. Explicit Milnor lens-space separation over `ZMod 29` at `ζ = 7`: `L(7, 1)`
   has torsion `7`, `L(7, 2)` has torsion `27`, and they are not simple-homotopy
   equivalent modulo `± ⟨7⟩`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (C : BasedComplex4 R) (Γ Γ' : ChainContraction C),
      IsUnit (reidemeisterTorsion C Γ) ∧
      reidemeisterTorsion C Γ' = reidemeisterTorsion C Γ) ∧
    (∀ (R : Type) [CommRing R] (C' C'' : BasedComplex4 R) (S : BasedSES C' C'')
      (Γ' : ChainContraction C') (Γ'' : ChainContraction C''),
      Nonempty (ChainContraction S.total) ∧
      ∀ (Γ_tot : ChainContraction S.total),
        ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
          reidemeisterTorsion S.total Γ_tot =
            ε * reidemeisterTorsion C' Γ' * reidemeisterTorsion C'' Γ'') ∧
    (∀ (R : Type) [CommRing R] (U : TrivialUnits R) (C₁ C₂ : BasedComplex4 R),
      SimpleHomotopyEquiv U C₁ C₂ →
      ∀ (Γ₁ : ChainContraction C₁) (Γ₂ : ChainContraction C₂),
        ∃ u : R, U.mem u ∧ reidemeisterTorsion C₂ Γ₂ = u * reidemeisterTorsion C₁ Γ₁) ∧
    (∀ (R : Type) [CommRing R] (U : TrivialUnits R)
      (L₁ Q₁ L₂ Q₂ : BasedComplex4 R)
      (S₁ : BasedSES L₁ Q₁) (S₂ : BasedSES L₂ Q₂),
      SimpleHomotopyEquiv U L₁ L₂ →
      SimpleHomotopyEquiv U S₁.total S₂.total →
      ∀ (ΓL₁ : ChainContraction L₁) (ΓL₂ : ChainContraction L₂)
        (ΓQ₁ : ChainContraction Q₁) (ΓQ₂ : ChainContraction Q₂),
        ∃ u : R, U.mem u ∧ reidemeisterTorsion Q₂ ΓQ₂ = u * reidemeisterTorsion Q₁ ΓQ₁) ∧
    ((∃ Γ₁ : ChainContraction (lensComplex 1), reidemeisterTorsion (lensComplex 1) Γ₁ = 7) ∧
     (∃ Γ₂ : ChainContraction (lensComplex 2), reidemeisterTorsion (lensComplex 2) Γ₂ = 27) ∧
     ¬ SimpleHomotopyEquiv lensTrivialUnits (lensComplex 1) (lensComplex 2)) := by
  sorry

end OMA.S_mo_513380

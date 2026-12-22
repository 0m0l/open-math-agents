import Mathlib

/-!
# Pointwise stabilizer of an apartment of the Bruhat-Tits building of SL_n(Q_p)

Question (MathOverflow #333773): Let `X` be the Bruhat-Tits building of `SL_n(Q_p)` for a prime `p`
and `n >= 2`, and let `Gamma = SL_n(Z[1/p])`. The pointwise stabilizer of the fundamental apartment
in `Gamma` is finite (consisting of diagonal sign matrices). Is the pointwise stabilizer of any
apartment of `X` in `Gamma` finite?

Formalization conventions:
- Vertices of the Bruhat-Tits building `X` of `SL_n(Q_p)` are homothety classes `[L]` of full-rank
  `Z_p`-lattices `L` in `Q_p^n`, where two `Z_p`-submodules `L_1, L_2` are homothetic iff
  `L_2 = c * L_1` for some `c` in `Q_p^x`.
- An apartment `Sigma(v)` associated to a `Q_p`-basis `v` of `Q_p^n` is the subcomplex whose
  vertices are `[span_{Z_p} { p^(a i) • v i | i : Fin n }]` as `a` ranges over `Fin n -> Z`.
  Since `X` is a simplicial complex determined by its vertices, an element of `SL_n(Q_p)` fixes
  `Sigma(v)` pointwise iff it fixes every vertex of `Sigma(v)`.
- `Gamma = SL_n(Z[1/p])` is `Matrix.SpecialLinearGroup (Fin n) (Localization.Away (p : Z))`, acting
  via the canonical embedding `Z[1/p] -> Q_p`.

Source: https://mathoverflow.net/questions/333773
Credit: @Andyi955
-/

namespace OMA.S_mo_333773

/-- Canonical ring homomorphism `Z[1/p] -> Q_p` extending `Z -> Q_p`. -/
noncomputable def awayToPadic (p : ℕ) [Fact p.Prime] :
    Localization.Away (p : ℤ) →+* ℚ_[p] :=
  IsLocalization.Away.lift (p : ℤ)
    (g := Int.castRingHom ℚ_[p])
    (isUnit_iff_ne_zero.mpr (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simpa using hp))

/-- Two `Z_p`-submodules of `Q_p^n` are homothetic if one is a nonzero `Q_p`-scalar multiple of
the other. -/
def IsHomothetic {p n : ℕ} [Fact p.Prime]
    (L₁ L₂ : Submodule ℤ_[p] (Fin n → ℚ_[p])) : Prop :=
  ∃ c : ℚ_[p]ˣ,
    L₂ = L₁.map
      (((c : ℚ_[p]) • (LinearMap.id : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]))).restrictScalars
        ℤ_[p])

/-- The `Z_p`-lattice `span_{Z_p} { p^(a i) • v i | i : Fin n }` representing a vertex in the
apartment associated to a `Q_p`-basis `v` of `Q_p^n`. -/
noncomputable def apartmentLattice {p n : ℕ} [Fact p.Prime]
    (v : Module.Basis (Fin n) ℚ_[p] (Fin n → ℚ_[p])) (a : Fin n → ℤ) :
    Submodule ℤ_[p] (Fin n → ℚ_[p]) :=
  Submodule.span ℤ_[p] (Set.range fun i : Fin n => ((p : ℚ_[p]) ^ (a i)) • v i)

/-- The pointwise stabilizer in `SL_n(Z[1/p])` of the apartment associated to a `Q_p`-basis `v`
of `Q_p^n`: matrices in `SL_n(Z[1/p])` fixing the homothety class of every lattice in the
apartment. -/
def apartmentStabilizer (p n : ℕ) [Fact p.Prime]
    (v : Module.Basis (Fin n) ℚ_[p] (Fin n → ℚ_[p])) :
    Set (Matrix.SpecialLinearGroup (Fin n) (Localization.Away (p : ℤ))) :=
  {g | ∀ a : Fin n → ℤ,
    IsHomothetic (apartmentLattice v a)
      ((apartmentLattice v a).map
        ((Matrix.toLin' (Matrix.SpecialLinearGroup.map (awayToPadic p) g).1).restrictScalars
          ℤ_[p]))}

/-- Is the pointwise stabilizer in `SL_n(Z[1/p])` of any apartment of the Bruhat-Tits building of
`SL_n(Q_p)` finite? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 2 ≤ n →
      ∀ (v : Module.Basis (Fin n) ℚ_[p] (Fin n → ℚ_[p])),
        (apartmentStabilizer p n v).Finite := by
  sorry

end OMA.S_mo_333773

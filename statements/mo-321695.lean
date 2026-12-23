import Mathlib

/-!
# Admissible (unitary) spherical representation $sl(2,Q_p)$. Does dimension fixed point vector increase proportional index

Source: https://mathoverflow.net/questions/321695
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
-/

/-!
## The question

Let `π` be one of the irreducible principal or complementary (unitary) spherical series of `SL(2, ℚ_p)`,
acting on `V`, let `K = SL(2, ℤ_p)` be the maximal compact subgroup and `K₀ ⊆ K` a (modular) subgroup of
finite index. Since `π` is spherical and irreducible, `dim V^K = 1`. Is it true that `dim V^{K₀} = [K : K₀]`?

## The formalization

* `G p = SL(2, ℚ_p)` (Mathlib's topology on `SpecialLinearGroup`, a topological group);
  `SL2Zp p = SL(2, ℤ_p)`, embedded in `G p` by `incl p`; its image is the maximal compact subgroup `K`.
* The spherical principal series. An unramified character of `ℚ_p^×` is `ω_z(a) = z ^ v_p(a)` with
  `z = ω_z(p) ∈ ℂ^×`. For `b = [[a, x], [0, a⁻¹]]` in the Borel subgroup `B` of upper triangular matrices,
  `chi p z b = |a|_p * z ^ v_p(a) = δ_B(b)^{1/2} ω_z(a)` (`δ_B(b) = |a|_p²` is the modulus character).
  `V p z` is the space of the (normalized, smooth) induced representation `Ind_B^G ω_z`: the locally
  constant `f : G → ℂ` with `f (b g) = chi p z b * f g` for `b ∈ B`; `pi p z` is right translation,
  `(pi p z h f) g = f (g h)`. Every irreducible spherical representation of `SL(2, ℚ_p)` other than the
  trivial one is (isomorphic to) such a `V p z`.
* Unitary and irreducible members (writing `z = p^{-s}`, so `ω_z = |·|_p^s`):
  - unitary principal series: `|z| = 1` (`s ∈ iℝ`); `Ind_B^G ω_z` is irreducible except for `z = -1`
    (`ω_z` the nontrivial unramified quadratic character, where it splits into two pieces), excluded;
  - complementary series: `z` real with `1/p < z < p`, `z ≠ 1` (`s` real, `0 < |s| < 1`).
* `V^{K₀}` is the space of invariants (`Representation.invariants`) of `pi p z` restricted to `K₀`,
  and `dim` is `Module.rank` (a cardinal, so an infinite dimension is not read as `0`).
  The question's `V` is the Hilbert space of the unitary representation; its `K₀`-fixed vectors are the same
  as those of the smooth model `V p z` (for an open `K₀` the projector onto `V^{K₀}` maps into smooth vectors
  and `V^{K₀}` is finite-dimensional), and every finite-index subgroup of `SL(2, ℤ_p)` is open.
* `K₀` ranges over all subgroups of finite index of `SL(2, ℤ_p)` (all of them are congruence subgroups,
  i.e. modular subgroups), and `[K : K₀] = K₀.index`.
* `p` is an arbitrary prime.
-/

namespace OMA.S_mo_321695

open Matrix

/-- `G p = SL(2, ℚ_p)`, with Mathlib's topology (a topological group). -/
abbrev G (p : ℕ) [Fact p.Prime] : Type := SpecialLinearGroup (Fin 2) ℚ_[p]

/-- `SL(2, ℤ_p)`. -/
abbrev SL2Zp (p : ℕ) [Fact p.Prime] : Type := SpecialLinearGroup (Fin 2) ℤ_[p]

/-- The inclusion `SL(2, ℤ_p) → SL(2, ℚ_p)`; its image is the maximal compact subgroup `K`. -/
noncomputable def incl (p : ℕ) [Fact p.Prime] : SL2Zp p →* G p :=
  SpecialLinearGroup.map PadicInt.Coe.ringHom

/-- The Borel subgroup `B` of upper triangular matrices of `SL(2, ℚ_p)`. -/
def Borel (p : ℕ) [Fact p.Prime] : Set (G p) :=
  {b | (b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0}

/-- For `b = [[a, x], [0, a⁻¹]] ∈ B`: `chi p z b = |a|_p * z ^ v_p(a) = δ_B(b)^{1/2} ω_z(a)`, where
`ω_z` is the unramified character of `ℚ_p^×` with `ω_z(p) = z`. -/
noncomputable def chi (p : ℕ) [Fact p.Prime] (z : ℂ) (b : G p) : ℂ :=
  ((‖(b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0‖ : ℝ) : ℂ) *
    z ^ Padic.valuation ((b : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0)

/-- The space of the spherical principal series `Ind_B^G ω_z` (normalized smooth induction):
locally constant `f : G → ℂ` with `f (b g) = chi p z b * f g` for every `b ∈ B`. -/
def V (p : ℕ) [Fact p.Prime] (z : ℂ) : Submodule ℂ (G p → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ b ∈ Borel p, ∀ g : G p, f (b * g) = chi p z b * f g}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun b hb x => by
    simp [hf.2 b hb x, hg.2 b hb x, mul_add]⟩
  smul_mem' := fun c f hf => ⟨hf.1.comp (fun y => c • y), fun b hb x => by
    simp [hf.2 b hb x, mul_left_comm]⟩

/-- The representation `π_z` of `G` on `V p z`: right translation, `(π_z(h) f)(g) = f (g h)`. -/
noncomputable def pi (p : ℕ) [Fact p.Prime] (z : ℂ) : Representation ℂ (G p) (V p z) where
  toFun h :=
    { toFun := fun f => ⟨fun g => f.1 (g * h),
        f.2.1.comp_continuous (continuous_mul_const h),
        fun b hb g => by simpa [mul_assoc] using f.2.2 b hb (g * h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' := fun h h' => by ext f g; simp [mul_assoc]

/-- Parameters of the irreducible unitary spherical principal series: `ω_z` unitary (`|z| = 1`),
and `z ≠ -1` (at `z = -1` the induced representation is reducible). -/
def IsPrincipalSeriesParam (z : ℂ) : Prop := ‖z‖ = 1 ∧ z ≠ -1

/-- Parameters of the spherical complementary series: `ω_z = |·|_p^s` with `s` real, `0 < |s| < 1`,
i.e. `z = p^{-s}` real with `1/p < z < p`, `z ≠ 1`. -/
def IsComplementarySeriesParam (p : ℕ) (z : ℂ) : Prop :=
  z.im = 0 ∧ (p : ℝ)⁻¹ < z.re ∧ z.re < p ∧ z ≠ 1

/-- For every prime `p`, every irreducible unitary spherical principal or complementary series
representation `π_z` of `SL(2, ℚ_p)`, and every subgroup `K₀` of finite index of `K = SL(2, ℤ_p)`:
`dim V^{K₀} = [K : K₀]`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (z : ℂ),
    (IsPrincipalSeriesParam z ∨ IsComplementarySeriesParam p z) →
    ∀ K₀ : Subgroup (SL2Zp p), K₀.FiniteIndex →
      Module.rank ℂ (Representation.invariants ((pi p z).comp ((incl p).comp K₀.subtype)))
        = (K₀.index : Cardinal) := by
  sorry

end OMA.S_mo_321695

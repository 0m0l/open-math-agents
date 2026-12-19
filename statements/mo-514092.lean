import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Embedding a Lie Group into the Group of Units of the Arens–Michael Envelope (MO 514092)

MathOverflow question 514092 asks:
1. For a finite-dimensional simply connected Lie group `G` with Lie algebra `𝔤`, what
   completion `Û(𝔤)` of the universal enveloping algebra `U(𝔤)` makes the exponential
   series `∑ X^k / k!` and the integration of `𝔤 ↪ Û(𝔤)` to a group homomorphism
   `G → [Û(𝔤)]ˣ` rigorous, specifically asking whether the Arens–Michael completion works.
2. Ignoring smoothness issues, does one at least obtain an injective homomorphism into
   `[Û(𝔤)]ˣ`?

We formalize from first principles:
1. The exact Arens–Michael envelope `ArensMichaelEnv R` of any associative `ℝ`-algebra `R`,
   constructed as the projective limit of the Banach-algebra completions `UniformSpace.Completion`
   over all submultiplicative `ℝ`-algebra seminorms `p : SubmultSeminorm R`.
2. Its associative unital `ℝ`-algebra structure, canonical morphism `R →ₐ[ℝ] ArensMichaelEnv R`,
   everywhere-convergent exponential map into its group of units `(ArensMichaelEnv R)ˣ`, and
   universal property for all Banach `ℝ`-algebras `A`.
3. Positive integration and global injectivity for the non-abelian simply connected
   3-dimensional Heisenberg Lie group `HeisenbergGroup` (`H₃(ℝ)`): the exponential map
   `Φ(x, y, z) = exp_AM(ι_AM(ι(x, y, z)))` is a strictly injective group homomorphism
   `H₃(ℝ) ↪ [ArensMichaelEnv (U(𝔥₃))]ˣ` integrating the injective Lie algebra embedding
   `𝔥₃ ↪ ArensMichaelEnv (U(𝔥₃))`.
4. Sharp Banach-algebra obstructions governing Arens–Michael completions: in every Banach
   `ℝ`-algebra, the root vectors `E, F` of any `𝔰𝔩₂(ℝ)`-triple are strictly nilpotent, and
   the Heisenberg relation `X Y - Y X = 1` has no solution in any nontrivial Banach algebra
   (Wintner–Wielandt).
-/

namespace OMA.S_mo_514092

/-- A submultiplicative `ℝ`-algebra seminorm on an associative `ℝ`-algebra `R`. -/
structure SubmultSeminorm (R : Type) [Ring R] [Algebra ℝ R] where
  toFun : R → ℝ
  nonneg' : ∀ x : R, 0 ≤ toFun x
  map_zero' : toFun 0 = 0
  add_le' : ∀ x y : R, toFun (x + y) ≤ toFun x + toFun y
  smul' : ∀ (c : ℝ) (x : R), toFun (c • x) = ‖c‖ * toFun x
  mul_le' : ∀ x y : R, toFun (x * y) ≤ toFun x * toFun y

/-- Type wrapper equipping an `ℝ`-algebra `R` with the seminormed ring structure induced by
a submultiplicative seminorm `p`. -/
structure WithSeminorm (R : Type) [Ring R] [Algebra ℝ R] (p : SubmultSeminorm R) where
  val : R

instance instRingWithSeminorm {R : Type} [Ring R] [Algebra ℝ R] (p : SubmultSeminorm R) :
    Ring (WithSeminorm R p) :=
  Equiv.ring (⟨WithSeminorm.val, WithSeminorm.mk, fun _ => rfl, fun _ => rfl⟩ :
    WithSeminorm R p ≃ R)

instance instAlgebraWithSeminorm {R : Type} [Ring R] [Algebra ℝ R] (p : SubmultSeminorm R) :
    Algebra ℝ (WithSeminorm R p) :=
  Equiv.algebra ℝ (⟨WithSeminorm.val, WithSeminorm.mk, fun _ => rfl, fun _ => rfl⟩ :
    WithSeminorm R p ≃ R)

noncomputable instance instSeminormedRingWithSeminorm {R : Type} [Ring R] [Algebra ℝ R]
    (p : SubmultSeminorm R) : SeminormedRing (WithSeminorm R p) where
  norm x := p.toFun x.val
  dist x y := p.toFun (x.val - y.val)
  dist_self x := by simp [p.map_zero']
  dist_comm x y := by
    have hneg : p.toFun (y.val - x.val) = p.toFun (x.val - y.val) := by
      have h1 := p.smul' (-1 : ℝ) (x.val - y.val)
      rw [neg_one_smul, neg_sub, norm_neg, norm_one, one_mul] at h1
      exact h1
    exact hneg.symm
  dist_triangle x y z := by
    have hsub : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by abel
    rw [hsub]
    exact p.add_le' _ _
  dist_eq x y := by
    have h1 := p.smul' (-1 : ℝ) (x.val - y.val)
    rw [neg_one_smul, neg_sub, norm_neg, norm_one, one_mul] at h1
    have h2 : (-x + y).val = y.val - x.val := by
      change -x.val + y.val = y.val - x.val
      abel
    rw [h2]
    exact h1.symm
  norm_mul_le x y := p.mul_le' x.val y.val

instance instNormedAlgebraWithSeminorm {R : Type} [Ring R] [Algebra ℝ R]
    (p : SubmultSeminorm R) : NormedAlgebra ℝ (WithSeminorm R p) where
  toAlgebra := instAlgebraWithSeminorm p
  norm_smul_le c x := by
    change p.toFun (c • x.val) ≤ ‖c‖ * p.toFun x.val
    exact (p.smul' c x.val).le

/-- The Banach `ℝ`-algebra completion of `(R, p)` for a submultiplicative seminorm `p`. -/
abbrev BanachAlg (R : Type) [Ring R] [Algebra ℝ R] (p : SubmultSeminorm R) : Type :=
  UniformSpace.Completion (WithSeminorm R p)

/-- The Arens–Michael envelope `R̂_AM` of an associative `ℝ`-algebra `R`, defined as the
projective limit of the Banach-algebra completions `BanachAlg R p` over all submultiplicative
seminorms `p` on `R`. -/
def ArensMichaelEnv (R : Type) [Ring R] [Algebra ℝ R] : Type :=
  {f : ∀ p : SubmultSeminorm R, BanachAlg R p //
    ∀ (p q : SubmultSeminorm R) (C : ℝ), 0 ≤ C → (∀ x : R, p.toFun x ≤ C * q.toFun x) →
      UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) (f q) = f p}

/-- The 3-dimensional real Heisenberg Lie algebra `𝔥₃ = ℝ³` with bracket
`[(x₁, y₁, z₁), (x₂, y₂, z₂)] = (0, 0, x₁ y₂ - y₁ x₂)`. -/
structure HeisenbergLie where
  x : ℝ
  y : ℝ
  z : ℝ

instance instAddCommGroupHeisenbergLie : AddCommGroup HeisenbergLie :=
  Equiv.addCommGroup
    (⟨fun u => (u.x, u.y, u.z), fun t => ⟨t.1, t.2.1, t.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : HeisenbergLie ≃ ℝ × ℝ × ℝ)

instance instModuleHeisenbergLie : Module ℝ HeisenbergLie :=
  Equiv.module ℝ
    (⟨fun u => (u.x, u.y, u.z), fun t => ⟨t.1, t.2.1, t.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : HeisenbergLie ≃ ℝ × ℝ × ℝ)

instance instLieRingHeisenbergLie : LieRing HeisenbergLie where
  bracket u v := ⟨0, 0, u.x * v.y - u.y * v.x⟩
  add_lie u v w := by
    cases u; cases v; cases w
    change (⟨0, 0, (_ + _) * _ - (_ + _) * _⟩ : HeisenbergLie) = ⟨0 + 0, 0 + 0, _ + _⟩
    congr 1 <;> ring
  lie_add u v w := by
    cases u; cases v; cases w
    change (⟨0, 0, _ * (_ + _) - _ * (_ + _)⟩ : HeisenbergLie) = ⟨0 + 0, 0 + 0, _ + _⟩
    congr 1 <;> ring
  lie_self u := by
    cases u
    change (⟨0, 0, _ * _ - _ * _⟩ : HeisenbergLie) = ⟨0, 0, 0⟩
    congr 1; ring
  leibniz_lie u v w := by
    cases u; cases v; cases w
    change (⟨0, 0, _⟩ : HeisenbergLie) = ⟨0 + 0, 0 + 0, _ + _⟩
    congr 1 <;> ring

instance instLieAlgebraHeisenbergLie : LieAlgebra ℝ HeisenbergLie where
  lie_smul c u v := by
    cases u; cases v
    change (⟨0, 0, _ * (c * _) - _ * (c * _)⟩ : HeisenbergLie) =
      ⟨c * 0, c * 0, c * (_ * _ - _ * _)⟩
    congr 1 <;> ring

/-- The simply connected 3-dimensional real Heisenberg Lie group `H₃(ℝ)` in exponential
coordinates, with Baker–Campbell–Hausdorff group law
`(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + (1/2)(x₁ y₂ - y₁ x₂))`. -/
structure HeisenbergGroup where
  x : ℝ
  y : ℝ
  z : ℝ

noncomputable instance instGroupHeisenbergGroup : Group HeisenbergGroup where
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + (1 / 2 : ℝ) * (g.x * h.y - g.y * h.x)⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.x, -g.y, -g.z⟩
  mul_assoc a b c := by
    rcases a with ⟨ax, ay, az⟩
    rcases b with ⟨bx, by_, bz⟩
    rcases c with ⟨cx, cy, cz⟩
    change (⟨ax + bx + cx, ay + by_ + cy,
      az + bz + (1 / 2 : ℝ) * (ax * by_ - ay * bx) + cz +
        (1 / 2 : ℝ) * ((ax + bx) * cy - (ay + by_) * cx)⟩ : HeisenbergGroup) =
      ⟨ax + (bx + cx), ay + (by_ + cy),
        az + (bz + cz + (1 / 2 : ℝ) * (bx * cy - by_ * cx)) +
          (1 / 2 : ℝ) * (ax * (by_ + cy) - ay * (bx + cx))⟩
    congr 1 <;> ring
  one_mul g := by
    rcases g with ⟨gx, gy, gz⟩
    change (⟨0 + gx, 0 + gy, 0 + gz + (1 / 2 : ℝ) * (0 * gy - 0 * gx)⟩ : HeisenbergGroup) =
      ⟨gx, gy, gz⟩
    congr 1 <;> ring
  mul_one g := by
    rcases g with ⟨gx, gy, gz⟩
    change (⟨gx + 0, gy + 0, gz + 0 + (1 / 2 : ℝ) * (gx * 0 - gy * 0)⟩ : HeisenbergGroup) =
      ⟨gx, gy, gz⟩
    congr 1 <;> ring
  inv_mul_cancel g := by
    rcases g with ⟨gx, gy, gz⟩
    change (⟨-gx + gx, -gy + gy, -gz + gz + (1 / 2 : ℝ) * (-gx * gy - -gy * gx)⟩ : HeisenbergGroup) =
      ⟨0, 0, 0⟩
    congr 1 <;> ring

theorem main :
    -- (1) Rigorous Arens–Michael envelope algebra structure, exponential into units, and
    --     universal property for all associative ℝ-algebras
    (∀ (R : Type) [Ring R] [Algebra ℝ R],
      ∃ (instR : Ring (ArensMichaelEnv R)) (instA : @Algebra ℝ (ArensMichaelEnv R) _ instR.toSemiring),
        ∃ (ι_AM : @AlgHom ℝ R (ArensMichaelEnv R) _ _ _ _ instA)
          (exp_AM : ArensMichaelEnv R → @Units (ArensMichaelEnv R) instR.toMonoid),
          (∀ r : R, ∀ p : SubmultSeminorm R,
            (ι_AM r).val p = (⟨r⟩ : WithSeminorm R p)) ∧
          (∀ x : ArensMichaelEnv R, ∀ p : SubmultSeminorm R,
            ((exp_AM x : ArensMichaelEnv R).val p) = NormedSpace.exp (x.val p)) ∧
          (∀ x y : ArensMichaelEnv R,
            @Commute (ArensMichaelEnv R) instR.toMul x y →
            exp_AM (@Add.add _ instR.toAdd x y) = exp_AM x * exp_AM y) ∧
          (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
            (φ : R →ₐ[ℝ] A),
            ∃ φ_hat : @AlgHom ℝ (ArensMichaelEnv R) A _ instR.toSemiring _ instA _,
              (∀ r : R, φ_hat (ι_AM r) = φ r) ∧
              (∀ x : ArensMichaelEnv R,
                φ_hat (exp_AM x : ArensMichaelEnv R) = NormedSpace.exp (φ_hat x)))) ∧
    -- (2) Positive Lie-group integration & global injectivity for the simply connected
    --     3D Heisenberg group H₃(ℝ) into [ArensMichaelEnv (U(𝔥₃))]ˣ
    (∃ (instR : Ring (ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)))
       (instA : @Algebra ℝ (ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) _
         instR.toSemiring)
       (ι_AM : @AlgHom ℝ (UniversalEnvelopingAlgebra ℝ HeisenbergLie)
         (ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) _ _ _ _ instA)
       (Φ : HeisenbergGroup →*
         @Units (ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)) instR.toMonoid),
      Function.Injective (fun u : HeisenbergLie => ι_AM (UniversalEnvelopingAlgebra.ι ℝ u)) ∧
      Function.Injective Φ ∧
      (∀ (g : HeisenbergGroup) (p : SubmultSeminorm (UniversalEnvelopingAlgebra ℝ HeisenbergLie)),
        ((Φ g : ArensMichaelEnv (UniversalEnvelopingAlgebra ℝ HeisenbergLie)).val p) =
          NormedSpace.exp
            ((ι_AM (UniversalEnvelopingAlgebra.ι ℝ ⟨g.x, g.y, g.z⟩)).val p))) ∧
    -- (3) Sharp Banach-algebra obstructions on Arens–Michael completions:
    --     (a) root vectors E, F of any 𝔰𝔩₂(ℝ)-triple in a Banach algebra are nilpotent;
    --     (b) Wintner–Wielandt: X Y - Y X = 1 has no solution in any nontrivial Banach algebra.
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A],
      (∀ H E F : A,
        H * E - E * H = (2 : ℝ) • E →
        H * F - F * H = (-2 : ℝ) • F →
        E * F - F * E = H →
        ∃ n : ℕ, 0 < n ∧ E ^ n = 0 ∧ F ^ n = 0) ∧
      (Nontrivial A → ∀ X Y : A, X * Y - Y * X ≠ 1)) := by
  sorry

end OMA.S_mo_514092

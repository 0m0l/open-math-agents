import Mathlib

/-!
# Infinite torsion subsets of simple formal groups

Source: https://mathoverflow.net/questions/515042 (Learner, CC BY-SA).
Credit: @matteson.

The base in both simplicity and formal Zariski density is the stated Z_p.
Simplicity is not strengthened to geometric simplicity after extension of scalars.
A formal Lie subgroup is represented in coordinates by a lower-dimensional
formal group law and a closed group embedding (surjective pullback on formal
coordinate rings). For formal affine space over Z_p, density means that its
annihilator among integral-coefficient formal functions is zero.

The finite-flat isogeny [p] is expressed by a finite basis of p-power cardinality
for the formal coordinate ring as a module via [p] pullback. Formal power series
are evaluated by their monomial sum only on the open unit polydisc, where the
integral coefficients ensure convergence.
-/
open MvPowerSeries
noncomputable section
namespace OMA.S_mo_515042
abbrev Series (R : Type*) (d : ℕ) := MvPowerSeries (Fin d) R
/-- Commutative formal Lie group law in chosen coordinates. -/
structure FormalLieGroup (R : Type*) [CommRing R] (d : ℕ) where
  law : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R
  law_zero : ∀ i, (law i).constantCoeff = 0
  identity : ∀ i, (law i).subst (Sum.elim (MvPowerSeries.X (R := R)) (fun _ => (0 : Series R d))) = (MvPowerSeries.X (R := R)) i
  commutative : ∀ i, (law i).subst (Sum.elim
    (fun j => (MvPowerSeries.X (R := R)) (Sum.inr j))
    (fun j => (MvPowerSeries.X (R := R)) (Sum.inl j))) = law i
  associative : ∀ i, (law i).subst (Sum.elim
    (fun j => (law j).subst (Sum.elim
      (fun k => (MvPowerSeries.X (R := R)) (Sum.inl k))
      (fun k => (MvPowerSeries.X (R := R)) (Sum.inr (Sum.inl k)))))
    (fun j => (MvPowerSeries.X (R := R)) (Sum.inr (Sum.inr j)))) =
    (law i).subst (Sum.elim
      (fun j => (MvPowerSeries.X (R := R)) (Sum.inl j))
      (fun j => (law j).subst (Sum.elim
        (fun k => (MvPowerSeries.X (R := R)) (Sum.inr (Sum.inl k)))
        (fun k => (MvPowerSeries.X (R := R)) (Sum.inr (Sum.inr k))))))
variable {R : Type*} [CommRing R] {d e : ℕ}
def FormalLieGroup.multiple (F : FormalLieGroup R d) : ℕ → Fin d → Series R d
  | 0 => fun _ => 0
  | n+1 => fun i => (F.law i).subst (Sum.elim (F.multiple n) (MvPowerSeries.X (R := R)))
/-- Finite flatness of [p], expressed by a finite basis for its substitution module. -/
def IsPDivisible (p : ℕ) (F : FormalLieGroup R d) : Prop :=
  let hz : ∀ n i, (F.multiple n i).constantCoeff = 0 := by
    intro n
    induction n with
    | zero => simp [FormalLieGroup.multiple]
    | succ n hn =>
      intro i
      apply constantCoeff_subst_eq_zero _ _ (F.law_zero i)
      · apply hasSubst_of_constantCoeff_zero
        intro j
        cases j <;> simp [hn]
      · intro j
        cases j <;> simp [hn]
  let h := hasSubst_of_constantCoeff_zero (hz p)
  let φ := MvPowerSeries.substAlgHom (R := R) h
  letI : Module (Series R d) (Series R d) := Module.compHom (Series R d) φ.toRingHom
  ∃ height : ℕ, Nonempty (Module.Basis (Fin (p ^ height)) (Series R d) (Series R d))
/-- A closed formal Lie subgroup embedding over the coefficient ring. -/
structure ClosedEmbedding (H : FormalLieGroup R e) (F : FormalLieGroup R d) where
  coordinates : Fin d → Series R e
  coordinates_zero : ∀ i, (coordinates i).constantCoeff = 0
  homomorphism : ∀ i,
    (coordinates i).subst H.law =
    (F.law i).subst (Sum.elim
      (fun j => (coordinates j).subst (fun k => (MvPowerSeries.X (R := R)) (Sum.inl k)))
      (fun j => (coordinates j).subst (fun k => (MvPowerSeries.X (R := R)) (Sum.inr k))))
  closed : Function.Surjective (MvPowerSeries.substAlgHom
    (R := R) (hasSubst_of_constantCoeff_zero coordinates_zero))
def IsSimple (F : FormalLieGroup R d) : Prop :=
  ∀ e : ℕ, 0 < e → e < d → ∀ H : FormalLieGroup R e, IsEmpty (ClosedEmbedding H F)
variable (p : ℕ) [Fact p.Prime]
def coefficientMap : PadicInt p →+* PadicComplex p :=
  (algebraMap (Padic p) (PadicComplex p)).comp PadicInt.Coe.ringHom
def evaluate {d : ℕ} (f : Series (PadicInt p) d) (x : Fin d → PadicComplex p) : PadicComplex p :=
  ∑' m : Fin d →₀ ℕ, coefficientMap p (f.coeff m) * m.prod (fun i n => x i ^ n)
def OpenPolydisc (d : ℕ) : Set (Fin d → PadicComplex p) := {x | ∀ i, ‖x i‖ < 1}
def Torsion {d : ℕ} (F : FormalLieGroup (PadicInt p) d) : Set (Fin d → PadicComplex p) :=
  {x | x ∈ OpenPolydisc p d ∧ ∃ n : ℕ, ∀ i, evaluate p (F.multiple (p ^ n) i) x = 0}
/-- Formal Zariski density over Z_p uses integral-coefficient formal functions. -/
def IsFormallyZariskiDense {d : ℕ} (Z : Set (Fin d → PadicComplex p)) : Prop :=
  ∀ f : Series (PadicInt p) d, (∀ x ∈ Z, evaluate p f x = 0) → f = 0
/-- MO 515042, with simplicity and formal functions over the stated base Z_p. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (d : ℕ)
    (F : FormalLieGroup (PadicInt p) d),
    IsPDivisible p F → IsSimple F →
    ∀ Z : Set (Fin d → PadicComplex p), Z ⊆ Torsion p F → Z.Infinite →
      IsFormallyZariskiDense p Z := by
  sorry
end OMA.S_mo_515042

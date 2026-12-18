import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-!
# Statement for `mo-297737`: Analytic Class Number Formula for Orders

Formalization of the algebraic and conductor-index foundations of the analytic class number
formula for arbitrary orders `O : Subring R` in a commutative ring `R`, together with the
coprime ideal norm-preserving bijection, unit-index divisibility via conductor quotients,
multiplier-ring stratification of non-invertible ideals (the Borevich–Shafarevich subtlety),
and the sharp parameterized family of non-maximal Eisenstein orders `ℤ[mω] ⊂ ℤ[ω]` (`m ≥ 2`).
-/

namespace OMA.S_mo_297737

/-- The conductor ideal `𝔟(O, R) = {x ∈ R | ∀ r ∈ R, x * r ∈ O}` of a subring `O` in `R`. -/
def conductorIdeal {R : Type} [CommRing R] (O : Subring R) : Ideal R where
  carrier := {x : R | ∀ r : R, x * r ∈ O}
  add_mem' := fun hx hy r => by
    rw [add_mul]
    exact O.add_mem (hx r) (hy r)
  zero_mem' := fun r => by
    rw [zero_mul]
    exact O.zero_mem
  smul_mem' := fun c x hx r => by
    rw [smul_eq_mul, mul_comm c x, mul_assoc]
    exact hx (c * r)

/-- The conductor ideal viewed as an ideal of the subring `O`. -/
def conductorSubIdeal {R : Type} [CommRing R] (O : Subring R) : Ideal O :=
  Ideal.comap O.subtype (conductorIdeal O)

/-- The subgroup of units of `R` that belong to `O` together with their inverses. -/
def unitSubgroup {R : Type} [CommRing R] (O : Subring R) : Subgroup Rˣ where
  carrier := {u : Rˣ | (u : R) ∈ O ∧ ((u⁻¹ : Rˣ) : R) ∈ O}
  mul_mem' := fun ha hb => ⟨O.mul_mem ha.1 hb.1, by
    simpa [mul_inv_rev] using O.mul_mem hb.2 ha.2⟩
  one_mem' := ⟨O.one_mem, O.one_mem⟩
  inv_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩

/-- The multiplier ring `{r ∈ R | ∀ x ∈ I, ∃ y ∈ I, r * x = y}` of an ideal `I` of `O`. -/
def multiplierRing {R : Type} [CommRing R] (O : Subring R) (I : Ideal O) : Subring R where
  carrier := {r : R | ∀ x ∈ I, ∃ y ∈ I, r * (x : R) = (y : R)}
  mul_mem' := fun {a b} ha hb x hx => by
    obtain ⟨y, hy, hby⟩ := hb x hx
    obtain ⟨z, hz, haz⟩ := ha y hy
    exact ⟨z, hz, by rw [mul_assoc, hby, haz]⟩
  one_mem' := fun x hx => ⟨x, hx, one_mul _⟩
  add_mem' := fun {a b} ha hb x hx => by
    obtain ⟨y₁, hy₁, h₁⟩ := ha x hx
    obtain ⟨y₂, hy₂, h₂⟩ := hb x hx
    exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [add_mul, h₁, h₂]; rfl⟩
  zero_mem' := fun x _ => ⟨0, I.zero_mem, zero_mul _⟩
  neg_mem' := fun {a} ha x hx => by
    obtain ⟨y, hy, h⟩ := ha x hx
    exact ⟨-y, I.neg_mem hy, by rw [neg_mul, h]; rfl⟩

/-- The ring of Eisenstein integers `ℤ[ω]` with `ω² + ω + 1 = 0`. -/
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg EisensteinInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub EisensteinInt := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩

instance : CommRing EisensteinInt where
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    exact congrArg₂ EisensteinInt.mk (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun a => by
    cases a; exact congrArg₂ EisensteinInt.mk (Int.zero_add _) (Int.zero_add _)
  add_zero := fun a => by
    cases a; exact congrArg₂ EisensteinInt.mk (Int.add_zero _) (Int.add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => by
    cases a; exact congrArg₂ EisensteinInt.mk (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm := fun a b => by
    cases a; cases b
    exact congrArg₂ EisensteinInt.mk (Int.add_comm _ _) (Int.add_comm _ _)
  left_distrib := fun a b c => by
    cases a; cases b; cases c
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change _ * (_ + _) - _ * (_ + _) = (_ * _ - _ * _) + (_ * _ - _ * _); ring
    · change _ * (_ + _) + _ * (_ + _) - _ * (_ + _) = (_ * _ + _ * _ - _ * _) + (_ * _ + _ * _ - _ * _); ring
  right_distrib := fun a b c => by
    cases a; cases b; cases c
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change (_ + _) * _ - (_ + _) * _ = (_ * _ - _ * _) + (_ * _ - _ * _); ring
    · change (_ + _) * _ + (_ + _) * _ - (_ + _) * _ = (_ * _ + _ * _ - _ * _) + (_ * _ + _ * _ - _ * _); ring
  zero_mul := fun a => by
    cases a; refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change (0 : ℤ) * _ - (0 : ℤ) * _ = 0; ring
    · change (0 : ℤ) * _ + (0 : ℤ) * _ - (0 : ℤ) * _ = 0; ring
  mul_zero := fun a => by
    cases a; refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change _ * (0 : ℤ) - _ * (0 : ℤ) = 0; ring
    · change _ * (0 : ℤ) + _ * (0 : ℤ) - _ * (0 : ℤ) = 0; ring
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change (_ * _ - _ * _) * _ - (_ * _ + _ * _ - _ * _) * _ = _ * (_ * _ - _ * _) - _ * (_ * _ + _ * _ - _ * _); ring
    · change (_ * _ - _ * _) * _ + (_ * _ + _ * _ - _ * _) * _ - (_ * _ + _ * _ - _ * _) * _ = _ * (_ * _ + _ * _ - _ * _) + _ * (_ * _ - _ * _) - _ * (_ * _ + _ * _ - _ * _); ring
  one_mul := fun a => by
    cases a; refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change (1 : ℤ) * _ - (0 : ℤ) * _ = _; ring
    · change (1 : ℤ) * _ + (0 : ℤ) * _ - (0 : ℤ) * _ = _; ring
  mul_one := fun a => by
    cases a; refine congrArg₂ EisensteinInt.mk ?_ ?_
    · change _ * (1 : ℤ) - _ * (0 : ℤ) = _; ring
    · change _ * (0 : ℤ) + _ * (1 : ℤ) - _ * (0 : ℤ) = _; ring
  mul_comm := fun a b => by
    cases a; cases b
    refine congrArg₂ EisensteinInt.mk ?_ ?_
    · ring
    · ring
  sub_eq_add_neg := fun a b => by
    cases a; cases b
    exact congrArg₂ EisensteinInt.mk Int.sub_eq_add_neg Int.sub_eq_add_neg

/-- The order `ℤ[mω] ⊂ ℤ[ω]` of conductor `m`. -/
def eisensteinOrder (m : ℕ) : Subring EisensteinInt where
  carrier := {a : EisensteinInt | (m : ℤ) ∣ a.im}
  mul_mem' := fun {a b} ⟨ka, hka⟩ ⟨kb, hkb⟩ => by
    refine ⟨a.re * kb + ka * b.re - (m : ℤ) * ka * kb, ?_⟩
    change a.re * b.im + a.im * b.re - a.im * b.im = _
    rw [hka, hkb]
    ring
  one_mem' := ⟨0, by change (0 : ℤ) = (m : ℤ) * 0; ring⟩
  add_mem' := fun {a b} ⟨ka, hka⟩ ⟨kb, hkb⟩ =>
    ⟨ka + kb, by change a.im + b.im = _; rw [hka, hkb]; ring⟩
  zero_mem' := ⟨0, by change (0 : ℤ) = (m : ℤ) * 0; ring⟩
  neg_mem' := fun {a} ⟨ka, hka⟩ =>
    ⟨-ka, by change -a.im = _; rw [hka]; ring⟩

/--
Main theorem for `mo-297737` (Analytic class number formula for orders):

1. **Conductor index & annihilation**: For any commutative ring `R` and finite-index subring
   `O : Subring R`, the additive index `f = O.toAddSubgroup.index` satisfies `f ≠ 0` and
   `(f : R) ∈ conductorIdeal O`.
2. **Coprime ideal norm-preservation & bijection (Dedekind–Borevich–Shafarevich bridge)**:
   For any `O : Subring R`, ideals `I : Ideal O` coprime to `conductorSubIdeal O` correspond
   bijectively via `Ideal.map O.subtype` and `Ideal.comap O.subtype` to ideals `J : Ideal R`
   coprime to `conductorIdeal O`, with a ring isomorphism `O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I`
   and equal ideal norms `Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I)`.
3. **Unit-index divisibility via conductor quotients**:
   The kernel of `Rˣ →* (R ⧸ conductorIdeal O)ˣ` is contained in `unitSubgroup O`; hence whenever
   `(R ⧸ conductorIdeal O)ˣ` is finite, `(unitSubgroup O).FiniteIndex` holds and
   `(unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ`.
4. **Multiplier-ring stratification & sharp non-maximal Eisenstein orders `ℤ[mω] ⊂ ℤ[ω]`**:
   - For any `I : Ideal O`, `O ≤ multiplierRing O I`, and if `I` is principal generated by a
     non-zero-divisor in `R`, then `multiplierRing O I = O`.
   - For every `m ≥ 2`, `O_m := eisensteinOrder m` has additive index `m` in `EisensteinInt`,
     `conductorIdeal O_m = Ideal.span {(m : EisensteinInt)}`, `Nat.card (O_m ⧸ conductorSubIdeal O_m) = m`,
     yet `multiplierRing O_m (conductorSubIdeal O_m) = ⊤` (strictly larger than `O_m`), proving
     the conductor is non-invertible (the Borevich–Shafarevich obstruction).
   - For `m = 2` (`ℤ[√-3] ⊂ ℤ[ω]`), `(unitSubgroup O_2).index = 3`,
     `Nat.card (EisensteinInt ⧸ conductorIdeal O_2)ˣ = 3`, and
     `Nat.card (O_2 ⧸ conductorSubIdeal O_2)ˣ = 1`.
-/
theorem main :
    (∀ (R : Type) [CommRing R] (O : Subring R) [O.toAddSubgroup.FiniteIndex],
      O.toAddSubgroup.index ≠ 0 ∧ ((O.toAddSubgroup.index : R) ∈ conductorIdeal O)) ∧
    (∀ (R : Type) [CommRing R] (O : Subring R) (I : Ideal O),
      I ⊔ conductorSubIdeal O = ⊤ →
      Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
      Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
      Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
      Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I)) ∧
    (∀ (R : Type) [CommRing R] (O : Subring R) (J : Ideal R),
      J ⊔ conductorIdeal O = ⊤ →
      Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
      Ideal.map O.subtype (Ideal.comap O.subtype J) = J) ∧
    (∀ (R : Type) [CommRing R] (O : Subring R),
      MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
        unitSubgroup O ∧
      (Finite (R ⧸ conductorIdeal O)ˣ →
        (unitSubgroup O).FiniteIndex ∧
        (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ)) ∧
    (∀ (R : Type) [CommRing R] (O : Subring R) (I : Ideal O),
      O ≤ multiplierRing O I ∧
      (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
        I = Ideal.span {a} → multiplierRing O I = O)) ∧
    (∀ m : ℕ, 2 ≤ m →
      (eisensteinOrder m).toAddSubgroup.index = m ∧
      conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} ∧
      Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ ∧
      multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
        eisensteinOrder m) ∧
    ((unitSubgroup (eisensteinOrder 2)).index = 3 ∧
      Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
      Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1) := by
  sorry

end OMA.S_mo_297737

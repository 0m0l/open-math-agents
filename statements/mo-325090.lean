import Mathlib

/-!
# Deforming modular symbols

Source: https://mathoverflow.net/questions/325090/deforming-modular-symbols

The post asks whether a Hecke-stable modular symbol over a finite field can fail
to lift to characteristic zero. At fixed weight 3 and level 1, there is an
`𝔽₂`-valued eigensymbol with no lift to any characteristic-zero integral
coefficient ring, even after extending the residue field or dropping the Hecke
condition on the lift.

A cusp in `ℙ¹(ℚ)` is represented by a primitive integer pair, with equality
given by cross multiplication. A degree-zero divisor homomorphism is specified
by its values on differences of cusps. The triangle relation gives exactly the
relations among those differences. The weight-3 coefficient module is
`Sym¹(R²) = R²`, with its usual column action. At level 1 the group is
`SL₂(ℤ)`, so all four integer matrix entries range over all determinant-one
choices. A lift uses the same weight and level and reduces coordinatewise.

For each prime `p`, we use the level-one double coset representatives
`(p, 0; 0, 1)` and `(1, j; 0, p)` for `0 ≤ j < p`. Each term acts by the
matrix on the cusp and its adjugate on the value. See §2.7 and §2.9 of
https://rpollack9974.github.io/web/Papers/Overconvergent_modular_symbols.pdf .
The eigensymbol has eigenvalue 1 at 2 and 0 at all odd primes. The prime
operators generate the level-one Hecke algebra.
-/

namespace OMA.S_mo_325090

/-- A primitive representative of a cusp, including the representative `(1, 0)`. -/
def CuspRep := {v : ℤ × ℤ // IsCoprime v.1 v.2}

def sameCusp (x y : CuspRep) : Prop :=
  x.val.1 * y.val.2 = x.val.2 * y.val.1

/-- The usual matrix action on column vectors. -/
def transform {R : Type} [CommRing R] (a b c d : R) (x : R × R) : R × R :=
  (a * x.1 + b * x.2, c * x.1 + d * x.2)

def transformCusp (a b c d : ℤ) (h : a * d - b * c = 1) (x : CuspRep) : CuspRep :=
  ⟨transform a b c d x.val, by
    obtain ⟨u, v, huv⟩ := x.property
    refine ⟨u * d - v * c, v * a - u * b, ?_⟩
    change (u * d - v * c) * (a * x.val.1 + b * x.val.2) +
      (v * a - u * b) * (c * x.val.1 + d * x.val.2) = 1
    calc
      _ = (u * x.val.1 + v * x.val.2) * (a * d - b * c) := by ring
      _ = 1 := by rw [huv, h, one_mul]⟩

/-- An equivariant divisor homomorphism expressed on differences of cusps. -/
structure IsSymbol {R : Type} [CommRing R] (f : CuspRep → CuspRep → R × R) : Prop where
  respectsCusp : ∀ x x' y y', sameCusp x x' → sameCusp y y' → f x y = f x' y'
  triangle : ∀ x y z, f x y + f y z = f x z
  equivariant : ∀ (a b c d : ℤ) (h : a * d - b * c = 1) (x y : CuspRep),
    f (transformCusp a b c d h x) (transformCusp a b c d h y) =
      transform (a : R) (b : R) (c : R) (d : R) (f x y)

/-- The action of a nonsingular integral matrix on a cusp, followed by
division by the positive greatest common divisor of the two coordinates. -/
def imageCusp (a b c d : ℤ) (h : a * d - b * c ≠ 0) (x : CuspRep) : CuspRep :=
  let v := transform a b c d x.val
  let g : ℕ := Int.gcd v.1 v.2
  ⟨(v.1 / (g : ℤ), v.2 / (g : ℤ)), by
    have hg : g ≠ 0 := by
      intro hg
      obtain ⟨h₁, h₂⟩ := Int.gcd_eq_zero_iff.mp hg
      change a * x.val.1 + b * x.val.2 = 0 at h₁
      change c * x.val.1 + d * x.val.2 = 0 at h₂
      have hx₁ : x.val.1 = 0 := (mul_eq_zero.mp (show
        (a * d - b * c) * x.val.1 = 0 by linear_combination d * h₁ - b * h₂)).resolve_left h
      have hx₂ : x.val.2 = 0 := (mul_eq_zero.mp (show
        (a * d - b * c) * x.val.2 = 0 by linear_combination a * h₂ - c * h₁)).resolve_left h
      obtain ⟨u, w, hw⟩ := x.property
      simp [hx₁, hx₂] at hw
    let m := v.1 / (g : ℤ)
    let n := v.2 / (g : ℤ)
    change IsCoprime m n
    have hmn : Int.gcd m n = 1 := Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero hg)
    refine ⟨Int.gcdA m n, Int.gcdB m n, ?_⟩
    simpa [hmn, mul_comm] using (Int.gcd_eq_gcd_ab m n).symm⟩

def heckeTerm (a b c d : ℤ) (h : a * d - b * c ≠ 0)
    (f : CuspRep → CuspRep → ZMod 2 × ZMod 2) (x y : CuspRep) :
    ZMod 2 × ZMod 2 :=
  transform (d : ZMod 2) (-(b : ZMod 2)) (-(c : ZMod 2)) (a : ZMod 2)
    (f (imageCusp a b c d h x) (imageCusp a b c d h y))

def heckePrime (p : ℕ) (hp : p.Prime)
    (f : CuspRep → CuspRep → ZMod 2 × ZMod 2) (x y : CuspRep) :
    ZMod 2 × ZMod 2 :=
  heckeTerm p 0 0 1 (by simpa using hp.ne_zero) f x y +
    ∑ j : Fin p, heckeTerm 1 (j.val : ℤ) 0 p (by simpa using hp.ne_zero) f x y

theorem main :
    ∃ f : CuspRep → CuspRep → ZMod 2 × ZMod 2, IsSymbol f ∧
      (∃ x y, f x y ≠ 0) ∧
      (∀ (p : ℕ) (hp : p.Prime) (x y : CuspRep),
        heckePrime p hp f x y = (if p = 2 then (1 : ZMod 2) else 0) • f x y) ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R]
        (K : Type) [Field K] (base : ZMod 2 →+* K) (red : R →+* K)
        (F : CuspRep → CuspRep → R × R), IsSymbol F →
        ¬ ∀ x y, (red (F x y).1, red (F x y).2) = (base (f x y).1, base (f x y).2) := by
  sorry

end OMA.S_mo_325090

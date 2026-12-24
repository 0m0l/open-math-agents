import Mathlib

namespace OMA.S_mo_158629

/-- The set `1 + t R⟦t⟧` of formal power series with constant term `1`. -/
abbrev OnePlusSeries (R : Type) [CommRing R] : Type :=
  {A : PowerSeries R // PowerSeries.constantCoeff A = 1}

/-- The identity element `1 ∈ 1 + t R⟦t⟧`. -/
noncomputable def oneSeries (R : Type) [CommRing R] : OnePlusSeries R :=
  ⟨1, map_one PowerSeries.constantCoeff⟩

/-- Multiplication in `1 + t R⟦t⟧`. -/
noncomputable def mulSeries {R : Type} [CommRing R]
    (A B : OnePlusSeries R) : OnePlusSeries R :=
  ⟨A.1 * B.1, Eq.trans (map_mul PowerSeries.constantCoeff A.1 B.1)
    (Eq.trans (congrArg₂ (· * ·) A.2 B.2) (mul_one 1))⟩

/-- Substitution `A(t) ↦ A(t^k)` on `PowerSeries R` for `k ≥ 1`. -/
noncomputable def substPowRaw {R : Type} [CommRing R] (k : ℕ) (A : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) A else 0

/-- Substitution `A(t) ↦ A(t^k)` on `1 + t R⟦t⟧`. -/
noncomputable def substPow {R : Type} [CommRing R] (k : ℕ) (A : OnePlusSeries R) :
    OnePlusSeries R :=
  ⟨substPowRaw k A.1, Eq.trans PowerSeries.constantCoeff_mk
    (Eq.trans (if_pos (dvd_zero k))
      (Eq.trans (congrArg (fun n => PowerSeries.coeff n A.1) (Nat.zero_div k))
        (Eq.trans (PowerSeries.coeff_zero_eq_constantCoeff_apply A.1) A.2)))⟩

/-- The distinguished series `1 - t ∈ 1 + t R⟦t⟧`. -/
noncomputable def oneSubX (R : Type) [CommRing R] : OnePlusSeries R :=
  ⟨1 - PowerSeries.X, Eq.trans (map_sub PowerSeries.constantCoeff 1 PowerSeries.X)
    (Eq.trans (congrArg₂ (· - ·) (map_one PowerSeries.constantCoeff) PowerSeries.constantCoeff_X)
      (sub_zero 1))⟩

/-- The distinguished series `1 + t ∈ 1 + t R⟦t⟧`. -/
noncomputable def oneAddX (R : Type) [CommRing R] : OnePlusSeries R :=
  ⟨1 + PowerSeries.X, Eq.trans (map_add PowerSeries.constantCoeff 1 PowerSeries.X)
    (Eq.trans (congrArg₂ (· + ·) (map_one PowerSeries.constantCoeff) PowerSeries.constantCoeff_X)
      (add_zero 1))⟩

/-- Truncation `1 + ∑_{1 ≤ j < k} b_j t^j ∈ 1 + t R⟦t⟧` of a coefficient sequence. -/
noncomputable def truncSeries {R : Type} [CommRing R] (k : ℕ) (b : ℕ → R) :
    OnePlusSeries R :=
  ⟨PowerSeries.mk fun n => if n = 0 then 1 else if n < k then b n else 0,
    Eq.trans PowerSeries.constantCoeff_mk (if_pos rfl)⟩

/-- Gusein-Zade–Luengo–Melle-Hernández (finitely determined) power structure on a commutative
ring `R`. -/
structure PowerStructure (R : Type) [CommRing R] where
  pow : OnePlusSeries R → R → OnePlusSeries R
  pow_zero : ∀ A, pow A 0 = oneSeries R
  pow_one : ∀ A, pow A 1 = A
  mul_pow : ∀ A B m, pow (mulSeries A B) m = mulSeries (pow A m) (pow B m)
  pow_add : ∀ A m n, pow A (m + n) = mulSeries (pow A m) (pow A n)
  pow_mul : ∀ A m n, pow A (m * n) = pow (pow A m) n
  oneSubX_neg_coeff1 : ∀ m, PowerSeries.coeff 1 (pow (oneSubX R) (-m)).1 = m
  pow_substPow : ∀ k (_ : 1 ≤ k) A m, pow (substPow k A) m = substPow k (pow A m)
  pow_congr : ∀ N A B m, (∀ j < N, PowerSeries.coeff j A.1 = PowerSeries.coeff j B.1) →
    ∀ j < N, PowerSeries.coeff j (pow A m).1 = PowerSeries.coeff j (pow B m).1

/-- Finite product `∏_{k=1}^N A_k` in `1 + t R⟦t⟧`. -/
noncomputable def prodSeries {R : Type} [CommRing R] (N : ℕ) (f : ℕ → OnePlusSeries R) :
    OnePlusSeries R :=
  Nat.rec (oneSeries R) (fun k acc => mulSeries acc (f (k + 1))) N

theorem main :
    -- Part 1: GZLMH Euler-product representation & determination by (1 - t)^(-m)
    (∀ (R : Type) [CommRing R] (P : PowerStructure R) (A : OnePlusSeries R),
      ∃ b : ℕ → R,
        (∀ N : ℕ, ∀ j ≤ N,
          PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b k))).1 =
            PowerSeries.coeff j A.1) ∧
        (∀ b' : ℕ → R,
          (∀ N : ℕ, ∀ j ≤ N,
            PowerSeries.coeff j (prodSeries N (fun k => P.pow (substPow k (oneSubX R)) (-b' k))).1 =
              PowerSeries.coeff j A.1) →
          ∀ k ≥ 1, b' k = b k)) ∧
    (∀ (R : Type) [CommRing R] (P₁ P₂ : PowerStructure R),
      (∀ m : R, P₁.pow (oneSubX R) (-m) = P₂.pow (oneSubX R) (-m)) →
      ∀ A m, P₁.pow A m = P₂.pow A m) ∧
    -- Part 2: Exact characterization of exponents A = B^m in any power structure
    (∀ (R : Type) [CommRing R] (P : PowerStructure R) (m : R),
      IsUnit m → Function.Bijective (fun B : OnePlusSeries R => P.pow B m)) ∧
    (∀ (R : Type) [CommRing R] (P : PowerStructure R) (m : R),
      (∀ x : R, m * x = 0 → x = 0) →
      Function.Injective (fun B : OnePlusSeries R => P.pow B m) ∧
      ∀ A : OnePlusSeries R,
        ((∃ B : OnePlusSeries R, P.pow B m = A) → m ∣ PowerSeries.coeff 1 A.1) ∧
        ((∃ B : OnePlusSeries R, P.pow B m = A) ↔
          ∃ b : ℕ → R, b 0 = 1 ∧
            ∀ k ≥ 1,
              PowerSeries.coeff k (mulSeries A (P.pow (truncSeries k b) (-m))).1 = m * b k)) ∧
    -- Part 3: Canonical power structure on ℤ and concrete non-exponent obstruction for 1 + t
    (∃ P : PowerStructure ℤ,
      (∀ (m : ℤ), 2 ≤ |m| → ¬ ∃ B : OnePlusSeries ℤ, P.pow B m = oneAddX ℤ) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B 1 = A) ∧
      (∀ A : OnePlusSeries ℤ, ∃! B : OnePlusSeries ℤ, P.pow B (-1) = A)) := by
  sorry

end OMA.S_mo_158629

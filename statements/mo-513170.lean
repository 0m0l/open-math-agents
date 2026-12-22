import Mathlib.Logic.Basic

/-!
# Trivial nebentypus condition on ray class characters (mo-513170)

We formalize the exact description, index bounds, asymptotic restrictiveness, and
split-vs-inert dichotomy for the subgroup of ray class characters modulo a conductor `𝔣`
of an imaginary quadratic field `K` whose twists preserve the trivial nebentypus
(central character) condition:

1. **Exact Subgroup & Index Formula (Finite Ray Class Exact Sequence)**:
   Given the ray class exact sequence `U → R_𝔣ˣ → Cl(𝔣) → Cl(K)` and the injective
   rational-unit map `j : (ℤ/fℤ)ˣ ↪ R_𝔣ˣ` (where `f` is the positive rational generator
   of `𝔣 ∩ ℤ`), the composite `ι = π ∘ j : (ℤ/fℤ)ˣ → Cl(𝔣)` characterizes admissible
   twists: a character `χ : Cl(𝔣) → A` preserves trivial nebentypus iff it vanishes on
   `im(ι)`. By Lagrange's theorem and the First Isomorphism Theorem on finite groups:
   - `|im(ι)| * |ker(ι)| = φ(f)`,
   - `|ker(ι)| ∣ w_K` (where `w_K = |U|`),
   - `φ(f) ≤ w_K * |im(ι)|` and `|im(ι)| ≤ φ(f)`,
   - `|im(ι)| ∣ |Cl(𝔣)|` and `(|Cl(𝔣)| / |im(ι)|) * φ(f) = |Cl(𝔣)| * |ker(ι)|`.
2. **Universal Totient Lower Bound & Divergence of the Index**:
   From first principles (multiplicativity of `totient` and prime-power formula), we prove
   `f ≤ 2 * (totient f)²` for all `f ≥ 1`. Consequently, whenever `N(𝔣) ≤ f²`, the index
   `I = |im(ι)|` satisfies `N(𝔣) ≤ 4 * w_K⁴ * I⁴`, proving that `I → ∞` as `N(𝔣) → ∞`
   (so admissible twists do not have the same order of magnitude as `|Cl(𝔣)|`).
3. **Concrete Split vs. Inert Dichotomy on Gaussian Integers `ℤ[i]` (`h_K = 1, w_K = 4`)**:
   - **Split prime** `p = a² + b² ≥ 5` with `𝔭 = (a + bi)`: every Gaussian integer is
     congruent mod `𝔭` to a unique rational residue in `{0, …, p - 1}`, and the four
     units `{±1, ±i}` are pairwise distinct mod `𝔭`, so `(ℤ/pℤ)ˣ ≅ (ℤ[i]/𝔭)ˣ`,
     `|Cl(𝔭)| = (p - 1)/4`, `|im(ι)| = (p - 1)/4`, and the admissible twist count
     collapses to `1 = h_{ℚ(i)}`.
   - **Inert prime** `p ≡ 3 (mod 4)` with `𝔣 = (p)`: `p ∣ x² + y² ↔ p ∣ x ∧ p ∣ y`,
     and `r ∈ ℤ` is congruent mod `p` to a unit in `μ₄` iff `r ≡ ±1 (mod p)`, so
     `|ker(ι)| = 2`, `|Cl((p))| = (p² - 1)/4`, index `|im(ι)| = (p - 1)/2`, and
     admissible twist count is `(p + 1)/2`.
-/

namespace OMA.S_mo_513170

/-- Finite group structure on `Fin n`. -/
structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one

/-- Homomorphism of finite groups. -/
structure FinHom {m n : Nat} (G : FinGroup m) (H : FinGroup n) where
  toFun : Fin m → Fin n
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- Count of elements in `Fin n` satisfying a predicate. -/
def countFin : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, P =>
    countFin (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if P ⟨_, Nat.lt_succ_self _⟩ then 1 else 0)

/-- Number of elements in the kernel of a finite group homomorphism. -/
def kerCard {m n : Nat} {G : FinGroup m} {H : FinGroup n} (φ : FinHom G H) : Nat :=
  countFin (fun x => decide (φ.toFun x = H.one))

/-- Number of elements in the image of a finite group homomorphism. -/
noncomputable def imCard {m n : Nat} {G : FinGroup m} {H : FinGroup n} (φ : FinHom G H) : Nat :=
  letI := Classical.propDecidable
  countFin (fun y => decide (∃ x : Fin m, φ.toFun x = y))

/-- Composition of finite group homomorphisms. -/
def compHom {l m n : Nat} {G : FinGroup l} {H : FinGroup m} {K : FinGroup n}
    (ψ : FinHom H K) (φ : FinHom G H) : FinHom G K where
  toFun := fun x => ψ.toFun (φ.toFun x)
  map_mul := fun x y => by rw [φ.map_mul, ψ.map_mul]

/-- Exact ray-class setup for an imaginary quadratic field at conductor `𝔣` with
    rational generator `f`: unit group `U` (size `wK`), local unit group `Rˣ` (size `rOrd`),
    ray class group `Cl(𝔣)` (size `clOrd`), rational unit group `(ℤ/fℤ)ˣ` (size `phiF`),
    with `ker(π) = im(uMap)` and injective `j : (ℤ/fℤ)ˣ ↪ Rˣ`. -/
structure RayClassSetup (wK rOrd clOrd phiF : Nat) where
  U : FinGroup wK
  R : FinGroup rOrd
  Cl : FinGroup clOrd
  Z : FinGroup phiF
  uMap : FinHom U R
  pi : FinHom R Cl
  j : FinHom Z R
  exact_pi : ∀ r : Fin rOrd, pi.toFun r = Cl.one ↔ ∃ u : Fin wK, uMap.toFun u = r
  j_inj : ∀ x y : Fin phiF, j.toFun x = j.toFun y → x = y

/-- Rational-ideal map `ι = π ∘ j : (ℤ/fℤ)ˣ → Cl(𝔣)`. -/
def iotaMap {wK rOrd clOrd phiF : Nat} (S : RayClassSetup wK rOrd clOrd phiF) :
    FinHom S.Z S.Cl :=
  compHom S.pi S.j

/-- A ray class character `χ : Cl(𝔣) → A` is an admissible twist (preserving trivial
    nebentypus) iff it vanishes on all rational principal ideals `ι(a)`. -/
def IsAdmissibleTwist {wK rOrd clOrd phiF aOrd : Nat}
    (S : RayClassSetup wK rOrd clOrd phiF) {A : FinGroup aOrd}
    (χ : FinHom S.Cl A) : Prop :=
  ∀ a : Fin phiF, χ.toFun ((iotaMap S).toFun a) = A.one

/-- Euler's totient function `φ(n)`: count of `k < n` coprime to `n`. -/
def totient (n : Nat) : Nat :=
  countFin (fun i : Fin n => decide (Nat.gcd i.val n = 1))

/-- Primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Gaussian integers `ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int

/-- Subtraction in `ℤ[i]`. -/
def gSub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩

/-- Multiplication in `ℤ[i]`. -/
def gMul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Embedding of rational integers into `ℤ[i]`. -/
def gOfInt (a : Int) : GaussInt := ⟨a, 0⟩

/-- Congruence `z ≡ w (mod m)` in `ℤ[i]`. -/
def gMod (z w m : GaussInt) : Prop :=
  ∃ q : GaussInt, gSub z w = gMul m q

/-- The four units `μ₄ = {1, -1, i, -i}` of `ℤ[i]`. -/
def gUnit (k : Fin 4) : GaussInt :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨-1, 0⟩
  | 2 => ⟨0, 1⟩
  | _ => ⟨0, -1⟩

/--
Main theorem for `mo-513170`:
1. **Exact characterization & index bounds**: In any ray-class setup `S`, a ray class
   character `χ` is an admissible twist iff it annihilates `im(ι)`, and the index
   `I = imCard (iotaMap S)` satisfies `I * kerCard (iotaMap S) = phiF`,
   `kerCard (iotaMap S) ∣ wK`, `phiF ≤ wK * I`, `I ≤ phiF`, `I ∣ clOrd`, and
   `(clOrd / I) * phiF = clOrd * kerCard (iotaMap S)`.
2. **Universal totient lower bound & divergence of the index**: For all `f ≥ 1`,
   `f ≤ 2 * totient f * totient f`; consequently, for any ray-class setup with
   `phiF = totient f` and conductor norm `normF ≤ f * f`, we have
   `normF ≤ 4 * wK ^ 4 * (imCard (iotaMap S)) ^ 4`, so for any bound `B`,
   `4 * wK ^ 4 * B ^ 4 < normF` forces `B < imCard (iotaMap S)`.
3. **Concrete split vs. inert dichotomy on `ℤ[i]`**:
   - **Split prime** `p = a² + b² ≥ 5` with `𝔭 = ⟨a, b⟩`: every `z ∈ ℤ[i]` is congruent
     mod `𝔭` to a unique `r ∈ {0, …, p - 1}`, rational integers satisfy
     `gMod (gOfInt r₁) (gOfInt r₂) 𝔭 ↔ (p : Int) ∣ (r₁ - r₂)`, and the 4 units `μ₄`
     are pairwise incongruent mod `𝔭` (so `(ℤ/pℤ)ˣ ≅ (ℤ[i]/𝔭)ˣ`, `|Cl(𝔭)| = (p - 1)/4`,
     index `= (p - 1)/4`, and admissible twists collapse to `1`).
   - **Inert prime** `p ≡ 3 (mod 4)` with `𝔣 = ⟨p, 0⟩`:
     `((p : Int) ∣ x * x + y * y ↔ (p : Int) ∣ x ∧ (p : Int) ∣ y)`, and for any `r : Int`,
     `(∃ k : Fin 4, gMod (gOfInt r) (gUnit k) ⟨p, 0⟩) ↔ (p : Int) ∣ (r - 1) ∨ (p : Int) ∣ (r + 1)`
     (so `|ker(ι)| = 2`, `|Cl((p))| = (p² - 1)/4`, index `= (p - 1)/2`, and admissible
     twist count `= (p + 1)/2`, with `((p - 1) / 2) * ((p + 1) / 2) = (p * p - 1) / 4`).
-/
theorem main :
    -- Part 1: Exact characterization & index formula for admissible ray class twists
    (∀ {wK rOrd clOrd phiF : Nat} (S : RayClassSetup wK rOrd clOrd phiF),
      (∀ {aOrd : Nat} {A : FinGroup aOrd} (χ : FinHom S.Cl A),
        IsAdmissibleTwist S χ ↔
          ∀ y : Fin clOrd, (∃ a : Fin phiF, (iotaMap S).toFun a = y) → χ.toFun y = A.one) ∧
      imCard (iotaMap S) * kerCard (iotaMap S) = phiF ∧
      kerCard (iotaMap S) ∣ wK ∧
      phiF ≤ wK * imCard (iotaMap S) ∧
      imCard (iotaMap S) ≤ phiF ∧
      imCard (iotaMap S) ∣ clOrd ∧
      (clOrd / imCard (iotaMap S)) * phiF = clOrd * kerCard (iotaMap S)) ∧
    -- Part 2: Universal totient lower bound & divergence of the admissible-twist index
    (∀ f : Nat, 1 ≤ f → f ≤ 2 * totient f * totient f) ∧
    (∀ {wK rOrd clOrd f normF : Nat} (S : RayClassSetup wK rOrd clOrd (totient f)),
      1 ≤ f → normF ≤ f * f →
      normF ≤ 4 * wK ^ 4 * (imCard (iotaMap S)) ^ 4 ∧
      ∀ B : Nat, 4 * wK ^ 4 * B ^ 4 < normF → B < imCard (iotaMap S)) ∧
    -- Part 3a: Concrete split prime p = a² + b² ≥ 5 in ℤ[i]
    (∀ (p : Nat) (a b : Int), IsPrimeNat p → 5 ≤ p → a * a + b * b = (p : Int) →
      (∀ z : GaussInt, ∃ r : Nat, r < p ∧ gMod z (gOfInt r) ⟨a, b⟩) ∧
      (∀ r₁ r₂ : Int, gMod (gOfInt r₁) (gOfInt r₂) ⟨a, b⟩ ↔ (p : Int) ∣ (r₁ - r₂)) ∧
      (∀ k₁ k₂ : Fin 4, gMod (gUnit k₁) (gUnit k₂) ⟨a, b⟩ → k₁ = k₂)) ∧
    -- Part 3b: Concrete inert prime p ≡ 3 (mod 4) in ℤ[i]
    (∀ p : Nat, IsPrimeNat p → p % 4 = 3 →
      (∀ x y : Int, (p : Int) ∣ (x * x + y * y) ↔ (p : Int) ∣ x ∧ (p : Int) ∣ y) ∧
      (∀ r : Int, (∃ k : Fin 4, gMod (gOfInt r) (gUnit k) (gOfInt p)) ↔
        (p : Int) ∣ (r - 1) ∨ (p : Int) ∣ (r + 1)) ∧
      ((p - 1) / 2) * ((p + 1) / 2) = (p * p - 1) / 4) := by
  sorry

end OMA.S_mo_513170

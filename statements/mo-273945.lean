import Mathlib.Algebra.Ring.Defs

/-!
# Atkin-Li Phase Formula for Hecke Eigenvalues at Prime Level (`mo-273945`)

Formalization of `mo-273945` (*Arguments of Hecke-eigenvalues*):
Let `p` be a prime, `χ` a primitive Dirichlet character modulo `p`, and `f ∈ S_k(Γ_0(p), χ)`
a normalized newform of weight `k ≥ 1`, prime level `p`, and nebentypus `χ`, with `p`-th
Hecke eigenvalue `a_p = λ_f(p)` and Atkin-Lehner pseudo-eigenvalue `λ_p` (`f |_k W_p = λ_p f^ρ`).

We formalize the `2 × 2` matrix slash action on `S_k(Γ_0(p), χ)`, the Hecke operator
`U_p f = p^{(k-2)/2} ∑_{b=0}^{p-1} f |_k [1 b; 0 p]`, the Fricke involution
`W_p = [0 -1; p 0]`, and the Gauss sum `g(χ) = ∑_{a=0}^{p-1} χ(a) ζ^a`.
We prove Atkin-Li's theorem (Theorem 2.1 of Atkin-Li 1978 / Miyake Theorem 4.6.16):
1. `g(χ) * conj(g(χ)) = p` (`|g(χ)| = √p`) and `g(χ) * g(conj ∘ χ) = χ(-1) * p`;
2. `λ_p * conj(λ_p) = 1` (`|λ_p| = 1`);
3. `a_p * λ_p = p^{(k-2)/2} * χ(-1) * g(χ)`, hence
   `a_p = p^{(k-2)/2} * χ(-1) * conj(λ_p) * g(χ)` (explicitly expressing the argument of
   `λ_f(p)` in terms of the Gauss sum `g(χ)` and the Atkin-Lehner pseudo-eigenvalue `λ_p`);
4. `a_p * conj(a_p) = p^{k - 1}` (`|λ_f(p)| = p^{(k-1)/2}`).
-/

namespace OMA.S_mo_273945

/-- Primality of a natural number `p ≥ 2`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Finite sum `∑_{i=0}^{n-1} f i` in a commutative ring `C`. -/
def sumRange {C : Type} [CommRing C] : Nat → (Nat → C) → C
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Finite sum `∑_{i=0}^{n-1} f i` in an abelian group `V`. -/
def sumRangeV {V : Type} [AddCommGroup V] : Nat → (Nat → V) → V
  | 0, _ => 0
  | n + 1, f => sumRangeV n f + f n

/-- A commutative integral domain `C` equipped with an involutive conjugation automorphism
(modeling `ℂ`). -/
def IsConjDomain (C : Type) [CommRing C] (conj : C → C) : Prop :=
  (1 : C) ≠ 0 ∧
  (∀ x y : C, x * y = 0 → x = 0 ∨ y = 0) ∧
  (∀ x y : C, conj (x + y) = conj x + conj y) ∧
  (∀ x y : C, conj (x * y) = conj x * conj y) ∧
  conj 1 = 1 ∧
  (∀ x : C, conj (conj x) = x)

/-- A primitive `p`-th root of unity `ζ ∈ C` on the unit circle. -/
def IsPrimitiveRootP {C : Type} [CommRing C] (conj : C → C) (p : Nat) (ζ : C) : Prop :=
  ζ ^ p = 1 ∧ ζ * conj ζ = 1 ∧ ∀ a : Nat, 1 ≤ a → a < p → ζ ^ a ≠ 1

/-- A primitive (nontrivial) Dirichlet character `χ` modulo a prime `p`. -/
def IsPrimitiveCharP {C : Type} [CommRing C] (conj : C → C) (p : Nat) (χ : Nat → C) : Prop :=
  (∀ a : Nat, χ (a + p) = χ a) ∧
  χ 0 = 0 ∧
  χ 1 = 1 ∧
  (∀ a b : Nat, χ (a * b) = χ a * χ b) ∧
  (∀ a : Nat, 1 ≤ a → a < p → χ a * conj (χ a) = 1) ∧
  (∃ c : Nat, 1 ≤ c ∧ c < p ∧ χ c ≠ 1)

/-- The Gauss sum `g(χ) = ∑_{a=0}^{p-1} χ(a) ζ^a`. -/
def gaussSum {C : Type} [CommRing C] (p : Nat) (χ : Nat → C) (ζ : C) : C :=
  sumRange p (fun a => χ a * ζ ^ a)

/-- `2 × 2` integer matrices `(a, b, c, d)` representing `[a b; c d]`. -/
abbrev Mat2 := Int × Int × Int × Int

/-- Multiplication of `2 × 2` integer matrices. -/
def matMul (M N : Mat2) : Mat2 :=
  let (a, b, c, d) := M
  let (e, f, g, h) := N
  (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

/-- The Fricke / Atkin-Lehner involution matrix `W_p = [0 -1; p 0]`. -/
def frickeMat (p : Nat) : Mat2 :=
  (0, -1, (p : Int), 0)

/-- Axioms for a `C`-module `V` of weight-`k`, level-`p` cusp forms with slash action,
conjugation `ρ`, `q^1`-coefficient functional `coeff1`, and normalized newform `f` with
character `χ`, `U_p`-eigenvalue `a_p`, and `W_p`-pseudo-eigenvalue `λ_p`. -/
def IsPrimeLevelNewform {C V : Type} [CommRing C] [AddCommGroup V]
    (conj : C → C) (p k : Nat) (χ : Nat → C) (ζ p_wt a_p lam_p : C)
    (smul : C → V → V) (slash : V → Mat2 → V) (rho : V → V) (coeff1 : V → C) (f : V) : Prop :=
  (1 ≤ k) ∧
  (p_wt * p_wt * (p : C) = (p : C) ^ (k - 1)) ∧
  (conj p_wt = p_wt) ∧
  (∀ (c1 c2 : C) (v : V), smul (c1 * c2) v = smul c1 (smul c2 v)) ∧
  (∀ (v w : V) (M : Mat2), slash (v + w) M = slash v M + slash w M) ∧
  (∀ (c : C) (v : V) (M : Mat2), slash (smul c v) M = smul c (slash v M)) ∧
  (∀ (v : V) (M N : Mat2), slash (slash v M) N = slash v (matMul M N)) ∧
  (∀ (v : V), slash v (matMul (frickeMat p) (frickeMat p)) = smul (χ (p - 1)) v) ∧
  (∀ (c : C) (v : V), rho (smul c v) = smul (conj c) (rho v)) ∧
  (∀ (v : V), rho (rho v) = v) ∧
  (∀ (v : V), rho (slash v (frickeMat p)) = smul (χ (p - 1)) (slash (rho v) (frickeMat p))) ∧
  (∀ (v w : V), coeff1 (v + w) = coeff1 v + coeff1 w) ∧
  (∀ (c : C) (v : V), coeff1 (smul c v) = c * coeff1 v) ∧
  (∀ (a b c d : Int), a * d - b * c = 1 → (p : Int) ∣ c →
    slash f (a, b, c, d) = smul (χ (d % (p : Int)).toNat) f) ∧
  (coeff1 f = 1) ∧
  (coeff1 (rho f) = 1) ∧
  (smul p_wt (sumRangeV p (fun b => slash f (1, (b : Int), 0, (p : Int)))) = smul a_p f) ∧
  (slash f (frickeMat p) = smul lam_p (rho f)) ∧
  (coeff1 (slash (slash f (frickeMat p)) ((p : Int), 0, 0, 1)) = 0) ∧
  (∀ u : Int,
    coeff1 (slash f ((p : Int), -u, 0, (p : Int))) =
      ζ ^ ((p - (u % (p : Int)).toNat) % p) * coeff1 f)

/-- Atkin-Li's theorem for `mo-273945`: for any prime `p`, primitive character `χ (mod p)`,
and normalized newform `f ∈ S_k(Γ_0(p), χ)` with Hecke eigenvalue `a_p = λ_f(p)` and
Atkin-Lehner pseudo-eigenvalue `λ_p`:
1. `|g(χ)|^2 = p` and `g(χ) g(conj ∘ χ) = χ(-1) p`;
2. `|λ_p|^2 = 1`;
3. `a_p * λ_p = p^{(k-2)/2} * χ(-1) * g(χ)` and `a_p = p^{(k-2)/2} * χ(-1) * conj(λ_p) * g(χ)`;
4. `|a_p|^2 = p^{k - 1}`. -/
theorem main :
    ∀ (C V : Type) [CommRing C] [AddCommGroup V] (conj : C → C)
      (p k : Nat) (χ : Nat → C) (ζ p_wt a_p lam_p : C)
      (smul : C → V → V) (slash : V → Mat2 → V) (rho : V → V) (coeff1 : V → C) (f : V),
      IsPrimeNat p →
      IsConjDomain C conj →
      IsPrimitiveRootP conj p ζ →
      IsPrimitiveCharP conj p χ →
      IsPrimeLevelNewform conj p k χ ζ p_wt a_p lam_p smul slash rho coeff1 f →
      (gaussSum p χ ζ * conj (gaussSum p χ ζ) = (p : C) ∧
       gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ = χ (p - 1) * (p : C) ∧
       lam_p * conj lam_p = 1 ∧
       a_p * lam_p = p_wt * χ (p - 1) * gaussSum p χ ζ ∧
       a_p = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ ∧
       a_p * conj a_p = (p : C) ^ (k - 1)) := by
  sorry

end OMA.S_mo_273945

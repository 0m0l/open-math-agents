import Mathlib.Tactic.Ring

namespace OMA.S_mo_406336

/-- Splitting behavior of an unramified place v in a quadratic extension K / F. -/
inductive SplitType where
  | split
  | inert

/-- Local value of the quadratic Hecke character eta_{K/F}(v) in {+1, -1}. -/
def quadSign {R : Type} [CommRing R] : SplitType → R
  | .split => 1
  | .inert => -1

/-- Local unramified Euler polynomial P_v(alpha; T) = prod_{a in alpha} (1 - a * T)
for an automorphic representation of GL_n with Satake parameters alpha. -/
def eulerPoly {R : Type} [CommRing R] : List R → R → R
  | [], _ => 1
  | a :: as, T => (1 - a * T) * eulerPoly as T

/-- Twisting Satake parameters alpha of GL_n by a scalar c (e.g. eta_{K/F}(v)). -/
def twistParams {R : Type} [CommRing R] (c : R) (α : List R) : List R :=
  α.map (fun a => c * a)

/-- Local Euler polynomial of the quadratic base change BC_{K/F}(pi) of pi on GL_n / F:
at a split place v = w1 w2 it is P_v(T)^2; at an inert place (q_w = q_v^2) the Satake
parameters are squared and evaluated at T^2. -/
def baseChangeEuler {R : Type} [CommRing R] (s : SplitType) (α : List R) (T : R) : R :=
  match s with
  | .split => eulerPoly α T * eulerPoly α T
  | .inert => eulerPoly (α.map (fun a => a * a)) (T * T)

/-- Local Euler polynomial of automorphic induction AI_{K/F}(Pi) from GL_n / K to GL_{2n} / F:
at a split place with parameters (beta1, beta2) it concatenates them; at an inert place
with parameter list beta1 it evaluates at T^2. -/
def automorphicIndEuler {R : Type} [CommRing R] (s : SplitType) (β₁ β₂ : List R) (T : R) : R :=
  match s with
  | .split => eulerPoly (β₁ ++ β₂) T
  | .inert => eulerPoly β₁ (T * T)

/-- Relationship between automorphic representations of GL_n over a quadratic extension K / F
via local Satake parameters and Euler factors (Base Change and Automorphic Induction):
1. Base change L-factorization: L_v(BC(pi)) = L_v(pi) * L_v(pi x eta_{K/F});
2. Base change fiber invariance: twisting pi by eta_{K/F} yields the same base change;
3. Automorphic induction at split places: multiplicative factorization and Galois invariance
   AI(Pi^sigma) = AI(Pi);
4. Automorphic induction at inert places: self-twist invariance under T |-> -T and
   explicit GL_{2n} Satake lift {gamma_i, -gamma_i} when beta_i = gamma_i^2;
5. Mackey composition law: AI(BC(pi)) has the Euler factor of the isobaric sum
   pi (+) (pi x eta_{K/F}) on GL_{2n} / F. -/
theorem main :
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T) ∧
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s (twistParams (quadSign s) α) T = baseChangeEuler s α T) ∧
    (∀ (R : Type) [CommRing R] (β₁ β₂ : List R) (T : R),
      automorphicIndEuler .split β₁ β₂ T = eulerPoly β₁ T * eulerPoly β₂ T ∧
      automorphicIndEuler .split β₁ β₂ T = automorphicIndEuler .split β₂ β₁ T) ∧
    (∀ (R : Type) [CommRing R] (β₁ β₂ γ : List R) (T : R),
      automorphicIndEuler .inert β₁ β₂ (-T) = automorphicIndEuler .inert β₁ β₂ T ∧
      (β₁ = γ.map (fun g => g * g) →
        automorphicIndEuler .inert β₁ β₂ T = eulerPoly (γ ++ twistParams (-1) γ) T)) ∧
    (∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly (α ++ twistParams (quadSign s) α) T) := by
  sorry

end OMA.S_mo_406336

import Mathlib.Init

namespace OMA.S_mo_373102

/-!
# A Kunneth formula for relative fiber products (mo-373102)

Problem: Is there a Kunneth formula expressing the cohomology of a relative fiber product
X \times_S Y in terms of the cohomology of X, Y, and S?

Answer:
1. No formula depending solely on the individual cohomology groups H^*(X), H^*(Y), H^*(S)
   can exist: even over a 2-point base S = Bool with identical spaces X = Y = Unit, two
   different pairs of maps X \to S and Y \to S can produce a nonempty fiber product
   (dim H^0 = 1) versus an empty fiber product (dim H^0 = 0).
2. Yes, once the H^*(S)-module (or sheaf-over-S) structure is retained: the cohomology of
   X \times_S Y is governed by the relative tensor product over H^*(S) (in derived form,
   R\pi_* k_{X \times_S Y} \simeq Rf_* k_X \otimes^L_{k_S} Rg_* k_Y, giving an Eilenberg-Moore /
   relative Kunneth spectral sequence). For finite spaces X \to S \leftarrow Y:
   - H^0(X \times_S Y; \mathbb{Z}) satisfies the exact universal property of the relative
     tensor product H^0(X; \mathbb{Z}) \otimes_{H^0(S; \mathbb{Z})} H^0(Y; \mathbb{Z})
     over the cohomology ring H^0(S; \mathbb{Z}).
   - Its rank satisfies the fiberwise Kunneth / proper base change formula
     |X \times_S Y| = \sum_{s \in S} |f^{-1}(s)| \cdot |g^{-1}(s)|.
-/

/-- The fiber product X \times_S Y of f : X \to S and g : Y \to S. -/
abbrev FiberProd {X Y S : Type} (f : X → S) (g : Y → S) : Type :=
  { p : X × Y // f p.1 = g p.2 }

/-- Degree-0 integral cohomology H^0(X; \mathbb{Z}) = (X \to \mathbb{Z}). -/
abbrev H0 (X : Type) : Type :=
  X → Int

/-- Pullback H^0(S)-module action on H^0(X) induced by f : X \to S. -/
def pullbackAct {X S : Type} (f : X → S) (a : H0 S) (φ : H0 X) : H0 X :=
  fun x => a (f x) * φ x

/-- Canonical relative Kunneth bilinear map H^0(X) \times H^0(Y) \to H^0(X \times_S Y). -/
def kunnethMap {X Y S : Type} (f : X → S) (g : Y → S)
    (φ : H0 X) (ψ : H0 Y) : H0 (FiberProd f g) :=
  fun p => φ p.1.1 * ψ p.1.2

/-- A \mathbb{Z}-module (abelian group with scalar multiplication by Int). -/
structure ZModule where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  smul : Int → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  smul_zero : ∀ c : Int, smul c zero = zero
  zero_smul : ∀ a : Carrier, smul 0 a = zero
  one_smul : ∀ a : Carrier, smul 1 a = a
  smul_add : ∀ c : Int, ∀ a b : Carrier, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d : Int, ∀ a : Carrier, smul (c + d) a = add (smul c a) (smul d a)
  smul_smul : ∀ c d : Int, ∀ a : Carrier, smul (c * d) a = smul c (smul d a)

/-- \mathbb{Z}-linearity of a map H^0(Z) \to N. -/
def IsZLinear {Z : Type} {N : ZModule} (L : H0 Z → N.Carrier) : Prop :=
  (∀ h₁ h₂ : H0 Z, L (fun p => h₁ p + h₂ p) = N.add (L h₁) (L h₂)) ∧
  (∀ (c : Int) (h : H0 Z), L (fun p => c * h p) = N.smul c (L h))

/-- H^0(S)-balanced \mathbb{Z}-bilinearity of a map H^0(X) \times H^0(Y) \to N. -/
def IsBalancedBilinear {X Y S : Type} (f : X → S) (g : Y → S) {N : ZModule}
    (β : H0 X → H0 Y → N.Carrier) : Prop :=
  (∀ φ₁ φ₂ ψ, β (fun x => φ₁ x + φ₂ x) ψ = N.add (β φ₁ ψ) (β φ₂ ψ)) ∧
  (∀ φ ψ₁ ψ₂, β φ (fun y => ψ₁ y + ψ₂ y) = N.add (β φ ψ₁) (β φ ψ₂)) ∧
  (∀ (c : Int) φ ψ, β (fun x => c * φ x) ψ = N.smul c (β φ ψ)) ∧
  (∀ (c : Int) φ ψ, β φ (fun y => c * ψ y) = N.smul c (β φ ψ)) ∧
  (∀ (a : H0 S) φ ψ, β (pullbackAct f a φ) ψ = β φ (pullbackAct g a ψ))

/-- Sum of a Nat-valued function over Fin n. -/
def sumNat : ∀ n : Nat, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumNat n (fun i => F ⟨i.val, by omega⟩) + F ⟨n, by omega⟩

/-- Count of elements in Fin n satisfying a boolean predicate. -/
def countFin (n : Nat) (P : Fin n → Bool) : Nat :=
  sumNat n (fun i => if P i then 1 else 0)

/--
Main theorem (mo-373102):
1. Relative Kunneth universal property (H^0(X \times_S Y) \cong H^0(X) \otimes_{H^0(S)} H^0(Y)):
   For all finite spaces X = Fin m, Y = Fin n, S = Fin k and maps f : X \to S, g : Y \to S:
   - kunnethMap f g is H^0(S)-balanced;
   - for every ZModule N and every H^0(S)-balanced bilinear map \beta : H^0(X) \times H^0(Y) \to N,
     there exists a unique \mathbb{Z}-linear map L : H^0(X \times_S Y) \to N factoring \beta
     through kunnethMap f g.
2. Fiberwise Kunneth / proper base change rank formula:
   |X \times_S Y| = \sum_{s \in S} |f^{-1}(s)| \cdot |g^{-1}(s)|.
3. Obstruction to a non-relative Kunneth formula:
   Over S = Bool with identical spaces X = Y = Unit, there exist two pairs of maps
   (f_1, g_1) and (f_2, g_2) such that FiberProd f_1 g_1 is nonempty while FiberProd f_2 g_2
   is empty.
-/
theorem main :
    (∀ (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k),
      (∀ (a : H0 (Fin k)) (φ : H0 (Fin m)) (ψ : H0 (Fin n)),
        kunnethMap f g (pullbackAct f a φ) ψ = kunnethMap f g φ (pullbackAct g a ψ)) ∧
      (∀ (N : ZModule) (β : H0 (Fin m) → H0 (Fin n) → N.Carrier),
        IsBalancedBilinear f g β →
        ∃ L : H0 (FiberProd f g) → N.Carrier,
          IsZLinear L ∧
          (∀ φ ψ, L (kunnethMap f g φ ψ) = β φ ψ) ∧
          (∀ L' : H0 (FiberProd f g) → N.Carrier,
            IsZLinear L' → (∀ φ ψ, L' (kunnethMap f g φ ψ) = β φ ψ) →
            ∀ h, L' h = L h))) ∧
    (∀ (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k),
      sumNat m (fun x => countFin n (fun y => decide (f x = g y))) =
        sumNat k (fun s =>
          countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s)))) ∧
    (∃ (f₁ g₁ f₂ g₂ : Unit → Bool),
      Nonempty (FiberProd f₁ g₁) ∧ (FiberProd f₂ g₂ → False)) := by
  sorry

end OMA.S_mo_373102

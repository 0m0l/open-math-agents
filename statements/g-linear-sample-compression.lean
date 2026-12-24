import Mathlib.Data.Finset.Card

/-!
# Linear-size sample compression

Source: https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/cs/p/g-linear-sample-compression
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_linear_sample_compression

abbrev Sample (X : Type) := Finset (X × Bool)

def agrees {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
  ∀ z ∈ S, f z.1 = z.2

def shatters {X : Type} (H : Set (X → Bool)) (A : Finset X) : Prop :=
  ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ A, h x = b x

/-- The decoder may return a hypothesis outside H. -/
def compressible {X : Type} (H : Set (X → Bool)) (k : Nat) : Prop :=
  ∃ (encode : Sample X → Sample X × List Bool)
    (decode : Sample X → List Bool → X → Bool),
    ∀ S : Sample X, (∃ h ∈ H, agrees h S) →
      (encode S).1 ⊆ S ∧
      (encode S).1.card + (encode S).2.length ≤ k ∧
      agrees (decode (encode S).1 (encode S).2) S

theorem main : ∃ C : Nat, ∀ (X : Type) (H : Set (X → Bool)) (d : Nat),
    (∀ A : Finset X, shatters H A → A.card ≤ d) → compressible H (C * d) := by
  sorry

end OMA.S_g_linear_sample_compression

import Mathlib

/-!
# Frobenius splitting of tangent bundles of flag varieties

Source: https://mathoverflow.net/questions/37632
Credit: @qadmium
Conventions: connected semisimple linear algebraic groups, with no restriction on the positive characteristic. Use a closed embedding into SL (adjoin the inverse determinant to a faithful representation). Left translation identifies the tangent space at B with Lie(G)/Lie(B), with B acting by Ad; see arXiv:1507.03026, proof of Proposition 3.1. Local sections of G → G/B (Jantzen II.1.10(2), also arXiv:1906.04460 p. 8) and a linear complement to Lie(B) give local sections of the map from G × Lie(G) to the total tangent bundle. Thus its opens and regular functions are exactly the saturated opens and fiber-constant regular functions below.
-/

namespace OMA.S_mo_37632

open MvPolynomial

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev SL (k : Type) [Field k] (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) k
abbrev Index (n : ℕ) := Fin n × Fin n

variable {k : Type} [Field k] {n : ℕ}

def entries (g : SL k n) (ij : Index n) : k := (g : Mat k n) ij.1 ij.2

def Vanishes (H : Subgroup (SL k n)) (a : MvPolynomial (Index n) k) : Prop :=
  ∀ h ∈ H, eval (entries h) a = 0

def ClosedConnected (H : Subgroup (SL k n)) : Prop :=
  (∀ g : SL k n, (∀ a, Vanishes H a → eval (entries g) a = 0) → g ∈ H) ∧
  ∀ a b, Vanishes H (a * b) → Vanishes H a ∨ Vanishes H b

def Semisimple (G : Subgroup (SL k n)) : Prop :=
  ClosedConnected G ∧
    ∀ H : Subgroup (SL k n), H ≤ G → ClosedConnected H → Group.IsSolvable H →
      (H.subgroupOf G).Normal → H = ⊥

def BorelSubgroup (G B : Subgroup (SL k n)) : Prop :=
  B ≤ G ∧ ClosedConnected B ∧ Group.IsSolvable B ∧
    ∀ H : Subgroup (SL k n), B ≤ H → H ≤ G → ClosedConnected H →
      Group.IsSolvable H → H = B

def LieSpace (H : Subgroup (SL k n)) (X : Mat k n) : Prop :=
  ∀ a, Vanishes H a →
    (∑ ij : Index n, eval (entries 1) (pderiv ij a) * X ij.1 ij.2) = 0

abbrev Pair (k : Type) [Field k] (n : ℕ) := SL k n × Mat k n
abbrev CoordPoly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Index n ⊕ Index n) k

noncomputable def atPair (h : CoordPoly k n) (x : Pair k n) : k :=
  eval (Sum.elim (entries x.1) fun ij => x.2 ij.1 ij.2) h

def SameTangent (B : Subgroup (SL k n)) (x y : Pair k n) : Prop :=
  ∃ b ∈ B, y.1 = x.1 * b ∧
    LieSpace B (y.2 - (b⁻¹ : Mat k n) * x.2 * (b : Mat k n))

def TangentOpen (G B : Subgroup (SL k n)) (U : Set (Pair k n)) : Prop :=
  ∀ x ∈ U, x.1 ∈ G ∧ LieSpace G x.2 ∧
    (∀ y : Pair k n, y.1 ∈ G → LieSpace G y.2 → SameTangent B x y → y ∈ U) ∧
    ∃ a : CoordPoly k n, atPair a x ≠ 0 ∧
      ∀ y : Pair k n, y.1 ∈ G → LieSpace G y.2 → atPair a y ≠ 0 → y ∈ U

def SectionOn (B : Subgroup (SL k n)) (U : Set (Pair k n)) (f : U → k) : Prop :=
  (∀ x y : U, SameTangent B x.val y.val → f x = f y) ∧
    ∀ x : U, ∃ a b : CoordPoly k n, atPair b x.val ≠ 0 ∧
      ∀ y : U, atPair b y.val ≠ 0 → f y * atPair b y.val = atPair a y.val

def FrobeniusSplit (p : ℕ) (G B : Subgroup (SL k n)) : Prop :=
  ∃ σ : ∀ U : Set (Pair k n), (U → k) → (U → k),
    ∀ U, TangentOpen G B U → ∀ f, SectionOn B U f →
      SectionOn B U (σ U f) ∧ σ U (f ^ p) = f ∧
      (∀ g, SectionOn B U g →
        σ U (f + g) = σ U f + σ U g ∧ σ U (f ^ p * g) = f * σ U g) ∧
      ∀ V, TangentOpen G B V → ∀ i : V ⊆ U,
        σ V (f ∘ Set.inclusion i) = (σ U f) ∘ Set.inclusion i

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p], p.Prime →
      ∀ (d : ℕ) (G B : Subgroup (SL K d)), Semisimple G → BorelSubgroup G B →
        FrobeniusSplit p G B := by
  sorry

end OMA.S_mo_37632

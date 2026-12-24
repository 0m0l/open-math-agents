import Mathlib
namespace OMA.S_mo_486529
open FirstOrder Cardinal

/-- The language has one binary symbol. Interpret it by membership, with no graph axioms. -/
instance memStructure (H : ZFSet.{0}) : Language.graph.Structure H where
  RelMap | .adj => (fun x => (x 0).val ∈ (x 1).val)

def Elem (H M : ZFSet.{0}) : Prop :=
  ∃ S : Language.graph.ElementarySubstructure H,
    ∀ x : ZFSet.{0}, x ∈ M ↔ ∃ hx : x ∈ H, (⟨x, hx⟩ : ↥H) ∈ S
/-- Hereditary size less than θ, witnessed by a small transitive set containing x. -/
def HC (θ : Cardinal.{0}) (x : ZFSet.{0}) : Prop :=
  ∃ t : ZFSet.{0}, t.IsTransitive ∧ t.card < θ ∧ x ∈ t


open scoped ZFSet
open Order
noncomputable section
abbrev V := ZFSet.{0}
abbrev O := Ordinal.{0}

/-- Semantic generation of bounded formulas with n free variables. -/
inductive DeltaZero : {n : ℕ} → ((Fin n → V) → Prop) → Prop
  | eq {n} (i j : Fin n) : DeltaZero (fun v => v i = v j)
  | mem {n} (i j : Fin n) : DeltaZero (fun v => v i ∈ v j)
  | neg {n} {p : (Fin n → V) → Prop} : DeltaZero p → DeltaZero (fun v => ¬ p v)
  | conj {n} {p q : (Fin n → V) → Prop} :
      DeltaZero p → DeltaZero q → DeltaZero (fun v => p v ∧ q v)
  | ball {n} (i : Fin n) {p : (Fin (n+1) → V) → Prop} :
      DeltaZero p → DeltaZero (fun v => ∀ x ∈ v i, p (Fin.cons x v))

def models (H : V) (κ : Cardinal.{0}) : Set V := {M | Elem H M ∧ M.card = κ}

/-- Graph of the restriction to indices strictly below b. -/
def moSegment (f : O → V) (b : O) : V :=
  ZFSet.range fun i : Set.Iio b => ZFSet.pair i.val.toZFSet (f i.val)

/-- Require the prefix condition whenever the successor index belongs to the sequence. -/
def follows (f : O → V) (ξ : O) : Prop :=
  ∀ a : O, succ a < ξ → moSegment f (succ a) ∈ f (succ a)

def chainUnion (f : O → V) (ξ : O) : V := ⋃ i : Set.Iio ξ, f i.val

def frequent (X Y : Set V) (len : O) : Prop :=
  ∀ f : O → V, (∀ a < len, f a ∈ X) → follows f len →
    ∃ C : Set (Set.Iio len), IsClub C ∧ ∀ i ∈ C, f i.val ∈ Y

def closedFamily (Z : Set V) (len : O) : Prop :=
  ∀ ξ < len, ∀ f : O → V, (∀ a < ξ, f a ∈ Z) → follows f ξ → chainUnion f ξ ∈ Z

def cofinalFamily (X Z : Set V) : Prop := ∀ M ∈ X, ∃ N ∈ Z, M ∈ N

theorem main : ∀ (κ θ : Cardinal.{0}), ℵ₀ < κ → κ.IsRegular → ℵ₀ < θ →
    θ.IsRegular → succ κ < θ → ∀ H : V, (∀ x, x ∈ H ↔ HC θ x) →
    ∀ Y : Set V, Y ⊆ models H κ →
    (∃ p : (Fin 1 → V) → Prop, DeltaZero p ∧
      ∀ M, M ∈ Y ↔ M ∈ models H κ ∧ p ![M]) →
    frequent (models H κ) Y (succ κ).ord →
    ∃ Z ⊆ Y, cofinalFamily (models H κ) Z ∧ closedFamily Z (succ κ).ord := by sorry

end
end OMA.S_mo_486529

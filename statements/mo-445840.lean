import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel cardinality vs. Baire reducibility and quotient cardinality (MathOverflow 445840)

Formalization of MathOverflow 445840:
https://mathoverflow.net/questions/445840/is-borel-cardinality-the-same-as-cardinality-under-determinacy

Let $E, F$ be Borel equivalence relations on Polish spaces $X, Y$.
1. **Borel reducibility implies Baire reducibility and quotient injection**:
   In complete generality for Borel spaces $X, Y$, every Borel reduction $E \le_B F$ is
   Baire-measurable (every Borel set has the Baire property) and induces an injective map
   $X/E \hookrightarrow Y/F$.
2. **Generic ergodicity of $E_0$ and $E_0 \not\le_{\mathrm{Baire}} (=)$**:
   On Cantor space $2^\omega = (\mathbb{N} \to \mathrm{Bool})$, every Baire-measurable
   $E_0$-invariant function $f : 2^\omega \to 2^\omega$ is constant on a comeager set.
   Consequently, the Borel equivalence relation $E_0$ is neither Baire-reducible nor
   Borel-reducible to equality on $2^\omega$.
3. **Separation of Baire reducibility and quotient cardinality from Borel reducibility**:
   There exist Borel equivalence relations $E, F$ on Cantor space $2^\omega$ (specifically,
   $E$ acting as $E_0$ on a nowhere-dense closed copy $C \cong 2^\omega$ and as equality on
   the open dense complement $2^\omega \setminus C$, with $F$ being equality) such that $E$
   is globally Baire-reducible to $F$ and $2^\omega/E$ injects into $2^\omega/F$, yet $E$ is
   not Borel-reducible to $F$.
-/

namespace OMA.S_mo_445840

/-- A subset $A$ of a topological space $X$ has the Baire property if it differs from an open
set $U$ by a meager set (i.e., $(A \triangle U)^c \in \operatorname{residual} X$). -/
def HasBaireProperty {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ (symmDiff A U)ᶜ ∈ residual X

/-- A map $f : X \to Y$ between topological spaces is Baire-measurable if the preimage of every
open set has the Baire property. -/
def BaireMeasurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → HasBaireProperty (f ⁻¹' V)

/-- An equivalence relation $E$ on a measurable space $X$ is Borel if its graph is a measurable
subset of $X \times X$. -/
def BorelEquivRel (X : Type*) [MeasurableSpace X] (E : Setoid X) : Prop :=
  MeasurableSet {p : X × X | E.r p.1 p.2}

/-- A map $g : X \to Y$ is a reduction from $E$ to $F$ if $x \sim_E y \iff g(x) \sim_F g(y)$. -/
def IsReduction {X Y : Type*} (E : Setoid X) (F : Setoid Y) (g : X → Y) : Prop :=
  ∀ x y : X, E.r x y ↔ F.r (g x) (g y)

/-- $E$ is Borel-reducible to $F$ ($E \le_B F$). -/
def BorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y) : Prop :=
  ∃ g : X → Y, Measurable g ∧ IsReduction E F g

/-- $E$ is Baire-reducible to $F$ ($E \le_{\mathrm{Baire}} F$). -/
def BaireReducible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : Setoid X) (F : Setoid Y) : Prop :=
  ∃ g : X → Y, BaireMeasurable g ∧ IsReduction E F g

/-- The Vitali / eventual-equality equivalence relation $E_0$ on Cantor space $2^\omega$. -/
def E0 : Setoid (ℕ → Bool) where
  r x y := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x n = y n
  iseqv :=
    { refl := fun _ => ⟨0, fun _ _ => rfl⟩
      symm := fun ⟨N, hN⟩ => ⟨N, fun n hn => (hN n hn).symm⟩
      trans := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ =>
        ⟨max N₁ N₂, fun n hn =>
          (h₁ n (le_trans (le_max_left N₁ N₂) hn)).trans
            (h₂ n (le_trans (le_max_right N₁ N₂) hn))⟩ }

/-- The equality equivalence relation on a type $X$. -/
def EqSetoid (X : Type*) : Setoid X where
  r x y := x = y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Main theorem for MathOverflow 445840:
1. For any Borel spaces $X, Y$ and equivalence relations $E, F$, Borel reducibility implies both
   Baire reducibility and the existence of an injection $X/E \hookrightarrow Y/F$.
2. On Cantor space $2^\omega = (\mathbb{N} \to \mathrm{Bool})$, every Baire-measurable
   $E_0$-invariant function $f : 2^\omega \to 2^\omega$ is constant on a comeager set;
   hence $E_0$ is a Borel equivalence relation that is neither Baire-reducible nor
   Borel-reducible to equality.
3. There exist Borel equivalence relations $E, F$ on $2^\omega$ such that $E$ is
   Baire-reducible to $F$ and $2^\omega/E$ injects into $2^\omega/F$, yet $E$ is not
   Borel-reducible to $F$. -/
theorem main :
    (∀ {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (E : Setoid X) (F : Setoid Y),
      BorelReducible E F →
        BaireReducible E F ∧ ∃ φ : Quotient E → Quotient F, Function.Injective φ) ∧
    ((∀ f : (ℕ → Bool) → (ℕ → Bool),
        BaireMeasurable f → (∀ x y, E0.r x y → f x = f y) →
        ∃ y₀ : ℕ → Bool, {x : ℕ → Bool | f x = y₀} ∈ residual (ℕ → Bool)) ∧
      BorelEquivRel (ℕ → Bool) E0 ∧
      ¬ BaireReducible E0 (EqSetoid (ℕ → Bool)) ∧
      ¬ BorelReducible E0 (EqSetoid (ℕ → Bool))) ∧
    (∃ E F : Setoid (ℕ → Bool),
      BorelEquivRel (ℕ → Bool) E ∧
      BorelEquivRel (ℕ → Bool) F ∧
      BaireReducible E F ∧
      (∃ φ : Quotient E → Quotient F, Function.Injective φ) ∧
      ¬ BorelReducible E F) := by
  sorry

end OMA.S_mo_445840

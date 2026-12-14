import Mathlib.Logic.Equiv.Defs

/-!
# `mo-427797` — Probabilistic metric spaces as quantale-enriched categories

Formalization of MathOverflow 427797
(<https://mathoverflow.net/questions/427797>):
Probabilistic metric spaces generalize Lawvere metric spaces by enriching over the
quantale of distance distributions equipped with Day convolution:

1. **Distance Distribution Quantale via Day Convolution**: For any integral commutative
   quantale `V` (bounded join-semilattice with commutative monoid `mul` whose unit is `top`,
   distributing over finite joins), the monotone distance distributions `Dist V` carry
   a commutative monoidal Day convolution `conv V` with unit `dirac V (some 0)` that
   distributes over finite joins, and the Dirac embedding `dirac V : ENat → Dist V` is a
   strict monoidal homomorphism (`dirac (a + b) = dirac a ∗ dirac b`).
2. **Full & Faithful Change-of-Base Embedding `LawvereMet ↪ ProbMet V`**: For any
   non-degenerate `V` (`V.bot ≠ V.top`), changing base along `dirac V` sends every
   Lawvere metric space to a `V`-probabilistic metric space and is full and faithful on
   non-expansive maps.
3. **Left Adjoint $\lambda \dashv \delta$ & Strict Monoidality Criterion**: The universal
   property `IsLeftAdjointVal V φ d` ($\forall e,\, e \le d \leftrightarrow \varphi \le \delta_e$)
   uniquely characterizes $\lambda(\varphi)$, satisfies $\lambda(\delta_d) = d$, and is
   strictly monoidal ($\lambda(\varphi * \psi) = \lambda(\varphi) + \lambda(\psi)$) whenever
   `V` has no zero divisors (`NoZeroDivisors V`).
4. **Positive Witness (`boolQuantale`)**: The Boolean quantale is non-degenerate and has
   no zero divisors, with an explicit 2-point Lawvere metric space embedding into
   `ProbMet boolQuantale`.
5. **Negative Witness (`luk3Quantale`)**: The 3-element Łukasiewicz quantale (`Fin 3`) is
   non-degenerate, fails `NoZeroDivisors`, breaks strict monoidality of $\lambda$ on
   `halfConst` ($\lambda(\varphi) = 0$ but $\lambda(\varphi * \varphi) = \infty$), and
   admits a genuine 2-point probabilistic metric space outside the image of `LawvereMet`.
-/

namespace OMA.S_mo_427797

/-- Extended natural numbers `ℕ ∪ {∞}`, with `none` representing `∞`. -/
abbrev ENat : Type := Option Nat

def ENat.add : ENat → ENat → ENat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Standard order on `ENat`: `some a ≤ some b ↔ a ≤ b`, `some a ≤ ∞`, `∞ ≤ ∞`. -/
def ENat.le : ENat → ENat → Prop
  | some a, some b => a ≤ b
  | some _, none => True
  | none, some _ => False
  | none, none => True

/-- An integral commutative finitary quantale: a bounded join-semilattice with a
commutative monoid `mul` whose unit is `top`, distributing over `bot` and `join`. -/
structure IntegralQuantale where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot : Carrier
  bot_le : ∀ x, le bot x
  top : Carrier
  le_top : ∀ x, le x top
  join : Carrier → Carrier → Carrier
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_le : ∀ {x y z}, le x z → le y z → le (join x y) z
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  top_mul : ∀ x, mul top x = x
  bot_mul : ∀ x, mul bot x = bot
  join_mul : ∀ x y z, mul (join x y) z = join (mul x z) (mul y z)

/-- Absence of zero divisors in `V`: `x ⊗ y = ⊥ → x = ⊥ ∨ y = ⊥`. -/
def NoZeroDivisors (V : IntegralQuantale) : Prop :=
  ∀ x y : V.Carrier, V.mul x y = V.bot → x = V.bot ∨ y = V.bot

/-- Monotone distance distributions `φ : ℕ → V`. -/
structure Dist (V : IntegralQuantale) where
  val : Nat → V.Carrier
  mono : ∀ {a b : Nat}, a ≤ b → V.le (val a) (val b)

/-- Pointwise order on `Dist V`. -/
def Dist.le {V : IntegralQuantale} (φ ψ : Dist V) : Prop :=
  ∀ t : Nat, V.le (φ.val t) (ψ.val t)

/-- Bottom distribution `⊥`. -/
def Dist.bot (V : IntegralQuantale) : Dist V where
  val := fun _ => V.bot
  mono := fun _ => V.bot_le _

/-- Pointwise binary join `φ ⊔ ψ`. -/
def Dist.join {V : IntegralQuantale} (φ ψ : Dist V) : Dist V where
  val := fun t => V.join (φ.val t) (ψ.val t)
  mono := fun hab =>
    V.join_le (V.le_trans (φ.mono hab) (V.le_join_left _ _))
      (V.le_trans (ψ.mono hab) (V.le_join_right _ _))

/-- Dirac distance distribution `δ_d`: `δ_{some d}(t) = ⊤` iff `d ≤ t`, and `δ_∞ = ⊥`. -/
def dirac (V : IntegralQuantale) : ENat → Dist V
  | none => Dist.bot V
  | some d =>
      { val := fun t => if d ≤ t then V.top else V.bot
        mono := fun {a b} hab => by
          by_cases ha : d ≤ a
          · have hb : d ≤ b := Nat.le_trans ha hab
            rw [if_pos ha, if_pos hb]
            exact V.le_refl _
          · rw [if_neg ha]
            exact V.bot_le _ }

/-- Finite join of `f 0, f 1, ..., f (n - 1)` in `V`. -/
def finJoin (V : IntegralQuantale) : (n : Nat) → (Nat → V.Carrier) → V.Carrier
  | 0, _ => V.bot
  | n + 1, f => V.join (finJoin V n f) (f n)

/-- Day convolution `(φ ∗ ψ)(u) = ⨆_{v ≤ u} (φ(v) ⊗ ψ(u - v))`. -/
def convVal (V : IntegralQuantale) (φ ψ : Dist V) (u : Nat) : V.Carrier :=
  finJoin V (u + 1) (fun v => V.mul (φ.val v) (ψ.val (u - v)))

/-- Day convolution `φ ∗ ψ` on `Dist V`. -/
def conv (V : IntegralQuantale) (φ ψ : Dist V) : Dist V where
  val := convVal V φ ψ
  mono := fun {a b} hab => by
    unfold convVal
    have hmul : ∀ {x₁ x₂ y₁ y₂ : V.Carrier},
        V.le x₁ x₂ → V.le y₁ y₂ → V.le (V.mul x₁ y₁) (V.mul x₂ y₂) := by
      intro x₁ x₂ y₁ y₂ hx hy
      have hx' : V.join x₁ x₂ = x₂ :=
        V.le_antisymm (V.join_le hx (V.le_refl x₂)) (V.le_join_right x₁ x₂)
      have hy' : V.join y₁ y₂ = y₂ :=
        V.le_antisymm (V.join_le hy (V.le_refl y₂)) (V.le_join_right y₁ y₂)
      have h1 : V.le (V.mul x₁ y₁) (V.mul x₂ y₁) := by
        rw [← hx', V.join_mul]
        exact V.le_join_left _ _
      have h2 : V.le (V.mul x₂ y₁) (V.mul x₂ y₂) := by
        rw [V.mul_comm x₂ y₁, V.mul_comm x₂ y₂, ← hy', V.join_mul]
        exact V.le_join_left _ _
      exact V.le_trans h1 h2
    have hfj : ∀ {n : Nat} {f g : Nat → V.Carrier},
        (∀ i, i < n → V.le (f i) (g i)) → V.le (finJoin V n f) (finJoin V n g) := by
      intro n
      induction n with
      | zero => intro f g _; exact V.bot_le _
      | succ n ih =>
          intro f g h
          apply V.join_le
          · exact V.le_trans (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (V.le_join_left _ _)
          · exact V.le_trans (h n (Nat.lt_succ_self n)) (V.le_join_right _ _)
    have hlen : ∀ {m n : Nat}, m ≤ n → ∀ f : Nat → V.Carrier,
        V.le (finJoin V m f) (finJoin V n f) := by
      intro m n hmn f
      induction hmn with
      | refl => exact V.le_refl _
      | step _ ih => exact V.le_trans ih (V.le_join_left _ _)
    have h1 : V.le (finJoin V (a + 1) (fun v => V.mul (φ.val v) (ψ.val (a - v))))
        (finJoin V (a + 1) (fun v => V.mul (φ.val v) (ψ.val (b - v)))) :=
      hfj (fun v _ => hmul (V.le_refl _) (ψ.mono (Nat.sub_le_sub_right hab v)))
    exact V.le_trans h1 (hlen (Nat.succ_le_succ hab) _)

/-- Universal property of the left adjoint `λ(φ) = d` to `dirac V : ENat^op → Dist V`:
for every `e : ENat`, `e ≤ d ↔ φ ≤ δ_e`. -/
def IsLeftAdjointVal (V : IntegralQuantale) (φ : Dist V) (d : ENat) : Prop :=
  ∀ e : ENat, ENat.le e d ↔ Dist.le φ (dirac V e)

/-- A Lawvere metric space (category enriched over `(ENat^op, +, 0)`). -/
structure LawvereMet where
  X : Type
  dist : X → X → ENat
  dist_self : ∀ x, dist x x = some 0
  dist_triangle : ∀ x y z, ENat.le (dist x z) (ENat.add (dist x y) (dist y z))

/-- Non-expansive map between Lawvere metric spaces. -/
def IsLawvereHom (M N : LawvereMet) (f : M.X → N.X) : Prop :=
  ∀ x y : M.X, ENat.le (N.dist (f x) (f y)) (M.dist x y)

/-- A `V`-probabilistic metric space (category enriched over `(Dist V, ∗, δ_0)`). -/
structure ProbMet (V : IntegralQuantale) where
  X : Type
  prob : X → X → Dist V
  prob_self : ∀ x, prob x x = dirac V (some 0)
  prob_triangle : ∀ x y z, Dist.le (conv V (prob x y) (prob y z)) (prob x z)

/-- Enriched functor (non-expansive map) between `V`-probabilistic metric spaces. -/
def IsProbHom (V : IntegralQuantale) (P Q : ProbMet V) (f : P.X → Q.X) : Prop :=
  ∀ x y : P.X, Dist.le (P.prob x y) (Q.prob (f x) (f y))

/-- Positive witness quantale: the Boolean quantale `(Bool, ∧, true)`. -/
def boolQuantale : IntegralQuantale where
  Carrier := Bool
  le := fun a b => a = false ∨ b = true
  le_refl := fun a => by cases a <;> simp
  le_trans := fun {a b c} h1 h2 => by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm := fun {a b} h1 h2 => by cases a <;> cases b <;> simp_all
  bot := false
  bot_le := fun _ => Or.inl rfl
  top := true
  le_top := fun _ => Or.inr rfl
  join := or
  le_join_left := fun a b => by cases a <;> cases b <;> simp
  le_join_right := fun a b => by cases a <;> cases b <;> simp
  join_le := fun {a b c} h1 h2 => by cases a <;> cases b <;> cases c <;> simp_all
  mul := and
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  top_mul := fun a => by cases a <;> rfl
  bot_mul := fun a => by cases a <;> rfl
  join_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- Two-point Lawvere metric space with distance `1` between distinct points. -/
def twoPtLawvere : LawvereMet where
  X := Bool
  dist := fun a b => if a = b then some 0 else some 1
  dist_self := fun a => if_pos rfl
  dist_triangle := fun a b c => by cases a <;> cases b <;> cases c <;> simp [ENat.add, ENat.le]

/-- Negative witness quantale: 3-element Łukasiewicz quantale `Fin 3` (`0 < 1 < 2`,
with truncated-sum t-norm `a ⊗ b = max(0, a + b - 2)`). -/
def luk3Mul (a b : Fin 3) : Fin 3 :=
  if h : 2 ≤ a.val + b.val then ⟨a.val + b.val - 2, by omega⟩ else ⟨0, by decide⟩

def luk3Join (a b : Fin 3) : Fin 3 :=
  if a.val ≤ b.val then b else a

def luk3Quantale : IntegralQuantale where
  Carrier := Fin 3
  le := fun a b => a.val ≤ b.val
  le_refl := fun a => Nat.le_refl a.val
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  bot := ⟨0, by decide⟩
  bot_le := fun a => Nat.zero_le a.val
  top := ⟨2, by decide⟩
  le_top := fun a => Nat.le_of_lt_succ a.isLt
  join := luk3Join
  le_join_left := fun a b => by
    dsimp only [luk3Join]
    by_cases h : a.val ≤ b.val
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact Nat.le_refl _
  le_join_right := fun a b => by
    dsimp only [luk3Join]
    by_cases h : a.val ≤ b.val
    · rw [if_pos h]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.le_of_lt (Nat.lt_of_not_ge h)
  join_le := fun {a b c} h1 h2 => by
    dsimp only [luk3Join]
    by_cases h : a.val ≤ b.val
    · rw [if_pos h]; exact h2
    · rw [if_neg h]; exact h1
  mul := luk3Mul
  mul_assoc := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    match a, b, c with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
    | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
    | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 => rfl
    | a + 3, _, _ => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 3 a))
    | _, b + 3, _ => exact absurd hb (Nat.not_lt.mpr (Nat.le_add_left 3 b))
    | _, _, c + 3 => exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))
  mul_comm := fun a b => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    match a, b with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
    | a + 3, _ => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 3 a))
    | _, b + 3 => exact absurd hb (Nat.not_lt.mpr (Nat.le_add_left 3 b))
  top_mul := fun a => by
    rcases a with ⟨a, ha⟩
    match a with
    | 0 | 1 | 2 => rfl
    | a + 3 => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 3 a))
  bot_mul := fun a => by
    rcases a with ⟨a, ha⟩
    match a with
    | 0 | 1 | 2 => rfl
    | a + 3 => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 3 a))
  join_mul := fun a b c => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
    match a, b, c with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
    | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
    | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 => rfl
    | a + 3, _, _ => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 3 a))
    | _, b + 3, _ => exact absurd hb (Nat.not_lt.mpr (Nat.le_add_left 3 b))
    | _, _, c + 3 => exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))

/-- Constant `1/2`-distribution in `Dist luk3Quantale`: `val t = 1` for all `t`. -/
def halfConst : Dist luk3Quantale where
  val := fun _ => ⟨1, by decide⟩
  mono := fun _ => Nat.le_refl 1

/-- Main theorem for `mo-427797`: Day-convolution quantale of distance distributions,
full-and-faithful change-of-base embedding `LawvereMet ↪ ProbMet V`, left adjoint
`λ ⊣ δ` with its no-zero-divisors strict monoidality theorem, and non-degenerate
positive (`boolQuantale`) and negative (`luk3Quantale`) witnesses. -/
theorem main :
    /- 1. Day convolution makes `Dist V` a commutative quantale and `dirac V` a strict monoidal hom -/
    (∀ (V : IntegralQuantale),
      (∀ φ ψ χ : Dist V, conv V (conv V φ ψ) χ = conv V φ (conv V ψ χ)) ∧
      (∀ φ ψ : Dist V, conv V φ ψ = conv V ψ φ) ∧
      (∀ φ : Dist V, conv V (dirac V (some 0)) φ = φ) ∧
      (∀ φ ψ χ : Dist V, conv V (Dist.join φ ψ) χ = Dist.join (conv V φ χ) (conv V ψ χ)) ∧
      (∀ φ : Dist V, conv V (Dist.bot V) φ = Dist.bot V) ∧
      (∀ a b : ENat, dirac V (ENat.add a b) = conv V (dirac V a) (dirac V b))) ∧
    /- 2. Full and faithful embedding `LawvereMet → ProbMet V` via `dirac V` -/
    (∀ (V : IntegralQuantale), V.bot ≠ V.top →
      ∃ (toProbMet : LawvereMet → ProbMet V) (e : ∀ M : LawvereMet, (toProbMet M).X ≃ M.X),
        (∀ (M : LawvereMet) (x y : (toProbMet M).X),
          (toProbMet M).prob x y = dirac V (M.dist (e M x) (e M y))) ∧
        (∀ (M N : LawvereMet) (f : M.X → N.X),
          IsLawvereHom M N f ↔
            IsProbHom V (toProbMet M) (toProbMet N) (fun x => (e N).symm (f (e M x))))) ∧
    /- 3. Left adjoint `λ ⊣ δ`: uniqueness, retraction `λ(δ_d) = d`, and strict monoidality under `NoZeroDivisors` -/
    (∀ (V : IntegralQuantale), V.bot ≠ V.top →
      (∀ φ : Dist V, ∀ d₁ d₂ : ENat,
        IsLeftAdjointVal V φ d₁ → IsLeftAdjointVal V φ d₂ → d₁ = d₂) ∧
      (∀ d : ENat, IsLeftAdjointVal V (dirac V d) d) ∧
      (NoZeroDivisors V →
        ∀ (φ ψ : Dist V) (a b : ENat),
          IsLeftAdjointVal V φ a → IsLeftAdjointVal V ψ b →
          IsLeftAdjointVal V (conv V φ ψ) (ENat.add a b))) ∧
    /- 4. Positive witness (`boolQuantale`): non-degenerate, no zero divisors, non-trivial 2-point embedding -/
    (boolQuantale.bot ≠ boolQuantale.top ∧
      NoZeroDivisors boolQuantale ∧
      twoPtLawvere.dist false true = some 1 ∧
      dirac boolQuantale (twoPtLawvere.dist false true) ≠ dirac boolQuantale (some 0)) ∧
    /- 5. Negative witness (`luk3Quantale`): non-degenerate, fails `NoZeroDivisors`, breaks strict monoidality
          of `λ` on `halfConst`, and admits a 2-point probabilistic metric space outside `LawvereMet` -/
    (luk3Quantale.bot ≠ luk3Quantale.top ∧
      ¬ NoZeroDivisors luk3Quantale ∧
      IsLeftAdjointVal luk3Quantale halfConst (some 0) ∧
      IsLeftAdjointVal luk3Quantale (conv luk3Quantale halfConst halfConst) none ∧
      (∃ (P : ProbMet luk3Quantale) (e : P.X ≃ Bool),
        ∀ d : ENat, P.prob (e.symm false) (e.symm true) ≠ dirac luk3Quantale d)) := by
  sorry

end OMA.S_mo_427797

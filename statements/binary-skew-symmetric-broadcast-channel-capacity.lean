import Mathlib

/-!
# Capacity region of the binary skew-symmetric broadcast channel

Source: https://arxiv.org/abs/0901.1492
Credit: @SkylerIreland

Let `X ∈ {0, 1}` be the input of the binary skew-symmetric broadcast channel (BSSC) with outputs
`Y₁, Y₂ ∈ {0, 1}`: if `X = 0` then `Y₁ = 0` and `Y₂` is uniform on `{0, 1}`; if `X = 1` then `Y₁`
is uniform and `Y₂ = 1`. Independent private messages are sent to the two receivers, with
vanishing average error probability. Is the private-message capacity region of the BSSC equal to
Marton's inner bound? (In particular its maximum sum rate would then be Marton's sum rate
`0.36164288…` bits per channel use.)

The definitions of entropy, achievability, the capacity region and Marton's inner bound are those
of the catalogue statement `itp-broadcast-channel`, of which this is the special case of the BSSC:
entropies in bits; rates are achievable when, for every `ε > 0` and all large `n`, there is a code
with `max 1 ⌊2^{nRᵢ}⌋` messages for receiver `i` whose average (over both messages) probability of
error is at most `ε`; the capacity region is the closure of the achievable pairs; Marton's inner
bound has a common auxiliary (`Q`) and private auxiliaries `U, V` over all finite alphabets. The
outputs are taken independent given the input; the private-message capacity region depends only
on the two marginal channels, so this loses nothing.
-/

open scoped BigOperators Classical

namespace OMA.S_binary_skew_symmetric_broadcast_channel_capacity
/-- Shannon entropy in bits of a finite real-valued pmf (`-p log₂ p`, with `0 log 0 = 0`). -/
noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a) / Real.log 2

/-- Pushforward of a finite pmf along `f`. -/
noncomputable def push {α β : Type*} [Fintype α] (f : α → β) (p : α → ℝ) : β → ℝ :=
  fun b => ∑ a, if f a = b then p a else 0

/-- Mutual information `I(A; B)` of a joint pmf on `α × β`. -/
noncomputable def mi {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  ent (push Prod.fst p) + ent (push Prod.snd p) - ent p

/-- Conditional mutual information `I(A; B | C)` of a joint pmf on `α × β × γ`. -/
noncomputable def cmi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β × γ → ℝ) : ℝ :=
  ent (push (fun t => (t.1, t.2.2)) p) + ent (push (fun t => (t.2.1, t.2.2)) p)
    - ent p - ent (push (fun t => t.2.2) p)

/-- Operational achievability of `(R₁, R₂)` over the broadcast channel `W` (private messages
    `m₁`, `m₂`; receiver `i` decodes `mᵢ` from `Yᵢⁿ`; average error probability). -/
def IsBCAchievable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : X → Y₁ × Y₂ → ℝ) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc : Fin M₁ → Fin M₂ → Fin n → X)
      (dec₁ : (Fin n → Y₁) → Fin M₁)
      (dec₂ : (Fin n → Y₂) → Fin M₂),
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
           then ∏ i : Fin n, W (enc m₁ m₂ i) (y i) else 0) ≤ ε

/-- Capacity region: the closure of the operationally achievable rate pairs. -/
def bcCapacityRegion {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : X → Y₁ × Y₂ → ℝ) : Set (ℝ × ℝ) :=
  closure { p | IsBCAchievable W p.1 p.2 }

/-- Marton's inner bound with a common auxiliary `W` (here `Q`, to avoid a clash with the
    channel's name) and private auxiliaries `U, V`, over all finite auxiliary alphabets and all
    joint pmfs `p(q, u, v, x)` followed by the channel, closed topologically:
    `R₁ ≤ I(Q,U;Y₁)`, `R₂ ≤ I(Q,V;Y₂)`,
    `R₁ + R₂ ≤ I(Q,U;Y₁) + I(V;Y₂|Q) - I(U;V|Q)`,
    `R₁ + R₂ ≤ I(U;Y₁|Q) + I(Q,V;Y₂) - I(U;V|Q)`. -/
def martonInnerBound {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : X → Y₁ × Y₂ → ℝ) : Set (ℝ × ℝ) :=
  closure { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ (kQ kU kV : ℕ) (P : Fin kQ × Fin kU × Fin kV × X → ℝ),
      (∀ t, 0 ≤ P t) ∧ (∑ t, P t = 1) ∧
      let joint : (Fin kQ × Fin kU × Fin kV × X) × (Y₁ × Y₂) → ℝ :=
        fun z => P z.1 * W z.1.2.2.2 z.2
      let IQU_Y1 := mi (push (fun z => ((z.1.1, z.1.2.1), z.2.1)) joint)
      let IQV_Y2 := mi (push (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) joint)
      let IU_Y1_Q := cmi (push (fun z => (z.1.2.1, z.2.1, z.1.1)) joint)
      let IV_Y2_Q := cmi (push (fun z => (z.1.2.2.1, z.2.2, z.1.1)) joint)
      let IUV_Q := cmi (push (fun t => (t.2.1, t.2.2.1, t.1)) P)
      p.1 ≤ IQU_Y1 ∧ p.2 ≤ IQV_Y2 ∧
      p.1 + p.2 ≤ IQU_Y1 + IV_Y2_Q - IUV_Q ∧
      p.1 + p.2 ≤ IU_Y1_Q + IQV_Y2 - IUV_Q }

/-- The BSSC `p(y₁, y₂ | x) = p(y₁ | x) p(y₂ | x)`: for `x = 0`, `Y₁ = 0` and `Y₂` is uniform;
    for `x = 1`, `Y₁` is uniform and `Y₂ = 1`. -/
noncomputable def bssc : Fin 2 → Fin 2 × Fin 2 → ℝ := fun x y =>
  (if x = 0 then (if y.1 = 0 then 1 else 0) else 1 / 2) *
    (if x = 0 then 1 / 2 else (if y.2 = 1 then 1 else 0))

theorem main : bcCapacityRegion bssc = martonInnerBound bssc := by
  sorry

end OMA.S_binary_skew_symmetric_broadcast_channel_capacity

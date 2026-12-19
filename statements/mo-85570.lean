import Mathlib.Logic.Equiv.Defs

/-!
# Composite Finite-State Machines (mo-85570)

A finite-state machine (FSM) is a box with `S` internal states, `C` input/output channels,
and a deterministic transition map `step : Fin S -> Fin C -> Option (Fin S x Fin C)`,
where `none` represents the `0` element (entering an infinite loop without exiting).

Joining several FSMs pairwise along channels is modeled by three primitive operations:
- `tensor`: disjoint juxtaposition multiplying state counts (`S1 * S2`) and adding channel counts (`C1 + C2`);
- `relabel`: permuting external channels via `Equiv (Fin C) (Fin C)`;
- `joinLastTwo`: joining the last two channels (`C` and `C + 1`) of a `(C + 2)`-channel FSM into a
  bidirectional internal wire, iterating up to `2 * S + 1` internal steps (exact by pigeonhole on
  the `2 * S` internal `(state, wire-side)` configurations) and returning `none` if it loops forever.

This formalization establishes:
1. Exact state-space impossibility (Question 1): for every finite set `G` of FSMs, there exists
   an FSM `T` (with `T.S >= 2`, `T.C = 1`) that cannot be built from `G` (no FSM buildable from `G`
   even has state count `T.S`).
2. Exactness of bounded internal-loop detection: if `joinLastTwo` returns `none` within `2 * M.S + 1`
   steps, then the internal feedback trajectory never exits for any step count `k`; if it exits with
   `some res`, it stabilizes at `some res` for all `k >= 2 * M.S + 1`.
3. Finite component-count bound (Question 2, `S >= 2` regime): if every component in `G` has at
   least `2` states, then any FSM built from `k` component instances satisfies `2^k <= M.S`,
   bounding exact-state-count buildability to finitely many component counts.
4. Unbounded component-count contrast (`S = 1` regime): when `G` contains a 1-state component,
   arbitrarily many component instances `k + 1` can be composed while keeping `M.S = 1`.
5. Positive buildability & emergent internal-loop witness: there exists a finite set `G0` of
   loop-free FSMs and a composite FSM `M` buildable from `G0` that exhibits both a genuine
   emergent internal loop (`M.step s c = none`) and a non-looping exiting transition.
-/

namespace OMA.S_mo_85570

/-- A finite-state machine with `S` states, `C` input/output channels, and partial transition
`step : Fin S -> Fin C -> Option (Fin S x Fin C)` (`none` = enters a loop and cannot exit). -/
structure FSM where
  S : Nat
  C : Nat
  step : Fin S → Fin C → Option (Fin S × Fin C)

/-- An FSM is loop-free if every `(state, channel)` transition exits cleanly. -/
def IsLoopFree (M : FSM) : Prop :=
  ∀ (s : Fin M.S) (c : Fin M.C), M.step s c ≠ none

/-- Pairwise encoding `Fin S1 x Fin S2 -> Fin (S1 * S2)`. -/
def encodeState {S₁ S₂ : Nat} (s₁ : Fin S₁) (s₂ : Fin S₂) : Fin (S₁ * S₂) :=
  ⟨s₁.val * S₂ + s₂.val, by
    have h1 : s₁.val + 1 ≤ S₁ := s₁.isLt
    have h2 : (s₁.val + 1) * S₂ ≤ S₁ * S₂ := Nat.mul_le_mul_right S₂ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left s₂.isLt _) h2⟩

/-- Pure constructive Euclidean decomposition of `n < S1 * S2` into `Fin S1 x Fin S2`. -/
def decodePair : {S₁ S₂ : Nat} → (n : Nat) → n < S₁ * S₂ → Fin S₁ × Fin S₂
  | 0, _, n, hn => False.elim (Nat.not_lt_zero n (Nat.lt_of_lt_of_eq hn (Nat.zero_mul _)))
  | S₁ + 1, S₂, n, hn =>
    if h : n < S₂ then
      (⟨0, Nat.zero_lt_succ S₁⟩, ⟨n, h⟩)
    else
      let res := decodePair (S₁ := S₁) (S₂ := S₂) (n - S₂) (by
        have hle : S₂ ≤ n := Nat.le_of_not_lt h
        have hlt : n < S₁ * S₂ + S₂ := by
          have := hn
          rw [Nat.succ_mul] at this
          exact this
        exact Nat.lt_of_add_lt_add_right (n := S₂) (by rw [Nat.sub_add_cancel hle]; exact hlt))
      (⟨res.1.val + 1, Nat.succ_lt_succ res.1.isLt⟩, res.2)

/-- Disjoint juxtaposition (tensor product) of two FSMs: state count is `M1.S * M2.S` and
channel count is `M1.C + M2.C`. -/
def tensor (M₁ M₂ : FSM) : FSM where
  S := M₁.S * M₂.S
  C := M₁.C + M₂.C
  step := fun s c =>
    let pair := decodePair s.val s.isLt
    let s₁ := pair.1
    let s₂ := pair.2
      if hc : c.val < M₁.C then
        match M₁.step s₁ ⟨c.val, hc⟩ with
        | none => none
        | some (s₁', c₁') =>
          some (encodeState s₁' s₂, ⟨c₁'.val, Nat.lt_of_lt_of_le c₁'.isLt (Nat.le_add_right _ _)⟩)
      else
        match M₂.step s₂ ⟨c.val - M₁.C, Nat.lt_of_add_lt_add_left (n := M₁.C) (by rw [Nat.add_sub_of_le (Nat.le_of_not_lt hc)]; exact c.isLt)⟩ with
        | none => none
        | some (s₂', c₂') =>
          some (encodeState s₁ s₂', ⟨M₁.C + c₂'.val, Nat.add_lt_add_left c₂'.isLt _⟩)


/-- Relabeling external channels of an FSM by a permutation `σ : Equiv (Fin M.C) (Fin M.C)`. -/
def relabel (M : FSM) (σ : Equiv (Fin M.C) (Fin M.C)) : FSM where
  S := M.S
  C := M.C
  step := fun s c =>
    match M.step s (σ.toFun c) with
    | none => none
    | some (s', c') => some (s', σ.invFun c')

/-- Bounded internal feedback execution for joining the last two channels (`C` and `C + 1`)
of an FSM `M` with `M.C = C + 2`. -/
def joinLoop (M : FSM) (C : Nat) (hC : M.C = C + 2) :
    Nat → Fin M.S → Fin (C + 2) → Option (Fin M.S × Fin C)
  | 0, _, _ => none
  | fuel + 1, s, c =>
    match M.step s ⟨c.val, Nat.lt_of_lt_of_eq c.isLt hC.symm⟩ with
    | none => none
    | some (s', c') =>
      if h : c'.val < C then
        some (s', ⟨c'.val, h⟩)
      else if c'.val = C then
        joinLoop M C hC fuel s' ⟨C + 1, Nat.lt_succ_self (C + 1)⟩
      else
        joinLoop M C hC fuel s' ⟨C, Nat.lt_succ_of_lt (Nat.lt_succ_self C)⟩

/-- Pairwise join of the last two channels (`C` and `C + 1`) of a `(C + 2)`-channel FSM,
producing a `C`-channel FSM with the same `M.S` states. -/
def joinLastTwo (M : FSM) (C : Nat) (hC : M.C = C + 2) : FSM where
  S := M.S
  C := C
  step := fun s c => joinLoop M C hC (2 * M.S + 1) s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩

/-- Inductive predicate: `M` can be built from finitely many copies of FSMs in `G` using
`k` generator instances via `tensor`, `relabel`, and `joinLastTwo`. -/
inductive BuildableWithCount (G : List FSM) : Nat → FSM → Prop
  | base {M : FSM} : M ∈ G → BuildableWithCount G 1 M
  | tensor {k₁ k₂ : Nat} {M₁ M₂ : FSM} :
      BuildableWithCount G k₁ M₁ → BuildableWithCount G k₂ M₂ →
      BuildableWithCount G (k₁ + k₂) (tensor M₁ M₂)
  | relabel {k : Nat} {M : FSM} (σ : Equiv (Fin M.C) (Fin M.C)) :
      BuildableWithCount G k M → BuildableWithCount G k (relabel M σ)
  | join {k : Nat} {M : FSM} (C : Nat) (hC : M.C = C + 2) :
      BuildableWithCount G k M → BuildableWithCount G k (joinLastTwo M C hC)

/-- `M` is buildable from a finite library `G` of component FSMs. -/
def Buildable (G : List FSM) (M : FSM) : Prop :=
  ∃ k : Nat, BuildableWithCount G k M

/-- Main theorem for composite finite-state machines (mo-85570). -/
theorem main :
    -- 1. Exact state-space impossibility: no finite set of FSMs builds every FSM
    (∀ G : List FSM, ∃ T : FSM,
      2 ≤ T.S ∧ T.C = 1 ∧ ∀ M : FSM, Buildable G M → M.S ≠ T.S) ∧
    -- 2. Exactness of bounded internal-loop detection in `joinLastTwo`
    (∀ (M : FSM) (C : Nat) (hC : M.C = C + 2) (s : Fin M.S) (c : Fin C),
      (joinLoop M C hC (2 * M.S + 1) s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = none →
        ∀ k : Nat, joinLoop M C hC k s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = none) ∧
      (∀ res : Fin M.S × Fin C,
        joinLoop M C hC (2 * M.S + 1) s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = some res →
        ∀ k : Nat, 2 * M.S + 1 ≤ k →
          joinLoop M C hC k s ⟨c.val, Nat.lt_trans c.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self C))⟩ = some res)) ∧
    -- 3. Finite component-count bound when every generator has >= 2 states
    (∀ (G : List FSM), (∀ g ∈ G, 2 ≤ g.S) →
      ∀ (k : Nat) (M : FSM), BuildableWithCount G k M → 2 ^ k ≤ M.S ∧ k < M.S) ∧
    -- 4. Unbounded component-count contrast when a 1-state generator is present
    (∃ G : List FSM, ∀ k : Nat, ∃ M : FSM, BuildableWithCount G (k + 1) M ∧ M.S = 1) ∧
    -- 5. Positive buildability & emergent internal-loop witness from loop-free components
    (∃ (G₀ : List FSM) (M : FSM),
      (∀ g ∈ G₀, IsLoopFree g) ∧
      Buildable G₀ M ∧
      (∃ (s : Fin M.S) (c : Fin M.C), M.step s c = none) ∧
      (∃ (s : Fin M.S) (c : Fin M.C) (res : Fin M.S × Fin M.C), M.step s c = some res)) := by
  sorry

end OMA.S_mo_85570

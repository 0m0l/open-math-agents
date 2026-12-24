import Mathlib

/-!
# Clockwise directings on a marked disc and the count `2 ^ (n - 1)`

Source: https://mathoverflow.net/q/68765 (question body definitions and comment [0]
by the author, third comment on the question).

In the question, a directing of a connected oriented surface `S` with marked points
`M` chooses an orientation for every non-contractible arc (up to endpoint-fixing
isotopy) with endpoints in `M`, and is called clockwise if for every triple of arcs
bounding a triangle in `S`, an odd number are oriented clockwise around the interior.
In comment [0], the author notes that on the closed unit disc with `n` marked points
on the boundary (including boundary arcs between marked points), there are `2 ^ (n - 1)`
clockwise directings, whereas the disc has only `1` spin structure (classified by
`H¹(D²; ℤ/2ℤ) ≅ Hom(π₁(D²), ℤ/2ℤ)`), and notes the bijection with clockwise directings
(equivalently Kasteleyn orientations on the dual trivalent tree) of a triangulation.

We formalize the marked disc with `n ≥ 1` boundary points labeled counter-clockwise
by `Fin n`, where arcs are unordered pairs of distinct vertices and a triple
`(i, j, k)` with `i < j < k` has clockwise boundary edges `j → i`, `k → j`, `i → k`.
We state:
1. Cyclic shift invariance of `IsClockwiseDirecting`.
2. Coboundary characterization: `d` is clockwise iff there exists `f : Fin n → Bool`
   with `d.dir i j = xor (decide (i < j)) (xor (f i) (f j))` for all `i ≠ j`.
3. Exact cardinality `Nat.card (ClockwiseDirecting n) = 2 ^ (n - 1)` for all `n ≥ 1`,
   together with the bijection induced by restricting to the `n - 1` consecutive
   boundary arcs `(i, i + 1)`.
4. For `n ≥ 3`, restricting to the `2 * n - 3` arcs of the fan triangulation from `0`
   (imposing odd clockwise parity on its `n - 2` triangles `(0, k, k + 1)`) is a
   bijection onto the fan-triangulation clockwise directings, hence they also number
   `2 ^ (n - 1)`.
5. The closed unit disc `D2` is contractible and has
   `Nat.card (FundamentalGroup D2 ⟨0, _⟩ →* Multiplicative (ZMod 2)) = 1`, which is
   strictly less than `Nat.card (ClockwiseDirecting n)` for every `n ≥ 2`.

What is not stated: the general surface classification asked in the question body,
the general correspondence with Kasteleyn orientations on arbitrary surfaces with
boundary, and the formal definition of spin structures via `Spin(2)` principal bundles.

Conventions: `dir i j = true` means the arc `{i, j}` is oriented from `i` to `j`.
`FundamentalGroup` is Mathlib's `FundamentalGroup` at basepoint `0 ∈ D2`.

Credit: @yhay81
-/

namespace OMA.S_mo_68765

/-- An orientation of every unordered pair of distinct marked points on the boundary
of an `n`-gon (`dir i j = true` means oriented from `i` to `j`). -/
structure Directing (n : ℕ) where
  dir : Fin n → Fin n → Bool
  diag : ∀ i : Fin n, dir i i = false
  antisymm : ∀ i j : Fin n, i ≠ j → dir j i = !(dir i j)

/-- A directing of the marked `n`-gon (vertices `0, ..., n - 1` in counter-clockwise
order) is clockwise if for every triangle `i < j < k`, an odd number of its three
clockwise boundary edges `j → i`, `k → j`, `i → k` are chosen. -/
def IsClockwiseDirecting (n : ℕ) (d : Directing n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k →
    Odd ((if d.dir j i then 1 else 0) + (if d.dir k j then 1 else 0) +
      (if d.dir i k then 1 else 0))

/-- The subtype of clockwise directings on the marked `n`-gon. -/
abbrev ClockwiseDirecting (n : ℕ) : Type := {d : Directing n // IsClockwiseDirecting n d}

/-- Cyclic shift of vertex labels by `1` modulo `n` (for `n ≥ 1`). -/
def cyclicShift (n : ℕ) (hn : 1 ≤ n) (d : Directing n) : Directing n where
  dir i j :=
    let σ : Fin n → Fin n := fun x => ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    d.dir (σ i) (σ j)
  diag i := d.diag _
  antisymm i j hij := by
    apply d.antisymm
    intro h
    apply hij
    apply Fin.ext
    have hval : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · have : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hval; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega

/-- A directing restricted to the `2 * n - 3` arcs of the fan triangulation from `0`
(the arcs `{0, k}` for `1 ≤ k < n` and `{k, k + 1}` for `1 ≤ k < n - 1`), satisfying
odd clockwise parity on each of the `n - 2` fan triangles `(0, k, k + 1)`. -/
def IsFanArc (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)

instance (n : ℕ) (i j : Fin n) : Decidable (IsFanArc n i j) := by
  unfold IsFanArc; infer_instance

structure FanClockwiseDirecting (n : ℕ) where
  dir : Fin n → Fin n → Bool
  off : ∀ i j : Fin n, ¬ IsFanArc n i j → dir i j = false
  antisymm : ∀ i j : Fin n, IsFanArc n i j → dir j i = !(dir i j)
  fan_odd : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n),
    Odd ((if dir ⟨k, by omega⟩ ⟨0, by omega⟩ then 1 else 0) +
      (if dir ⟨k + 1, hk2⟩ ⟨k, by omega⟩ then 1 else 0) +
      (if dir ⟨0, by omega⟩ ⟨k + 1, hk2⟩ then 1 else 0))

/-- The closed unit disc in `ℂ`. -/
abbrev D2 : Type := {z : ℂ // ‖z‖ ≤ 1}

theorem main :
    (∀ (n : ℕ) (hn : 1 ≤ n) (d : Directing n),
      IsClockwiseDirecting n d → IsClockwiseDirecting n (cyclicShift n hn d)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ d : Directing n,
      IsClockwiseDirecting n d ↔
        ∃ f : Fin n → Bool, ∀ i j : Fin n, i ≠ j →
          d.dir i j = xor (decide (i < j)) (xor (f i) (f j))) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      Nat.card (ClockwiseDirecting n) = 2 ^ (n - 1) ∧
      Function.Bijective (fun (d : ClockwiseDirecting n) (i : Fin (n - 1)) =>
        d.1.dir ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)) ∧
    (∀ (n : ℕ), 3 ≤ n →
      Function.Bijective (fun (d : ClockwiseDirecting n) =>
        ({ dir := fun i j => if IsFanArc n i j then d.1.dir i j else false
           off := fun _ _ h => if_neg h
           antisymm := fun i j h => by
             have h' : IsFanArc n j i := by
               rcases h with ⟨hne, hfan⟩
               exact ⟨hne.symm, by tauto⟩
             rw [if_pos h', if_pos h]
             exact d.1.antisymm i j h.1
           fan_odd := fun k hk1 hk2 => by
             have h1 : IsFanArc n ⟨k, by omega⟩ ⟨0, by omega⟩ :=
               ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl rfl)⟩
             have h2 : IsFanArc n ⟨k + 1, hk2⟩ ⟨k, by omega⟩ :=
               ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr (Or.inr rfl))⟩
             have h3 : IsFanArc n ⟨0, by omega⟩ ⟨k + 1, hk2⟩ :=
               ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl rfl⟩
             simp only [if_pos h1, if_pos h2, if_pos h3]
             exact d.2 ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk2⟩
               (by exact Fin.mk_lt_mk.mpr (by omega))
               (by exact Fin.mk_lt_mk.mpr (by omega)) } : FanClockwiseDirecting n)) ∧
      Nat.card (FanClockwiseDirecting n) = 2 ^ (n - 1)) ∧
    (ContractibleSpace D2 ∧
      Nat.card (FundamentalGroup D2 ⟨0, by simp⟩ →* Multiplicative (ZMod 2)) = 1 ∧
      ∀ n : ℕ, 2 ≤ n →
        Nat.card (FundamentalGroup D2 ⟨0, by simp⟩ →* Multiplicative (ZMod 2)) <
          Nat.card (ClockwiseDirecting n)) := by
  sorry

end OMA.S_mo_68765

import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2

-- Credit: @Oceanswave

/-!
# Reduction R1 of `GracefulLabeling.graceful_tree_conjecture.R2.H2`

Establishes the sharp six-adic width-multiplicity threshold `m ≤ 5` for the single-collision
hypothesis `H2` of `GracefulLabeling.graceful_tree_conjecture.R2`:
* `H1`: for every finite simple graph `T` with `m = T.edgeFinset.card ≤ 5`, any injective labeling
  `f : V → {0, …, m}` satisfying the six-adic divisibility counts `counts f` already satisfies the
  target conclusion with `g = f` (it is graceful for `m ≤ 4`, and for `m = 5` is either graceful
  or has a single `{2, 4}` collision);
* `H2`: narrows `R2.H2` to trees with `6 ≤ T.edgeFinset.card` (the first size where coprime-to-`6`
  widths `{1, 5}` can collide simultaneously with `{2, 4}`).
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1

open SimpleGraph

/-- Sharp six-adic threshold (`m ≤ 5`): the divisibility counts `counts f` alone already imply
that `f` is graceful (`m ≤ 4`) or has at most a single collision (`m = 5`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.edgeFinset.card ≤ 5 →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨ a = m / 6 ^ j →
      (T.edgeFinset.filter (fun e => 6 ^ j * a ∣ width f e)).card = m / (6 ^ j * a)
    ∀ f : V → ℕ, Function.Injective f → (∀ x, f x ≤ m) → counts f →
      (∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d) ∨
        ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc 1 m, a ≠ b ∧
          T.edgeFinset.val.map (width f) + {b} = (Finset.Icc 1 m).val + {a}

/-- Single-collision realization hypothesis `R2.H2` narrowed to trees with at least `6` edges. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 6 ≤ T.edgeFinset.card →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨ a = m / 6 ^ j →
      (T.edgeFinset.filter (fun e => 6 ^ j * a ∣ width f e)).card = m / (6 ^ j * a)
    (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧ counts g ∧
      ((∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d) ∨
        ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc 1 m, a ≠ b ∧
          T.edgeFinset.val.map (width g) + {b} = (Finset.Icc 1 m).val + {a})

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R2.H2 := by
  intro h1 h2 V _ _ T _ hT
  dsimp only
  intro hf
  by_cases hle : T.edgeFinset.card ≤ 5
  · obtain ⟨f, hinj, hbd, hcnt⟩ := hf
    exact ⟨f, hinj, hbd, hcnt, h1 T hle f hinj hbd hcnt⟩
  · exact h2 T hT (by omega) hf

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R1

import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
# Canonical Binary-XOR Normalization of Translation Label-Cover Permutations

Eliminates the existential alphabet size `q` and coordinate isomorphism
`c : Fin q ≃ (Fin s → ZMod 2)` from
`wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H1`:

* `H1`: for every `s ≥ 1`, `2 ≤ 2^s` and the canonical binary encoding
  `c : Fin (2^s) ≃ (Fin s → ZMod 2)` identifies additive translations in `(Fin s → ZMod 2)`
  precisely with bitwise-XOR permutations `i ↦ i ^^^ w` on `Fin (2^s)`.
* `H2`: the 3LIN-to-MatrixGap reduction formulated directly on alphabet `Fin (2^s)` with
  explicit bitwise-XOR edge permutations.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_wp_unique_games_conjecture

/-- Canonical binary encoding `Fin (2^s) ≃ (Fin s → ZMod 2)` identifying bitwise-XOR
permutations with additive translations over `ZMod 2`. -/
def H1 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    2 ≤ 2 ^ s ∧
    ∃ c : Fin (2 ^ s) ≃ (Fin s → ZMod 2),
      ∀ π : Equiv.Perm (Fin (2 ^ s)),
        (∃ w : Fin (2 ^ s), ∀ i : Fin (2 ^ s), (π i).val = i.val ^^^ w.val) ↔
        (∃ v : Fin s → ZMod 2, ∀ i : Fin (2 ^ s), c (π i) = c i + v)

/-- 3LIN-to-MatrixGap reduction on `Fin (2^s)` with explicit bitwise-XOR edge permutations. -/
def H2 : Prop :=
  let Table := (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}
  let bits := fun t : Table => ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap fun n => List.replicate n true ++ [false]
  let distinct := fun t : Table => ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let success := fun (t : Table) (a : Fin t.1 → Bool) =>
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) / t.2.val.length
  let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1, q, G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  ∀ d : ℚ, 0 < d → ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1 / 100 ∧
    ∃ (s : ℕ) (_ : 1 ≤ s) (f : Table → Mat (2 ^ s)),
    PolyTime bits mb f ∧
    (∀ t, ∀ e ∈ (f t).2.val, ∃ w : Fin (2 ^ s), ∀ i : Fin (2 ^ s), (e.2.2 i).val = i.val ^^^ w.val) ∧
    ∀ t, distinct t →
      ((∃ a, 1 - ξ ≤ success t a) → ∃ a, 1 - (d : ℝ) ≤ frac (f t) a) ∧
      ((∀ a, success t a ≤ 4 / 5) → ∀ a, frac (f t) a ≤ 99 / 100)

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 d hd
  obtain ⟨ξ, hξ, hξ', s, hs, f, hpoly, hxor, hgap⟩ := h2 d hd
  obtain ⟨h2s, c, hchar⟩ := h1 s hs
  refine ⟨ξ, hξ, hξ', 2 ^ s, s, h2s, hs, c, f, hpoly, ?_, hgap⟩
  intro t e he
  exact (hchar e.2.2).mp (hxor t e he)

end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1

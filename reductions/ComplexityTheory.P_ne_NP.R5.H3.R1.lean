import OMAReductions.R_ComplexityTheory_P_ne_NP_R5

/-!
# Hennie–Rabin / Maass Block-Crossing-Sequence Reduction for `R5.H3`

Splits `OMA.R_ComplexityTheory_P_ne_NP_R5.H3` (`MCSP[2^⌊√n⌋] ∉ DTIME_1[N^1.01]`)
into two hypotheses via crossing-sequence averaging and block-local cut-and-paste:
- `H1`: General Hennie–Rabin / Maass block-crossing-sequence decomposition:
  any deterministic 1-way input, 1 two-way work-tape computation deciding `P` on `tt`
  within `T ≤ C * (|tt| + 2)^1.01` steps yields an equivalent block-local
  crossing-sequence refutation of `¬ P` of block width `B = 2^⌊log₂(|tt|+1)/2⌋`,
  crossing count `L ≤ T / B`, and total replay time `≤ C * (|tt| + 2)^1.01`, where
  every work-tape block `k : ℤ` is verified independently on a finite `B`-cell tape.
- `H2`: Open lower bound: `MCSP[2^⌊√n⌋]` admits no uniform block-local
  crossing-sequence refutation system (`coNTISP`-style lower bound).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1

def H1 : Prop :=
  ∀ (P : Prop) (Q A C : ℕ) (hQ : 0 < Q) (hA : 0 < A)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3))
    (tt : List Bool),
    let f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) → _ := fun
      | .inl b => .inl b
      | .inr (st, i, t, h) => match δ st tt[i]? (t h) with
        | .inl b => .inl b
        | .inr (st', a, s, d) =>
          .inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
    let B := 2 ^ (Nat.log 2 (tt.length + 1) / 2)
    let fB : Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ) → _ := fun
      | .inl b => .inl b
      | .inr (st, i, l, o) => if h : 0 ≤ o ∧ o < B then
          match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
          | .inl b => .inl b
          | .inr (st', a, s, d) =>
            .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1)
        else .inr (st, i, l, o)
    (∃ (T : ℕ) (b : Bool), (T : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) ∧
      f^[T] (.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = .inl b ∧ (b = true ↔ P)) →
    (¬ P ↔ ∃ (r : Fin B) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)),
      (∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0)) ∧ B * (g.length - 1) ≤ (g.map (·.2.1)).sum ∧
      ((g.map (·.2.1)).sum : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) ∧
      ∀ k : ℤ, ((List.range g.length).foldl (fun acc j => match acc, g[j]? with
        | some l, some (kj, dt, st, o, i) => if kj = k then
            match fB^[dt] (.inr (st, i, l, o.val)), g[j + 1]? with
            | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
              if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * B) then some l' else none
            | .inl false, none => some l
            | _, _ => none else some l
        | _, _ => none) (some (fun _ : Fin B => ⟨0, hA⟩))).isSome)

def H2 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ), g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
      tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
        (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  ¬ ∃ (Q A C : ℕ) (hQ : 0 < Q) (hA : 0 < A)
    (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
    ∀ tt : List Bool,
      let B := 2 ^ (Nat.log 2 (tt.length + 1) / 2)
      let fB : Sum Bool (Fin Q × ℕ × (Fin B → Fin A) × ℤ) → _ := fun
        | .inl b => .inl b
        | .inr (st, i, l, o) => if h : 0 ≤ o ∧ o < B then
            match δ st tt[i]? (l ⟨o.toNat, by omega⟩) with
            | .inl b => .inl b
            | .inr (st', a, s, d) =>
              .inr (st', if a then i + 1 else i, Function.update l ⟨o.toNat, by omega⟩ s, o + d.val - 1)
          else .inr (st, i, l, o)
      ¬ isMCSP tt ↔ ∃ (r : Fin B) (g : List (ℤ × ℕ × Fin Q × Fin B × ℕ)),
        (∃ d, g[0]? = some (0, d, ⟨0, hQ⟩, r, 0)) ∧ B * (g.length - 1) ≤ (g.map (·.2.1)).sum ∧
        ((g.map (·.2.1)).sum : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ) ∧
        ∀ k : ℤ, ((List.range g.length).foldl (fun acc j => match acc, g[j]? with
          | some l, some (kj, dt, st, o, i) => if kj = k then
              match fB^[dt] (.inr (st, i, l, o.val)), g[j + 1]? with
              | .inr (st1, i1, l', o1), some (k', _, st', o', i') =>
                if (st1, i1, o1) = (st', i', (o'.val : ℤ) + (k' - kj) * B) then some l' else none
              | .inl false, none => some l
              | _, _ => none else some l
          | _, _ => none) (some (fun _ : Fin B => ⟨0, hA⟩))).isSome

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R5.H3 :=
  fun h1 h2 ⟨Q, A, C, hQ, hA, δ, hrun⟩ =>
    h2 ⟨Q, A, C, hQ, hA, δ, fun tt => h1 _ Q A C hQ hA δ tt (hrun tt)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1

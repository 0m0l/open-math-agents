import OMAReductions.R_wp_overfull_conjecture_R3_H1_R1_H2_R1

/-!
The repair theorem (step H1 of the parent: tolerances `(0.036, 0.151, 0.036)`, `Δ ≥ 3·2^94`) from the
circuit decomposition C5 (H1), the repair at the tolerance `2^-35` for `Δ ≥ 2^51` from C5 (H2, which
contains balancing), and the amplification from `2^-35` to the parent's tolerances (H3).
`R N₀ α β ε` below is the repair statement with threshold `N₀` and tolerances `α β ε`.
All three holes are proved in the companion proof files; `main` only combines them.
-/

namespace OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H1_R1

/-- C5: an Eulerian, admissible 2-labelled edge set has a decomposition into labelled circuits. -/
def H1 : Prop :=
  ∀ (E : Type) [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ),
    (∀ e, lab e 0 ≠ lab e 1) →
    (∀ x, Even {i : E × Fin 2 | lab i.1 i.2 = x}.ncard) →
    (∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ),
      2 * {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ (lab i.1 0 ∈ S ↔ lab i.1 1 ∉ S)}.ncard
        ≤ {e | lab e 0 ∈ S ↔ lab e 1 ∉ S}.ncard) →
    ∃ col : E → ℕ, (∀ j x, {i : E × Fin 2 | col i.1 = j ∧ lab i.1 i.2 = x}.ncard ∈ ({0, 2} : Set ℕ)) ∧
      ∀ i i' : E × Fin 2, i ≠ i' → col i.1 = col i'.1 → lab i.1 i.2 = lab i'.1 i'.2 →
        prt i.1 i.2 ≠ prt i'.1 i'.2

def H2 : Prop :=
  (∀ (E : Type) [Fintype E] (lab : E → Fin 2 → Fin 4) (prt : E → Fin 2 → ℕ),
     (∀ e, lab e 0 ≠ lab e 1) →
     (∀ x, Even {i : E × Fin 2 | lab i.1 i.2 = x}.ncard) →
     (∀ (S : Set (Fin 4)) (x : Fin 4) (F : ℕ),
       2 * {i : E × Fin 2 | lab i.1 i.2 = x ∧ prt i.1 i.2 = F ∧ (lab i.1 0 ∈ S ↔ lab i.1 1 ∉ S)}.ncard
         ≤ {e | lab e 0 ∈ S ↔ lab e 1 ∉ S}.ncard) →
     ∃ col : E → ℕ, (∀ j x, {i : E × Fin 2 | col i.1 = j ∧ lab i.1 i.2 = x}.ncard ∈ ({0, 2} : Set ℕ)) ∧
       ∀ i i' : E × Fin 2, i ≠ i' → col i.1 = col i'.1 → lab i.1 i.2 = lab i'.1 i'.2 →
         prt i.1 i.2 ≠ prt i'.1 i'.2) →
  let R := fun (N₀ : ℕ) (α β ε : ℝ) => ∀ D : ℕ, N₀ ≤ D → ∀ (W : Type) [Fintype W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (a : W → Option (Fin 4)) (p : Fin 4 → ℕ),
    let x : ℝ := D
    let col := fun f : W → W → Fin D =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    let cv := fun (f : W → W → Fin D) c v => ∃ w, J.Adj v w ∧ f v w = c
    let gd := fun f c => (∀ u, a u = none → cv f c u) ∧ ∀ i, ({v | a v = some i ∧ cv f c v}.ncard + p i) % 2 = 0
    (∀ x y, J.Adj x y → a x = none ∨ a x ≠ a y) →
    (∀ u, a u = none → J.degree u = D) → {u | a u = none}.ncard ≤ α * x →
    (∀ v, a v ≠ none → J.degree v ≤ β * x) → J.edgeFinset.card ≤ ε * x ^ 2 →
    (∀ i, (∑ v, if a v = some i then J.degree v else 0) % 2 = D * p i % 2) →
    (∃ f, col f ∧ {c | ¬ gd f c}.ncard ≤ 2) →
    (∀ (S : Finset W) (I : Finset (Fin 4)) r, (∀ v i, a v = some i → (v ∈ S ↔ i ∈ I)) →
      ({v | v ∈ S ∧ a v = none}.ncard + ∑ i ∈ I, p i) % 2 = r →
      let d := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
      if r = 1 then D ≤ ∑ v ∈ S, d v else ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
    ∃ f, col f ∧ ∀ c, gd f c
  R (2 ^ 51) (1 / 2 ^ 35) (1 / 2 ^ 35) (1 / 2 ^ 35)

def H3 : Prop :=
  let R := fun (N₀ : ℕ) (α β ε : ℝ) => ∀ D : ℕ, N₀ ≤ D → ∀ (W : Type) [Fintype W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (a : W → Option (Fin 4)) (p : Fin 4 → ℕ),
    let x : ℝ := D
    let col := fun f : W → W → Fin D =>
      (∀ v w, J.Adj v w → f v w = f w v) ∧ ∀ v w u, J.Adj v w → J.Adj v u → f v w = f v u → w = u
    let cv := fun (f : W → W → Fin D) c v => ∃ w, J.Adj v w ∧ f v w = c
    let gd := fun f c => (∀ u, a u = none → cv f c u) ∧ ∀ i, ({v | a v = some i ∧ cv f c v}.ncard + p i) % 2 = 0
    (∀ x y, J.Adj x y → a x = none ∨ a x ≠ a y) →
    (∀ u, a u = none → J.degree u = D) → {u | a u = none}.ncard ≤ α * x →
    (∀ v, a v ≠ none → J.degree v ≤ β * x) → J.edgeFinset.card ≤ ε * x ^ 2 →
    (∀ i, (∑ v, if a v = some i then J.degree v else 0) % 2 = D * p i % 2) →
    (∃ f, col f ∧ {c | ¬ gd f c}.ncard ≤ 2) →
    (∀ (S : Finset W) (I : Finset (Fin 4)) r, (∀ v i, a v = some i → (v ∈ S ↔ i ∈ I)) →
      ({v | v ∈ S ∧ a v = none}.ncard + ∑ i ∈ I, p i) % 2 = r →
      let d := fun v => {w | J.Adj v w ∧ (v ∈ S ↔ w ∉ S)}.ncard
      if r = 1 then D ≤ ∑ v ∈ S, d v else ∀ v, 2 * d v ≤ ∑ v ∈ S, d v) →
    ∃ f, col f ∧ ∀ c, gd f c
  R (2 ^ 51) (1 / 2 ^ 35) (1 / 2 ^ 35) (1 / 2 ^ 35) → R (3 * 2 ^ 94) 0.036 0.151 0.036

theorem main : H1 → H2 → H3 → OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H1_R1

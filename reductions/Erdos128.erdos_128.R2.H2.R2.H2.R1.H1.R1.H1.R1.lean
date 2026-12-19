import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

/-! Four weight strata for the pentagon-light Vega13 sparse-half problem.
The pair masses are p0+p4 and p1+p2. Threshold equality belongs to the upper stratum. -/
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1
open scoped Classical

def H1 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H2 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    w (Sum.inl 0) + w (Sum.inl 4) < 11 / 50 →
    11 / 50 ≤ w (Sum.inl 1) + w (Sum.inl 2) →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H3 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    11 / 50 ≤ w (Sum.inl 0) + w (Sum.inl 4) →
    w (Sum.inl 1) + w (Sum.inl 2) < 11 / 50 →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H4 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    11 / 50 ≤ w (Sum.inl 0) + w (Sum.inl 4) →
    11 / 50 ≤ w (Sum.inl 1) + w (Sum.inl 2) →
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro g1 g2 g3 g4
  dsimp only [OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1]
  intro w hn hm hp h10 h30 h43 hP hD hI
  by_cases a : 11 / 50 ≤ w (Sum.inl 0) + w (Sum.inl 4)
  · by_cases b : 11 / 50 ≤ w (Sum.inl 1) + w (Sum.inl 2)
    · exact g4 w a b hn hm hp h10 h30 h43 hP hD hI
    · exact g3 w a (lt_of_not_ge b) hn hm hp h10 h30 h43 hP hD hI
  · by_cases b : 11 / 50 ≤ w (Sum.inl 1) + w (Sum.inl 2)
    · exact g2 w (lt_of_not_ge a) b hn hm hp h10 h30 h43 hP hD hI
    · exact g1 w (lt_of_not_ge a) (lt_of_not_ge b) hn hm hp h10 h30 h43 hP hD hI

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1

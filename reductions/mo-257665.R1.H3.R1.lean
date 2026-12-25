import OMAReductions.R_mo_257665_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_257665

namespace OMA.R_mo_257665_R1_H3_R1

def H1 : Prop :=
  ∃ (x₀ : Sphere 3) (p : GenLoop (Fin 4) (Sphere 3) x₀),
    (∀ k : Fin 4, x₀.val k = if k = 0 then 1 else 0) ∧
    ∀ (N : ℕ), 14 ≤ N →
      ∀ (v : Fin 4 → ℕ) (hv : ∀ i : Fin 4, v i ≤ N) (j : Fin 4) (b : Bool),
        let u : Fin 4 → unitInterval := fun i =>
          ⟨(v i : ℝ) / (N : ℝ),
            ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (hv i)) (Nat.cast_nonneg N)⟩⟩
        (∀ k : Fin 4, |(p.val u).val k| ≤ |(p.val u).val j|) →
        b = decide ((p.val u).val j < 0) →
        let y : Fin 4 → ℤ := fun i => 2 * (v i : ℤ) - (N : ℤ)
        let r2 : ℤ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
        let s : ℤ := max 0 ((N : ℤ) ^ 2 - r2)
        let q : Fin 4 → ℤ :=
          ![(N : ℤ) ^ 2 * (r2 - s),
            2 * s * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2),
            4 * s * (y 0 * y 2 + y 1 * y 3),
            4 * s * (y 1 * y 2 - y 0 * y 3)]
        (∀ k : Fin 4, |q k| ≤ |q j|) ∧ (if b then q j < 0 else 0 < q j)

def H2 : Prop :=
  ∀ (x₀ : Sphere 3) (p : GenLoop (Fin 4) (Sphere 3) x₀),
    (∀ k : Fin 4, x₀.val k = if k = 0 then 1 else 0) →
    GenLoop.Homotopic p GenLoop.const →
    ∃ (N : ℕ) (Φ : (Fin 5 → ℕ) → Fin 4 × Bool),
      14 ≤ N ∧
      (∀ u w : Fin 5 → ℕ,
        (∀ r : Fin 5, u r ≤ N ∧ w r ≤ N ∧ u r ≤ w r + 1 ∧ w r ≤ u r + 1) →
        ¬ ((Φ u).1 = (Φ w).1 ∧ (Φ u).2 ≠ (Φ w).2)) ∧
      (∀ u : Fin 5 → ℕ,
        (∀ r : Fin 5, u r ≤ N) →
        (u 0 = N ∨ ∃ i : Fin 4, u i.succ = 0 ∨ u i.succ = N) →
        Φ u = (0, false)) ∧
      (∀ (v : Fin 4 → ℕ) (hv : ∀ i : Fin 4, v i ≤ N),
        let u : Fin 4 → unitInterval := fun i =>
          ⟨(v i : ℝ) / (N : ℝ),
            ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr (hv i)) (Nat.cast_nonneg N)⟩⟩
        (∀ k : Fin 4, |(p.val u).val k| ≤ |(p.val u).val (Φ (Fin.cons 0 v)).1|) ∧
        (Φ (Fin.cons 0 v)).2 = decide ((p.val u).val (Φ (Fin.cons 0 v)).1 < 0))

def H3 : Prop :=
  ∀ (N : ℕ) (Φ : (Fin 5 → ℕ) → Fin 4 × Bool),
    14 ≤ N →
    (∀ u w : Fin 5 → ℕ,
      (∀ r : Fin 5, u r ≤ N ∧ w r ≤ N ∧ u r ≤ w r + 1 ∧ w r ≤ u r + 1) →
      ¬ ((Φ u).1 = (Φ w).1 ∧ (Φ u).2 ≠ (Φ w).2)) →
    (∀ u : Fin 5 → ℕ,
      (∀ r : Fin 5, u r ≤ N) →
      (u 0 = N ∨ ∃ i : Fin 4, u i.succ = 0 ∨ u i.succ = N) →
      Φ u = (0, false)) →
    ¬ (∀ v : Fin 4 → ℕ, (∀ i : Fin 4, v i ≤ N) →
      let y : Fin 4 → ℤ := fun i => 2 * (v i : ℤ) - (N : ℤ)
      let r2 : ℤ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
      let s : ℤ := max 0 ((N : ℤ) ^ 2 - r2)
      let q : Fin 4 → ℤ :=
        ![(N : ℤ) ^ 2 * (r2 - s),
          2 * s * (y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2),
          4 * s * (y 0 * y 2 + y 1 * y 3),
          4 * s * (y 1 * y 2 - y 0 * y 3)]
      (∀ k : Fin 4, |q k| ≤ |q (Φ (Fin.cons 0 v)).1|) ∧
      (if (Φ (Fin.cons 0 v)).2 then q (Φ (Fin.cons 0 v)).1 < 0
       else 0 < q (Φ (Fin.cons 0 v)).1))

theorem main : H1 → H2 → H3 → OMA.R_mo_257665_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨x₀, p, hx₀, hpQ⟩ := h1
  refine ⟨x₀, ⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) x₀) p,
    Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) x₀) GenLoop.const, ?_⟩⟩
  intro heq
  have hhom : GenLoop.Homotopic p GenLoop.const := Quotient.exact heq
  obtain ⟨N, Φ, hN, hanti, hbdry, hbot⟩ := h2 x₀ p hx₀ hhom
  apply h3 N Φ hN hanti hbdry
  intro v hv
  obtain ⟨hmax, hsgn⟩ := hbot v hv
  exact hpQ N hN v hv (Φ (Fin.cons 0 v)).1 (Φ (Fin.cons 0 v)).2 hmax hsgn

end OMA.R_mo_257665_R1_H3_R1

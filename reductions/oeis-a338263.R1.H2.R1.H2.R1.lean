import OMAReductions.R_oeis_a338263_R1_H2_R1

-- Coordinate-zero polynomial families for A338263.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a338263_R1_H2_R1_H2_R1

private def Chart (m : ℕ) : Prop :=
  ∃ r u d : ℕ, 7 * u ≤ 3 * r^2 ∧
    m = d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2)

private theorem witness (r u d : ℕ) (h : 7 * u ≤ 3 * r^2) :
    ∃ w x y z : ℕ,
      d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2) =
        2*w^2 + x^2 + y^2 + z^2 ∧
      IsSquare (w * (3*x + 7*y + 10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  let X := 3 * r^2 - 7 * u
  have hX : X + 7*u = 3*r^2 := Nat.sub_add_cancel h
  have hL : 3*X + 7*(3*u) = 9*r^2 := by omega
  refine ⟨d, d*X, d*(3*u), 0, ?_, ?_, Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))⟩
  · change d^2 * (2 + X^2 + (3*u)^2) = _
    ring
  · refine ⟨d*(3*r), ?_⟩
    calc
      d * (3 * (d * X) + 7 * (d * (3 * u)) + 10 * 0) =
          d^2 * (3*X + 7*(3*u)) := by ring
      _ = _ := by rw [hL]; ring

private theorem chart_pair {m : ℕ} (hm : Chart m)
    (t : ℕ) (ht : t ∈ ({m, 4*m} : Finset ℕ)) :
    ∃ w x y z : ℕ, t = 2*w^2 + x^2 + y^2 + z^2 ∧
      IsSquare (w * (3*x + 7*y + 10*z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z) := by
  obtain ⟨r, u, d, h, rfl⟩ := hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact witness r u d h
  · convert witness r u (2*d) h using 1 <;> ring

def H1 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → 2000 < m → (¬ ∃ r u d : ℕ, 7 * u ≤ 3 * r^2 ∧
      m = d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2)) → m % 16 = 7 →
    ∀ t ∈ ({m, 4*m} : Finset ℕ),
      ∃ w x y z : ℕ, t = 2*w^2 + x^2 + y^2 + z^2 ∧
        IsSquare (w * (3*x + 7*y + 10*z)) ∧
        (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ m : ℕ, m % 8 = 7 → 2000 < m → (¬ ∃ r u d : ℕ, 7 * u ≤ 3 * r^2 ∧
      m = d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2)) → m % 16 = 15 →
    ∀ t ∈ ({m, 4*m} : Finset ℕ),
      ∃ w x y z : ℕ, t = 2*w^2 + x^2 + y^2 + z^2 ∧
        IsSquare (w * (3*x + 7*y + 10*z)) ∧
        (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1_H2_R1.H2 := by
  intro h1 h2 m hm hl t ht
  by_cases hc : Chart m
  · exact chart_pair hc t ht
  · by_cases hr : m % 16 = 7
    · exact h1 m hm hl hc hr t ht
    · exact h2 m hm hl hc (by omega) t ht

end OMA.R_oeis_a338263_R1_H2_R1_H2_R1

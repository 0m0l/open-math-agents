import OMAStatements.S_mo_449544
import Mathlib

namespace OMA449544

open OMA.S_mo_449544

noncomputable def det3 {R : Type} [CommRing R] (a b c : Fin 3 → R) : R := (Matrix.of ![a, b, c]).det

theorem det3_eq {R : Type} [CommRing R] (a b c : Fin 3 → R) : det3 a b c =
    a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1
      - a 2 * b 1 * c 0 := by
  simp [det3, Matrix.det_fin_three]

theorem key (l0 l1 l2 v w x : Fin 3 → ℝ) :
    det3 l0 l1 l2 ^ 2 * det3 v w x =
      det3 ![det3 v l1 l2, det3 l0 v l2, det3 l0 l1 v] ![det3 w l1 l2, det3 l0 w l2, det3 l0 l1 w]
        ![det3 x l1 l2, det3 l0 x l2, det3 l0 l1 x] := by
  simp only [det3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem special (α β γ δ ε ζ : ℝ) :
    det3 ![α, β, 0] ![0, γ, δ] ![ε, 0, ζ] = α * γ * ζ + β * δ * ε := by
  simp only [det3_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem final (α β γ δ ε ζ : Fin 3 → ℝ) (hβ : ∀ a, β a ≠ 0) (hα0 : α 0 ≠ 0)
    (hδ : ∀ b, δ b ≠ 0) (hγ0 : γ 0 ≠ 0) (hζ : ∀ c, ζ c ≠ 0)
    (R1 : α 2 * γ 0 * ζ 2 + β 2 * δ 0 * ε 2 = 0)
    (R2 : α 0 * γ 2 * ζ 2 + β 0 * δ 2 * ε 2 = 0)
    (R3 : α 2 * γ 2 * ζ 1 + β 2 * δ 2 * ε 1 = 0)
    (R4 : α 1 * γ 0 * ζ 1 + β 1 * δ 0 * ε 1 = 0)
    (R5 : α 0 * γ 1 * ζ 1 + β 0 * δ 1 * ε 1 = 0)
    (R6 : α 1 * γ 1 * ζ 0 + β 1 * δ 1 * ε 0 = 0)
    (R7 : α 0 * γ 0 * ζ 0 + β 0 * δ 0 * ε 0 = 0)
    (N1 : α 1 * γ 0 * ζ 0 + β 1 * δ 0 * ε 0 ≠ 0) : False := by
  set X : Fin 3 → ℝ := fun a => α a / β a with hX
  set Y : Fin 3 → ℝ := fun b => γ b / δ b with hY
  set W : Fin 3 → ℝ := fun c => -ε c / ζ c with hW
  have hF : ∀ a b c, α a * γ b * ζ c + β a * δ b * ε c = β a * δ b * ζ c * (X a * Y b - W c) := by
    intro a b c
    simp only [hX, hY, hW]
    field_simp [hβ a, hδ b, hζ c]
    ring
  have z : ∀ a b c, α a * γ b * ζ c + β a * δ b * ε c = 0 → X a * Y b = W c := by
    intro a b c h
    rw [hF] at h
    have := mul_ne_zero (mul_ne_zero (hβ a) (hδ b)) (hζ c)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h this
    · linarith
  have h1 := z _ _ _ R1
  have h2 := z _ _ _ R2
  have h3 := z _ _ _ R3
  have h4 := z _ _ _ R4
  have h5 := z _ _ _ R5
  have h6 := z _ _ _ R6
  have h7 := z _ _ _ R7
  have n1 : X 1 * Y 0 ≠ W 0 := by
    intro h; apply N1; rw [hF, h, sub_self, mul_zero]
  have hX0 : X 0 ≠ 0 := div_ne_zero hα0 (hβ 0)
  have hY0 : Y 0 ≠ 0 := div_ne_zero hγ0 (hδ 0)
  have e1 : (X 1 ^ 2 - X 0 ^ 2) * Y 0 = 0 := by
    have : X 1 * Y 0 = X 0 * Y 1 := by rw [h4, h5]
    have : X 1 * Y 1 = X 0 * Y 0 := by rw [h6, h7]
    linear_combination X 1 * ‹X 1 * Y 0 = X 0 * Y 1› + X 0 * this
  have e2 : X 1 ^ 2 = X 0 ^ 2 := by
    rcases mul_eq_zero.mp e1 with h | h
    · linarith
    · exact absurd h hY0
  have e3 : X 1 ≠ X 0 := by
    intro h; apply n1; rw [h, h7]
  have e4 : X 1 = -X 0 := by
    have : (X 1 - X 0) * (X 1 + X 0) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) e3
    · linarith
  have e5 : (X 2 ^ 2 - X 0 * X 1) * Y 0 = 0 := by
    have a1 : X 2 * Y 0 = X 0 * Y 2 := by rw [h1, h2]
    have a2 : X 2 * Y 2 = X 1 * Y 0 := by rw [h3, h4]
    linear_combination X 2 * a1 + X 0 * a2
  have e6 : X 2 ^ 2 = X 0 * X 1 := by
    rcases mul_eq_zero.mp e5 with h | h
    · linarith
    · exact absurd h hY0
  rw [e4] at e6
  have : 0 < X 0 ^ 2 := by positivity
  nlinarith [sq_nonneg (X 2)]

end OMA449544

open OMA.S_mo_449544 OMA449544 in
theorem OMA.solution : type_of% @OMA.S_mo_449544.main := by
  rintro ⟨l, -, hl⟩
  have hc : ∀ i j k : Fin 15, (det3 (l i) (l j) (l k) = 0 ↔ det3 (Lc i) (Lc j) (Lc k) = 0) :=
    fun i j k => hl i j k
  have cz : ∀ i j k : Fin 15, det3 (Lc i) (Lc j) (Lc k) = 0 → det3 (l i) (l j) (l k) = 0 :=
    fun i j k h => (hc i j k).mpr h
  have cn : ∀ i j k : Fin 15, det3 (Lc i) (Lc j) (Lc k) ≠ 0 → det3 (l i) (l j) (l k) ≠ 0 :=
    fun i j k h h' => h ((hc i j k).mp h')
  let A : Fin 3 → Fin 15 := ![3, 4, 5]
  let B : Fin 3 → Fin 15 := ![7, 8, 9]
  let C : Fin 3 → Fin 15 := ![11, 12, 13]
  have zR : ∀ a, det3 (l 0) (l 1) (l (A a)) = 0 := by
    intro a; apply cz; fin_cases a <;> simp [A, det3_eq, Lc, uu]
  have zP : ∀ b, det3 (l (B b)) (l 1) (l 2) = 0 := by
    intro b; apply cz; fin_cases b <;> simp [B, det3_eq, Lc, uu]
  have zQ : ∀ c, det3 (l 0) (l (C c)) (l 2) = 0 := by
    intro c; apply cz; fin_cases c <;> simp [C, det3_eq, Lc, uu]
  have hD : det3 (l 0) (l 1) (l 2) ≠ 0 := by
    apply cn; simp [det3_eq, Lc, uu]
  have hβ : ∀ a, det3 (l 0) (l (A a)) (l 2) ≠ 0 := by
    intro a; apply cn; fin_cases a <;> simp [A, det3_eq, Lc, uu]
  have hα0 : det3 (l (A 0)) (l 1) (l 2) ≠ 0 := by
    apply cn; simp [A, det3_eq, Lc, uu]
  have hδ : ∀ b, det3 (l 0) (l 1) (l (B b)) ≠ 0 := by
    intro b; apply cn; fin_cases b <;> simp [B, det3_eq, Lc, uu]
  have hγ0 : det3 (l 0) (l (B 0)) (l 2) ≠ 0 := by
    apply cn; simp [B, det3_eq, Lc, uu]
  have hζ : ∀ c, det3 (l 0) (l 1) (l (C c)) ≠ 0 := by
    intro c; apply cn; fin_cases c <;> simp [C, det3_eq, Lc, uu]
  have F : ∀ a b c, det3 (l (A a)) (l (B b)) (l (C c)) * det3 (l 0) (l 1) (l 2) ^ 2 =
      det3 (l (A a)) (l 1) (l 2) * det3 (l 0) (l (B b)) (l 2) * det3 (l 0) (l 1) (l (C c)) +
        det3 (l 0) (l (A a)) (l 2) * det3 (l 0) (l 1) (l (B b)) * det3 (l (C c)) (l 1) (l 2) := by
    intro a b c
    rw [mul_comm, key, zR a, zP b, zQ c, special]
  have Z : ∀ a b c, det3 (Lc (A a)) (Lc (B b)) (Lc (C c)) = 0 →
      det3 (l (A a)) (l 1) (l 2) * det3 (l 0) (l (B b)) (l 2) * det3 (l 0) (l 1) (l (C c)) +
        det3 (l 0) (l (A a)) (l 2) * det3 (l 0) (l 1) (l (B b)) * det3 (l (C c)) (l 1) (l 2) = 0 := by
    intro a b c h
    rw [← F, cz _ _ _ h, zero_mul]
  have NZ : ∀ a b c, det3 (Lc (A a)) (Lc (B b)) (Lc (C c)) ≠ 0 →
      det3 (l (A a)) (l 1) (l 2) * det3 (l 0) (l (B b)) (l 2) * det3 (l 0) (l 1) (l (C c)) +
        det3 (l 0) (l (A a)) (l 2) * det3 (l 0) (l 1) (l (B b)) * det3 (l (C c)) (l 1) (l 2) ≠ 0 := by
    intro a b c h
    rw [← F]
    exact mul_ne_zero (cn _ _ _ h) (pow_ne_zero _ hD)
  exact final (fun a => det3 (l (A a)) (l 1) (l 2)) (fun a => det3 (l 0) (l (A a)) (l 2))
    (fun b => det3 (l 0) (l (B b)) (l 2)) (fun b => det3 (l 0) (l 1) (l (B b)))
    (fun c => det3 (l (C c)) (l 1) (l 2)) (fun c => det3 (l 0) (l 1) (l (C c)))
    hβ hα0 hδ hγ0 hζ
    (Z 2 0 2 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 0 2 2 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 2 2 1 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 1 0 1 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 0 1 1 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 1 1 0 (by simp [A, B, C, det3_eq, Lc, uu]))
    (Z 0 0 0 (by simp [A, B, C, det3_eq, Lc, uu]))
    (NZ 1 0 0 (by simp [A, B, C, det3_eq, Lc, uu]))

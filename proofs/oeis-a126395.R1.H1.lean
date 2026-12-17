import OMAReductions.R_oeis_a126395_R1
import Mathlib


namespace A126395Aux

open OMA.S_oeis_a126395

-- A word is valid when adjacent digits are close.
def valid {n : ℕ} (x : Fin n → Fin 8) : Prop :=
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → close (x i) (x j)

instance {n : ℕ} (x : Fin n → Fin 8) : Decidable (valid x) := by
  unfold valid
  infer_instance

theorem valid_cons {n : ℕ} (e : Fin 8) (y : Fin (n + 1) → Fin 8) :
    valid (Fin.cons e y : Fin (n + 2) → Fin 8) ↔ close e (y 0) ∧ valid y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h 0 (Fin.succ 0) (by simp)
      simpa using h1
    · intro i j hij
      have h1 := h i.succ j.succ (by simp [hij])
      simpa using h1
  · rintro ⟨h0, hv⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by
          apply Fin.ext
          simp at hij
          simpa using hij
        subst hj
        simpa using h0
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact hv i j (by simpa using hij)

-- Number of valid words of length n + 1 with first digit e.
def S (n : ℕ) (e : Fin 8) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 1) → Fin 8 => x 0 = e ∧ valid x)).card

theorem S_zero (e : Fin 8) : S 0 e = 1 := by
  unfold S
  rw [Finset.card_eq_one]
  refine ⟨fun _ => e, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, -⟩
    funext i
    have hi : i = 0 := Fin.ext (by simp)
    rw [hi, h0]
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro i j hij
    have := i.2
    have := j.2
    omega

theorem S_succ (n : ℕ) (e : Fin 8) :
    S (n + 1) e = ∑ d : Fin 8, if close e d then S n d else 0 := by
  have h1 : S (n + 1) e =
      (Finset.univ.filter (fun y : Fin (n + 1) → Fin 8 => close e (y 0) ∧ valid y)).card := by
    symm
    unfold S
    apply Finset.card_bij (fun y _ => (Fin.cons e y : Fin (n + 2) → Fin 8))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨by simp, (valid_cons e y).mpr hy⟩
    · intro y1 _ y2 _ h
      have h2 := congrArg Fin.tail h
      simpa using h2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxe : x = Fin.cons e (Fin.tail x) := by
        rw [← hx.1]
        simp
      refine ⟨Fin.tail x, ?_, hxe.symm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (valid_cons e (Fin.tail x)).mp (hxe ▸ hx.2)
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun y => y 0) (t := Finset.univ)
    (by intro x _; simp)]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with hc
  · unfold S
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hv⟩, h0⟩
      exact ⟨h0, hv⟩
    · rintro ⟨h0, hv⟩
      exact ⟨⟨h0 ▸ hc, hv⟩, h0⟩
  · rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hc (h0 ▸ hy.1)

theorem a_succ (n : ℕ) : a (n + 1) = ∑ e : Fin 8, S n e := by
  unfold a
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y => y 0) (t := Finset.univ)
    (by intro x _; simp)]
  apply Finset.sum_congr rfl
  intro e _
  unfold S
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨fun i => i.elim0, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro _
    funext i
    exact i.elim0
  · intro _ i
    exact i.elim0

-- The transfer recurrence as a computable function.
def c : ℕ → Fin 8 → ℕ
  | 0, _ => 1
  | n + 1, e => ∑ d : Fin 8, if close e d then c n d else 0

theorem c_succ (n : ℕ) (e : Fin 8) :
    c (n + 1) e = ∑ d : Fin 8, if close e d then c n d else 0 := rfl

theorem S_eq_c (n : ℕ) : ∀ e : Fin 8, S n e = c n e := by
  induction n with
  | zero => intro e; exact S_zero e
  | succ n ih =>
    intro e
    rw [S_succ, c_succ]
    apply Finset.sum_congr rfl
    intro d _
    rw [ih d]

theorem c_base : ∀ e : Fin 8, c 3 e + c 1 e + 6 * c 0 e = 5 * c 2 e := by
  decide +kernel

theorem c_rec (m : ℕ) : ∀ e : Fin 8, c (m + 3) e + c (m + 1) e + 6 * c m e = 5 * c (m + 2) e := by
  induction m with
  | zero => exact c_base
  | succ m ih =>
    intro e
    show c (m + 3 + 1) e + c (m + 1 + 1) e + 6 * c (m + 1) e = 5 * c (m + 2 + 1) e
    rw [c_succ (m + 3) e, c_succ (m + 1) e, c_succ m e, c_succ (m + 2) e]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have := ih d
    split_ifs <;> omega

theorem a_eq (n : ℕ) : a (n + 1) = ∑ e : Fin 8, c n e := by
  rw [a_succ]
  exact Finset.sum_congr rfl (fun e _ => S_eq_c n e)

theorem a_rec (m : ℕ) : a (m + 4) + a (m + 2) + 6 * a (m + 1) = 5 * a (m + 3) := by
  rw [a_eq (m + 3), a_eq (m + 1), a_eq m, a_eq (m + 2)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ => c_rec m e)

theorem a_one : a 1 = 8 := by
  rw [a_eq]; decide +kernel

theorem a_two : a 2 = 34 := by
  rw [a_eq]; decide +kernel

theorem a_three : a 3 = 150 := by
  rw [a_eq]; decide +kernel

theorem h2 : ∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 1) - a (n - 2) - 6 * a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := a_rec m
  have e1 : m + 4 - 1 = m + 3 := by omega
  have e2 : m + 4 - 2 = m + 2 := by omega
  have e3 : m + 4 - 3 = m + 1 := by omega
  rw [e1, e2, e3]
  omega

open PowerSeries in
theorem h1 : (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 5 * X + X ^ 2 + 6 * X ^ 3) = 1 + 3 * X - 5 * X ^ 2 - 6 * X ^ 3) := by
  have e5 : (5 : PowerSeries ℚ) = C (5 : ℚ) := by rw [map_ofNat]
  have e6 : (6 : PowerSeries ℚ) = C (6 : ℚ) := by rw [map_ofNat]
  have e3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := by rw [map_ofNat]
  have eL : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 5 * X + X ^ 2 + 6 * X ^ 3)
      = PowerSeries.mk (fun n => (a n : ℚ))
        - C (5 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
        + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2
        + C (6 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3) := by
    rw [← e5, ← e6]; ring
  have eR : (1 + 3 * X - 5 * X ^ 2 - 6 * X ^ 3 : PowerSeries ℚ)
      = 1 + C (3 : ℚ) * X ^ 1 - C (5 : ℚ) * X ^ 2 - C (6 : ℚ) * X ^ 3 := by
    rw [← e5, ← e6, ← e3]; ring
  rw [eL, eR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases n with _ | _ | _ | _ | m
  · simp [a_zero]
  · simp [a_zero, a_one]; norm_num
  · simp [a_zero, a_one, a_two]; norm_num
  · simp [a_zero, a_one, a_two, a_three]; norm_num
  · have h := a_rec m
    have hq : (a (m + 4) : ℚ) + a (m + 2) + 6 * a (m + 1) = 5 * a (m + 3) := by exact_mod_cast h
    have e1 : m + 1 + 1 + 1 + 1 - 1 = m + 3 := by omega
    have e2 : m + 1 + 1 + 1 + 1 - 2 = m + 2 := by omega
    have e3' : m + 1 + 1 + 1 + 1 - 3 = m + 1 := by omega
    have e4 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
    simp only [e1, e2, e3', e4]
    simp
    linarith

end A126395Aux

open A126395Aux in
theorem OMA.solution : OMA.R_oeis_a126395_R1.H1 := by
  exact h1

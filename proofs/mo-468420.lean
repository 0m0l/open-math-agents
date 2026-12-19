import OMAStatements.S_mo_468420
import Mathlib

theorem box_468420 (Q : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊(Q : ℝ) * a⌋₊ = ⌊(Q : ℝ) * b⌋₊) (hQ : (0 : ℝ) ≤ Q) : |(Q : ℝ) * b - Q * a| < 1 := by
  have h1 := Nat.floor_le (show 0 ≤ (Q : ℝ) * a by positivity)
  have h2 := Nat.lt_floor_add_one ((Q : ℝ) * a)
  have h3 := Nat.floor_le (show 0 ≤ (Q : ℝ) * b by positivity)
  have h4 := Nat.lt_floor_add_one ((Q : ℝ) * b)
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_468420.main := by
  intro n ω δ hδ
  set Q := ⌈2 * Real.pi / δ⌉₊ with hQdef
  have hpi := Real.pi_pos
  have hQpos : 0 < Q := Nat.ceil_pos.2 (by positivity)
  have hQ : 2 * Real.pi / δ ≤ Q := Nat.le_ceil _
  have hQ' : 2 * Real.pi ≤ δ * Q := by
    rw [div_le_iff₀ hδ] at hQ; linarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  let f : ℕ → (Fin n → Fin Q) := fun t i =>
    ⟨⌊(Q : ℝ) * Int.fract ((t : ℝ) * ω i / (2 * Real.pi))⌋₊, by
      rw [Nat.floor_lt (by have := Int.fract_nonneg ((t : ℝ) * ω i / (2 * Real.pi)); positivity)]
      have := Int.fract_lt_one ((t : ℝ) * ω i / (2 * Real.pi))
      nlinarith⟩
  have key : ∀ x y : ℕ, x < y → y ≤ Q ^ n → f x = f y →
      ∃ t : ℕ, 0 < t ∧ t ≤ Q ^ n ∧ ∀ i, ∃ z : ℤ, |(t : ℝ) * ω i - 2 * Real.pi * z| < δ := by
    intro x y hxy hy hf
    refine ⟨y - x, by omega, by omega, fun i => ?_⟩
    have hfi := congrArg Fin.val (congrFun hf i)
    simp only [f] at hfi
    set ax := (x : ℝ) * ω i / (2 * Real.pi)
    set ay := (y : ℝ) * ω i / (2 * Real.pi)
    have hb := box_468420 Q _ _ (Int.fract_nonneg ax) (Int.fract_nonneg ay) hfi hQr.le
    refine ⟨⌊ay⌋ - ⌊ax⌋, ?_⟩
    have e1 : (((y - x : ℕ) : ℝ)) * ω i - 2 * Real.pi * ((⌊ay⌋ - ⌊ax⌋ : ℤ) : ℝ) =
        2 * Real.pi * (Int.fract ay - Int.fract ax) := by
      have hay : 2 * Real.pi * ay = y * ω i := by simp only [ay]; field_simp
      have hax : 2 * Real.pi * ax = x * ω i := by simp only [ax]; field_simp
      rw [Nat.cast_sub hxy.le, Int.fract, Int.fract]
      push_cast
      linear_combination hax - hay
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have e2 : |(Q : ℝ) * Int.fract ay - Q * Int.fract ax| = Q * |Int.fract ay - Int.fract ax| := by
      rw [← mul_sub, abs_mul, abs_of_pos hQr]
    rw [e2] at hb
    have hd := abs_nonneg (Int.fract ay - Int.fract ax)
    nlinarith
  have hcard : (Finset.univ : Finset (Fin n → Fin Q)).card < (Finset.range (Q ^ n + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_range] at hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x y h (by omega) hxy
  · exact key y x h (by omega) hxy.symm

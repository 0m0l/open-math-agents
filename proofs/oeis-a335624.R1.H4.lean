import OMAReductions.R_oeis_a335624_R1
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

-- Credit: @KOTATOYADA
open OMA.S_oeis_a335624

namespace FourSquareExceptions

-- For fixed x,y,z, only try the fourth coordinate if the linear form is square.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checkBox (x : ℕ) (hx : x < 19) :
      (List.range 19).all (fun y =>
        (List.range 19).all (fun z =>
          (List.range 13).all (fun r =>
            if x + 3*y + 4*z = r*r then
              (List.range 19).all (fun w =>
                let s := x^2 + y^2 + z^2 + w^2
                !(s == 8 || s == 24 || s == 40 || s == 344))
            else true))) = true := by
  interval_cases x <;> decide +kernel

private lemma small (x : ℕ) (h : x^2 ≤ 344) : x < 19 := by
  by_contra h'
  have := Nat.pow_le_pow_left (show 19 ≤ x by omega) 2
  omega

lemma impossible (m x y z w : ℕ) (hm : m ∈ ({1, 3, 5, 43} : Finset ℕ)) :
    ¬ P (8 * m) x y z w := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rintro ⟨⟨r, hr⟩, hs⟩
  have hx := small x (by omega)
  have hy := small y (by omega)
  have hz := small z (by omega)
  have hw := small w (by omega)
  have hl : r < 13 := by
    by_contra h
    have := Nat.mul_self_le_mul_self (show 13 ≤ r by omega)
    omega
  have h1 := checkBox x hx
  have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
  have h3 := List.all_eq_true.mp h2 z (List.mem_range.mpr hz)
  have h4 := List.all_eq_true.mp h3 r (List.mem_range.mpr hl)
  rw [if_pos hr] at h4
  have h5 := List.all_eq_true.mp h4 w (List.mem_range.mpr hw)
  rcases hm with rfl | rfl | rfl | rfl <;> simp [hs] at h5

end FourSquareExceptions

theorem OMA.solution : OMA.R_oeis_a335624_R1.H4 := by
  intro m hm
  have h : {t : ℕ × ℕ × ℕ × ℕ | P (8*m) t.1 t.2.1 t.2.2.1 t.2.2.2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t
    exact FourSquareExceptions.impossible m _ _ _ _ hm
  unfold a
  rw [h, Set.ncard_empty]


import OMAReductions.R_oeis_a282172_R1
import Mathlib
-- Step oeis-a282172.R1.H1: hypothesis H1 of reduction oeis-a282172.R1
-- Credit: @ehsanmok

namespace A282172H1
open OMA.S_oeis_a282172

def tetB (m : ℕ) : Bool := (List.range 12).any fun e => tet e == m

def ok (n : ℕ) : Bool :=
  (List.range 12).any fun a => (List.range 12).any fun b => (List.range 12).any fun c =>
    (List.range 12).any fun d =>
      decide (tet a + tet b + tet c + tet d ≤ n) && tetB (n - (tet a + tet b + tet c + tet d))

theorem check : (List.range 301).all ok = true := by decide +kernel

theorem ok_sound {n : ℕ} (h : ok n = true) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  simp only [ok, tetB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨a, -, b, -, c, -, d, -, hle, e, -, he⟩ := h
  exact ⟨a, b, c, d, e, by omega⟩

end A282172H1

open A282172H1

theorem OMA.solution : OMA.R_oeis_a282172_R1.H1 := by
  intro n hn
  have hc := check
  simp only [List.all_eq_true, List.mem_range] at hc
  exact ok_sound (hc n (by omega))

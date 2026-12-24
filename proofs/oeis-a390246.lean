import OMAStatements.S_oeis_a390246
import Mathlib.Tactic

open OMA.S_oeis_a390246

theorem OMA.solution : type_of% @OMA.S_oeis_a390246.main := fun n hn => by
  have he := Nat.sInf_mem (⟨(n + 1) * n, fun i => (n + 1) * (i.val + 1),
    fun i j h => Fin.ext (by have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) h; omega),
    fun i => ⟨dvd_mul_left _ _, by simpa using Nat.mul_le_mul_left (n + 1) (show 1 ≤ i.val + 1 by omega), Nat.mul_le_mul_left _ i.isLt⟩⟩ : (endpoints n).Nonempty)
  have hw : sInf (endpoints n) - (n - 1) ∈ widths n := let ⟨b, hb, hi⟩ := he; ⟨b, hb, fun i => let ⟨d, _, _⟩ := hi i; ⟨d, by omega, by omega⟩⟩
  have hu := Nat.sInf_le (let ⟨b, hb, hi⟩ := Nat.sInf_mem ⟨_, hw⟩; ⟨b, hb, fun i => let ⟨d, _, _⟩ := hi i; ⟨d, by omega, by omega⟩⟩ :
    n + sInf (widths n) - 1 ∈ endpoints n)
  exact Nat.le_antisymm (Nat.sInf_le hw) (by omega)

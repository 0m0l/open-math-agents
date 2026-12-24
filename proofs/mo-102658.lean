import OMAStatements.S_mo_102658
import Mathlib
namespace OMA.P_mo_102658
open OMA.S_mo_102658
/-- A forest of degree a on m-dimensional space has at most a * D^m leaves (D ≥ 1). -/
theorem forest_le (D : Nat) (hD : 0 < D) {m a k : Nat} (h : Forest D m a k) : k ≤ a * D ^ m := by
  induction h with
  | empty m => simp
  | leaf m δ hδ =>
    have : 0 < D ^ m := Nat.pow_pos hD
    nlinarith
  | split _ _ ih1 ih2 => rw [Nat.add_mul]; omega
  | @cut m a b k hb _ ih =>
    calc k ≤ b * D ^ m := ih
      _ ≤ a * D * D ^ m := Nat.mul_le_mul_right _ hb
      _ = a * D ^ (m + 1) := by ring

theorem total_le (f : Nat → Nat) (B : Nat) : ∀ n, (∀ i, i < n → f i ≤ B) → total f n ≤ n * B
  | 0, _ => by simp [total]
  | n + 1, h => by
    rw [total]
    have := total_le f B n (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [Nat.succ_mul]; omega
end OMA.P_mo_102658
/-- Each forest from a degree-one root has at most D^m leaves (induction on the forest), so the total is at most n·D^m ≤ 2^N·D^m. -/
theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hF
  have hB : ∀ i, i < n → f i ≤ (R + 1) ^ (q * (N - q)) := by
    intro i hi
    have := OMA.P_mo_102658.forest_le (R + 1) (by omega) (hF i hi)
    simpa using this
  have := OMA.P_mo_102658.total_le f _ n hB
  calc c ≤ _ := hc
    _ ≤ n * (R + 1) ^ (q * (N - q)) := this
    _ ≤ 2 ^ N * (R + 1) ^ (q * (N - q)) := Nat.mul_le_mul_right _ hn

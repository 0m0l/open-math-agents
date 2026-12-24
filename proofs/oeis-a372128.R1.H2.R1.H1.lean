import OMAReductions.R_oeis_a372128_R1_H2_R1

namespace SigristShiftedPowers
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- Finitely many small parent values can produce only bounded right children. -/
theorem small_parent_bound (m : ℕ) :
    ∃ B, ∀ k, a (k+1) ≤ m → a (2*k+3) ≤ B := by
  induction m with
  | zero =>
    exact ⟨0, fun k h => by have := seq_pos (k+1) (by omega); omega⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases seen : ∃ t, a (t+1) = m+1
    · obtain ⟨t, ht⟩ := seen
      refine ⟨max B (a (2*t+3)), fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le hk with h|h
      · exact le_trans (hB k (by omega)) (le_max_left ..)
      · have e : k+1 = t+1 := seq_injective (by change 1 ≤ k+1; omega)
            (by change 1 ≤ t+1; omega) (h.trans ht.symm)
        have : k = t := by omega
        rw [this]
        exact le_max_right ..
    · refine ⟨B, fun k hk => hB k ?_⟩
      have hn : a (k+1) ≠ m+1 := fun e => seen ⟨k,e⟩
      omega

/-- Up to the first occurrence of P, every earlier positive-index term lies below P. -/
theorem before_power_small {k r j : ℕ} (hp : a (2*k+2) = 2^r)
    (hj : 1 ≤ j) (hlt : j < 2*k+2) : a j < 2^r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have mem : a (i+1) ∈ terms k := history_mem.mpr ⟨i, by omega, rfl⟩
  by_contra! h
  have p := power_mem_of_large (r := r) ⟨_,mem,h⟩
  obtain ⟨v,hv,eqv⟩ := history_mem.mp p
  have := seq_injective (x₁ := v+1) (x₂ := 2*k+2)
    (by change 1 ≤ v+1; omega) (by change 1 ≤ 2*k+2; omega) (eqv.trans hp.symm)
  omega

/-- For fixed m, an early occurrence of P+m can only be a left child once
P is sufficiently large. The history is taken immediately before processing P. -/
theorem eventually_left {m : ℕ} :
    ∃ B, ∀ r t i, B < 2^r → a (2*t+2) = 2^r →
      0 < i → i < 2*(2*t+2) → a i = 2^r+m → Even i := by
  obtain ⟨bound,hbound⟩ := small_parent_bound m
  refine ⟨max (max bound m) 1, fun r t i hlarge hp hi htime hvalue => ?_⟩
  have hm : m < 2^r := by omega
  rcases Nat.even_or_odd i with he | ⟨k,hk⟩
  · exact he
  have hstart : a 1 = 1 := by
    exact value_at (k := 0) (i := 0) (by decide)
  cases k with
  | zero => simp at hk; subst i; omega
  | succ k =>
    have eqi : i = 2*k+3 := by omega
    have hx := before_power_small hp (j := k+1) (by omega) (by omega)
    have right := right_value k
    have eq : a (2*k+2) ||| a (k+1) = 2^r+m := right.symm.trans (eqi ▸ hvalue)
    have modEq := congrArg (fun u => u % 2^r) eq
    simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt hx, Nat.add_mod_left, Nat.mod_eq_of_lt hm] at modEq
    have hle : a (k+1) ≤ m := by
      rw [← modEq]
      exact Nat.right_le_or
    have := hbound k hle
    omega

end SigristShiftedPowers

theorem OMA.solution : OMA.R_oeis_a372128_R1_H2_R1.H1 :=
  fun _ => SigristShiftedPowers.eventually_left

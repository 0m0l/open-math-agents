import OMAReductions.R_mse_2045783_R2

/- Credit: @bigdegenenergy. Reflect the power sum modulo n, where an odd
power changes sign under negation. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_mse_2045783_R2.H1 := by
  intro n hn he hd
  have hodd : Odd (n - 1) := by
    obtain ⟨m, hm⟩ := he
    exact ⟨m - 1, by omega⟩
  let f : ℕ → ZMod n := fun k => (k : ZMod n) ^ (n - 1)
  let S : ZMod n := ∑ k ∈ Finset.range n, f k
  have hzero : 1 + S = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ n).2 hd
    simpa [S, f, Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using h
  have hlast : f n = 0 := by
    simp [f, ZMod.natCast_self, Nat.sub_ne_zero_of_lt hn]
  have hext : (∑ k ∈ Finset.range (n + 1), f k) = S := by
    simp [Finset.sum_range_succ, hlast, S]
  have hreflect : ∀ k ∈ Finset.range (n + 1), f (n + 1 - 1 - k) = -f k := by
    intro k hk
    have hk' : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hcast : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
      rw [Nat.cast_sub hk', ZMod.natCast_self, zero_sub]
    simpa [f, hcast] using hodd.neg_pow (k : ZMod n)
  have hsym : S = -S := by
    calc
      S = ∑ k ∈ Finset.range (n + 1), f (n + 1 - 1 - k) :=
        hext.symm.trans (Finset.sum_range_reflect f (n + 1)).symm
      _ = ∑ k ∈ Finset.range (n + 1), -f k := Finset.sum_congr rfl hreflect
      _ = -S := by rw [Finset.sum_neg_distrib, hext]
  have htwo : (2 : ZMod n) = 0 := by
    linear_combination 2 * hzero - hsym
  have hd2 : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact htwo)
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hd2
  omega

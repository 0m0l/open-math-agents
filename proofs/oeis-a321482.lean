import OMAStatements.S_oeis_a321482

open OMA.S_oeis_a321482

theorem OMA.solution : type_of% @OMA.S_oeis_a321482.main := by
  intro n hn
  classical
  obtain ⟨d, t, hd, ht, h, hf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  subst h
  by_cases h1 : d = 1
  · subst h1
    exact Finset.card_pos.2 ⟨∅, by simpa using IsSquare.sq t⟩
  have hex : {k : ℕ | t^2*d < k ∧ IsSquare (k*(t^2*d))}.Nonempty :=
    ⟨d*(t+1)^2, by nlinarith [Nat.mul_le_mul_left d (show t^2 < (t+1)^2 by nlinarith)], d*t*(t+1), by ring⟩
  obtain ⟨hk, w, hw⟩ : t^2*d < a072905 (t^2*d) ∧ IsSquare (a072905 (t^2*d) * (t^2*d)) := Nat.sInf_mem hex
  have hlo : d*(t+1)^2 ≤ a072905 (t^2*d) := by
    generalize a072905 (t^2*d) = k at hk hw
    have htw : t ∣ w := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨k*d, by nlinarith⟩
    obtain ⟨u, rfl⟩ := htw
    have hku : k*d = u^2 := by nlinarith
    obtain ⟨v, rfl⟩ := (hf.dvd_pow_iff_dvd two_ne_zero).mp (hku ▸ dvd_mul_left d k)
    have : k = d*v^2 := by nlinarith
    subst this
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left ((Nat.pow_lt_pow_iff_left two_ne_zero).1 ((Nat.mul_lt_mul_left hd).1 (by linarith))) 2)
  have hdt : 2*t ≤ d*t := Nat.mul_le_mul_right t (by omega)
  refine Finset.card_pos.2 ⟨{t*(d*t+1), (t+1)*(d*t+1), d*t*(t+1)}, ?_⟩
  have hxz : t*(d*t+1) < d*t*(t+1) := by nlinarith
  have hzy : d*t*(t+1) < (t+1)*(d*t+1) := by nlinarith
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rw [Finset.mem_Ioo] <;> constructor <;> nlinarith
  · rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)]
    exact ⟨t^2*d*(t+1)*(d*t+1), by ring⟩

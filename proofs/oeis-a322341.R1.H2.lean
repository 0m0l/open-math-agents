import OMAReductions.R_oeis_a322341_R1

open OMA.S_oeis_a322341 OMA.R_oeis_a322341_R1

namespace A9A322341

theorem ndig_pos {x : ℕ} (hx : 0 < x) : 0 < ndig x := by
  unfold ndig
  have h : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  exact List.length_pos_of_ne_nil h

theorem ndig_mono {u v : ℕ} (h : u ≤ v) : ndig u ≤ ndig v := Nat.le_length_digits_le 10 u v h

theorem ndig_le_of_lt {n k : ℕ} (h : n < 10 ^ k) : ndig n ≤ k :=
  (Nat.digits_length_le_iff (by norm_num) n).mpr h

theorem ndig_one : ndig 1 = 1 := by
  norm_num [ndig]

theorem exists_cand (S : ℕ) : ∃ m, 0 < m ∧ m = S + ndig m := by
  have hex : ∃ m, 0 < m ∧ S + ndig m ≤ m := by
    refine ⟨2 * 10 ^ (S + 1), by positivity, ?_⟩
    have hp : 10 ^ (S + 2) = 10 ^ (S + 1) * 10 := pow_succ 10 (S + 1)
    have hpos : 0 < 10 ^ (S + 1) := by positivity
    have h1 : ndig (2 * 10 ^ (S + 1)) ≤ S + 2 := ndig_le_of_lt (by omega)
    have h2 : S + 1 < 10 ^ (S + 1) := Nat.lt_pow_self (by norm_num)
    omega
  classical
  have hm : 0 < Nat.find hex ∧ S + ndig (Nat.find hex) ≤ Nat.find hex := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, ?_⟩
  rcases Nat.lt_or_ge 1 (Nat.find hex) with h1 | h1
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hmono := ndig_mono (show Nat.find hex - 1 ≤ Nat.find hex by omega)
    have h3 : ¬ (S + ndig (Nat.find hex - 1) ≤ Nat.find hex - 1) := fun h => hmin ⟨by omega, h⟩
    omega
  · have hm1 : Nat.find hex = 1 := by omega
    have h4 := ndig_one
    rw [hm1] at hm ⊢
    omega

theorem T_succ (n : ℕ) :
    ((pre (n + 1)).map ndig).sum = ((pre n).map ndig).sum + ndig (next (pre n)) := by
  simp [pre]

theorem next_spec (n : ℕ) (ih : ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum) :
    0 < next (pre n) ∧ next (pre n) ∉ pre n ∧
      next (pre n) ∣ ((pre n).map ndig).sum + ndig (next (pre n)) := by
  obtain ⟨m, hm0, hm⟩ := exists_cand ((pre n).map ndig).sum
  have hne : {m : ℕ | 0 < m ∧ m ∉ pre n ∧ m ∣ ((pre n).map ndig).sum + ndig m}.Nonempty := by
    refine ⟨m, hm0, fun hmem => ?_, ?_⟩
    · have h1 := ih m hmem
      have h2 := ndig_pos hm0
      omega
    · exact Dvd.intro 1 (by rw [mul_one]; exact hm)
  exact Nat.sInf_mem hne

theorem inv : ∀ n, ∀ x ∈ pre n, 0 < x ∧ x ≤ ((pre n).map ndig).sum
  | 0 => by simp [pre]
  | n + 1 => by
    have ih := inv n
    have hnext := next_spec n ih
    intro x hx
    rw [T_succ]
    rcases mem_pre_succ.1 hx with h | h
    · have := ih x h
      omega
    · rw [h]
      refine ⟨hnext.1, Nat.le_of_dvd ?_ hnext.2.2⟩
      have := ndig_pos hnext.1
      omega

end A9A322341

theorem OMA.solution : OMA.R_oeis_a322341_R1.H2 := by
  refine ⟨fun n hn => ?_, fun i hi j hj hij => ?_⟩
  · have hn' : 1 ≤ n := hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show 1 ≤ a (k + 1)
    rw [a_succ]
    exact (A9A322341.next_spec k (A9A322341.inv k)).1
  · have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    obtain ⟨i', rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [a_succ, a_succ] at hij
    have key : ∀ u v : ℕ, u < v → next (pre u) ≠ next (pre v) := by
      intro u v huv heq
      have h1 : next (pre u) ∈ pre v :=
        mem_pre_mono (show u + 1 ≤ v by omega) (mem_pre_succ.2 (Or.inr rfl))
      rw [heq] at h1
      exact (A9A322341.next_spec v (A9A322341.inv v)).2.1 h1
    rcases lt_trichotomy i' j' with h | h | h
    · exact absurd hij (key _ _ h)
    · rw [h]
    · exact absurd hij.symm (key _ _ h)

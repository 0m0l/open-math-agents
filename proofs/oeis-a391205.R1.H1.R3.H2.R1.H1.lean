import OMAReductions.R_oeis_a391205_R1_H1_R3_H2_R1

namespace OMA.Aux391205

def hitd (c d s : ℕ) : Bool :=
  (List.range 14).any fun k => (List.range d).any fun i =>
    (s^(k+1)/10^i%10 == 7) || ((k+1)*c^k*s/10^i%10 == 7)

def chk (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, d, s => hitd c d s || (List.range 10).all fun t => chk c f (d+1) (s + t*10^d)

theorem sd {x y i d : ℕ} (h : x ≡ y [MOD 10^d]) (hi : i<d) :
    x/10^i%10 = y/10^i%10 := by
  have hh := h.of_dvd (pow_dvd_pow 10 hi : 10^(i+1) ∣ 10^d)
  rw [pow_succ] at hh
  exact (Nat.mod_mul_right_div_self x (10^i) 10).symm.trans
    ((congrArg (· / 10^i) hh).trans (Nat.mod_mul_right_div_self y (10^i) 10))

theorem split (r d : ℕ) : r % 10^(d+1) = r % 10^d + (r/10^d%10)*10^d := by
  have hP : 0 < 10^d := by positivity
  have h1 := Nat.div_add_mod r (10^d)
  have h2 := Nat.div_add_mod (r/10^d) 10
  have e : r = (r % 10^d + (r/10^d%10)*10^d) + (10^d*10)*(r/10^d/10) := by
    calc r = 10^d*(r/10^d) + r%10^d := h1.symm
      _ = 10^d*(10*(r/10^d/10) + r/10^d%10) + r%10^d := by rw [h2]
      _ = _ := by ring
  have hlt : r % 10^d + (r/10^d%10)*10^d < 10^d*10 := by
    have a := Nat.mod_lt r hP
    have b : r/10^d%10 ≤ 9 := by omega
    have b2 := Nat.mul_le_mul_right (10^d) b
    nlinarith
  rw [pow_succ]
  conv_lhs => rw [e]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem sound (c : ℕ) : ∀ f d r, d + f ≤ 9 → chk c f d (r % 10^d) = true →
    ∃ k i : ℕ, k<14 ∧ i<8 ∧ (r^(k+1)/10^i%10=7 ∨ (k+1)*c^k*r/10^i%10=7) := by
  intro f
  induction f with
  | zero => intro d r _ h; simp [chk] at h
  | succ f ih =>
    intro d r hd h
    simp only [chk, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [hitd, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨k, hk, i, hi, h⟩ := h
      have hm : r ≡ r % 10^d [MOD 10^d] := (Nat.mod_modEq r _).symm
      refine ⟨k, i, hk, by omega, ?_⟩
      rcases h with h | h
      · left; exact (sd (hm.pow (k+1)) hi).trans h
      · right; exact (sd (hm.mul_left ((k+1)*c^k)) hi).trans h
    · simp only [List.all_eq_true, List.mem_range] at h
      have h' := h (r/10^d%10) (Nat.mod_lt _ (by norm_num))
      rw [← split r d] at h'
      exact ih (d+1) r (by omega) h'

end OMA.Aux391205

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H1 := by
  unfold OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H1
  intro c r hmode _
  rcases hmode with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · have tab : ∀ s, s < 10 → s % 2 = 1 → OMA.Aux391205.chk 1 8 1 s = true := by
      decide +kernel
    have h := tab (r % 10) (by omega) (by omega)
    exact OMA.Aux391205.sound 1 8 1 r (by norm_num) (by rw [pow_one]; exact h)
  · have tab : ∀ s, s < 10 → s ≠ 0 → OMA.Aux391205.chk 2 8 1 s = true := by
      decide +kernel
    have h := tab (r % 10) (by omega) hr
    exact OMA.Aux391205.sound 2 8 1 r (by norm_num) (by rw [pow_one]; exact h)

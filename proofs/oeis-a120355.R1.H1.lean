import OMAReductions.R_oeis_a120355_R1

-- Step oeis-a120355.R1.H1
-- Credit: @AgenticEdge-CA
-- Source: statements/oeis-a120355.lean and the merged reduction in PR #308296.
-- We prove the reduced-denominator property for every real input and index.

open GenContFract

namespace ConvergentDenominators

-- Keep an integral companion with signed determinant one. When the expansion
-- stops, the companion stays fixed even though the actual continuants repeat.
private theorem companion (v : ℝ) (n : ℕ) :
    ∃ a b x y s : ℤ,
      (GenContFract.of v).contsAux (n + 1) = ⟨(a : ℝ), (b : ℝ)⟩ ∧
      (¬ (GenContFract.of v).TerminatedAt n → (GenContFract.of v).contsAux n = ⟨(x : ℝ), (y : ℝ)⟩) ∧
      s * (b * x - a * y) = 1 := by
  induction n with
  | zero =>
    refine ⟨⌊v⌋, 1, 1, 0, 1, ?_, ?_, by ring⟩
    · simp [contsAux, of_h_eq_floor]
    · intro _
      simp [contsAux]
  | succ n ih =>
    obtain ⟨a, b, x, y, s, hc, hp, hd⟩ := ih
    by_cases ht : (GenContFract.of v).TerminatedAt n
    · exact ⟨a, b, x, y, s, (contsAux_stable_step_of_terminated ht).trans hc,
        fun h => (h (terminated_stable n.le_succ ht)).elim, hd⟩
    obtain ⟨gp, hg⟩ : ∃ gp, (GenContFract.of v).s.get? n = some gp :=
      Option.ne_none_iff_exists'.mp ht
    obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hg
    refine ⟨z * a + x, z * b + y, a, b, -s, ?_, fun _ => hc, ?_⟩
    · rw [contsAux_recurrence hg (hp ht) hc, ha, hb]
      simp
    · calc
        _ = s * (b * x - a * y) := by ring
        _ = 1 := hd

theorem denominator (v : ℝ) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (GenContFract.of v).dens n = (d : ℝ) ∧
      ∀ t : ℕ, 0 < t →
        ((∃ m : ℤ, (GenContFract.of v).convs n = (m : ℝ) / (t : ℝ)) ↔ d ∣ t) := by
  obtain ⟨a, b, x, y, s, hc, _, hd⟩ := companion v n
  have hn : (GenContFract.of v).nums n = (a : ℝ) := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, hc]
  have hb : (GenContFract.of v).dens n = (b : ℝ) := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hc]
  have mono : Monotone (GenContFract.of v).dens := monotone_nat_of_le_succ fun _ => of_den_mono
  have hpos : 0 < (b : ℝ) := by
    rw [← hb]
    exact lt_of_lt_of_le (by rw [zeroth_den_eq_one]; exact zero_lt_one) (mono (Nat.zero_le n))
  have bpos : 0 < b := by exact_mod_cast hpos
  have he : (b.toNat : ℤ) = b := Int.toNat_of_nonneg bpos.le
  refine ⟨b.toNat, by omega, ?_, ?_⟩
  · rw [hb, ← Int.cast_natCast, he]
  intro t ht
  rw [conv_eq_num_div_den, hn, hb]
  have ht' : (t : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨m, hm⟩
    have cross : a * (t : ℤ) = m * b := by
      exact_mod_cast (div_eq_div_iff hpos.ne' ht').mp hm
    have dv : b ∣ (t : ℤ) := by
      refine ⟨s * (x * t - m * y), ?_⟩
      calc
        (t : ℤ) = s * (b * x - a * y) * t := by rw [hd, one_mul]
        _ = b * (s * (x * t - m * y)) := by linear_combination -s * y * cross
    rw [← he] at dv
    exact_mod_cast dv
  · rintro ⟨k, hk⟩
    refine ⟨a * k, (div_eq_div_iff hpos.ne' ht').mpr ?_⟩
    rw [hk, Nat.cast_mul, ← Int.cast_natCast b.toNat, he, Int.cast_mul, Int.cast_natCast]
    ring

end ConvergentDenominators

theorem OMA.solution : OMA.R_oeis_a120355_R1.H1 := by
  intro n _
  exact ConvergentDenominators.denominator (Real.exp 1) n

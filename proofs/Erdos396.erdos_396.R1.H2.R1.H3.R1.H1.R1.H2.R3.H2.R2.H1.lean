import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2
import Mathlib

/-!
# Step H1 of Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R2

Take `bad` to be the `t < T` with `q² ∣ M (t + 1) - d` for some `d ∈ [1, L]` and some prime
`q = B + j + 1` indexed by `P`. Any prime `p > B` with `p² ∣ M (t+1) - d < M T` has `p ≤ √(M T)`,
so it is such a `q`. Since `q ∤ M`, `M` is invertible mod `q²` and at most `T / q² + 1` of the `t < T`
qualify for each `(d, q)`; and `∑_{q > B} T / q² ≤ T / B` by `∑_{n > B} 1 / n² ≤ 1 / B`.
-/

open Finset

/-- Along `t ↦ M (t + 1) - d` with `q ∤ M`, at most `T / q² + 1` of the `t < T` have `q² ∣ M (t+1) - d`. -/
theorem ph_count (q M d T : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M) (hdM : d ≤ M) :
    ((range T).filter (fun t => q ^ 2 ∣ M * (t + 1) - d)).card ≤ T / q ^ 2 + 1 := by
  set Q := q ^ 2 with hQ
  have hQ0 : 0 < Q := pow_pos hq.pos _
  have hcop : Nat.Coprime Q M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqM)
  calc ((range T).filter (fun t => Q ∣ M * (t + 1) - d)).card ≤ (range (T / Q + 1)).card := by
        apply card_le_card_of_injOn (fun t => (t + 1) / Q)
        · intro t ht
          rw [mem_coe, mem_filter, mem_range] at ht
          rw [mem_coe, mem_range]
          have : (t + 1) / Q ≤ T / Q := Nat.div_le_div_right (by omega)
          show (t + 1) / Q < T / Q + 1
          omega
        · intro a ha b hb h
          rw [mem_coe, mem_filter] at ha hb
          have ea : d ≤ M * (a + 1) := le_trans hdM (Nat.le_mul_of_pos_right M (Nat.succ_pos a))
          have eb : d ≤ M * (b + 1) := le_trans hdM (Nat.le_mul_of_pos_right M (Nat.succ_pos b))
          have m1 : d ≡ M * (a + 1) [MOD Q] := (Nat.modEq_iff_dvd' ea).mpr ha.2
          have m2 : d ≡ M * (b + 1) [MOD Q] := (Nat.modEq_iff_dvd' eb).mpr hb.2
          have m3 : a + 1 ≡ b + 1 [MOD Q] := Nat.ModEq.cancel_left_of_coprime hcop (m1.symm.trans m2)
          have m3' : (a + 1) % Q = (b + 1) % Q := m3
          have hh : (a + 1) / Q = (b + 1) / Q := h
          have d1 := Nat.div_add_mod (a + 1) Q
          have d2 := Nat.div_add_mod (b + 1) Q
          rw [hh, m3'] at d1
          omega
    _ = T / Q + 1 := card_range _

/-- `∑_{j < S} 1 / (B + j + 1)² ≤ 1 / B`. -/
theorem ph_tail (B : ℕ) (hB : 0 < B) (S : ℕ) :
    ∑ j ∈ range S, (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  have key : ∀ S : ℕ, ∑ j ∈ range S, (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤
      1 / (B : ℚ) - 1 / ((B + S : ℕ) : ℚ) := by
    intro S
    induction S with
    | zero => simp
    | succ S ih =>
      rw [sum_range_succ]
      have ha : (0 : ℚ) < ((B + S : ℕ) : ℚ) := by exact_mod_cast (show 0 < B + S by omega)
      set a : ℚ := ((B + S : ℕ) : ℚ) with hadef
      have h1 : (((B + S + 1 : ℕ)) : ℚ) = a + 1 := by rw [hadef]; push_cast; ring
      have h2 : (((B + (S + 1) : ℕ)) : ℚ) = a + 1 := by rw [hadef]; push_cast; ring
      rw [h1, h2]
      have hstep : (1 : ℚ) / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
        have e : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
          rw [div_sub_div _ _ (ne_of_gt ha) (by positivity)]
          ring
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  have h1 := key S
  have h2 : (0 : ℚ) ≤ 1 / ((B + S : ℕ) : ℚ) := by positivity
  linarith

theorem ph_main (L B M T : ℕ) (hLM : L < M) (hB : 0 < B) (hcop : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M) :
    ∃ bad : Finset ℕ, bad.card ≤ L * (T / B + ((range (Nat.sqrt (M * T) - B)).filter
        (fun j => (B + j + 1).Prime)).card) ∧
      ∀ t < T, ∀ d : ℕ, 0 < d → d ≤ L → ∀ p : ℕ, p.Prime → B < p →
        p ^ 2 ∣ M * (t + 1) - d → t ∈ bad := by
  set P := (range (Nat.sqrt (M * T) - B)).filter (fun j => (B + j + 1).Prime) with hP
  set F := fun d j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d) with hF
  refine ⟨(Icc 1 L).biUnion (fun d => P.biUnion (F d)), ?_, ?_⟩
  · have hterm : ∀ d ∈ Icc 1 L, ∀ j ∈ P, (F d j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      intro d hd j hj
      have hdL := (mem_Icc.mp hd).2
      have hjp := (mem_filter.mp hj).2
      exact ph_count (B + j + 1) M d T hjp (hcop _ hjp (by omega)) (by omega)
    have hsumQ : ((∑ j ∈ P, T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / B := by
      rw [Nat.cast_sum]
      have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
      calc ∑ j ∈ P, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ)
          ≤ ∑ j ∈ P, (T : ℚ) * (1 / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            apply sum_le_sum
            intro j _
            have h3 : ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (((B + j + 1) ^ 2 : ℕ) : ℚ) :=
              Nat.cast_div_le
            push_cast at h3 ⊢
            rw [mul_one_div]
            exact h3
        _ ≤ ∑ j ∈ range (Nat.sqrt (M * T) - B), (T : ℚ) * (1 / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro j _ _
            positivity
        _ = (T : ℚ) * ∑ j ∈ range (Nat.sqrt (M * T) - B), (1 / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            rw [mul_sum]
        _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (ph_tail B hB _) (by positivity)
        _ = (T : ℚ) / B := by ring
    have hsum : ∑ j ∈ P, T / (B + j + 1) ^ 2 ≤ T / B := by
      rw [Nat.le_div_iff_mul_le hB]
      have hBQ : (0 : ℚ) < B := by exact_mod_cast hB
      have h4 : ((∑ j ∈ P, T / (B + j + 1) ^ 2 : ℕ) : ℚ) * B ≤ T := by
        rw [← le_div_iff₀ hBQ]
        exact hsumQ
      exact_mod_cast h4
    calc ((Icc 1 L).biUnion (fun d => P.biUnion (F d))).card
        ≤ ∑ d ∈ Icc 1 L, (P.biUnion (F d)).card := card_biUnion_le
      _ ≤ ∑ d ∈ Icc 1 L, ∑ j ∈ P, (F d j).card := sum_le_sum fun d _ => card_biUnion_le
      _ ≤ ∑ d ∈ Icc 1 L, ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) :=
          sum_le_sum fun d hd => sum_le_sum fun j hj => hterm d hd j hj
      _ = L * (∑ j ∈ P, T / (B + j + 1) ^ 2 + P.card) := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          congr 1
      _ ≤ L * (T / B + P.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _)
  · intro t ht d hd hdL p pp hBp hdvd
    have hM0 : M * (t + 1) ≥ M := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpos : 0 < M * (t + 1) - d := by omega
    have hp2 : p ^ 2 ≤ M * (t + 1) - d := Nat.le_of_dvd hpos hdvd
    have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hpsq : p ≤ Nat.sqrt (M * T) := by
      rw [Nat.le_sqrt]
      have : p * p = p ^ 2 := (sq p).symm
      omega
    refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨hd, hdL⟩, mem_biUnion.mpr ⟨p - B - 1, ?_, ?_⟩⟩
    · rw [hP, mem_filter, mem_range]
      have e : B + (p - B - 1) + 1 = p := by omega
      rw [e]
      exact ⟨by omega, pp⟩
    · show t ∈ (range T).filter fun t => (B + (p - B - 1) + 1) ^ 2 ∣ M * (t + 1) - d
      have e : B + (p - B - 1) + 1 = p := by omega
      rw [mem_filter, mem_range, e]
      exact ⟨ht, hdvd⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R2.H1 := by
  intro L B M T hLM hB hcop P
  exact ph_main L B M T hLM hB hcop


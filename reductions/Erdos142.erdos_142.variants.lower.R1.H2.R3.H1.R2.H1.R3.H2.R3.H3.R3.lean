import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3

/-!
# Reduction to a length-seven bound and extension to longer lengths
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R3

open Filter Real

def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < 7 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

def H2 : Prop :=
  let bound (k : ℕ) : Prop :=
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧
          ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)
  ∀ k : ℕ, 7 ≤ k → bound k → ∃ m : ℕ, k < m ∧ bound m

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3.H3 := by
  classical
  intro hseven hextend
  let bound (k : ℕ) : Prop :=
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧
          ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)
  have hbase : bound 7 := hseven
  have hnext : ∀ k : ℕ, 7 ≤ k → bound k → ∃ m : ℕ, k < m ∧ bound m :=
    hextend
  have hrestrict (j k : ℕ) (hjk : j ≤ k) (hk : bound k) : bound j := by
    obtain ⟨C, c, ε, hC, hc, hε, hε₁, hP⟩ := hk
    refine ⟨C, c, ε, hC, hc, hε, hε₁, ?_⟩
    filter_upwards [hP] with p hp hpprime E hfree
    apply hp hpprime E
    rintro ⟨a, d, hd, hmem⟩
    exact hfree ⟨a, d, hd, fun i hi => hmem i (hi.trans_le hjk)⟩
  have hcofinal (n : ℕ) : ∃ k : ℕ, 7 ≤ k ∧ n ≤ k ∧ bound k := by
    induction n with
    | zero =>
        exact ⟨7, le_rfl, Nat.zero_le 7, hbase⟩
    | succ n ih =>
        obtain ⟨k, hk7, hnk, hk⟩ := ih
        obtain ⟨m, hkm, hm⟩ := hnext k hk7 hk
        exact ⟨m, hk7.trans hkm.le, Nat.succ_le_of_lt (lt_of_le_of_lt hnk hkm), hm⟩
  constructor
  · obtain ⟨C, c, ε, hC, hc, hε, hε₁, hP⟩ := hrestrict 6 7 (by decide) hbase
    have hc' : 0 < c / 2 := by positivity
    refine ⟨c / 2, ε, hc', hε, hε₁, ?_⟩
    have hlog : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun q : ℕ => Real.log (q : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp hlog
    filter_upwards [hP, hpow.eventually_ge_atTop (Real.log C / (c / 2))]
      with q hq hdom
    intro hprime E
    dsimp only
    intro hdense _
    have hCexp : C ≤ Real.exp ((c / 2) * Real.log (q : ℝ) ^ ε) := by
      apply (Real.log_le_iff_le_exp hC).mp
      calc
        Real.log C ≤ Real.log (q : ℝ) ^ ε * (c / 2) :=
          (div_le_iff₀ hc').mp hdom
        _ = (c / 2) * Real.log (q : ℝ) ^ ε := mul_comm _ _
    have hprod :
        Real.exp ((c / 2) * Real.log (q : ℝ) ^ ε) *
          Real.exp (-c * Real.log (q : ℝ) ^ ε) =
        Real.exp (-(c / 2) * Real.log (q : ℝ) ^ ε) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    have habsorb :
        C * (q : ℝ) * Real.exp (-c * Real.log (q : ℝ) ^ ε) ≤
          (q : ℝ) * Real.exp (-(c / 2) * Real.log (q : ℝ) ^ ε) := by
      calc
        _ = (q : ℝ) * (C * Real.exp (-c * Real.log (q : ℝ) ^ ε)) := by ring
        _ ≤ (q : ℝ) * (Real.exp ((c / 2) * Real.log (q : ℝ) ^ ε) *
            Real.exp (-c * Real.log (q : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le)
            (Nat.cast_nonneg q)
        _ = _ := by rw [hprod]
    by_contra hfree
    exact (not_lt_of_ge ((hq hprime.out E hfree).trans habsorb)) hdense
  · intro k _
    obtain ⟨m, _, hkm, hm⟩ := hcofinal k
    exact hrestrict k m hkm hm

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R3_H3_R3

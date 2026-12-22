import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1

open Filter

/-- The interval bound for sets with a large three-term progression count. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      (S.card : ℝ) ^ 2 ≤ Real.log (S.card : ℝ) ^ 2 *
        (((S.product S).filter
          (fun p => p.1 < p.2 ∧ p.2 + (p.2 - p.1) ∈ S)).card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S

/-- The interval bound for sets with a small three-term progression count. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      Real.log (S.card : ℝ) ^ 2 *
        (((S.product S).filter
          (fun p => p.1 < p.2 ∧ p.2 + (p.2 - p.1) ∈ S)).card : ℝ) <
        (S.card : ℝ) ^ 2 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S

theorem main :
    H1 → H2 →
      OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3.H3 := by
  classical
  intro hRich hSparse
  have hbase : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (Real.log (N : ℝ)) := by
    let N₀ : ℕ := ⌈Real.exp (Real.exp 1)⌉₊
    refine eventually_atTop.mpr ⟨N₀, ?_⟩
    intro N hN
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp : Real.exp (Real.exp 1) ≤ (N : ℝ) :=
      (Nat.le_ceil (Real.exp (Real.exp 1))).trans hN'
    have hpos : 0 < (N : ℝ) := (Real.exp_pos _).trans_le hexp
    have hlog : Real.exp 1 ≤ Real.log (N : ℝ) :=
      (Real.le_log_iff_exp_le hpos).mpr hexp
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlog)).mpr hlog
  have hInterval :
      ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
        ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
          (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
          ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S := by
    intro k hk
    obtain ⟨A₁, c₁, hA₁, hc₁, he₁⟩ := hRich k hk
    obtain ⟨A₂, c₂, hA₂, hc₂, he₂⟩ := hSparse k hk
    have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    refine ⟨min A₁ A₂, min c₁ c₂, lt_min hA₁ hA₂, hc, ?_⟩
    filter_upwards [he₁, he₂, hbase] with N hN₁ hN₂ ht
    intro S hS hdense
    have hthreshold (B b : ℝ) (hB : min A₁ A₂ ≤ B) (hb : min c₁ c₂ ≤ b) :
        (N : ℝ) * Real.exp (-b * Real.log (Real.log (N : ℝ)) ^ B) < (S.card : ℝ) := by
      apply lt_of_le_of_lt _ hdense
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      apply Real.exp_le_exp.mpr
      have ht₀ : 0 ≤ Real.log (Real.log (N : ℝ)) := zero_le_one.trans ht
      have hmul := mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le ht hB)
        (Real.rpow_nonneg ht₀ (min A₁ A₂)) (hc.le.trans hb)
      simpa only [neg_mul] using neg_le_neg hmul
    let m := ((S.product S).filter
      (fun p => p.1 < p.2 ∧ p.2 + (p.2 - p.1) ∈ S)).card
    by_cases hs : Real.log (S.card : ℝ) ^ 2 * (m : ℝ) < (S.card : ℝ) ^ 2
    · exact hN₂ S hS (hthreshold A₂ c₂ (min_le_right _ _) (min_le_right _ _)) hs
    · exact hN₁ S hS (hthreshold A₁ c₁ (min_le_left _ _) (min_le_left _ _))
        (le_of_not_gt hs)
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3.H3
  constructor
  · obtain ⟨A, c, hA, hc, he⟩ := hInterval 7 (by omega)
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [he] with q hq
    intro hprime E
    dsimp only
    intro hdense _hspectrum
    letI : NeZero q := ⟨hprime.out.ne_zero⟩
    let e : ZMod q ↪ ℕ :=
      ⟨fun x => x.val + 1, by
        intro x y hxy
        change x.val + 1 = y.val + 1 at hxy
        have hv : x.val = y.val := by omega
        calc
          x = (x.val : ZMod q) := (ZMod.natCast_zmod_val x).symm
          _ = (y.val : ZMod q) := congrArg (fun n : ℕ => (n : ZMod q)) hv
          _ = y := ZMod.natCast_zmod_val y⟩
    let S : Finset ℕ := E.map e
    have hS : S ⊆ Finset.Icc 1 q := by
      intro n hn
      obtain ⟨x, _hx, rfl⟩ := Finset.mem_map.mp (show n ∈ E.map e from hn)
      apply Finset.mem_Icc.mpr
      change 1 ≤ x.val + 1 ∧ x.val + 1 ≤ q
      have hxq := ZMod.val_lt x
      omega
    have hcard : S.card = E.card := by simp [S]
    have hSdense :
        (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (S.card : ℝ) := by
      simpa only [hcard] using hdense
    obtain ⟨a, d, hd, hap⟩ := hq S hS hSdense
    have ha : 1 ≤ a := by
      simpa only [zero_mul, add_zero] using
        (Finset.mem_Icc.mp (hS (hap 0 (by omega)))).1
    have had : a + d ≤ q := by
      simpa only [one_mul] using
        (Finset.mem_Icc.mp (hS (hap 1 (by omega)))).2
    have hdq : d < q := by omega
    refine ⟨(a : ZMod q) - 1, (d : ZMod q), ?_, ?_⟩
    · intro hz
      have hdz : d = 0 := by
        simpa only [ZMod.val_natCast_of_lt hdq, ZMod.val_zero] using
          congrArg (fun x : ZMod q => x.val) hz
      omega
    · intro i hi
      obtain ⟨x, hx, hxi⟩ :=
        Finset.mem_map.mp (show a + i * d ∈ E.map e from hap i (by omega))
      change x.val + 1 = a + i * d at hxi
      have hcast : x + 1 = (a : ZMod q) + (i : ZMod q) * (d : ZMod q) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val] using
          congrArg (fun n : ℕ => (n : ZMod q)) hxi
      have heq : (a : ZMod q) - 1 + (i : ZMod q) * (d : ZMod q) = x := by
        calc
          _ = ((a : ZMod q) + (i : ZMod q) * (d : ZMod q)) - 1 := by ring
          _ = x := by rw [← hcast] <;> ring
      rw [heq]
      exact hx
  · intro k hk
    rcases hk with rfl | hk
    · obtain ⟨A, c, hA, hc, he⟩ := hInterval 7 (by omega)
      refine ⟨A, c, hA, hc, ?_⟩
      filter_upwards [he] with N hN
      intro S hS hdense
      obtain ⟨a, d, hd, hap⟩ := hN S hS hdense
      exact ⟨a, d, hd, fun i hi => hap i (by omega)⟩
    · exact hInterval k hk

theorem iff_hypotheses :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3.H3 ↔
      H1 ∧ H2 := by
  constructor
  · intro h
    unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3.H3 at h
    constructor <;> intro k hk
    all_goals
      obtain ⟨A, c, hA, hc, he⟩ := h.2 k (Or.inr hk)
      refine ⟨A, c, hA, hc, ?_⟩
      filter_upwards [he] with N hN
      intro S hS hdense _hcount
      exact hN S hS hdense
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R3_H3_R1

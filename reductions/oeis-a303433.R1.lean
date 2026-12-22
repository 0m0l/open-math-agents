import OMAStatements.S_oeis_a303433

-- Reduction oeis-a303433.R1 of A303433: Collatz conjecture (every n >= 2 reaches 1).
-- Combines mod-32 congruence descent sieving (eliminating 28 of 32 residue classes),
-- strong induction, the pigeonhole principle, and cycle-minimum extraction to reduce
-- the conjecture to two hypotheses on the four remaining classes {7, 15, 27, 31} mod 32:
--   H1: Every n with n % 32 in {7, 15, 27, 31} has a bounded Collatz orbit.
--   H2: No Collatz cycle has its minimum element m satisfying m % 32 in {7, 15, 27, 31}.

namespace OMA.R_oeis_a303433_R1

private lemma collatz_even {n : ℕ} (h : n % 2 = 0) :
    OMA.S_oeis_a303433.collatz n = n / 2 := by
  simp [OMA.S_oeis_a303433.collatz, h]

private lemma collatz_odd {n : ℕ} (h : n % 2 = 1) :
    OMA.S_oeis_a303433.collatz n = 3 * n + 1 := by
  simp [OMA.S_oeis_a303433.collatz, h]

private lemma collatz_pos {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ OMA.S_oeis_a303433.collatz n := by
  unfold OMA.S_oeis_a303433.collatz
  split_ifs <;> omega

private lemma collatz_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    1 ≤ OMA.S_oeis_a303433.collatz^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatz_pos ih

private lemma descent_mod32 {n : ℕ} (hn : 2 ≤ n)
    (hnot : n % 32 ∉ ({7, 15, 27, 31} : Finset ℕ)) :
    ∃ k : ℕ, 1 ≤ OMA.S_oeis_a303433.collatz^[k] n ∧ OMA.S_oeis_a303433.collatz^[k] n < n := by
  by_cases h0 : n % 2 = 0
  · refine ⟨1, ?_, ?_⟩
    · simp only [Function.iterate_one, collatz_even h0]; omega
    · simp only [Function.iterate_one, collatz_even h0]; omega
  · by_cases h1 : n % 4 = 1
    · set q := n / 4
      have hq : n = 4 * q + 1 := by omega
      have s1 : OMA.S_oeis_a303433.collatz n = 12 * q + 4 := by
        rw [collatz_odd (by omega)]; omega
      have s2 : OMA.S_oeis_a303433.collatz (12 * q + 4) = 6 * q + 2 := by
        rw [collatz_even (by omega)]; omega
      have s3 : OMA.S_oeis_a303433.collatz (6 * q + 2) = 3 * q + 1 := by
        rw [collatz_even (by omega)]; omega
      refine ⟨3, ?_, ?_⟩
      · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, s1, s2, s3]; omega
      · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, s1, s2, s3]; omega
    · by_cases h3 : n % 16 = 3
      · set q := n / 16
        have hq : n = 16 * q + 3 := by omega
        have s1 : OMA.S_oeis_a303433.collatz n = 48 * q + 10 := by
          rw [collatz_odd (by omega)]; omega
        have s2 : OMA.S_oeis_a303433.collatz (48 * q + 10) = 24 * q + 5 := by
          rw [collatz_even (by omega)]; omega
        have s3 : OMA.S_oeis_a303433.collatz (24 * q + 5) = 72 * q + 16 := by
          rw [collatz_odd (by omega)]; omega
        have s4 : OMA.S_oeis_a303433.collatz (72 * q + 16) = 36 * q + 8 := by
          rw [collatz_even (by omega)]; omega
        have s5 : OMA.S_oeis_a303433.collatz (36 * q + 8) = 18 * q + 4 := by
          rw [collatz_even (by omega)]; omega
        have s6 : OMA.S_oeis_a303433.collatz (18 * q + 4) = 9 * q + 2 := by
          rw [collatz_even (by omega)]; omega
        refine ⟨6, ?_, ?_⟩
        · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
            s1, s2, s3, s4, s5, s6]; omega
        · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
            s1, s2, s3, s4, s5, s6]; omega
      · by_cases h11 : n % 32 = 11
        · set q := n / 32
          have hq : n = 32 * q + 11 := by omega
          have s1 : OMA.S_oeis_a303433.collatz n = 96 * q + 34 := by
            rw [collatz_odd (by omega)]; omega
          have s2 : OMA.S_oeis_a303433.collatz (96 * q + 34) = 48 * q + 17 := by
            rw [collatz_even (by omega)]; omega
          have s3 : OMA.S_oeis_a303433.collatz (48 * q + 17) = 144 * q + 52 := by
            rw [collatz_odd (by omega)]; omega
          have s4 : OMA.S_oeis_a303433.collatz (144 * q + 52) = 72 * q + 26 := by
            rw [collatz_even (by omega)]; omega
          have s5 : OMA.S_oeis_a303433.collatz (72 * q + 26) = 36 * q + 13 := by
            rw [collatz_even (by omega)]; omega
          have s6 : OMA.S_oeis_a303433.collatz (36 * q + 13) = 108 * q + 40 := by
            rw [collatz_odd (by omega)]; omega
          have s7 : OMA.S_oeis_a303433.collatz (108 * q + 40) = 54 * q + 20 := by
            rw [collatz_even (by omega)]; omega
          have s8 : OMA.S_oeis_a303433.collatz (54 * q + 20) = 27 * q + 10 := by
            rw [collatz_even (by omega)]; omega
          refine ⟨8, ?_, ?_⟩
          · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
              s1, s2, s3, s4, s5, s6, s7, s8]; omega
          · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
              s1, s2, s3, s4, s5, s6, s7, s8]; omega
        · by_cases h23 : n % 32 = 23
          · set q := n / 32
            have hq : n = 32 * q + 23 := by omega
            have s1 : OMA.S_oeis_a303433.collatz n = 96 * q + 70 := by
              rw [collatz_odd (by omega)]; omega
            have s2 : OMA.S_oeis_a303433.collatz (96 * q + 70) = 48 * q + 35 := by
              rw [collatz_even (by omega)]; omega
            have s3 : OMA.S_oeis_a303433.collatz (48 * q + 35) = 144 * q + 106 := by
              rw [collatz_odd (by omega)]; omega
            have s4 : OMA.S_oeis_a303433.collatz (144 * q + 106) = 72 * q + 53 := by
              rw [collatz_even (by omega)]; omega
            have s5 : OMA.S_oeis_a303433.collatz (72 * q + 53) = 216 * q + 160 := by
              rw [collatz_odd (by omega)]; omega
            have s6 : OMA.S_oeis_a303433.collatz (216 * q + 160) = 108 * q + 80 := by
              rw [collatz_even (by omega)]; omega
            have s7 : OMA.S_oeis_a303433.collatz (108 * q + 80) = 54 * q + 40 := by
              rw [collatz_even (by omega)]; omega
            have s8 : OMA.S_oeis_a303433.collatz (54 * q + 40) = 27 * q + 20 := by
              rw [collatz_even (by omega)]; omega
            refine ⟨8, ?_, ?_⟩
            · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
                s1, s2, s3, s4, s5, s6, s7, s8]; omega
            · simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
                s1, s2, s3, s4, s5, s6, s7, s8]; omega
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            omega

private lemma iterate_periodic_mul {f : ℕ → ℕ} {c p : ℕ} (hper : f^[p] c = c) :
    ∀ q : ℕ, f^[p * q] c = c := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]

private lemma iterate_periodic_mod {f : ℕ → ℕ} {c p : ℕ} (hper : f^[p] c = c) (k : ℕ) :
    f^[k] c = f^[k % p] c := by
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [Function.iterate_add_apply, iterate_periodic_mul hper (k / p)]

private lemma bounded_has_cycle {f : ℕ → ℕ} {n B : ℕ} (hb : ∀ k : ℕ, f^[k] n ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ f^[p] (f^[i] n) = f^[i] n := by
  let g : Fin (B + 2) → Fin (B + 1) := fun k => ⟨f^[k.1] n, Nat.lt_succ_of_le (hb k.1)⟩
  obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hval : f^[a.1] n = f^[b.1] n := congrArg Fin.val hgab
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨a.1, b.1 - a.1, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hval]
  · refine ⟨b.1, a.1 - b.1, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hval]

def H1 : Prop :=
  ∀ n : ℕ, n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a303433.collatz^[k] n ≤ B

def H2 : Prop :=
  ∀ m : ℕ, m % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    (∀ r : ℕ, m ≤ OMA.S_oeis_a303433.collatz^[r] m) →
    ∀ p : ℕ, 0 < p → OMA.S_oeis_a303433.collatz^[p] m ≠ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303433.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hmem : n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ)
    · obtain ⟨B, hB⟩ := h1 n hmem
      obtain ⟨i, p, hp, hper⟩ := bounded_has_cycle hB
      set c := OMA.S_oeis_a303433.collatz^[i] n
      let S := (Finset.range p).image (fun t => OMA.S_oeis_a303433.collatz^[t] c)
      have hne : S.Nonempty := ⟨c, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp⟩⟩
      let m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp hmS
      have hm_orbit : OMA.S_oeis_a303433.collatz^[t + i] n = m := by
        rw [Function.iterate_add_apply]; exact htm
      have hm_pos : 1 ≤ m := by
        rw [← hm_orbit]
        exact collatz_iter_pos (by omega) (t + i)
      by_cases hm1 : m = 1
      · exact ⟨t + i, hm_orbit.trans hm1⟩
      · exfalso
        have hm2 : 2 ≤ m := by omega
        have hm_min : ∀ r : ℕ, m ≤ OMA.S_oeis_a303433.collatz^[r] m := by
          intro r
          have hr : OMA.S_oeis_a303433.collatz^[r] m ∈ S := by
            rw [← htm, ← Function.iterate_add_apply, iterate_periodic_mod hper (r + t)]
            exact Finset.mem_image.mpr ⟨(r + t) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
          exact Finset.min'_le S _ hr
        have hm_per : OMA.S_oeis_a303433.collatz^[p] m = m := by
          rw [← htm, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
        by_cases hm32 : m % 32 ∈ ({7, 15, 27, 31} : Finset ℕ)
        · exact h2 m hm32 hm_min p hp hm_per
        · obtain ⟨k, _, hlt⟩ := descent_mod32 hm2 hm32
          exact not_le_of_gt hlt (hm_min k)
    · obtain ⟨k, hk1, hklt⟩ := descent_mod32 hn hmem
      set m := OMA.S_oeis_a303433.collatz^[k] n
      by_cases hm1 : m = 1
      · exact ⟨k, hm1⟩
      · obtain ⟨j, hj⟩ := ih m hklt (by omega)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

end OMA.R_oeis_a303433_R1

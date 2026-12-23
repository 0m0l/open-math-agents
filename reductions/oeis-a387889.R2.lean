import OMAStatements.S_oeis_a387889

namespace OMA.R_oeis_a387889_R2

open OMA.S_oeis_a387889

private def smallGenerators : List (ℕ × ℕ) :=
  [(2, 2), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3), (2, 5), (6, 2),
    (7, 2), (2, 6), (3, 4), (10, 2), (11, 2), (5, 3), (2, 7), (12, 2),
    (13, 2), (14, 2), (6, 3), (15, 2), (3, 5), (2, 8), (17, 2), (18, 2),
    (7, 3), (19, 2), (20, 2), (21, 2), (22, 2), (2, 9), (23, 2), (24, 2),
    (5, 4), (26, 2), (3, 6), (28, 2), (29, 2), (30, 2), (31, 2), (10, 3),
    (2, 10), (33, 2), (34, 2), (35, 2), (6, 4), (11, 3), (37, 2), (38, 2),
    (39, 2), (40, 2), (41, 2), (12, 3), (42, 2), (43, 2), (44, 2), (45, 2),
    (2, 11), (46, 2), (3, 7), (13, 3)]

private def smallPowers : List ℕ :=
  smallGenerators.map fun (b, e) => b ^ e

private theorem smallPowers_sound {n : ℕ} (hn : n ∈ smallPowers) : PerfectPower n := by
  obtain ⟨⟨b, e⟩, hmem, rfl⟩ := List.mem_map.mp hn
  have h :
      smallGenerators.all (fun p => decide (2 ≤ p.1 ∧ 2 ≤ p.2)) = true := by decide
  have he := List.all_eq_true.mp h (b, e) hmem
  simp only [decide_eq_true_eq] at he
  exact ⟨b, e, he.1, he.2, rfl⟩

private theorem smallPowers_complete {n : ℕ} (hn : n ≤ 2197) (hp : PerfectPower n) :
    n ∈ smallPowers := by
  obtain ⟨b, e, hb, he, rfl⟩ := hp
  have hsmall : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have hb' : b < 47 := by
    by_contra h
    have hb'' : 47 ≤ b := by omega
    have hsq := Nat.mul_self_le_mul_self hb''
    simp only [← pow_two] at hsq
    omega
  have he' : e < 12 := by
    by_contra h
    have hlarge : 2 ^ 12 ≤ b ^ e :=
      (Nat.pow_le_pow_left hb 12).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have complete : ∀ b : Fin 47, ∀ e : Fin 12, 2 ≤ b.val → 2 ≤ e.val →
      b.val ^ e.val ≤ 2197 → b.val ^ e.val ∈ smallPowers := by
    decide
  exact complete ⟨b, hb'⟩ ⟨e, he'⟩ hb he hn

private def smallPairs : List (ℕ × ℕ) :=
  smallPowers.flatMap fun a =>
    (smallPowers.filter fun b => decide (a % 2 = 1 ∧ b % 2 = 1 ∧ a < b) &&
      smallPowers.all (fun x => decide (¬ (a < x ∧ x < b)))).map (a, ·)

private theorem smallPairs_values :
    smallPairs = [(25, 27), (121, 125), (225, 243), (343, 361), (1331, 1369), (2187, 2197)] := by
  decide

private theorem smallPairs_of_gap {a g : ℕ} (h : GapAt a g) (hb : a + g ≤ 2197) :
    (a, a + g) ∈ smallPairs := by
  rcases h with ⟨ha, hodd, hg, hap, hbp, hgap⟩
  have ha' : a % 2 = 1 := Nat.odd_iff.mp ha
  have hb' : (a + g) % 2 = 1 := Nat.odd_iff.mp hodd
  unfold smallPairs
  apply List.mem_flatMap.mpr
  refine ⟨a, smallPowers_complete (by omega) hap, List.mem_map.mpr ⟨a + g, ?_, rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨smallPowers_complete hb hbp, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact decide_eq_true ⟨ha', hb', by omega⟩
  · apply List.all_eq_true.mpr
    intro x hx
    exact decide_eq_true (fun h => hgap x h.1 h.2 (smallPowers_sound hx))

private theorem gap_of_smallPairs {a b : ℕ} (h : (a, b) ∈ smallPairs) (hb : b ≤ 2197) :
    GapAt a (b - a) := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, heq⟩ := List.mem_map.mp h
  obtain ⟨hxa, hyb⟩ := Prod.mk.inj heq
  subst x
  subst y
  obtain ⟨hbmem, hy⟩ := List.mem_filter.mp hy
  obtain ⟨hy, hbetween⟩ := Bool.and_eq_true_iff.mp hy
  have hmod : a % 2 = 1 ∧ b % 2 = 1 ∧ a < b := of_decide_eq_true hy
  have he : a + (b - a) = b := by omega
  refine ⟨Nat.odd_iff.mpr hmod.1, by rw [he]; exact Nat.odd_iff.mpr hmod.2.1,
    by omega, smallPowers_sound hx, by rw [he]; exact smallPowers_sound hbmem, ?_⟩
  intro n hn hnb hpn
  rw [he] at hnb
  exact (of_decide_eq_true (List.all_eq_true.mp hbetween n
    (smallPowers_complete (by omega) hpn))) ⟨hn, hnb⟩

private theorem gap_25 : GapAt 25 2 :=
  @gap_of_smallPairs 25 27 (by rw [smallPairs_values]; decide) (by decide)

private theorem gap_2187 : GapAt 2187 10 :=
  @gap_of_smallPairs 2187 2197 (by rw [smallPairs_values]; decide) (by decide)

private theorem descent_10 : DescentTo 10 := by
  have hprev : GapAt 1331 38 :=
    @gap_of_smallPairs 1331 1369 (by rw [smallPairs_values]; decide) (by decide)
  refine ⟨1331, 2187, 38, by decide, by decide, hprev, gap_2187, ?_⟩
  intro n h₁ h₂ g h
  have hlimit : n + g ≤ 2187 := by
    by_contra ht
    exact h.2.2.2.2.2 2187 h₂ (by omega) gap_2187.2.2.2.1
  have hp := smallPairs_of_gap h (by omega)
  simp [smallPairs_values] at hp
  omega

private theorem small_does_not_descend {g : ℕ} (hg : g < 10)
    {s t g₀ : ℕ} (hs : s < t) (hgt : g < g₀)
    (hsGap : GapAt s g₀) (htGap : GapAt t g) (ht : t ≤ 2187) : False := by
  have hlimit : s + g₀ ≤ t := by
    by_contra h
    exact hsGap.2.2.2.2.2 t hs (by omega) htGap.2.2.2.1
  have h₁ := smallPairs_of_gap hsGap (by omega)
  have h₂ := smallPairs_of_gap htGap (by omega)
  simp [smallPairs_values] at h₁ h₂
  omega

/-- Any further gap of size two must have its right endpoint beyond the certified table. -/
def H1 : Prop :=
  ∀ s : ℕ, 2197 < s + 2 → ¬ GapAt s 2

/-- After the certified descent, only the three indicated even gaps could give a smaller descent. -/
def H2 : Prop :=
  ∀ g : ℕ, g = 4 ∨ g = 6 ∨ g = 8 →
    ∀ s t g₀ : ℕ, 2187 < t → s < t → g < g₀ → GapAt s g₀ → GapAt t g →
      (∀ n : ℕ, s < n → n < t → ∀ d, ¬ GapAt n d) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387889.main := by
  intro h₁ h₂
  refine ⟨⟨25, gap_25, ?_⟩, descent_10, ?_⟩
  · intro s hs
    by_cases h : s + 2 ≤ 2197
    · have hp := smallPairs_of_gap hs h
      simp [smallPairs_values] at hp
      omega
    · exact False.elim (h₁ s (by omega) hs)
  · intro g hg
    by_contra hlt
    obtain ⟨s, t, g₀, hs, hgt, hsGap, htGap, hbetween⟩ := hg
    have htn : 2187 < t := by
      by_contra h
      exact small_does_not_descend (by omega) hs hgt hsGap htGap (by omega)
    have hp := Nat.odd_iff.mp htGap.1
    have hq := Nat.odd_iff.mp htGap.2.1
    have hpos := htGap.2.2.1
    have hcases : g = 2 ∨ g = 4 ∨ g = 6 ∨ g = 8 := by omega
    rcases hcases with he | he
    · subst g
      by_cases h : t + 2 ≤ 2197
      · have htable := smallPairs_of_gap htGap h
        simp [smallPairs_values] at htable
        omega
      · exact h₁ t (by omega) htGap
    · exact h₂ g he s t g₀ htn hs hgt hsGap htGap hbetween

end OMA.R_oeis_a387889_R2

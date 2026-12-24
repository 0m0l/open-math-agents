import OMAStatements.S_oeis_a265731

-- Problem: A265731: Powers C^z = A^x + B^y with all positive integers and x,y,z > 1, without multiplicity.
-- Upstream: formal-conjectures statements/oeis-a265731.lean:0 (declaration OMA.S_oeis_a265731.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a265731 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265731.main := by
  -- a base/exponent pair can be normalised into the bounded box
  have hbox : ∀ a x m : ℕ, 0 < a → 1 < x → a ^ x ≤ m → 2 ≤ m →
      a ∈ Finset.Icc 1 m ∧ ∃ x' ∈ Finset.Icc 2 m, a ^ x' = a ^ x := by
    intro a x m ha hx hle hm
    have hax : a ≤ a ^ x := Nat.le_self_pow (by omega) a
    refine ⟨Finset.mem_Icc.mpr ⟨ha, le_trans hax hle⟩, ?_⟩
    rcases Nat.lt_or_ge a 2 with h1 | h2
    · have : a = 1 := by omega
      subst this
      exact ⟨2, Finset.mem_Icc.mpr ⟨le_refl _, hm⟩, by simp⟩
    · refine ⟨x, Finset.mem_Icc.mpr ⟨hx, ?_⟩, rfl⟩
      have h1 : x < 2 ^ x := Nat.lt_two_pow_self
      have h2' : 2 ^ x ≤ a ^ x := Nat.pow_le_pow_left h2 x
      omega
  have hiff : ∀ m : ℕ, Bounded m ↔ Qualifies m := by
    intro m
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, x, hx, y, hy, z, hz, h1, h2⟩
      simp only [Finset.mem_Icc] at ha hb hc hx hy hz
      exact ⟨a, b, c, x, y, z, by omega, by omega, by omega, by omega, by omega, by omega,
        h1, h2⟩
    · rintro ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, h1, h2⟩
      have hapos : 1 ≤ a ^ x := Nat.one_le_pow _ _ ha
      have hbpos : 1 ≤ b ^ y := Nat.one_le_pow _ _ hb
      have hm2 : 2 ≤ m := by omega
      obtain ⟨haI, x', hx', hx'e⟩ := hbox a x m ha hx (by omega) hm2
      obtain ⟨hbI, y', hy', hy'e⟩ := hbox b y m hb hy (by omega) hm2
      obtain ⟨hcI, z', hz', hz'e⟩ := hbox c z m hc hz (by omega) hm2
      exact ⟨a, haI, b, hbI, c, hcI, x', hx', y', hy', z', hz', by rw [hz'e, h1],
        by rw [hx'e, hy'e, h2]⟩
  refine ⟨fun N => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Finset.pairwise_sort _ _
  · exact Finset.sort_nodup _ _
  · intro m
    unfold termsThrough
    rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc, hiff]
    constructor
    · rintro ⟨⟨_, h⟩, hq⟩
      exact ⟨hq, h⟩
    · rintro ⟨hq, h⟩
      refine ⟨⟨?_, h⟩, hq⟩
      obtain ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, h1, h2⟩ := hq
      have hapos : 1 ≤ a ^ x := Nat.one_le_pow _ _ ha
      omega
  · intro n hn
    unfold termsThrough
    rw [Finset.length_sort]
    have hsub : (Finset.Icc 1 n).image (fun k => 25 * k ^ 2) ⊆
        (Finset.Icc 1 (25 * n ^ 2)).filter Bounded := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc, hiff]
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hkn : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk.2 2
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact ⟨3 * k, 4 * k, 5 * k, 2, 2, 2, by omega, by omega, by omega, by omega, by omega,
        by omega, by ring, by ring⟩
    have hinj : Set.InjOn (fun k : ℕ => 25 * k ^ 2) (Finset.Icc 1 n : Set ℕ) := by
      intro a _ b _ hab
      simp only at hab
      have : a ^ 2 = b ^ 2 := by omega
      exact Nat.pow_left_injective (by norm_num) this
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
    omega

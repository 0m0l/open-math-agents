import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2

/-!
For each palette we give one residue per physical prime. The reduction cites
the previously known nine-prime cover and describes the larger palette.
The residues below were found by independent searches. Lean verifies both
tables over a common period, which suffices to cover every natural number.
-/

private structure Rule where
  prime : ℕ
  modulus : ℕ
  residue : ℕ
  deriving DecidableEq

private def quotientModulus (p : ℕ) : ℕ :=
  (p - 1) / Nat.gcd 4 (p - 1)

private def offset (rules : List Rule) (p : ℕ) : ℕ :=
  ((rules.find? fun rule => rule.prime == p).map Rule.residue).getD 0

private def hits (rules : List Rule) (t : ℕ) : Bool :=
  rules.any fun rule => t % rule.modulus == rule.residue

private theorem cover_of_period (Q : Finset ℕ) (rules : List Rule) (L : ℕ)
    (hL : 0 < L)
    (hRules : ∀ rule ∈ rules, rule.prime ∈ Q ∧ rule.modulus = quotientModulus rule.prime ∧
      rule.modulus ∣ L ∧ offset rules rule.prime = rule.residue)
    (hCover : ∀ t < L, hits rules t = true) :
    ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ p ∈ Q,
      t ≡ b p [MOD ((p - 1) / Nat.gcd 4 (p - 1))] := by
  refine ⟨offset rules, fun t => ?_⟩
  have hHit := hCover _ (Nat.mod_lt t hL)
  obtain ⟨rule, hmem, hres⟩ := List.any_eq_true.mp hHit
  obtain ⟨hp, hmod, hdvd, hb⟩ := hRules rule hmem
  have hres' : t % L % rule.modulus = rule.residue := beq_iff_eq.mp hres
  rw [Nat.mod_mod_of_dvd t hdvd] at hres'
  refine ⟨rule.prime, hp, ?_⟩
  change t % quotientModulus rule.prime = offset rules rule.prime % quotientModulus rule.prime
  rw [← hmod, hb, ← hres', Nat.mod_mod]

private def smallRules : List Rule :=
  [⟨7, 3, 0⟩, ⟨13, 3, 1⟩, ⟨17, 4, 0⟩, ⟨19, 9, 8⟩,
   ⟨37, 9, 2⟩, ⟨73, 18, 5⟩, ⟨97, 24, 2⟩, ⟨193, 48, 38⟩, ⟨577, 144, 14⟩]

private def largeRules : List Rule :=
  [⟨7, 3, 0⟩, ⟨11, 5, 0⟩, ⟨17, 4, 0⟩, ⟨19, 9, 5⟩, ⟨29, 7, 3⟩,
   ⟨31, 15, 13⟩, ⟨37, 9, 8⟩, ⟨41, 10, 9⟩, ⟨43, 21, 13⟩, ⟨61, 15, 7⟩,
   ⟨71, 35, 11⟩, ⟨73, 18, 11⟩, ⟨109, 27, 20⟩, ⟨113, 28, 26⟩, ⟨127, 63, 7⟩,
   ⟨181, 45, 31⟩, ⟨211, 105, 1⟩, ⟨241, 60, 34⟩, ⟨271, 135, 1⟩,
   ⟨281, 70, 61⟩, ⟨337, 84, 14⟩, ⟨379, 189, 2⟩, ⟨421, 105, 16⟩,
   ⟨433, 108, 38⟩, ⟨541, 135, 46⟩, ⟨631, 315, 91⟩, ⟨757, 189, 83⟩,
   ⟨1009, 252, 218⟩, ⟨2161, 540, 2⟩, ⟨2521, 630, 578⟩, ⟨7561, 1890, 704⟩,
   ⟨15121, 3780, 0⟩]

set_option maxRecDepth 6000 in
private theorem small_period (t : ℕ) (ht : t < 144) : hits smallRules t = true := by
  have checked : (List.range 144).all (hits smallRules) = true := by rfl
  exact List.all_eq_true.mp checked _ (List.mem_range.mpr ht)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private theorem large_period (t : ℕ) (ht : t < 3780) : hits largeRules t = true := by
  have block_lt : t / 60 < 63 := by omega
  have checked : (List.range' (t / 60 * 60) 60).all (hits largeRules) = true := by
    generalize t / 60 = block at block_lt ⊢
    interval_cases block <;> rfl
  exact List.all_eq_true.mp checked _ (List.mem_range'_1.mpr (by omega))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R2.H2 := by
  intro Q hQ
  rcases hQ with rfl | rfl
  · refine ⟨?_, cover_of_period _ smallRules 144 (by decide) (by decide) small_period⟩
    intro p hp
    fin_cases hp <;> norm_num
  · refine ⟨?_, cover_of_period _ largeRules 3780 (by decide) (by decide) large_period⟩
    intro p hp
    fin_cases hp <;> norm_num

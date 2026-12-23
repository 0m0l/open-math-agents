import OMAStatements.S_oeis_a350543

-- Reduction oeis-a350543.R1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a350543_R1

open OMA.S_oeis_a350543

private def centers (x : ℕ) : Set ℕ :=
  {y | twinAverage y ∧ x ≤ y ∧ y ≤ x + 48}

private def target (x : ℕ) : Prop :=
  twinAverage x ∧ twinAverage (x + 48) ∧ (centers x).ncard = 5

private theorem modNonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q < p) :
    p % q ≠ 0 := by
  intro hz
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with ho | he
  · exact hq.ne_one ho
  · omega

private theorem residues {x : ℕ} (hx : 8 < x) (ht : twinAverage x) :
    (x % 30 = 0 ∨ x % 30 = 12 ∨ x % 30 = 18) ∧ x % 7 ≠ 1 ∧ x % 7 ≠ 6 := by
  obtain ⟨hm, hp⟩ := ht
  have h2m := modNonzero hm Nat.prime_two (by omega)
  have h3m := modNonzero hm Nat.prime_three (by omega)
  have h3p := modNonzero hp Nat.prime_three (by omega)
  have h5m := modNonzero hm (show Nat.Prime 5 by decide) (by omega)
  have h5p := modNonzero hp (show Nat.Prime 5 by decide) (by omega)
  have h7m := modNonzero hm (show Nat.Prime 7 by decide) (by omega)
  have h7p := modNonzero hp (show Nat.Prime 7 by decide) (by omega)
  have h2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 3 ∣ x := by
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with hr | hr | hr
    · exact Nat.dvd_of_mod_eq_zero hr
    · have e : x - 1 = 3 * (x / 3) := by omega
      exact (h3m (by rw [e]; simp)).elim
    · have e : x + 1 = 3 * (x / 3 + 1) := by omega
      exact (h3p (by rw [e]; simp)).elim
  have h6 : 6 ∣ x := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  constructor
  · have hm6 := Nat.mod_eq_zero_of_dvd h6
    have h30m : (x % 30) % 6 = 0 :=
      (Nat.mod_mod_of_dvd x (by decide : 6 ∣ 30)).trans hm6
    have h30n : (x % 30) % 5 = x % 5 := Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)
    have hh1 : x % 5 ≠ 1 := by omega
    have hh4 : x % 5 ≠ 4 := by omega
    omega
  · omega

private def slots (a b : ℕ) : Finset ℕ :=
  (Finset.range 49).filter (fun d =>
    ((a + d) % 30 = 0 ∨ (a + d) % 30 = 12 ∨ (a + d) % 30 = 18) ∧
      (b + d) % 7 ≠ 1 ∧ (b + d) % 7 ≠ 6)

/-- The admissible offsets in the four surviving fibers. -/
theorem fourProfiles :
    slots 0 3 = {0,18,30,42,48} ∧
    slots 0 5 = {0,12,18,30,42,48} ∧
    slots 12 3 = {0,6,18,30,36,48} ∧
    slots 12 5 = {0,6,18,30,48} := by
  decide

private theorem withinSlots {x : ℕ} (hx : 8 < x) :
    centers x ⊆ ((slots (x % 30) (x % 7)).image (fun d => x + d) : Set ℕ) := by
  rintro y ⟨ht, hxy, hy⟩
  let d := y - x
  have he : x + d = y := by dsimp [d]; omega
  have hy' : 8 < y := by omega
  obtain ⟨h30, h71, h76⟩ := residues hy' ht
  have h30' : (x % 30 + d) % 30 = y % 30 := by
    rw [Nat.add_mod (x % 30) d, Nat.mod_mod, ← Nat.add_mod, he]
  have h7' : (x % 7 + d) % 7 = y % 7 := by
    rw [Nat.add_mod (x % 7) d, Nat.mod_mod, ← Nat.add_mod, he]
  apply Finset.mem_image.mpr
  refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, he⟩
  · dsimp [d]; omega
  · rw [h30', h7']
    exact ⟨h30, h71, h76⟩

/-- Two residues modulo 30 and two modulo 7 survive for a quintuple above 8. -/
theorem residueRestriction {x : ℕ} (hx : 8 < x) (h : target x) :
    (x % 30 = 0 ∨ x % 30 = 12) ∧ (x % 7 = 3 ∨ x % 7 = 5) := by
  obtain ⟨h30, h71, h76⟩ := residues hx h.1
  obtain ⟨h30', h71', h76'⟩ := residues (by omega) h.2.1
  have r30 : x % 30 = 0 ∨ x % 30 = 12 := by omega
  have hs : x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by omega
  refine ⟨r30, ?_⟩
  rcases hs with ha | ha | ha
  · exact Or.inl ha
  · exfalso
    have hc := Set.ncard_le_ncard (withinSlots hx)
      (Finset.finite_toSet ((slots (x % 30) (x % 7)).image (fun d => x + d)))
    rw [h.2.2, Set.ncard_coe_finset] at hc
    have hl : 5 ≤ (slots (x % 30) (x % 7)).card := hc.trans Finset.card_image_le
    rcases r30 with hr | hr
    · rw [hr, ha] at hl
      exact (show ¬ 5 ≤ (slots 0 4).card by decide) hl
    · rw [hr, ha] at hl
      exact (show ¬ 5 ≤ (slots 12 4).card by decide) hl
  · exact Or.inr ha

private def fiber (r : ℕ) : Set ℕ :=
  {x | target x ∧ 8 < x ∧ x % 30 = r ∧ (x % 7 = 3 ∨ x % 7 = 5)}

/-- Infinitely many quintuples with first center zero modulo 30. -/
def H1 : Prop := (fiber 0).Infinite

/-- Infinitely many quintuples with first center twelve modulo 30. -/
def H2 : Prop := (fiber 12).Infinite

/-- The restriction loses no infinitude in the original conjecture. -/
theorem exact_split : (H1 ∨ H2) ↔ ({x : ℕ | target x} : Set ℕ).Infinite := by
  constructor
  · intro h
    rcases h with h | h <;> exact h.mono (fun _ hx => hx.1)
  · intro h
    have hbase : (Set.Iic (8 : ℕ)).Finite := Set.finite_Iic _
    have hlarge := h.sdiff hbase
    apply Set.infinite_union.mp
    apply hlarge.mono
    rintro x ⟨ht, hx⟩
    have hgt : 8 < x := Nat.lt_of_not_ge hx
    obtain ⟨hr, hs⟩ := residueRestriction hgt ht
    rcases hr with hr | hr
    · exact Or.inl ⟨ht, hgt, hr, hs⟩
    · exact Or.inr ⟨ht, hgt, hr, hs⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350543.main :=
  fun h1 _ => exact_split.mp (Or.inl h1)

end OMA.R_oeis_a350543_R1


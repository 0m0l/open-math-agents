import OMAStatements.S_mo_79355
import Mathlib

open OMA.S_mo_79355

lemma mo79355_key (q : ℕ) [hq : Fact q.Prime] (m : ℕ) (hm1 : 1 ≤ m) (hmq : m < q) :
    IsSquare ((m : ℕ) : ZMod q) ↔ m ^ (q / 2) % q = 1 := by
  have h0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [ZMod.euler_criterion q h0, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq.out.one_lt]

lemma mo79355_comp : ∀ q < 500, q.Prime → q % 4 = 3 → 3 < q →
    ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ m ^ (q / 2) % q = 1)).card <
      ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq h4 h3 h500
  have := Fact.mk hq
  have hr : resCount q =
      ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card := by
    unfold resCount
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, h1, (mo79355_key q m hm.1 (by omega)).1 h2⟩
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, h1, (mo79355_key q m hm.1 (by omega)).2 h2⟩
  have hn : nonresCount q =
      ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ m ^ (q / 2) % q = 1)).card := by
    unfold nonresCount
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, h1, fun h => h2 ((mo79355_key q m hm.1 (by omega)).2 h)⟩
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, h1, fun h => h2 ((mo79355_key q m hm.1 (by omega)).1 h)⟩
  rw [hr, hn]
  exact mo79355_comp q h500 hq h4 h3

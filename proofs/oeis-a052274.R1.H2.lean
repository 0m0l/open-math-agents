import OMAReductions.R_oeis_a052274_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a052274.lean (author @ivillar)
-- Adapted from that merged root proof; the step is the second conjunct of the root statement
-- (proverF2v for @YevhenDiachenko0).

-- Problem: A052274: Number of distinct 5th powers mod n.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Modulo 5^(e+5) the 5th powers are the 5th powers of units (4 * 5^(e+3) of them, the unit group
being cyclic of order 4 * 5^(e+4)) together with 5^5 times the 5th powers mod 5^e, so
a(5^(e+5)) = 4 * 5^(e+3) + a(5^e); with a(5) = 5 the formula follows by induction on e / 5. -/

open OMA.S_oeis_a052274

lemma a_step (e : ℕ) : a (5 ^ (e + 5)) = 4 * 5 ^ (e + 3) + a (5 ^ e) := by
  have p5 := Nat.prime_five
  have := ZMod.isCyclic_units_of_prime_pow 5 p5 (by norm_num) (e + 5)
  have key : ∀ q : ℕ, ((5 * q : ℕ) : ZMod (5 ^ (e + 5))) ^ 5 =
      ((5 ^ 5 * ((q : ZMod (5 ^ e)) ^ 5).val : ℕ) : ZMod (5 ^ (e + 5))) := by
    intro q
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', ← Nat.cast_pow, ZMod.val_natCast, pow_add,
      mul_comm (5 ^ e), mul_pow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have hrange : Set.range (fun x : ZMod (5 ^ (e + 5)) => x ^ 5) =
      Units.val '' (Set.range fun u : (ZMod (5 ^ (e + 5)))ˣ => u ^ 5) ∪
      (fun z : ZMod (5 ^ e) => ((5 ^ 5 * z.val : ℕ) : ZMod (5 ^ (e + 5)))) ''
        Set.range (fun y : ZMod (5 ^ e) => y ^ 5) := by
    ext w
    simp only [Set.mem_range, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      rcases em (5 ∣ x.val) with ⟨q, hq⟩ | h
      · right
        refine ⟨_, ⟨q, rfl⟩, ?_⟩
        rw [← key, ← hq, ZMod.natCast_zmod_val]
      · obtain ⟨u, hu⟩ := (ZMod.isUnit_natCast_iff_not_dvd_pow p5 (by omega : 0 < e + 5)).2 h
        rw [ZMod.natCast_zmod_val] at hu
        left
        exact ⟨u ^ 5, ⟨u, rfl⟩, by simp [hu]⟩
    · rintro (⟨_, ⟨u, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨u, by simp⟩
      · exact ⟨_, (key y.val).trans (by rw [ZMod.natCast_zmod_val])⟩
  unfold a
  simp only [Nat.card_coe_set_eq]
  rw [hrange, Set.ncard_union_eq ?_, Set.ncard_image_of_injective _ Units.val_injective,
    Set.ncard_image_of_injective _ ?_]
  · congr 1
    rw [← Nat.card_coe_set_eq]
    refine (IsCyclic.card_powMonoidHom_range _ 5).trans ?_
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ p5,
      Nat.gcd_eq_right (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _), pow_succ 5 (e + 3)]
    omega
  · intro z1 z2 h
    rw [ZMod.natCast_eq_natCast_iff', pow_add, mul_comm (5 ^ e), Nat.mul_mod_mul_left,
      Nat.mul_mod_mul_left] at h
    exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt, ZMod.val_lt] using h)
  · rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨z, -, h⟩
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow p5 (by omega)).1 (h ▸ v.isUnit)
      (dvd_mul_of_dvd_left (dvd_pow_self 5 (by norm_num)) _)

theorem OMA.solution : OMA.R_oeis_a052274_R1.H2 :=
  by
    intro e h
    obtain ⟨k, rfl⟩ : ∃ k, e = 5 * k + 1 := ⟨e / 5, by omega⟩
    clear h
    induction k with
    | zero =>
      have := Fact.mk Nat.prime_five
      norm_num
      simp [a, ZMod.pow_card]
    | succ k ih =>
      rw [show 5 * (k + 1) + 1 = 5 * k + 1 + 5 by ring, a_step, ih,
        show (5 : ℕ) ^ (5 * k + 1 + 5 + 3) = 5 ^ (5 * k + 1 + 3) * 3125 by ring]
      norm_num
      omega

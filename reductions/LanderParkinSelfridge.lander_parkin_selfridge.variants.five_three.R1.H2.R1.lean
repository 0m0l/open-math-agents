import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1
import Mathlib

/-!
A primitive solution at 5 has either four units or exactly two. Modulo 25, the
fifth powers force a matching pair across the equality and a cancelling pair on
the left. Lifting the exponent gives the additional conditions modulo 625 or
equality of valuations in the three cases below.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1

private theorem pow_mod_twentyfive (x : ℕ) : x ^ 5 % 25 = (x % 5) ^ 5 % 25 := by
  have hx := Nat.mod_add_div x 5
  set r := x % 5
  set q := x / 5
  have hpoly : (r + 5 * q) ^ 5 = r ^ 5 + 25 *
      (r ^ 4 * q + 10 * r ^ 3 * q ^ 2 + 50 * r ^ 2 * q ^ 3 +
        125 * r * q ^ 4 + 125 * q ^ 5) := by ring
  change r + 5 * q = x at hx
  nth_rw 1 [← hx]
  rw [hpoly]
  simp

private theorem pair_residues_fin :
    ∀ a b c d : Fin 5,
      ((a.val ^ 5 + b.val ^ 5 + c.val ^ 5) % 25 = d.val ^ 5 % 25) →
      (a = d ∧ (b.val + c.val) % 5 = 0) ∨
      (b = d ∧ (a.val + c.val) % 5 = 0) ∨
      (c = d ∧ (a.val + b.val) % 5 = 0) := by decide +kernel

private theorem pair_residues {a b c d : ℕ} (h : a ^ 5 + b ^ 5 + c ^ 5 = d ^ 5) :
    (a % 5 = d % 5 ∧ (b + c) % 5 = 0) ∨
    (b % 5 = d % 5 ∧ (a + c) % 5 = 0) ∨
    (c % 5 = d % 5 ∧ (a + b) % 5 = 0) := by
  let rem (x : ℕ) : Fin 5 := ⟨x % 5, Nat.mod_lt _ (by decide)⟩
  have hmod := congrArg (· % 25) h
  have h' : ((rem a).val ^ 5 + (rem b).val ^ 5 + (rem c).val ^ 5) % 25 =
      (rem d).val ^ 5 % 25 := by
    dsimp [rem]
    rw [Nat.add_mod (a ^ 5 + b ^ 5) (c ^ 5), Nat.add_mod (a ^ 5) (b ^ 5),
      pow_mod_twentyfive a, pow_mod_twentyfive b, pow_mod_twentyfive c,
      pow_mod_twentyfive d] at hmod
    simpa only [← Nat.add_mod] using hmod
  simpa only [rem, Fin.mk.injEq, ← Nat.add_mod] using
    (pair_residues_fin (rem a) (rem b) (rem c) (rem d) h')

private theorem lift_add {x z : ℕ} (hx : ¬5 ∣ x) (h0 : 5 ∣ x + z)
    (h : 3125 ∣ x ^ 5 + z ^ 5) : 625 ∣ x + z := by
  have prime : Nat.Prime 5 := by decide
  have lift := Nat.emultiplicity_pow_add_pow prime (by decide : Odd 5) h0 hx (by decide : Odd 5)
  have hpow : (5 : ℕ) ^ 5 ∣ x ^ 5 + z ^ 5 := by exact h
  have hm := pow_dvd_iff_le_emultiplicity.mp hpow
  rw [lift, prime.emultiplicity_self] at hm
  change (5 : ℕ) ^ 4 ∣ x + z
  apply pow_dvd_iff_le_emultiplicity.mpr
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hm

private theorem lift_sub {x z : ℕ} (hx : ¬5 ∣ x) (h0 : 5 ∣ x - z)
    (h : 3125 ∣ x ^ 5 - z ^ 5) : 625 ∣ x - z := by
  have prime : Nat.Prime 5 := by decide
  have lift := Nat.emultiplicity_pow_sub_pow prime (by decide : Odd 5) h0 hx 5
  have hpow : (5 : ℕ) ^ 5 ∣ x ^ 5 - z ^ 5 := by exact h
  have hm := pow_dvd_iff_le_emultiplicity.mp hpow
  rw [lift, prime.emultiplicity_self] at hm
  change (5 : ℕ) ^ 4 ∣ x - z
  apply pow_dvd_iff_le_emultiplicity.mpr
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hm


private theorem matching_dvd {a d : ℕ} (h : a % 5 = d % 5) : 5 ∣ a ↔ 5 ∣ d := by
  simp only [Nat.dvd_iff_mod_eq_zero, h]

private theorem cancelling_dvd {a b : ℕ} (h : (a + b) % 5 = 0) : 5 ∣ a ↔ 5 ∣ b := by
  rw [Nat.add_mod] at h
  simp only [Nat.dvd_iff_mod_eq_zero]
  have ha : a % 5 < 5 := Nat.mod_lt _ (by decide)
  have hb : b % 5 < 5 := Nat.mod_lt _ (by decide)
  omega

private theorem parity_five {a b c d : ℕ}
    (eq : a ^ 5 + b ^ 5 + c ^ 5 = d ^ 5) :
    ((5 ∣ a ↔ 5 ∣ b) ↔ (5 ∣ c ↔ 5 ∣ d)) := by
  rcases pair_residues eq with h | h | h
  all_goals
    have hm := matching_dvd h.1
    have hz := cancelling_dvd h.2
    tauto

/-- All four bases are units modulo 5, with a matching and a cancelling pair. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d))) →
    ¬5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → ¬5 ∣ d →
    a < d → a % 5 = d % 5 → 5 ∣ b + c →
    emultiplicity 5 (d - a) = emultiplicity 5 (b + c) →
    a ^ 5 + b ^ 5 + c ^ 5 ≠ d ^ 5

/-- Only the bases on the left that are paired together are divisible by 5. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d))) →
    ¬5 ∣ a → 5 ∣ b → 5 ∣ c → ¬5 ∣ d →
    a < d → 625 ∣ d - a → a ^ 5 + b ^ 5 + c ^ 5 ≠ d ^ 5

/-- The right-hand base and its match are divisible by 5. -/
def H3 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d))) →
    5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → 5 ∣ d →
    625 ∣ b + c → a ^ 5 + b ^ 5 + c ^ 5 ≠ d ^ 5

/-- Every solution with a distinguished matching pair falls into one of the three cases. -/
theorem dispatch (case1 : H1) (case2 : H2) (case3 : H3)
    {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hpar : (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a ↔ p ∣ b) ↔ (p ∣ c ↔ p ∣ d)))) (hprim : ¬(5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d))
    (eq : a ^ 5 + b ^ 5 + c ^ 5 = d ^ 5) (hm : a % 5 = d % 5)
    (hz : (b + c) % 5 = 0) : False := by
  have hmd := matching_dvd hm
  have hzd := cancelling_dvd hz
  have hsum : 5 ∣ b + c := Nat.dvd_iff_mod_eq_zero.mpr hz
  have hlt : a < d := by
    by_contra! hn
    have hp := Nat.pow_le_pow_left hn 5
    have hpos : 0 < b ^ 5 := pow_pos hb _
    omega
  have hs : b ^ 5 + c ^ 5 = d ^ 5 - a ^ 5 := by omega
  have h5 : 5 ∣ d - a := (Nat.modEq_iff_dvd' hlt.le).mp hm
  by_cases ha5 : 5 ∣ a
  · have hd5 := hmd.mp ha5
    have hb5 : ¬5 ∣ b := fun h => hprim ⟨ha5, h, hzd.mp h, hd5⟩
    have hc5 : ¬5 ∣ c := hb5 ∘ hzd.mpr
    have hp : (5 : ℕ) ^ 5 ∣ d ^ 5 - a ^ 5 :=
      Nat.dvd_sub (pow_dvd_pow_of_dvd hd5 5) (pow_dvd_pow_of_dvd ha5 5)
    have h625 := lift_add hb5 hsum (hs.symm ▸ hp)
    exact case3 a b c d ha hb hc hd hpar ha5 hb5 hc5 hd5 h625 eq
  · have hd5 : ¬5 ∣ d := ha5 ∘ hmd.mpr
    by_cases hb5 : 5 ∣ b
    · have hc5 := hzd.mp hb5
      have hp : (5 : ℕ) ^ 5 ∣ b ^ 5 + c ^ 5 :=
        dvd_add (pow_dvd_pow_of_dvd hb5 5) (pow_dvd_pow_of_dvd hc5 5)
      have h625 := lift_sub hd5 h5 (hs ▸ hp)
      exact case2 a b c d ha hb hc hd hpar ha5 hb5 hc5 hd5 hlt h625 eq
    · have hc5 : ¬5 ∣ c := hb5 ∘ hzd.mpr
      have prime : Nat.Prime 5 := by decide
      have odd : Odd 5 := by decide
      have hvalues : emultiplicity 5 (d - a) + 1 = emultiplicity 5 (b + c) + 1 := by
        rw [← prime.emultiplicity_self, ← Nat.emultiplicity_pow_sub_pow prime odd h5 hd5,
          ← Nat.emultiplicity_pow_add_pow prime odd hsum hb5 odd, hs]
      have hprecise : emultiplicity 5 (d - a) = emultiplicity 5 (b + c) :=
        le_antisymm ((ENat.add_le_add_iff_right (by simp)).mp hvalues.le)
          ((ENat.add_le_add_iff_right (by simp)).mp hvalues.ge)
      exact case1 a b c d ha hb hc hd hpar ha5 hb5 hc5 hd5 hlt hm hsum hprecise eq

private theorem divisibility_cancel {p n : ℕ} (hp : Nat.Prime p) (hne : p ≠ 5) :
    p ∣ 5 * n ↔ p ∣ n := by
  have hnot : ¬p ∣ 5 := fun h => hne ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    |>.resolve_left hp.ne_one)
  rw [hp.dvd_mul, or_iff_right hnot]

theorem main : H1 → H2 → H3 →
    OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1.H2 := by
  intro case1 case2 case3 a b c d
  induction d using Nat.strong_induction_on generalizing a b c with
  | h d ih =>
    intro ha hb hc hd hpar eq
    by_cases hcommon : 5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d
    · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩ := hcommon
      have ha' : 0 < a' := by omega
      have hb' : 0 < b' := by omega
      have hc' : 0 < c' := by omega
      have hd' : 0 < d' := by omega
      have hlt : d' < 5 * d' := by omega
      have eq' : a' ^ 5 + b' ^ 5 + c' ^ 5 = d' ^ 5 := by
        simp only [mul_pow] at eq
        norm_num at eq
        omega
      have hpar' : (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ a' ↔ p ∣ b') ↔ (p ∣ c' ↔ p ∣ d'))) := by
        intro p hp
        have old := hpar p hp
        by_cases hp5 : p = 5
        · subst p
          exact parity_five eq'
        · have hprime : Nat.Prime p := by
            simp at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
          simpa only [divisibility_cancel hprime hp5] using old
      exact ih d' hlt a' b' c' ha' hb' hc' hd' hpar' eq'
    · rcases pair_residues eq with ⟨hm, hz⟩ | ⟨hm, hz⟩ | ⟨hm, hz⟩
      · exact dispatch case1 case2 case3 ha hb hc hd hpar hcommon eq hm hz
      · have p : (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ b ↔ p ∣ a) ↔ (p ∣ c ↔ p ∣ d))) := by
          intro q hq
          have h := hpar q hq
          tauto
        exact dispatch case1 case2 case3 hb ha hc hd p (by tauto)
          (by calc
            b ^ 5 + a ^ 5 + c ^ 5 = a ^ 5 + b ^ 5 + c ^ 5 := by ac_rfl
            _ = d ^ 5 := eq) hm hz
      · have p : (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ c ↔ p ∣ a) ↔ (p ∣ b ↔ p ∣ d))) := by
          intro q hq
          have h := hpar q hq
          tauto
        exact dispatch case1 case2 case3 hc ha hb hd p (by tauto)
          (by calc
            c ^ 5 + a ^ 5 + b ^ 5 = a ^ 5 + b ^ 5 + c ^ 5 := by ac_rfl
            _ = d ^ 5 := eq) hm hz

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R1_H2_R1



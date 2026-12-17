import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2

/-- A signed equality of powers forces a square in the residue field. -/
def H1 : Prop :=
  ∀ (p x y : ℕ) [Fact p.Prime] (A B s : ZMod p), B ≠ 0 →
    A ^ x = s * B ^ y → IsSquare (s * A ^ (x % 2) * B ^ (y % 2))

/-- Exclude primitive points of the twisted conic with power marks at its two
numerators and its common denominator. A fourth power marks a square
coordinate with coefficient one. An odd prime marks a coordinate which is
a prescribed power of its coefficient. The trivial twist is excluded. -/
def H2 : Prop :=
  let marked := fun (k d u : ℕ) =>
    (k = 4 ∧ d = 1 ∧ ∃ t : ℕ, u = t ^ 2) ∨
    (k.Prime ∧ Odd k ∧ u = d ^ (k / 2))
  let base := fun (k d u : ℕ) => if k = 4 then Nat.sqrt u else d
  ∀ d e f u v w i j r : ℕ,
    let A := base i d u
    let B := base j e v
    let C := base r f w
    0 < d → 0 < e → 0 < f → 0 < u → 0 < v → 0 < w →
    u.Coprime v → i < j → marked i d u → marked j e v → marked r f w →
    (A.Coprime C ∧ B.Coprime C) → (2 ≤ C ∧ 2 ≤ max A B) →
    ((j = 4 → i = 3) ∧ (i = 4 → j.Prime ∧ 5 ≤ j)) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨
      (Odd A ∧ Odd B ∧ Even C)) →
    (Even C → (i = 4 → B % 8 = 7) ∧ (j = 4 → A % 8 = 7) ∧
      (Odd i → Odd j → 8 ∣ A + B)) →
    (r = 4 → (Even A → Odd j → B % 8 = 1) ∧ (Even B → Odd i → A % 8 = 1)) →
    (d ≠ 1 ∨ e ≠ 1 ∨ f ≠ 1) →
    (∀ p : ℕ, p.Prime →
      (p ∣ u → IsSquare ((e : ZMod p) * (f : ZMod p))) ∧
      (p ∣ v → IsSquare ((d : ZMod p) * (f : ZMod p))) ∧
      (p ∣ w → IsSquare (-((d : ZMod p) * (e : ZMod p))))) →
    (d : ℚ) * ((u : ℚ) / w) ^ 2 + (e : ℚ) * ((v : ℚ) / w) ^ 2 ≠ f

lemma split_power (a k : ℕ) : a ^ k = a ^ (k % 2) * (a ^ (k / 2)) ^ 2 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma power_mark (a k : ℕ) (h : k = 4 ∨ (k.Prime ∧ Odd k)) :
    (k = 4 ∧ a ^ (k % 2) = 1 ∧ ∃ t : ℕ, a ^ (k / 2) = t ^ 2) ∨
    (k.Prime ∧ Odd k ∧ a ^ (k / 2) = (a ^ (k % 2)) ^ (k / 2)) := by
  rcases h with rfl | ⟨hp, ho⟩
  · exact Or.inl ⟨rfl, by norm_num, a, by norm_num⟩
  · exact Or.inr ⟨hp, ho, by rw [Nat.odd_iff.mp ho, pow_one]⟩

lemma unit_mark (a k : ℕ) (ha : 0 < a) (h : k = 4 ∨ (k.Prime ∧ Odd k))
    (hd : a ^ (k % 2) = 1) : ∃ t : ℕ, 0 < t ∧ a ^ k = t ^ 4 := by
  rcases h with rfl | ⟨_, ho⟩
  · exact ⟨a, ha, rfl⟩
  · rw [Nat.odd_iff.mp ho, pow_one] at hd
    exact ⟨1, by decide, by simp [hd]⟩

lemma recover_base (a k : ℕ) (h : k = 4 ∨ (k.Prime ∧ Odd k)) :
    (if k = 4 then Nat.sqrt (a ^ (k / 2)) else a ^ (k % 2)) = a := by
  by_cases hk : k = 4
  · subst k
    simp
  · exact (if_neg hk).trans (by rw [Nat.odd_iff.mp ((h.resolve_left hk).2), pow_one])

lemma local_tests (localSquare : H1) (a b c i j r : ℕ) (hab : a.Coprime b)
    (hi : i ≠ 0) (hj : j ≠ 0) (hr : r ≠ 0) (heq : a ^ i + b ^ j = c ^ r)
    (p : ℕ) (hp : p.Prime) :
    (p ∣ a ^ (i / 2) → IsSquare (((b ^ (j % 2) : ℕ) : ZMod p) * (c ^ (r % 2) : ℕ))) ∧
    (p ∣ b ^ (j / 2) → IsSquare (((a ^ (i % 2) : ℕ) : ZMod p) * (c ^ (r % 2) : ℕ))) ∧
    (p ∣ c ^ (r / 2) → IsSquare (-(((a ^ (i % 2) : ℕ) : ZMod p) * (b ^ (j % 2) : ℕ)))) := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ^ i + (b : ZMod p) ^ j = (c : ZMod p) ^ r := by
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod p)) heq
  have habp (ha : (a : ZMod p) = 0) (hb : (b : ZMod p) = 0) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff a p).mp ha)
      ((ZMod.natCast_eq_zero_iff b p).mp hb) hab
  constructor
  · intro hpa
    have ha := (ZMod.natCast_eq_zero_iff a p).mpr (hp.dvd_of_dvd_pow hpa)
    have hbc : (c : ZMod p) ^ r = (1 : ZMod p) * (b : ZMod p) ^ j := by
      simpa [ha, hi] using hz.symm
    have h := localSquare p r j (c : ZMod p) (b : ZMod p) 1 (habp ha) hbc
    simpa only [one_mul, mul_one, Nat.cast_pow, mul_comm] using h
  constructor
  · intro hpb
    have hb := (ZMod.natCast_eq_zero_iff b p).mpr (hp.dvd_of_dvd_pow hpb)
    have hac : (c : ZMod p) ^ r = (1 : ZMod p) * (a : ZMod p) ^ i := by
      simpa [hb, hj] using hz.symm
    have h := localSquare p r i (c : ZMod p) (a : ZMod p) 1 (fun ha => habp ha hb) hac
    simpa only [one_mul, mul_one, Nat.cast_pow, mul_comm] using h
  · intro hpc
    have hc := (ZMod.natCast_eq_zero_iff c p).mpr (hp.dvd_of_dvd_pow hpc)
    have hz0 : (a : ZMod p) ^ i + (b : ZMod p) ^ j = 0 := by simpa [hc, hr] using hz
    have hb : (b : ZMod p) ≠ 0 := by
      intro h
      have ha : (a : ZMod p) ^ i = 0 := by simpa [h, hj] using hz0
      exact habp (by_contra fun hn => (pow_ne_zero i hn) ha) h
    have hs : (a : ZMod p) ^ i = (-1 : ZMod p) * (b : ZMod p) ^ j := by
      simpa using (eq_neg_of_add_eq_zero_left hz0)
    simpa only [neg_one_mul, neg_mul, one_mul, Nat.cast_pow] using
      localSquare p i j (a : ZMod p) (b : ZMod p) (-1) hb hs

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H2 := by
  intro localSquare obstruct a b c i j r ha hb hc hab hi hj hr hlt hcop hsize hexps
    hpar hceven hrquart heq
  have hn (k : ℕ) (h : k = 4 ∨ (k.Prime ∧ Odd k)) : k ≠ 0 := by
    rcases h with rfl | ⟨hp, _⟩
    · decide
    · exact hp.ne_zero
  have twist : a ^ (i % 2) ≠ 1 ∨ b ^ (j % 2) ≠ 1 ∨ c ^ (r % 2) ≠ 1 := by
    by_contra! hall
    obtain ⟨x, hx, hax⟩ := unit_mark a i ha hi hall.1
    obtain ⟨y, hy, hby⟩ := unit_mark b j hb hj hall.2.1
    have hcz : c ^ r = (c ^ (r / 2)) ^ 2 := by
      simpa only [hall.2.2, one_mul] using split_power c r
    rw [hax, hby, hcz] at heq
    have hint : (x : ℤ) ^ 4 + (y : ℤ) ^ 4 = ((c ^ (r / 2) : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast heq
    exact not_fermat_42 (by positivity) (by positivity) hint
  apply obstruct (a ^ (i % 2)) (b ^ (j % 2)) (c ^ (r % 2))
    (a ^ (i / 2)) (b ^ (j / 2)) (c ^ (r / 2)) i j r
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ((hab.pow_left _).pow_right _) hlt
    (power_mark a i hi) (power_mark b j hj) (power_mark c r hr)
    (by simpa only [recover_base a i hi, recover_base b j hj, recover_base c r hr] using hcop)
    (by simpa only [recover_base a i hi, recover_base b j hj, recover_base c r hr] using hsize)
    hexps
    (by simpa only [recover_base a i hi, recover_base b j hj, recover_base c r hr] using hpar)
    (by simpa only [recover_base a i hi, recover_base b j hj, recover_base c r hr] using hceven)
    (by simpa only [recover_base a i hi, recover_base b j hj] using hrquart) twist
    (local_tests localSquare a b c i j r hab (hn i hi) (hn j hj) (hn r hr) heq)
  have hnat : a ^ (i % 2) * (a ^ (i / 2)) ^ 2 + b ^ (j % 2) * (b ^ (j / 2)) ^ 2 =
      c ^ (r % 2) * (c ^ (r / 2)) ^ 2 := by simpa only [← split_power] using heq
  have hq : ((a ^ (i % 2) : ℕ) : ℚ) * ((a ^ (i / 2) : ℕ) : ℚ) ^ 2 +
      ((b ^ (j % 2) : ℕ) : ℚ) * ((b ^ (j / 2) : ℕ) : ℚ) ^ 2 =
      ((c ^ (r % 2) : ℕ) : ℚ) * ((c ^ (r / 2) : ℕ) : ℚ) ^ 2 := by exact_mod_cast hnat
  have hw : ((c ^ (r / 2) : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hw]
  simpa only [mul_comm] using hq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2

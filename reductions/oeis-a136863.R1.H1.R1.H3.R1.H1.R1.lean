import OMAReductions.R_oeis_a136863_R1_H1_R1_H3_R1

/-!
The prefix-10 branch of Israel's restricted squares is settled except for a
thin trailing family. Writing v = 1000 * w + 1 and z for the squared
polynomial, the last five digits of z are 14704, so UsesDigits z reduces to
UsesDigits of u = 10^6 w^2 + 2142 w + 1. Extracting the trailing zeros of w as
w = 10^k * t, the last digits of u are 3, 5, 8, 9 or 2 unless t ≡ 17 or 47
(mod 100). Those two residue classes are the residual hypotheses.
-/

namespace OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1

open OMA.S_oeis_a136863
open OMA.R_oeis_a136863_R1

/-- The leftover case in which the trailing part of v / 1000 is 17 (mod 100). -/
def H1 : Prop :=
  ∀ v j k t : ℕ,
    v % 1000 = 1 → UsesDigits v → v / 10 ^ j = 10 →
    v / 1000 = 10 ^ k * t → ¬ 10 ∣ t → t % 100 = 17 →
    ¬ UsesDigits (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2)

/-- The leftover case in which the trailing part of v / 1000 is 47 (mod 100). -/
def H2 : Prop :=
  ∀ v j k t : ℕ,
    v % 1000 = 1 → UsesDigits v → v / 10 ^ j = 10 →
    v / 1000 = 10 ^ k * t → ¬ 10 ∣ t → t % 100 = 47 →
    ¬ UsesDigits (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2)

lemma two_le_j {v j : ℕ} (hmod : v % 1000 = 1) (htop : v / 10 ^ j = 10) : 2 ≤ j := by
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h
  · simp at htop
    omega
  · have hv : v / 10 = 10 := by simpa using htop
    have hlo : 100 ≤ v := by
      have : (v / 10) * 10 ≤ v := Nat.div_mul_le_self v 10
      omega
    have hhi : v < 110 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).1 (by omega : v / 10 < 11)
    omega
  · exact h

lemma exists_split {w : ℕ} (hw : 0 < w) : ∃ k t, w = 10 ^ k * t ∧ ¬ 10 ∣ t := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hdiv : 10 ∣ w
    · obtain ⟨w', hw'⟩ := hdiv
      have hw'pos : 0 < w' := by
        have : 0 < 10 * w' := by
          rw [← hw']
          exact hw
        omega
      have hlt : w' < w := by
        rw [hw']
        omega
      obtain ⟨k, t, heq, ht⟩ := ih w' hlt hw'pos
      refine ⟨k + 1, t, ?_, ht⟩
      rw [hw', heq, ← Nat.mul_assoc, pow_succ 10 k, Nat.mul_comm (10 ^ k)]
    · exact ⟨0, w, by simp, hdiv⟩

lemma z_formula (w : ℕ) :
    2 * (7 + 100 * (1000 * w + 1)) + 10 * (7 + 100 * (1000 * w + 1)) ^ 2 =
      (10 ^ 6 * w ^ 2 + 2142 * w + 1) * 10 ^ 5 + 14704 := by
  ring

lemma u_of_split (k t : ℕ) :
    10 ^ 6 * (10 ^ k * t) ^ 2 + 2142 * (10 ^ k * t) + 1 =
      10 ^ (2 * k + 6) * t ^ 2 + 2142 * t * 10 ^ k + 1 := by
  ring

lemma mod_hundred (n : ℕ) : n % 100 = 10 * ((n / 10) % 10) + n % 10 := by
  have : n / 10 = 10 * (n / 100) + (n / 10) % 10 := by
    have h := (Nat.div_add_mod (n / 10) 10).symm
    simpa [Nat.div_div_eq_div_mul] using h
  have hn : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have h100 : n = 100 * (n / 100) + n % 100 := (Nat.div_add_mod n 100).symm
  omega

lemma tens_of_mod100 (A : ℕ) : (A / 10) % 10 = (A % 100) / 10 := by omega

lemma mul_mod_right (a t r : ℕ) (h : t % 100 = r) : a * t % 100 = a * r % 100 := by
  have : t = r + 100 * (t / 100) := by
    have ht := (Nat.div_add_mod t 100).symm
    rwa [Nat.add_comm, h] at ht
  rw [this, Nat.mul_add]
  have : a * (100 * (t / 100)) = a * (t / 100) * 100 := by ring
  rw [this, Nat.add_mul_mod_self_right]

lemma div_mul_add (a b n : ℕ) (hn : 0 < n) (hb : b < n) : (a * n + b) / n = a := by
  have : a * n + b = b + a * n := by ring
  rw [this, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]

lemma mod_mul_add (a b n : ℕ) : (a * n + b) % n = b % n := by
  have : a * n + b = b + a * n := by ring
  rw [this, Nat.add_mul_mod_self_right]

lemma ten_s_seven_mod100 (s : ℕ) : (10 * s + 7) % 100 = 10 * (s % 10) + 7 := by
  have h := mod_hundred (10 * s + 7)
  have h10 : (10 * s + 7) % 10 = 7 := by
    rw [Nat.add_comm, Nat.mul_comm 10]
    exact Nat.add_mul_mod_self_right 7 s 10
  have hdiv : (10 * s + 7) / 10 = s := by
    rw [Nat.mul_comm]
    exact div_mul_add s 7 10 (by decide) (by decide)
  have hmid : ((10 * s + 7) / 10) % 10 = s % 10 := by rw [hdiv]
  rw [h, h10, hmid]

theorem main : H1 → H2 → OMA.R_oeis_a136863_R1_H1_R1_H3_R1.H1 := by
  intro h17 h47 v j hmod hdigits htop hu
  have hj : 2 ≤ j := two_le_j hmod htop
  set w := v / 1000 with hwdef
  have hv : v = 1000 * w + 1 :=
    (Nat.div_add_mod v 1000).symm.trans (by simp [w, hmod])
  have hwpos : 0 < w := by
    have hpow : 0 < 10 ^ j := pow_pos (by decide) j
    have : 10 * 10 ^ j ≤ v := (Nat.le_div_iff_mul_le hpow).1 (by simp [htop])
    have : 10 * 10 ^ 2 ≤ 10 * 10 ^ j :=
      Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) hj)
    omega
  obtain ⟨k, t, hwt, ht10⟩ := exists_split hwpos
  have hdigits_w : UsesDigits w := by
    simpa [w, show 1000 = 10 ^ 3 by decide] using div_ok hdigits 3
  have hdigits_t : UsesDigits t := by
    have : w / 10 ^ k = t := by
      rw [hwt, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 10) k)]
    simpa [this] using div_ok hdigits_w k
  have hz : 2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2 =
      (10 ^ 6 * w ^ 2 + 2142 * w + 1) * 10 ^ 5 + 14704 := by
    simpa [hv] using z_formula w
  set u := 10 ^ 6 * w ^ 2 + 2142 * w + 1 with hudef
  have hu_u : UsesDigits u := by
    have hdiv : (2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2) / 10 ^ 5 = u := by
      have : 2 * (7 + 100 * v) + 10 * (7 + 100 * v) ^ 2 = u * 10 ^ 5 + 14704 := hz
      rw [this]
      exact div_mul_add u 14704 (10 ^ 5) (by decide) (by decide)
    have := div_ok hu 5
    rwa [hdiv] at this
  have hu_form : u = 10 ^ (2 * k + 6) * t ^ 2 + 2142 * t * 10 ^ k + 1 := by
    simpa [hudef, hwt] using u_of_split k t
  have ht147 : t % 10 = 1 ∨ t % 10 = 4 ∨ t % 10 = 7 := by
    have := last_ok hdigits_t
    have : t % 10 ≠ 0 := fun h => ht10 (Nat.dvd_iff_mod_eq_zero.2 h)
    omega
  by_cases hk : k = 0
  · subst hk
    have hu0 : u = 10 ^ 6 * t ^ 2 + 2142 * t + 1 := by simp [hu_form]
    have hmod10 : u % 10 = (2 * (t % 10) + 1) % 10 := by
      have : u = (10 ^ 5 * t ^ 2 + 214 * t) * 10 + (2 * t + 1) := by
        rw [hu0]; ring
      rw [this, mod_mul_add]
      have : (2 * t + 1) % 10 = (2 * (t % 10) + 1) % 10 := by
        rw [Nat.add_mod, Nat.mul_mod]
        simp [Nat.add_mod]
      exact this
    have ulast := last_ok hu_u
    rcases ht147 with h | h | h <;> simp [hmod10, h] at ulast
  · have hkpos : 1 ≤ k := by omega
    have hA : u = (10 ^ (k + 6) * t ^ 2 + 2142 * t) * 10 ^ k + 1 := by
      rw [hu_form]; ring
    have hdivk : u / 10 ^ k = 10 ^ (k + 6) * t ^ 2 + 2142 * t := by
      rw [hA]
      exact div_mul_add (10 ^ (k + 6) * t ^ 2 + 2142 * t) 1 (10 ^ k)
        (pow_pos (by decide) k) (one_lt_pow₀ (by decide) (by omega))
    have hAk : (u / 10 ^ k) % 10 = (2 * (t % 10)) % 10 := by
      have : u / 10 ^ k = (10 ^ (k + 5) * t ^ 2 + 214 * t) * 10 + 2 * t := by
        rw [hdivk]; ring
      rw [this, mod_mul_add, Nat.mul_mod]
    have ulastk := last_ok (div_ok hu_u k)
    rcases ht147 with ht1 | ht4 | ht7
    · simp [hAk, ht1] at ulastk
    · simp [hAk, ht4] at ulastk
    · obtain ⟨s, rfl⟩ : ∃ s, t = 10 * s + 7 :=
        ⟨t / 10, (Nat.div_add_mod t 10).symm.trans (by simp [ht7])⟩
      have hsdiv : (10 * s + 7) / 10 = s := by
        rw [Nat.mul_comm]
        exact div_mul_add s 7 10 (by decide) (by decide)
      have hs : s % 10 = 0 ∨ s % 10 = 1 ∨ s % 10 = 4 ∨ s % 10 = 7 := by
        have := last_ok (div_ok hdigits_t 1)
        simpa [hsdiv] using this
      have hAmod10 : (10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7)) % 10 = 4 := by
        have : 10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7) =
            (10 ^ (k + 5) * (10 * s + 7) ^ 2 + 214 * (10 * s + 7)) * 10 +
              2 * (10 * s + 7) := by ring
        rw [this, mod_mul_add]
        have : (2 * (10 * s + 7)) % 10 = 4 := by
          simp [Nat.mul_mod]
        exact this
      have hdivk1 : u / 10 ^ (k + 1) =
          (10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7)) / 10 := by
        set A := 10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7)
        have hA10 : A = 10 * (A / 10) + 4 := by
          have := (Nat.div_add_mod A 10).symm
          simpa [hAmod10] using this
        have : u = (A / 10) * 10 ^ (k + 1) + (4 * 10 ^ k + 1) := by
          have huA : u = A * 10 ^ k + 1 := by
            simpa [A] using hA
          calc
            u = A * 10 ^ k + 1 := huA
            _ = (10 * (A / 10) + 4) * 10 ^ k + 1 := by rw [← hA10]
            _ = (A / 10) * (10 * 10 ^ k) + (4 * 10 ^ k + 1) := by ring
            _ = (A / 10) * 10 ^ (k + 1) + (4 * 10 ^ k + 1) := by
              have : 10 * 10 ^ k = 10 ^ (k + 1) := by
                rw [Nat.mul_comm, ← pow_succ]
              rw [this]
        have hlt : 4 * 10 ^ k + 1 < 10 ^ (k + 1) := by
          have hpos : 0 < 10 ^ k := pow_pos (by decide) k
          have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
          have : 4 * 10 ^ k + 1 ≤ 5 * 10 ^ k := by omega
          have : 5 * 10 ^ k < 10 * 10 ^ k :=
            Nat.mul_lt_mul_of_pos_right (by decide : 5 < 10) hpos
          rw [pow_succ]
          omega
        exact div_mul_add (A / 10) (4 * 10 ^ k + 1) (10 ^ (k + 1))
          (pow_pos (by decide) (k + 1)) hlt ▸ this.symm ▸ rfl
      have hA100 : (10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7)) % 100 =
          42 * (10 * s + 7) % 100 := by
        have hpow : 10 ^ (k + 6) = 10 ^ (k + 4) * 100 := by
          have : k + 6 = (k + 4) + 2 := by omega
          rw [this, pow_add]; norm_num
        have : 10 ^ (k + 6) * (10 * s + 7) ^ 2 + 2142 * (10 * s + 7) =
            (10 ^ (k + 4) * (10 * s + 7) ^ 2) * 100 + 2142 * (10 * s + 7) := by
          rw [hpow]; ring
        rw [this, mod_mul_add]
        have : 2142 * (10 * s + 7) % 100 = 42 * (10 * s + 7) % 100 := by
          have : 2142 * (10 * s + 7) = (21 * (10 * s + 7)) * 100 + 42 * (10 * s + 7) := by
            have : 2142 = 21 * 100 + 42 := by decide
            rw [this]; ring
          rw [this, mod_mul_add]
        exact this
      have hdigit : (u / 10 ^ (k + 1)) % 10 = (42 * (10 * s + 7) % 100) / 10 := by
        rw [hdivk1, tens_of_mod100, hA100]
      have ulastk1 := last_ok (div_ok hu_u (k + 1))
      have hwt' : v / 1000 = 10 ^ k * (10 * s + 7) := by
        simpa [hwdef] using hwt
      rcases hs with hs | hs | hs | hs
      · have ht100 : (10 * s + 7) % 100 = 7 := by
          rw [ten_s_seven_mod100, hs]
        have h94 : 42 * (10 * s + 7) % 100 = 94 := by
          rw [mul_mod_right 42 _ _ ht100]
        have : (u / 10 ^ (k + 1)) % 10 = 9 := by rw [hdigit, h94]
        simp [this] at ulastk1
      · have ht100 : (10 * s + 7) % 100 = 17 := by
          rw [ten_s_seven_mod100, hs]
        exact h17 v j k (10 * s + 7) hmod hdigits htop hwt' ht10 ht100 hu
      · have ht100 : (10 * s + 7) % 100 = 47 := by
          rw [ten_s_seven_mod100, hs]
        exact h47 v j k (10 * s + 7) hmod hdigits htop hwt' ht10 ht100 hu
      · have ht100 : (10 * s + 7) % 100 = 77 := by
          rw [ten_s_seven_mod100, hs]
        have h34 : 42 * (10 * s + 7) % 100 = 34 := by
          rw [mul_mod_right 42 _ _ ht100]
        have : (u / 10 ^ (k + 1)) % 10 = 3 := by rw [hdigit, h34]
        simp [this] at ulastk1

end OMA.R_oeis_a136863_R1_H1_R1_H3_R1_H1_R1

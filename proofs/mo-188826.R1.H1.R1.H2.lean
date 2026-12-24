import OMAReductions.R_mo_188826_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- The identities for the two adjacent squares are due to @UlteriorAI (mo-188826.R1).
namespace EvenDivisorTest

/-- If a divisor of a root fails the test, its complement fails as well.
The smaller of the two must contain a prime that still fails. -/
private theorem smallBad {p n a : ℕ} [Fact p.Prime] (ha : (a : ZMod p) ^ n = 1)
    (d : ℕ) (hd : d ∣ a) (hbad : (d : ZMod p) ^ n ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ q ^ 2 ≤ a ∧ (q : ZMod p) ^ n ≠ 1 := by
  have hn : n ≠ 0 := by
    intro hz
    simp [hz] at hbad
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun hz => by simp [hz, hn] at ha
  by_contra! h
  have good (b : ℕ) (hb : b ∣ a) (hs : b ^ 2 ≤ a) : (b : ZMod p) ^ n = 1 := by
    have lift (x : ℕ) : x ∣ b → (x : ZMod p) ^ n = 1 := by
      induction x using induction_on_primes with
      | zero =>
        intro hz
        have h0 := dvd_trans hz hb
        simp at h0
        omega
      | one => simp
      | prime_mul q x hq ih =>
        intro hx
        have hqb := dvd_trans (dvd_mul_right q x) hx
        have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hb ha0) hqb
        have hq' := h q hq (dvd_trans hqb hb) ((Nat.pow_le_pow_left hle 2).trans hs)
        rw [Nat.cast_mul, mul_pow, hq', ih (dvd_trans (dvd_mul_left x q) hx), one_mul]
    exact lift b (dvd_refl b)
  obtain ⟨e, rfl⟩ := hd
  rcases le_total d e with hle | hle
  · exact hbad (good d (dvd_mul_right d e) (by rw [sq]; exact Nat.mul_le_mul_left d hle))
  · have he := good e (dvd_mul_left e d) (by rw [sq]; exact Nat.mul_le_mul_right e hle)
    rw [Nat.cast_mul, mul_pow, he, mul_one] at ha
    exact hbad ha

end EvenDivisorTest

theorem OMA.solution : OMA.R_mo_188826_R1_H1_R1.H2 := by
  intro n k m p form _ _ hp hp' htwo
  let _ : Fact p.Prime := ⟨hp'⟩
  have hn : 2 * (n / 2) = n := by
    apply Nat.mul_div_cancel'
    rw [form, pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hz : 2 * (n : ZMod p) * (n + 1) + 1 = 0 := by
    exact_mod_cast (show ((2 * n * (n + 1) + 1 : ℕ) : ZMod p) = 0 by
      rw [← hp]
      exact ZMod.natCast_self p)
  have right : (2 * (n : ZMod p) + 1) ^ (n / 2) =
      (2 : ZMod p) ^ (n / 2) * ((n : ZMod p) + 1) ^ n := by
    have e : 2 * (n : ZMod p) + 1 = 2 * ((n : ZMod p) + 1) ^ 2 := by
      linear_combination -hz
    rw [e, mul_pow, ← pow_mul, hn]
  have conv (d : ℕ) : d ^ n ≡ 1 [MOD p] ↔ (d : ZMod p) ^ n = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  constructor
  · intro all
    have he := (conv (n + 1)).mp (all _ (.inr (dvd_refl _)))
    rw [Nat.cast_add, Nat.cast_one] at he
    refine ⟨by rw [right, he, mul_one], ?_⟩
    intro q _ hq
    exact all _ (hq.imp And.left And.left)
  rintro ⟨half, small⟩ d hd
  have nonzero : (2 : ZMod p) ^ (n/2) ≠ 0 := by
    intro h
    have hh : ((2 : ZMod p) ^ (n/2)) ^ 2 = (-1) ^ (n/2) := by
      rw [← pow_mul, Nat.mul_comm (n / 2), hn, htwo]
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hh
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hh.symm
  have hnp : ((n : ZMod p) + 1) ^ n = 1 := by
    apply mul_left_cancel₀ nonzero
    rw [mul_one, ← right, ← half]
  have hnn : (n : ZMod p) ^ n = (-1) ^ (n / 2) := by
    have left : 2 * (n : ZMod p) ^ 2 = (-1) * (2 * n + 1) := by
      linear_combination hz
    have he := congrArg (fun x : ZMod p => x ^ (n / 2)) left
    rw [mul_pow, ← pow_mul, hn, mul_pow, ← half, mul_comm ((-1 : ZMod p) ^ (n/2))] at he
    exact mul_left_cancel₀ nonzero he
  have sign : ((-1 : ZMod p) ^ (n / 2)) ^ (k + 1) = (-1) ^ (n / 2) := by
    cases k with
    | zero => simp
    | succ k =>
      have hev : Even (n / 2) := by
        refine ⟨2 ^ k * m, ?_⟩
        rw [form, pow_succ, pow_succ]
        ring_nf
        omega
      rw [hev.neg_one_pow, one_pow]
  have hm : (m : ZMod p) ^ n = 1 := by
    have hcast : (n : ZMod p) = 2 ^ (k + 1) * (m : ZMod p) := by
      rw [form]
      push_cast
      rfl
    rw [hcast, mul_pow, pow_right_comm (2 : ZMod p), htwo, sign] at hnn
    apply mul_left_cancel₀ (pow_ne_zero (n / 2) (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)))
    rwa [mul_one]
  rw [conv]
  by_contra hbad
  rcases hd with hd | hd
  · obtain ⟨q,hq,hdiv,hs,hfail⟩ := EvenDivisorTest.smallBad hm d hd hbad
    exact hfail ((conv q).mp (small q hq (.inl ⟨hdiv,hs⟩)))
  · have he : ((↑(n + 1 : ℕ) : ZMod p) ^ n) = 1 := by simpa using hnp
    obtain ⟨q,hq,hdiv,hs,hfail⟩ := EvenDivisorTest.smallBad he d hd hbad
    exact hfail ((conv q).mp (small q hq (.inr ⟨hdiv,hs⟩)))

import OMAReductions.R_oeis_a179118_R1

open OMA.S_oeis_a179118

def a179118h2_FV (x h : Nat) : Prop :=
  repeatCollatz h x = 1 ∧ ∀ e < h, repeatCollatz e x ≠ 1

theorem a179118h2_step {x h : Nat} (hx : x ≠ 1) (H : a179118h2_FV (collatzStep x) h) :
    a179118h2_FV x (h + 1) := by
  refine ⟨H.1, fun e he => ?_⟩
  cases e with
  | zero => exact hx
  | succ e => exact H.2 e (by omega)

theorem a179118h2_double {w h : Nat} (H : a179118h2_FV w h) : a179118h2_FV (2 * w) (h + 1) := by
  apply a179118h2_step (by omega)
  have : collatzStep (2 * w) = w := by
    unfold collatzStep
    rw [if_pos (by omega)]
    omega
  rw [this]; exact H

theorem a179118h2_odd {x h : Nat} (h1 : x % 2 = 1) (h2 : x ≠ 1) (H : a179118h2_FV (3 * x + 1) h) :
    a179118h2_FV x (h + 1) := by
  apply a179118h2_step h2
  have : collatzStep x = 3 * x + 1 := by
    unfold collatzStep
    rw [if_neg (by omega)]
  rw [this]; exact H

theorem a179118h2_pow2 (z f : Nat) (H : a179118h2_FV z f) : ∀ v, a179118h2_FV (z * 2 ^ v) (f + v)
  | 0 => by simpa using H
  | v + 1 => by
    have e : z * 2 ^ (v + 1) = 2 * (z * 2 ^ v) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    rw [e, ← Nat.add_assoc]
    exact a179118h2_double (a179118h2_pow2 z f H v)

theorem a179118h2_three {w h : Nat} (hw : 1 ≤ w) (H : a179118h2_FV (3 * w + 1) h) :
    a179118h2_FV (4 * w + 1) (h + 3) := by
  have H2 := a179118h2_double (a179118h2_double H)
  have e : 2 * (2 * (3 * w + 1)) = 3 * (4 * w + 1) + 1 := by omega
  rw [e] at H2
  exact a179118h2_odd (by omega) (by omega) H2

theorem a179118h2_struct (j h : Nat) : ∀ k c, 1 ≤ c →
    a179118h2_FV (3 ^ k * c * 2 ^ j + 1) h → a179118h2_FV (c * 4 ^ k * 2 ^ j + 1) (h + 3 * k)
  | 0, c, _, H => by simpa using H
  | k + 1, c, hc, H => by
    have e1 : 3 ^ (k + 1) * c = 3 ^ k * (3 * c) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1] at H
    have H' := a179118h2_struct j h k (3 * c) (by omega) H
    have hw : 1 ≤ c * 4 ^ k * 2 ^ j :=
      Nat.mul_pos (Nat.mul_pos hc (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have e2 : 3 * c * 4 ^ k * 2 ^ j = 3 * (c * 4 ^ k * 2 ^ j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [e2] at H'
    have H3 := a179118h2_three hw H'
    have e3 : 4 * (c * 4 ^ k * 2 ^ j) = c * 4 ^ (k + 1) * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, ← Nat.mul_assoc c 4, Nat.mul_comm c 4,
        Nat.mul_assoc 4 c, Nat.mul_assoc 4 (c * 4 ^ k)]
    rw [e3, show h + 3 * k + 3 = h + 3 * (k + 1) by omega] at H3
    exact H3

noncomputable def a179118h2_ctz (s : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.log2 (Nat.xor s (Nat.sub s 1))) 64 (Nat.beq s 0)

noncomputable def a179118h2_K (k : Nat → Nat → Bool) (p f : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add p 1) false
    (fun q => Nat.casesOn (motive := fun _ => Bool) (Nat.add f 1) false (fun g => k q g))

noncomputable def a179118h2_ev (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (a179118h2_K k (Nat.shiftRight p v) (Nat.sub f v))
      (Nat.ble v f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0)

noncomputable def a179118h2_od (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (a179118h2_K k (Nat.shiftRight (Nat.add (Nat.mul 3 p) 3) v) (Nat.sub (Nat.sub f v) 1))
      (Nat.ble (Nat.add v 1) f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0)

noncomputable def a179118h2_V (k : Nat → Nat → Bool) (p f : Nat) (s : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add (a179118h2_ctz s) 1) false
    (fun v => Bool.rec (motive := fun _ => Bool) (a179118h2_od k p f v) (a179118h2_ev k p f v)
      (Nat.beq (Nat.mod p 2) 1))

noncomputable def a179118h2_go (t n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih p f =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (a179118h2_V ih p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t)) n

theorem a179118h2_divlem (a P : Nat) (hP : 0 < P) (h : (a + 1) % P = 0) : (a / P + 1) * P = a + 1 := by
  have h1 : (a + 1) / P * P = a + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨m, hm⟩ : ∃ m, (a + 1) / P = m := ⟨_, rfl⟩
  rw [hm] at h1
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.zero_mul] at h1; omega
    · exact h0
  have e2 : (m - 1) * P = m * P - P := Nat.sub_one_mul m P
  have e3 : P ≤ m * P := Nat.le_mul_of_pos_left P hm1
  have ea : a = (P - 1) + (m - 1) * P := by omega
  have ed : a / P = m - 1 := by
    rw [ea, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by omega)]
    omega
  rw [ed, Nat.sub_add_cancel hm1, h1]

theorem a179118h2_K_sound (k : Nat → Nat → Bool) (p f : Nat) (H : a179118h2_K k p f = true) :
    k p f = true := H

theorem a179118h2_ev_sound (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : a179118h2_ev k p f v = true) :
    (p >>> v + 1) * 2 ^ v = p + 1 ∧ v ≤ f ∧ P (p >>> v) (f - v) := by
  unfold a179118h2_ev at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble v f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (p % 2 ^ v + 1) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (a179118h2_K_sound _ _ _ H)⟩
  rw [Nat.mod_add_mod] at hm
  rw [Nat.shiftRight_eq_div_pow]
  exact a179118h2_divlem _ _ (Nat.pow_pos (by omega)) hm

theorem a179118h2_od_sound (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : a179118h2_od k p f v = true) :
    ((3 * p + 3) >>> v + 1) * 2 ^ v = 3 * p + 4 ∧ v + 1 ≤ f ∧ P ((3 * p + 3) >>> v) (f - v - 1) := by
  unfold a179118h2_od at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble (Nat.add v 1) f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (3 * (p % 2 ^ v) + 4) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v + 1 ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (a179118h2_K_sound _ _ _ H)⟩
  have hm2 : (3 * p + 3 + 1) % 2 ^ v = 0 := by
    have e : 3 * (p % 2 ^ v) % 2 ^ v = 3 * p % 2 ^ v := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod] at hm
    rw [← hm]
  rw [Nat.shiftRight_eq_div_pow]
  exact a179118h2_divlem _ _ (Nat.pow_pos (by omega)) hm2

theorem a179118h2_go_sound (t : Nat) : ∀ n p f, a179118h2_go t n p f = true →
    ∀ g, a179118h2_FV (t + 1) g → a179118h2_FV (p + 1) (f + g)
  | 0, p, f, H => absurd H (by simp [a179118h2_go])
  | n + 1, p, f, H => by
    have ih := a179118h2_go_sound t n
    intro g hg
    change Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (a179118h2_V (a179118h2_go t n) p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t) = true at H
    cases hpt : Nat.beq p t <;> rw [hpt] at H
    · have hx : p ≠ t := Nat.ne_of_beq_eq_false hpt
      cases hp0 : Nat.beq p 0 <;> rw [hp0] at H
      · have hp0' : p ≠ 0 := Nat.ne_of_beq_eq_false hp0
        generalize Bool.rec (motive := fun _ => Nat) _ _ _ = s at H
        unfold a179118h2_V at H
        generalize a179118h2_ctz s = v at H
        change Bool.rec (motive := fun _ => Bool) (a179118h2_od (a179118h2_go t n) p f v)
          (a179118h2_ev (a179118h2_go t n) p f v) (Nat.beq (Nat.mod p 2) 1) = true at H
        cases hpar : Nat.beq (Nat.mod p 2) 1 <;> rw [hpar] at H
        · have hpar' : p % 2 ≠ 1 := Nat.ne_of_beq_eq_false hpar
          obtain ⟨e, hv, hP⟩ := a179118h2_od_sound _ _ ih _ _ _ H
          have := a179118h2_pow2 _ _ (hP g hg) v
          rw [e, show 3 * p + 4 = 3 * (p + 1) + 1 by omega] at this
          have := a179118h2_odd (by omega) (by omega) this
          rw [show f - v - 1 + g + v + 1 = f + g by omega] at this
          exact this
        · obtain ⟨e, hv, hP⟩ := a179118h2_ev_sound _ _ ih _ _ _ H
          have := a179118h2_pow2 _ _ (hP g hg) v
          rw [e, show f - v + g + v = f + g by omega] at this
          exact this
      · exact absurd H (by simp)
    · have hx : p = t := Nat.eq_of_beq_eq_true hpt
      subst hx
      have hf : f = 0 := Nat.eq_of_beq_eq_true H
      subst hf
      simpa using hg

theorem a179118h2_one : a179118h2_FV 1 0 := ⟨rfl, fun e he => absurd he (Nat.not_lt_zero _)⟩

theorem a179118h2_main : a179118h2_go 0 194499 (3 ^ 17133) 194498 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a179118_R1.H2 := by
  have H := a179118h2_struct 0 194498 17133 1 (by omega)
    (by simpa using a179118h2_go_sound _ _ _ _ a179118h2_main 0 a179118h2_one)
  have e : (1 * 4 ^ 17133 * 2 ^ 0 + 1) = 2 ^ 34266 + 1 := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.one_mul, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [e] at H
  exact H

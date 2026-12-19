import OMAReductions.R_oeis_a179118_R1

open OMA.S_oeis_a179118

def a179118h3_P (x h y : Nat) : Prop :=
  repeatCollatz h x = y ∧ ∀ e < h, repeatCollatz e x ≠ 1

theorem a179118h3_refl (y : Nat) : a179118h3_P y 0 y :=
  ⟨rfl, fun e he => absurd he (Nat.not_lt_zero _)⟩

theorem a179118h3_step {x h y : Nat} (hx : x ≠ 1) (H : a179118h3_P (collatzStep x) h y) :
    a179118h3_P x (h + 1) y := by
  refine ⟨H.1, fun e he => ?_⟩
  cases e with
  | zero => exact hx
  | succ e => exact H.2 e (by omega)

theorem a179118h3_rc_add : ∀ a b x, repeatCollatz (a + b) x = repeatCollatz b (repeatCollatz a x)
  | 0, b, x => by simp [repeatCollatz]
  | a + 1, b, x => by
    rw [Nat.add_right_comm]
    exact a179118h3_rc_add a b (collatzStep x)

theorem a179118h3_trans {x a y b z : Nat} (h1 : a179118h3_P x a y) (h2 : a179118h3_P y b z) :
    a179118h3_P x (a + b) z := by
  refine ⟨by rw [a179118h3_rc_add, h1.1, h2.1], fun e he => ?_⟩
  by_cases hea : e < a
  · exact h1.2 e hea
  · obtain ⟨e', rfl⟩ : ∃ e', e = a + e' := ⟨e - a, by omega⟩
    rw [a179118h3_rc_add, h1.1]
    exact h2.2 e' (by omega)

theorem a179118h3_back {x H a y : Nat} (hH : a179118h3_P x H 1) (ha : a179118h3_P x a y) :
    a ≤ H ∧ a179118h3_P y (H - a) 1 := by
  have hle : a ≤ H := by
    apply Nat.le_of_not_lt
    intro hlt
    exact ha.2 H hlt hH.1
  refine ⟨hle, ?_, fun e he => ?_⟩
  · rw [← ha.1, ← a179118h3_rc_add, Nat.add_sub_cancel' hle]
    exact hH.1
  · rw [← ha.1, ← a179118h3_rc_add]
    exact hH.2 _ (by omega)

theorem a179118h3_double {w h y : Nat} (H : a179118h3_P w h y) : a179118h3_P (2 * w) (h + 1) y := by
  apply a179118h3_step (by omega)
  have : collatzStep (2 * w) = w := by
    unfold collatzStep
    rw [if_pos (by omega)]
    omega
  rw [this]; exact H

theorem a179118h3_odd {x h y : Nat} (h1 : x % 2 = 1) (h2 : x ≠ 1) (H : a179118h3_P (3 * x + 1) h y) :
    a179118h3_P x (h + 1) y := by
  apply a179118h3_step h2
  have : collatzStep x = 3 * x + 1 := by
    unfold collatzStep
    rw [if_neg (by omega)]
  rw [this]; exact H

theorem a179118h3_pow2 (z f y : Nat) (H : a179118h3_P z f y) : ∀ v, a179118h3_P (z * 2 ^ v) (f + v) y
  | 0 => by simpa using H
  | v + 1 => by
    have e : z * 2 ^ (v + 1) = 2 * (z * 2 ^ v) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    rw [e, ← Nat.add_assoc]
    exact a179118h3_double (a179118h3_pow2 z f y H v)

theorem a179118h3_three {w h y : Nat} (hw : 1 ≤ w) (H : a179118h3_P (3 * w + 1) h y) :
    a179118h3_P (4 * w + 1) (h + 3) y := by
  have H2 := a179118h3_double (a179118h3_double H)
  have e : 2 * (2 * (3 * w + 1)) = 3 * (4 * w + 1) + 1 := by omega
  rw [e] at H2
  exact a179118h3_odd (by omega) (by omega) H2

theorem a179118h3_struct (j h y : Nat) : ∀ k c, 1 ≤ c →
    a179118h3_P (3 ^ k * c * 2 ^ j + 1) h y → a179118h3_P (c * 4 ^ k * 2 ^ j + 1) (h + 3 * k) y
  | 0, c, _, H => by simpa using H
  | k + 1, c, hc, H => by
    have e1 : 3 ^ (k + 1) * c = 3 ^ k * (3 * c) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [e1] at H
    have H' := a179118h3_struct j h y k (3 * c) (by omega) H
    have hw : 1 ≤ c * 4 ^ k * 2 ^ j :=
      Nat.mul_pos (Nat.mul_pos hc (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have e2 : 3 * c * 4 ^ k * 2 ^ j = 3 * (c * 4 ^ k * 2 ^ j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [e2] at H'
    have H3 := a179118h3_three hw H'
    have e3 : 4 * (c * 4 ^ k * 2 ^ j) = c * 4 ^ (k + 1) * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, ← Nat.mul_assoc c 4, Nat.mul_comm c 4,
        Nat.mul_assoc 4 c, Nat.mul_assoc 4 (c * 4 ^ k)]
    rw [e3, show h + 3 * k + 3 = h + 3 * (k + 1) by omega] at H3
    exact H3

theorem a179118h3_struct' (k j : Nat) : a179118h3_P (2 ^ (2 * k + j) + 1) (3 * k) (3 ^ k * 2 ^ j + 1) := by
  have H := a179118h3_struct j 0 (3 ^ k * 1 * 2 ^ j + 1) k 1 (by omega) (a179118h3_refl _)
  rw [Nat.mul_one, Nat.one_mul, Nat.zero_add, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul,
    ← Nat.pow_add] at H
  exact H

noncomputable def a179118h3_ctz (s : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.log2 (Nat.xor s (Nat.sub s 1))) 64 (Nat.beq s 0)

noncomputable def a179118h3_K (k : Nat → Nat → Bool) (p f : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add p 1) false
    (fun q => Nat.casesOn (motive := fun _ => Bool) (Nat.add f 1) false (fun g => k q g))

noncomputable def a179118h3_ev (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false (a179118h3_K k (Nat.shiftRight p v) (Nat.sub f v))
      (Nat.ble v f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0)

noncomputable def a179118h3_od (k : Nat → Nat → Bool) (p f v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (a179118h3_K k (Nat.shiftRight (Nat.add (Nat.mul 3 p) 3) v) (Nat.sub (Nat.sub f v) 1))
      (Nat.ble (Nat.add v 1) f))
    (Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0)

noncomputable def a179118h3_V (k : Nat → Nat → Bool) (p f : Nat) (s : Nat) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add (a179118h3_ctz s) 1) false
    (fun v => Bool.rec (motive := fun _ => Bool) (a179118h3_od k p f v) (a179118h3_ev k p f v)
      (Nat.beq (Nat.mod p 2) 1))

noncomputable def a179118h3_go (t n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih p f =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (a179118h3_V ih p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t)) n

theorem a179118h3_divlem (a P : Nat) (hP : 0 < P) (h : (a + 1) % P = 0) : (a / P + 1) * P = a + 1 := by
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

theorem a179118h3_K_sound (k : Nat → Nat → Bool) (p f : Nat) (H : a179118h3_K k p f = true) :
    k p f = true := H

theorem a179118h3_ev_sound (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : a179118h3_ev k p f v = true) :
    (p >>> v + 1) * 2 ^ v = p + 1 ∧ v ≤ f ∧ P (p >>> v) (f - v) := by
  unfold a179118h3_ev at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mod p (Nat.pow 2 v)) 1) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble v f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (p % 2 ^ v + 1) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (a179118h3_K_sound _ _ _ H)⟩
  rw [Nat.mod_add_mod] at hm
  rw [Nat.shiftRight_eq_div_pow]
  exact a179118h3_divlem _ _ (Nat.pow_pos (by omega)) hm

theorem a179118h3_od_sound (k : Nat → Nat → Bool) (P : Nat → Nat → Prop)
    (hk : ∀ p f, k p f = true → P p f) (p f v : Nat) (H : a179118h3_od k p f v = true) :
    ((3 * p + 3) >>> v + 1) * 2 ^ v = 3 * p + 4 ∧ v + 1 ≤ f ∧ P ((3 * p + 3) >>> v) (f - v - 1) := by
  unfold a179118h3_od at H
  cases h1 : Nat.beq (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod p (Nat.pow 2 v))) 4) (Nat.pow 2 v)) 0 <;>
    rw [h1] at H
  · exact absurd H (by simp)
  cases h2 : Nat.ble (Nat.add v 1) f <;> rw [h2] at H
  · exact absurd H (by simp)
  have hm : (3 * (p % 2 ^ v) + 4) % 2 ^ v = 0 := Nat.eq_of_beq_eq_true h1
  have hv : v + 1 ≤ f := Nat.le_of_ble_eq_true h2
  refine ⟨?_, hv, hk _ _ (a179118h3_K_sound _ _ _ H)⟩
  have hm2 : (3 * p + 3 + 1) % 2 ^ v = 0 := by
    have e : 3 * (p % 2 ^ v) % 2 ^ v = 3 * p % 2 ^ v := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod] at hm
    rw [← hm]
  rw [Nat.shiftRight_eq_div_pow]
  exact a179118h3_divlem _ _ (Nat.pow_pos (by omega)) hm2

theorem a179118h3_go_sound (t : Nat) : ∀ n p f, a179118h3_go t n p f = true →
    a179118h3_P (p + 1) f (t + 1)
  | 0, p, f, H => absurd H (by simp [a179118h3_go])
  | n + 1, p, f, H => by
    have ih := a179118h3_go_sound t n
    change Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (a179118h3_V (a179118h3_go t n) p f
            (Bool.rec (motive := fun _ => Nat)
              (Nat.land (Nat.add (Nat.mul 3 (Nat.land p 18446744073709551615)) 4) 18446744073709551615)
              (Nat.land (Nat.add (Nat.land p 18446744073709551615) 1) 18446744073709551615)
              (Nat.beq (Nat.mod p 2) 1)))
          false (Nat.beq p 0))
        (Nat.beq f 0) (Nat.beq p t) = true at H
    cases hpt : Nat.beq p t <;> rw [hpt] at H
    · cases hp0 : Nat.beq p 0 <;> rw [hp0] at H
      · have hp0' : p ≠ 0 := Nat.ne_of_beq_eq_false hp0
        generalize Bool.rec (motive := fun _ => Nat) _ _ _ = s at H
        unfold a179118h3_V at H
        generalize a179118h3_ctz s = v at H
        change Bool.rec (motive := fun _ => Bool) (a179118h3_od (a179118h3_go t n) p f v)
          (a179118h3_ev (a179118h3_go t n) p f v) (Nat.beq (Nat.mod p 2) 1) = true at H
        cases hpar : Nat.beq (Nat.mod p 2) 1 <;> rw [hpar] at H
        · have hpar' : p % 2 ≠ 1 := Nat.ne_of_beq_eq_false hpar
          obtain ⟨e, hv, hP⟩ := a179118h3_od_sound _ _ ih _ _ _ H
          have := a179118h3_pow2 _ _ _ hP v
          rw [e, show 3 * p + 4 = 3 * (p + 1) + 1 by omega] at this
          have := a179118h3_odd (by omega) (by omega) this
          rw [show f - v - 1 + v + 1 = f by omega] at this
          exact this
        · obtain ⟨e, hv, hP⟩ := a179118h3_ev_sound _ _ ih _ _ _ H
          have := a179118h3_pow2 _ _ _ hP v
          rw [e, show f - v + v = f by omega] at this
          exact this
      · exact absurd H (by simp)
    · have hx : p = t := Nat.eq_of_beq_eq_true hpt
      subst hx
      have hf : f = 0 := Nat.eq_of_beq_eq_true H
      subst hf
      exact a179118h3_refl _

theorem a179118h3_uniq {x h h' : Nat} (H1 : a179118h3_P x h 1) (H2 : a179118h3_P x h' 1) : h = h' := by
  rcases Nat.lt_trichotomy h h' with hlt | heq | hgt
  · exact absurd H1.1 (H2.2 h hlt)
  · exact heq
  · exact absurd H2.1 (H1.2 h' hgt)

theorem a179118h3_cert (n k j f h N : Nat) (hn : 2 * k + j = n) (hh : 3 * k + f = h)
    (hc : a179118h3_go 0 N (3 ^ k * 2 ^ j) f = true) : hasHeight n h := by
  have SX := a179118h3_struct' k j
  rw [hn] at SX
  have PX := a179118h3_trans SX (a179118h3_go_sound _ _ _ _ hc)
  rw [hh] at PX
  exact PX

theorem a179118h3_brk (a ha hb s H : Nat) (hs : s ≤ a) (hs2 : a + 1 ≤ s + 1030)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) (hne : hb ≠ ha + 1)
    (hr : ∀ o < 1031, hasHeight (s + o) (H + o)) : False := by
  have h1 := hr (a - s) (by omega)
  have h2 := hr (a + 1 - s) (by omega)
  rw [show s + (a - s) = a by omega] at h1
  rw [show s + (a + 1 - s) = a + 1 by omega] at h2
  have u1 := a179118h3_uniq hA h1
  have u2 := a179118h3_uniq hB h2
  omega

def a179118h3_G (c : Nat) : Prop :=
  ∀ s, s ≤ c → ∀ H, (∀ o < 1031, hasHeight (s + o) (H + o)) → False

theorem a179118h3_base (a ha hb : Nat) (hle : a ≤ 1029) (hne : hb ≠ ha + 1)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) : a179118h3_G a :=
  fun s hs H hr => a179118h3_brk a ha hb s H hs (by omega) hA hB hne hr

theorem a179118h3_ext (a a' ha hb : Nat) (hgap : a ≤ a' + 1030) (hne : hb ≠ ha + 1)
    (hA : hasHeight a ha) (hB : hasHeight (a + 1) hb) (hG : a179118h3_G a') : a179118h3_G a := by
  intro s hs H hr
  by_cases h : s ≤ a'
  · exact hG s h H hr
  · exact a179118h3_brk a ha hb s H hs (by omega) hA hB hne hr

def a179118h3_c346 : hasHeight 346 2210 :=
  a179118h3_cert 346 173 0 1691 2210 1692 rfl rfl (by decide +kernel)

def a179118h3_c347 : hasHeight 347 2229 :=
  a179118h3_cert 347 173 1 1710 2229 1711 rfl rfl (by decide +kernel)

def a179118h3_c1342 : hasHeight 1342 9614 :=
  a179118h3_cert 1342 671 0 7601 9614 7602 rfl rfl (by decide +kernel)

def a179118h3_c1343 : hasHeight 1343 9827 :=
  a179118h3_cert 1343 671 1 7814 9827 7815 rfl rfl (by decide +kernel)

def a179118h3_c2355 : hasHeight 2355 16937 :=
  a179118h3_cert 2355 1177 1 13406 16937 13407 rfl rfl (by decide +kernel)

def a179118h3_c2356 : hasHeight 2356 16633 :=
  a179118h3_cert 2356 1178 0 13099 16633 13100 rfl rfl (by decide +kernel)

def a179118h3_c3380 : hasHeight 3380 24913 :=
  a179118h3_cert 3380 1690 0 19843 24913 19844 rfl rfl (by decide +kernel)

def a179118h3_c3381 : hasHeight 3381 24216 :=
  a179118h3_cert 3381 1690 1 19146 24216 19147 rfl rfl (by decide +kernel)

def a179118h3_c4410 : hasHeight 4410 32028 :=
  a179118h3_cert 4410 2205 0 25413 32028 25414 rfl rfl (by decide +kernel)

def a179118h3_c4411 : hasHeight 4411 32864 :=
  a179118h3_cert 4411 2205 1 26249 32864 26250 rfl rfl (by decide +kernel)

def a179118h3_c5434 : hasHeight 5434 37555 :=
  a179118h3_cert 5434 2717 0 29404 37555 29405 rfl rfl (by decide +kernel)

def a179118h3_c5435 : hasHeight 5435 38339 :=
  a179118h3_cert 5435 2717 1 30188 38339 30189 rfl rfl (by decide +kernel)

def a179118h3_c6338 : hasHeight 6338 46568 :=
  a179118h3_cert 6338 3169 0 37061 46568 37062 rfl rfl (by decide +kernel)

def a179118h3_c6339 : hasHeight 6339 46600 :=
  a179118h3_cert 6339 3169 1 37093 46600 37094 rfl rfl (by decide +kernel)

def a179118h3_c7314 : hasHeight 7314 51649 :=
  a179118h3_cert 7314 3657 0 40678 51649 40679 rfl rfl (by decide +kernel)

def a179118h3_c7315 : hasHeight 7315 54359 :=
  a179118h3_cert 7315 3657 1 43388 54359 43389 rfl rfl (by decide +kernel)

def a179118h3_c8210 : hasHeight 8210 59377 :=
  a179118h3_cert 8210 4105 0 47062 59377 47063 rfl rfl (by decide +kernel)

def a179118h3_c8211 : hasHeight 8211 59864 :=
  a179118h3_cert 8211 4105 1 47549 59864 47550 rfl rfl (by decide +kernel)

def a179118h3_c9162 : hasHeight 9162 65455 :=
  a179118h3_cert 9162 4581 0 51712 65455 51713 rfl rfl (by decide +kernel)

def a179118h3_c9163 : hasHeight 9163 64802 :=
  a179118h3_cert 9163 4581 1 51059 64802 51060 rfl rfl (by decide +kernel)

def a179118h3_c10148 : hasHeight 10148 72526 :=
  a179118h3_cert 10148 5074 0 57304 72526 57305 rfl rfl (by decide +kernel)

def a179118h3_c10149 : hasHeight 10149 76120 :=
  a179118h3_cert 10149 5074 1 60898 76120 60899 rfl rfl (by decide +kernel)

def a179118h3_c11092 : hasHeight 11092 79193 :=
  a179118h3_cert 11092 5546 0 62555 79193 62556 rfl rfl (by decide +kernel)

def a179118h3_c11093 : hasHeight 11093 81952 :=
  a179118h3_cert 11093 5546 1 65314 81952 65315 rfl rfl (by decide +kernel)

def a179118h3_c11906 : hasHeight 11906 83582 :=
  a179118h3_cert 11906 5953 0 65723 83582 65724 rfl rfl (by decide +kernel)

def a179118h3_c11907 : hasHeight 11907 86256 :=
  a179118h3_cert 11907 5953 1 68397 86256 68398 rfl rfl (by decide +kernel)

def a179118h3_c12858 : hasHeight 12858 92899 :=
  a179118h3_cert 12858 6429 0 73612 92899 73613 rfl rfl (by decide +kernel)

def a179118h3_c12859 : hasHeight 12859 94544 :=
  a179118h3_cert 12859 6429 1 75257 94544 75258 rfl rfl (by decide +kernel)

def a179118h3_c13750 : hasHeight 13750 99806 :=
  a179118h3_cert 13750 6875 0 79181 99806 79182 rfl rfl (by decide +kernel)

def a179118h3_c13751 : hasHeight 13751 101526 :=
  a179118h3_cert 13751 6875 1 80901 101526 80902 rfl rfl (by decide +kernel)

def a179118h3_c14587 : hasHeight 14587 103360 :=
  a179118h3_cert 14587 7293 1 81481 103360 81482 rfl rfl (by decide +kernel)

def a179118h3_c14588 : hasHeight 14588 105284 :=
  a179118h3_cert 14588 7294 0 83402 105284 83403 rfl rfl (by decide +kernel)

def a179118h3_c15552 : hasHeight 15552 114706 :=
  a179118h3_cert 15552 7776 0 91378 114706 91379 rfl rfl (by decide +kernel)

def a179118h3_c15553 : hasHeight 15553 111569 :=
  a179118h3_cert 15553 7776 1 88241 111569 88242 rfl rfl (by decide +kernel)

def a179118h3_c16571 : hasHeight 16571 115725 :=
  a179118h3_cert 16571 8285 1 90870 115725 90871 rfl rfl (by decide +kernel)

def a179118h3_c16572 : hasHeight 16572 121956 :=
  a179118h3_cert 16572 8286 0 97098 121956 97099 rfl rfl (by decide +kernel)

def a179118h3_c17094 : hasHeight 17094 122478 :=
  a179118h3_cert 17094 8547 0 96837 122478 96838 rfl rfl (by decide +kernel)

def a179118h3_c17095 : hasHeight 17095 124821 :=
  a179118h3_cert 17095 8547 1 99180 124821 99181 rfl rfl (by decide +kernel)

def a179118h3_c17694 : hasHeight 17694 125420 :=
  a179118h3_cert 17694 8847 0 98879 125420 98880 rfl rfl (by decide +kernel)

def a179118h3_c17695 : hasHeight 17695 129456 :=
  a179118h3_cert 17695 8847 1 102915 129456 102916 rfl rfl (by decide +kernel)

def a179118h3_c18682 : hasHeight 18682 138601 :=
  a179118h3_cert 18682 9341 0 110578 138601 110579 rfl rfl (by decide +kernel)

def a179118h3_c18683 : hasHeight 18683 133042 :=
  a179118h3_cert 18683 9341 1 105019 133042 105020 rfl rfl (by decide +kernel)

def a179118h3_c19670 : hasHeight 19670 141590 :=
  a179118h3_cert 19670 9835 0 112085 141590 112086 rfl rfl (by decide +kernel)

def a179118h3_c19671 : hasHeight 19671 144075 :=
  a179118h3_cert 19671 9835 1 114570 144075 114571 rfl rfl (by decide +kernel)

def a179118h3_c20690 : hasHeight 20690 148116 :=
  a179118h3_cert 20690 10345 0 117081 148116 117082 rfl rfl (by decide +kernel)

def a179118h3_c20691 : hasHeight 20691 154644 :=
  a179118h3_cert 20691 10345 1 123609 154644 123610 rfl rfl (by decide +kernel)

def a179118h3_c21260 : hasHeight 21260 151912 :=
  a179118h3_cert 21260 10630 0 120022 151912 120023 rfl rfl (by decide +kernel)

def a179118h3_c21261 : hasHeight 21261 155214 :=
  a179118h3_cert 21261 10630 1 123324 155214 123325 rfl rfl (by decide +kernel)

def a179118h3_c22283 : hasHeight 22283 159475 :=
  a179118h3_cert 22283 11141 1 126052 159475 126053 rfl rfl (by decide +kernel)

def a179118h3_c22284 : hasHeight 22284 164576 :=
  a179118h3_cert 22284 11142 0 131150 164576 131151 rfl rfl (by decide +kernel)

def a179118h3_c23276 : hasHeight 23276 169050 :=
  a179118h3_cert 23276 11638 0 134136 169050 134137 rfl rfl (by decide +kernel)

def a179118h3_c23277 : hasHeight 23277 170315 :=
  a179118h3_cert 23277 11638 1 135401 170315 135402 rfl rfl (by decide +kernel)

def a179118h3_c24006 : hasHeight 24006 172060 :=
  a179118h3_cert 24006 12003 0 136051 172060 136052 rfl rfl (by decide +kernel)

def a179118h3_c24007 : hasHeight 24007 174483 :=
  a179118h3_cert 24007 12003 1 138474 174483 138475 rfl rfl (by decide +kernel)

def a179118h3_c24740 : hasHeight 24740 175216 :=
  a179118h3_cert 24740 12370 0 138106 175216 138107 rfl rfl (by decide +kernel)

def a179118h3_c24741 : hasHeight 24741 178306 :=
  a179118h3_cert 24741 12370 1 141196 178306 141197 rfl rfl (by decide +kernel)

def a179118h3_c25510 : hasHeight 25510 183299 :=
  a179118h3_cert 25510 12755 0 145034 183299 145035 rfl rfl (by decide +kernel)

def a179118h3_c25511 : hasHeight 25511 185311 :=
  a179118h3_cert 25511 12755 1 147046 185311 147047 rfl rfl (by decide +kernel)

def a179118h3_c26251 : hasHeight 26251 192878 :=
  a179118h3_cert 26251 13125 1 153503 192878 153504 rfl rfl (by decide +kernel)

def a179118h3_c26252 : hasHeight 26252 188849 :=
  a179118h3_cert 26252 13126 0 149471 188849 149472 rfl rfl (by decide +kernel)

def a179118h3_c27278 : hasHeight 27278 196694 :=
  a179118h3_cert 27278 13639 0 155777 196694 155778 rfl rfl (by decide +kernel)

def a179118h3_c27279 : hasHeight 27279 198900 :=
  a179118h3_cert 27279 13639 1 157983 198900 157984 rfl rfl (by decide +kernel)

def a179118h3_c28150 : hasHeight 28150 199771 :=
  a179118h3_cert 28150 14075 0 157546 199771 157547 rfl rfl (by decide +kernel)

def a179118h3_c28151 : hasHeight 28151 201385 :=
  a179118h3_cert 28151 14075 1 159160 201385 159161 rfl rfl (by decide +kernel)

def a179118h3_c28811 : hasHeight 28811 208598 :=
  a179118h3_cert 28811 14405 1 165383 208598 165384 rfl rfl (by decide +kernel)

def a179118h3_c28812 : hasHeight 28812 202046 :=
  a179118h3_cert 28812 14406 0 158828 202046 158829 rfl rfl (by decide +kernel)

def a179118h3_c29838 : hasHeight 29838 215785 :=
  a179118h3_cert 29838 14919 0 171028 215785 171029 rfl rfl (by decide +kernel)

def a179118h3_c29839 : hasHeight 29839 215897 :=
  a179118h3_cert 29839 14919 1 171140 215897 171141 rfl rfl (by decide +kernel)

def a179118h3_c30690 : hasHeight 30690 216748 :=
  a179118h3_cert 30690 15345 0 170713 216748 170714 rfl rfl (by decide +kernel)

def a179118h3_c30691 : hasHeight 30691 222878 :=
  a179118h3_cert 30691 15345 1 176843 222878 176844 rfl rfl (by decide +kernel)

def a179118h3_c31252 : hasHeight 31252 223439 :=
  a179118h3_cert 31252 15626 0 176561 223439 176562 rfl rfl (by decide +kernel)

def a179118h3_c31253 : hasHeight 31253 232322 :=
  a179118h3_cert 31253 15626 1 185444 232322 185445 rfl rfl (by decide +kernel)

def a179118h3_c32232 : hasHeight 32232 234808 :=
  a179118h3_cert 32232 16116 0 186460 234808 186461 rfl rfl (by decide +kernel)

def a179118h3_c32233 : hasHeight 32233 233302 :=
  a179118h3_cert 32233 16116 1 184954 233302 184955 rfl rfl (by decide +kernel)

def a179118h3_c33236 : hasHeight 33236 237880 :=
  a179118h3_cert 33236 16618 0 188026 237880 188027 rfl rfl (by decide +kernel)

def a179118h3_c33237 : hasHeight 33237 244868 :=
  a179118h3_cert 33237 16618 1 195014 244868 195015 rfl rfl (by decide +kernel)

def a179118h3_c34266 : hasHeight 34266 245897 :=
  a179118h3_cert 34266 17133 0 194498 245897 194499 rfl rfl (by decide +kernel)

def a179118h3_c34267 : hasHeight 34267 250365 :=
  a179118h3_cert 34267 17133 1 198966 250365 198967 rfl rfl (by decide +kernel)

def a179118h3_c34740 : hasHeight 34740 250838 :=
  a179118h3_cert 34740 17370 0 198728 250838 198729 rfl rfl (by decide +kernel)

def a179118h3_c34741 : hasHeight 34741 251374 :=
  a179118h3_cert 34741 17370 1 199264 251374 199265 rfl rfl (by decide +kernel)

def a179118h3_c35516 : hasHeight 35516 256122 :=
  a179118h3_cert 35516 17758 0 202848 256122 202849 rfl rfl (by decide +kernel)

def a179118h3_c35517 : hasHeight 35517 257824 :=
  a179118h3_cert 35517 17758 1 204550 257824 204551 rfl rfl (by decide +kernel)

def a179118h3_c36530 : hasHeight 36530 261970 :=
  a179118h3_cert 36530 18265 0 207175 261970 207176 rfl rfl (by decide +kernel)

def a179118h3_c36531 : hasHeight 36531 269819 :=
  a179118h3_cert 36531 18265 1 215024 269819 215025 rfl rfl (by decide +kernel)

def a179118h3_c37156 : hasHeight 37156 270444 :=
  a179118h3_cert 37156 18578 0 214710 270444 214711 rfl rfl (by decide +kernel)

def a179118h3_c37157 : hasHeight 37157 271815 :=
  a179118h3_cert 37157 18578 1 216081 271815 216082 rfl rfl (by decide +kernel)

def a179118h3_c37942 : hasHeight 37942 274275 :=
  a179118h3_cert 37942 18971 0 217362 274275 217363 rfl rfl (by decide +kernel)

def a179118h3_c37943 : hasHeight 37943 272601 :=
  a179118h3_cert 37943 18971 1 215688 272601 215689 rfl rfl (by decide +kernel)

def a179118h3_c38972 : hasHeight 38972 280780 :=
  a179118h3_cert 38972 19486 0 222322 280780 222323 rfl rfl (by decide +kernel)

def a179118h3_c38973 : hasHeight 38973 284896 :=
  a179118h3_cert 38973 19486 1 226438 284896 226439 rfl rfl (by decide +kernel)

def a179118h3_g346 : a179118h3_G 346 :=
  a179118h3_base 346 2210 2229 (by decide) (by decide) a179118h3_c346 a179118h3_c347

def a179118h3_g1342 : a179118h3_G 1342 :=
  a179118h3_ext 1342 346 9614 9827 (by decide) (by decide) a179118h3_c1342 a179118h3_c1343
    a179118h3_g346

def a179118h3_g2355 : a179118h3_G 2355 :=
  a179118h3_ext 2355 1342 16937 16633 (by decide) (by decide) a179118h3_c2355 a179118h3_c2356
    a179118h3_g1342

def a179118h3_g3380 : a179118h3_G 3380 :=
  a179118h3_ext 3380 2355 24913 24216 (by decide) (by decide) a179118h3_c3380 a179118h3_c3381
    a179118h3_g2355

def a179118h3_g4410 : a179118h3_G 4410 :=
  a179118h3_ext 4410 3380 32028 32864 (by decide) (by decide) a179118h3_c4410 a179118h3_c4411
    a179118h3_g3380

def a179118h3_g5434 : a179118h3_G 5434 :=
  a179118h3_ext 5434 4410 37555 38339 (by decide) (by decide) a179118h3_c5434 a179118h3_c5435
    a179118h3_g4410

def a179118h3_g6338 : a179118h3_G 6338 :=
  a179118h3_ext 6338 5434 46568 46600 (by decide) (by decide) a179118h3_c6338 a179118h3_c6339
    a179118h3_g5434

def a179118h3_g7314 : a179118h3_G 7314 :=
  a179118h3_ext 7314 6338 51649 54359 (by decide) (by decide) a179118h3_c7314 a179118h3_c7315
    a179118h3_g6338

def a179118h3_g8210 : a179118h3_G 8210 :=
  a179118h3_ext 8210 7314 59377 59864 (by decide) (by decide) a179118h3_c8210 a179118h3_c8211
    a179118h3_g7314

def a179118h3_g9162 : a179118h3_G 9162 :=
  a179118h3_ext 9162 8210 65455 64802 (by decide) (by decide) a179118h3_c9162 a179118h3_c9163
    a179118h3_g8210

def a179118h3_g10148 : a179118h3_G 10148 :=
  a179118h3_ext 10148 9162 72526 76120 (by decide) (by decide) a179118h3_c10148 a179118h3_c10149
    a179118h3_g9162

def a179118h3_g11092 : a179118h3_G 11092 :=
  a179118h3_ext 11092 10148 79193 81952 (by decide) (by decide) a179118h3_c11092 a179118h3_c11093
    a179118h3_g10148

def a179118h3_g11906 : a179118h3_G 11906 :=
  a179118h3_ext 11906 11092 83582 86256 (by decide) (by decide) a179118h3_c11906 a179118h3_c11907
    a179118h3_g11092

def a179118h3_g12858 : a179118h3_G 12858 :=
  a179118h3_ext 12858 11906 92899 94544 (by decide) (by decide) a179118h3_c12858 a179118h3_c12859
    a179118h3_g11906

def a179118h3_g13750 : a179118h3_G 13750 :=
  a179118h3_ext 13750 12858 99806 101526 (by decide) (by decide) a179118h3_c13750 a179118h3_c13751
    a179118h3_g12858

def a179118h3_g14587 : a179118h3_G 14587 :=
  a179118h3_ext 14587 13750 103360 105284 (by decide) (by decide) a179118h3_c14587 a179118h3_c14588
    a179118h3_g13750

def a179118h3_g15552 : a179118h3_G 15552 :=
  a179118h3_ext 15552 14587 114706 111569 (by decide) (by decide) a179118h3_c15552 a179118h3_c15553
    a179118h3_g14587

def a179118h3_g16571 : a179118h3_G 16571 :=
  a179118h3_ext 16571 15552 115725 121956 (by decide) (by decide) a179118h3_c16571 a179118h3_c16572
    a179118h3_g15552

def a179118h3_g17094 : a179118h3_G 17094 :=
  a179118h3_ext 17094 16571 122478 124821 (by decide) (by decide) a179118h3_c17094 a179118h3_c17095
    a179118h3_g16571

def a179118h3_g17694 : a179118h3_G 17694 :=
  a179118h3_ext 17694 17094 125420 129456 (by decide) (by decide) a179118h3_c17694 a179118h3_c17695
    a179118h3_g17094

def a179118h3_g18682 : a179118h3_G 18682 :=
  a179118h3_ext 18682 17694 138601 133042 (by decide) (by decide) a179118h3_c18682 a179118h3_c18683
    a179118h3_g17694

def a179118h3_g19670 : a179118h3_G 19670 :=
  a179118h3_ext 19670 18682 141590 144075 (by decide) (by decide) a179118h3_c19670 a179118h3_c19671
    a179118h3_g18682

def a179118h3_g20690 : a179118h3_G 20690 :=
  a179118h3_ext 20690 19670 148116 154644 (by decide) (by decide) a179118h3_c20690 a179118h3_c20691
    a179118h3_g19670

def a179118h3_g21260 : a179118h3_G 21260 :=
  a179118h3_ext 21260 20690 151912 155214 (by decide) (by decide) a179118h3_c21260 a179118h3_c21261
    a179118h3_g20690

def a179118h3_g22283 : a179118h3_G 22283 :=
  a179118h3_ext 22283 21260 159475 164576 (by decide) (by decide) a179118h3_c22283 a179118h3_c22284
    a179118h3_g21260

def a179118h3_g23276 : a179118h3_G 23276 :=
  a179118h3_ext 23276 22283 169050 170315 (by decide) (by decide) a179118h3_c23276 a179118h3_c23277
    a179118h3_g22283

def a179118h3_g24006 : a179118h3_G 24006 :=
  a179118h3_ext 24006 23276 172060 174483 (by decide) (by decide) a179118h3_c24006 a179118h3_c24007
    a179118h3_g23276

def a179118h3_g24740 : a179118h3_G 24740 :=
  a179118h3_ext 24740 24006 175216 178306 (by decide) (by decide) a179118h3_c24740 a179118h3_c24741
    a179118h3_g24006

def a179118h3_g25510 : a179118h3_G 25510 :=
  a179118h3_ext 25510 24740 183299 185311 (by decide) (by decide) a179118h3_c25510 a179118h3_c25511
    a179118h3_g24740

def a179118h3_g26251 : a179118h3_G 26251 :=
  a179118h3_ext 26251 25510 192878 188849 (by decide) (by decide) a179118h3_c26251 a179118h3_c26252
    a179118h3_g25510

def a179118h3_g27278 : a179118h3_G 27278 :=
  a179118h3_ext 27278 26251 196694 198900 (by decide) (by decide) a179118h3_c27278 a179118h3_c27279
    a179118h3_g26251

def a179118h3_g28150 : a179118h3_G 28150 :=
  a179118h3_ext 28150 27278 199771 201385 (by decide) (by decide) a179118h3_c28150 a179118h3_c28151
    a179118h3_g27278

def a179118h3_g28811 : a179118h3_G 28811 :=
  a179118h3_ext 28811 28150 208598 202046 (by decide) (by decide) a179118h3_c28811 a179118h3_c28812
    a179118h3_g28150

def a179118h3_g29838 : a179118h3_G 29838 :=
  a179118h3_ext 29838 28811 215785 215897 (by decide) (by decide) a179118h3_c29838 a179118h3_c29839
    a179118h3_g28811

def a179118h3_g30690 : a179118h3_G 30690 :=
  a179118h3_ext 30690 29838 216748 222878 (by decide) (by decide) a179118h3_c30690 a179118h3_c30691
    a179118h3_g29838

def a179118h3_g31252 : a179118h3_G 31252 :=
  a179118h3_ext 31252 30690 223439 232322 (by decide) (by decide) a179118h3_c31252 a179118h3_c31253
    a179118h3_g30690

def a179118h3_g32232 : a179118h3_G 32232 :=
  a179118h3_ext 32232 31252 234808 233302 (by decide) (by decide) a179118h3_c32232 a179118h3_c32233
    a179118h3_g31252

def a179118h3_g33236 : a179118h3_G 33236 :=
  a179118h3_ext 33236 32232 237880 244868 (by decide) (by decide) a179118h3_c33236 a179118h3_c33237
    a179118h3_g32232

def a179118h3_g34266 : a179118h3_G 34266 :=
  a179118h3_ext 34266 33236 245897 250365 (by decide) (by decide) a179118h3_c34266 a179118h3_c34267
    a179118h3_g33236

def a179118h3_g34740 : a179118h3_G 34740 :=
  a179118h3_ext 34740 34266 250838 251374 (by decide) (by decide) a179118h3_c34740 a179118h3_c34741
    a179118h3_g34266

def a179118h3_g35516 : a179118h3_G 35516 :=
  a179118h3_ext 35516 34740 256122 257824 (by decide) (by decide) a179118h3_c35516 a179118h3_c35517
    a179118h3_g34740

def a179118h3_g36530 : a179118h3_G 36530 :=
  a179118h3_ext 36530 35516 261970 269819 (by decide) (by decide) a179118h3_c36530 a179118h3_c36531
    a179118h3_g35516

def a179118h3_g37156 : a179118h3_G 37156 :=
  a179118h3_ext 37156 36530 270444 271815 (by decide) (by decide) a179118h3_c37156 a179118h3_c37157
    a179118h3_g36530

def a179118h3_g37942 : a179118h3_G 37942 :=
  a179118h3_ext 37942 37156 274275 272601 (by decide) (by decide) a179118h3_c37942 a179118h3_c37943
    a179118h3_g37156

def a179118h3_g38972 : a179118h3_G 38972 :=
  a179118h3_ext 38972 37942 280780 284896 (by decide) (by decide) a179118h3_c38972 a179118h3_c38973
    a179118h3_g37942

theorem OMA.solution : OMA.R_oeis_a179118_R1.H3 := by
  intro s L H hrun
  obtain ⟨_, hle, hr⟩ := hrun
  apply Nat.le_of_not_lt
  intro hgt
  exact a179118h3_g38972 s (by omega) H (fun o ho => hr o (by omega))

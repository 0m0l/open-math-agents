import OMAReductions.R_oeis_a224242_R2
import Mathlib

-- Binary block helpers from the family computation in A224242.R1.
private lemma xor_eq_add_of_dvd_lt {a b m : ℕ} (ha : 2 ^ m ∣ a) (hb : b < 2 ^ m) :
    a ^^^ b = a + b := by
  have h1 : a = 2 ^ m * (a / 2 ^ m) := (Nat.mul_div_cancel' ha).symm
  have h2 : a + b = 2 ^ m * (a / 2 ^ m) + b := by rw [← h1]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < m
  · have ha_bit : a.testBit i = false := by
      rw [h1, Nat.testBit_two_pow_mul]
      simp [hi]
    have hab_bit : (a + b).testBit i = b.testBit i := by
      rw [h2, Nat.testBit_two_pow_mul_add _ hb]
      simp [hi]
    rw [ha_bit, hab_bit]
    simp
  · have hmi : m ≤ i := by omega
    have hb_lt : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hmi)
    have hb_bit : b.testBit i = false := Nat.testBit_lt_two_pow hb_lt
    have hab_bit : (a + b).testBit i = a.testBit i := by
      rw [h2, h1, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul]
      simp [hmi]
    rw [hb_bit, hab_bit]
    simp

private lemma xor_cancel_left_pair (A X Y : ℕ) : (A ^^^ X) ^^^ (A ^^^ Y) = X ^^^ Y := by
  rw [Nat.xor_comm A X, Nat.xor_assoc, ← Nat.xor_assoc A A Y, Nat.xor_self, Nat.zero_xor]


private theorem low_difference {u v t P : ℕ} (hp : ∃ s : ℕ, P = 2^s)
    (ht : t < P) (h : u ^^^ (u+v) = t) : (u % P) ^^^ t = u % P + v := by
  obtain ⟨s,rfl⟩ := hp
  have inv : u ^^^ t = u+v := by
    rw [← h,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have div : (u+v)/2^s = u/2^s := by
    rw [← inv,Nat.xor_div_two_pow,Nat.div_eq_of_lt ht,Nat.xor_zero]
  have md := congrArg (fun w => w % 2^s) inv
  rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt ht] at md
  have h1 := Nat.mod_add_div u (2^s)
  have h2 := Nat.mod_add_div (u+v) (2^s)
  rw [div] at h2
  omega

private theorem flipBlock {a B r : ℕ} (hp : ∃ s : ℕ, B^2 = 2^s)
    (ha : a%2=1) (hr : r < B^2) :
    (B^2*a^2) ^^^ (B^2*(a^2-1)+r) = B^2+r := by
  obtain ⟨s,hs⟩ := hp
  have ha2 : a^2%2 = 1 := by rw [pow_two,Nat.mul_mod,ha]
  have he : B^2*a^2 = B^2*(a^2-1)+B^2 := by rw [← Nat.mul_succ, show Nat.succ (a^2-1)=a^2 by omega]
  have hd : 2^(s+1) ∣ B^2*(a^2-1) := by
    rw [pow_succ,← hs]
    exact mul_dvd_mul_left _ (by omega)
  have lt : B^2 < 2^(s+1) := by rw [hs,pow_succ]; omega
  rw [he,← xor_eq_add_of_dvd_lt hd lt,← xor_eq_add_of_dvd_lt hd (hr.trans lt),
    xor_cancel_left_pair]
  exact xor_eq_add_of_dvd_lt (show 2^s ∣ B^2 by rw [hs]) (by omega)

theorem OMA.solution : OMA.R_oeis_a224242_R2.H2 := by
  rintro B q x a ⟨s,pow⟩ hb hq ha hs hroot eq
  have hp : B^2 = 2^(s*2) := by rw [pow,pow_mul]
  have ha1 : 1 ≤ a := by omega
  have hb0 : 0 < B := by omega
  rw [show (B*q+1)^2=(B*q)^2+(2*B*q+1) by ring] at eq
  constructor
  · intro hx
    have evenB : 2 ∣ B := by
      rw [pow]
      apply dvd_pow (dvd_refl _)
      intro he
      rw [he,pow_zero] at pow
      omega
    have ha2 : a^2%2 = 1 := by rw [pow_two,Nat.mul_mod,ha]
    have bound : a^2 < B := by
      by_contra! h
      have h' : B+1 ≤ a^2 := by omega
      have h3 : 2*a < B := by
        by_contra! h3
        have h4 : B^2 ≤ 3*x := by
          have ht : B*a ≤ x+1 := by omega
          nlinarith [Nat.mul_le_mul_left B h3]
        nlinarith only [hx,Nat.pow_le_pow_left h4 2,Nat.mul_le_mul_left (B^3) (show 9 ≤ B by omega)]
      have h1 := Nat.mul_le_mul_left (B^2) h'
      rcases hroot with e|e <;> nlinarith [Nat.mul_le_mul_left B h3,congrArg (fun z : ℕ => z^2) e]
    have lt : 2*B*a+1 < B^2 := by
      have h : 2*a+2 ≤ B := by nlinarith
      nlinarith [Nat.mul_le_mul_left B h]
    have h := low_difference (P:=B^3) ⟨s*3,by rw [pow,pow_mul]⟩ hx eq
    have md : (B*q)^2 % B^3 = B^2*a^2 := by
      rw [mul_pow,show B^3=B^2*B by ring,Nat.mul_mod_mul_left,← hs,Nat.mod_eq_of_lt bound]
    rw [md] at h
    rcases hroot with e|e
    · have he : x^2=B^2*a^2+(2*B*a+1) := by rw [e]; ring
      rw [he,← xor_eq_add_of_dvd_lt (show 2^(s*2) ∣ B^2*a^2 by rw [← hp]; exact dvd_mul_right _ _)
        (by omega : 2*B*a+1 < 2^(s*2)),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
      have one : 1 ≤ a^2 := by omega
      linarith only [h,lt,Nat.mul_le_mul_left (B^2) one,Nat.zero_le (B*q)]
    · have he : x^2=B^2*(a^2-1)+(B^2+1-2*B*a) := by
        have h1 : a^2-1+1=a^2 := by omega
        have h2 : B^2+1-2*B*a+2*B*a=B^2+1 := by omega
        nlinarith only [h1,h2,congrArg (fun z => B^2*z) h1,congrArg (fun z : ℕ => z^2) e,e]
      have hpos : 2 ≤ 2*B*a := by nlinarith
      rw [he,flipBlock ⟨_,hp⟩ ha (by omega)] at h
      have ax : a=1 := by
        by_contra hn
        have ha' : 4 ≤ a^2 := Nat.pow_le_pow_left (by omega : 2 ≤ a) 2
        linarith only [h,Nat.mul_le_mul_left (B^2) ha',Nat.sub_le (B^2+1) (2*B*a),show 0 < B^2 by positivity, Nat.zero_le (B*q)]
      subst a
      simp only [one_pow,mul_one] at h
      apply Nat.eq_of_mul_eq_mul_left hb0
      simp only [mul_one] at lt
      linarith only [h,show B^2+1-2*B+2*B=B^2+1 by omega]
  · intro b
    have hlt : 2*B*q+1 < B^2 := by linarith only [hb,congrArg (fun z => B*z) b]
    have hd : 2^(s*2) ∣ (B*q)^2 := by rw [← hp,mul_pow]; exact dvd_mul_right _ _
    rw [← xor_eq_add_of_dvd_lt hd (by omega : 2*B*q+1 < 2^(s*2)),
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at eq
    linarith only [hlt,eq,Nat.mul_le_mul_right (B^2) (show 1 ≤ B by omega)]

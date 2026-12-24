import OMAReductions.R_oeis_a224241_R2
import Mathlib

-- Reuse the two-sided cutoff argument from the parallel A224242.R2 work.
private theorem signedRoot (B x r z : ℤ) (hs : ∃ s : ℕ, B = 2^s)
    (hb : 64 ≤ B) (eq : x^2 = 1 + 2*B*r + B^2*z) :
    ∃ a : ℤ, B ∣ r^2 - a^2 ∧ (x = B*a+1 ∨ -x = B*a+1) := by
  obtain ⟨s,h⟩ := hs
  have hs2 : 2 ≤ s := by
    by_contra! hle
    interval_cases s <;> norm_num at h <;> omega
  obtain ⟨D,hD⟩ : ∃ D : ℤ, B = 4*D := by
    refine ⟨2^(s-2),?_⟩
    rw [h,show (4:ℤ)=2^2 by norm_num,← pow_add,show 2+(s-2)=s by omega]
  have ho : x%2 = 1 := by
    by_contra hn
    obtain ⟨a,ha⟩ : ∃ a : ℤ, x = 2*a := ⟨x/2,by omega⟩
    rw [ha,hD] at eq
    ring_nf at eq
    omega
  obtain ⟨w,t,hw,ht⟩ : ∃ w t : ℤ, (x=w ∨ -x=w) ∧ w=4*t+1 := by
    by_cases h4 : x%4 = 1
    · exact ⟨x,x/4,Or.inl rfl,by omega⟩
    · exact ⟨-x,(-x)/4,Or.inr rfl,by omega⟩
  have he : w^2 = 1 + 2*B*r + B^2*z := by rcases hw with e|e <;> rw [← e] <;> nlinarith
  have cp : IsCoprime B (2*t+1) := by
    rw [h]
    exact (show IsCoprime (2:ℤ) (2*t+1) from ⟨-t,1,by ring⟩).pow_left
  have div : B ∣ (w-1)*(2*t+1) := by
    refine ⟨r+2*D*z,?_⟩
    rw [ht,hD] at he ⊢
    linarith
  obtain ⟨a,ha⟩ := cp.dvd_of_dvd_mul_right div
  have wa : w = B*a+1 := by omega
  have ea : 2*a = 2*r + B*(z-a^2) := by
    apply mul_left_cancel₀ (by omega : B ≠ 0)
    rw [wa] at he
    linarith
  have ea' : a = r+2*D*(z-a^2) := by rw [hD] at ea; linarith
  refine ⟨a,⟨-(z-a^2)*(r+D*(z-a^2)),?_⟩,by rwa [← wa]⟩
  linear_combination -(a+r+2*D*(z-a^2))*ea' + (z-a^2)*(r+D*(z-a^2))*hD

private theorem normalizeXorRoot : ∀ B q x : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    (x^2 % (B^2) = (2*B*q+1) % (B^2) ∨ (x^2+2*B*q) % (B^2) = 1) →
    ∃ a : ℕ, a % 2 = 1 ∧ a^2 % B = q^2 % B ∧ (x = B*a+1 ∨ x+1 = B*a) := by
  rintro B q x ⟨s,hs⟩ hb hq hc
  have hm : 1 < B^2 := by nlinarith
  obtain ⟨r,z,hr,he⟩ : ∃ r z : ℤ, r^2=(q:ℤ)^2 ∧
      (x:ℤ)^2 = 1 + 2*B*r + (B:ℤ)^2*z := by
    rcases hc with h|h
    · obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show x^2 ≡ 2*B*q+1 [MOD B^2] from h)
      push_cast at hk
      exact ⟨q,-k,rfl,by linarith⟩
    · have h' : x^2+2*B*q ≡ 1 [MOD B^2] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hm]; exact h
      obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h'
      push_cast at hk
      exact ⟨-(q:ℤ),-k,by ring,by linarith⟩
  obtain ⟨a,hd,ha⟩ := signedRoot B x r z ⟨s,by exact_mod_cast hs⟩ (by omega) he
  rw [hr] at hd
  have eq : a.natAbs^2 ≡ q^2 [MOD B] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    simpa [sq_abs] using hd
  have evenB : 2 ∣ B := by
    rw [hs]
    apply dvd_pow (dvd_refl _)
    intro e
    rw [e,pow_zero] at hs
    omega
  have ho : a.natAbs % 2 = 1 := by
    have hh := eq.of_dvd evenB
    rw [Nat.ModEq,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod q q,hq] at hh
    by_contra hn
    rw [show a.natAbs%2=0 by omega] at hh
    norm_num at hh
  refine ⟨a.natAbs,ho,eq,?_⟩
  have ht : (B*a.natAbs:ℕ) = ((B:ℤ)*a).natAbs := by rw [Int.natAbs_mul]; rfl
  omega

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

private theorem cutoff : ∀ B q x a : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 →
    a % 2 = 1 → a^2 % B = q^2 % B → (x = B*a+1 ∨ x+1 = B*a) →
    (B*q)^2 ^^^ (B*q+1)^2 = x^2 →
    (x^2 < B^3 ↔ 2*(q+1) = B) := by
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

private theorem exclude (B q y s : ℕ) (ps : B=2^s) (hb : 64 ≤ B)
    (hq : q%2=1) (b : 2*(q+1) = B) (hy : (B*q)^2 ^^^ (B*q+2)^2 = y^2) : False := by
  obtain ⟨z,hz⟩ : ∃ z, q=2*z+1 := ⟨q/2,by omega⟩
  let M := 4*B^2*(z^2+z)
  let r := (B-2)^2
  have hp : B^2=2^(s*2) := by rw [ps,pow_mul]
  have hp' : 4*B^2=2^(s*2+2) := by rw [hp,pow_add]; ring
  have hd : 2^(s*2+2) ∣ M := by rw [← hp']; exact dvd_mul_right _ _
  have lt : r < B^2 := by
    unfold r
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  have he : (B*q)^2=M+B^2 := by unfold M; rw [hz]; ring
  have hsq : r+4*B=B^2+4 := by
    have := Nat.sub_add_cancel (show 2 ≤ B by omega)
    unfold r
    nlinarith only [this,congrArg (fun z : ℕ => z^2) this]
  have he' : (B*q+2)^2 = M+(2*B^2+r) := by
    linarith only [he,hsq,congrArg (fun z => B*z) b]
  rw [he,he',← xor_eq_add_of_dvd_lt hd (by omega : B^2 < 2^(s*2+2)),
    ← xor_eq_add_of_dvd_lt hd (by omega : 2*B^2+r < 2^(s*2+2)),xor_cancel_left_pair] at hy
  have twice : 2^(s*2+1) = 2*B^2 := by rw [pow_succ',← hp]
  have half : 2^(s*2+1) ∣ 2*B^2 := by rw [pow_succ',← hp]
  rw [← xor_eq_add_of_dvd_lt half (by rw [pow_succ']; omega : r < 2^(s*2+1)),
    Nat.xor_comm (B^2),Nat.xor_assoc,Nat.xor_comm r,
    xor_eq_add_of_dvd_lt (show 2^(s*2) ∣ B^2 by rw [hp]) (by omega),
    xor_eq_add_of_dvd_lt half (by omega : B^2+r < 2^(s*2+1))] at hy
  rcases le_or_gt (2*B) y with h|h
  · linarith only [hsq,hy,hb,Nat.pow_le_pow_left h 2]
  · have hl := Nat.sub_add_cancel (show 1 ≤ 2*B by omega)
    linarith only [hsq,hy,hl,Nat.pow_le_pow_left (show y ≤ 2*B-1 by omega) 2,
      congrArg (fun t : ℕ => t^2) hl]

theorem OMA.solution : OMA.R_oeis_a224241_R2.H1 := by
  rintro B q x y ⟨s,hs⟩ hb hq hx hy
  have pow : B^2=2^(s*2) := by rw [hs,pow_mul]
  have hmod : x^2 % (B^2) = (2*B*q+1) % (B^2) := by
    rw [← hx,pow,Nat.xor_mod_two_pow,← pow]
    rw [mul_pow,Nat.mul_mod_right,Nat.zero_xor,show (B*q+1)^2=2*B*q+1+B^2*q^2 by ring,
      Nat.add_mul_mod_self_left]
  obtain ⟨a,ha,hs',hh⟩ := normalizeXorRoot B q x ⟨s,hs⟩ hb hq (.inl hmod)
  by_contra! h
  exact exclude B q y s hs hb hq ((cutoff B q x a ⟨s,hs⟩ hb hq ha hs' hh hx).mp h) hy

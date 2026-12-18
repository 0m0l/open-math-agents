import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

/-! A376338: one small factor and a square test for exponent four.
Credit: @HelpfulEngineer. Source: https://oeis.org/A376338
The totient comparison is from the R4 parent; the large factor and
squarefree arguments are reused from our PR #275420, building on
@theopavlove #2257300 and @samuelmichelich #1600040.
The three-factor observation also appears in @para1lel #2441438.
We eliminate the two larger primes via their sum and difference.
The quartic and higher-exponent obstructions remain open.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3
open OMA.S_oeis_a376338 Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%8 = 7 → IsTerm (p^4) →
    6144 ∣ p+1 ∧ (p % 5 = 2 ∨ p % 5 = 4) ∧
    ∃ x b c : ℕ, x.Prime ∧ p < x ∧ x < 3*p ∧ 8*x < (x-p)^2 ∧
      x ∣ p^4+1 ∧ x-1 ∣ p^3*(p-1)-2 ∧
      2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) ∧
      x*b^2 = x*c^2 + 2*(p^4+1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%8 = 7 →
    ¬ (6144 ∣ p+1 ∧ (p % 5 = 2 ∨ p % 5 = 4) ∧
    ∃ x b c : ℕ, x.Prime ∧ p < x ∧ x < 3*p ∧ 8*x < (x-p)^2 ∧
      x ∣ p^4+1 ∧ x-1 ∣ p^3*(p-1)-2 ∧
      2*x*(x-1)*b + (p^4+1) = x*(p^3+1+2*x) ∧
      x*b^2 = x*c^2 + 2*(p^4+1))

def H3 : Prop :=
  ∀ p a : ℕ, p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]
    by_cases hdiv : q ∣ r
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        have : a = 0 := by omega
        simp [this] at hz
      have hlt : a < q * a := by nlinarith [hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q a)]
      exact (Nat.mul_le_mul_left q (ih a hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hdiv), Nat.totient_prime hq]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)



theorem large_factor {p P m q : ℕ} (hp : 7 ≤ p) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2)
    (hq : q.Prime) (hd : q ∣ m) : p < q := by
  obtain ⟨r,rfl⟩ := hd
  have le := totient_mul_prime_le hq r
  have hq1 : q-1+1 = q := by have := hq.two_le; omega
  have hp1 : p-1+1 = p := by omega
  have hr : 2*r ≤ P+3 := by
    nlinarith only [le,hm,ht,congrArg (fun x => x*r) hq1,congrArg (fun x => P*x) hp1]
  have hge : p ≤ q := by
    by_contra! h
    nlinarith only [hm,hb,Nat.mul_le_mul_left q hr, Nat.mul_le_mul_right (P+3) (show q+1 ≤ p from h), Nat.mul_le_mul_left p hp]
  by_contra! h
  have he : p = q := by omega
  subst q
  have div : p ∣ p*P+1 := hm ▸ (dvd_mul_of_dvd_right (dvd_mul_right p r) 2)
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_mul_right p P)).mp div)
  omega

theorem square_free {p P m : ℕ} (hp : p%8 = 7) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pr hd
  have hq := pr
  have div : q ∣ m := (dvd_mul_right q q).trans hd
  have big := large_factor (by omega : 7 ≤ p) hb hm ht hq div
  have hφ : q ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
    exact dvd_mul_right _ _
  have hsub : p-1+1 = p := by omega
  have ident : 2*m*(p-1) = 2*m.totient*p + (3*p-1) := by
    nlinarith only [congrArg (fun x => x*(p-1)) hm,congrArg (fun x => x*p) ht,
      hsub,show 3*p-1+1=3*p by omega]
  have dq : q ∣ 3*p-1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hφ 2) p)).mp
    rw [← ident]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 2) _
  have co : Nat.Coprime 4 q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega)).symm
  have := Nat.le_of_dvd (by omega : 0 < 3*p-1)
    (co.mul_dvd_of_dvd_of_dvd (by omega) dq)
  omega


theorem count_three (p m : ℕ) (hp : 7 ≤ p) (hm : 2*m=p^4+1)
    (hs : Squarefree m) (ht : p^3*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) : m.primeFactors.card = 3 := by
  have prod := Nat.prod_primeFactors_of_squarefree hs
  have ph := Nat.totient_eq_div_primeFactors_mul m
  rw [prod, Nat.div_self (by omega : 0 < m), one_mul] at ph
  have bound : p^m.primeFactors.card ≤ m := by
    calc
      _ = ∏ _q ∈ m.primeFactors, p := by rw [prod_const]
      _ ≤ ∏ q ∈ m.primeFactors, q := prod_le_prod' fun q h => (large q h).le
      _ = m := prod
  have lt : m.primeFactors.card < 4 := by
    by_contra! h
    have := (Nat.pow_le_pow_right (by omega : 0 < p) h).trans bound
    have := Nat.pow_le_pow_left hp 4
    omega
  have rel : 2*m = 2*m.totient+p^3+3 := by
    nlinarith only [ht,hm,congrArg (fun v : ℕ => p^3*v) (show p-1+1=p by omega)]
  have cube : 7*p^2 ≤ p^3 := by nlinarith only [Nat.mul_le_mul_right (p^2) hp]
  have sq : 49 ≤ p^2 := Nat.pow_le_pow_left hp 2
  by_contra ne
  rcases (show m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 by omega) with h|h|h
  · rw [Finset.card_eq_zero.mp h,prod_empty] at prod
    omega
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    rw [hx,prod_singleton] at prod ph
    omega
  · obtain ⟨x,y,ne,hxy⟩ := Finset.card_eq_two.mp h
    have hx := large x (by simp [hxy])
    have hy := large y (by simp [hxy])
    rw [hxy, prod_insert (by simp [ne]),prod_singleton] at prod ph
    have sum : p^3+5 = 2*(x+y) := by
      nlinarith only [rel,prod,ph,congrArg (fun v : ℕ => v*(y-1)) (show x-1+1=x by omega),
        congrArg (fun v : ℕ => x*v) (show y-1+1=y by omega),show y-1+1=y by omega]
    have low : (p+1)*(x+y) ≤ x*y+(p+1)^2 := by
      have h := Nat.mul_le_mul_right (y-(p+1)) (show p+1 ≤ x by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at h
      have h1 := Nat.mul_le_mul_left (p+1) (show p+1 ≤ y by omega)
      have h2 := Nat.mul_le_mul_left x (show p+1 ≤ y by omega)
      rw [Nat.mul_add, pow_two, mul_comm (p+1) x]
      omega
    nlinarith only [prod,hm,sum,cube,sq,hp,low,congrArg (fun v : ℕ => p*v) sum]

theorem residues (p x y z : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (hm : 2*x*y*z=p^4+1) (hs : 2*(x*y+x*z+y*z)=p^3+1+2*(x+y+z)) :
    p%3=2 ∧ (p%5=2 ∨ p%5=4) := by
  have rule : ∀ a b c d : ZMod 3, 2*b*c*d=a^4+1 →
      2*(b*c+b*d+c*d)=a^3+1+2*(b+c+d) → a=2 := by decide +kernel
  have five : ∀ a b c d : ZMod 5, 2*b*c*d=a^4+1 →
      2*(b*c+b*d+c*d)=a^3+1+2*(b+c+d) → a=0 ∨ a=2 ∨ a=4 := by decide +kernel
  have a := rule p x y z (by simpa using congrArg (Nat.cast : ℕ → ZMod 3) hm) (by simpa using congrArg (Nat.cast : ℕ → ZMod 3) hs)
  have b := five p x y z (by simpa using congrArg (Nat.cast : ℕ → ZMod 5) hm) (by simpa using congrArg (Nat.cast : ℕ → ZMod 5) hs)
  have h5 : ¬ 5 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 5 hd with e|e <;> omega
  constructor
  · exact congrArg ZMod.val a
  · rcases b with e|e|e
    · exact False.elim (h5 ((ZMod.natCast_eq_zero_iff p 5).mp e))
    · left; exact congrArg ZMod.val e
    · right; exact congrArg ZMod.val e

theorem gap (p x y z : ℕ) (hx : p+2 ≤ x) (hy : x ≤ y) (hz : x ≤ z)
    (hp : 7 ≤ p) (hm : 2*x*y*z=p^4+1)
    (hs : 2*(x*y+x*z+y*z)=p^3+1+2*(x+y+z)) :
    x < 3*p ∧ 8*x < (x-p)^2 := by
  constructor
  · have l : p^3+1 ≤ 6*y*z := by
      nlinarith only [hs,Nat.mul_le_mul_right y hz,Nat.mul_le_mul_right z hy,
        Nat.zero_le (x+y+z)]
    by_contra! h
    nlinarith only [hm,Nat.mul_le_mul h l,hp]
  · have eq : (x-p)*p^3 + 2*x^2+x = 2*x*(x-1)*(y+z)+1 := by
      nlinarith only [hm,congrArg (fun v : ℕ => x*v) hs,
        congrArg (fun v : ℕ => v*p^3) (show x-p+p=x by omega),
        congrArg (fun v : ℕ => 2*x*v*(y+z)) (show x-1+1=x by omega)]
    have low : 2*p*x*(y+z) ≤ (x-p)*p^3 := by
      nlinarith only [eq,Nat.mul_le_mul_left (2*x*(y+z)) (show p+1 ≤ x-1 by omega),
        Nat.mul_le_mul_left (2*x) (show x+1 ≤ y+z by omega),Nat.zero_le x]
    have sq : 4*y*z ≤ (y+z)^2 := by
      rcases le_total y z with h|h
      · nlinarith [Nat.mul_le_mul_left (z-y) h, Nat.sub_add_cancel h,
          congrArg (fun v => v*y) (Nat.sub_add_cancel h),congrArg (fun v => v*z) (Nat.sub_add_cancel h)]
      · nlinarith [Nat.mul_le_mul_left (y-z) h, Nat.sub_add_cancel h,
          congrArg (fun v => v*y) (Nat.sub_add_cancel h),congrArg (fun v => v*z) (Nat.sub_add_cancel h)]
    suffices 8*x*p^6 < (x-p)^2*p^6 from Nat.lt_of_mul_lt_mul_right this
    nlinarith only [Nat.pow_le_pow_left low 2, Nat.mul_le_mul_left (4*p^2*x^2) sq,
      congrArg (fun v : ℕ => 8*p^2*x*v) hm, show 0 < p^2*x by have h : 0 < x := (by omega); positivity]


theorem eight (p q : ℕ) (hq : q.Prime) (hbig : 2 < q) (hd : q ∣ p^4+1) :
    8 ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have h4 : (p : ZMod q)^4 = -1 := eq_neg_of_add_eq_zero_left h0
  have h8 : (p : ZMod q)^8 = 1 := by
    rw [show (8 : ℕ) = 4*2 by decide, pow_mul, h4]
    ring
  have hn : (p : ZMod q) ≠ 0 := by
    intro e
    simp [e] at h8
  have bad : ¬ orderOf (p : ZMod q) ∣ 4 := by
    intro h
    have he := orderOf_dvd_iff_pow_eq_one.mp h
    rw [he] at h0
    have e : ((2 : ℕ) : ZMod q) = 0 := by simpa only [Nat.cast_ofNat,one_add_one_eq_two] using h0
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    omega
  have d := orderOf_dvd_of_pow_eq_one h8
  have ord : orderOf (p : ZMod q) = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) d
    generalize orderOf (p : ZMod q) = k at *
    interval_cases k <;> norm_num at *
  rw [← ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

theorem lift_base (p x y z : ℕ) (hp : p%8=7) (h3 : p%3=2)
    (hx : 8 ∣ x-1) (hy : 8 ∣ y-1) (hz : 8 ∣ z-1)
    (hm : 2*x*y*z=p^4+1) (ht : p^3*(p-1)=2*((x-1)*((y-1)*(z-1)))+2) :
    6144 ∣ p+1 := by
  have pos : 0 < x*y*z := by nlinarith only [hm,Nat.zero_le (p^4)]
  have xp := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos)
  have yp := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have zp := Nat.pos_of_mul_pos_left pos
  have hi : 16 ∣ x-1 ∨ 16 ∣ y-1 ∨ 16 ∣ z-1 := by
    by_contra! h
    have u : x ≡ 9 [MOD 16] := by show x%16=9%16; omega
    have v : y ≡ 9 [MOD 16] := by show y%16=9%16; omega
    have w : z ≡ 9 [MOD 16] := by show z%16=9%16; omega
    have odd : x*y*z%16=9 := (u.mul v).mul w
    have test : ∀ i : Fin 32, i.val % 8 = 7 → i.val^4%32 = 1 := by decide
    have sq : p^4%32 = 1 := by
      rw [Nat.pow_mod]
      exact test ⟨p%32, Nat.mod_lt _ (by decide)⟩ (by
        change p%32%8=7
        rwa [Nat.mod_mod_of_dvd p (by decide : 8 ∣ 32)])
    rw [mul_assoc 2 x y, mul_assoc 2 (x*y) z] at hm
    omega
  have dv : 2048 ∣ p^3*(p-1)-2 := by
    rw [ht,Nat.add_sub_cancel]
    rcases hi with e|e|e
    · exact Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul e (Nat.mul_dvd_mul hy hz))
    · exact Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul hx (Nat.mul_dvd_mul e hz))
    · exact Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul hx (Nat.mul_dvd_mul hy e))
  have test : ∀ i : Fin 2048, i.val%8=7 → i.val^3*(i.val-1)%2048=2 →
      i.val=2047 := by decide +kernel
  have hlow : 2 ≤ p^3*(p-1) := by omega
  have hmod : p^3*(p-1)%2048=2 := by omega
  have rem : p%2048=2047 := by
    apply test ⟨p%2048, Nat.mod_lt _ (by decide)⟩
    · change p%2048%8=7
      rwa [Nat.mod_mod_of_dvd p (by decide : 8 ∣ 2048)]
    · change (p%2048)^3*(p%2048-1)%2048=2
      have he : (p-1)%2048 = p%2048-1 := by omega
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (show p%2048-1<2048 by omega), ← he, ← Nat.pow_mod, ← Nat.mul_mod]
      exact hmod
  omega

theorem quartic : H1 := by
  intro p hp h8 term
  have h7 : 7 ≤ p := by omega
  have h4 : p^4%4=1 := by rw [Nat.pow_mod,show p%4=3 by omega]
  let m := (p^4+1)/2
  have hm : 2*m=p^4+1 := by unfold m; omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have ht : p^3*(p-1)=2*m.totient+2 := by
    have h := term.2
    rw [Nat.totient_prime_pow hp (by decide : 0 < 4), ← hm, Nat.totient_two_mul_of_odd ho] at h
    have hx : ((p^3*(p-1) : ℕ) : ℚ) = 2*(m.totient : ℚ)+2 := by
      norm_num at h ⊢
      linarith
    exact_mod_cast hx
  have hb : p^2 ≤ p^3 := Nat.pow_le_pow_right hp.one_le (by decide)
  have hm' : 2*m=p*p^3+1 := by rw [hm,pow_succ' p 3]
  have sf := square_free h8 hb hm' ht
  have big : ∀ q ∈ m.primeFactors, p < q := fun q h =>
    large_factor h7 hb hm' ht (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  have card := count_three p m h7 hm sf ht big
  have nonempty := Finset.card_pos.mp (show 0 < m.primeFactors.card by omega)
  let x := m.primeFactors.min' nonempty
  have mem : x ∈ m.primeFactors := min'_mem _ _
  have hx := big x mem
  have pr := Nat.prime_of_mem_primeFactors mem
  have hx2 : p+2 ≤ x := by
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    omega
  obtain ⟨y,z,ne,he⟩ := Finset.card_eq_two.mp
    (show (m.primeFactors.erase x).card = 2 by rw [card_erase_of_mem mem,card])
  have hy : x ≤ y := min'_le _ _ (mem_of_mem_erase (a := x) (by rw [he]; simp))
  have hz : x ≤ z := min'_le _ _ (mem_of_mem_erase (a := x) (by rw [he]; simp))
  have prod := Nat.prod_primeFactors_of_squarefree sf
  have ph := Nat.totient_eq_div_primeFactors_mul m
  rw [prod,Nat.div_self (by omega : 0 < m), one_mul] at ph
  rw [← mul_prod_erase _ _ mem, he, prod_insert (by simp [ne]), prod_singleton] at prod ph
  have hprod : 2*x*y*z=p^4+1 := by nlinarith only [prod,hm]
  have sym : 2*(x*y+x*z+y*z)=p^3+1+2*(x+y+z) := by
    have hx1 : x=x-1+1 := by omega
    have hy1 : y=y-1+1 := by omega
    have hz1 : z=z-1+1 := by omega
    have hsub : p-1+1=p := by omega
    have rel : 2*m = 2*m.totient+p^3+3 := by
      nlinarith only [ht,hm,congrArg (fun v : ℕ => p^3*v) hsub]
    rw [ph, ← prod] at rel
    generalize x-1 = X, y-1 = Y, z-1 = Z at hx1 hy1 hz1 rel
    rw [hx1,hy1,hz1] at rel ⊢
    nlinarith only [rel]
  obtain ⟨r3,r5⟩ := residues p x y z hp h7 hprod sym
  obtain ⟨up,lo⟩ := gap p x y z hx2 hy hz h7 hprod sym
  have oct (q : ℕ) (hq : q ∈ m.primeFactors) : 8 ∣ q-1 := by
    apply eight p q (Nat.prime_of_mem_primeFactors hq) (by have := big q hq; omega)
    rw [← hm]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
  have ey := oct y (mem_of_mem_erase (a := x) (by rw [he]; simp))
  have ez := oct z (mem_of_mem_erase (a := x) (by rw [he]; simp))
  have base := lift_base p x y z h8 r3 (oct x mem) ey ez hprod (by rw [ht,ph])
  refine ⟨base,r5,x,y+z,y-z+(z-y),pr,hx,up,lo,?_,?_,?_,?_⟩
  · rw [← hm]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors mem) _
  · rw [ht, Nat.add_sub_cancel]
    have h := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem)
    rw [Nat.totient_prime pr] at h
    exact dvd_mul_of_dvd_right h _
  · nlinarith only [hprod,congrArg (fun v : ℕ => x*v) sym,
      congrArg (fun v : ℕ => 2*x*v*(y+z)) (show x-1+1=x by omega)]
  · have id : (y+z)^2 = (y-z+(z-y))^2 + 4*y*z := by
      rcases le_total y z with h|h
      · rw [Nat.sub_eq_zero_of_le h,zero_add]
        have e : z = y+(z-y) := by omega
        generalize z-y = t at e ⊢
        rw [e]; ring
      · rw [Nat.sub_eq_zero_of_le h,add_zero]
        have e : y = z+(y-z) := by omega
        generalize y-z = t at e ⊢
        rw [e]; ring
    nlinarith only [hprod,congrArg (fun v : ℕ => x*v) id]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H2 := by
  intro h1 h2 h3 p a hp h8 ha he ht
  by_cases eq : a = 4
  · subst a
    exact h2 p hp h8 (h1 p hp h8 ht)
  · exact h3 p a hp h8 (by have := Nat.even_iff.mp he; omega) he ht

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3

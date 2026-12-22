import OMAReductions.R_mo_461569_R1_H3_R1_H2_R1
import Mathlib
open scoped NumberTheorySymbols
namespace DecimalGap

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]
private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]
private def avoid (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.any fun p => hit (10^a+4*10^b+4) p

private theorem avoid_false {x a b L : ℕ} (e : x^2 = 10^a+4*10^b+4)
    {ps : List ℕ} (hs : ∀ p ∈ ps, p%2 = 1 ∧ 10^L%p = 1%p) :
    avoid ps (a%L) (b%L) = false := by
  by_contra h
  have h : avoid ps (a%L) (b%L) = true := by cases he : avoid ps (a%L) (b%L) <;> simp_all
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp h
  obtain ⟨ho,hh⟩ := hs p hp
  have per (n : ℕ) : 10^n ≡ 10^(n%L) [MOD p] := by
    have H : 10^L ≡ 1 [MOD p] := hh
    have t := (H.pow (n/L)).mul_left (10^(n%L))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
  have t := ((per a).add ((per b).mul_left 4)).add (Nat.ModEq.refl 4)
  rw [← e] at t
  have j := hit_ok ht ho
  have j' : J(↑(x^2 : ℕ) | p) = -1 := by
    rw [← j]; apply jacobiSym.mod_left'
    unfold Nat.ModEq at t
    rw [← Int.natCast_mod, ← Int.natCast_mod, t]
  rw [Nat.cast_pow, jacobiSym.pow_left] at j'
  nlinarith [sq_nonneg J(↑x | p)]

private def ps := [11,17,73,101,137,353,449,1409]

private theorem table : ∀ i j : Fin 32, avoid ps i.val j.val = false →
    i.val%2=0 ∧ (j.val%2=1 → i.val%8=2*j.val%8) := by decide +kernel

private theorem residue {x a b : ℕ} (e : x^2 = 10^a+4*10^b+4) :
    a%2=0 ∧ (b%2=1 → a%8=2*b%8) := by
  have t := table ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
    (avoid_false e (by decide +kernel))
  simp only at t
  omega

private lemma prime8 {p y : ℕ} (hp : Nat.Prime p) (hy : 2 ∣ y) (hd : p ∣ y^4+1) :
    p%8=1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ y^4 := dvd_pow hy (by decide)
    omega
  have hy4 : (y : ZMod p)^4 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at this
    exact this
  have ne : (-1:ZMod p) ≠ 1 := by
    intro he
    have h : ((2:ℕ):ZMod p) = 0 := by
      rw [show (2:ℕ)=1+1 by decide,Nat.cast_add,Nat.cast_one,← he]
      have h := congrArg (fun z : ZMod p => z + 1) he
      simp only [neg_add_cancel] at h
      rw [he]; exact h.symm
    exact ho ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hz : (y : ZMod p) ≠ 0 := by
    intro h; rw [h,zero_pow (by decide : 4 ≠ 0)] at hy4
    exact (by simp : (0 : ZMod p) ≠ -1) hy4
  have h8 : (y:ZMod p)^8 = 1 := by rw [show 8=4*2 by decide,pow_mul,hy4,neg_one_sq]
  have ord : orderOf (y:ZMod p) = 8 :=
    orderOf_eq_prime_pow (p:=2) (n:=2) (by change (y:ZMod p)^4 ≠ 1; rwa [hy4]) h8
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hz)
  rw [ord] at hdiv
  have := hp.one_lt
  omega

private theorem all8 {y : ℕ} (hy : 2 ∣ y) (d : ℕ) (hd : d ∣ y^4+1) : d%8=1 := by
  induction d using Nat.recOnMul with
  | zero => simp at hd
  | one => decide
  | prime p hp => exact prime8 hp hy hd
  | mul a b ha hb =>
    rw [Nat.mul_mod,ha ((dvd_mul_right a b).trans hd),hb ((dvd_mul_left b a).trans hd)]
private theorem factor5 {x a b n : ℕ} (hx : 375501 < x) (h5 : 5 ∣ x+2)
    (e : x^2 = 10^a+4*10^b+4) (ha : n ≤ a) (hb : n ≤ b) : 5^n ∣ x+2 := by
  have hn : ¬5 ∣ x-2 := by omega
  apply ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn).pow_left n |>.dvd_of_dvd_mul_left
  rw [show (x-2)*(x+2) = 10^a + 4*10^b by
    zify [show 2 ≤ x by omega] at e ⊢
    linear_combination e]
  have h := pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) n
  exact dvd_add (h.trans (pow_dvd_pow _ ha))
    (dvd_mul_of_dvd_right (h.trans (pow_dvd_pow _ hb)) _)

private lemma fast (m : ℕ) (hm : 5 ≤ m) : 2*4^m+6 ≤ 5^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ,pow_succ]; omega

private theorem leading {x m n L D : ℕ} (hx : 375501 < x)
    (hn : n ≤ m*2) (hL : 10^m ≤ L) (hL' : L ≤ 2*10^m)
    (hD' : D ≤ 4) (e : x^2 = L^2 + D*10^n + 4)
    (hd : 5^n ∣ x+2) (h2 : 2 ∣ x+2) (h5 : 5^m ∣ L) : False := by
  have hm2 := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  rw [pow_mul] at hm2
  have he : x^2 ≤ 8*(10^m)^2+4 := by
    have := Nat.pow_le_pow_left hL' 2
    nlinarith [Nat.mul_le_mul_right (10^n) hD']
  have hm : 5 ≤ m := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 4 by omega)
    nlinarith [Nat.pow_le_pow_left hsmall 2]
  have ht := Nat.pow_le_pow_right (by decide : 0 < 10) hm
  have hl : L < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have big : m ≤ n := by
    by_contra! h
    have hgap := Nat.pow_le_pow_right (by decide : 0 < 10) (show n+1 ≤ m by omega)
    rw [pow_succ] at hgap
    nlinarith [Nat.mul_le_mul_right (10^n) hD',Nat.pow_le_pow_left (show L+1 ≤ x by omega) 2]
  have hx2 : x+2 ≤ 4*10^m := by nlinarith
  have h5n : 5^n ≤ 2*10^m := by
    have h := ((by decide : Nat.Coprime 2 5).pow_right n).mul_dvd_of_dvd_of_dvd h2 hd
    have := Nat.le_of_dvd (by omega : 0 < x+2) h
    omega
  have ht2 : n < m*2 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) h
    rw [pow_mul] at hpow
    have h10 : (10:ℕ)^m = 2^m*5^m := by rw [← mul_pow]; rfl
    have hcmp := Nat.pow_le_pow_left (by decide : 2 ≤ 4) m
    have hx5 := Nat.mul_lt_mul_of_pos_right (show 2*2^m < 5^m by have := fast m hm; omega) (by positivity : 0 < (5:ℕ)^m)
    linarith only [hx5,h5n,hpow,h10]
  have h4n := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ m*2 by omega)
  rw [pow_succ,pow_mul'] at h4n
  have bound : 10^n ≤ 4^m*10^m := by
    have h := Nat.mul_le_mul h4n h5n
    rw [show (10:ℕ)^n = 2^n*5^n by rw [← mul_pow]; rfl]
    change 2^n*2*5^n ≤ 4^m*(2*10^m) at h
    nlinarith
  have sep : 5^m ≤ x+2-L := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub ((pow_dvd_pow 5 big).trans hd) h5)
  have lower : L+2*4^m+4 ≤ x := by have := fast m hm; omega
  nlinarith [Nat.pow_le_pow_left lower 2,Nat.mul_le_mul_right (10^n) hD',
    Nat.mul_le_mul_right (4^m) hL]
private theorem split8 {y n s w : ℕ} (hy : 2 ∣ y) (e : s*w = 2^n*(y^4+1))
    (ho : s%2 = 1) : s%8=1 ∧ w%8=2^n%8 := by
  have hc : Nat.Coprime s (2^n) :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ s)).symm.pow_right n
  have hw : 2^n ∣ w := hc.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_right _ _)
  have hs : s ∣ y^4+1 := hc.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _)
  obtain ⟨z,rfl⟩ := hw
  have hz : z ∣ y^4+1 := by
    rw [mul_left_comm] at e
    exact ⟨s,by rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left (by positivity) e).symm⟩
  exact ⟨all8 hy s hs,by rw [Nat.mul_mod,all8 hy z hz,mul_one,Nat.mod_mod]⟩

private theorem clash {y m s w : ℕ} (hy : 2 ∣ y) (hm : 3 ≤ m) (hodd : m%2=1)
    (e : s*w = 2^(m-2)*(y^4+1))
    (h : w+1 = 5^m*s + 2*(2^(m-2)*5^m)) : False := by
  have h5 : 5^m%8=5 := by
    conv_lhs => arg 1; arg 2; rw [← Nat.mod_add_div m 2]
    rw [hodd,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (5^2)]
    norm_num
  have h2 : 2^(m-2)%8=0 ∨ 2^(m-2)%8=2 := by
    by_cases h3 : m=3
    · subst m; decide
    left
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 3 ≤ m-2 by omega))
  have par : s%2=1 ∨ w%2=1 := by
    have hc := congrArg (· % 8) h
    rw [Nat.add_mod (5^m*s), Nat.mul_mod (5^m), Nat.mul_mod 2, Nat.mul_mod (2^(m-2)),h5] at hc
    rcases h2 with t|t <;> rw [t] at hc <;> omega
  have p := congrArg (· % 8) h
  rw [Nat.add_mod (5^m*s), Nat.mul_mod (5^m), Nat.mul_mod 2, Nat.mul_mod (2^(m-2)),h5] at p
  rcases par with o|o
  · have := split8 hy e o
    rcases h2 with t|t <;> rw [t] at p <;> omega
  · rw [mul_comm] at e
    have := split8 hy e o
    rcases h2 with t|t <;> rw [t] at p <;> omega

private theorem largeOdd {x m b : ℕ} (hx : 375501 < x) (h5 : 5 ∣ x+2)
    (hm : 3 ≤ m) (ho : m%2=1) (hb : m*2 < b) (hd : 4 ∣ b-m)
    (e : x^2 = 10^(m*2)+4*10^b+4) : False := by
  have hl : 10^m < x := by
    rw [pow_mul] at e
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hq := factor5 hx h5 e (by omega : m ≤ m*2) (by omega)
  have hm4 : 4 ∣ 10^m := dvd_trans (by decide : 4 ∣ (10:ℕ)^3) (pow_dvd_pow _ hm)
  have hx4 : 4 ∣ x+2 := by
    have he := congrArg (· % 8) e
    have ha : 8 ∣ 10^(m*2) := dvd_trans (by decide : 8 ∣ (10:ℕ)^3) (pow_dvd_pow _ (by omega))
    have hc : 8 ∣ 4*10^b := dvd_mul_of_dvd_right
      (dvd_trans (by decide : 8 ∣ (10:ℕ)^3) (pow_dvd_pow _ (by omega))) _
    rw [Nat.pow_mod x] at he
    have t : x%8 < 8 := Nat.mod_lt _ (by decide)
    generalize ux : x%8 = u at he t
    interval_cases u <;> norm_num at he <;> omega
  have hZ : 4*5^m ∣ x+2-10^m := ((by decide : Nat.Coprime 4 5).pow_right m).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hx4 hm4) (Nat.dvd_sub hq (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) m))
  obtain ⟨s,hs⟩ := hZ
  obtain ⟨w,hw⟩ := (by omega : 4 ∣ x+10^m-2)
  obtain ⟨j,hj⟩ := hd
  have y2 : 2 ∣ 10^j := dvd_pow (by decide) (by omega)
  have ht : 10^m = 4*(2^(m-2)*5^m) := by
    rw [← mul_assoc,show 4*(2:ℕ)^(m-2) = 2^m by
      rw [show (4:ℕ)=2^2 by decide, ← pow_add,show 2+(m-2)=m by omega], ← mul_pow]
    rfl
  have hs' : x+2 = 10^m+4*5^m*s := by omega
  have hw' : x+10^m = 2+4*w := by omega
  apply clash y2 hm ho (s:=s) (w:=w)
  · have hprod : (4*5^m*s)*(4*w) = 4*10^m*((10^j)^4+1) := by
      have hb1 : (10:ℕ)^b=10^m*(10^j)^4 := by rw [←pow_mul,←pow_add,show m+j*4=b by omega]
      rw [pow_mul,hb1] at e
      zify at e hs' hw' ⊢
      linear_combination e - (4*(w:ℤ))*hs' - ((x:ℤ)+2-10^m)*hw'
    rw [ht] at hprod
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 16*(5:ℕ)^m by positivity)
    convert hprod using 1 <;> ring
  · nlinarith only [hs',hw',ht]

private theorem eliminate {x a b : ℕ} (hx : 375501 < x) (h5 : 5 ∣ x+2)
    (h2 : 2 ∣ x+2) (e : x^2 = 10^a+4*10^b+4) : False := by
  obtain ⟨ha,hb⟩ := residue e
  obtain ⟨m,rfl⟩ := (show ∃ m, a=m*2 from ⟨a/2, by omega⟩)
  have dv (n : ℕ) : 5^n ∣ 10^n := pow_dvd_pow_of_dvd (by decide) _
  by_cases h : b ≤ m*2
  · exact leading hx h le_rfl (by omega) (by decide : 4 ≤ 4)
      (by rw [pow_mul] at e; exact e) (factor5 hx h5 e h le_rfl) h2 (dv m)
  by_cases he : b%2=0
  · obtain ⟨n,rfl⟩ := (show ∃ n, b=n*2 from ⟨b/2,by omega⟩)
    apply leading hx (by omega : m*2 ≤ n*2) (by omega : 10^n ≤ 2*10^n)
      le_rfl (by decide : 1 ≤ 4) _ (factor5 hx h5 e le_rfl (by omega)) h2
      (dvd_mul_of_dvd_right (dv n) 2)
    rw [pow_mul 10 n] at e
    nlinarith only [e]
  specialize hb (by omega)
  by_cases hm : 3 ≤ m
  · exact largeOdd hx h5 hm (by omega) (by omega) (by omega) e
  have hm1 : m=1 := by omega
  subst m
  have hc : 16 ∣ 4*10^b := dvd_trans (by decide : 16 ∣ (4:ℕ)*10^3)
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow 10 (by omega)))
  have ht := congrArg (· % 16) e
  rw [Nat.pow_mod x] at ht
  have t : x%16 < 16 := Nat.mod_lt _ (by decide)
  generalize x%16 = u at ht t
  interval_cases u <;> norm_num at ht <;> omega

end DecimalGap

theorem OMA.solution : OMA.R_mo_461569_R1_H3_R1_H2_R1.H1 := by
  intro k a b hx e
  apply DecimalGap.eliminate (a:=a+2) (b:=b+2) hx (by omega) (by omega)
  have he : (50*k-2)^2 = 100*(k*(25*k-2))+4 := by
    zify [show 2 ≤ 50*k by omega, show 2 ≤ 25*k by omega]
    ring
  rw [he,e,pow_add,pow_add]; ring

import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3
import Mathlib

-- Credit: @para1lel

/-
# A076495, odd valuations of 2 outside the progression 9 mod 10

Write a+1=2^e t with t odd and n=2^a s². Whenever the quotient is
k=C u², every Mersenne factor of 2^(a+1)-1 divides C(us)²+10. This
leaves the same Jacobi tests for all u. Applying them at d and 2d for
every nontrivial divisor d of t restricts the number of odd factors of
t, and in three square classes eliminates most or all of them.

For quotient two the relative excess of the odd part also places every
prime divisor of s strictly above the Mersenne number itself.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

open Finset ArithmeticFunction

private lemma geometric (a : ℕ) : sigma 1 (2^a) + 1 = 2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1:ℕ) (a+1)

/-- Periods of the base two give congruences for the quotient and
    the square root of the odd cofactor. -/
private lemma mersenne {d period a s k : ℕ} (hd : d ∣ 2^period-1)
    (ha : period ∣ a+1) (hs : Nat.Coprime 2 s)
    (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) :
    d ∣ sigma 1 (2^a*s^2) ∧ d ∣ k*s^2+10 := by
  have hd' : d ∣ sigma 1 (2^a) := by
    have h := hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 ha)
    rwa [← geometric, Nat.add_sub_cancel] at h
  have hsig : d ∣ sigma 1 (2^a*s^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2)]
    exact dvd_mul_of_dvd_left hd' _
  refine ⟨hsig,?_⟩
  have hlin : 2*sigma 1 (2^a*s^2) = sigma 1 (2^a)*(k*s^2) + (k*s^2+10) := by
    rw [he,show sigma 1 (2^a)*(k*s^2) + (k*s^2+10) =
        (sigma 1 (2^a)+1)*(k*s^2) + 10 by ring,geometric]
    ring
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd' (k*s^2))).mpr
  rw [← hlin]
  exact dvd_mul_of_dvd_right hsig _

private def sign (k : ℕ) : ℤ := -(10*(k:ℤ))

private lemma root_test {k s m : ℕ} (hm : m ∣ k*s^2+10) : jacobiSym (sign k) m ≠ -1 := by
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  refine ⟨(k:ZMod m)*s,?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
  unfold sign
  push_cast at hz ⊢
  linear_combination -(k:ZMod m)*hz

private lemma pow_period {c b L : ℕ} (hL : 2^(b+L) ≡ 2^b [MOD c]) (r j : ℕ) :
    2^(b+r+L*j) ≡ 2^(b+r) [MOD c] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have he : b+r+L*(j+1) = b+L+(r+L*j) := by ring
    rw [he,pow_add]
    apply Nat.ModEq.trans (hL.mul_right _)
    rwa [← pow_add,← add_assoc]

/-- The residue tests only need d and 2d. First reduce 2^d modulo
    the Jacobi period, then square that congruence for the second test. -/
private def test (c d : ℕ) : Prop :=
  jacobiSym (sign c) (2^d-1) ≠ -1 ∧ jacobiSym (sign c) (2^(2*d)-1) ≠ -1

private lemma paired {c w t d b L r j : ℕ} (hd : d ∣ t) (hd1 : 0 < d)
    (hrep : d = b+r+L*j) (hb : 0 < b) (hL : 2^(b+L) ≡ 2^b [MOD 4*(sign c).natAbs])
    (hm : 2^(2*t)-1 ∣ c*w^2+10) : test c (b+r) := by
  have check (u : ℕ) (hu : u ∣ 2) (hp : 0 < u) : jacobiSym (sign c) (2^(u*(b+r))-1) ≠ -1 := by
    have hg := (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul hu hd)).trans hm
    have hj := root_test hg
    have ht : 2^d ≡ 2^(b+r) [MOD 4*(sign c).natAbs] := hrep.symm ▸ pow_period hL r j
    have he : 2^(u*d)-1 ≡ 2^(u*(b+r))-1 [MOD 4*(sign c).natAbs] := by
      rw [mul_comm u d, mul_comm u (b+r), pow_mul, pow_mul]
      exact Nat.ModEq.sub (one_le_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))))
        (one_le_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))) (ht.pow u) (Nat.ModEq.refl 1)
    have ho (a : ℕ) (ha : 0 < a) : Odd (2^a-1) := by
      have hdv : 2 ∣ 2^a := dvd_pow_self 2 ha.ne'
      have hpos : 0 < 2^a := by positivity
      exact Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.mod_right _ (ho _ (Nat.mul_pos hp hd1))] at hj
    rw [jacobiSym.mod_right _ (ho _ (Nat.mul_pos hp (by omega)))]
    rw [Nat.ModEq] at he
    rwa [← he]
  exact ⟨by simpa using check 1 (by decide) (by decide),check 2 (by decide) (by decide)⟩

private lemma even_restrict {t w : ℕ} (ho : Odd t) (h : 2^(2*t)-1 ∣ 2*w^2+10)
    (d : ℕ) (hd : d ∣ t) (hh : 1 < d) : d%4 = 3 := by
  have hod := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  by_contra he
  have hu := paired (b := 4) (r := 1) (L := 4) (j := (d-5)/4) hd
    (by omega) (by omega) (by decide) (by decide +kernel) h
  norm_num [test,sign] at hu

private lemma power_five {t w : ℕ} (ho : Odd t) (h : 2^(2*t)-1 ∣ 5*w^2+10) : t = 1 := by
  have hod := Nat.odd_iff.mp ho
  by_contra he
  have ht := paired (b := 3) (r := (t-3)%20) (L := 20) (j := (t-3)/20) (dvd_refl t)
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu : ∀ r : ℕ, 3 ≤ r → r < 23 → r%2 = 1 → ¬test 5 r := by
    intro r hl hh ho'
    interval_cases r <;> first | omega | norm_num [test,sign]
  exact hu _ (by omega) (by omega) (by omega) ht

private lemma eleven {t w : ℕ} (ho : Odd t) (hn : ¬5 ∣ t) (h : 2^(2*t)-1 ∣ 11*w^2+10)
    (d : ℕ) (hd : d ∣ t) (hh : 1 < d) : d%20 = 3 ∨ d%20 = 9 := by
  have hod := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have hnd : ¬5 ∣ d := fun he => hn (he.trans hd)
  have ht := paired (b := 3) (r := (d-3)%20) (L := 20) (j := (d-3)/20) hd
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu : ∀ r : ℕ, 3 ≤ r → r < 23 → r%2 = 1 → ¬5 ∣ r → test 11 r → r%20 = 3 ∨ r%20 = 9 := by
    intro r hl hh ho' hn' hu'
    interval_cases r <;> first | omega | norm_num [test,sign] at hu'
  have := hu _ (by omega) (by omega) (by omega) (by omega) ht
  omega

private lemma fourteen {t w : ℕ} (ho : Odd t) (h : 2^(2*t)-1 ∣ 14*w^2+10)
    (d : ℕ) (hd : d ∣ t) (hh : 1 < d) : d%12 = 1 := by
  have hod := Nat.odd_iff.mp (ho.of_dvd_nat hd)
  have hnd : ¬3 ∣ d := by
    intro h3
    have hd' := (Nat.pow_sub_one_dvd_pow_sub_one 2
      (dvd_mul_of_dvd_right (h3.trans hd) 2)).trans h
    have h7 : 7 ∣ 14*w^2 := dvd_mul_of_dvd_left (by decide : 7 ∣ 14) _
    have : 7 ∣ 10 := (Nat.dvd_add_iff_right h7).mpr hd'
    omega
  have ht := paired (b := 4) (r := (d-4)%12) (L := 12) (j := (d-4)/12) hd
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu : ∀ r : ℕ, 4 ≤ r → r < 16 → r%2 = 1 → ¬3 ∣ r → test 14 r → r%12 = 1 := by
    intro r hl hh ho' hn' hu'
    interval_cases r <;> first | omega | norm_num [test,sign] at hu'
  have := hu _ (by omega) (by omega) (by omega) (by omega) ht
  omega

private lemma seventeen {t w : ℕ} (ho : Odd t) (h : 2^(2*t)-1 ∣ 17*w^2+10) : t = 1 := by
  have hod := Nat.odd_iff.mp ho
  by_contra he
  have ht := paired (b := 3) (r := (t-3)%8) (L := 8) (j := (t-3)/8) (dvd_refl t)
    (by omega) (by omega) (by decide) (by decide +kernel) h
  have hu : ∀ r : ℕ, 3 ≤ r → r < 11 → r%2 = 1 → ¬test 17 r := by
    intro r hl hh ho'
    interval_cases r <;> first | omega | norm_num [test,sign]
  exact hu _ (by omega) (by omega) (by omega) ht

private lemma divisors_force_prime {t : ℕ} (ht : 1 < t) (P : ℕ → Prop)
    (h : ∀ d : ℕ, d ∣ t → 1 < d → P d)
    (hm : ∀ x y, P x → P y → ¬P (x*y)) : t.Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨ht,?_⟩
  intro x hx hxt hdiv
  obtain ⟨y,he⟩ := hdiv
  have hy : 1 < y := by
    by_contra! hbad
    interval_cases y <;> simp at he <;> omega
  have hx' := h x ⟨y,he⟩ hx
  have hy' := h y ⟨x,by rw [mul_comm];exact he⟩ hy
  exact hm x y hx' hy' (he ▸ h t (dvd_refl _) ht)

private lemma form11 {t w : ℕ} (ho : Odd t) (hn : ¬5 ∣ t) (h : 2^(2*t)-1 ∣ 11*w^2+10) :
    t=1 ∨ (t.Prime ∧ (t%20=3 ∨ t%20=9)) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%20=3 ∧ q%20=3 ∧ t=p*q) := by
  by_cases ht : t = 1
  · exact Or.inl ht
  have h1 : 1 < t := by have := Nat.odd_iff.mp ho; omega
  have hall := eleven ho hn h
  have hc (p q : ℕ) (hd : p*q ∣ t) (hp : 1 < p) (hq : 1 < q) :
      p%20 = 3 ∧ q%20 = 3 ∧ (p*q)%20 = 9 := by
    have hx := hall p ((dvd_mul_right p q).trans hd) hp
    have hy := hall q ((dvd_mul_left q p).trans hd) hq
    have hz := hall _ hd (by nlinarith)
    rw [Nat.mul_mod] at hz ⊢
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at hz ⊢ <;> norm_num at *
  have hprime (p : ℕ) (hd : p ∣ t) (hp : 1 < p) (hr : p%20 = 3) : p.Prime := by
    by_contra hh
    obtain ⟨x,hx,hx1,hxp⟩ := (Nat.not_prime_iff_exists_dvd_lt hp).mp hh
    obtain ⟨y,rfl⟩ := hx
    have hy : 1 < y := by by_contra! h; interval_cases y <;> simp at hxp
    have := (hc x y hd hx1 hy).2.2
    omega
  right
  by_cases ht' : t.Prime
  · exact Or.inl ⟨ht',hall t (dvd_refl _) h1⟩
  obtain ⟨p,hp,hp1,hpt⟩ := (Nat.not_prime_iff_exists_dvd_lt h1).mp ht'
  obtain ⟨q,heq⟩ := hp
  have hq1 : 1 < q := by
    by_contra! hq
    interval_cases q <;> simp at heq <;> omega
  have hd : p*q ∣ t := dvd_of_eq heq.symm
  obtain ⟨hrp,hrq,_⟩ := hc p q hd hp1 hq1
  exact Or.inr ⟨p,q,hprime p ((dvd_mul_right p q).trans hd) hp1 hrp,
    hprime q ((dvd_mul_left q p).trans hd) hq1 hrq,hrp,hrq,heq⟩

private lemma fourth11 {t w : ℕ} (ho : Odd t) (hn : ¬5 ∣ t) (h : 2^(4*t)-1 ∣ 11*w^2+10) :
    t = 1 := by
  have h2 := (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul (by decide : 2 ∣ 4)
    (dvd_refl t))).trans h
  by_contra hh
  have h1 : 1 < t := by have := Nat.odd_iff.mp ho;omega
  have ht := eleven ho hn h2 t (dvd_refl _) h1
  have hd : 5 ∣ 2^(4*t)-1 := (by decide : 5 ∣ 2^4-1).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _))
  have hs := root_test ((Nat.div_dvd_of_dvd hd).trans h)
  have hpos : 0 < 2^(4*t) := by positivity
  have hodd : Odd ((2^(4*t)-1)/5) := by
    have hx : 2 ∣ 2^(4*t) := dvd_pow_self 2 (by omega)
    have h' := Nat.mul_div_cancel' hd
    exact Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ hodd] at hs
  change jacobiSym (-110) ((2^(4*t)-1)/5%440) ≠ -1 at hs
  have per (d : ℕ) (hd' : d = 3 ∨ d = 9) (hh' : t%20 = d) :
      (2^(4*t)-1)/5%440 = (2^(4*d)-1)/5%440 := by
    have hp : 2^(4+80) ≡ 2^4 [MOD 2200] := by decide +kernel
    have he : 4*t = 4+(4*d-4)+80*(t/20) := by omega
    have hp' := pow_period hp (4*d-4) (t/20)
    rw [← he,show 4+(4*d-4)=4*d by omega] at hp'
    have hm := Nat.ModEq.sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
      (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) hp' (Nat.ModEq.refl 1)
    unfold Nat.ModEq at hm
    generalize 2^(4*t)-1 = x at *
    generalize 2^(4*d)-1 = y at *
    omega
  rcases ht with hx|hx
  · rw [per 3 (by decide) hx] at hs
    norm_num at hs
  · rw [per 9 (by decide) hx] at hs
    norm_num at hs

private lemma high_two {a s : ℕ} (ha : 3 ≤ a) (hs : Nat.Coprime 2 s) (hs1 : 1 < s)
    (he : sigma 1 (2^a*s^2) = 2*(2^a*s^2)+5) {p : ℕ} (hp : p.Prime) (hd : p ∣ s) :
    2^(a+1)-1 < p := by
  let m := s^2
  let z := m/p
  let M := 2^(a+1)-1
  have hm : 0 < m := by unfold m; positivity
  have hd' : p ∣ m := dvd_pow hd (by decide : (2:ℕ) ≠ 0)
  have hz : p*z = m := Nat.mul_div_cancel' hd'
  have hz1 : 1 < z := by
    have hps := Nat.le_of_dvd (by omega : 0 < s) hd
    have hlt : p < m := by unfold m; nlinarith
    by_contra! h
    interval_cases z <;> simp at hz <;> omega
  have hzm : z < m := Nat.div_lt_self hm hp.one_lt
  have hsub : ({1,z,m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd''
    simp only [mem_insert,mem_singleton] at hd''
    rcases hd'' with rfl|rfl|rfl
    · exact Nat.one_mem_divisors.mpr hm.ne'
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd',hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩
  have hlow : 1+(z+m) ≤ sigma 1 m := by
    rw [sigma_one_apply]
    have h1 : 1 ∉ ({z,m}:Finset ℕ) := by simp; omega
    have h2 : z ∉ ({m}:Finset ℕ) := by simp; omega
    have hl := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub
      (fun _ _ _ => Nat.zero_le _)
    rwa [sum_insert h1,sum_insert h2,sum_singleton] at hl
  have hM : sigma 1 (2^a) = M := by unfold M;rw [← geometric, Nat.add_sub_cancel]
  have hl := Nat.mul_le_mul_left M hlow
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hs.pow_left a).pow_right 2),hM] at he
  have hM1 : 2*2^a = M+1 := by rw [← hM, geometric,pow_succ,mul_comm]
  have hM2 : 15 ≤ M := by
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ a+1)
    unfold M
    omega
  change M*sigma 1 m = 2*(2^a*m)+5 at he
  change M < p
  by_contra! hbad
  linarith only [he,hl,hM2,hz,congrArg (fun u => u*m) hM1,Nat.mul_le_mul_right z hbad]

/-- Common arithmetic data for this valuation class. -/
private lemma setup {a s k : ℕ} (hao : Odd a) (h10 : ¬10 ∣ a+1)
    (hs : Nat.Coprime 2 s) (he : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5) :
    ¬3 ∣ s ∧ k%3 = 2 ∧ 2^(a+1)-1 ∣ k*s^2+10 ∧
    (∃ e t : ℕ, 0 < e ∧ Odd t ∧ ¬5 ∣ t ∧ a+1 = 2^e*t) := by
  have hao' := Nat.odd_iff.mp hao
  have h2 : 2 ∣ a+1 := by omega
  have hh := (mersenne (by decide : 3 ∣ 2^2-1) h2 hs he).2
  have h3 : ¬3 ∣ s := by
    intro hd
    have hd' : 3 ∣ k*s^2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : (2:ℕ) ≠ 0)) _
    have := (Nat.dvd_add_iff_right hd').mpr hh
    omega
  have hk : k%3 = 2 := by
    rw [← Nat.modEq_zero_iff_dvd,Nat.ModEq,Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hh
    rcases (show s%3 = 1 ∨ s%3 = 2 by omega) with h|h <;>
      norm_num [h,Nat.mod_mod] at hh <;> omega
  obtain ⟨e,t,ho,hu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a+1 ≠ 0)
  have ht := Nat.odd_iff.mp ho
  have he0 : 0 < e := by
    by_contra! he'
    rw [show e = 0 by omega,pow_zero,one_mul] at hu
    omega
  have h5 : ¬5 ∣ t := by
    intro hd
    have ht' : t ∣ a+1 := by rw [hu];exact dvd_mul_left _ _
    have := hd.trans ht'
    omega
  exact ⟨h3,hk,(mersenne (dvd_refl _) (dvd_refl (a+1)) hs he).2,e,t,he0,ho,h5,hu⟩

private lemma restrict {a t e c s u k b : ℕ} (hv : a+1 = 2^e*t) (hb : b ≤ e)
    (hm : 2^(a+1)-1 ∣ k*s^2+10) (he : k = c*u^2) :
    2^(2^b*t)-1 ∣ c*(u*s)^2+10 := by
  have hd : 2^b*t ∣ a+1 := by rw [hv];exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hb) t
  rw [mul_pow,← mul_assoc,← he]
  exact (Nat.pow_sub_one_dvd_pow_sub_one 2 hd).trans hm

private lemma two_form {a t e s u k : ℕ} (hv : a+1 = 2^e*t)
    (he : 0 < e) (ho : Odd t) (hm : 2^(a+1)-1 ∣ k*s^2+10) (hu : k = 2*u^2) :
    (e = 1 ∨ e = 2) ∧ (t=1 ∨ (t.Prime ∧ t%4 = 3)) := by
  have h2 := restrict hv (show 1 ≤ e from he) hm hu
  have he2 : e = 1 ∨ e = 2 := by
    by_contra! h
    have hd : 8 ∣ a+1 := by
      rw [hv];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)) _
    have h17 : 17 ∣ 2^(a+1)-1 := (by decide : 17 ∣ 2^8-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
    have hh := h17.trans hm
    rw [hu,mul_assoc 2, ← mul_pow] at hh
    exact root_test hh (by norm_num [sign])
  refine ⟨he2,?_⟩
  by_cases ht : t=1
  · exact Or.inl ht
  have ht' : 1 < t := by have := Nat.odd_iff.mp ho; omega
  have hall := even_restrict ho h2
  exact Or.inr ⟨divisors_force_prime ht' (fun d => d%4=3) hall
    (by intro p q hp hq;rw [Nat.mul_mod,hp,hq];decide),hall t (dvd_refl _) ht'⟩

private lemma class11 {a t e s u k : ℕ} (ha : 3 ≤ a) (hv : a+1 = 2^e*t)
    (he : 0 < e) (ho : Odd t) (h5 : ¬5 ∣ t) (hm : 2^(a+1)-1 ∣ k*s^2+10) (hu : k = 11*u^2) :
    a=3 ∨ a=7 ∨ (e=1 ∧ ((t.Prime ∧ (t%20=3 ∨ t%20=9)) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%20=3 ∧ q%20=3 ∧ t=p*q)) := by
  have h2 := restrict hv (show 1 ≤ e from he) hm hu
  have he3 : e ≤ 3 := by
    by_contra! h
    have hd : 16 ∣ a+1 := by
      rw [hv];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 4 ≤ e)) _
    have h257 : 257 ∣ 2^(a+1)-1 := (by decide : 257 ∣ 2^16-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
    have hh := h257.trans hm
    rw [hu,mul_assoc 11, ← mul_pow] at hh
    exact root_test hh (by norm_num [sign])
  by_cases he1 : e = 1
  · rcases form11 ho h5 h2 with ht|ht
    · rw [ht,he1] at hv
      omega
    exact Or.inr (Or.inr ⟨he1,ht⟩)
  have ht := fourth11 ho h5 (restrict hv (show 2 ≤ e by omega) hm hu)
  rw [ht,mul_one] at hv
  interval_cases e <;> omega

private lemma class17 {a t e s u k : ℕ} (ha : 3 ≤ a) (hv : a+1 = 2^e*t)
    (he : 0 < e) (ho : Odd t) (hm : 2^(a+1)-1 ∣ k*s^2+10) (hu : k = 17*u^2) : a=3 := by
  have ht := seventeen ho (restrict hv (show 1 ≤ e from he) hm hu)
  rw [ht,mul_one] at hv
  have he2 : e ≤ 2 := by
    by_contra! h
    have hd : 8 ∣ a+1 := by rw [hv];exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)
    have h17 : 17 ∣ 2^(a+1)-1 := (by decide : 17 ∣ 2^8-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
    have hh := h17.trans hm
    rw [hu] at hh
    have := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (dvd_mul_right 17 (u^2)) (s^2))).mpr hh
    omega
  interval_cases e <;> omega

private lemma five_condition {a s u : ℕ} (hao : Odd a)
    (he : sigma 1 (2^a*s^2) = 5*u^2*(2^a*s^2)+5) (d : ℕ)
    (hd : 5*d ∣ sigma 1 (2^a*s^2)) : jacobiSym (-2) d ≠ -1 := by
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  obtain ⟨j,hj⟩ := hao
  rw [he,show 5*u^2*(2^a*s^2)+5 = 5*(u^2*(2^a*s^2)+1) by ring] at hd
  have hh := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hd)
  have hh' : d ∣ (u*s*2^(j+1))^2+2 := by
    rw [mul_pow,mul_pow,← pow_mul,show (j+1)*2 = a+1 by omega,pow_succ 2 a]
    rw [show u^2*s^2*(2^a*2)+2 = (u^2*(2^a*s^2)+1)*2 by ring]
    exact dvd_mul_of_dvd_left hh _
  refine ⟨(u:ZMod d)*s*2^(j+1),?_⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh'
  push_cast at hz ⊢
  linear_combination -hz

private lemma exceptional {a t e s : ℕ} (ha : 3 ≤ a) (hv : a+1 = 2^e*t)
    (he : 0 < e) (ho : Odd t) (hs : Nat.Coprime 2 s) (hs1 : 1 < s)
    (hm : 2^(a+1)-1 ∣ 2*s^2+10) (hq : sigma 1 (2^a*s^2) = 2*(2^a*s^2)+5) :
    a+1=2*t ∧ t.Prime ∧ t%4=3 := by
  obtain ⟨h1,h2⟩ := two_form hv he ho hm (by decide : 2=2*1^2)
  have hne : e ≠ 2 := by
    intro hr
    have h4 : 4 ∣ a+1 := by rw [hv,hr];exact dvd_mul_right _ _
    have hd : 5 ∣ 2^(a+1)-1 := (by decide : 5 ∣ 2^4-1).trans
      (Nat.pow_sub_one_dvd_pow_sub_one 2 h4)
    have hmul := (Nat.dvd_add_iff_left (by decide : 5 ∣ 10)).mpr (hd.trans hm)
    have hp : Nat.Prime 5 := by decide
    have hd5 := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hmul).resolve_left (by decide))
    have hh := high_two ha hs hs1 hq hp hd5
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ a+1)
    omega
  rw [h1.resolve_right hne,pow_one] at hv
  exact ⟨hv,h2.resolve_left (by omega)⟩

/-- Recover the odd square cofactor using the parity lemma of the
    original A076495 reduction. -/
private lemma cofactor {n : ℕ} (hn : n ≠ 0) (ho : Odd (sigma 1 n)) (he : Even n) :
    ∃ s : ℕ, n = 2^n.factorization 2*s^2 ∧ Nat.Coprime 2 s := by
  let S := n.primeFactors.erase 2
  let s := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have hs : s^2 = ∏ p ∈ S, p ^ n.factorization p := by
    unfold s
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    rw [← pow_mul,Nat.div_two_mul_two_of_even
      (SigmaR2.factorizationEvenOfOddSigma ho p hp' h2)]
  refine ⟨s,?_,?_⟩
  · rw [hs]
    have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he.two_dvd,hn⟩
    exact (Nat.prod_primeFactors_pow_factorization hn).trans
      (mul_prod_erase n.primeFactors (fun p => p^n.factorization p) h2).symm
  · apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨h2,hp'⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors hp')).mpr
      (Ne.symm h2) |>.pow_right _

private lemma support {n a s : ℕ} (h : n = 2^a*s^2) (hn : 0 < n)
    (hc : 3 ≤ n.primeFactors.card) : 1 < s ∧ 2 ≤ s.primeFactors.card := by
  have hp : (2^a:ℕ).primeFactors.card ≤ 1 := by
    by_cases h : a = 0
    · simp [h]
    rw [Nat.primeFactors_pow 2 h,Nat.prime_two.primeFactors,card_singleton]
  have hs : s ≠ 0 := by intro he; simp [h,he] at hn
  rw [h,Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_pow s (by decide : (2:ℕ) ≠ 0)] at hc
  have := hc.trans (card_union_le _ _)
  have hne : s ≠ 1 := by intro h';simp [h'] at this;omega
  omega

/-- The near-perfect quotient. -/
def H1 : Prop :=
  ∀ a t s : ℕ, a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →
    2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

/-- The other quotients in the square class of two. -/
def H2 : Prop :=
  ∀ a e t u s : ℕ, 3 ≤ a → 1 < u → a+1 = 2^e*t → (e = 1 ∨ e = 2) →
    (t=1 ∨ (t.Prime ∧ t%4=3)) → Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 2*u^2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*u^2*(2^a*s^2)+5

/-- In the square class of five, a+1 is a power of two and the
    divisor sum divided by five has only factors admitting −2 as a square. -/
def H3 : Prop :=
  ∀ a e u s : ℕ, 3 ≤ a → 0 < u → a+1=2^e → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → 2^(a+1)-1 ∣ 5*u^2*s^2+10 →
    (∀ d : ℕ, 5*d ∣ sigma 1 (2^a*s^2) → jacobiSym (-2) d ≠ -1) →
    sigma 1 (2^a*s^2) ≠ 5*u^2*(2^a*s^2)+5

/-- Remaining quotients, with restrictions for the next three square classes. -/
def H4 : Prop :=
  ∀ a e t k s : ℕ, 3 ≤ a → 0 < e → Odd t → ¬5 ∣ t → a+1 = 2^e*t →
    Nat.Coprime 2 s → ¬3 ∣ s → 2 ≤ s.primeFactors.card → 11 ≤ k → k%3 = 2 →
    (∀ u : ℕ, k ≠ 2*u^2) → (∀ u : ℕ, k ≠ 5*u^2) →
    (∀ u : ℕ, k = 11*u^2 → a=3 ∨ a=7 ∨ (e=1 ∧ ((t.Prime ∧ (t%20=3 ∨ t%20=9)) ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%20=3 ∧ q%20=3 ∧ t=p*q))) →
    (∀ u : ℕ, k = 14*u^2 → ∀ d : ℕ, d ∣ t → 1 < d → d%12=1) →
    (∀ u : ℕ, k = 17*u^2 → a=3) → 2^(a+1)-1 ∣ k*s^2+10 →
    sigma 1 (2^a*s^2) ≠ k*(2^a*s^2)+5

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 n he hc ho h4n _ _ hao h10 hr
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hr
  let k := sigma 1 n / n
  have hq : sigma 1 n = k*n+5 := by
    rw [mul_comm k, ← hr]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨s,heq,hs⟩ := cofactor hn.ne' ho he
  let a := n.factorization 2
  have hn' : n = 2^a*s^2 := heq
  obtain ⟨hs1,hsc⟩ := support hn' hn hc
  have ha : 3 ≤ a := by
    have hh := (Nat.factorization_le_iff_dvd (by decide : (4:ℕ) ≠ 0) hn.ne').mpr h4n 2
    rw [show Nat.factorization 4 2 = 2 by
      rw [show (4:ℕ) = 2^2 by decide,Nat.factorization_pow,Finsupp.smul_apply,
          Nat.prime_two.factorization_self,smul_eq_mul,mul_one]] at hh
    have := Nat.odd_iff.mp hao
    unfold a
    omega
  have he' : sigma 1 (2^a*s^2) = k*(2^a*s^2)+5 := by rw [← hn']; exact hq
  obtain ⟨hns,hk,hm,e,t,hep,hot,h5,hv⟩ := setup hao h10 hs he'
  change a+1 = 2^e*t at hv
  by_cases h : k = 2
  · rw [h] at hm he'
    obtain ⟨ht,hp,hr⟩ := exceptional ha hv hep hot hs hs1 hm he'
    exact h1 a t s ht hp hr hs hns hsc (fun _ hp' => high_two ha hs hs1 he'
      (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp')) hm he'
  by_cases htwo : ∃ u : ℕ, k = 2*u^2
  · obtain ⟨u,hu⟩ := htwo
    have hu1 : 1 < u := by
      by_contra! he''
      interval_cases u <;> norm_num at hu <;> omega
    obtain ⟨he1,ht1⟩ := two_form hv hep hot hm hu
    rw [hu] at hm he'
    exact h2 a e t u s ha hu1 hv he1 ht1 hs hns hsc hm he'
  by_cases hf : ∃ u : ℕ, k = 5*u^2
  · obtain ⟨u,hu⟩ := hf
    have hu1 : 0 < u := by
      by_contra! he''
      simp [show u=0 by omega] at hu
      omega
    have ht := power_five hot (restrict hv (show 1 ≤ e from hep) hm hu)
    rw [ht,mul_one] at hv
    rw [hu] at hm he'
    exact h3 a e u s ha hu1 hv hs hns hsc hm (five_condition hao he') he'
  push Not at htwo hf
  have h11 : 11 ≤ k := by
    have h8 : k ≠ 8 := htwo 2
    have h5' : k ≠ 5 := hf 1
    by_contra! hlt
    clear_value k
    interval_cases k <;> first | contradiction | norm_num at hk
  exact h4 a e t k s ha hep hot h5 hv hs hns hsc h11 hk htwo hf
    (fun _ hu => class11 ha hv hep hot h5 hm hu)
    (fun _ hu => fourteen hot (restrict hv (show 1 ≤ e from hep) hm hu))
    (fun _ hu => class17 ha hv hep hot hm hu) hm he'

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1

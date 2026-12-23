import OMAStatements.S_oeis_a099120

-- Reduction oeis-a099120.R3 of A099120: Least m such that n = S(k) = S(k+m) for some k, where S is the Kempner function A002034.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a099120_R3

open OMA.S_oeis_a099120 Pell Pell.Solution₁
lemma level {k m : ℕ} (hk : 0 < k) (hm : 1 < m) :
    kempner k = m ↔ k ∣ m.factorial ∧ ¬ k ∣ (m-1).factorial := by
  have h : 1 ≤ kempner k ∧ k ∣ (kempner k).factorial :=
    Nat.sInf_mem (s:={i : ℕ | 1 ≤ i ∧ k ∣ i.factorial}) ⟨k,hk,Nat.dvd_factorial hk le_rfl⟩
  have le (i : ℕ) (hi : 1 ≤ i) (hd : k ∣ i.factorial) : kempner k ≤ i :=
    Nat.sInf_le (s:={i : ℕ | 1 ≤ i ∧ k ∣ i.factorial}) ⟨hi,hd⟩
  constructor
  · intro he
    rw [he] at h
    exact ⟨h.2,fun hd => by have := le (m-1) (by omega) hd;omega⟩
  · rintro ⟨hd,hn⟩
    have := le m (by omega) hd
    by_contra he
    exact hn (h.2.trans (Nat.factorial_dvd_factorial (by omega)))

lemma scale {k m r c : ℕ} (hk : 0 < k) (hm : 1 < m) (hr : 0 < r)
    (hrm : r ∣ m) (hc : r.Coprime c)
    (he : r*(m-1).factorial = c*(k*(k+1))) :
    (kempner k = m ∧ kempner (k+1) = m) ↔ (¬ r ∣ k ∧ ¬ r ∣ k+1) := by
  have hd : k*(k+1) ∣ m.factorial := by
    have hf : m.factorial = m*(m-1).factorial := by
      simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Nat.factorial_succ (m-1)
    rw [hf]
    exact dvd_trans (show k*(k+1) ∣ r*(m-1).factorial by rw [he];exact dvd_mul_left _ _)
      (mul_dvd_mul hrm (dvd_refl _))
  have aux (x y : ℕ) (hx : 0 < x) (e : k*(k+1) = x*y) :
      x ∣ (m-1).factorial ↔ r ∣ y := by
    have E : r*(m-1).factorial = (c*y)*x := by rw [he,e]; ring
    constructor
    · rintro ⟨v,hv⟩
      rw [hv,mul_comm x v,←mul_assoc] at E
      exact hc.dvd_of_dvd_mul_left ⟨v,Nat.eq_of_mul_eq_mul_right hx E.symm⟩
    · rintro ⟨v,hv⟩
      refine ⟨c*v,Nat.eq_of_mul_eq_mul_left hr ?_⟩
      rw [E,hv]
      ring
  rw [level hk hm,level (by omega : 0 < k+1) hm,aux k (k+1) hk rfl,
      aux (k+1) k (by omega) (mul_comm _ _)]
  have d1 := (dvd_mul_right k (k+1)).trans hd
  have d2 := (dvd_mul_left (k+1) k).trans hd
  tauto

lemma peel (n : ℕ) (hn : 0 < n) : ∃ D z : ℕ, 0 < D ∧ Squarefree D ∧ 0 < z ∧ n = D*z^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨n,1,hn,hs,by decide,by simp⟩
    unfold Squarefree at hs
    push Not at hs
    obtain ⟨x,⟨w,hw⟩,hx⟩ := hs
    have h1 : x ≠ 1 := by simpa using hx
    have h2 : x ≠ 0 := by intro e;simp [e] at hw;omega
    have h3 : 0 < w := by by_contra! e;rw [show w=0 by omega,mul_zero] at hw;omega
    have h4 : w < n := by rw [hw];exact lt_mul_of_one_lt_left h3 (by have : 2 ≤ x := (by omega);nlinarith)
    obtain ⟨D,z,d,hs,hz,e⟩ := ih w h4 h3
    exact ⟨D,x*z,d,hs,by positivity,by rw [hw,e];ring⟩

lemma extract {k : ℕ} (hk : 0 < k) (e : kempner k = kempner (k+1)) :
    ∃ m r c D z : ℕ, 1 < m ∧ 0 < r ∧ r ∣ m ∧ r.Coprime c ∧
      0 < D ∧ Squarefree D ∧ 0 < z ∧
      (m-1).factorial = c*r*D*z^2 ∧ k*(k+1) = r^2*D*z^2 ∧
      ¬ r ∣ k ∧ ¬ r ∣ k+1 := by
  let m := kempner (k+1)
  have h : 1 ≤ m ∧ k+1 ∣ m.factorial :=
    Nat.sInf_mem (s:={i : ℕ | 1 ≤ i ∧ k+1 ∣ i.factorial})
      ⟨k+1,by omega,Nat.dvd_factorial (by omega) le_rfl⟩
  have hm : 1 < m := by
    by_contra! q
    rw [show m=1 by omega,Nat.factorial_one] at h
    have := Nat.eq_one_of_dvd_one h.2
    omega
  have hp : k.Coprime (k+1) := by simp
  have dh := hp.mul_dvd_of_dvd_of_dvd ((level hk hm).mp e).1 h.2
  obtain ⟨v,hv⟩ := dh
  let g := m.gcd v
  let r := m/g
  let c := v/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v (by omega)
  have hrm : r ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hr := Nat.pos_of_dvd_of_pos hrm (by omega)
  have hc : r.Coprime c := Nat.coprime_div_gcd_div_gcd hg
  have he : r*(m-1).factorial = c*(k*(k+1)) := by
    have f : m.factorial = m*(m-1).factorial := by
      simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Nat.factorial_succ (m-1)
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,←mul_assoc,show g*r=m from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      show g*c=v from Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),← f,hv,mul_comm]
  obtain ⟨l,u⟩ := (scale hk hm hr hrm hc he).mp ⟨e,rfl⟩
  have dd : r ∣ k*(k+1) := hc.dvd_of_dvd_mul_left (by rw [←he];exact dvd_mul_right _ _)
  have proper (w : ℕ) (hw : ¬ r ∣ w) : r.gcd w ∣ (m-1).factorial := by
    have lt : r.gcd w < r := lt_of_le_of_ne (Nat.gcd_le_left _ hr)
      (fun eq => hw (eq ▸ Nat.gcd_dvd_right r w))
    exact Nat.dvd_factorial (Nat.gcd_pos_of_pos_left _ hr) (by
      have := Nat.le_of_dvd (by omega : 0 < m) hrm
      omega)
  have df : r ∣ (m-1).factorial := by
    have hcp : (r.gcd k).Coprime (r.gcd (k+1)) :=
      (hp.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have q := hcp.mul_dvd_of_dvd_of_dvd (proper k l) (proper _ u)
    rwa [←hp.gcd_mul,Nat.gcd_eq_left dd] at q
  have ss : r^2 ∣ k*(k+1) := by
    apply (hc.pow_left 2).dvd_of_dvd_mul_left
    rw [←he,pow_two]
    exact mul_dvd_mul (dvd_refl _) df
  obtain ⟨w,hw⟩ := ss
  have hw0 : 0 < w := Nat.pos_of_dvd_of_pos (show w ∣ k*(k+1) by rw [hw];exact dvd_mul_left _ _) (by positivity)
  obtain ⟨D,z,hD,s,hz,hw'⟩ := peel _ hw0
  rw [hw',←mul_assoc] at hw
  refine ⟨m,r,c,D,z,hm,hr,hrm,hc,hD,s,hz,?_,hw,l,u⟩
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [he,hw]
  ring

lemma odd_pow {r D : ℕ} (a : Solution₁ (4*(r:ℤ)^2*D)) (ax : 0 < a.x) (ay : 0 < a.y)
    {n : ℕ} (ho : Odd n) :
    (2*(r:ℤ) ∣ (a^n).x - a.x) ∧
    ∃ t : ℕ, (a^n).y = a.y*t ∧ ∃ v : ℕ, t = n+r*v := by
  obtain ⟨j,rfl⟩ := ho
  suffices ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
      (a^(2*j+1)).x = a.x + 2*r*u ∧
      (a^(2*j+1)).y = a.y*((2*(j:ℤ)+1)+r*v) by
    obtain ⟨u,v,_,hv,X,Y⟩ := this
    refine ⟨⟨u,by rw [X];ring⟩,2*j+1+r*v.toNat,?_,v.toNat,rfl⟩
    rw [Y]
    push_cast
    rw [Int.toNat_of_nonneg hv]
  induction j with
  | zero => exact ⟨0,0,le_rfl,le_rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨u,v,hu,hv,X,Y⟩ := ih
    let A := a.x+2*(r:ℤ)*u
    let B := 2*(j:ℤ)+1+r*v
    refine ⟨u+4*r*D*a.y^2*(A+B*a.x),v+4*u*a.x+8*r*D*a.y^2*(1+B),?_,?_,?_,?_⟩
    · dsimp [A,B];positivity
    · dsimp [B];positivity
    · rw [show 2*j.succ+1=2*j+1+2 by omega,pow_add,pow_two a,x_mul,X,Y,x_mul,y_mul]
      dsimp [A,B]
      linear_combination (a.x+2*r*u)*a.prop
    · rw [show 2*j.succ+1=2*j+1+2 by omega,pow_add,pow_two a,y_mul,X,Y,x_mul,y_mul]
      dsimp [B]
      linear_combination (a.y*(2+(2*(j:ℤ)+1+r*v)))*a.prop

lemma even_pow {r D : ℕ} (a : Solution₁ (4*(r:ℤ)^2*D)) {n : ℕ} (he : Even n) :
    2*(r:ℤ) ∣ (a^n).x-1 := by
  obtain ⟨j,rfl⟩ := he
  rw [pow_add,x_mul]
  refine ⟨4*r*D*(a^j).y^2,?_⟩
  linear_combination (a^j).prop

lemma cutoff {m r D c : ℕ}
    (a : Solution₁ (4*(r:ℤ)^2*D)) (ha : IsFundamental a)
    (n : ℕ) (hn : 0 < n) (h : (m-1).factorial = c*r*D*(a^n).y.natAbs^2) :
    n ≤ 1+Nat.log 4 (m-1).factorial := by
  have grow (i : ℕ) : (2:ℤ)^i ≤ (a^(i+1)).y := by
    induction i with
    | zero => simpa using (show 1 ≤ a.y from ha.2.1)
    | succ i ih =>
      have hx := x_pow_pos ha.x_pos (i+1)
      have hy := ha.2.1
      have hz : 2 ≤ a.x := ha.1
      rw [show i.succ+1 = i+1+1 by omega,pow_succ a,y_mul,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hz (le_trans (by positivity) ih),mul_pos hx hy]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have le : 2^i ≤ (a^(i+1)).y.natAbs := by
    exact_mod_cast (grow i).trans Int.le_natAbs
  have hv : (a^(i+1)).y.natAbs^2 ≤ (m-1).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (by rw [h];exact dvd_mul_left _ _)
  have hi : 4^i ≤ (m-1).factorial := by
    rw [show 4=2^2 by decide,←pow_mul,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left le 2).trans hv
  have := Nat.le_log_of_pow_le (by decide : 1 < 4) hi
  omega

lemma drop {m r D : ℕ} (a : Solution₁ (4*(r:ℤ)^2*D)) (ha : IsFundamental a)
    (n : ℕ) (ho : Odd n) (c : ℕ) (hc : r.Coprime c)
    (h : (m-1).factorial = c*r*D*(a^n).y.natAbs^2) :
    ∃ i b : ℕ, Odd i ∧ (∀ q : ℕ, q.Prime → q ∣ i → q ∣ r) ∧ r.Coprime b ∧
      (m-1).factorial = b*r*D*(a^i).y.natAbs^2 := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases all : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ r
    · exact ⟨n,c,ho,all,hc,h⟩
    push Not at all
    obtain ⟨q,hq,⟨i,hi⟩,hn⟩ := all
    rw [mul_comm] at hi
    rw [hi] at ho h
    obtain ⟨oi,oq⟩ := Nat.odd_mul.mp ho
    have ni : 0 < i := oi.pos
    have y : 0 < (a^i).y := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ni.ne'
      exact y_pow_succ_pos ha.x_pos ha.2.1 j
    obtain ⟨_,t,ht,v,rfl⟩ := odd_pow (a^i) (x_pow_pos ha.x_pos i) y oq
    rw [pow_mul,ht,Int.natAbs_mul,Int.natAbs_natCast] at h
    have ct := (Nat.coprime_add_mul_left_right r q v).mpr (hq.coprime_iff_not_dvd.mpr hn).symm
    refine ih i (by rw [hi];exact lt_mul_of_one_lt_right ni hq.one_lt) oi
      (c*(q+r*v)^2) (hc.mul_right (ct.pow_right 2)) ?_
    rw [h];ring

lemma reverse_test
    (safe : ∀ k : ℕ, 1 ≤ k → kempner k ≠ kempner (k+1))
    {m r D : ℕ} (hm : 1 < m) (hr : 0 < r) (hrm : r ∣ m) (hd : 0 < D)
    (a : Solution₁ (4*(r:ℤ)^2*D)) (ha : IsFundamental a)
    (n : ℕ) (ho : Odd n) (c : ℕ) (hc : r.Coprime c)
    (h : (m-1).factorial = c*r*D*(a^n).y.natAbs^2) :
    (2*(r:ℤ) ∣ a.x-1) ∨ (2*(r:ℤ) ∣ a.x+1) := by
  let b := a^n
  have hx : 0 < b.x := x_pow_pos ha.x_pos n
  have hy : 0 < b.y := by
    dsimp [b]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho.pos.ne'
    exact y_pow_succ_pos ha.x_pos ha.2.1 j
  have E : b.x.natAbs^2 = 4*r^2*D*b.y.natAbs^2 + 1 := by
    zify
    rw [abs_of_pos hx,abs_of_pos hy]
    linear_combination b.prop
  have odd : Odd (b.x.natAbs*b.x.natAbs) :=
    ⟨2*r^2*D*b.y.natAbs^2,by rw [←sq,E];ring⟩
  obtain ⟨k,hk⟩ := (Nat.odd_mul.mp odd).1
  rw [hk] at E
  have eq : k*(k+1) = r^2*D*b.y.natAbs^2 := by nlinarith
  have kp : 0 < k := by
    have : 0 < k*(k+1) := eq.symm ▸ (by positivity : 0 < r^2*D*b.y.natAbs^2)
    exact Nat.pos_of_mul_pos_right this
  have he : r*(m-1).factorial = c*(k*(k+1)) := by
    rw [h,eq];dsimp [b];ring
  have hor : r ∣ k ∨ r ∣ k+1 := by
    by_contra! ne
    obtain ⟨h₁,h₂⟩ := (scale kp hm hr hrm hc he).mpr ne
    exact safe k kp (h₁.trans h₂.symm)
  have heq : (a^n).x = 2*(k:ℤ)+1 := by change b.x = _;omega
  have dx := (odd_pow a ha.x_pos ha.2.1 ho).1
  rw [heq] at dx
  rcases hor with l|l
  · left
    have dt := mul_dvd_mul (dvd_refl (2:ℤ)) (Int.natCast_dvd_natCast.mpr l)
    rw [show a.x-1 = 2*(k:ℤ)-(2*k+1-a.x) by ring]
    exact dvd_sub dt dx
  · right
    have dt := mul_dvd_mul (dvd_refl (2:ℤ)) (Int.natCast_dvd_natCast.mpr l)
    rw [show a.x+1 = 2*((k+1:ℕ):ℤ)-(2*k+1-a.x) by push_cast;ring]
    exact dvd_sub dt dx

-- Fundamental solutions only.
def H1 : Prop :=
  ∀ m r D : ℕ, 1 < m → 0 < r → r ∣ m → 0 < D → Squarefree D →
  ∀ a : Solution₁ (4*(r:ℤ)^2*D), IsFundamental a →
  ∀ c : ℕ, r.Coprime c → (m-1).factorial = c*r*D*a.y.natAbs^2 →
    (2*(r:ℤ) ∣ a.x-1) ∨ (2*(r:ℤ) ∣ a.x+1)

-- Higher powers only. Every prime of the index must divide r.
def H2 : Prop :=
  ∀ m r D : ℕ, 1 < m → 0 < r → r ∣ m → 0 < D → Squarefree D →
  ∀ a : Solution₁ (4*(r:ℤ)^2*D), IsFundamental a →
  ∀ n : ℕ, 3 ≤ n → n ≤ 1 + Nat.log 4 (m-1).factorial → Odd n →
  (∀ q : ℕ, q.Prime → q ∣ n → q ∣ r) →
  ∀ c : ℕ, r.Coprime c → (m-1).factorial = c*r*D*(a^n).y.natAbs^2 →
    (2*(r:ℤ) ∣ a.x-1) ∨ (2*(r:ℤ) ∣ a.x+1)

lemma necessary (safe : ∀ k : ℕ, 1 ≤ k → kempner k ≠ kempner (k+1)) : H1 ∧ H2 := by
  constructor
  · intro m r D hm hr hrm hd _ a ha c hc h
    exact reverse_test safe hm hr hrm hd a ha 1 odd_one c hc (by simpa using h)
  · intro m r D hm hr hrm hd _ a ha n _ _ ho _ c hc h
    exact reverse_test safe hm hr hrm hd a ha n ho c hc h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099120.main := by
  intro first higher k hk e
  obtain ⟨m,r,c,D,z,hm,hr,hrm,hc,hd,s,hz,hf,he,l,u⟩ := extract hk e
  have eq : (2*(k:ℤ)+1)^2 - 4*r^2*D*(z:ℤ)^2 = 1 := by
    zify at he
    linear_combination 4*he
  let b : Solution₁ (4*(r:ℤ)^2*D) := Solution₁.mk (2*(k:ℤ)+1) z eq
  have bx : 1 < b.x := by change 1 < 2*(k:ℤ)+1;omega
  have byp : 0 ≤ b.y := by change 0 ≤ (z:ℤ);omega
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare (d_pos_of_one_lt_x bx)
    (d_nonsquare_of_one_lt_x bx)
  obtain ⟨n,hn⟩ := ha.eq_pow_of_nonneg (by omega : 0 < b.x) byp
  have X : (a^n).x = 2*(k:ℤ)+1 := by rw [←hn];rfl
  have L : ¬ 2*(r:ℤ) ∣ (a^n).x-1 := by
    rw [X,add_sub_cancel_right]
    exact fun d => l (Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp d))
  have U : ¬ 2*(r:ℤ) ∣ (a^n).x+1 := by
    rw [X,show 2*(k:ℤ)+1+1 = 2*((k+1:ℕ):ℤ) by push_cast;ring]
    exact fun d => u (Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp d))
  have ho : Odd n := Nat.not_even_iff_odd.mp (fun he => L (even_pow a he))
  have Y : (a^n).y.natAbs = z := by rw [←hn];exact Int.natAbs_natCast z
  rw [←Y] at hf
  obtain ⟨i,t,oi,sm,ct,ht⟩ := drop a ha n ho c hc hf
  have sign : (2*(r:ℤ) ∣ a.x-1) ∨ (2*(r:ℤ) ∣ a.x+1) := by
    by_cases hi : i=1
    · subst i
      rw [pow_one] at ht
      exact first m r D hm hr hrm hd s a ha t ct ht
    · have hi3 : 3 ≤ i := by obtain ⟨j,hj⟩ := oi;omega
      exact higher m r D hm hr hrm hd s a ha i hi3 (cutoff a ha i oi.pos ht) oi sm t ct ht
  have dx := (odd_pow a ha.x_pos ha.2.1 ho).1
  rcases sign with h|h
  · apply L
    simpa only [sub_add_sub_cancel] using dvd_add dx h
  · apply U
    rw [show (a^n).x+1 = ((a^n).x-a.x)+(a.x+1) by ring]
    exact dvd_add dx h
end OMA.R_oeis_a099120_R3

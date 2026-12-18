import OMAStatements.S_oeis_a343862
import Mathlib

/-! A343862. A bounded multiplier from split binary quadratic forms, followed by descent.
Credit: @sknowledge1. The scaling and square-division arguments follow reduction R1 by Orion.
-/

namespace OMA.R_oeis_a343862_R2

open OMA.S_oeis_a343862

/-- Above the elementary range, replace a primitive even multiplier by an odd one.
The new multiplier may increase, but stays within the uniform bound. -/
def H1 : Prop := ∀ p k x y z : ℕ, p.Prime → 10^24 < p →
    0 < k → k ≤ 10^26 → k % 2 = 0 → Nat.gcd (Nat.gcd x y) z = 1 →
    ¬ p ∣ z → P (p*k) x y z →
    ∃ j X Y Z : ℕ, j % 2 = 1 ∧ j ≤ 10^26 ∧ ¬ p ∣ Z ∧ P (p*j) X Y Z

/-- Strict descent for primitive odd multipliers in a finite range. -/
def H2 : Prop := ∀ p k x y z : ℕ, p.Prime → 2 < p →
    1 < k → k ≤ 10^26 → k % 2 = 1 → Nat.gcd (Nat.gcd x y) z = 1 →
    ¬ p ∣ z → P (p*k) x y z →
    ∃ j X Y Z : ℕ, j % 2 = 1 ∧ j < k ∧ ¬ p ∣ Z ∧ P (p*j) X Y Z

/-- An odd square-class relation guarantees a split form at every prime. -/
lemma splitting_pair (p : ℕ) [Fact p.Prime] :
    ∃ a b : ℕ, 0 < a ∧ a ≤ 79 ∧ 0 < b ∧ b ≤ 42 ∧
      let A := a+b
      let B := a*b
      let D := 5*b^2+10*a^2
      ¬ IsSquare (B^2+A^2*D) ∧ IsSquare ((B^2+A^2*D : ℕ) : ZMod p) := by
  have choose (a b d : ℕ) (ha : 0<a ∧ a≤79) (hb : 0<b ∧ b≤42)
      (hd : (a*b)^2+(a+b)^2*(5*b^2+10*a^2)=d)
      (hn : ¬ IsSquare d) (hm : IsSquare (d : ZMod p)) :
      ∃ a b : ℕ, 0 < a ∧ a ≤ 79 ∧ 0 < b ∧ b ≤ 42 ∧
        let A := a+b
        let B := a*b
        let D := 5*b^2+10*a^2
        ¬ IsSquare (B^2+A^2*D) ∧ IsSquare ((B^2+A^2*D : ℕ) : ZMod p) := by
    exact ⟨a,b,ha.1,ha.2,hb.1,hb.2,hd ▸ hn,hd ▸ hm⟩
  by_cases h₁ : IsSquare ((2266:ℕ) : ZMod p)
  · exact choose 1 4 2266 (by decide) (by decide) (by decide) (by decide +kernel) h₁
  by_cases h₂ : IsSquare ((1853621:ℕ) : ZMod p)
  · exact choose 3 23 1853621 (by decide) (by decide) (by decide) (by decide +kernel) h₂
  by_cases h₃ : IsSquare ((52309:ℕ) : ZMod p)
  · exact choose 8 1 52309 (by decide) (by decide) (by decide) (by decide +kernel) h₃
  by_cases h₄ : IsSquare ((16308869:ℕ) : ZMod p)
  · exact choose 9 37 16308869 (by decide) (by decide) (by decide) (by decide +kernel) h₄
  by_cases h₅ : IsSquare ((1053887554:ℕ) : ZMod p)
  · exact choose 79 42 1053887554 (by decide) (by decide) (by decide) (by decide +kernel) h₅
  exfalso
  have v₁ := (legendreSym.eq_neg_one_iff' p).mpr h₁
  have v₂ := (legendreSym.eq_neg_one_iff' p).mpr h₂
  have v₃ := (legendreSym.eq_neg_one_iff' p).mpr h₃
  have v₄ := (legendreSym.eq_neg_one_iff' p).mpr h₄
  have v₅ := (legendreSym.eq_neg_one_iff' p).mpr h₅
  have identity : (2266:ℤ)*1853621*52309*16308869*1053887554 = 1943290341148618^2 := by norm_num
  have eq := congrArg (legendreSym p) identity
  simp only [pow_two,legendreSym.mul] at eq
  norm_num at v₁ v₂ v₃ v₄ v₅
  rw [v₁,v₂,v₃,v₄,v₅] at eq
  nlinarith [sq_nonneg (legendreSym p 1943290341148618)]

private lemma short_vector (p M K : ℕ) [Fact p.Prime] (hm : M<p)
    (hcard : p < (M+1)*(K+1)) (t : ZMod p) :
    ∃ w v : ℤ, |w| ≤ M ∧ 0<v ∧ v≤K ∧ (w:ZMod p)=t*(v:ZMod p) := by
  let f (x : Fin (M+1) × Fin (K+1)) : ZMod p := (x.1.val:ZMod p) - t*x.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (M+1) × Fin (K+1)) := by simpa using hcard
  obtain ⟨i,j,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  change (i.1.val:ZMod p) - t*i.2.val = (j.1.val:ZMod p) - t*j.2.val at eq
  have diff : i.2 ≠ j.2 := by
    intro h
    rw [h] at eq
    have e : (i.1.val:ZMod p)=(j.1.val:ZMod p) := by linear_combination eq
    have val := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : i.1.val<p), ZMod.val_natCast_of_lt (by omega : j.1.val<p)] at val
    exact hne (Prod.ext (Fin.ext val) h)
  have build (i j : Fin (M+1) × Fin (K+1)) (lt : j.2 < i.2)
      (e : (i.1.val:ZMod p) - t*i.2.val = (j.1.val:ZMod p) - t*j.2.val) :
      ∃ w v : ℤ, |w| ≤ M ∧ 0<v ∧ v≤K ∧ (w:ZMod p)=t*(v:ZMod p) := by
    refine ⟨(i.1.val:ℤ)-j.1.val,(i.2.val:ℤ)-j.2.val,?_,?_,?_,?_⟩
    · rw [abs_le]; constructor <;> omega
    · change j.2.val < i.2.val at lt; omega
    · omega
    · push_cast; linear_combination e
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact build j i lt eq.symm
  · exact build i j gt eq

private lemma nonsquare_ratio {d : ℕ} (hd : ¬ IsSquare d) {x v : ℤ} (hv : 0<v) :
    x^2 ≠ (d:ℤ)*v^2 := by
  intro eq
  have hh := congrArg Int.natAbs eq
  simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hh
  have dv : v.natAbs ∣ x.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (hh ▸ dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := dv
  rw [hk,mul_pow,mul_comm d] at hh
  have e := Nat.eq_of_mul_eq_mul_left (show 0<v.natAbs^2 by
    have := Int.natAbs_pos.mpr hv.ne'; positivity) hh
  exact hd ⟨k,by simpa only [pow_two] using e.symm⟩

/-- Find a root vector in a positive sector using a rectangular pigeonhole bound. -/
theorem sector (p A B D : ℕ) [Fact p.Prime] (large : 10^24 < p)
    (hA : 0<A ∧ A≤121) (hB : B≤3318) (hD : D≤71230)
    (ns : ¬ IsSquare (B^2+A^2*D)) (split : IsSquare ((B^2+A^2*D:ℕ):ZMod p)) :
    ∃ u v : ℕ, 0<v ∧ 299*v ≤ u ∧ u ≤ 301*v ∧ 301*v<p ∧ v^2 ≤ 4*10^12*p ∧
        (A:ZMod p)*((u:ZMod p)^2-D*v^2)+2*B*u*v=0 := by
  obtain ⟨s,hs⟩ := split
  have Az : (A:ZMod p) ≠ 0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff A p).mp hz
    have := Nat.le_of_dvd hA.1 dv
    omega
  let r : ZMod p := (s-B)/A
  have root : (A:ZMod p)*(r^2-D)+2*B*r=0 := by
    have e : (B:ZMod p)^2+(A:ZMod p)^2*D=s^2 := by simpa [pow_two] using hs
    dsimp [r]
    field_simp
    linear_combination -e
  let m := (p/10^12).sqrt
  let K := 10^12*(m+1)
  have hlo : 10^12*m^2 ≤ p := by
    have h := Nat.sqrt_le (p/10^12)
    change m*m ≤ p/10^12 at h
    have := (Nat.le_div_iff_mul_le (by decide : 0<10^12)).mp h
    simpa [pow_two,mul_comm,mul_assoc,mul_left_comm] using this
  have hhi : p < 10^12*(m+1)^2 := by
    have h := Nat.lt_succ_sqrt (p/10^12)
    change p/10^12 < (m+1)*(m+1) at h
    have := (Nat.div_lt_iff_lt_mul (by decide : 0<10^12)).mp h
    simpa [pow_two,mul_comm,mul_assoc,mul_left_comm] using this
  have mpos : 0 < m := by
    by_contra! h
    have mz : m=0 := by omega
    rw [mz] at hhi
    norm_num at hhi large
    omega
  have msmall : m < p := by nlinarith [Nat.le_mul_self m]
  have hc : p < (m+1)*(K+1) := by dsimp [K]; nlinarith only [hhi]
  obtain ⟨w,v,hw,hv,hvK,rel⟩ := short_vector p m K msmall hc (r-300)
  let u : ℤ := 300*v+w
  have uv : (u:ZMod p)=r*(v:ZMod p) := by dsimp [u]; push_cast; rw [rel]; ring
  let F : ℤ := (A:ℤ)*(u^2-D*v^2)+2*B*u*v
  have div : (p:ℤ) ∣ F := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [F]; push_cast; rw [uv]; linear_combination (v:ZMod p)^2 * root
  have ne : F ≠ 0 := by
    intro h
    apply nonsquare_ratio ns hv (x := (A:ℤ)*u+B*v)
    push_cast
    dsimp [F] at h
    linear_combination (A:ℤ)*h
  have wlim := abs_le.mp hw
  have bigger : (m:ℤ) < v := by
    by_contra! vsmall
    have ub : |u| ≤ 301*m := by
      rw [abs_le]; dsimp [u]; constructor <;> omega
    have av : |v| ≤ (m:ℤ) := by rwa [abs_of_pos hv]
    have bound : |F| ≤ (121:ℤ)*((301*m)^2+71230*m^2)+2*3318*(301*m)*m := by
      dsimp [F]
      calc
        _ ≤ |(A:ℤ)| * (|u|^2+|(D:ℤ)| * |v|^2)+2*|(B:ℤ)| * |u| * |v| := by
          have sub := abs_sub_le (u^2) 0 ((D:ℤ)*v^2)
          simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_pow] at sub
          have add := abs_add_le ((A:ℤ)*(u^2-D*v^2)) (2*(B:ℤ)*u*v)
          simp only [abs_mul,show |(2:ℤ)| = 2 by decide] at add
          exact add.trans (by gcongr)
        _ ≤ _ := by
          simp only [abs_of_nonneg (Int.natCast_nonneg _)]
          gcongr <;> first | assumption | exact_mod_cast hA.2 | exact_mod_cast hD | exact_mod_cast hB | omega
    have low : (p:ℤ) ≤ |F| := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr div)
    have bigM : (10:ℤ)^12*(m:ℤ)^2 ≤ p := by exact_mod_cast hlo
    nlinarith [sq_pos_of_pos (show 0<(m:ℤ) by exact_mod_cast mpos)]
  have sides : 299*v ≤ u ∧ u ≤ 301*v := by dsimp [u]; omega
  have pos : 0<u := by omega
  have vsq : v^2 ≤ (4:ℤ)*10^12*p := by
    have lo : (10:ℤ)^12*(m:ℤ)^2 ≤ p := by exact_mod_cast hlo
    have k : v ≤ (10:ℤ)^12*(m+1) := by exact_mod_cast hvK
    have sq := sq_le_sq' (show -((10:ℤ)^12*(m+1))≤v by omega) k
    have extra := mul_nonneg (show (0:ℤ)≤ m by positivity) (show 0≤(m:ℤ)-1 by omega)
    nlinarith only [sq,lo,extra,show (1:ℤ)≤ m by omega]
  have vsmall : 301*v < p := by
    by_contra! h
    have pbig : (10:ℤ)^24 < p := by exact_mod_cast large
    have sq := sq_le_sq' (show -(301*v)≤(p:ℤ) by omega) h
    nlinarith only [sq,vsq,mul_pos (show 0<(p:ℤ) by positivity) (show 0<(p:ℤ)-10^24 by omega)]
  refine ⟨u.toNat,v.toNat,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · zify; simpa [Int.toNat_of_nonneg hv.le] using vsq
  · have Fz := (ZMod.intCast_zmod_eq_zero_iff_dvd F p).mpr div
    dsimp [F] at Fz
    push_cast at Fz
    have cast (k:ℤ) (hk : 0≤k) : (k.toNat : ZMod p) = (k : ZMod p) := by
      simpa only [Int.cast_natCast] using congrArg (fun z:ℤ => (z:ZMod p)) (Int.toNat_of_nonneg hk)
    simpa only [cast u pos.le,cast v hv.le] using Fz



/-- A uniform bound on an auxiliary multiplier. The last coordinate is nonzero
modulo p, so removing any common coordinate factor preserves divisibility by p. -/
theorem bounded_multiple (p : ℕ) (hp : p.Prime) :
    ∃ k x y z : ℕ, 0<k ∧ k≤10^26 ∧ ¬p ∣ z ∧ P (p*k) x y z := by
  by_cases small : p ≤ 10^24
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    let y := 11*m^2+22*m+10
    let x := 22*m^2+58*m+38
    let k := 44*m+58
    refine ⟨k,x,y,y,by dsimp [k]; omega,by dsimp [k]; omega,?_,?_⟩
    · intro d
      have e : 11*(m+1)^2=y+1 := by dsimp [y]; ring
      have dvd : m+1 ∣ y+1 := e ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
      exact hp.not_dvd_one ((Nat.dvd_add_right d).mp dvd)
    · refine ⟨by dsimp [x]; positivity,by dsimp [y]; positivity,by dsimp [y]; positivity,
        ⟨y*(77*m^2+198*m+128),?_⟩,?_⟩ <;> dsimp [x,y,k] <;> ring
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ha,ha',hb,hb',hn,hs⟩ := splitting_pair p
  let A := a+b
  let B := a*b
  let D := 5*b^2+10*a^2
  have hA : 0<A ∧ A≤121 := by dsimp [A]; omega
  have hB : B≤3318 := Nat.mul_le_mul ha' hb'
  have hD : D≤71230 := by dsimp [D]; nlinarith [Nat.pow_le_pow_left ha' 2,Nat.pow_le_pow_left hb' 2]
  obtain ⟨u,v,hv,lo,hi,lt,vsq,zero⟩ := sector p A B D (by omega) hA hB hD hn hs
  have gap : D*v^2 < u^2 := by
    have le := Nat.mul_le_mul_right (v^2) hD
    have sq := Nat.pow_le_pow_left lo 2
    nlinarith only [le,sq,show 0<v^2 by positivity]
  let V := u^2-D*v^2
  have eqV : V+D*v^2=u^2 := Nat.sub_add_cancel gap.le
  have hV : 0<V := Nat.sub_pos_of_lt gap
  let z := 2*B*u*v
  let N := A*V+z
  have pN : p ∣ N := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [N,V,z]
    push_cast [Nat.cast_sub gap.le]
    exact zero
  obtain ⟨k,hk⟩ := pN
  have hBpos : 0<B := Nat.mul_pos ha hb
  have hu : 0<u := by omega
  have hz : 0<z := by dsimp [z]; positivity
  have pos : 0<N := by dsimp [N]; omega
  have hpk : ¬p ∣ z := by
    dsimp only [z]
    intro dd
    rcases hp.dvd_mul.mp dd with dd | dd
    · rcases hp.dvd_mul.mp dd with dd | dd
      · have := Nat.le_of_dvd (show 0<2*B by positivity) dd; omega
      · have := Nat.le_of_dvd hu dd; omega
    · have := Nat.le_of_dvd hv dd; omega
  have Nbound : N ≤ 10^26*p := by
    calc
      N ≤ 121*((301*v)^2)+2*3318*(301*v)*v := by
        dsimp only [N,z]
        gcongr
        · exact hA.2
        · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hi 2)
      _ ≤ _ := by nlinarith only [vsq,show 0≤p by omega]
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos)
  refine ⟨k,a*V,b*V,z,kp,?_,hpk,?_⟩
  · exact Nat.le_of_mul_le_mul_left (by simpa [hk,mul_comm] using Nbound : p*k≤p*10^26) hp.pos
  · refine ⟨Nat.mul_pos ha hV,Nat.mul_pos hb hV,hz,
        ⟨B*V*(u^2+D*v^2),?_⟩,?_⟩
    · dsimp only [z,B,D] at *
      have diff : V^2 + 4*((5*b^2+10*a^2)*v^2)*u^2 =
          (u^2+(5*b^2+10*a^2)*v^2)^2 := by rw [←eqV]; ring
      linear_combination (a*b*V)^2 * diff
    · rw [←hk]; dsimp [N,A]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f01f9d83fd25ec6461ffea218a2a4c4a282f5e79/reductions/oeis-a343862.R1.lean
lemma divide_square {g X Y Z t : ℕ} (hg : 0<g)
    (eq : (g*X)^2*(g*Y)^2+5*(g*Y)^2*(g*Z)^2+10*(g*Z)^2*(g*X)^2=t^2) :
    IsSquare (X^2*Y^2+5*Y^2*Z^2+10*Z^2*X^2) := by
  let F := X^2*Y^2+5*Y^2*Z^2+10*Z^2*X^2
  have e : (g^2)^2*F=t^2 := by dsimp [F]; convert eq using 1 <;> ring
  obtain ⟨s,hs⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show (g^2)^2 ∣ t^2 from ⟨F,e.symm⟩)
  rw [hs, mul_pow] at e
  exact ⟨s, by simpa only [F, pow_two] using Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos hg _) _) e⟩

/-- Removing a common factor preserves the prime in the perimeter. -/
private lemma normalize {p k x y z : ℕ} (hp : p.Prime) (hzp : ¬ p ∣ z)
    (h : P (p*k) x y z) :
    ∃ j X Y Z : ℕ, 0 < j ∧ j ∣ k ∧ Nat.gcd (Nat.gcd X Y) Z = 1 ∧
      ¬ p ∣ Z ∧ P (p*j) X Y Z := by
  obtain ⟨hx,hy,hz,⟨w,hw⟩,per⟩ := h
  let g := Nat.gcd (Nat.gcd x y) z
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hz
  obtain ⟨X,ex⟩ := (show g ∣ x from (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
  obtain ⟨Y,ey⟩ := (show g ∣ y from (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))
  obtain ⟨Z,ez⟩ := (show g ∣ z from Nat.gcd_dvd_right ..)
  have e : g*(X+Y+Z) = p*k := by simpa [mul_add, ←ex, ←ey, ←ez] using per
  have pn : ¬p ∣ g := fun d => hzp (ez ▸ dvd_mul_of_dvd_left d _)
  obtain ⟨j,ej⟩ := (hp.dvd_mul.mp (show p ∣ g*(X+Y+Z) from e ▸ dvd_mul_right _ _)).resolve_left pn
  have kj : k=g*j := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [←e,ej]; ring
  have primitive : Nat.gcd (Nat.gcd X Y) Z = 1 := by
    have hh : g * Nat.gcd (Nat.gcd X Y) Z = g := by
      conv_rhs => dsimp only [g]; rw [ex,ey,ez,Nat.gcd_mul_left,Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left gp (by simpa using hh : g*Nat.gcd (Nat.gcd X Y) Z=g*1)
  have Xp := Nat.pos_of_mul_pos_left (ex ▸ hx)
  have Yp := Nat.pos_of_mul_pos_left (ey ▸ hy)
  have Zp := Nat.pos_of_mul_pos_left (ez ▸ hz)
  refine ⟨j,X,Y,Z,Nat.pos_of_mul_pos_left (ej ▸ (show 0<X+Y+Z by omega)),
    kj ▸ dvd_mul_left _ _, primitive,(fun d => hzp (ez ▸ dvd_mul_of_dvd_right d _)),Xp,Yp,Zp,?_,ej⟩
  apply divide_square gp (t := w)
  rw [←ex,←ey,←ez,pow_two w]; exact hw

/-- A direct conic family has odd multiplier 22p+7. -/
private lemma small_odd {p : ℕ} (hp : p.Prime) (h : 2<p) (small : p≤10^24) :
    ∃ k x y z : ℕ, k%2=1 ∧ k≤10^26 ∧ ¬p ∣ z ∧ P (p*k) x y z := by
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  let x := 44*t^2+58*t+19
  let y := 22*t^2+22*t+5
  let k := 44*t+29
  refine ⟨k,x,y,y,by dsimp [k]; omega,by dsimp [k]; omega,?_,?_⟩
  · intro d
    have e : 11*p^2 = 2*y+1 := by rw [ht]; dsimp [y]; ring
    have dv : p ∣ 2*y+1 := e ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right d 2)).mp dv)
  · refine ⟨by dsimp [x]; positivity,by dsimp [y]; positivity,by dsimp [y]; positivity,
      ⟨y*(154*t^2+198*t+64),?_⟩,?_⟩
    · dsimp [x,y]; ring
    · rw [ht]; dsimp [x,y,k]; ring

private lemma prime_rep (one : H1) (two : H2) (p : ℕ) (hp : p.Prime) (big : 2<p) :
    ∃ x y z, P p x y z := by
  have oddStart : ∃ k x y z : ℕ, k%2=1 ∧ k≤10^26 ∧ ¬p ∣ z ∧ P (p*k) x y z := by
    by_cases small : p≤10^24
    · exact small_odd hp big small
    obtain ⟨k,x,y,z,hk,bound,hz,h⟩ := bounded_multiple p hp
    obtain ⟨j,X,Y,Z,hj,dv,primitive,np,h'⟩ := normalize hp hz h
    have jb := (Nat.le_of_dvd hk dv).trans bound
    by_cases jo : j%2=1
    · exact ⟨j,X,Y,Z,jo,jb,np,h'⟩
    exact one p j X Y Z hp (by omega) hj jb (by omega) primitive np h'
  obtain ⟨k,x,y,z,odd,bound,np,rep⟩ := oddStart
  induction k using Nat.strong_induction_on generalizing x y z with
  | h k ih =>
    obtain ⟨j,X,Y,Z,jp,d,prim,nz,rep'⟩ := normalize hp np rep
    have jk := Nat.le_of_dvd (by omega : 0<k) d
    have jo : j%2=1 := by
      by_contra! he
      have dj : 2 ∣ j := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.mod_eq_zero_of_dvd (dj.trans d)
      omega
    by_cases unit : j=1
    · exact ⟨X,Y,Z,by simpa [unit] using rep'⟩
    obtain ⟨m,A,B,C,mo,ml,mc,mr⟩ := two p j X Y Z hp big (by omega) (by omega) jo prim nz rep'
    exact ih m (by omega) A B C mo (by omega) mc mr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f01f9d83fd25ec6461ffea218a2a4c4a282f5e79/reductions/oeis-a343862.R1.lean
lemma lift_rep {m x y z : ℕ} (h : P m x y z) {k : ℕ} (hk : 0<k) :
    P (k*m) (k*x) (k*y) (k*z) := by
  obtain ⟨hx,hy,hz,⟨s,hs⟩,per⟩ := h
  refine ⟨Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ⟨k^2*s, ?_⟩, ?_⟩
  · calc
      _ = k^4*(x^2*y^2+5*y^2*z^2+10*z^2*x^2) := by ring
      _ = _ := by rw [hs]; ring
  · rw [← per]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343862.main := by
  intro one two
  have rep (n : ℕ) (hn : 2<n) : ∃ x y z, P n x y z := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
      have kpos : 0<k := by
        by_contra! h
        obtain rfl : k=0 := by omega
        simp at hk
        omega
      by_cases eq : p=2
      · subst p
        by_cases small : k=2
        · rw [hk, small]
          exact ⟨2,1,1,by exact ⟨by decide,by decide,by decide,⟨7,by decide⟩,by decide⟩⟩
        obtain ⟨x,y,z,h⟩ := ih k (by omega) (by omega)
        rw [hk]; exact ⟨2*x,2*y,2*z,lift_rep h (by decide)⟩
      · have := hp.two_le
        obtain ⟨x,y,z,h⟩ := prime_rep one two p hp (by omega)
        rw [hk, Nat.mul_comm p k]
        exact ⟨k*x,k*y,k*z,lift_rep h kpos⟩
  intro n hn
  obtain ⟨x,y,z,h⟩ := rep n hn
  apply (Set.ncard_pos _).mpr ⟨(x,y,z),h⟩
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨i,j,k⟩ hk
  obtain ⟨_,_,_,_,e⟩ := hk
  change i+j+k=n at e
  exact ⟨by change i ≤ n; omega, by change j ≤ n; omega, by change k ≤ n; omega⟩

end OMA.R_oeis_a343862_R2

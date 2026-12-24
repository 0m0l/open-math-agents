import OMAReductions.R_oeis_a075791_R1
import Mathlib
/-!
Gap 90 in OEIS A075791. Credit @Deldor14.
The statement by @Cameron-Lyons and the prime-exponent normalization
in PR #250145 lead to u²−10 = 3^(q−2) v^q.
Choose U = ±u congruent to 1 modulo 3. Multiplication by 1+√10 gives
z = (U+10)+(U+1)√10 of norm −(3v)^q. Its conjugate is coprime to it.
An aligned norm factor therefore divides to the full q-th power,
without a unique factorization assumption in ℤ[√10].
Mathlib's Pell.IsFundamental.eq_zpow_or_neg_zpow reduces the remaining
unit to one of q twists by 19+6√10. The resulting Thue equations
are the open part. A safe auxiliary prime can exclude all twists
at a given exponent by checking 89, 90 and 91. Source https://oeis.org/A075791
-/
namespace Gap90
open Zsqrtd
theorem modFive (d x : ℤ) {q : ℕ} (odd : Odd q) (ne : ¬5 ∣ d)
    (eq : d^q = x^2-90) : d%5=1 ∨ d%5=4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨k,hk⟩ := odd
  have check : ∀ a b c : ZMod 5, b ≠ 0 → a*b^2=c^2 → a ≠ 0 → a=1 ∨ a=4 := by decide +kernel
  have nd : (d : ZMod 5) ≠ 0 := by
    intro h
    exact ne (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have he : (d:ZMod 5)*((d:ZMod 5)^k)^2=(x:ZMod 5)^2 := by
    have H := congrArg (fun m : ℤ => (m:ZMod 5)) eq
    rw [hk,mul_comm 2,pow_succ',pow_mul] at H
    push_cast at H
    rwa [show (90:ZMod 5)=0 by decide,sub_zero] at H
  rcases check _ _ _ (pow_ne_zero k nd) he nd with h|h
  · have H : (5:ℤ) ∣ d-1 := by
      have hh : ((d-1:ℤ):ZMod 5) = 0 := by push_cast;rw [h,sub_self]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    omega
  · have H : (5:ℤ) ∣ d-4 := by
      have hh : ((d-4:ℤ):ZMod 5) = 0 := by push_cast;rw [h,sub_self]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    omega

theorem primitive (U d : ℤ) (q : ℕ) (hq : 0 < q)
    (h3 : U % 3 = 1) (h2 : Odd d) (h5 : ¬5 ∣ d) (eq : d^q = (3*U)^2-90) :
    let z : ℤ√10 := ⟨U+10,U+1⟩
    IsCoprime z.im d ∧ IsCoprime d (2*z.re) := by
  intro z
  let A := U+10
  let B := U+1
  have norm : A^2 - 10*B^2 = -(d^q) := by rw [eq];dsimp [A,B];ring
  have cop (p : ℕ) (hp : p.Prime) (x : ℤ) (h : ¬ (p:ℤ) ∣ x) : IsCoprime (p:ℤ) x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr ((mt Int.natCast_dvd.mpr h))
  have c3 : IsCoprime (3:ℤ) B := cop 3 (by decide) B (by dsimp [B];omega)
  have c2 : IsCoprime (2:ℤ) d := cop 2 (by decide) d (by obtain ⟨t,ht⟩ := h2;omega)
  have c5 : IsCoprime (5:ℤ) d := cop 5 (by decide) d (by simpa using h5)
  have c10 : IsCoprime (10:ℤ) d := by simpa using c2.mul_left c5
  have pair : IsCoprime A B := by
    rw [show A=3^2+B*1 by dsimp [A,B];ring]
    exact c3.pow_left.add_mul_left_left _
  have db : d ∣ d^q := dvd_pow_self _ hq.ne'
  have cb : IsCoprime B d := by
    apply IsCoprime.of_isCoprime_of_dvd_right _ (dvd_neg.mpr db)
    rw [← norm,show A^2 - 10*B^2 = A^2-(10*B)*B by ring,IsCoprime.sub_mul_right_right_iff]
    exact pair.symm.pow_right
  have ca : IsCoprime A d := by
    have c : IsCoprime (10*B^2) d := c10.mul_left cb.pow_left
    have ca2 : IsCoprime (A*A) d := by
      rw [←sq,sub_eq_iff_eq_add.mp norm]
      obtain ⟨t,ht⟩ := db
      rw [ht,show -(d*t)+10*B^2 = 10*B^2 + d*(-t) by ring]
      exact c.add_mul_left_left _
    exact ca2.of_mul_left_left
  exact ⟨cb,(c2.mul_left ca).symm⟩
end Gap90

namespace Gap90
theorem orient {u v q : ℕ} (hv : 0 < v) (ov : Odd v) (hq : q.Prime) (oq : Odd q)
    (hu : u^2=3^(q-2)*v^q+10) :
    ∃ U d : ℤ, 3 ≤ d ∧ 3 ∣ d ∧ Odd d ∧ ¬ 5 ∣ d ∧ U % 3 = 1 ∧ d^q = (3*U)^2-90 := by
  have q3 : 3 ≤ q := by have := hq.two_le; obtain ⟨k,hk⟩ := oq; omega
  have dq : 3 ∣ 3^(q-2) := dvd_pow_self _ (by omega)
  have no3 : ¬ 3 ∣ u := by
    intro h
    have d := dvd_pow_self u (by decide : (2:ℕ)≠0)
    have du := h.trans d
    have dp := dvd_mul_of_dvd_left dq (v^q)
    omega
  let d : ℤ := 3 * v
  have base : d^q = (3*(u:ℤ))^2-90 := by
    have e : (u:ℤ)^2=3^(q-2)*(v:ℤ)^q+10 := by exact_mod_cast hu
    have p : (3:ℤ)^q=3^2*3^(q-2) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    dsimp [d]
    rw [mul_pow,p];linear_combination -9*e
  have no5 : ¬ 5 ∣ d := by
    intro h
    have he : (25:ℤ) ∣ d^q :=
      (show (5:ℤ)^2 ∣ d^2 from pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow _ hq.two_le)
    have h5 : (5:ℤ) ∣ (3*(u:ℤ))^2 := by omega
    have p5 : Prime (5:ℤ) := by norm_num
    have hx : (25:ℤ) ∣ (3*(u:ℤ))^2 := pow_dvd_pow_of_dvd (p5.dvd_of_dvd_pow h5) 2
    omega
  have od : Odd d := (by decide : Odd (3:ℤ)).mul (by exact_mod_cast ov)
  obtain ⟨U,mod3,sq⟩ : ∃ U : ℤ, U%3=1 ∧ U^2=(u:ℤ)^2 := by
    by_cases h : (u:ℤ)%3=1
    · exact ⟨u,h,rfl⟩
    · exact ⟨-(u:ℤ),by omega,neg_sq _⟩
  refine ⟨U,d,by dsimp [d];omega,⟨v,rfl⟩,od,no5,mod3,?_⟩
  rw [base,mul_pow,mul_pow,sq]
end Gap90

namespace Gap90
open Zsqrtd
theorem aligned (z : ℤ√10) (d : ℤ) (hd : 4 ≤ d)
    (div : d ∣ z.norm)
    (co : IsCoprime z.im d)
    (short : ∀ c : ℤ, d ∣ c^2-10 → ∃ a b : ℤ, a^2-10*b^2 = -d ∧ d ∣ a-c*b) :
    ∃ w : ℤ√10, w.norm = -d ∧ w ∣ z := by
  obtain ⟨r,s,eu⟩ := co
  let c := z.re * r
  have hc : z.re ≡ c*z.im [ZMOD d] := by
    refine Int.modEq_iff_dvd.mpr ⟨-z.re*s,?_⟩
    dsimp [c]; linear_combination z.re * eu
  have dz : z.re^2 ≡ 10*z.im^2 [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show 10*z.im^2-z.re^2 = -z.norm by rw [norm_def]; ring]
    exact dvd_neg.mpr div
  have root : d ∣ c^2-10 := by
    have e := dz.symm.trans (hc.pow 2)
    have h := e.dvd
    rw [show (c*z.im)^2 - 10*z.im^2 = (c^2-10)*z.im^2 by ring] at h
    exact (show IsCoprime d z.im from ⟨s,r,by rw [add_comm]; exact eu⟩).pow_right.dvd_of_dvd_mul_right h
  obtain ⟨a,b,hn,ha⟩ := short c root
  let w : ℤ√10 := ⟨a,b⟩
  have hw : w.norm = -d := by rw [norm_def]; change a*a-10*b*b= -d; nlinarith
  refine ⟨w,hw,?_⟩
  have eq := Int.modEq_iff_dvd.mpr ha
  have i : d ∣ a*z.im-b*z.re := by
    apply Int.modEq_iff_dvd.mp
    exact (hc.mul_left b).trans (by rw [show b*(c*z.im)=c*b*z.im by ring];exact eq.mul_right _)
  have f : d ∣ a*z.re-10*b*z.im := by
    apply Int.modEq_iff_dvd.mp
    calc
      10*b*z.im ≡ c^2*b*z.im [ZMOD d] := ((Int.modEq_iff_dvd.mpr root).mul_right b).mul_right _
      _ = c*b*(c*z.im) := by ring
      _ ≡ a*z.re [ZMOD d] := eq.mul hc.symm
  obtain ⟨x,hx⟩ := f
  obtain ⟨y,hy⟩ := i
  refine ⟨⟨-x,-y⟩,?_⟩
  apply Zsqrtd.eq_of_smul_eq_smul_left (show d ≠ 0 by omega)
  ext
  · simp only [re_mul, im_mul, re_intCast, im_intCast, zero_mul, mul_zero, add_zero,w]
    linear_combination z.re*hn - a*hx - 10*b*hy
  · simp only [re_mul, im_mul, re_intCast, im_intCast, zero_mul, add_zero,w]
    linear_combination z.im*hn - a*hy - b*hx

theorem extract (z w : ℤ√10) (d : ℤ) (q : ℕ) (hd : 4 ≤ d)
    (hn : z.norm = (-d)^q) (co : IsCoprime d (2*z.re))
    (hw : w.norm = -d) (dw : w ∣ z) :
    ∃ e : ℤ√10, e.norm=1 ∧ z = w^q*e := by
  have cop : IsCoprime z (star z) := by
    have c : IsCoprime z.norm (2*z.re) := by rw [hn]; exact co.neg_left.pow_left
    have t : IsCoprime (z*star z) (z*1+star z) := by
      rw [← norm_eq_mul_conj,show z*1+star z = ((2*z.re:ℤ):ℤ√10) by ext <;> simp; ring]
      exact c.map (Int.castRingHom (ℤ√10))
    exact t.of_mul_left_left.of_mul_add_left_right
  have normPow : (w^q).norm = z.norm := by
    change normMonoidHom (w^q) = _
    rw [map_pow,hn,←hw]; rfl
  have dr : w^q ∣ z*star z := by
    rw [← norm_eq_mul_conj,←normPow,norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨e,he⟩ := (cop.of_isCoprime_of_dvd_left dw).pow_left.dvd_of_dvd_mul_right dr
  refine ⟨e,?_,he⟩
  have eq := congrArg Zsqrtd.norm he
  rw [norm_mul,normPow] at eq
  apply mul_left_cancel₀ (show z.norm ≠ 0 by rw [hn];exact pow_ne_zero _ (by omega))
  rw [mul_one,←eq]
end Gap90

namespace Gap90
open Zsqrtd
theorem generate (e : ℤ√10) (he : e.norm = 1) (q : ℕ) (hq : 0 < q) :
    ∃ (j : ℕ) (r : ℤ√10), j < q ∧ r.norm = 1 ∧
      (e = r^q * (⟨19,6⟩ : ℤ√10)^j ∨ e = -(r^q * (⟨19,6⟩ : ℤ√10)^j)) := by
  let G := Pell.Solution₁.mk (d:=10) 19 6 (by norm_num)
  have gen : Pell.IsFundamental G := by
    refine ⟨by decide,by decide,?_⟩
    intro b hb
    change 19 ≤ b.x
    by_contra! h
    have eq := b.prop
    have hy : -5 ≤ b.y ∧ b.y ≤ 5 := by
      constructor <;> by_contra! hh <;> nlinarith
    obtain ⟨hl,hu⟩ := hy
    have chk : ∀ i : Fin 19, ∀ j : Fin 11, 1 < i.val →
        (i.val:ℤ)^2 - 10*((j.val:ℤ)-5)^2 ≠ 1 := by decide +kernel
    have fail := chk ⟨b.x.toNat,by omega⟩ ⟨(b.y+5).toNat,by omega⟩ (by simp;omega)
    simp only [Int.toNat_of_nonneg (show 0 ≤ b.x by omega),Int.toNat_of_nonneg (show 0 ≤ b.y+5 by omega),add_sub_cancel_right] at fail
    exact fail eq
  let E : Pell.Solution₁ 10 := ⟨e, norm_eq_one_iff_mem_unitary.mp he⟩
  obtain ⟨n,hs⟩ := gen.eq_zpow_or_neg_zpow E
  let j := (n % (q:ℤ)).toNat
  have pos : 0 < (q:ℤ) := by omega
  have lo := Int.emod_nonneg n pos.ne'
  have bound := Int.emod_lt_of_pos n pos
  let R := G ^ (n / q)
  have split : G^n = R^q*G^j := by
    have dec : n = (n / (q:ℤ))*(q:ℤ) + (j:ℤ) := by
      dsimp [j]
      rw [Int.toNat_of_nonneg lo,mul_comm,add_comm]
      exact (Int.emod_add_mul_ediv _ _).symm
    rw [dec,zpow_add,zpow_mul,zpow_natCast,zpow_natCast]
  have lift (x : Pell.Solution₁ 10) (m : ℕ) :
      ((x^m : Pell.Solution₁ 10) : ℤ√10) = (x : ℤ√10)^m := by
    induction m with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ m ih => rw [pow_succ,pow_succ,←ih];rfl
  refine ⟨j,R,by dsimp [j];omega,norm_eq_one_iff_mem_unitary.mpr R.property,?_⟩
  rw [split] at hs
  change (E : ℤ√10) = (R : ℤ√10)^q * (G : ℤ√10)^j ∨
    (E : ℤ√10) = -((R : ℤ√10)^q * (G : ℤ√10)^j)
  rw [←lift,←lift]
  rcases hs with h|h
  · left;rw [h];rfl
  · right;rw [h];rfl
end Gap90

namespace Gap90

/-- A safe auxiliary prime leaves only three possible quadratic residues. -/
theorem auxiliary {q : ℕ} (hq : q.Prime) {d x : ℤ} (e : d^q = x^2-90)
    (p : ℕ) (hp : p.Prime) (eq : p=2*q+1) :
    ∃ t ∈ ([89,90,91] : List ℕ), (t : ZMod p)^q ≠ -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have d2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) d2
    have := hq.two_le
    omega
  have F (a : ZMod p) (ha : a ≠ 0) : a^(2*q) = 1 := by
    rw [show 2*q=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  have X : ((x:ZMod p)^2)^q ≠ -1 := by
    rw [←pow_mul]
    by_cases h : (x:ZMod p) = 0
    · rw [h,zero_pow (by have := hq.two_le;omega)]
      simp
    rw [F _ h]
    intro hh
    exact two (by rw [show (2:ZMod p)=1+1 by norm_num,←sub_neg_eq_add,← hh,sub_self])
  have E : (x:ZMod p)^2 = (d:ZMod p)^q+90 := by
    have h := congrArg (fun r : ℤ => (r:ZMod p)) e
    push_cast at h
    exact sub_eq_iff_eq_add.mp h.symm
  rw [E] at X
  by_cases zero : (d:ZMod p) = 0
  · rw [zero,zero_pow hq.ne_zero,zero_add] at X
    exact ⟨90,by simp,by simpa using X⟩
  have H := F _ zero
  rw [mul_comm 2,pow_mul,sq_eq_one_iff] at H
  rcases H with h|h
  · rw [h,show (1:ZMod p)+90=91 by norm_num] at X
    exact ⟨91,by simp,by simpa using X⟩
  · rw [h,show (-1:ZMod p)+90=89 by ring] at X
    exact ⟨89,by simp,by simpa using X⟩

theorem excluded :
    ∀ q ∈ ([11,29,191,743,1049] : List ℕ), (2*q+1).Prime ∧
      ∀ t ∈ ([89,90,91] : List ℕ), (t : ZMod (2*q+1))^q = -1 := by
  have cert : ∀ q ∈ ([11,29,191,743,1049] : List ℕ), (2*q+1).Prime ∧
      ∀ t ∈ ([89,90,91] : List ℕ), (2*q+1) ∣ t^q+1 := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> refine ⟨by norm_num,?_⟩
    all_goals intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    all_goals rcases ht with rfl|rfl|rfl <;> decide +kernel
  intro q hq
  refine ⟨(cert q hq).1,?_⟩
  intro t ht
  have H := (ZMod.natCast_eq_zero_iff (t^q+1) (2*q+1)).mpr ((cert q hq).2 t ht)
  push_cast at H
  exact eq_neg_of_add_eq_zero_left H
end Gap90

namespace OMA.R_oeis_a075791_R1_H2_R1
open Zsqrtd Gap90

/-- A root of 10 modulo d in either square class lifts to an aligned factor
of norm -d. This auxiliary problem does not involve the exponent. -/
def H1 : Prop := ∀ d : ℤ, 4 ≤ d → (d%5=1 ∨ d%5=4) →
  ∀ c : ℤ, d ∣ c^2-10 → ∃ a b : ℤ, a^2-10*b^2 = -d ∧ d ∣ a-c*b

/-- Only q binary forms per prime exponent. The linear functional takes
the value 9, and the specified orientation removes the common factor 3. -/
def H2 : Prop := ∀ q j : ℕ, q.Prime → Odd q → j < q →
  (∀ p : ℕ, p.Prime → p = 2*q+1 →
    ∃ t ∈ ([89,90,91] : List ℕ), (t : ZMod p)^q ≠ -1) →
  ∀ y : ℤ√10, y.norm ≤ -4 → 3 ∣ y.norm → Odd y.norm →
    let z := y^q * (⟨19,6⟩ : ℤ√10)^j
    z.im % 3 = 2 → z.re - z.im ≠ 9

theorem main : H1 → H2 → OMA.R_oeis_a075791_R1.H2 := by
  intro lift exclude u v q _ hv _ ov _ _ hq oq hu
  obtain ⟨U,d,lo,d3,od,ne,h3,eq⟩ := orient hv ov hq oq hu
  have five := modFive d _ oq ne eq
  have hd : 4 ≤ d := by omega
  let z : ℤ√10 := ⟨U+10,U+1⟩
  have norm : z.norm = (-d)^q := by
    rw [oq.neg_pow,eq,norm_def]; dsimp only [z];ring
  obtain ⟨ci,cr⟩ := primitive U d q hq.pos h3 od ne eq
  have div : d ∣ z.norm := by rw [norm,oq.neg_pow];exact dvd_neg.mpr (dvd_pow_self _ hq.ne_zero)
  obtain ⟨w,hw,dw⟩ := aligned z d hd div ci (lift d hd five)
  obtain ⟨e,he,hz⟩ := extract z w d q hd norm cr hw dw
  obtain ⟨j,r,hj,hr,sign⟩ := generate e he q hq.pos
  have hwr : (w*r).norm = -d := by rw [norm_mul,hw,hr,mul_one]
  obtain ⟨y,hy,repr⟩ : ∃ y : ℤ√10, y.norm = -d ∧ z = y^q * (⟨19,6⟩ : ℤ√10)^j := by
    rcases sign with h|h
    · exact ⟨w*r,hwr,by rw [hz,h,mul_pow,mul_assoc]⟩
    · exact ⟨-(w*r),by rwa [norm_neg],by rw [hz,h,oq.neg_pow,mul_pow,neg_mul,mul_neg,mul_assoc]⟩
  have avoid := exclude q j hq oq hj (auxiliary hq eq) y (by omega) (by rw [hy];exact dvd_neg.mpr d3)
    (by rw [hy];exact od.neg)
  dsimp only at avoid
  rw [← repr] at avoid
  exact avoid (by change (U+1)%3=2; omega) (by change U+10-(U+1)=9;ring)

end OMA.R_oeis_a075791_R1_H2_R1

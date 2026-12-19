import OMAReductions.R_OeisA280831_conjecture_R1

-- Reduction OeisA280831.conjecture.R1.H2.R2 of step OeisA280831.conjecture.R1.H2
-- Credit: @nixhound

/-!
# Primitive quadratic forms for Sun's 1680-conjecture

Every useful quartic ray occurs among the triples obtained by dividing
`(1680*a*c³, 1680*c⁴, b*(2*a²+b))` by their common gcd. Completeness follows
by taking `a=x`, `c=y`, `b=r-x²`. This yields a family of binary forms in two
independent variables and removes the quartic square test. Twelve explicit
forms give immediate representations. For example `167=7²+118` and
`239=2²+235`.

No finite list of such forms suffices: for every finite set of coefficients
there are arbitrarily large prime inputs 7 modulo 8 that all its forms miss.
In contrast, every modulus admits a solution of the sum congruence with an
exact integer square in the quartic. Both constructions are proved below. The rational slope u/v defined by
`v² z = u v x² + 420 u² y³` is lossless. The number of inputs n≤X, n≡7 modulo 8,
covered with v≤B is at most ζ(7/6) B^(13/6) X^(11/12), so every fixed
denominator bound misses infinitely many inputs.

The remaining covering questions deal with primes and squarefree composites
after the explicit forms are removed. A square factor in the input is restored
by homogeneity, as in the earlier reduction by @MrSeizy using the parity descent
from @ivillar and @amurthy04.
-/

namespace OMA.R_OeisA280831_conjecture_R1_H2_R2

/- Primitive rational parametrization of the 1680 quartic. -/

open OeisA280831

lemma quartic_primitive {X Y Z R g : ℕ} (hg : 0 < g) (hx : g ∣ X) (hy : g ∣ Y) (hz : g ∣ Z)
    (hr : X^4+1680*Y^3*Z=R^2) :
    ∃ r : ℕ, (X/g)^4+1680*(Y/g)^3*(Z/g)=r^2 := by
  have ex := Nat.mul_div_cancel' hx
  have ey := Nat.mul_div_cancel' hy
  have ez := Nat.mul_div_cancel' hz
  have eqn : (g^2)^2*((X/g)^4+1680*(Y/g)^3*(Z/g)) = R^2 := calc
    _ = (g*(X/g))^4 + 1680*(g*(Y/g))^3*(g*(Z/g)) := by ring
    _ = _ := by rwa [ex,ey,ez]
  have dvd : (g^2)^2 ∣ R^2 := ⟨_,eqn.symm⟩
  obtain ⟨r,rr⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dvd
  refine ⟨r, Nat.eq_of_mul_eq_mul_left (show 0<(g^2)^2 by positivity) ?_⟩
  rw [eqn,rr]; ring

lemma parametric_ray (a b c s w : ℕ) (hc : 0<c) :
    let X := 1680*a*c^3
    let Y := 1680*c^4
    let Z := b*(2*a^2+b)
    let g := (X.gcd Y).gcd Z
    A (w^2+s^2*((X/g)^2+(Y/g)^2+(Z/g)^2)) := by
  intro X Y Z g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ (show 0<Y by dsimp [Y]; positivity))
  have hx : g∣X := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have hy : g∣Y := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  have hz : g∣Z := Nat.gcd_dvd_right ..
  have eqn : X^4+1680*Y^3*Z = (1680^2*c^6*(a^2+b))^2 := by dsimp [X,Y,Z]; ring
  obtain ⟨r,hr⟩ := quartic_primitive hg hx hy hz eqn
  refine ⟨s*(X/g),s*(Y/g),s*(Z/g),w,by ring,s^2*r,?_⟩
  calc
    _ = s^4*((X/g)^4+1680*(Y/g)^3*(Z/g)) := by ring
    _ = _ := by rw [hr]; ring

lemma nonzero_y_of_seven {x y z w n : ℕ} (hn : n%8=7) (hs : n=x^2+y^2+z^2+w^2) : 0<y := by
  by_contra! h
  have tab (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt a (by decide : 0<8); interval_cases a%8 <;> decide
  have h0 : y=0 := by omega
  rw [h0] at hs
  simp at hs
  rw [hs, Nat.add_mod, Nat.add_mod (x^2) (z^2)] at hn
  rcases tab x with h|h|h <;> rcases tab z with i|i|i <;> rcases tab w with l|l|l <;> omega

lemma complete_parametrization {n : ℕ} (hn : n%8=7) (h : A n) :
    ∃ a b c s w : ℕ, 0<c ∧
      let X:=1680*a*c^3
      let Y:=1680*c^4
      let Z:=b*(2*a^2+b)
      let g:=(X.gcd Y).gcd Z
      n=w^2+s^2*((X/g)^2+(Y/g)^2+(Z/g)^2) := by
  obtain ⟨x,y,z,w,hs,r,hr⟩ := h
  have ypos := nonzero_y_of_seven hn hs
  have le : x^2 ≤ r := by
    by_contra! bad
    have := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
    rw [←pow_mul] at this
    norm_num at this
    rw [←pow_two] at hr
    omega
  let b:=r-x^2
  let h0:=1680*y^3
  have h0pos : 0<h0 := by dsimp [h0]; positivity
  have rr : r=x^2+b := by dsimp [b]; omega
  have zEq : b*(2*x^2+b)=h0*z := by dsimp [h0]; rw [rr] at hr; nlinarith only [hr]
  let s:=(x.gcd y).gcd z
  have spos : 0<s := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ ypos)
  have xd : s∣x := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have yd : s∣y := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  have zd : s∣z := Nat.gcd_dvd_right ..
  refine ⟨x,b,y,s,w,ypos,?_⟩
  have xEq : 1680*x*y^3=h0*x := by dsimp [h0]; ring
  have yEq : 1680*y^4=h0*y := by dsimp [h0]; ring
  dsimp only
  rw [xEq,yEq,zEq,Nat.gcd_mul_left,Nat.gcd_mul_left]
  change n=w^2+s^2*((h0*x/(h0*s))^2+(h0*y/(h0*s))^2+(h0*z/(h0*s))^2)
  rw [Nat.mul_div_mul_left _ _ h0pos,Nat.mul_div_mul_left _ _ h0pos,Nat.mul_div_mul_left _ _ h0pos]
  calc
    n = (s*(x/s))^2+(s*(y/s))^2+(s*(z/s))^2+w^2 := by rw [Nat.mul_div_cancel' xd,Nat.mul_div_cancel' yd,Nat.mul_div_cancel' zd,hs]
    _ = _ := by ring

namespace SunFiniteRays

private theorem residue_neg_one {p m : ℕ} (hm : 0 < m) (h : m ∣ p+1) :
    p % m = m-1 := by
  have ha : p+1 ≡ (m-1)+1 [MOD m] := by
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans Nat.modulus_modEq_zero.symm
  have hb := Nat.ModEq.add_right_cancel' 1 ha
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (show m-1 < m by omega)] using hb

private theorem inert {D p : ℕ} (hD : 0 < D) (h4 : p % 4 = 3)
    (h : 4*D ∣ p+1) : jacobiSym (-(D:ℤ)) p = -1 := by
  have hodd : Odd p := by exact Nat.odd_iff.mpr (by omega)
  let b := 4*D-1
  have h4D : 4*(D:ℤ) = (b:ℤ)+1 := by
    exact_mod_cast (show 4*D=b+1 by dsimp [b]; omega)
  have hfour : jacobiSym 4 b = 1 := by
    change jacobiSym ((2:ℤ)^2) b = 1
    apply jacobiSym.sq_one'
    change Nat.gcd 2 b = 1
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    dsimp [b]
    omega
  have hj : jacobiSym (4*(D:ℤ)) b = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by rw [h4D]; simp)]
    exact jacobiSym.one_left _
  rw [jacobiSym.mul_left, hfour, one_mul] at hj
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h4,
    jacobiSym.mod_right' D hodd, residue_neg_one (by omega) h, hj]
  norm_num

private theorem prime_square_dvd {p D w t : ℕ} (hp : p.Prime)
    (hD : D = 0 ∨ jacobiSym (-(D:ℤ)) p = -1)
    (h : p ∣ w^2 + D*t^2) : p^2 ∣ w^2 + D*t^2 := by
  rcases hD with rfl | hD
  · simp only [zero_mul, add_zero] at h ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2
  have : Fact p.Prime := ⟨hp⟩
  have hi : (p:ℤ) ∣ (w:ℤ)^2 - (-(D:ℤ))*(t:ℤ)^2 := by
    simp only [neg_mul, sub_neg_eq_add]
    exact_mod_cast h
  obtain ⟨hw, ht⟩ := jacobiSym.prime_dvd_of_eq_neg_one hD hi
  exact dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mp hw) 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mp ht) 2) D)

/-- One arbitrarily large prime simultaneously obstructs every ray in a finite family,
including the degenerate ray of squares. Its obstruction covers an entire progression. -/
theorem finite_ray_progression (S : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p % 8 = 7 ∧ ∀ k : ℕ,
      (p*(1+8*p*k)) % 8 = 7 ∧
        ∀ D ∈ S, ∀ w t : ℕ, p*(1+8*p*k) ≠ w^2 + D*t^2 := by
  let F := (S.sup id).factorial
  let M := 8*F
  have hF : 0 < F := Nat.factorial_pos _
  have hM : 0 < M := by dsimp [M]; omega
  have hcop : (M-1).Coprime M := (Nat.coprime_self_sub_left hM).mpr (by simp)
  obtain ⟨p,hB,hp,hres⟩ := Nat.forall_exists_prime_gt_and_modEq B hM.ne' hcop
  have hMp : M ∣ p+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hh := hres.add_right 1
    rw [Nat.sub_add_cancel hM] at hh
    exact hh.trans Nat.modulus_modEq_zero
  have h8 : 8 ∣ p+1 := (dvd_mul_right 8 F).trans hMp
  have hp8 : p % 8 = 7 := residue_neg_one (by decide) h8
  have hp4 : p % 4 = 3 := by omega
  refine ⟨p, hB, hp, hp8, ?_⟩
  intro k
  constructor
  · simp [Nat.mul_mod, Nat.add_mod, hp8]
  intro D hDS w t heq
  have hinert : D = 0 ∨ jacobiSym (-(D:ℤ)) p = -1 := by
    rcases Nat.eq_zero_or_pos D with hz | hpos
    · exact Or.inl hz
    right
    apply inert hpos hp4
    have hdF : D ∣ F := Nat.dvd_factorial hpos (Finset.le_sup (f:=id) hDS)
    apply Dvd.dvd.trans _ hMp
    change 4*D ∣ 8*F
    exact Nat.mul_dvd_mul (by decide) hdF
  have hdiv : p ∣ w^2+D*t^2 := heq ▸ dvd_mul_right p _
  have hpow := prime_square_dvd hp hinert hdiv
  rw [← heq, pow_two] at hpow
  have hbad : p ∣ 1+8*p*k := (Nat.dvd_of_mul_dvd_mul_left hp.pos hpow)
  have hL : p ∣ 8*p*k := dvd_mul_of_dvd_left (dvd_mul_left p 8) k
  have := (Nat.dvd_add_iff_left hL).mpr hbad
  exact hp.not_dvd_one this

/-- Arbitrarily large primes in the outstanding class escape the entire finite list. -/
theorem arbitrarily_large_prime_outside_finite_rays (S : Finset ℕ) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p % 8 = 7 ∧ ∀ D ∈ S, ∀ w t : ℕ, p ≠ w^2 + D*t^2 := by
  obtain ⟨p, hB, hp, h8, hall⟩ := finite_ray_progression S B
  exact ⟨p, hB, hp, h8, by simpa using (hall 0).2⟩

end SunFiniteRays

/- Primitive local three-square solutions with a fixed pair of short coordinates. -/

theorem odd_prime_power_square_lift {p : ℕ} (hp : p.Prime) (odd : Odd p) {t : ℤ}
    (root : t ≡ 1 [ZMOD (p:ℤ)]) (e : ℕ) :
    ∃ z : ℤ, z ≡ 1 [ZMOD (p:ℤ)] ∧ z^2 ≡ t [ZMOD ((p:ℤ)^e)] := by
  have ph : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have dt : (p:ℤ) ∣ t-1 := Int.modEq_iff_dvd.mp root.symm
  have unit : ¬ (p:ℤ) ∣ t := fun h => ph.not_dvd_one ((dvd_iff_dvd_of_dvd_sub dt).mp h)
  have high : (p:ℤ)^e ∣ t^(p^e)-1 := by
    rw [pow_dvd_iff_le_emultiplicity]
    have val := emultiplicity_pow_prime_pow_sub_pow_prime_pow ph odd dt unit e
    simp only [one_pow] at val
    rw [val]
    exact le_add_self
  have lifted : 1 ≡ t^(p^e) [ZMOD ((p:ℤ)^e)] := Int.modEq_iff_dvd.mpr high
  obtain ⟨h,hh⟩ := (show Odd (p^e) from odd.pow)
  refine ⟨t^(h+1),by simpa using root.pow (h+1),?_⟩
  calc
    (t^(h+1))^2 = t^(p^e)*t := by rw [←pow_mul,←pow_succ]; congr 1; omega
    _ ≡ t [ZMOD ((p:ℤ)^e)] := by simpa using lifted.symm.mul_right t

theorem odd_prime_power_three_squares (n p : ℕ) (hp : p.Prime) (odd : Odd p) :
    ∃ x z : ℕ, x≤p/2 ∧ z≤p/2 ∧ ∀ e : ℕ, ∃ w : ℕ, ¬p∣w ∧
      x^2+z^2+w^2 ≡ n [MOD p^e] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,z,hx,hz,rep⟩ := Nat.sq_add_sq_zmodEq p ((n:ℤ)-1)
  let t : ℤ := n-((x:ℤ)^2+(z:ℤ)^2)
  have root : t ≡ 1 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd] at rep ⊢
    simpa [t,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using (dvd_neg.mpr rep)
  refine ⟨x,z,hx,hz,?_⟩
  intro e
  obtain ⟨w,unit,w2⟩ := odd_prime_power_square_lift hp odd root e
  refine ⟨w.natAbs,?_,?_⟩
  · intro div
    have dw : (p:ℤ) ∣ w := by simpa using (Int.natCast_dvd_natCast.mpr div)
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (unit.dvd_iff.mp dw)
  · rw [← Int.natCast_modEq_iff]
    push_cast
    rw [sq_abs]
    have eq : (x:ℤ)^2+(z:ℤ)^2+t=n := by dsimp [t]; ring
    exact eq ▸ w2.add_left ((x:ℤ)^2+(z:ℤ)^2)

/-- Lifting an odd square root one dyadic level: changing t by 4B toggles
3t²+4 by precisely 8B modulo 16B. -/
lemma sun_dyadic_root_step {n B t : ℕ} (ht : Odd t) (h : 3*t^2+4 ≡ n [MOD 8*B]) :
    ∃ v : ℕ, Odd v ∧ 3*v^2+4 ≡ n [MOD 16*B] := by
  obtain ⟨d,hd⟩ := h.dvd
  push_cast at hd
  rcases Int.even_or_odd' d with ⟨q,hq|hq⟩
  · refine ⟨t,ht,Nat.modEq_iff_dvd.mpr ⟨q,?_⟩⟩
    push_cast
    rw [hq] at hd
    linear_combination hd
  · obtain ⟨u,hu⟩ := ht
    have ov : Odd (t+4*B) := ⟨u+2*B,by omega⟩
    refine ⟨t+4*B,ov,Nat.modEq_iff_dvd.mpr ⟨q-1-3*(u:ℤ)-3*(B:ℤ),?_⟩⟩
    rw [hq,hu] at hd
    rw [hu]
    push_cast at hd ⊢
    linear_combination hd

/-- Every n congruent to 7 modulo eight belongs to the dyadic image of
3t²+4 with t odd. -/
lemma sun_dyadic_root (n : ℕ) (hn : n%8=7) (e : ℕ) :
    ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 2^e] := by
  have lift (j : ℕ) : ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 8*2^j] := by
    induction j with
    | zero => exact ⟨1,by decide,show 3*1^2+4 ≡ n [MOD 8*2^0] from hn.symm⟩
    | succ j ih =>
      obtain ⟨t,ht,h⟩ := ih
      simpa only [pow_succ,show 8*(2^j*2)=16*2^j by ring] using sun_dyadic_root_step ht h
  obtain ⟨t,ht,h⟩ := lift e
  exact ⟨t,ht,h.of_dvd (dvd_mul_left ..)⟩

lemma sun_dyadic_constrained_squares (n : ℕ) (hn : n%8=7) (e : ℕ) :
    ∃ t : ℕ, Odd t ∧ t^2+t^2+t^2+2^2 ≡ n [MOD 2^e] ∧
      t^4 + 1680*t^3*t=(41*t^2)^2 := by
  obtain ⟨t,ht,h⟩ := sun_dyadic_root n hn e
  exact ⟨t,ht,(by simpa only [show t^2+t^2+t^2+2^2=3*t^2+4 by ring] using h),by ring⟩

lemma sun_unit_inverse {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) :
    ∃ b : ℕ, a*b ≡ 1 [MOD m] := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm).ne'
  use a^k
  simpa only [hk, pow_succ'] using Nat.ModEq.pow_totient ha

lemma sun_parameter_transport {m x y s w X Y S W : ℕ}
    (hx : X ≡ x [MOD m]) (hy : Y ≡ y [MOD m]) (hs : S ≡ s [MOD m])
    (hw : W ≡ w [MOD m]) :
    X^2+Y^2+(S*X^2+420*Y^3*S^2)^2+W^2 ≡
      x^2+y^2+(s*x^2+420*y^3*s^2)^2+w^2 [MOD m] := by
  have hz := (hs.mul (hx.pow 2)).add (((hy.pow 3).mul_left 420).mul (hs.pow 2))
  exact (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).add (hw.pow 2)

theorem sun_every_modulus_exact_quartic (n : ℕ)
    (dyadic : ∀ e : ℕ, ∃ t : ℕ, Odd t ∧ 3*t^2+4 ≡ n [MOD 2^e])
    (odd_local : ∀ p : ℕ, p.Prime → Odd p → ∃ x z : ℕ, x≤p/2 ∧ z≤p/2 ∧
       ∀ e : ℕ, ∃ w : ℕ, ¬p∣w ∧ x^2+z^2+w^2 ≡ n [MOD p^e])
    (M : ℕ) (hM : 0 < M) :
    ∃ x y z w r : ℕ, x^2+y^2+z^2+w^2 ≡ n [MOD M] ∧ x^4+1680*y^3*z=r^2 := by
  let Good (m : ℕ) := ∃ x y s w : ℕ, x^2+y^2+(s*x^2+420*y^3*s^2)^2+w^2 ≡ n [MOD m]
  have atM : ∀ m : ℕ, 0 < m → Good m := by
    refine Nat.recOnPrimeCoprime (by omega) ?_ ?_
    · intro p e hp _
      by_cases two : p = 2
      · subst p
        obtain ⟨t,odd,rep⟩ := dyadic e
        have unit : (21*t).Coprime (2^e) :=
          ((show Odd (21*t) from (by decide : Odd 21).mul odd).coprime_two_right).pow_right e
        obtain ⟨s,hs⟩ := sun_unit_inverse (by positivity) unit
        have hz : s*t^2+420*t^3*s^2 ≡ t [MOD 2^e] := by
          obtain ⟨d,hd⟩ := hs.dvd
          refine Nat.modEq_iff_dvd.mpr ⟨d*(t:ℤ)*(20*t*s+1),?_⟩
          push_cast at hd ⊢
          linear_combination (t:ℤ)*(20*t*s+1)*hd
        refine ⟨t,t,s,2,?_⟩
        calc
          _ ≡ t^2+t^2+t^2+2^2 [MOD 2^e] :=
            ((hz.pow 2).add_left (t^2+t^2)).add_right _
          _ = 3*t^2+4 := by ring
          _ ≡ n [MOD 2^e] := rep
      · obtain ⟨a,z,_,_,lift⟩ := odd_local p hp (hp.odd_of_ne_two two)
        obtain ⟨x,unit,rep⟩ := lift e
        have cop : (x^2).Coprime (p^e) :=
          (((hp.coprime_iff_not_dvd.mpr unit).symm).pow_left 2).pow_right e
        obtain ⟨u,hu⟩ := sun_unit_inverse (pow_pos hp.pos _) cop
        have hz : (u*z)*x^2 ≡ z [MOD p^e] := by
          simpa only [one_mul,show x^2*u*z=(u*z)*x^2 by ring] using hu.mul_right z
        refine ⟨x,0,u*z,a,?_⟩
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul, add_zero]
        calc
          x^2+((u*z)*x^2)^2+a^2 ≡ x^2+z^2+a^2 [MOD p^e] :=
            ((hz.pow 2).add_left _).add_right _
          _ = a^2+z^2+x^2 := by ring
          _ ≡ n [MOD p^e] := rep
    · intro a b ha hb cop ih jh _
      obtain ⟨x,y,s,w,h⟩ := ih (by omega)
      obtain ⟨X,Y,S,W,H⟩ := jh (by omega)
      let f (u v : ℕ) := (Nat.chineseRemainder cop u v).val
      have spec (u v : ℕ) : f u v ≡ u [MOD a] ∧ f u v ≡ v [MOD b] :=
        (Nat.chineseRemainder cop u v).property
      refine ⟨f x X,f y Y,f s S,f w W,(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_,?_⟩⟩
      · exact (sun_parameter_transport (spec x X).1 (spec y Y).1 (spec s S).1 (spec w W).1).trans h
      · exact (sun_parameter_transport (spec x X).2 (spec y Y).2 (spec s S).2 (spec w W).2).trans H
  obtain ⟨x,y,s,w,h⟩ := atM M hM
  exact ⟨x,y,s*x^2+420*y^3*s^2,w,x^2+840*y^3*s,h,by ring⟩

/- Reduced rational slopes on the positive part of Sun's quartic. -/

lemma square_of_rational_slope {x y z u v : ℕ} (hv : 0<v)
    (eqn : v^2*z=u*v*x^2+420*u^2*y^3) : IsSquare (x^4+1680*y^3*z) := by
  let r:=v*x^2+840*u*y^3
  have ident : v^2*(x^4+1680*y^3*z)=r^2 := by
    dsimp [r]; linear_combination 1680*y^3*eqn
  have dvd : v^2∣r^2 := ⟨_,ident.symm⟩
  obtain ⟨k,hk⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dvd
  refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0<v^2 by positivity) ?_⟩
  rw [ident,hk];ring

lemma reduced_slope_of_square {x y z : ℕ} (hy : 0<y) (hz : 0<z) (sq : IsSquare (x^4+1680*y^3*z)) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧ v∣840*y^3 ∧ v^2*z=u*v*x^2+420*u^2*y^3 := by
  obtain ⟨r,rr⟩ := sq
  have lt : x^2<r := by
    by_contra! h
    have bound := Nat.pow_le_pow_left h 2
    rw [←pow_mul] at bound
    have pos : 0<1680*y^3*z := by positivity
    rw [←pow_two] at rr
    norm_num at bound
    omega
  let a:=r-x^2
  let b:=840*y^3
  let g:=a.gcd b
  have ap : 0<a := by dsimp [a];omega
  have bp : 0<b := by dsimp [b];positivity
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have ga : g∣a := Nat.gcd_dvd_left ..
  have gb : g∣b := Nat.gcd_dvd_right ..
  have aa := Nat.mul_div_cancel' ga
  have bb := Nat.mul_div_cancel' gb
  have ar : r=x^2+a := by dsimp [a];omega
  rw [ar] at rr
  have e : b^2*z=a*b*x^2+420*a^2*y^3 := by
    dsimp [b];linear_combination 420*y^3*rr
  refine ⟨a/g,b/g,Nat.div_pos (Nat.le_of_dvd ap ga) gp,Nat.div_pos (Nat.le_of_dvd bp gb) gp,
    Nat.coprime_div_gcd_div_gcd gp, Nat.div_dvd_of_dvd gb, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<g^2 by positivity)
  calc
    _ = (g*(b/g))^2*z := by ring
    _ = (g*(a/g))*(g*(b/g))*x^2+420*(g*(a/g))^2*y^3 := by rw [aa,bb,e]
    _ = _ := by ring

lemma sun_three_squares_mod_eight (a b c : ℕ) : (a^2+b^2+c^2)%8 ≠ 7 := by
  have sq (x : ℕ) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
    have h := Nat.mod_lt x (by decide : 0<8)
    have h' := (Nat.mod_modEq x 8).pow 2
    change (x%8)^2%8=x^2%8 at h'
    rw [← h']
    interval_cases x%8 <;> decide
  have ha := sq a
  have hb := sq b
  have hc := sq c
  omega

lemma sun_seven_witness_positive {n x y z w : ℕ} (hn : n%8=7)
    (hs : x^2+y^2+z^2+w^2=n) : 0<x ∧ 0<y ∧ 0<z ∧ 0<w := by
  have h (a b c : ℕ) : a^2+b^2+c^2 ≠ n := by
    intro eq
    exact sun_three_squares_mod_eight a b c (eq ▸ hn)
  constructor
  · by_contra! h0
    simp [show x=0 by omega] at hs
    exact h y z w hs
  constructor
  · by_contra! h0
    simp [show y=0 by omega] at hs
    exact h x z w hs
  constructor
  · by_contra! h0
    simp [show z=0 by omega] at hs
    exact h x y w hs
  · by_contra! h0
    simp [show w=0 by omega] at hs
    exact h x y z hs

lemma sun_slope_heights {n X x y z w u v : ℕ} (hx : 0<x) (hu : 0<u) (hv : 0<v)
    (hn : n≤X) (hs : x^2+y^2+z^2+w^2=n) (he : v^2*z=u*v*x^2+420*u^2*y^3) :
    (x:ℝ)≤((v:ℝ)/u)^(1/2:ℝ)*(X:ℝ)^(1/4:ℝ) ∧
    (y:ℝ)≤((v:ℝ)/u)^(2/3:ℝ)*(X:ℝ)^(1/6:ℝ) ∧
    (w:ℝ)≤(X:ℝ)^(1/2:ℝ) ∧ u≤v*X := by
  have hzx : u*x^2≤v*z := by
    apply Nat.le_of_mul_le_mul_left _ hv
    calc
      v*(u*x^2) = u*v*x^2 := by ring
      _ ≤ u*v*x^2+420*u^2*y^3 := Nat.le_add_right ..
      _ = v*(v*z) := by rw [← he]; ring
  have hzy : u^2*y^3≤v^2*z := by
    calc
      u^2*y^3 ≤ 420*(u^2*y^3) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 420*u^2*y^3 := by ring
      _ ≤ u*v*x^2+420*u^2*y^3 := Nat.le_add_left ..
      _ = v^2*z := he.symm
  have zsq : z^2≤X := by omega
  have wsq : w^2≤X := by omega
  have root (a : ℕ) (ha : a^2≤X) : (a:ℝ)≤(X:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast ha
  have hp : (0:ℝ)<u := by exact_mod_cast hu
  have U : (0:ℝ)≤v/u := by positivity
  have xr : (x:ℝ)^2≤((v:ℝ)/u)*z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    simpa [mul_comm] using (show (u:ℝ)*x^2≤v*z by exact_mod_cast hzx)
  have yr : (y:ℝ)^3≤((v:ℝ)/u)^2*z := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hp)]
    simpa [mul_comm] using (show (u:ℝ)^2*y^3≤v^2*z by exact_mod_cast hzy)
  have zB := root z zsq
  refine ⟨?_,?_,root w wsq,?_⟩
  · calc
      (x:ℝ) = ((x:ℝ)^2)^(1/2:ℝ) := by
        simpa [one_div] using (Real.pow_rpow_inv_natCast (Nat.cast_nonneg x) (by decide : 2≠0)).symm
      _ ≤ (((v:ℝ)/u)*(X:ℝ)^(1/2:ℝ))^(1/2:ℝ) :=
        Real.rpow_le_rpow (by positivity) (xr.trans (mul_le_mul_of_nonneg_left zB U)) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow U (by positivity),← Real.rpow_mul (Nat.cast_nonneg X)]
        norm_num
  · calc
      (y:ℝ) = ((y:ℝ)^3)^(1/3:ℝ) := by
        simpa [one_div] using (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) (by decide : 3≠0)).symm
      _ ≤ (((v:ℝ)/u)^2*(X:ℝ)^(1/2:ℝ))^(1/3:ℝ) :=
        Real.rpow_le_rpow (by positivity) (yr.trans (mul_le_mul_of_nonneg_left zB (sq_nonneg _))) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (sq_nonneg _) (by positivity),← Real.rpow_mul (Nat.cast_nonneg X),
          ← Real.rpow_natCast_mul U]
        norm_num
  · calc
      u ≤ u*x^2 := Nat.le_mul_of_pos_right _ (pow_pos hx _)
      _ ≤ v*z := hzx
      _ ≤ v*X := Nat.mul_le_mul_left v ((Nat.le_self_pow (by decide : 2≠0) z).trans zsq)

/- Counting positive parameter boxes for bounded rational slopes. -/

open Finset

theorem sun_box_floor_bound {X : ℝ} (hX : 0 ≤ X) {v u : ℕ} (hv : 0<v) (hu : 0<u) :
    ((⌊((v:ℝ)/u)^(1/2:ℝ)*X^(1/4:ℝ)⌋₊:ℕ):ℝ)*
      (⌊((v:ℝ)/u)^(2/3:ℝ)*X^(1/6:ℝ)⌋₊:ℕ)*(⌊X^(1/2:ℝ)⌋₊:ℕ) ≤
      (v:ℝ)^(7/6:ℝ)*(u:ℝ)^(-(7/6):ℝ)*X^(11/12:ℝ) := by
  have vp : 0 < (v:ℝ) := by exact_mod_cast hv
  have up : 0 < (u:ℝ) := by exact_mod_cast hu
  have tu : 0 < (v:ℝ)/u := by positivity
  calc
    _ ≤ (((v:ℝ)/u)^(1/2:ℝ)*X^(1/4:ℝ))*(((v:ℝ)/u)^(2/3:ℝ)*X^(1/6:ℝ))*X^(1/2:ℝ) := by
      gcongr <;> apply Nat.floor_le <;> positivity
    _ = ((v:ℝ)/u)^(7/6:ℝ)*X^(11/12:ℝ) := by
      rw [show (7/6:ℝ)=1/2+2/3 by norm_num,Real.rpow_add tu,
        show (11/12:ℝ)=(1/4+1/6)+1/2 by norm_num,
        Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num),
        Real.rpow_add_of_nonneg hX (by norm_num) (by norm_num)]
      ring
    _ = _ := by rw [Real.div_rpow vp.le up.le,Real.rpow_neg up.le,div_eq_mul_inv]

theorem sun_box_image_bound (B U : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (F : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ) (T : Finset ℕ)
    (cover : ∀ n ∈ T, ∃ v ∈ Icc 1 B, ∃ u ∈ Icc 1 U, ∃ x y w : ℕ,
      0<x ∧ 0<y ∧ 0<w ∧ (x:ℝ) ≤ ((v:ℝ)/u)^(1/2:ℝ)*X^(1/4:ℝ) ∧
      (y:ℝ) ≤ ((v:ℝ)/u)^(2/3:ℝ)*X^(1/6:ℝ) ∧ (w:ℝ) ≤ X^(1/2:ℝ) ∧ F v u (x,y,w)=n) :
    (T.card:ℝ) ≤ (∑' u : ℕ, (u:ℝ)^(-(7/6):ℝ))*(B:ℝ)^(13/6:ℝ)*X^(11/12:ℝ) := by
  classical
  let X₁ (v u : ℕ) := ⌊((v:ℝ)/u)^(1/2:ℝ)*X^(1/4:ℝ)⌋₊
  let X₂ (v u : ℕ) := ⌊((v:ℝ)/u)^(2/3:ℝ)*X^(1/6:ℝ)⌋₊
  let X₃ := ⌊X^(1/2:ℝ)⌋₊
  let box (v u : ℕ) := (Icc 1 (X₁ v u)).product ((Icc 1 (X₂ v u)).product (Icc 1 X₃))
  let img (v u : ℕ) := (box v u).image (F v u)
  have sub : T ⊆ (Icc 1 B).biUnion (fun v => (Icc 1 U).biUnion (img v)) := by
    intro n hn
    obtain ⟨v,hv,u,hu,x,y,w,xp,yp,wp,xB,yB,wB,eq⟩ := cover n hn
    refine mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨(x,y,w),?_,eq⟩⟩⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨xp,Nat.le_floor xB⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨yp,Nat.le_floor yB⟩,mem_Icc.mpr ⟨wp,Nat.le_floor wB⟩⟩⟩
  have ct : T.card ≤ ∑ v ∈ Icc 1 B, ∑ u ∈ Icc 1 U, X₁ v u*X₂ v u*X₃ := by
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun v _ => ?_)))
    refine card_biUnion_le.trans (sum_le_sum (fun u _ => ?_))
    calc
      (img v u).card ≤ (box v u).card := card_image_le
      _ = _ := by simp [box,card_product,Nat.card_Icc]; ring
  let zeta := ∑' u : ℕ, (u:ℝ)^(-(7/6):ℝ)
  have zpos : 0≤zeta := tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have sm : Summable (fun u : ℕ => (u:ℝ)^(-(7/6):ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  have ub : (∑ u ∈ Icc 1 U, (u:ℝ)^(-(7/6):ℝ)) ≤ zeta :=
    sm.sum_le_tsum _ (fun u _ => Real.rpow_nonneg (by positivity) _)
  have inner (v : ℕ) (hv : v∈Icc 1 B) :
      (∑ u ∈ Icc 1 U, (X₁ v u:ℝ)*(X₂ v u:ℝ)*X₃) ≤ zeta*(B:ℝ)^(7/6:ℝ)*X^(11/12:ℝ) := by
    calc
      _ ≤ ∑ u ∈ Icc 1 U, ((v:ℝ)^(7/6:ℝ)*X^(11/12:ℝ))*(u:ℝ)^(-(7/6):ℝ) := by
        apply sum_le_sum
        intro u hu
        exact (sun_box_floor_bound hX (mem_Icc.mp hv).1 (mem_Icc.mp hu).1).trans_eq (by ring)
      _ = ((v:ℝ)^(7/6:ℝ)*X^(11/12:ℝ)) * ∑ u ∈ Icc 1 U, (u:ℝ)^(-(7/6):ℝ) := (mul_sum ..).symm
      _ ≤ ((B:ℝ)^(7/6:ℝ)*X^(11/12:ℝ))*zeta := by
        gcongr
        · exact_mod_cast (mem_Icc.mp hv).2
      _ = _ := by ring
  have realct : (T.card:ℝ) ≤ ∑ v ∈ Icc 1 B, ∑ u ∈ Icc 1 U, (X₁ v u:ℝ)*(X₂ v u:ℝ)*X₃ := by exact_mod_cast ct
  calc
    _ ≤ _ := realct.trans (sum_le_sum inner)
    _ = (B:ℝ)*(zeta*(B:ℝ)^(7/6:ℝ)*X^(11/12:ℝ)) := by simp [Nat.card_Icc]
    _ = _ := by
      rw [show (13/6:ℝ)=7/6+1 by norm_num,Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),Real.rpow_one]
      ring

namespace SunSlopeEscape

/-- A set with only O(N¹¹) members below N¹² misses arbitrarily large members of
the progression 7 modulo 8, even if its members concentrate in this progression. -/
theorem arbitrary_escape (Q : ℕ → Prop) [DecidablePred Q] (C : ℕ)
    (hcount : ∀ N : ℕ, 0 < N → ((Finset.range (N^12)).filter Q).card ≤ C*N^11)
    (T : ℕ) : ∃ n > T, n%8=7 ∧ ¬Q n := by
  let N := 8*C + (8*T+9)
  have hN : 0 < N := by dsimp [N]; omega
  have hNpow : 1 ≤ N^11 := Nat.one_le_pow _ _ hN
  let K := C*N^11
  have hbound : 8*(T+K)+7 < N^12 := by
    have rhs : N^12 = 8*C*N^11 + (8*T+9)*N^11 := by
      conv_lhs => rw [show 12=11+1 by decide, pow_succ]
      change N^11*(8*C+(8*T+9))=_
      ring
    rw [rhs]
    dsimp [K]
    have prod := Nat.mul_le_mul_left (8*T+9) hNpow
    nlinarith only [prod]
  by_contra! hAll
  have hmap : Set.MapsTo (fun i : ℕ => 8*(T+i)+7)
      (Finset.range (K+1)) ((Finset.range (N^12)).filter Q) := by
    intro i hi
    have hi' : i < K+1 := Finset.mem_range.mp hi
    apply Finset.mem_filter.mpr
    change (8*(T+i)+7) ∈ Finset.range (N^12) ∧ Q (8*(T+i)+7)
    exact ⟨Finset.mem_range.mpr (by omega), hAll _ (by omega) (by omega)⟩
  have hcard := Finset.card_le_card_of_injOn _ hmap (by
    intro i hi j hj h
    dsimp at h
    omega)
  rw [Finset.card_range] at hcard
  exact Nat.not_succ_le_self K (hcard.trans (hcount N hN))

theorem infinite_escape (Q : ℕ → Prop) [DecidablePred Q] (C : ℕ)
    (hcount : ∀ N : ℕ, 0 < N → ((Finset.range (N^12)).filter Q).card ≤ C*N^11) :
    {n : ℕ | n%8=7 ∧ ¬Q n}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro T
  obtain ⟨n, hn, h⟩ := arbitrary_escape Q C hcount T
  exact ⟨n, h, hn⟩



/-- A positive rational slope with denominator at most B.
No coprimality assumption is needed to rule out all reduced slopes. -/
private def HasBoundedSlope (B n : ℕ) : Prop :=
  ∃ x y z w u v : ℕ, 0 < u ∧ 0 < v ∧ v ≤ B ∧
    x^2+y^2+z^2+w^2=n ∧ v^2*z=u*v*x^2+420*u^2*y^3

/-- Uniform in the cutoff X, the contribution of slopes with v ≤ B is at most
ζ(7/6) B^(13/6) X^(11/12) on the progression 7 modulo 8. -/
theorem bounded_slope_count (B X : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ≤ X ∧ n % 8 = 7 ∧ HasBoundedSlope B n) :
    (T.card : ℝ) ≤ (∑' u : ℕ, (u:ℝ)^(-(7/6):ℝ)) * (B:ℝ)^(13/6:ℝ) * (X:ℝ)^(11/12:ℝ) := by
  let F (v u : ℕ) (a : ℕ × ℕ × ℕ) : ℕ :=
    let x := a.1
    let y := a.2.1
    let w := a.2.2
    let z := (u*v*x^2+420*u^2*y^3)/v^2
    x^2+y^2+z^2+w^2
  apply sun_box_image_bound B (B*X) (Nat.cast_nonneg X) F T
  intro n hn
  obtain ⟨leX,h7,x,y,z,w,u,v,hu,hv,hle,hs,he⟩ := hT n hn
  obtain ⟨hx,hy,_,hw⟩ := sun_seven_witness_positive h7 hs
  obtain ⟨hb1,hb2,hb3,hb4⟩ := sun_slope_heights hx hu hv leX hs he
  refine ⟨v,Finset.mem_Icc.mpr ⟨hv,hle⟩,u,
    Finset.mem_Icc.mpr ⟨hu,hb4.trans (Nat.mul_le_mul_right X hle)⟩,
    x,y,w,hx,hy,hw,hb1,hb2,hb3,?_⟩
  dsimp [F]
  rw [← he,Nat.mul_div_cancel_left _ (pow_pos hv 2)]
  exact hs

/-- Every bound on the slope denominator misses infinitely many n ≡ 7 (mod 8). -/
theorem infinite_bounded_slope_escape (B : ℕ) :
    {n : ℕ | n % 8 = 7 ∧ ¬HasBoundedSlope B n}.Infinite := by
  classical
  let Q := fun n : ℕ => n%8=7 ∧ HasBoundedSlope B n
  let c : ℝ := (∑' u : ℕ, (u:ℝ)^(-(7/6):ℝ)) * (B:ℝ)^(13/6:ℝ)
  let C := ⌈c⌉₊
  have count (N : ℕ) (_hN : 0 < N) : ((Finset.range (N^12)).filter Q).card ≤ C*N^11 := by
    let T := (Finset.range (N^12)).filter Q
    have est := bounded_slope_count B (N^12) T (by
      intro n hn
      obtain ⟨hlt,hq⟩ := Finset.mem_filter.mp hn
      exact ⟨(Finset.mem_range.mp hlt).le, hq⟩)
    have hpow : ((N^12 : ℕ):ℝ)^(11/12:ℝ) = (N:ℝ)^11 := by
      push_cast
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hpow] at est
    have upper : (T.card : ℝ) ≤ (C:ℝ)*(N:ℝ)^11 :=
      est.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity))
    exact_mod_cast upper
  apply (infinite_escape Q C count).mono
  intro n h
  exact ⟨h.1,fun hs => h.2 ⟨h.1,hs⟩⟩



private theorem finite_window_escape (S : Finset ℕ) {X T : ℕ}
    (hs : 16*S.card ≤ X) (hT : 16*(T+1) ≤ X) :
    ∃ n > T, n < X ∧ n % 8 = 7 ∧ n ∉ S := by
  by_contra! h
  have maps : Set.MapsTo (fun i : ℕ => 8*(T+i)+7)
      (Finset.range (S.card+1)) S := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply h (8*(T+i)+7) (by omega) (by omega) (by omega)
  have hc := Finset.card_le_card_of_injOn _ maps (by
    intro i _ j _ he
    dsimp at he
    omega)
  rw [Finset.card_range] at hc
  omega

set_option maxHeartbeats 2000000 in
/-- Along infinitely many n in the open class, any admissible denominator v
must satisfy n < A v^26 for a single absolute constant A. -/
theorem infinite_quantitative_slope_escape :
    ∃ A : ℕ, {n : ℕ | n % 8 = 7 ∧ ∀ v : ℕ, HasBoundedSlope v n → n < A*v^26}.Infinite := by
  classical
  let c : ℝ := ∑' u : ℕ, (u:ℝ)^(-(7/6):ℝ)
  let C := ⌈c⌉₊
  let K := 16*(C+1)
  have hK : 16 ≤ K := by dsimp [K]; omega
  refine ⟨K^12, Set.infinite_iff_exists_gt.mpr ?_⟩
  intro T
  let N := T+1
  let B := N^6
  let X := (K*N^13)^12
  let S := (Finset.range X).filter (fun n => n%8=7 ∧ HasBoundedSlope B n)
  have hN : 0 < N := by dsimp [N]; omega
  have hX : X = K^12*N^156 := by rw [show X = (K*N^13)^12 from rfl, mul_pow, ← pow_mul]
  have powB : (B:ℝ)^(13/6:ℝ) = (N:ℝ)^13 := by
    change (((N^6:ℕ):ℝ))^_ = _
    push_cast
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg N)]
    norm_num
  have powX : (X:ℝ)^(11/12:ℝ) = (K:ℝ)^11*(N:ℝ)^143 := by
    change ((((K*N^13)^12:ℕ):ℝ))^_ = _
    push_cast
    rw [← Real.rpow_natCast_mul (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (Nat.cast_nonneg N) 13))]
    norm_num
    rw [mul_pow,← pow_mul]
  have est := bounded_slope_count B X S (by
    intro n hn
    obtain ⟨hlt,hq⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_range.mp hlt).le, hq⟩)
  rw [powB,powX] at est
  have ct : S.card ≤ C*(K^11*N^156) := by
    have hr : (S.card:ℝ) ≤ (C:ℝ)*((K:ℝ)^11*(N:ℝ)^156) := by
      calc
        _ ≤ c*(N:ℝ)^13*((K:ℝ)^11*(N:ℝ)^143) := est
        _ = c*((K:ℝ)^11*(N:ℝ)^156) := by
          rw [show (N:ℝ)^156=N^13*N^143 from pow_add (N:ℝ) 13 143]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil c)
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) 11) (pow_nonneg (Nat.cast_nonneg N) 156))
    exact_mod_cast hr
  have space : 16*S.card ≤ X := calc
    _ ≤ 16*(C*(K^11*N^156)) := Nat.mul_le_mul_left _ ct
    _ = (16*C)*(K^11*N^156) := (mul_assoc ..).symm
    _ ≤ K*(K^11*N^156) := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
    _ = (K*K^11)*N^156 := (mul_assoc ..).symm
    _ = K^12*N^156 := congrArg (·*N^156) (pow_succ' K 11).symm
    _ = X := hX.symm
  have room : 16*(T+1) ≤ X := by
    rw [hX]
    exact Nat.mul_le_mul (hK.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _))
      (Nat.le_self_pow (by decide : 156 ≠ 0) N)
  obtain ⟨n,hn,hnX,h7,hnS⟩ := finite_window_escape S space room
  refine ⟨n,⟨h7,?_⟩,hn⟩
  intro v hv
  have hB : B < v := by
    by_contra! hle
    apply hnS
    obtain ⟨x,y,z,w,u,d,hu,hd,hv',hs,he⟩ := hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnX, h7,
      x,y,z,w,u,d,hu,hd,hv'.trans hle,hs,he⟩
  have powle := Nat.pow_le_pow_left hB.le 26
  have hnB : N^156=B^26 := by change N^156=(N^6)^26; rw [←pow_mul]
  exact hnX.trans_le (by rw [hX,hnB]; exact Nat.mul_le_mul_left _ powle)

end SunSlopeEscape

theorem locally_represented (n : ℕ) (hn : n%8=7) (M : ℕ) (hM : 0<M) :
  ∃ x y z w r : ℕ, x^2+y^2+z^2+w^2 ≡ n [MOD M] ∧ x^4+1680*y^3*z=r^2 :=
  sun_every_modulus_exact_quartic n (sun_dyadic_root n hn) (odd_prime_power_three_squares n) M hM

theorem catalogue_ray (D s w : ℕ) (hD : D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ)) : A (w^2+D*s^2) := by
  have ray (d x y z r : ℕ) (h : x^2+y^2+z^2=d) (hr : x^4+1680*y^3*z=r^2) : A (w^2+d*s^2) := by
    refine ⟨s*x,s*y,s*z,w,?_,s^2*r,?_⟩
    · rw [←h];ring
    · calc
        _ = s^4*(x^4+1680*y^3*z) := by ring
        _ = _ := by rw [hr];ring
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ray 3 1 1 1 41 (by decide) (by decide)
  · exact ray 11 1 1 3 71 (by decide) (by decide)
  · exact ray 22 3 2 3 201 (by decide) (by decide)
  · exact ray 46 6 3 1 216 (by decide) (by decide)
  · exact ray 51 5 1 5 95 (by decide) (by decide)
  · exact ray 118 9 1 6 129 (by decide) (by decide)
  · exact ray 126 2 1 11 136 (by decide) (by decide)
  · exact ray 131 5 5 9 1375 (by decide) (by decide)
  · exact ray 134 10 5 3 800 (by decide) (by decide)
  · exact ray 182 11 5 6 1129 (by decide) (by decide)
  · exact ray 211 9 3 11 711 (by decide) (by decide)
  · exact ray 235 3 1 15 159 (by decide) (by decide)

/-- Prime inputs outside the explicit forms, in terms of primitive parameters. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → n%8=7 → (∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ), ∀ s w : ℕ, n ≠ w^2+D*s^2) →
    ∃ a b c s w : ℕ, 0<c ∧
      let X:=1680*a*c^3
      let Y:=1680*c^4
      let Z:=b*(2*a^2+b)
      let g:=(X.gcd Y).gcd Z
      n=w^2+s^2*((X/g)^2+(Y/g)^2+(Z/g)^2)

/-- The remaining squarefree composite inputs, using the same parameter family. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → ¬n.Prime → n%8=7 → (∀ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ), ∀ s w : ℕ, n ≠ w^2+D*s^2) →
    ∃ a b c s w : ℕ, 0<c ∧
      let X:=1680*a*c^3
      let Y:=1680*c^4
      let Z:=b*(2*a^2+b)
      let g:=(X.gcd Y).gcd Z
      n=w^2+s^2*((X/g)^2+(Y/g)^2+(Z/g)^2)

theorem main : H1 → H2 → OMA.R_OeisA280831_conjecture_R1.H2 := by
  classical
  intro h₁ h₂ n h7
  have core (m : ℕ) (hs : Squarefree m) (hm : m%8=7) : A m := by
    by_cases covered : ∃ D ∈ ([3,11,22,46,51,118,126,131,134,182,211,235] : List ℕ), ∃ s w : ℕ, m=w^2+D*s^2
    · obtain ⟨D,hD,s,w,rfl⟩ := covered
      exact catalogue_ray D s w hD
    push Not at covered
    obtain ⟨a,b,c,s,w,hc,rep⟩ : ∃ a b c s w : ℕ, 0<c ∧
      let X:=1680*a*c^3
      let Y:=1680*c^4
      let Z:=b*(2*a^2+b)
      let g:=(X.gcd Y).gcd Z
      m=w^2+s^2*((X/g)^2+(Y/g)^2+(Z/g)^2) := by
      by_cases prime : m.Prime
      · exact h₁ m prime hm covered
      · exact h₂ m hs prime hm covered
    exact rep ▸ parametric_ray a b c s w hc
  obtain ⟨m,s,hm,hs⟩ := Nat.sq_mul_squarefree n
  have odd : s%2=1 := by
    by_contra h
    have he : s=2*(s/2) := by omega
    have h4 : n=4*((s/2)^2*m) := calc
      n = s^2*m := hm.symm
      _ = (2*(s/2))^2*m := by rw [← he]
      _ = _ := by ring
    omega
  have hsq : s^2%8=1 := by
    have : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
    rcases this with h|h|h|h <;> simp [Nat.pow_mod,h]
  have h7m : m%8=7 := by
    rw [← hm, Nat.mul_mod, hsq, one_mul, Nat.mod_mod] at h7
    exact h7
  obtain ⟨x,y,z,w,hsum,r,hr⟩ := core m hs h7m
  refine ⟨s*x,s*y,s*z,s*w,?_,s^2*r,?_⟩
  · rw [←hm,hsum];ring
  · calc
      _ = s^4*(x^4+1680*y^3*z) := by ring
      _ = _ := by rw [hr];ring

end OMA.R_OeisA280831_conjecture_R1_H2_R2

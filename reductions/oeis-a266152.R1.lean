import OMAStatements.S_oeis_a266152
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace OMA.R_oeis_a266152_R1

open scoped Pointwise

/-- Positive rational solubility, expressed by clearing a common weighted
denominator (weights 3, 4, 6), for everywhere locally soluble levels. -/
def H1 : Prop := ∀ m : ℤ,
  (∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x^4-y^3+z^2=m) →
  (∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ x y z : ℤ, (p:ℤ)^(e+1) ∣ x^4-y^3+z^2-m) →
  ∃ D x y z : ℕ, 0<D ∧ 0<x ∧ 0<y ∧ 0<z ∧
    (x:ℤ)^4-(y:ℤ)^3+(z:ℤ)^2=m*(D:ℤ)^12

/-- A positive rational point with denominator D>1 yields one with a
strictly smaller positive denominator. -/
def H2 : Prop := ∀ (m : ℤ) (D x y z : ℕ), 1<D → 0<x → 0<y → 0<z →
  (x:ℤ)^4-(y:ℤ)^3+(z:ℤ)^2=m*(D:ℤ)^12 →
  ∃ d a b c : ℕ, 0<d ∧ d<D ∧ 0<a ∧ 0<b ∧ 0<c ∧
    (a:ℤ)^4-(b:ℤ)^3+(c:ℤ)^2=m*(d:ℤ)^12

lemma power_count (p : ℕ) [Fact p.Prime] (d : ℕ) (hd : 0<d) :
    p ≤ (Finset.univ.image (fun x : ZMod p => x^d)).card * d := by
  classical
  let U : Finset (ZMod p) := Finset.univ
  have bound (a : ZMod p) : (U.filter (fun x => x^d=a)).card ≤ d := by
    have sub : U.filter (fun x => x^d=a) ⊆ (Polynomial.nthRoots d a).toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr (Finset.mem_filter.mp hx).2)
    exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d a))
  calc
    p = U.card := by simp [U]
    _ = _ := Finset.card_eq_sum_card_image (fun x : ZMod p => x^d) U
    _ ≤ ∑ _a ∈ U.image (fun x => x^d), d := Finset.sum_le_sum fun a _ => bound a
    _ = _ := by simp [U]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma smooth_mod_prime (p : ℕ) (hp : p.Prime) (m : ZMod p) :
    ∃ x y z : ZMod p, x^4-y^3+z^2=m ∧ (2*z≠0 ∨ 3*y^2≠0) := by
  by_cases low : p≤36
  · have h : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨
        p=19 ∨ p=23 ∨ p=29 ∨ p=31 := by interval_cases p <;> norm_num at *
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert m <;> decide +kernel
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P (d : ℕ) := Finset.univ.image (fun x : ZMod p => x^d)
  let C := (P 2).erase 0
  have non (d : ℕ) : (P d).Nonempty := ⟨1,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,one_pow d⟩⟩
  have nonC : C.Nonempty := ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,
    Finset.mem_image.mpr ⟨1,Finset.mem_univ _,one_pow 2⟩⟩⟩
  have ccard : C.card+1=(P 2).card := Finset.card_erase_add_one
    (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by norm_num⟩)
  have h4 : p ≤ (P 4).card*4 := power_count p 4 (by decide)
  have h3 : p ≤ (P 3).card*3 := power_count p 3 (by decide)
  have h2 : p ≤ (P 2).card*2 := power_count p 2 (by decide)
  have ab := ZMod.cauchy_davenport hp (non 4) (non 3)
  have abc := ZMod.cauchy_davenport hp ((non 4).add (non 3)) nonC
  have cover : P 4+P 3+C = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    have le := (P 4+P 3+C).card_le_univ
    rw [ZMod.card] at le
    have := nonC.card_pos
    omega
  obtain ⟨a,ha,c,hc,ac⟩ := Finset.mem_add.mp (show m ∈ P 4+P 3+C by rw [cover]; simp)
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.mem_add.mp ha
  obtain ⟨x,_,ex⟩ := Finset.mem_image.mp hu
  obtain ⟨y,_,ey⟩ := Finset.mem_image.mp hv
  obtain ⟨cn,hc'⟩ := Finset.mem_erase.mp hc
  obtain ⟨z,_,ez⟩ := Finset.mem_image.mp hc'
  change x^4=u at ex
  change y^3=v at ey
  change z^2=c at ez
  have zn : z≠0 := by rintro rfl; simp at ez; exact cn ez.symm
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact ⟨x,-y,z,by rw [← ac,← uv,← ex,← ey,← ez]; ring,Or.inl (mul_ne_zero two zn)⟩

/-- Choose an integral correction in either nonsingular coordinate. -/
lemma correction (p : ℕ) [Fact p.Prime] (y z w : ℤ)
    (ok : 2*(z : ZMod p) ≠ 0 ∨ 3*(y : ZMod p)^2 ≠ 0) :
    ∃ a b : ℤ, (p:ℤ) ∣ w-3*y^2*a+2*z*b := by
  rcases ok with hz|hy
  · let t : ZMod p := -(w : ZMod p)/(2*z)
    refine ⟨0,t.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    simp only [mul_zero,sub_zero,ZMod.natCast_zmod_val]
    change (w : ZMod p) + (2*z)*(-(w : ZMod p)/(2*z)) = 0
    rw [mul_comm (2*(z : ZMod p)), div_mul_cancel₀ _ hz, add_neg_cancel]
  · let t : ZMod p := (w : ZMod p)/(3*(y : ZMod p)^2)
    refine ⟨t.val,0,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    simp only [mul_zero,add_zero,ZMod.natCast_zmod_val]
    change (w : ZMod p) - (3*(y : ZMod p)^2)*((w : ZMod p)/(3*(y : ZMod p)^2)) = 0
    rw [mul_comm (3*(y : ZMod p)^2), div_mul_cancel₀ _ hy, sub_self]

lemma prime_powers (m : ℤ) (p : ℕ) (hp : p.Prime) (e : ℕ) :
    ∃ x y z : ℤ, (p:ℤ)^(e+1) ∣ x^4-y^3+z^2-m := by
  let : Fact p.Prime := ⟨hp⟩
  have aux (n : ℕ) : ∃ x y z : ℤ, (p:ℤ)^(n+1) ∣ x^4-y^3+z^2-m ∧
      (2*(z : ZMod p)≠0 ∨ 3*(y : ZMod p)^2≠0) := by
    induction n with
    | zero =>
      obtain ⟨x,y,z,h,ok⟩ := smooth_mod_prime p hp m
      refine ⟨x.val,y.val,z.val,?_,?_⟩
      · rw [zero_add,pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using sub_eq_zero.mpr h
      · simpa using ok
    | succ n ih =>
      obtain ⟨x,y,z,⟨w,hw⟩,ok⟩ := ih
      obtain ⟨a,b,t,ht⟩ := correction p y z w ok
      let M := (p:ℤ)^(n+1)
      have hz : (M : ZMod p)=0 := by simp [M,pow_succ]
      refine ⟨x,y+M*a,z+M*b,⟨t+(p:ℤ)^n*(b^2-3*y*a^2-M*a^3),?_⟩,?_⟩
      · calc
          _ = (x^4-y^3+z^2-m)+M*(-3*y^2*a+2*z*b)+M^2*(b^2-3*y*a^2-M*a^3) := by ring
          _ = M*(w-3*y^2*a+2*z*b)+M^2*(b^2-3*y*a^2-M*a^3) := by rw [hw]; dsimp [M]; ring
          _ = _ := by rw [ht]; dsimp [M]; ring
      · simpa [Int.cast_add,Int.cast_mul,hz] using ok
  obtain ⟨x,y,z,hd,_⟩ := aux e
  exact ⟨x,y,z,hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266152.main := by
  intro rational descend m
  have realPoint : ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x^4-y^3+z^2=m := by
    let y := |(m:ℝ)|+2
    have hy : 2≤y := by dsimp [y]; linarith [abs_nonneg (m:ℝ)]
    have hm := neg_abs_le (m:ℝ)
    have rad : 0<(m:ℝ)-1+y^3 := by
      have : y≤y^3 := calc
        y = y^1 := (pow_one _).symm
        _ ≤ y^3 := pow_le_pow_right₀ (by linarith : 1≤y) (by decide)
      dsimp [y] at this ⊢
      linarith
    exact ⟨1,y,Real.sqrt ((m:ℝ)-1+y^3),by norm_num,by linarith,Real.sqrt_pos.mpr rad,
      by rw [Real.sq_sqrt rad.le]; ring⟩
  let P (D : ℕ) := 0<D ∧ ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧
    (x:ℤ)^4-(y:ℤ)^3+(z:ℤ)^2=m*(D:ℤ)^12
  obtain ⟨D,x,y,z,hD,hx,hy,hz,eq⟩ := rational m realPoint (prime_powers m)
  have existsD : ∃ d, P d := ⟨D,hD,x,y,z,hx,hy,hz,eq⟩
  classical
  obtain ⟨pos,a,b,c,ha,hb,hc,eq'⟩ := Nat.find_spec existsD
  have one : Nat.find existsD = 1 := by
    by_contra neq
    obtain ⟨d,u,v,w,hd,lt,hu,hv,hw,eqd⟩ := descend m _ a b c (by omega) ha hb hc eq'
    exact Nat.find_min existsD lt ⟨hd,u,v,w,hu,hv,hw,eqd⟩
  exact ⟨a,b,c,ha,hb,hc,by simpa [one] using eq'⟩

end OMA.R_oeis_a266152_R1

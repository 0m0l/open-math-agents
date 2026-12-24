import OMAReductions.R_oeis_a270921_R1

/-!
# Representations by 3x² + 10y² on the progression 43 mod 120

Centering the middle coefficient and interchanging the variables reduces a form
of discriminant −120 to one of four diagonal forms. For each square divisor
g² of N, congruences modulo 3 and 5 select the form with coefficients 3 and 10.
-/

namespace A270921

private def FourForms (a c : ℤ) : Prop :=
  (a = 1 ∧ c = 30) ∨ (a = 2 ∧ c = 15) ∨
  (a = 3 ∧ c = 10) ∨ (a = 5 ∧ c = 6)

set_option maxHeartbeats 1600000 in
private lemma reduced_classification {a b c : ℤ} (ha : 0 < a) (hac : a ≤ c)
    (hb₁ : -a ≤ 2*b) (hb₂ : 2*b ≤ a) (hd : a*c-b^2=30) :
    FourForms a c ∧ b = 0 := by
  have hsq : 3*a^2 ≤ 120 := by
    nlinarith only [hd, mul_nonneg (show 0 ≤ a - 2*b by omega) (show 0 ≤ a + 2*b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hac)]
  have hau : a ≤ 6 := by
    by_contra! h
    nlinarith only [hsq, mul_nonneg (show 0 ≤ a-7 by omega) (show 0 ≤ a+7 by omega)]
  have hbL : -3 ≤ b := by omega
  have hbU : b ≤ 3 := by omega
  unfold FourForms
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

private def HasReduction (a b c : ℤ) : Prop :=
  ∃ A C p q r s : ℤ, FourForms A C ∧ p*s-q*r=1 ∧
    ∀ x y : ℤ, a*x^2+2*b*x*y+c*y^2 = A*(p*x+q*y)^2+C*(r*x+s*y)^2

private lemma shear_reduction {a b c k : ℤ}
    (h : HasReduction a (b+a*k) (a*k^2+2*b*k+c)) : HasReduction a b c := by
  obtain ⟨A,C,p,q,r,s,hF,hd,hQ⟩ := h
  refine ⟨A,C,p,q-p*k,r,s-r*k,hF,by linear_combination hd,?_⟩
  intro x y
  linear_combination hQ (x-k*y) y

private lemma swap_reduction {a b c : ℤ}
    (h : HasReduction c (-b) a) : HasReduction a b c := by
  obtain ⟨A,C,p,q,r,s,hF,hd,hQ⟩ := h
  refine ⟨A,C,-q,p,-s,r,hF,by linear_combination hd,?_⟩
  intro x y
  linear_combination hQ y (-x)

private lemma hasReduction {a b c : ℤ} (ha : 0 < a) (hd : a*c-b^2=30) :
    HasReduction a b c := by
  have hcent : ∃ k : ℤ, -a ≤ 2*(b+a*k) ∧ 2*(b+a*k) ≤ a := by
    have hrem := Int.emod_add_mul_ediv b a
    have hm := Int.emod_nonneg b (ne_of_gt ha)
    have hlt := Int.emod_lt_of_pos b ha
    by_cases h : 2*(b%a) ≤ a
    · refine ⟨-(b/a), ?_⟩
      rw [mul_neg]
      omega
    · refine ⟨-(b/a)-1, ?_⟩
      rw [mul_sub, mul_neg, mul_one]
      omega
  obtain ⟨k,h₁,h₂⟩ := hcent
  let B := b+a*k
  let C := a*k^2+2*b*k+c
  have hd' : a*C-B^2=30 := by dsimp [C,B]; linear_combination hd
  have hC : 0 < C := by
    by_contra! hn
    nlinarith only [hd', sq_nonneg B, mul_nonpos_of_nonneg_of_nonpos ha.le hn]
  apply shear_reduction (k := k)
  change HasReduction a B C
  by_cases h : a ≤ C
  · obtain ⟨hF,hB⟩ := reduced_classification ha h h₁ h₂ hd'
    refine ⟨a,C,1,0,0,1,hF,by decide,?_⟩
    intro x y
    change B = 0 at hB
    rw [hB]
    ring
  · apply swap_reduction
    exact hasReduction hC (by linear_combination hd')
termination_by a.toNat
decreasing_by omega

theorem reduceForm {a b c : ℤ} (ha : 0 < a) (hd : a*c-b^2=30) :
    ∃ A C p q r s : ℤ,
      ((A=1 ∧ C=30) ∨ (A=2 ∧ C=15) ∨ (A=3 ∧ C=10) ∨ (A=5 ∧ C=6)) ∧
      p*s-q*r=1 ∧
      (∀ x y : ℤ, a*x^2+2*b*x*y+c*y^2=A*(p*x+q*y)^2+C*(r*x+s*y)^2) :=
  hasReduction ha hd

private lemma nonsquare_five (z : ℤ) : z^2 % 5 ≠ 2 ∧ z^2 % 5 ≠ 3 := by
  have he := ((Int.mod_modEq z 5).pow 2).eq
  have h₁ := Int.emod_nonneg z (by decide : (5:ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 5)
  interval_cases hz : z%5 <;> norm_num [hz] at he <;> omega

private lemma nonsquare_three (z : ℤ) : (2*z^2) % 3 ≠ 1 := by
  have he := (((Int.mod_modEq z 3).pow 2).mul_left 2).eq
  have h₁ := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
  interval_cases hz : z%3 <;> norm_num [hz] at he <;> omega

theorem reduction {M : ℕ} (hM : 0 < M) (h3 : (M:ℤ)%3=1)
    (h5 : (M:ℤ)%5=2 ∨ (M:ℤ)%5=3) {r c : ℤ} (h : (M:ℤ)*c=r^2+30) :
    ∃ x y u v : ℤ, x*v-y*u=1 ∧ 3*x^2+10*y^2=M ∧ 3*x*u+10*y*v=r := by
  obtain ⟨A,C,x,u,y,v,hF,hd,hQ⟩ := reduceForm (show 0 < (M : ℤ) by exact_mod_cast hM)
    (show (M:ℤ)*c-r^2=30 by linarith only [h])
  have hM' := hQ 1 0
  have hc := hQ 0 1
  have hr := hQ 1 1
  simp at hM' hc hr
  rcases hF with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hn := nonsquare_five x
    norm_num at hM'
    omega
  · have hn := nonsquare_three x
    omega
  · refine ⟨x,y,u,v,by linear_combination hd,by linear_combination -hM',?_⟩
    linarith only [show 2*(3*x*u+10*y*v-r) = 0 by linear_combination hM'+hc-hr]
  · have hn := nonsquare_five y
    omega

end A270921
/- A primitive representation with positive first coordinate determines a unique root of −30 modulo its value. -/

namespace A270921

private abbrev PrimRep (M : ℕ) := {t : ℤ × ℤ // 0 < t.1 ∧ IsCoprime t.1 t.2 ∧
  3*t.1^2+10*t.2^2=(M:ℤ)}

private abbrev FormRoot (M : ℕ) := {r : ZMod M // r^2 = -30}

private def related {M : ℕ} (x y : ℤ) (r : ZMod M) : Prop :=
  r * (x : ZMod M) = 10 * (y : ZMod M) ∧ r * (y : ZMod M) = -3 * (x : ZMod M)

private lemma completion_related {M : ℕ} {x y u v : ℤ}
    (hd : x*v-y*u=1) (hn : 3*x^2+10*y^2=M) :
    related x y ((3*x*u+10*y*v : ℤ) : ZMod M) := by
  have hm : (3*(x : ZMod M)^2+10*(y : ZMod M)^2)=0 := by
    have h := congrArg ((↑) : ℤ → ZMod M) hn
    simpa [ZMod.natCast_self] using h
  have hd' : (x : ZMod M)*v-(y : ZMod M)*u=1 := by
    simpa using congrArg ((↑) : ℤ → ZMod M) hd
  unfold related
  push_cast
  constructor
  · linear_combination (u:ZMod M)*hm + 10*(y:ZMod M)*hd'
  · linear_combination (v:ZMod M)*hm - 3*(x:ZMod M)*hd'

private lemma rep_has_root {M : ℕ} (t : PrimRep M) :
    ∃ r : FormRoot M, related t.val.1 t.val.2 r.val := by
  rcases t with ⟨⟨x,y⟩, hx, hc, hn⟩
  change 3*x^2+10*y^2=(M:ℤ) at hn
  obtain ⟨v,b,h⟩ := hc
  change v*x+b*y=1 at h
  let u := -b
  have hd : x*v-y*u=1 := by dsimp [u]; linear_combination h
  let k := 3*x*u+10*y*v
  have hk : (M:ℤ) ∣ k^2+30 := by
    refine ⟨3*u^2+10*v^2, ?_⟩
    rw [← hn]
    dsimp [k]
    linear_combination -30*(x*v-y*u+1)*hd
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk
  have hroot : (k : ZMod M)^2 = -30 := by push_cast at hzero; linear_combination hzero
  exact ⟨⟨k,hroot⟩, completion_related hd hn⟩

private lemma root_unique {M : ℕ} {x y : ℤ} (hc : IsCoprime x y) {r s : ZMod M}
    (hr : related x y r) (hs : related x y s) : r=s := by
  obtain ⟨a,b,h⟩ := hc
  have h' : (a : ZMod M)*x+(b : ZMod M)*y=1 := by
    simpa using congrArg ((↑) : ℤ → ZMod M) h
  linear_combination (a:ZMod M)*(hr.1-hs.1) + (b:ZMod M)*(hr.2-hs.2) - (r-s)*h'

private lemma rep_unique {M : ℕ} (hp : 0 < M) {r : ZMod M}
    {t s : PrimRep M} (ht : related t.val.1 t.val.2 r) (hs : related s.val.1 s.val.2 r) : t=s := by
  rcases t with ⟨⟨x,y⟩, hx, _, hn⟩
  rcases s with ⟨⟨z,w⟩, hz, _, hm⟩
  change 0 < x at hx
  change 0 < z at hz
  change 3*x^2+10*y^2=(M:ℤ) at hn
  change 3*z^2+10*w^2=(M:ℤ) at hm
  change related x y r at ht
  change related z w r at hs
  have hd : (M:ℤ) ∣ x*w-z*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    have h3 : 3*((x:ZMod M)*w-(z:ZMod M)*y)=0 := by
      linear_combination (w:ZMod M)*ht.2 - (y:ZMod M)*hs.2
    have h10 : 10*((x:ZMod M)*w-(z:ZMod M)*y)=0 := by
      linear_combination (z:ZMod M)*ht.1 - (x:ZMod M)*hs.1
    linear_combination h10 - 3*h3
  obtain ⟨k,hk⟩ := hd
  have gram : (3*x*z+10*y*w)^2+30*((M:ℤ)*k)^2=(M:ℤ)^2 := by
    rw [← hk, pow_two (M:ℤ)]
    conv_rhs => lhs; rw [← hn]
    conv_rhs => rhs; rw [← hm]
    ring
  have hk0 : k=0 := by
    by_contra h
    have hk1 : 1 ≤ k^2 := by have := sq_pos_of_ne_zero h; omega
    have hp' : 0 < (M:ℤ) := by exact_mod_cast hp
    nlinarith only [gram, sq_nonneg (3*x*z+10*y*w), sq_pos_of_pos hp',
      mul_nonneg (sq_nonneg (M:ℤ)) (sub_nonneg.mpr hk1)]
  rw [hk0, mul_zero] at hk
  have hxx : (M:ℤ)*(x^2-z^2)=0 := by
    linear_combination z^2*hn - x^2*hm + 10*(x*w+z*y)*hk
  have hsquare := (mul_eq_zero.mp hxx).resolve_left (by exact_mod_cast hp.ne')
  have hxz : x=z := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsquare) with hh|hh <;> omega
  subst z
  have hyw : y=w := by
    apply mul_left_cancel₀ (a := x) (by omega)
    linarith
  subst w
  rfl

theorem primitiveCardOfReduction {M : ℕ} (hp : 0 < M)
    (h5 : (M:ℤ)%5=2 ∨ (M:ℤ)%5=3)
    (red : ∀ {r c : ℤ}, (M:ℤ)*c=r^2+30 → ∃ x y u v : ℤ,
      x*v-y*u=1 ∧ 3*x^2+10*y^2=M ∧ 3*x*u+10*y*v=r) :
    Nat.card {t : ℤ × ℤ // 0 < t.1 ∧ IsCoprime t.1 t.2 ∧ 3*t.1^2+10*t.2^2=(M:ℤ)} =
    Nat.card {r : ZMod M // r^2 = -30} := by
  classical
  let f : PrimRep M → FormRoot M := fun t => (rep_has_root t).choose
  have hf (t : PrimRep M) : related t.val.1 t.val.2 (f t).val :=
    (rep_has_root t).choose_spec
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro t s he
    apply rep_unique hp (hf t)
    rw [he]
    exact hf s
  · rintro ⟨s,hs⟩
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective s
    have hd : (M:ℤ) ∣ r^2+30 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      linear_combination hs
    obtain ⟨c,hc⟩ := hd
    obtain ⟨x,y,u,v,hd,hn,hr⟩ := red hc.symm
    have hx0 : x ≠ 0 := by
      intro he
      rw [he] at hn
      have : (M:ℤ)%5=0 := by
        rw [← hn]
        exact Int.emod_eq_zero_of_dvd ⟨2*y^2, by ring⟩
      omega
    have witness (x y u v : ℤ) (hx : 0 < x) (hdet : x*v-y*u=1)
        (hval : 3*x^2+10*y^2=M) (hcoeff : 3*x*u+10*y*v=r) :
        ∃ t : PrimRep M, f t = ⟨(r : ZMod M),hs⟩ := by
      have hcop : IsCoprime x y := ⟨v,-u,by linear_combination hdet⟩
      let t : PrimRep M := ⟨(x,y),hx,hcop,hval⟩
      refine ⟨t, Subtype.ext (root_unique hcop (hf t) ?_)⟩
      change related x y (r : ZMod M)
      rw [← hcoeff]
      exact completion_related hdet hval
    rcases lt_or_gt_of_ne hx0 with hx|hx
    · exact witness (-x) (-y) (-u) (-v) (by omega) (by simpa using hd)
        (by simpa using hn) (by simpa using hr)
    · exact witness x y u v hx hd hn hr

end A270921

/-!
The quadratic root count and its Dirichlet convolution are adapted from the Left to
Solve proof of CongruentNumber.Tunnell_even.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2
(source snapshot fe64030dc2), Apache 2.0.
-/
namespace A270921
namespace QuadraticRoots

open Finset
def negWeight (d m : ℕ) : ℤ := if Odd m then jacobiSym (-((2*d:ℕ):ℤ)) m else 0

lemma negWeight_one (d : ℕ) : negWeight d 1=1 := by simp [negWeight]

lemma negWeight_mul (d a b : ℕ) : negWeight d (a*b)=negWeight d a*negWeight d b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [negWeight,Nat.odd_mul,ha,hb]
  exact jacobiSym.mul_right' _ (fun h => by simp [h] at ha) (fun h => by simp [h] at hb)

lemma negWeight_pow (d a k : ℕ) : negWeight d (a^k)=(negWeight d a)^k := by
  induction k with
  | zero => simp [negWeight_one]
  | succ k ih => rw [pow_succ,negWeight_mul,ih,pow_succ]

def chi (d : ℕ) : ArithmeticFunction ℤ := ⟨negWeight d,by simp [negWeight]⟩

lemma chi_mult (d : ℕ) : (chi d).IsMultiplicative :=
  ⟨negWeight_one d,fun _ => negWeight_mul d _ _⟩

def idealCoeff (d m : ℕ) : ℤ := ∑ e∈m.divisors,negWeight d e

lemma idealCoeff_mul (d : ℕ) {a b : ℕ} (h : a.Coprime b) :
    idealCoeff d (a*b)=idealCoeff d a*idealCoeff d b := by
  let z := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have he (m : ℕ) : (chi d*z) m = idealCoeff d m := by
    rw [show z=(ArithmeticFunction.zeta : ArithmeticFunction ℤ) by rfl,ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [←he,←he,←he]
  exact ((chi_mult d).mul ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime h

lemma idealCoeff_one (d : ℕ) : idealCoeff d 1=1 := by simp [idealCoeff,negWeight_one]

lemma idealCoeff_prime_pow (d p k : ℕ) (hp : p.Prime) :
    idealCoeff d (p^k)=∑ j∈range (k+1),(negWeight d p)^j := by
  rw [idealCoeff,Nat.sum_divisors_prime_pow hp]
  simp_rw [negWeight_pow]
private abbrev rootSet (d a : ℕ) := {x : ZMod a // x^2 = -((2*d:ℕ) : ZMod a)}

noncomputable def rho (d a : ℕ) : ℕ := if a = 0 then 0 else Nat.card (rootSet d a)

lemma rho_eq_card (d a : ℕ) [NeZero a] : rho d a =
    Fintype.card {x : ZMod a // x^2 = -((2*d:ℕ) : ZMod a)} := by
  simp only [rho,if_neg (NeZero.ne a),Nat.card_eq_fintype_card]

lemma rho_zero (d : ℕ) : rho d 0 = 0 := by simp [rho]

lemma rho_one (d : ℕ) : rho d 1 = 1 := by
  rw [rho_eq_card]
  have : Unique (rootSet d 1) := ⟨⟨⟨0,Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  exact Fintype.card_unique

lemma rho_mul (d : ℕ) {a b : ℕ} (h : a.Coprime b) :
    rho d (a*b) = rho d a * rho d b := by
  classical
  rcases eq_or_ne a 0 with rfl|ha
  · simp [rho_zero]
  rcases eq_or_ne b 0 with rfl|hb
  · simp [rho_zero]
  let : NeZero a := ⟨ha⟩
  let : NeZero b := ⟨hb⟩
  let e := ZMod.chineseRemainder h
  have he (x : ZMod (a*b)) : x^2 = -((2*d:ℕ):ZMod (a*b)) ↔
      (e x).1^2 = -((2*d:ℕ):ZMod a) ∧ (e x).2^2 = -((2*d:ℕ):ZMod b) := by
    rw [← e.injective.eq_iff, map_pow,map_neg,map_natCast,Prod.ext_iff]
    rfl
  let E : rootSet d (a*b) ≃ rootSet d a × rootSet d b := {
    toFun := fun x => (⟨(e x.val).1,((he _).mp x.property).1⟩,⟨(e x.val).2,((he _).mp x.property).2⟩)
    invFun := fun x => ⟨e.symm (x.1.val,x.2.val),(he _).mpr (by simp [x.1.property,x.2.property])⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  simp only [rho_eq_card,← Fintype.card_prod]
  exact Fintype.card_congr E

private theorem roots_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → x^2 = 0)
    (n : R) (hn : IsUnit n) (h₂ : IsUnit (2:R)) :
    Function.Bijective (fun x : {x:R // x^2=n} => (⟨f x,by rw [← map_pow,x.property]⟩ : {x:S // x^2=f n})) := by
  have liftUnit (x : R) (h : IsUnit (f x)) : IsUnit x := by
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨t,rfl⟩ := hf s
    have he := hk (1-x*t) (by simp [hs])
    exact isUnit_iff_exists_inv.mpr ⟨t*(2-x*t),by linear_combination -he⟩
  have rootUnit (x : {x:S // x^2=f n}) : IsUnit x.val :=
    (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (x.property ▸ hn.map f)
  constructor
  · intro x y hxy
    have h : f x.val = f y.val := congrArg Subtype.val hxy
    have hu : IsUnit (x.val+y.val) := liftUnit _ (by
      rw [map_add,←h,←two_mul]
      exact (by simpa only [map_ofNat] using h₂.map f : IsUnit (2:S)).mul
        (rootUnit ⟨f x.val,by rw [←map_pow,x.property]⟩))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    apply Subtype.ext
    linear_combination t*(x.property - y.property) - (x.val-y.val)*ht
  · intro x
    obtain ⟨y,hy⟩ := hf x.val
    have hu : IsUnit (2*y) := h₂.mul (liftUnit _ (hy ▸ rootUnit x))
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    have hε : f (y^2-n) = 0 := by simp [hy,x.property]
    have hε₂ := hk _ hε
    refine ⟨⟨y-(y^2-n)*t,?_⟩,Subtype.ext ?_⟩
    · linear_combination t^2*hε₂ - (y^2-n)*ht
    · simpa [hε] using (show f (y-(y^2-n)*t) = x.val by rw [map_sub,map_mul,hε,zero_mul,sub_zero,hy])

lemma rho_good_lift {d p k : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 2*d) (hk : 0 < k) :
    rho d (p^(k+1)) = rho d (p^k) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (pow_dvd_pow p (show k ≤ k+1 by omega)) (ZMod (p^k))
  have ker (x : ZMod (p^(k+1))) (hx : f x = 0) : x^2=0 := by
    rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at hx
    rw [←ZMod.natCast_zmod_val x,←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact dvd_trans (pow_dvd_pow p (show k+1 ≤ k*2 by omega))
      (by simpa [pow_mul] using pow_dvd_pow_of_dvd hx 2)
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2*d) hp (by omega : 0<k+1)).mpr hn
  have h₂ := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp (by omega : 0<k+1)).mpr
    (fun h => hn (dvd_mul_of_dvd_left h d))
  have h := roots_lift f (ZMod.ringHom_surjective f) ker _ hu.neg (by simpa using h₂)
  have e := Equiv.ofBijective _ h
  simpa only [rho_eq_card,map_neg,map_natCast] using Fintype.card_congr e

lemma rho_good_pow {d p : ℕ} (hp : p.Prime) (hn : ¬p ∣ 2*d) (k : ℕ) :
    rho d (p^(k+1)) = rho d p := by
  induction k with
  | zero => simp
  | succ k ih => exact (rho_good_lift hp hn (Nat.succ_pos _)).trans ih

lemma rho_ramified_prime {d p : ℕ} (hp : p.Prime) (h : p ∣ 2*d) : rho d p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_card]
  have hn := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have : Unique (rootSet d p) := {
    default := ⟨0,by simp [hn]⟩
    uniq := fun x => Subtype.ext (by
      have hzero : x.val^2 = 0 := by simpa [hn] using x.property
      exact (pow_eq_zero_iff (by decide : 2≠0)).mp hzero) }
  exact Fintype.card_unique

lemma rho_ramified_pow {d p : ℕ} (hp : p.Prime) (hn : p ∣ 2*d)
    (hs : Squarefree (2*d)) (k : ℕ) : rho d (p^(k+2)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rho_eq_card,Fintype.card_eq_zero_iff]
  refine ⟨fun x => ?_⟩
  have hx : p^(k+2) ∣ x.val.val^2+2*d := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    simpa only [ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_ofNat] using (add_eq_zero_iff_eq_neg.mpr x.property))
  have h2 : p^2 ∣ x.val.val^2+2*d := dvd_trans (pow_dvd_pow p (by omega : 2≤k+2)) hx
  have h1 : p ∣ x.val.val^2 := (Nat.dvd_add_iff_left hn).mpr
    ((dvd_pow_self p (by decide : 2≠0)).trans h2)
  have hx2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h1) 2
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by
    simpa [sq] using (Nat.dvd_add_iff_right hx2).mpr h2)

lemma rho_prime (d p : ℕ) (hp : p.Prime) :
    (rho d p : ℤ) = 1+negWeight d p := by
  let : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 2 with rfl|h₂
  · simp [rho_ramified_prime Nat.prime_two (dvd_mul_right 2 d),negWeight]
  have ho := hp.odd_of_ne_two h₂
  rw [negWeight,if_pos ho,←jacobiSym.legendreSym.to_jacobiSym,add_comm,rho_eq_card]
  simpa [Fintype.card_subtype] using legendreSym.card_sqrts p h₂ (-((2*d:ℕ):ℤ))
private def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun m => if m ≠ 0 ∧ IsSquare m then 1 else 0,by simp⟩

private lemma coprime_square_iff {a b : ℕ} (hc : a.Coprime b) :
    IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b := by
  have left {x y : ℕ} (hh : x.Coprime y) (hs : IsSquare (x*y)) : IsSquare x := by
    obtain ⟨r,hr⟩ := hs
    obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
      (by change IsUnit (x.gcd y); rw [hh.gcd_eq_one]; simp : IsUnit (gcd x y))
      (by simpa [sq] using hr : x*y=r^2)
    exact ⟨t,by simpa [sq] using ht⟩
  exact ⟨fun h => ⟨left hc h,left hc.symm (mul_comm a b ▸ h)⟩,fun h => h.1.mul h.2⟩

private lemma squareIndicator_mult : squareIndicator.IsMultiplicative := by
  refine ⟨by simp [squareIndicator],?_⟩
  intro a b h
  simp only [squareIndicator,ArithmeticFunction.coe_mk,mul_ne_zero_iff,coprime_square_iff h]
  split_ifs <;> simp_all

private noncomputable def rootFun (d : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m => (rho d m:ℤ),by simp [rho_zero]⟩

private lemma rootFun_mult (d : ℕ) : (rootFun d).IsMultiplicative :=
  ⟨by simp [rootFun,rho_one],fun h => by simp [rootFun,rho_mul _ h]⟩

private lemma square_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    IsSquare (p^j) ↔ Even j := by
  constructor
  · rintro ⟨b,hb⟩
    rw [←sq] at hb
    have hv := congrArg (fun n : ℕ => n.factorization p) hb
    change (p^j).factorization p = (b^2).factorization p at hv
    rw [Nat.factorization_pow_self hp,Nat.factorization_pow] at hv
    simp only [Finsupp.smul_apply,smul_eq_mul] at hv
    exact ⟨b.factorization p,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨p^k,pow_add p k k⟩

private noncomputable def localRoots (d p k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1),if Even j then (rho d (p^(k-j)):ℤ) else 0

private lemma convolution_pow (d p k : ℕ) (hp : p.Prime) :
    (rootFun d*squareIndicator) (p^k)=localRoots d p k := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y => rootFun d x*squareIndicator y),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  have hjk : j≤k := by simpa using hj
  simp [squareIndicator,rootFun, Nat.pow_div hjk hp.pos,hp.ne_zero,square_prime_pow hp,
    mul_ite]

private lemma localRoots_step (d p k : ℕ) :
    localRoots d p (k+2) = (rho d (p^(k+2)):ℤ) + localRoots d p k := by
  unfold localRoots
  rw [sum_range_succ',sum_range_succ']
  simp only [Even.zero,if_true,Nat.sub_zero,zero_add,Nat.not_even_one,if_false,add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [Nat.even_add]

private lemma negWeight_zero_iff (d p : ℕ) (hp : p.Prime) :
    negWeight d p=0 ↔ p ∣ 2*d := by
  rcases eq_or_ne p 2 with rfl|h₂
  · simp [negWeight]
  let : Fact p.Prime := ⟨hp⟩
  rw [negWeight,if_pos (hp.odd_of_ne_two h₂),←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_zero_iff]
  simp only [Int.cast_neg,Int.cast_natCast,neg_eq_zero,ZMod.natCast_eq_zero_iff]

private lemma localRoots_eq (d p k : ℕ) (hp : p.Prime) (hs : Squarefree (2*d)) :
    localRoots d p k = ∑ j ∈ range (k+1),(negWeight d p)^j := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change (∑ j ∈ range 1, if Even j then (rho d (p^(0-j)):ℤ) else 0)=_
    rw [sum_range_one,sum_range_one]
    simp [rho_one]
  | one => simp [localRoots,sum_range_succ,rho_prime d p hp,add_comm]
  | more k ih _ =>
    rw [localRoots_step,ih,sum_range_succ (n:=k+2),sum_range_succ (n:=k+1)]
    suffices h : (rho d (p^(k+2)):ℤ) = (negWeight d p)^(k+1) * (1+negWeight d p) by
      rw [h,pow_succ (negWeight d p) (k+1)]
      ring
    by_cases hz : p∣2*d
    · simp [rho_ramified_pow hp hz hs,(negWeight_zero_iff d p hp).mpr hz]
    have hne := mt (negWeight_zero_iff d p hp).mp hz
    have ht : negWeight d p=0 ∨ negWeight d p=1 ∨ negWeight d p= -1 := by
      unfold negWeight
      split
      · exact jacobiSym.trichotomy _ _
      · simp
    rw [rho_good_pow hp hz (k+1),rho_prime d p hp]
    rcases ht with h|h|h <;> simp_all

theorem idealCoeff_eq_roots (d m : ℕ) (hs : Squarefree (2*d)) :
    idealCoeff d m = ∑ a ∈ m.divisors, if IsSquare (m/a) then (rho d a:ℤ) else 0 := by
  let F : ArithmeticFunction ℤ := ⟨idealCoeff d,by simp [idealCoeff]⟩
  have hF : F.IsMultiplicative := ⟨idealCoeff_one d,idealCoeff_mul d⟩
  have he : F=rootFun d*squareIndicator := (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    F hF _ ((rootFun_mult d).mul squareIndicator_mult)).mpr (fun p k hp => by
      change idealCoeff d (p^k)=_
      rw [idealCoeff_prime_pow d p k hp,convolution_pow d p k hp,localRoots_eq d p k hp hs])
  change F m=_
  rw [he,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => rootFun d x*squareIndicator y)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hdiv,hm⟩ := Nat.mem_divisors.mp ha
  have hq : 0 < m / a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv)
    (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm))
  simp [rootFun,squareIndicator,hq.ne',mul_ite]

end QuadraticRoots

open Finset QuadraticRoots

theorem arith_count (N : ℕ) (hN : N ≠ 0) (hc : N.Coprime 120) :
    (∑ g ∈ N.divisors.filter (fun g => g ^ 2 ∣ N),
      (Nat.card {r : ZMod (N / g ^ 2) // r ^ 2 = -30} : ℤ)) =
    ∑ d ∈ N.divisors, jacobiSym (-120) d := by
  classical
  have hquot {a : ℕ} (ha : a ∣ N) : N / (N / a) = a := by
    exact Nat.div_div_self ha hN
  have heq : (∑ d ∈ N.divisors, jacobiSym (-120) d) = idealCoeff 15 N := by
    apply sum_congr rfl
    intro d hd
    have h₂ : d.Coprime 2 := (hc.of_dvd_left (Nat.dvd_of_mem_divisors hd)).of_dvd_right (by decide)
    have ho := h₂.odd_of_right
    change jacobiSym (-120) d = if Odd d then jacobiSym (-30) d else 0
    rw [if_pos ho, show (-120 : ℤ) = -30 * 4 by decide, jacobiSym.mul_left,
      jacobiSym.at_four ho, mul_one]
  have hs : Squarefree (2*15 : ℕ) := by
    change Squarefree (2*(3*5) : ℕ)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 (3*5))).mpr
      ⟨Nat.squarefree_two, (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
        ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩⟩
  rw [heq, idealCoeff_eq_roots 15 N hs]
  rw [← sum_filter]
  apply sum_bij (fun g _ => N / g ^ 2)
  · intro g hg
    have hd := (mem_filter.mp hg).2
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hN⟩, ?_⟩
    rw [hquot hd]
    exact ⟨g, pow_two _⟩
  · intro a ha b hb hab
    have eqsq := congrArg (fun t => N/t) hab
    change N / (N/a^2) = N/(N/b^2) at eqsq
    rw [hquot (mem_filter.mp ha).2, hquot (mem_filter.mp hb).2] at eqsq
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eqsq
  · intro a ha
    rcases mem_filter.mp ha with ⟨ha, g, hg⟩
    rw [← sq] at hg
    have hd := Nat.dvd_of_mem_divisors ha
    have hsq : g^2 ∣ N := by rw [←hg]; exact Nat.div_dvd_of_dvd hd
    refine ⟨g, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self g (by decide : 2 ≠ 0)) hsq, hN⟩, hsq⟩, ?_⟩
    rw [←hg,hquot hd]
  · intro g hg
    have hdiv := (mem_filter.mp hg).2
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdiv)
      (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hN))
    simp [rho, hpos.ne', rootSet]

end A270921
/- Scaling by the coordinate gcd recovers every representation. The sign of its second coordinate accounts for the final factor of two. -/

namespace A270921
open Finset

private abbrev HalfShell (n : ℕ) :=
  {v : ℤ × ℤ // 0 < v.1 ∧ 3 * v.1^2 + 10 * v.2^2 = (n : ℤ)}

private abbrev PrimShell (n : ℕ) :=
  {v : ℤ × ℤ // 0 < v.1 ∧ IsCoprime v.1 v.2 ∧ 3 * v.1^2 + 10 * v.2^2 = (n : ℤ)}

private abbrev PosShell (n : ℕ) :=
  {v : ℤ × ℤ // 0 < v.1 ∧ 0 < v.2 ∧ 3 * v.1^2 + 10 * v.2^2 = (n : ℤ)}

private abbrev scales (n : ℕ) := n.divisors.filter (fun g => g^2 ∣ n)

private lemma scale_spec {n g : ℕ} (hg : g ∈ scales n) : 0 < g ∧ g^2 ∣ n :=
  ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2⟩

private lemma scale_factor {n g : ℕ} (hg : g ∈ scales n) :
    (g : ℤ)^2 * ((n / g^2 : ℕ) : ℤ) = (n : ℤ) := by
  exact_mod_cast Nat.mul_div_cancel' (scale_spec hg).2

private def scalePair (n : ℕ) (v : (g : ↥(scales n)) × PrimShell (n / g.val^2)) :
    HalfShell n :=
  ⟨((v.1.val : ℤ)*v.2.val.1, (v.1.val : ℤ)*v.2.val.2),
    mul_pos (by exact_mod_cast (scale_spec v.1.property).1) v.2.property.1, by
      have he := v.2.property.2.2
      change 3*((v.1.val : ℤ)*v.2.val.1)^2+10*((v.1.val : ℤ)*v.2.val.2)^2 = (n : ℤ)
      calc
        _ = (v.1.val : ℤ)^2*(3*v.2.val.1^2+10*v.2.val.2^2) := by ring
        _ = _ := by rw [he, scale_factor v.1.property]⟩

private lemma scalePair_inj (n : ℕ) : Function.Injective (scalePair n) := by
  rintro ⟨g, v⟩ ⟨h, w⟩ eq
  have ex : (g.val : ℤ)*v.val.1 = (h.val : ℤ)*w.val.1 :=
    congrArg (fun p : HalfShell n => p.val.1) eq
  have ey : (g.val : ℤ)*v.val.2 = (h.val : ℤ)*w.val.2 :=
    congrArg (fun p : HalfShell n => p.val.2) eq
  have eg : g = h := by
    apply Subtype.ext
    have hh := congrArg₂ Int.gcd ex ey
    simpa only [Int.gcd_mul_left, Int.natAbs_natCast, Int.isCoprime_iff_gcd_eq_one.mp v.property.2.1,
      Int.isCoprime_iff_gcd_eq_one.mp w.property.2.1, mul_one] using hh
  subst h
  have hg : (g.val : ℤ) ≠ 0 := by exact_mod_cast (scale_spec g.property).1.ne'
  have hw : v = w := Subtype.ext (Prod.ext (mul_left_cancel₀ hg ex) (mul_left_cancel₀ hg ey))
  rw [hw]

private lemma scalePair_surj (n : ℕ) (hn : n ≠ 0) : Function.Surjective (scalePair n) := by
  rintro ⟨⟨x,y⟩,hx,he⟩
  change 0 < x at hx
  change 3*x^2+10*y^2 = (n : ℤ) at he
  obtain ⟨g,u,v,hg,hc,hu,hv⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hp : 0 < (g : ℤ) := by exact_mod_cast hg
  have hup : 0 < u := (mul_pos_iff_of_pos_right hp).mp (hu ▸ hx)
  let m := (3*u^2 + 10*v^2).toNat
  have hm : (m : ℤ) = 3*u^2+10*v^2 := Int.toNat_of_nonneg (by positivity)
  have hf : n = g^2*m := by
    exact_mod_cast (show (n : ℤ) = (g : ℤ)^2*(m : ℤ) by rw [← he, hu, hv, hm]; ring)
  have gd : g^2 ∣ n := ⟨m,hf⟩
  have gm : g ∈ scales n := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(dvd_pow_self g (by decide : 2 ≠ 0)).trans gd, hn⟩,gd⟩
  have hq : n / g^2 = m := by rw [hf, Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨⟨⟨g,gm⟩, ⟨(u,v), hup, Int.isCoprime_iff_gcd_eq_one.mpr hc, ?_⟩⟩, ?_⟩
  · change 3*u^2+10*v^2 = ((n / g^2 : ℕ) : ℤ)
    rw [hq, hm]
  · exact Subtype.ext (Prod.ext (mul_comm .. |>.trans hu.symm) (mul_comm .. |>.trans hv.symm))

private lemma primShell_finite (m : ℕ) : Finite (PrimShell m) := by
  apply Set.Finite.to_subtype (s := {v : ℤ × ℤ | 0 < v.1 ∧ IsCoprime v.1 v.2 ∧
    3*v.1^2+10*v.2^2 = (m : ℤ)})
  refine (Set.finite_Icc (-(m : ℤ), -(m : ℤ)) ((m : ℤ), (m : ℤ))).subset ?_
  rintro ⟨x,y⟩ ⟨hx,hc,h⟩
  change 3*x^2+10*y^2 = (m : ℤ) at h
  have aux (a : ℤ) : a ≤ a^2 ∧ -a ≤ a^2 := by
    exact ⟨Int.le_self_sq a, by simpa using Int.le_self_sq (-a)⟩
  have hx' := aux x
  have hy' := aux y
  exact ⟨⟨by nlinarith [sq_nonneg y, sq_nonneg x], by nlinarith [sq_nonneg x, sq_nonneg y]⟩,
    ⟨by nlinarith [sq_nonneg y, sq_nonneg x], by nlinarith [sq_nonneg x, sq_nonneg y]⟩⟩

private theorem decompose_half (n : ℕ) (hn : n ≠ 0) :
    Nat.card (HalfShell n) = ∑ g ∈ scales n, Nat.card (PrimShell (n / g^2)) := by
  let (g : ↥(scales n)) : Finite (PrimShell (n / g.val^2)) := primShell_finite _
  rw [← Nat.card_congr (Equiv.ofBijective (scalePair n) ⟨scalePair_inj n,scalePair_surj n hn⟩),
    Nat.card_sigma]
  exact Finset.sum_coe_sort (scales n) (fun g => Nat.card (PrimShell (n / g^2)))

private def signedPair (n : ℕ) : Bool × PosShell n → HalfShell n
  | ⟨false, ⟨⟨x,y⟩, hx, hy, he⟩⟩ => ⟨(x,-y), hx, by simpa using he⟩
  | ⟨true, ⟨⟨x,y⟩, hx, hy, he⟩⟩ => ⟨(x,y), hx, he⟩

private theorem signed_count (n : ℕ) (hn : n % 120 = 43) :
    Nat.card (HalfShell n) = 2 * Nat.card (PosShell n) := by
  have inj : Function.Injective (signedPair n) := by
    rintro ⟨i, ⟨⟨x,y⟩, hx, hy, he⟩⟩ ⟨j, ⟨⟨u,v⟩, hu, hv, hf⟩⟩ eq
    change 0 < y at hy
    change 0 < v at hv
    cases i <;> cases j <;> simp [signedPair, Subtype.mk.injEq, Prod.mk.injEq] at eq ⊢ <;> omega
  have surj : Function.Surjective (signedPair n) := by
    rintro ⟨⟨x,y⟩,hx,he⟩
    change 3*x^2+10*y^2 = (n : ℤ) at he
    have hy : y ≠ 0 := by intro h; subst y; simp at he; omega
    rcases lt_or_gt_of_ne hy with h | h
    · refine ⟨(false, ⟨(x,-y), hx, by change 0 < -y; omega, by simpa using he⟩), ?_⟩
      simp [signedPair]
    · exact ⟨(true, ⟨(x,y), hx, h, he⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩), Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

private lemma scale_residues {n g : ℕ} (hn : n % 120 = 43) (hg : g ∈ scales n) :
    0 < n / g^2 ∧ (((n / g^2 : ℕ) : ℤ) % 3 = 1) ∧
      ((((n / g^2 : ℕ) : ℤ) % 5 = 2) ∨ (((n / g^2 : ℕ) : ℤ) % 5 = 3)) := by
  let m := n / g^2
  have hf : g^2*m=n := Nat.mul_div_cancel' (scale_spec hg).2
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero] at hf
    omega
  refine ⟨hm, ?_, ?_⟩
  · have h : (g%3)^2 * (m%3) % 3 = 1 := by
      calc
        _ = g^2*m%3 := ((Nat.mod_modEq g 3).pow 2).mul (Nat.mod_modEq m 3)
        _ = _ := by rw [hf]; omega
    have hg3 := Nat.mod_lt g (by decide : 0 < 3)
    have hm3 := Nat.mod_lt m (by decide : 0 < 3)
    change (m : ℤ)%3 = 1
    interval_cases a : g%3 <;> interval_cases b : m%3 <;> norm_num [a,b] at h <;> omega
  · have h : (g%5)^2 * (m%5) % 5 = 3 := by
      calc
        _ = g^2*m%5 := ((Nat.mod_modEq g 5).pow 2).mul (Nat.mod_modEq m 5)
        _ = _ := by rw [hf]; omega
    have hg5 := Nat.mod_lt g (by decide : 0 < 5)
    have hm5 := Nat.mod_lt m (by decide : 0 < 5)
    change (m : ℤ)%5 = 2 ∨ (m : ℤ)%5 = 3
    interval_cases a : g%5 <;> interval_cases b : m%5 <;> norm_num [a,b] at h <;> omega

private theorem assemble
    (hprim : ∀ {m : ℕ}, 0 < m → (m : ℤ) % 3 = 1 →
      ((m : ℤ) % 5 = 2 ∨ (m : ℤ) % 5 = 3) →
      Nat.card (PrimShell m) = Nat.card {r : ZMod m // r^2 = -30})
    (harith : ∀ (n : ℕ), n ≠ 0 → n.Coprime 120 →
      (∑ g ∈ scales n, (Nat.card {r : ZMod (n / g^2) // r^2 = -30} : ℤ)) =
      ∑ d ∈ n.divisors, jacobiSym (-120) d)
    (n : ℕ) (hn : n % 120 = 43) :
    (∑ d ∈ n.divisors, jacobiSym (-120) d) = 2 * (Nat.card (PosShell n) : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  have hc : n.Coprime 120 := by
    change n.gcd 120 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 120 n, hn]
    decide
  have he : Nat.card (HalfShell n) =
      ∑ g ∈ scales n, Nat.card {r : ZMod (n / g^2) // r^2 = -30} := by
    rw [decompose_half n hn0]
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨hp,h3,h5⟩ := scale_residues hn hg
    exact hprim hp h3 h5
  rw [← harith n hn0 hc, ← Nat.cast_sum, ← he, signed_count n hn]
  norm_cast

end A270921

theorem OMA.solution : OMA.R_oeis_a270921_R1.H1 := by
  intro n hn
  exact A270921.assemble
    (fun hp h3 h5 => A270921.primitiveCardOfReduction hp h5 (A270921.reduction hp h3 h5))
    A270921.arith_count n hn

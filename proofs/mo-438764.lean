import OMAStatements.S_mo_438764
/-
# A rigid convex frame for the harmonic disks

This solves MathOverflow 438764 affirmatively, for simultaneous continuous
motions in the product topology. In the construction a disk has label k
when its radius is 1/k. The index in the statement is k-1.

The final proof is in 'complete'. Here is a guide to the construction.

* Prove rigidity in stages. A finite system whose only feasible
  first-order displacement is zero is isolated, by compactness on the
  sphere of displacements. A continuous motion cannot leave it. This
  argument uses arbitrary finite subsets of the countable configuration.
  The finite locking argument adapts the merged reduction cited below.
  'frame_of_layout' constructs the convex frame from supporting lines.
* Use long, nearly horizontal strips of consecutively labelled disks.
  Adjacent disks and those two places apart touch. The two alternating
  rows follow a logarithmic curve. A strict curvature estimate makes the
  interior forces positive. At each end replace three disks, arrange a
  contact with the preceding strip, and add a supporting line. 'locked'
  gives the first-order inequality and 'supported_tower' iterates it.
* Make the endpoints of successive strips approach two limiting points.
  Integer labels are chosen by 'tune_bands'. First-order expansions
  at geometric scale and rational interval bounds certify the strict
  margins for the packing and the order of the supporting lines.
* Start sufficiently far out in the sequence. The unit disk and two
  almost vertical rows support the first strip. Split lower labels
  by parity, omitting the finitely many reserved for strip ends. A
  continuous change of one wall offset matches the two lengths.
  'Base.island_locked' proves rigidity of this entire finite base.
* Place every remaining label in a short row guarded at both ends or
  individually. Disjoint intervals of normals near the bottom of the
  unit disk separate these groups. Their lengths have a summable bound.
  'fill_later' and 'full_layout' account for every positive label.

Only the statement is imported. All finite numerical certificates below
are checked in Lean.
-/

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-!
A strip has vertices indexed from 0 through k+2. A long bar joins i to i+2.
Its horizontal force component is w i, and t i is its slope. Consecutive
vertices are linked by short bars of slopes s i. The cut after i+1 meets
the long bars i, i+1 and the short bar i+1.

The potential U i is the work of a horizontal unit thrust on the left bank
of this cut. The next cut adds two nonnegative terms. The identity below is
useful even for arbitrarily long strips since it does not require any
uniform estimate on w or on the short bar stresses.
-/
lemma thrust_step (a b c u v w p q r f g : ℝ)
    (hs : f*p+(1-f-g)*q+g*r=0) :
    (c+g*(b-c+r*(v-w))) - (b+f*(a-b+p*(u-v))) =
     f*(c-a+p*(w-u)) + (1-f-g)*(c-b+q*(w-v)) := by
  linear_combination (v-w)*hs

lemma thrust_left (a b u v p q f e h : ℝ)
    (hs : f*p+(e-f)*q = -h) :
    b + f*(a-b+p*(u-v)) =
     e*a-h*u + ((1-e)*b+h*v) + (e-f)*(b-a+q*(v-u)) := by
  linear_combination (u-v)*hs

lemma thrust_right (a b u v p q f e h : ℝ)
    (hs : f*p+(e-f)*q = h) :
    -(b + f*(a-b+p*(u-v))) =
     -e*a-h*u + ((e-1)*b+h*v) + (e-f)*(a-b+q*(u-v)) := by
  linear_combination (v-u)*hs

lemma thrust_split (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : p*x+q*y=0) : x=0 ∧ y=0 := by
  have h := mul_nonneg hp.le hx
  have k := mul_nonneg hq.le hy
  exact ⟨(mul_eq_zero.mp (show p*x=0 by linarith)).resolve_left hp.ne',
    (mul_eq_zero.mp (show q*y=0 by linarith)).resolve_left hq.ne'⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/- A quantitative return of the irrational step q. It lets the two even
end labels be rounded without sacrificing the first-order coefficient. -/
lemma step_gap {q : ℝ} (hq : Irrational q) (eq : 100*q^2=123) (lq : 1<q) (uq : q≤2)
    {K : ℕ} (hK : 0<K) {j k : ℤ} (hk : 0<k) (lk : k≤K)
    (h : |(k:ℝ)*q-j| ≤ 1/((K:ℝ)+1)) :
    1/(500*(K:ℝ)) ≤ |(k:ℝ)*q-j| := by
  have p : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have u : (k:ℝ) ≤ K := by exact_mod_cast lk
  have kp : (0:ℝ)<K := by exact_mod_cast hK
  have kq : 1 < (k:ℝ)*q := by nlinarith
  have b : |(k:ℝ)*q-j| < 1 := h.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨l,r⟩ := abs_lt.mp b
  have pp : 0 < (k:ℝ)*q+j := by linarith
  have pu : (k:ℝ)*q+j ≤ 5*K := by nlinarith
  have ne : (k:ℝ)*q-j ≠ 0 := sub_ne_zero.mpr ((hq.intCast_mul hk.ne').ne_int j)
  have id : ((123*k^2-100*j^2 : ℤ) : ℝ) = 100*((k:ℝ)*q-j)*(k*q+j) := by
    push_cast
    linear_combination -(k:ℝ)^2*eq
  have nn : (123*k^2-100*j^2 : ℤ) ≠ 0 := by
    intro hn
    rw [hn,Int.cast_zero] at id
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (100:ℝ)≠0) ne) pp.ne') id.symm
  have ge : 1 ≤ |((123*k^2-100*j^2 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs nn
  rw [id,abs_mul,abs_mul,abs_of_pos pp,abs_of_pos (by norm_num : (0:ℝ)<100)] at ge
  rw [div_le_iff₀ (by positivity)]
  linarith only [ge,mul_le_mul_of_nonneg_left pu (abs_nonneg ((k:ℝ)*q-j))]

lemma floor_error (x : ℝ) : |(⌊x⌋:ℝ)-x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

set_option maxHeartbeats 750000 in
lemma tune_even {q : ℝ} (hq : Irrational q) (eq : 100*q^2=123) (lq : 1<q) (uq : q≤2)
    {K : ℕ} (hK : 0<K) (x y : ℝ) :
    ∃ n b : ℤ, Even n ∧ Even b ∧ |(n:ℝ)-x| ≤ 1100*K^2 ∧
      |(b:ℝ)-q*n-y| ≤ 2/(K:ℝ) := by
  obtain ⟨j,k,hk,lk,h⟩ := Real.exists_int_int_abs_mul_sub_le q hK
  let d := (k:ℝ)*q-j
  have ld : 1/(500*(K:ℝ)) ≤ |d| := step_gap hq eq lq uq hK hk lk h
  have dpos : 0 < |d| := lt_of_lt_of_le (by positivity) ld
  have dn : d ≠ 0 := abs_pos.mp dpos
  let z := ⌊x/2⌋
  let w := ⌊q*z+y/2⌋
  let a := (w:ℝ)-(q*z+y/2)
  let r := ⌊a/d⌋
  have ha : |a| ≤ 1 := floor_error _
  have hr : |(r:ℝ)-a/d| ≤ 1 := floor_error _
  have hr' : |(r:ℝ)| ≤ 501*K := by
    have u : |a/d| ≤ 500*K := by
      rw [abs_div,div_le_iff₀ dpos]
      have v := (div_le_iff₀ (by positivity)).mp ld
      linarith
    have p : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1≤K by omega)
    have e := abs_add_le ((r:ℝ)-a/d) (a/d)
    rw [sub_add_cancel] at e
    linarith only [e,hr,u,p]
  refine ⟨2*(z+r*k),2*(w+r*j),even_two_mul _,even_two_mul _,?_,?_⟩
  · push_cast
    have u : |(k:ℝ)| ≤ K := by rw [abs_of_pos (by exact_mod_cast hk)];exact_mod_cast lk
    have s : |(z:ℝ)-x/2| ≤ 1 := floor_error _
    have e : |(r:ℝ)*k| ≤ 501*K*K := by
      rw [abs_mul]; exact mul_le_mul hr' u (abs_nonneg _) (by positivity)
    obtain ⟨l₁,r₁⟩ := abs_le.mp e
    obtain ⟨l₂,r₂⟩ := abs_le.mp s
    have p : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1≤K by omega)
    apply abs_le.mpr
    constructor <;> nlinarith only [l₁,r₁,l₂,r₂,p]
  · push_cast
    have e : 2*((w:ℝ)+r*j)-q*(2*(z+r*k))-y = -2*((r:ℝ)-a/d)*d := by
      rw [mul_assoc (-2:ℝ), sub_mul,div_mul_cancel₀ _ dn]
      dsimp [a,d];ring
    rw [e,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have up : |d| ≤ 1/K := h.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤2))
      up (abs_nonneg _) (by norm_num)
    exact this.trans_eq (by ring)

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

lemma choose_labels {q δ L : ℝ} (hq : Irrational q) (eq : 100*q^2=123) (lq : 1<q) (uq : q≤2)
    (hd : 0<δ) (tiny : δ≤1/200) (big : 4400 ≤ L*δ^6)
    (y : ℝ) (hy : |y|+3 ≤ L/4) :
    ∃ n b : ℕ, Even n ∧ Even b ∧ |(n:ℝ)-L*(1-99*δ)| ≤ L*δ^2 ∧
      |(b:ℝ)-q*n-y| ≤ 2*δ^2 := by
  have lp : 0<L := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (show (0:ℝ) ≤ δ^6 by positivity)]
  let K := ⌈1/δ^2⌉₊
  have l : 1/δ^2 ≤ (K:ℝ) := Nat.le_ceil _
  have pk : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) l
  have u : (K:ℝ) ≤ 2/δ^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1/δ^2 by positivity)
    have h' : 1 ≤ 1/δ^2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    dsimp [K]
    rw [show 2/δ^2=1/δ^2+1/δ^2 by ring]
    linarith
  obtain ⟨n,b,hn,hb,ha,hc⟩ := tune_even hq eq lq uq (Nat.cast_pos.mp pk) (L*(1-99*δ)) y
  have a : |(n:ℝ)-L*(1-99*δ)| ≤ L*δ^2 := by
    refine ha.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pk.le u 2)
      (by norm_num : (0:ℝ) ≤ 1100)).trans ?_)
    field_simp
    linarith
  have e : 2/(K:ℝ) ≤ 2*δ^2 := by
    rw [div_le_iff₀ pk]
    linarith [(div_le_iff₀ (by positivity)).mp l]
  have np : L/4 ≤ (n:ℝ) := by
    have f : 1/4 ≤ 1-99*δ-δ^2 := by nlinarith
    linarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_left f lp.le]
  have bp : 0 ≤ (b:ℝ) := by
    have qn : L/4 ≤ q*n := by nlinarith
    nlinarith only [hd,tiny,qn,hy,neg_le_abs y,(abs_le.mp (hc.trans e)).1]
  have hn' : ((n.toNat:ℕ) : ℤ)=n := Int.toNat_of_nonneg (by exact_mod_cast
    (show (0:ℝ) ≤ n by linarith))
  have hb' : ((b.toNat:ℕ) : ℤ)=b := Int.toNat_of_nonneg (by exact_mod_cast bp)
  refine ⟨n.toNat,b.toNat,?_,?_,?_,?_⟩
  · exact_mod_cast (show Even (n.toNat:ℤ) by rw [hn']; exact hn)
  · exact_mod_cast (show Even (b.toNat:ℤ) by rw [hb']; exact hb)
  · simpa only [← Int.cast_natCast (R:=ℝ) n.toNat,hn'] using a
  · rw [← Int.cast_natCast (R:=ℝ) n.toNat,← Int.cast_natCast (R:=ℝ) b.toNat,hn',hb']
    exact hc.trans e

lemma tune_bands {q ρ : ℝ} (hq : Irrational q) (eq : 100*q^2=123) (lq : 1<q) (uq : q≤2)
    (pr : 0 < ρ) (ur : ρ < 1) (lr : 1 < q*ρ^6) (A B : ℝ) :
    ∃ n b : ℕ → ℕ, ∀ᶠ j : ℕ in atTop, Even (n j) ∧ Even (b j) ∧
      |(n j:ℝ)-q^j*(1-99*ρ^j)| ≤ q^j*(ρ^j)^2 ∧
      |(b j:ℝ)-q*n j-(A+B*ρ^j)| ≤ 2*(ρ^j)^2 := by
  let P (j n b : ℕ) := Even n ∧ Even b ∧
      |(n:ℝ)-q^j*(1-99*ρ^j)| ≤ q^j*(ρ^j)^2 ∧
      |(b:ℝ)-q*n-(A+B*ρ^j)| ≤ 2*(ρ^j)^2
  have h : ∀ᶠ j in atTop, ∃ n b, P j n b := by
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one pr.le ur).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ)<1/200)),
      (tendsto_pow_atTop_atTop_of_one_lt lr).eventually (eventually_ge_atTop (4400:ℝ)),
      (tendsto_pow_atTop_atTop_of_one_lt lq).eventually
        (eventually_ge_atTop (4*(|A|+|B|+3)))] with j hj hk hl
    have hj' : ρ^j ≤ 1/200 := hj
    refine choose_labels hq eq lq uq (by positivity) hj' ?_ _ ?_
    · simpa only [mul_pow,←pow_mul,mul_comm j 6] using hk
    · have h' : |B*ρ^j| ≤ |B| := by
        rw [abs_mul,abs_of_pos (by positivity : 0<ρ^j)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
      linarith only [abs_add_le A (B*ρ^j),h',hl]
  have h' : ∀ j, ∃ n b, (∃ n b, P j n b) → P j n b := by
    intro j
    by_cases g : ∃ n b, P j n b
    · obtain ⟨n,b,p⟩ := g; exact ⟨n,b,fun _ => p⟩
    · exact ⟨0,0,fun x => (g x).elim⟩
  choose n b hb using h'
  exact ⟨n,b,h.mono (fun j hj => hb j hj)⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- The value and first-order coefficient of a sequence at the geometric
scale ρ^j, with j tending to infinity. -/
def Drift (ρ : ℝ) (f : ℕ → ℝ) (a b : ℝ) : Prop :=
  Tendsto f atTop (𝓝 a) ∧ Tendsto (fun j => (f j-a)/ρ^j) atTop (𝓝 b)

namespace Drift

variable {ρ : ℝ} {f g : ℕ → ℝ} {a b c d : ℝ}

lemma lim (h : Drift ρ f a b) : Tendsto f atTop (𝓝 a) := h.1
lemma lin (h : Drift ρ f a b) : Tendsto (fun j => (f j-a)/ρ^j) atTop (𝓝 b) := h.2

lemma of_lin (p : 0 < ρ) (r : ρ < 1)
    (h : Tendsto (fun j => (f j-a)/ρ^j) atTop (𝓝 b)) : Drift ρ f a b := by
  refine ⟨?_,h⟩
  have t := (h.mul (tendsto_pow_atTop_nhds_zero_of_lt_one p.le r)).add_const a
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ p.ne'),sub_add_cancel,mul_zero,zero_add] using t

lemma const (ρ a : ℝ) : Drift ρ (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds,by simp⟩

lemma scale (p : 0 < ρ) (r : ρ < 1) : Drift ρ (fun j => ρ^j) 0 1 :=
  ⟨tendsto_pow_atTop_nhds_zero_of_lt_one p.le r,
   by simpa only [sub_zero,div_self (pow_ne_zero _ p.ne')] using
     (show Tendsto (fun j : ℕ => ρ^j/ρ^j) atTop (𝓝 (1:ℝ)) by
       simp [p.ne'])⟩

lemma add (u : Drift ρ f a b) (v : Drift ρ g c d) :
    Drift ρ (fun j => f j+g j) (a+c) (b+d) := by
  refine ⟨u.lim.add v.lim,(u.lin.add v.lin).congr ?_⟩
  intro j; dsimp; ring

lemma sub (u : Drift ρ f a b) (v : Drift ρ g c d) :
    Drift ρ (fun j => f j-g j) (a-c) (b-d) := by
  refine ⟨u.lim.sub v.lim,(u.lin.sub v.lin).congr ?_⟩
  intro j; dsimp; ring

lemma neg (u : Drift ρ f a b) : Drift ρ (fun j => -f j) (-a) (-b) := by
  refine ⟨u.lim.neg,u.lin.neg.congr ?_⟩
  intro j; dsimp; ring

lemma mul (u : Drift ρ f a b) (v : Drift ρ g c d) :
    Drift ρ (fun j => f j*g j) (a*c) (b*c+a*d) := by
  refine ⟨u.lim.mul v.lim,((u.lin.mul v.lim).add (v.lin.const_mul a)).congr ?_⟩
  intro j; dsimp; ring

lemma div (u : Drift ρ f a b) (v : Drift ρ g c d) (hn : c ≠ 0) :
    Drift ρ (fun j => f j/g j) (a/c) ((b-a/c*d)/c) := by
  refine ⟨u.lim.div v.lim hn,((u.lin.sub (v.lin.const_mul (a/c))).div v.lim hn).congr' ?_⟩
  filter_upwards [v.lim.eventually_ne hn] with j hj
  dsimp
  rw [show f j/g j-a/c=((f j-a)-(a/c)*(g j-c))/g j by field_simp; ring]
  ring

lemma sqrt (u : Drift ρ f a b) (hp : 0 < a) :
    Drift ρ (fun j => √(f j)) (√a) (b/(2*√a)) := by
  have h := u.lim.sqrt
  have hh : Tendsto (fun j => √(f j)+√a) atTop (𝓝 (2*√a)) := by
    simpa only [two_mul] using h.add_const (√a)
  refine ⟨h,(u.lin.div hh (by positivity)).congr' ?_⟩
  filter_upwards [u.lim.eventually (lt_mem_nhds hp)] with j hj
  have jp : 0<f j := hj
  dsimp
  have e : (f j-a)/(√(f j)+√a) = √(f j)-√a := by
    rw [div_eq_iff (by positivity),mul_comm,←sq_sub_sq,Real.sq_sqrt hp.le,Real.sq_sqrt jp.le]
  rw [div_right_comm,e]

lemma congr (u : Drift ρ f a b) (h : f =ᶠ[atTop] g) : Drift ρ g a b :=
  ⟨u.lim.congr' h,u.lin.congr' (h.mono fun j hj => by dsimp; rw [hj])⟩

lemma rebase (u : Drift ρ f a b) (ha : a=c) (hb : b=d) : Drift ρ f c d := ha ▸ hb ▸ u

lemma shift (u : Drift ρ f a b) (k : ℕ) :
    Drift ρ (fun j => f (j+k)) a (b*ρ^k) := by
  refine ⟨u.lim.comp (tendsto_add_atTop_nat k),
    ((u.lin.comp (tendsto_add_atTop_nat k)).mul (tendsto_const_nhds (x:=ρ^k))).congr' ?_⟩
  by_cases hρ : ρ=0
  · subst ρ
    filter_upwards [eventually_ge_atTop 1] with j hj
    simp [zero_pow (show j+k≠0 by omega),zero_pow (show j≠0 by omega)]
  filter_upwards with j
  simp only [Function.comp_apply,pow_add]
  field_simp

lemma back (u : Drift ρ f a b) (k : ℕ) :
    Drift ρ (fun j => f (j-k)) a (b/ρ^k) := by
  have lim : Tendsto (fun j : ℕ => j-k) atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n+k)).mono (fun j hj => by omega)
  refine ⟨u.lim.comp lim,((u.lin.comp lim).div_const (ρ^k)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop k] with j h
  dsimp
  rw [div_div,←pow_add,Nat.sub_add_cancel h]

lemma pos (u : Drift ρ f 0 b) (p : 0<ρ) (hb : 0<b) :
    ∀ᶠ j in atTop, 0 < f j := by
  filter_upwards [u.lin.eventually (lt_mem_nhds hb)] with j h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos p j)).mp h)

end Drift

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def fan : ℝ := √123/10
def decay : ℝ := 99/100

lemma fan_sq : 100*fan^2 = 123 := by
  unfold fan; rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤123)]; norm_num

lemma fan_bounds : 1.109 < fan ∧ fan < 1.11 := by
  have h : 0 < fan := by unfold fan; positivity
  constructor <;> nlinarith [fan_sq]

lemma fan_gt : 1 < fan := by linarith [fan_bounds.1]
lemma fan_pos : 0 < fan := by linarith [fan_gt]
lemma dp : 0 < decay := by norm_num [decay]
lemma du : decay < 1 := by norm_num [decay]
lemma deq : 99/decay - 99 = 1 := by norm_num [decay]
lemma shrink : Tendsto (fun j : ℕ => decay^j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one dp.le du

lemma grow : Tendsto (fun j : ℕ => fan^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt fan_gt

lemma zero_size : Drift decay (fun j : ℕ => 1/fan^j) 0 0 := by
  apply Drift.of_lin dp du
  have h : 1 < fan*decay := by unfold decay; linarith [fan_bounds.1]
  simpa only [sub_zero,div_div,←mul_pow] using
    (tendsto_pow_atTop_atTop_of_one_lt h).const_div_atTop (1:ℝ)

lemma Drift.squeeze {f g : ℕ → ℝ} {a b : ℝ} (h : Drift decay f a b)
    (u : ∀ᶠ j in atTop, |g j-f j| ≤ 2*(decay^j)^2) : Drift decay g a b := by
  refine Drift.of_lin dp du ?_
  have t : Tendsto (fun j => (g j-f j)/decay^j) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
      (a:=fun j => 2*decay^j) _ (by simpa using shrink.const_mul 2)
    filter_upwards [u] with j hj
    have p := pow_pos dp j
    rw [Real.norm_eq_abs,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith only [hj]
  have v := t.add h.lin
  rw [zero_add] at v
  apply v.congr
  intro j; ring

def Mass (n : ℕ → ℕ) (a b : ℝ) :=
  Drift decay (fun j => (n j:ℝ)/fan^j) a b

variable {n m : ℕ → ℕ} {a b c d : ℝ}

lemma Mass.top (h : Mass n a b) (p : 0<a) : Tendsto (fun j => (n j:ℝ)) atTop atTop := by
  have t := (Drift.lim h).pos_mul_atTop p grow
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ fan_pos.ne')] using t

lemma Mass.goes (h : Mass n a b) (p : 0<a) : Tendsto n atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(h.top p).eventually (eventually_ge_atTop (k:ℝ))] with j hj
  exact_mod_cast (show (k:ℝ)≤n j from hj)

lemma Mass.small (h : Mass n a b) (p : 0<a) :
    Drift decay (fun j => 1/(n j:ℝ)) 0 0 := by
  refine ((zero_size.div h p.ne').rebase (by ring) (by ring)).congr ?_
  filter_upwards with j
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ fan_pos.ne')]

lemma Mass.ratio (h : Mass n a b) (v : Mass m c d) (p : 0<c) :
    Drift decay (fun j => (n j:ℝ)/m j) (a/c) ((b-a/c*d)/c) := by
  apply (Drift.div h v p.ne').congr
  filter_upwards with j
  exact div_div_div_cancel_right₀ (pow_ne_zero _ fan_pos.ne') _ _

lemma Mass.lt (h : Mass n a b) (v : Mass m a d) (p : b<d) :
    ∀ᶠ j in atTop, n j < m j := by
  have s := ((Drift.sub v h).rebase (sub_self _) rfl).pos dp (sub_pos.mpr p)
  filter_upwards [s] with j hj
  rw [← sub_div] at hj
  have p' := sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos fan_pos j)).mp hj)
  exact_mod_cast p'

lemma Mass.back (h : Mass n a b) (k : ℕ) :
    Mass (fun j => n (j-k)) (a/fan^k) (b/decay^k/fan^k) := by
  have t := (Drift.back h k).div (Drift.const decay (fan^k)) (pow_ne_zero _ fan_pos.ne')
  refine (t.rebase rfl (by ring)).congr ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [div_div,←pow_add,Nat.sub_add_cancel hj]

lemma Mass.next (h : Mass n a b) :
    Mass (fun j => n (j+1)) (a*fan) (b*decay*fan) := by
  have t := (Drift.shift h 1).mul (Drift.const decay fan)
  refine (t.rebase rfl (by ring)).congr ?_
  filter_upwards with j
  rw [pow_succ,←div_div,div_mul_cancel₀ _ fan_pos.ne']

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- A bounded sequence times a negligible scale is negligible. -/
lemma vanish {f g : ℕ → ℝ} {a : ℝ} (h : Drift decay f 0 0)
    (u : Tendsto g atTop (𝓝 a)) :
    Drift decay (fun j => f j*g j) 0 0 := by
  refine Drift.of_lin dp du ?_
  have t := h.lin.mul u
  rw [zero_mul] at t
  exact t.congr fun j => by ring

lemma negligible {f g : ℕ → ℝ} (h : Drift decay f 0 0)
    (u : ∀ᶠ j in atTop, |g j| ≤ f j) :
    Drift decay g 0 0 := by
  apply Drift.of_lin dp du
  apply squeeze_zero_norm' _ h.lin
  filter_upwards [u] with j hj
  simp only [sub_zero,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos dp j)]
  exact div_le_div_of_nonneg_right hj (pow_pos dp j).le

lemma Drift.close {f g L : ℕ → ℝ} {a b : ℝ} (h : Drift decay f a b)
    (v : Drift decay L 0 0) (u : ∀ᶠ j in atTop, |g j-f j| ≤ L j) :
    Drift decay g a b := by
  have t := negligible (g:=fun j => g j-f j) v u
  simpa only [sub_add_cancel,zero_add] using t.add h

lemma choose_bands (A B : ℝ) :
    ∃ n b : ℕ → ℕ, (∀ᶠ j in atTop, Even (n j) ∧ Even (b j)) ∧
      Mass n 1 (-99) ∧ Mass b fan (-99*fan) ∧
      Drift decay (fun j => (b j:ℝ)-fan*n j) A B := by
  have irr : Irrational fan := by
    unfold fan
    exact (show Irrational (√123:ℝ) by norm_num).div_natCast (by norm_num : (10:ℕ)≠0)
  obtain ⟨n,b,h⟩ := tune_bands irr fan_sq fan_gt (by linarith [fan_bounds.2])
    dp du (by unfold decay; linarith [fan_bounds.1]) A B
  have hn : Mass n 1 (-99) := by
    have ref := (Drift.const decay 1).sub ((Drift.const decay 99).mul (Drift.scale dp du))
    apply (ref.rebase (by ring : 1-99*0=(1:ℝ)) (by ring : 0-(0*0+99*1)=(-99:ℝ))).squeeze
    filter_upwards [h] with j hj
    have p := pow_pos fan_pos j
    rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
    nlinarith only [hj.2.2.1, mul_nonneg p.le (sq_nonneg (decay^j))]
  have t : Drift decay (fun j => (b j:ℝ)-fan*n j) A B := by
    have ref := (Drift.const decay A).add ((Drift.const decay B).mul (Drift.scale dp du))
    apply (ref.rebase (by ring : A+B*0=A) (by ring : 0+(0*0+B*1)=B)).squeeze
    filter_upwards [h] with j hj
    exact hj.2.2.2
  refine ⟨n,b,h.mono fun j hj => ⟨hj.1,hj.2.1⟩,hn,?_,t⟩
  have r := ((Drift.const decay fan).mul hn).add (vanish zero_size t.lim)
  refine (r.rebase (by ring) (by ring)).congr ?_
  filter_upwards with j
  ring

/-- The six end labels in the gap before n j can be selected by
flooring a continuous quantity and then adding a bounded offset. -/
noncomputable def reserve (n : ℕ → ℕ) (t : ℝ) (i j : ℕ) : ℕ :=
  ⌊(n j:ℝ)*(1-t*decay^j)⌋₊+i

lemma reserve_mass {n : ℕ → ℕ} (hn : Mass n 1 (-99)) (t : ℝ) (i : ℕ) :
    Mass (reserve n t i) 1 (-99-t) := by
  have v := (Drift.const decay 1).sub ((Drift.const decay t).mul (Drift.scale dp du))
  have h := (Drift.mul hn v).rebase (by ring : 1*(1-t*0)=(1:ℝ))
    (by ring : -99*(1-t*0)+1*(0-(0*0+t*1))= -99-t)
  apply h.close (vanish zero_size (tendsto_const_nhds (x:=(i:ℝ)+1)))
  filter_upwards [v.lim.eventually (lt_mem_nhds (by ring_nf; norm_num : (0:ℝ)<1-t*0))]
    with j hj
  have f : 0 ≤ (n j:ℝ)*(1-t*decay^j) :=
    mul_nonneg (by positivity) (le_of_lt hj)
  have p := pow_pos fan_pos j
  unfold reserve; push_cast
  rw [div_mul_eq_mul_div, ← sub_div,abs_div,abs_of_pos p,one_div,inv_mul_eq_div,
    div_le_div_iff_of_pos_right p,abs_le]
  constructor <;> linarith only [Nat.floor_le f,Nat.lt_floor_add_one ((n j:ℝ)*(1-t*decay^j)),
    show (0:ℝ) ≤ i by positivity]

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
/-- Each slot is used by one of the two ends of one later strip. The
six slots in chronological order of denominators are B,B,C,C,A,A. -/
def slot (n : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if i<4 then reserve n (19/20) i j else reserve n (1/20) i j

def factor (i : ℕ) : ℝ := if i<4 then 19/20 else 1/20

lemma slot_mass {n : ℕ → ℕ} (h : Mass n 1 (-99)) (i : ℕ) :
    Mass (fun j => slot n j i) 1 (-99-factor i) := by
  by_cases hi : i<4 <;> simpa only [slot,factor,hi,if_true,if_false] using
    (reserve_mass h (factor i) i)

lemma slot_order {n : ℕ → ℕ} (h : Mass n 1 (-99)) :
    ∀ᶠ j in atTop, StrictMono (slot n j) := by
  have u := (slot_mass h 3).lt (slot_mass h 4) (by norm_num [factor])
  filter_upwards [u] with j hj
  apply strictMono_nat_of_lt_succ
  intro i
  rcases lt_trichotomy i 3 with hi|rfl|hi
  · simp [slot,reserve,show i<4 by omega,show i+1<4 by omega]
  · exact hj
  · simp [slot,reserve,show ¬i<4 by omega,show ¬i+1<4 by omega]

lemma Mass.add_nat {n : ℕ → ℕ} {a b : ℝ} (h : Mass n a b) (k : ℕ) :
    Mass (fun j => n j+k) a b := by
  have e := (Drift.add h (vanish zero_size (tendsto_const_nhds (x:=(k:ℝ)))))
  refine (e.rebase (add_zero _) (add_zero _)).congr ?_
  filter_upwards with j
  push_cast; ring

lemma Mass.less {n m : ℕ → ℕ} {a b c d : ℝ} (h : Mass n a b)
    (v : Mass m c d) (p : a<c) : ∀ᶠ j in atTop, n j < m j := by
  filter_upwards [tendsto_order.1 (Drift.lim h) |>.2 _ (show a<(a+c)/2 by linarith),
    tendsto_order.1 (Drift.lim v) |>.1 _ (show (a+c)/2<c by linarith)] with j hj hj'
  have t := (div_lt_div_iff_of_pos_right (pow_pos fan_pos j)).mp (lt_trans hj hj')
  exact_mod_cast t

lemma gap_order {n b : ℕ → ℕ} (h : Mass n 1 (-99)) (v : Mass b fan (-99*fan)) (K : ℕ) :
    ∀ᶠ j in atTop, StrictMono (slot n j) ∧ b (j-1)+K < slot n j 0 ∧
    slot n j 5+K < n j ∧ n j+K < b j ∧ K < n j := by
  have t : Mass (fun j => b (j-1)) 1 (-100) := by
    exact Drift.rebase (v.back 1) (by rw [pow_one,div_self fan_pos.ne'])
      (by have := fan_pos; rw [pow_one,pow_one]; unfold decay; field_simp)
  exact (slot_order h).and (((t.add_nat K).lt (slot_mass h 0) (by norm_num [factor])).and
    ((((slot_mass h 5).add_nat K).lt h (by norm_num [factor])).and
    (((h.add_nat K).less v fan_gt).and
      ((h.goes (by norm_num)).eventually (eventually_gt_atTop K)))))

lemma cap_limit {n b : ℕ → ℕ} {u : ℝ}
    (hn : Mass n 1 (-99)) (hb : Mass b u (-99*u)) (k i : ℕ) :
    Drift decay (fun j => (b j:ℝ)/(slot n (j-k) i))
      (u*fan^k) (u*fan^k*((99+factor i)/decay^k-99)) := by
  have p := fan_pos
  have g := dp
  exact (hb.ratio ((slot_mass hn i).back k) (by positivity)).rebase
    (by field_simp) (by field_simp; ring)

lemma ratio_step {b : ℕ → ℕ} {u : ℝ} (hb : Mass b u (-99*u)) (hu : 0<u) :
    Drift decay (fun j => (b j:ℝ)/b (j-1)) fan fan := by
  have p := fan_pos
  apply (hb.ratio (hb.back 1) (by positivity)).rebase
  · rw [pow_one]; field_simp
  · rw [pow_one,pow_one]; unfold decay; field_simp; ring

lemma gap_bound {n b : ℕ → ℕ} (h : Mass n 1 (-99)) (v : Mass b fan (-99*fan)) :
    ∀ᶠ j in atTop, (n j:ℝ) - b (j-1) + 5 < 2*decay^j*b (j-1) := by
  have t : Mass (fun j => b (j-1)) 1 (-100) :=
    Drift.rebase (v.back 1) (by rw [pow_one,div_self fan_pos.ne'])
      (by have := fan_pos; rw [pow_one,pow_one]; unfold decay; field_simp)
  have d := ((Drift.const decay 1).add ((Drift.const decay 2).mul
    (Drift.scale dp du))).mul t
  have a := ((d.sub (h.add_nat 5)).rebase (by ring : (1+2*0)*1-1=(0:ℝ)) rfl).pos dp
    (by norm_num)
  filter_upwards [a] with j hj
  have p := pow_pos fan_pos j
  push_cast at hj
  rw [mul_div_assoc',← sub_div] at hj
  linarith only [(div_pos_iff_of_pos_right p).mp hj]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

/-- Control of the logarithm with a relative error small even after
rescaling by the denominator of the first disk in a strip. -/
lemma log_between {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (x-y)/x ≤ log x - log y ∧ log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne']
  have a := log_le_sub_one_of_pos (div_pos hx hy)
  have b := log_le_sub_one_of_pos (div_pos hy hx)
  rw [← inv_div,log_inv,inv_div] at b
  rw [sub_div,div_self hx.ne',sub_div,div_self hy.ne']
  constructor <;> linarith

lemma Drift.sandwich {f g h : ℕ → ℝ} {a b : ℝ}
    (u : Drift decay f a b) (v : Drift decay g a b)
    (e : ∀ᶠ j in atTop, f j ≤ h j ∧ h j ≤ g j) : Drift decay h a b := by
  apply Drift.of_lin dp du
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u.lin v.lin ?_ ?_
  · filter_upwards [e] with j hj
    exact div_le_div_of_nonneg_right (sub_le_sub hj.1 le_rfl) (pow_pos dp j).le
  · filter_upwards [e] with j hj
    exact div_le_div_of_nonneg_right (sub_le_sub hj.2 le_rfl) (pow_pos dp j).le

lemma Drift.scaled_log {n x : ℕ → ℝ} {c A B : ℝ} (p : 0<c)
    (s : Drift decay (fun j => 1/n j) 0 0)
    (h : Drift decay (fun j => x j-c*n j) A B)
    (ph : ∀ᶠ j in atTop, 0 < n j) :
    Drift decay (fun j => n j*((log (x j)-log (n j))-log c)) (A/c) (B/c) := by
  have r : Drift decay (fun j => x j/n j) c 0 := by
    refine (((Drift.const decay c).add (s.mul h)).rebase (by ring) (by ring)).congr ?_
    filter_upwards [ph] with j hj
    field_simp; ring
  apply Drift.sandwich (h.div r p.ne' |>.rebase rfl (by ring))
    (h.div (Drift.const decay c) p.ne' |>.rebase rfl (by ring))
  filter_upwards [ph,r.lim.eventually (lt_mem_nhds p)] with j hj hk
  have ps : 0<x j/n j := hk
  have px := (div_pos_iff_of_pos_right hj).mp ps
  obtain ⟨u,v⟩ := log_between ps p
  rw [log_div px.ne' hj.ne'] at u v
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left u hj.le)
    field_simp; exact le_of_eq (by ring)
  · refine le_trans (mul_le_mul_of_nonneg_left v hj.le) ?_
    field_simp; exact le_of_eq (by ring)

lemma span_limit {n b : ℕ → ℕ} {A B : ℝ} (hn : Mass n 1 (-99))
    (h : Drift decay (fun j => (b j:ℝ)-fan*n j) A B) :
    Drift decay (fun j => (n j:ℝ)*(log (b j)-log (n j)-log fan)) (A/fan) (B/fan) :=
  Drift.scaled_log (x:=fun j => b j) (n:=fun j => n j) fan_pos
    (hn.small one_pos) h ((hn.top one_pos).eventually (eventually_gt_atTop _))

lemma offset_limit {n b : ℕ → ℕ} {a c k : ℝ} (hn : Mass n a c) (pa : 0<a)
    (off : ∀ᶠ j in atTop, (b j:ℝ)=(n j:ℝ)+k) :
    Drift decay (fun j => (n j:ℝ)*(log (b j)-log (n j))) k 0 ∧
    Drift decay (fun j => (n j:ℝ)/b j) 1 0 := by
  have r : Mass b a c := by
    refine ((Drift.add hn (vanish zero_size (tendsto_const_nhds (x:=k)))).rebase
      (add_zero _) (add_zero _)).congr ?_
    filter_upwards [off] with j hj
    rw [hj]; ring
  refine ⟨?_,(hn.ratio r pa).rebase (div_self pa.ne') (by rw [div_self pa.ne'];ring)⟩
  have t : Drift decay (fun j => (b j:ℝ)-1*n j) k 0 := by
    refine (Drift.const decay k).congr ?_
    filter_upwards [off] with j hj
    rw [hj]; ring
  simpa only [log_one,sub_zero,div_one] using
    (Drift.scaled_log (x:=fun j => b j) (n:=fun j => n j) one_pos
      (hn.small pa) t ((hn.top pa).eventually (eventually_gt_atTop _)))

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/- Closed rational intervals. Each endpoint is an integer in units of
10^(-14). The correctness lemmas below also justify the outward rounding. -/
structure Box where
  lo : ℤ
  hi : ℤ

namespace Box

def K : ℤ := 100000000000000

def encl (I : Box) (x : ℝ) := I.lo ≤ x*(K:ℝ) ∧ x*(K:ℝ) ≤ I.hi

def pint (n : ℤ) : Box := ⟨n*K,n*K⟩
instance (n : ℕ) : OfNat Box n := ⟨pint n⟩
instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Box := ⟨fun a b => a + -b⟩

def bot (a b : Box) := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def top (a b : Box) := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))

instance : Mul Box := ⟨fun a b => ⟨bot a b/K,-(-top a b/K)⟩⟩
def recip (a : Box) : Box := ⟨K*K/a.hi,-(-(K*K)/a.lo)⟩
instance : Div Box := ⟨fun a b => a * recip b⟩
def root (a : Box) : Box := ⟨Nat.sqrt (a.lo*K).toNat,Nat.sqrt (a.hi*K).toNat+1⟩

lemma kp : (0:ℝ) < (K:ℝ) := by norm_num [K]
lemma ki : (0:ℤ) < K := by decide

variable {x y : ℝ} {I J : Box}

lemma encl.pos (h : I.encl x) (e : 0 < I.lo) : 0 < x :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast e : (0:ℝ)<I.lo) h.1) kp.le

lemma exact_pint (n : ℤ) : (pint n).encl (n:ℝ) := by simp [encl,pint]

lemma encl.add (h : I.encl x) (g : J.encl y) : (I+J).encl (x+y) := by
  change ((I.lo+J.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((I.hi+J.hi:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_add,add_mul]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

lemma encl.neg (h : I.encl x) : (-I).encl (-x) := by
  change ((-I.hi:ℤ):ℝ) ≤ _ ∧ _ ≤ ((-I.lo:ℤ):ℝ)
  rw [Int.cast_neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

lemma encl.sub (h : I.encl x) (g : J.encl y) : (I-J).encl (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma corners {a b c d : ℝ} (l : a ≤ x) (u : x ≤ b) (m : c ≤ y) (v : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have f (z : ℝ) : min (z*c) (z*d) ≤ z*y ∧ z*y ≤ max (z*c) (z*d) := by
    rcases le_total 0 z with h|h
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left m h),
        le_max_of_le_right (mul_le_mul_of_nonneg_left v h)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left v h),
        le_max_of_le_left (mul_le_mul_of_nonpos_left m h)⟩
  rcases le_total 0 y with t|t
  · exact ⟨min_le_of_left_le ((f a).1.trans (mul_le_mul_of_nonneg_right l t)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right u t).trans (f b).2)⟩
  · exact ⟨min_le_of_right_le ((f b).1.trans (mul_le_mul_of_nonpos_right u t)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right l t).trans (f a).2)⟩

lemma round_down (a : ℤ) {k : ℤ} (h : 0<k) : ((a/k:ℤ):ℝ)*(k:ℝ) ≤ a := by
  exact_mod_cast Int.ediv_mul_le a h.ne'

lemma round_up (a : ℤ) {k : ℤ} (h : 0<k) : (a:ℝ) ≤ ((-(-a/k):ℤ):ℝ)*(k:ℝ) := by
  rw [Int.cast_neg,neg_mul,le_neg]
  simpa only [Int.cast_neg] using round_down (-a) h

lemma encl.mul (h : I.encl x) (g : J.encl y) : (I*J).encl (x*y) := by
  have e : ((bot I J):ℝ) ≤ x*K*(y*K) ∧ x*K*(y*K) ≤ (top I J:ℝ) := by
    simpa only [bot,top,Int.cast_min,Int.cast_max,Int.cast_mul] using
      corners h.1 h.2 g.1 g.2
  rw [show x*K*(y*K) = x*y*K*K by ring] at e
  exact ⟨le_of_mul_le_mul_right ((round_down _ ki).trans e.1) kp,
    le_of_mul_le_mul_right (e.2.trans (round_up _ ki)) kp⟩

lemma encl.recip (h : I.encl x) (e : 0 < I.lo) : I.recip.encl x⁻¹ := by
  have p := h.pos e
  have u : 0 < (I.hi:ℝ) := (mul_pos p kp).trans_le h.2
  have l : 0 < (I.lo:ℝ) := by exact_mod_cast e
  constructor
  · refine le_of_mul_le_mul_right ((round_down _ (show 0 < I.hi by exact_mod_cast u)).trans ?_) u
    rw [Int.cast_mul]
    have k := kp
    field_simp
    simpa only [mul_comm] using h.2
  · refine le_of_mul_le_mul_right (le_trans ?_ (round_up _ e)) l
    rw [Int.cast_mul]
    have k := kp
    field_simp
    exact h.1

lemma encl.div (h : I.encl x) (g : J.encl y) (p : 0<J.lo) : (I/J).encl (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul (g.recip p)

lemma encl.root (h : I.encl x) (p : 0<I.lo) : I.root.encl (√x) := by
  have u : 0 < I.hi := by
    exact_mod_cast (show (0:ℝ) < I.hi from (mul_pos (h.pos p) kp).trans_le h.2)
  have a : (((I.lo*K).toNat:ℕ):ℝ)=(I.lo:ℝ)*K := by
    exact_mod_cast Int.toNat_of_nonneg (mul_pos p ki).le
  have b : (((I.hi*K).toNat:ℕ):ℝ)=(I.hi:ℝ)*K := by
    exact_mod_cast Int.toNat_of_nonneg (mul_pos u ki).le
  have e : (√x*(K:ℝ))^2 = x*K*K := by rw [mul_pow,Real.sq_sqrt (h.pos p).le];ring
  have lo : (↑I.root.lo:ℝ)^2 ≤ (((I.lo*K).toNat:ℕ):ℝ) := by
    simp only [Box.root,Int.cast_natCast,sq]; exact_mod_cast Nat.sqrt_le _
  have hi : (((I.hi*K).toNat:ℕ):ℝ) ≤ (↑I.root.hi:ℝ)^2 := by
    simp only [Box.root,Int.cast_add,Int.cast_natCast,Int.cast_one]
    exact_mod_cast (Nat.lt_succ_sqrt' (I.hi*K).toNat).le
  rw [a] at lo; rw [b] at hi
  have pn := kp
  exact ⟨le_of_sq_le_sq (by rw [e];exact lo.trans (mul_le_mul_of_nonneg_right h.1 pn.le))
      (by positivity), le_of_sq_le_sq (by rw [e];exact (mul_le_mul_of_nonneg_right h.2 pn.le).trans hi)
      (by simp only [Box.root,Int.cast_add,Int.cast_natCast,Int.cast_one];positivity)⟩

end Box

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- Continuous arithmetic on a sequence, its value and first coefficient,
with two rational enclosures. The flag only allows successful computations
whose divisions and square roots all have strictly positive arguments. -/
structure Signal where
  f : ℕ → ℝ
  a : ℝ
  b : ℝ
  I : Box
  J : Box
  ok : Bool
  valid : ok=true → Drift decay f a b ∧ I.encl a ∧ J.encl b

noncomputable section
namespace Signal

def mkD {f : ℕ → ℝ} {a b : ℝ} {I J : Box}
    (t : Drift decay f a b) (p : I.encl a) (q : J.encl b) : Signal :=
  ⟨f,a,b,I,J,true,fun _ => ⟨t,p,q⟩⟩

def scalar {a : ℝ} {I : Box} (p : I.encl a) : Signal :=
  mkD (Drift.const decay a) p (show (0:Box).encl 0 by
    change (Box.pint 0).encl 0;simpa using Box.exact_pint 0)

def num (n : ℕ) : Signal :=
  if n=0 then scalar (show (Box.pint 0).encl (0:ℝ) by simpa using Box.exact_pint 0)
  else if n=1 then scalar (show (Box.pint 1).encl (1:ℝ) by simpa using Box.exact_pint 1)
  else scalar (show (Box.pint n).encl (n:ℝ) by exact_mod_cast Box.exact_pint (↑n:ℤ))
instance (n : ℕ) : OfNat Signal n := ⟨num n⟩

instance : Add Signal := ⟨fun x y =>
  ⟨fun j => x.f j+y.f j,x.a+y.a,x.b+y.b,x.I+y.I,x.J+y.J,x.ok && y.ok,by
    intro t
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp t
    obtain ⟨u,a,b⟩ := x.valid p
    obtain ⟨v,c,d⟩ := y.valid q
    exact ⟨u.add v,a.add c,b.add d⟩⟩⟩

instance : Neg Signal := ⟨fun x =>
  ⟨fun j => -x.f j,-x.a,-x.b,-x.I,-x.J,x.ok,by
    intro t
    obtain ⟨u,a,b⟩ := x.valid t
    exact ⟨u.neg,a.neg,b.neg⟩⟩⟩

instance : Sub Signal := ⟨fun x y =>
  ⟨fun j => x.f j-y.f j,x.a-y.a,x.b-y.b,x.I-y.I,x.J-y.J,x.ok && y.ok,by
    intro t
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp t
    obtain ⟨u,a,b⟩ := x.valid p
    obtain ⟨v,c,d⟩ := y.valid q
    exact ⟨u.sub v,a.sub c,b.sub d⟩⟩⟩

instance : Mul Signal := ⟨fun x y =>
  ⟨fun j => x.f j*y.f j, x.a*y.a, x.b*y.a+x.a*y.b, x.I*y.I,
    x.J*y.I+x.I*y.J,x.ok && y.ok,by
    intro t
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp t
    obtain ⟨u,a,b⟩ := x.valid p
    obtain ⟨v,c,d⟩ := y.valid q
    exact ⟨u.mul v,a.mul c,(b.mul c).add (a.mul d)⟩⟩⟩

instance : Div Signal := ⟨fun x y =>
  ⟨fun j => x.f j/y.f j,x.a/y.a,(x.b-x.a/y.a*y.b)/y.a,x.I/y.I,
    (x.J-x.I/y.I*y.J)/y.I,x.ok && y.ok && decide (0<y.I.lo),by
    intro t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    obtain ⟨u,a,b⟩ := x.valid t.1.1
    obtain ⟨v,c,d⟩ := y.valid t.1.2
    have h := a.div c t.2
    exact ⟨u.div v (c.pos t.2).ne',h,(b.sub (h.mul d)).div c t.2⟩⟩⟩

def root (x : Signal) : Signal :=
  ⟨fun j => √(x.f j),√x.a,x.b/(2*√x.a),x.I.root,x.J/(2*x.I.root),
    x.ok && decide (0<x.I.lo) && decide (0<((2:Box)*x.I.root).lo),by
    intro t
    simp only [Bool.and_eq_true,decide_eq_true_eq] at t
    obtain ⟨u,a,b⟩ := x.valid t.1.1
    have h := a.root t.1.2
    have g : (2:Box).encl 2 := by change (Box.pint 2).encl 2;simpa using Box.exact_pint 2
    exact ⟨u.sqrt (a.pos t.1.2),h,b.div (g.mul h) t.2⟩⟩

def plus (x : Signal) := x.ok && decide (0<x.I.lo)
def up (x : Signal) := x.ok && decide (0<x.J.lo)

lemma drift (x : Signal) (h : x.ok=true) : Drift decay x.f x.a x.b := (x.valid h).1

lemma pos (x : Signal) (h : x.plus=true) : 0<x.a :=
  ((x.valid (Bool.and_eq_true _ _ |>.mp h).1).2.1).pos
    (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)

lemma growth (x : Signal) (h : x.up=true) : 0<x.b :=
  ((x.valid (Bool.and_eq_true _ _ |>.mp h).1).2.2).pos
    (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)

lemma eventually_pos (x : Signal) (h : x.plus=true) : ∀ᶠ j in atTop, 0<x.f j :=
  (x.drift (Bool.and_eq_true _ _ |>.mp h).1).lim.eventually (lt_mem_nhds (x.pos h))

lemma eventually_up (x : Signal) (e : x.a=0) (h : x.up=true) :
    ∀ᶠ j in atTop, 0<x.f j :=
  ((x.drift (Bool.and_eq_true _ _ |>.mp h).1).rebase e rfl).pos dp (x.growth h)

end Signal

class Radical (α : Type) where
  root : α → α

instance : Radical ℝ := ⟨Real.sqrt⟩
instance : Radical Signal := ⟨Signal.root⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- A radius together with the two coordinates of its center. The same
expressions will be used for actual disks and checked limits. -/
structure Bead (α : Type) where
  x : α
  y : α
  r : α

structure Tip (α : Type) where
  A : Bead α
  B : Bead α
  C : Bead α

open Radical

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] [Radical α]
  [OfNat α 1] [OfNat α 2]

def projCoef (u v w : α) : α :=
  (u*(v-w)+v*(v+w))/((v+w)*(v+w))

def turnCoef (u v w : α) : α :=
  2*root (u*v*w*(u+v+w))/((v+w)*(v+w))

def attach (plus : Bool) (u : α) (P Q : Bead α) : Bead α :=
  let a := projCoef u P.r Q.r
  let w := turnCoef u P.r Q.r
  let b := if plus then w else -w
  ⟨P.x+a*(Q.x-P.x)-b*(Q.y-P.y),P.y+a*(Q.y-P.y)+b*(Q.x-P.x),u⟩

def cap (U V W : α) (P Q : Bead α) : Tip α :=
  let C := attach true W P Q
  let B := attach false V C P
  ⟨attach true U B C,B,C⟩

def wall (T : Tip α) (d : α) := T.A.y/(T.B.x-T.A.x-T.B.y*d)

def width (d : α) := root (1+d*d)
def force (M d : α) := 1/(1+M*d)
def liftY (Q R d : α) := (Q+R)/width d

def changeX [OfNat α 10] (Q : α) (T S : Tip α) (d : α) :=
  Q*(10-S.A.x)+T.A.x-T.B.x+d*liftY Q T.B.r d

def changeY (h Q : α) (T S : Tip α) (d : α) :=
  Q*(h-S.A.y)+T.A.y-T.B.y+liftY Q T.B.r d

def effect (X Y R m : α) := X-m*Y+width m*R

def residual [OfNat α 10] (h Q : α) (T S : Tip α) (d m : α) :=
  effect (changeX Q T S d) (changeY h Q T S d) (Q*S.A.r-T.A.r) m

def standard [OfNat α 3] [OfNat α 4] (q h : α) : Tip α :=
  cap (q*q*q*q) (q*q*q*q) q ⟨3,-h,1⟩ ⟨4,h,1⟩

end

noncomputable section

def sfan : Signal := Signal.root 123/10
def sheight : Signal := Signal.root 3/2
def unitH : ℝ := √3/2
def baseline : Tip ℝ := standard fan unitH
def startTip : Tip Signal := standard sfan sheight

def jointTest (d : Signal) : Signal :=
  residual sheight sfan startTip startTip d (wall startTip d)
def balance (d : ℝ) : ℝ :=
  residual unitH fan baseline baseline d (wall baseline d)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def rootWindow : Box := ⟨-41066450000000,-41066449000000⟩

lemma base_bounds :
    -0.675 < baseline.A.x ∧ baseline.A.x < -0.674 ∧
    1.467 < baseline.A.y ∧ baseline.A.y < 1.468 ∧
    0.526 < baseline.B.x ∧ baseline.B.x < 0.527 ∧
    -1.311 < baseline.B.y ∧ baseline.B.y < -1.310 ∧
    1.891 < baseline.C.x ∧ baseline.C.x < 1.892 ∧
    0.928 < baseline.C.y ∧ baseline.C.y < 0.929 := by
  have u := (startTip.A.x.valid (by decide +kernel)).2.1
  have v := (startTip.A.y.valid (by decide +kernel)).2.1
  have w := (startTip.B.x.valid (by decide +kernel)).2.1
  have z := (startTip.B.y.valid (by decide +kernel)).2.1
  have r := (startTip.C.x.valid (by decide +kernel)).2.1
  have t := (startTip.C.y.valid (by decide +kernel)).2.1
  have between (s : Signal) (x lo hi : ℝ) (l k : ℤ) (hx : s.a=x) (h : s.I.encl s.a)
      (a : decide (l ≤ s.I.lo && s.I.hi ≤ k)=true)
      (b : lo*Box.K < (l:ℝ)) (c : (k:ℝ) < hi*Box.K) : lo<x ∧ x<hi := by
    simp only [decide_eq_true_eq,Bool.and_eq_true] at a
    subst x
    exact ⟨lt_of_mul_lt_mul_right (b.trans_le ((Int.cast_le.mpr a.1).trans h.1)) Box.kp.le,
      lt_of_mul_lt_mul_right ((h.2.trans (Int.cast_le.mpr a.2)).trans_lt c) Box.kp.le⟩
  obtain ⟨a,b⟩ := between _ baseline.A.x (-0.675) (-0.674) (-67420000000000) (-67410000000000)
    rfl u (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  obtain ⟨c,d⟩ := between _ baseline.A.y 1.467 1.468 146730000000000 146740000000000
    rfl v (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  obtain ⟨e,f⟩ := between _ baseline.B.x 0.526 0.527 52660000000000 52670000000000
    rfl w (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  obtain ⟨g,h⟩ := between _ baseline.B.y (-1.311) (-1.310) (-131010000000000) (-131001000000000)
    rfl z (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  obtain ⟨i,j⟩ := between _ baseline.C.x 1.891 1.892 189180000000000 189190000000000
    rfl r (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  obtain ⟨k,l⟩ := between _ baseline.C.y 0.928 0.929 92840000000000 92850000000000
    rfl t (by decide +kernel) (by norm_num [Box.K]) (by norm_num [Box.K])
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩

lemma width_positive (x : ℝ) : 0 < width x := by
  change 0 < √(1+x*x)
  exact Real.sqrt_pos_of_pos (by nlinarith [sq_nonneg x])

lemma contact_root : ∃ d : ℝ, rootWindow.encl d ∧ balance d=0 := by
  have l : balance (-41066450/100000000) < 0 := by
    apply neg_pos.mp
    exact (-(jointTest (-41066450/100000000))).pos (by decide +kernel)
  have u : 0 < balance (-41066449/100000000) :=
    (jointTest (-41066449/100000000)).pos (by decide +kernel)
  have c : ContinuousOn balance (Icc (-41066450/100000000) (-41066449/100000000)) := by
    obtain ⟨a,b,c,d,e,f,g,h,_⟩ := base_bounds
    have wn : ∀ x : ℝ, (√(1+x*x)) ≠ 0 := fun x => (width_positive x).ne'
    have w : ContinuousOn (wall baseline) (Icc (-41066450/100000000) (-41066449/100000000)) := by
      unfold wall
      apply continuousOn_const.div (by fun_prop)
      intro x hx
      have hi := hx.1
      have lo := hx.2
      apply ne_of_gt
      nlinarith only [b,e,g,h,hi,lo]
    unfold balance residual changeX changeY effect liftY width
    change ContinuousOn (fun d => fan*(10-baseline.A.x)+baseline.A.x-baseline.B.x+
        d*((fan+baseline.B.r)/√(1+d*d)) - wall baseline d*
        (fan*(unitH-baseline.A.y)+baseline.A.y-baseline.B.y+
          (fan+baseline.B.r)/√(1+d*d))+
        √(1+wall baseline d*wall baseline d)*(fan*baseline.A.r-baseline.A.r)) _
    fun_prop (disch:=exact fun x _ => wn x)
  obtain ⟨d,hd,e⟩ := intermediate_value_Icc (by norm_num) c
    (show (0:ℝ) ∈ Icc _ _ from ⟨l.le,u.le⟩)
  refine ⟨d,?_,e⟩
  rcases hd with ⟨p,q⟩
  norm_num [rootWindow,Box.encl,Box.K]
  constructor <;> linarith

def dStar := Classical.choose contact_root
lemma d_window : rootWindow.encl dStar := (Classical.choose_spec contact_root).1
lemma d_eq : balance dStar=0 := (Classical.choose_spec contact_root).2
def dS : Signal := Signal.scalar d_window
def Mstar := wall baseline dStar
def Xstar := changeX fan baseline baseline dStar
def Ystar := changeY unitH fan baseline baseline dStar

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

namespace Signal
def ranged (x : Signal) (l u : ℤ) :=
  x.ok && decide (l*Box.K < x.I.lo*1000) && decide (x.I.hi*1000 < u*Box.K)

lemma inside (x : Signal) (l u : ℤ) (h : x.ranged l u=true) :
    (l:ℝ)/1000 < x.a ∧ x.a < (u:ℝ)/1000 := by
  simp only [ranged,Bool.and_eq_true,decide_eq_true_eq] at h
  have ⟨a,b⟩ := (x.valid h.1.1).2.1
  have v : (l:ℝ)*Box.K < (x.I.lo:ℝ)*1000 := by exact_mod_cast h.1.2
  have w : (x.I.hi:ℝ)*1000 < (u:ℝ)*Box.K := by exact_mod_cast h.2
  constructor <;> apply lt_of_mul_lt_mul_right _ Box.kp.le <;> linarith only [a,b,v,w]

lemma inside_limit (x : Signal) (l u : ℤ) (h : x.ranged l u=true) :
    ∀ᶠ j in atTop, (l:ℝ)/1000 < x.f j ∧ x.f j < (u:ℝ)/1000 := by
  obtain ⟨p,q⟩ := x.inside l u h
  simp only [ranged,Bool.and_eq_true] at h
  exact (x.drift h.1.1).lim.eventually (Ioo_mem_nhds p q)

def model (a b : Signal) : Signal :=
  ⟨fun j => a.a+b.a*decay^j,a.a,b.a,a.I,b.I,a.ok && b.ok,by
    intro h
    obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp h
    have t := (Drift.const decay a.a).add ((Drift.const decay b.a).mul (Drift.scale dp du))
    exact ⟨t.rebase (by ring) (by ring),(a.valid p).2.1,(b.valid q).2.1⟩⟩

def prev (x : Signal) : Signal :=
  ⟨fun j => x.f (j-1),x.a,x.b/decay,x.I,x.J/((99:Box)/100),x.ok,by
    intro h
    have p : ((99:Box)/100).encl decay := by
      norm_num [Box.encl,decay]
      exact (show ((99:Box)/100).encl (99/100:ℝ) from
        (show (99:Box).encl 99 by
          change (Box.pint 99).encl 99; simpa using Box.exact_pint 99).div
          (show (100:Box).encl 100 by
            change (Box.pint 100).encl 100;simpa using Box.exact_pint 100) (by decide +kernel))
    obtain ⟨v,e,f⟩ := x.valid h
    exact ⟨(v.back 1).rebase rfl (by rw [pow_one]),e,f.div p (by decide +kernel)⟩⟩

end Signal

def sdM := wall startTip dS
def sdX := changeX sfan startTip startTip dS
def sdY := changeY sheight sfan startTip startTip dS
def dSeed : ℝ := 8/5
def mSeed := wall baseline dSeed

set_option maxHeartbeats 3000000 in
lemma joint_bounds :
    2.213 < Mstar ∧ Mstar < 2.214 ∧
    9.641 < Xstar ∧ Xstar < 9.642 ∧
    4.535 < Ystar ∧ Ystar < 4.536 ∧
    0.44 < mSeed ∧ mSeed < 0.45 ∧
    0.09 < 1+Mstar*dStar := by
  have a : (2213:ℝ)/1000 < Mstar ∧ Mstar < 2214/1000 := by
    have p := sdM.inside 2213 2214 (by decide +kernel)
    push_cast at p
    exact p
  have b : (9641:ℝ)/1000 < Xstar ∧ Xstar < 9642/1000 := by
    have p := sdX.inside 9641 9642 (by decide +kernel)
    push_cast at p
    exact p
  have c : (4535:ℝ)/1000 < Ystar ∧ Ystar < 4536/1000 := by
    have p := sdY.inside 4535 4536 (by decide +kernel)
    push_cast at p
    exact p
  have d : (440:ℝ)/1000 < mSeed ∧ mSeed < 450/1000 := by
    have p := (wall startTip (8/5)).inside 440 450 (by decide +kernel)
    push_cast at p
    exact p
  have e : (90:ℝ)/1000 < 1+Mstar*dStar := by
    have p := (1+sdM*dS).inside 90 100 (by decide +kernel)
    push_cast at p
    exact p.1
  rcases a with ⟨a₁,a₂⟩; rcases b with ⟨b₁,b₂⟩; rcases c with ⟨c₁,c₂⟩; rcases d with ⟨d₁,d₂⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

/-- The perturbations use rational rates, so only one root (dStar) is
needed in selecting all the limiting constants. False denotes the left. -/
def slow : Signal := 99/100
def sr4 : Signal := sfan*sfan*sfan*sfan
def slow3 : Signal := slow*slow*slow
def slow4 : Signal := slow3*slow
def nearRate (r : Bool) : Signal := if r then slow3 else slow4
def farRate (r : Bool) : Signal := if r then 1 else slow

def rA (r : Bool) := Signal.model sr4 (sr4*((99+1/20)/nearRate r-99))
def rB (r : Bool) := Signal.model sr4 (sr4*((99+19/20)/nearRate r-99))
def rC (r : Bool) := Signal.model sfan (sfan*((99+19/20)/farRate r-99))
def sRatio := Signal.model sfan sfan

def rate (r : Bool) : Signal := if r then 355975/100000 else 241682/100000
def angleR (r : Bool) := Signal.model dS (rate r)
def newCap (r : Bool) := cap (rA r) (rB r) (rC r) ⟨3,-sheight,1⟩ ⟨4,sheight,1⟩
def previousBead (p : Bead Signal) : Bead Signal := ⟨p.x.prev,p.y.prev,p.r.prev⟩
def oldCap (r : Bool) : Tip Signal :=
  ⟨previousBead (newCap r).A,previousBead (newCap r).B,previousBead (newCap r).C⟩

def newM (r : Bool) := wall (newCap r) (angleR r)
def oldM (r : Bool) := (newM r).prev
def newG (r : Bool) := residual sheight sRatio (newCap r) (oldCap r) (angleR r) (newM r)
def oldG (r : Bool) := residual sheight sRatio (newCap r) (oldCap r) (angleR r) (oldM r)

def liftR (r : Bool) := liftY sRatio (rB r) (angleR r)
def recede (r : Bool) := sRatio*10+(angleR r)*(liftR r)-(newCap r).B.x
def spacing (r : Bool) := sRatio*sheight+liftR r-(newCap r).B.y

set_option maxHeartbeats 5000000 in
lemma joint_signs (r : Bool) :
    (newM r).b < 0 ∧ (newG r).b < 0 ∧ 0 < (oldG r).b := by
  have h : ((-(newM r)).up && (-(newG r)).up && (oldG r).up)=true := by
    cases r <;> decide +kernel
  simp only [Bool.and_eq_true] at h
  exact ⟨neg_pos.mp ((-(newM r)).growth h.1.1),neg_pos.mp ((-(newG r)).growth h.1.2),
    (oldG r).growth h.2⟩

lemma joint_bases (r : Bool) : (newM r).a=Mstar ∧ (newG r).a=0 ∧ (oldG r).a=0 :=
  ⟨rfl,d_eq,d_eq⟩

lemma signs_persist (r : Bool) {m g G : ℕ → ℝ}
    (u : Drift decay m Mstar (newM r).b)
    (v : Drift decay g 0 (newG r).b)
    (w : Drift decay G 0 (oldG r).b) :
    ∀ᶠ j in atTop, m (j-1) < m j ∧ g j<0 ∧ 0<G j := by
  obtain ⟨p,q,t⟩ := joint_signs r
  have a : 0 < (newM r).b - (newM r).b/decay^1 := by norm_num [decay]; linarith only [p]
  have e := ((u.sub (u.back 1)).rebase (sub_self _) rfl).pos dp a
  filter_upwards [e,(v.neg.rebase neg_zero rfl).pos dp (neg_pos.mpr q),w.pos dp t]
    with j hj hk hl
  exact ⟨sub_pos.mp hj,neg_pos.mp hk,hl⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def Follows (s : Signal) (f : ℕ → ℝ) := Drift decay f s.a s.b
def BFollow (P : Bead Signal) (f : ℕ → Bead ℝ) :=
  Follows P.x (fun j => (f j).x) ∧ Follows P.y (fun j => (f j).y) ∧
  Follows P.r (fun j => (f j).r)
def TFollow (T : Tip Signal) (f : ℕ → Tip ℝ) :=
  BFollow T.A (fun j => (f j).A) ∧ BFollow T.B (fun j => (f j).B) ∧
  BFollow T.C (fun j => (f j).C)

namespace Follows

variable {s t : Signal} {f g : ℕ → ℝ}
lemma d (h : Follows s f) : Drift decay f s.a s.b := h
lemma lim (h : Follows s f) : Tendsto f atTop (𝓝 s.a) := h.d.lim
lemma add (u : Follows s f) (v : Follows t g) :
    Follows (s+t) (fun j => f j+g j) := u.d.add v.d
lemma sub (u : Follows s f) (v : Follows t g) :
    Follows (s-t) (fun j => f j-g j) := u.d.sub v.d
lemma neg (u : Follows s f) : Follows (-s) (fun j => -f j) := u.d.neg
lemma mul (u : Follows s f) (v : Follows t g) :
    Follows (s*t) (fun j => f j*g j) := u.d.mul v.d
lemma div (u : Follows s f) (v : Follows t g) (p : t.a≠0) :
    Follows (s/t) (fun j => f j/g j) := u.d.div v.d p
lemma root (u : Follows s f) (p : 0<s.a) :
    Follows (Signal.root s) (fun j => √(f j)) := u.d.sqrt p
lemma prev (u : Follows s f) : Follows s.prev (fun j => f (j-1)) :=
  (u.d.back 1).rebase rfl (by rw [pow_one];rfl)
lemma same (u : Follows s f) (e : f =ᶠ[atTop] g) : Follows s g := u.d.congr e

lemma one : Follows 1 (fun _ => 1) := Drift.const _ _
lemma two : Follows 2 (fun _ => 2) := Drift.const _ _
lemma three : Follows 3 (fun _ => 3) := Drift.const _ _
lemma four : Follows 4 (fun _ => 4) := Drift.const _ _
lemma ten : Follows 10 (fun _ => 10) := Drift.const _ _
lemma hconst : Follows sheight (fun _ => unitH) := sheight.drift (by decide +kernel)

lemma zero_rate (s : Signal) (h : Follows s (fun _ => s.a)) : s.b=0 := by
  exact tendsto_nhds_unique h.d.lin (Drift.const decay s.a).lin

lemma hyp (h : Follows s f) : Follows (width s) (fun j => width (f j)) := by
  apply (one.add (h.mul h)).root
  change 0 < 1 + s.a*s.a
  nlinarith [sq_nonneg s.a]

end Follows

lemma BFollow.prev {P : Bead Signal} {f : ℕ → Bead ℝ} (h : BFollow P f) :
    BFollow (previousBead P) (fun j => f (j-1)) := ⟨h.1.prev,h.2.1.prev,h.2.2.prev⟩

lemma TFollow.prev {r : Bool} {f : ℕ → Tip ℝ} (h : TFollow (newCap r) f) :
    TFollow (oldCap r) (fun j => f (j-1)) := ⟨h.1.prev,h.2.1.prev,h.2.2.prev⟩

lemma attach_follows {s : Signal} {P Q : Bead Signal}
    {f : ℕ → ℝ} {p q : ℕ → Bead ℝ}
    (a : Follows s f) (b : BFollow P p) (c : BFollow Q q)
    (u : 0<s.a) (v : 0<P.r.a) (w : 0<Q.r.a) (t : Bool) :
    BFollow (attach t s P Q) (fun j => attach t (f j) (p j) (q j)) := by
  have r := b.2.2
  have l := c.2.2
  have D := (r.add l).mul (r.add l)
  have d : ((P.r+Q.r)*(P.r+Q.r)).a ≠ 0 :=
    (mul_pos (add_pos v w) (add_pos v w)).ne'
  have A := ((a.mul (r.sub l)).add (r.mul (r.add l))).div D d
  have h : 0 < (s*P.r*Q.r*(s+P.r+Q.r)).a :=
    mul_pos (mul_pos (mul_pos u v) w) (add_pos (add_pos u v) w)
  have B := (Follows.two.mul ((((a.mul r).mul l).mul ((a.add r).add l)).root h)).div D d
  have X := c.1.sub b.1
  have Y := c.2.1.sub b.2.1
  cases t
  · exact ⟨(b.1.add (A.mul X)).sub (B.neg.mul Y),
      (b.2.1.add (A.mul Y)).add (B.neg.mul X),a⟩
  · exact ⟨(b.1.add (A.mul X)).sub (B.mul Y),
      (b.2.1.add (A.mul Y)).add (B.mul X),a⟩

lemma cap_follows (r : Bool) {f g l : ℕ → ℝ} {P Q : ℕ → Bead ℝ}
    (a : Follows (rA r) f) (b : Follows (rB r) g) (c : Follows (rC r) l)
    (p : BFollow ⟨3,-sheight,1⟩ P) (q : BFollow ⟨4,sheight,1⟩ Q) :
    TFollow (newCap r) (fun j => cap (f j) (g j) (l j) (P j) (Q j)) := by
  have p4 : 0 < sr4.a := by
    change 0 < fan*fan*fan*fan
    have := fan_pos
    positivity
  have z := attach_follows c p q fan_pos one_pos one_pos true
  have y := attach_follows b z p p4 fan_pos one_pos false
  have x := attach_follows a y z p4 p4 fan_pos true
  exact ⟨x,y,z⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Real

def reach : Signal := recede false + recede true / sfan
def len : ℝ := log fan

lemma fan_rate : sfan.b=0 := Follows.zero_rate _ (sfan.drift (by decide +kernel))
lemma height_rate : sheight.b=0 := Follows.zero_rate _ Follows.hconst
lemma len_pos : 0<len := log_pos fan_gt

/-- Match the recession of the fictitious points at the ends of each strip.
Lengths are measured between the abscissas log n and log b. -/
def wide := reach.a/(fan-1)
def narrow := (reach.b-fan*wide)/(fan/decay-1)

def nL := Classical.choose (choose_bands (wide*fan) (narrow*fan))
def nR := Classical.choose (Classical.choose_spec (choose_bands (wide*fan) (narrow*fan)))

lemma design :
    (∀ᶠ j in atTop, Even (nL j) ∧ Even (nR j)) ∧
      Mass nL 1 (-99) ∧ Mass nR fan (-99*fan) ∧
      Drift decay (fun j => (nR j:ℝ)-fan*nL j) (wide*fan) (narrow*fan) :=
  Classical.choose_spec (Classical.choose_spec (choose_bands (wide*fan) (narrow*fan)))

lemma left_len : Mass nL 1 (-99) := design.2.1
lemma right_len : Mass nR fan (-99*fan) := design.2.2.1

def span (j : ℕ) := log (nR j) - log (nL j)
lemma width_scale :
    Drift decay (fun j => (nL j:ℝ)*(span j-len)) wide narrow :=
  (span_limit left_len design.2.2.2).rebase (mul_div_cancel_right₀ _ fan_pos.ne')
    (mul_div_cancel_right₀ _ fan_pos.ne')

lemma width_jet : Drift decay span len 0 := by
  have t := (left_len.small one_pos).mul width_scale
  refine ((t.add (Drift.const decay len)).rebase (by ring) (by ring)).congr ?_
  filter_upwards [(left_len.top one_pos).eventually (eventually_gt_atTop 0)] with j hj
  rw [one_div,inv_mul_cancel_left₀ hj.ne',sub_add_cancel]

def side (r : Bool) := if r then nR else nL
def sideUnit (r : Bool) : ℝ := if r then fan else 1

lemma su_pos (r : Bool) : 0 < sideUnit r := by
  cases r
  · exact one_pos
  · exact fan_pos

lemma side_mass (r : Bool) : Mass (side r) (sideUnit r) (-99*sideUnit r) := by
  cases r
  · simpa only [side,sideUnit,Bool.false_eq_true,if_false,mul_one] using left_len
  · exact right_len

lemma side_top (r : Bool) : Tendsto (side r) atTop atTop := (side_mass r).goes (su_pos r)
lemma side_big (r : Bool) : Tendsto (fun j => (side r j:ℝ)) atTop atTop :=
  (side_mass r).top (su_pos r)

lemma side_small (r : Bool) : Drift decay (fun j => 1/(side r j:ℝ)) 0 0 :=
  (side_mass r).small (su_pos r)

def quotient (r : Bool) (j : ℕ) := (side r j:ℝ)/side r (j-1)
lemma quotient_fit (r : Bool) : Follows sRatio (quotient r) :=
  ratio_step (side_mass r) (su_pos r)

lemma side_ratio : Follows sfan (fun j => (nR j:ℝ)/nL j) :=
  (right_len.ratio left_len one_pos).rebase (div_one fan)
    (by rw [fan_rate];ring)

lemma side_ratio' : Drift decay (fun j => (nL j:ℝ)/nR j) (1/fan) 0 :=
  (left_len.ratio right_len fan_pos).rebase rfl (by have := fan_pos;field_simp;ring)

lemma prev_top : Tendsto (fun j : ℕ => j-1) atTop atTop :=
  tendsto_atTop.2 (fun k => (eventually_ge_atTop (k+1)).mono (fun j hj => by omega))

lemma reach_fit : Follows reach (fun j => (nL j:ℝ)*(span (j-1)-span j)) := by
  have r : Follows sRatio (fun j => (nL j:ℝ)/nL (j-1)) := quotient_fit false
  have h := (r.d.mul (width_scale.back 1)).sub width_scale
  have e : fan*wide-wide=reach.a := by
    unfold wide; have p := sub_pos.mpr fan_gt; field_simp
  have e' : fan*wide+fan*(narrow/decay^1)-narrow=reach.b := by
    have p : 0 < fan/decay - 1 := by
      rw [sub_pos,lt_div_iff₀ dp];linarith [fan_gt,du]
    rw [pow_one,show fan*wide+fan*(narrow/decay)-narrow=fan*wide+(fan/decay-1)*narrow by ring,
      narrow,mul_div_cancel₀ _ p.ne']
    ring
  refine (h.rebase e e').congr ?_
  filter_upwards [prev_top.eventually
    ((left_len.top one_pos).eventually (eventually_gt_atTop 0))] with j hj
  have p : 0<(nL (j-1):ℝ) := hj
  field_simp; ring

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def placeA (r : Bool) (j : ℕ) := slot nL (j-(if r then 3 else 4)) (if r then 5 else 4)
def placeB (r : Bool) (j : ℕ) := slot nL (j-(if r then 3 else 4)) (if r then 1 else 0)
def placeC (r : Bool) (j : ℕ) := slot nL (j-(if r then 0 else 1)) (if r then 3 else 2)

def heightA (r : Bool) (j : ℕ) := (side r j:ℝ)/placeA r j
def heightB (r : Bool) (j : ℕ) := (side r j:ℝ)/placeB r j
def heightC (r : Bool) (j : ℕ) := (side r j:ℝ)/placeC r j

lemma fit_A (r : Bool) : Follows (rA r) (heightA r) := by
  cases r
  · apply (cap_limit left_len (side_mass false) 4 4).rebase
    · change 1*fan^4=fan*fan*fan*fan;ring
    · change 1*fan^4*((99+(1:ℝ)/20)/decay^4-99)=fan*fan*fan*fan*
        ((99+1/20)/(decay*decay*decay*decay)-99)
      ring
  · apply (cap_limit left_len (side_mass true) 3 5).rebase
    · change fan*fan^3=fan*fan*fan*fan;ring
    · change fan*fan^3*((99+(1:ℝ)/20)/decay^3-99)=fan*fan*fan*fan*
        ((99+1/20)/(decay*decay*decay)-99)
      ring

lemma fit_B (r : Bool) : Follows (rB r) (heightB r) := by
  cases r
  · apply (cap_limit left_len (side_mass false) 4 0).rebase
    · change 1*fan^4=fan*fan*fan*fan;ring
    · change 1*fan^4*((99+(19:ℝ)/20)/decay^4-99)=fan*fan*fan*fan*
        ((99+19/20)/(decay*decay*decay*decay)-99)
      ring
  · apply (cap_limit left_len (side_mass true) 3 1).rebase
    · change fan*fan^3=fan*fan*fan*fan;ring
    · change fan*fan^3*((99+(19:ℝ)/20)/decay^3-99)=fan*fan*fan*fan*
        ((99+19/20)/(decay*decay*decay)-99)
      ring

lemma fit_C (r : Bool) : Follows (rC r) (heightC r) := by
  cases r
  · apply (cap_limit left_len (side_mass false) 1 2).rebase
    · change 1*fan^1=fan;ring
    · change 1*fan^1*((99+(19:ℝ)/20)/decay^1-99)=fan*((99+19/20)/decay-99)
      ring
  · apply (cap_limit left_len (side_mass true) 0 3).rebase
    · change fan*fan^0=fan;ring
    · change fan*fan^0*((99+(19:ℝ)/20)/decay^0-99)=fan*((99+19/20)/1-99)
      ring

def mark (r : Bool) (j i : ℕ) := if r then side r j-i else side r j+i
def mirror (r : Bool) (x : ℝ) := if r then -x else x

lemma mirror_twice (r : Bool) (x : ℝ) : mirror r (mirror r x)=x := by
  cases r <;> simp [mirror]

lemma Drift.mirr {f : ℕ → ℝ} {a b : ℝ} (h : Drift decay f a b) (r : Bool) :
    Drift decay (fun j => mirror r (f j)) (mirror r a) (mirror r b) := by
  cases r
  · exact h
  · exact h.neg

lemma mark_fit (r : Bool) (i : ℕ) :
    ∀ᶠ j in atTop, (mark r j i:ℝ)= (side r j:ℝ)+mirror r i := by
  filter_upwards [(side_top r).eventually (eventually_ge_atTop i)] with j hj
  cases r
  · simp [mark,mirror]
  · simp [mark,mirror,Nat.cast_sub hj,sub_eq_add_neg]

lemma mark_top (r : Bool) (i : ℕ) : Tendsto (fun j => mark r j i) atTop atTop := by
  refine tendsto_atTop.2 (fun k => ?_)
  filter_upwards [(side_top r).eventually (eventually_ge_atTop (k+i))] with j hj
  unfold mark;split <;> omega

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma bend_deriv {z : ℝ} (hz : z ≤ 1/10) :
    HasDerivAt (fun x : ℝ => 2*arcsin (1/√(4-x)) - π/3)
      (1/((4-z)*√(3-z))) z := by
  have a : 1 < 4-z := by linarith
  have b : 0 < 3-z := by linarith
  have h4 : 0 < 4-z := by linarith
  have h : 1 < √(4-z) := by simpa using sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) a
  have hp : 0 < √(4-z) := by linarith
  have hi : 1/√(4-z)<1 := (div_lt_one hp).mpr h
  have hn : 0 < 1/√(4-z) := by positivity
  have vd := ((hasDerivAt_id' z).const_sub 4).sqrt (by dsimp; linarith)
  have nv := vd.inv (by dsimp; positivity)
  have ar := hasDerivAt_arcsin (x:=(√(4-z))⁻¹) (by rw [← one_div]; linarith) (by rw [← one_div]; linarith)
  have der := ((ar.comp z nv).const_mul 2).sub_const (π/3)
  simp only [Function.comp_def, inv_eq_one_div] at der
  have id : 1-(1/√(4-z))^2=(3-z)/(4-z) := by
    rw [div_pow, sq_sqrt h4.le]; field_simp; ring
  rw [id, Real.sqrt_div b.le] at der
  convert der using 1
  all_goals try rfl
  all_goals field_simp
  all_goals exact Real.sq_sqrt h4.le

lemma bend_slope {a b : ℝ} (h : a < b) (hb : b ≤ 1/10) :
    ∃ t ∈ Set.Ioo a b, (2*arcsin (1/√(4-b))-π/3) - (2*arcsin (1/√(4-a))-π/3) =
      (b-a)*(1/((4-t)*√(3-t))) := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope
    (fun x : ℝ => 2*arcsin (1/√(4-x)) - π/3) (fun x : ℝ => 1/((4-x)*√(3-x))) h
    (fun x hx => (bend_deriv (hx.2.trans hb)).continuousAt.continuousWithinAt)
    (fun x hx => bend_deriv (hx.2.le.trans hb))
  exact ⟨t,ht,by rw [e,mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

lemma bend_deriv_bd {z : ℝ} (hz : z ≤ 1/10) :
    0 < 1/((4-z)*√(3-z)) ∧ 1/((4-z)*√(3-z)) ≤ 1/6 := by
  have q : 0 < 4-z := by linarith
  have b : 0 < 3-z := by linarith
  have e : 8/5 ≤ √(3-z) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_left e q.le])⟩

lemma bend_bound {z : ℝ} (hz : 0<z) (hz' : z ≤ 1/10) :
    0 ≤ 2*arcsin (1/√(4-z))-π/3 ∧ 2*arcsin (1/√(4-z))-π/3 ≤ z/6 := by
  obtain ⟨t,ht,e⟩ := bend_slope hz hz'
  have z0 : 2*arcsin (1/√(4-0))-π/3=0 := by
    rw [sub_zero, show √(4:ℝ)=2 by norm_num, ← sin_pi_div_six,
        arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  rw [z0,sub_zero,sub_zero] at e
  obtain ⟨l,u⟩ := bend_deriv_bd (ht.2.le.trans hz')
  rw [e]
  exact ⟨(mul_pos hz l).le, by nlinarith [mul_le_mul_of_nonneg_left u hz.le]⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Finset

/-- Solve the consecutive-sum recurrence using all the alternating tails. -/
lemma alt_halves (f : ℕ → ℝ) (hf : Antitone f) (h0 : Tendsto f atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ i, g i+g (i+1) = f i) ∧ (∀ i, g i ∈ Set.Icc 0 (f i)) ∧
    (Antitone (fun i => f i-f (i+1)) → Antitone g) := by
  have dec (i : ℕ) : Antitone (fun n : ℕ => f (n+i)) :=
    fun _ _ h => hf (Nat.add_le_add_right h i)
  choose g hg using fun i : ℕ =>
    (dec i).tendsto_alternating_series_of_tendsto_zero (h0.comp (tendsto_add_atTop_nat i))
  refine ⟨g,?_,?_,?_⟩
  · intro i
    have a := ((hg i).comp (tendsto_add_atTop_nat 1)).add (hg (i+1))
    apply tendsto_nhds_unique a
    refine tendsto_const_nhds.congr ?_
    intro n
    change f i = (∑ j ∈ range (n+1), (-1:ℝ)^j*f (j+i)) + ∑ j ∈ range n, (-1:ℝ)^j*f (j+(i+1))
    rw [sum_range_succ']
    simp only [zero_add, pow_zero, one_mul]
    have e : (∑ j ∈ range n, (-1:ℝ)^(j+1)*f (j+1+i)) =
        -∑ j ∈ range n, (-1:ℝ)^j*f (j+(i+1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show j+1+i=j+(i+1) by omega, pow_succ]
      ring
    rw [e]; ring
  · intro i
    exact ⟨by simpa using (dec i).alternating_series_le_tendsto (hg i) 0,
      by simpa using (dec i).tendsto_le_alternating_series (hg i) 0⟩
  · intro hd
    apply antitone_nat_of_succ_le
    intro i
    let d := fun n : ℕ => f (n+i) - f (n+i+1)
    have hd' : Antitone d := fun _ _ h => hd (Nat.add_le_add_right h i)
    have hdlim : Tendsto (fun n => ∑ j ∈ range n, (-1:ℝ)^j*d j) atTop (𝓝 (g i-g (i+1))) := by
      refine ((hg i).sub (hg (i+1))).congr ?_
      intro n
      simp only [d,mul_sub,Finset.sum_sub_distrib,add_assoc]
    apply sub_nonneg.mp
    simpa using hd'.alternating_series_le_tendsto hdlim 0

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma bend_halves (z : ℕ → ℝ) (hpos : ∀ i, 0 < z i) (hb : ∀ i, z i ≤ 1/10)
    (hd : ∀ i, z (i+1) < z i)
    (hc : ∀ i, z (i+1)-z (i+2) ≤ z i-z (i+1)) (h0 : Tendsto z atTop (𝓝 0)) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ i, 0 ≤ a i ∧ a i ≤ z i/6) ∧
      ∀ i, a i+a (i+1)=2*arcsin (1/√(4-z i))-π/3 := by
  let f (i : ℕ) := 2*arcsin (1/√(4-z i))-π/3
  have bd (i : ℕ) : 0 ≤ f i ∧ f i ≤ z i/6 := bend_bound (hpos i) (hb i)
  have hlim : Tendsto f atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (show Tendsto (fun i => z i/6) atTop (𝓝 0) by simpa using h0.div_const 6)
    (fun i => (bd i).1) (fun i => (bd i).2)
  choose t h e using fun i => bend_slope (hd i) (hb i)
  have d : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    exact sub_nonneg.mp ((e i).ge.trans' (mul_nonneg (sub_nonneg.mpr (hd i).le)
      (bend_deriv_bd ((h i).2.le.trans (hb i))).1.le))
  have c : Antitone (fun i => f i - f (i+1)) := by
    apply antitone_nat_of_succ_le
    intro i
    change f (i+1)-f (i+2) ≤ f i-f (i+1)
    unfold f
    rw [e i,e (i+1)]
    have hy := (h i).2.le.trans (hb i)
    have hx := (h (i+1)).2.trans (h i).1
    refine mul_le_mul (hc i) ?_ (bend_deriv_bd (hx.le.trans hy)).1.le (sub_nonneg.mpr (hd i).le)
    refine one_div_le_one_div_of_le (mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))) ?_
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (by linarith)
  obtain ⟨a,ea,ba,ma⟩ := alt_halves f d hlim
  exact ⟨a,ma c,fun i => ⟨(ba i).1, (ba i).2.trans (bd i).2⟩,ea⟩

lemma inverse_sq_gap (x : ℝ) (h : 0 < x) :
    1/(x+1)^2-1/(x+1+1)^2 ≤ 1/x^2-1/(x+1)^2 := by
  field_simp
  linarith [sq_nonneg x]

lemma strip_angles (D : ℕ → ℝ) (hD : ∀ i, 8 ≤ D i) (step : ∀ i, D (i+1)=D i+1)
    (lim : Tendsto D atTop atTop) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1/(6*(D i)^2)) ∧
      ∀ i, a i+a (i+1)=2*arcsin (1/√(4-1/(D (i+1))^2))-π/3 := by
  let z (i : ℕ) := 1 / (D (i+1))^2
  have p (i : ℕ) : 0 < D i := by linarith [hD i]
  have zp (i) : 0 < z i := one_div_pos.mpr (sq_pos_of_pos (p _))
  have zb (i) : z i ≤ 1/10 := by
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hD (i+1)])
  have zd (i) : z (i+1) < z i := by
    unfold z
    apply one_div_lt_one_div_of_lt (sq_pos_of_pos (p _))
    rw [step (i+1)]
    nlinarith [p (i+1)]
  have zc (i) : z (i+1)-z (i+2) ≤ z i-z (i+1) := by
    unfold z
    rw [step (i+2),step (i+1)]
    exact inverse_sq_gap _ (p _)
  have z0 : Tendsto z atTop (𝓝 0) := by
    have l : Tendsto (fun i => (D (i+1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (lim.comp (tendsto_add_atTop_nat 1))
    simpa [z, one_div] using l.pow 2
  obtain ⟨a,ha,hb,he⟩ := bend_halves z zp zb zd zc z0
  refine ⟨a,ha,fun i => ⟨(hb i).1,(hb i).2.trans ?_⟩,he⟩
  unfold z
  rw [step i]
  have := p i
  field_simp
  linarith

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma angle_ranges {d a : ℝ} (hd : 8≤d) (ha : 0≤a) (hb : a ≤ 1/(6*d^2)) :
    0 ≤ π/3-a ∧ π/3-a ≤ π/2 ∧
    0 ≤ √3/2-sin (π/3-a) ∧ √3/2-sin (π/3-a) ≤ a ∧
    1/2 ≤ cos (π/3-a) ∧ cos (π/3-a) ≤ 1/2+a := by
  have h : 0<d := by linarith
  have tiny : 1/(6*d^2) ≤ 1/6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have l : 0 ≤ π/3-a := by linarith [pi_gt_three]
  have u : π/3-a ≤ π/2 := by linarith [pi_pos]
  have m := sin_le_sin_of_le_of_le_pi_div_two (x:=π/3-a) (y:=π/3)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  have n := cos_le_cos_of_nonneg_of_le_pi (x:=π/3-a) (y:=π/3) l
    (by linarith [pi_pos]) (by linarith)
  have s := abs_le.mp (abs_sin_sub_sin_le (π/3) (π/3-a))
  have c := abs_le.mp (abs_cos_sub_cos_le (π/3) (π/3-a))
  rw [show π/3-(π/3-a)=a by ring,abs_of_nonneg ha,sin_pi_div_three] at s
  rw [show π/3-(π/3-a)=a by ring,abs_of_nonneg ha,cos_pi_div_three] at c
  rw [sin_pi_div_three] at m
  rw [cos_pi_div_three] at n
  exact ⟨l,u,sub_nonneg.mpr m,s.2,n,by linarith only [c.1]⟩

lemma total_loss {d a : ℝ} (hd : 8≤d) (ha : 0≤a) (hb : a ≤ 1/(6*d^2)) :
    0 ≤ (1/d+1/(d+1))*(√3/2-sin (π/3-a)) ∧
    (1/d+1/(d+1))*(√3/2-sin (π/3-a)) ≤ 1/(3*d^3) := by
  obtain ⟨_,_,l,u,_⟩ := angle_ranges hd ha hb
  have h : 0 < d := by linarith
  refine ⟨mul_nonneg (by positivity) l,?_⟩
  calc
    _ ≤ (1/d+1/d)*(1/(6*d^2)) := by
      apply mul_le_mul _ (u.trans hb) l (by positivity)
      exact add_le_add le_rfl (one_div_le_one_div_of_le h (by linarith))
    _ = _ := by field_simp; ring

lemma height_chain {D a : ℕ → ℝ} (hd : ∀ i, 8≤D i) (step : ∀ i, D (i+1)=D i+1)
    (lim : Tendsto D atTop atTop) (ma : Antitone a)
    (ha : ∀ i, 0≤a i ∧ a i ≤ 1/(6*(D i)^2)) :
    ∃ u : ℕ → ℝ,
      (∀ i, √3/2 / D i - 1/(3*(D i)^3) ≤ u i ∧ u i ≤ √3/2 / D i) ∧
      ∀ i, u i+u (i+1)=(1/D i+1/D (i+1))*sin (π/3-a i) := by
  let f (i : ℕ) := (1/D i+1/D (i+1))*(√3/2-sin (π/3-a i))
  have p (i) : 0 < D i := by linarith [hd i]
  have bd (i) : 0 ≤ f i ∧ f i ≤ 1/(3*(D i)^3) := by
    dsimp [f]; rw [step i]
    exact total_loss (hd i) (ha i).1 (ha i).2
  have l : Tendsto (fun i => (D i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp lim
  have z : Tendsto f atTop (𝓝 0) := by
    have u : Tendsto (fun i => 1/(3*(D i)^3)) atTop (𝓝 0) := by
      simpa [one_div,mul_inv_rev] using (l.pow 3).mul_const ((3:ℝ)⁻¹)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun i => (bd i).1) (fun i => (bd i).2)
  have md : Monotone D := monotone_nat_of_le_succ fun i => by rw [step i]; linarith
  have ad : Antitone f := by
    intro i j hij
    have b (k) := angle_ranges (hd k) (ha k).1 (ha k).2
    exact mul_le_mul
      (add_le_add (one_div_le_one_div_of_le (p i) (md hij))
        (one_div_le_one_div_of_le (p _) (md (Nat.succ_le_succ hij))))
      (sub_le_sub_left (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(b i).1,pi_pos]) (b j).2.1 (sub_le_sub_left (ma hij) _)) _)
      (b j).2.2.1 (add_nonneg (one_div_pos.mpr (p _)).le (one_div_pos.mpr (p _)).le)
  obtain ⟨g,hg,gb,_⟩ := alt_halves f ad z
  refine ⟨fun i => √3/2 / D i - g i, fun i =>
    ⟨sub_le_sub_left ((gb i).2.trans (bd i).2) _, sub_le_self _ (gb i).1⟩, ?_⟩
  intro i
  have e := hg i
  dsimp [f] at e
  linear_combination -e

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma height_const : (4:ℝ)/5 ≤ √3/2 ∧ √3/2 < 1 := by
  obtain ⟨l,u⟩ : 8/5 ≤ √3 ∧ √3 < 2 := by constructor <;> norm_num <;> nlinarith [Real.sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ)≤3)]
  constructor <;> linarith

lemma height_positive {x h : ℝ} (hx : 8 ≤ x) (hh : 4/5 ≤ h) :
    0 < h/x - 1/(3*x^3) - h/(x+1) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
lemma sag_estimate {x h : ℝ} (hx : 8 ≤ x) (hh : 4/5 ≤ h) :
    (h/(x+1)-h/(x+2)+1/(3*(x+2)^3))*((1/x+1/(x+1))/2+1/(3*x^3)) <
    (h/x-1/(3*x^3)-h/(x+1))*((1/(x+1)+1/(x+2))/2) := by
  have p : 0<x := by linarith
  field_simp
  rw [← sub_pos]
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
  ring_nf
  positivity

lemma weighted_sag {x h a b c u v : ℝ} (hx : 8 ≤ x) (hh : 4/5 ≤ h)
    (ha : h/x - 1/(3*x^3) ≤ a) (hb : b ≤ h/(x+1))
    (hc : h/(x+2) - 1/(3*(x+2)^3) ≤ c)
    (hu : 0 < u) (hu' : u ≤ (1/x+1/(x+1))/2+1/(3*x^3))
    (hv : (1/(x+1)+1/(x+2))/2 ≤ v) :
    (b-c)*u < (a-b)*v := by
  have p : 0 < x := by linarith
  have A : 0<h/x-1/(3*x^3)-h/(x+1) := height_positive hx hh
  have B : 0≤h/(x+1)-h/(x+2)+1/(3*(x+2)^3) := by
    have e := div_le_div_of_nonneg_left (show 0≤h by linarith)
      (show 0<x+1 by linarith) (show x+1 ≤ x+2 by linarith)
    exact add_nonneg (sub_nonneg.mpr e) (by positivity)
  exact lt_of_le_of_lt (mul_le_mul (show b-c ≤ _ by linarith only [hb,hc]) hu' hu.le B)
    ((sag_estimate hx hh).trans_le (mul_le_mul (by linarith only [ha,hb])
      hv (by positivity) (by linarith only [A,ha,hb])))

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma log_error (x : ℝ) (hx : 0<x) :
    |log (x+1)-log x - (1/x+1/(x+1))/2| ≤ 1/x^3 := by
  let f (t : ℝ) := log (x+t)-t/x+t^2/(2*x^2)
  have df (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (t^2/(x^2*(x+t))) t := by
    have h : 0 < x+t := add_pos_of_pos_of_nonneg hx ht.1
    have A := ((hasDerivAt_id' t).const_add x).log (show x+t≠0 from h.ne')
    have B := (hasDerivAt_id' t).div_const x
    have C := ((hasDerivAt_id' t).pow 2).div_const (2*x^2)
    convert (A.sub B).add C using 1 <;> try rfl
    norm_num
    field_simp
    ring
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f (fun t => t^2/(x^2*(x+t)))
    (by norm_num : (0:ℝ)<1) (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => df t (Set.Ioo_subset_Icc_self ht))
  have l := ht.1
  have r := ht.2
  have pos : 0≤t^2/(x^2*(x+t)) := by positivity
  have u : t^2/(x^2*(x+t)) ≤ 1/x^3 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) hx.le]
  have e : (1/x+1/(x+1))/2-(1/x-1/(2*x^2))=1/(2*x^2*(x+1)) := by
    field_simp
    ring
  have v : 0 ≤ 1/(2*x^2*(x+1)) := by positivity
  have w : 1/(2*x^2*(x+1)) ≤ 1/x^3 := by
    field_simp
    linarith
  simp only [f, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, zero_div, div_one] at h
  apply abs_le.mpr
  constructor <;> linarith only [h,e,v,w,u,pos]

lemma horizontal_estimate {d a : ℝ} (hd : 8≤d) (ha : 0≤a) (hb : a ≤ 1/(6*d^2)) :
    (1/d+1/(d+1))/2 ≤ (1/d+1/(d+1))*cos (π/3-a) ∧
    (1/d+1/(d+1))*cos (π/3-a) ≤ (1/d+1/(d+1))/2+1/(3*d^3) := by
  have h : 0<d := by linarith
  obtain ⟨_,_,_,_,l,u⟩ := angle_ranges hd ha hb
  have z : 0 < 1/d+1/(d+1) := by positivity
  have e : 1/d+1/(d+1) ≤ 2/d := by
    rw [show 2/d=1/d+1/d by ring]
    exact add_le_add le_rfl (one_div_le_one_div_of_le h (by linarith))
  have v := mul_le_mul_of_nonneg_left l z.le
  have w := mul_le_mul e hb ha (show 0≤2/d by positivity)
  have eq : 2/d*(1/(6*d^2)) = 1/(3*d^3) := by field_simp; ring
  constructor <;> linarith [mul_le_mul_of_nonneg_left u z.le]

lemma strip_log_bound {d a : ℝ} (hd : 8≤d) (ha : 0≤a) (hb : a ≤ 1/(6*d^2)) :
    |(1/d+1/(d+1))*cos (π/3-a)-(log (d+1)-log d)| ≤ 2/d^2-2/(d+1)^2 := by
  have h : 0<d := by linarith
  have e : 1/d^3+1/(3*d^3) ≤ 2/d^2-2/(d+1)^2 := by
    field_simp
    nlinarith
  obtain ⟨l,u⟩ := horizontal_estimate hd ha hb
  obtain ⟨v,w⟩ := abs_le.mp (log_error d h)
  apply abs_le.mpr
  constructor <;> linarith [show 0<1/(3*d^3) by positivity]

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- An exact primitive within a prescribed error band. -/
lemma band_primitive (u x e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, |u i-(x (i+1)-x i)| ≤ e i-e (i+1)) :
    ∃ X : ℕ → ℝ, (∀ i, |X i-x i| ≤ e i) ∧ (∀ i, X (i+1)-X i=u i) := by
  let y (i : ℕ) := ∑ j ∈ Finset.range i, u j
  let l (i : ℕ) := y i - x i - e i
  let r (i : ℕ) := y i - x i + e i
  have step (i) : y (i+1) = y i + u i := Finset.sum_range_succ _ _
  have ml : Monotone l := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp [l]; linarith only [step i,(abs_le.mp (h i)).1]
  have mr : Antitone r := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [r]; linarith only [step i,(abs_le.mp (h i)).2]
  have mid (i) : l i ≤ r i := by dsimp [l,r]; linarith only [he i]
  have cross (i j : ℕ) : l i ≤ r j := by
    rcases le_total i j with h | h
    · exact (ml h).trans (mid j)
    · exact (mid i).trans (mr h)
  have b (i) : r i ∈ upperBounds (Set.range l) := by
    rintro z ⟨j,rfl⟩; exact cross j i
  let M := sSup (Set.range l)
  refine ⟨fun i => y i-M,?_,?_⟩
  · intro i
    have t : l i ≤ M := le_csSup (show BddAbove (Set.range l) from ⟨r 0,b 0⟩)
      (Set.mem_range_self i)
    have q : M ≤ r i := csSup_le (Set.range_nonempty _) (b i)
    dsimp [l,r] at t q
    apply abs_le.mpr
    constructor <;> linarith only [t,q]
  · intro i
    simp only [step]; ring

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

lemma long_cos {d a b : ℝ} (h : 8 ≤ d)
    (e : a+b=2*arcsin (1/√(4-1/d^2))-π/3) :
    cos ((π/3-a)+(π/3-b)) = 2/(4-1/d^2)-1 := by
  have dp : 0 < d := by linarith
  have up : 1/d^2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have bot : 0 < 4-1/d^2 := by linarith
  have b₁ : 1 ≤ √(4-1/d^2) := le_sqrt_of_sq_le (by linarith)
  have b₂ : 1/√(4-1/d^2) ≤ 1 := (div_le_one (by linarith)).mpr b₁
  have b₃ : -1 ≤ 1/√(4-1/d^2) := by
    have : 0 < 1/√(4-1/d^2) := by positivity
    linarith
  have e' : (π/3-a)+(π/3-b)=π-2*arcsin (1/√(4-1/d^2)) := by linarith
  rw [e',cos_pi_sub,cos_two_mul',cos_arcsin,sin_arcsin b₃ b₂,
    sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr b₂) (show 0 ≤ 1+1/√(4-1/d^2) by linarith)]),
    div_pow,sq_sqrt bot.le]
  ring

lemma tri_dist (A B α β : ℝ) :
    (A*cos α+B*cos β)^2+(A*sin α-B*sin β)^2 =
    A^2+B^2+2*A*B*cos (α+β) := by
  rw [cos_add]
  linear_combination A^2*sin_sq_add_cos_sq α + B^2*sin_sq_add_cos_sq β

lemma short_dist (A α : ℝ) :
    (A*cos α)^2+(A*sin α)^2 = A^2 := by
  linear_combination A^2*sin_sq_add_cos_sq α

lemma rcp_lengths (d : ℝ) (h : 8 ≤ d) :
    (1/(d-1)+1/d)^2+(1/d+1/(d+1))^2 +
    2*(1/(d-1)+1/d)*(1/d+1/(d+1))*(2/(4-1/d^2)-1) =
    (1/(d-1)+1/(d+1))^2 := by
  have dp : 0<d := by linarith
  have dm : 0<d-1 := by linarith
  have bot : 0<4-1/d^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith
  have bot' : 0<4*d^2-1 := by nlinarith
  have e : 2/(4-1/d^2) = 2*d^2/(4*d^2-1) := by
    rw [div_eq_div_iff bot.ne' bot'.ne']
    field_simp
  have w : 0 < (d^2*4-1) := by nlinarith
  have w' : 0 < (-1+d^2*4) := by nlinarith
  rw [e]
  field_simp [bot'.ne',w.ne',w'.ne']
  ring

lemma long_dist (d a b : ℝ) (h : 8 ≤ d)
    (e : a+b=2*arcsin (1/√(4-1/d^2))-π/3) :
    ((1/(d-1)+1/d)*cos (π/3-a)+(1/d+1/(d+1))*cos (π/3-b))^2+
    ((1/(d-1)+1/d)*sin (π/3-a)-(1/d+1/(d+1))*sin (π/3-b))^2 =
    (1/(d-1)+1/(d+1))^2 := by
  rw [tri_dist,long_cos h e, rcp_lengths _ h]

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

/- A uniform strip for the full infinite sequence. Any finite interval may
be cut out of it. The sag inequality is strict at every internal index. -/
set_option maxHeartbeats 1500000 in
lemma strip_rail (D : ℕ → ℝ) (hD : ∀ i, 8≤D i) (step : ∀ i, D (i+1)=D i+1)
    (lim : Tendsto D atTop atTop) :
    ∃ X u : ℕ → ℝ, ∀ i,
      |X i-log (D i)| ≤ 2/(D i)^2 ∧
      √3/2/D i - 1/(3*(D i)^3) ≤ u i ∧ u i ≤ √3/2/D i ∧ 0<u i ∧
      (1/D i+1/D (i+1))/2 ≤ X (i+1)-X i ∧
      X (i+1)-X i ≤ (1/D i+1/D (i+1))/2+1/(3*(D i)^3) ∧
      (X (i+1)-X i)^2+(u i+u (i+1))^2=(1/D i+1/D (i+1))^2 ∧
      (X (i+2)-X i)^2+(u i-u (i+2))^2=(1/D i+1/D (i+2))^2 ∧
      (u (i+1)-u (i+2))*(X (i+1)-X i) < (u i-u (i+1))*(X (i+2)-X (i+1)) := by
  obtain ⟨a,ma,ha,ea⟩ := strip_angles D hD step lim
  obtain ⟨u,hu,eu⟩ := height_chain hD step lim ma ha
  let d (i : ℕ) := (1/D i+1/D (i+1))*cos (π/3-a i)
  have hd (i : ℕ) : |d i-(log (D (i+1))-log (D i))| ≤ 2/(D i)^2-2/(D (i+1))^2 := by
    dsimp [d]; rw [step i]
    exact strip_log_bound (hD i) (ha i).1 (ha i).2
  obtain ⟨X,hX,eX⟩ := band_primitive d (fun i => log (D i)) (fun i => 2/(D i)^2)
    (fun i => by positivity) hd
  have hor (i : ℕ) :
      (1/D i+1/D (i+1))/2 ≤ X (i+1)-X i ∧
      X (i+1)-X i ≤ (1/D i+1/D (i+1))/2+1/(3*(D i)^3) := by
    rw [eX]; dsimp [d]; rw [step i]
    exact horizontal_estimate (hD i) (ha i).1 (ha i).2
  have pd (i : ℕ) : 0 < D i := by linarith [hD i]
  refine ⟨X,u,?_⟩
  intro i
  refine ⟨hX i, (hu i).1,(hu i).2,?_,(hor i).1,(hor i).2,?_,?_,?_⟩
  · have h := height_positive (hD i) height_const.1
    have h' : 0 < √3/2/(D i+1) := by have := pd i; positivity
    linarith only [h,h',(hu i).1]
  · rw [eX,eu]
    exact short_dist _ _
  · rw [show X (i+2)-X i=(X (i+1)-X i)+(X (i+2)-X (i+1)) by ring,
      show u i-u (i+2)=(u i+u (i+1))-(u (i+1)+u (i+2)) by ring,
      eX i,eX (i+1),eu i,eu (i+1)]
    have lr := long_dist (D (i+1)) _ _ (hD _) (ea i)
    rw [show D (i+1)-1=D i by rw [step];ring, ← step (i+1)] at lr
    exact lr
  · have e := step i
    have e' : D (i+2)=D i+2 := by rw [step (i+1),step i]; ring
    have h₁ := (hu (i+1)).2
    have h₂ := (hu (i+2)).1
    have hu' := (hor i).2
    have hv := (hor (i+1)).1
    have p : 0 < X (i+1)-X i := lt_of_lt_of_le (by
      have := pd i; have := pd (i+1); positivity) (hor i).1
    rw [e] at h₁ hu'
    rw [e'] at h₂
    rw [e,e'] at hv
    exact weighted_sag (hD i) height_const.1 (hu i).1 h₁ h₂ p hu' hv

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real

/-- One choice of all ordinary centers, with radius 1/i on the domain i ≥ 8.
The actual ordinate has alternating sign and magnitude u i. -/
lemma ordinary_centers :
    ∃ X u : ℕ → ℝ, ∀ i : ℕ, 8 ≤ i →
      |X i-log i| ≤ 2/(i:ℝ)^2 ∧
      √3/2/i - 1/(3*(i:ℝ)^3) ≤ u i ∧ u i ≤ √3/2/i ∧ 0<u i ∧
      (1/(i:ℝ)+1/((i:ℝ)+1))/2 ≤ X (i+1)-X i ∧
      X (i+1)-X i ≤ (1/(i:ℝ)+1/((i:ℝ)+1))/2+1/(3*(i:ℝ)^3) ∧
      (X (i+1)-X i)^2+(u i+u (i+1))^2=(1/(i:ℝ)+1/((i:ℝ)+1))^2 ∧
      (X (i+2)-X i)^2+(u i-u (i+2))^2=(1/(i:ℝ)+1/((i:ℝ)+2))^2 ∧
      (u (i+1)-u (i+2))*(X (i+1)-X i) < (u i-u (i+1))*(X (i+2)-X (i+1)) := by
  obtain ⟨X,u,h⟩ := strip_rail (fun i : ℕ => (i:ℝ)+8)
    (fun i => by simp) (fun i => by push_cast; ring)
    (tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop)
  refine ⟨fun i => X (i-8),fun i => u (i-8),fun i hi => ?_⟩
  have t := h (i-8)
  have a : (↑(i-8) : ℝ)+8=i := by rw [Nat.cast_sub hi]; norm_num
  have b : (↑(i-8+1) : ℝ)+8=(i:ℝ)+1 := by push_cast; linarith
  have c : (↑(i-8+2) : ℝ)+8=(i:ℝ)+2 := by push_cast; linarith
  rw [a,b,c] at t
  simp only [show i+1-8=i-8+1 by omega,show i+2-8=i-8+2 by omega]
  exact t

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Real
noncomputable section

def railX := Classical.choose ordinary_centers
def railH := Classical.choose (Classical.choose_spec ordinary_centers)
lemma rail (i : ℕ) (hi : 8 ≤ i) :
      |railX i-log i| ≤ 2/(i:ℝ)^2 ∧
      unitH/i - 1/(3*(i:ℝ)^3) ≤ railH i ∧ railH i ≤ unitH/i ∧ 0<railH i ∧
      (1/(i:ℝ)+1/((i:ℝ)+1))/2 ≤ railX (i+1)-railX i ∧
      railX (i+1)-railX i ≤ (1/(i:ℝ)+1/((i:ℝ)+1))/2+1/(3*(i:ℝ)^3) ∧
      (railX (i+1)-railX i)^2+(railH i+railH (i+1))^2=(1/(i:ℝ)+1/((i:ℝ)+1))^2 ∧
      (railX (i+2)-railX i)^2+(railH i-railH (i+2))^2=(1/(i:ℝ)+1/((i:ℝ)+2))^2 ∧
      (railH (i+1)-railH (i+2))*(railX (i+1)-railX i) <
      (railH i-railH (i+1))*(railX (i+2)-railX (i+1)) :=
  Classical.choose_spec (Classical.choose_spec ordinary_centers) i hi

lemma scaled_error {r : Bool} {i : ℕ} {a b : ℝ} {f g : ℕ → ℝ}
    (h : Drift decay (fun j => (side r j:ℝ)*f j) a b)
    (e : ∀ᶠ j in atTop, |g j-f j| ≤ 2/(mark r j i:ℝ)^2) :
    Drift decay (fun j => (side r j:ℝ)*g j) a b := by
  have q := (offset_limit (side_mass r) (su_pos r) (mark_fit r i)).2
  have u := vanish (side_small r) ((q.lim.mul q.lim).const_mul 2)
  apply h.close u
  filter_upwards [e,(side_big r).eventually (eventually_gt_atTop 0)] with j hj pj
  have y : 0<(side r j:ℝ) := pj
  rw [←mul_sub,abs_mul,abs_of_pos y]
  refine (mul_le_mul_of_nonneg_left hj y.le).trans_eq ?_
  field_simp

lemma rail_limits (r : Bool) (i : ℕ) :
    Drift decay (fun j => (side r j:ℝ)*(railX (mark r j i)-log (side r j))) (mirror r i) 0 ∧
    Drift decay (fun j => (side r j:ℝ)*railH (mark r j i)) unitH 0 ∧
    Drift decay (fun j => (side r j:ℝ)/mark r j i) 1 0 := by
  obtain ⟨h,t⟩ := offset_limit (side_mass r) (su_pos r) (mark_fit r i)
  refine ⟨scaled_error (i:=i) h ?_,?_,t⟩
  · filter_upwards [(mark_top r i).eventually (eventually_ge_atTop 8)] with j hj
    rw [sub_sub_sub_cancel_right]
    exact (rail _ hj).1
  · have x : Drift decay (fun j => (side r j:ℝ)*(unitH/(mark r j i))) unitH 0 := by
      refine ((t.mul (Drift.const decay unitH)).rebase (by ring) (by ring)).congr ?_
      filter_upwards with j;ring
    apply scaled_error (i:=i) x
    filter_upwards [(mark_top r i).eventually (eventually_ge_atTop 8)] with j hj
    obtain ⟨_,u,v,_⟩ := rail _ hj
    have k : (8:ℝ) ≤ mark r j i := by exact_mod_cast hj
    have p : 0<(mark r j i:ℝ) := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr v)]
    refine le_trans (show -(railH (mark r j i)-unitH/mark r j i) ≤ 1/(3*(mark r j i:ℝ)^3)
      by linarith) ?_
    field_simp;linarith

def alt (i : ℕ) (x : ℝ) := if Even i then x else -x
def sample (r : Bool) (j i : ℕ) : Bead ℝ :=
  ⟨mirror r ((side r j:ℝ)*(railX (mark r j i)-log (side r j))),
   alt i ((side r j:ℝ)*railH (mark r j i)),(side r j:ℝ)/mark r j i⟩

lemma sample_fit (r : Bool) (i : ℕ) :
    Drift decay (fun j => (sample r j i).x) i 0 ∧
    Drift decay (fun j => (sample r j i).y) (alt i unitH) 0 ∧
    Drift decay (fun j => (sample r j i).r) 1 0 := by
  obtain ⟨x,y,z⟩ := rail_limits r i
  refine ⟨(x.mirr r).rebase (mirror_twice r _) (by cases r <;> simp [mirror]),?_,z⟩
  by_cases hi : Even i
  · simpa only [sample,alt,hi,if_true] using y
  · simpa only [sample,alt,hi,if_false,neg_zero] using y.neg

def actual (r : Bool) (j : ℕ) : Tip ℝ :=
  cap (heightA r j) (heightB r j) (heightC r j) (sample r j 3) (sample r j 4)

lemma end_fit (r : Bool) : TFollow (newCap r) (actual r) := by
  apply cap_follows r (fit_A r) (fit_B r) (fit_C r)
  · obtain ⟨a,b,c⟩ := sample_fit r 3
    exact ⟨a.rebase (by push_cast;rfl) rfl,b.rebase (by simp [alt];rfl)
      (by change (0:ℝ)= -sheight.b; rw [height_rate,neg_zero]),c⟩
  · obtain ⟨a,b,c⟩ := sample_fit r 4
    exact ⟨a.rebase (by push_cast;rfl) rfl,b.rebase (by simp [alt];rfl) height_rate.symm,c⟩

lemma disk_ten (r : Bool) :
    BFollow ⟨10,sheight,1⟩ (fun j => sample r j 10) := by
  obtain ⟨a,b,c⟩ := sample_fit r 10
  exact ⟨a.rebase (by push_cast;rfl) rfl,b.rebase (by simp [alt];rfl) height_rate.symm,c⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def point (D : Bead ℝ) : ℂ := ⟨D.x,D.y⟩
def flipX (r : Bool) (z : ℂ) : ℂ := ⟨mirror r z.re,z.im⟩

def CD (f : ℕ → ℂ) (a b : ℂ) :=
  Drift decay (fun j => (f j).re) a.re b.re ∧ Drift decay (fun j => (f j).im) a.im b.im

namespace CD
variable {f g : ℕ → ℂ} {a b c d : ℂ}
lemma lim (h : CD f a b) : Tendsto f atTop (𝓝 a) := by
  have t := (h.1.lim.ofReal).add (h.2.lim.ofReal.mul_const I)
  simpa only [re_add_im] using t

lemma re (h : CD f a b) : Drift decay (fun j => (f j).re) a.re b.re := h.1
lemma im (h : CD f a b) : Drift decay (fun j => (f j).im) a.im b.im := h.2

lemma const (z : ℂ) : CD (fun _ => z) z 0 := ⟨Drift.const _ _,Drift.const _ _⟩

lemma pair {x y : ℕ → ℝ} {p q u v : ℝ}
    (hx : Drift decay x p q) (hy : Drift decay y u v) :
    CD (fun j => ⟨x j,y j⟩) ⟨p,u⟩ ⟨q,v⟩ := ⟨hx,hy⟩

lemma real {x : ℕ → ℝ} {p q : ℝ} (hx : Drift decay x p q) :
    CD (fun j => (x j:ℂ)) (p:ℂ) (q:ℂ) := ⟨hx,Drift.const _ _⟩

lemma cong (h : CD f a b) (e : f =ᶠ[atTop] g) : CD g a b :=
  ⟨h.re.congr (e.mono (fun _ hj => congrArg Complex.re hj)),
   h.im.congr (e.mono (fun _ hj => congrArg Complex.im hj))⟩

lemma base (h : CD f a b) (u : a=c) (v : b=d) : CD f c d := u ▸ v ▸ h

lemma add (h : CD f a b) (t : CD g c d) :
    CD (fun j => f j+g j) (a+c) (b+d) := ⟨h.re.add t.re,h.im.add t.im⟩

lemma neg (h : CD f a b) : CD (fun j => -f j) (-a) (-b) := ⟨h.re.neg,h.im.neg⟩

lemma sub (h : CD f a b) (t : CD g c d) :
    CD (fun j => f j-g j) (a-c) (b-d) := ⟨h.re.sub t.re,h.im.sub t.im⟩

lemma mul (h : CD f a b) (t : CD g c d) :
    CD (fun j => f j*g j) (a*c) (b*c+a*d) := by
  exact ⟨((h.re.mul t.re).sub (h.im.mul t.im)).rebase rfl
    (by simp only [add_re,mul_re]; ring),((h.re.mul t.im).add (h.im.mul t.re)).rebase rfl
    (by simp only [add_im,mul_im]; ring)⟩

lemma flip (h : CD f a b) (r : Bool) :
    CD (fun j => flipX r (f j)) (flipX r a) (flipX r b) := ⟨h.re.mirr r,h.im⟩

lemma left_unit (h : CD f 1 0) (t : CD g c d) : CD (fun j => f j*g j) c d :=
  (h.mul t).base (one_mul _) (by ring)

lemma norm_unit (h : CD f 1 0) :
    Drift decay (fun j => ‖f j‖) 1 0 := by
  have e : Drift decay (fun j => normSq (f j)) 1 0 := by
    have q := (h.re.mul h.re).add (h.im.mul h.im)
    simpa only [normSq_apply,one_re,one_im,zero_re,zero_im,one_mul,mul_zero,add_zero,zero_mul]
      using q
  simpa only [Complex.norm_def,Real.sqrt_one,zero_div] using e.sqrt one_pos

lemma small {x : ℕ → ℝ} (u : Drift decay x 0 0) (t : Tendsto f atTop (𝓝 a)) :
    CD (fun j => (x j:ℂ)*f j) 0 0 := by
  constructor
  · simpa only [Function.comp_apply,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,zero_re] using
      vanish u (continuous_re.continuousAt.tendsto.comp t)
  · simpa only [Function.comp_apply,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,zero_im] using
      vanish u (continuous_im.continuousAt.tendsto.comp t)

end CD

lemma norm_sq_xy (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,normSq_apply];ring

lemma Drift.swap {f g : ℕ → ℝ} {a b : ℝ} (h : Drift decay f a b)
    (x : Drift decay (fun j => g j-f j) 0 0) : Drift decay g a b := by
  simpa only [sub_add_cancel,zero_add] using x.add h

lemma BFollow.coord {P : Bead Signal} {f : ℕ → Bead ℝ} (h : BFollow P f) :
    CD (fun j => point (f j)) ⟨P.x.a,P.y.a⟩ ⟨P.x.b,P.y.b⟩ :=
  CD.pair h.1.d h.2.1.d

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def along (s : ℝ) (x : ℂ) : ℂ := 1+(s:ℂ)*x
def facing (z : ℂ) : ℂ := z/(‖z‖:ℂ)
def aim (s : ℝ) (x y v : ℂ) : ℝ :=
  (x.re-y.re+s*((‖x‖^2-‖y‖^2-‖v‖^2)/2))/‖along s y‖
def bend (s : ℝ) (x y v : ℂ) : ℂ :=
  let t := aim s x y v
  facing (along s y) * (⟨t,√(‖v‖^2-t^2)⟩:ℂ)

lemma face_unit {z : ℂ} (h : z≠0) : ‖facing z‖=1 := by
  rw [facing,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

lemma face_coeff {z : ℂ} (h : z≠0) (w : ℂ) :
    z.re*(facing z*w).re+z.im*(facing z*w).im=‖z‖*w.re := by
  have r : ‖z‖≠0 := norm_ne_zero_iff.mpr h
  unfold facing
  simp only [div_ofReal_re,div_ofReal_im,mul_re,mul_im]
  field_simp
  rw [norm_sq_xy];ring

lemma norm_along (s : ℝ) (x : ℂ) : ‖along s x‖^2 = 1+2*s*x.re+s^2*‖x‖^2 := by
  rw [norm_sq_xy,norm_sq_xy]
  simp only [along,add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring

lemma shifted_sq (z w : ℂ) (s : ℝ) :
    ‖z+(s:ℂ)*w‖^2=‖z‖^2+2*s*(z.re*w.re+z.im*w.im)+s^2*‖w‖^2 := by
  rw [norm_sq_xy,norm_sq_xy,norm_sq_xy]
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring

lemma bend_exact {s : ℝ} {x y v : ℂ} (h : along s y≠0)
    (a : 0 ≤ ‖v‖^2-(aim s x y v)^2) :
    ‖bend s x y v‖=‖v‖ ∧ ‖along s y+(s:ℂ)*bend s x y v‖=‖along s x‖ := by
  have e : ‖bend s x y v‖=‖v‖ := by
    unfold bend
    rw [norm_mul,face_unit h,one_mul]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_xy]
    dsimp
    rw [Real.sq_sqrt a]; ring
  refine ⟨e,?_⟩
  have f : (along s y).re*(bend s x y v).re+(along s y).im*(bend s x y v).im =
      x.re-y.re+s*((‖x‖^2-‖y‖^2-‖v‖^2)/2) := by
    unfold bend
    rw [face_coeff h]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shifted_sq,f,e,norm_along,norm_along];ring

lemma CD.along_unit {s : ℕ → ℝ} {x : ℕ → ℂ} {a : ℂ}
    (hs : Drift decay s 0 0) (hx : Tendsto x atTop (𝓝 a)) :
    CD (fun j => along (s j) (x j)) 1 0 :=
  ((CD.const 1).add (CD.small hs hx)).base (by ring) (by ring)

lemma CD.facing_unit {f : ℕ → ℂ} (h : CD f 1 0) :
    CD (fun j => facing (f j)) 1 0 := by
  constructor
  · simp only [facing,div_ofReal_re]
    exact (h.re.div h.norm_unit one_ne_zero).rebase (by simp) (by simp)
  · simp only [facing,div_ofReal_im]
    exact (h.im.div h.norm_unit one_ne_zero).rebase (by simp) (by simp)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex

lemma bend_follows {s : ℕ → ℝ} {x y v : ℕ → ℂ} {a b V W : ℂ}
    (hs : Drift decay s 0 0) (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hv : CD v V W) (up : 0<V.im)
    (hw : Drift decay (fun j => (x j).re-(y j).re) V.re W.re) :
    CD (fun j => bend (s j) (x j) (y j) (v j)) V W ∧
    ∀ᶠ j in atTop, ‖bend (s j) (x j) (y j) (v j)‖=‖v j‖ ∧
      ‖along (s j) (y j)+(s j:ℂ)*bend (s j) (x j) (y j) (v j)‖=‖along (s j) (x j)‖ := by
  have g := CD.along_unit hs hy
  let t j := aim (s j) (x j) (y j) (v j)
  have ht : Drift decay t V.re W.re := by
    have u := vanish hs ((((hx.norm.pow 2).sub (hy.norm.pow 2)).sub
      (hv.lim.norm.pow 2)).div_const 2)
    exact ((hw.add u).div g.norm_unit one_ne_zero).rebase (by ring) (by ring)
  have p : Drift decay (fun j => ‖v j‖^2-t j^2) (V.im^2) (2*V.im*W.im) := by
    have k := ((hv.re.mul hv.re).add (hv.im.mul hv.im)).sub (ht.mul ht)
    apply (k.rebase (by ring : V.re*V.re+V.im*V.im-V.re*V.re=V.im^2)
      (by ring : (W.re*V.re+V.re*W.re)+(W.im*V.im+V.im*W.im)-(W.re*V.re+V.re*W.re)=
        2*V.im*W.im)).congr
    filter_upwards with j
    rw [norm_sq_xy];ring
  have q : Drift decay (fun j => √(‖v j‖^2-t j^2)) V.im W.im :=
    (p.sqrt (sq_pos_of_pos up)).rebase (Real.sqrt_sq up.le)
      (by rw [Real.sqrt_sq up.le];field_simp)
  refine ⟨g.facing_unit.left_unit (CD.pair ht q),?_⟩
  filter_upwards [g.lim.eventually_ne one_ne_zero,
    p.lim.eventually (le_mem_nhds (sq_pos_of_pos up))] with j hj hk
  exact bend_exact hj hk

noncomputable section
def detail (j : ℕ) (x : ℂ) := (span j:ℂ)+((1/(nL j:ℝ):ℝ):ℂ)*x
def zoom (j : ℕ) := (1/(nL j:ℝ))/span j

lemma zoom_limit : Drift decay zoom 0 0 :=
  ((left_len.small one_pos).div width_jet len_pos.ne').rebase (by ring) (by ring)

lemma detail_eq : ∀ᶠ j in atTop, ∀ x, detail j x=(span j:ℂ)*along (zoom j) x := by
  filter_upwards [width_jet.lim.eventually_ne len_pos.ne'] with j hj
  intro x
  unfold detail along zoom
  push_cast
  have g : (span j:ℂ) ≠ 0 := ofReal_ne_zero.mpr hj
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ g]

lemma detail_limit {x : ℕ → ℂ} {a : ℂ} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun j => detail j (x j)) atTop (𝓝 (len:ℂ)) := by
  have t := width_jet.lim.ofReal.add (CD.small (left_len.small one_pos) h).lim
  rw [add_zero] at t; exact t

lemma close_joint {x y v : ℕ → ℂ} {a b V W : ℂ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hv : CD v V W) (up : 0<V.im)
    (hw : Drift decay (fun j => (x j).re-(y j).re) V.re W.re) :
    ∃ w u : ℕ → ℂ, CD w V W ∧ CD u 1 0 ∧
      Tendsto (fun j => ((nL j:ℝ):ℂ)*(u j-1)) atTop (𝓝 ((b+V-a)/(len:ℂ))) ∧
      ∀ᶠ j in atTop, ‖w j‖=‖v j‖ ∧ ‖u j‖=1 ∧
        u j*detail j (x j)=detail j (y j+w j) := by
  let w j := bend (zoom j) (x j) (y j) (v j)
  obtain ⟨cw,ew⟩ := bend_follows zoom_limit hx hy hv up hw
  let u j := detail j (y j+w j)/detail j (x j)
  have hx' := detail_limit hx
  have p : (len:ℂ) ≠ 0 := ofReal_ne_zero.mpr len_pos.ne'
  have mx := hx'.eventually_ne p
  have eu : ∀ᶠ j in atTop, ‖w j‖=‖v j‖ ∧ ‖u j‖=1 ∧
        u j*detail j (x j)=detail j (y j+w j) := by
    filter_upwards [mx,detail_eq,ew] with j hj hq he
    refine ⟨he.1,?_,div_mul_cancel₀ _ hj⟩
    have hh : ‖detail j (y j+w j)‖=‖detail j (x j)‖ := by
      rw [hq,hq,norm_mul,norm_mul,show along (zoom j) (y j+w j)=
        along (zoom j) (y j)+(zoom j:ℂ)*w j by unfold along;ring,he.2]
    rw [show u j=detail j (y j+w j)/detail j (x j) from rfl,norm_div,hh,
      div_self (norm_ne_zero_iff.mpr hj)]
  have hu : Tendsto (fun j => ((nL j:ℝ):ℂ)*(u j-1)) atTop (𝓝 ((b+V-a)/(len:ℂ))) := by
    apply (((hy.add cw.lim).sub hx).div hx' p).congr'
    filter_upwards [eu,mx,(left_len.top one_pos).eventually_ne_atTop 0] with j he hj hn
    have k : ((nL j:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
    change (y j+w j-x j)/detail j (x j)=((nL j:ℝ):ℂ)*(u j-1)
    rw [div_eq_iff hj,mul_assoc,sub_mul,he.2.2]
    unfold detail
    rw [ofReal_div,ofReal_one]
    field_simp;ring
  refine ⟨w,u,cw,?_,hu,eu⟩
  apply (((CD.small (left_len.small one_pos) hu).add (CD.const 1)).base (by ring : (0:ℂ)+1=1)
    (by ring : (0:ℂ)+0=0)).cong
  filter_upwards [(left_len.top one_pos).eventually_ne_atTop 0] with j hj
  have k : ((nL j:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hj
  rw [ofReal_div,ofReal_one,one_div,inv_mul_cancel_left₀ k,sub_add_cancel]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def mix (j : ℕ) : ℝ := (nL j:ℝ)/nR j
def basePt (r : Bool) (j : ℕ) := point (actual r j).B
def oldTen (r : Bool) (j : ℕ) := (quotient r j:ℂ)*point (sample r (j-1) 10)
def sumR (r : Bool) (j : ℕ) := quotient r j*(sample r (j-1) 10).r + (actual r j).B.r
def pitch (r : Bool) := (angleR r).f
def gain (r : Bool) (j : ℕ) := sumR r j/width (pitch r j)
def proposed (r : Bool) (j : ℕ) : ℂ := ⟨pitch r j*gain r j,gain r j⟩
def advance (r : Bool) (j : ℕ) := (oldTen r j).re+(proposed r j).re-(basePt r j).re
def shrinkage (j : ℕ) := (nL j:ℝ)*(span (j-1)-span j)

lemma pitch_fit (r : Bool) : Follows (angleR r) (pitch r) := by
  apply Signal.drift
  cases r <;> decide +kernel

lemma sum_fit (r : Bool) : Follows (sRatio+rB r) (sumR r) := by
  have p : Follows sRatio (fun j => quotient r j*(sample r (j-1) 10).r) :=
    ((quotient_fit r).d.mul ((sample_fit r 10).2.2.back 1)).rebase (mul_one _) (by ring)
  exact p.add (end_fit r).2.1.2.2

lemma gain_fit (r : Bool) : Follows (liftR r) (gain r) :=
  (sum_fit r).div (pitch_fit r).hyp (width_positive dStar).ne'

def upV : ℝ := liftY fan baseline.B.r dStar
def contactV : ℂ := ⟨dStar*upV,upV⟩
def derivativeV (r : Bool) : ℂ :=
  ⟨(angleR r*liftR r).b,(liftR r).b⟩

lemma prop_fit (r : Bool) : CD (proposed r) contactV (derivativeV r) :=
  CD.pair ((pitch_fit r).mul (gain_fit r)).d (gain_fit r).d

lemma old_fit (r : Bool) : CD (oldTen r) ((fan:ℂ)*(⟨10,unitH⟩:ℂ))
    ((fan:ℂ)*(⟨10,unitH⟩:ℂ)) := by
  have t : CD (fun j => point (sample r (j-1) 10)) ⟨10,unitH⟩ 0 := by
    have x := (disk_ten r).prev.coord
    refine x.base rfl ?_
    change (⟨(0:ℝ)/decay,sheight.b/decay⟩:ℂ)=0
    rw [height_rate,zero_div];rfl
  exact ((CD.real (quotient_fit r).d).mul t).base rfl (by rw [mul_zero,add_zero];rfl)

lemma advance_fit (r : Bool) : Follows (recede r) (advance r) := by
  have x : Follows (sRatio*10) (fun j => (oldTen r j).re) := by
    apply (old_fit r).re.rebase
    · change fan*10-0*unitH=fan*10
      ring
    · change fan*10-0*unitH=fan*10+fan*0
      ring
  exact (x.add ((pitch_fit r).mul (gain_fit r))).sub (end_fit r).2.1.1

lemma up_pos : 0 < upV := by
  change 0 < (fan+fan*fan*fan*fan)/width dStar
  have := fan_pos
  exact div_pos (by positivity) (width_positive _)

lemma total_advance :
    Follows reach (fun j => advance false j+mix j*advance true j) := by
  have h := (advance_fit true).div side_ratio fan_pos.ne'
  apply ((advance_fit false).add h).same
  filter_upwards [(side_big false).eventually_ne_atTop 0,(side_big true).eventually_ne_atTop 0]
    with j hj hk
  have a : (nL j:ℝ)≠0 := hj
  have b : (nR j:ℝ)≠0 := hk
  unfold mix;field_simp

def itr (j : ℕ) := (mix j:ℂ)*flipX true (basePt true j) - basePt false j
def trg (j : ℕ) := (shrinkage j:ℂ) + (mix j:ℂ)*flipX true (oldTen true j) -
  oldTen false j - proposed false j
def trialV (j : ℕ) := (mix j:ℂ)*flipX true (proposed true j)

def rescale (z : ℂ) := ((1/fan : ℝ):ℂ)*flipX true z

lemma trial_fit : CD trialV (rescale contactV) (rescale (derivativeV true)) :=
  ((CD.real side_ratio').mul ((prop_fit true).flip true)).base rfl
    (by rw [Complex.ofReal_zero,zero_mul,zero_add];rfl)

lemma trial_ready : Drift decay (fun j => (itr j).re-(trg j).re)
    (rescale contactV).re (rescale (derivativeV true)).re := by
  apply trial_fit.re.swap
  have e := (total_advance.d.sub reach_fit.d).rebase (sub_self _) (sub_self _)
  apply e.congr
  filter_upwards with j
  change advance false j+mix j*advance true j-shrinkage j=_
  simp only [advance,itr,trg,trialV,flipX,mirror,if_true,Complex.mul_re,Complex.add_re,
    Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma flip_add (r : Bool) (z w : ℂ) : flipX r (z+w)=flipX r z+flipX r w := by
  cases r <;> apply Complex.ext <;> simp [flipX,mirror]; ring
lemma flip_sub (r : Bool) (z w : ℂ) : flipX r (z-w)=flipX r z-flipX r w := by
  cases r <;> apply Complex.ext <;> simp [flipX,mirror]; ring
lemma flip_twice (r : Bool) (z : ℂ) : flipX r (flipX r z)=z := by
  apply Complex.ext <;> simp [flipX,mirror_twice]
lemma flip_false (z : ℂ) : flipX false z=z := rfl
lemma flip_real (r : Bool) (x : ℝ) (z : ℂ) : flipX r ((x:ℂ)*z)=(x:ℂ)*flipX r z := by
  cases r <;> apply Complex.ext <;> simp [flipX,mirror]
lemma norm_flip (r : Bool) (z : ℂ) : ‖flipX r z‖=‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_xy,norm_sq_xy];cases r <;> simp [flipX,mirror]
lemma flip_zero (r : Bool) : flipX r 0=0 := by apply Complex.ext <;> cases r <;> simp [flipX,mirror]

def limitingB := point baseline.B
def limitingTen := (fan:ℂ)*(⟨10,unitH⟩:ℂ)
def itrL := rescale limitingB - limitingB
def trgL := (reach.a:ℂ)+rescale limitingTen-limitingTen-contactV

lemma itr_lim : Tendsto itr atTop (𝓝 itrL) :=
  (((CD.real side_ratio').mul ((end_fit true).2.1.coord.flip true)).sub
    (end_fit false).2.1.coord).lim
lemma trg_lim : Tendsto trg atTop (𝓝 trgL) :=
  ((((CD.real reach_fit.d).add ((CD.real side_ratio').mul ((old_fit true).flip true))).sub
    (old_fit false)).sub (prop_fit false)).lim
lemma mix_pos : ∀ᶠ j in atTop, 0 < mix j :=
  side_ratio'.lim.eventually (lt_mem_nhds (one_div_pos.mpr fan_pos))

def asymRotation := (trgL+rescale contactV-itrL)/(len:ℂ)

lemma fit_both :
    ∃ w u : ℕ → ℂ, CD w contactV (derivativeV true) ∧ CD u 1 0 ∧
      Tendsto (fun j => ((nL j:ℝ):ℂ)*(u j-1)) atTop (𝓝 asymRotation) ∧
      ∀ᶠ j in atTop, ‖w j‖=‖proposed true j‖ ∧ ‖u j‖=1 ∧
        u j*detail j (itr j)=detail j (trg j+(mix j:ℂ)*flipX true (w j)) := by
  have pv : 0<(rescale contactV).im := by
    simp only [rescale,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_pos (one_div_pos.mpr fan_pos) up_pos
  obtain ⟨w,u,c,d,h,e⟩ := close_joint itr_lim trg_lim trial_fit pv trial_ready
  let g j := (↑((nR j:ℝ)/nL j):ℂ)*flipX true (w j)
  have ig (z : ℂ) : (fan:ℂ)*flipX true (rescale z)=z := by
    rw [rescale,flip_real,flip_twice,←mul_assoc,← Complex.ofReal_mul,
      mul_one_div_cancel fan_pos.ne',Complex.ofReal_one,one_mul]
  have q : CD g contactV (derivativeV true) := by
    have t := ((CD.real (side_ratio.d.rebase rfl fan_rate)).mul (c.flip true))
    exact t.base (ig _) (by rw [Complex.ofReal_zero,zero_mul,zero_add];exact ig _)
  refine ⟨g,u,q,d,h,?_⟩
  filter_upwards [e,mix_pos,(side_big false).eventually_ne_atTop 0,
    (side_big true).eventually_ne_atTop 0] with j hj pj hl hr
  have l : (nL j:ℝ)≠0 := hl
  have r : (nR j:ℝ)≠0 := hr
  have fw : (mix j:ℂ)*flipX true (g j)=w j := by
    unfold g
    rw [flip_real,flip_twice,←mul_assoc,← Complex.ofReal_mul,
      show mix j*((nR j:ℝ)/nL j)=1 by unfold mix;field_simp,Complex.ofReal_one,one_mul]
  rw [fw]
  refine ⟨?_,hj.2⟩
  have t := hj.1
  rw [← fw,trialV,norm_mul,norm_mul,norm_flip,norm_flip] at t
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr pj.ne')) t

def correction := Classical.choose fit_both
def pivot := Classical.choose (Classical.choose_spec fit_both)
lemma correction_fit : CD correction contactV (derivativeV true) :=
  (Classical.choose_spec (Classical.choose_spec fit_both)).1
lemma pivot_fit : CD pivot 1 0 := (Classical.choose_spec (Classical.choose_spec fit_both)).2.1
lemma pivot_rate :
    Tendsto (fun j => ((nL j:ℝ):ℂ)*(pivot j-1)) atTop (𝓝 asymRotation) :=
  (Classical.choose_spec (Classical.choose_spec fit_both)).2.2.1
lemma pivot_ok :
    ∀ᶠ j in atTop, ‖correction j‖=‖proposed true j‖ ∧ ‖pivot j‖=1 ∧
        pivot j*detail j (itr j)=detail j (trg j+(mix j:ℂ)*flipX true (correction j)) :=
  (Classical.choose_spec (Classical.choose_spec fit_both)).2.2.2

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma tending_increments {f : ℕ → ℂ} {c : ℝ}
    (h : Tendsto (fun j => (nL j:ℝ)*dist (f (j-1)) (f j)) atTop (𝓝 c)) :
    ∃ a, CD f a 0 := by
  have t : Tendsto (fun j => fan^j*dist (f (j-1)) (f j)) atTop (𝓝 c) := by
    have u := h.div (Drift.lim left_len) one_ne_zero
    rw [div_one] at u
    apply u.congr'
    filter_upwards [(left_len.top one_pos).eventually_ne_atTop 0] with j hj
    change (nL j:ℝ)*_ / ((nL j:ℝ)/fan^j) = _
    have p := fan_pos
    field_simp
  obtain ⟨C,hC⟩ := t.bddAbove_range
  have fr : 1/fan < 1 := (div_lt_one fan_pos).mpr fan_gt
  have B (j : ℕ) : dist (f j) (f (j+1)) ≤ (C/fan)*(1/fan)^j := by
    have a : fan^(j+1)*dist (f j) (f (j+1)) ≤ C := hC ⟨j+1,rfl⟩
    rw [pow_succ] at a
    have p := fan_pos
    rw [div_pow,one_pow]
    field_simp
    linarith only [a]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ fr B)
  have D := dist_le_of_le_geometric_of_tendsto _ _ fr B ha
  have W := vanish zero_size (tendsto_const_nhds (x:=C/fan/(1-1/fan)))
  have e (j : ℕ) : ‖f j-a‖ ≤ 1/fan^j*(C/fan/(1-1/fan)) := by
    have v := D j
    rw [dist_eq_norm,div_pow,one_pow] at v
    exact v.trans_eq (by ring)
  refine ⟨a,?_,?_⟩
  · apply (Drift.const decay a.re).close W
    filter_upwards with j
    exact (abs_re_le_norm (f j-a)).trans (e j)
  · apply (Drift.const decay a.im).close W
    filter_upwards with j
    exact (abs_im_le_norm (f j-a)).trans (e j)

def stepTurn (i : ℕ) := if ‖pivot i‖=1 then pivot i else 1
def partialTurn (j : ℕ) := ∏ i ∈ Finset.range j, stepTurn (i+1)

lemma turn_unit (j : ℕ) : ‖partialTurn j‖=1 := by
  have t (i : ℕ) : ‖stepTurn i‖=1 := by unfold stepTurn; split <;> simp_all only [norm_one]
  simp only [partialTurn,norm_prod,t,Finset.prod_const_one]

lemma turn_step : ∀ᶠ j in atTop, partialTurn j=partialTurn (j-1)*pivot j := by
  filter_upwards [pivot_ok,eventually_ge_atTop 1] with j hj hk
  have t : stepTurn j=pivot j := if_pos hj.2.1
  have u := Finset.prod_range_succ (fun i => stepTurn (i+1)) (j-1)
  rw [Nat.sub_add_cancel hk,t] at u
  exact u

lemma turn_limit : ∃ a, CD partialTurn a 0 := by
  apply tending_increments (c:=‖asymRotation‖)
  apply pivot_rate.norm.congr'
  filter_upwards [turn_step] with j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ)≤nL j)]
  rw [dist_comm,dist_eq_norm,hj,
    show partialTurn (j-1)*pivot j-partialTurn (j-1)=partialTurn (j-1)*(pivot j-1) by ring,
    norm_mul,turn_unit,one_mul]

def turnEnd := Classical.choose turn_limit
def heading (j : ℕ) := partialTurn j/turnEnd
lemma turn_length : ‖turnEnd‖=1 := by
  have t : CD partialTurn turnEnd 0 := Classical.choose_spec turn_limit
  apply tendsto_nhds_unique t.lim.norm
  simp only [turn_unit]; exact tendsto_const_nhds
lemma he_unit (j : ℕ) : ‖heading j‖=1 := by rw [heading,norm_div,turn_length,turn_unit,div_one]

lemma head_fit : CD heading 1 0 := by
  have t : CD partialTurn turnEnd 0 := Classical.choose_spec turn_limit
  have p := norm_ne_zero_iff.mp (show ‖turnEnd‖≠0 by rw [turn_length];exact one_ne_zero)
  have y := (t.mul (CD.const turnEnd⁻¹)).base (mul_inv_cancel₀ p) (by ring : (0:ℂ)*_+turnEnd*0=0)
  exact y.cong (Eventually.of_forall fun j => (div_eq_mul_inv _ _).symm)

lemma he_step : ∀ᶠ j in atTop, heading j=heading (j-1)*pivot j := by
  filter_upwards [turn_step] with j hj
  unfold heading;rw [hj];ring

lemma CD.prev {f : ℕ → ℂ} {a : ℂ} (h : CD f a 0) : CD (fun j => f (j-1)) a 0 :=
  ⟨(h.re.back 1).rebase rfl (by simp),(h.im.back 1).rebase rfl (by simp)⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex

def bridge (r : Bool) := if r then correction else proposed false
lemma bridge_fit (r : Bool) : CD (bridge r) contactV (derivativeV r) := by
  cases r
  · exact prop_fit false
  · exact correction_fit

def transport (r : Bool) (j : ℕ) (z : ℂ) := heading j*flipX r z
def bridgeStep (r : Bool) (j : ℕ) :=
  transport r (j-1) (oldTen r j+bridge r j) - transport r j (basePt r j)
def stepBase := limitingTen+contactV-limitingB

lemma step_fit (r : Bool) : CD (bridgeStep r) (flipX r stepBase)
    (flipX r (limitingTen+derivativeV r-⟨(newCap r).B.x.b,(newCap r).B.y.b⟩)) := by
  rw [stepBase, flip_sub, flip_sub r (limitingTen+derivativeV r)]
  exact (head_fit.prev.left_unit (((old_fit r).add (bridge_fit r)).flip r)).sub
    (head_fit.left_unit ((end_fit r).2.1.coord.flip r))

def size (r : Bool) (j : ℕ) := 1/(side r j:ℝ)
def displacement (r : Bool) (j : ℕ) := (size r j:ℂ)*bridgeStep r j
def cumsum (j : ℕ) := ∑ i ∈ Finset.range j, displacement false (i+1)

lemma cs_step (j : ℕ) (hj : 1≤j) : cumsum j=cumsum (j-1)+displacement false j := by
  have u := Finset.sum_range_succ (fun i => displacement false (i+1)) (j-1)
  rw [Nat.sub_add_cancel hj] at u
  exact u

lemma sum_limit : ∃ a, CD cumsum a 0 := by
  apply tending_increments (c:=‖stepBase‖)
  apply (step_fit false).lim.norm.congr'
  filter_upwards [eventually_ge_atTop 1,(left_len.top one_pos).eventually_ne_atTop 0] with j hj hk
  rw [dist_comm,dist_eq_norm,cs_step j hj,add_sub_cancel_left,displacement,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold size; positivity)]
  change ‖bridgeStep false j‖=(nL j:ℝ)*(1/(nL j:ℝ)*‖bridgeStep false j‖)
  rw [←mul_assoc,mul_one_div_cancel hk,one_mul]

def origin (j : ℕ) := cumsum j - Classical.choose sum_limit
lemma origin_fit : CD origin 0 0 :=
  ((Classical.choose_spec sum_limit).sub (CD.const _)).base (sub_self _) (sub_self _)

def refX (r : Bool) (j : ℕ) := if r then span j else (0:ℝ)
def anchor (r : Bool) (j : ℕ) := origin j+heading j*(refX r j:ℂ)
def edge (r : Bool) : ℝ := if r then len else 0
lemma ref_fit (r : Bool) : Drift decay (refX r) (edge r) 0 := by
  cases r
  · exact Drift.const _ _
  · exact width_jet

lemma anchor_fit (r : Bool) : CD (anchor r) (edge r:ℂ) 0 :=
  (origin_fit.add (head_fit.left_unit (CD.real (ref_fit r)))).base (zero_add _)
    (by rw [ofReal_zero,zero_add])

lemma left_step (j : ℕ) (hj : 1≤j) : origin j-origin (j-1)=displacement false j := by
  unfold origin; rw [cs_step j hj];ring

lemma ratio_sizes :
    ∀ᶠ j in atTop, size false j*mix j=size true j ∧
    size false j*shrinkage j=span (j-1)-span j := by
  filter_upwards [(left_len.top one_pos).eventually_ne_atTop 0] with j h
  change (1/(nL j:ℝ))*((nL j:ℝ)/nR j)=1/(nR j:ℝ) ∧
    (1/(nL j:ℝ))*((nL j:ℝ)*(span (j-1)-span j))=span (j-1)-span j
  rw [one_div,←mul_div_assoc,inv_mul_cancel₀ h,inv_mul_cancel_left₀ h]; exact ⟨rfl,rfl⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def loc (r : Bool) (j : ℕ) (P : Bead ℝ) :=
  anchor r j + (size r j:ℂ)*transport r j (point P)
def ballR (r : Bool) (j : ℕ) (P : Bead ℝ) := size r j*P.r

lemma mark_spaces :
    ∀ᶠ j in atTop,
    detail j (itr j) = (span j:ℂ)+(size true j:ℂ)*flipX true (basePt true j)-
      (size false j:ℂ)*basePt false j ∧
    detail j (trg j+(mix j:ℂ)*flipX true (correction j)) =
      (span (j-1):ℂ)+(size true j:ℂ)*flipX true (oldTen true j+bridge true j)-
      (size false j:ℂ)*(oldTen false j+bridge false j) := by
  filter_upwards [ratio_sizes] with j h
  have a : (size false j:ℂ)*(mix j:ℂ)=(size true j:ℂ) := by rw [←ofReal_mul,h.1]
  have b : (size false j:ℂ)*(shrinkage j:ℂ)=(span (j-1):ℂ)-(span j:ℂ) := by
    rw [←ofReal_mul,h.2,ofReal_sub]
  unfold detail itr trg
  rw [flip_add,←a]
  change ((span j:ℂ)+(size false j:ℂ)*_=_) ∧
    (span j:ℂ)+(size false j:ℂ)*_= (span (j-1):ℂ)+
      (size false j:ℂ)*(mix j:ℂ)*(flipX true (oldTen true j)+flipX true (correction j))-
      (size false j:ℂ)*(oldTen false j+proposed false j)
  constructor
  · ring
  · linear_combination b

lemma anchor_step (r : Bool) :
    ∀ᶠ j in atTop, anchor r j-anchor r (j-1)=displacement r j := by
  filter_upwards [pivot_ok,mark_spaces,he_step,eventually_ge_atTop 1] with j hj hh ht hm
  have e := congrArg (fun z => heading (j-1)*z) hj.2.2
  rw [←mul_assoc,←ht,hh.1,hh.2] at e
  have a := left_step j hm
  cases r
  · simpa only [anchor,refX,Bool.false_eq_true,if_false,ofReal_zero,mul_zero,add_zero] using a
  · unfold anchor refX
    simp only [if_true]
    unfold displacement bridgeStep transport at a ⊢
    rw [flip_false,flip_false] at a
    linear_combination a+e

lemma size_pos (r : Bool) : ∀ᶠ j in atTop, 0<size r j :=
  ((side_big r).eventually (eventually_gt_atTop 0)).mono (fun _ hj => one_div_pos.mpr hj)

lemma size_law (r : Bool) :
    ∀ᶠ j in atTop, size r j*quotient r j=size r (j-1) := by
  filter_upwards [(side_big r).eventually_ne_atTop 0] with j hj
  rw [size,size,quotient,one_div,←mul_div_assoc,inv_mul_cancel₀ hj]

lemma bridge_eq (r : Bool) : ∀ᶠ j in atTop,
    loc r j (actual r j).B - loc r (j-1) (sample r (j-1) 10) =
    (size r j:ℂ)*transport r (j-1) (bridge r j) := by
  filter_upwards [anchor_step r,size_law r] with j hj he
  have a : (size r (j-1):ℂ)=(size r j:ℂ)*(quotient r j:ℂ) := by rw [←ofReal_mul,he]
  unfold loc
  rw [a,sub_add_eq_sub_sub,add_sub_right_comm, hj]
  unfold displacement bridgeStep basePt oldTen transport
  rw [flip_add,flip_real];ring

lemma bridge_norm (r : Bool) : ∀ᶠ j in atTop, ‖bridge r j‖=sumR r j := by
  have a : 0 < (sRatio+rB r).a := by
    change 0 < fan+fan*fan*fan*fan
    have := fan_pos; positivity
  filter_upwards [pivot_ok,(sum_fit r).lim.eventually (lt_mem_nhds a)] with j hj hp
  have t : ‖bridge r j‖=‖proposed r j‖ := by
    cases r
    · rfl
    · exact hj.1
  rw [t]
  have p : 0<sumR r j := hp
  apply (sq_eq_sq₀ (norm_nonneg _) p.le).mp
  rw [norm_sq_xy]; unfold proposed;dsimp
  rw [show (pitch r j*gain r j)^2+gain r j^2=(1+pitch r j*pitch r j)*gain r j^2 by ring,
    gain,div_pow,show width (pitch r j)^2=1+pitch r j*pitch r j from
      Real.sq_sqrt (by nlinarith [sq_nonneg (pitch r j)])]
  exact mul_div_cancel₀ _ (by nlinarith [sq_nonneg (pitch r j)])

lemma contact_eq (r : Bool) : ∀ᶠ j in atTop,
    dist (loc r j (actual r j).B) (loc r (j-1) (sample r (j-1) 10)) =
    ballR r j (actual r j).B + ballR r (j-1) (sample r (j-1) 10) := by
  filter_upwards [size_pos r,bridge_eq r,bridge_norm r,size_law r] with j hj e b g
  rw [dist_eq_norm,e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj,transport,
    norm_mul,he_unit,one_mul,norm_flip,b,sumR,mul_add,←mul_assoc,g,ballR,ballR]
  ring

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate
noncomputable section

/-- Inward-pointing real coordinate at either end. -/
def reflected (r : Bool) (z : ℂ) : ℂ := ⟨z.re,mirror r z.im⟩
def orbit (r : Bool) (j : ℕ) := reflected r (heading j)

lemma reflected_eq (r : Bool) (z : ℂ) : reflected r z = if r then conj z else z := by
  cases r <;> rfl

lemma flip_mul (r : Bool) (w z : ℂ) :
    flipX r (w*z)=reflected r w*flipX r z := by
  cases r <;> apply Complex.ext <;> simp [flipX,reflected,mirror]; ring

lemma flip_transport (r : Bool) (j) (z : ℂ) :
    flipX r (transport r j z)=orbit r j*z := by
  rw [transport,flip_mul,flip_twice,orbit]

lemma orbit_norm (r : Bool) (j) : ‖orbit r j‖=1 := by
  cases r <;> simp [orbit,reflected_eq,he_unit]
lemma orbit_fit (r : Bool) : CD (orbit r) 1 0 := by
  refine ⟨head_fit.re, (head_fit.im.mirr r).rebase ?_ ?_⟩ <;>
    cases r <;> simp [mirror]

lemma CD.cstar {f : ℕ → ℂ} (h : CD f 1 0) : CD (fun j => conj (f j)) 1 0 :=
  ⟨h.re,h.im.neg.rebase (by simp) (by simp)⟩

lemma unit_cancel {z : ℂ} (e : ‖z‖=1) : conj z*z=1 := by
  rw [Complex.conj_mul',e];norm_num
lemma unit_cancel' {z : ℂ} (e : ‖z‖=1) : z*conj z=1 := by rw [mul_comm,unit_cancel e]

def strain (r : Bool) (j : ℕ) := conj (orbit r j)*(orbit r (j-1)*bridge r j)
def bearing (r : Bool) (j : ℕ) := (strain r j).re/(strain r j).im

lemma strain_fit (r : Bool) : CD (strain r) contactV (derivativeV r) :=
  (orbit_fit r).cstar.left_unit ((orbit_fit r).prev.left_unit (bridge_fit r))

lemma strain_positive (r : Bool) : ∀ᶠ j in atTop, 0 < (strain r j).im :=
  (strain_fit r).im.lim.eventually (lt_mem_nhds up_pos)

lemma transport_strain (r : Bool) (j : ℕ) :
    transport r j (strain r j)=transport r (j-1) (bridge r j) := by
  apply_fun flipX r
  · rw [flip_transport,flip_transport,strain,←mul_assoc,unit_cancel' (orbit_norm r j),one_mul]
  · exact (Function.LeftInverse.injective (show Function.LeftInverse (flipX r) (flipX r)
      from flip_twice r))

lemma strain_contact (r : Bool) : ∀ᶠ j in atTop,
    loc r j (actual r j).B-loc r (j-1) (sample r (j-1) 10) =
      ((size r j*(strain r j).im:ℝ):ℂ)*transport r j ⟨bearing r j,1⟩ := by
  filter_upwards [bridge_eq r,strain_positive r] with j hj hp
  have a : strain r j= ((strain r j).im:ℂ)*(⟨bearing r j,1⟩:ℂ) := by
    apply Complex.ext
    · simp only [mul_re,ofReal_re,ofReal_im,bearing,zero_mul,sub_zero,mul_div_cancel₀ _ hp.ne']
    · simp
  rw [hj,←transport_strain,ofReal_mul]
  conv => lhs;arg 2;arg 3;rw [a]
  rw [transport,flip_real,transport];ring

lemma bearing_fit (r : Bool) : Follows (angleR r) (bearing r) := by
  apply ((strain_fit r).re.div (strain_fit r).im up_pos.ne').rebase
  · change dStar*upV/upV=dStar
    exact mul_div_cancel_right₀ _ up_pos.ne'
  · change ((angleR r).b*upV+dStar*(liftR r).b-dStar*upV/upV*(liftR r).b)/upV=(angleR r).b
    have := up_pos
    field_simp;ring

lemma square_width (m : ℝ) : width m^2=1+m^2 := by
  change (√(1+m*m))^2=1+m^2
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg m]),sq]
lemma norm_wall (m : ℝ) : ‖(⟨1,-m⟩:ℂ)‖=width m := by
  apply (sq_eq_sq₀ (norm_nonneg _) (width_positive _).le).mp
  rw [norm_sq_xy,square_width];dsimp;ring

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def localM (r : Bool) (j : ℕ) := wall (actual r j) (bearing r j)
def seedM (r : Bool) (j : ℕ) := wall (actual r j) dSeed
def horizontal (r : Bool) (j : ℕ) (M : ℝ) := (orbit r j).re+(orbit r j).im*M
def gradient (r : Bool) (j : ℕ) (M : ℝ) :=
  ((orbit r j).re*M-(orbit r j).im)/horizontal r j M
def incline (r : Bool) (j : ℕ) := gradient r j (localM r j)
def starter (r : Bool) (j : ℕ) := gradient r j (seedM r j)

lemma d_star_bounds : -0.411 < dStar ∧ dStar < -0.410 := by
  have p := d_window
  norm_num [rootWindow,Box.encl,Box.K] at p
  constructor <;> linarith

lemma den_base : 0 < baseline.B.x-baseline.A.x-baseline.B.y*dStar ∧
    0 < baseline.B.x-baseline.A.x-baseline.B.y*dSeed := by
  obtain ⟨a,b,c,d,e,f,g,h,_⟩ := base_bounds
  obtain ⟨t,u⟩ := d_star_bounds
  unfold dSeed
  constructor <;> nlinarith only [b,e,g,h,t,u]

lemma local_fit (r : Bool) : Follows (newM r) (localM r) := by
  obtain ⟨a,b,_⟩ := end_fit r
  exact a.2.1.div ((b.1.sub a.1).sub (b.2.1.mul (bearing_fit r))) den_base.1.ne'

lemma seed_fit (r : Bool) : Tendsto (seedM r) atTop (𝓝 mSeed) := by
  obtain ⟨a,b,_⟩ := end_fit r
  exact a.2.1.lim.div ((b.1.lim.sub a.1.lim).sub (b.2.1.lim.mul_const dSeed)) den_base.2.ne'

lemma line_fit (r : Bool) {f : ℕ → ℝ} {a b : ℝ} (v : Drift decay f a b) :
    Drift decay (fun j => horizontal r j (f j)) 1 0 ∧
    Drift decay (fun j => gradient r j (f j)) a b := by
  have o := orbit_fit r
  have e : Drift decay (fun j => horizontal r j (f j)) 1 0 :=
    (o.re.add (o.im.mul v)).rebase (by simp) (by simp)
  refine ⟨e,?_⟩
  exact (((o.re.mul v).sub o.im).div e one_ne_zero).rebase (by simp) (by simp)

lemma incline_fit (r : Bool) : Follows (newM r) (incline r) :=
  (line_fit r (local_fit r).d).2

lemma seed_horizontal (r : Bool) :
    Tendsto (fun j => horizontal r j (seedM r j)) atTop (𝓝 1) := by
  have o := orbit_fit r
  have t := o.re.lim.add (o.im.lim.mul (seed_fit r))
  rw [one_re,one_im,zero_mul,add_zero] at t
  exact t

lemma starter_fit (r : Bool) : Tendsto (starter r) atTop (𝓝 mSeed) := by
  have o := orbit_fit r
  have t := ((o.re.lim.mul (seed_fit r)).sub o.im.lim).div (seed_horizontal r) one_ne_zero
  rw [one_re,one_im,one_mul,sub_zero,div_one] at t
  exact t

def wallV (r : Bool) (m : ℝ) := flipX r ⟨1,-m⟩
lemma wall_eq {r : Bool} {j : ℕ} {M : ℝ} (h : 0<horizontal r j M) :
    transport r j ⟨1,-M⟩ = (horizontal r j M:ℂ)*wallV r (gradient r j M) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (flipX r) (flipX r)
    from flip_twice r)
  rw [flip_transport,wallV,flip_real,flip_twice]
  apply Complex.ext
  · simp only [mul_re,ofReal_re,ofReal_im,horizontal];ring
  · simp only [mul_im,ofReal_re,ofReal_im,gradient,zero_mul,add_zero,mul_neg,
      mul_div_cancel₀ _ h.ne']
    ring

lemma wall_limits (r : Bool) : ∀ᶠ j in atTop,
    2.21 < incline r j ∧ incline r j < 2.22 ∧
    0.44 < starter r j ∧ starter r j < 0.45 ∧
    0<horizontal r j (localM r j) ∧ 0<horizontal r j (seedM r j) := by
  obtain ⟨a,b,_,_,_,_,c,d,_⟩ := joint_bounds
  have e : Tendsto (incline r) atTop (𝓝 Mstar) := (incline_fit r).lim
  filter_upwards [e.eventually (Ioo_mem_nhds (by linarith : 2.21<Mstar) (by linarith : Mstar<2.22)),
    (starter_fit r).eventually (Ioo_mem_nhds c d),
    (line_fit r (local_fit r).d).1.lim.eventually (lt_mem_nhds one_pos),
    (seed_horizontal r).eventually (lt_mem_nhds one_pos)] with j hj hk hl hm
  exact ⟨hj.1,hj.2,hk.1,hk.2,hl,hm⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def headA (r : Bool) (j : ℕ) := point (actual r j).A
def crown (r : Bool) (j : ℕ) := loc r j (actual r j).A
def crownR (r : Bool) (j : ℕ) := ballR r j (actual r j).A
def deltaR (r : Bool) (j : ℕ) := quotient r j*(actual r (j-1)).A.r-(actual r j).A.r

def shiftTip (r : Bool) (j : ℕ) :=
  orbit r (j-1)*((quotient r j:ℂ)*(point (sample r (j-1) 10)-headA r (j-1))+bridge r j)+
    orbit r j*(headA r j-basePt r j)

lemma tip_eq (r : Bool) : ∀ᶠ j in atTop,
    flipX r (crown r j-crown r (j-1))=(size r j:ℂ)*shiftTip r j ∧
    crownR r (j-1)-crownR r j=size r j*deltaR r j := by
  filter_upwards [anchor_step r,size_law r] with j hj ht
  constructor
  · unfold crown loc
    rw [show ∀ x y z w : ℂ, x+y-(z+w)=x-z+y-w by intros;ring,hj,displacement,bridgeStep,
      oldTen,flip_sub,flip_add,flip_real,flip_real,flip_real,
      flip_sub,flip_transport,flip_transport,flip_transport,flip_transport,
      ←ht,ofReal_mul,shiftTip,headA,headA]
    ring
  · rw [crownR,crownR,ballR,ballR,←ht,deltaR]
    ring

def hMove (r : Bool) := changeX sRatio (newCap r) (oldCap r) (angleR r)
def vMove (r : Bool) := changeY sheight sRatio (newCap r) (oldCap r) (angleR r)
def rMove (r : Bool) := sRatio*(oldCap r).A.r-(newCap r).A.r

lemma radial_fit (r : Bool) : Follows (rMove r) (deltaR r) :=
  ((quotient_fit r).mul (end_fit r).prev.1.2.2).sub (end_fit r).1.2.2

lemma turn_comb {x y u v : ℕ → ℂ} {a b c d : ℂ} (h : CD x a b) (k : CD y c d)
    (p : CD u 1 0) (q : CD v 1 0) :
    CD (fun j => u j*x j+v j*y j) (a+c) (b+d) :=
  (p.left_unit h).add (q.left_unit k)

lemma shift_flow (u v w x : Signal) {f : ℕ → ℝ}
    (h : Drift decay f (u.a+x.a+(v.a-w.a)) (u.b+x.b+(v.b-w.b))) :
    Follows (u+v-w+x) f :=
  h.rebase (by ring : _ = u.a+v.a-w.a+x.a) (by ring : _ = u.b+v.b-w.b+x.b)

lemma move_fit (r : Bool) :
    Follows (hMove r) (fun j => (shiftTip r j).re) ∧
    Follows (vMove r) (fun j => (shiftTip r j).im) := by
  have tp := end_fit r
  have qo := quotient_fit r
  have d := disk_ten r
  have u : Follows 10 (fun j => (sample r (j-1) 10).x) :=
    (d.1.d.back 1).rebase rfl (by change (0:ℝ)/decay^1=0;ring)
  have v : Follows sheight (fun j => (sample r (j-1) 10).y) :=
    (d.2.1.d.back 1).rebase rfl (by rw [height_rate];ring)
  have x := qo.mul (u.sub tp.prev.1.1)
  have y := qo.mul (v.sub tp.prev.1.2.1)
  have t : CD (fun j => (quotient r j:ℂ)*(point (sample r (j-1) 10)-headA r (j-1)))
      ⟨_,_⟩ ⟨_,_⟩ := CD.pair x.d y.d |>.cong (Eventually.of_forall fun j => by
        apply Complex.ext <;> simp [point,headA])
  have s := turn_comb (t.add (bridge_fit r)) (tp.1.coord.sub tp.2.1.coord)
    (orbit_fit r).prev (orbit_fit r)
  exact ⟨shift_flow (sRatio*(10-(oldCap r).A.x)) (newCap r).A.x (newCap r).B.x
    (angleR r*liftR r) s.re,shift_flow (sRatio*(sheight-(oldCap r).A.y))
    (newCap r).A.y (newCap r).B.y (liftR r) s.im⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def minProj (w z : ℂ) (R : ℝ) := ⟪w,z⟫_ℝ-R*‖w‖
def cost (r : Bool) (m : ℝ) (z : ℂ) (R : ℝ) := minProj (wallV r m) z R
def topLine (r : Bool) (j : ℕ) (m : ℝ) := cost r m (crown r j) (crownR r j)
def crossing (r : Bool) (j : ℕ) (m : ℝ) :=
  effect (shiftTip r j).re (shiftTip r j).im (deltaR r j) m

lemma inner_xy (z w : ℂ) : ⟪z,w⟫_ℝ=z.re*w.re+z.im*w.im := by
  simp [Complex.inner,Complex.mul_re];ring

lemma inner_flip (r : Bool) (z w : ℂ) : ⟪flipX r z,w⟫_ℝ=⟪z,flipX r w⟫_ℝ := by
  rw [inner_xy,inner_xy];cases r <;> simp [flipX,mirror]

lemma cost_eq (r : Bool) (m : ℝ) (z : ℂ) (R : ℝ) :
    cost r m z R = (flipX r z).re - m*(flipX r z).im - width m*R := by
  rw [cost,minProj,wallV,norm_flip,norm_wall,inner_flip,inner_xy];dsimp;ring

lemma jump_proj (r : Bool) : ∀ᶠ j in atTop, ∀ m : ℝ,
    topLine r j m-topLine r (j-1) m=size r j*crossing r j m := by
  filter_upwards [tip_eq r] with j h
  intro m
  have u := congrArg Complex.re h.1
  have v := congrArg Complex.im h.1
  rw [flip_sub,sub_re,mul_re,ofReal_re,ofReal_im] at u
  rw [flip_sub,sub_im,mul_im,ofReal_re,ofReal_im] at v
  unfold topLine crossing effect
  rw [cost_eq,cost_eq]
  linear_combination u - m*v + width m*h.2

lemma near_signs (r : Bool) : ∀ᶠ j in atTop, incline r (j-1) < incline r j ∧
    crossing r j (incline r j)<0 ∧ 0<crossing r j (incline r (j-1)) := by
  obtain ⟨a,b⟩ := move_fit r
  have c := radial_fit r
  have w := incline_fit r
  have d : Follows (newG r) (fun j => crossing r j (incline r j)) :=
    (a.sub (w.mul b)).add (w.hyp.mul c)
  have e : Follows (oldG r) (fun j => crossing r j (incline r (j-1))) :=
    (a.sub (w.prev.mul b)).add (w.prev.hyp.mul c)
  exact signs_persist r w.d (d.d.rebase d_eq rfl) (e.d.rebase d_eq rfl)

lemma width_diff (m n : ℝ) : |width m-width n| ≤ |m-n| := by
  rw [← norm_wall,← norm_wall]
  apply (abs_norm_sub_norm_le _ _).trans
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [norm_sq_xy,sub_re,sub_im,sq_abs]
  dsimp;exact le_of_eq (by ring)

lemma effect_anti {x y R : ℝ} (p : |R|<y) : StrictAnti (effect x y R) := by
  intro m n mn
  have t := mul_lt_mul_of_pos_left p (sub_pos.mpr mn)
  have q := width_diff n m
  rw [abs_of_pos (sub_pos.mpr mn)] at q
  have c : (width n-width m)*R ≤ (n-m)*|R| := (le_abs_self ((width n-width m)*R)).trans (by
    rw [abs_mul];exact mul_le_mul_of_nonneg_right q (abs_nonneg R))
  unfold effect
  linarith only [c,t]

lemma rr_bounds : 1.512 < baseline.A.r ∧ baseline.A.r < 1.513 ∧
    0 < fan*baseline.A.r-baseline.A.r ∧ fan*baseline.A.r-baseline.A.r < 0.18 := by
  have e : baseline.A.r=1.5129 := by
    change fan*fan*fan*fan=1.5129
    have v : fan^2=1.23 := by linarith [fan_sq]
    rw [show fan*fan*fan*fan=fan^2*fan^2 by ring,v];norm_num
  rw [e]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [fan_bounds.1,fan_bounds.2]

lemma margin_fit (r : Bool) : ∀ᶠ j in atTop, StrictAnti (crossing r j) := by
  have q : Tendsto (deltaR r) atTop (𝓝 (fan*baseline.A.r-baseline.A.r)) :=
    (radial_fit r).lim
  have t : Tendsto (fun j => (shiftTip r j).im) atTop (𝓝 Ystar) := (move_fit r).2.lim
  have p : |fan*baseline.A.r-baseline.A.r| < Ystar := by
    rw [abs_of_pos rr_bounds.2.2.1]
    linarith [rr_bounds.2.2.2,joint_bounds.2.2.2.2.1]
  filter_upwards [q.abs.eventually_lt t p] with j hj
  exact effect_anti hj

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma tail_le {f : ℕ → ℝ} {n k : ℕ} (hn : n≤k)
    (h : ∀ i, n ≤ i → i<k → f i ≤ f (i+1)) : f n ≤ f k := by
  induction k,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k u ih => exact (ih (fun i w v => h i w (by omega))).trans (h k u (by omega))

lemma tail_ge {f : ℕ → ℝ} {n k : ℕ} (hn : n≤k)
    (h : ∀ i, n ≤ i → i<k → f (i+1) ≤ f i) : f k ≤ f n := by
  induction k,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k u ih => exact (h k u (by omega)).trans (ih (fun i w v => h i w (by omega)))

def OrderedWalls (r : Bool) (N : ℕ) :=
  (∀ j, N≤j → 2.21 < incline r j ∧ incline r j < 2.22 ∧
    0.44 < starter r j ∧ starter r j < 0.45 ∧
    0<horizontal r j (localM r j) ∧ 0<horizontal r j (seedM r j)) ∧
  (∀ i j, N ≤ i → i≤j → incline r i ≤ incline r j) ∧
  (∀ i j m, N ≤ i → i≤j → m ≤ incline r i → topLine r i m ≤ topLine r j m) ∧
  (∀ i j m, N ≤ i → i≤j → incline r j ≤ m → topLine r j m ≤ topLine r i m)

lemma ordered_walls (r : Bool) : ∀ᶠ N in atTop, OrderedWalls r N := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((wall_limits r).and ((jump_proj r).and ((near_signs r).and ((margin_fit r).and (size_pos r)))))
  filter_upwards [eventually_ge_atTop K] with N hn
  have e (i j : ℕ) (u : N ≤ i) (v : i ≤ j) : incline r i ≤ incline r j := by
    apply tail_le v
    intro k hk _
    have h := (hK (k+1) (by omega)).2.2.1.1
    exact h.le
  refine ⟨fun j hj => (hK j (hn.trans hj)).1,e,?_,?_⟩
  · intro i j m hi hij hm
    apply tail_le (f:=fun k => topLine r k m) hij
    intro k hk _
    obtain ⟨_,p,⟨_,_,a⟩,b,c⟩ := hK (k+1) (by omega)
    apply sub_nonneg.mp
    have w := hm.trans (e i k hi hk)
    exact (p m).symm ▸ mul_nonneg c.le (a.le.trans (b.antitone w))
  · intro i j m hi hij hm
    apply tail_ge (f:=fun k => topLine r k m) hij
    intro k hk hk'
    obtain ⟨_,p,⟨_,a,_⟩,b,c⟩ := hK (k+1) (by omega)
    apply sub_nonpos.mp
    have w := (e (k+1) j (by omega) hk').trans hm
    exact (p m).symm ▸ mul_nonpos_of_nonneg_of_nonpos c.le ((b.antitone w).trans a.le)

def wallAt (N : ℕ) (r : Bool) (j : ℕ) :=
  if j=N then starter r j else incline r j

lemma OrderedWalls.values {r : Bool} {N : ℕ} (h : OrderedWalls r N)
    {j : ℕ} (u : N≤j) :
    0.44 < wallAt N r j ∧ wallAt N r j < 2.22 ∧ wallAt N r j ≤ incline r j := by
  obtain ⟨a,b,c,d,_⟩ := h.1 j u
  unfold wallAt; split <;> exact ⟨by linarith,by linarith,by linarith⟩

lemma OrderedWalls.minimum {r : Bool} {N : ℕ} (h : OrderedWalls r N)
    {i j : ℕ} (u : N ≤ i) (v : N≤j) :
    topLine r i (wallAt N r i) ≤ topLine r j (wallAt N r i) := by
  rcases le_or_gt i j with p|p
  · exact h.2.2.1 i j _ u p (h.values u).2.2
  · exact h.2.2.2 j i _ v p.le (by rw [wallAt,if_neg (show i≠N by omega)])

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate

/-- A disk with the free radius retained, so that placements in different
coordinate systems need not depend on the later indexing of the packing. -/
structure Disk where
  z : ℂ
  r : ℝ

noncomputable section

namespace Disk
def Apart (D E : Disk) := D.r+E.r ≤ dist D.z E.z
def Touch (D E : Disk) := dist D.z E.z=D.r+E.r
def Proj (D : Disk) (w : ℂ) := minProj w D.z D.r
def Hits (D : Disk) (r : Bool) (m : ℝ) := D.Proj (wallV r m)
def Allows (D E : Disk) (v u : ℂ) := 0 ≤ ⟪D.z-E.z,v-u⟫_ℝ
def HasLabel (D : Disk) (i : ℕ) := 0 < i ∧ D.r=1/(i:ℝ)

variable {D E : Disk}

lemma Apart.symm (h : D.Apart E) : E.Apart D := by
  rw [Apart,dist_comm,add_comm];exact h
lemma Touch.symm (h : D.Touch E) : E.Touch D := by
  rw [Touch,dist_comm,add_comm];exact h
lemma Touch.apart (h : D.Touch E) : D.Apart E := h.ge

lemma apart_x (h : D.z.re+D.r ≤ E.z.re-E.r) : D.Apart E := by
  rw [Apart,dist_comm,dist_eq_norm]
  refine le_trans ?_ (re_le_norm _)
  rw [sub_re];linarith

lemma apart_y (h : D.z.im+D.r ≤ E.z.im-E.r) : D.Apart E := by
  rw [Apart,dist_comm,dist_eq_norm]
  refine le_trans ?_ (im_le_norm _)
  rw [sub_im];linarith

lemma apart_sq (h : (D.r+E.r)^2 ≤ (D.z.re-E.z.re)^2+(D.z.im-E.z.im)^2) : D.Apart E := by
  rw [Apart,dist_eq_norm]
  exact le_of_sq_le_sq (by rw [norm_sq_xy,sub_re,sub_im];exact h) (norm_nonneg _)

lemma touch_sq (h : (D.z.re-E.z.re)^2+(D.z.im-E.z.im)^2=(D.r+E.r)^2)
    (p : 0 ≤ D.r+E.r) : D.Touch E := by
  rw [Touch,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) p).mp
  rw [norm_sq_xy,sub_re,sub_im]; exact h

lemma HasLabel.pos {i : ℕ} (h : D.HasLabel i) : 0<D.r := by
  have := h.1; rw [h.2];positivity

lemma HasLabel.unique {i k : ℕ} (h : D.HasLabel i) (t : D.HasLabel k) : i=k := by
  have u := h.2.symm.trans t.2
  rw [one_div,one_div,inv_inj] at u
  exact_mod_cast u

lemma Apart.ne (a : D.Apart E) (p : 0<D.r) : D≠E := by
  rintro rfl
  rw [Apart,dist_self] at a
  linarith

lemma Allows.symm {v w : ℂ} (h : D.Allows E v w) : E.Allows D w v := by
  rw [Allows,←neg_sub D.z E.z,←neg_sub v w,inner_neg_left,inner_neg_right,neg_neg]
  exact h

end Disk

def placed (r : Bool) (j : ℕ) (P : Bead ℝ) : Disk := ⟨loc r j P,ballR r j P⟩

def tipDisk (r : Bool) (j : ℕ) := placed r j (actual r j).A

def projected (r : Bool) (m : ℝ) (z : ℂ) := (flipX r z).re-m*z.im
lemma projection_eq (D : Disk) (r : Bool) (m : ℝ) :
    D.Hits r m = projected r m D.z - width m*D.r := cost_eq _ _ _ _

lemma transport_norm (r : Bool) (j : ℕ) (z : ℂ) : ‖transport r j z‖=‖z‖ := by
  rw [transport,norm_mul,he_unit,norm_flip,one_mul]
lemma inner_mult (u v w : ℂ) (p : ‖u‖=1) : ⟪u*v,u*w⟫_ℝ=⟪v,w⟫_ℝ := by
  have e := norm_sq_xy u
  rw [p] at e
  rw [inner_xy,inner_xy,mul_re,mul_re,mul_im,mul_im]
  linear_combination -(v.re*w.re+v.im*w.im)*e

lemma inner_transport (r : Bool) (j : ℕ) (v w : ℂ) :
    ⟪transport r j v,transport r j w⟫_ℝ=⟪v,w⟫_ℝ := by
  rw [transport,transport,inner_mult _ _ _ (he_unit j),inner_flip,flip_twice]

def backV (r : Bool) (j : ℕ) (z : ℂ) := flipX r (conj (heading j)*z)
lemma backV_eq (r : Bool) (j : ℕ) (z : ℂ) : transport r j (backV r j z)=z := by
  rw [transport,backV,flip_twice,←mul_assoc,unit_cancel' (he_unit j),one_mul]
lemma inner_back (r : Bool) (j : ℕ) (z w : ℂ) :
    ⟪transport r j z,w⟫_ℝ=⟪z,backV r j w⟫_ℝ := by
  rw [←inner_transport r j z (backV r j w),backV_eq]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def count (j : ℕ) := nR j - nL j
def idx (r : Bool) (j i : ℕ) := if r then count j-i else i

def Good (j : ℕ) := 8 ≤ nL j ∧ nL j + 100 ≤ nR j ∧ Even (count j)
lemma good : ∀ᶠ j in atTop, Good j := by
  filter_upwards [gap_order left_len right_len 100,design.1] with j hj hh
  exact ⟨by have := hj.2.2.2.2;omega,hj.2.2.2.1.le,(Nat.even_sub (show nL j ≤ nR j by have := hj.2.2.2.1;omega)).mpr (iff_of_true hh.2 hh.1)⟩

lemma Good.long {j : ℕ} (h : Good j) : 100 ≤ count j := by
  have := h.2.1; unfold count; omega
lemma Good.large {j : ℕ} (h : Good j) (r : Bool) : 8 ≤ side r j := by
  rcases h with ⟨a,b,_⟩
  cases r
  · exact a
  · change 8 ≤ nR j;omega
lemma Good.positive {j : ℕ} (h : Good j) (r : Bool) : 0 < (side r j:ℝ) := by
  have := h.large r
  exact_mod_cast (show 0 < side r j by omega)
lemma Good.spos {j : ℕ} (h : Good j) (r : Bool) : 0<size r j := one_div_pos.mpr (h.positive r)

lemma count_large : Tendsto count atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [(left_len.add_nat n).less right_len fan_gt] with j hj
  unfold count;omega

def raw (r : Bool) (j i : ℕ) : Bead ℝ :=
  if i=0 then (actual r j).A else
  if i=1 then (actual r j).B else
  if i=2 then (actual r j).C else sample r j i
def rawLabel (r : Bool) (j i : ℕ) :=
  if i=0 then placeA r j else if i=1 then placeB r j else
  if i=2 then placeC r j else mark r j i

def internal (r : Bool) (j i : ℕ) :=
  (refX r j:ℂ)+(size r j:ℂ)*flipX r (point (raw r j i))
def seat (j i : ℕ) : ℂ :=
  if i+3 ≤ count j then internal false j i else internal true j (count j-i)
def tag (j i : ℕ) :=
  if i+3 ≤ count j then rawLabel false j i else rawLabel true j (count j-i)
def diskSize (j i : ℕ) :=
  if i+3 ≤ count j then ballR false j (raw false j i) else ballR true j (raw true j (count j-i))
def row (j i : ℕ) : Disk := ⟨origin j+heading j*seat j i,diskSize j i⟩
def pel (r : Bool) (j i : ℕ) := placed r j (raw r j i)

lemma inner_raw (r : Bool) (j : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    raw r j i=sample r j i ∧ rawLabel r j i=mark r j i := by
  simp [raw,rawLabel,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]

lemma sample_pos {j : ℕ} (h : Good j) (r : Bool) (i : ℕ) :
    (refX r j:ℂ)+(size r j:ℂ)*flipX r (point (sample r j i))=
      ⟨railX (mark r j i)-Real.log (nL j),alt i (railH (mark r j i))⟩ ∧
    ballR r j (sample r j i)=1/(mark r j i:ℝ) := by
  have p := h.positive r
  constructor
  · apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,ofReal_im,zero_mul,sub_zero,point,flipX,sample,
        mirror_twice,size,one_div,inv_mul_cancel_left₀ p.ne']
      cases r
      · change 0+_= _;rw [zero_add];rfl
      · change Real.log (nR j)-Real.log (nL j)+(railX (mark true j i)-Real.log (nR j))=_
        ring
    · simp only [add_im,ofReal_im,mul_im,ofReal_re,zero_mul,zero_add,add_zero,point,flipX,sample,
        alt,size]
      split <;> field_simp
  · change 1/(side r j:ℝ)*((side r j:ℝ)/mark r j i)=_
    rw [one_div,←mul_div_assoc,inv_mul_cancel₀ p.ne']

lemma opposite_ordinary {j i : ℕ} (h : Good j) (lo : 3 ≤ i) (hi : i+3 ≤ count j) :
    internal false j (count j-i)=internal true j i ∧
    ballR false j (raw false j (count j-i))=ballR true j (raw true j i) ∧
    rawLabel false j (count j-i)=rawLabel true j i := by
  have hp : 3 ≤ count j-i := by omega
  have u : mark false j (count j-i)=mark true j i := by
    change nL j+(nR j-nL j-i)=nR j-i
    unfold count at hi; omega
  have g : Even (count j-i) ↔ Even i := by
    rw [Nat.even_sub (by omega),iff_true_intro h.2.2]; simp
  rw [internal,internal,(inner_raw false j hp).1,(inner_raw true j lo).1,
    (inner_raw false j hp).2,(inner_raw true j lo).2,(sample_pos h false _).1,(sample_pos h true _).1,
    (sample_pos h false _).2,(sample_pos h true _).2,u]
  simp only [alt,g,and_self]

lemma strip_view {j i : ℕ} (h : Good j) (r : Bool) (hi : i+3 ≤ count j) :
    seat j (idx r j i)=internal r j i ∧
    diskSize j (idx r j i)=ballR r j (raw r j i) ∧
    tag j (idx r j i)=rawLabel r j i := by
  unfold seat diskSize tag idx
  cases r
  · simp [hi]
  · simp only [if_true]
    by_cases v : count j-i+3 ≤ count j
    · simp only [if_pos v];exact opposite_ordinary h (by omega) hi
    · simp [v,Nat.sub_sub_self (by omega : i ≤ count j)]

lemma row_view {j i : ℕ} (h : Good j) (r : Bool) (hi : i+3 ≤ count j) :
    row j (idx r j i)=pel r j i := by
  obtain ⟨a,b,_⟩ := strip_view h r hi
  rw [row,a,b]
  have e : origin j+heading j*internal r j i=loc r j (raw r j i) := by
    unfold loc anchor transport internal;ring
  rw [e];rfl

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex

def ideal (i : ℕ) : Bead ℝ :=
  if i=0 then baseline.A else if i=1 then baseline.B else if i=2 then baseline.C
  else ⟨i,alt i unitH,1⟩

def Tracks (s : ℕ → Bead ℝ) (P : Bead ℝ) :=
  Tendsto (fun j => (s j).x) atTop (𝓝 P.x) ∧
  Tendsto (fun j => (s j).y) atTop (𝓝 P.y) ∧
  Tendsto (fun j => (s j).r) atTop (𝓝 P.r)

lemma raw_lim (r : Bool) (i : ℕ) : Tracks (fun j => raw r j i) (ideal i) := by
  obtain ⟨a,b,c⟩ := end_fit r
  have h := sample_fit r i
  rcases i with _|_|_|i
  · exact ⟨a.1.lim,a.2.1.lim,a.2.2.lim⟩
  · exact ⟨b.1.lim,b.2.1.lim,b.2.2.lim⟩
  · exact ⟨c.1.lim,c.2.1.lim,c.2.2.lim⟩
  · exact ⟨h.1.lim,h.2.1.lim,h.2.2.lim⟩

lemma Tracks.center {s : ℕ → Bead ℝ} {P : Bead ℝ} (h : Tracks s P) :
    Tendsto (fun j => point (s j)) atTop (𝓝 (point P)) := by
  have e := h.1.ofReal.add (h.2.1.ofReal.mul_const I)
  have a (p : Bead ℝ) : (p.x:ℂ)+(p.y:ℂ)*I=point p := re_add_im (point p)
  simpa only [a] using e

lemma lim_box {s : ℕ → Bead ℝ} {p : Bead ℝ} (h : Tracks s p)
    {a b c d e f : ℝ} (k : a<p.x ∧ p.x<b ∧ c<p.y ∧ p.y<d ∧ e<p.r ∧ p.r<f) :
    ∀ᶠ j in atTop, a<(s j).x ∧ (s j).x<b ∧ c<(s j).y ∧ (s j).y<d ∧ e<(s j).r ∧ (s j).r<f := by
  rcases k with ⟨u,v,t,w,g,l⟩
  filter_upwards [h.1.eventually (Ioo_mem_nhds u v),h.2.1.eventually (Ioo_mem_nhds t w),
    h.2.2.eventually (Ioo_mem_nhds g l)] with j hj hk hl
  exact ⟨hj.1,hj.2,hk.1,hk.2,hl.1,hl.2⟩

def TipBox (T : Tip ℝ) :=
  (-0.675 < T.A.x ∧ T.A.x < -0.674 ∧ 1.467 < T.A.y ∧ T.A.y < 1.468 ∧
    1.512 < T.A.r ∧ T.A.r < 1.513) ∧
  (0.526 < T.B.x ∧ T.B.x < 0.527 ∧ -1.311 < T.B.y ∧ T.B.y < -1.310 ∧
    1.512 < T.B.r ∧ T.B.r < 1.513) ∧
  (1.891 < T.C.x ∧ T.C.x < 1.892 ∧ 0.928 < T.C.y ∧ T.C.y < 0.929 ∧
    1.109 < T.C.r ∧ T.C.r < 1.11)

lemma tip_box (r : Bool) : ∀ᶠ j in atTop, TipBox (actual r j) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,l,m⟩ := base_bounds
  have ⟨u,v,_⟩ := rr_bounds
  exact (lim_box (raw_lim r 0) ⟨a,b,c,d,u,v⟩).and
    ((lim_box (raw_lim r 1) ⟨e,f,g,h,u,v⟩).and
    (lim_box (raw_lim r 2) ⟨i,k,l,m,fan_bounds.1,fan_bounds.2⟩))

lemma lbound : 0.866 < unitH ∧ unitH < 0.867 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold unitH; constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma level_limit (r : Bool) (i : ℕ) :
    Tendsto (fun j => (pel r j i).z) atTop (𝓝 (edge r:ℂ)) ∧
    Tendsto (fun j => (pel r j i).r) atTop (𝓝 0) := by
  have t := raw_lim r i
  have a : Tendsto (fun j => flipX r (point (raw r j i))) atTop (𝓝 (flipX r (point (ideal i)))) := by
    have k : Continuous (flipX r) := by
      cases r
      · exact continuous_id
      · have e : flipX true=fun z => -starRingEnd ℂ z := by
          funext z;apply Complex.ext <;> simp [flipX,mirror]
        rw [e];fun_prop
    exact k.continuousAt.tendsto.comp t.center
  have g := (anchor_fit r).lim.add ((side_small r).lim.ofReal.mul (head_fit.lim.mul a))
  have y := (side_small r).lim.mul t.2.2
  rw [ofReal_zero,zero_mul,add_zero] at g
  rw [zero_mul] at y
  exact ⟨g,y⟩

lemma size_tends (r : Bool) : Tendsto (size r) atTop (𝓝 0) := (side_small r).lim
lemma fan_upper : ∀ᶠ j in atTop, (nR j:ℝ) < 1.12*nL j := by
  filter_upwards [side_ratio.lim.eventually (gt_mem_nhds (by linarith [fan_bounds.2] : fan<1.12)),
    (left_len.top one_pos).eventually (eventually_gt_atTop 0)] with j hj hk
  exact (div_lt_iff₀ hk).mp hj

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
lemma step_min {k : ℕ} (h : 8≤k) : 1/((k:ℝ)+1) ≤ railX (k+1)-railX k := by
  have p : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have t := (rail k h).2.2.2.2.1
  linarith only [t,one_div_le_one_div_of_le p (show (k:ℝ)≤(k:ℝ)+1 by linarith)]
lemma rail_inc {k : ℕ} (h : 8≤k) : railX k < railX (k+1) :=
  sub_pos.mp ((show 0<1/((k:ℝ)+1) by positivity).trans_le (step_min h))
lemma rail_mon {k l : ℕ} (h : 8≤k) (t : k≤l) : railX k ≤ railX l :=
  tail_le t (fun _ hi _ => (rail_inc (h.trans hi)).le)

lemma mark_range {j i : ℕ} (g : Good j) (r : Bool) (hi : i ≤ count j) :
    nL j ≤ mark r j i ∧ mark r j i ≤ nR j := by
  have v := g.2.1
  cases r
  · change nL j ≤ nL j+i ∧ nL j+i ≤ nR j
    unfold count at hi;omega
  · change nL j ≤ nR j-i ∧ nR j-i ≤ nR j
    unfold count at hi;omega

lemma sample_inc {j i k : ℕ} (g : Good j) (r : Bool) (h : i≤k) (u : k ≤ count j) :
    (sample r j i).x ≤ (sample r j k).x := by
  have a := (mark_range g r (h.trans u)).1
  have b := (mark_range g r u).1
  have p := (g.positive r).le
  change mirror r ((side r j:ℝ)*_) ≤ mirror r ((side r j:ℝ)*_)
  cases r
  · exact mul_le_mul_of_nonneg_left (sub_le_sub (rail_mon (g.1.trans a) (Nat.add_le_add_left h _))
      le_rfl) p
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      (sub_le_sub (rail_mon (g.1.trans b) (Nat.sub_le_sub_left h _)) le_rfl) p)

lemma abs_alt (i : ℕ) (x : ℝ) : |alt i x|=|x| := by unfold alt;split <;> simp

lemma sample_bound {j i : ℕ} (g : Good j) (f : (nR j:ℝ) < 1.12*nL j)
    (r : Bool) (hi : i ≤ count j) :
    0 < (sample r j i).r ∧ (sample r j i).r ≤ 1.12 ∧ |(sample r j i).y| ≤ 0.98 := by
  obtain ⟨p,q⟩ := mark_range g r hi
  have pr : 0 < (mark r j i:ℝ) := by
    exact_mod_cast (show 0 < mark r j i by have := g.1;omega)
  have gr := g.positive r
  have hr : (side r j:ℝ)/mark r j i ≤ 1.12 := by
    rw [div_le_iff₀ pr]
    have a : (nL j:ℝ) ≤ mark r j i := by exact_mod_cast p
    have b : (side r j:ℝ) ≤ nR j := by
      have t := g.2.1;cases r
      · exact_mod_cast (show nL j ≤ nR j by omega)
      · exact le_rfl
    linarith
  obtain ⟨_,_,v,w,_⟩ := rail _ (g.1.trans p)
  refine ⟨div_pos gr pr,hr,?_⟩
  rw [sample,abs_alt,abs_of_pos (mul_pos gr w)]
  have s := mul_le_mul_of_nonneg_left v gr.le
  rw [show (side r j:ℝ)*(unitH/mark r j i)=(side r j:ℝ)/mark r j i*unitH by ring] at s
  have z := mul_le_mul_of_nonneg_right hr (by linarith [lbound.1] : 0≤unitH)
  linarith only [s,z,lbound.2]

def Regular (j : ℕ) :=
  Good j ∧ (nR j:ℝ) < 1.12*nL j ∧
  ∀ r, TipBox (actual r j) ∧ 2.99 < (sample r j 3).x

lemma regular : ∀ᶠ j in atTop, Regular j := by
  refine good.and (fan_upper.and ?_)
  apply eventually_all.mpr
  intro r
  exact (tip_box r).and ((sample_fit r 3).1.lim.eventually
    (lt_mem_nhds (by norm_num : 2.99<(↑(3:ℕ):ℝ))))

lemma Regular.ord {j i : ℕ} (h : Regular j) (r : Bool) (l : 3 ≤ i) (k : i ≤ count j) :
    2.99 < (raw r j i).x ∧ 0 < (raw r j i).r ∧ (raw r j i).r ≤ 1.12 ∧
    |(raw r j i).y| ≤ 0.98 := by
  rw [(inner_raw r j l).1]
  exact ⟨(h.2.2 r).2.trans_le (sample_inc h.1 r l k),sample_bound h.1 h.2.1 r k⟩

lemma Regular.small {j i : ℕ} (h : Regular j) (r : Bool) (v : i ≤ count j) :
    0 < (raw r j i).r ∧ (raw r j i).r < 1.52 ∧ |(raw r j i).y|+(raw r j i).r < 3 ∧
    (raw r j i).x > -0.68 ∧ -2.83 < (raw r j i).y-(raw r j i).r := by
  have g := (h.2.2 r).1
  by_cases p : 3 ≤ i
  · obtain ⟨a,b,c,d⟩ := h.ord r p v
    have w := (abs_le.mp d).1
    exact ⟨b,by linarith,by linarith,by linarith,by linarith⟩
  interval_cases i
  · obtain ⟨a,b,c,d,e,f⟩ := g.1
    rw [show raw r j 0=(actual r j).A by rfl,abs_of_pos (by linarith : 0<(actual r j).A.y)]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨a,b,c,d,e,f⟩ := g.2.1
    rw [show raw r j 1=(actual r j).B by rfl,abs_of_neg (by linarith : (actual r j).B.y<0)]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨a,b,c,d,e,f⟩ := g.2.2
    rw [show raw r j 2=(actual r j).C by rfl,abs_of_pos (by linarith : 0<(actual r j).C.y)]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma Regular.delta {j i : ℕ} (h : Regular j) (r : Bool) (p : 0 < i) (k : i ≤ count j) :
    1 < (raw r j i).x-(actual r j).A.x ∧
    0 < (actual r j).A.y-(raw r j i).y ∧
    (actual r j).A.y-(raw r j i).y < 3 ∧
    -0.01 < (actual r j).A.r-(raw r j i).r := by
  obtain ⟨⟨a,b,c,d,e,f⟩,g,t⟩ := (h.2.2 r).1
  by_cases z : 3 ≤ i
  · obtain ⟨u,v,w,l⟩ := h.ord r z k
    obtain ⟨l₁,l₂⟩ := abs_le.mp l
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  interval_cases i
  · obtain ⟨u,v,w,l,k₁,k₂⟩ := g
    rw [show raw r j 1=(actual r j).B by rfl]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · obtain ⟨u,v,w,l,k₁,k₂⟩ := t
    rw [show raw r j 2=(actual r j).C by rfl]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma orbit_close (r : Bool) : ∀ᶠ j in atTop,
    0.999 < (orbit r j).re ∧ (orbit r j).re < 1.001 ∧
    -0.001 < (orbit r j).im ∧ (orbit r j).im < 0.001 := by
  have h := orbit_fit r
  have a : (0.999:ℝ)<(1:ℂ).re := by norm_num
  have b : (1:ℂ).re < 1.001 := by norm_num
  have c : -(0.001:ℝ)<(1:ℂ).im := by norm_num
  have d : (1:ℂ).im < 0.001 := by norm_num
  filter_upwards [h.re.lim.eventually (Ioo_mem_nhds a b),
    h.im.lim.eventually (Ioo_mem_nhds c d)] with j u v
  exact ⟨u.1,u.2,v.1,v.2⟩

lemma width_three {m : ℝ} (a : -0.01 ≤ m) (b : m≤2.23) : width m<3 := by
  have e := square_width m
  nlinarith only [a,b,e]

lemma cost_diff (r : Bool) (m : ℝ) (D E : Disk) :
    D.Hits r m-E.Hits r m = (flipX r (D.z-E.z)).re-m*(flipX r (D.z-E.z)).im+
      width m*(E.r-D.r) := by
  rw [projection_eq,projection_eq,projected,projected,flip_sub,sub_re,sub_im]
  change _ = _ - m*(D.z.im-E.z.im)+_
  ring

lemma pair_formula (r : Bool) (j : ℕ) (D E : Bead ℝ) :
    (placed r j D).z-(placed r j E).z =
    (size r j:ℂ)*transport r j (point D-point E) := by
  change loc _ _ _-loc _ _ _=_
  unfold loc transport; rw [flip_sub];ring

lemma close_cost (r : Bool) : ∀ᶠ j in atTop, ∀ i, i+3 ≤ count j → ∀ m : ℝ,
    -0.01 ≤ m → m ≤ 2.23 → topLine r j m ≤ (pel r j i).Hits r m := by
  filter_upwards [regular,orbit_close r] with j hj hg
  intro i k m hm hM
  change (placed r j (actual r j).A).Hits r m ≤ (placed r j (raw r j i)).Hits r m
  by_cases z : i=0
  · subst i; exact le_rfl
  obtain ⟨a,b,c,d⟩ := hj.delta r (Nat.pos_of_ne_zero z) (by omega)
  obtain ⟨e,f,g,t⟩ := hg
  have p : 0.9 < (orbit r j).re-m*(orbit r j).im := by nlinarith
  have v : -0.1 < (orbit r j).im+m*(orbit r j).re := by nlinarith
  have hp := mul_lt_mul_of_pos_left a (by linarith : 0 < (orbit r j).re-m*(orbit r j).im)
  have hq := mul_lt_mul_of_pos_right v b
  have hw := mul_lt_mul_of_pos_left d (width_positive m)
  apply sub_nonneg.mp
  rw [cost_diff,pair_formula,flip_real,flip_transport]
  let D := raw r j i
  let E := (actual r j).A
  have e' : 0 ≤ ((orbit r j).re-m*(orbit r j).im)*(D.x-E.x) +
      ((orbit r j).im+m*(orbit r j).re)*(E.y-D.y)+width m*(E.r-D.r) := by
    unfold D E
    linarith only [hp,p,hq,c,hw,width_three hm hM]
  have k' := mul_nonneg (hj.1.spos r).le e'
  simp only [placed,ballR,mul_re,mul_im,ofReal_re,ofReal_im,sub_re,sub_im,point]
  dsimp only [D,E] at k'
  linarith only [k']

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma flip_cont (r : Bool) : Continuous (flipX r) := by
  cases r
  · exact continuous_id
  · have e : flipX true=fun z => -starRingEnd ℂ z := by
      funext z; apply Complex.ext <;> simp [flipX,mirror]
    rw [e];fun_prop

lemma limit_cost {D E : ℕ → Disk} {x y : ℂ}
    (d : Tendsto (fun j => (D j).z) atTop (𝓝 x) ∧ Tendsto (fun j => (D j).r) atTop (𝓝 0))
    (e : Tendsto (fun j => (E j).z) atTop (𝓝 y) ∧ Tendsto (fun j => (E j).r) atTop (𝓝 0))
    {r : Bool} (p : 0 < (flipX r (x-y)).re) (q : (flipX r (x-y)).im=0) :
    ∀ᶠ j in atTop, ∀ m : ℝ, -0.01 ≤ m → m ≤ 2.23 → (E j).Hits r m ≤ (D j).Hits r m := by
  have t : Tendsto (fun j => flipX r ((D j).z-(E j).z)) atTop (𝓝 (flipX r (x-y))) :=
    (flip_cont r).continuousAt.tendsto.comp (d.1.sub e.1)
  have u : Tendsto (fun j => (flipX r ((D j).z-(E j).z)).re) atTop
      (𝓝 (flipX r (x-y)).re) := continuous_re.continuousAt.tendsto.comp t
  have v : Tendsto (fun j => (flipX r ((D j).z-(E j).z)).im) atTop (𝓝 0) := by
    rw [←q];exact continuous_im.continuousAt.tendsto.comp t
  have b := (v.abs.add (e.2.sub d.2).abs).const_mul 3
  rw [sub_zero,abs_zero,zero_add,mul_zero] at b
  filter_upwards [b.eventually_lt u p] with j hj
  intro m lo hi
  apply sub_nonneg.mp
  rw [cost_diff]
  have a (s t : ℝ) (hs : |s|≤3) : s*t ≤ 3*|t| := by
    apply (le_abs_self _).trans
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have w := a m (flipX r ((D j).z-(E j).z)).im (abs_le.mpr ⟨by linarith,by linarith⟩)
  have k := a (-width m) ((E j).r-(D j).r) (by
    rw [abs_neg,abs_of_pos (width_positive _)]; exact (width_three lo hi).le)
  linarith only [w,k,hj]

lemma far_cost (r : Bool) : ∀ᶠ j in atTop, ∀ i, i<3 → ∀ m : ℝ,
    -0.01 ≤ m → m ≤ 2.23 → topLine r j m ≤ (pel (!r) j i).Hits r m := by
  have e : flipX r ((edge (!r):ℂ)-(edge r:ℂ))=(len:ℂ) := by
    cases r <;> apply Complex.ext <;> simp [edge,flipX,mirror]
  have a (i : ℕ) := limit_cost (D:=fun j => pel (!r) j i) (E:=fun j => pel r j 0)
    (level_limit (!r) i) (level_limit r 0) (r:=r) (by rw [e,ofReal_re]; exact len_pos)
    (by rw [e,ofReal_im])
  filter_upwards [a 0,a 1,a 2] with j hj hk hl
  intro i hi
  interval_cases i
  · exact hj
  · exact hk
  · exact hl

lemma idx_view {j k : ℕ} (g : Good j) (r : Bool) (v : k ≤ count j) :
    (∃ i, i+3 ≤ count j ∧ row j k=pel r j i) ∨
    (∃ i, i<3 ∧ row j k=pel (!r) j i) := by
  have := g.long
  cases r
  · by_cases a : k+3 ≤ count j
    · exact Or.inl ⟨k,a,row_view g false a⟩
    · refine Or.inr ⟨count j-k,by omega,?_⟩
      simpa only [idx,Bool.not_false,if_true,Nat.sub_sub_self v] using
        (row_view (i:=count j-k) g true (by omega))
  · by_cases a : 3 ≤ k
    · refine Or.inl ⟨count j-k,by omega,?_⟩
      simpa only [idx,Bool.not_false,if_true,Nat.sub_sub_self v] using
        (row_view (i:=count j-k) g true (by omega))
    · exact Or.inr ⟨k,by omega,row_view (i:=k) g false (by omega)⟩

lemma row_min (r : Bool) : ∀ᶠ j in atTop, ∀ k, k ≤ count j → ∀ m : ℝ,
    -0.01 ≤ m → m ≤ 2.23 → topLine r j m ≤ (row j k).Hits r m := by
  filter_upwards [good,close_cost r,far_cost r] with j g p q
  intro k hk
  rcases idx_view g r hk with ⟨i,hi,e⟩|⟨i,hi,e⟩
  · rw [e]; exact p i hi
  · rw [e]; exact q i hi

lemma strip_walls : ∀ᶠ N in atTop, ∀ r i j k, N ≤ i → N ≤ j → k ≤ count j →
    topLine r i (wallAt N r i) ≤ (row j k).Hits r (wallAt N r i) := by
  have t := eventually_all.mpr row_min
  obtain ⟨K,hK⟩ := eventually_atTop.1 t
  filter_upwards [eventually_all.mpr ordered_walls,eventually_ge_atTop K] with N h hn
  intro r i j k u v w
  obtain ⟨a,b,_⟩ := (h r).values u
  exact ((h r).minimum u v).trans (hK j (hn.trans v) r k w _ (by linarith) (by linarith))

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex

def thin (j : ℕ) := size false j

lemma thin_tends : Tendsto thin atTop (𝓝 0) := size_tends false
lemma Good.thin_pos {j : ℕ} (g : Good j) : 0<thin j := g.spos false

lemma Good.smaller {j : ℕ} (g : Good j) (r : Bool) : size r j ≤ thin j := by
  cases r
  · exact le_rfl
  · apply one_div_le_one_div_of_le (g.positive false)
    have t := g.2.1
    exact_mod_cast (show nL j ≤ nR j by omega)

lemma Good.internal_eq {j i : ℕ} (g : Good j) (r : Bool) (a : i+3 ≤ count j) :
    (seat j (idx r j i)).re=refX r j+size r j*mirror r (raw r j i).x ∧
    (seat j (idx r j i)).im=size r j*(raw r j i).y ∧
    diskSize j (idx r j i)=size r j*(raw r j i).r := by
  obtain ⟨b,c,_⟩ := strip_view g r a
  rw [b,c]; simp [internal,point,flipX,ballR]

lemma Good.views {j k : ℕ} (g : Good j) (u : k ≤ count j) :
    ∃ r i, i+3 ≤ count j ∧ k=idx r j i := by
  by_cases a : k+3 ≤ count j
  · exact ⟨false,k,a,rfl⟩
  · have h := g.long
    exact ⟨true,count j-k,by omega,(Nat.sub_sub_self u).symm⟩

lemma Regular.normal {j k : ℕ} (h : Regular j) (u : 3 ≤ k) (v : k+3 ≤ count j) :
    seat j k=⟨railX (nL j+k)-Real.log (nL j),alt k (railH (nL j+k))⟩ ∧
    diskSize j k=1/((nL j+k:ℕ):ℝ) ∧ tag j k=nL j+k := by
  obtain ⟨a,b,c⟩ := strip_view h.1 false v
  rw [internal,(inner_raw false j u).1,(sample_pos h.1 false _).1] at a
  rw [(inner_raw false j u).1,(sample_pos h.1 false _).2] at b
  rw [(inner_raw false j u).2] at c
  exact ⟨a,b,c⟩

lemma Regular.slab {j k : ℕ} (h : Regular j) (v : k ≤ count j) :
    0 < diskSize j k ∧ |(seat j k).im|+diskSize j k < 3*thin j ∧
    -2.83*thin j < (seat j k).im-diskSize j k := by
  obtain ⟨r,i,a,rfl⟩ := h.1.views v
  obtain ⟨_,t,d⟩ := h.1.internal_eq r a
  obtain ⟨p,q,b,_,f⟩ := h.small r (by omega : i ≤ count j)
  have z := h.1.spos r
  rw [t,d,abs_mul,abs_of_pos z]
  refine ⟨mul_pos z p,?_,?_⟩
  · rw [←mul_add]
    nlinarith only [mul_lt_mul_of_pos_left b z,h.1.smaller r]
  · rw [←mul_sub]
    linarith only [mul_lt_mul_of_pos_left f z,h.1.smaller r]

lemma Regular.slim {j k : ℕ} (h : Regular j) (u : 3 ≤ k) (v : k+3 ≤ count j) :
    |(seat j k).im|+diskSize j k < 1.87*thin j := by
  obtain ⟨a,b,_⟩ := h.normal u v
  have t := h.1.1
  obtain ⟨_,_,q,p,_⟩ := rail (nL j+k) (by omega)
  have e : 1/((nL j+k:ℕ):ℝ) ≤ thin j :=
    one_div_le_one_div_of_le (h.1.positive false) (by exact_mod_cast Nat.le_add_right (nL j) k)
  have g : unitH/((nL j+k:ℕ):ℝ) ≤ unitH*thin j := by
    rw [←mul_one_div];exact mul_le_mul_of_nonneg_left e (by linarith [lbound.1])
  rw [a,b];dsimp;rw [abs_alt,abs_of_pos p]
  nlinarith only [e,g,q,mul_lt_mul_of_pos_right lbound.2 h.1.thin_pos,h.1.thin_pos]

lemma Regular.start {j k : ℕ} (h : Regular j) (r : Bool) (v : k+3 ≤ count j) :
    -thin j < size r j*(raw r j k).x := by
  have a := (h.small r (by omega : k ≤ count j)).2.2.2.1
  linarith only [mul_lt_mul_of_pos_left a (h.1.spos r),h.1.smaller r,h.1.thin_pos]

lemma Regular.ends {j k : ℕ} (h : Regular j) (v : k<3) (r : Bool) :
    |size r j*(raw r j k).x| < 2*thin j := by
  obtain ⟨a,b,c⟩ := (h.2.2 r).1
  have t : |(raw r j k).x| < 2 := by
    interval_cases k
    · change |(actual r j).A.x| < 2;exact abs_lt.mpr ⟨by linarith [a.1],by linarith [a.2.1]⟩
    · change |(actual r j).B.x| < 2;exact abs_lt.mpr ⟨by linarith [b.1],by linarith [b.2.1]⟩
    · change |(actual r j).C.x| < 2;exact abs_lt.mpr ⟨by linarith [c.1],by linarith [c.2.1]⟩
  rw [abs_mul,abs_of_pos (h.1.spos r)]
  linarith only [mul_lt_mul_of_pos_left t (h.1.spos r),h.1.smaller r]

lemma Regular.interval {j k : ℕ} (h : Regular j) (p : 0<span j) (v : k ≤ count j) :
    -2*thin j < (seat j k).re ∧ (seat j k).re < span j+2*thin j := by
  have a : k+3 ≤ count j → (seat j k).re=size false j*(raw false j k).x := by
    intro t
    have e := (h.1.internal_eq false t).1
    change (seat j k).re=0+_ at e
    exact e.trans (zero_add _)
  have b : 3 ≤ k → (seat j k).re=span j-size true j*(raw true j (count j-k)).x := by
    intro t
    have e := (h.1.internal_eq true (by omega : count j-k+3 ≤ count j)).1
    simpa only [idx,if_true,Nat.sub_sub_self v,refX,mirror,mul_neg,sub_eq_add_neg] using e
  have g := h.1.long
  constructor
  · by_cases t : k+3 ≤ count j
    · rw [a t]; linarith [h.start false t,h.1.thin_pos]
    · rw [b (by omega)]
      linarith only [p,(abs_lt.mp (h.ends (by omega : count j-k<3) true)).2]
  · by_cases t : 3 ≤ k
    · rw [b t]
      linarith [h.start true (by omega : count j-k+3 ≤ count j),h.1.thin_pos]
    · rw [a (by omega)]
      linarith only [p,(abs_lt.mp (h.ends (by omega : k<3) false)).2]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def zone (x : ℝ) := -len/100 ≤ x ∧ x ≤ 1.01*len
def errorBound (j : ℕ) := ‖origin j‖ + ‖heading j-1‖*(span j+5*thin j)

lemma point_size (z : ℂ) : ‖z‖ ≤ |z.re|+|z.im| := by
  have h := norm_sq_xy z
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h,sq_abs z.re,sq_abs z.im,mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]

lemma place_error {j k : ℕ} (h : Regular j) (p : 0<span j) (v : k ≤ count j) :
    ‖(row j k).z-seat j k‖ ≤ errorBound j := by
  obtain ⟨a,b⟩ := h.interval p v
  obtain ⟨c,d,_⟩ := h.slab v
  have sx : |(seat j k).re| ≤ span j+2*thin j := abs_le.mpr ⟨by linarith,b.le⟩
  have t : ‖seat j k‖ ≤ span j+5*thin j := (point_size _).trans (by linarith)
  have e : (row j k).z-seat j k = origin j+(heading j-1)*seat j k := by
    rw [row];dsimp;ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t (norm_nonneg _))

lemma error_limit : Tendsto errorBound atTop (𝓝 0) := by
  have e := origin_fit.lim.norm.add ((head_fit.lim.sub_const 1).norm.mul
    (width_jet.lim.add (thin_tends.const_mul 5)))
  rw [sub_self,norm_zero,zero_mul,zero_add] at e;exact e

lemma row_region {ε : ℝ} (p : 0<ε) : ∀ᶠ j in atTop, ∀ k, k ≤ count j →
    zone (row j k).z.re ∧ |(row j k).z.im|+(row j k).r<ε := by
  have t : Tendsto (fun j => errorBound j+3*thin j+|span j-len|) atTop (𝓝 0) := by
    have a := (error_limit.add (thin_tends.const_mul 3)).add (width_jet.lim.sub_const len).abs
    rw [sub_self,mul_zero,abs_zero,add_zero,add_zero] at a;exact a
  filter_upwards [regular,width_jet.lim.eventually (lt_mem_nhds len_pos),
    t.eventually (gt_mem_nhds (lt_min p (by have := len_pos; positivity : 0<len/100)))] with j h q w
  intro k v
  have g := place_error h q v
  have a := abs_le.mp ((abs_re_le_norm _).trans g)
  have b := (abs_im_le_norm _).trans g
  rw [sub_re] at a; rw [sub_im] at b
  obtain ⟨d,e⟩ := h.interval q v
  have f := (h.slab v).2.1
  have hp := h.1.thin_pos
  have ww := lt_min_iff.mp w
  have y := abs_nonneg (span j-len)
  have z := le_abs_self (span j-len)
  refine ⟨⟨by linarith [ww.2],by linarith [ww.2]⟩,?_⟩
  change |(row j k).z.im|+diskSize j k<ε
  have s := abs_add_le ((row j k).z.im-(seat j k).im) (seat j k).im
  rw [sub_add_cancel] at s
  linarith [ww.1]

def inclineAxis (j : ℕ) := (heading j).im/(heading j).re
def axis (j : ℕ) (x : ℝ) := (origin j).im+inclineAxis j*(x-(origin j).re)

lemma axis_slope : Tendsto inclineAxis atTop (𝓝 0) := by
  have e := head_fit.im.lim.div head_fit.re.lim (by simp)
  rw [one_im,zero_div] at e;exact e

lemma axis_origin (j : ℕ) (p : 0 < (heading j).re) (r : Bool) :
    axis j (anchor r j).re=(anchor r j).im := by
  simp only [axis,inclineAxis,anchor,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  field_simp;ring

lemma deviations (j : ℕ) (p : 0 < (heading j).re) (i : ℕ) :
    (row j i).z.im-axis j (row j i).z.re=(seat j i).im/(heading j).re := by
  have e := norm_sq_xy (heading j)
  rw [he_unit] at e
  simp only [axis,inclineAxis,row,add_re,add_im,mul_re,mul_im]
  field_simp
  linear_combination -(seat j i).im * e

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section
lemma gap_drift (r : Bool) :
    Tendsto (fun j => (bridgeStep r j).im-inclineAxis (j-1)*(bridgeStep r j).re) atTop
      (𝓝 stepBase.im) := by
  have e := (step_fit r).im.lim.sub ((axis_slope.comp prev_top).mul (step_fit r).re.lim)
  rw [zero_mul,sub_zero] at e;exact e

lemma gap_height : 4.69 < stepBase.im ∧ stepBase.im < 4.71 := by
  have y : stepBase.im = Ystar+(fan-1)*baseline.A.y := by
    unfold stepBase limitingTen contactV limitingB upV Ystar changeY
    simp only [add_im,sub_im,mul_im,ofReal_im,ofReal_re,point]
    ring
  obtain ⟨_,_,_,_,a,b,_⟩ := joint_bounds
  obtain ⟨_,_,u,v,_⟩ := base_bounds
  rw [y]
  constructor <;> nlinarith only [fan_bounds.1,fan_bounds.2,a,b,u,v]

lemma end_gap (r : Bool) : ∀ᶠ j in atTop,
    4.69*size r j < axis j (anchor r j).re-axis (j-1) (anchor r j).re ∧
    axis j (anchor r j).re-axis (j-1) (anchor r j).re < 4.71*size r j := by
  have e := head_fit.re.lim.eventually (lt_mem_nhds (by simp : (0:ℝ)<(1:ℂ).re))
  filter_upwards [anchor_step r,size_pos r,(gap_drift r).eventually
    (Ioo_mem_nhds gap_height.1 gap_height.2),e,prev_top.eventually e] with j hj hp hd p q
  have a := congrArg Complex.re hj
  have b := congrArg Complex.im hj
  simp only [displacement,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
    zero_mul,sub_zero,add_zero] at a b
  have g : axis j (anchor r j).re-axis (j-1) (anchor r j).re=
      ((bridgeStep r j).im-inclineAxis (j-1)*(bridgeStep r j).re)*size r j := by
    rw [axis_origin j p]
    have t := axis_origin (j-1) q r
    unfold axis at t ⊢
    linear_combination b - inclineAxis (j-1)*a - t
  rw [g]
  exact ⟨mul_lt_mul_of_pos_right hd.1 hp,mul_lt_mul_of_pos_right hd.2 hp⟩

lemma gap_scales : ∀ᶠ j in atTop,
    0.89*thin j < size true j ∧ size true j < 0.91*thin j ∧
    thin (j-1) < 1.12*thin j ∧ 0<thin j := by
  have t : 0.89 < 1/fan ∧ 1/fan < 0.91 := by
    rw [lt_div_iff₀ fan_pos,div_lt_iff₀ fan_pos]
    constructor <;> linarith [fan_bounds.1,fan_bounds.2]
  have q : Tendsto (quotient false) atTop (𝓝 fan) := (quotient_fit false).lim
  filter_upwards [ratio_sizes,size_law false,size_pos false,
    side_ratio'.lim.eventually (Ioo_mem_nhds t.1 t.2),
    q.eventually (gt_mem_nhds (by linarith [fan_bounds.2] : fan < 1.12))]
    with j h k p a b
  rw [thin,thin,←h.1,←k,mul_comm (size false j) (mix j),mul_comm (size false j) (quotient false j)]
  exact ⟨mul_lt_mul_of_pos_right a.1 p,mul_lt_mul_of_pos_right a.2 p,
    mul_lt_mul_of_pos_right b p,p⟩

lemma gap_zone : ∀ᶠ j in atTop, ∀ x, zone x →
    4.1*thin j < axis j x-axis (j-1) x := by
  have l := (anchor_fit false).re.lim
  have b := (anchor_fit true).re.lim
  change Tendsto (fun j => (anchor false j).re) atTop (𝓝 0) at l
  change Tendsto (fun j => (anchor true j).re) atTop (𝓝 len) at b
  have ll := len_pos
  filter_upwards [end_gap false,end_gap true,gap_scales,
    l.eventually (Ioo_mem_nhds (by linarith : -len/1000 < 0) (by linarith : 0<len/1000)),
    b.eventually (Ioo_mem_nhds (by linarith : 0.999*len<len) (by linarith : len<1.001*len))]
    with j g h w a c
  intro x hx
  let u := (anchor false j).re
  let v := (anchor true j).re
  let t := (x-u)/(v-u)
  have p : 0 < v-u := by unfold v u;linarith only [ll,c.1,a.2]
  have lo : -0.02 < t := by
    rw [show t=(x-u)/(v-u) from rfl,lt_div_iff₀ p]
    unfold u v;linarith only [ll,hx.1,a.2,c.1]
  have hi : t<1.02 := by
    rw [show t=(x-u)/(v-u) from rfl,div_lt_iff₀ p]
    unfold u v;linarith only [ll,hx.2,a.2,c.1]
  let F (z : ℝ) := axis j z-axis (j-1) z
  have eq : F x=F u-t*(F u-F v) := by
    have tt : t*(v-u)=x-u := div_mul_cancel₀ _ p.ne'
    unfold F axis
    linear_combination (inclineAxis (j-1)-inclineAxis j)*tt
  have gu : 4.69*thin j < F u ∧ F u < 4.71*thin j := g
  have gv : 4.69*size true j < F v ∧ F v < 4.71*size true j := h
  obtain ⟨s,m,_,z⟩ := w
  have inc : 0 < F u-F v := by linarith [gu.1,gv.2]
  change _ < F x
  rw [eq];linarith only [mul_lt_mul_of_pos_right hi inc,gu.2,gv.1,s,z]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def Within (j : ℕ) (D : Disk) (c : ℝ) :=
  |D.z.im-axis j D.z.re|+1.01*D.r ≤ c*thin j

lemma within_lemma {j k : ℕ} {x y : ℝ} (p : 0.999 < (heading j).re)
    (h : |(seat j k).im|+diskSize j k < x*thin j) (_v : 0 ≤ diskSize j k)
    (w : 1.01*x ≤ y) (t : 0 < thin j) : Within j (row j k) y := by
  have a : 0 < (heading j).re := by linarith
  have e : |(seat j k).im/(heading j).re| ≤ 1.01*|(seat j k).im| := by
    rw [abs_div,abs_of_pos a,div_le_iff₀ a]
    nlinarith only [mul_le_mul_of_nonneg_left p.le (abs_nonneg (seat j k).im),
      abs_nonneg (seat j k).im]
  rw [Within,deviations j a]
  change _+1.01*diskSize j k ≤ _
  linarith only [e,h,mul_le_mul_of_nonneg_right w t.le]

def Controlled (j : ℕ) :=
  (∀ k, k ≤ count j → zone (row j k).z.re ∧ Within j (row j k) 3.1) ∧
  (∀ k, 3 ≤ k → k+3 ≤ count j → Within j (row j k) 1.90) ∧
  |inclineAxis j|≤0.01

lemma controlled : ∀ᶠ j in atTop, Controlled j := by
  have u := head_fit.re.lim.eventually (lt_mem_nhds (by norm_num : 0.999<(1:ℂ).re))
  filter_upwards [regular,row_region one_pos,u,
    axis_slope.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)|<0.01))]
    with j h a p d
  refine ⟨fun k hk => ⟨(a k hk).1,?_⟩,fun k l v => ?_,d⟩
  · exact within_lemma p (h.slab hk).2.1 (h.slab hk).1.le (by norm_num) h.1.thin_pos
  · exact within_lemma p (h.slim l v) (h.slab (by omega : k ≤ count j)).1.le
      (by norm_num) h.1.thin_pos

lemma off_axis {i j : ℕ} {D E : Disk} {a b : ℝ} (p : |inclineAxis i| ≤ 0.01)
    (u : Within j D a) (v : Within i E b)
    (h : a*thin j+b*thin i ≤ axis j D.z.re-axis i D.z.re) : D.Apart E := by
  by_contra hv
  have e : ‖D.z-E.z‖ < D.r+E.r := by simpa [Disk.Apart,dist_eq_norm] using hv
  have x : |D.z.re-E.z.re| < D.r+E.r := (abs_re_le_norm _).trans_lt e
  have y : D.z.im-E.z.im < D.r+E.r := (im_le_norm _).trans_lt e
  have z := (neg_le_abs (inclineAxis i*(D.z.re-E.z.re))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right p (abs_nonneg _)))
  have t : axis i D.z.re-axis i E.z.re=inclineAxis i*(D.z.re-E.z.re) := by unfold axis;ring
  unfold Within at u v
  linarith only [h,u,v,x,y,z,t,neg_le_abs (D.z.im-axis j D.z.re),
    le_abs_self (E.z.im-axis i E.z.re)]

lemma ordinary_apart :
    ∀ᶠ j in atTop, ∀ k l, 3 ≤ k → k+3 ≤ count j → 3 ≤ l → l+3 ≤ count (j-1) →
    (row j k).Apart (row (j-1) l) := by
  filter_upwards [gap_zone,controlled,prev_top.eventually controlled,gap_scales] with j h u v w
  intro k l a b c d
  have q := h _ (u.1 k (by omega)).1
  exact off_axis v.2.2 (u.2.1 _ a b) (v.2.1 _ c d)
    (by linarith only [q,w.2.2.1,w.2.2.2])

lemma two_gaps :
    ∀ᶠ N in atTop, ∀ i j, N ≤ i → i+2 ≤ j → ∀ x, zone x →
    3.1*thin j+3.1*thin i ≤ axis j x-axis i x := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (gap_zone.and gap_scales)
  filter_upwards [eventually_ge_atTop K] with N hn
  intro i j hi ij x hx
  have g (k : ℕ) (hk : i≤k) : 4.1*thin (k+1) < axis (k+1) x-axis k x :=
    (hK (k+1) (by omega)).1 x hx
  have m : axis (i+1) x ≤ axis (j-1) x := by
    refine tail_le (f:=fun k => axis k x) (by omega : i+1 ≤ j-1) ?_
    intro k p _
    linarith only [g k (by omega),(hK (k+1) (by omega)).2.2.2.2]
  have a := g i le_rfl
  have z := (hK j (by omega)).1 x hx
  have t : thin i < 1.12*thin (i+1) := (hK (i+1) (by omega)).2.2.2.1
  linarith only [m,a,z,t,(hK (i+1) (by omega)).2.2.2.2,(hK j (by omega)).2.2.2.2]

lemma nonconsecutive :
    ∀ᶠ N in atTop, ∀ i j k l, N ≤ i → i+2 ≤ j → k ≤ count j → l ≤ count i →
    (row j k).Apart (row i l) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 controlled
  filter_upwards [two_gaps,eventually_ge_atTop K] with N h hn
  intro i j k l hi ij u v
  have a := hK i (by omega)
  have b := (hK j (by omega)).1 k u
  exact off_axis a.2.2 b.2 (a.1 l v).2 (h _ _ hi ij _ b.1)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate
noncomputable section

lemma pitch_base : 9.55 < stepBase.re ∧ stepBase.re < 9.60 := by
  have h : stepBase.re=Xstar+(fan-1)*baseline.A.x := by
    unfold stepBase limitingTen contactV limitingB upV Xstar changeX
    simp only [add_re,sub_re,mul_re,ofReal_im,ofReal_re,point]; ring
  obtain ⟨_,_,a,b,_⟩ := joint_bounds
  obtain ⟨u,v,_⟩ := base_bounds
  rw [h]
  constructor <;> nlinarith only [a,b,u,v,fan_bounds.1,fan_bounds.2]

def moved (r : Bool) (j : ℕ) (P : Bead ℝ) : Bead ℝ :=
  let z := conj (orbit r (j-1))*(flipX r (bridgeStep r j)+orbit r j*point P)
  ⟨z.re/quotient r j,z.im/quotient r j,P.r/quotient r j⟩

def shifted (P : Bead ℝ) : Bead ℝ :=
  ⟨(stepBase.re+P.x)/fan,(stepBase.im+P.y)/fan,P.r/fan⟩

lemma moved_lim {r : Bool} {f : ℕ → Bead ℝ} {P : Bead ℝ} (h : Tracks f P) :
    Tracks (fun j => moved r j (f j)) (shifted P) := by
  have t := (orbit_fit r).prev.cstar.lim.mul
    (((step_fit r).flip r).lim.add ((orbit_fit r).lim.mul h.center))
  rw [flip_twice,one_mul,one_mul] at t
  have q : Tendsto (quotient r) atTop (𝓝 fan) := (quotient_fit r).lim
  exact ⟨(continuous_re.continuousAt.tendsto.comp t).div q fan_pos.ne',
    (continuous_im.continuousAt.tendsto.comp t).div q fan_pos.ne',
    h.2.2.div q fan_pos.ne'⟩

lemma previous_units (r : Bool) : ∀ᶠ j in atTop,
    0<quotient r j ∧ 0<size r (j-1) ∧ size r (j-1) / quotient r j=size r j := by
  filter_upwards [size_law r,prev_top.eventually (size_pos r),
    (quotient_fit r).lim.eventually (lt_mem_nhds fan_pos)] with j hj hp hv
  exact ⟨hv,hp,by rw [←hj,mul_div_cancel_right₀ _ (ne_of_gt hv)]⟩

lemma back_disk (r : Bool) : ∀ᶠ j in atTop, ∀ P,
    placed r j P=placed r (j-1) (moved r j P) := by
  filter_upwards [anchor_step r,previous_units r] with j e w
  intro P
  have u : point (moved r j P)=
      (↑(1/quotient r j:ℝ):ℂ)*
      (conj (orbit r (j-1))*(flipX r (bridgeStep r j)+orbit r j*point P)) := by
    apply Complex.ext <;> simp only [point,moved,mul_re,mul_im,ofReal_re,ofReal_im] <;> ring
  have eq : loc r j P=loc r (j-1) (moved r j P) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse (flipX r) (flipX r)
      from flip_twice r)
    have b := eq_add_of_sub_eq e
    unfold loc;rw [b,displacement,flip_add,flip_add,flip_add,flip_real,flip_real,flip_real,
      flip_transport,flip_transport,u]
    have s : (size r (j-1):ℂ)*((1/quotient r j:ℝ):ℂ)=(size r j:ℂ) := by
      rw [←ofReal_mul,mul_one_div,w.2.2]
    rw [show ∀ x y z w : ℂ, x*(y*(z*w))=x*z*(y*w) by intros;ring,s,←mul_assoc (orbit r (j-1)),
      unit_cancel' (orbit_norm r (j-1))]
    ring
  have b : ballR r j P=ballR r (j-1) (moved r j P) := by
    change size r j*P.r=size r (j-1)*(P.r/quotient r j)
    rw [←mul_div_assoc,mul_comm (size r (j-1)) P.r,mul_div_assoc,w.2.2,mul_comm]
  rw [placed,placed,eq,b]

lemma apart_local {r : Bool} {j : ℕ} {P Q : Bead ℝ} (p : 0 < size r j)
    (h : (Disk.mk (point P) P.r).Apart (Disk.mk (point Q) Q.r)) :
    (placed r j P).Apart (placed r j Q) := by
  rw [Disk.Apart,dist_eq_norm,pair_formula,norm_mul,transport_norm,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  change size r j*P.r+size r j*Q.r ≤ _
  rw [←mul_add,←dist_eq_norm];exact mul_le_mul_of_nonneg_left h p.le

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def upperTips (r : Bool) (j : ℕ) :=
  (4.9 < (moved r j (actual r j).A).y ∧ (moved r j (actual r j).A).r < 1.37) ∧
  (9.07 < (moved r j (actual r j).B).x ∧ (moved r j (actual r j).B).x < 9.2 ∧
    3.04 < (moved r j (actual r j).B).y ∧ (moved r j (actual r j).B).r < 1.37) ∧
  (4.9 < (moved r j (actual r j).C).y ∧ (moved r j (actual r j).C).r < 1.37)

lemma upper_tips (r : Bool) : ∀ᶠ j in atTop, upperTips r j := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,l,m⟩ := base_bounds
  have v := rr_bounds.2.1
  have p := fan_pos
  obtain ⟨x,X⟩ := pitch_base
  obtain ⟨y,Y⟩ := gap_height
  obtain ⟨t,u⟩ := fan_bounds
  have a₀ : 4.9 < (shifted baseline.A).y := by
    change 4.9 < (stepBase.im+baseline.A.y)/fan
    rw [lt_div_iff₀ p];linarith only [c,u,y]
  have a₁ : (shifted baseline.A).r < 1.37 := by
    change baseline.A.r/fan < 1.37
    rw [div_lt_iff₀ p];linarith only [t,v]
  have b₀ : 9.07 < (shifted baseline.B).x := by
    change 9.07 < (stepBase.re+baseline.B.x)/fan
    rw [lt_div_iff₀ p];linarith only [e,x,u]
  have b₁ : (shifted baseline.B).x < 9.2 := by
    change (stepBase.re+baseline.B.x)/fan < 9.2
    rw [div_lt_iff₀ p];linarith only [f,X,t]
  have b₂ : 3.04 < (shifted baseline.B).y := by
    change 3.04 < (stepBase.im+baseline.B.y)/fan
    rw [lt_div_iff₀ p];linarith only [g,u,y]
  have c₀ : 4.9 < (shifted baseline.C).y := by
    change 4.9 < (stepBase.im+baseline.C.y)/fan
    rw [lt_div_iff₀ p];linarith only [l,u,y]
  have c₁ : (shifted baseline.C).r < 1.37 := by
    change fan/fan < 1.37; rw [div_self p.ne'];norm_num
  have A := moved_lim (r:=r) (raw_lim r 0)
  have B := moved_lim (r:=r) (raw_lim r 1)
  have C := moved_lim (r:=r) (raw_lim r 2)
  filter_upwards [A.2.1.eventually (lt_mem_nhds a₀),A.2.2.eventually (gt_mem_nhds a₁),
    B.1.eventually (Ioo_mem_nhds b₀ b₁),B.2.1.eventually (lt_mem_nhds b₂),
    B.2.2.eventually (gt_mem_nhds a₁),C.2.1.eventually (lt_mem_nhds c₀),
    C.2.2.eventually (gt_mem_nhds c₁)] with j aj ak bj bk bl cj ck
  exact ⟨⟨aj,ak⟩,⟨bj.1,bj.2,bk,bl⟩,cj,ck⟩

lemma lower_rest (r : Bool) :
    ∀ᶠ j in atTop, (sample r j 8).x < 8.005 ∧ 11.99 < (sample r j 12).x ∧
    ∀ i, i ≤ 8 → (sample r j i).r < 1.005 ∧ (sample r j i).y < 0.87 := by
  have a := (sample_fit r 8).1.lim.eventually (gt_mem_nhds (by norm_num : (↑(8:ℕ):ℝ)<8.005))
  have b := (sample_fit r 12).1.lim.eventually (lt_mem_nhds (by norm_num : 11.99<(↑(12:ℕ):ℝ)))
  refine a.and (b.and ?_)
  have h (i : Fin 9) : ∀ᶠ j in atTop,
      (sample r j i.val).r < 1.005 ∧ (sample r j i.val).y < 0.87 := by
    have v := (sample_fit r i.val).2
    have u : alt i.val unitH < 0.87 := by
      unfold alt; split <;> linarith [lbound.1,lbound.2]
    exact (v.2.lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<1.005))).and
      (v.1.lim.eventually (gt_mem_nhds u))
  filter_upwards [eventually_all.mpr h] with j hj
  exact fun i hi => hj ⟨i,by omega⟩

lemma edge_clear {P Q : Bead ℝ}
    (a : 9.07 < P.x) (b : 3.04 < P.y) (c : P.r < 1.37)
    (x : Q.x < 8.005) (y : Q.y < 0.87) (z : Q.r < 1.005) :
    (Disk.mk (point P) P.r).Apart (Disk.mk (point Q) Q.r) := by
  apply le_trans (show P.r+Q.r ≤ 2.375 by linarith)
  apply le_of_sq_le_sq _ dist_nonneg
  change (2.375:ℝ)^2 ≤ dist (point P) (point Q)^2
  rw [dist_eq_norm,norm_sq_xy,Complex.sub_re,Complex.sub_im]
  have X := sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1.065)
    (by linarith : 0≤P.x-Q.x) |>.mpr (by linarith)
  have Y := sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2.17)
    (by linarith : 0≤P.y-Q.y) |>.mpr (by linarith)
  change _ ≤ (P.x-Q.x)^2+(P.y-Q.y)^2
  linarith only [X,Y]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex
lemma tip_vs_middle (r : Bool) : ∀ᶠ j in atTop, ∀ i k, i<3 → 3 ≤ k → k+3 ≤ count (j-1) →
    (pel r j i).Apart (pel r (j-1) k) := by
  filter_upwards [upper_tips r,prev_top.eventually (lower_rest r),
    prev_top.eventually regular,contact_eq r,back_disk r] with j hj g t e w
  intro i k u v s
  have a := t.1
  have b := a.long
  have l : k ≤ count (j-1) := by omega
  have h := sample_bound a t.2.1 r l
  have f := (inner_raw r (j-1) v).1
  by_cases x : i=1 ∧ k=10
  · rcases x with ⟨rfl,rfl⟩
    unfold pel;rw [f]
    exact e.ge
  unfold pel
  rw [w,f]
  apply apart_local (a.spos r)
  have Q : (sample r (j-1) k).y+(sample r (j-1) k).r ≤ 2.10 := by
    linarith only [(abs_le.mp h.2.2).2,h.2.1]
  interval_cases i
  · rw [show raw r j 0=(actual r j).A by rfl]
    apply Disk.Apart.symm
    apply Disk.apart_y
    simp only [point]
    linarith only [hj.1.1,hj.1.2,Q]
  · rw [show raw r j 1=(actual r j).B by rfl]
    obtain ⟨p,q,y,z⟩ := hj.2.1
    by_cases m : k≤8
    · exact edge_clear p y z ((sample_inc a r m (by omega)).trans_lt g.1)
        (g.2.2 k m).2 (g.2.2 k m).1
    by_cases n : 12 ≤ k
    · apply Disk.apart_x
      have hh := g.2.1.trans_le (sample_inc a r n l)
      simp only [point]
      linarith only [hh,q,z,h.2.1]
    have o : ¬Even k := by rw [Nat.even_iff];omega
    obtain ⟨_,_,_,pos,_⟩ := rail _ (a.1.trans (mark_range a r l).1)
    have sy : (sample r (j-1) k).y < 0 := by
      rw [sample,alt,if_neg o]; exact neg_lt_zero.mpr (mul_pos (a.positive _) pos)
    apply Disk.Apart.symm
    apply Disk.apart_y
    simp only [point]
    linarith only [sy,y,z,h.2.1]
  · rw [show raw r j 2=(actual r j).C by rfl]
    apply Disk.Apart.symm
    apply Disk.apart_y
    simp only [point]
    linarith only [hj.2.2.1,hj.2.2.2,Q]

lemma small_old {j : ℕ} (h : Regular j) (r : Bool)
    (q : 0.999 < (orbit r j).re ∧ (orbit r j).re < 1.001 ∧
    -0.001 < (orbit r j).im ∧ (orbit r j).im < 0.001)
    {i : ℕ} (v : i<3) :
    (flipX r (pel r j i).z).re + (pel r j i).r ≤ (flipX r (anchor r j)).re+4*size r j := by
  have a : |(raw r j i).x| < 2 := by
    obtain ⟨s,t,u⟩ := (h.2.2 r).1
    interval_cases i
    · change |(actual r j).A.x| < 2;exact abs_lt.mpr ⟨by linarith [s.1],by linarith [s.2.1]⟩
    · change |(actual r j).B.x| < 2;exact abs_lt.mpr ⟨by linarith [t.1],by linarith [t.2.1]⟩
    · change |(actual r j).C.x| < 2;exact abs_lt.mpr ⟨by linarith [u.1],by linarith [u.2.1]⟩
  have l := h.1.long
  obtain ⟨p,b,c,_⟩ := h.small r (by omega : i ≤ count j)
  obtain ⟨f,g,w,z⟩ := q
  have t : (orbit r j*point (raw r j i)).re + (raw r j i).r < 4 := by
    have y := abs_lt.mp (show |(raw r j i).y| < 3 by linarith)
    have x := abs_lt.mp a
    rw [mul_re,point];dsimp
    nlinarith only [f,g,w,z,y.1,y.2,x.1,x.2,b]
  change (flipX r (loc r j _)).re+ballR r j _ ≤ _
  rw [loc,flip_add,flip_real,flip_transport,add_re,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero,ballR]
  linarith only [mul_lt_mul_of_pos_left t (h.1.spos r)]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma first_edge {j : ℕ} (g : Regular j) (r : Bool) :
    (flipX r (anchor r j)).re-4*size r j ≤ topLine r j 0 := by
  have t := (g.2.2 r).1.1
  have h : |(actual r j).A.x| < 0.68 := abs_lt.mpr ⟨by linarith [t.1],by linarith [t.2.1]⟩
  have v : |(actual r j).A.y| < 1.47 :=
    abs_lt.mpr ⟨by linarith [t.2.2.1],by linarith [t.2.2.2.1]⟩
  have l : -(orbit r j*point (actual r j).A).re+(actual r j).A.r ≤ 4 := by
    have p := (neg_le_abs _).trans (abs_re_le_norm (orbit r j*point (actual r j).A))
    rw [norm_mul,orbit_norm,one_mul] at p
    have q := point_size (point (actual r j).A)
    rw [point] at q;dsimp only at q
    change ‖point (actual r j).A‖ ≤ _ at q
    linarith only [p,q,t.2.2.2.2.2,v,h]
  have w : width (0:ℝ)=1 := by change √(1+0*0:ℝ)=1; norm_num
  rw [topLine,cost_eq,crown,crownR,loc,flip_add,flip_real,flip_transport,add_re,mul_re,
    ofReal_re,ofReal_im,w,ballR]
  linarith only [mul_le_mul_of_nonneg_left l (g.1.spos r).le]

lemma apart_across {r : Bool} {D E : Disk}
    (e : (flipX r D.z).re+D.r ≤ (flipX r E.z).re-E.r) : D.Apart E := by
  rw [Disk.Apart,dist_comm,dist_eq_norm,←norm_flip r,flip_sub]
  refine le_trans ?_ (re_le_norm _)
  rw [sub_re];linarith

lemma prior_tip (r : Bool) : ∀ᶠ j in atTop, ∀ i k, i<3 → k ≤ count j →
    (row j k).Apart (pel r (j-1) i) := by
  have u : Tendsto (fun j => (flipX r (bridgeStep r j)).re) atTop (𝓝 stepBase.re) := by
    have a := ((step_fit r).flip r).re.lim
    rw [flip_twice] at a; exact a
  have b : Tendsto (quotient r) atTop (𝓝 fan) := (quotient_fit r).lim
  filter_upwards [regular,prev_top.eventually regular,prev_top.eventually (orbit_close r),
    row_min r,anchor_step r,size_law r,u.eventually (lt_mem_nhds pitch_base.1),
    b.eventually (gt_mem_nhds (by linarith [fan_bounds.2] : fan<1.12))]
    with j g t q m a w z hp
  intro i k hi v
  have f := (first_edge g r).trans (m k v 0 (by norm_num) (by norm_num))
  rw [projection_eq,projected,zero_mul,sub_zero,show width (0:ℝ)=1 by
    change √(1+0*0:ℝ)=1; norm_num,one_mul] at f
  have e := congrArg (fun c => (flipX r c).re) a
  rw [displacement,flip_sub,sub_re,flip_real,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at e
  apply Disk.Apart.symm
  apply apart_across (r:=r)
  apply (small_old t r q hi).trans
  apply le_trans _ f
  have l := mul_lt_mul_of_pos_left hp (g.1.spos r)
  rw [w] at l
  linarith only [e,l,mul_lt_mul_of_pos_left z (g.1.spos r),g.1.spos r]

lemma middle_idx {j k : ℕ} (g : Good j) (r : Bool) (a : 3 ≤ k) (b : k+3 ≤ count j) :
    ∃ i, 3 ≤ i ∧ i+3 ≤ count j ∧ row j k=pel r j i := by
  cases r
  · exact ⟨k,a,b,row_view g false b⟩
  · refine ⟨count j-k,by omega,by omega,?_⟩
    simpa only [idx,if_true,Nat.sub_sub_self (by omega : k ≤ count j)] using
      (row_view (i:=count j-k) g true (by omega))

lemma classify {j k : ℕ} (g : Good j) (v : k ≤ count j) :
    (3 ≤ k ∧ k+3 ≤ count j) ∨ (∃ r i, i<3 ∧ row j k=pel r j i) := by
  have := g.long
  by_cases p : k<3
  · exact Or.inr ⟨false,k,p,row_view (i:=k) g false (by omega)⟩
  by_cases q : k+3 ≤ count j
  · exact Or.inl ⟨by omega,q⟩
  refine Or.inr ⟨true,count j-k,by omega,?_⟩
  simpa only [idx,if_true,Nat.sub_sub_self v] using
    (row_view (i:=count j-k) g true (by omega))

lemma next_clear : ∀ᶠ j in atTop, ∀ k l, k ≤ count j → l ≤ count (j-1) →
    (row j k).Apart (row (j-1) l) := by
  filter_upwards [good,prev_top.eventually good,ordinary_apart,eventually_all.mpr prior_tip,
    eventually_all.mpr tip_vs_middle] with j g v h p q
  intro k l u w
  rcases classify v w with ⟨a,b⟩ | ⟨r,i,d,e⟩
  · rcases classify g u with ⟨c,d⟩ | ⟨r,i,d,e⟩
    · exact h k l c d a b
    · obtain ⟨m,y,z,t⟩ := middle_idx v r a b
      rw [e,t]
      exact q r i m d y z
  · rw [e];exact p r i k d u

lemma stack_apart : ∀ᶠ N in atTop, ∀ i j k l, N ≤ i → i<j →
    k ≤ count j → l ≤ count i → (row j k).Apart (row i l) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 next_clear
  filter_upwards [eventually_ge_atTop K,nonconsecutive] with N a b
  intro i j k l u v x y
  rcases (show i+1=j ∨ i+2≤j by omega) with rfl|w
  · exact hK (i+1) (by omega) k l x y
  · exact b _ _ _ _ u w x y

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def tang (P Q : Bead ℝ) := dist (point P) (point Q)=P.r+Q.r
lemma tang.symm {P Q : Bead ℝ} (h : tang P Q) : tang Q P := by
  rw [tang,dist_comm,add_comm];exact h

lemma tang.place {P Q : Bead ℝ} {r : Bool} {j : ℕ} (h : tang P Q) (p : 0<size r j) :
    (placed r j P).Touch (placed r j Q) := by
  rw [Disk.Touch,dist_eq_norm,pair_formula,norm_mul,transport_norm,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p,←dist_eq_norm,h]
  change _=size r j*P.r+size r j*Q.r
  ring

lemma attach_calc {u v w a b : ℝ} (p : 0<u) (q : 0<v) (r : 0<w)
    (ha : a=projCoef u v w) (hb : b=turnCoef u v w ∨ b= -turnCoef u v w) :
    (a^2+b^2)*(v+w)^2=(u+v)^2 ∧ ((a-1)^2+b^2)*(v+w)^2=(u+w)^2 := by
  have g : b^2=4*(u*v*w*(u+v+w))/((v+w)*(v+w))^2 := by
    have t : b^2=(turnCoef u v w)^2 := by rcases hb with h|h <;> rw [h]; ring
    rw [t,turnCoef,div_pow,mul_pow]
    change 2^2*√(u*v*w*(u+v+w))^2/_=_
    rw [Real.sq_sqrt (by positivity)];ring
  rw [g,ha,projCoef]
  constructor <;> field_simp <;> ring

lemma attach_tang {u : ℝ} {P Q : Bead ℝ} (t : Bool) (p : 0<u)
    (q : 0<P.r) (r : 0<Q.r) (d : tang P Q) :
    tang (attach t u P Q) P ∧ tang (attach t u P Q) Q := by
  let a := projCoef u P.r Q.r
  let b := if t then turnCoef u P.r Q.r else -turnCoef u P.r Q.r
  obtain ⟨x,y⟩ := attach_calc (a:=a) (b:=b) p q r rfl (by unfold b;split <;> simp)
  have e := congrArg (fun z : ℝ => z^2) d
  change dist (point P) (point Q)^2=(P.r+Q.r)^2 at e
  rw [dist_eq_norm,norm_sq_xy,sub_re,sub_im,point,point] at e
  dsimp only at e
  let L := attach t u P Q
  have lx : L.x=P.x+a*(Q.x-P.x)-b*(Q.y-P.y) := rfl
  have ly : L.y=P.y+a*(Q.y-P.y)+b*(Q.x-P.x) := rfl
  change tang L P ∧ tang L Q
  constructor
  · rw [tang,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (add_pos p q).le).mp
    rw [norm_sq_xy,sub_re,sub_im,point,point]
    change (L.x-P.x)^2+(L.y-P.y)^2=(u+P.r)^2
    rw [lx,ly]
    linear_combination (a^2+b^2)*e+x
  · rw [tang,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (add_pos p r).le).mp
    rw [norm_sq_xy,sub_re,sub_im,point,point]
    change (L.x-Q.x)^2+(L.y-Q.y)^2=(u+Q.r)^2
    rw [lx,ly]
    linear_combination ((a-1)^2+b^2)*e+y

lemma alt_sq1 (i : ℕ) (x y : ℝ) : (alt (i+1) y-alt i x)^2=(x+y)^2 := by
  simp only [alt,Nat.even_add_one]
  by_cases h : Even i <;> simp [h] <;> ring
lemma alt_sq2 (i : ℕ) (x y : ℝ) : (alt (i+2) y-alt i x)^2=(x-y)^2 := by
  have h : Even (i+2) ↔ Even i := by rw [Nat.even_iff,Nat.even_iff];omega
  simp only [alt,h]; split <;> ring

lemma mark_small {j i : ℕ} (g : Good j) (r : Bool) (u : i ≤ count j) :
    8 ≤ mark r j i := g.1.trans (mark_range g r u).1

lemma sample_touch {j i d : ℕ} (g : Good j) (r : Bool)
    (u : i+d ≤ count j) (hd : d=1 ∨ d=2) :
    tang (sample r j i) (sample r j (i+d)) := by
  have v : i ≤ count j := by omega
  have A := g.positive r
  have p := mark_small g r v
  have q := mark_small g r u
  have B : 0<(mark r j i:ℝ) := by exact_mod_cast (show 0 < mark r j i by omega)
  have C : 0<(mark r j (i+d):ℝ) := by exact_mod_cast (show 0 < mark r j (i+d) by omega)
  have l (z w : ℝ) : (mirror r z-mirror r w)^2=(z-w)^2 := by cases r <;> simp [mirror]; ring
  rw [tang,dist_comm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (add_pos (div_pos A B) (div_pos A C)).le).mp
  rw [norm_sq_xy,sub_re,sub_im,point,point]
  simp only [sample,l]
  have a : (mark r j (i+d)=mark r j i+d) ∨ (mark r j i=mark r j (i+d)+d) := by
    cases r
    · left; simp [mark,Nat.add_assoc]
    · right
      unfold count at u
      simp only [mark,side,if_true]; omega
  have x := (rail _ p).2.2.2.2.2.2
  have y := (rail _ q).2.2.2.2.2.2
  rcases hd with rfl|rfl
  · rw [alt_sq1]
    rcases a with e|e
    · rw [e];push_cast
      linear_combination (side r j:ℝ)^2*x.1
    · rw [e];push_cast
      linear_combination (side r j:ℝ)^2*y.1
  · rw [alt_sq2]
    rcases a with e|e
    · rw [e];push_cast
      linear_combination (side r j:ℝ)^2*x.2.1
    · rw [e];push_cast
      linear_combination (side r j:ℝ)^2*y.2.1

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex

lemma Regular.bars {j i d : ℕ} (h : Regular j) (r : Bool)
    (k : i+d+3 ≤ count j) (u : d=1 ∨ d=2) :
    tang (raw r j i) (raw r j (i+d)) := by
  have q := h.1.long
  have p (a : ℕ) (t : a ≤ 4) : 0 < (raw r j a).r :=
    (h.small r (by omega : a ≤ count j)).1
  have g : tang (raw r j 3) (raw r j 4) :=
    sample_touch (i:=3) (d:=1) h.1 r (by omega) (Or.inl rfl)
  have c : tang (raw r j 2) (raw r j 3) ∧ tang (raw r j 2) (raw r j 4) :=
    attach_tang true (p 2 (by omega)) (p 3 (by omega)) (p 4 (by omega)) g
  have b : tang (raw r j 1) (raw r j 2) ∧ tang (raw r j 1) (raw r j 3) :=
    attach_tang false (p 1 (by omega)) (p 2 (by omega)) (p 3 (by omega)) c.1
  have a : tang (raw r j 0) (raw r j 1) ∧ tang (raw r j 0) (raw r j 2) :=
    attach_tang true (p 0 (by omega)) (p 1 (by omega)) (p 2 (by omega)) b.1
  by_cases l : 3 ≤ i
  · rw [(inner_raw r j l).1,(inner_raw r j (by omega : 3 ≤ i+d)).1]
    exact sample_touch h.1 r (by omega) u
  interval_cases i <;> rcases u with rfl|rfl
  · exact a.1
  · exact a.2
  · exact b.1
  · exact b.2
  · exact c.1
  · exact c.2

lemma Regular.bar {j i d : ℕ} (h : Regular j) (k : i+d ≤ count j) (u : d=1 ∨ d=2) :
    (row j i).Touch (row j (i+d)) := by
  have g := h.1.long
  by_cases p : i+d+3 ≤ count j
  · have t := ((h.bars false p u).place (h.1.spos false))
    rw [←show idx false j i=i by rfl,←show idx false j (i+d)=idx false j i+d by rfl,
      row_view h.1 false (by omega : i+3 ≤ count j),row_view h.1 false p]
    exact t
  let a := count j-(i+d)
  have s : a+d+3 ≤ count j := by unfold a;omega
  have f : idx true j a=i+d := Nat.sub_sub_self k
  have e : idx true j (a+d)=i := by change count j-(a+d)=i;unfold a; omega
  have t : (row j (idx true j a)).Touch (row j (idx true j (a+d))) := by
    rw [row_view h.1 true (by omega : a+3 ≤ count j),row_view h.1 true s]
    exact (h.bars true s u).place (h.1.spos true)
  rw [e,f] at t
  exact t.symm

lemma Regular.raw_start {j i : ℕ} (h : Regular j) (r : Bool) (p : i<3) :
    (raw r j i).x < (raw r j (i+1)).x := by
  obtain ⟨a,b,c⟩ := (h.2.2 r).1
  interval_cases i
  · change (actual r j).A.x < (actual r j).B.x
    linarith only [a.2.1,b.1]
  · change (actual r j).B.x < (actual r j).C.x
    linarith only [b.2.1,c.1]
  · change (actual r j).C.x < (sample r j 3).x
    linarith only [c.2.1,(h.2.2 r).2]

lemma Regular.increasing {j i : ℕ} (h : Regular j) (p : i < count j) :
    (seat j i).re < (seat j (i+1)).re := by
  have v := h.1.long
  by_cases l : i<3
  · have k := h.raw_start false l
    rw [show i=idx false j i from rfl]
    change (seat j (idx false j i)).re < (seat j (idx false j (i+1))).re
    rw [(h.1.internal_eq false (by omega : i+3 ≤ count j)).1,
      (h.1.internal_eq false (by omega : i+1+3 ≤ count j)).1]
    exact add_lt_add_right (mul_lt_mul_of_pos_left k (h.1.spos false)) _
  by_cases t : i+1+3 ≤ count j
  · rw [(h.normal (by omega : 3 ≤ i) (by omega)).1,(h.normal (by omega : 3 ≤ i+1) t).1]
    exact sub_lt_sub_right (rail_inc (show 8 ≤ nL j+i by have := h.1.1;omega)) _
  let a := count j-(i+1)
  have q : a<3 := by unfold a; omega
  have e : idx true j a=i+1 := by change count j-a=i+1;unfold a;omega
  have f : idx true j (a+1)=i := by change count j-(a+1)=i;unfold a;omega
  have u := (h.1.internal_eq true (by omega : a+3 ≤ count j)).1
  have w := (h.1.internal_eq true (by omega : a+1+3 ≤ count j)).1
  rw [e] at u;rw [f] at w
  rw [u,w]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (neg_lt_neg (h.raw_start true q)) (h.1.spos true)) _

lemma Regular.mono {j i k : ℕ} (h : Regular j) (p : i ≤ k) (q : k ≤ count j) :
    (seat j i).re ≤ (seat j k).re :=
  tail_le (f:=fun n => (seat j n).re) p (fun _ _ hv => (h.increasing (hv.trans_le q)).le)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
open Complex
lemma Regular.bulk {j k : ℕ} (h : Regular j) (v : k ≤ count j) :
    diskSize j k ≤ 1.52*thin j := by
  obtain ⟨r,i,w,rfl⟩ := h.1.views v
  rw [(h.1.internal_eq r w).2.2]
  have p := (h.small r (by omega : i ≤ count j)).2.1
  linarith only [mul_lt_mul_of_pos_left p (h.1.spos r),h.1.smaller r]

lemma Regular.bulk_normal {j k : ℕ} (h : Regular j) (u : 3 ≤ k) (v : k+3 ≤ count j) :
    diskSize j k ≤ thin j := by
  rw [(h.normal u v).2.1]
  exact one_div_le_one_div_of_le (h.1.positive false) (by exact_mod_cast Nat.le_add_right (nL j) k)

lemma row_dist (j i k : ℕ) : dist (row j i).z (row j k).z=dist (seat j i) (seat j k) := by
  simp only [row,dist_eq_norm,add_sub_add_left_eq_sub,←mul_sub,norm_mul,he_unit,one_mul]

lemma across_row {j i k : ℕ} (h : diskSize j i + diskSize j k ≤ (seat j k).re-(seat j i).re) :
    (row j i).Apart (row j k) := by
  rw [Disk.Apart,row_dist,dist_comm,dist_eq_norm]
  exact h.trans (re_le_norm (seat j k-seat j i))

lemma far_tip (r : Bool) : ∀ᶠ j in atTop, ∀ i, i<3 →
    (raw r j i).r+1.8 < (raw r j (i+3)).x-(raw r j i).x := by
  have t (i : ℕ) := (sample_fit r i).1.lim
  filter_upwards [tip_box r,(t 3).eventually (lt_mem_nhds (by norm_num : 2.99<(↑(3:ℕ):ℝ))),
    (t 4).eventually (lt_mem_nhds (by norm_num : 3.99<(↑(4:ℕ):ℝ))),
    (t 5).eventually (lt_mem_nhds (by norm_num : 4.99<(↑(5:ℕ):ℝ)))] with j h a b c
  intro i hi
  interval_cases i
  · change (actual r j).A.r+1.8<(sample r j 3).x-(actual r j).A.x
    linarith only [a,h.1.2.1,h.1.2.2.2.2.2]
  · change (actual r j).B.r+1.8<(sample r j 4).x-(actual r j).B.x
    linarith only [b,h.2.1.2.1,h.2.1.2.2.2.2.2]
  · change (actual r j).C.r+1.8<(sample r j 5).x-(actual r j).C.x
    linarith only [c,h.2.2.2.1,h.2.2.2.2.2.2.2]

lemma far_mid {j i k : ℕ} (h : Regular j) (l : 3 ≤ i) (d : i+3 ≤ k) (u : k+3 ≤ count j)
    (v : 0.89*thin j < size true j) :
    (row j i).Apart (row j k) := by
  have g := h.1.1
  have b (e : ℕ) (he : e≤2) : size true j ≤ railX (nL j+i+e+1)-railX (nL j+i+e) := by
    have a : nL j+i+e+1 ≤ nR j := by unfold count at u;omega
    refine le_trans ?_ (step_min (by omega))
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast a
  have t := h.mono d (by omega)
  rw [(h.normal (by omega : 3 ≤ i+3) (by omega)).1] at t
  have p := h.bulk_normal l (by omega : i+3 ≤ count j)
  have q := h.bulk_normal (by omega : 3≤k) u
  apply across_row
  rw [(h.normal l (by omega : i+3 ≤ count j)).1]
  have f := b 0 (by decide)
  have s := b 1 (by decide)
  have a := b 2 (by decide)
  dsimp only at t ⊢
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at f s a
  linarith only [f,s,a,p,q,t,v,h.1.thin_pos]

lemma far_indices : ∀ᶠ j in atTop, ∀ i k, i+3 ≤ k → k ≤ count j →
    (row j i).Apart (row j k) := by
  filter_upwards [regular,far_tip false,far_tip true,gap_scales] with j h a b c
  intro i k d u
  have g := h.1.long
  by_cases p : i<3
  · have y := (h.1.internal_eq false (by omega : i+3 ≤ count j))
    have z := (h.1.internal_eq false (by omega : i+3+3 ≤ count j))
    simp only [idx,refX,mirror,Bool.false_eq_true,if_false,zero_add] at y z
    apply across_row
    have t := h.mono d u
    rw [y.2.2,y.1]
    rw [z.1] at t
    have ub := h.bulk u
    unfold thin at ub
    linarith only [mul_lt_mul_of_pos_left (a i p) (h.1.spos false),t,ub,h.1.spos false]
  by_cases w : k+3 ≤ count j
  · exact far_mid h (by omega) d w c.1
  let l := count j-k
  have v : l<3 := by unfold l; omega
  have y := h.1.internal_eq true (by omega : l+3 ≤ count j)
  have z := h.1.internal_eq true (by omega : l+3+3 ≤ count j)
  have yy : idx true j l=k := Nat.sub_sub_self u
  rw [yy] at y
  have t := h.mono (show i ≤ idx true j (l+3) by simp [idx,l];omega)
    (show idx true j (l+3) ≤ count j by simp [idx])
  rw [z.1] at t
  apply across_row
  rw [y.2.2,y.1]
  simp only [refX,mirror,if_true] at t ⊢
  linarith only [mul_lt_mul_of_pos_left (b l v) (h.1.spos true),t,h.bulk (by omega : i ≤ count j),
    c.1,c.2.2.2]

lemma row_apart : ∀ᶠ j in atTop, ∀ i k, i ≤ count j → k ≤ count j → i ≠ k →
    (row j i).Apart (row j k) := by
  filter_upwards [regular,far_indices] with j h t
  have e (i k : ℕ) (p : i<k) (u : k ≤ count j) : (row j i).Apart (row j k) := by
    rcases (show i+1=k ∨ i+2=k ∨ i+3 ≤ k by omega) with rfl|rfl|d
    · exact (h.bar u (Or.inl rfl)).apart
    · exact (h.bar u (Or.inr rfl)).apart
    · exact t i k d u
  intro i k u v hn
  rcases hn.lt_or_gt with p|p
  · exact e i k p v
  · exact (e k i p u).symm

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- The sag inequality implies the normalized heights used in the strip
are strictly less than one half, in either reflection. -/
lemma sag_half {a b c p q u v w t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b)
    (hs : (b-c)*p < (a-b)*q)
    (hor : (u=a ∧ v= -b ∧ w=c) ∨ (u= -a ∧ v=b ∧ w= -c))
    (ht : t*(p+q)=w-u) :
    let f := v/(v-u-t*p)
    0<f ∧ f<1/2 ∧ f*(v-u-t*p)=v := by
  dsimp
  have pos : 0<p+q := by linarith
  rcases hor with ⟨hu,hv,hw⟩ | ⟨hu,hv,hw⟩ <;> subst u v w
  · have i : -b-a-t*p < 2*(-b) := by
      apply lt_of_mul_lt_mul_right _ pos.le
      nlinarith only [hs,congrArg (fun r : ℝ => p*r) ht]
    have e : -b-a-t*p < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (by linarith) e,(div_lt_iff_of_neg e).mpr (by linarith),
      div_mul_cancel₀ _ e.ne⟩
  · have i : 2*b < b- -a-t*p := by
      apply lt_of_mul_lt_mul_right _ pos.le
      nlinarith only [hs,congrArg (fun r : ℝ => p*r) ht]
    have e : 0 < b- -a-t*p := by linarith
    exact ⟨div_pos (by linarith) e,(div_lt_iff₀ e).mpr (by linarith),div_mul_cancel₀ _ e.ne'⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- The normalized altitude determines the force on a long contact. -/
lemma altitude_transfer {a b c u v w f s r t : ℝ}
    (hs : s*(b-a)=v-u) (hr : r*(c-b)=w-v) (ht : t*(c-a)=w-u)
    (hf : f*(v-u-t*(b-a))=v) :
    f*(t-s)*(b-a) = -v ∧ f*(t-r)*(c-b)=v := by
  constructor
  · linear_combination -hf - f*hs
  · linear_combination hf + f*ht - f*hr

lemma cut_zero {b c v w f g s t r : ℝ} (h : b < c)
    (hs : s*(c-b)=w-v) (hf : f*(t-s)*(c-b)=v) (hg : g*(r-s)*(c-b) = -w) :
    f*t + (1-f-g)*s + g*r = 0 := by
  apply mul_right_cancel₀ (sub_pos.mpr h).ne'
  linear_combination hs + hf + hg

lemma left_zero {a b u v f s t e h : ℝ} (h₁ : a < b)
    (hs : s*(b-a)=v-u) (hf : f*(t-s)*(b-a) = -v)
    (hm : h*(b-a) = e*u + (1-e)*v) : f*t+(e-f)*s = -h := by
  apply mul_right_cancel₀ (sub_pos.mpr h₁).ne'
  linear_combination e*hs + hf + hm

lemma right_zero {a b u v f s t e h : ℝ} (h₁ : a < b)
    (hs : s*(b-a)=v-u) (hf : f*(t-s)*(b-a) = u)
    (hm : h*(b-a) = e*v + (1-e)*u) : f*t+(e-f)*s = h := by
  apply mul_right_cancel₀ (sub_pos.mpr h₁).ne'
  linear_combination e*hs + hf - hm

lemma strip_balances {k : ℕ} {X Y s t w : ℕ → ℝ} {e₀ e₁ h₀ h₁ : ℝ}
    (hx : ∀ i ≤ k+1, X i < X (i+1))
    (hs : ∀ i ≤ k+1, s i*(X (i+1)-X i)=Y (i+1)-Y i)
    (ht : ∀ i ≤ k, t i*(X (i+2)-X i)=Y (i+2)-Y i)
    (hw : ∀ i ≤ k, w i*(Y (i+1)-Y i-t i*(X (i+1)-X i))=Y (i+1))
    (hl : h₀*(X 1-X 0)=e₀*Y 0+(1-e₀)*Y 1)
    (hr : h₁*(X (k+2)-X (k+1))=e₁*Y (k+2)+(1-e₁)*Y (k+1)) :
    w 0*t 0+(e₀-w 0)*s 0 = -h₀ ∧ w k*t k+(e₁-w k)*s (k+1)=h₁ ∧
    ∀ i < k, w i*t i+(1-w i-w (i+1))*s (i+1)+w (i+1)*t (i+1)=0 := by
  have a (i : ℕ) (hi : i ≤ k) := altitude_transfer (hs i (by omega)) (hs (i+1) (by omega))
    (ht i hi) (hw i hi)
  refine ⟨left_zero (hx 0 (by omega)) (hs 0 (by omega)) (a 0 (by omega)).1 hl,
    right_zero (hx _ le_rfl) (hs _ le_rfl) (a k le_rfl).2 hr, ?_⟩
  intro i hi
  exact cut_zero (hx (i+1) (by omega)) (hs _ (by omega)) (a i hi.le).2 (a (i+1) hi).1

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

lemma two_projections {a b p q x y u v s r t w : ℝ}
    (hs : s*(p-a)=q-b) (ht : t*(p-x)=q-y) (hne : s ≠ t)
    (h₁ : u-(r-w*b)+s*(v-a*w)=0)
    (h₂ : u-(r-w*y)+t*(v-x*w)=0) :
    u=r-w*q ∧ v=p*w := by
  have id₁ : u-(r-w*q)+s*(v-p*w)=0 := by linear_combination h₁-w*hs
  have id₂ : u-(r-w*q)+t*(v-p*w)=0 := by linear_combination h₂-w*ht
  have zv := (mul_eq_zero.mp (show (s-t)*(v-p*w)=0 by
     linear_combination id₁-id₂)).resolve_left (sub_ne_zero.mpr hne)
  rw [zv, mul_zero, add_zero] at id₁
  exact ⟨sub_eq_zero.mp id₁,sub_eq_zero.mp zv⟩

/-- When all short and long bars preserve length to first order,
the velocity on the strip is a single infinitesimal rigid motion. -/
lemma rigid_chain {k : ℕ} {X Y x y s t : ℕ → ℝ} (hX : X 0 < X 1)
    (hs : ∀ i ≤ k+1, s i*(X (i+1)-X i)=Y (i+1)-Y i)
    (ht : ∀ i ≤ k, t i*(X (i+2)-X i)=Y (i+2)-Y i)
    (hne : ∀ i ≤ k, s (i+1) ≠ t i)
    (hs' : ∀ i ≤ k+1, x (i+1)-x i+s i*(y (i+1)-y i)=0)
    (ht' : ∀ i ≤ k, x (i+2)-x i+t i*(y (i+2)-y i)=0) :
    ∃ a b w : ℝ, ∀ i ≤ k+2, x i=a-w*Y i ∧ y i=b+X i*w := by
  let w := (y 1 - y 0)/(X 1-X 0)
  let a := x 0+w*Y 0
  let b := y 0-X 0*w
  have eq : w*(X 1-X 0)=y 1-y 0 := div_mul_cancel₀ _ (sub_pos.mpr hX).ne'
  refine ⟨a,b,w,?_⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => dsimp [a,b]; constructor <;> ring
    | 1 =>
      have e := hs 0 (by omega)
      have v := hs' 0 (by omega)
      change s 0*(X 1-X 0)=Y 1-Y 0 at e
      change x 1-x 0+s 0*(y 1-y 0)=0 at v
      dsimp [a,b]
      constructor
      · linear_combination v+s 0*eq-w*e
      · linear_combination -eq
    | i+2 =>
      obtain ⟨x₀,y₀⟩ := ih i (by omega) (by omega)
      obtain ⟨x₁,y₁⟩ := ih (i+1) (by omega) (by omega)
      have S := hs' (i+1) (by omega)
      have T := ht' i (by omega)
      rw [x₁,y₁] at S
      rw [x₀,y₀] at T
      obtain ⟨A,B⟩ := two_projections (u:=x (i+2)) (v:=y (i+2)-b) (r:=a) (w:=w)
        (hs (i+1) (by omega)) (ht i (by omega)) (hne i (by omega))
        (by rw [sub_sub]; exact S) (by rw [sub_sub]; exact T)
      exact ⟨A,by linarith only [B]⟩

lemma rigid_supports {a b w A B C D P Q e f h k : ℝ}
    (L : h*(C-A)=e*B+(1-e)*D)
    (hh : 0<h) (hk : 0<k) (sep : A+e*B/h < P-f*Q/k)
    (ha : e*(a-w*B)-h*(b+A*w)=0)
    (hb : (1-e)*(a-w*D)+h*(b+C*w)=0)
    (hc : -f*(a-w*Q)-k*(b+P*w)=0) :
    a=0 ∧ b=0 ∧ w=0 := by
  have az : a=0 := by linear_combination ha+hb-w*L
  subst a
  have u : b+(A+e*B/h)*w=0 := by
    field_simp
    linear_combination -ha
  have v : b+(P-f*Q/k)*w=0 := by
    field_simp
    linear_combination -hc
  have zw := (mul_eq_zero.mp (show (A+e*B/h-(P-f*Q/k))*w=0 by
    linear_combination u-v)).resolve_left (sub_ne_zero.mpr sep.ne)
  exact ⟨rfl,by simpa [zw] using u,zw⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/- The external work cannot be positive. Equality rigidifies all triangles.
The two endpoint pairs are left separate to allow coupling to the side rows. -/
set_option maxHeartbeats 1500000 in
lemma strip_work (k : ℕ) (x y s t w : ℕ → ℝ) (e₀ e₁ h₀ h₁ L R : ℝ)
    (hL : L = e₀*x 0 - h₀*y 0 + ((1-e₀)*x 1 + h₀*y 1))
    (hR : R = -e₁*x (k+2) - h₁*y (k+2) + ((e₁-1)*x (k+1) + h₁*y (k+1)))
    (hl : w 0 * t 0 + (e₀-w 0)*s 0 = -h₀)
    (hr : w k * t k + (e₁-w k)*s (k+1) = h₁)
    (hel : w 0 < e₀) (her : w k < e₁)
    (hw : ∀ i ≤ k, 0 < w i)
    (hz : ∀ i < k, 0 < 1-w i-w (i+1))
    (cut : ∀ i < k, w i*t i + (1-w i-w (i+1))*s (i+1) + w (i+1)*t (i+1)=0)
    (hs : ∀ i ≤ k+1, 0 ≤ x (i+1)-x i+s i*(y (i+1)-y i))
    (ht : ∀ i ≤ k, 0 ≤ x (i+2)-x i+t i*(y (i+2)-y i)) :
    L+R ≤ 0 ∧ (0 ≤ L+R →
      (∀ i ≤ k+1, x (i+1)-x i+s i*(y (i+1)-y i)=0) ∧
      (∀ i ≤ k, x (i+2)-x i+t i*(y (i+2)-y i)=0)) := by
  let U (i : ℕ) := x (i+1)+w i*(x i-x (i+1)+t i*(y i-y (i+1)))
  let V := x (k+1)+w k*(x (k+2)-x (k+1)+t k*(y (k+2)-y (k+1)))
  let S (i : ℕ) := x (i+1)-x i+s i*(y (i+1)-y i)
  let T (i : ℕ) := x (i+2)-x i+t i*(y (i+2)-y i)
  have left : U 0 = L+(e₀-w 0)*S 0 := by
    rw [hL]
    exact thrust_left _ _ _ _ _ _ _ _ _ hl
  have right : -V = R+(e₁-w k)*S (k+1) := by
    rw [hR]
    exact thrust_right _ _ _ _ _ _ _ _ _ hr
  have step (i : ℕ) (hi : i < k) :
      U (i+1)-U i = w i*T i + (1-w i-w (i+1))*S (i+1) :=
    thrust_step _ _ _ _ _ _ _ _ _ _ _ (cut i hi)
  have last : V-U k = w k*T k := by dsimp [U,V,T]; ring
  have la : L ≤ U 0 := left.ge.trans' (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hel.le) (hs 0 (by omega))))
  have rb : R ≤ -V := right.ge.trans' (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr her.le) (hs _ le_rfl)))
  have endstep : U k ≤ V := sub_nonneg.mp (last.ge.trans' (mul_nonneg (hw k le_rfl).le (ht k le_rfl)))
  have adv (i : ℕ) (hi : i < k) : U i ≤ U (i+1) := by
    apply sub_nonneg.mp
    rw [step i hi]
    exact add_nonneg (mul_nonneg (hw i hi.le).le (ht i hi.le))
      (mul_nonneg (hz i hi).le (hs (i+1) (by omega)))
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : U i ≤ U j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (adv j (by omega))
  have chain := mono 0 k (Nat.zero_le _) le_rfl
  refine ⟨by linarith only [la,rb,endstep,chain], ?_⟩
  intro balance
  have eqU (i : ℕ) (hi : i ≤ k) : U i=L := by
    have a := mono 0 i (Nat.zero_le _) hi
    have b := mono i k hi le_rfl
    linarith only [a,b,la,rb,balance,endstep]
  have internal (i : ℕ) (hi : i < k) : T i=0 ∧ S (i+1)=0 := by
    refine thrust_split (w i) (1-w i-w (i+1)) _ _ (hw _ hi.le) (hz _ hi)
      (ht i hi.le) (hs _ (by omega)) ?_
    rw [← step i hi, eqU i hi.le, eqU (i+1) (by omega), sub_self]
  constructor
  · intro i hi
    change S i = 0
    by_cases h : i=0
    · subst i
      apply (mul_eq_zero.mp (show (e₀-w 0)*S 0=0 by
        linarith only [left,eqU 0 (by omega)])).resolve_left (sub_pos.mpr hel).ne'
    by_cases h' : i=k+1
    · subst i
      apply (mul_eq_zero.mp (show (e₁-w k)*S (k+1)=0 by
        linarith only [right,rb,endstep,eqU k le_rfl,balance])).resolve_left (sub_pos.mpr her).ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact (internal j (by omega)).2
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · exact (mul_eq_zero.mp (show w i*T i=0 by
        linarith only [last,endstep,eqU i le_rfl,balance,rb])).resolve_left (hw _ le_rfl).ne'
    · exact (internal i lt).1

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/- Work and locking, in the local coordinates of a finite strip.
The two inner supports can have nonzero velocity in the base assembly. -/
set_option maxHeartbeats 1200000 in
lemma strip_lock {k : ℕ} {X Y x y s t w : ℕ → ℝ} {e₀ e₁ h₀ h₁ : ℝ}
    (hX : ∀ i ≤ k+1, X i < X (i+1))
    (hY : ∀ i ≤ k, Y (i+1) ≠ 0)
    (hs : ∀ i ≤ k+1, s i*(X (i+1)-X i)=Y (i+1)-Y i)
    (ht : ∀ i ≤ k, t i*(X (i+2)-X i)=Y (i+2)-Y i)
    (hW : ∀ i ≤ k, w i*(Y (i+1)-Y i-t i*(X (i+1)-X i))=Y (i+1))
    (hl : h₀*(X 1-X 0)=e₀*Y 0+(1-e₀)*Y 1)
    (hr : h₁*(X (k+2)-X (k+1))=e₁*Y (k+2)+(1-e₁)*Y (k+1))
    (hel : w 0 < e₀) (her : w k < e₁)
    (hw : ∀ i ≤ k, 0 < w i)
    (hz : ∀ i < k, 0 < 1-w i-w (i+1))
    (hh : 0<h₀) (hk : 0<h₁)
    (sep : X 0+e₀*Y 0/h₀ < X (k+2)-e₁*Y (k+2)/h₁)
    (cs : ∀ i ≤ k+1, 0 ≤ x (i+1)-x i+s i*(y (i+1)-y i))
    (ct : ∀ i ≤ k, 0 ≤ x (i+2)-x i+t i*(y (i+2)-y i))
    (wl : 0 ≤ e₀*x 0 - h₀*y 0)
    (wr : 0 ≤ -e₁*x (k+2) - h₁*y (k+2)) :
    ((1-e₀)*x 1+h₀*y 1) + ((e₁-1)*x (k+1)+h₁*y (k+1)) ≤ 0 ∧
    (0 ≤ (1-e₀)*x 1+h₀*y 1 → 0 ≤ (e₁-1)*x (k+1)+h₁*y (k+1) →
    ∀ i ≤ k+2, x i=0 ∧ y i=0) := by
  obtain ⟨l,r,cut⟩ := strip_balances hX hs ht hW hl hr
  obtain ⟨ine,eq⟩ := strip_work k x y s t w e₀ e₁ h₀ h₁ _ _
    rfl rfl l r hel her hw hz cut cs ct
  refine ⟨by linarith only [ine,wl,wr], ?_⟩
  intro a b
  obtain ⟨he,he'⟩ := eq (add_nonneg (add_nonneg wl a) (add_nonneg wr b))
  have la := wl.antisymm' (by linarith only [ine,wr,a,b])
  have lb := a.antisymm' (by linarith only [ine,wr,wl,b])
  have ra := wr.antisymm' (by linarith only [ine,wl,a,b])
  have ne (i : ℕ) (hi : i ≤ k) : s (i+1) ≠ t i := by
    have f := (altitude_transfer (hs i (by omega)) (hs (i+1) (by omega))
      (ht i hi) (hW i hi)).2
    intro h
    exact hY i hi (by simpa [h] using f.symm)
  obtain ⟨A,B,W,v⟩ := rigid_chain (hX 0 (by omega)) hs ht ne he he'
  rw [(v 0 (by omega)).1,(v 0 (by omega)).2] at la
  rw [(v 1 (by omega)).1,(v 1 (by omega)).2] at lb
  rw [(v (k+2) le_rfl).1,(v (k+2) le_rfl).2] at ra
  obtain ⟨rfl,rfl,rfl⟩ := rigid_supports hl hh hk sep la lb ra
  intro i hi
  simpa using v i hi

lemma strip_contact {X Y x y s : ℝ} (h : 0 < X) (h' : s*X=Y)
    (hc : 0 ≤ X*x+Y*y) : 0 ≤ x+s*y := by
  apply nonneg_of_mul_nonneg_left _ h
  rw [← h'] at hc
  linarith only [hc]

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def thrust (a b c : ℂ) : ℝ := b.im*(c.re-a.re)
def depth (a b c : ℂ) : ℝ :=
  thrust a b c-a.im*(c.re-b.re)-c.im*(b.re-a.re)
def stress (a b c : ℂ) := thrust a b c/depth a b c
def push (j i : ℕ) := stress (seat j i) (seat j (i+1)) (seat j (i+2))

lemma stress_reverse (a b c : ℂ) : stress c b a=stress a b c := by
  have u : thrust c b a= -thrust a b c := by unfold thrust;ring
  have v : depth c b a= -depth a b c := by unfold depth;rw [u];ring
  rw [stress,u,v,neg_div_neg_eq,stress]

lemma stress_rule {a b c : ℂ} {t : ℝ} (h : a.re < c.re)
    (e : t*(c.re-a.re)=c.im-a.im) :
    stress a b c = b.im/(b.im-a.im-t*(b.re-a.re)) := by
  have f : depth a b c=(b.im-a.im-t*(b.re-a.re))*(c.re-a.re) := by
    unfold depth thrust
    linear_combination (b.re-a.re)*e
  rw [stress,thrust,f,mul_div_mul_right _ _ (sub_pos.mpr h).ne']

def transform (r : Bool) (j : ℕ) (z : ℂ) := (refX r j:ℂ)+(size r j:ℂ)*flipX r z

lemma stress_map {r : Bool} {j : ℕ} (p : 0<size r j) (a b c : ℂ) :
    stress (transform r j a) (transform r j b) (transform r j c)=stress a b c := by
  let f := size r j*mirror r (size r j)
  have n : f≠0 := by unfold f;cases r <;> simp [mirror,p.ne']
  have l : thrust (transform r j a) (transform r j b) (transform r j c)=f*thrust a b c := by
    simp only [thrust,transform,flipX,add_im,add_re,ofReal_im,ofReal_re,mul_re,mul_im,f]
    cases r <;> simp only [mirror,if_true,Bool.false_eq_true,if_false] <;> ring
  have u : depth (transform r j a) (transform r j b) (transform r j c)=f*depth a b c := by
    unfold depth;rw [l]
    simp only [transform,flipX,add_im,add_re,ofReal_im,ofReal_re,mul_re,mul_im,f]
    cases r <;> simp only [mirror,if_true,Bool.false_eq_true,if_false] <;> ring
  rw [stress,l,u,mul_div_mul_left _ _ n,stress]

def nearPush (r : Bool) (j i : ℕ) :=
  stress (point (raw r j i)) (point (raw r j (i+1))) (point (raw r j (i+2)))

lemma first_push {j i : ℕ} (h : Good j) (k : i+5 ≤ count j) :
    push j i=nearPush false j i := by
  have t (x : ℕ) (hx : x+3 ≤ count j) :
      seat j x=transform false j (point (raw false j x)) := (strip_view h false hx).1
  rw [push,t i (by omega),t (i+1) (by omega),t (i+2) (by omega),
    stress_map (h.spos false),nearPush]

lemma last_push {j i : ℕ} (h : Good j) (k : i+5 ≤ count j) :
    push j (count j-(i+2))=nearPush true j i := by
  have t (x : ℕ) (hx : x+3 ≤ count j) :
      seat j (count j-x)=transform true j (point (raw true j x)) := (strip_view h true hx).1
  rw [push,show count j-(i+2)+1=count j-(i+1) by omega,show count j-(i+2)+2=count j-i by omega,
    t i (by omega),t (i+1) (by omega),t (i+2) (by omega),stress_map (h.spos true),
    stress_reverse,nearPush]

lemma stress_sufficient {a b c : ℂ} {t : ℝ} (h : a.re < c.re)
    (e : t*(c.re-a.re)=c.im-a.im) (p : 0 < stress a b c) :
    stress a b c*(b.im-a.im-t*(b.re-a.re))=b.im ∧ b.im ≠ 0 := by
  rw [stress_rule h e] at p ⊢
  have hn : b.im-a.im-t*(b.re-a.re) ≠ 0 := by intro u; rw [u,div_zero] at p;exact p.false
  exact ⟨div_mul_cancel₀ _ hn,by intro u;rw [u,zero_div] at p;exact p.false⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def effort (p q r : Bead Signal) : Signal := q.y*(r.x-p.x)
def loadDen (p q r : Bead Signal) : Signal :=
  effort p q r - p.y*(r.x-q.x)-r.y*(q.x-p.x)

def staticDisk (i : ℕ) : Bead Signal :=
  if i=0 then startTip.A else if i=1 then startTip.B else if i=2 then startTip.C
  else ⟨Signal.num i,if Even i then sheight else -sheight,1⟩

def pushCeil (i : ℕ) : ℝ := if i=0 then 52/100 else if i=1 then 47/100 else 1/2

lemma cap_forces {i : ℕ} (hi : i<3) :
    depth (point (ideal i)) (point (ideal (i+1))) (point (ideal (i+2))) ≠ 0 ∧
    0 < stress (point (ideal i)) (point (ideal (i+1))) (point (ideal (i+2))) ∧
    stress (point (ideal i)) (point (ideal (i+1))) (point (ideal (i+2))) < pushCeil i := by
  let d (k : ℕ) := loadDen (staticDisk k) (staticDisk (k+1)) (staticDisk (k+2))
  let u (k : ℕ) := effort (staticDisk k) (staticDisk (k+1)) (staticDisk (k+2))
  interval_cases i
  · have q : 0 < (-(d 0)).a := (-(d 0)).pos (by unfold d;decide +kernel)
    have p : 0 < ((-(u 0))/(-(d 0))).a :=
      ((-(u 0))/(-(d 0))).pos (by unfold d u;decide +kernel)
    have v : 0 < (52/100-(-(u 0))/(-(d 0))).a :=
      (52/100-(-(u 0))/(-(d 0))).pos (by unfold d u;decide +kernel)
    have n : (d 0).a < 0 := neg_pos.mp q
    have t : 0 < -(u 0).a/(-(d 0).a) := p
    have w : -(u 0).a/(-(d 0).a) < 52/100 := sub_pos.mp v
    rw [neg_div_neg_eq] at t w
    exact ⟨n.ne,t,w⟩
  · have q := (d 1).pos (by unfold d;decide +kernel)
    have p := (u 1/d 1).pos (by unfold d u;decide +kernel)
    have v := (47/100-u 1/d 1).pos (by unfold d u;decide +kernel)
    exact ⟨q.ne',p,sub_pos.mp v⟩
  · have q := (-(d 2)).pos (by unfold d;decide +kernel)
    have p := ((-(u 2))/(-(d 2))).pos (by unfold d u;decide +kernel)
    have v := (1/2-(-(u 2))/(-(d 2))).pos (by unfold d u;decide +kernel)
    have n : (d 2).a < 0 := neg_pos.mp q
    have t : 0 < -(u 2).a/(-(d 2).a) := p
    have w : -(u 2).a/(-(d 2).a) < 1/2 := sub_pos.mp v
    rw [neg_div_neg_eq] at t w
    exact ⟨n.ne,t,w⟩

lemma cap_pushes (r : Bool) : ∀ᶠ j in atTop, ∀ i, i<3 →
    0 < nearPush r j i ∧ nearPush r j i < pushCeil i := by
  have e (i : Fin 3) : ∀ᶠ j in atTop, 0 < nearPush r j i ∧ nearPush r j i < pushCeil i := by
    obtain ⟨q,p,t⟩ := cap_forces i.isLt
    obtain ⟨a,b,_⟩ := raw_lim r i
    obtain ⟨c,d,_⟩ := raw_lim r (i+1 : ℕ)
    obtain ⟨f,g,_⟩ := raw_lim r (i+2 : ℕ)
    have u := d.mul (f.sub a)
    have v := (u.sub (b.mul (f.sub c))).sub (g.mul (c.sub a))
    have z : Tendsto (fun j => nearPush r j i) atTop
        (𝓝 (stress (point (ideal i)) (point (ideal (i+1))) (point (ideal (i+2))))) := u.div v q
    exact z.eventually (Ioo_mem_nhds p t)
  filter_upwards [eventually_all.mpr e] with j h
  exact fun i hi => h ⟨i,hi⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def barSlope (z w : ℂ) := (w.im-z.im)/(w.re-z.re)
lemma slope_rule {z w : ℂ} (h : z.re < w.re) : barSlope z w*(w.re-z.re)=w.im-z.im :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

lemma alt_shape (i : ℕ) (x y z : ℝ) :
    (alt i x=x ∧ alt (i+1) y= -y ∧ alt (i+2) z=z) ∨
    (alt i x= -x ∧ alt (i+1) y=y ∧ alt (i+2) z= -z) := by
  have h : Even (i+2) ↔ Even i := by rw [Nat.even_iff,Nat.even_iff];omega
  by_cases p : Even i <;> simp [alt,h,Nat.even_add_one,p]

lemma mid_compressed {j i : ℕ} (g : Regular j) (l : 3 ≤ i) (k : i+5 ≤ count j) :
    0 < push j i ∧ push j i < 1/2 := by
  have x := g.normal l (by omega : i+3 ≤ count j)
  have y := g.normal (by omega : 3 ≤ i+1) (by omega)
  have z := g.normal (by omega : 3 ≤ i+2) (by omega)
  have p := g.increasing (by omega : i < count j)
  have q := g.increasing (by omega : i+1 < count j)
  let t := barSlope (seat j i) (seat j (i+2))
  have f := slope_rule (p.trans q)
  rw [push,stress_rule (p.trans q) f]
  let n := nL j+i
  have a : 8 ≤ n := by unfold n; have := g.1.1;omega
  have e := (rail n a).2.2.2.2.2.2.2.2
  have s := (rail (n+1) (by omega)).2.2.2.1
  have A := (sub_pos.mpr p)
  have B := (sub_pos.mpr q)
  rw [x.1,y.1] at A
  rw [y.1,z.1] at B
  rw [x.1,z.1] at f
  rw [x.1,y.1,z.1]
  simp only [sub_sub_sub_cancel_right] at A B f ⊢
  have H := sag_half A B s e (alt_shape i (railH n) (railH (n+1)) (railH (n+2)))
    (t:=barSlope _ _) (by rw [show ∀ a b c : ℝ, (b-a)+(c-b)=c-a by intros;ring];exact f)
  exact ⟨H.1,H.2.1⟩

def Compressed (j : ℕ) := ∀ i, i+2 ≤ count j →
  0 < push j i ∧ push j i < 52/100 ∧
  (i≠0 → i+2≠count j → push j i < 1/2) ∧
  (i=1 ∨ i+3=count j → push j i < 47/100)

lemma all_compressed : ∀ᶠ j in atTop, Compressed j := by
  filter_upwards [regular,cap_pushes false,cap_pushes true] with j g p q
  have y := g.1.long
  intro i k
  by_cases l : i<3
  · rw [first_push g.1 (by omega : i+5 ≤ count j)]
    obtain ⟨a,b⟩ := p i l
    refine ⟨a,?_,?_,?_⟩
    · unfold pushCeil at b; split_ifs at b <;> linarith
    · intro h _
      rw [pushCeil,if_neg h] at b; split_ifs at b <;> linarith
    · intro h
      have f : i=1 := by omega
      simpa [pushCeil,f] using b
  by_cases r : i+5 ≤ count j
  · obtain ⟨a,b⟩ := mid_compressed g (by omega) r
    exact ⟨a,by linarith,fun _ _ => b,fun h => by omega⟩
  let m := count j-(i+2)
  have u : m<3 := by unfold m;omega
  have t : push j i=nearPush true j m := by
    have e := last_push g.1 (by omega : m+5 ≤ count j)
    rwa [show count j-(m+2)=i by unfold m;omega] at e
  rw [t]
  obtain ⟨a,b⟩ := q m u
  refine ⟨a,?_,?_,?_⟩
  · unfold pushCeil at b;split_ifs at b <;> linarith
  · intro _ h
    have z : m≠0 := by unfold m;omega
    rw [pushCeil,if_neg z] at b;split_ifs at b <;> linarith
  · intro h
    have z : m=1 := by unfold m;omega
    simpa [pushCeil,z] using b

lemma Compressed.combine {j i : ℕ} (h : Compressed j) (_g : Good j) (k : i+3 ≤ count j) :
    0 < 1-push j i-push j (i+1) := by
  obtain ⟨a,b,c,d⟩ := h i (by omega)
  obtain ⟨e,f,t,v⟩ := h (i+1) k
  by_cases q : i=0
  · linarith only [b,v (Or.inl (by omega))]
  by_cases l : i+3=count j
  · linarith only [f,d (Or.inr l)]
  linarith only [c q (by omega),t (by omega) (by omega)]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def drive (N : ℕ) (r : Bool) (j : ℕ) := if j=N then dSeed else bearing r j
def ramp (N : ℕ) (r : Bool) (j : ℕ) := wall (actual r j) (drive N r j)
def lateral (N : ℕ) (r : Bool) (j : ℕ) := force (ramp N r j) (drive N r j)
def vertical (N : ℕ) (r : Bool) (j : ℕ) := ramp N r j*lateral N r j
def credit (N : ℕ) (r : Bool) (j : ℕ) (v : ℂ) :=
  vertical N r j*⟪transport r j ⟨drive N r j,1⟩,v⟫_ℝ

def Admissible (N : ℕ) (r : Bool) (j : ℕ) :=
  0.4 < ramp N r j ∧
  0 < 1+ramp N r j*drive N r j ∧
  1+ramp N r j*drive N r j < 1.8 ∧
  0<horizontal r j (ramp N r j)

lemma allowed_ends (r : Bool) : ∀ᶠ j in atTop, ∀ N, Admissible N r j := by
  have m : Tendsto (localM r) atTop (𝓝 Mstar) := (local_fit r).lim
  have v : Tendsto (bearing r) atTop (𝓝 dStar) := (bearing_fit r).lim
  obtain ⟨a,b,_,_,_,_,c,d,e⟩ := joint_bounds
  have p : 0<1+Mstar*dStar := by linarith
  have q : 1+Mstar*dStar<1.8 := by nlinarith [d_star_bounds.2]
  filter_upwards [wall_limits r,(seed_fit r).eventually (Ioo_mem_nhds c d),
    m.eventually (lt_mem_nhds (by linarith : 0.4 < Mstar)),
    ((m.mul v).const_add 1).eventually (Ioo_mem_nhds p q)] with j w u h t
  intro N
  unfold Admissible ramp drive
  split
  · change 0.4 < seedM r j ∧ 0<1+seedM r j*dSeed ∧ 1+seedM r j*dSeed < 1.8 ∧ _
    unfold dSeed
    exact ⟨by linarith [u.1],by linarith [u.1],by linarith [u.2],w.2.2.2.2.2⟩
  · exact ⟨h,t.1,t.2,w.2.2.2.2.1⟩

variable {N j : ℕ} {r : Bool}

lemma Admissible.lpos (a : Admissible N r j) : 52/100 < lateral N r j := by
  rw [lateral,force,lt_div_iff₀ a.2.1]
  linarith only [a.2.2.1]

lemma Admissible.vpos (a : Admissible N r j) : 0 < vertical N r j :=
  mul_pos (by linarith [a.1]) (by linarith [a.lpos])

lemma Admissible.horz (a : Admissible N r j) :
    1-lateral N r j=vertical N r j*drive N r j := by
  unfold vertical lateral force
  have := a.2.1
  field_simp;ring

lemma Admissible.moment (a : Admissible N r j) :
    vertical N r j*((actual r j).B.x-(actual r j).A.x)=
    lateral N r j*(actual r j).A.y+(1-lateral N r j)*(actual r j).B.y := by
  let t := (actual r j).B.x-(actual r j).A.x-(actual r j).B.y*drive N r j
  have q : t≠0 := by
    intro h
    have u : 0.4 < (actual r j).A.y/t := a.1
    rw [h,div_zero] at u; norm_num at u
  have e : ramp N r j*t=(actual r j).A.y := div_mul_cancel₀ _ q
  rw [a.horz]
  unfold vertical
  unfold t at e
  linear_combination lateral N r j*e

lemma slope_choice (N : ℕ) (r : Bool) (j : ℕ) :
    gradient r j (ramp N r j)=wallAt N r j := by
  unfold wallAt ramp drive
  split <;> rfl

lemma Admissible.wall (a : Admissible N r j) {v : ℂ}
    (h : 0≤⟪wallV r (wallAt N r j),v⟫_ℝ) :
    0 ≤ lateral N r j * mirror r (backV false j v).re - vertical N r j*(backV false j v).im := by
  have u := mul_nonneg a.2.2.2.le h
  rw [← real_inner_smul_left,Complex.real_smul,←slope_choice,←wall_eq a.2.2.2,inner_back,inner_xy] at u
  have p := mul_nonneg (show 0 ≤ lateral N r j by linarith [a.lpos]) u
  cases r <;> simp only [backV,flipX,mirror,if_true,Bool.false_eq_true,if_false,vertical] at p ⊢ <;>
    linarith only [p]

lemma Admissible.cform (a : Admissible N r j) (v : ℂ) :
    credit N r j v = (1-lateral N r j)*mirror r (backV false j v).re+
      vertical N r j*(backV false j v).im := by
  rw [credit,inner_back,inner_xy,a.horz]
  cases r <;> simp only [backV,flipX,mirror,if_true,Bool.false_eq_true,if_false] <;> ring

lemma seeded_force (r : Bool) :
    Tendsto (fun j => vertical j r j) atTop (𝓝 (mSeed*force mSeed dSeed)) := by
  have m := seed_fit r
  have q : 0<1+mSeed*dSeed := by unfold dSeed; linarith [joint_bounds.2.2.2.2.2.2.1]
  simp only [vertical,lateral,ramp,drive,if_true]
  exact m.mul (tendsto_const_nhds.div ((m.mul_const dSeed).const_add _) q.ne')

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma bracket {N j : ℕ} {r : Bool} (h : Good j) (a : Admissible N r j) :
    vertical N r j*mirror r ((seat j (idx r j 1)).re-(seat j (idx r j 0)).re)=
    lateral N r j*(seat j (idx r j 0)).im+
    (1-lateral N r j)*(seat j (idx r j 1)).im := by
  have l := h.long
  have x := h.internal_eq r (by omega : 0+3 ≤ count j)
  have y := h.internal_eq r (by omega : 1+3 ≤ count j)
  rw [x.1,y.1,x.2.1,y.2.1,
    show raw r j 0=(actual r j).A by rfl,show raw r j 1=(actual r j).B by rfl]
  have p := congrArg (fun z => size r j*z) a.moment
  cases r <;> simp only [mirror,Bool.false_eq_true,if_true,if_false] <;> linarith only [p]

lemma little_shift :
    ∀ᶠ j in atTop, ∀ N r, Admissible N r j →
    |(seat j (idx r j 0)).re - refX r j|+
    |lateral N r j*(seat j (idx r j 0)).im/vertical N r j| < len/4 := by
  filter_upwards [regular,thin_tends.eventually (gt_mem_nhds (by
    linarith [len_pos] : (0:ℝ)<len/40))] with j h q
  intro N r t
  have k := h.1.long
  have a := h.1.internal_eq r (by omega : 0+3 ≤ count j)
  have u := h.1.spos r
  have v : 0 < ramp N r j := by linarith [t.1]
  have f : lateral N r j≠0 := ne_of_gt (by linarith [t.lpos])
  have e : lateral N r j*(seat j (idx r j 0)).im/vertical N r j=
      (seat j (idx r j 0)).im/ramp N r j := by unfold vertical;field_simp
  rw [e,a.1,a.2.1,add_sub_cancel_left,abs_div,abs_of_pos v]
  have w := h.ends (by norm_num : 0<3) r
  have w' : |size r j*mirror r (raw r j 0).x|<2*thin j := by
    cases r <;> simpa [mirror] using w
  have y : |size r j*(raw r j 0).y|< 3*thin j := by
    obtain ⟨p,_,b,_⟩ := h.small r (by omega : 0 ≤ count j)
    rw [abs_mul,abs_of_pos u]
    linarith only [mul_lt_mul_of_pos_left b u,mul_pos u p,h.1.smaller r]
  have z : |size r j*(raw r j 0).y|/ramp N r j ≤ 8*thin j := by
    rw [div_le_iff₀ v]
    nlinarith only [y,mul_lt_mul_of_pos_left t.1 h.1.thin_pos,h.1.thin_pos]
  linarith only [w',z,q]

lemma body_sep : ∀ᶠ j in atTop, ∀ N, (∀ r, Admissible N r j) →
    (seat j 0).re+lateral N false j*(seat j 0).im/vertical N false j <
    (seat j (count j)).re-lateral N true j*(seat j (count j)).im/vertical N true j := by
  filter_upwards [little_shift,width_jet.lim.eventually
    (lt_mem_nhds (by linarith [len_pos] : len/2<len))] with j u p
  intro N a
  have l := u N false (a false)
  have r := u N true (a true)
  simp only [idx,refX,Bool.false_eq_true,if_true,if_false,Nat.sub_zero,sub_zero] at l r
  linarith only [l,r,p, le_abs_self (seat j 0).re,
    neg_le_abs ((seat j (count j)).re-span j),
    le_abs_self (lateral N false j*(seat j 0).im/vertical N false j),
    le_abs_self (lateral N true j*(seat j (count j)).im/vertical N true j)]

def flow (j : ℕ) (v : Disk → ℂ) (i : ℕ) := backV false j (v (row j i))
lemma projected_flow {j i k : ℕ} {v : Disk → ℂ} (h : (seat j i).re < (seat j k).re)
    (p : (row j k).Allows (row j i) (v (row j k)) (v (row j i))) :
    0 ≤ (flow j v k).re-(flow j v i).re+
      barSlope (seat j i) (seat j k)*((flow j v k).im-(flow j v i).im) := by
  have e : (row j k).z-(row j i).z=transport false j (seat j k-seat j i) := by
    simp only [row,transport,flip_false];ring
  rw [Disk.Allows,e,inner_sub_right,inner_back,inner_back,inner_xy,inner_xy,sub_re,sub_im] at p
  apply strip_contact (sub_pos.mpr h) (slope_rule h)
  unfold flow; linarith only [p]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def HasBars (j : ℕ) (v : Disk → ℂ) :=
  ∀ i k, i ≤ count j → k ≤ count j → (row j k).Touch (row j i) →
    (row j k).Allows (row j i) (v (row j k)) (v (row j i))

def HasTips (N j : ℕ) (v : Disk → ℂ) :=
  ∀ r, 0 ≤ ⟪wallV r (wallAt N r j),v (tipDisk r j)⟫_ℝ

def work (N j : ℕ) (v : Disk → ℂ) (r : Bool) :=
  credit N r j (v (pel r j 1))

def Locked (N j : ℕ) := ∀ v : Disk → ℂ, HasBars j v → HasTips N j v →
    work N j v false+work N j v true ≤ 0 ∧
    (0 ≤ work N j v false → 0 ≤ work N j v true → ∀ i, i ≤ count j → v (row j i)=0)

set_option maxHeartbeats 2200000 in
lemma lock_unit {N j k : ℕ} (g : Regular j) (c : Compressed j)
    (a : ∀ r, Admissible N r j) (h : count j=k+2)
    (sep : (seat j 0).re+lateral N false j*(seat j 0).im/vertical N false j <
    (seat j (count j)).re-lateral N true j*(seat j (count j)).im/vertical N true j) :
    Locked N j := by
  intro v u b
  let X i := (seat j i).re
  let Y i := (seat j i).im
  let x i := (flow j v i).re
  let y i := (flow j v i).im
  let s i := barSlope (seat j i) (seat j (i+1))
  let t i := barSlope (seat j i) (seat j (i+2))
  have hx (i : ℕ) (hi : i ≤ k+1) : X i < X (i+1) := g.increasing (by omega)
  have hk (i : ℕ) (hi : i ≤ k) : X i < X (i+2) :=
    (hx i (by omega)).trans (hx (i+1) (by omega))
  have hw (i : ℕ) (hi : i ≤ k) :
      push j i*(Y (i+1)-Y i-t i*(X (i+1)-X i))=Y (i+1) ∧ Y (i+1)≠0 :=
    stress_sufficient (hk i hi) (slope_rule (hk i hi)) (c i (by omega)).1
  have cs (i : ℕ) (hi : i ≤ k+1) :
      0 ≤ x (i+1)-x i+s i*(y (i+1)-y i) :=
    projected_flow (hx i hi) (u i (i+1) (by omega) (by omega)
      (g.bar (by omega : i+1 ≤ count j) (Or.inl rfl)).symm)
  have ct (i : ℕ) (hi : i ≤ k) :
      0 ≤ x (i+2)-x i+t i*(y (i+2)-y i) :=
    projected_flow (hk i hi) (u i (i+2) (by omega) (by omega)
      (g.bar (by omega : i+2 ≤ count j) (Or.inr rfl)).symm)
  have z := g.1.long
  have l₀ : row j 0=tipDisk false j := row_view (i:=0) g.1 false (by omega)
  have l₁ : row j 1=pel false j 1 := row_view (i:=1) g.1 false (by omega)
  have r₀ : row j (k+2)=tipDisk true j := by
    have q := row_view (i:=0) g.1 true (by omega)
    rw [show idx true j 0=k+2 by simp [idx,h]] at q;exact q
  have r₁ : row j (k+1)=pel true j 1 := by
    have q := row_view (i:=1) g.1 true (by omega)
    rw [show idx true j 1=k+1 by simp [idx,h]] at q;exact q
  have lwall : 0 ≤ lateral N false j*x 0 - vertical N false j*y 0 := by
    unfold x y flow;rw [l₀];exact (a false).wall (b false)
  have rwall : 0 ≤ -lateral N true j*x (k+2) - vertical N true j*y (k+2) := by
    unfold x y flow;rw [r₀,neg_mul,←mul_neg];exact (a true).wall (b true)
  have br := bracket g.1 (a true)
  rw [show idx true j 1=k+1 by simp [idx,h],show idx true j 0=k+2 by simp [idx,h],
    mirror,if_pos rfl,neg_sub] at br
  have e := strip_lock (k:=k) (X:=X) (Y:=Y) (x:=x) (y:=y) (s:=s) (t:=t) (w:=push j)
    (e₀:=lateral N false j) (e₁:=lateral N true j) (h₀:=vertical N false j) (h₁:=vertical N true j)
    hx (fun i hi => (hw i hi).2) (fun i hi => slope_rule (hx i hi))
    (fun i hi => slope_rule (hk i hi)) (fun i hi => (hw i hi).1)
    (bracket g.1 (a false)) br
    ((c 0 (by omega)).2.1.trans (a false).lpos) ((c k (by omega)).2.1.trans (a true).lpos)
    (fun i hi => (c i (by omega)).1) (fun i hi => c.combine g.1 (by omega))
    (a false).vpos (a true).vpos (by rw [h] at sep;exact sep) cs ct lwall rwall
  have L : work N j v false=(1-lateral N false j)*x 1 + vertical N false j*y 1 := by
    unfold work x y flow;rw [l₁]; exact (a false).cform _
  have R : work N j v true=(lateral N true j-1)*x (k+1)+vertical N true j*y (k+1) := by
    unfold work x y flow
    rw [r₁,(a true).cform,mirror,if_pos rfl,mul_neg,←neg_mul,neg_sub]
  rw [L,R]
  refine ⟨e.1,?_⟩
  intro pl pr i hi
  obtain ⟨f,m⟩ := e.2 pl pr i (by omega)
  have w : flow j v i=0 := Complex.ext f m
  rw [←backV_eq false j (v (row j i)),show backV false j (v (row j i))=0 from w,
    transport,flip_zero,mul_zero]

lemma locked : ∀ᶠ j in atTop, ∀ N, Locked N j := by
  filter_upwards [regular,all_compressed,eventually_all.mpr allowed_ends,body_sep] with j g c a b
  intro N
  have := g.1.long
  exact lock_unit (k:=count j-2) g c (fun r => a r N) (by omega) (b N (fun r => a r N))

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
def delay (s : ℕ) : ℕ :=
  if s=2 then 1 else if s=3 then 0 else if Even s then 4 else 3
def placeSide (s : ℕ) : Bool := decide (¬ Even s)
def posIndex (s : ℕ) := if s<2 then 1 else if s<4 then 2 else 0
def corner (j s : ℕ) := idx (placeSide s) j (posIndex s)
def sid (r : Bool) (i : ℕ) := (if i=0 then 4 else if i=1 then 0 else 2)+(if r then 1 else 0)

def minor (t : ℕ) := nR (t-1)-2
def gapEnd (t : ℕ) := nL t+3
def major (t : ℕ) := nR t-2
def Zone (t k : ℕ) := minor t ≤ k ∧ k < major t
def Ord (t k : ℕ) := gapEnd t ≤ k ∧ k < major t
def Gap (t k : ℕ) := minor t ≤ k ∧ k < gapEnd t
def keep (N k : ℕ) := ∃ j i, N ≤ j ∧ i ≤ count j ∧ tag j i=k
def spare (t k : ℕ) := Gap t k ∧ ∀ s, s<6 → slot nL t s≠k

lemma code_slot {s : ℕ} (h : s<6) : delay s ≤ 4 ∧ posIndex s<3 :=
  by interval_cases s <;> decide

lemma slot_at_end (r : Bool) {i : ℕ} (h : i<3) (j : ℕ) :
    sid r i<6 ∧ posIndex (sid r i)=i ∧ placeSide (sid r i)=r ∧
    rawLabel r j i=slot nL (j-delay (sid r i)) (sid r i) := by
  cases r <;> interval_cases i <;> exact ⟨by decide,by decide,by decide,rfl⟩

lemma code_inv {s : ℕ} (h : s<6) :
    sid (placeSide s) (posIndex s)=s := by interval_cases s <;> decide

def Allocated (N : ℕ) :=
  5 ≤ N ∧ (∀ j, N ≤ j+4 → Good j ∧ StrictMono (slot nL j) ∧
    nR (j-1)+100 < slot nL j 0 ∧ slot nL j 5+100 < nL j ∧ 100 < nL j ∧
    8 ≤ nR (j-1)) ∧ nL N < 2*slot nL (N-4) 0

lemma allocated : ∀ᶠ N in atTop, Allocated N := by
  have q : 1 < 2*(1/fan^4) := by
    have p := fan_pos
    have e : fan^4=1.5129 := by rw [show fan^4=fan^2*fan^2 by ring,
      show fan^2=1.23 by linarith [fan_sq]];norm_num
    rw [e];norm_num
  have z := ((Drift.const decay 2).mul ((slot_mass left_len 0).back 4)).lim
  have l := (Drift.lim left_len).eventually_lt z q
  obtain ⟨K,hK⟩ := eventually_atTop.1 (good.and ((gap_order left_len right_len 100).and
    (prev_top.eventually ((right_len.goes fan_pos).eventually (eventually_ge_atTop 8)))))
  filter_upwards [eventually_ge_atTop (K+5),l] with N h u
  refine ⟨by omega,?_,?_⟩
  · intro j hj
    obtain ⟨a,⟨b,c,d,_,e⟩,t⟩ := hK j (by omega)
    exact ⟨a,b,c,d,e,t⟩
  · rw [←mul_div_assoc] at u
    exact_mod_cast (div_lt_div_iff_of_pos_right (pow_pos fan_pos N)).mp u

namespace Allocated
variable {N t k : ℕ} (H : Allocated N)
include H

lemma g (v : N ≤ t+4) : Good t := (H.2.1 t v).1

lemma range (v : N ≤ t+4) : 0 < minor t ∧ minor t < gapEnd t ∧ gapEnd t < major t := by
  obtain ⟨g,h,a,b,c,d⟩ := H.2.1 t v
  have l := g.2.1
  have y := h (by norm_num : 0<5)
  unfold minor gapEnd major;omega

lemma slot_gap (v : N ≤ t+4) {s : ℕ} (u : s<6) :
    minor t < slot nL t s ∧ slot nL t s+100 < nL t := by
  obtain ⟨g,h,a,b,c,d⟩ := H.2.1 t v
  have p := h.monotone (by omega : 0 ≤ s)
  have q := h.monotone (by omega : s≤5)
  unfold minor;omega

lemma slot_zone (v : N ≤ t+4) {s : ℕ} (u : s<6) : Zone t (slot nL t s) := by
  obtain ⟨l,p⟩ := H.slot_gap v u
  have b := (H.range v).2.2
  unfold gapEnd at b;exact ⟨l.le,by omega⟩

lemma ordered {i j : ℕ} (v : N ≤ i+4) (p : i<j) : major i ≤ minor j := by
  induction j, p using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    change major i ≤ major j
    have q := H.range (by omega : N ≤ j+4)
    omega

lemma unique {i j : ℕ} (v : N ≤ i+4) (w : N ≤ j+4) (a : Zone i k) (b : Zone j k) :
    i=j := by
  rcases lt_trichotomy i j with p|p|p
  · exact False.elim (a.2.not_ge ((H.ordered v p).trans b.1))
  · exact p
  · exact False.elim (b.2.not_ge ((H.ordered w p).trans a.1))

lemma ord_zone (v : N ≤ t+4) (a : Ord t k) : Zone t k :=
  ⟨(H.range v).2.1.le.trans a.1,a.2⟩

end Allocated
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma raw_r (r : Bool) (j i : ℕ) :
    (raw r j i).r=(side r j:ℝ)/(rawLabel r j i) := by
  by_cases hi : 3 ≤ i
  · rw [(inner_raw r j hi).1,(inner_raw r j hi).2];rfl
  interval_cases i <;> rfl

lemma row_r {j i : ℕ} (g : Good j) (v : i ≤ count j) :
    (row j i).r=1/(tag j i:ℝ) := by
  obtain ⟨r,k,l,rfl⟩ := g.views v
  obtain ⟨_,a,b⟩ := strip_view g r l
  change diskSize j _ = _
  rw [a,b,ballR,raw_r,size,one_div,←mul_div_assoc,inv_mul_cancel₀ (g.positive r).ne']

lemma allocated_corner {t s j : ℕ} (g : Good j) (a : s<6) (e : j=t+delay s) :
    corner j s ≤ count j ∧ tag j (corner j s)=slot nL t s := by
  have v := (code_slot a).2
  have l := g.long
  have h := strip_view g (placeSide s) (by omega : posIndex s+3 ≤ count j)
  obtain ⟨_,_,_,f⟩ := slot_at_end (placeSide s) v j
  unfold corner
  rw [h.2.2,f,code_inv a,show j-delay s=t by omega]
  unfold idx
  split <;> omega

lemma ordinary_idx {t k : ℕ} (g : Good t) (p : Ord t k) :
    ∃ i, i ≤ count t ∧ tag t i=k := by
  unfold Ord gapEnd major at p
  have u := g.2.1
  have e : k-nL t+3 ≤ count t := by unfold count;omega
  refine ⟨k-nL t,by omega,?_⟩
  rw [tag,if_pos e,(inner_raw false t (by omega : 3 ≤ k-nL t)).2]
  change nL t+(k-nL t)=k;omega

def SlotHit (N j i k : ℕ) :=
  ∃ t s, N ≤ t+4 ∧ s<6 ∧ j=t+delay s ∧ i=corner j s ∧ k=slot nL t s

namespace Allocated
variable {N i j k t s : ℕ} (H : Allocated N)
include H

lemma split (x : N ≤ j) (y : i ≤ count j) (z : tag j i=k) :
    (Ord j k ∧ k=nL j+i) ∨ SlotHit N j i k := by
  have g := H.g (by omega : N ≤ j+4)
  obtain ⟨r,l,w,rfl⟩ := g.views y
  rw [(strip_view g r w).2.2] at z
  by_cases p : 3 ≤ l
  · left
    rw [(inner_raw r j p).2] at z
    have a := g.2.1
    unfold Ord gapEnd major idx
    unfold count at *
    cases r
    · change nL j+l=k at z
      simp only [Bool.false_eq_true,if_false];omega
    · change nR j-l=k at z
      simp only [if_true];omega
  right
  obtain ⟨a,b,c,d⟩ := slot_at_end r (by omega : l<3) j
  have e := (code_slot a).1
  have f := H.1
  exact ⟨j-delay (sid r l),sid r l,by omega,a,by omega,by rw [corner,b,c],z.symm.trans d⟩

lemma ordinary_neq (a : N ≤ j) (b : Ord j k) (x : N ≤ t+4)
    (v : s<6) (e : k=slot nL t s) : False := by
  have p := H.ord_zone (by omega : N ≤ j+4) b
  have l := H.unique (by omega : N ≤ j+4) x p (e.symm ▸ H.slot_zone x v)
  subst t
  have := (H.slot_gap x v).2
  have z := b.1
  unfold gapEnd at z;omega

lemma hit_neq (a : N ≤ j) (b : Ord j k) {u l : ℕ} (v : SlotHit N u l k) : False := by
  obtain ⟨t,s,x,w,_,_,e⟩ := v
  exact H.ordinary_neq a b x w e

lemma hit_unique {u l : ℕ} (a : SlotHit N j i k) (b : SlotHit N u l k) : j=u ∧ i=l := by
  obtain ⟨t,s,x,w,p,q,e⟩ := a
  obtain ⟨t',s',x',w',p',q',e'⟩ := b
  have h := H.unique x x' (k:=k) (e.symm ▸ H.slot_zone x w) (e'.symm ▸ H.slot_zone x' w')
  subst t'
  have hs := (H.2.1 t x).2.1.injective (e.symm.trans e')
  subst s'
  rw [q,q',p,p'];exact ⟨rfl,rfl⟩

lemma tag_unique {u l : ℕ} (a : N ≤ j) (b : i ≤ count j) (c : N ≤ u)
    (d : l ≤ count u) (e : tag j i=tag u l) : j=u ∧ i=l := by
  rcases H.split a b e with ⟨p,h⟩|p <;> rcases H.split c d rfl with ⟨q,t⟩|q
  · have h₁ : N ≤ j+4 := by omega
    have h₂ : N ≤ u+4 := by omega
    have x := H.unique h₁ h₂ (H.ord_zone h₁ p) (H.ord_zone h₂ q)
    subst u;omega
  · exact (H.hit_neq a p q).elim
  · exact (H.hit_neq c q p).elim
  · exact H.hit_unique p q

lemma row_label (a : N ≤ j) (b : i ≤ count j) : (row j i).HasLabel (tag j i) := by
  refine ⟨?_,row_r (H.g (by omega : N ≤ j+4)) b⟩
  rcases H.split a b rfl with ⟨h,_⟩|⟨t,s,x,w,_,_,e⟩
  · have := h.1;unfold gapEnd at this;omega
  · rw [e];exact (H.range x).1.trans (H.slot_gap x w).1

end Allocated
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def holes (N : ℕ) : Finset ℕ :=
  (((Finset.Icc (N-4) N) ×ˢ Finset.range 6).filter
    (fun p : ℕ × ℕ => N ≤ p.1+delay p.2)).image (fun p => slot nL p.1 p.2)
def firstPart (N k : ℕ) := 0<k ∧ k < gapEnd N ∧ k ∉ holes N
def laterPart (N k : ℕ) := ∃ t, N<t ∧ spare t k

lemma holes_spec {N k : ℕ} :
    k ∈ holes N ↔ ∃ t s, N ≤ t+4 ∧ t ≤ N ∧ s<6 ∧ N ≤ t+delay s ∧ k=slot nL t s := by
  simp only [holes,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,
    Finset.mem_range,Prod.exists]
  constructor
  · rintro ⟨t,s,⟨⟨⟨p,q⟩,w⟩,v⟩,e⟩
    exact ⟨t,s,by omega,q,w,v,e.symm⟩
  · rintro ⟨t,s,p,q,w,v,e⟩
    exact ⟨t,s,⟨⟨⟨by omega,q⟩,w⟩,v⟩,e.symm⟩

lemma holes_card (N : ℕ) : (holes N).card ≤ 30 := by
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product,Finset.card_range,Nat.card_Icc]
  omega

namespace Allocated
variable {N k j s : ℕ} (H : Allocated N)
include H

lemma hole_bound (h : k ∈ holes N) : nL N < 2*k ∧ k+100 < nL N := by
  obtain ⟨t,s,a,b,c,_,rfl⟩ := holes_spec.mp h
  have low : slot nL (N-4) 0 ≤ slot nL t s := by
    rcases lt_or_eq_of_le (by omega : N-4 ≤ t) with e|e
    · have v : N ≤ N-4+4 := by omega
      exact ((H.slot_zone v (by decide : 0<6)).2.le.trans (H.ordered v e)).trans
        (H.slot_zone a c).1
    · rw [e];exact (H.2.1 t a).2.1.monotone (Nat.zero_le _)
  have up : slot nL t s ≤ slot nL N 5 := by
    rcases lt_or_eq_of_le b with e|e
    · exact ((H.slot_zone a c).2.le.trans (H.ordered a e)).trans
        (H.slot_zone (by omega : N ≤ N+4) (by decide : 5<6)).1
    · subst t;exact (H.2.1 N a).2.1.monotone (by omega)
  have x := H.2.2
  have y := (H.slot_gap (by omega : N ≤ N+4) (by decide : 5<6)).2
  omega

lemma above (a : N<j) : gapEnd N ≤ minor j :=
  ((H.range (by omega : N ≤ N+4)).2.2.le.trans (H.ordered (by omega) a))

lemma store (_v : N ≤ j+4) (p : s<6) (q : N ≤ j+delay s) : keep N (slot nL j s) := by
  obtain ⟨a,b⟩ := allocated_corner (H.g (by omega : N ≤ (j+delay s)+4)) p (t:=j) rfl
  exact ⟨_,_,q,a,b⟩

lemma low_tag (p : k < gapEnd N) : keep N k ↔ k ∈ holes N := by
  constructor
  · rintro ⟨t,i,a,b,e⟩
    rcases H.split a b e with ⟨c,_⟩ | ⟨j,s,h,l,u,_,z⟩
    · rcases a.eq_or_lt with rfl|m
      · exact (p.not_ge c.1).elim
      · exact (p.not_ge ((H.above m).trans (H.ord_zone (by omega) c).1)).elim
    have v : j ≤ N := by
      by_contra! g
      rw [z] at p
      exact p.not_ge ((H.above g).trans (H.slot_zone h l).1)
    exact holes_spec.mpr ⟨j,s,h,v,l,by omega,z⟩
  · intro a
    obtain ⟨t,s,h,_,v,q,rfl⟩ := holes_spec.mp a
    exact H.store h v q

lemma later_low (h : laterPart N k) : gapEnd N ≤ k := by
  obtain ⟨t,a,b⟩ := h
  exact (H.above a).trans b.1.1

lemma later_unique {t u : ℕ} (v : N<t) (w : N<u) (a : spare t k) (b : spare u k) :
    t=u := by
  have p := H.range (by omega : N ≤ t+4)
  have q := H.range (by omega : N ≤ u+4)
  exact H.unique (by omega) (by omega) (k:=k) ⟨a.1.1,a.1.2.trans p.2.2⟩
    ⟨b.1.1,b.1.2.trans q.2.2⟩

lemma later_neq (h : laterPart N k) : ¬keep N k := by
  obtain ⟨t,a,b⟩ := h
  rintro ⟨j,i,v,u,e⟩
  have z : N ≤ t+4 := by omega
  have l : Zone t k := ⟨b.1.1,b.1.2.trans (H.range z).2.2⟩
  rcases H.split v u e with ⟨f,_⟩|⟨d,s,r,x,_,_,w⟩
  · have t' := H.unique z (by omega : N ≤ j+4) l (H.ord_zone (by omega) f)
    subst j;exact b.1.2.not_ge f.1
  · have t' := H.unique z r l (w.symm ▸ H.slot_zone r x)
    subst d;exact b.2 s x w.symm

lemma covers {k : ℕ} (p : 0<k) : firstPart N k ∨ keep N k ∨ laterPart N k := by
  by_cases h : k < gapEnd N
  · by_cases e : k ∈ holes N
    · exact Or.inr (Or.inl ((H.low_tag h).mpr e))
    · exact Or.inl ⟨p,h,e⟩
  have U : ∃ j, N ≤ j ∧ k < major j := by
    have h' := (eventually_ge_atTop N).and
      ((right_len.goes fan_pos).eventually (eventually_gt_atTop (k+2)))
    obtain ⟨j,a,b⟩ := h'.exists
    exact ⟨j,a,by unfold major;omega⟩
  let j := Nat.find U
  obtain ⟨a,b⟩ := Nat.find_spec U
  change N ≤ j at a
  change k < major j at b
  right
  by_cases z : gapEnd j ≤ k
  · obtain ⟨i,v,e⟩ := ordinary_idx (H.g (by omega : N ≤ j+4)) (k:=k) ⟨z,b⟩
    exact Or.inl ⟨j,i,a,v,e⟩
  have w : N<j := by
    by_contra! g
    have e : j=N := by omega
    rw [e] at z; omega
  have y : minor j ≤ k := by
    by_contra! f
    exact (Nat.find_min U (show j-1<j by omega)) ⟨by omega,f⟩
  by_cases c : ∀ s, s<6 → slot nL j s≠k
  · exact Or.inr ⟨j,w,⟨y,by omega⟩,c⟩
  push Not at c
  obtain ⟨s,v,e⟩ := c
  exact Or.inl (e ▸ H.store (by omega : N ≤ j+4) v (by omega))

end Allocated
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/- Source for the finite locking argument (merged reduction, PR 321443)
https://github.com/lefttosolve2/open-math-agents/blob/84f9547302e4c81bd366c8eac5e65ce46b9f0c9b/reductions/mo-438764.R1.lean
This section adapts its compactness and finite
locking lemmas. We use arbitrary finite
types for the movable blocks, complex coordinates, and inward normals. -/
open Metric
lemma sphere_margin {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (F : Set (E → ℝ)) (hF : ∀ f ∈ F, Continuous f)
    (h : ∀ v : E, ‖v‖ = 1 → ∃ f ∈ F, 0 < f v) :
    ∃ e > 0, ∀ v : E, ‖v‖ = 1 → ∃ f ∈ F, e ≤ f v := by
  by_contra! contra
  have hw (n : ℕ) := contra (1/((n:ℝ)+1)) (by positivity)
  choose x hx hb using hw
  obtain ⟨v,hv,φ,hφ,hl⟩ := (isCompact_sphere (0:E) 1).tendsto_subseq
    (fun n => show x n ∈ sphere (0:E) 1 by simpa using hx n)
  obtain ⟨f,hf,hpos⟩ := h v (by simpa using hv)
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop
  exact hpos.not_ge (le_of_tendsto_of_tendsto' (((hF f hf).tendsto v).comp hl)
    z (fun j => (hb (φ j) f hf).le))

lemma contact_bound {x d : ℂ} {t : ℝ} (ht : 0 < t)
    (h : ‖x‖ ≤ ‖x+t • d‖) : -⟪x,d⟫_ℝ ≤ t*‖d‖^2/2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hs
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hs]

set_option maxHeartbeats 800000 in
lemma pin_finite {ι : Type} [Fintype ι] (p : ι → ℂ)
    (edge : ι → ι → Prop) (wall : ι → ℂ → Prop)
    (kill : ∀ v : ι → ℂ, (∀ i j, edge i j → 0 ≤ ⟪p i-p j,v i-v j⟫_ℝ) →
      (∀ i w, wall i w → 0 ≤ ⟪w,v i⟫_ℝ) → ∀ i, v i=0)
    (x : unitInterval → ι → ℂ) (hc : ∀ i, Continuous (fun t => x t i)) (hx : ∀ i, x 0 i=p i)
    (hs : ∀ t i j, edge i j → ‖p i-p j‖ ≤ ‖x t i-x t j‖)
    (hw : ∀ t i w, wall i w → 0 ≤ ⟪w,x t i-p i⟫_ℝ) :
    ∀ t i, x t i=p i := by
  classical
  let F : Set ((ι → ℂ) → ℝ) := {f |
    (∃ i j, edge i j ∧ f=fun v => -⟪p i-p j,v i-v j⟫_ℝ) ∨
    ∃ i w, wall i w ∧ f=fun v => -⟪w,v i⟫_ℝ}
  obtain ⟨e,he,hm⟩ := sphere_margin F (by
    rintro f (⟨i,j,_,rfl⟩|⟨i,w,_,rfl⟩)
    · exact (continuous_const.inner ((continuous_apply i).sub (continuous_apply j))).neg
    · exact (continuous_const.inner (continuous_apply i)).neg) (by
    intro v hv
    by_contra! hb
    have eq : v=0 := funext (kill v
      (fun i j h => neg_nonpos.mp (hb _ (Or.inl ⟨i,j,h,rfl⟩)))
      (fun i w h => neg_nonpos.mp (hb _ (Or.inr ⟨i,w,h,rfl⟩))))
    simp [eq] at hv)
  let Z := {s : unitInterval | x s=p}
  have hcx : Continuous x := continuous_pi hc
  have hz : IsClosed Z := isClosed_eq hcx continuous_const
  have eq : Z = {s | ‖x s-p‖ < e/2} := by
    ext s
    change x s=p ↔ ‖x s-p‖ < e/2
    refine ⟨fun h => by simp [h,he],?_⟩
    intro small
    by_contra hne
    let t := ‖x s-p‖
    have ht : 0<t := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let v := t⁻¹ • (x s-p)
    have hv : ‖v‖=1 := by simp [v,norm_smul,t,ht.ne']
    have htv : t • v=x s-p := by simp [v,smul_smul,ht.ne']
    have hd (i : ι) : t • v i=x s i-p i := congrFun htv i
    obtain ⟨f,hf,hl⟩ := hm v hv
    rcases hf with ⟨i,j,hij,rfl⟩|⟨i,w,hB,rfl⟩
    · have h : ‖p i-p j‖ ≤ ‖p i-p j+t • (v i-v j)‖ := by
        rw [show p i-p j+t • (v i-v j) = x s i-x s j by rw [smul_sub,hd,hd]; abel]
        exact hs s i j hij
      have hn : ‖v i-v j‖ ≤ 2 := by
        linarith [norm_sub_le (v i) (v j),norm_le_pi_norm v i,norm_le_pi_norm v j]
      have hn' : ‖v i-v j‖^2 ≤ 4 := by nlinarith [norm_nonneg (v i-v j)]
      change e ≤ -⟪p i-p j,v i-v j⟫_ℝ at hl
      change t < e/2 at small
      linarith only [mul_le_mul_of_nonneg_left hn' ht.le,contact_bound ht h,hl,small]
    · have h := hw s i w hB
      rw [← hd i,real_inner_smul_right] at h
      change e ≤ -⟪w,v i⟫_ℝ at hl
      exact (neg_pos.mp (he.trans_le hl)).not_ge (nonneg_of_mul_nonneg_right h ht)
  have ho : IsOpen Z := by
    rw [eq]
    exact isOpen_lt ((hcx.sub continuous_const).norm) continuous_const
  have hall := IsClopen.eq_univ (show IsClopen Z from ⟨hz,ho⟩) ⟨0,funext hx⟩
  intro t i
  have h : t ∈ Z := by rw [hall]; trivial
  exact congrFun h i

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- Close a set of already stationary disks under finite contact constraints.
Coordinates outside the chosen finite set do not enter the linear test. -/
lemma finite_closure (p : ℕ → ℂ) (r : ℕ → ℝ) (B : ℕ → ℂ → Prop)
    (x : unitInterval → ℕ → ℂ) (hc : ∀ i, Continuous (fun t => x t i)) (hx : ∀ i, x 0 i=p i)
    (hs : ∀ t i j, i≠j → r i+r j ≤ dist (x t i) (x t j))
    (hb : ∀ t i w, B i w → 0 ≤ ⟪w,x t i-p i⟫_ℝ) :
    let S := {i | ∀ t, x t i=p i}
    ∀ T : Set ℕ, T.Finite →
    (∀ v : ℕ → ℂ, (∀ i ∈ T, i ∈ S → v i=0) →
      (∀ i ∈ T, ∀ j ∈ T, i≠j → dist (p i) (p j)=r i+r j → 0 ≤ ⟪p i-p j,v i-v j⟫_ℝ) →
      (∀ i ∈ T, ∀ w, B i w → 0 ≤ ⟪w,v i⟫_ℝ) → ∀ i ∈ T, v i=0) → T ⊆ S := by
  classical
  intro S T hf test
  let _ : Fintype T := hf.fintype
  let edge := fun i j : T => i.val ≠ j.val ∧ dist (p i) (p j) = r i + r j
  let wall := fun (i : T) (w : ℂ) => i.val ∈ S ∨ B i w
  have eq := pin_finite (fun i : T => p i) edge wall (by
    intro v h k
    let V (i : ℕ) := if hi : i∈T then v ⟨i,hi⟩ else 0
    have hV (i : ℕ) (hi : i∈T) : V i=v ⟨i,hi⟩ := dif_pos hi
    have z := test V (by
      intro i hi hk
      rw [hV i hi]
      have g := k ⟨i,hi⟩ (-v ⟨i,hi⟩) (Or.inl hk)
      rw [inner_neg_left] at g
      exact real_inner_self_nonpos.mp (neg_nonneg.mp g)) (by
      intro i hi j hj hn he
      rw [hV i hi,hV j hj]
      exact h ⟨i,hi⟩ ⟨j,hj⟩ ⟨hn,he⟩) (by
      intro i hi w hw
      rw [hV i hi]
      exact k ⟨i,hi⟩ w (Or.inr hw))
    intro i
    simpa only [hV i i.property] using z i i.property)
    (fun t (i : T) => x t i) (fun i => hc i) (fun i => hx i)
    (fun t i j h => by
      rw [← dist_eq_norm, ←dist_eq_norm, h.2]
      exact hs t i j h.1)
    (fun t i w h => by
      rcases h with h|h
      · have hi : x t i=p i := h t
        simp [hi]
      · exact hb t i w h)
  exact fun i hi t => eq t ⟨i,hi⟩

open Metric

lemma half_space_ball {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w x : E} {b r : ℝ} (hr : 0≤r) :
    closedBall x r ⊆ {z : E | b ≤ ⟪w,z⟫_ℝ} ↔ b ≤ ⟪w,x⟫_ℝ-r*‖w‖ := by
  constructor
  · intro hs
    by_cases h : w=0
    · simpa [h] using (show b ≤ ⟪w,x⟫_ℝ from hs (mem_closedBall_self hr))
    have p := norm_pos_iff.mpr h
    have hy : x - (r/‖w‖) • w ∈ closedBall x r := by
      rw [mem_closedBall, dist_comm, dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr p.le), div_mul_cancel₀ _ p.ne']
    have hz : b ≤ ⟪w,x-(r/‖w‖) • w⟫_ℝ := hs hy
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      sq,←mul_assoc,div_mul_cancel₀ _ p.ne'] at hz
    exact hz
  · intro h z hz
    have d : ‖x-z‖ ≤ r := by rw [←dist_eq_norm,dist_comm]; exact hz
    have e := (real_inner_le_norm w (x-z)).trans (mul_le_mul_of_nonneg_left d (norm_nonneg w))
    rw [inner_sub_right] at e
    change b ≤ ⟪w,z⟫_ℝ
    linarith

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Metric

/- It is enough to exhibit bounded complex centers, supporting directions,
and a closure proof that reaches every index using only finite blocks. -/
set_option maxHeartbeats 1000000 in
lemma frame_of_blocks (p : ℕ → ℂ) (B : ℕ → ℂ → Prop) (R : ℝ)
    (bound : ∀ i, ‖p i‖+radius i ≤ R)
    (sep : ∀ i j, i≠j → radius i+radius j ≤ dist (p i) (p j))
    (walls : ∀ i w, B i w → ∀ j, ⟪w,p i⟫_ℝ-radius i*‖w‖ ≤ ⟪w,p j⟫_ℝ-radius j*‖w‖)
    (cover : ∀ S : Set ℕ,
      (∀ T : Set ℕ, T.Finite →
        (∀ v : ℕ → ℂ, (∀ i ∈ T, i ∈ S → v i=0) →
          (∀ i ∈ T, ∀ j ∈ T, i≠j → dist (p i) (p j)=radius i+radius j →
            0 ≤ ⟪p i-p j,v i-v j⟫_ℝ) →
          (∀ i ∈ T, ∀ w, B i w → 0 ≤ ⟪w,v i⟫_ℝ) → ∀ i ∈ T, v i=0) → T ⊆ S) →
      ∀ i, i ∈ S) :
    type_of% @OMA.S_mo_438764.main := by
  let E : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  let A := {z : ℕ × ℂ // B z.1 z.2}
  let L (z : A) := {x : Plane |
    ⟪z.val.2,p z.val.1⟫_ℝ-radius z.val.1*‖z.val.2‖ ≤ ⟪E z.val.2,x⟫_ℝ}
  let K := closedBall (0 : Plane) R ∩ (⋂ z : A, L z)
  have pos (i) : 0 ≤ radius i := by unfold radius; positivity
  have hc (z : A) : IsClosed (L z) := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hv (z : A) : Convex ℝ (L z) :=
    convex_halfSpace_ge (show IsLinearMap ℝ (fun x : Plane => ⟪E z.val.2,x⟫_ℝ) from
      ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩) _
  have hkc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_iInter hc)
  have hkv : Convex ℝ K := (convex_closedBall _ _).inter (convex_iInter hv)
  refine ⟨K,fun i => E (p i),hkc,hkv,⟨?_,?_⟩,?_⟩
  · intro i
    refine Set.subset_inter ?_ (Set.subset_iInter ?_)
    · intro x hx
      rw [mem_closedBall,dist_zero_right]
      have d : ‖x-E (p i)‖ ≤ radius i := by rw [← dist_eq_norm]; exact hx
      have b := norm_add_le (x-E (p i)) (E (p i))
      rw [sub_add_cancel,E.norm_map] at b
      linarith only [b,d,bound i]
    · intro z
      apply (half_space_ball (pos i)).mpr
      rw [E.inner_map_map,E.norm_map]
      exact walls _ _ z.property _
  · intro i j hn
    simpa only [E.isometry.dist_eq] using sep i j hn
  · intro f hf hp
    let x := fun t i => E.symm (f t i)
    have hcx (i : ℕ) : Continuous (fun t => x t i) :=
      E.symm.continuous.comp ((continuous_apply i).comp f.continuous)
    have hx (i) : x 0 i = p i := by simp [x,hf]
    have hs (t i j) (hn : i≠j) : radius i+radius j ≤ dist (x t i) (x t j) := by
      simpa only [x,E.symm.isometry.dist_eq] using (hp t).2 i j hn
    have hw (t i w) (h : B i w) : 0 ≤ ⟪w,x t i-p i⟫_ℝ := by
      let z : A := ⟨(i,w),h⟩
      have u : closedBall (f t i) (radius i) ⊆ L z :=
        fun _ h' => mem_iInter.mp (((hp t).1 i) h').2 z
      have b := (half_space_ball (pos i)).mp u
      change ⟪w,p i⟫_ℝ-radius i*‖w‖ ≤ ⟪E w,f t i⟫_ℝ-radius i*‖E w‖ at b
      have ej : f t i=E (x t i) := (E.apply_symm_apply _).symm
      rw [ej,E.inner_map_map,E.norm_map] at b
      rw [inner_sub_right]
      linarith only [b]
    have he := cover _ (finite_closure p radius B x hcx hx hs hw)
    intro t
    funext i
    exact E.symm_apply_eq.mp (show x t i = p i from he i t)

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- A layout represents each prescribed label exactly once. Separation is
recorded independently, so it is easy to combine disjoint constructions. -/
structure Layout (S : Set Disk) (p : ℕ → Prop) : Prop where
  tag : ∀ D ∈ S, ∃ k, p k ∧ D.HasLabel k
  onto : ∀ k, p k → ∃ D ∈ S, D.HasLabel k
  unique : ∀ D ∈ S, ∀ E ∈ S, ∀ k, D.HasLabel k → E.HasLabel k → D=E
  apart : ∀ D ∈ S, ∀ E ∈ S, D≠E → D.Apart E

namespace Layout
variable {S T : Set Disk} {p q : ℕ → Prop}

lemma pos (h : Layout S p) {D : Disk} (w : D ∈ S) : 0 < D.r := by
  obtain ⟨_,_,v⟩ := h.tag _ w; exact v.pos

lemma label (h : Layout S p) {D : Disk} {k : ℕ} (w : D ∈ S) (v : D.HasLabel k) : p k := by
  obtain ⟨l,u,t⟩ := h.tag _ w; exact t.unique v ▸ u

lemma change (h : Layout S p) (f : ∀ k, p k ↔ q k) : Layout S q := by
  have e : p=q := funext (fun k => propext (f k))
  rw [←e];exact h

lemma union (h : Layout S p) (t : Layout T q)
    (d : ∀ k, p k → q k → False) (a : ∀ D ∈ S, ∀ E ∈ T, D.Apart E) :
    Layout (S ∪ T) (fun k => p k ∨ q k) := by
  constructor
  · rintro D (v|w)
    · obtain ⟨k,b,c⟩ := h.tag _ v;exact ⟨k,Or.inl b,c⟩
    · obtain ⟨k,b,c⟩ := t.tag _ w;exact ⟨k,Or.inr b,c⟩
  · rintro k (v|w)
    · obtain ⟨D,b,c⟩ := h.onto _ v;exact ⟨D,Or.inl b,c⟩
    · obtain ⟨D,b,c⟩ := t.onto _ w;exact ⟨D,Or.inr b,c⟩
  · rintro D (v|v) E (w|w) k l r
    · exact h.unique D v E w k l r
    · exact (d k (h.label v l) (t.label w r)).elim
    · exact (d k (h.label w r) (t.label v l)).elim
    · exact t.unique D v E w k l r
  · rintro D (v|v) E (w|w) e
    · exact h.apart D v E w e
    · exact a D v E w
    · exact (a E w D v).symm
    · exact t.apart D v E w e

lemma iUnion {ι : Type} {U : ι → Set Disk} {P : ι → ℕ → Prop}
    (h : ∀ i, Layout (U i) (P i))
    (d : ∀ i j k, P i k → P j k → i=j)
    (a : ∀ i j, i≠j → ∀ D ∈ U i, ∀ E ∈ U j, D.Apart E) :
    Layout (⋃ i, U i) (fun k => ∃ i, P i k) := by
  constructor
  · intro D v
    obtain ⟨i,u⟩ := mem_iUnion.mp v
    obtain ⟨k,b,c⟩ := (h i).tag _ u
    exact ⟨k,⟨i,b⟩,c⟩
  · rintro k ⟨i,t⟩
    obtain ⟨D,v,z⟩ := (h i).onto k t
    exact ⟨D,mem_iUnion.mpr ⟨i,v⟩,z⟩
  · intro D v E w k l r
    obtain ⟨i,u⟩ := mem_iUnion.mp v
    obtain ⟨j,t⟩ := mem_iUnion.mp w
    have e := d i j k ((h i).label u l) ((h j).label t r)
    subst j;exact (h i).unique _ u _ t _ l r
  · intro D v E w e
    obtain ⟨i,u⟩ := mem_iUnion.mp v
    obtain ⟨j,t⟩ := mem_iUnion.mp w
    by_cases f : i=j
    · subst j; exact (h i).apart D u E t e
    · exact a i j f D u E t

lemma listing {ι : Type} (U : ι → Disk) (z : ι → ℕ)
    (h : ∀ i, (U i).HasLabel (z i)) (q : Function.Injective z)
    (a : ∀ i j, i≠j → (U i).Apart (U j)) :
    Layout (Set.range U) (fun k => ∃ i, z i=k) := by
  constructor
  · rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,h i⟩
  · rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,h i⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ k f g
    exact congrArg U (q (((h i).unique f).trans ((h j).unique g).symm))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    exact a i j (fun x => e (congrArg U x))

end Layout

def Wall (C : Set Disk) (D : Disk) (w : ℂ) := ∀ E ∈ C, D.Proj w ≤ E.Proj w

structure Feasible (C S T : Set Disk) (v : Disk → ℂ) : Prop where
  prior : ∀ D ∈ T, D ∈ S → v D=0
  edge : ∀ D ∈ T, ∀ E ∈ T, D.Touch E → D.Allows E (v D) (v E)
  wall : ∀ D ∈ T, ∀ w, Wall C D w → 0 ≤ ⟪w,v D⟫_ℝ

def Stable (C S : Set Disk) :=
  ∀ T : Set Disk, T.Finite → T ⊆ C →
    (∀ v, Feasible C S T v → ∀ D ∈ T, v D=0) → T ⊆ S

lemma Feasible.restrict {C S T U : Set Disk} {v : Disk → ℂ}
    (h : Feasible C S T v) (e : U ⊆ T) : Feasible C S U v :=
  ⟨fun D hd => h.prior D (e hd),fun D hd E he => h.edge D (e hd) E (e he),
    fun D hd => h.wall D (e hd)⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- A formulation using disks rather than their indices. In the final
frame one can use every supporting line of the packing. -/
lemma frame_of_layout {C : Set Disk} (h : Layout C (fun k => 0<k))
    (b : ∃ R, ∀ D ∈ C, ‖D.z‖+D.r ≤ R)
    (q : ∀ S, Stable C S → C ⊆ S) :
    type_of% @OMA.S_mo_438764.main := by
  classical
  obtain ⟨R,hR⟩ := b
  choose D hD d using fun i : ℕ => h.onto (i+1) (by omega)
  have sur : ∀ E ∈ C, ∃ i, D i=E := by
    intro E v
    obtain ⟨k,p,w⟩ := h.tag E v
    refine ⟨k-1,h.unique _ (hD _) _ v k ?_ w⟩
    have x := d (k-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤k)] at x
  have inj : Function.Injective D := by
    intro i j e
    have x : (D i).HasLabel (j+1) := e.symm ▸ d j
    exact Nat.succ.inj ((d i).unique x)
  have r (i : ℕ) : radius i=(D i).r := by
    rw [(d i).2];simp [radius]
  apply frame_of_blocks (fun i => (D i).z) (fun i => Wall C (D i)) R
  · intro i;rw [r]; exact hR _ (hD _)
  · intro i j v
    rw [r,r]
    exact h.apart _ (hD i) _ (hD j) (inj.ne v)
  · intro i w e j
    rw [r,r]
    exact e _ (hD j)
  intro S a i
  have s : Stable C (D '' S) := by
    intro T ht t b
    have f := ht.preimage inj.injOn
    have g : D ⁻¹' T ⊆ S := by
      apply a _ f
      intro u old edge wall
      let v := fun E => u (Function.invFun D E)
      have id (i : ℕ) : v (D i)=u i := congrArg u (Function.leftInverse_invFun inj i)
      have k : Feasible C (D '' S) T v := by
        constructor
        · rintro E w ⟨j,hj,rfl⟩
          rw [id];exact old j w hj
        · intro E w F x y
          obtain ⟨j,rfl⟩ := sur _ (t w)
          obtain ⟨l,rfl⟩ := sur _ (t x)
          rw [id,id]
          by_cases hj : j=l
          · subst l;simp [Disk.Allows]
          exact edge j w l x hj (by rw [r,r];exact y)
        · intro E w z m
          obtain ⟨j,rfl⟩ := sur _ (t w)
          rw [id]; exact wall j w z m
      intro j hj
      rw [←id];exact b v k _ hj
    intro E he
    obtain ⟨j,rfl⟩ := sur _ (t he)
    exact ⟨j,g he,rfl⟩
  obtain ⟨j,hj,e⟩ := q _ s (hD i)
  exact (inj e) ▸ hj

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def slice (j : ℕ) : Set Disk := row j '' Set.Iic (count j)
def tower (N : ℕ) : Set Disk := {D | ∃ j i, N ≤ j ∧ i ≤ count j ∧ row j i=D}

lemma slice_finite (j : ℕ) : (slice j).Finite := (finite_Iic _).image _
lemma row_mem {j i : ℕ} (h : i ≤ count j) : row j i ∈ slice j := ⟨i,h,rfl⟩
lemma pel_mem {j i : ℕ} (g : Good j) (r : Bool) (h : i+3 ≤ count j) : pel r j i ∈ slice j :=
  ⟨idx r j i,show idx r j i ≤ count j by unfold idx;split <;> omega,row_view g r h⟩
lemma slice_sub {j N : ℕ} (h : N ≤ j) : slice j ⊆ tower N := by
  rintro _ ⟨i,u,rfl⟩; exact ⟨j,i,h,u,rfl⟩

lemma tower_layout : ∀ᶠ N in atTop, Layout (tower N) (keep N) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 row_apart
  filter_upwards [allocated,stack_apart,eventually_ge_atTop K] with N H h v
  constructor
  · rintro _ ⟨j,i,g,a,rfl⟩
    exact ⟨_,⟨j,i,g,a,rfl⟩,H.row_label g a⟩
  · rintro _ ⟨j,i,g,a,rfl⟩
    exact ⟨_,⟨j,i,g,a,rfl⟩,H.row_label g a⟩
  · rintro _ ⟨j,i,u,p,rfl⟩ _ ⟨l,k,w,q,rfl⟩ n a b
    obtain ⟨rfl,rfl⟩ := H.tag_unique u p w q
      (((H.row_label u p).unique a).trans ((H.row_label w q).unique b).symm)
    rfl
  · rintro _ ⟨j,i,u,p,rfl⟩ _ ⟨l,k,w,q,rfl⟩ n
    rcases lt_trichotomy j l with e|rfl|e
    · exact (h _ _ _ _ u e q p).symm
    · exact hK j (by omega) i k p q (fun x => n (congrArg (row j) x))
    · exact h _ _ _ _ w e p q

def TopWalls (C : Set Disk) (N : ℕ) :=
  ∀ r j, N ≤ j → Wall C (tipDisk r j) (wallV r (wallAt N r j))

lemma tower_walls : ∀ᶠ N in atTop, TopWalls (tower N) N := by
  filter_upwards [strip_walls] with N h
  rintro r j v _ ⟨l,k,w,u,rfl⟩
  exact h r j l k v w u

variable {N j : ℕ} {C S T : Set Disk} {v : Disk → ℂ}
lemma Feasible.bars (h : Feasible C S T v) (x : slice j ⊆ T) : HasBars j v :=
  fun _ _ a b e => h.edge _ (x (row_mem b)) _ (x (row_mem a)) e

lemma Feasible.tips (h : Feasible C S T v) (x : slice j ⊆ T)
    (g : Good j) (a : TopWalls C N) (l : N ≤ j) : HasTips N j v := by
  intro r
  have k := g.long
  exact h.wall _ (x (pel_mem g r (by omega : 0+3 ≤ count j))) _ (a r j l)

lemma tower_reaction (r : Bool) : ∀ᶠ j in atTop, ∀ N, N<j → ∀ v : Disk → ℂ,
    v (pel r (j-1) 10)=0 →
    (pel r j 1).Allows (pel r (j-1) 10) (v (pel r j 1)) (v (pel r (j-1) 10)) →
    0 ≤ work N j v r := by
  filter_upwards [allowed_ends r,size_pos r,strain_positive r,strain_contact r] with j a b c e
  intro N hn v p q
  rw [Disk.Allows,p,sub_zero] at q
  have t : (pel r j 1).z-(pel r (j-1) 10).z=
      (size r j*(strain r j).im:ℝ) • transport r j ⟨bearing r j,1⟩ := by
    rw [Complex.real_smul];exact e
  rw [t,real_inner_smul_left] at q
  rw [work,credit,drive,if_neg hn.ne']
  exact mul_nonneg (a N).vpos.le (nonneg_of_mul_nonneg_right q (mul_pos b c))

def Rests (C : Set Disk) (N : ℕ) :=
  ∀ S, Stable C S → slice N ⊆ S → tower N ⊆ S

lemma supported_tower :
    ∀ᶠ N in atTop, ∀ C, tower N ⊆ C → TopWalls C N → Rests C N := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (good.and (locked.and
    ((eventually_all.mpr contact_eq).and (eventually_all.mpr tower_reaction))))
  filter_upwards [eventually_ge_atTop K] with N hn
  intro C c a S s init
  have u (j : ℕ) (p : N ≤ j) : slice j ⊆ S := by
    induction j,p using Nat.le_induction with
    | base => exact init
    | succ j p ih =>
      let T := slice j ∪ slice (j+1)
      have l : slice (j+1) ⊆ T := subset_union_right
      have w : slice j ⊆ T := subset_union_left
      have g := (hK j (by omega)).1
      obtain ⟨b,z,q,d⟩ := hK (j+1) (by omega)
      refine l.trans (s T ((slice_finite _).union (slice_finite _))
        (union_subset ((slice_sub p).trans c) ((slice_sub (by omega : N ≤ j+1)).trans c)) ?_)
      intro v h
      have m : ∀ D ∈ slice j, v D=0 := fun D u => h.prior D (w u) (ih u)
      have t (r : Bool) : 0 ≤ work N (j+1) v r := by
        have y := g.long
        have x := b.long
        have v₀ := pel_mem g r (by omega : 10+3 ≤ count j)
        have v₁ := pel_mem b r (by omega : 1+3 ≤ count (j+1))
        exact d r N (by omega) v (m _ v₀) (h.edge _ (l v₁) _ (w v₀) (q r))
      have y := (z N v (h.bars l) (h.tips l b a (by omega))).2 (t false) (t true)
      rintro D (f|⟨i,u,rfl⟩)
      · exact m D f
      · exact y _ u
  rintro D ⟨j,i,p,v,rfl⟩
  exact u j p (row_mem v)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def hub (u : ℂ) : Disk := ⟨u,1⟩
def peak (u w : ℂ) (D : Disk) := ⟪w,D.z-u⟫_ℝ+D.r
def Arc (a b : ℝ) (w : ℂ) := ‖w‖=1 ∧ w.im<0 ∧ a<w.re ∧ w.re<b
def Off (u : ℂ) (a b : ℝ) (D : Disk) := ∀ w, Arc a b w → peak u w D ≤ 1
def Sector (u : ℂ) (a b : ℝ) (D : Disk) :=
  ∀ w : ℂ, ‖w‖=1 → 1 ≤ peak u w D → Arc a b w

lemma Arc.mono {a b c d : ℝ} {w : ℂ} (h : Arc a b w) (u : c≤a) (v : b≤d) : Arc c d w :=
  ⟨h.1,h.2.1,u.trans_lt h.2.2.1,h.2.2.2.trans_le v⟩

lemma peak_hub (u w : ℂ) : peak u w (hub u)=1 := by simp [peak,hub]

lemma peak_wall {C : Set Disk} {D : Disk} {u w : ℂ} (p : ‖w‖=1)
    (h : ∀ E ∈ C, peak u w E ≤ peak u w D) : Wall C D (-w) := by
  intro E t
  have e := h E t
  simp only [Disk.Proj,minProj,norm_neg,p,inner_neg_left,mul_one]
  simp only [peak,inner_sub_right] at e
  linarith only [e]

lemma normed_wall {C : Set Disk} {D : Disk} {u w : ℂ} (p : 0<‖w‖)
    (h : Wall C D w) (E : Disk) (v : E∈C) :
    peak u (-facing w) E ≤ peak u (-facing w) D := by
  have a := h E v
  simp only [Disk.Proj,minProj] at a
  rw [peak,peak,inner_neg_left,inner_neg_left,inner_sub_right,inner_sub_right,
    facing,div_eq_inv_mul,←ofReal_inv,←Complex.real_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left]
  field_simp
  linarith only [a]

lemma peak_extend {C S : Set Disk} {a b : ℝ} {D : Disk} {u w : ℂ} (e : hub u ∈ S)
    (p : Wall S D w)
    (t : ∀ E ∈ C, E ∉ S → Sector u a b E)
    (v : ¬Arc a b (-facing w)) : Wall C D w := by
  by_cases n : w=0
  · subst w;intro E _;simp [Disk.Proj,minProj]
  have m := norm_pos_iff.mpr n
  have d := normed_wall (u:=u) m p (hub u) e
  rw [peak_hub] at d
  intro E he
  by_cases x : E ∈ S
  · exact p E x
  have z : peak u (-facing w) E ≤ peak u (-facing w) D :=
    (le_of_not_ge (fun g => v (t E he x _ (by rw [norm_neg,face_unit n]) g))).trans d
  simp only [peak,inner_neg_left,inner_sub_right,facing,div_eq_inv_mul,←ofReal_inv,
    ←Complex.real_smul,real_inner_smul_left] at z
  field_simp at z
  unfold Disk.Proj minProj; linarith only [z]

lemma radial_norm {z : ℂ} (p : z≠0) : ⟪facing z,z⟫_ℝ=‖z‖ := by
  rw [facing,div_eq_inv_mul,←ofReal_inv,←Complex.real_smul,real_inner_smul_left,
    real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr p)]

lemma split_by_arc {u : ℂ} {a b : ℝ} {D E : Disk}
    (uD : (hub u).Apart D) (p : 0<D.r) (d : Sector u a b D) (e : Off u a b E) :
    D.Apart E := by
  have l : 1+D.r ≤ ‖D.z-u‖ := by
    change 1+D.r ≤ dist u D.z at uD
    rwa [dist_comm,dist_eq_norm] at uD
  have z : D.z-u≠0 := norm_pos_iff.mp (by linarith)
  have f := face_unit z
  have g := radial_norm z
  have h := e _ (d _ f (by unfold peak;rw [g];linarith))
  have t := real_inner_le_norm (facing (D.z-u)) ((D.z-u)-(E.z-u))
  rw [f,one_mul,inner_sub_right,g,sub_sub_sub_cancel_right] at t
  unfold peak at h
  rw [Disk.Apart,dist_eq_norm];linarith only [h,l,t]

lemma sector_off {u : ℂ} {a b c d : ℝ} {D : Disk} (h : Sector u a b D)
    (p : b≤c ∨ d≤a) : Off u c d D := by
  intro w t
  by_contra! e
  have z := h w t.1 e.le
  rcases p with f|f <;> linarith only [t.2.2.1,t.2.2.2,z.2.2.1,z.2.2.2,f]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

/-- The support of each disk exceeds the support of the central unit disk
only within the assigned interval of directions. -/
structure Patch (u : ℂ) (a b : ℝ) (p : ℕ → Prop) (S : Set Disk) : Prop where
  layout : Layout S p
  central : ∀ D ∈ S, (hub u).Apart D
  region : ∀ D ∈ S, Sector u a b D
  bound : ∀ D ∈ S, ‖D.z-u‖+D.r ≤ 3
  stops : ∀ C T : Set Disk, S ⊆ C → hub u ∈ C → Stable C T → hub u ∈ T →
    (∀ E ∈ C, E ∉ S → Off u a b E) → S ⊆ T

def Can (u : ℂ) (a b : ℝ) (p : ℕ → Prop) := ∃ S, Patch u a b p S

namespace Can
variable {u : ℂ} {a b c d : ℝ} {p q : ℕ → Prop}

lemma mono (h : Can u a b p) (l : c≤a) (r : b≤d) : Can u c d p := by
  obtain ⟨S,t⟩ := h
  refine ⟨S,t.layout,t.central,fun D w z g v => (t.region D w z g v).mono l r,
    t.bound,?_⟩
  exact fun C T f y s v e =>
    t.stops C T f y s v (fun E h k w g => e E h k w (g.mono l r))

lemma change (h : Can u a b p) (g : ∀ k, p k ↔ q k) : Can u a b q := by
  rw [show q=p by exact (funext fun k => propext (g k)).symm];exact h

lemma empty (u : ℂ) (a b : ℝ) {p : ℕ → Prop} (h : ∀ i, ¬p i) : Can u a b p := by
  have t : Layout ∅ p :=
    ⟨fun _ v => v.elim,fun i v => (h i v).elim,fun _ v => v.elim,fun _ v => v.elim⟩
  exact ⟨∅,t,fun _ v => v.elim,fun _ v => v.elim,fun _ v => v.elim,
    fun _ _ _ _ _ _ _ => empty_subset _⟩

lemma join (A : Can u a b p) (B : Can u b c q) (g : a≤b) (z : b≤c)
    (v : ∀ k, p k → q k → False) :
    Can u a c (fun k => p k ∨ q k) := by
  obtain ⟨S,h⟩ := A
  obtain ⟨T,t⟩ := B
  refine ⟨S ∪ T,h.layout.union t.layout v ?_,?_,?_,?_,?_⟩
  · exact fun D hd E he => split_by_arc (h.central _ hd) (h.layout.pos hd)
      (h.region _ hd) (sector_off (t.region _ he) (Or.inr le_rfl))
  · rintro D (w|w)
    · exact h.central D w
    · exact t.central D w
  · rintro D (w|w) y p r
    · exact (h.region _ w y p r).mono le_rfl z
    · exact (t.region _ w y p r).mono g le_rfl
  · rintro D (w|w)
    · exact h.bound D w
    · exact t.bound D w
  · intro C L k y s m e
    apply union_subset
    · refine h.stops C L (subset_union_left.trans k) y s m ?_
      intro D hd f
      by_cases q : D ∈ T
      · exact sector_off (t.region D q) (Or.inr le_rfl)
      exact fun w r => e D hd (by simp [f,q]) w (r.mono le_rfl z)
    · refine t.stops C L (subset_union_right.trans k) y s m ?_
      intro D hd f
      by_cases q : D ∈ S
      · exact sector_off (h.region D q) (Or.inl le_rfl)
      exact fun w r => e D hd (by simp [f,q]) w (r.mono g le_rfl)

lemma combine {ι : Type} {L R : ι → ℝ} {P : ι → ℕ → Prop}
    (h : ∀ i, Can u (L i) (R i) (P i))
    (w : ∀ i, a ≤ L i ∧ R i ≤ b)
    (s : ∀ i j, i ≠ j → R i ≤ L j ∨ R j ≤ L i)
    (f : ∀ i j k, P i k → P j k → i=j) :
    Can u a b (fun k => ∃ i, P i k) := by
  choose S H using h
  refine ⟨⋃ i, S i,Layout.iUnion (fun i => (H i).layout) f ?_,?_,?_,?_,?_⟩
  · intro i j d D p E q
    exact split_by_arc ((H i).central _ p) ((H i).layout.pos p) ((H i).region _ p)
      (sector_off ((H j).region _ q) (s j i d.symm))
  · intro D t
    obtain ⟨i,v⟩ := mem_iUnion.mp t
    exact (H i).central D v
  · intro D t z p r
    obtain ⟨i,v⟩ := mem_iUnion.mp t
    exact ((H i).region D v z p r).mono (w i).1 (w i).2
  · intro D t
    obtain ⟨i,v⟩ := mem_iUnion.mp t
    exact (H i).bound D v
  · intro C T g y t z e
    apply iUnion_subset
    intro i
    refine (H i).stops C T ((subset_iUnion _ i).trans g) y t z ?_
    intro E he v
    by_cases b : E ∈ ⋃ j, S j
    · obtain ⟨j,u⟩ := mem_iUnion.mp b
      exact sector_off ((H j).region _ u) (s j i (by rintro rfl;contradiction))
    exact fun z d => e E he b z (d.mono (w i).1 (w i).2)

end Can

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex

lemma directional {C S : Set Disk} {D : Disk} {a b : ℝ} {u w : ℂ}
    (_i : D ∈ S) (v : Sector u a b D) (o : ∀ E ∈ C, E ∉ S → Off u a b E)
    (l : 1 ≤ peak u w D) (n : ‖w‖=1)
    (t : ∀ E ∈ S, peak u w E ≤ peak u w D) :
    Wall C D (-w) := by
  apply peak_wall (u:=u) n
  intro E e
  by_cases q : E ∈ S
  · exact t _ q
  · exact (o E e q w (v w n l)).trans l

lemma facing_dot {z : ℂ} (_p : z≠0) (w : ℂ) :
    ⟪facing z,w⟫_ℝ=‖z‖⁻¹*⟪z,w⟫_ℝ := by
  rw [facing,div_eq_inv_mul,←ofReal_inv,←Complex.real_smul,real_inner_smul_left]

lemma continuous_facing {z : ℂ} (p : z≠0) : ContinuousAt facing z := by
  unfold facing
  exact continuousAt_id.div (continuousAt_id.norm.ofReal)
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p))

/-- A guard uniquely supports its own radial direction among the finitely
many disks of the row. A slight tilt in any proposed direction of motion
contradicts the contact with the central disk. -/
lemma guard_still {C S U T : Set Disk} {D : Disk} {a b : ℝ} {u : ℂ} {v : Disk → ℂ}
    (f : S.Finite) (s : D ∈ S) (z : Sector u a b D) (p : 0<D.r)
    (old : hub u ∈ U) (m : hub u ∈ T) (d : D ∈ T)
    (o : ∀ E ∈ C, E ∉ S → Off u a b E)
    (e : D.Touch (hub u))
    (q : ∀ E ∈ S, E≠D → peak u (facing (D.z-u)) E < peak u (facing (D.z-u)) D)
    (h : Feasible C U T v) : v D=0 := by
  have r : ‖D.z-u‖=D.r+1 := by rw [←dist_eq_norm];exact e
  have nz := norm_pos_iff.mp (show 0<‖D.z-u‖ by linarith)
  have w : 1 < peak u (facing (D.z-u)) D := by rw [peak,radial_norm nz];linarith
  have t (E : Disk) : ContinuousAt (fun y => peak u (facing y) E) (D.z-u) :=
    ((continuous_facing nz).inner continuousAt_const).add continuousAt_const
  have g : ∀ᶠ y in 𝓝 (D.z-u), ∀ E ∈ S, peak u (facing y) E ≤ peak u (facing y) D := by
    refine (eventually_all_finite f).mpr (fun E he => ?_)
    by_cases a : E=D
    · subst E;exact Eventually.of_forall (fun _ => le_rfl)
    exact ((t E).eventually_lt (t D) (q E he a)).mono (fun _ h => h.le)
  let x (l : ℝ) := D.z-u+l • v D
  have tx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (D.z-u)) := by
    have l : Continuous x := by unfold x;fun_prop
    have y : x 0=D.z-u := by simp [x]
    exact y ▸ (l.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
  have pos : ∀ᶠ l in 𝓝[>] (0:ℝ), 0<l := self_mem_nhdsWithin
  obtain ⟨l,hl,ne,rw',hg⟩ := (pos.and
    ((tx.eventually_ne nz).and ((tx.eventually ((t D).eventually (lt_mem_nhds w))).and
    (tx.eventually g)))).exists
  have wall := h.wall D d _ (directional s z o (le_of_lt rw') (face_unit ne) hg)
  have bar := h.edge D d (hub u) m e
  rw [Disk.Allows,h.prior _ m old,sub_zero] at bar
  rw [inner_neg_left,neg_nonneg,facing_dot ne] at wall
  have a' := nonpos_of_mul_nonpos_right wall (inv_pos.mpr (norm_pos_iff.mpr ne))
  unfold x at a'
  rw [inner_add_left,real_inner_smul_left] at a'
  by_contra n
  have i := mul_pos (show 0<l from hl) (real_inner_self_pos.mpr n)
  exact (not_lt_of_ge a') (add_pos_of_nonneg_of_pos bar i)

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def turn (x : ℝ) : ℂ := ⟨-√(1-x^2),-x⟩
def outDir (x : ℝ) := turn x*I
def smallDisk (u : ℂ) (x H l r : ℝ) : Disk :=
  ⟨u+turn x*(⟨l,H-r⟩:ℂ),r⟩

lemma turn_norm {x : ℝ} (l : 0≤x) (r : x≤0.3) : ‖turn x‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_xy];simp only [turn,neg_sq,Real.sq_sqrt (by nlinarith : 0≤1-x^2)];ring

lemma out_coords {x : ℝ} (l : 0≤x) (r : x≤0.3) :
    ‖outDir x‖=1 ∧ (outDir x).re=x ∧ (outDir x).im < -0.9 := by
  refine ⟨by rw [outDir,norm_mul,turn_norm l r,norm_I,mul_one],?_,?_⟩
  · simp [outDir,turn]
  · simp only [outDir,turn,mul_im,I_re,I_im,mul_one,mul_zero,add_zero,neg_lt_neg_iff]
    have h := Real.sq_sqrt (by nlinarith : 0 ≤ 1-x^2)
    nlinarith [Real.sqrt_nonneg (1-x^2)]

lemma circle_sq (w z : ℂ) :
    ‖w-z‖^2=‖w‖^2+‖z‖^2-2*⟪w,z⟫_ℝ := by
  rw [norm_sq_xy,norm_sq_xy,norm_sq_xy,inner_xy,sub_re,sub_im];ring

lemma patch_zone {u : ℂ} {x H l r t : ℝ}
    (x₀ : 0≤x) (x₁ : x≤0.3) (a : 0<t) (b : t≤0.01)
    (p : 1≤H) (q : H≤1+2*t^2) (y : |l|≤3*t) (f : 0<r) (g : r≤t^2) :
    Sector u (x-10*t) (x+10*t) (smallDisk u x H l r) ∧
    ‖(smallDisk u x H l r).z-u‖+(smallDisk u x H l r).r ≤ 3 := by
  let D := smallDisk u x H l r
  have d : D.z-u=turn x*(⟨l,H-r⟩:ℂ) := add_sub_cancel_left _ _
  have k := turn_norm x₀ x₁
  have w : 0 < H-r := by nlinarith
  have L : l^2 ≤ (3*t)^2 := sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0<3*t)];exact y)
  have R : (H-r)^2 ≤ (1+2*t^2)^2 :=
    (sq_le_sq₀ w.le (by positivity)).mpr (by linarith)
  have e : ‖D.z-u‖^2 ≤ 1+15*t^2 := by
    rw [d,norm_mul,k,one_mul,norm_sq_xy]
    dsimp
    nlinarith only [R,L,mul_le_mul_of_nonneg_left
      (show t^2 ≤ 0.01 by nlinarith) (sq_nonneg t)]
  have o : ‖D.z-u-outDir x‖ ≤ 4*t := by
    rw [d,outDir,←mul_sub,norm_mul,k,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_xy,sub_re,sub_im,I_re,I_im]
    dsimp
    have r' : (H-r-1)^2 ≤ t^2 := sq_le_sq.mpr (by
      rw [abs_of_pos a]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
    nlinarith only [L,r',sq_nonneg t]
  refine ⟨?_,?_⟩
  · intro v hv he
    change 1≤⟪v,D.z-u⟫_ℝ+r at he
    have c : ‖v-(D.z-u)‖ ≤ 5*t := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [circle_sq,hv];nlinarith only [e,he,g,sq_nonneg t]
    have d' : ‖v-outDir x‖ ≤ 9*t := by
      have i := dist_triangle v (D.z-u) (outDir x)
      simp only [dist_eq_norm] at i
      linarith
    have m := abs_le.mp ((abs_re_le_norm _).trans d')
    have n := (im_le_norm _).trans d'
    obtain ⟨_,z,j⟩ := out_coords x₀ x₁
    rw [sub_re,z] at m;rw [sub_im] at n
    exact ⟨hv,by linarith,by linarith,by linarith⟩
  · change ‖D.z-u‖+r ≤ 3
    have hh : ‖D.z-u‖ ≤ 2 := by nlinarith only [e,a,b]
    nlinarith only [hh,a,b,g]

lemma peak_top {x : ℝ} (p : 0≤x) (q : x≤0.3) (u : ℂ) (H l r : ℝ) :
    peak u (outDir x) (smallDisk u x H l r)=H := by
  simp only [peak,smallDisk,outDir,add_sub_cancel_left,inner_mult _ _ _ (turn_norm p q),
    inner_xy,I_re,I_im]
  ring

lemma disk_dist_small {x : ℝ} (p : 0≤x) (q : x≤0.3) (u : ℂ) (H l r : ℝ) :
    dist (smallDisk u x H l r).z u = ‖(⟨l,H-r⟩:ℂ)‖ := by
  simp only [dist_eq_norm,smallDisk,add_sub_cancel_left,norm_mul,turn_norm p q,one_mul]

lemma tangent_hub {u : ℂ} {x H l r : ℝ} (a : 0≤x) (b : x≤0.3)
    (p : 0<r) (e : l^2=(1+H)*(1+2*r-H)) :
    (smallDisk u x H l r).Touch (hub u) := by
  change dist (smallDisk u x H l r).z u=r+1
  rw [disk_dist_small a b]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_xy];dsimp;rw [e];ring

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma extreme (u : ℂ) {x H l r k s : ℝ} (a : 0 ≤ x) (b : x ≤ 0.3)
    (p : 0 < H-r) (e : (l<0 ∧ l<k) ∨ (0<l ∧ k<l)) (d : |r-s| < |l-k|) :
    let D := smallDisk u x H l r
    let E := smallDisk u x H k s
    peak u (facing (D.z-u)) E < peak u (facing (D.z-u)) D := by
  intro D E
  let z : ℂ := ⟨l,H-r⟩
  have q : 0<‖z‖ := p.trans_le (im_le_norm z)
  have n : D.z-u=turn x*z := add_sub_cancel_left _ _
  have m : E.z-u=turn x*(⟨k,H-s⟩:ℂ) := add_sub_cancel_left _ _
  have y := turn_norm a b
  have r0 : 0<‖D.z-u‖ := by rw [n,norm_mul,y,one_mul];exact q
  have v : 0 ≤ ‖z‖-(H-r) := sub_nonneg.mpr (im_le_norm z)
  have g : ‖z‖-(H-r) ≤ |l| := by
    have t := point_size z
    change ‖z‖ ≤ |l|+|H-r| at t
    rw [abs_of_pos p] at t;linarith
  have t : (s-r)*(‖z‖-(H-r)) < l*(l-k) := by
    have j : l*(l-k)=|l| * |l-k| := by
      rcases e with ⟨h,t⟩|⟨h,t⟩
      · rw [abs_of_neg h,abs_of_neg (sub_neg.mpr t)];ring
      · rw [abs_of_pos h,abs_of_pos (sub_pos.mpr t)]
    rw [j,mul_comm |l|]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (le_abs_self _) v).trans
      (mul_le_mul_of_nonneg_left g (abs_nonneg _))) ?_
    rw [abs_sub_comm s r]
    exact mul_lt_mul_of_pos_right d (abs_pos.mpr (e.elim (fun h => h.1.ne) (fun h => h.1.ne')))
  have nz := norm_pos_iff.mp r0
  rw [peak,peak,facing_dot nz,facing_dot nz,n,m,norm_mul,y,one_mul,inner_mult _ _ _ y,
    inner_mult _ _ _ y,inner_xy,inner_xy]
  change ‖z‖⁻¹*(l*k+(H-r)*(H-s))+s < ‖z‖⁻¹*(l*l+(H-r)*(H-r))+r
  field_simp
  linarith only [t]

def Room (a t : ℝ) := 0.1 ≤ a ∧ a+20*t ≤ 0.2 ∧ 0<t ∧ t≤0.01
def Rng (n m k : ℕ) := n ≤ k ∧ k<n+m
def worth (k : ℕ) := 1/(k:ℝ)

lemma Room.bounds {a t : ℝ} (h : Room a t) : 0 ≤ a+10*t ∧ a+10*t ≤ 0.3 := by
  rcases h with ⟨u,v,p,_⟩;constructor <;> linarith

lemma guard_patch {u : ℂ} {a t H l r : ℝ} {k : ℕ} (h : Room a t)
    (p : 1≤H) (q : H≤1+2*t^2) (y : |l|≤3*t) (f : 0<r) (g : r≤t^2)
    (e : l^2=(1+H)*(1+2*r-H)) (d : 0<k) (v : r=worth k) :
    Can u a (a+20*t) (fun n => n=k) := by
  let x := a+10*t
  let D := smallDisk u x H l r
  obtain ⟨b,c⟩ := h.bounds
  have u₀ : D.Touch (hub u) := tangent_hub b c f e
  have ⟨s,w⟩ := patch_zone (u:=u) b c h.2.2.1 h.2.2.2 p q y f g
  have z : Sector u a (a+20*t) D := fun z r l =>
    (s z r l).mono (by linarith) (by linarith)
  have A : D.HasLabel k := ⟨d,v⟩
  have L : Layout {D} (fun n => n=k) := by
    constructor
    · rintro E (rfl : E=D); exact ⟨k,rfl,A⟩
    · rintro i rfl;exact ⟨D,rfl,A⟩
    · rintro E (rfl : E=D) F (rfl : F=D) _ _ _;rfl
    · rintro E (rfl : E=D) F (rfl : F=D) g;exact (g rfl).elim
  refine ⟨{D},L,?_,?_,?_,?_⟩
  · exact fun E h => (show E=D from h).symm ▸ u₀.symm.apart
  · exact fun E h => (show E=D from h).symm ▸ z
  · intro E h
    rw [show E=D from h];exact w
  · intro C T c₁ c₂ t₁ t₂ o
    apply singleton_subset_iff.mpr
    apply t₁ (insert (hub u) {D}) (by simp) (insert_subset_iff.mpr ⟨c₂,c₁⟩) _ (by simp)
    intro v h E he
    rcases he with rfl|he
    · exact h.prior _ (by simp) t₂
    rw [show E=D from he]
    exact guard_still (finite_singleton D) (mem_singleton D) z f t₂ (by simp)
      (by simp) o u₀ (fun E h e => (e h).elim) h

lemma singleton_can (u : ℂ) {a t : ℝ} {k : ℕ} (h : Room a t) (d : 0<k) (v : worth k ≤ t^2) :
    Can u a (a+20*t) (fun n => n=k) := by
  have p : 0 < worth k := by unfold worth;positivity
  apply guard_patch (H:=1+2*worth k) (l:=0) (r:=worth k) h (by linarith) (by linarith)
    (by rw [abs_zero];linarith [h.2.2.1]) p v (by ring) d rfl

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def leap (a b : ℝ) := 2*√(a*b)
def dropSlope (a b : ℝ) := (a-b)/leap a b

lemma leap_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<leap a b :=
  mul_pos two_pos (Real.sqrt_pos_of_pos (mul_pos ha hb))
lemma leap_sq {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    leap a b^2+(a-b)^2=(a+b)^2 := by
  rw [leap,mul_pow,Real.sq_sqrt (mul_pos ha hb).le];ring
lemma leap_lower {a b c : ℝ} (p : 0<c) (ha : c≤a) (hb : c≤b) :
    2*c ≤ leap a b := by
  have h := Real.sqrt_le_sqrt (mul_le_mul ha hb p.le (p.le.trans ha))
  rw [Real.sqrt_mul_self p.le] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)
lemma leap_upper {a b c : ℝ} (p : 0<a) (q : 0<b) (ha : a≤c) (hb : b≤c) :
    leap a b ≤ 2*c := by
  have h := Real.sqrt_le_sqrt (mul_le_mul ha hb q.le (p.le.trans ha))
  rw [Real.sqrt_mul_self (p.le.trans ha)] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)
lemma leap_avg {a b : ℝ} (p : 0<a) (q : 0<b) : leap a b ≤ a+b := by
  exact le_of_sq_le_sq (by linarith only [leap_sq p q,sq_nonneg (a-b)]) (add_pos p q).le

lemma drop_form {a b : ℝ} (p : 0<a) (q : 0<b) :
    dropSlope a b=(√(a/b)-(√(a/b))⁻¹)/2 := by
  rw [dropSlope,leap,Real.sqrt_div p.le,Real.sqrt_mul p.le]
  have t := Real.sqrt_pos_of_pos p
  have l := Real.sqrt_pos_of_pos q
  field_simp
  nlinarith only [Real.sq_sqrt p.le,Real.sq_sqrt q.le]

lemma drop_increases {a b c d : ℝ} (p : 0<a) (q : 0<b) (u : 0<c) (v : 0<d)
    (h : a*d<c*b) : dropSlope a b < dropSlope c d := by
  have t := div_pos p q
  have l := (Real.sqrt_lt_sqrt t.le ((div_lt_div_iff₀ q v).mpr h))
  have w := one_div_lt_one_div_of_lt (Real.sqrt_pos_of_pos t) l
  rw [drop_form p q,drop_form u v];rw [one_div,one_div] at w;linarith

lemma worth_pos {i : ℕ} (p : 0 < i) : 0<worth i := by unfold worth;positivity
lemma worth_anti {i k : ℕ} (p : 0 < i) (h : i<k) : worth k < worth i :=
  one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h)
lemma worth_le {i k : ℕ} (p : 0 < i) (h : i≤k) : worth k ≤ worth i :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
lemma worth_drop {i j k : ℕ} (p : 0 < i) (q : i<j) (v : j<k)
    (h : k-j ≤ j-i) : dropSlope (worth j) (worth k) < dropSlope (worth i) (worth j) := by
  have g : 0<j := by omega
  have t : 0<k := by omega
  apply drop_increases (worth_pos g) (worth_pos t) (worth_pos p) (worth_pos g)
  unfold worth
  field_simp
  have u : (i:ℝ)+k ≤ (j:ℝ)+j := by exact_mod_cast (show i+k≤j+j by omega)
  have a : (i:ℝ)<j := by exact_mod_cast q
  nlinarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (i:ℝ)),sq_pos_of_ne_zero
    (sub_ne_zero.mpr a.ne)]

lemma worth_diff {i k : ℕ} (p : 0 < i) (h : i≤k) :
    worth i-worth k=((k:ℝ)-i)*(worth i*worth k) := by
  have : 0<k := by omega
  unfold worth; field_simp

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def paceSum (r : ℕ → ℝ) (i : ℕ) := ∑ k ∈ Finset.range i, leap (r k) (r (k+1))
def paceSlope (r : ℕ → ℝ) (i : ℕ) := dropSlope (r i) (r (i+1))
def abscissa (r : ℕ → ℝ) (l : ℝ) (i : ℕ) := paceSum r i-l

structure Short (r : ℕ → ℝ) (n : ℕ) (t H l : ℝ) : Prop where
  many : 2 ≤ n
  size : ∀ i, i ≤ n → 0.9*t^2 ≤ r i ∧ r i ≤ t^2
  sgn : 0<t
  small : t ≤ 0.01
  pressure : ∀ i, i+1 < n → paceSlope r (i+1)<paceSlope r i
  height : 1 ≤ H ∧ H ≤ 1+2*t^2
  above : ∀ i, 0 < i → i<n → 1+2*r i ≤ H
  left : 0<l ∧ l^2=(1+H)*(1+2*r 0-H)
  right : 0<abscissa r l n ∧ (abscissa r l n)^2=(1+H)*(1+2*r n-H)

def player (u : ℂ) (x : ℝ) (r : ℕ → ℝ) (H l : ℝ) (i : ℕ) :=
  smallDisk u x H (abscissa r l i) (r i)

lemma pace_succ (r : ℕ → ℝ) (i : ℕ) :
    paceSum r (i+1)=paceSum r i+leap (r i) (r (i+1)) := Finset.sum_range_succ _ _
lemma abscissa_step (r : ℕ → ℝ) (l : ℝ) (i : ℕ) :
    abscissa r l (i+1)-abscissa r l i=leap (r i) (r (i+1)) := by
  rw [abscissa,abscissa,pace_succ];ring
lemma abscissa_zero (r : ℕ → ℝ) (l : ℝ) : abscissa r l 0= -l := by
  simp [abscissa,paceSum]

namespace Short
variable {r : ℕ → ℝ} {n i k : ℕ} {t H l x : ℝ} {u : ℂ}
variable (h : Short r n t H l)
include h

lemma pos (v : i ≤ n) : 0 < r i :=
  lt_of_lt_of_le (by have := h.sgn;positivity : 0<0.9*t^2) (h.size i v).1

lemma leap_bound (v : i<n) : 1.8*t^2 ≤ leap (r i) (r (i+1)) := by
  have a := leap_lower (by have := h.sgn; positivity : 0<0.9*t^2) (h.size i v.le).1
    (h.size _ v).1
  linarith only [a]

lemma increasing (a : i ≤ k) (b : k ≤ n) : abscissa r l i ≤ abscissa r l k := by
  apply tail_le a
  intro j _ hj
  have v := hj.trans_le b
  exact sub_nonneg.mp ((abscissa_step r l j).symm ▸ (leap_pos (h.pos v.le) (h.pos v)).le)

lemma wide (v : i<k) (w : k ≤ n) : 1.8*t^2 ≤ abscissa r l k-abscissa r l i := by
  have g := h.leap_bound (v.trans_le w)
  rw [←abscissa_step r l] at g
  linarith only [g,h.increasing v w]

lemma guard_bound {d : ℝ} (v : i ≤ n) (e : d^2=(1+H)*(1+2*r i-H)) : |d| ≤ 3*t := by
  have p := h.sgn
  have q := h.small
  obtain ⟨y,z⟩ := h.height
  have b : 1+H ≤ 3 := by nlinarith
  have a : 1+2*r i-H ≤ 2*t^2 := by linarith only [y,(h.size i v).2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,e]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1+H by linarith),
    mul_le_mul_of_nonneg_right b (show 0 ≤ 2*t^2 by positivity),sq_nonneg t]

lemma across (v : i ≤ n) : |abscissa r l i| ≤ 3*t := by
  have a := h.increasing (Nat.zero_le i) v
  have b := h.increasing v le_rfl
  rw [abscissa_zero] at a
  have x := abs_le.mp (h.guard_bound (Nat.zero_le n) h.left.2)
  have y := abs_le.mp (h.guard_bound le_rfl h.right.2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma guard_touch (a : 0≤x) (b : x≤0.3) (v : i=0 ∨ i=n) :
    (player u x r H l i).Touch (hub u) := by
  apply tangent_hub a b (h.pos (by omega : i ≤ n))
  rcases v with rfl|rfl
  · rw [abscissa_zero,neg_sq];exact h.left.2
  · exact h.right.2

lemma clear_hub (a : 0≤x) (b : x≤0.3) (v : i ≤ n) :
    (hub u).Apart (player u x r H l i) := by
  by_cases e : i=0 ∨ i=n
  · exact (h.guard_touch a b e).symm.apart
  have t := h.above i (by omega) (by omega)
  change 1+r i ≤ dist u (smallDisk u x H (abscissa r l i) (r i)).z
  rw [dist_comm,disk_dist_small a b]
  exact (show 1+r i ≤ H-r i by linarith).trans
    (im_le_norm (⟨abscissa r l i,H-r i⟩:ℂ))

end Short
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma player_delta (u : ℂ) (x H l : ℝ) (r : ℕ → ℝ) (i k : ℕ) :
    (player u x r H l k).z-(player u x r H l i).z =
      turn x*(⟨abscissa r l k-abscissa r l i,r i-r k⟩:ℂ) := by
  simp only [player,smallDisk,add_sub_add_left_eq_sub,←mul_sub]
  congr 1;apply Complex.ext <;> simp

lemma player_norm (u : ℂ) {x : ℝ} (a : 0≤x) (b : x≤0.3) (H l : ℝ) (r : ℕ → ℝ) (i k : ℕ) :
    dist (player u x r H l k).z (player u x r H l i).z =
      ‖(⟨abscissa r l k-abscissa r l i,r i-r k⟩:ℂ)‖ := by
  rw [dist_eq_norm,player_delta,norm_mul,turn_norm a b,one_mul]

namespace Short
variable {r : ℕ → ℝ} {n i k : ℕ} {t H l x : ℝ} {u : ℂ}
variable (h : Short r n t H l)
include h

lemma neighbors (a : 0≤x) (b : x≤0.3) (v : i<n) :
    (player u x r H l i).Touch (player u x r H l (i+1)) := by
  change dist _ _=r i+r (i+1)
  rw [dist_comm,player_norm u a b,abscissa_step]
  apply (sq_eq_sq₀ (norm_nonneg _) (add_pos (h.pos v.le) (h.pos v)).le).mp
  rw [norm_sq_xy];exact leap_sq (h.pos v.le) (h.pos v)

lemma apart_before (a : 0≤x) (b : x≤0.3) (w : i<k) (v : k ≤ n) :
    (player u x r H l i).Apart (player u x r H l k) := by
  rcases Nat.eq_or_lt_of_le w with rfl|p
  · exact (h.neighbors a b v).apart
  have z := h.wide p v
  have y := h.leap_bound (w.trans_le v)
  rw [←abscissa_step r l] at y
  rw [Disk.Apart,dist_comm,player_norm u a b]
  apply le_trans _ (re_le_norm _)
  change r i+r k ≤ abscissa r l k-abscissa r l i
  linarith only [z,y,(h.size i (w.le.trans v)).2,(h.size k v).2,sq_nonneg t]

lemma separate (a : 0≤x) (b : x≤0.3) (g : i ≤ n) (v : k ≤ n) (ne : i≠k) :
    (player u x r H l i).Apart (player u x r H l k) := by
  rcases ne.lt_or_gt with w|w
  · exact h.apart_before a b w v
  · exact (h.apart_before a b w g).symm

lemma guard_peak (a : 0≤x) (b : x≤0.3) (w : i=0 ∨ i=n) (v : k ≤ n) (ne : k≠i) :
    let D := player u x r H l i
    let E := player u x r H l k
    peak u (facing (D.z-u)) E < peak u (facing (D.z-u)) D := by
  have g : i ≤ n := by omega
  obtain ⟨p,q⟩ := h.size i g
  have f := h.sgn
  have z := h.small
  have u₁ := h.height.1
  apply extreme u a b (by nlinarith)
  · rcases w with rfl|rfl
    · have d := h.wide (by omega : 0<k) v
      exact Or.inl ⟨by rw [abscissa_zero];linarith only [h.left.1],
        by nlinarith only [d,sq_pos_of_pos f]⟩
    · exact Or.inr ⟨h.right.1,by nlinarith only [h.wide (by omega : k < i) le_rfl,sq_pos_of_pos f]⟩
  obtain ⟨m,y⟩ := h.size k v
  apply abs_lt.mpr
  rcases ne.lt_or_gt with e|e
  · have j := (h.wide e g).trans (le_abs_self _)
    constructor <;> linarith only [p,q,m,y,j,sq_pos_of_pos f]
  · have j := (h.wide e v).trans (le_abs_self _)
    rw [abs_sub_comm] at j
    constructor <;> linarith only [p,q,m,y,j,sq_pos_of_pos f]

end Short
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate

lemma locked_path {n : ℕ} {x y s : ℕ → ℝ}
    (p : ∀ i, i+1<n → s (i+1) < s i)
    (a : x 0=0 ∧ y 0=0) (b : x n=0 ∧ y n=0)
    (z : ∀ i, i ≤ n → y i ≤ 0)
    (c : ∀ i, i<n → 0 ≤ x (i+1)-x i+s i*(y (i+1)-y i)) :
    ∀ i, i ≤ n → x i=0 ∧ y i=0 := by
  let F i := x i+s i*y i
  have e (i : ℕ) (u : i<n) : F i ≤ x (i+1)+s i*y (i+1) := by
    unfold F;linarith only [c i u]
  have g (i : ℕ) (u : i<n) : x (i+1)+s i*y (i+1) ≤ F (i+1) := by
    unfold F
    rcases (show i+1=n ∨ i+1<n by omega) with h|h
    · rw [h,b.2];simp
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (p i h).le (z _ u))
  have t (i : ℕ) (hi : i ≤ n) : F i=0 := by
    have k (i : ℕ) (h : i<n) : F i ≤ F (i+1) := (e _ h).trans (g _ h)
    have u := tail_le (f:=F) (Nat.zero_le i) (fun j _ v => k j (by omega))
    have v := tail_le (f:=F) hi (fun j _ v => k j v)
    have w : F 0=0 := by simp [F,a.1,a.2]
    have l : F n=0 := by simp [F,b.1,b.2]
    exact le_antisymm (v.trans_eq l) (w.symm.trans_le u)
  rintro (_|i) hi
  · exact a
  by_cases h : i+1=n
  · rw [h];exact b
  have h₁ := e i hi
  have h₂ := g i hi
  rw [t i (by omega)] at h₁
  rw [t _ hi] at h₂
  have h₃ := t _ hi
  have f := (p i (by omega)).ne
  have v : y (i+1)=0 := by
    apply (mul_eq_zero.mp (show (s (i+1)-s i)*y (i+1)=0 by
      unfold F at h₃;linarith only [h₁,h₂,h₃])).resolve_left (sub_ne_zero.mpr f)
  exact ⟨by linarith only [h₁,h₂,show s i*y (i+1)=0 by rw [v,mul_zero]],v⟩

lemma inner_turn {z : ℂ} (h : ‖z‖=1) (p v : ℂ) :
    ⟪z*p,v⟫_ℝ=⟪p,conj z*v⟫_ℝ := by
  rw [←inner_mult z p (conj z*v) h,←mul_assoc z (conj z),unit_cancel' h,one_mul]

lemma Short.locked {u : ℂ} {x H l t : ℝ} {n : ℕ} {r : ℕ → ℝ}
    (h : Short r n t H l) (p : 0≤x) (q : x≤0.3)
    {v : Disk → ℂ} (a : v (player u x r H l 0)=0) (b : v (player u x r H l n)=0)
    (w : ∀ i, i ≤ n → 0≤⟪-outDir x,v (player u x r H l i)⟫_ℝ)
    (c : ∀ i, i<n →
      (player u x r H l (i+1)).Allows (player u x r H l i)
        (v (player u x r H l (i+1))) (v (player u x r H l i))) :
    ∀ i, i ≤ n → v (player u x r H l i)=0 := by
  let g i := conj (turn x)*v (player u x r H l i)
  have m := turn_norm p q
  have wy (i : ℕ) (a : i ≤ n) : (g i).im ≤ 0 := by
    have z := w _ a
    rw [outDir,inner_neg_left,neg_nonneg,inner_turn m,inner_xy,I_re,I_im,zero_mul,
      one_mul,zero_add] at z
    exact z
  have f (i : ℕ) (a : i<n) :
      0 ≤ (g (i+1)).re-(g i).re+paceSlope r i*((g (i+1)).im-(g i).im) := by
    have z := c i a
    rw [Disk.Allows,player_delta,abscissa_step,inner_turn m,mul_sub,inner_xy,sub_re,sub_im] at z
    have pl := leap_pos (h.pos a.le) (h.pos a)
    exact strip_contact pl (div_mul_cancel₀ _ pl.ne') z
  have t := locked_path (x:=fun i => (g i).re) (y:=fun i => (g i).im)
    h.pressure (by simp [g,a]) (by simp [g,b]) wy f
  intro i hi
  have e : g i=0 := Complex.ext (t i hi).1 (t i hi).2
  have y := congrArg (fun z => turn x*z) e
  change turn x*(conj (turn x)*v (player u x r H l i))=turn x*0 at y
  rwa [←mul_assoc,unit_cancel' m,one_mul,mul_zero] at y

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section
lemma Short.patch {a t H l : ℝ} {n : ℕ} {r : ℕ → ℝ} (u : ℂ) (c : Room a t) (h : Short r n t H l)
    (z : ℕ → ℕ) (v : ∀ i, i ≤ n → 0 < z i ∧ r i=worth (z i))
    (q : ∀ i k, i ≤ n → k ≤ n → z i=z k → i=k) :
    Can u a (a+20*t) (fun k => ∃ i, i ≤ n ∧ z i=k) := by
  let x := a+10*t
  let D := player u x r H l
  let S := D '' Iic n
  have e (i : ℕ) (hi : i ≤ n) : D i ∈ S := ⟨i,hi,rfl⟩
  obtain ⟨b,d⟩ := c.bounds
  have w (i : ℕ) (hi : i ≤ n) : (D i).HasLabel (z i) := v i hi
  have y : Layout S (fun k => ∃ i, i ≤ n ∧ z i=k) := by
    constructor
    · rintro _ ⟨i,hi,rfl⟩;exact ⟨_,⟨i,hi,rfl⟩,w i hi⟩
    · rintro _ ⟨i,hi,rfl⟩;exact ⟨_,e i hi,w i hi⟩
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩ m g p
      exact congrArg D (q i k hi hk (((w i hi).unique g).trans ((w k hk).unique p).symm))
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk,rfl⟩ ne
      exact h.separate b d hi hk (fun t => ne (congrArg D t))
  have loc (i : ℕ) (hi : i ≤ n) :
      Sector u a (a+20*t) (D i) ∧ ‖(D i).z-u‖+(D i).r ≤ 3 := by
    obtain ⟨s,p⟩ := patch_zone (u:=u) b d h.sgn h.small h.height.1 h.height.2
      (h.across hi) (h.pos hi) (h.size _ hi).2
    exact ⟨fun w f v => (s w f v).mono (by linarith) (by linarith),p⟩
  refine ⟨S,y,?_,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩;exact h.clear_hub b d hi
  · rintro _ ⟨i,hi,rfl⟩;exact (loc i hi).1
  · rintro _ ⟨i,hi,rfl⟩;exact (loc i hi).2
  intro C T f m s old o
  have fin : S.Finite := (finite_Iic _).image _
  refine (subset_insert (hub u) S).trans (s (insert (hub u) S) (fin.insert _)
    (insert_subset_iff.mpr ⟨m,f⟩) ?_)
  intro V F
  have g (i : ℕ) (hi : i ≤ n) : D i ∈ insert (hub u) S := mem_insert_of_mem _ (e i hi)
  have G (i : ℕ) (hi : i=0 ∨ i=n) : V (D i)=0 := by
    have l : i ≤ n := by omega
    apply guard_still fin (e i l) (loc i l).1 (h.pos l) old (mem_insert _ _) (g i l) o
      (h.guard_touch b d hi) _ F
    rintro _ ⟨k,hk,rfl⟩ ne
    exact h.guard_peak b d hi hk (fun t => ne (congrArg D t))
  have z (i : ℕ) (hi : i ≤ n) : 0≤⟪-outDir x,V (D i)⟫_ℝ := by
    apply F.wall _ (g i hi)
    refine directional (e i hi) (loc i hi).1 o ?_ (out_coords b d).1 ?_
    · unfold D player x;rw [peak_top b d];exact h.height.1
    · rintro _ ⟨k,hk,rfl⟩
      unfold D player x
      rw [peak_top b d,peak_top b d]
  have P := h.locked b d (G 0 (Or.inl rfl)) (G n (Or.inr rfl)) z
    (fun i hi => F.edge _ (g _ hi) _ (g _ hi.le) (h.neighbors b d hi).symm)
  rintro A (rfl|⟨i,hi,rfl⟩)
  · exact F.prior _ (mem_insert _ _) old
  · exact P _ hi

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def rootX (r H : ℝ) := √((1+H)*(1+2*r-H))

lemma low_sum {a b c t n g : ℝ} (p : 0<t) (v : 0<c)
    (x : 0.9*t^2 ≤ b) (y : 0.9*t^2 ≤ c)
    (q : c<b) (w : b≤a) (e : b-c=g*(b*c)) (h : n^2 ≤ 3*g) :
    2*n*t^2 < rootX a (1+2*c)+rootX b (1+2*c) := by
  have B : 0<b := v.trans q
  have f : 0<g := pos_of_mul_pos_left (by linarith) (mul_pos B v).le
  have r : (0.9*t^2)*(0.9*t^2) ≤ b*c := mul_le_mul x y (by positivity) B.le
  have o : 81*(n^2*t^4) ≤ 300*(b-c) := by
    linarith only [e,mul_le_mul_of_nonneg_left r f.le,
      mul_le_mul_of_nonneg_right h (show 0≤t^4 by positivity)]
  have l : n*t^2 < rootX b (1+2*c) := by
    have z : 0 < (1+(1+2*c))*(1+2*b-(1+2*c)) := mul_pos (by positivity) (by linarith)
    have u := Real.sq_sqrt z.le
    have m : 0 < rootX b (1+2*c) := Real.sqrt_pos_of_pos z
    by_contra! h'
    have hh := pow_le_pow_left₀ m.le h' 2
    unfold rootX at hh
    rw [mul_pow,←pow_mul,u,show (2:ℕ)*2=4 by decide] at hh
    linarith only [o,sub_pos.mpr q,mul_pos v (sub_pos.mpr q),hh]
  have d : rootX b (1+2*c) ≤ rootX a (1+2*c) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith only [l,d]

lemma high_sum {a b t : ℝ} (p : 0<t) (u : t≤0.01) (v : 0<b)
    (x : a ≤ t^2) (y : b ≤ t^2) (e : a-b=a*b) :
    rootX a (1+2*b)+rootX b (1+2*b) < 3.5*t^2 := by
  have w : a*b ≤ t^2*t^2 := mul_le_mul x y v.le (sq_nonneg _)
  have h : a-b ≤ t^2*t^2 := e.le.trans w
  have g : 1+(1+2*b) ≤ 3 := by nlinarith only [p,u,y]
  have z : (1+(1+2*b))*(1+2*a-(1+2*b)) ≤ 6*(t^2*t^2) := by
    linarith only [mul_le_mul_of_nonneg_left (show 1+2*a-(1+2*b) ≤ 2*(t^2*t^2) by linarith only [h])
      (show (0:ℝ) ≤ 1+(1+2*b) by positivity),
      mul_le_mul_of_nonneg_right g (show 0≤t^2*t^2 by positivity)]
  rw [rootX,rootX,sub_self,mul_zero,Real.sqrt_zero,add_zero]
  exact (Real.sqrt_lt' (by positivity : 0 < 3.5*t^2)).mpr
    (by nlinarith only [z,pow_pos p 4])

lemma root_height {a b c t n g D : ℝ} (p : 0<t) (u : t≤0.01)
    (x : 0.9*t^2 ≤ b) (y : 0.9*t^2 ≤ c) (z : a≤t^2) (q : c<b) (w : b<a)
    (e : b-c=g*(b*c)) (f : a-b=a*b) (h : n^2 ≤ 3*g)
    (l : 3.5*t^2 ≤ D) (r : D ≤ 2*n*t^2) :
    ∃ H L, 1+2*c ≤ H ∧ H ≤ 1+2*b ∧ 0<L ∧ L^2=(1+H)*(1+2*a-H) ∧
      0<D-L ∧ (D-L)^2=(1+H)*(1+2*b-H) := by
  have hc : 0<c := lt_of_lt_of_le (by positivity) y
  have le := r.trans_lt (low_sum p hc x y q w.le e h)
  have ge := (high_sum p u (hc.trans q) z (w.le.trans z) f).trans_le l
  let F (t : ℝ) := rootX a t+rootX b t
  have cont : Continuous F := by unfold F rootX;fun_prop
  obtain ⟨H,hH,hF⟩ := intermediate_value_Icc' (by linarith only [q] : 1+2*c ≤ 1+2*b)
    cont.continuousOn (show D ∈ Icc _ _ from ⟨ge.le,le.le⟩)
  have h₁ : 0 < H := by linarith [hH.1]
  have h₂ : H < 1+2*b := lt_of_le_of_ne hH.2 (by
    intro k;subst H;exact ge.ne hF)
  have ht : D-rootX a H=rootX b H := by unfold F at hF;linarith only [hF]
  have pa := mul_pos (show 0<1+H by linarith) (show 0<1+2*a-H by linarith)
  have pb := mul_pos (show 0<1+H by linarith) (show 0<1+2*b-H by linarith)
  refine ⟨H,rootX a H,hH.1,hH.2,Real.sqrt_pos_of_pos pa,Real.sq_sqrt pa.le,?_,?_⟩
  · rw [ht];exact Real.sqrt_pos_of_pos pb
  · rw [ht];exact Real.sq_sqrt pb.le

lemma span_range {r : ℕ → ℝ} {t : ℝ} {n : ℕ} (p : 0<t) (m : 2 ≤ n)
    (h : ∀ i, i ≤ n → 0.9*t^2 ≤ r i ∧ r i ≤ t^2) :
    3.5*t^2 ≤ paceSum r n ∧ paceSum r n ≤ 2*(n:ℝ)*t^2 := by
  have v : 0<0.9*t^2 := by positivity
  have e (k : ℕ) (w : k ≤ n) : (k:ℝ)*1.8*t^2 ≤ paceSum r k ∧
      paceSum r k ≤ 2*(k:ℝ)*t^2 := by
    induction k with
    | zero => simp [paceSum]
    | succ k ih =>
      obtain ⟨a,b⟩ := h k (by omega)
      obtain ⟨c,d⟩ := h _ w
      have l := leap_lower v a c
      have u := leap_upper (v.trans_le a) (v.trans_le c) b d
      rw [pace_succ];push_cast
      constructor <;> linarith only [l,u,(ih (by omega)).1,(ih (by omega)).2]
  have g : (2:ℝ) ≤ n := by exact_mod_cast m
  exact ⟨by linarith only [(e n le_rfl).1,mul_le_mul_of_nonneg_right g (sq_nonneg t),sq_nonneg t],
    (e n le_rfl).2⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def Packable (t : ℝ) (n m : ℕ) :=
  ∀ k, Rng n m k → 0<k ∧ 0.9*t^2 ≤ worth k ∧ worth k ≤ t^2

def pins (p b n i : ℕ) := if i=0 then p else if i=n then p+1 else b+(i-1)
def batch (p b n k : ℕ) := k=p ∨ k=p+1 ∨ Rng b (n-1) k

lemma pin_order {p b n i : ℕ} (q : p+1<b) (g : i+1<n) :
    pins p b n i < pins p b n (i+1) := by
  have h : pins p b n (i+1) = b+i := by simp [pins,ne_of_lt g]
  rw [h]
  unfold pins
  split_ifs <;> omega

lemma pin_inj {p b n i k : ℕ} (q : p+1<b) (a : i ≤ n) (v : k ≤ n)
    (e : pins p b n i=pins p b n k) : i=k := by
  unfold pins at e;split_ifs at e <;> omega

lemma pin_range {p b n k : ℕ} (w : 2 ≤ n) :
    (∃ i, i ≤ n ∧ pins p b n i=k) ↔ batch p b n k := by
  constructor
  · rintro ⟨i,u,e⟩
    unfold batch Rng; unfold pins at e; split_ifs at e <;> omega
  · rintro (rfl|rfl|⟨a,c⟩)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · refine ⟨n,le_rfl,?_⟩;simp [pins,show n≠0 by omega]
    · refine ⟨k-b+1,by omega,?_⟩
      simp [pins,show k-b+1≠n by omega]
      omega

lemma pin_slopes {p b n : ℕ} (u : 0<p) (q : p+1<b) (_w : 2 ≤ n) :
    ∀ i, i+1<n → paceSlope (fun i => worth (pins p b n i)) (i+1) <
      paceSlope (fun i => worth (pins p b n i)) i := by
  intro i h
  have a := pin_order q h
  have y : 0 < pins p b n i := by unfold pins;split_ifs <;> omega
  have x : 0 < pins p b n (i+1) := y.trans a
  by_cases f : i+2=n
  · have c : pins p b n (i+2) < pins p b n (i+1) := by
      simp [pins,ne_of_lt h,f,show n ≠ 0 by omega]
      omega
    have l : 0 < pins p b n (i+2) := by unfold pins;split_ifs <;> omega
    have z : 0 < paceSlope (fun i => worth (pins p b n i)) i :=
      div_pos (sub_pos.mpr (worth_anti y a)) (leap_pos (worth_pos y) (worth_pos x))
    exact lt_trans (div_neg_of_neg_of_pos (sub_neg.mpr (worth_anti l c))
      (leap_pos (worth_pos x) (worth_pos l))) z
  have v : i+1+1<n := by omega
  exact worth_drop y a (pin_order q v) (by unfold pins; split_ifs <;> omega)

lemma guard_set {u : ℂ} {p b n : ℕ} {a t : ℝ} (room : Room a t)
    (w : 2 ≤ n) (q : p+1<b) (e : n^2 ≤ 3*(b-(p+1)))
    (z : ∀ k, batch p b n k → 0<k ∧ 0.9*t^2 ≤ worth k ∧ worth k ≤ t^2) :
    Can u a (a+20*t) (batch p b n) := by
  let f := pins p b n
  let r i := worth (f i)
  have k (i : ℕ) (hi : i ≤ n) := z (f i) ((pin_range w).mp ⟨i,hi,rfl⟩)
  have hr (i : ℕ) (hi : i ≤ n) : 0.9*t^2 ≤ r i ∧ r i ≤ t^2 := (k i hi).2
  have P : 0<p := (z p (Or.inl rfl)).1
  have B : 0<b := by omega
  have A : r 0=worth p := rfl
  have D : r n=worth (p+1) := by simp [r,f,pins,show n≠0 by omega]
  have E : r 1=worth b := by simp [r,f,pins,show 1≠n by omega]
  have f₁ : r n-r 1=(((b-(p+1):ℕ):ℝ))*(r n*r 1) := by
    rw [D,E,Nat.cast_sub q.le];exact worth_diff (by omega) q.le
  have f₂ : r 0-r n=r 0*r n := by
    rw [A,D,worth_diff P (Nat.le_succ _),Nat.cast_add_one,add_sub_cancel_left,one_mul]
  obtain ⟨m,M⟩ := span_range room.2.2.1 w hr
  obtain ⟨H,l,h,g,s,x,y,v⟩ := root_height room.2.2.1 room.2.2.2 (hr n le_rfl).1
    (hr 1 (by omega)).1 (hr 0 (by omega)).2 (by rw [D,E];exact worth_anti (by omega) q)
    (by rw [A,D];exact worth_anti P (by omega)) f₁ f₂ (by exact_mod_cast e) m M
  have t₁ : 0 < r 1 := E.symm ▸ worth_pos B
  have R : Short r n t H l := by
    refine ⟨w,hr,room.2.2.1,room.2.2.2,pin_slopes P q w,
      ⟨by linarith,by linarith only [g,(hr n le_rfl).2]⟩,?_,⟨s,x⟩,y,v⟩
    intro i hi hj
    have d : b ≤ f i := by unfold f pins;split_ifs <;> omega
    have p : r i ≤ r 1 := by rw [E];exact worth_le B d
    linarith only [p,h]
  apply (R.patch u room f (fun i hi => ⟨(k i hi).1,rfl⟩)
    (fun _ _ hi hv => pin_inj q hi hv)).change
  exact fun _ => pin_range w

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

def stackSum : ℕ → ℕ
  | 0 => 0
  | i+1 => stackSum i+(i+1)
def tally (i : ℕ) := 2*i+stackSum i

lemma stackSum_eq (i : ℕ) : 2*stackSum i=i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stackSum,mul_add,ih];ring

lemma stackSum_inc : StrictMono stackSum :=
  strictMono_nat_of_lt_succ (by intro i; rw [stackSum];omega)

lemma tally_inc : StrictMono tally := by
  intro i j h
  have := stackSum_inc h
  unfold tally;omega

lemma choose_tally (m : ℕ) :
    ∃ k, tally k ≤ m ∧ m-tally k ≤ k+2 ∧ k^2 ≤ 2*m ∧ (k<8 → m<52) := by
  have z : ∃ i, m < tally (i+1) := ⟨m,by unfold tally; omega⟩
  let k := Nat.find z
  have h : m<tally (k+1) := Nat.find_spec z
  have t : tally k ≤ m := by
    by_cases a : k=0
    · rw [a];exact Nat.zero_le _
    have w : ¬m < tally (k-1+1) := Nat.find_min z (by change k-1<k;omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at w
    omega
  refine ⟨k,t,?_,?_,?_⟩
  · unfold tally at *;rw [stackSum] at h;omega
  · unfold tally at t;nlinarith [stackSum_eq k]
  · intro g
    exact lt_of_lt_of_le h ((tally_inc.monotone (by omega : k+1 ≤ 8)).trans (by decide))

lemma batch_sep {n i k : ℕ} (h : 8 ≤ k) (q : i < k) :
    n+2*i+1 < n+2*k+stackSum i ∧
    (i+2)^2 ≤ 3*((n+2*k+stackSum i)-(n+2*i+1)) := by
  have f : n+2*i+1 < n+2*k+stackSum i := by omega
  refine ⟨f,?_⟩
  have j : (i+2)^2 + 3*(n+2*i+1) ≤ 3*(n+2*k+stackSum i) := by
    nlinarith [stackSum_eq i, Nat.le_add_right n (2*i),Nat.le_add_right (2*k) n,
      show 34*i ≤ 2*i*i+145 by nlinarith [Nat.zero_le ((2*i-17)^2),
        (Nat.cast_nonneg (α:=ℤ) i),sq_nonneg ((2:ℤ)*i-17)]]
  omega

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def arcEnd (a t : ℝ) (i : ℕ) := a + i*(20*t)
lemma arcEnd_zero (a t : ℝ) : arcEnd a t 0 = a := by simp [arcEnd]
lemma arcEnd_next (a t : ℝ) (i : ℕ) : arcEnd a t (i+1) = arcEnd a t i+20*t := by
  unfold arcEnd;push_cast;ring
lemma arcEnd_mono (a : ℝ) {t : ℝ} (ht : 0<t) : Monotone (arcEnd a t) :=
  fun i k h => add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
lemma arcEnd_ge (a : ℝ) {t : ℝ} (ht : 0<t) (i : ℕ) : a ≤ arcEnd a t i :=
  (arcEnd_zero a t).symm.le.trans (arcEnd_mono a ht (Nat.zero_le _))

lemma one_run (u : ℂ) {a t : ℝ} {n m : ℕ} (p : 0<t) (q : t≤0.01)
    (l : 0.1≤a) (r : arcEnd a t m ≤ 0.2) (z : Packable t n m) :
    Can u a (arcEnd a t m) (Rng n m) := by
  induction m with
  | zero => exact Can.empty _ _ _ (by unfold Rng;intro;omega)
  | succ i ih =>
    have h := arcEnd_mono a p (Nat.le_succ i)
    have y := arcEnd_ge a p i
    have A := ih (h.trans r) (fun k g => z k (by unfold Rng at *;omega))
    rw [arcEnd_next] at r h ⊢
    have f := z (n+i) (by unfold Rng;omega)
    have B := singleton_can u ⟨l.trans y,r,p,q⟩ f.1 f.2.2
    apply (A.join B y h (by unfold Rng;intros;omega)).change
    unfold Rng; intro;omega

def already (n k i j : ℕ) := Rng n (2*i) j ∨ Rng (n+2*k) (stackSum i) j

lemma assemble_rows (u : ℂ) {a t : ℝ} {n k : ℕ} (p : 0<t) (q : t≤0.01)
    (l : 0.1≤a) (r : arcEnd a t k ≤ 0.2) (h : 8 ≤ k) (z : Packable t n (tally k)) :
    Can u a (arcEnd a t k) (Rng n (tally k)) := by
  suffices ∀ i, i ≤ k → Can u a (arcEnd a t i) (already n k i) from
    (this k le_rfl).change (by unfold already Rng tally; intro;omega)
  intro i hi
  induction i with
  | zero => exact Can.empty _ _ _ (by unfold already Rng;rw [stackSum];intro;omega)
  | succ i ih =>
    have A := ih (by omega)
    have e := (arcEnd_mono a p hi).trans r
    have d := arcEnd_mono a p (Nat.le_succ i)
    have v := arcEnd_ge a p i
    rw [arcEnd_next] at d e ⊢
    obtain ⟨f,g⟩ := batch_sep (n:=n) h hi
    have m := stackSum_inc.monotone hi
    rw [stackSum] at m
    have B : Can u (arcEnd a t i) (arcEnd a t i+20*t)
        (batch (n+2*i) (n+2*k+stackSum i) (i+2)) := by
      apply guard_set ⟨l.trans v,e,p,q⟩ (by omega) f g
      intro j hj
      apply z
      unfold batch Rng at hj
      unfold Rng tally
      omega
    apply (A.join B v d (by unfold already batch Rng;intros;omega)).change
    intro j
    unfold already batch Rng
    rw [show stackSum (i+1)=stackSum i+(i+1) by rfl]
    omega

lemma full_run (u : ℂ) {a b t : ℝ} {n m : ℕ} (p : 0<t) (q : t≤0.01)
    (l : 0.1≤a) (r : b ≤ 0.2) (z : Packable t n m)
    (width : ∀ k : ℕ, k^2 ≤ 2*m → arcEnd a t (60+3*k) ≤ b) :
    Can u a b (Rng n m) := by
  obtain ⟨k,h,h',g,g'⟩ := choose_tally m
  have w := width k g
  have Q (i) (d : i ≤ 60+3*k) := (arcEnd_mono a p d).trans w
  by_cases u' : k<8
  · have s := Q m (by have := g' u'; omega)
    exact (one_run u p q l (s.trans r) z).mono le_rfl s
  have A := assemble_rows (n:=n) u p q l ((Q k (by omega)).trans r) (by omega)
    (fun j v => z j (by unfold Rng at *;omega))
  have e : arcEnd (arcEnd a t k) t (m-tally k) ≤ b := by
    rw [show arcEnd (arcEnd a t k) t (m-tally k)=arcEnd a t (k+(m-tally k)) by
      unfold arcEnd;rw [Nat.cast_add];ring]
    exact Q _ (by omega)
  have v := arcEnd_ge a p k
  have B := one_run (n:=n+tally k) u p q (l.trans v) (e.trans r)
    (fun j x => z j (by unfold Rng at *;omega))
  apply ((A.join B v (arcEnd_ge _ p _) (by unfold Rng;intros;omega)).mono le_rfl e).change
  unfold Rng; intro;omega

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

def CutOut (n e : ℕ) (f : ℕ → ℕ) (s k : ℕ) :=
  (n ≤ k ∧ k < e) ∧ ∀ i, i < s → f i ≠ k

lemma split_run (u : ℂ) {n e : ℕ} {f : ℕ → ℕ} (h : StrictMono f)
    {a w : ℝ} (p : 0 < w) (l : 0.1 ≤ a)
    (run : ∀ j m b, n ≤ j → j+m ≤ e → 0.1 ≤ b → b+w ≤ 0.2 → Can u b (b+w) (Rng j m))
    (s d : ℕ) (lo : n ≤ d) (hi : d ≤ e) (z : ∀ i, i < s → n ≤ f i ∧ f i < d)
    (r : a+(s+1:ℕ)*w ≤ 0.2) :
    Can u a (a+(s+1:ℕ)*w) (CutOut n d f s) := by
  induction s generalizing d with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at r ⊢
    apply (run n (d-n) a le_rfl (by omega) l r).change
    intro k
    simp [CutOut,Rng];omega
  | succ s ih =>
    have m := z s (by omega)
    have h' : a+((s+1:ℕ):ℝ)*w ≤ a+(s+1+1:ℕ)*w := by push_cast;linarith
    have A := ih (f s) m.1 (by omega) (fun i v => ⟨(z i (by omega)).1,h v⟩) (h'.trans r)
    have v : a ≤ a+((s+1:ℕ):ℝ)*w := le_add_of_nonneg_right (by positivity)
    have y : (a+((s+1:ℕ):ℝ)*w)+w=a+(s+1+1:ℕ)*w := by push_cast;ring
    have B := run (f s+1) (d-(f s+1)) _ (by omega) (by omega) (l.trans v) (y.le.trans r)
    rw [y] at B
    apply (A.join B v h' (by unfold CutOut Rng;intros;omega)).change
    intro k
    unfold CutOut Rng
    constructor
    · rintro (⟨⟨b,c⟩,g⟩|⟨b,c⟩)
      · refine ⟨⟨b,by omega⟩,fun i hi => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|rfl
        · exact g i t
        · omega
      · exact ⟨⟨by omega,by omega⟩,fun i hi =>
          ne_of_lt (lt_of_le_of_lt (h.monotone (Nat.le_of_lt_succ hi)) b)⟩
    · rintro ⟨⟨b,c⟩,g⟩
      have q := g s (by omega)
      by_cases u' : k < f s
      · exact Or.inl ⟨⟨b,u'⟩,fun i hi => g i (by omega)⟩
      · exact Or.inr ⟨by omega,by omega⟩

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

lemma run_window {x : ℝ} {d e : ℕ} (p : 0 < d) (f : 0 < x) (q : x ≤ 0.01)
    (l : 1/(d:ℝ) ≤ x^2) (g : (e:ℝ)-d ≤ 3*x^2*d)
    (u : ℂ) (j m : ℕ) (a : ℝ) (v : d ≤ j) (w : j+m ≤ e)
    (aa : 0.1 ≤ a) (bb : a+1500*x ≤ 0.2) :
    Can u a (a+1500*x) (Rng j m) := by
  let t := √(1/(d:ℝ))
  have ht : 0<t := by unfold t;positivity
  have et : t^2=1/(d:ℝ) := Real.sq_sqrt (by positivity)
  have tx : t≤x := le_of_sq_le_sq (by rw [et];exact l) f.le
  have hd : (0:ℝ)<d := by positivity
  have g' : (e:ℝ) ≤ 1.1*d := by
    nlinarith only [g, mul_le_mul_of_nonneg_right
      (show x^2≤0.01 by nlinarith) hd.le,hd]
  apply full_run u ht (tx.trans q) aa bb
  · intro k hk
    obtain ⟨_,_⟩ := hk
    have pk : 0<k := by omega
    have y : (k:ℝ) ≤ e := by exact_mod_cast (show k≤e by omega)
    rw [et]
    refine ⟨pk,?_,worth_le p (by omega)⟩
    rw [worth,←mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
    linarith
  intro k hk
  have m' : (d:ℝ)+m ≤ e := by exact_mod_cast (show d+m ≤ e by omega)
  have k' : (k:ℝ)^2 ≤ 2*m := by exact_mod_cast hk
  have ku : (k:ℝ)*t ≤ 3*x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,et,mul_one_div,div_le_iff₀ hd]
    nlinarith only [m',k',g,mul_nonneg (sq_nonneg x) hd.le]
  unfold arcEnd
  push_cast
  linarith only [ku,tx,f]

noncomputable section
def skim (j : ℕ) := (√decay)^j
lemma skim_pos (j : ℕ) : 0 < skim j := pow_pos (Real.sqrt_pos_of_pos dp) j
lemma skim_sq (j : ℕ) : skim j ^2=decay^j := by
  rw [skim,←pow_mul,mul_comm j, pow_mul,Real.sq_sqrt dp.le]

lemma skim_zero : Tendsto skim atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
    (by nlinarith [Real.sq_sqrt dp.le,du])

lemma gap_width : ∀ᶠ j in atTop, 1/(minor j:ℝ) ≤ skim j^2 ∧
    (gapEnd j:ℝ)-minor j ≤ 3*skim j^2*minor j := by
  have v := ((right_len.back 1).small (by have := fan_pos;positivity)).lin
  filter_upwards [v.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.5)),
    gap_bound left_len right_len,prev_top.eventually
    ((right_len.goes fan_pos).eventually (eventually_ge_atTop 8))] with j hj z g
  have b : 8 ≤ nR (j-1) := g
  have b' : (8:ℝ) ≤ nR (j-1) := by exact_mod_cast b
  have v' : 1/(nR (j-1):ℝ)/decay^j < 0.5 := by simpa only [sub_zero] using hj
  have p := pow_pos dp j
  rw [skim_sq,minor,gapEnd,Nat.cast_sub (by omega : 2 ≤ nR (j-1))]
  push_cast
  constructor
  · rw [div_le_iff₀ (by linarith : 0<(nR (j-1):ℝ)-2)]
    rw [div_lt_iff₀ p,div_lt_iff₀ (by linarith)] at v'
    nlinarith only [v',mul_le_mul_of_nonneg_left b' p.le,p]
  · nlinarith only [z,mul_le_mul_of_nonneg_left b' p.le,p]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def cut (j : ℕ) := 0.2-10500*skim j/(1-√decay)
lemma cut_room : 0 < 1-√decay := by nlinarith [Real.sq_sqrt dp.le,du]
lemma cut_small (j : ℕ) : cut j ≤ 0.2 :=
  sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (skim_pos j).le) cut_room.le)

lemma cut_step (j : ℕ) : cut (j+1)=cut j+10500*skim j := by
  have h := cut_room
  unfold cut skim
  rw [pow_succ]
  field_simp
  ring

lemma cut_mono : StrictMono cut := strictMono_nat_of_lt_succ (fun j => by
  rw [cut_step];linarith [skim_pos j])

lemma fill_gap : ∀ᶠ j in atTop, ∀ u, Can u (cut j) (cut (j+1)) (spare j) := by
  have l : Tendsto cut atTop (𝓝 0.2) := by
    unfold cut
    simpa only [mul_zero,zero_div,sub_zero] using
      (((skim_zero.const_mul 10500).div_const (1-√decay)).const_sub 0.2)
  filter_upwards [allocated,gap_width,skim_zero.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<0.01)),l.eventually (lt_mem_nhds
    (by norm_num : (0.1:ℝ)<0.2))] with j h hj g f
  intro u
  have z := skim_pos j
  have p := h.range (by omega : j ≤ j+4)
  have M : cut j+((6+1:ℕ):ℝ)*(1500*skim j)=cut (j+1) := by
    rw [cut_step];norm_num;ring
  rw [←M]
  apply split_run u (f:=slot nL j) (h.2.1 j (by omega)).2.1 (by positivity)
    (le_of_lt f) (run_window p.1 z (le_of_lt g) hj.1 hj.2 u) 6 (gapEnd j)
    p.2.1.le le_rfl _ (M.le.trans (cut_small _))
  intro i hi
  obtain ⟨a,b⟩ := h.slot_gap (by omega : j ≤ j+4) hi
  unfold gapEnd;omega

lemma fill_later : ∀ᶠ N in atTop, ∀ u, Can u 0.1 0.2 (laterPart N) := by
  have l : Tendsto cut atTop (𝓝 0.2) := by
    unfold cut
    simpa only [mul_zero,zero_div,sub_zero] using
      (((skim_zero.const_mul 10500).div_const (1-√decay)).const_sub 0.2)
  obtain ⟨K,hK⟩ := eventually_atTop.1 fill_gap
  filter_upwards [allocated,eventually_ge_atTop K,l.eventually (lt_mem_nhds
    (by norm_num : (0.1:ℝ)<0.2))] with N h g f
  intro u
  have A := Can.combine (a:=0.1) (b:=0.2) (ι:={i : ℕ // N < i})
    (L:=fun i => cut i.val) (R:=fun i => cut (i.val+1)) (P:=fun i => spare i.val)
    (fun i => hK i.1 (g.trans i.2.le) u)
    (fun i => ⟨(le_of_lt f).trans (cut_mono i.2).le,cut_small _⟩)
    (fun i j v => by
      rcases lt_or_gt_of_ne (mt Subtype.ext v) with t|t
      · exact Or.inl (cut_mono.monotone t)
      · exact Or.inr (cut_mono.monotone t))
    (fun i j _ p q => Subtype.ext (h.later_unique i.2 j.2 p q))
  apply A.change
  intro k
  exact ⟨fun ⟨i,v⟩ => ⟨i,i.2,v⟩,fun ⟨i,p,v⟩ => ⟨⟨i,p⟩,v⟩⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

/-- Count positions from the bottom of a side of the frame. -/
def plain (r : Bool) (i : ℕ) := (if r then 3 else 2) + 2*i
def available (r : Bool) (N i : ℕ) := plain r i ∉ holes N
def rankAt (r : Bool) (N : ℕ) := Nat.nth (available r N)
def denom (r : Bool) (N i : ℕ) := plain r (rankAt r N i)
def lag (r : Bool) (N i : ℕ) := rankAt r N i-i
def fullLast (r : Bool) (N : ℕ) := nL N/2-(if r then 1 else 0)
def summit (r : Bool) (N : ℕ) := nL N+(if r then 1 else 2)

lemma plain_inc (r : Bool) : StrictMono (plain r) := by intro i k h;unfold plain;omega
lemma plain_le (r : Bool) (i : ℕ) : 2 ≤ plain r i := by unfold plain;split <;> omega
lemma plain_step (r : Bool) (i : ℕ) : plain r (i+1)=plain r i+2 := by unfold plain;omega

lemma available_inf (r : Bool) (N : ℕ) : (ofPred (available r N)).Infinite :=
  ((holes N).finite_toSet.preimage (plain_inc r).injective.injOn).infinite_compl
lemma rank_inc (r : Bool) (N : ℕ) : StrictMono (rankAt r N) :=
  Nat.nth_strictMono (available_inf r N)
lemma denom_inc (r : Bool) (N : ℕ) : StrictMono (denom r N) :=
  (plain_inc r).comp (rank_inc r N)
lemma denom_le (r : Bool) (N i : ℕ) : 2 ≤ denom r N i := plain_le r _
lemma denom_pos (r : Bool) (N i : ℕ) : 0 < denom r N i := by have := denom_le r N i;omega
lemma denom_free (r : Bool) (N i : ℕ) : denom r N i ∉ holes N :=
  Nat.nth_mem_of_infinite (available_inf r N) i

lemma rank_bounds (r : Bool) (N i : ℕ) : i ≤ rankAt r N i ∧ rankAt r N i ≤ i+30 := by
  classical
  refine ⟨(rank_inc r N).id_le i,?_⟩
  let s := Finset.range (rankAt r N i)
  have w : (s.filter (available r N)).card=i := by
    rw [←Nat.count_eq_card_filter_range]; exact Nat.count_nth_of_infinite (available_inf r N) i
  have e : (s.filter (fun k => ¬available r N k)).card ≤ (holes N).card := by
    refine Finset.card_le_card_of_injOn (plain r) ?_ (plain_inc r).injective.injOn
    intro k hk
    exact not_not.mp (Finset.mem_filter.mp hk).2
  have g := Finset.card_filter_add_card_filter_not (s:=s) (available r N)
  have g' : s.card=rankAt r N i := Finset.card_range _
  rw [w,g'] at g
  have := holes_card N
  omega

lemma lag_bounds (r : Bool) (N i : ℕ) : lag r N i ≤ 30 := by
  have := rank_bounds r N i;unfold lag;omega
lemma denom_eq (r : Bool) (N i : ℕ) :
    denom r N i=plain r i + 2*lag r N i := by
  have := rank_bounds r N i;unfold lag denom plain;omega

lemma lag_mono (r : Bool) (N : ℕ) : Monotone (lag r N) := by
  apply monotone_nat_of_le_succ
  intro i
  have := rank_inc r N (show i < i+1 by omega)
  unfold lag;omega

lemma denom_stride (r : Bool) (N i : ℕ) :
    denom r N i+2 ≤ denom r N (i+1) ∧ denom r N (i+1) ≤ denom r N i+62 := by
  rw [denom_eq,denom_eq,plain_step]
  have := lag_mono r N (show i ≤ i+1 by omega)
  have := lag_bounds r N (i+1)
  omega

lemma Allocated.early {r : Bool} {N i : ℕ} (h : Allocated N) (v : 2*plain r i ≤ nL N) :
    lag r N i=0 := by
  have g : rankAt r N i=i := by
    refine Nat.nth_of_forall (fun k hk u => ?_)
    have := (h.hole_bound u).1
    have := (plain_inc r).monotone hk
    omega
  unfold lag;omega

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def lastSlot (r : Bool) (N : ℕ) : ℕ := by
  classical
  exact Nat.count (available r N) (fullLast r N)

def Ready (N : ℕ) :=
  Allocated N ∧ Even (nL N) ∧ 100000000 ≤ nL N

lemma ready : ∀ᶠ N in atTop, Ready N := by
  filter_upwards [allocated,design.1,(left_len.goes one_pos).eventually
    (eventually_ge_atTop 100000000)] with N h g b
  exact ⟨h,g.1,b⟩

namespace Ready

variable {N : ℕ} (H : Ready N)
include H

lemma top_eq (r : Bool) : plain r (fullLast r N)=summit r N := by
  have a := Nat.even_iff.mp H.2.1
  have b := H.2.2
  cases r <;> simp only [plain,fullLast,summit,if_true,if_false,Bool.false_eq_true] <;> omega

lemma last_eq (r : Bool) : rankAt r N (lastSlot r N)=fullLast r N := by
  classical
  apply Nat.nth_count
  intro q
  have a := (H.1.hole_bound q).2
  rw [H.top_eq] at a
  unfold summit at a;omega

lemma last_denom (r : Bool) : denom r N (lastSlot r N)=summit r N := by
  rw [denom,H.last_eq,H.top_eq]

lemma last_bounds (r : Bool) :
    nL N/2 ≤ lastSlot r N+31 ∧ lastSlot r N ≤ nL N/2 := by
  have a := rank_bounds r N (lastSlot r N)
  rw [H.last_eq] at a
  unfold fullLast at a
  split at a <;> omega

lemma initial (r : Bool) {i : ℕ} (e : i ≤ 100) : denom r N i=plain r i := by
  have l := H.2.2
  rw [denom_eq,H.1.early (by unfold plain;split <;> omega : 2*plain r i ≤ nL N)]
  omega

lemma last_big (r : Bool) : 10000 ≤ lastSlot r N := by
  have := H.2.2;have := H.last_bounds r;omega

lemma late {r : Bool} {i : ℕ} (g : lag r N (i+1) ≠ 0) :
    nL N ≤ 3*plain r i := by
  have u : ¬2*plain r (i+1) ≤ nL N := fun v => g (H.1.early v)
  rw [plain_step] at u
  have := H.2.2
  omega

lemma used (r : Bool) {i : ℕ} (v : i ≤ lastSlot r N) : firstPart N (denom r N i) := by
  have := (denom_inc r N).monotone v
  rw [H.last_denom] at this
  unfold summit at this
  exact ⟨denom_pos _ _ _,by unfold gapEnd;split at this <;> omega,denom_free _ _ _⟩

lemma row_covers {r : Bool} {i : ℕ} (v : firstPart N (plain r i)) :
    ∃ j, j ≤ lastSlot r N ∧ denom r N j=plain r i := by
  obtain ⟨j,e⟩ := Nat.subset_range_nth (p:=available r N) (a:=i) v.2.2
  have eq : denom r N j=plain r i := congrArg (plain r) e
  refine ⟨j,?_,eq⟩
  apply (denom_inc r N).le_iff_le.mp
  rw [eq,H.last_denom]
  have a := Nat.even_iff.mp H.2.1
  have b := v.2.1
  unfold gapEnd plain at b
  unfold plain summit
  cases r <;> simp only [if_true,if_false,Bool.false_eq_true] at b ⊢ <;> omega

lemma bottom : firstPart N 1 := by
  have t := H.2.2
  refine ⟨one_pos,by unfold gapEnd;omega,fun v => ?_⟩
  have := (H.1.hole_bound v).1
  omega

lemma lower_set (k : ℕ) :
    firstPart N k ↔ k=1 ∨ ∃ r i, i ≤ lastSlot r N ∧ denom r N i=k := by
  constructor
  · intro h
    by_cases q : k=1
    · exact Or.inl q
    have hk := h.1
    obtain ⟨r,i,rfl⟩ : ∃ r i, plain r i=k := by
      by_cases u : k%2=0
      · exact ⟨false,(k-2)/2,by change 2+2*((k-2)/2)=k;omega⟩
      · exact ⟨true,(k-3)/2,by change 3+2*((k-3)/2)=k;omega⟩
    exact Or.inr ⟨r,H.row_covers h⟩
  · rintro (rfl|⟨r,i,v,rfl⟩)
    · exact H.bottom
    · exact H.used r v

end Ready

lemma denom_distinct {N i k : ℕ} {r s : Bool} (h : denom r N i=denom s N k) : r=s := by
  cases r <;> cases s <;> simp [denom,plain] at * <;> omega

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def footR (r : Bool) (N i : ℕ) := worth (denom r N i)
def riser (r : Bool) (N i : ℕ) := leap (footR r N i) (footR r N (i+1))
def dip (r : Bool) (N i : ℕ) := dropSlope (footR r N i) (footR r N (i+1))
def tilt (r : Bool) (N i : ℕ) := (200*(lag r N (i+1):ℝ))/(nL N:ℝ)

lemma foot_pos (r : Bool) (N i : ℕ) : 0 < footR r N i :=
  worth_pos (denom_pos _ _ _)
lemma foot_dec (r : Bool) (N : ℕ) : StrictAnti (footR r N) :=
  fun _ _ h => worth_anti (denom_pos _ _ _) (denom_inc _ _ h)
lemma riser_pos (r : Bool) (N i : ℕ) : 0 < riser r N i :=
  leap_pos (foot_pos _ _ _) (foot_pos _ _ _)
lemma dip_pos (r : Bool) (N i : ℕ) : 0 < dip r N i :=
  div_pos (sub_pos.mpr (foot_dec r N (show i < i+1 by omega))) (riser_pos r N i)
lemma dip_mul (r : Bool) (N i : ℕ) :
    dip r N i*riser r N i=footR r N i-footR r N (i+1) :=
  div_mul_cancel₀ _ (riser_pos r N i).ne'
lemma tilt_mono (r : Bool) (N : ℕ) : Monotone (tilt r N) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lag_mono r N (Nat.add_le_add_right h 1)))
      (by norm_num)) (by positivity)

namespace Ready
variable {N : ℕ} (H : Ready N)
include H

lemma big_nat : (100000000:ℝ) ≤ nL N := by exact_mod_cast H.2.2
lemma pos_den : 0 < (nL N:ℝ) := by linarith [H.big_nat]
lemma late_small {r : Bool} {i : ℕ} (h : lag r N (i+1) ≠ 0) : worth (plain r i) ≤ 3/(nL N:ℝ) := by
  have h' : (nL N:ℝ) ≤ 3*plain r i := by exact_mod_cast H.late h
  have := plain_le r i
  rw [worth,div_le_div_iff₀ (by exact_mod_cast (by omega : 0<plain r i)) H.pos_den,one_mul]
  exact h'

lemma tilt_range (r : Bool) (i : ℕ) :
    0 ≤ tilt r N i ∧ tilt r N i ≤ 6000/(nL N:ℝ) ∧ 6000/(nL N:ℝ) ≤ 0.0001 := by
  have x : (lag r N (i+1):ℝ) ≤ 30 := by exact_mod_cast lag_bounds r N (i+1)
  refine ⟨by unfold tilt;positivity,div_le_div_of_nonneg_right (by linarith) H.pos_den.le,?_⟩
  rw [div_le_iff₀ H.pos_den];linarith [H.big_nat]

lemma ratio_small (r : Bool) (i : ℕ) : footR r N i ≤ 2*footR r N (i+1) := by
  have l := denom_le r N i
  have q := denom_pos r N (i+1)
  have b : denom r N (i+1) ≤ 2*denom r N i := by
    by_cases z : lag r N (i+1)=0
    · rw [denom_eq r N (i+1),z,plain_step]
      have := denom_eq r N i;omega
    · have := H.late z
      have := H.2.2
      have := denom_stride r N i
      have := denom_eq r N i
      omega
  unfold footR worth
  rw [←mul_div_assoc,div_le_div_iff₀ (by have := denom_pos r N i;positivity) (by positivity)]
  simpa only [one_mul,mul_one] using (show (denom r N (i+1):ℝ) ≤ 2*(denom r N i) by
    exact_mod_cast b)

lemma stride_bounds (r : Bool) (i : ℕ) :
    footR r N i ≤ 0.71*riser r N i ∧ 2*footR r N (i+1) ≤ riser r N i ∧
    dip r N i ≤ 0.36 := by
  let a := footR r N i
  let b := footR r N (i+1)
  let l := riser r N i
  have p : 0<a := foot_pos _ _ _
  have q : 0<b := foot_pos _ _ _
  have f : b<a := foot_dec r N (show i < i+1 by omega)
  have v : a ≤ 2*b := H.ratio_small r i
  have t : 0<l := riser_pos _ _ _
  have e : l^2+(a-b)^2=(a+b)^2 := leap_sq p q
  have w : a ≤ 0.71*l := by nlinarith only [e,mul_le_mul_of_nonneg_left v p.le,p,t]
  refine ⟨w,leap_lower q f.le le_rfl,?_⟩
  change (a-b)/l ≤ 0.36
  rw [div_le_iff₀ t];linarith

lemma late_dip {r : Bool} {i : ℕ} (h : lag r N (i+1) ≠ 0) :
    dip r N i ≤ 100/(nL N:ℝ) := by
  have p := H.pos_den
  have a : footR r N i ≤ 3/(nL N:ℝ) := by
    apply le_trans _ (H.late_small h)
    exact worth_le (by have := plain_le r i;omega) (by rw [denom_eq];omega)
  have b := (H.stride_bounds r i).2.1
  have c : (denom r N (i+1):ℝ)-denom r N i ≤ 62 := by
    rw [sub_le_iff_le_add',←Nat.cast_ofNat (n:=62)]
    exact_mod_cast (denom_stride r N i).2
  apply (mul_le_mul_iff_left₀ (riser_pos r N i)).mp
  rw [dip_mul]
  have d := worth_diff (denom_pos r N i) (denom_inc r N (show i < i+1 by omega)).le
  change footR r N i-footR r N (i+1)=_*(footR r N i*footR r N (i+1)) at d
  rw [d]
  have x : (3:ℝ)/nL N=3*(1/(nL N:ℝ)) := by ring
  have y : (100:ℝ)/nL N=100*(1/(nL N:ℝ)) := by ring
  rw [x] at a;rw [y]
  have u := foot_pos r N (i+1)
  have v := foot_pos r N i
  have f := one_div_pos.mpr p
  linarith only [mul_le_mul_of_nonneg_right c (mul_pos v u).le,
    mul_le_mul_of_nonneg_right a u.le,mul_le_mul_of_nonneg_left b f.le,mul_pos f u]

end Ready
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def grade (r : Bool) (N i : ℕ) :=
  (tilt r N i-dip r N i)/(1+tilt r N i*dip r N i)

lemma grade_inc_aux {m n x y : ℝ} (a : 0 ≤ m) (b : m ≤ n) (c : n ≤ 0.0001)
    (p : 0<x) (q : 0<y) (v : y < x ∨ 2*y ≤ n-m) :
    (m-x)/(1+m*x) < (n-y)/(1+n*y) := by
  have u := a.trans b
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have t := mul_nonneg (sub_nonneg.mpr b) (mul_pos p q).le
  rcases v with v|v
  · linarith only [mul_pos (sub_pos.mpr v) (show 0<1+m*n by positivity),t,b]
  · have g : m*n ≤ 1 := by nlinarith
    linarith only [t,v,mul_le_mul_of_nonneg_right g q.le,
      mul_pos p (show 0<1+m*n by positivity)]

namespace Ready
variable {N : ℕ} (H : Ready N)
include H

lemma lean_range (r : Bool) (i : ℕ) : 0 ≤ tilt r N i ∧ tilt r N i ≤ 0.0001 :=
  ⟨(H.tilt_range r i).1,(H.tilt_range r i).2.1.trans (H.tilt_range r i).2.2⟩

lemma grade_inc (r : Bool) : StrictMono (grade r N) := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply grade_inc_aux (H.lean_range r i).1 (tilt_mono r N (show i ≤ i+1 by omega))
    (H.lean_range r (i+1)).2 (dip_pos _ _ _) (dip_pos _ _ _)
  rcases (lag_mono r N (show i+1 ≤ i+1+1 by omega)).eq_or_lt with e|e
  · left
    apply worth_drop (denom_pos r N i) (denom_inc r N (show i < i+1 by omega))
      (denom_inc r N (show i+1 < i+1+1 by omega))
    have t := denom_stride r N i
    have a := denom_eq r N (i+1)
    have b := denom_eq r N (i+1+1)
    rw [plain_step] at b;omega
  right
  have d := H.late_dip (by omega : lag r N (i+1+1) ≠ 0)
  have h : (lag r N (i+1):ℝ)+1 ≤ lag r N (i+1+1) := by exact_mod_cast e
  apply (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤2)).trans
  unfold tilt
  rw [←mul_div_assoc,←sub_div,div_le_div_iff_of_pos_right H.pos_den]
  linarith

lemma grade_bounds (r : Bool) (i : ℕ) : -0.36 ≤ grade r N i ∧ grade r N i ≤ 0.0001 := by
  have a := H.lean_range r i
  have u := dip_pos r N i
  have v := (H.stride_bounds r i).2.2
  have p := mul_nonneg a.1 u.le
  rw [grade,le_div_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  constructor <;> linarith

end Ready

/-- Tangency step in coordinates with an upward wall tangent (m,1). -/
def march (r : Bool) (N i : ℕ) : ℂ :=
  ⟨(footR r N (i+1)-footR r N i+tilt r N i*riser r N i)/width (tilt r N i),
   (riser r N i+tilt r N i*(footR r N i-footR r N (i+1)))/width (tilt r N i)⟩

lemma march_x (r : Bool) (N i : ℕ) :
    (march r N i).re=(tilt r N i-dip r N i)*riser r N i/width (tilt r N i) := by
  simp only [march,sub_mul,dip_mul];ring
lemma march_y (r : Bool) (N i : ℕ) :
    (march r N i).im=(1+tilt r N i*dip r N i)*riser r N i/width (tilt r N i) := by
  simp only [march,add_mul,one_mul,mul_assoc,dip_mul]
lemma march_grade (r : Bool) (N i : ℕ) :
    (march r N i).re=grade r N i*(march r N i).im := by
  rw [march_x,march_y,grade]
  have := dip_pos r N i
  have : 0 ≤ tilt r N i := by unfold tilt;positivity
  field_simp

lemma march_norm (r : Bool) (N i : ℕ) :
    ‖march r N i‖=footR r N i+footR r N (i+1) := by
  have e : riser r N i^2+(footR r N i-footR r N (i+1))^2=
      (footR r N i+footR r N (i+1))^2 := leap_sq (foot_pos _ _ _) (foot_pos _ _ _)
  apply (sq_eq_sq₀ (norm_nonneg _) (add_pos (foot_pos _ _ _) (foot_pos _ _ _)).le).mp
  rw [norm_sq_xy]
  simp only [march,div_pow,←add_div,square_width]
  rw [div_eq_iff (by positivity)]
  linear_combination (1+tilt r N i^2)*e

lemma march_proj (r : Bool) (N i : ℕ) :
    (march r N i).re-tilt r N i*(march r N i).im=
      width (tilt r N i)*(footR r N (i+1)-footR r N i) := by
  have := width_positive (tilt r N i)
  simp only [march]
  field_simp
  linear_combination (footR r N i-footR r N (i+1))*square_width (tilt r N i)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma width_limits {m : ℝ} (a : 0 ≤ m) : 1 ≤ width m ∧ width m ≤ 1+m := by
  have t := square_width m
  have p := width_positive m
  constructor <;> nlinarith [sq_nonneg m]

lemma scale_slip {m D x y : ℝ} (a : 0 ≤ m) (q : |x| ≤ D) (r : |y| ≤ D) :
    |(x+m*y)/width m-x| ≤ 2*m*D := by
  obtain ⟨p,u⟩ := width_limits a
  have d := (abs_nonneg x).trans q
  have t := width_positive m
  rw [div_sub' t.ne',abs_div,abs_of_pos t,div_le_iff₀ t]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) p)
  have l := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr p)
  have l' := l.trans (mul_le_mul_of_nonneg_right (by linarith : width m-1 ≤ m) d)
  have h := mul_le_mul_of_nonneg_left r a
  rw [show x+m*y-width m*x=m*y-(width m-1)*x by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr p)]
  linarith

namespace Ready
variable {N : ℕ} (H : Ready N)
include H

lemma march_delta (r : Bool) (i : ℕ) :
    |(march r N i).re-(footR r N (i+1)-footR r N i)| ≤ 2*tilt r N i*riser r N i ∧
    |(march r N i).im-riser r N i| ≤ 2*tilt r N i*riser r N i := by
  have w := H.stride_bounds r i
  have t := (H.lean_range r i).1
  have q := foot_pos r N (i+1)
  have v := foot_dec r N (show i < i+1 by omega)
  have l := riser_pos r N i
  have x : |footR r N (i+1)-footR r N i| ≤ riser r N i := by
    rw [abs_of_neg (sub_neg.mpr v)];linarith only [w.1,l,q]
  have y : |riser r N i| ≤ riser r N i := (abs_of_pos l).le
  exact ⟨scale_slip t x y,scale_slip t y (by rw [abs_sub_comm];exact x)⟩

lemma climb (r : Bool) (i : ℕ) :
    0.999*riser r N i ≤ (march r N i).im ∧ (march r N i).im ≤ 1.001*riser r N i := by
  have a := abs_le.mp (H.march_delta r i).2
  have t := riser_pos r N i
  have q := mul_le_mul_of_nonneg_right (H.lean_range r i).2 t.le
  constructor <;> linarith

lemma width_error (r : Bool) (i : ℕ) : 2*tilt r N i*riser r N i ≤ 72000*thin N^2 := by
  by_cases d : lag r N (i+1)=0
  · simp only [tilt,d,Nat.cast_zero,mul_zero,zero_div,zero_mul];positivity
  have a : footR r N i ≤ 3/(nL N:ℝ) := by
    apply le_trans _ (H.late_small d)
    exact worth_le (by have := plain_le r i;omega) (by rw [denom_eq];omega)
  have b := leap_upper (foot_pos _ _ _) (foot_pos _ _ _) a
    ((foot_dec r N (show i < i+1 by omega)).le.trans a)
  have c : riser r N i ≤ 2*(3/(nL N:ℝ)) := b
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (H.tilt_range r i).2.1
    (by norm_num : (0:ℝ) ≤ 2)) c (riser_pos _ _ _).le (by positivity)).trans
  change _ ≤ 72000*(1/(nL N:ℝ))^2
  exact le_of_eq (by ring)

end Ready

def straightStep (r : Bool) (i : ℕ) := leap (worth (plain r i)) (worth (plain r (i+1)))

lemma worth_band {i j : ℕ} {t : ℝ} (p : 0 < i) (a : i ≤ j) (b : j ≤ i+62)
    (h : worth i ≤ 3*t) : worth i-worth j ≤ 558*t^2 := by
  have c := worth_pos p
  have v := worth_pos (by omega : 0<j)
  have l : (j:ℝ)-(i:ℝ) ≤ 62 := by
    rw [sub_le_iff_le_add'];exact_mod_cast b
  rw [worth_diff p a]
  have d := (worth_le p a).trans h
  have u := mul_le_mul h d v.le (c.le.trans h)
  linarith only [mul_le_mul_of_nonneg_right l (mul_pos c v).le,u]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma plain_pos (r : Bool) (i : ℕ) : 0 < plain r i := by have := plain_le r i;omega

lemma Ready.step_error {N : ℕ} (H : Ready N) (r : Bool) (i : ℕ) :
    |riser r N i-straightStep r i| ≤ 1116*thin N^2 := by
  by_cases g : lag r N (i+1)=0
  · have h : lag r N i=0 := by have := lag_mono r N (show i ≤ i+1 by omega);omega
    simp only [riser,straightStep,footR,denom_eq,h,g,mul_zero,add_zero,sub_self,abs_zero]
    positivity
  have h : worth (plain r i) ≤ 3*thin N := by
    change _ ≤ 3*(1/(nL N:ℝ))
    rw [←mul_div_assoc,mul_one];exact H.late_small g
  have a : plain r i ≤ denom r N i := by rw [denom_eq];omega
  have b : plain r (i+1) ≤ denom r N (i+1) := by rw [denom_eq];omega
  have c := (plain_inc r) (show i < i+1 by omega)
  have d := (denom_inc r N) (show i < i+1 by omega)
  have w := worth_band (plain_pos r i) (a.trans d.le)
    (by rw [denom_eq,plain_step];have := lag_bounds r N (i+1);omega) h
  have L : 2*footR r N (i+1) ≤ straightStep r i :=
    leap_lower (foot_pos _ _ _) (worth_le (plain_pos _ _) (a.trans d.le))
      (worth_le (plain_pos _ _) b)
  have U : straightStep r i ≤ 2*worth (plain r i) :=
    leap_upper (worth_pos (plain_pos _ _)) (worth_pos (plain_pos _ _)) le_rfl
      (worth_le (plain_pos _ _) c.le)
  have M : riser r N i ≤ 2*worth (plain r i) :=
    leap_upper (foot_pos _ _ _) (foot_pos _ _ _) (worth_le (plain_pos _ _) a)
      (worth_le (plain_pos _ _) (a.trans d.le))
  change worth (plain r i)-footR r N (i+1) ≤ 558*thin N^2 at w
  have N' := (H.stride_bounds r i).2.1
  rw [abs_le];constructor <;> linarith

def hike (r : Bool) (N i : ℕ) := ∑ k ∈ Finset.range i, march r N k
def runLength (r : Bool) (i : ℕ) := ∑ k ∈ Finset.range i, straightStep r k
lemma hike_zero (r : Bool) (N : ℕ) : hike r N 0=0 := by simp [hike]
lemma hike_succ (r : Bool) (N i : ℕ) :
    hike r N (i+1)=hike r N i+march r N i := Finset.sum_range_succ _ _
lemma run_succ (r : Bool) (i : ℕ) :
    runLength r (i+1)=runLength r i+straightStep r i := Finset.sum_range_succ _ _

lemma Ready.total_error {N : ℕ} (H : Ready N) (r : Bool) (i : ℕ) :
    |(hike r N i).re-(footR r N i-footR r N 0)| ≤ i*(74000*thin N^2) ∧
    |(hike r N i).im-runLength r i| ≤ i*(74000*thin N^2) := by
  induction i with
  | zero => simp [hike,runLength]
  | succ i ih =>
    obtain ⟨a,b⟩ := H.march_delta r i
    have d := abs_le.mp (a.trans (H.width_error r i))
    have e := abs_le.mp (b.trans (H.width_error r i))
    have g := abs_le.mp (H.step_error r i)
    have v := abs_le.mp ih.1
    have w := abs_le.mp ih.2
    simp only [hike_succ,run_succ,add_re,add_im,Nat.cast_add_one,abs_le]
    constructor
    · constructor <;> linarith only [v,d,sq_nonneg (thin N)]
    · constructor <;> linarith only [w,e,g,sq_nonneg (thin N)]

lemma Ready.sum_error {N : ℕ} (H : Ready N) (r : Bool) {i : ℕ} (v : i ≤ lastSlot r N) :
    |(hike r N i).re-(footR r N i-footR r N 0)| ≤ 74000*thin N ∧
    |(hike r N i).im-runLength r i| ≤ 74000*thin N := by
  have b : (i:ℝ) ≤ nL N := by exact_mod_cast (show i ≤ nL N by have := H.last_bounds r;omega)
  have t : i*(74000*thin N^2) ≤ 74000*thin N := by
    apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 74000*thin N^2)).trans
    change (nL N:ℝ)*(74000*(1/(nL N:ℝ))^2) ≤ 74000*(1/(nL N:ℝ))
    have := H.pos_den
    field_simp
    exact le_rfl
  exact ⟨(H.total_error r i).1.trans t,(H.total_error r i).2.trans t⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def valStep (k : ℕ) := leap (worth k) (worth (k+2))
lemma valStep_eq (r : Bool) (i : ℕ) : straightStep r i=valStep (plain r i) := by
  rw [straightStep,plain_step,valStep]

lemma step_decreases {i j : ℕ} (p : 0 < i) (q : i ≤ j) : valStep j ≤ valStep i := by
  have b := worth_pos (by omega : 0<j+2)
  have e := mul_le_mul (worth_le p q) (worth_le (by omega : 0 < i+2) (by omega : i+2 ≤ j+2))
    b.le (worth_pos p).le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e) two_pos.le

def sigStep (r : Bool) (i : ℕ) : Signal :=
  let v := Signal.num (plain r i)
  2*Signal.root (1/v*(1/(v+2)))
def sigRun (r : Bool) : ℕ → Signal
  | 0 => 0
  | i+1 => sigRun r i + sigStep r i

lemma val_plain (r : Bool) (i : ℕ) : (Signal.num (plain r i)).a=(plain r i:ℝ) := by
  have h := plain_le r i
  rw [Signal.num,if_neg (by omega),if_neg (by omega)]
  rfl

lemma sigStep_eq (r : Bool) (i : ℕ) : (sigStep r i).a=straightStep r i := by
  let v := Signal.num (plain r i)
  change 2*√(1/v.a*(1/(v.a+2)))=_
  rw [show v.a=(plain r i:ℝ) from val_plain _ _,valStep_eq,valStep,leap,worth,worth]
  push_cast
  rfl

lemma sigRun_eq (r : Bool) (i : ℕ) : (sigRun r i).a=runLength r i := by
  induction i with
  | zero => rw [runLength,Finset.range_zero,Finset.sum_empty];rfl
  | succ i ih =>
    rw [run_succ,←ih,←sigStep_eq]
    rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6000 in
lemma first_pairs :
    0.37 < runLength false 10-runLength true 10 ∧
    runLength false 11-runLength true 10 < 0.46 := by
  rw [←sigRun_eq,←sigRun_eq,←sigRun_eq]
  have a := Signal.pos (sigRun false 10-sigRun true 10-37/100) (by decide +kernel)
  have b := Signal.pos (46/100-(sigRun false 11-sigRun true 10)) (by decide +kernel)
  change 0 < (sigRun false 10).a-(sigRun true 10).a-37/100 at a
  change 0 < 46/100-((sigRun false 11).a-(sigRun true 10).a) at b
  constructor <;> linarith

lemma all_pairs {k : ℕ} (p : 10 ≤ k) :
    0.37 < runLength false k-runLength true k ∧
    runLength false k-runLength true k < 0.46 := by
  have z : runLength false 10-runLength true 10 ≤ runLength false k-runLength true k := by
    apply tail_le (f:=fun i => runLength false i-runLength true i) p
    intro i _ _
    rw [run_succ,run_succ]
    have e : straightStep true i ≤ straightStep false i := by
      rw [valStep_eq,valStep_eq];exact step_decreases (plain_pos _ _) (by simp [plain])
    linarith
  have y : runLength false (k+1)-runLength true k ≤ runLength false 11-runLength true 10 := by
    apply tail_ge (f:=fun i => runLength false (i+1)-runLength true i) p
    intro i _ _
    rw [run_succ false (i+1),run_succ true i]
    have e : straightStep false (i+1) ≤ straightStep true i := by
      rw [valStep_eq,valStep_eq];exact step_decreases (plain_pos _ _) (by simp [plain];omega)
    linarith
  rw [run_succ] at y
  have x : 0 < straightStep false k :=
    leap_pos (worth_pos (plain_pos _ _)) (worth_pos (plain_pos _ _))
  exact ⟨first_pairs.1.trans_le z,by linarith [first_pairs.2]⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma step_limits (r : Bool) (i : ℕ) :
    2*worth (plain r (i+1)) ≤ straightStep r i ∧
    straightStep r i ≤ 2*worth (plain r i) := by
  have a := worth_pos (plain_pos r i)
  have b := worth_pos (plain_pos r (i+1))
  have t := worth_le (plain_pos r i) ((plain_inc r) (show i < i+1 by omega)).le
  exact ⟨leap_lower b t le_rfl,leap_upper a b le_rfl t⟩

lemma straight_grows (r : Bool) : Tendsto (runLength r) atTop atTop := by
  have g := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0:ℝ)<1/3)
  refine tendsto_atTop_mono (fun k => ?_) g
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (step_limits r i).1
  have u : (plain r (i+1):ℝ) ≤ 6*((i:ℝ)+1) := by
    exact_mod_cast (show plain r (i+1) ≤ 6*(i+1) by unfold plain;split <;> omega)
  have v := plain_pos r (i+1)
  unfold worth
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma run_increases (r : Bool) : StrictMono (runLength r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [run_succ]
  exact lt_add_of_pos_right _ ((mul_pos two_pos
    (worth_pos (plain_pos r (i+1)))).trans_le (step_limits r i).1)

def arrive (r : Bool) (N : ℕ) := hike r N (lastSlot r N)
def benchmark (r : Bool) (N : ℕ) := runLength r (nL N/2)
lemma benchmark_grows (r : Bool) : Tendsto (benchmark r) atTop atTop := by
  apply (straight_grows r).comp
  apply tendsto_atTop.2
  intro k
  filter_upwards [(left_len.goes one_pos).eventually (eventually_ge_atTop (2*k))] with j hj
  omega

namespace Ready
variable {N : ℕ} (H : Ready N)
include H

lemma small_total : 0 < thin N ∧ 75000*thin N ≤ 0.001 := by
  change 0 < 1/(nL N:ℝ) ∧ 75000*(1/(nL N:ℝ)) ≤ 0.001
  rw [←mul_div_assoc,div_le_iff₀ H.pos_den]
  exact ⟨one_div_pos.mpr H.pos_den,by linarith [H.big_nat]⟩

lemma last_error (r : Bool) :
    benchmark r N - runLength r (lastSlot r N) ≤ 124*thin N := by
  have a := H.last_bounds r
  have x : ∀ k, lastSlot r N ≤ k → straightStep r k ≤ 4*thin N := by
    intro k hk
    have b : (nL N:ℝ) ≤ 2*plain r k := by
      exact_mod_cast (show nL N ≤ 2*plain r k by
        have := H.2.2;unfold plain;split <;> omega)
    have c := plain_pos r k
    apply (step_limits r k).2.trans
    change 2*(1/(plain r k:ℝ)) ≤ 4*(1/(nL N:ℝ))
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) H.pos_den]
    linarith
  have v := tail_ge (f:=fun i => runLength r i-(i:ℝ)*(4*thin N)) a.2
    (fun i hi _ => by rw [run_succ,Nat.cast_add_one];linarith only [x i hi])
  have z : ((nL N/2:ℕ):ℝ) ≤ (lastSlot r N:ℝ)+31 := by exact_mod_cast a.1
  unfold benchmark
  linarith only [v,mul_le_mul_of_nonneg_right z H.small_total.1.le]

lemma height_error (r : Bool) : |(arrive r N).im-benchmark r N| ≤ 0.001 := by
  have a := abs_le.mp (H.sum_error r (i:=lastSlot r N) le_rfl).2
  have b : runLength r (lastSlot r N) ≤ benchmark r N := (run_increases r).monotone (H.last_bounds r).2
  have e := H.last_error r
  unfold arrive
  exact abs_le.mpr ⟨by linarith [H.small_total.1,H.small_total.2],
    by linarith [H.small_total.1,H.small_total.2]⟩

lemma excess :
    0.368 < (arrive false N).im-(arrive true N).im ∧
    (arrive false N).im-(arrive true N).im < 0.462 := by
  have x := abs_le.mp (H.height_error false)
  have y := abs_le.mp (H.height_error true)
  have w : 0.37 < benchmark false N-benchmark true N ∧ benchmark false N-benchmark true N < 0.46 :=
    all_pairs (by have := H.2.2;omega)
  constructor <;> linarith

end Ready

lemma high_rise (r : Bool) : Tendsto (fun N => (arrive r N).im) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [ready,(benchmark_grows r).eventually (eventually_ge_atTop (x+0.001))] with N h v
  linarith [abs_le.mp (h.height_error r)]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def Inset (r : Bool) (c : ℝ) := if r then c=1.01 else 1.75 ≤ c ∧ c ≤ 1.84
def shoe (r : Bool) := if r then (1/3:ℝ) else (1/2:ℝ)
def toeH (r : Bool) (c : ℝ) := √((1+shoe r)^2-(c-shoe r)^2)
def toeSlope (r : Bool) (c : ℝ) := (shoe r-c)/toeH r c
def toe (r : Bool) (c : ℝ) : ℂ := ⟨shoe r-c,toeH r c⟩
def stave (r : Bool) (N : ℕ) (c : ℝ) (i : ℕ) := toe r c+hike r N i
def headPt (r : Bool) (N : ℕ) (c : ℝ) := stave r N c (lastSlot r N)

lemma shoe_range (r : Bool) : 0.33 ≤ shoe r ∧ shoe r ≤ 0.5 := by cases r <;> norm_num [shoe]
lemma Ready.shoe_eq {N : ℕ} (H : Ready N) (r : Bool) : footR r N 0=shoe r := by
  rw [footR,H.initial _ (by omega)]
  cases r <;> norm_num [worth,plain,shoe]

namespace Inset
variable {r : Bool} {c : ℝ} (h : Inset r c)
include h

lemma range : 1.01 ≤ c ∧ c ≤ 1.84 ∧ 0.67 ≤ c-shoe r ∧ 2*shoe r+0.32 ≤ c := by
  cases r
  · change 1.75 ≤ c ∧ c ≤ 1.84 at h
    norm_num [shoe];constructor <;> first | linarith | exact ⟨by linarith,by linarith,by linarith⟩
  · change c=1.01 at h
    subst c;norm_num [shoe]

lemma height_sq : toeH r c^2=(1+shoe r)^2-(c-shoe r)^2 := by
  have a := h.range
  have q := shoe_range r
  apply Real.sq_sqrt
  cases r
  · norm_num [shoe] at *
    nlinarith
  · change c=1.01 at h
    subst c;norm_num [shoe]

lemma limits : (if r then 1.148 else 0.67) < toeH r c ∧
    toeH r c < (if r then 1.15 else 0.83) := by
  have a := h.height_sq
  have u : 0 ≤ toeH r c := Real.sqrt_nonneg _
  cases r
  · change 1.75 ≤ c ∧ c ≤ 1.84 at h
    norm_num [shoe] at a ⊢
    constructor <;> nlinarith
  · change c=1.01 at h
    subst c;norm_num [shoe] at a ⊢
    constructor <;> nlinarith

lemma height : 0.67 < toeH r c ∧ toeH r c < 1.15 := by
  have t := h.limits
  split at t <;> constructor <;> linarith

lemma slope : (if r then -0.6 else -2.01) < toeSlope r c ∧
    toeSlope r c < (if r then -0.58 else -1.5) := by
  have l : 0 < toeH r c := by linarith [h.height.1]
  rw [toeSlope,lt_div_iff₀ l,div_lt_iff₀ l]
  have t := h.limits
  cases r
  · change 1.75 ≤ c ∧ c ≤ 1.84 at h
    norm_num [shoe] at t ⊢
    constructor <;> linarith
  · change c=1.01 at h
    norm_num [shoe] at t ⊢
    constructor <;> linarith

lemma interval : -2.01 < toeSlope r c ∧ toeSlope r c < -0.58 := by
  have t := h.slope
  split at t <;> constructor <;> linarith

lemma contact : ‖toe r c‖=1+shoe r := by
  have t := shoe_range r
  apply (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
  rw [norm_sq_xy];simp only [toe,h.height_sq];ring

end Inset

lemma toeEnds :
    0.829 < toeH false 1.75 ∧ toeH false 1.84 < 0.675 := by
  have a : Inset false 1.75 := by norm_num [Inset]
  have b : Inset false 1.84 := by norm_num [Inset]
  have v := a.height_sq
  have w := b.height_sq
  norm_num [shoe] at v w
  constructor
  · nlinarith [a.height.1]
  · nlinarith [b.height.1]

lemma first_toe (r : Bool) (N : ℕ) (c : ℝ) : stave r N c 0=toe r c := by
  rw [stave,hike_zero,add_zero]
lemma stave_step (r : Bool) (N : ℕ) (c : ℝ) (i : ℕ) :
    stave r N c (i+1)=stave r N c i+march r N i := by
  rw [stave,stave,hike_succ,add_assoc]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def headR (r : Bool) (N : ℕ) := (side r N:ℝ)/summit r N
def upLeg (r : Bool) (N : ℕ) := (headR r N+(actual r N).B.r)/width dSeed
def socket (r : Bool) (N : ℕ) : Bead ℝ :=
  ⟨(actual r N).B.x - dSeed*upLeg r N,
    (actual r N).B.y - upLeg r N, headR r N⟩
def post (r : Bool) (N : ℕ) := placed r N (socket r N)
def socketLim (r : Bool) : Bead ℝ :=
  let d := (sideUnit r+baseline.B.r)/width dSeed
  ⟨baseline.B.x-dSeed*d,baseline.B.y-d,sideUnit r⟩

lemma headR_lim (r : Bool) : Tendsto (headR r) atTop (𝓝 (sideUnit r)) := by
  have h := (side_mass r).ratio (left_len.add_nat (if r then 1 else 2)) one_pos
  have d := h.lim
  rw [div_one] at d
  exact d

lemma socket_lim (r : Bool) : Tracks (socket r) (socketLim r) := by
  have a := headR_lim r
  obtain ⟨b,c,d⟩ := (end_fit r).2.1
  have e := (a.add d.lim).div_const (width dSeed)
  exact ⟨b.lim.sub (e.const_mul dSeed),c.lim.sub e,a⟩

def SocketBounds (D : Bead ℝ) :=
  -1.72 < D.x ∧ D.x < -1.59 ∧ -2.72 < D.y ∧ D.y < -2.63 ∧ 0.999 < D.r ∧ D.r < 1.111

lemma socket_bounds (r : Bool) : ∀ᶠ j in atTop, SocketBounds (socket r j) := by
  apply lim_box (socket_lim r)
  have a : 0.999 < sideUnit r ∧ sideUnit r < 1.111 := by
    cases r
    · norm_num [sideUnit]
    · change 0.999 < fan ∧ fan < 1.111; constructor <;> linarith [fan_bounds]
  have d : 1.886 < width dSeed ∧ width dSeed < 1.888 := by
    have p := width_positive dSeed
    have h := square_width dSeed
    rw [show dSeed=(1.6:ℝ) by norm_num [dSeed]] at *
    constructor <;> nlinarith
  obtain ⟨_,_,_,_,u,v,b,c,_⟩ := base_bounds
  have f : 1.512 < baseline.B.r ∧ baseline.B.r < 1.513 := by
    change 1.512 < fan*fan*fan*fan ∧ fan*fan*fan*fan < 1.513
    rw [show fan*fan*fan*fan=1.5129 by
      rw [show fan*fan*fan*fan=fan^2*fan^2 by ring,show fan^2=1.23 by linarith [fan_sq]];norm_num]
    norm_num
  have e : 1.329 < (sideUnit r+baseline.B.r)/width dSeed ∧
      (sideUnit r+baseline.B.r)/width dSeed < 1.392 := by
    rw [lt_div_iff₀ (width_positive _),div_lt_iff₀ (width_positive _)]
    constructor <;> linarith
  simp only [socketLim]
  change 1.329 < (sideUnit r+baseline.B.r)/width dSeed ∧ _ at e
  have z : dSeed=1.6 := by norm_num [dSeed]
  rw [z] at e ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,a⟩

lemma post_lim (r : Bool) :
    Tendsto (fun N => (post r N).z) atTop (𝓝 (edge r:ℂ)) ∧
    Tendsto (fun N => (post r N).r) atTop (𝓝 0) := by
  have h := socket_lim r
  have v := (flip_cont r).continuousAt.tendsto.comp h.center
  have g := (anchor_fit r).lim.add ((side_small r).lim.ofReal.mul (head_fit.lim.mul v))
  have y := (side_small r).lim.mul h.2.2
  rw [ofReal_zero,zero_mul,add_zero] at g
  rw [zero_mul] at y
  exact ⟨g,y⟩

lemma Ready.post_r {N : ℕ} (H : Ready N) (r : Bool) :
    (post r N).r = footR r N (lastSlot r N) := by
  have g := (H.1.g (by omega : N ≤ N+4)).positive r
  change 1/(side r N:ℝ)*((side r N:ℝ)/summit r N)=worth _
  rw [H.last_denom,worth,one_div,←mul_div_assoc,inv_mul_cancel₀ g.ne']

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma len_window : 0.09 < len ∧ len < 0.11 := by
  have a := Real.log_le_sub_one_of_pos fan_pos
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr fan_pos)
  have c : fan⁻¹ < 0.91 := by
    rw [←one_div,div_lt_iff₀ fan_pos];linarith [fan_bounds.1]
  rw [Real.log_inv] at b
  unfold len;constructor <;> linarith [fan_bounds.2]

def shiftX (r : Bool) (N : ℕ) := mirror r ((post r N).z.re-len/2)
def plunge (r : Bool) (N : ℕ) (c : ℝ) := √(‖headPt r N c‖^2-(shiftX r N)^2)
def ground (r : Bool) (N : ℕ) (c : ℝ) := (post r N).z.im-plunge r N c

structure Loft (N : ℕ) : Prop where
  ready : Ready N
  x : ∀ r, -0.06 < shiftX r N ∧ shiftX r N < -0.04
  y : ∀ r, |(post r N).z.im| < 0.001
  rad : ∀ r, (post r N).r < 0.001
  long : ∀ r, 100000 < (arrive r N).im

lemma lofty : ∀ᶠ N in atTop, Loft N := by
  have b (r : Bool) : ∀ᶠ N in atTop, (-0.06 < shiftX r N ∧ shiftX r N < -0.04) ∧
      |(post r N).z.im| < 0.001 ∧ (post r N).r < 0.001 ∧ 100000 < (arrive r N).im := by
    have p : Tendsto (fun N => (post r N).z.re) atTop (𝓝 (edge r)) :=
      continuous_re.continuousAt.tendsto.comp (post_lim r).1
    have q : Tendsto (fun N => (post r N).z.im) atTop (𝓝 0) :=
      continuous_im.continuousAt.tendsto.comp (post_lim r).1
    have t := (p.sub_const (edge r)).abs
    rw [sub_self,abs_zero] at t
    have u := q.abs
    rw [abs_zero] at u
    filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.001)),
      u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.001)),
      (post_lim r).2.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.001)),
      (high_rise r).eventually (eventually_gt_atTop 100000)] with j e f g v
    refine ⟨?_,f,g,v⟩
    have s := abs_lt.mp e
    cases r <;> simp only [shiftX,mirror,edge,Bool.false_eq_true,if_false,if_true] at s ⊢
      <;> constructor <;> linarith only [s,len_window]
  filter_upwards [ready,eventually_all.mpr b] with N h v
  exact ⟨h,fun r => (v r).1,fun r => (v r).2.1,fun r => (v r).2.2.1,fun r => (v r).2.2.2⟩

lemma Ready.stave_x {N : ℕ} (H : Ready N) (r : Bool) (c : ℝ) {i : ℕ} (v : i ≤ lastSlot r N) :
    |(stave r N c i).re-(footR r N i-c)| ≤ 0.001 := by
  have a := abs_le.mp (H.sum_error r v).1
  rw [H.shoe_eq] at a
  simp only [stave,toe,add_re,abs_le]
  constructor <;> linarith [H.small_total.1,H.small_total.2]

namespace Loft
variable {N : ℕ} {r : Bool} {c : ℝ} (H : Loft N) (h : Inset r c)
include H h

lemma head_box :
    -2 < (headPt r N c).re ∧ (headPt r N c).re < -1 ∧
    100000 < (headPt r N c).im := by
  have a := abs_le.mp (H.ready.stave_x r c le_rfl)
  have b := h.range
  have p := foot_pos r N (lastSlot r N)
  have v := H.rad r
  rw [H.ready.post_r] at v
  refine ⟨by unfold headPt;linarith,by unfold headPt;linarith,?_⟩
  change 100000 < toeH r c+(arrive r N).im
  linarith [h.height,H.long r]

lemma plunge_box :
    (headPt r N c).im ≤ plunge r N c ∧ plunge r N c ≤ (headPt r N c).im+0.001 ∧
    plunge r N c^2=‖headPt r N c‖^2-(shiftX r N)^2 := by
  have t := H.head_box h
  have s := H.x r
  have n := norm_sq_xy (headPt r N c)
  have p : 0 ≤ ‖headPt r N c‖^2-(shiftX r N)^2 := by
    nlinarith only [n,t.2.1,s.1,s.2,sq_nonneg (headPt r N c).im]
  have a : 0 ≤ plunge r N c := Real.sqrt_nonneg _
  have v : plunge r N c ^ 2 = _ := Real.sq_sqrt p
  refine ⟨?_,?_,v⟩
  · nlinarith only [v,a,n,s.1,s.2,t.2.1]
  · nlinarith only [v,n,t.1,t.2.1,t.2.2]

lemma ground_bounds :
    -0.002 ≤ ground r N c+(toeH r c+(arrive r N).im) ∧
    ground r N c+(toeH r c+(arrive r N).im) ≤ 0.001 := by
  have y := abs_lt.mp (H.y r)
  have e : (headPt r N c).im=toeH r c+(arrive r N).im := rfl
  unfold ground
  constructor <;> linarith only [y,e,(H.plunge_box h).1,(H.plunge_box h).2.1]

end Loft
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def centerHub (N : ℕ) : ℂ := ⟨len/2,ground true N 1.01⟩
def goalPt (r : Bool) (N : ℕ) := flipX r ((post r N).z-centerHub N)

lemma ground_cont (r : Bool) (N : ℕ) : Continuous (ground r N) := by
  have hx : Continuous (fun c : ℝ => shoe r-c) := by fun_prop
  have hy : Continuous (toeH r) := by unfold toeH;fun_prop
  have hz : Continuous (toe r) := by
    have e : toe r = fun c => ((shoe r-c:ℝ):ℂ)+(toeH r c:ℂ)*I := by
      funext c;exact (re_add_im (toe r c)).symm
    rw [e];fun_prop
  unfold ground plunge headPt stave
  fun_prop

lemma inset_R : Inset true 1.01 := rfl
lemma Loft.matching {N : ℕ} (H : Loft N) (r : Bool) :
    ∃ c, Inset r c ∧ ground r N c=(centerHub N).im := by
  cases r
  · have R := H.ground_bounds inset_R
    have L := H.ground_bounds (show Inset false 1.75 by norm_num [Inset])
    have K := H.ground_bounds (show Inset false 1.84 by norm_num [Inset])
    have A := H.ready.excess
    have W : 1.148 < toeH true 1.01 ∧ toeH true 1.01 < 1.15 := inset_R.limits
    have e : ground true N 1.01 ∈ Icc (ground false N 1.75) (ground false N 1.84) := by
      exact ⟨by linarith [toeEnds.1],by linarith [toeEnds.2]⟩
    obtain ⟨c,h,g⟩ := intermediate_value_Icc (by norm_num) (ground_cont false N).continuousOn e
    exact ⟨c,h,g⟩
  · exact ⟨1.01,inset_R,rfl⟩

def Quiet (p : ℂ) := ‖p‖=1 ∧ 0.9999 ≤ p.re ∧ p.re ≤ 1 ∧ -0.0001 ≤ p.im ∧ p.im ≤ 0

lemma quiet_turn {z w : ℂ} (xz : -2 < z.re ∧ z.re < -1) (yz : 100000 < z.im)
    (xw : -0.06 < w.re ∧ w.re < -0.04) (yw : z.im ≤ w.im ∧ w.im ≤ z.im+0.001)
    (g : ‖w‖^2=‖z‖^2) : ∃ p : ℂ, Quiet p ∧ p*z=w := by
  let p := w/z
  have v : 100000 < ‖z‖ := yz.trans_le (im_le_norm z)
  have t : 0 < ‖z‖ := by linarith
  have e : p*z=w := div_mul_cancel₀ _ (norm_pos_iff.mp t)
  have a : ‖p‖=1 := by
    rw [show p=w/z by rfl,norm_div,(sq_eq_sq₀ (norm_nonneg _) t.le).mp g,div_self t.ne']
  have d : ‖p-1‖ ≤ 0.0001 := by
    apply (mul_le_mul_iff_left₀ t).mp
    rw [←norm_mul,sub_mul,e,one_mul]
    apply (point_size _).trans
    rw [sub_re,sub_im,abs_of_pos (by linarith : 0<w.re-z.re),
      abs_of_nonneg (by linarith : 0 ≤ w.im-z.im)]
    linarith
  have m := (abs_le.mp ((abs_re_le_norm _).trans d)).1
  have n := (abs_le.mp ((abs_im_le_norm _).trans d)).1
  rw [sub_re,one_re] at m;rw [sub_im,one_im] at n
  refine ⟨p,⟨a,by linarith,(re_le_norm p).trans a.le,by linarith,?_⟩,e⟩
  have eq := congrArg Complex.re e
  rw [mul_re] at eq
  apply nonpos_of_mul_nonpos_left _ (by linarith : 0 < z.im)
  nlinarith only [eq,xw.1,xz.2,m]

structure Fitted (r : Bool) (N : ℕ) (c : ℝ) (p : ℂ) : Prop where
  inset : Inset r c
  quiet : Quiet p
  reach : p*headPt r N c=goalPt r N

lemma Loft.fitted {N : ℕ} (H : Loft N) (r : Bool) : ∃ c p, Fitted r N c p := by
  obtain ⟨c,h,t⟩ := H.matching r
  have x : (goalPt r N).re=shiftX r N := rfl
  have y : (goalPt r N).im=plunge r N c := by
    change (post r N).z.im-(centerHub N).im=_
    rw [←t,ground];ring
  have a := H.head_box h
  have b := H.plunge_box h
  have e : ‖goalPt r N‖^2=‖headPt r N c‖^2 := by
    rw [norm_sq_xy,x,y,b.2.2];ring
  obtain ⟨p,g,f⟩ := quiet_turn (z:=headPt r N c) (w:=goalPt r N) ⟨a.1,a.2.1⟩ a.2.2
    (by rw [x];exact H.x r) (by rw [y];exact ⟨b.1,b.2.1⟩) e
  exact ⟨c,p,h,g,f⟩

lemma Loft.hub_low {N : ℕ} (H : Loft N) : (centerHub N).im < -10000 := by
  change ground true N 1.01 < _
  linarith [(H.ground_bounds inset_R).2,inset_R.height.1,H.long true]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def localAt (r : Bool) (N : ℕ) (D : Disk) := flipX r (D.z-centerHub N)
def sideRow (r : Bool) (N k : ℕ) := ∃ i, i ≤ lastSlot r N ∧ denom r N i=k

structure Pier (r : Bool) (N : ℕ) where
  c : ℝ
  p : ℂ
  loft : Loft N
  fit : Fitted r N c p

lemma Loft.pier {N : ℕ} (H : Loft N) (r : Bool) : Nonempty (Pier r N) := by
  obtain ⟨c,p,v⟩ := H.fitted r
  exact ⟨⟨c,p,H,v⟩⟩

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)

def rawPt (i : ℕ) := stave r N L.c i
def atPt (i : ℕ) := L.p*L.rawPt i
def disk (i : ℕ) : Disk := ⟨centerHub N+flipX r (L.atPt i),footR r N i⟩
def disks := L.disk '' Iic (lastSlot r N)
include L in
lemma ready : Ready N := L.loft.ready
lemma inset : Inset r L.c := L.fit.inset
lemma quiet : Quiet L.p := L.fit.quiet
lemma unit : ‖L.p‖=1 := L.quiet.1
lemma local_eq (i : ℕ) : localAt r N (L.disk i)=L.atPt i := by
  rw [localAt,disk];simp only [add_sub_cancel_left,flip_twice]
lemma pos (i : ℕ) : 0 < (L.disk i).r := foot_pos _ _ _
lemma rad (i : ℕ) : (L.disk i).r=footR r N i := rfl
lemma finite : L.disks.Finite := (finite_Iic _).image _
lemma mem {i : ℕ} (v : i ≤ lastSlot r N) : L.disk i ∈ L.disks := ⟨i,v,rfl⟩
lemma first : L.atPt 0=L.p*toe r L.c := by rw [atPt,rawPt,first_toe]
lemma last : L.atPt (lastSlot r N)=goalPt r N := L.fit.reach
lemma last_disk : L.disk (lastSlot r N)=post r N := by
  have f : centerHub N+flipX r (L.atPt (lastSlot r N))=(post r N).z := by
    rw [L.last,goalPt,flip_twice,add_sub_cancel]
  rw [disk,f,←L.ready.post_r]

lemma step (i : ℕ) : L.atPt (i+1)=L.atPt i+L.p*march r N i := by
  unfold atPt rawPt;rw [stave_step,mul_add]
lemma step_vector (i : ℕ) :
    (L.disk (i+1)).z-(L.disk i).z=flipX r (L.p*march r N i) := by
  simp only [disk,L.step,flip_add];ring
lemma low_vector : (L.disk 0).z-(centerHub N)=flipX r (L.p*toe r L.c) := by
  simp only [disk,L.first,add_sub_cancel_left]
lemma bottom_touch : (L.disk 0).Touch (hub (centerHub N)) := by
  rw [Disk.Touch,dist_eq_norm]
  change ‖(L.disk 0).z-(centerHub N)‖=footR r N 0+1
  rw [L.low_vector,norm_flip,norm_mul,L.unit,one_mul,L.inset.contact,L.ready.shoe_eq,add_comm]
lemma touch (i : ℕ) : (L.disk (i+1)).Touch (L.disk i) := by
  rw [Disk.Touch,dist_eq_norm,L.step_vector,norm_flip,norm_mul,L.unit,one_mul,
    march_norm,L.rad,L.rad,add_comm]

lemma y (i : ℕ) : (L.disk i).z.im=(centerHub N).im+(L.atPt i).im := rfl
lemma x (i : ℕ) : (L.disk i).z.re=(centerHub N).re+mirror r (L.atPt i).re := rfl

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def Mild (w : ℂ) := 0.99 ≤ w.re ∧ w.re ≤ 1.01 ∧ -0.01 ≤ w.im ∧ w.im ≤ 0.01
lemma Quiet.mild {p : ℂ} (h : Quiet p) : Mild p := by
  obtain ⟨_,a,b,c,d⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

namespace Ready
variable {N : ℕ} (H : Ready N)
include H

lemma step_box (r : Bool) (i : ℕ) :
    -0.37*riser r N i ≤ (march r N i).re ∧
    (march r N i).re ≤ 0.001*riser r N i := by
  have t := H.climb r i
  have p := riser_pos r N i
  have z : 0<(march r N i).im := by linarith
  rw [march_grade]
  have g := H.grade_bounds r i
  constructor
  · linarith only [t.2,p,mul_le_mul_of_nonneg_right g.1 z.le]
  · linarith only [t.2,p,mul_le_mul_of_nonneg_right g.2 z.le]

lemma vert_step (r : Bool) (i : ℕ) {w : ℂ} (v : Mild w) :
    0.98*riser r N i ≤ (w*march r N i).im ∧ (w*march r N i).re ≤ 0.02*riser r N i := by
  have t := H.climb r i
  have g := H.step_box r i
  have p := riser_pos r N i
  have z : 0<(march r N i).im := by linarith
  have q : |(march r N i).re| ≤ 0.37*riser r N i := abs_le.mpr ⟨by linarith,by linarith⟩
  have s := neg_le_abs (w.im*(march r N i).re)
  rw [abs_mul] at s
  have k := s.trans (mul_le_mul (show |w.im| ≤ 0.01 from abs_le.mpr ⟨v.2.2.1,v.2.2.2⟩) q
    (abs_nonneg _) (by norm_num))
  rw [mul_re,mul_im]
  constructor
  · linarith only [k,t.1,p,mul_le_mul_of_nonneg_right v.1 z.le]
  · have a : 0 ≤ w.re := by linarith [v.1]
    linarith only [mul_le_mul_of_nonneg_left g.2 a,
      mul_le_mul_of_nonneg_right v.2.1 p.le,mul_le_mul_of_nonneg_right v.2.2.1 z.le,t.2,p]

lemma step_ratio (r : Bool) (i : ℕ) :
    footR r N i+0.8*footR r N (i+1) ≤ riser r N i := by
  let a := footR r N i
  let b := footR r N (i+1)
  have t : 0<a := foot_pos _ _ _
  have u : 0<b := foot_pos _ _ _
  have v : b<a := foot_dec _ _ (show i < i+1 by omega)
  have s : a ≤ 2*b := H.ratio_small r i
  have f : riser r N i^2+(a-b)^2=(a+b)^2 := leap_sq t u
  change a+0.8*b ≤ _
  apply le_of_sq_le_sq _ (riser_pos _ _ _).le
  nlinarith only [f,mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr s),
    mul_le_mul_of_nonneg_right s u.le,sq_nonneg b]

lemma high_step (r : Bool) (i : ℕ) {w : ℂ} (v : Mild w) :
    footR r N i + 0.7*footR r N (i+1) ≤ (w*march r N i).im := by
  linarith only [(H.vert_step r i v).1,H.step_ratio r i,H.ratio_small r i,foot_pos r N (i+1)]

lemma raw_height (r : Bool) (c : ℝ) : StrictMono (fun i => (stave r N c i).im) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [stave_step,add_im]
  linarith only [(H.climb r i).1,riser_pos r N i]

end Ready

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)
lemma y_step (i : ℕ) :
    (L.disk (i+1)).z.im=(L.disk i).z.im+(L.p*march r N i).im := by
  have e := congrArg Complex.im (L.step_vector i)
  change (L.disk (i+1)).z.im-(L.disk i).z.im=(L.p*march r N i).im at e
  linarith

lemma crown_grows : StrictMono (fun i => (L.disk i).z.im+(L.disk i).r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [L.y_step,L.rad]
  linarith only [L.ready.high_step r i L.quiet.mild,foot_pos r N (i+1)]

lemma foot_grows : StrictMono (fun i => (L.disk i).z.im-(L.disk i).r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [L.y_step,L.rad]
  linarith only [L.ready.high_step r i L.quiet.mild,foot_pos r N (i+1),
    foot_dec r N (show i < i+1 by omega)]

lemma away {i j : ℕ} (v : i+2 ≤ j) : (L.disk i).Apart (L.disk j) := by
  apply Disk.apart_y
  apply le_trans _ (L.foot_grows.monotone v)
  simp only [L.y_step,L.rad]
  have t := L.ready.high_step r i L.quiet.mild
  have s := L.ready.high_step r (i+1) L.quiet.mild
  linarith only [t,s,foot_dec r N (show i+1 < i+1+1 by omega),foot_pos r N (i+1)]

lemma separate {i j : ℕ} (v : i<j) : (L.disk i).Apart (L.disk j) := by
  rcases eq_or_ne j (i+1) with rfl|h
  · exact (L.touch i).symm.apart
  exact L.away (by omega)

lemma layout : Layout L.disks (sideRow r N) := by
  have e (i : ℕ) : (L.disk i).HasLabel (denom r N i) := ⟨denom_pos _ _ _,rfl⟩
  constructor
  · rintro _ ⟨i,v,rfl⟩;exact ⟨_,⟨i,v,rfl⟩,e i⟩
  · rintro _ ⟨i,v,rfl⟩;exact ⟨_,L.mem v,e i⟩
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ k a b
    exact congrArg L.disk ((denom_inc r N).injective (((e i).unique a).trans ((e j).unique b).symm))
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
    rcases lt_or_gt_of_ne (fun t => ne (congrArg L.disk t)) with h|h
    · exact L.separate h
    · exact (L.separate h).symm

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma foot_bound (r : Bool) (N i : ℕ) : footR r N i ≤ 0.5 := by
  have h := worth_le (by decide : 0<2) (denom_le r N i)
  norm_num [worth] at h
  unfold footR worth;rw [one_div]
  linarith

lemma foot_small (r : Bool) (N : ℕ) {i : ℕ} (e : 100 ≤ i) : footR r N i ≤ 0.005 := by
  have k : 200 ≤ denom r N i := by rw [denom_eq];unfold plain;split <;> omega
  have h := worth_le (by decide : 0<200) k
  norm_num [worth] at h
  unfold footR worth;rw [one_div];linarith

lemma riser_le (r : Bool) (N i : ℕ) : riser r N i ≤ 1 := by
  have l := leap_upper (foot_pos r N i) (foot_pos r N (i+1))
    (foot_bound _ _ _) (foot_bound _ _ _)
  exact l.trans (by norm_num)

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)

lemma raw_height (i : ℕ) : 0.67 ≤ (L.rawPt i).im ∧ (L.rawPt i).im ≤ 2*((i:ℝ)+1) := by
  unfold rawPt
  induction i with
  | zero =>
    rw [first_toe]
    simp only [toe,Nat.cast_zero]
    constructor <;> linarith [L.inset.height]
  | succ i ih =>
    rw [stave_step,add_im,Nat.cast_add_one]
    constructor <;> linarith [L.ready.climb r i,riser_pos r N i,riser_le r N i]

lemma low_y :
    0.66 ≤ (L.atPt 0).im ∧
    1 ≤ (L.atPt 0).im+footR r N 0-0.3*footR r N 1 := by
  have a := L.inset.limits
  have b := L.inset.range
  have e := L.quiet
  have p := mul_nonneg_of_nonpos_of_nonpos e.2.2.2.2 (by linarith : shoe r-L.c ≤ 0)
  have q := mul_le_mul_of_nonneg_right e.2.1 (by linarith [L.inset.height] : 0 ≤ toeH r L.c)
  have g := foot_bound r N 1
  rw [L.first,mul_im,L.ready.shoe_eq]
  change 0.66 ≤ L.p.re*toeH r L.c+L.p.im*(shoe r-L.c) ∧ _
  simp only [toe]
  cases r <;> norm_num [shoe] at a p q ⊢ <;> constructor <;> linarith only [a,p,q,g]

lemma midheight (i : ℕ) : 0.66 ≤ (L.atPt i).im := by
  have t := L.crown_grows.monotone (show 0 ≤ i from Nat.zero_le _)
  have f := (foot_dec r N).antitone (show 0 ≤ i from Nat.zero_le _)
  simp only [L.y,L.rad] at t
  linarith only [t,f,L.low_y.1]

lemma hub_clear (i : ℕ) : (hub (centerHub N)).Apart (L.disk i) := by
  by_cases hi : i=0
  · subst i;exact L.bottom_touch.symm.apart
  apply Disk.apart_y
  apply le_trans _ (L.foot_grows.monotone (by omega : 1 ≤ i))
  change (centerHub N).im+1 ≤ (L.disk (0+1)).z.im-footR r N (0+1)
  rw [L.y_step,L.y]
  linarith only [L.low_y.2,L.ready.high_step r 0 L.quiet.mild]

lemma low_x {i : ℕ} (v : i ≤ lastSlot r N) :
    -L.c-0.001 ≤ (L.atPt i).re := by
  have u := (abs_le.mp (L.ready.stave_x r L.c v)).1
  change _ ≤ (L.rawPt i).re-(footR r N i-L.c) at u
  have a : -L.c-0.001 ≤ (L.rawPt i).re := by linarith [foot_pos r N i]
  obtain ⟨_,l,y,_,q⟩ := L.quiet
  have b : 0 ≤ L.p.re := by linarith
  have t : -L.c-0.001 ≤ 0 := by linarith [L.inset.range]
  rw [atPt,mul_re]
  linarith only [mul_le_mul_of_nonneg_left a b,mul_le_mul_of_nonpos_right y t,one_mul (-L.c-0.001),
    mul_nonpos_of_nonpos_of_nonneg q (show 0 ≤ (L.rawPt i).im by linarith [L.raw_height i])]

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma across (r : Bool) (N : ℕ) (D : Disk) :
    (localAt (!r) N D).re= -(localAt r N D).re := by
  cases r <;> simp [localAt,flipX,mirror]

lemma away_mid {r : Bool} {N : ℕ} {D E : Disk} (a : (localAt r N D).re+D.r ≤ 0)
    (b : (localAt (!r) N E).re+E.r ≤ 0) : D.Apart E := by
  cases r
  · apply Disk.apart_x
    simp only [localAt,flipX,mirror,sub_re,Bool.false_eq_true,if_false,Bool.not_false,if_true]
      at a b
    linarith
  · apply Disk.Apart.symm
    apply Disk.apart_x
    simp only [localAt,flipX,mirror,sub_re,Bool.false_eq_true,if_false,Bool.not_true,if_true]
      at a b
    linarith

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)

lemma early_x {i : ℕ} (v : i ≤ lastSlot r N) (t : i ≤ 100) :
    (L.atPt i).re+footR r N i ≤ -0.01 := by
  have q := abs_le.mp (L.ready.stave_x r L.c v)
  change _ ≤ (L.rawPt i).re-(footR r N i-L.c) ∧ _ at q
  have a : (L.rawPt i).re ≤ footR r N i-L.c+0.001 := by
    unfold rawPt;linarith only [q.2]
  have b := L.inset.range
  have e := L.quiet
  have j := (foot_dec r N).antitone (Nat.zero_le i)
  rw [L.ready.shoe_eq] at j
  have g : 0 ≤ L.p.re := by linarith [e.2.1]
  have x : footR r N i-L.c+0.001 < 0 := by linarith
  have y : (L.rawPt i).im ≤ 202 := by
    have a : (i:ℝ) ≤ 100 := by exact_mod_cast t
    linarith only [a,(L.raw_height i).2]
  have Y := (L.raw_height i).1
  have d := mul_le_mul_of_nonneg_right e.2.2.2.1 (by linarith : 0 ≤ (L.rawPt i).im)
  rw [atPt,mul_re]
  linarith only [mul_le_mul_of_nonneg_left a g,mul_le_mul_of_nonpos_right e.2.1 x.le,
    d,y,b.2.1,b.2.2.2,j]

lemma late_x {i : ℕ} (v : i ≤ lastSlot r N) (t : 100 ≤ i) :
    (L.atPt i).re+footR r N i ≤ -0.01 := by
  let k := lastSlot r N
  have a : (L.rawPt i).re-(L.rawPt k).re ≤ 0.007 := by
    unfold rawPt k
    linarith only [(abs_le.mp (L.ready.stave_x r L.c v)).2,
      (abs_le.mp (L.ready.stave_x r L.c le_rfl)).1,foot_pos r N (lastSlot r N),foot_small r N t]
  have d : (L.rawPt i).im-(L.rawPt k).im ≤ 0 :=
    sub_nonpos.mpr ((L.ready.raw_height r L.c).monotone v)
  have w := L.quiet
  have b : (L.atPt i).re-(L.atPt k).re ≤ 0.007 := by
    unfold atPt
    rw [mul_re,mul_re]
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ L.p.re by linarith [w.2.1]),
      w.2.2.1,mul_nonneg_of_nonpos_of_nonpos w.2.2.2.2 d]
  have e : (L.atPt k).re < -0.04 := by
    unfold k;rw [L.last];exact (L.loft.x r).2
  linarith only [b,e,foot_small r N t]

lemma high_x {i : ℕ} (v : i ≤ lastSlot r N) :
    (L.atPt i).re+footR r N i ≤ -0.01 := by
  rcases le_total i 100 with e|e
  · exact L.early_x v e
  · exact L.late_x v e

lemma region {D : Disk} (t : D ∈ L.disks) :
    -L.c-0.001 ≤ (localAt r N D).re ∧ (localAt r N D).re+D.r ≤ -0.01 ∧
    (centerHub N).im+0.66 ≤ D.z.im ∧ D.z.im+D.r ≤ 0.002 ∧ D.r ≤ 0.5 := by
  obtain ⟨i,v,rfl⟩ := t
  have h := L.crown_grows.monotone (show i ≤ lastSlot r N from v)
  rw [L.last_disk] at h
  rw [L.local_eq]
  refine ⟨L.low_x v,L.high_x v,?_,?_,foot_bound r N i⟩
  · rw [L.y];linarith only [L.midheight i]
  · linarith only [h,(abs_lt.mp (L.loft.y r)).2,L.loft.rad r]

lemma opposite (R : Pier (!r) N) : ∀ D ∈ L.disks, ∀ E ∈ R.disks, D.Apart E :=
  fun _ t _ u => away_mid ((L.region t).2.1.trans (by norm_num)) ((R.region u).2.1.trans (by norm_num))

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def seedDir (r : Bool) (N : ℕ) := transport r N ⟨dSeed,1⟩
lemma seed_dist (r : Bool) (N : ℕ) :
    point (actual r N).B-point (socket r N)=(upLeg r N:ℂ)*(⟨dSeed,1⟩:ℂ) := by
  apply Complex.ext <;> simp [point,socket]; ring

lemma post_vector (r : Bool) (N : ℕ) :
    (pel r N 1).z-(post r N).z=(size r N*upLeg r N) • seedDir r N := by
  change (placed r N (actual r N).B).z-(placed r N (socket r N)).z=_
  rw [pair_formula,seed_dist,transport,flip_real,Complex.real_smul,ofReal_mul,seedDir,transport]
  ring

lemma leg_pos {N : ℕ} {r : Bool} (h : Regular N) (s : SocketBounds (socket r N)) :
    0 < upLeg r N := by
  have a : 0.999 < headR r N := s.2.2.2.2.1
  have b : 1.512 < (actual r N).B.r := (h.2.2 r).1.2.1.2.2.2.2.1
  exact div_pos (by linarith) (width_positive _)

lemma post_touches {N : ℕ} {r : Bool} (h : Regular N) (s : SocketBounds (socket r N)) :
    (pel r N 1).Touch (post r N) := by
  have q := leg_pos h s
  apply tang.place (P:=(actual r N).B) (Q:=socket r N) _ (h.1.spos r)
  have w : ‖(⟨dSeed,1⟩:ℂ)‖=width dSeed := by
    apply (sq_eq_sq₀ (norm_nonneg _) (width_positive _).le).mp
    rw [norm_sq_xy,square_width];dsimp;ring
  rw [tang,dist_eq_norm,seed_dist,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q,w,
    upLeg,div_mul_cancel₀ _ (width_positive _).ne',add_comm]
  rfl

lemma post_same {N i : ℕ} {r : Bool} (h : Regular N) (s : SocketBounds (socket r N))
    (u : i+3 ≤ count N) : (post r N).Apart (pel r N i) := by
  by_cases v : i=1
  · subst i; exact (post_touches h s).symm.apart
  apply apart_local (h.1.spos r)
  have t := (h.2.2 r).1
  by_cases j : 3 ≤ i
  · obtain ⟨a,b,c,_⟩ := h.ord r j (by omega : i ≤ count N)
    apply Disk.apart_x
    simp only [point]
    linarith only [a,c,s.2.1,s.2.2.2.2.2]
  interval_cases i
  · apply Disk.apart_y
    change (socket r N).y+(socket r N).r ≤ (actual r N).A.y-(actual r N).A.r
    linarith [s.2.2.2.1,s.2.2.2.2.2,t.1.2.2.1,t.1.2.2.2.2.2]
  · contradiction
  · apply Disk.apart_x
    change (socket r N).x+(socket r N).r ≤ (actual r N).C.x-(actual r N).C.r
    linarith [s.2.1,s.2.2.2.2.2,t.2.2.1,t.2.2.2.2.2.2.2]

lemma post_far (r : Bool) (i : ℕ) : ∀ᶠ N in atTop, (post r N).Apart (pel (!r) N i) := by
  have e : 0 < dist (edge r:ℂ) (edge (!r):ℂ) := by
    cases r <;> simpa [edge,dist_eq_norm,Real.norm_eq_abs,abs_of_pos len_pos] using len_pos
  have h := post_lim r
  have t := level_limit (!r) i
  have a := (h.2.add t.2).eventually_lt (h.1.dist t.1) (by rw [zero_add];exact e)
  exact a.mono fun _ g => g.le

lemma post_slice (r : Bool) : ∀ᶠ N in atTop, ∀ D ∈ slice N, (post r N).Apart D := by
  filter_upwards [regular,socket_bounds r,post_far r 0,post_far r 1,post_far r 2]
    with N h s a b c
  rintro _ ⟨k,v,rfl⟩
  rcases idx_view h.1 r v with ⟨i,l,w⟩|⟨i,l,w⟩
  · rw [w];exact post_same h s l
  · rw [w];interval_cases i <;> assumption

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate
noncomputable section

def elevation (N : ℕ) (D : Disk) := (conj (heading N)*(D.z-origin N)).im
def Fine (q : ℂ) := 0.999 < q.re ∧ q.re < 1.001 ∧ -0.001 < q.im ∧ q.im < 0.001

lemma orbit_fine (r : Bool) : ∀ᶠ N in atTop, Fine (orbit r N) := orbit_close r

lemma Mild.turn {p q : ℂ} (e : Quiet p) (h : Fine q) : Mild (conj q*p) := by
  obtain ⟨_,a,b,c,d⟩ := e
  obtain ⟨s,t,u,v⟩ := h
  have f : 0.998 < q.re*p.re ∧ q.re*p.re < 1.002 := by constructor <;> nlinarith only [a,b,s,t]
  have g : -0.001 < q.im*p.im ∧ q.im*p.im < 0.001 := by constructor <;> nlinarith only [c,d,u,v]
  have i : -0.002 < q.re*p.im ∧ q.re*p.im < 0.002 := by constructor <;> nlinarith only [s,t,c,d]
  have j : -0.002 < q.im*p.re ∧ q.im*p.re < 0.002 := by constructor <;> nlinarith only [a,b,u,v]
  simp only [Mild,mul_re,mul_im,conj_re,conj_im,neg_mul]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma elevation_diff (N : ℕ) (D E : Disk) :
    elevation N D-elevation N E=(conj (heading N)*(D.z-E.z)).im := by
  unfold elevation;rw [←sub_im,←mul_sub,sub_sub_sub_cancel_right]

lemma elev_sep {N : ℕ} {D E : Disk} (h : elevation N D+D.r ≤ elevation N E-E.r) : D.Apart E := by
  have z := im_le_norm (conj (heading N)*(E.z-D.z))
  rw [←elevation_diff,norm_mul,norm_conj,he_unit,one_mul,←dist_eq_norm,dist_comm] at z
  unfold Disk.Apart;linarith only [h,z]

lemma elev_row (N i : ℕ) : elevation N (row N i)=(seat N i).im := by
  simp only [elevation,row,add_sub_cancel_left,←mul_assoc,unit_cancel (he_unit _),one_mul]

lemma elev_place (r : Bool) (N : ℕ) (P : Bead ℝ) :
    elevation N (placed r N P)=size r N*P.y := by
  have e : loc r N P-origin N=heading N*((refX r N:ℂ)+(size r N:ℂ)*flipX r (point P)) := by
    unfold loc anchor transport;ring
  change (conj (heading N)*(loc r N P-origin N)).im=_
  rw [e,←mul_assoc,unit_cancel (he_unit _),one_mul]
  simp [point,flipX]

lemma elev_axis {N : ℕ} (h : 0 < (heading N).re) (D : Disk) :
    elevation N D=(heading N).re*(D.z.im-axis N D.z.re) := by
  simp only [elevation,axis,inclineAxis,mul_im,conj_im,conj_re,sub_re,sub_im]
  field_simp;ring

lemma elev_step {r : Bool} {N : ℕ} (L : Pier r N) (i : ℕ) :
    elevation N (L.disk (i+1))-elevation N (L.disk i)=
    (conj (orbit r N)*L.p*march r N i).im := by
  have a : reflected r (conj (heading N))=conj (orbit r N) := by
    cases r <;> simp [orbit,reflected_eq]
  rw [elevation_diff,L.step_vector]
  change (flipX r (conj (heading N)*flipX r (L.p*march r N i))).im=_
  rw [flip_mul,flip_twice,a,mul_assoc]

lemma Regular.thick {N : ℕ} (h : Regular N) (r : Bool) :
    thin N ≤ 1.12*size r N := by
  have a := h.1.positive false
  have b := h.1.positive r
  change 1/(side false N:ℝ) ≤ 1.12*(1/(side r N:ℝ))
  rw [←mul_div_assoc,div_le_div_iff₀ a b,one_mul,mul_one]
  cases r
  · linarith
  · exact h.2.1.le

lemma post_below {r : Bool} {N : ℕ} (h : Regular N) (b : SocketBounds (socket r N)) :
    elevation N (post r N)+(post r N).r ≤ 0 ∧
    elevation N (post r N)-0.7*(post r N).r ≤ -2.83*thin N := by
  rw [post,elev_place]
  have p := h.1.spos r
  have a := mul_lt_mul_of_pos_left b.2.2.2.1 p
  have c := mul_lt_mul_of_pos_left b.2.2.2.2.1 p
  have d := mul_lt_mul_of_pos_left b.2.2.2.2.2 p
  show _+size r N*(socket r N).r ≤ 0 ∧ _-0.7*(size r N*(socket r N).r) ≤ _
  constructor <;> linarith only [p,a,c,d,h.thick r]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate
noncomputable section

lemma later_up : ∀ᶠ N in atTop, ∀ j i, N < j → i ≤ count j →
    0 ≤ elevation N (row j i)-(row j i).r := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (gap_zone.and (regular.and controlled))
  filter_upwards [eventually_ge_atTop K,orbit_fine false] with N g z
  intro j i a b
  have h := hK j (by omega)
  obtain ⟨p,t⟩ := h.2.2.1 i b
  have m : axis N (row j i).z.re ≤ axis (j-1) (row j i).z.re := by
    apply tail_le (f:=fun k => axis k (row j i).z.re) (by omega : N ≤ j-1)
    intro k v _
    have s := hK (k+1) (by omega)
    have e := s.1 _ p
    rw [Nat.add_sub_cancel] at e
    linarith only [e,s.2.1.1.thin_pos]
  have hn : 0.999 < (heading N).re := z.1
  have u : 0 < (row j i).r := (h.2.1.slab b).1
  have d : 1.01*(row j i).r ≤ (row j i).z.im-axis N (row j i).z.re := by
    unfold Within at t
    linarith only [m,t,h.1 _ p,h.2.1.1.thin_pos,neg_le_abs ((row j i).z.im-axis j (row j i).z.re)]
  rw [elev_axis (by linarith : 0 < (heading N).re)]
  nlinarith only [d,hn,u]

lemma pier_below {r : Bool} {N : ℕ} (L : Pier r N) (q : Fine (orbit r N)) :
    Monotone (fun i => elevation N (L.disk i)+(L.disk i).r) ∧
    ∀ i, elevation N (L.disk i)+(L.disk i).r ≤
      elevation N (L.disk (i+1))-0.7*(L.disk (i+1)).r := by
  have a (i : ℕ) : elevation N (L.disk i)+(L.disk i).r ≤
      elevation N (L.disk (i+1))-0.7*(L.disk (i+1)).r := by
    rw [L.rad,L.rad]
    linarith only [elev_step L i,L.ready.high_step r i (Mild.turn L.quiet q)]
  refine ⟨monotone_nat_of_le_succ ?_,a⟩
  intro i
  linarith only [a i,L.pos (i+1)]

lemma side_clear (r : Bool) :
    ∀ᶠ N in atTop, ∀ L : Pier r N, ∀ D ∈ L.disks, ∀ E ∈ tower N, D.Apart E := by
  filter_upwards [regular,later_up,socket_bounds r,orbit_fine r,post_slice r] with N h u b q p
  rintro L _ ⟨i,hi,rfl⟩ _ ⟨j,k,w,v,rfl⟩
  have a := pier_below L q
  have f := post_below h b
  change i ≤ lastSlot r N at hi
  rcases w.eq_or_lt with rfl|w
  · rcases hi.eq_or_lt with e|e
    · rw [e,L.last_disk];exact p _ (row_mem v)
    have m : lastSlot r N-1+1=lastSlot r N := by omega
    have s := (a.1 (by omega : i ≤ lastSlot r N-1)).trans (a.2 _)
    rw [m,L.last_disk] at s
    apply elev_sep (s.trans (f.2.trans ?_))
    rw [elev_row]
    exact (h.slab v).2.2.le
  · have s := a.1 hi
    dsimp only at s
    rw [L.last_disk] at s
    exact elev_sep (s.trans (f.1.trans (u j k w v)))

lemma tower_zone : ∀ᶠ N in atTop, ∀ D ∈ tower N,
    -0.01 < D.z.re ∧ D.z.re < 0.13 ∧ |D.z.im|+D.r < 0.01 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (row_region (by norm_num : (0:ℝ)<0.01))
  filter_upwards [eventually_ge_atTop K] with N h
  rintro _ ⟨j,i,a,b,rfl⟩
  obtain ⟨⟨x,y⟩,z⟩ := hK j (h.trans a) i b
  exact ⟨by linarith [len_window],by linarith [len_window],z⟩

lemma hub_above {N : ℕ} (h : Loft N) {D : Disk} (p : |D.z.im|+D.r < 0.01) :
    (hub (centerHub N)).Apart D := by
  apply Disk.apart_y
  change (centerHub N).im+1 ≤ _
  linarith [h.hub_low,neg_le_abs D.z.im]

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def ledge (r : Bool) (N i : ℕ) := tilt r N (i-1)
def wallGap (X Y R m : ℝ) := X-m*Y+width m*R

lemma gap_anti {X Y R : ℝ} (p : 0 ≤ R) (q : R ≤ Y) : Antitone (wallGap X Y R) := by
  intro a b h
  have d := (le_abs_self _).trans (width_diff b a)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at d
  unfold wallGap
  linarith only [mul_le_mul_of_nonneg_right d p,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h)]

lemma proj_smul {u : ℝ} (a : 0 ≤ u) (D : Disk) (w : ℂ) :
    D.Proj (u • w)=u*D.Proj w := by
  rw [Disk.Proj,Disk.Proj,minProj,minProj,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg a];ring

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)
def carry (z : ℂ) := flipX r (L.p*z)
def brace (m : ℝ) := L.carry ⟨1,-m⟩
lemma carry_norm (z : ℂ) : ‖L.carry z‖=‖z‖ := by
  rw [carry,norm_flip,norm_mul,L.unit,one_mul]
lemma carry_inner (z w : ℂ) : ⟪L.carry z,L.carry w⟫_ℝ=⟪z,w⟫_ℝ := by
  rw [carry,carry,inner_flip,flip_twice,inner_mult _ _ _ L.unit]

lemma brace_gap (m : ℝ) {D E : Disk} {z : ℂ} (h : D.z-E.z=L.carry z) :
    D.Proj (L.brace m)-E.Proj (L.brace m)=wallGap z.re z.im (E.r-D.r) m := by
  have v := congrArg (fun w => ⟪L.brace m,w⟫_ℝ) h
  change ⟪L.brace m,D.z-E.z⟫_ℝ=⟪L.brace m,L.carry z⟫_ℝ at v
  rw [inner_sub_right,brace,L.carry_inner,inner_xy (⟨1,-m⟩:ℂ) z] at v
  dsimp only at v
  rw [Disk.Proj,Disk.Proj,minProj,minProj,brace,L.carry_norm,norm_wall]
  simp only [wallGap]
  linarith only [v]

lemma ledge_gap (i : ℕ) (m : ℝ) :
    (m ≤ tilt r N i → (L.disk i).Proj (L.brace m) ≤ (L.disk (i+1)).Proj (L.brace m)) ∧
    (tilt r N i ≤ m → (L.disk (i+1)).Proj (L.brace m) ≤ (L.disk i).Proj (L.brace m)) := by
  have q := L.brace_gap m (D:=L.disk (i+1)) (E:=L.disk i) (z:=march r N i) (L.step_vector i)
  rw [L.rad,L.rad] at q
  have a := foot_dec r N (show i < i+1 by omega)
  have b : (footR r N i-footR r N (i+1)) ≤ (march r N i).im := by
    linarith only [(L.ready.stride_bounds r i).1,(L.ready.climb r i).1,
      riser_pos r N i,foot_pos r N (i+1)]
  have d := gap_anti (X:=(march r N i).re) (sub_pos.mpr a).le b
  have f : wallGap (march r N i).re (march r N i).im (footR r N i-footR r N (i+1))
      (tilt r N i)=0 := by unfold wallGap;rw [march_proj];ring
  constructor <;> intro h <;> linarith only [d h,f,q]

lemma brace_min (i j : ℕ) :
    (L.disk i).Proj (L.brace (ledge r N i)) ≤ (L.disk j).Proj (L.brace (ledge r N i)) := by
  rcases le_total i j with v|v
  · apply tail_le (f:=fun k => (L.disk k).Proj (L.brace (ledge r N i))) v
    exact fun k hk _ => (L.ledge_gap k _).1 (tilt_mono _ _ (by omega : i-1 ≤ k))
  · apply tail_ge (f:=fun k => (L.disk k).Proj (L.brace (ledge r N i))) v
    exact fun k _ hk => (L.ledge_gap k _).2 (tilt_mono _ _ (by omega : k ≤ i-1))

lemma hub_ledge (i : ℕ) :
    (L.disk i).Proj (L.brace (ledge r N i)) ≤ (hub (centerHub N)).Proj (L.brace (ledge r N i)) := by
  apply (L.brace_min i 0).trans
  apply sub_nonpos.mp
  rw [L.brace_gap _ (z:=toe r L.c) L.low_vector,wallGap,L.rad,L.ready.shoe_eq]
  have a := L.inset.range
  have b := L.inset.height
  have p : 0 ≤ ledge r N i ∧ ledge r N i ≤ 0.0001 := L.ready.lean_range r (i-1)
  have d := (width_limits p.1).2
  have q := shoe_range r
  change shoe r-L.c-ledge r N i*toeH r L.c+width (ledge r N i)*(1-shoe r) ≤ 0
  linarith only [a.1,p.2,mul_nonneg p.1 (by linarith : 0≤toeH r L.c),
    mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ 1-shoe r),
    mul_nonneg p.1 (show 0 ≤ shoe r by linarith)]

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma hit_diff (r : Bool) (N : ℕ) (D E : Disk) (m : ℝ) :
    D.Hits r m-E.Hits r m = wallGap ((localAt r N D).re-(localAt r N E).re)
      (D.z.im-E.z.im) (E.r-D.r) m := by
  rw [cost_diff,wallGap,localAt,localAt,←sub_re,←flip_sub,sub_sub_sub_cancel_right]
  rfl

lemma post_hub {r : Bool} {N : ℕ} (H : Loft N)
    {m : ℝ} (v : 0.44 ≤ m) (t : m ≤ 2.23) :
    (post r N).Hits r m ≤ (hub (centerHub N)).Hits r m := by
  apply sub_nonneg.mp
  rw [hit_diff r N,wallGap]
  have a := (H.x r).2
  have b := abs_lt.mp (H.y r)
  have d := H.hub_low
  have e : (localAt r N (hub (centerHub N))).re=0 := by simp [localAt,hub,flip_zero]
  have f : (localAt r N (post r N)).re=shiftX r N := rfl
  rw [e,f]
  have z := H.ready.post_r r
  have p : 0 < (post r N).r := by rw [z];exact foot_pos _ _ _
  have g := width_three (by linarith : -0.01 ≤ m) t
  change 0 ≤ 0-shiftX r N-m*((centerHub N).im-(post r N).z.im)+width m*((post r N).r-1)
  nlinarith only [a,b.1,d,v,g,mul_pos (width_positive m) p]

namespace Pier
variable {N : ℕ} {r : Bool} (L : Pier r N)
lemma brace_form (i : ℕ) :
    ∃ a m : ℝ, 0 < a ∧ 0 ≤ m ∧ m ≤ 0.001 ∧ L.brace (ledge r N i)=a • wallV r m := by
  let x := ledge r N i
  have t : 0 ≤ x ∧ x ≤ 0.0001 := L.ready.lean_range r (i-1)
  obtain ⟨_,u,v,s,q⟩ := L.quiet
  let a := L.p.re+L.p.im*x
  have e : 0.99 < a := by unfold a;nlinarith
  have p : 0<a := by linarith
  refine ⟨a,(L.p.re*x-L.p.im)/a,p,div_nonneg (by nlinarith) p.le,?_,?_⟩
  · rw [div_le_iff₀ p];nlinarith
  · rw [brace,carry,wallV,Complex.real_smul,←flip_real]
    apply congrArg (flipX r)
    apply Complex.ext
    · simp [a,x]
    · simp only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,mul_neg,
        mul_div_cancel₀ _ p.ne']
      unfold x;ring

lemma sloping_step (i : ℕ) {m : ℝ} (v : 0.44 ≤ m) :
    (L.disk (i+1)).Hits r m ≤ (L.disk i).Hits r m := by
  apply sub_nonpos.mp
  rw [cost_diff,L.step_vector,flip_twice,L.rad,L.rad]
  obtain ⟨a,b⟩ := L.ready.vert_step r i L.quiet.mild
  have p := riser_pos r N i
  have t := sub_pos.mpr (foot_dec r N (show i < i+1 by omega))
  have y : footR r N i-footR r N (i+1) ≤ 0.36*riser r N i := by
    rw [←dip_mul];exact mul_le_mul_of_nonneg_right (L.ready.stride_bounds r i).2.2 p.le
  have d := gap_anti (X:=(L.p*march r N i).re) t.le
    (by linarith only [a,p,y] : footR r N i-footR r N (i+1) ≤ (L.p*march r N i).im) v
  apply d.trans
  have c : width (0.44:ℝ) ≤ 1.1 := by nlinarith [square_width 0.44]
  unfold wallGap
  linarith only [mul_le_mul_of_nonneg_right c t.le,a,b,p,y]

lemma sloping_min {m : ℝ} (v : 0.44 ≤ m) {D : Disk} (d : D ∈ L.disks) :
    (post r N).Hits r m ≤ D.Hits r m := by
  obtain ⟨i,u,rfl⟩ := d
  rw [←L.last_disk]
  apply tail_ge (f:=fun k => (L.disk k).Hits r m) u
  exact fun k _ _ => L.sloping_step k v

lemma other_min {s : Bool} (e : r = !s) {m : ℝ} (v : 0 ≤ m) (g : m ≤ 2.23)
    {D : Disk} (d : D ∈ L.disks) : (post s N).Hits s m ≤ D.Hits s m := by
  have a := (L.region d).2.1
  rw [e,across] at a
  have b := (L.region d).2.2.2.1
  have c := abs_lt.mp (L.loft.y s)
  have f : (localAt s N (post s N)).re < -0.04 := (L.loft.x s).2
  have u := L.loft.ready.post_r s
  have h : 0 < (post s N).r := by rw [u];exact foot_pos _ _ _
  apply sub_nonneg.mp
  rw [hit_diff s N,wallGap]
  have j := mul_le_mul_of_nonneg_right (width_limits v).2 (L.layout.pos d).le
  have y : m*(D.z.im-(post s N).z.im+D.r) ≤ 2.23*0.003 :=
    (mul_le_mul_of_nonneg_left (show D.z.im-(post s N).z.im+D.r ≤ 0.003 by linarith) v).trans
      (mul_le_mul_of_nonneg_right g (by norm_num))
  linarith only [j,a,y,f,mul_pos (width_positive m) h]

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

lemma seam_values {P Q : Bead ℝ} {w : ℂ} (h : Fine w)
    (v : -0.675 < P.x ∧ P.x < -0.674 ∧ 1.467 < P.y ∧ P.y < 1.468 ∧
      1.512 < P.r ∧ P.r < 1.513) (t : SocketBounds Q) :
    let z := w*(point P-point Q)
    0.8 < z.re ∧ z.re < 1.1 ∧ 4 < z.im ∧ z.im < 4.3 ∧ -0.53 < Q.r-P.r ∧ Q.r-P.r < 0 := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨l,k,q,u,g,f⟩ := v
  obtain ⟨r,s,x,y,m,n⟩ := t
  have e : 0.91 < P.x-Q.x ∧ P.x-Q.x < 1.05 := by constructor <;> linarith
  have i : 4.09 < P.y-Q.y ∧ P.y-Q.y < 4.2 := by constructor <;> linarith
  have A : 0.9 < w.re*(P.x-Q.x) ∧ w.re*(P.x-Q.x) < 1.06 := by
    constructor <;> nlinarith only [a,b,e]
  have B : -0.01 < w.im*(P.y-Q.y) ∧ w.im*(P.y-Q.y) < 0.01 := by
    constructor <;> nlinarith only [c,d,i]
  have D : 4.08 < w.re*(P.y-Q.y) ∧ w.re*(P.y-Q.y) < 4.21 := by
    constructor <;> nlinarith only [a,b,i]
  have E : -0.01 < w.im*(P.x-Q.x) ∧ w.im*(P.x-Q.x) < 0.01 := by
    constructor <;> nlinarith only [c,d,e]
  simp only [point,mul_re,mul_im,sub_re,sub_im]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma placed_gap (r : Bool) (N : ℕ) (P Q : Bead ℝ) (m : ℝ) :
    (placed r N P).Hits r m-(placed r N Q).Hits r m =
    size r N*wallGap (orbit r N*(point P-point Q)).re (orbit r N*(point P-point Q)).im
      (Q.r-P.r) m := by
  rw [cost_diff,pair_formula,flip_real,flip_transport]
  simp only [wallGap,placed,ballR,mul_re,mul_im,ofReal_re,ofReal_im];ring

def Seam (r : Bool) (N : ℕ) :=
  (∀ m : ℝ, 0 ≤ m → m ≤ 0.001 → (post r N).Hits r m ≤ topLine r N m) ∧
  (∀ m : ℝ, 0.44 ≤ m → topLine r N m ≤ (post r N).Hits r m)

lemma seam (r : Bool) : ∀ᶠ N in atTop, Seam r N := by
  filter_upwards [regular,socket_bounds r,orbit_fine r] with N h q f
  let P := (actual r N).A
  let Q := socket r N
  let z := orbit r N*(point P-point Q)
  obtain ⟨a,b,c,d,l,u⟩ := seam_values (P:=P) (Q:=Q) f (h.2.2 r).1.1 q
  have e (m : ℝ) : topLine r N m-(post r N).Hits r m =
      size r N*wallGap z.re z.im (Q.r-P.r) m := placed_gap r N P Q m
  constructor
  · intro m v t
    apply sub_nonneg.mp
    rw [e]
    apply mul_nonneg (h.1.spos r).le
    have s := (width_limits v).2
    have w := width_positive m
    have a' : 0.8 < z.re := a
    have d' : z.im < 4.3 := d
    unfold wallGap
    nlinarith only [a',mul_le_mul_of_nonneg_left d'.le v,t,
      mul_lt_mul_of_pos_left l w,s]
  · intro m v
    apply sub_nonpos.mp
    rw [e]
    apply mul_nonpos_of_nonneg_of_nonpos (h.1.spos r).le
    have b' : z.re < 1.1 := b
    have c' : 4 < z.im := c
    unfold wallGap
    nlinarith only [b',c',v,mul_neg_of_pos_of_neg (width_positive m) u]

lemma post_down (r : Bool) : ∀ᶠ N in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ 0.001 →
    ∀ D ∈ tower N, (post r N).Hits r m ≤ D.Hits r m := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (row_min r)
  filter_upwards [eventually_ge_atTop K,ordered_walls r,seam r] with N k a h
  rintro m v t _ ⟨j,i,p,q,rfl⟩
  have b := (a.1 N le_rfl).1
  exact (h.1 m v t).trans ((a.2.2.1 N j m le_rfl p (by linarith)).trans
    (hK j (k.trans p) i q m (by linarith) (by linarith)))

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

structure Base (N : ℕ) where
  leg : ∀ r, Pier r N

lemma Loft.base {N : ℕ} (h : Loft N) : Nonempty (Base N) :=
  ⟨⟨fun r => Classical.choice (h.pier r)⟩⟩

def lowerHub (N : ℕ) := hub (centerHub N)
def coreTag (N k : ℕ) := firstPart N k ∨ keep N k
lemma hub_layout (N : ℕ) : Layout {lowerHub N} (fun k => k=1) := by
  have a : (lowerHub N).HasLabel 1 := ⟨one_pos,by simp [lowerHub,hub]⟩
  constructor
  · rintro D (rfl : D=lowerHub N);exact ⟨1,rfl,a⟩
  · rintro k rfl;exact ⟨_,mem_singleton _,a⟩
  · rintro D (rfl : D=lowerHub N) E (rfl : E=lowerHub N) _ _ _;rfl
  · rintro D (rfl : D=lowerHub N) E (rfl : E=lowerHub N) ne;exact (ne rfl).elim

namespace Base
variable {N : ℕ} (B : Base N)
def bottom := {lowerHub N} ∪ ⋃ r, (B.leg r).disks
def core := B.bottom ∪ tower N

include B in
lemma loft : Loft N := (B.leg false).loft

lemma bottom_finite : B.bottom.Finite :=
  (finite_singleton _).union (finite_iUnion (fun r => (B.leg r).finite))
lemma hub_mem : lowerHub N ∈ B.bottom := Or.inl (mem_singleton _)
lemma leg_sub (r : Bool) : (B.leg r).disks ⊆ B.bottom :=
  (subset_iUnion (fun i => (B.leg i).disks) r).trans subset_union_right
lemma bottom_sub : B.bottom ⊆ B.core := subset_union_left
lemma tower_sub : tower N ⊆ B.core := subset_union_right

lemma cases_bottom {D : Disk} (d : D ∈ B.bottom) :
    D=lowerHub N ∨ ∃ r, D ∈ (B.leg r).disks := by
  rcases d with v|v
  · exact Or.inl v
  · exact Or.inr (mem_iUnion.mp v)

lemma bottom_layout : Layout B.bottom (firstPart N) := by
  have p : Layout (⋃ r, (B.leg r).disks) (fun k => ∃ r, sideRow r N k) := by
    refine Layout.iUnion (P:=fun r => sideRow r N) (fun r => (B.leg r).layout) ?_ ?_
    · rintro r s k ⟨i,_,e⟩ ⟨j,_,f⟩
      exact denom_distinct (e.trans f.symm)
    · intro r s ne
      have e : s = !r := by cases r <;> cases s <;> simp_all
      subst s;exact (B.leg r).opposite (B.leg (!r))
  have d : ∀ k, k=1 → (∃ r, sideRow r N k) → False := by
    rintro k rfl ⟨r,i,_,e⟩
    have := denom_le r N i;omega
  refine ((hub_layout N).union p d ?_).change (fun k => (B.loft.ready.lower_set k).symm)
  rintro D (rfl : D=lowerHub N) E v
  obtain ⟨r,i,g,rfl⟩ := mem_iUnion.mp v
  exact (B.leg r).hub_clear i

lemma core_bound (h : ∀ D ∈ tower N, -0.01 < D.z.re ∧ D.z.re < 0.13 ∧ |D.z.im|+D.r < 0.01) :
    ∃ R : ℝ, ∀ D ∈ B.core, ‖D.z‖+D.r ≤ R := by
  obtain ⟨x,hx⟩ := (B.bottom_finite.image (fun D => ‖D.z‖+D.r)).bddAbove
  refine ⟨max x 1,?_⟩
  rintro D (u|u)
  · exact (hx (mem_image_of_mem _ u)).trans (le_max_left _ _)
  · obtain ⟨a,b,c⟩ := h _ u
    apply le_trans _ (le_max_right _ _)
    have y : |D.z.re| ≤ 0.13 := abs_le.mpr ⟨by linarith,b.le⟩
    linarith only [point_size D.z,y,c]

end Base

lemma core_layout :
    ∀ᶠ N in atTop, ∀ B : Base N, Layout B.core (coreTag N) := by
  filter_upwards [tower_layout,tower_zone,eventually_all.mpr side_clear] with N h t u
  intro B
  apply B.bottom_layout.union h
  · rintro k ⟨_,v,w⟩ y
    exact w ((B.loft.ready.1.low_tag v).mp y)
  · intro D v E w
    rcases B.cases_bottom v with rfl|⟨r,d⟩
    · exact hub_above B.loft (t _ w).2.2
    · exact u r (B.leg r) _ d _ w

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def botA : ℂ := ⟨0,1⟩
def botB : ℂ := ⟨-1,1⟩

def Bare (N : ℕ) (D : Disk) :=
  (D.z-centerHub N).re ≤ 1.1 ∧ 0.66 ≤ (D.z-centerHub N).im ∧ D.r ≤ 0.5

lemma Bare.off {N : ℕ} {D : Disk} (b : Bare N D) :
    Off (centerHub N) 0.1 0.2 D := by
  rintro w ⟨_,y,l,u⟩
  have k := mul_le_mul_of_nonneg_left b.1 (show 0 ≤ w.re by linarith)
  have g := mul_nonpos_of_nonpos_of_nonneg y.le (show 0 ≤ (D.z-centerHub N).im by
    linarith [b.2.1])
  rw [peak,inner_xy]
  linarith only [k,u,g,b.2.2]

lemma Bare.lines {N : ℕ} {D : Disk} (b : Bare N D) :
    (lowerHub N).Proj botA ≤ D.Proj botA ∧ (lowerHub N).Proj botB ≤ D.Proj botB := by
  have p : ‖botA‖=1 := by change ‖I‖=1;exact norm_I
  have q : 1 ≤ ‖botB‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sq_xy];norm_num [botB]
  have w : 0.5*‖botB‖ ≤ (1-D.r)*‖botB‖ :=
    mul_le_mul_of_nonneg_right (by linarith [b.2.2]) (norm_nonneg _)
  unfold Bare at b
  rw [sub_re,sub_im] at b
  simp only [lowerHub,hub,Disk.Proj,minProj,inner_xy,p,botA,botB] at *
  constructor <;> linarith

lemma Pier.bare {r : Bool} {N : ℕ} (L : Pier r N) {D : Disk} (t : D ∈ L.disks) : Bare N D := by
  obtain ⟨a,b,c,_,v⟩ := L.region t
  refine ⟨?_,by rw [sub_im];linarith,v⟩
  have e := L.inset
  have u := L.layout.pos t
  cases r
  · change (D.z-centerHub N).re+D.r ≤ -0.01 at b
    linarith
  · change -L.c-0.001 ≤ -(D.z-centerHub N).re at a
    change L.c=1.01 at e
    linarith

def InRegion {N : ℕ} (B : Base N) := ∀ D ∈ B.core, D=lowerHub N ∨ Bare N D

lemma in_region : ∀ᶠ N in atTop, ∀ B : Base N, InRegion B := by
  filter_upwards [tower_zone,tower_layout] with N h l
  rintro B D (t|t)
  · rcases B.cases_bottom t with v|⟨r,v⟩
    · exact Or.inl v
    · exact Or.inr ((B.leg r).bare v)
  · right
    obtain ⟨_,a,b⟩ := h _ t
    have y := neg_le_abs D.z.im
    have p := l.pos t
    unfold Bare
    rw [sub_re,sub_im]
    have z : (centerHub N).re=len/2 := rfl
    exact ⟨by linarith [len_window],by linarith [B.loft.hub_low],by linarith [abs_nonneg D.z.im]⟩

lemma InRegion.off {N : ℕ} {B : Base N} (h : InRegion B) :
    ∀ D ∈ B.core, Off (centerHub N) 0.1 0.2 D := by
  intro D t
  rcases h D t with rfl|b
  · exact fun _ _ => (peak_hub _ _).le
  · exact b.off

lemma InRegion.bottom {N : ℕ} {B : Base N} (h : InRegion B) :
    Wall B.core (lowerHub N) botA ∧ Wall B.core (lowerHub N) botB := by
  have f (D) (t : D ∈ B.core) :
      (lowerHub N).Proj botA ≤ D.Proj botA ∧ (lowerHub N).Proj botB ≤ D.Proj botB := by
    rcases h D t with rfl|b
    · exact ⟨le_rfl,le_rfl⟩
    · exact b.lines
  exact ⟨fun _ t => (f _ t).1,fun _ t => (f _ t).2⟩

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def SideWalls (C : Set Disk) {N : ℕ} (B : Base N) :=
  ∀ r i, i ≤ lastSlot r N → Wall C ((B.leg r).disk i) ((B.leg r).brace (ledge r N i))

structure Framed (C : Set Disk) {N : ℕ} (B : Base N) : Prop where
  top : TopWalls C N
  side : SideWalls C B
  first : Wall C (lowerHub N) botA
  second : Wall C (lowerHub N) botB

lemma walls_above : ∀ᶠ N in atTop, ∀ B : Base N, TopWalls B.core N := by
  filter_upwards [tower_walls,eventually_all.mpr ordered_walls,eventually_all.mpr seam]
    with N h o s
  rintro B r j v D (d|d)
  · let m := wallAt N r j
    have a : 0.44 ≤ m := (o r).values v |>.1.le
    have b : m ≤ 2.23 := by unfold m;linarith only [((o r).values v).2.1]
    have g : topLine r j m ≤ topLine r N m := (o r).minimum v le_rfl
    change topLine r j m ≤ D.Hits r m
    apply (g.trans ((s r).2 m a)).trans
    rcases B.cases_bottom d with rfl|⟨t,f⟩
    · exact post_hub B.loft a b
    · by_cases e : t=r
      · subst t;exact (B.leg r).sloping_min a f
      · have q : t = !r := by cases t <;> cases r <;> simp_all
        exact (B.leg t).other_min q (by linarith) b f
  · exact h r j v D d

lemma side_walls : ∀ᶠ N in atTop, ∀ B : Base N, SideWalls B.core B := by
  filter_upwards [eventually_all.mpr post_down] with N q
  intro B r i _
  let L := B.leg r
  let w := L.brace (ledge r N i)
  have t : (L.disk i).Proj w ≤ (post r N).Proj w := by
    rw [←L.last_disk];exact L.brace_min _ _
  obtain ⟨a,m,p,u,v,e⟩ := L.brace_form i
  have use (D : Disk) (h : (post r N).Hits r m ≤ D.Hits r m) :
      (L.disk i).Proj w ≤ D.Proj w := by
    apply t.trans
    unfold w
    rw [e,proj_smul p.le,proj_smul p.le]
    exact mul_le_mul_of_nonneg_left h p.le
  rintro D (d|d)
  · rcases B.cases_bottom d with rfl|⟨s,y⟩
    · exact L.hub_ledge i
    · by_cases z : s=r
      · subst s;obtain ⟨k,_,rfl⟩ := y
        exact L.brace_min _ _
      · have j : s = !r := by cases r <;> cases s <;> simp_all
        exact use _ ((B.leg s).other_min j u (by linarith) y)
  · exact use _ (q r m u v _ d)

lemma core_walls : ∀ᶠ N in atTop, ∀ B : Base N, Framed B.core B := by
  filter_upwards [in_region,walls_above,side_walls] with N q h g
  intro B
  exact ⟨h B,g B,(q B).bottom.1,(q B).bottom.2⟩

lemma not_arc_of_down {w : ℂ} (u : w.im ≤ 0) : ¬Arc 0.1 0.2 (-facing w) := by
  intro t
  have a := t.2.1
  rw [neg_im,facing,div_eq_inv_mul,←ofReal_inv,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at a
  exact (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) u)).not_gt a

lemma bottom_dirs : ¬Arc 0.1 0.2 (-facing botA) ∧ ¬Arc 0.1 0.2 (-facing botB) := by
  constructor
  · intro t
    have a := t.2.2.1
    simp [facing,div_eq_inv_mul,←ofReal_inv,botA] at a
    norm_num at a
  · intro t
    have a := t.2.2.2
    rw [neg_re,facing,div_eq_inv_mul,←ofReal_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at a
    have h : 0 < ‖botB‖ := norm_pos_iff.mpr (by simp [botB,Complex.ext_iff])
    have u := point_size botB
    change -(‖botB‖⁻¹*(-1))<0.2 at a
    rw [mul_neg_one,neg_neg,←one_div,div_lt_iff₀ h] at a
    norm_num [botB] at a u;linarith

lemma Framed.extend {N : ℕ} {B : Base N} {C : Set Disk} (h : Framed B.core B)
    (o : OrderedWalls false N ∧ OrderedWalls true N)
    (v : ∀ D ∈ C, D ∉ B.core → Sector (centerHub N) 0.1 0.2 D) : Framed C B := by
  have k : hub (centerHub N) ∈ B.core := B.bottom_sub B.hub_mem
  refine ⟨?_,?_,peak_extend k h.first v bottom_dirs.1,peak_extend k h.second v bottom_dirs.2⟩
  · intro r j w
    apply peak_extend k (h.top r j w) v
    have t : OrderedWalls r N := by cases r;exact o.1;exact o.2
    apply not_arc_of_down
    change -wallAt N r j ≤ 0
    linarith only [(t.values w).1]
  · intro r i t
    apply peak_extend k (h.side r i t) v
    obtain ⟨a,m,p,q,_,e⟩ := (B.leg r).brace_form i
    rw [e];apply not_arc_of_down
    rw [Complex.real_smul,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (neg_nonpos.mpr q)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

def flux (z : ℂ) (s : ℝ) := z.im+s*z.re

/-- Projection on the next ascending edge controls the velocity because
the wall normal and the previous edge positively span that direction. -/
lemma flux_step {z v : ℂ} {s t m : ℝ} (p : 0 ≤ m) (q : m ≤ 0.0001)
    (l : -3 ≤ s) (a : s<t) (w : 0 ≤ z.re-m*z.im)
    (u : v.re ≤ m*v.im) (h : flux v s ≤ flux z s) :
    flux v t ≤ flux z t ∧ (flux z t ≤ flux v t → z=v) := by
  unfold flux at *
  have e : 0 < 1+m*s := by nlinarith
  have f : 0 < 1+m*t := by nlinarith
  have b : v.re ≤ z.re := by
    apply (mul_le_mul_iff_right₀ e).mp
    linarith only [mul_le_mul_of_nonneg_left h p,w,u]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left b (sub_pos.mpr a).le]
  intro c
  have j : z.re=v.re := by
    apply le_antisymm _ b
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr a)).mp
    linarith only [h,c]
  rw [j] at c h
  exact Complex.ext j (by linarith)

structure Transfer (k : ℕ) (m s : ℕ → ℝ) (d : ℕ → ℂ) (g : ℝ) : Prop where
  low : ∀ i, i ≤ k → -3 ≤ s i
  rise : ∀ i, i ≤ k → s i < s (i+1)
  tilt : ∀ i, i ≤ k → 0 ≤ m i ∧ m i ≤ 0.0001
  wall : ∀ i, i ≤ k → 0 ≤ (d i).re-m i*(d i).im
  start : g ≤ flux (d 0) (s 0)
  next : ∀ i, i<k → flux (d i) (s (i+1)) ≤ flux (d (i+1)) (s (i+1))

namespace Transfer
variable {k : ℕ} {m s : ℕ → ℝ} {d : ℕ → ℂ} {g : ℝ} (H : Transfer k m s d g)
include H

lemma through (z : ℂ) (w : ∀ i, i ≤ k → z.re ≤ m i*z.im) (h : flux z (s 0) ≤ g)
    {i : ℕ} (v : i ≤ k) :
    flux z (s (i+1)) ≤ flux (d i) (s (i+1)) ∧
    (flux (d i) (s (i+1)) ≤ flux z (s (i+1)) → ∀ j, j ≤ i → d j=z) := by
  induction i with
  | zero =>
    have a := flux_step (H.tilt 0 v).1 (H.tilt 0 v).2 (H.low 0 v) (H.rise 0 v)
      (H.wall 0 v) (w 0 v) (h.trans H.start)
    exact ⟨a.1,fun e j hj => by rw [show j=0 by omega];exact a.2 e⟩
  | succ i ih =>
    obtain ⟨p,t⟩ := ih (by omega)
    have c := H.next i v
    have a := flux_step (H.tilt (i+1) v).1 (H.tilt (i+1) v).2
      (H.low (i+1) v) (H.rise (i+1) v) (H.wall (i+1) v) (w (i+1) v) (p.trans c)
    refine ⟨a.1,?_⟩
    intro e j hj
    have f := a.2 e
    by_cases u : j=i+1
    · rw [u];exact f
    · rw [f] at c;exact t c j (by omega)

lemma still (p : g=0) (q : flux (d k) (s (k+1)) ≤ 0) :
    ∀ j, j ≤ k → d j=0 := by
  apply (H.through 0 (by simp) (by simp [flux,p]) le_rfl).2
  simpa [flux] using q

lemma gain (a : s 0 ≤ s (k+1)) (b : s (k+1) ≤ 3) :
    ∃ f : ℝ, 1 ≤ f ∧ f ≤ 1.001 ∧ f*g ≤ flux (d k) (s (k+1)) := by
  by_cases h : 0 ≤ g
  · have q := H.through ⟨0,g⟩ (fun i e => mul_nonneg (H.tilt i e).1 h)
      (by simp [flux]) le_rfl
    exact ⟨1,le_rfl,by norm_num,by simpa [flux] using q.1⟩
  have y : 0 < 1+0.0001*s 0 := by linarith only [H.low 0 (by omega)]
  let u := g/(1+0.0001*s 0)
  have l : u≤0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) y.le
  have f := H.through ⟨0.0001*u,u⟩
    (fun i e => mul_le_mul_of_nonpos_right (H.tilt i e).2 l)
    (by
      change u+s 0*(0.0001*u) ≤ g
      rw [show u+s 0*(0.0001*u)=u*(1+0.0001*s 0) by ring]
      exact (div_mul_cancel₀ _ y.ne').le) le_rfl
  refine ⟨(1+0.0001*s (k+1))/(1+0.0001*s 0),?_,?_,le_trans ?_ f.1⟩
  · rw [le_div_iff₀ y];linarith
  · rw [div_le_iff₀ y];linarith only [b,H.low 0 (by omega)]
  · apply le_of_eq
    simp only [flux,u];ring

end Transfer
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
open scoped ComplexConjugate
noncomputable section

lemma base_strength (r : Bool) :
    ∀ᶠ N in atTop, 0.25 < vertical N r N ∧ vertical N r N < 0.27 := by
  obtain ⟨a,b,_⟩ := joint_bounds.2.2.2.2.2.2
  have h : 0 < 1+mSeed*dSeed := by unfold dSeed;linarith
  have e : 0.25 < mSeed*force mSeed dSeed ∧ mSeed*force mSeed dSeed < 0.27 := by
    rw [force,←mul_div_assoc,lt_div_iff₀ h,div_lt_iff₀ h,dSeed]
    constructor <;> linarith
  exact (seeded_force r).eventually (Ioo_mem_nhds e.1 e.2)

lemma flux_form (z : ℂ) (s : ℝ) : ⟪(⟨s,1⟩:ℂ),z⟫_ℝ=flux z s := by
  rw [inner_xy,flux];dsimp;ring

def BottomBox (r : Bool) (z : ℂ) :=
  (if r then 0.55 else -2.05) ≤ z.re ∧ z.re ≤ (if r then 0.65 else -1.45) ∧
  0.98 ≤ z.im ∧ z.im ≤ 1.02

lemma base_balance {x y : ℝ} {A B : ℂ} {f g : ℝ}
    (a : BottomBox false A) (b : BottomBox true B)
    (u : 0.24 ≤ f) (v : f ≤ 0.28) (l : 0.24 ≤ g) (t : g ≤ 0.28)
    (p : 0 ≤ y) (q : x ≤ y)
    (w : f*⟪A,(⟨x,y⟩:ℂ)⟫_ℝ+g*⟪B,(⟨x,y⟩:ℂ)⟫_ℝ ≤ 0) : x=0 ∧ y=0 := by
  simp only [BottomBox,Bool.false_eq_true,if_false,if_true] at a b
  have m : f*A.re+g*B.re < 0 := by nlinarith only [u,v,l,t,a.2.1,b.2.1]
  have n : 0 < f*A.re+g*B.re+(f*A.im+g*B.im) := by
    nlinarith only [u,v,l,t,a.1,b.1,a.2.2.1,b.2.2.1]
  simp only [inner_xy] at w
  have k : y=0 := by
    apply le_antisymm _ p
    apply (mul_le_mul_iff_right₀ n).mp
    linarith only [w,mul_le_mul_of_nonpos_left q m.le]
  refine ⟨le_antisymm (q.trans k.le) ?_,k⟩
  subst y
  by_contra! c
  linarith only [w,mul_pos_of_neg_of_neg m c]

namespace Pier
variable {r : Bool} {N : ℕ} (L : Pier r N)

def resolve (z : ℂ) := conj L.p*flipX r z
def incoming := L.carry ⟨toeSlope r L.c,1⟩
def finalDir := L.resolve (seedDir r N)
def finalGrade := L.finalDir.re/L.finalDir.im

lemma carry_resolve (z : ℂ) : L.carry (L.resolve z)=z := by
  rw [carry,resolve,←mul_assoc,unit_cancel' L.unit,one_mul,flip_twice]
lemma resolve_inner (z u : ℂ) : ⟪L.carry z,u⟫_ℝ=⟪z,L.resolve u⟫_ℝ := by
  rw [←L.carry_inner z (L.resolve u),L.carry_resolve]
lemma resolve_sub (z u : ℂ) : L.resolve (z-u)=L.resolve z-L.resolve u := by
  rw [resolve,resolve,resolve,flip_sub,mul_sub]
lemma resolve_zero {z : ℂ} (h : L.resolve z=0) : z=0 := by
  rw [←L.carry_resolve z,h,carry,mul_zero,flip_zero]

lemma incoming_box : BottomBox r L.incoming := by
  obtain ⟨_,a,b,g,d⟩ := L.quiet
  have q := L.inset.slope
  have z := L.inset.interval
  have v : -0.01 ≤ L.p.im*toeSlope r L.c ∧ L.p.im*toeSlope r L.c ≤ 0.01 := by
    constructor <;> nlinarith only [z,g,d]
  cases r <;> simp only [BottomBox,incoming,carry,flipX,mirror,mul_re,mul_im,
    Bool.false_eq_true,if_false,if_true,mul_one] at q ⊢
  all_goals
    refine ⟨?_,?_,by linarith only [a,v],by linarith only [b,v]⟩ <;> nlinarith only [a,b,q,g,d]

lemma final_box (h : Fine (orbit r N)) :
    1.55 < L.finalDir.re ∧ L.finalDir.re < 1.65 ∧
    0.97 < L.finalDir.im ∧ L.finalDir.im < 1.03 := by
  let w := conj (orbit r N)*L.p
  have e : L.finalDir=conj w*(⟨dSeed,1⟩:ℂ) := by
    rw [finalDir,resolve,seedDir,flip_transport,←mul_assoc]
    simp [w,mul_comm]
  obtain ⟨a,b,c,d⟩ : Mild w := Mild.turn L.quiet h
  simp only [e,mul_re,mul_im,conj_re,conj_im,dSeed]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma final_grade (h : Fine (orbit r N)) : 1 < L.finalGrade ∧ L.finalGrade < 2 := by
  have q := L.final_box h
  have p : 0 < L.finalDir.im := by linarith
  rw [finalGrade,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section
namespace Pier
variable {r : Bool} {N : ℕ} (L : Pier r N)

def slopes (i : ℕ) :=
  if i=0 then toeSlope r L.c else if i ≤ lastSlot r N then grade r N (i-1) else L.finalGrade
def motions (v : Disk → ℂ) (i : ℕ) := L.resolve (v (L.disk i))
def input (v : Disk → ℂ) := ⟪L.incoming,v (lowerHub N)⟫_ℝ
def output (v : Disk → ℂ) := flux (L.motions v (lastSlot r N)) L.finalGrade

lemma slopes_first : L.slopes 0=toeSlope r L.c := rfl
lemma slopes_last : L.slopes (lastSlot r N+1)=L.finalGrade := by simp [slopes]
lemma slopes_grade {i : ℕ} (p : i < lastSlot r N) : L.slopes (i+1)=grade r N i := by
  simp [slopes,show i+1 ≤ lastSlot r N from p]

lemma slopes_low {i : ℕ} (p : i ≤ lastSlot r N) : -3 ≤ L.slopes i ∧ L.slopes i ≤ 0.001 := by
  cases i with
  | zero =>
    rw [L.slopes_first]
    constructor <;> linarith [L.inset.interval]
  | succ i =>
    rw [L.slopes_grade (i:=i) p]
    constructor <;> linarith [L.ready.grade_bounds r i]

lemma slopes_rise (h : Fine (orbit r N)) {i : ℕ} (p : i ≤ lastSlot r N) :
    L.slopes i < L.slopes (i+1) := by
  rcases p.eq_or_lt with e|e
  · subst i;rw [L.slopes_last]
    linarith [(L.slopes_low le_rfl).2,(L.final_grade h).1]
  rw [L.slopes_grade e]
  cases i with
  | zero =>
    rw [L.slopes_first]
    linarith only [L.inset.interval,L.ready.grade_bounds r 0]
  | succ i =>
    rw [L.slopes_grade (i:=i) p]
    exact L.ready.grade_inc r (by omega)

lemma brace_motion {z : ℂ} {m : ℝ} (a : 0 ≤ ⟪L.brace m,z⟫_ℝ) :
    0 ≤ (L.resolve z).re-m*(L.resolve z).im := by
  rw [brace,L.resolve_inner,inner_xy] at a
  dsimp only at a
  linarith

lemma first_motion (v : Disk → ℂ) (a : (L.disk 0).Allows (lowerHub N)
    (v (L.disk 0)) (v (lowerHub N))) :
    L.input v ≤ flux (L.motions v 0) (L.slopes 0) := by
  have p : 0 < toeH r L.c := by linarith [L.inset.height.1]
  have h : toe r L.c=toeH r L.c • (⟨toeSlope r L.c,1⟩:ℂ) := by
    apply Complex.ext <;> simp [toe,Complex.real_smul,toeSlope]
    field_simp
  rw [Disk.Allows] at a
  have e : (L.disk 0).z-(lowerHub N).z=L.carry (toe r L.c) := L.low_vector
  rw [e,L.resolve_inner,h,real_inner_smul_left] at a
  have b := nonneg_of_mul_nonneg_right a p
  rw [L.resolve_sub,inner_sub_right,flux_form] at b
  rw [input,incoming,L.resolve_inner,motions,L.slopes_first]
  exact sub_nonneg.mp b

lemma next_motion (v : Disk → ℂ) {i : ℕ} (p : i < lastSlot r N)
    (h : (L.disk (i+1)).Allows (L.disk i) (v (L.disk (i+1))) (v (L.disk i))) :
    flux (L.motions v i) (L.slopes (i+1)) ≤ flux (L.motions v (i+1)) (L.slopes (i+1)) := by
  have d : 0 < (march r N i).im := by
    linarith [(L.ready.climb r i).1,riser_pos r N i]
  have a : march r N i=(march r N i).im • (⟨grade r N i,1⟩:ℂ) := by
    apply Complex.ext
    · simp only [Complex.real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      rw [march_grade,mul_comm]
    · simp
  have e : (L.disk (i+1)).z-(L.disk i).z=L.carry (march r N i) := L.step_vector i
  rw [Disk.Allows,e,L.resolve_inner,a,real_inner_smul_left] at h
  have u := nonneg_of_mul_nonneg_right h d
  rw [L.resolve_sub,inner_sub_right,flux_form,flux_form] at u
  rw [L.slopes_grade p]
  exact sub_nonneg.mp u

lemma output_eq (v : Disk → ℂ) (b : Fine (orbit r N)) :
    ⟪seedDir r N,v (post r N)⟫_ℝ=L.finalDir.im*L.output v := by
  have t := L.final_box b
  have p : 0 < L.finalDir.im := by linarith
  have d : L.finalDir=L.finalDir.im • (⟨L.finalGrade,1⟩:ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul,finalGrade]
    field_simp
  rw [output,motions,L.last_disk,←L.carry_resolve (seedDir r N),L.resolve_inner]
  change ⟪L.finalDir,_⟫_ℝ=_
  conv => lhs;rw [d]
  rw [real_inner_smul_left,flux_form]

end Pier
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

structure Loaded (N : ℕ) : Prop where
  reg : Regular N
  fine : ∀ r, Fine (orbit r N)
  socket : ∀ r, SocketBounds (socket r N)
  strength : ∀ r, 0.25 < vertical N r N ∧ vertical N r N < 0.27
  lock : Locked N N

lemma loaded : ∀ᶠ N in atTop, Loaded N := by
  filter_upwards [regular,eventually_all.mpr orbit_fine,eventually_all.mpr socket_bounds,
    eventually_all.mpr base_strength,locked] with N h g a f v
  exact ⟨h,g,a,f,v N⟩

variable {N : ℕ} {r : Bool} {C S T : Set Disk} {v : Disk → ℂ}

lemma Pier.transfer (L : Pier r N) (b : Fine (orbit r N)) (h : Feasible C S T v)
    (u : L.disks ⊆ T) (m : lowerHub N ∈ T)
    (w : ∀ i, i ≤ lastSlot r N → Wall C (L.disk i) (L.brace (ledge r N i))) :
    Transfer (lastSlot r N) (ledge r N) L.slopes (L.motions v) (L.input v) := by
  have p (i : ℕ) (a : i ≤ lastSlot r N) := u (L.mem a)
  refine ⟨fun i a => (L.slopes_low a).1,fun i a => L.slopes_rise b a,
    fun i _ => L.ready.lean_range r (i-1),?_,?_,?_⟩
  · exact fun i a => L.brace_motion (h.wall _ (p i a) _ (w i a))
  · exact L.first_motion v (h.edge _ (p 0 (Nat.zero_le _)) _ m L.bottom_touch)
  · exact fun i a => L.next_motion v a (h.edge _ (p _ a) _ (p _ a.le) (L.touch i))

lemma Pier.work_bound (L : Pier r N) (g : Loaded N) (h : Feasible C S T v)
    (u : L.disks ⊆ T) (t : slice N ⊆ T) :
    vertical N r N*L.finalDir.im*L.output v ≤ work N N v r := by
  have a := g.socket r
  have p := g.reg.1.long
  have e : post r N ∈ L.disks := by rw [←L.last_disk];exact L.mem le_rfl
  have k := h.edge _ (t (pel_mem g.reg.1 r (by omega : 1+3 ≤ count N))) _ (u e)
    (post_touches g.reg a)
  rw [Disk.Allows,post_vector,real_inner_smul_left] at k
  have z := nonneg_of_mul_nonneg_right k (mul_pos (g.reg.1.spos r) (leg_pos g.reg a))
  rw [inner_sub_right,L.output_eq _ (g.fine r)] at z
  have b : 0 ≤ vertical N r N := by linarith only [(g.strength r).1]
  rw [work,credit,drive,if_pos rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp z) b

lemma Pier.receive (L : Pier r N) (g : Loaded N) (h : Feasible C S T v)
    (u : L.disks ⊆ T) (t : slice N ⊆ T) (m : lowerHub N ∈ T)
    (w : ∀ i, i ≤ lastSlot r N → Wall C (L.disk i) (L.brace (ledge r N i))) :
    (∃ f : ℝ, 0.24 ≤ f ∧ f ≤ 0.28 ∧ f*L.input v ≤ work N N v r) ∧
    (L.input v=0 → work N N v r ≤ 0 → ∀ D ∈ L.disks, v D=0) := by
  have H := L.transfer (g.fine r) h u m w
  have F := L.work_bound g h u t
  have a := g.strength r
  have b := L.final_box (g.fine r)
  have d : 0 < vertical N r N*L.finalDir.im := mul_pos (by linarith) (by linarith)
  constructor
  · have l := L.final_grade (g.fine r)
    obtain ⟨c,p,q,k⟩ := H.gain (by rw [L.slopes_first,L.slopes_last];linarith [L.inset.interval])
      (by rw [L.slopes_last];linarith)
    have e : 0.242 ≤ vertical N r N*L.finalDir.im ∧ vertical N r N*L.finalDir.im ≤ 0.279 := by
      constructor <;> nlinarith only [a,b.2.2]
    rw [L.slopes_last] at k
    refine ⟨vertical N r N*L.finalDir.im*c,by nlinarith only [p,q,e],
      by nlinarith only [p,q,e],?_⟩
    rw [mul_assoc (vertical N r N*L.finalDir.im)]
    exact (mul_le_mul_of_nonneg_left k d.le).trans F
  · intro z q
    have neg : L.output v ≤ 0 := nonpos_of_mul_nonpos_right (F.trans q) d
    have e := H.still z (by rw [L.slopes_last];exact neg)
    rintro D ⟨i,p,rfl⟩
    exact L.resolve_zero (e i p)

end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

open Complex
noncomputable section

namespace Base
variable {N : ℕ} (B : Base N) {C S : Set Disk} {v : Disk → ℂ}

def island := B.bottom ∪ slice N
lemma island_small : B.island.Finite := B.bottom_finite.union (slice_finite N)
lemma island_in : B.island ⊆ B.core := union_subset B.bottom_sub
  ((slice_sub le_rfl).trans B.tower_sub)

lemma hub_still (g : Loaded N) (w : Framed C B) (h : Feasible C S B.island v) :
    v (lowerHub N)=0 ∧ (∀ r, work N N v r=0) := by
  have b : lowerHub N ∈ B.island := Or.inl B.hub_mem
  have t : slice N ⊆ B.island := subset_union_right
  have U := h.wall _ b _ w.first
  have V := h.wall _ b _ w.second
  simp only [botA,botB,inner_xy] at U V
  have a : 0 ≤ (v (lowerHub N)).im := by linarith
  have d : (v (lowerHub N)).re ≤ (v (lowerHub N)).im := by linarith
  have T := g.lock v (h.bars t) (h.tips t g.reg.1 w.top le_rfl)
  have G (r : Bool) := ((B.leg r).receive g h
    ((B.leg_sub r).trans subset_union_left) t b (w.side r)).1
  obtain ⟨f,u,y,F⟩ := G false
  obtain ⟨k,l,x,K⟩ := G true
  have e := base_balance (B.leg false).incoming_box (B.leg true).incoming_box u y l x a d
    ((add_le_add F K).trans T.1)
  have m : v (lowerHub N)=0 := Complex.ext e.1 e.2
  simp only [Pier.input,m,inner_zero_right,mul_zero] at F K
  refine ⟨m,?_⟩
  intro r
  cases r <;> linarith only [F,K,T.1]

lemma island_locked (g : Loaded N) (w : Framed C B) (h : Feasible C S B.island v) :
    ∀ D ∈ B.island, v D=0 := by
  obtain ⟨p,q⟩ := B.hub_still g w h
  have t : slice N ⊆ B.island := subset_union_right
  rintro D (e|e)
  · rcases B.cases_bottom e with rfl|⟨r,m⟩
    · exact p
    exact ((B.leg r).receive g h ((B.leg_sub r).trans subset_union_left) t (Or.inl B.hub_mem)
      (w.side r)).2 (by simp [Pier.input,p]) (q r).le _ m
  · obtain ⟨i,l,rfl⟩ := e
    exact (g.lock v (h.bars t) (h.tips t g.reg.1 w.top le_rfl)).2 (q false).ge (q true).ge i l

lemma core_locked (g : Loaded N) (u : B.core ⊆ C) (w : Framed C B)
    (z : Rests C N) (s : Stable C S) : B.core ⊆ S := by
  have a := s B.island B.island_small (B.island_in.trans u) (fun _ => B.island_locked g w)
  exact union_subset (subset_union_left.trans a) (z S s (subset_union_right.trans a))

end Base
end

end OMA.HarmonicDisks

namespace OMA.HarmonicDisks
open OMA.S_mo_438764 Filter Set
open scoped Topology InnerProductSpace

noncomputable section

lemma full_layout {N : ℕ} {B : Base N} {P : Set Disk} (a : Layout B.core (coreTag N))
    (h : InRegion B) (t : Patch (centerHub N) 0.1 0.2 (laterPart N) P) :
    Layout (B.core ∪ P) (fun k => 0<k) := by
  have z := B.loft.ready.1
  have sep : ∀ k, coreTag N k → laterPart N k → False := by
    rintro k (l|l) v
    · exact l.2.1.not_ge (z.later_low v)
    · exact z.later_neq v l
  have e := a.union t.layout sep (fun D d E f =>
    (split_by_arc (t.central E f) (t.layout.pos f) (t.region E f) (h.off D d)).symm)
  apply e.change
  intro k
  constructor
  · intro v
    obtain ⟨_,_,q⟩ := e.onto k v
    exact q.1
  · intro v
    rcases z.covers v with f|f|f
    · exact Or.inl (Or.inl f)
    · exact Or.inl (Or.inr f)
    · exact Or.inr f

lemma complete : type_of% @OMA.S_mo_438764.main := by
  have g : ∀ᶠ N in (atTop : Filter ℕ), type_of% @OMA.S_mo_438764.main := by
    filter_upwards [lofty,core_layout,core_walls,in_region,tower_zone,fill_later,
      eventually_all.mpr ordered_walls,loaded,supported_tower] with N f h q o u t a e l
    obtain ⟨B⟩ := f.base
    obtain ⟨P,b⟩ := t (centerHub N)
    apply frame_of_layout (full_layout (h B) (o B) b)
    · obtain ⟨R,k⟩ := B.core_bound u
      refine ⟨max R (3+‖centerHub N‖),?_⟩
      rintro D (d|d)
      · exact (k _ d).trans (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        have v := norm_add_le (D.z-centerHub N) (centerHub N)
        rw [sub_add_cancel] at v
        linarith only [v,b.bound D d]
    · intro S s
      have p : B.core ⊆ B.core ∪ P := subset_union_left
      have w : Framed (B.core ∪ P) B := by
        apply (q B).extend ⟨a false,a true⟩
        rintro D (v|v) n
        · exact (n v).elim
        · exact b.region _ v
      have d := B.core_locked e p w (l _ (B.tower_sub.trans p) w.top) s
      apply union_subset d
      have y : hub (centerHub N) ∈ B.core := B.bottom_sub B.hub_mem
      apply b.stops _ _ subset_union_right (p y) s (d y)
      rintro D (v|v) n
      · exact (o B).off _ v
      · exact (n v).elim
  exact g.exists.choose_spec

end

end OMA.HarmonicDisks

theorem OMA.solution : type_of% @OMA.S_mo_438764.main :=
  OMA.HarmonicDisks.complete

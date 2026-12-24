import OMAStatements.S_e_byz_line_search
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
We follow the idea of multiplying search budgets in Kupavskii and Welzl,
arXiv:1707.05077. Instead of normalizing turning sequences we use lower
bounds on the delay to every point beyond the current radius. With Byzantine
reports a late crossing forces *two* robots to have incurred substantial delay.
-/
open OMA.S_e_byz_line_search Set
namespace SearchLine

def PathOK (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ t-s

theorem PathOK.cont {f : ℝ → ℝ} (hf : PathOK f) (T : ℝ) :
    ContinuousOn f (Icc 0 T) := by
  suffices LipschitzOnWith 1 f (Icc 0 T) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.2 x y hx.1 h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.2 y x hy.1 h

def Hit (f : ℝ → ℝ) (x T : ℝ) : Prop := ∃ t ∈ Icc 0 T, f t = x

theorem first {f : ℝ → ℝ} {x T : ℝ} (hf : PathOK f) (h : Hit f x T) :
    ∃ t ∈ Icc 0 T, f t = x ∧ ∀ s, 0 ≤ s → s < t → f s ≠ x := by
  have hc : IsCompact (Icc 0 T ∩ f ⁻¹' {x}) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.cont T).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨t,⟨ht,eq⟩,hm⟩ := hc.exists_isMinOn (by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,he⟩) continuousOn_id
  refine ⟨t,ht,eq,fun s hs st he => ?_⟩
  exact (not_le.mpr st) (hm (a := s) ⟨⟨hs,st.le.trans ht.2⟩, he⟩)

def quiet : History := fun _ _ => False

theorem silent {p : Plan} (hp : Protocol p) {x T : ℝ} {i j b : Robot}
    (all : ∀ a : Robot, a = i ∨ a = j ∨ a = b)
    (hi : ¬Hit (p quiet i) x T) (hj : ¬Hit (p quiet j) x T)
    {h : History} (reports : ∀ a t, 0 ≤ t → t ≤ T → h a t → a ≠ b ∧ p h a t = x) :
    SameBefore h quiet T := by
  have path : ∀ a, PathOK (p h a) := fun a => ⟨hp.1 h a,hp.2.1 h a⟩
  have stop : ∀ a, a = i ∨ a = j → ∀ t ∈ Icc 0 T, p h a t = x →
      SameBefore h quiet t → False := by
    intro a ha t ht eq sh
    rw [hp.2.2.1 h quiet t ht.1 sh] at eq
    rcases ha with rfl | rfl
    · exact hi ⟨t,ht,eq⟩
    · exact hj ⟨t,ht,eq⟩
  have no : ∀ a, a = i ∨ a = j → ¬Hit (p h a) x T := by
    intro a ha hit
    obtain ⟨t,ht,et,mt⟩ := first (path a) hit
    by_cases early : ∃ c, (c = i ∨ c = j) ∧ ∃ s, 0 ≤ s ∧ s < t ∧ p h c s = x
    · obtain ⟨c,hc,s,hs,st,es⟩ := early
      obtain ⟨u,hu,eu,mu⟩ := first (path c) (show Hit (p h c) x s from ⟨s,⟨hs,le_rfl⟩,es⟩)
      have ac : a ≠ c := by rintro rfl; exact mt s hs st es
      apply stop c hc u ⟨hu.1,by linarith [hu.2,ht.2]⟩ eu
      intro d v hv vu
      refine iff_false_intro fun hd => ?_
      obtain ⟨db,ed⟩ := reports d v hv (by linarith [hu.2,ht.2]) hd
      have hd' : d = a ∨ d = c := by
        rcases all d with rfl | rfl | rfl <;> grind
      rcases hd' with rfl | rfl
      · exact mt v hv (by linarith [hu.2]) ed
      · exact mu v hv vu ed
    · apply stop a ha t ht et
      intro c v hv vt
      refine iff_false_intro fun hcv => ?_
      obtain ⟨cb,ec⟩ := reports c v hv (vt.le.trans ht.2) hcv
      exact early ⟨c,by have := all c; grind,v,hv,vt,ec⟩
  intro a t ht lt
  refine iff_false_intro fun hat => ?_
  obtain ⟨ab,ea⟩ := reports a t ht lt.le hat
  exact no a (by have := all a; grind) ⟨t,⟨ht,lt.le⟩,ea⟩


-- If two robots are still ignorant, either one might be the only
-- remaining witness. A positive from the other can be forged.
theorem deadline {p : Plan} {R : ℝ} (hp : Protocol p) (hg : Guarantees p R)
    (hr : R ≤ 11/2) {x : ℝ} (hx : 1 ≤ |x|) {i j : Robot} (ij : i ≠ j)
    (hi : ¬Hit (p quiet i) x (5*|x|)) (hj : ¬Hit (p quiet j) x (5*|x|)) :
    |p quiet i (5*|x|) - x| ≤ |x|/2 := by
  obtain ⟨b,all⟩ : ∃ b, ∀ a : Robot, a = i ∨ a = j ∨ a = b := by
    clear hi hj
    revert ij
    revert i j
    decide
  let D := 11/2 * |x|
  have time : 5*|x| ≤ D := by unfold D; linarith
  have dd : R*|x| ≤ D := mul_le_mul_of_nonneg_right hr (abs_nonneg x)
  obtain ⟨h,real,fault⟩ := hp.2.2.2 x hx b (fun _ => False) D (by linarith)
  have reports : ∀ a t, 0 ≤ t → t ≤ 5*|x| → h a t → a ≠ b ∧ p h a t = x := by
    intro a t ht le hat
    have ab : a ≠ b := by
      rintro rfl
      exact (fault t ht (le.trans time)).mp hat
    exact ⟨ab,(real a ab t ht (le.trans time)).mp hat⟩
  have sh := silent hp all hi hj reports
  have eq := hp.2.2.1 h quiet _ (by linarith) sh i
  by_contra! hbad
  have no : ∀ t, 0 ≤ t → t ≤ D → ¬ h i t := by
    intro t ht le hit
    rcases lt_or_ge t (5*|x|) with st | st
    · exact (sh i t ht st).mp hit
    · have ib : i ≠ b := by rintro rfl; exact (fault t ht le).mp hit
      have atx := (real i ib t ht le).mp hit
      have v := hp.2.1 h i _ t (by linarith) st
      rw [atx,eq,abs_sub_comm] at v
      unfold D at le
      linarith
  have other : Possible p (D+1) j h (R*|x|) := by
    intro a aj t ht le
    have lt := le.trans dd
    have none : ¬ h a t := by
      rcases all a with rfl|rfl|rfl
      · exact no t ht lt
      · exact (aj rfl).elim
      · exact fun ha => (fault t ht lt).mp ha
    have pos := hp.2.1 h a 0 t le_rfl ht
    rw [hp.1,sub_zero,sub_zero] at pos
    exact iff_of_false none (by linarith [le_abs_self (p h a t)])
  have impossible := hg x (D+1) hx (by linarith [le_abs_self (D+1)]) b j h
    (fun a ab t ht le => real a ab t ht (le.trans dd)) other
  unfold D at impossible
  linarith [le_abs_self x]


def Delay (f : ℝ → ℝ) (x a : ℝ) : Prop :=
  ∀ t, 0 ≤ t → x ≤ |f t| → |f t| + 2*a ≤ t

theorem Delay.mono {f : ℝ → ℝ} {x y a : ℝ} (h : Delay f x a) (le : x ≤ y) :
    Delay f y a := fun t ht hy => h t ht (le.trans hy)

-- A past prefix ending at time u supplies delay on all larger radii.
theorem reserve {f : ℝ → ℝ} {u y a : ℝ} (hf : PathOK f) (hy : 0 < y) (hu : 0 ≤ u)
    (hm : ∀ s ∈ Icc 0 u, |f s| ≤ y) (slack : |f u| + 2*a ≤ u) :
    Delay f (101/100*y) a := by
  intro t ht big

  have ut : u ≤ t := by
    by_contra! h
    linarith [hm t ⟨ht,h.le⟩]
  have v := abs_le.mp (hf.2 u t hu ut)
  rw [← le_sub_iff_add_le]
  apply abs_le.mpr; constructor <;> linarith [le_abs_self (f u),neg_le_abs (f u)]

theorem below {f : ℝ → ℝ} {x t : ℝ} (hf : PathOK f) (hx : 0 < x)
    (ht : 0 ≤ t) (none : ∀ s, 0 ≤ s → s < t → f s ≠ x) : f t ≤ x := by
  by_contra! h
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht (hf.cont t)
    (show x ∈ Icc (f 0) (f t) from ⟨by rw [hf.1]; exact hx.le,h.le⟩)
  exact none s hs.1 (lt_of_le_of_ne hs.2 (by rintro rfl; linarith)) eq

theorem flip {f : ℝ → ℝ} (hf : PathOK f) : PathOK (fun t => - f t) := by
  refine ⟨by simp [hf.1],fun s t hs st => ?_⟩
  dsimp
  rw [neg_sub_neg, abs_sub_comm]
  exact hf.2 s t hs st

theorem swept {f : ℝ → ℝ} {x a u : ℝ}
    (hf : PathOK f) (hx : 0 < x) (hu : u ∈ Icc 0 (5*x))
    (before : ∀ t ∈ Icc 0 u, f t ≤ x)
    (touch : Hit f (-x) u) (endp : x/2 ≤ f u) (hd : Delay f x a) :
    ∃ y, x ≤ y ∧ a+y ≤ (u - f u)/2 ∧
      (∀ s ∈ Icc 0 u, |f s| ≤ y) ∧ Delay f (101/100*y) (a+y) := by
  obtain ⟨s,hs,es⟩ := touch
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (show (Icc 0 u).Nonempty from ⟨s,hs⟩) (hf.cont u)
  have low : f r ≤ f s := hm hs
  have xy : x ≤ -f r := by linarith
  have hh := hd r hr.1 (by linarith [neg_le_abs (f r)])
  have vv := abs_le.mp (hf.2 r u hr.1 hr.2)
  have pay : a + -f r ≤ (u - f u)/2 := by linarith [neg_le_abs (f r)]
  have b : ∀ t ∈ Icc 0 u, |f t| ≤ -f r := by
    intro t ht
    have lo : f r ≤ f t := hm ht
    exact abs_le.mpr ⟨by linarith, (before t ht).trans xy⟩
  refine ⟨_,xy,pay,b,reserve hf (hx.trans_le xy) hu.1 b ?_⟩
  rw [abs_of_pos (by linarith : 0 < f u)]
  linarith


theorem earlyAux {f : ℝ → ℝ} {x a u : ℝ} (hf : PathOK f)
    (hx : 0 < x) (hd : Delay f x a) (hu : u ∈ Icc 0 (5*x)) (eq : f u = x)
    (hn : ∀ t, 0 ≤ t → t < u → f t ≠ x) (ht : Hit f (-x) u) :
    ∃ y, x ≤ y ∧ a+y ≤ 2*x ∧ Delay f (101/100*y) (a+y) := by
  have upper : ∀ t ∈ Icc 0 u, f t ≤ x :=
    fun t h => below hf hx h.1 (fun s hs st => hn s hs (st.trans_le h.2))
  obtain ⟨y,hy,pay,_,res⟩ := swept hf hx hu upper ht (by linarith) hd
  exact ⟨y,hy,by linarith [hu.2],res⟩

theorem early {f : ℝ → ℝ} {x a : ℝ} (hf : PathOK f)
    (hx : 0 < x) (hd : Delay f x a)
    (h1 : Hit f x (5*x)) (h2 : Hit f (-x) (5*x)) :
    ∃ y, x ≤ y ∧ a+y ≤ 2*x ∧ Delay f (101/100*y) (a+y) := by
  obtain ⟨s,hs,es,ns⟩ := first hf h1
  obtain ⟨t,ht,et,nt⟩ := first hf h2
  rcases le_total t s with le | le
  · exact earlyAux hf hx hd hs es ns ⟨t,⟨ht.1,le⟩,et⟩
  · have h := earlyAux (flip hf) hx (a := a) (by simpa [Delay] using hd) ht
      (by linarith) (by
        intro r hr rt
        exact fun e => nt r hr rt (by linarith))
      ⟨s,⟨hs.1,le⟩,by linarith⟩
    simpa [Delay] using h

def Late (f : ℝ → ℝ) (x a y : ℝ) : Prop :=
  x ≤ y ∧ a+y ≤ 9/4*x ∧ Delay f (101/100*y) (a+y) ∧ Delay f (101/100*y) (2*x)

theorem lateAux {f : ℝ → ℝ} {x a : ℝ} (hf : PathOK f) (hx : 0 < x)
    (hd : Delay f x a) (hn : ¬Hit f x (5*x)) (ht : Hit f (-x) (5*x))
    (nearby : |f (5*x) - x| ≤ x/2) : ∃ y, Late f x a y := by
  have upper : ∀ t ∈ Icc 0 (5*x), f t ≤ x :=
    fun t h => below hf hx h.1 (fun s hs st e => hn ⟨s,⟨hs,st.le.trans h.2⟩,e⟩)
  have time : 5*x ∈ Icc 0 (5*x) := ⟨by linarith,le_rfl⟩
  have last := upper _ time
  have low := (abs_le.mp nearby).1
  obtain ⟨y,hy,pay,b,res⟩ := swept hf hx time upper ht (by linarith) hd
  refine ⟨y,hy,by linarith,res,reserve hf (hx.trans_le hy) time.1 b ?_⟩
  rw [abs_of_pos (by linarith : 0 < f (5*x))]
  linarith

theorem late {f : ℝ → ℝ} {x a z : ℝ} (hf : PathOK f) (hx : 0 < x)
    (hd : Delay f x a) (sign : z = x ∨ z = -x)
    (hn : ¬Hit f z (5*x)) (ht : Hit f (-z) (5*x))
    (nearby : |f (5*x) - z| ≤ x/2) : ∃ y, Late f x a y := by
  rcases sign with rfl|rfl
  · exact lateAux hf hx hd hn ht nearby
  · rw [neg_neg] at ht
    have hh := lateAux (flip hf) hx (a := a) (by simpa [Delay] using hd)
      (by simpa [Hit,neg_eq_iff_eq_neg] using hn)
      (by simpa [Hit] using ht)
      (by rw [show -f (5*x) - x = -(f (5*x) + x) by ring,abs_neg]; simpa [sub_neg_eq_add] using nearby)
    simpa [Late, Delay] using hh


-- The cost of extending one radius. This is the weighted AM-GM inequality
-- for one copy of the old budget and three copies of the extension.
theorem quartic (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    256*a*y^3 ≤ 27*(a+y)^4 := by
  have h : 0 ≤ (3*a-y)^2 * (3*a^2+14*a*y+27*y^2) := by positivity
  linarith only [h]

noncomputable def wt (x a : ℝ) := a + x/100

def Valid (f : ℝ → ℝ) (x a : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 3*x ∧ Delay f x a

def Bound (n : ℕ) (f g h : ℝ → ℝ) : Prop :=
  ∀ (x a b c : ℝ), 1 ≤ x → Valid f x a → Valid g x b → Valid h x c →
    (1+(n:ℝ)/20) * wt x a * wt x b * wt x c ≤ 64*x^3

theorem Bound.swap {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h) : Bound n g f h := by
  intro x a b c hx ha hb hc
  linarith only [d x b a c hx hb ha hc]

theorem Bound.rot {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h) : Bound n g h f := by
  intro x a b c hx ha hb hc
  linarith only [d x c a b hx hc ha hb]

theorem Valid.up {f : ℝ → ℝ} {x a y : ℝ} (ha : Valid f x a) (le : x ≤ y) :
    Valid f y a :=
  ⟨ha.1,by linarith [ha.2.1],ha.2.2.mono le⟩

def Goal (n : ℕ) (x a b c : ℝ) : Prop :=
  (1+((n+1:ℕ):ℝ)/20) * wt x a * wt x b * wt x c ≤ 64*x^3

theorem advance {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c y b' K L : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c) (hy : x ≤ y)
    (pay : a+y ≤ K*x) (gain : L * wt x b ≤ wt (101/100*y) b')
    (mode : (K = 2 ∧ L = 1) ∨ (K = 9/4 ∧ L = 3/2))
    (ra : Delay f (101/100*y) (a+y)) (rb : Valid g (101/100*y) b') :
    Goal n x a b c := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have up : x ≤ 101/100*y := by linarith
  have pa := ha.1
  have pb := hb.1
  have pc := hc.1
  have lp : 0 < L := by rcases mode with h'|h' <;> linarith
  have kp : 0 < K := by rcases mode with h'|h' <;> linarith
  have aa : Valid f (101/100*y) (a+y) :=
    ⟨by linarith,by rcases mode with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith,ra⟩
  have next := d _ _ _ _ (hx.trans up) aa rb (hc.up up)
  have qa := quartic (wt x a) y (by unfold wt; positivity) yp.le
  have qa' : (wt x a + y)^3 ≤ ((K+1/100)*x)^3 := by
    apply pow_le_pow_left₀ (by unfold wt; positivity)
    unfold wt
    linarith
  have ub : 256*wt x a*y^3 ≤ 27 * wt (101/100*y) (a+y) * ((K+1/100)*x)^3 := by
    apply qa.trans
    rw [pow_succ' _ 3, ← mul_assoc]
    exact mul_le_mul (by unfold wt; linarith) qa' (by unfold wt; positivity) (by unfold wt; positivity)
  have compare : (21/20)*wt x a*(101/100*y)^3 ≤
      wt (101/100*y) (a+y)*L*x^3 := by
    have pos : 0 ≤ wt (101/100*y) (a+y)*x^3 := by unfold wt; positivity
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [ub,pos]
  have scale : 1+((n+1:ℕ):ℝ)/20 ≤ (1+(n:ℝ)/20)*(21/20) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have cp : wt x c ≤ wt (101/100*y) c := by unfold wt; linarith
  unfold Goal
  apply le_of_mul_le_mul_right _ (show 0 < (101/100*y)^3 by positivity)
  calc
    _ ≤ (1+(n:ℝ)/20)*(21/20) * wt x a * wt x b * wt x c * (101/100*y)^3 := by
      gcongr
      all_goals unfold wt; positivity
    _ = (1+(n:ℝ)/20)*((21/20)*wt x a*(101/100*y)^3) * wt x b * wt x c := by ring
    _ ≤ (1+(n:ℝ)/20)*(wt (101/100*y) (a+y)*L*x^3) * wt x b * wt x c := by
      gcongr
      all_goals unfold wt; positivity
    _ = (1+(n:ℝ)/20)*wt (101/100*y) (a+y)*(L * wt x b)*wt x c*x^3 := by ring
    _ ≤ (1+(n:ℝ)/20)*wt (101/100*y) (a+y)*wt (101/100*y) b'*wt (101/100*y) c*x^3 := by
      have := rb.1
      gcongr
      all_goals unfold wt; positivity
    _ ≤ 64*(101/100*y)^3*x^3 := mul_le_mul_of_nonneg_right next (by positivity)
    _ = _ := by ring


theorem oneStep {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c) (hf : PathOK f)
    (both : Hit f x (5*x) ∧ Hit f (-x) (5*x)) : Goal n x a b c := by
  obtain ⟨y,hy,pay,r⟩ := early hf (by linarith) ha.2.2 both.1 both.2
  exact advance d hx ha hb hc hy pay (L := 1) (b' := b)
    (by unfold wt; linarith) (Or.inl ⟨rfl,rfl⟩) r (hb.up (by linarith))

theorem twoStep {n : ℕ} {f g h : ℝ → ℝ} (d : Bound n f g h)
    {x a b c y z : ℝ} (hx : 1 ≤ x) (ha : Valid f x a)
    (hb : Valid g x b) (hc : Valid h x c)
    (u : Late f x a y) (v : Late g x b z) (le : z ≤ y) :
    Goal n x a b c := by
  have h1 := u.1
  have h2 := v.1
  have h3 := v.2.1
  exact advance d hx ha hb hc h1 u.2.1 (L := 3/2) (b' := 2*x)
    (by unfold wt; linarith) (Or.inr ⟨rfl,rfl⟩) u.2.2.1
    ⟨by linarith,by linarith,v.2.2.2.mono (by linarith)⟩

theorem goalSwap {n : ℕ} {x a b c : ℝ} (w : Goal n x b a c) : Goal n x a b c := by
  unfold Goal at *
  linarith only [w]

theorem goalRot {n : ℕ} {x a b c : ℝ} (w : Goal n x b c a) : Goal n x a b c := by
  unfold Goal at *
  linarith only [w]

def Dual (f : ℝ → ℝ) (x : ℝ) : Prop := Hit f x (5*x) ∧ Hit f (-x) (5*x)

def Across (f g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ z, (z = x ∨ z = -x) ∧ ¬Hit f z (5*x) ∧ ¬Hit g z (5*x) ∧
       Hit f (-z) (5*x) ∧ Hit g (-z) (5*x)

theorem shared {p : Plan} {R : ℝ} (hp : Protocol p) (hg : Guarantees p R)
    (hr : R ≤ 11/2) {x : ℝ} (hx : 1 ≤ x) {i j : Robot} (ij : i ≠ j)
    {k : Robot} {n : ℕ} (d : Bound n (p quiet i) (p quiet j) (p quiet k))
    {a b c : ℝ} (ha : Valid (p quiet i) x a)
    (hb : Valid (p quiet j) x b) (hc : Valid (p quiet k) x c)
    (w : Across (p quiet i) (p quiet j) x) : Goal n x a b c := by
  obtain ⟨z,sign,ni,nj,hi,hj⟩ := w
  have ez : |z| = x := by
    have xp : 0 < x := by linarith
    rcases sign with e|e <;> rw [e] <;> simp [abs_of_pos xp]
  have reach : ∀ {r s : Robot}, r ≠ s → ¬Hit (p quiet r) z (5*x) →
      ¬Hit (p quiet s) z (5*x) → |p quiet r (5*x)-z| ≤ x/2 := by
    intro r s rs nr ns
    simpa only [ez] using deadline hp hg hr (x := z) (by linarith) rs
      (by rwa [ez]) (by rwa [ez])
  have path : ∀ m, PathOK (p quiet m) := fun m => ⟨hp.1 quiet m,hp.2.1 quiet m⟩
  obtain ⟨y,u⟩ := late (path i) (by linarith) ha.2.2 sign ni hi (reach ij ni nj)
  obtain ⟨t,v⟩ := late (path j) (by linarith) hb.2.2 sign nj hj (reach ij.symm nj ni)
  rcases le_total t y with h|h
  · exact twoStep d hx ha hb hc u v h
  · exact goalSwap (twoStep d.swap hx hb ha hc v u h)


-- A robot that has seen neither endpoint must be too far from at least
-- one of them. Both others must already have visited that endpoint.
theorem cover {p : Plan} {R : ℝ} (hp : Protocol p) (hg : Guarantees p R)
    (hr : R ≤ 11/2) {x : ℝ} (hx : 1 ≤ x) {i j k : Robot} (ij : i ≠ j) (ik : i ≠ k) :
    Hit (p quiet i) x (5*x) ∨ Hit (p quiet i) (-x) (5*x) ∨
    (Hit (p quiet j) x (5*x) ∧ Hit (p quiet k) x (5*x)) ∨
    (Hit (p quiet j) (-x) (5*x) ∧ Hit (p quiet k) (-x) (5*x)) := by
  have xp : 0 < x := by linarith
  by_cases pos : 0 ≤ p quiet i (5*x)
  · by_cases hit : Hit (p quiet i) (-x) (5*x)
    · exact Or.inr (Or.inl hit)
    have force : ∀ m, i ≠ m → Hit (p quiet m) (-x) (5*x) := by
      intro m im
      by_contra none
      have eq : |-x| = x := by simp [abs_of_pos xp]
      have h := deadline hp hg hr (x := -x) (by linarith) im (by rwa [eq]) (by rwa [eq])
      rw [eq] at h
      linarith [(abs_le.mp h).2]
    exact Or.inr (Or.inr (Or.inr ⟨force j ij,force k ik⟩))
  · by_cases hit : Hit (p quiet i) x (5*x)
    · exact Or.inl hit
    have force : ∀ m, i ≠ m → Hit (p quiet m) x (5*x) := by
      intro m im
      by_contra none
      have eq := abs_of_pos xp
      have h := deadline hp hg hr (x := x) (by linarith) im (by rwa [eq]) (by rwa [eq])
      rw [eq] at h
      linarith [(abs_le.mp h).1]
    exact Or.inr (Or.inr (Or.inl ⟨force j ij,force k ik⟩))

theorem sameSide {x : ℝ} {f g : ℝ → ℝ} (nf : ¬Dual f x) (ng : ¬Dual g x)
    (h : (Hit f x (5*x) ∧ Hit g x (5*x)) ∨ (Hit f (-x) (5*x) ∧ Hit g (-x) (5*x))) :
    Across f g x := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨-x, Or.inr rfl, fun e => nf ⟨u,e⟩,fun e => ng ⟨v,e⟩,?_⟩
    rw [neg_neg]
    exact ⟨u,v⟩
  · exact ⟨x, Or.inl rfl, fun e => nf ⟨e,u⟩,fun e => ng ⟨e,v⟩,u,v⟩

theorem improve {p : Plan} {R : ℝ} (hp : Protocol p) (hg : Guarantees p R)
    (hr : R ≤ 11/2) {n : ℕ}
    (d : Bound n (p quiet 0) (p quiet 1) (p quiet 2)) :
    Bound (n+1) (p quiet 0) (p quiet 1) (p quiet 2) := by
  intro x a b c hx ha hb hc
  have path : ∀ m, PathOK (p quiet m) := fun m => ⟨hp.1 quiet m,hp.2.1 quiet m⟩
  by_cases u : Dual (p quiet 0) x
  · exact oneStep d hx ha hb hc (path 0) u
  by_cases v : Dual (p quiet 1) x
  · exact goalRot (oneStep d.rot hx hb hc ha (path 1) v)
  by_cases w : Dual (p quiet 2) x
  · exact goalRot (goalRot (oneStep d.rot.rot hx hc ha hb (path 2) w))
  have p0 := cover hp hg hr hx (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have p1 := cover hp hg hr hx (i := 1) (j := 2) (k := 0) (by decide) (by decide)
  have p2 := cover hp hg hr hx (i := 2) (j := 0) (k := 1) (by decide) (by decide)
  by_cases ab : Across (p quiet 0) (p quiet 1) x
  · exact shared hp hg hr hx (by decide) d ha hb hc ab
  by_cases bc : Across (p quiet 1) (p quiet 2) x
  · exact goalRot (shared hp hg hr hx (by decide) d.rot hb hc ha bc)
  have ca : Across (p quiet 2) (p quiet 0) x := by
    apply sameSide w u
    have h1 := mt (sameSide u v) ab
    have h2 := mt (sameSide v w) bc
    grind
  exact goalRot (goalRot (shared hp hg hr hx (by decide) d.rot.rot hc ha hb ca))


theorem initial (f g h : ℝ → ℝ) : Bound 0 f g h := by
  intro x a b c hx ha hb hc
  have pa := ha.1
  have pb := hb.1
  have pc := hc.1
  have xp : 0 < x := by linarith
  unfold wt
  simp only [Nat.cast_zero, zero_div, add_zero, one_mul]
  calc
    _ ≤ (4*x)*(4*x)*(4*x) := by
      gcongr <;> linarith [ha.2.1,hb.2.1,hc.2.1]
    _ = 64*x^3 := by ring

theorem free {f : ℝ → ℝ} (hf : PathOK f) : Valid f 1 0 := by
  refine ⟨le_rfl,by norm_num,fun t ht _ => ?_⟩
  simpa [hf.1] using hf.2 0 t le_rfl ht

end SearchLine

open SearchLine

theorem OMA.solution : type_of% @OMA.S_e_byz_line_search.main := by
  intro p R hp _ hg
  by_contra! hr
  have all : ∀ n : ℕ, Bound n (p quiet 0) (p quiet 1) (p quiet 2) := by
    intro n
    induction n with
    | zero => exact initial _ _ _
    | succ n ih => exact improve hp hg hr.le ih
  have ok : ∀ i, Valid (p quiet i) 1 0 :=
    fun i => free ⟨hp.1 quiet i,hp.2.1 quiet i⟩
  have contradiction := all 2000000000 1 0 0 0 le_rfl (ok 0) (ok 1) (ok 2)
  norm_num [wt] at contradiction


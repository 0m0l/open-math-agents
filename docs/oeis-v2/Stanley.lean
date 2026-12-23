import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Extreme
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace A006848v2
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def feasible (n : ℕ) (a : Mat n) : Prop :=
  (∀ i j, 0 ≤ a i j ∧ a i j = a j i) ∧ (∀ i, ∑ j, a i j ≤ 1)
def extreme (n : ℕ) (a : Mat n) : Prop :=
  feasible n a ∧ ∀ b c : Mat n, feasible n b → feasible n c →
    (∀ i j, 2 * a i j = b i j + c i j) → b = c
def vertices (n : ℕ) := {a : Mat n // extreme n a}
-- Encode the EGF identity after clearing its denominator, coefficient n times n!.
def coeff (v : ℕ → ℤ) (n : ℕ) : Prop :=
  let t (j : ℕ) := (n.descFactorial j : ℤ)
  v (n+1) - 2*t 2*v (n-1) + t 4*v (n-3) =
    2*v n + t 1*v (n-1) - 2*t 2*v (n-2) - 2*t 3*v (n-3) +
    t 4*v (n-4) + t 5*v (n-5)
def counts (v : ℕ → ℤ) : Prop :=
  ∀ n, Finite (vertices n) ∧ v n = (Nat.card (vertices n) : ℤ)
def sourceClaim : Prop := ∃ v, counts v ∧ v 0 = 1 ∧ ∀ n, coeff v n
theorem third (v : ℕ → ℤ) (h0 : v 0 = 1) (h : ∀ n, coeff v n) : v 3 = 18 := by
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [coeff, Nat.descFactorial] at a b c
  omega
-- Explicit remaining bridge obligation. No axiom asserts the count.
theorem obstruction (h3 : Nat.card (vertices 3) = 15) : ¬ sourceClaim := by
  rintro ⟨v,hv,h0,h⟩
  have a := (hv 3).2
  rw [h3] at a
  have b := third v h0 h
  omega
end A006848v2
/- Append to proposals/A006848.lean. See replay.sh. -/
namespace A006848v2.Three

/- x, y, z are the entries opposite rows 0, 1, 2. -/
def m (x y z u v w : ℝ) : Mat 3 :=
  ![![u,z,y], ![z,v,x], ![y,x,w]]

theorem meq {x y z u v w a b c d e f : ℝ} :
    m x y z u v w = m a b c d e f ↔
    x = a ∧ y = b ∧ z = c ∧ u = d ∧ v = e ∧ w = f := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 1) 2, congrFun (congrFun h 0) 2,
      congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 0,
      congrFun (congrFun h 1) 1, congrFun (congrFun h 2) 2⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem form {a : Mat 3} (h : feasible 3 a) :
    ∃ x y z u v w, a = m x y z u v w := by
  refine ⟨a 1 2, a 0 2, a 0 1, a 0 0, a 1 1, a 2 2, ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h.1 _ _).2

def ok (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ y+z ≤ 1 ∧ z+x ≤ 1 ∧ x+y ≤ 1

def rangeOK (u y z : ℝ) := 0 ≤ u ∧ u ≤ 1-y-z

theorem feas {x y z u v w : ℝ} :
    feasible 3 (m x y z u v w) ↔
    ok x y z ∧ rangeOK u y z ∧ rangeOK v z x ∧ rangeOK w x y := by
  constructor
  · intro h
    have hu : 0 ≤ u := (h.1 0 0).1
    have hv : 0 ≤ v := (h.1 1 1).1
    have hw : 0 ≤ w := (h.1 2 2).1
    have hr (i : Fin 3) := h.2 i
    simp only [Fin.sum_univ_three] at hr
    have ha : u+z+y ≤ 1 := hr 0
    have hb : z+v+x ≤ 1 := hr 1
    have hc : y+x+w ≤ 1 := hr 2
    exact ⟨⟨(h.1 1 2).1,(h.1 0 2).1,(h.1 0 1).1,by linarith,by linarith,by linarith⟩,
      ⟨hu, by linarith⟩, ⟨hv, by linarith⟩, ⟨hw, by linarith⟩⟩
  · rintro ⟨⟨hx,hy,hz,_⟩,⟨hu,hu'⟩,⟨hv,hv'⟩,⟨hw,hw'⟩⟩
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> constructor <;> first | rfl | exact hx | exact hy | exact hz | exact hu | exact hv | exact hw
    · intro i
      rw [Fin.sum_univ_three]
      fin_cases i
      · change u+z+y ≤ 1
        linarith
      · change z+v+x ≤ 1
        linarith
      · change y+x+w ≤ 1
        linarith

def rigid (x y z : ℝ) := ok x y z ∧
  ∀ a b c d e f, ok a b c → ok d e f →
    2*x = a+d → 2*y = b+e → 2*z = c+f → a = d ∧ b = e ∧ c = f

def endpoint (u y z : ℝ) := u = 0 ∨ u = 1-y-z

theorem splitRange {u y z b c e f : ℝ}
    (hu : rangeOK u y z) (hc : b+c ≤ 1) (hf : e+f ≤ 1)
    (hy : 2*y = b+e) (hz : 2*z = c+f) :
    ∃ p q, rangeOK p b c ∧ rangeOK q e f ∧ 2*u = p+q := by
  obtain ⟨h,h'⟩ := hu
  by_cases hp : 2*u ≤ 1-b-c
  · exact ⟨2*u,0,⟨by linarith,hp⟩,⟨le_rfl,by linarith⟩,by linarith⟩
  · exact ⟨1-b-c,2*u-(1-b-c),⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩,by linarith⟩

theorem necess {u y z : ℝ} (hu : rangeOK u y z)
    (h : ∀ p q, rangeOK p y z → rangeOK q y z → 2*u = p+q → p = q) :
    endpoint u y z := by
  obtain ⟨hl,hr⟩ := hu
  by_cases hp : 2*u ≤ 1-y-z
  · have := h (2*u) 0 ⟨by linarith,hp⟩ ⟨le_rfl,by linarith⟩ (by linarith)
    left
    linarith
  · have := h (1-y-z) (2*u-(1-y-z)) ⟨by linarith,le_rfl⟩ ⟨by linarith,by linarith⟩ (by linarith)
    right
    linarith

theorem suff {u y z p q b c : ℝ} (hu : endpoint u y z)
    (hy : 2*y = b+b) (hz : 2*z = c+c)
    (hp : rangeOK p b c) (hq : rangeOK q b c) (he : 2*u = p+q) : p = q := by
  obtain ⟨_,_⟩ := hp
  obtain ⟨_,_⟩ := hq
  rcases hu with hu|hu <;> linarith

theorem mid {x y z u v w a b c p r t d e f q s l : ℝ}
    (hx : 2*x = a+d) (hy : 2*y = b+e) (hz : 2*z = c+f)
    (hu : 2*u = p+q) (hv : 2*v = r+s) (hw : 2*w = t+l) :
    ∀ i j, 2 * m x y z u v w i j = m a b c p r t i j + m d e f q s l i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hx | exact hy | exact hz | exact hu | exact hv | exact hw

theorem characterization {x y z u v w : ℝ} :
    extreme 3 (m x y z u v w) ↔
    rigid x y z ∧ endpoint u y z ∧ endpoint v z x ∧ endpoint w x y := by
  constructor
  · intro h
    obtain ⟨hok,hu,hv,hw⟩ := feas.mp h.1
    refine ⟨⟨hok,?_⟩,necess hu ?_,necess hv ?_,necess hw ?_⟩
    · intro a b c d e f ha hd hx hy hz
      obtain ⟨p,q,hp,hq,hpq⟩ := splitRange hu ha.2.2.2.1 hd.2.2.2.1 hy hz
      obtain ⟨r,s,hr,hs,hrs⟩ := splitRange hv ha.2.2.2.2.1 hd.2.2.2.2.1 hz hx
      obtain ⟨t,l,ht,hl,htl⟩ := splitRange hw ha.2.2.2.2.2 hd.2.2.2.2.2 hx hy
      obtain ⟨ha',hb',hc',_⟩ := meq.mp (h.2 _ _
        (feas.mpr ⟨ha,hp,hr,ht⟩) (feas.mpr ⟨hd,hq,hs,hl⟩) (mid hx hy hz hpq hrs htl))
      exact ⟨ha',hb',hc'⟩
    · intro p q hp hq he
      exact (meq.mp (h.2 _ _ (feas.mpr ⟨hok,hp,hv,hw⟩) (feas.mpr ⟨hok,hq,hv,hw⟩)
        (mid (two_mul x) (two_mul y) (two_mul z) he (two_mul v) (two_mul w)))).2.2.2.1
    · intro p q hp hq he
      exact (meq.mp (h.2 _ _ (feas.mpr ⟨hok,hu,hp,hw⟩) (feas.mpr ⟨hok,hu,hq,hw⟩)
        (mid (two_mul x) (two_mul y) (two_mul z) (two_mul u) he (two_mul w)))).2.2.2.2.1
    · intro p q hp hq he
      exact (meq.mp (h.2 _ _ (feas.mpr ⟨hok,hu,hv,hp⟩) (feas.mpr ⟨hok,hu,hv,hq⟩)
        (mid (two_mul x) (two_mul y) (two_mul z) (two_mul u) (two_mul v) he))).2.2.2.2.2
  · rintro ⟨⟨hok,H⟩,hu,hv,hw⟩
    constructor
    · apply feas.mpr
      refine ⟨hok,?_,?_,?_⟩
      · rcases hu with hu | hu <;> constructor <;> linarith [hok.2.2.2.1]
      · rcases hv with hv | hv <;> constructor <;> linarith [hok.2.2.2.2.1]
      · rcases hw with hw | hw <;> constructor <;> linarith [hok.2.2.2.2.2]
    · intro A D hA hD h
      obtain ⟨a,b,c,p,r,t,rfl⟩ := form hA
      obtain ⟨d,e,f,q,s,l,rfl⟩ := form hD
      obtain ⟨ha,hp,hr,ht⟩ := feas.mp hA
      obtain ⟨hd,hq,hs,hl⟩ := feas.mp hD
      have hx : 2*x = a+d := h 1 2
      have hy : 2*y = b+e := h 0 2
      have hz : 2*z = c+f := h 0 1
      obtain ⟨rfl,rfl,rfl⟩ := H _ _ _ _ _ _ ha hd hx hy hz
      exact meq.mpr ⟨rfl,rfl,rfl,suff hu hy hz hp hq (h 0 0),
        suff hv hz hx hr hs (h 1 1),suff hw hx hy ht hl (h 2 2)⟩

theorem rotate {x y z : ℝ} (h : rigid x y z) : rigid y z x := by
  obtain ⟨⟨hx,hy,hz,h1,h2,h3⟩,H⟩ := h
  refine ⟨⟨hy,hz,hx,h2,h3,h1⟩,?_⟩
  rintro a b c d e f ⟨ha,hb,hc,h4,h5,h6⟩ ⟨hd,he,hf,h7,h8,h9⟩ ha' hb' hc'
  obtain ⟨hcf,had,hbe⟩ := H c a b f d e ⟨hc,ha,hb,h6,h4,h5⟩ ⟨hf,hd,he,h9,h7,h8⟩ hc' ha' hb'
  exact ⟨had,hbe,hcf⟩

/- Opposite perturbations change the first coordinate by ±t. -/
theorem move {x y z t u v : ℝ} (h : rigid x y z) (ht : 0 < t)
    (hp : ok (x+t) (y+u) (z+v)) (hm : ok (x-t) (y-u) (z-v)) : False := by
  have := (h.2 _ _ _ _ _ _ hp hm (by linarith) (by linarith) (by linarith)).1
  linarith

theorem single {x : ℝ} (h : rigid x 0 0) : x = 0 ∨ x = 1 := by
  obtain ⟨hx,_,_,_,_,hx'⟩ := h.1
  by_contra! hne
  let t := min x (1-x)
  have ht : 0 < t := lt_min (lt_of_le_of_ne hx hne.1.symm)
    (sub_pos.mpr (lt_of_le_of_ne (by linarith) hne.2))
  have ht1 : t ≤ x := min_le_left _ _
  have ht2 : t ≤ 1-x := min_le_right _ _
  apply move (u := 0) (v := 0) h ht <;> unfold ok <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem double {x y : ℝ} (h : rigid x y 0) : x = 0 ∨ y = 0 := by
  obtain ⟨hx,hy,_,_,_,hxy⟩ := h.1
  by_contra! hne
  let t := min x y
  have ht : 0 < t := lt_min (lt_of_le_of_ne hx hne.1.symm) (lt_of_le_of_ne hy hne.2.symm)
  have ht1 : t ≤ x := min_le_left _ _
  have ht2 : t ≤ y := min_le_right _ _
  apply move (u := -t) (v := 0) h ht <;> unfold ok <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem tight {x y z : ℝ} (h : rigid x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    y+z = 1 := by
  obtain ⟨ax,ay,az,h1,h2,h3⟩ := h.1
  by_contra hne
  let t := min (min x y) (min z ((1-y-z)/2))
  have ht : 0 < t := lt_min
    (lt_min (lt_of_le_of_ne ax hx.symm) (lt_of_le_of_ne ay hy.symm))
    (lt_min (lt_of_le_of_ne az hz.symm) (by linarith [lt_of_le_of_ne h1 hne]))
  have ht1 : t ≤ x := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht2 : t ≤ y := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht3 : t ≤ z := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht4 : t ≤ (1-y-z)/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  apply move (u := -t) (v := -t) h ht <;> unfold ok <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def shape (x y z : ℝ) :=
  (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 0 ∧ z = 0) ∨
  (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z = 1) ∨
  (x = 1/2 ∧ y = 1/2 ∧ z = 1/2)

theorem face {x y : ℝ} (h : rigid x y 0) : shape x y 0 := by
  rcases double h with rfl | rfl
  · rcases single (rotate h) with rfl | rfl <;> simp [shape]
  · rcases single h with rfl | rfl <;> simp [shape]

theorem shapes {x y z : ℝ} (h : rigid x y z) : shape x y z := by
  by_cases hx : x = 0
  · subst x
    have := face (rotate h)
    unfold shape at *
    tauto
  by_cases hy : y = 0
  · subst y
    have := face (rotate (rotate h))
    unfold shape at *
    tauto
  by_cases hz : z = 0
  · subst z
    exact face h
  have a := tight h hx hy hz
  have b := tight (rotate h) hy hz hx
  have c := tight (rotate (rotate h)) hz hx hy
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)))

theorem rigidity {x y z : ℝ} (h : shape x y z) : rigid x y z := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    refine ⟨by norm_num [ok],?_⟩
    rintro a b c d e f ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ ha hb hc
    exact ⟨by linarith,by linarith,by linarith⟩

/- Three independent loop choices, one of three edges with an optional loop,
   or a half triangle. Keep row indices labelled. -/
abbrev Code := (Bool × Bool × Bool) ⊕ Bool ⊕ Bool ⊕ Bool ⊕ Unit

def bit : Bool → ℝ
  | false => 0
  | true => 1

theorem bitEq {a b : Bool} : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> norm_num [bit]

theorem bitChoice (a : Bool) : bit a = 0 ∨ bit a = 1 := by
  cases a <;> simp [bit]

theorem chooseBit {u : ℝ} (h : u = 0 ∨ u = 1) : ∃ a : Bool, bit a = u := by
  rcases h with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

noncomputable def encode : Code → Mat 3
  | .inl (a,b,c) => m 0 0 0 (bit a) (bit b) (bit c)
  | .inr (.inl a) => m 1 0 0 (bit a) 0 0
  | .inr (.inr (.inl b)) => m 0 1 0 0 (bit b) 0
  | .inr (.inr (.inr (.inl c))) => m 0 0 1 0 0 (bit c)
  | .inr (.inr (.inr (.inr _))) => m (1/2) (1/2) (1/2) 0 0 0

theorem inj : Function.Injective encode := by
  simp [Function.Injective,Sum.forall,Prod.forall,encode,meq,bitEq]

theorem valid (i : Code) : extreme 3 (encode i) := by
  rcases i with ⟨a,b,c⟩ | a | b | c | d
  all_goals
    apply characterization.mpr
    refine ⟨rigidity (by norm_num [shape]),?_⟩
    norm_num [endpoint, bitChoice]

noncomputable def toVertex (i : Code) : vertices 3 := ⟨encode i, valid i⟩

theorem onto : Function.Surjective toVertex := by
  rintro ⟨A,hA⟩
  obtain ⟨x,y,z,u,v,w,rfl⟩ := form hA.1
  obtain ⟨h,hu,hv,hw⟩ := characterization.mp hA
  rcases shapes h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals norm_num [endpoint] at hu hv hw
  · obtain ⟨a,rfl⟩ := chooseBit hu
    obtain ⟨b,rfl⟩ := chooseBit hv
    obtain ⟨c,rfl⟩ := chooseBit hw
    exact ⟨.inl (a,b,c),rfl⟩
  · obtain ⟨a,rfl⟩ := chooseBit hu
    subst v w
    exact ⟨.inr (.inl a),rfl⟩
  · obtain ⟨b,rfl⟩ := chooseBit hv
    subst u w
    exact ⟨.inr (.inr (.inl b)),rfl⟩
  · obtain ⟨c,rfl⟩ := chooseBit hw
    subst u v
    exact ⟨.inr (.inr (.inr (.inl c))),rfl⟩
  · subst u v w
    exact ⟨.inr (.inr (.inr (.inr ()))),rfl⟩

noncomputable def enumeration : Code ≃ vertices 3 :=
  Equiv.ofBijective toVertex ⟨fun _ _ h => inj (congrArg Subtype.val h), onto⟩

theorem count : Nat.card (vertices 3) = 15 := by
  rw [← Nat.card_congr enumeration, Nat.card_eq_fintype_card]
  simp [Code]

theorem contradictionForModel : ¬ sourceClaim := obstruction count

#print axioms count
#print axioms contradictionForModel
end A006848v2.Three
/- Relate the midpoint test to Mathlib's geometric definition at every order. -/
namespace A006848v2

theorem colBound {n : ℕ} {a : Mat n} (ha : feasible n a) (j : Fin n) :
    ∑ i, a i j ≤ 1 := by
  calc
    _ = ∑ i, a j i := Finset.sum_congr rfl fun i _ => (ha.1 i j).2
    _ ≤ 1 := ha.2 j

theorem mix {n : ℕ} {b c : Mat n} (hb : feasible n b) (hc : feasible n c)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    feasible n (p • b + q • c) := by
  constructor
  · intro i j
    change 0 ≤ p * b i j + q * c i j ∧ p * b i j + q * c i j = p * b j i + q * c j i
    exact ⟨add_nonneg (mul_nonneg hp (hb.1 i j).1) (mul_nonneg hq (hc.1 i j).1),
      by rw [(hb.1 i j).2,(hc.1 i j).2]⟩
  · intro i
    change ∑ j, (p * b i j + q * c i j) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hb.2 i) hp, mul_le_mul_of_nonneg_left (hc.2 i) hq]

theorem shortSide {n : ℕ} {a b c : Mat n} (ha : extreme n a)
    (hb : feasible n b) (hc : feasible n c) {p q : ℝ} (hp : 0 < p) (hle : p ≤ q)
    (hs : p + q = 1) (he : p • b + q • c = a) : b = c := by
  have hd := mix hb hc (p := 2*p) (q := q-p) (by linarith) (by linarith) (by linarith)
  have he' (i j : Fin n) : p * b i j + q * c i j = a i j := congrFun (congrFun he i) j
  have hs' (i j : Fin n) : (p+q) * c i j = 1 * c i j := congrArg (· * c i j) hs
  have hdc : (2*p) • b + (q-p) • c = c := by
    refine ha.2 _ _ hd hc ?_
    intro i j
    change 2 * a i j = (2*p) * b i j + (q-p) * c i j + c i j
    linarith [he' i j, hs' i j]
  funext i j
  have H : (2*p) * b i j + (q-p) * c i j = c i j := congrFun (congrFun hdc i) j
  apply mul_left_cancel₀ hp.ne'
  linarith [hs' i j]

theorem geometric {n : ℕ} {a : Mat n} :
    extreme n a ↔ a ∈ Set.extremePoints ℝ {b : Mat n | feasible n b} := by
  rw [mem_extremePoints]
  constructor
  · intro ha
    refine ⟨ha.1,?_⟩
    rintro b hb c hc ⟨p,q,hp,hq,hs,he⟩
    have hbc : b = c := by
      rcases le_total p q with h | h
      · exact shortSide ha hb hc hp h hs he
      · exact (shortSide ha hc hb hq h ((add_comm _ _).trans hs) ((add_comm _ _).trans he)).symm
    rw [hbc, ← add_smul, hs, one_smul] at he
    exact ⟨hbc.trans he, he⟩
  · rintro ⟨ha,H⟩
    refine ⟨ha,?_⟩
    intro b c hb hc h
    have hh : a ∈ openSegment ℝ b c := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext i j
      change 1/2 * b i j + 1/2 * c i j = a i j
      linarith [h i j]
    obtain ⟨hb',hc'⟩ := H b hb c hc hh
    exact hb'.trans hc'.symm

theorem geometricCount :
    Nat.card ↥(Set.extremePoints ℝ {b : Mat 3 | feasible 3 b}) = 15 := by
  have h : Set.extremePoints ℝ {b : Mat 3 | feasible 3 b} = {b | extreme 3 b} :=
    Set.ext fun _ => geometric.symm
  rw [h]
  exact Three.count

#print axioms colBound
#print axioms geometric
#print axioms geometricCount
end A006848v2
/- Check the formal differential equation directly over ℚ. No use of the
   integer recurrence, and no global finiteness hypothesis is needed. -/
namespace A006848Power
open PowerSeries
open A006848v2 (vertices Mat)

theorem zeroCount : Nat.card (vertices 0) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  have unique (a b : Mat 0) : a = b := funext fun i => Fin.elim0 i
  have h : A006848v2.extreme 0 (0 : Mat 0) :=
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,fun b c _ _ _ => unique b c⟩
  exact ⟨⟨0,h⟩,fun y => Subtype.ext (unique _ _)⟩

noncomputable def den : PowerSeries ℚ := (X - 1)^2 * (X + 1)^2
noncomputable def num : PowerSeries ℚ := 2 + X + X^4 + X^5 - 2*X^3 - 2*X^2

theorem forced (F : PowerSeries ℚ) (h0 : coeff 0 F = 1)
    (h : ∀ i : ℕ, i ≤ 2 →
      coeff i (den * derivative ℚ F) = coeff i (num * F)) :
    coeff 3 F * 6 = 18 := by
  have hd : den = 1 - 2*X^2 + X^4 := by unfold den; ring
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  simp only [hd, num, two_mul, add_mul, sub_mul, one_mul, map_add, map_sub,
    coeff_X_pow_mul', coeff_derivative] at a b c
  norm_num [coeff_zero_X_mul, coeff_succ_X_mul] at a b c h0
  linarith

theorem incompatibility (F : PowerSeries ℚ)
    (hF : ∀ n : ℕ, coeff n F = (Nat.card (vertices n) : ℚ) / n.factorial) :
    den * derivative ℚ F ≠ num * F := by
  intro h
  have a := hF 0
  have b := hF 3
  norm_num [Nat.factorial, zeroCount, A006848v2.Three.count] at a b
  have c := forced F (by simpa using a) (fun i _ => congrArg (coeff i) h)
  linarith

#print axioms zeroCount
#print axioms forced
#print axioms incompatibility
end A006848Power
/- Exact reading of the second display in Example 2.8, p. 180.
   All formal power series have rational coefficients. -/
namespace Stanley1980
open PowerSeries
noncomputable section
abbrev PS := PowerSeries ℚ
def shift : PS := (1+X)*(1-X)⁻¹ - 1
def root : PS := subst shift (binomialSeries ℚ (1/4 : ℚ))
def denom : PS := 1-X^2
def exponent : PS := X + C (1/2 : ℚ) * (X^2 + X * denom⁻¹)
def second : PS := subst exponent (exp ℚ)
def printed : PS := root * second

theorem shift_zero : constantCoeff shift = 0 := by
  simp [shift, constantCoeff_inv]
theorem exponent_zero : constantCoeff exponent = 0 := by
  simp [exponent]

private theorem sub_one (f g : PS) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 0) : constantCoeff (subst g f) = 1 := by
  have h : constantCoeff (subst g (f - 1)) = 0 :=
    constantCoeff_subst_eq_zero (R := ℚ) (a := g) hg _ (by simp [hf])
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [← coe_substAlgHom hs, map_sub, map_one] at h
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← coe_substAlgHom hs]
  exact h

theorem normalized : coeff 0 printed = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, printed, map_mul, root, second,
      sub_one _ _ (by simp) shift_zero, sub_one _ _ (by simp) exponent_zero, one_mul]

theorem fourth : root^4 * (1-X) = 1 + X := by
  have hb : (binomialSeries ℚ (1/4 : ℚ))^4 = 1 + X := by
    rw [show (4:ℕ) = 2+2 from rfl, pow_add, pow_two,
        ← binomialSeries_add, ← binomialSeries_add]
    norm_num
    simpa using binomialSeries_nat (A := ℚ) (R := ℚ) 1
  have hs : HasSubst shift := HasSubst.of_constantCoeff_zero' shift_zero
  have h : root^4 = 1 + shift := by
    unfold root
    rw [← subst_pow hs, hb, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X hs]
  rw [h, shift, add_sub_cancel, mul_assoc,
    PowerSeries.inv_mul_cancel _ (by simp), mul_one]

theorem two_ne_zero_PS : (2 : PS) ≠ 0 := by
  intro h
  rw [show (2 : PS) = 1+1 by ring] at h
  have := congrArg (constantCoeff (R := ℚ)) h
  rw [map_add, map_one, map_zero] at this
  norm_num at this

theorem root_derivative : 2 * denom * derivative ℚ root = root := by
  have h := congrArg (derivative ℚ) fourth
  rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, derivative_pow,
    map_add, derivative_one, derivative_X] at h
  norm_num [smul_eq_mul] at h
  apply mul_left_cancel₀ two_ne_zero_PS
  unfold denom
  linear_combination root * (1-X) * h + (root - 4*(1-X)*derivative ℚ root)*fourth

theorem exponent_derivative :
    2 * denom^2 * derivative ℚ exponent = 2*(1+X)*denom^2 + 1 + X^2 := by
  have hd : derivative ℚ denom = - (2*X) := by
    unfold denom
    norm_num [map_sub, derivative_pow, derivative_one]
  have hi : denom⁻¹ * denom = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [denom])
  have hv := (derivative ℚ).leibniz_of_mul_eq_one hi
  rw [hd, smul_eq_mul] at hv
  have hhalf : (2:PS) * C (1/2 : ℚ) = 1 := by
    rw [two_mul, ← map_add]
    norm_num
  rw [exponent, map_add, derivative_X, Derivation.leibniz, derivative_C, map_add,
    derivative_pow, Derivation.leibniz, derivative_X, hv, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  norm_num
  have h : denom = 1 - X^2 := rfl
  linear_combination
    (2*X + denom⁻¹ + 2*X^2*(denom⁻¹)^2)*denom^2 * hhalf +
    (denom + 2*X^2*(denom*denom⁻¹+1))*hi + h

theorem second_derivative : derivative ℚ second = second * derivative ℚ exponent := by
  have h : HasSubst exponent := HasSubst.of_constantCoeff_zero' exponent_zero
  rw [second, derivative_subst h, derivative_exp]
end
end Stanley1980
/- Connect the displayed series to order three of the stated polytope.
   No hypothesis about the EGF, recurrence, or any OEIS value. -/
namespace Stanley1980
open PowerSeries A006848Power
open A006848v2 (Mat feasible geometricCount)

theorem printed_equation : den * derivative ℚ printed = num * printed := by
  have hr := root_derivative
  have hb := exponent_derivative
  rw [printed, Derivation.leibniz, smul_eq_mul, smul_eq_mul, second_derivative]
  apply mul_left_cancel₀ two_ne_zero_PS
  unfold denom at hr hb
  unfold den num
  linear_combination (1-X^2)*second*hr + root*second*hb

theorem orderThree : coeff 3 printed * 6 = 18 :=
  forced printed normalized (fun i _ => congrArg (coeff i) printed_equation)

theorem conflict :
    coeff 3 printed ≠
    (Nat.card ↥(Set.extremePoints ℝ {b : Mat 3 | feasible 3 b}) : ℚ) / (3 : ℕ).factorial := by
  rw [geometricCount]
  have h := orderThree
  norm_num [Nat.factorial]
  linarith

theorem not_vertex_egf :
    ¬ (∀ n : ℕ, coeff n printed =
      (Nat.card ↥(Set.extremePoints ℝ {b : Mat n | feasible n b}) : ℚ) / n.factorial) :=
  fun h => conflict (h 3)

#print axioms normalized
#print axioms fourth
#print axioms printed_equation
#print axioms orderThree
#print axioms conflict
#print axioms not_vertex_egf
end Stanley1980
/- Positive control. Change x/(2(1-x²)) to x/2 only.
   Agreement at order three does not establish an all-order identity. -/
namespace Stanley1980
open PowerSeries
open A006848v2 (Mat feasible geometricCount)
noncomputable section
def alternateExponent : PS := X + C (1/2 : ℚ) * (X^2 + X)
def alternate : PS := root * subst alternateExponent (exp ℚ)

theorem alternate_equation :
    (1-X^2) * derivative ℚ alternate = (2 + X - C (3/2 : ℚ)*X^2 - X^3) * alternate := by
  have haz : constantCoeff alternateExponent = 0 := by simp [alternateExponent]
  have hs : HasSubst alternateExponent := HasSubst.of_constantCoeff_zero' haz
  have ha : 2 * derivative ℚ alternateExponent = 3 + 2*X := by
    have hhalf : (2:PS) * C (1/2 : ℚ) = 1 := by
      rw [two_mul, ← map_add]
      norm_num
    rw [alternateExponent, map_add, derivative_X, Derivation.leibniz, derivative_C, map_add,
        derivative_pow, derivative_X, smul_eq_mul, smul_eq_mul]
    norm_num
    linear_combination (2*X+1)*hhalf
  have hthree : (2:PS) * C (3/2 : ℚ) = 3 := by
    rw [two_mul, ← map_add]
    norm_num
    exact map_ofNat C 3
  have hr := root_derivative
  unfold denom at hr
  rw [alternate, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst hs, derivative_exp]
  apply mul_left_cancel₀ two_ne_zero_PS
  linear_combination (subst alternateExponent (exp ℚ) : PS)*hr +
    root*(subst alternateExponent (exp ℚ) : PS)*(1-X^2)*ha +
    X^2*root*(subst alternateExponent (exp ℚ) : PS)*hthree

theorem alternate_agrees_three :
    coeff 3 alternate =
    (Nat.card ↥(Set.extremePoints ℝ {b : Mat 3 | feasible 3 b}) : ℚ) / (3 : ℕ).factorial := by
  have h : coeff 0 alternate = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, alternate, map_mul, root,
        sub_one _ _ (by simp) shift_zero, sub_one _ _ (by simp) (by simp [alternateExponent]), one_mul]
  have a := congrArg (coeff 0) alternate_equation
  have b := congrArg (coeff 1) alternate_equation
  have c := congrArg (coeff 2) alternate_equation
  simp only [two_mul, add_mul, sub_mul, one_mul, map_add, map_sub,
    mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul', coeff_derivative] at a b c
  norm_num [coeff_zero_X_mul, coeff_succ_X_mul] at a b c h
  rw [geometricCount]
  norm_num [Nat.factorial]
  linarith

#print axioms alternate_agrees_three
end
end Stanley1980
/- Stanley (1980), p.180, and EC2, Ex. 5.25(a). Arbitrary common row and column
   labels. The maps preserve entries, all convex combinations and extremality. -/
namespace StanleyLabels
open A006848v2
variable {ι : Type} [Fintype ι] {n : ℕ}

def rows (ι : Type) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {A | A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1}

def lines (ι : Type) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {A | A ∈ rows ι ∧ ∀ j, ∑ i, A i j ≤ 1}

theorem same_set : lines ι = rows ι := by
  ext A
  refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
  calc
    _ = ∑ i, A j i := Finset.sum_congr rfl fun i _ => h.1.apply j i
    _ ≤ 1 := h.2.2 j

def index (e : Fin n ≃ ι) : Matrix ι ι ℝ ≃ Mat n where
  toFun A i j := A (e i) (e j)
  invFun a := Matrix.of fun i j => a (e.symm i) (e.symm j)
  left_inv A := Matrix.ext fun i j => by simp
  right_inv a := funext fun i => funext fun j => by simp

theorem member (e : Fin n ≃ ι) (A : Matrix ι ι ℝ) :
    A ∈ rows ι ↔ feasible n (index e A) := by
  constructor
  · rintro ⟨hs,hn,hr⟩
    refine ⟨fun i j => ⟨hn _ _, hs.apply _ _⟩, fun i => ?_⟩
    exact (e.sum_comp (A (e i))).trans_le (hr _)
  · rintro ⟨h,hr⟩
    refine ⟨Matrix.IsSymm.ext ?_, ?_, ?_⟩
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      exact (h j i).2
    · intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      exact (h i j).1
    · intro i
      obtain ⟨i,rfl⟩ := e.surjective i
      exact (e.sum_comp (A (e i))).symm.trans_le (hr i)

theorem vertex (e : Fin n ≃ ι) (A : Matrix ι ι ℝ) :
    A ∈ Set.extremePoints ℝ (rows ι) ↔ extreme n (index e A) := by
  rw [geometric, mem_extremePoints, mem_extremePoints]
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨(member e _).mp ha, ?_⟩
    rintro B hb C hc ⟨p,q,hp,hq,hs,he⟩
    obtain ⟨B,rfl⟩ := (index e).surjective B
    obtain ⟨C,rfl⟩ := (index e).surjective C
    obtain ⟨H,K⟩ := h B ((member e B).mpr hb) C ((member e C).mpr hc)
      ⟨p,q,hp,hq,hs,(index e).injective he⟩
    exact ⟨congrArg (index e) H, congrArg (index e) K⟩
  · rintro ⟨ha,h⟩
    refine ⟨(member e _).mpr ha, ?_⟩
    rintro B hb C hc ⟨p,q,hp,hq,hs,he⟩
    obtain ⟨H,K⟩ := h _ ((member e B).mp hb) _ ((member e C).mp hc)
      ⟨p,q,hp,hq,hs,congrArg (index e) he⟩
    exact ⟨(index e).injective H, (index e).injective K⟩

def correspondence (e : Fin n ≃ ι) :
    ↥(Set.extremePoints ℝ (rows ι)) ≃ vertices n :=
  (index e).subtypeEquiv (vertex e)

theorem size (e : Fin n ≃ ι) :
    Nat.card ↥(Set.extremePoints ℝ (lines ι)) = Nat.card (vertices n) := by
  rw [same_set]
  exact Nat.card_congr (correspondence e)
end StanleyLabels
/- EC2 Exercise 5.24(b), equation (5.98), times the additional factor
   in 5.25(b). The factorization holds at every order. The vertex comparison
   below is at order three. -/
namespace Stanley1980
open PowerSeries StanleyLabels A006848v2
noncomputable section
def stochasticExponent : PS := C (1/2 : ℚ) * (X^2 + X)
def equation598 : PS := root * subst stochasticExponent (exp ℚ)
def ec2 : PS := exp ℚ * equation598

theorem factor : ec2 = alternate := by
  let z : PS := subst stochasticExponent (exp ℚ)
  let y : PS := subst alternateExponent (exp ℚ)
  let q := y * z⁻¹
  have hs : constantCoeff stochasticExponent = 0 := by simp [stochasticExponent]
  have ha : constantCoeff alternateExponent = 0 := by simp [alternateExponent]
  have hz : constantCoeff z = 1 := sub_one _ _ (by simp) hs
  have hy : constantCoeff y = 1 := sub_one _ _ (by simp) ha
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hq : q * z = y := by
    rw [show q = y * z⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hz]), mul_one]
  have hz' : derivative ℚ z = z * derivative ℚ stochasticExponent := by
    have H : HasSubst stochasticExponent := HasSubst.of_constantCoeff_zero' hs
    rw [show z = subst stochasticExponent (exp ℚ) from rfl, derivative_subst H, derivative_exp]
  have hy' : derivative ℚ y = y * (1 + derivative ℚ stochasticExponent) := by
    have H : HasSubst alternateExponent := HasSubst.of_constantCoeff_zero' ha
    rw [show y = subst alternateExponent (exp ℚ) from rfl, derivative_subst H, derivative_exp]
    change _ * derivative ℚ (X + stochasticExponent) = _
    rw [map_add, derivative_X]
  have hq' : derivative ℚ q = q := by
    have h := congrArg (derivative ℚ) hq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz', hy', ← hq] at h
    apply mul_right_cancel₀ hn
    linear_combination h
  have he := exp_unique_of_derivative_eq_self hq' (by simp [q,constantCoeff_inv,hy,hz])
  change exp ℚ * (root * z) = root * y
  rw [← he, ← hq]
  ring

variable {ι : Type} [Fintype ι]

theorem labelled_three (h : Fintype.card ι = 3) :
    Nat.card ↥(Set.extremePoints ℝ (rows ι)) = 15 := by
  rw [← same_set, size (Fintype.equivFinOfCardEq h).symm, Three.count]

theorem literal_conflict (h : Fintype.card ι = 3) :
    coeff 3 printed ≠ (Nat.card ↥(Set.extremePoints ℝ (rows ι)) : ℚ) / (3 : ℕ).factorial := by
  rw [labelled_three h]
  simpa only [geometricCount] using conflict

theorem ec2_check (h : Fintype.card ι = 3) :
    coeff 3 ec2 = (Nat.card ↥(Set.extremePoints ℝ (lines ι)) : ℚ) / (3 : ℕ).factorial := by
  rw [same_set, labelled_three h, factor]
  simpa only [geometricCount] using alternate_agrees_three

/- The odd path on three labels is feasible and is never a vertex.
   Relabelling supplies all three choices of its center. -/
open A006848v2.Three
theorem path (e : Fin 3 ≃ ι) :
    let A := (index e).symm (m (1/2) (1/2) 0 0 0 0)
    A ∈ rows ι ∧ A ∉ Set.extremePoints ℝ (rows ι) := by
  dsimp only
  rw [member e, vertex e, Equiv.apply_symm_apply]
  constructor
  · norm_num [feas, ok, rangeOK]
  · intro h
    have H := double (characterization.mp h).1
    norm_num at H

#print axioms StanleyLabels.same_set
#print axioms StanleyLabels.vertex
#print axioms StanleyLabels.correspondence
#print axioms StanleyLabels.size
#print axioms factor
#print axioms labelled_three
#print axioms literal_conflict
#print axioms ec2_check
#print axioms path
end
end Stanley1980
/- A common label set with a chosen active subset. Inactive rows are zero.
   On this face positive mixtures cannot hide either a zero or a saturated row. -/
namespace Active
open StanleyLabels
variable {ι : Type} [Fintype ι]
def face (s : ι → Bool) : Set (Matrix ι ι ℝ) :=
  {A | A ∈ rows ι ∧ ∀ i, ∑ j, A i j = if s i then (1:ℝ) else 0}

theorem inactive {s : ι → Bool} {A : Matrix ι ι ℝ} (ha : A ∈ face s)
    {i : ι} (hi : s i = false) (j : ι) : A i j = 0 ∧ A j i = 0 := by
  have up : A i j ≤ ∑ k, A i k :=
    Finset.single_le_sum (f := fun k => A i k) (fun k _ => ha.1.2.1 i k) (Finset.mem_univ j)
  rw [ha.2 i, hi, if_neg (by decide : ¬ false = true)] at up
  have hz := le_antisymm up (ha.1.2.1 i j)
  exact ⟨hz, (ha.1.1.apply i j).trans hz⟩

theorem unique {s t : ι → Bool} {A : Matrix ι ι ℝ}
    (hs : A ∈ face s) (ht : A ∈ face t) : s = t := by
  funext i
  have eq := (hs.2 i).symm.trans (ht.2 i)
  cases a : s i <;> cases b : t i <;> simp_all

theorem ends {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ux : x ≤ 1) (uy : y ≤ 1)
    (b : Bool) (eq : p*x+q*y = if b then 1 else 0) :
    x = (if b then 1 else 0) ∧ y = (if b then 1 else 0) := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at eq ⊢
  · constructor
    · exact (mul_eq_zero.mp (show p*x=0 by linarith [mul_nonneg hp.le hx, mul_nonneg hq.le hy])).resolve_left hp.ne'
    · exact (mul_eq_zero.mp (show q*y=0 by linarith [mul_nonneg hp.le hx, mul_nonneg hq.le hy])).resolve_left hq.ne'
  · have u := mul_le_mul_of_nonneg_left ux hp.le
    have v := mul_le_mul_of_nonneg_left uy hq.le
    exact ⟨mul_left_cancel₀ hp.ne' (by linarith),mul_left_cancel₀ hq.ne' (by linarith)⟩

theorem extreme_iff {s : ι → Bool} {A : Matrix ι ι ℝ} (ha : A ∈ face s) :
    A ∈ Set.extremePoints ℝ (rows ι) ↔ A ∈ Set.extremePoints ℝ (face s) := by
  rw [mem_extremePoints, mem_extremePoints]
  constructor
  · intro h
    exact ⟨ha,fun _ hb _ hc => h.2 _ hb.1 _ hc.1⟩
  · intro h
    refine ⟨ha.1, ?_⟩
    rintro B hb C hc ⟨p,q,hp,hq,hs,he⟩
    have both (i : ι) := ends hp hq hs
      (Finset.sum_nonneg (s := Finset.univ) (f := fun j => B i j) (fun j _ => hb.2.1 i j))
      (Finset.sum_nonneg (s := Finset.univ) (f := fun j => C i j) (fun j _ => hc.2.1 i j))
      (hb.2.2 i) (hc.2.2 i) (s i) (by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← ha.2 i]
        exact Finset.sum_congr rfl fun j _ => congrArg (fun M : Matrix ι ι ℝ => M i j) he
        )
    exact h.2 B ⟨hb,fun i => (both i).1⟩ C ⟨hc,fun i => (both i).2⟩ ⟨p,q,hp,hq,hs,he⟩
#print axioms inactive
#print axioms unique
#print axioms extreme_iff
end Active

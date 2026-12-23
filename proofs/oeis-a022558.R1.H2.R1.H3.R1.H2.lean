import OMAReductions.R_oeis_a022558_R1_H2_R1_H3_R1
import Mathlib

/-! # The marked-tail identity for OEIS A022558

Credit to @grigiq for the exact reduction and its prefix refinement.
Count avoiding permutations equipped with a largest and b smallest distinguished
letters. Splitting at the maximum gives an operator on rows R(a,·) that commutes
with shifts. Reverse-complement symmetry and degree induction force
R(a,b+1)=R(a+1,b). Thus the rows on the axis are geometric as power series.
The minimum is either before all caps, after all of them, or between two.
The last case forces the word to end in its maximum. Partitioning by this
endpoint gives a uniform identity for tails with a distinguished minimum.
An explicit template bijection then transfers the identity to the requested E.
-/

namespace MarkedTails
open PowerSeries Finset
abbrev PS := PowerSeries ℤ

/-- The split at the maximum, truncated modulo X^n. -/
def Step (J : ℕ → PS) (R : ℕ → ℕ → PS) : Prop :=
  ∀ a b n : ℕ, X^n ∣ R (a+1) b - R a b - ∑ d ∈ range n, R a (b+d) * J d

variable {J : ℕ → PS} {R S : ℕ → ℕ → PS}

lemma Step.sub (h : Step J R) (k : Step J S) :
    Step J (fun a b => R a b - S a b) := by
  intro a b n
  have H := dvd_sub (h a b n) (k a b n)
  simp only [sub_mul, sum_sub_distrib]
  convert H using 1
  ring

lemma Step.mul (h : Step J R) (t : PS) :
    Step J (fun a b => t * R a b) := by
  intro a b n
  have H := dvd_mul_of_dvd_right (h a b n) t
  simpa only [mul_sub, mul_sum, mul_assoc] using H

lemma Step.up (h : Step J R) :
    Step J (fun a b => R (a+1) b) := fun a b n => h (a+1) b n

lemma Step.right (h : Step J R) :
    Step J (fun a b => R a (b+1)) := by
  intro a b n
  simpa only [Nat.add_right_comm b 1] using h a (b+1) n

lemma Step.gain (h : Step J R) (o : ∀ i, X ∣ J i)
    (n : ℕ) (hn : ∀ a b, X^n ∣ R a b) (a b : ℕ) :
    X^(n+1) ∣ R a b - R 0 b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hs : X^(n+1) ∣ ∑ d ∈ range (n+1), R a (b+d) * J d := by
      rw [pow_succ]
      exact Finset.dvd_sum fun i _ => mul_dvd_mul (hn _ _) (o _)
    have h' := dvd_add (h a b (n+1)) hs
    rw [sub_add_cancel] at h'
    simpa only [sub_add_sub_cancel] using dvd_add h' ih

lemma Step.vanish (h : Step J R) (o : ∀ i, X ∣ J i)
    (base : ∀ b, R 0 b = 0) (a b : ℕ) : R a b = 0 := by
  have P (n : ℕ) : ∀ i j, X^n ∣ R i j := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i j
      simpa only [base,sub_zero] using h.gain o n ih i j
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (P (n+1) a b) n (by omega)

lemma Step.slide (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (a b : ℕ) : R (a+1) b = R a (b+1) := by
  let U := fun i j => R (i+1) j - R i (j+1)
  have hu : Step J U := h.up.sub h.right
  have P (n : ℕ) : ∀ i j, X^n ∣ U i j := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i j
      have h1 := hu.gain o n ih i j
      have h2 := hu.gain o n ih j 0
      have h3 : U 0 0 = 0 := sub_eq_zero.mpr (sym 1 0)
      have h4 : U j 0 = - U 0 j := by
        unfold U
        rw [sym (j+1) 0,sym j (0+1),neg_sub]
      rw [h3,sub_zero,h4,dvd_neg] at h2
      simpa only [sub_add_cancel] using dvd_add h1 h2
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (P (n+1) a b) n (by omega)

lemma Step.geometric (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (a : ℕ) :
    R 0 0 * R (a+1) 0 = R 1 0 * R a 0 := by
  have e (b : ℕ) : R 0 0 * R 1 b - R 1 0 * R 0 b = 0 := by
    have t := (h.up.mul (R 0 0)).sub (h.mul (R 1 0))
    have shift (n b : ℕ) (ht : ∀ j k, X^n ∣ R 0 0 * R (j+1) k - R 1 0 * R j k) :
        X^(n+1) ∣ R 0 0 * R 1 b - R 1 0 * R 0 b := by
      have hh := t.gain o n ht b 0
      have he : R 1 b = R (b+1) 0 := by
        rw [sym 1 b, ← h.slide o sym b 0]
      rw [he,sym 0 b]
      simpa only [Nat.zero_add,sub_eq_zero.mpr (mul_comm (R 0 0) (R 1 0)),sub_zero] using hh
    have P (n : ℕ) : ∀ j k, X^n ∣ R 0 0 * R (j+1) k - R 1 0 * R j k := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro j k
        simpa only [sub_add_cancel] using dvd_add (t.gain o n ih j k) (shift n k ih)
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    exact X_pow_dvd_iff.mp (P (n+1) 0 b) n (by omega)
  exact sub_eq_zero.mp (((h.up.mul (R 0 0)).sub (h.mul (R 1 0))).vanish o e a 0)

/-- D(a) uses a+1 caps. Initial-minimum deletion subtracts one shift. -/
def MinSplit (J : ℕ → PS) (R : ℕ → ℕ → PS) (D : ℕ → PS) : Prop :=
  ∀ a n : ℕ, X^n ∣ D a - ((∑ d ∈ range n, R a d * J d) -
    X * ∑ d ∈ range n, R a (d+1) * J d)

variable {D : ℕ → PS}

lemma MinSplit.diff (g : MinSplit J R D) (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (a : ℕ) :
    D a = R (a+1) 0 - R a 0 - X * (R (a+2) 0 - R (a+1) 0) := by
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  refine (X_pow_dvd_iff (n := n+1)).mp ?_ n (by omega)
  have e := dvd_sub (g a (n+1))
    (dvd_sub (h a 0 (n+1)) (dvd_mul_of_dvd_right (h (a+1) 0 (n+1)) X))
  simp only [Nat.zero_add,h.slide o sym a] at e
  convert e using 1
  simp only [h.slide o sym a]
  ring

lemma MinSplit.scaled (g : MinSplit J R D) (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (hF : R 0 0 = 1 + X * R 1 0) (a : ℕ) :
    R 0 0 * D a = R (a+1) 0 - R a 0 := by
  rw [g.diff h o sym a]
  have he := h.geometric o sym a
  have hu := h.geometric o sym (a+1)
  have st : R 0 0 * (R (a+2) 0 - R (a+1) 0) =
      R 1 0 * (R (a+1) 0 - R a 0) := by rw [mul_sub,hu,he,mul_sub]
  rw [mul_sub,mul_left_comm (R 0 0) X,st]
  rw [hF]
  ring

lemma MinSplit.telescope (g : MinSplit J R D) (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (hF : R 0 0 = 1 + X * R 1 0) (a : ℕ) :
    R 1 0 * (1 + ∑ d ∈ range a, D d) = R (a+1) 0 := by
  have st : R 0 0 * (1 + ∑ d ∈ range a, D d) = R a 0 := by
    rw [mul_add,mul_one,mul_sum]
    simp_rw [g.scaled h o sym hF]
    rw [Finset.sum_range_sub (fun j => R j 0)]
    ring
  have hn : R 0 0 ≠ 0 := by
    intro e
    have he := congrArg (coeff 0) (hF.symm.trans e)
    simp at he
  apply mul_left_cancel₀ hn
  rw [mul_left_comm,st,h.geometric o sym]

lemma MinSplit.tail (g : MinSplit J R D) (h : Step J R) (o : ∀ i, X ∣ J i)
    (sym : ∀ a b, R a b = R b a) (hF : R 0 0 = 1 + X * R 1 0)
    (K : PS) (hK : X*K = R 1 0-1) (a : ℕ) (B : PS)
    (hb : X*(B+2*R (a+1) 0) = R (a+1) 0 - (1 + ∑ d ∈ range a, D d)) :
    R 1 0 * B = (K-2*R 1 0) * R (a+1) 0 := by
  have he := congrArg (fun z => R 1 0 * z) hb
  rw [mul_sub, g.telescope h o sym hF a] at he
  apply X_mul_cancel
  linear_combination he - R (a+1) 0 * hK

lemma noCaps (F H K B : PS) (hF : F = 1+X*H) (hK : X*K = H-1)
    (hb : X*(B+2*(F-1)) = F-1-X) : H * B = (K-2*H) * (F-1) := by
  apply X_mul_cancel
  rw [hF] at hb ⊢
  linear_combination H * hb - (X*H) * hK

lemma transfer {H K T U : PS} (n : ℕ)
    {ι : Type} (s : Finset ι) (w a b : ι → PS)
    (h : ∀ i ∈ s, H * b i = (K-2*H) * a i)
    (hT : X^(n+1) ∣ T - ∑ i ∈ s, w i * a i)
    (hU : X^(n+1) ∣ U - ∑ i ∈ s, w i * b i) :
    coeff n (H * U) = coeff n ((K-2*H) * T) := by
  have e := dvd_sub (dvd_mul_of_dvd_right hU H) (dvd_mul_of_dvd_right hT (K-2*H))
  have eq : H * (∑ i ∈ s, w i * b i) = (K-2*H) * (∑ i ∈ s, w i * a i) := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun i hi => by rw [mul_left_comm,h i hi,mul_left_comm]
  rw [mul_sub,mul_sub,eq,sub_sub_sub_cancel_right] at e
  have he := X_pow_dvd_iff.mp e n (by omega)
  rwa [map_sub,sub_eq_zero] at he

lemma convolve (H K T U : PS) (m : ℕ) (hT : coeff 0 T = 0) (hU : coeff 0 U = 0)
    (e : coeff m (H * U) = coeff m ((K-2*H) * T)) :
    ∑ j ∈ range m, coeff j H * coeff (m-j) U =
    ∑ j ∈ range m, (coeff j K - 2 * coeff j H) * coeff (m-j) T := by
  rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,sum_range_succ] at e
  simpa only [Nat.sub_self,hT,hU,mul_zero,add_zero,map_sub,two_mul,map_add] using e

end MarkedTails

namespace MarkedTails

/-- The order assertions apply to induced subwords without standardizing. -/
structure Clean (S : ℕ → Prop) (f : ℕ → ℕ) : Prop where
  four : ∀ {i j k l}, S i → S j → S k → S l → i < j → j < k → k < l →
    f j < f i → f i < f l → f l < f k → False
  six : ∀ {i j k l u v}, S i → S j → S k → S l → S u → S v →
    i < j → j < k → k < l → l < u → u < v →
    f j < f l → f l < f v → f v < f i → f i < f k → f k < f u → False

structure Borders (S : ℕ → Prop) (f : ℕ → ℕ) (c b : ℕ) : Prop extends Clean S f where
  high : ∀ {i j}, S i → S j → i < j → c ≤ f i → c ≤ f j → f i < f j
  low : ∀ {i j}, S i → S j → i < j → f i < b → f j < b → f i < f j
  order : ∀ {i j}, S i → S j → i < j → c ≤ f i → f j < b → False
  upper : ∀ {i j k l}, S i → S j → S k → S l → i < j → j < k → k < l →
    c ≤ f i → c ≤ f k → f j < f l → f l < c → False
  lower : ∀ {i j k l}, S i → S j → S k → S l → i < j → j < k → k < l →
    b ≤ f i → f i < f k → f j < b → f l < b → False

variable {S : ℕ → Prop} {f : ℕ → ℕ} {c b x y : ℕ}

lemma Clean.restrict {U : ℕ → Prop} (h : Clean S f) (e : ∀ i, U i → S i) :
    Clean U f :=
  ⟨fun a b c d => h.four (e _ a) (e _ b) (e _ c) (e _ d),
    fun a b c d g k => h.six (e _ a) (e _ b) (e _ c) (e _ d) (e _ g) (e _ k)⟩

structure Pivot (S : ℕ → Prop) (f : ℕ → ℕ) (c b x y : ℕ) : Prop where
  mid : S x
  sel : S y
  after : x < y
  top : ∀ i, S i → i ≠ x → f i < f x
  cap : c ≤ f x
  short : f y < c
  floor : b ≤ f y
  suffix : ∀ i, S i → x < i → b ≤ f i ∧ f i ≤ f y
  inj : Function.Injective f

def before (S : ℕ → Prop) (x : ℕ) (i : ℕ) := S i ∧ i < x

def small (S : ℕ → Prop) (f : ℕ → ℕ) (b x y i : ℕ) :=
  S i ∧ (x < i ∨ (i < x ∧ b ≤ f i ∧ f i < f y))

lemma Pivot.left (e : Pivot S f c b x y) (h : Borders S f c b) :
    Borders (before S x) f c (f y) := by
  refine ⟨h.toClean.restrict (fun _ hi => hi.1),?_,?_,?_,?_,?_⟩
  · exact fun hi hj => h.high hi.1 hj.1
  · intro i j hi hj hij si sj
    by_contra! hh
    have hd : f j < f i := lt_of_le_of_ne hh (fun he => (ne_of_lt hij) (e.inj he.symm))
    exact h.four hi.1 hj.1 e.mid e.sel hij hj.2 e.after hd si (e.short.trans_le e.cap)
  · intro i j hi hj hij ci sj
    exact h.upper hi.1 hj.1 e.mid e.sel hij hj.2 e.after ci e.cap sj e.short
  · exact fun hi hj hk hl => h.upper hi.1 hj.1 hk.1 hl.1
  · intro i j k l hi hj hk hl hij hjk hkl li hik sj sl
    have dj : f j < f l := by
      by_contra! hh
      have hd : f l < f j := lt_of_le_of_ne hh (fun he => (ne_of_lt (hjk.trans hkl)) (e.inj he.symm))
      exact h.four hj.1 hl.1 e.mid e.sel (hjk.trans hkl) hl.2 e.after hd sj (e.short.trans_le e.cap)
    have yi : f y < f i := lt_of_le_of_ne li (fun he =>
      (ne_of_lt (hi.2.trans e.after)) (e.inj he.symm))
    exact h.six hi.1 hj.1 hk.1 hl.1 e.mid e.sel hij hjk hkl hl.2 e.after
      dj sl yi hik (e.top _ hk.1 hk.2.ne)

lemma Pivot.join (e : Pivot S f c b x y)
    (p : Borders (before S x) f c (f y)) (q : Clean (small S f b x y) f) :
    Clean S f := by
  have ascent {i j} (hi : S i) (hj : S j) (ij : i < j) (jx : j < x)
      (li : f i < f y) (lj : f j < f y) : f i < f j :=
    p.low ⟨hi,ij.trans jx⟩ ⟨hj,jx⟩ ij li lj
  have sub {i} (hi : S i) (lt : x < i) : small S f b x y i := ⟨hi,.inl lt⟩
  have lone {i j} (hi : S i) (hj : S j) (ij : i < j) (xj : x < j)
      (lo : f j < f i) (le : f i < f y) : small S f b x y i := by
    rcases lt_trichotomy i x with h|h|h
    · exact ⟨hi,.inr ⟨h,(e.suffix _ hj xj).1.trans lo.le,le⟩⟩
    · subst i
      have := e.top _ e.sel e.after.ne'
      omega
    exact sub hi h
  constructor
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    have xl : x < l := by
      rcases lt_trichotomy l x with h|h|h
      · exact (p.four ⟨hi,ij.trans (jk.trans (kl.trans h))⟩ ⟨hj,jk.trans (kl.trans h)⟩
          ⟨hk,kl.trans h⟩ ⟨hl,h⟩ ij jk kl ji il lk).elim
      · subst l;exact (lt_asymm lk (e.top k hk kl.ne)).elim
      exact h
    have sy := (e.suffix l hl xl).2
    have xj : x < j := by
      rcases lt_trichotomy j x with h|h|h
      · exact (lt_asymm ji (ascent hi hj ij h (by omega) (by omega))).elim
      · subst j;exact (lt_asymm ji (e.top _ hi ij.ne)).elim
      exact h
    exact q.four (lone hi hj ij xj ji (by omega)) (sub hj xj) (sub hk (xj.trans jk))
      (sub hl xl) ij jk kl ji il lk
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    have xv : x < v := by
      rcases lt_trichotomy v x with h|h|h
      · exact (p.six ⟨hi,by omega⟩ ⟨hj,by omega⟩ ⟨hk,by omega⟩ ⟨hl,by omega⟩
          ⟨hu,by omega⟩ ⟨hv,h⟩ ij jk kl lu uv jl lv vi ik ku).elim
      · subst v;exact (lt_asymm vi (e.top i hi (by omega))).elim
      exact h
    have sy := (e.suffix v hv xv).2
    have xl : x < l := by
      rcases lt_trichotomy l x with h|h|h
      · have lhi : f y ≤ f i := by
          by_contra! hh
          have := ascent hi hj ij (by omega) hh (by omega)
          omega
        exact (p.lower ⟨hi,by omega⟩ ⟨hj,by omega⟩ ⟨hk,by omega⟩ ⟨hl,h⟩ ij jk kl
          lhi ik (by omega) (by omega)).elim
      · subst l;exact (lt_asymm lv (e.top v hv (by omega))).elim
      exact h
    have iy : f i < f y := by have := (e.suffix u hu (by omega)).2;omega
    have xj : x < j := by
      rcases lt_trichotomy j x with h|h|h
      · have := ascent hi hj ij h iy (by omega);omega
      · subst j;have := e.top i hi ij.ne;omega
      exact h
    exact q.six (lone hi hj ij xj (by omega) iy) (sub hj xj) (sub hk (by omega))
      (sub hl xl) (sub hu (by omega)) (sub hv xv) ij jk kl lu uv jl lv vi ik ku

lemma Pivot.back (e : Pivot S f c b x y)
    (p : Borders (before S x) f c (f y)) (q : Clean (small S f b x y) f) :
    Borders S f c b := by
  have cap {i} (hi : S i) (ci : c ≤ f i) : i ≤ x := by
    by_contra! h
    have := (e.suffix i hi h).2
    have := e.short
    omega
  have foot {i} (hi : S i) (bi : f i < b) : i < x := by
    rcases lt_trichotomy i x with h|h|h
    · exact h
    · subst i;have := e.floor;have := e.short;have := e.cap;omega
    · have := (e.suffix i hi h).1;omega
  have beforeShort {i j} (hi : S i) (hj : S j) (ij : i < j) (jx : j < x)
      (ci : c ≤ f i) (sj : f j < f y) : False :=
    p.order ⟨hi,ij.trans jx⟩ ⟨hj,jx⟩ ij ci sj
  have beforeFoot {i j} (hi : S i) (hj : S j) (ij : i < j) (bi : b ≤ f i)
      (fj : f j < b) : f y ≤ f i := by
    by_contra! h
    have jx := foot hj fj
    have := p.low ⟨hi,ij.trans jx⟩ ⟨hj,jx⟩ ij h (fj.trans_le e.floor)
    omega
  refine ⟨e.join p q,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ij ci cj
    rcases (cap hj cj).eq_or_lt with h|h
    · subst j;exact e.top i hi ij.ne
    · exact p.high ⟨hi,ij.trans h⟩ ⟨hj,h⟩ ij ci cj
  · intro i j hi hj ij fi fj
    exact p.low ⟨hi,foot hi fi⟩ ⟨hj,foot hj fj⟩ ij (fi.trans_le e.floor) (fj.trans_le e.floor)
  · intro i j hi hj ij ci fj
    exact beforeShort hi hj ij (foot hj fj) ci (fj.trans_le e.floor)
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc
    have kx := cap hk ck
    rcases lt_trichotomy l x with h|h|h
    · exact p.upper ⟨hi,by omega⟩ ⟨hj,by omega⟩ ⟨hk,by omega⟩ ⟨hl,h⟩ ij jk kl ci ck jl lc
    · subst l;exact not_lt_of_ge e.cap lc
    exact beforeShort hi hj ij (by omega) ci (jl.trans_le (e.suffix l hl h).2)
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl
    have lx := foot hl fl
    exact p.lower ⟨hi,by omega⟩ ⟨hj,by omega⟩ ⟨hk,by omega⟩ ⟨hl,lx⟩ ij jk kl
      (beforeFoot hi hj ij bi fj) ik (fj.trans_le e.floor) (fl.trans_le e.floor)

lemma Pivot.iff (e : Pivot S f c b x y) :
    Borders S f c b ↔ Borders (before S x) f c (f y) ∧ Clean (small S f b x y) f :=
  ⟨fun h => ⟨e.left h,h.toClean.restrict (fun _ hi => hi.1)⟩,fun h => e.back h.1 h.2⟩

end MarkedTails

namespace MarkedTails

def sectionAt (x y i : ℕ) : Prop := x < i ∧ i < y

def skeleton (f : ℕ → ℕ) (x y t i : ℕ) : Prop :=
  i ≤ y ∧ (i ≤ x ∨ i = y ∨ f t ≤ f i)

def NoSplit (f : ℕ → ℕ) (x y t : ℕ) : Prop :=
  ∀ {i j k}, x < i → i < j → j < k → k < y →
    f t ≤ f i → f j < f y → f t ≤ f k → False

/-- x is the last prefix low, y the terminal low and t the position of the
least prefix high. There is at most one additional low strictly between x,y. -/
structure Boundary (f : ℕ → ℕ) (x y t : ℕ) : Prop where
  inj : Function.Injective f
  tx : t < x
  xy : x < y
  low : f x < f y
  high : f y < f t
  least : ∀ {i}, i ≤ x → f y < f i → f t ≤ f i
  ordered : ∀ {i j}, i < j → j ≤ y → f i ≤ f y → f j ≤ f y → f i < f j
  one : ∀ {i j}, x < i → i < j → j < y → f i < f y → f j < f y → False

variable {x y t : ℕ} {f : ℕ → ℕ}

lemma Boundary.peaks (e : Boundary f x y t) {i j}
    (h : i ≤ x) (ij : i < j) (jy : j ≤ y) (ji : f j < f i) : f t ≤ f i := by
  apply e.least h
  by_contra! hi
  exact lt_asymm ji (e.ordered ij jy hi (ji.le.trans hi))

lemma Boundary.higher (e : Boundary f x y t) {i}
    (h : x < i) (hi : f t ≤ f i) : f t < f i :=
  lt_of_le_of_ne hi (fun eq => (ne_of_lt (e.tx.trans h)) (e.inj eq))

lemma Boundary.lower (e : Boundary f x y t) {i}
    (h : i ≤ x) (hi : f i < f t) : f i < f y := by
  have hne := fun he : f i = f y => (ne_of_lt (h.trans_lt e.xy)) (e.inj he)
  by_contra! hh
  exact (not_lt_of_ge (e.least h (lt_of_le_of_ne hh (Ne.symm hne)))) hi

lemma Boundary.forward (e : Boundary f x y t) (h : Clean (· ≤ y) f) :
    Clean (skeleton f x y t) f ∧ Borders (sectionAt x y) f (f t) 0 ∧ NoSplit f x y t := by
  have hty := e.tx.trans e.xy
  have hxy := e.xy
  have low := e.low
  have high := e.high
  refine ⟨h.restrict (fun _ hi => hi.1),⟨h.restrict (fun _ hi => hi.2.le),?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j hi hj ij ci cj
    by_contra! ji
    have hh := lt_of_le_of_ne ji (fun eq => (ne_of_lt ij) (e.inj eq.symm))
    exact h.four hty.le hxy.le hi.2.le hj.2.le e.tx hi.1 ij (by omega) (e.higher hj.1 cj) hh
  · intro i j hi hj ij li lj;omega
  · intro i j hi hj ij ci lj;omega
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lt
    have xj := e.ordered (hi.1.trans ij) hj.2.le low.le
    have xj' : f x < f j := by
      by_cases hf : f j ≤ f y
      · exact xj hf
      omega
    have di : f i < f k := by
      by_contra! hki
      have hh := lt_of_le_of_ne hki (fun eq => (ne_of_lt (ij.trans jk)) (e.inj eq.symm))
      exact h.four hty.le hxy.le hi.2.le hk.2.le e.tx hi.1 (ij.trans jk)
        (by omega) (e.higher hk.1 ck) hh
    exact h.six hty.le hxy.le hi.2.le hj.2.le hk.2.le hl.2.le e.tx hi.1 ij jk kl
      xj' jl lt (e.higher hi.1 ci) di
  · intro i j k l hi hj hk hl ij jk kl zi ik jz lz;omega
  · intro i j k xi ij jk ky ci jy ck
    have xj := e.ordered (xi.trans ij) (jk.trans ky).le low.le jy.le
    have di : f i < f k := by
      by_contra! hki
      have hh := lt_of_le_of_ne hki (fun eq => (ne_of_lt (ij.trans jk)) (e.inj eq.symm))
      exact h.four hty.le hxy.le (by omega) ky.le e.tx xi (ij.trans jk)
        (by omega) (e.higher (xi.trans (ij.trans jk)) ck) hh
    exact h.six hty.le hxy.le (by omega) (by omega) ky.le le_rfl e.tx xi ij jk ky
      xj jy high (e.higher xi ci) di

lemma Boundary.backward (e : Boundary f x y t)
    (p : Clean (skeleton f x y t) f) (q : Borders (sectionAt x y) f (f t) 0)
    (ns : NoSplit f x y t) : Clean (· ≤ y) f := by
  have low := e.low
  have high := e.high
  have hxy := e.xy
  have pre {i} (hi : i ≤ x) : skeleton f x y t i := ⟨by omega,.inl hi⟩
  have cap {i} (hi : i ≤ y) (ci : f t ≤ f i) : skeleton f x y t i :=
    ⟨hi,.inr (.inr ci)⟩
  have endd : skeleton f x y t y := ⟨le_rfl,.inr (.inl rfl)⟩
  constructor
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    by_cases h : i ≤ x
    · have ci := e.peaks h ij hj ji
      have cl : f t ≤ f l := by omega
      have ck : f t ≤ f k := by omega
      have kx : k ≤ x := by
        by_contra! h'
        have ly : l < y := by
          by_contra! hh
          have : l = y := by omega
          subst l;omega
        have := q.high ⟨h',by omega⟩ ⟨by omega,by omega⟩ kl ck cl
        omega
      exact p.four (pre h) (pre (by omega)) (cap hk ck) (cap hl cl) ij jk kl ji il lk
    · have ly : l < y := by
        by_contra! h'
        have : l = y := by omega
        subst l
        exact e.one (by omega) ij (by omega) il (by omega)
      exact q.four ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
        ⟨by omega,ly⟩ ij jk kl ji il lk
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    by_cases h : i ≤ x
    · have ci := e.peaks h ij hj (by omega)
      have ck : f t ≤ f k := by omega
      have cu : f t ≤ f u := by omega
      have uy : u < y := by omega
      by_cases cv : f t ≤ f v
      · have ux : u ≤ x := by
          by_contra! h'
          have vy : v < y := by
            by_contra! hh
            have : v = y := by omega
            subst v;omega
          have := q.high ⟨h',uy⟩ ⟨by omega,by omega⟩ uv cu cv
          omega
        exact p.six (pre h) (pre (by omega)) (pre (by omega)) (pre (by omega))
          (pre ux) (cap hv cv) ij jk kl lu uv jl lv vi ik ku
      by_cases kx : k ≤ x
      · have jy := e.lower (show j ≤ x by omega) (by omega)
        by_cases lx : l ≤ x
        · have ly := e.lower lx (by omega)
          exact p.six (pre h) (pre (by omega)) (pre kx) (pre lx) (cap hu cu) endd
            ij jk kl lu uy jl ly (by omega) ik ku
        have kx' : k < x := by
          by_contra! h'
          have : k = x := by omega
          subst k;omega
        have jx := e.ordered (show j < x by omega) hxy.le jy.le low.le
        exact p.six (pre h) (pre (by omega)) (pre kx) (pre le_rfl) (cap hu cu) endd
          ij jk kx' (by omega) uy jx low (by omega) ik ku
      by_cases vy : v = y
      · subst v;exact ns (by omega) kl lu uv ck lv cu
      exact q.upper ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
        ⟨by omega,by omega⟩ kl lu uv ck cu lv (by omega)
    · have vy : v < y := by
        by_contra! h'
        have : v = y := by omega
        subst v
        exact e.one (by omega) (jk.trans kl) (by omega) (by omega) lv
      exact q.six ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
        ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,vy⟩ ij jk kl lu uv jl lv vi ik ku

lemma Boundary.iff (e : Boundary f x y t) :
    Clean (· ≤ y) f ↔
    Clean (skeleton f x y t) f ∧ Borders (sectionAt x y) f (f t) 0 ∧ NoSplit f x y t :=
  ⟨e.forward,fun h => e.backward h.1 h.2.1 h.2.2⟩

end MarkedTails

namespace MarkedTails

def cut (n i : ℕ) := i < n

structure Layout (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ i, i < n → f i < n
  inj : Function.Injective f
  tail : ∀ i, n ≤ i → f i = i

variable {n a b : ℕ} {f : ℕ → ℕ}

lemma Layout.onto (w : Layout n f) (v : ℕ) (hv : v < n) :
    ∃ i, i < n ∧ f i = v := by
  let p (i : Fin n) : Fin n := ⟨f i,w.lt i i.isLt⟩
  have h : Function.Injective p := fun _ _ he => Fin.ext (w.inj (congrArg Fin.val he))
  obtain ⟨i,hi⟩ := (Finite.injective_iff_bijective.mp h).2 ⟨v,hv⟩
  exact ⟨i,i.isLt,congrArg Fin.val hi⟩

lemma Layout.of_local
    (h : ∀ i, i < n → f i < n)
    (e : ∀ i j, i < n → j < n → f i = f j → i = j)
    (t : ∀ i, n ≤ i → f i = i) : Layout n f := by
  refine ⟨h,?_,t⟩
  intro i j he
  by_cases hi : i < n <;> by_cases hj : j < n
  · exact e i j hi hj he
  · rw [t j (by omega)] at he;have := h i hi;omega
  · have := h j hj
    rw [t i (by omega)] at he;omega
  · rwa [t _ (by omega),t _ (by omega)] at he

def flipW (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i < n then n-1-f (n-1-i) else i

lemma Layout.flip (w : Layout n f) : Layout n (flipW n f) := by
  apply Layout.of_local
  · intro i hi;rw [flipW,if_pos hi];omega
  · intro i j hi hj he
    rw [flipW,if_pos hi,flipW,if_pos hj] at he
    have ti := w.lt (n-1-i) (by omega)
    have tj := w.lt (n-1-j) (by omega)
    have hh := w.inj (show f (n-1-i) = f (n-1-j) by omega)
    omega
  · intro i hi;rw [flipW,if_neg (by omega)]

lemma Layout.flip_flip (w : Layout n f) : flipW n (flipW n f) = f := by
  funext i
  by_cases hi : i < n
  · rw [flipW,if_pos hi,flipW,if_pos (by omega),show n-1-(n-1-i) = i by omega]
    have := w.lt i hi;omega
  rw [flipW,if_neg hi,w.tail i (by omega)]

lemma Layout.dual (w : Layout n f) (h : Borders (cut n) f a b) :
    Borders (cut n) (flipW n f) (n-b) (n-a) := by
  have rev {i : ℕ} (hi : cut n i) : cut n (n-1-i) := by unfold cut at *;omega
  have val {i : ℕ} (hi : cut n i) : i < n ∧ flipW n f i = n-1-f (n-1-i) ∧ f (n-1-i) < n :=
    ⟨hi,if_pos hi,w.lt _ (rev hi)⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    have := val hi
    have := val hj
    have := val hk
    have := val hl
    exact h.four (rev hl) (rev hk) (rev hj) (rev hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    have := val hi
    have := val hj
    have := val hk
    have := val hl
    have := val hu
    have := val hv
    exact h.six (rev hv) (rev hu) (rev hl) (rev hk) (rev hj) (rev hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · intro i j hi hj ij ci cj
    have := val hi;have := val hj
    have := h.low (rev hj) (rev hi) (by omega) (by omega) (by omega)
    omega
  · intro i j hi hj ij li lj
    have := val hi;have := val hj
    have := h.high (rev hj) (rev hi) (by omega) (by omega) (by omega)
    omega
  · intro i j hi hj ij ci lj
    have := val hi;have := val hj
    exact h.order (rev hj) (rev hi) (by omega) (by omega) (by omega)
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc
    have := val hi;have := val hj;have := val hk;have := val hl
    exact h.lower (rev hl) (rev hk) (rev hj) (rev hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl
    have := val hi;have := val hj;have := val hk;have := val hl
    exact h.upper (rev hl) (rev hk) (rev hj) (rev hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end MarkedTails

namespace MarkedTails
/-- A standardization from a pattern to a subword. -/
structure Match (S U : ℕ → Prop) (f g ι : ℕ → ℕ) : Prop where
  maps : ∀ {i}, S i → U (ι i)
  onto : ∀ {i}, U i → ∃ j, S j ∧ ι j = i
  pos : ∀ {i j}, S i → S j → (i < j ↔ ι i < ι j)
  lab : ∀ {i j}, S i → S j → (f i < f j ↔ g (ι i) < g (ι j))

variable {S U : ℕ → Prop} {f g ι : ℕ → ℕ} {a b c d : ℕ}

lemma Match.reverse (e : Match S U f g ι) :
    ∃ π, Match U S g f π ∧ ∀ i, U i → ι (π i) = i := by
  classical
  have h (i : ℕ) : ∃ j, U i → S j ∧ ι j = i := by
    by_cases hi : U i
    · obtain ⟨j,hj⟩ := e.onto hi; exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun hh => (hi hh).elim⟩
  choose π hp using h
  have eq (i) (hi : U i) := (hp i hi).2
  refine ⟨π,⟨fun hi => (hp _ hi).1,?_,?_,?_⟩,eq⟩
  · intro i hi
    have m := e.maps hi
    refine ⟨ι i,m,?_⟩
    exact le_antisymm
      (le_of_not_gt fun h => (lt_irrefl _ (by simpa only [eq _ m] using (e.pos hi (hp _ m).1).mp h)))
      (le_of_not_gt fun h => (lt_irrefl _ (by simpa only [eq _ m] using (e.pos (hp _ m).1 hi).mp h)))
  · intro i j hi hj
    simpa only [eq i hi,eq j hj] using (e.pos (hp i hi).1 (hp j hj).1).symm
  · intro i j hi hj
    simpa only [eq i hi,eq j hj] using (e.lab (hp i hi).1 (hp j hj).1).symm

lemma Match.clean (e : Match S U f g ι) (h : Clean U g) : Clean S f := by
  constructor
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    exact h.four (e.maps hi) (e.maps hj) (e.maps hk) (e.maps hl) ((e.pos hi hj).mp ij)
      ((e.pos hj hk).mp jk) ((e.pos hk hl).mp kl) ((e.lab hj hi).mp ji)
      ((e.lab hi hl).mp il) ((e.lab hl hk).mp lk)
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    exact h.six (e.maps hi) (e.maps hj) (e.maps hk) (e.maps hl) (e.maps hu) (e.maps hv)
      ((e.pos hi hj).mp ij) ((e.pos hj hk).mp jk) ((e.pos hk hl).mp kl)
      ((e.pos hl hu).mp lu) ((e.pos hu hv).mp uv) ((e.lab hj hl).mp jl)
      ((e.lab hl hv).mp lv) ((e.lab hv hi).mp vi) ((e.lab hi hk).mp ik) ((e.lab hk hu).mp ku)

lemma Match.clean_iff (e : Match S U f g ι) : Clean S f ↔ Clean U g :=
  ⟨fun h => e.reverse.choose_spec.1.clean h,e.clean⟩

lemma Match.borders (e : Match S U f g ι)
    (ha : ∀ i, S i → (a ≤ f i ↔ c ≤ g (ι i)))
    (hb : ∀ i, S i → (f i < b ↔ g (ι i) < d))
    (h : Borders U g c d) : Borders S f a b := by
  refine ⟨e.clean h.toClean,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ij ci cj
    exact (e.lab hi hj).mpr (h.high (e.maps hi) (e.maps hj)
      ((e.pos hi hj).mp ij) ((ha i hi).mp ci) ((ha j hj).mp cj))
  · intro i j hi hj ij li lj
    exact (e.lab hi hj).mpr (h.low (e.maps hi) (e.maps hj)
      ((e.pos hi hj).mp ij) ((hb i hi).mp li) ((hb j hj).mp lj))
  · intro i j hi hj ij ci lj
    exact h.order (e.maps hi) (e.maps hj) ((e.pos hi hj).mp ij)
      ((ha i hi).mp ci) ((hb j hj).mp lj)
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc
    exact h.upper (e.maps hi) (e.maps hj) (e.maps hk) (e.maps hl)
      ((e.pos hi hj).mp ij) ((e.pos hj hk).mp jk) ((e.pos hk hl).mp kl)
      ((ha i hi).mp ci) ((ha k hk).mp ck) ((e.lab hj hl).mp jl)
      (lt_of_not_ge fun he => (not_le.mpr lc) ((ha l hl).mpr he))
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl
    exact h.lower (e.maps hi) (e.maps hj) (e.maps hk) (e.maps hl)
      ((e.pos hi hj).mp ij) ((e.pos hj hk).mp jk) ((e.pos hk hl).mp kl)
      (le_of_not_gt fun he => (not_lt.mpr bi) ((hb i hi).mpr he))
      ((e.lab hi hk).mp ik) ((hb j hj).mp fj) ((hb l hl).mp fl)

lemma Match.borders_iff (e : Match S U f g ι)
    (ha : ∀ i, S i → (a ≤ f i ↔ c ≤ g (ι i)))
    (hb : ∀ i, S i → (f i < b ↔ g (ι i) < d)) :
    Borders S f a b ↔ Borders U g c d := by
  refine ⟨?_,e.borders ha hb⟩
  intro h
  obtain ⟨π,r,he⟩ := e.reverse
  apply r.borders _ _ h
  · intro i hi
    simpa only [he i hi] using (ha _ (r.maps hi)).symm
  · intro i hi
    simpa only [he i hi] using (hb _ (r.maps hi)).symm

end MarkedTails

namespace MarkedTails
open Finset

structure OrdList (n : ℕ) (S : ℕ → Prop) (f : ℕ → ℕ) : Prop where
  inside : ∀ i, i < n → S (f i)
  covers : ∀ i, S i → ∃ j, j < n ∧ f j = i
  mono : ∀ i j, i < j → j < n → f i < f j

variable {n m : ℕ} {S U : ℕ → Prop} {f g u v : ℕ → ℕ}

lemma OrdList.reflect (h : OrdList n S f) {i j : ℕ} (hi : i < n) (hj : j < n) :
    f i < f j ↔ i < j := by
  refine ⟨fun h' => ?_,fun ij => h.mono i j ij hj⟩
  rcases lt_trichotomy i j with e|e|e
  · exact e
  · subst j;omega
  exact (lt_asymm h' (h.mono _ _ e hi)).elim

lemma OrdList.unique (h : OrdList n S f) (k : OrdList n S g) {i : ℕ} (hi : i < n) :
    f i = g i := by
  have le (p q : ℕ → ℕ) (hp : OrdList n S p) (hq : OrdList n S q)
      (j : ℕ) (hj : j < n) : p j ≤ q j := by
    induction j with
    | zero =>
      obtain ⟨r,hr,eq⟩ := hp.covers _ (hq.inside _ hj)
      rw [← eq]
      rcases Nat.eq_zero_or_pos r with h0|h0
      · rw [h0]
      exact (hp.mono _ _ h0 hr).le
    | succ j ih =>
      obtain ⟨r,hr,eq⟩ := hp.covers _ (hq.inside _ hj)
      have hjr := (hp.reflect (show j < n by omega) hr).mp
        (show p j < p r by rw [eq];exact (ih (by omega)).trans_lt (hq.mono j _ (by omega) hj))
      rw [← eq]
      rcases (show j+1 ≤ r from hjr).eq_or_lt with e|e
      · rw [e]
      exact (hp.mono _ _ e hr).le
  exact le_antisymm (le f g h k i hi) (le g f k h i hi)

lemma OrdList.exists' (s : Finset ℕ) (h : s.card = n) :
    ∃ f, OrdList n (· ∈ s) f := by
  let u i := if hi : i < n then s.orderEmbOfFin h ⟨i,hi⟩ else i
  refine ⟨u,?_,?_,?_⟩
  · intro i hi;simp [u,hi]
  · intro i hi
    obtain ⟨j,hj⟩ := (s.orderIsoOfFin h).surjective ⟨i,hi⟩
    refine ⟨j,j.isLt,?_⟩
    rw [show u j = s.orderEmbOfFin h j by simp [u]]
    exact congrArg Subtype.val hj
  · intro i j hij hj
    simp only [u,dif_pos hj,dif_pos (hij.trans hj)]
    exact (s.orderEmbOfFin h).strictMono (show (⟨i,hij.trans hj⟩ : Fin n) < ⟨j,hj⟩ from hij)

lemma OrdList.inverse (h : OrdList n S u) :
    ∃ w : ℕ → ℕ, (∀ i, i < n → w (u i) = i) ∧
        ∀ y, S y → w y < n ∧ u (w y) = y := by
  classical
  have p (y : ℕ) : ∃ i, S y → i < n ∧ u i = y := by
    by_cases hy : S y
    · obtain ⟨i,hi⟩ := h.covers _ hy; exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun he => (hy he).elim⟩
  choose w hw using p
  refine ⟨w,?_,hw⟩
  intro i hi
  obtain ⟨j,e⟩ := hw _ (h.inside _ hi)
  rcases lt_trichotomy (w (u i)) i with he|he|he
  · have := h.mono _ _ he hi;omega
  · exact he
  have := h.mono _ _ he j;omega

lemma OrdList.standardize (p : OrdList n S u) (q : OrdList n U v)
    (h : Function.Injective f) (hf : ∀ i, S i → U (f i)) :
    ∃ g, Layout n g ∧ Match (cut n) S g f u ∧ ∀ i, i < n → v (g i) = f (u i) := by
  obtain ⟨w,_,hw⟩ := q.inverse
  let g i := if i < n then w (f (u i)) else i
  have e (i) (hi : i < n) : g i < n ∧ v (g i) = f (u i) := by
    simp only [g,if_pos hi]
    exact hw _ (hf _ (p.inside _ hi))
  have wl : Layout n g := by
    apply Layout.of_local (fun i hi => (e i hi).1)
    · intro i j hi hj he
      have eq := h ((e i hi).2.symm.trans ((congrArg v he).trans (e j hj).2))
      rcases lt_trichotomy i j with ij|ij|ij
      · have := p.mono _ _ ij hj;omega
      · exact ij
      have := p.mono _ _ ij hi;omega
    · intro i hi;simp [g,not_lt.mpr hi]
  refine ⟨g,wl,⟨fun hi => p.inside _ hi,fun hi => p.covers _ hi,
    fun hi hj => (p.reflect hi hj).symm,?_⟩,fun i hi => (e i hi).2⟩
  intro i j hi hj
  rw [← (e i hi).2,← (e j hj).2]
  exact (q.reflect (wl.lt i hi) (wl.lt j hj)).symm

end MarkedTails

namespace MarkedTails

structure Block (d s : ℕ) (g : ℕ → ℕ) : Prop where
  layout : Layout (d+s) g
  clean : Clean (cut (d+s)) g
  inc : ∀ i j, i < j → j < d → g i < g j
  top : ∀ i, i < d → g i + 1 < d+s

def insertVals (b d s : ℕ) (g : ℕ → ℕ) (i : ℕ) :=
  if i < b then i else if i < b+d then b+g (i-b) else i+s

def splice (x b d s : ℕ) (u g : ℕ → ℕ) (i : ℕ) :=
  if i < x then insertVals b d s g (u i)
  else if i = x then x+s
  else if i < x+1+s then b + g (d+(i-x-1))
  else i

variable {x b c d s : ℕ} {u g : ℕ → ℕ}

lemma Block.mono (h : Block d s g) (b : ℕ) : StrictMono (insertVals b d s g) := by
  intro i j ij
  unfold insertVals
  split_ifs <;> first | omega | (have := h.layout.lt (i-b) (by omega);omega) |
    (have := h.inc (i-b) (j-b) (by omega) (by omega);omega)

lemma Block.height (h : Block d s g) (hd : b+d ≤ x) (i : ℕ) (hi : i < x) :
    insertVals b d s g i < x+s := by
  unfold insertVals
  split_ifs <;> first | omega | (have := h.layout.lt (i-b) (by omega);omega)

lemma Block.avoid (h : Block d s g) (b i j : ℕ) (hj : d ≤ j) (hj' : j < d+s) :
    insertVals b d s g i ≠ b + g j := by
  have := h.layout.lt j hj'
  unfold insertVals
  split_ifs <;> intro e <;> first | omega | (have := h.layout.inj (show g (i-b) = g j by omega);omega)

lemma Block.layoutSplice (h : Block d s g) (hu : Layout x u) (hd : b+d ≤ x) :
    Layout (x+1+s) (splice x b d s u g) := by
  apply Layout.of_local
  · intro i hi
    unfold splice
    split_ifs <;> first | omega | (have := h.height hd _ (hu.lt i (by omega));omega) |
      (have := h.layout.lt (d+(i-x-1)) (by omega);omega)
  · intro i j hi hj he
    unfold splice at he
    split_ifs at he <;> first | omega |
      (have := hu.inj ((h.mono b).injective he);omega) |
      (have := h.height hd _ (hu.lt i (by omega));omega) |
      (have := h.height hd _ (hu.lt j (by omega));omega) |
      (exact (h.avoid _ _ _ (by omega) (by omega) he).elim) |
      (exact (h.avoid _ _ _ (by omega) (by omega) he.symm).elim) |
      (have := h.layout.lt (d+(i-x-1)) (by omega);omega) |
      (have := h.layout.lt (d+(j-x-1)) (by omega);omega) |
      (have := h.layout.inj (Nat.add_left_cancel he);omega)
  · intro i hi;unfold splice;split_ifs <;> omega

lemma Block.left (h : Block d s g) (u : ℕ → ℕ) (hd : b+d+s ≤ c) (x : ℕ) (hs : 0 < s) :
    Borders (cut x) u (c-s) (b+d) ↔
      Borders (before (cut (x+1+s)) x) (splice x b d s u g) c (b+d+s-1) := by
  have left (i) (hi : cut x i) :
      splice x b d s u g (id i) = insertVals b d s g (u i) := by
    exact if_pos hi
  have e : Match (cut x) (before (cut (x+1+s)) x) u (splice x b d s u g) id := by
    refine ⟨?_,fun hi => ⟨_,hi.2,rfl⟩,fun _ _ => Iff.rfl,?_⟩
    · intro i hi
      exact ⟨show i < x+1+s from lt_of_lt_of_le hi (by omega),hi⟩
    · intro i j hi hj
      rw [left i hi,left j hj]
      exact (h.mono _).lt_iff_lt.symm
  apply e.borders_iff
  · intro i hi
    rw [left i hi];unfold insertVals
    split_ifs <;> first | omega | (have := h.layout.lt (u i-b) (by omega);omega)
  · intro i hi
    rw [left i hi];unfold insertVals
    split_ifs <;> first | omega | (have := h.top (u i-b) (by omega);omega)

lemma Block.pivot (h : Block d s g) (hu : Layout x u) (hx : b+d ≤ x)
    (hd : b+d+s ≤ c) (hc : c ≤ x+s) (hs : 0 < s) :
    ∃ y, Pivot (cut (x+1+s)) (splice x b d s u g) c b x y ∧
      splice x b d s u g y = b+d+s-1 := by
  obtain ⟨j,hj,e⟩ := h.layout.onto (d+s-1) (by omega)
  have hj' : d ≤ j := by
    by_contra! hh
    have := h.top j hh
    omega
  let y := x+1+(j-d)
  have xy : x < y := by dsimp [y];omega
  have hy : y < x+1+s := by dsimp [y];omega
  have top : splice x b d s u g x = x+s := by simp [splice]
  have eq : splice x b d s u g y = b+d+s-1 := by
    simp only [splice,if_neg (not_lt.mpr xy.le),if_neg xy.ne',if_pos hy]
    rw [show d+(y-x-1) = j by dsimp [y];omega,e]
    omega
  refine ⟨y,⟨show x < x+1+s by omega,hy,xy,?_,by omega,by omega,by omega,?_,
    (h.layoutSplice hu hx).inj⟩,eq⟩
  · intro i hi hi'
    change i < x+1+s at hi
    rw [top]
    unfold splice
    split_ifs <;> first | omega | (have := h.height hx _ (hu.lt i (by omega));omega) |
      (have := h.layout.lt (d+(i-x-1)) (by omega);omega)
  · intro i hi xi
    change i < x+1+s at hi
    rw [eq]
    simp only [splice,if_neg (not_lt.mpr xi.le),if_neg xi.ne',if_pos hi]
    have := h.layout.lt (d+(i-x-1)) (by omega)
    omega

end MarkedTails

namespace MarkedTails

variable {x b d s c : ℕ} {u g : ℕ → ℕ}

lemma Layout.positions (hu : Layout x u) (p : Borders (cut x) u c (b+d)) (hx : b+d ≤ x) :
    ∃ v : ℕ → ℕ, (∀ i, i < d → v i < x ∧ u (v i) = b+i) ∧
      (∀ i j, i < j → j < d → v i < v j) := by
  classical
  have h (i : ℕ) : ∃ j, i < d → j < x ∧ u j = b+i := by
    by_cases hi : i < d
    · obtain ⟨j,hj,e⟩ := hu.onto (b+i) (by omega)
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose v hv using h
  refine ⟨v,hv,?_⟩
  intro i j ij jd
  obtain ⟨ix,ie⟩ := hv i (ij.trans jd)
  obtain ⟨jx,je⟩ := hv j jd
  rcases lt_trichotomy (v i) (v j) with he|he|he
  · exact he
  · rw [he] at ie;omega
  have := p.low (show cut x (v j) from jx) (show cut x (v i) from ix) he (by omega) (by omega)
  omega

lemma Block.middle (h : Block d s g) (hu : Layout x u) (p : Borders (cut x) u c (b+d))
    (hx : b+d ≤ x) (y : ℕ) (ey : splice x b d s u g y = b+d+s-1) (hs : 0 < s) :
    Clean (small (cut (x+1+s)) (splice x b d s u g) b x y) (splice x b d s u g) := by
  classical
  obtain ⟨v,hv,vm⟩ := hu.positions p hx
  let ι i := if i < d then v i else x+1+(i-d)
  let f := splice x b d s u g
  have fl (i) (hi : i < d) : f (v i) = b+g i := by
    obtain ⟨ix,ie⟩ := hv i hi
    change splice _ _ _ _ _ _ _ = _
    rw [splice,if_pos ix,ie,insertVals,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  have ev (i) (hi : i < d+s) : f (ι i) = b+g i := by
    by_cases e : i < d
    · simpa only [ι,if_pos e] using fl _ e
    simp only [ι,if_neg e,f,splice,if_neg (show ¬ x+1+(i-d) < x by omega),
      if_neg (show x+1+(i-d) ≠ x by omega),if_pos (show x+1+(i-d) < x+1+s by omega)]
    rw [show d+(x+1+(i-d)-x-1) = i by omega]
  have E : Match (cut (d+s)) (small (cut (x+1+s)) f b x y) g f ι := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      change i < d+s at hi
      change f y = _ at ey
      by_cases e : i < d
      · have ix := (hv _ e).1
        have it := h.top i e
        have il : ι i < x := by simpa only [ι,if_pos e] using ix
        exact ⟨show ι i < x+1+s by omega,.inr ⟨il,by rw [ev i hi];omega,by rw [ev i hi];omega⟩⟩
      exact ⟨show ι i < x+1+s by simp only [ι,if_neg e];omega,
        .inl (by simp only [ι,if_neg e];omega)⟩
    · rintro i ⟨hi,hi'|⟨ix,lb,lt⟩⟩
      · change i < x+1+s at hi
        refine ⟨d+(i-x-1),show d+(i-x-1)<d+s by omega,?_⟩
        unfold ι;split <;> omega
      change f y = _ at ey
      have e : f i = insertVals b d s g (u i) := if_pos ix
      rw [e] at lb lt
      have hh : b ≤ u i ∧ u i < b+d := by
        unfold insertVals at lb lt;split_ifs at lb lt <;> omega
      have id' : u i-b < d := by omega
      refine ⟨u i-b,show u i-b < d+s by omega,?_⟩
      simp only [ι,if_pos id']
      apply hu.inj
      rw [(hv _ id').2];omega
    · intro i j hi hj
      change i < d+s at hi
      change j < d+s at hj
      unfold ι
      split_ifs with a b' c'
      · rcases lt_trichotomy i j with e|e|e
        · have := vm _ _ e b';omega
        · subst j;omega
        have := vm _ _ e a;omega
      · have := (hv _ a).1;omega
      · have := (hv _ c').1;omega
      · omega
    · intro i j hi hj
      rw [ev i hi,ev j hj]
      omega
  exact E.clean_iff.mp h.clean

lemma Block.glue (h : Block d s g) (hu : Layout x u) (p : Borders (cut x) u (c-s) (b+d))
    (hx : b+d ≤ x) (hd : b+d+s ≤ c) (hc : c ≤ x+s) (hs : 0 < s) :
    Borders (cut (x+1+s)) (splice x b d s u g) c b := by
  obtain ⟨y,e,eq⟩ := h.pivot hu hx hd hc hs
  apply e.back
  · rw [eq];exact (h.left u hd x hs).mp p
  exact h.middle hu p hx y eq hs

end MarkedTails

namespace MarkedTails
open Finset

variable {x b c d m y s : ℕ} {u g f ι : ℕ → ℕ}

lemma Pivot.small_iff (e : Pivot (cut (x+1+s)) f c b x y) {i : ℕ}
    (eq : f x = x+s) (hi : i < x+1+s) :
    small (cut (x+1+s)) f b x y i ↔ b ≤ f i ∧ f i ≤ f y := by
  constructor
  · rintro ⟨_,h|⟨_,hb,hy⟩⟩
    · exact e.suffix _ hi h
    exact ⟨hb,hy.le⟩
  · rintro ⟨hb,hy⟩
    refine ⟨hi,?_⟩
    by_cases h : x < i
    · exact .inl h
    have tt := e.top _ e.sel e.after.ne'
    have ix : i < x := by
      rcases lt_or_eq_of_le (not_lt.mp h) with h'|h'
      · exact h'
      subst i;omega
    have iy := ix.trans e.after
    exact .inr ⟨ix,hb,lt_of_le_of_ne hy (fun he => iy.ne (e.inj he))⟩

lemma Pivot.enumerate (e : Pivot (cut (x+1+s)) f c b x y)
    (wf : Layout (x+1+s) f) (eq : f x = x+s) (ey : f y + 1 = b+m) :
    ∃ ι, OrdList m (small (cut (x+1+s)) f b x y) ι := by
  classical
  let I := (range (x+1+s)).filter (small (cut (x+1+s)) f b x y)
  have mem (i : ℕ) : i ∈ I ↔ small (cut (x+1+s)) f b x y i := by
    simp only [I,mem_filter,mem_range]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  have im : I.image f = Ico b (b+m) := by
    ext i
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hu := (mem j).mp hj
      have hl := (e.small_iff eq hu.1).mp hu
      omega
    · rintro ⟨hi,hi'⟩
      have := wf.lt _ e.sel
      obtain ⟨j,hj,he⟩ := wf.onto i (by omega)
      exact ⟨j,(mem j).mpr ((e.small_iff eq hj).mpr (by omega)),he⟩
  have sz : I.card = m := by
    rw [← card_image_of_injective I wf.inj,im,Nat.card_Ico]
    omega
  obtain ⟨ι,h⟩ := OrdList.exists' I sz
  exact ⟨ι,fun i hi => (mem _).mp (h.inside i hi),
    fun i hi => h.covers _ ((mem _).mpr hi),h.mono⟩

lemma Pivot.end_segment (e : Pivot (cut (x+1+s)) f c b x y)
    (h : OrdList m (small (cut (x+1+s)) f b x y) ι) (eq : f x = x+s) (r : ℕ) (hr : r < s) :
    r < m ∧ ι (m-1-r) = x+s-r := by
  have ex (i : ℕ) (hi : x < i) (hi' : i ≤ x+s) : ∃ j, j < m ∧ ι j = i :=
    h.covers _ ⟨show i < x+1+s by omega,.inl hi⟩
  induction r with
  | zero =>
    obtain ⟨j,hj,he⟩ := ex (x+s) (by omega) le_rfl
    have ix : ι (m-1) < x+1+s := (h.inside _ (by omega : m-1 < m)).1
    have hh : j = m-1 := by
      by_contra! hn
      have := h.mono j (m-1) (by omega) (by omega)
      omega
    simp only [Nat.sub_zero,← hh];omega
  | succ r ih =>
    obtain ⟨j,hj,he⟩ := ex (x+s-(r+1)) (by omega) (by omega)
    have e1 : j < m-1-r := (h.reflect hj (by omega : m-1-r < m)).mp (by omega)
    have e2 : j = m-1-(r+1) := by
      by_contra! hn
      have ha := h.mono j (j+1) (by omega) (by omega)
      have hb := h.mono (j+1) (m-1-r) (by omega) (by omega)
      omega
    rw [← e2];omega

lemma Pivot.segment (e : Pivot (cut (x+1+s)) f c b x y)
    (h : OrdList (d+s) (small (cut (x+1+s)) f b x y) ι) (eq : f x = x+s) (j : ℕ)
    (hj : j < s) : ι (d+j) = x+1+j := by
  have ht := (e.end_segment h eq (s-1-j) (by omega)).2
  rw [show d+s-1-(s-1-j) = d+j by omega] at ht
  omega

lemma Pivot.initial (e : Pivot (cut (x+1+s)) f c b x y)
    (h : OrdList (d+s) (small (cut (x+1+s)) f b x y) ι) (eq : f x = x+s)
    (hs : 0 < s) (i : ℕ) (hi : i < d) : ι i < x ∧ b ≤ f (ι i) ∧ f (ι i) < f y := by
  have ht := e.segment h eq 0 hs
  simp only [Nat.add_zero] at ht
  have hh := h.mono i d hi (by omega)
  rcases (h.inside i (by omega)).2 with h'|h'
  · omega
  exact h'

end MarkedTails

namespace MarkedTails

variable {x b c d y s : ℕ} {u g f ι : ℕ → ℕ}

lemma Pivot.rightBlock (e : Pivot (cut (x+1+s)) f c b x y)
    (h : OrdList (d+s) (small (cut (x+1+s)) f b x y) ι)
    (p : Borders (cut (x+1+s)) f c b)
    (eq : f x = x+s) (ey : f y + 1 = b+(d+s)) (hs : 0 < s) :
    ∃ g, Block d s g ∧ ∀ i, i < d+s → b+g i = f (ι i) := by
  have q : OrdList (d+s) (fun i => b ≤ i ∧ i ≤ f y) (fun i => b+i) := by
    refine ⟨fun i hi => by omega,?_,fun i j ij _ => by omega⟩
    intro i hi;exact ⟨i-b,by omega,by omega⟩
  obtain ⟨g,w,r,he⟩ := h.standardize q e.inj (fun _ hi => (e.small_iff eq hi.1).mp hi)
  refine ⟨g,⟨w,r.clean ((e.iff.mp p).2),?_,?_⟩,he⟩
  · intro i j ij jd
    obtain ⟨ix,_,iy⟩ := e.initial h eq hs i (ij.trans jd)
    obtain ⟨jx,_,jy⟩ := e.initial h eq hs j jd
    have hk := (e.left p).low ⟨(h.inside _ (by omega : i < d+s)).1,ix⟩
      ⟨(h.inside _ (by omega : j < d+s)).1,jx⟩ (h.mono i j ij (by omega)) iy jy
    exact (r.lab (show cut (d+s) i by unfold cut;omega) (show cut (d+s) j by unfold cut;omega)).mpr hk
  · intro i hi
    have heq : b+g i = f (ι i) := he _ (by omega)
    have := (e.initial h eq hs i hi).2.2
    omega

lemma Pivot.leftBlock (e : Pivot (cut (x+1+s)) f c b x y)
    (h : OrdList (d+s) (small (cut (x+1+s)) f b x y) ι)
    (p : Borders (cut (x+1+s)) f c b)
    (eq : f x = x+s) (ey : f y + 1 = b+(d+s)) (hs : 0 < s)
    (wf : Layout (x+1+s) f) (hg : Block d s g) (he : ∀ i, i < d+s → b+g i = f (ι i)) :
    ∃ u, Layout x u ∧ Borders (cut x) u (c-s) (b+d) ∧ f = splice x b d s u g := by
  have hs' := e.short
  have hc := e.cap
  have hx : b+d ≤ x := by omega
  let v := insertVals b d s g
  have iv : OrdList x (fun j => ∃ i, i < x ∧ v i = j) v :=
    ⟨fun i hi => ⟨i,hi,rfl⟩,fun _ hi => hi,fun _ _ hi _ => hg.mono _ hi⟩
  have ip : OrdList x (before (cut (x+1+s)) x) id :=
    ⟨fun i hi => ⟨show i < x+1+s by omega,hi⟩,fun i hi => ⟨i,hi.2,rfl⟩,fun _ _ hi _ => hi⟩
  have hit (i : ℕ) (hi : before (cut (x+1+s)) x i) : ∃ j, j < x ∧ v j = f i := by
    have ix := hi.2
    have it := e.top i hi.1 ix.ne
    by_cases il : f i < b
    · exact ⟨f i,by omega,by simp [v,insertVals,il]⟩
    by_cases is : f i < f y
    · obtain ⟨j,hj,rj⟩ := h.covers i ⟨hi.1,.inr ⟨ix,by omega,is⟩⟩
      have jd : j < d := by
        by_contra! hh
        have ht := e.segment h eq (j-d) (by omega)
        rw [show d+(j-d) = j by omega,rj] at ht
        omega
      refine ⟨b+j,by omega,?_⟩
      rw [show v (b+j) = b+g j by simp [v,insertVals,jd],he j hj,rj]
    have iny := (ix.trans e.after).ne
    have ineq : f i ≠ f y := fun heq => iny (e.inj heq)
    refine ⟨f i-s,by omega,?_⟩
    unfold v insertVals;split_ifs <;> omega
  obtain ⟨u,wu,_,hu⟩ := ip.standardize iv e.inj hit
  have result : f = splice x b d s u g := by
    funext i
    by_cases hi : i < x
    · rw [splice,if_pos hi];exact (hu i hi).symm
    by_cases hi' : i = x
    · subst i;simp [splice,eq]
    by_cases inx : i < x+1+s
    · rw [splice,if_neg hi,if_neg hi',if_pos inx,he _ (by omega),
        e.segment h eq (i-x-1) (by omega),show x+1+(i-x-1) = i by omega]
    have tail : x+1+s ≤ i := by omega
    rw [splice,if_neg hi,if_neg hi',if_neg inx]
    exact wf.tail _ tail
  refine ⟨u,wu,?_,result⟩
  apply (hg.left u (show b+d+s ≤ c by omega) x hs).mpr
  rw [← result,show b+d+s-1 = f y by omega]
  exact e.left p

end MarkedTails

namespace MarkedTails
open Finset

variable {x b c d y s : ℕ} {u v g f k : ℕ → ℕ}

lemma Block.unique (h : Block d s g) (h' : Block d s k)
    (eq : ∀ i, d ≤ i → i < d+s → g i = k i) : g = k := by
  let U j := j < d+s ∧ ∀ i, d ≤ i → i < d+s → g i ≠ j
  have ord (q : ℕ → ℕ) (hq : Block d s q) (he : ∀ i, d ≤ i → i < d+s → g i = q i) :
      OrdList d U q := by
    refine ⟨?_,?_,hq.inc⟩
    · intro i hi
      refine ⟨hq.layout.lt i (by omega),?_⟩
      intro j dj hj
      rw [he _ dj hj]
      exact fun hh => (show j ≠ i by omega) (hq.layout.inj hh)
    · rintro j ⟨hj,hj'⟩
      obtain ⟨i,hi,ie⟩ := hq.layout.onto _ hj
      refine ⟨i,?_,ie⟩
      by_contra! hd
      exact hj' i hd hi ((he i hd hi).trans ie)
  funext i
  by_cases hi : i < d
  · exact (ord _ h (fun _ _ _ => rfl)).unique (ord _ h' eq) hi
  by_cases hi' : i < d+s
  · exact eq i (by omega) hi'
  rw [h.layout.tail _ (by omega),h'.layout.tail _ (by omega)]

lemma Block.splice_unique (h : Block d s g) (h' : Block d s k)
    (hu : Layout x u) (hv : Layout x v)
    (eq : splice x b d s u g = splice x b d s v k) : u = v ∧ g = k := by
  have e : g = k := by
    apply h.unique h'
    intro i hi hi'
    have ht := congrFun eq (x+1+(i-d))
    simp only [splice,if_neg (show ¬ x+1+(i-d)<x by omega),
      if_neg (show x+1+(i-d) ≠ x by omega),if_pos (show x+1+(i-d)<x+1+s by omega)] at ht
    rw [show d+(x+1+(i-d)-x-1) = i by omega] at ht
    omega
  subst k
  refine ⟨?_,rfl⟩
  funext i
  by_cases hi : i < x
  · have ht := congrFun eq i
    simp only [splice,if_pos hi] at ht
    exact (h.mono b).injective ht
  rw [hu.tail _ (by omega),hv.tail _ (by omega)]

lemma Borders.pivot_exists (p : Borders (cut (x+1+s)) f c b)
    (wf : Layout (x+1+s) f) (eq : f x = x+s) (hc : c ≤ x+s) (hs : 0 < s) :
    ∃ y, Pivot (cut (x+1+s)) f c b x y := by
  let U := Ico (x+1) (x+1+s)
  have ne : U.Nonempty := ⟨x+1,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨j,hj,hm⟩ := U.exists_max_image f ne
  obtain ⟨xj,jx⟩ := mem_Ico.mp hj
  have xm : cut (x+1+s) x := by unfold cut;omega
  have top (i) (hi : cut (x+1+s) i) (ni : i ≠ x) : f i < f x := by
    have hh := wf.lt i hi
    have hn : f i ≠ f x := fun h => ni (wf.inj h)
    omega
  have lo (i) (hi : cut (x+1+s) i) (xi : x < i) : b ≤ f i :=
    le_of_not_gt (p.order xm hi xi (by omega))
  refine ⟨j,⟨xm,jx,xj,top,by omega,?_,lo _ jx xj,?_,wf.inj⟩⟩
  · by_contra! h
    have := p.high xm (show cut (x+1+s) j from jx) xj (by omega) h
    exact lt_asymm this (top j jx (by omega))
  · intro i hi xi
    exact ⟨lo _ hi xi,hm _ (mem_Ico.mpr ⟨xi,hi⟩)⟩

lemma Pivot.unique {z : ℕ} (e : Pivot (cut (x+1+s)) f c b x y)
    (e' : Pivot (cut (x+1+s)) f c b x z) : y = z :=
  e.inj (le_antisymm (e'.suffix y e.sel e.after).2 (e.suffix z e'.sel e'.after).2)

lemma Borders.decompose (p : Borders (cut (x+1+s)) f c b)
    (wf : Layout (x+1+s) f) (eq : f x = x+s) (hc : c ≤ x+s) (hs : 0 < s) :
    ∃ d u g, b+d+s ≤ c ∧ Layout x u ∧ Borders (cut x) u (c-s) (b+d) ∧
      Block d s g ∧ f = splice x b d s u g := by
  obtain ⟨y,e⟩ := p.pivot_exists wf eq hc hs
  have eb := e.floor
  have et := e.short
  let m := f y + 1 - b
  have ey : f y + 1 = b+m := by unfold m;omega
  obtain ⟨ι,h⟩ := e.enumerate wf eq ey
  have sm : s ≤ m := by
    have := (e.end_segment h eq (s-1) (by omega)).1
    omega
  obtain ⟨d,hd⟩ : ∃ d, m = d+s := ⟨m-s,by omega⟩
  rw [hd] at h ey
  obtain ⟨g,hg,he⟩ := e.rightBlock h p eq ey hs
  obtain ⟨u,hu,pu,he'⟩ := e.leftBlock h p eq ey hs wf hg he
  exact ⟨d,u,g,by omega,hu,pu,hg,he'⟩

end MarkedTails

namespace MarkedTails

def Row (a b n : ℕ) := {f // Layout (a+b+n) f ∧ Borders (cut (a+b+n)) f (b+n) b}

lemma finiteLayouts (n : ℕ) : Finite {f // Layout n f} := by
  let enc (p : {f // Layout n f}) (i : Fin n) : Fin n := ⟨p.val i,p.property.lt _ i.isLt⟩
  apply Finite.of_injective enc
  intro p q e
  apply Subtype.ext
  funext i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun e ⟨i,hi⟩)
  rw [p.property.tail _ (by omega),q.property.tail _ (by omega)]

instance rowFinite {a b n} : Finite (Row a b n) := by
  letI := finiteLayouts (a+b+n)
  exact Finite.of_injective (fun p : Row a b n => (⟨p.val,p.property.1⟩ : {f // Layout (a+b+n) f}))
    (fun _ _ e => Subtype.ext (congrArg (fun p : {f // Layout (a+b+n) f} => p.val) e))

instance blockFinite {d s} : Finite {g // Block d s g} := by
  letI := finiteLayouts (d+s)
  exact Finite.of_injective (fun p : {g // Block d s g} =>
    (⟨p.val,p.property.layout⟩ : {f // Layout (d+s) f}))
    (fun _ _ e => Subtype.ext (congrArg (fun p : {f // Layout (d+s) f} => p.val) e))

variable {a n b c : ℕ} {f : ℕ → ℕ}

lemma Borders.subset {U S} (h : Borders S f c b) (e : ∀ i, U i → S i) : Borders U f c b :=
  ⟨h.toClean.restrict e,fun hi hj => h.high (e _ hi) (e _ hj),
    fun hi hj => h.low (e _ hi) (e _ hj),fun hi hj => h.order (e _ hi) (e _ hj),
    fun hi hj hk hl => h.upper (e _ hi) (e _ hj) (e _ hk) (e _ hl),
    fun hi hj hk hl => h.lower (e _ hi) (e _ hj) (e _ hk) (e _ hl)⟩

lemma Layout.end_cap (hf : Layout n f) (h : Borders (cut n) f c b) (hb : b ≤ n) :
    Layout (n+1) f ∧ Borders (cut (n+1)) f c b := by
  have eq : f n = n := hf.tail _ le_rfl
  have last (i) (hi : cut (n+1) i) (hlt : f i < n) : i < n := by
    unfold cut at hi
    by_contra! hh;rw [hf.tail i hh] at hlt;omega
  have all (i) (hi : cut (n+1) i) : f i ≤ n := by
    unfold cut at hi
    rcases (show i ≤ n by omega).eq_or_lt with e|e
    · subst i;exact eq.le
    exact (hf.lt _ e).le
  refine ⟨⟨fun i hi => Nat.lt_succ_of_le (all i hi),hf.inj,fun i hi => hf.tail _ (by omega)⟩,
    ⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    have ll := last l hl (lk.trans_le (all k hk))
    exact h.four (show cut n i from by unfold cut;omega) (show cut n j from by unfold cut;omega)
      (show cut n k from by unfold cut;omega) (show cut n l from ll) ij jk kl ji il lk
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    have vv := last v hv (lt_of_lt_of_le vi (all i hi))
    exact h.six (i := i) (j := j) (k := k) (l := l) (u := u) (v := v)
      (by unfold cut;omega) (by unfold cut;omega) (by unfold cut;omega)
      (by unfold cut;omega) (by unfold cut;omega) vv ij jk kl lu uv jl lv vi ik ku
  · intro i j hi hj ij ci cj
    change j < n+1 at hj
    by_cases e : j = n
    · subst j;rw [eq];exact hf.lt i ij
    exact h.high (i := i) (j := j) (by unfold cut;omega) (by unfold cut;omega) ij ci cj
  · intro i j hi hj ij li lj
    have jj := last j hj (lj.trans_le hb)
    exact h.low (i := i) (j := j) (by unfold cut;omega) jj ij li lj
  · intro i j hi hj ij ci lj
    have jj := last j hj (lj.trans_le hb)
    exact h.order (i := i) (j := j) (by unfold cut;omega) jj ij ci lj
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc
    have ll := last l hl (lc.trans_le (ck.trans (all k hk)))
    exact h.upper (i := i) (j := j) (k := k) (l := l)
      (by unfold cut;omega) (by unfold cut;omega) (by unfold cut;omega) ll ij jk kl ci ck jl lc
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl
    have ll := last l hl (fl.trans_le hb)
    exact h.lower (i := i) (j := j) (k := k) (l := l)
      (by unfold cut;omega) (by unfold cut;omega) (by unfold cut;omega) ll ij jk kl bi ik fj fl

lemma Layout.trim (h : Layout (n+1) f) (he : f n = n) : Layout n f := by
  refine ⟨?_,h.inj,?_⟩
  · intro i hi
    have := h.lt i (by omega)
    have hn : f i ≠ n := fun e => hi.ne (h.inj (e.trans he.symm))
    omega
  · intro i hi
    rcases hi.eq_or_lt with e|e
    · subst i;exact he
    exact h.tail i e

def piece (a b n m d : ℕ) :=
  Row a (b+d) (n-m) × {g // Block d (m-d) g}

instance pieceFinite {m d} : Finite (piece a b n m d) := by unfold piece;infer_instance

abbrev Pieces (a b n : ℕ) := (m : Fin (n+1)) × (d : Fin m.val) × piece a b n m d

def pack {a b n : ℕ} (p : Pieces a b n) : ℕ → ℕ :=
  splice (a+(b+p.2.1.val)+(n-p.1.val)) b p.2.1.val (p.1.val-p.2.1.val) p.2.2.1.val p.2.2.2.val

lemma pack_row (p : Pieces a b n) :
    Layout (a+1+b+n) (pack p) ∧ Borders (cut (a+1+b+n)) (pack p) (b+n) b := by
  rcases p with ⟨m,d,u,g⟩
  have dm := d.isLt
  have mn := m.isLt
  change Layout (a+1+b+n) (splice (a+(b+d.val)+(n-m.val)) b d.val (m.val-d.val) u.val g.val) ∧ _
  rw [show a+1+b+n = a+(b+d.val)+(n-m.val)+1+(m.val-d.val) by omega]
  refine ⟨g.property.layoutSplice u.property.1 (by omega),?_⟩
  exact g.property.glue (b := b) (c := b+n) u.property.1 (by
    rw [show b+n-(m.val-d.val) = b+d.val+(n-m.val) by omega]; exact u.property.2) (by omega) (by omega) (by omega) (by omega)

end MarkedTails

namespace MarkedTails
open Finset

variable {a b n : ℕ}

def start (p : Pieces a b n) := a+(b+p.2.1.val)+(n-p.1.val)

lemma pack_info (p : Pieces a b n) :
    start p < a+b+n ∧ pack p (start p) = a+b+n ∧
    ∃ y, Pivot (cut (a+1+b+n)) (pack p) (b+n) b (start p) y ∧
      pack p y + 1 = b+p.1.val := by
  rcases p with ⟨m,d,u,g⟩
  have dm := d.isLt
  have mn := m.isLt
  simp only [start,pack]
  refine ⟨by omega,?_,?_⟩
  · rw [splice,if_neg (lt_irrefl _),if_pos rfl]
    omega
  rw [show a+1+b+n = a+(b+d.val)+(n-m.val)+1+(m.val-d.val) by omega]
  obtain ⟨y,h,e⟩ := g.property.pivot u.property.1 (show b+d.val ≤ _ by omega)
    (show b+d.val+(m.val-d.val) ≤ b+n by omega) (by omega) (by omega)
  exact ⟨y,h,by omega⟩

lemma pack_inj : Function.Injective (pack (a := a) (b := b) (n := n)) := by
  intro p q eq
  obtain ⟨_,hp,i,hi,pi⟩ := pack_info p
  obtain ⟨_,hq,j,hj,qj⟩ := pack_info q
  rw [eq] at hp hi pi
  have hx := (pack_row q).1.inj (hp.trans hq.symm)
  rw [hx] at hi
  have hij := (pack_row q).1.inj
    (le_antisymm (hj.suffix i hi.sel hi.after).2 (hi.suffix j hj.sel hj.after).2)
  subst j
  have hm : p.1 = q.1 := Fin.ext (by omega)
  rcases p with ⟨m,d,u,g⟩
  rcases q with ⟨m',d',u',g'⟩
  change m = m' at hm
  subst m'
  simp only [start] at hx
  have hd : d = d' := Fin.ext (by omega)
  subst d'
  obtain ⟨eu,eg⟩ := g.property.splice_unique g'.property u.property.1 u'.property.1
    (b := b) eq
  have eu' : u = u' := Subtype.ext eu
  have eg' : g = g' := Subtype.ext eg
  subst u';subst g';rfl

lemma pack_surj (p : Row (a+1) b n) (hp : p.val (a+b+n) ≠ a+b+n) :
    ∃ q : Pieces a b n, pack q = p.val := by
  obtain ⟨f,w,h⟩ := p
  change f (a+b+n) ≠ a+b+n at hp
  obtain ⟨x,hx,fx⟩ := w.onto (a+b+n) (by omega)
  have xh : x ≠ a+b+n := by intro he;subst x;exact hp fx
  let s := a+b+n-x
  have hs : 0 < s := by unfold s;omega
  have e : a+1+b+n = x+1+s := by unfold s;omega
  rw [e] at w h
  obtain ⟨d,u,g,bd,wu,pu,hg,r⟩ := h.decompose w (by omega) (by omega) hs
  let m : Fin (n+1) := ⟨d+s,by omega⟩
  let z : Fin m.val := ⟨d,by change d < d+s;omega⟩
  have hh : a+(b+z.val)+(n-m.val) = x := by dsimp [m,z];omega
  let uu : Row a (b+z.val) (n-m.val) := by
    refine ⟨u,?_⟩
    rw [hh,show b+z.val+(n-m.val) = b+n-s by dsimp [z,m];omega]
    exact ⟨wu,pu⟩
  have gg : Block z.val (m.val-z.val) g := by
    rw [show m.val-z.val = s by dsimp [m,z];omega]
    exact hg
  refine ⟨⟨m,z,⟨uu,⟨g,gg⟩⟩⟩,?_⟩
  change splice (a+(b+z.val)+(n-m.val)) b z.val (m.val-z.val) u g = f
  rw [hh,show m.val-z.val = s by dsimp [m,z];omega]
  exact r.symm

def joinRows (a b n : ℕ) : Row a b n ⊕ Pieces a b n → Row (a+1) b n
  | .inl p => ⟨p.val,by
      rw [show a+1+b+n = a+b+n+1 by omega]
      exact p.property.1.end_cap p.property.2 (by omega)⟩
  | .inr q => ⟨pack q,pack_row q⟩

lemma joined (a b n : ℕ) : Function.Bijective (joinRows a b n) := by
  have ne (p : Row a b n) (q : Pieces a b n) :
      joinRows a b n (.inl p) ≠ joinRows a b n (.inr q) := by
    intro he
    have eq : p.val = pack q := congrArg (fun z : Row (a+1) b n => z.val) he
    have ix := (pack_info q).1
    have hh := p.property.1.lt _ ix
    rw [eq,(pack_info q).2.1] at hh
    omega
  constructor
  · rintro (p|q) (p'|q') h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Row (a+1) b n => z.val) h))
    · exact (ne p q' h).elim
    · exact (ne p' q h.symm).elim
    exact congrArg Sum.inr (pack_inj (congrArg (fun z : Row (a+1) b n => z.val) h))
  · intro p
    by_cases he : p.val (a+b+n) = a+b+n
    · obtain ⟨f,hh⟩ := p
      change f (a+b+n) = _ at he
      rw [show a+1+b+n = a+b+n+1 by omega] at hh
      have h' : Borders (cut (a+b+n)) f (b+n) b :=
        hh.2.subset (by intro i hi;unfold cut at *;omega)
      exact ⟨.inl ⟨f,hh.1.trim he,h'⟩,Subtype.ext rfl⟩
    obtain ⟨q,hq⟩ := pack_surj p he
    exact ⟨.inr q,Subtype.ext hq⟩

end MarkedTails

namespace MarkedTails
open PowerSeries Finset

noncomputable def rows (a b : ℕ) : PS := PowerSeries.mk fun n => (Nat.card (Row a b n) : ℤ)
noncomputable def flank (d : ℕ) : PS :=
  PowerSeries.mk fun m => if d < m then (Nat.card {g // Block d (m-d) g} : ℤ) else 0

lemma flank_low (i : ℕ) : X ∣ flank i := by
  rw [← pow_one (X : PS),X_pow_dvd_iff]
  intro m hm
  simp [flank,show m = 0 by omega]

lemma row_symm (a b : ℕ) : rows a b = rows b a := by
  have dual (i j n : ℕ) (p : Row i j n) :
      Layout (j+i+n) (flipW (i+j+n) p.val) ∧
        Borders (cut (j+i+n)) (flipW (i+j+n) p.val) (i+n) i := by
    rw [show j+i+n = i+j+n by omega]
    have h := p.property.1.dual p.property.2
    rw [show i+j+n-j = i+n by omega,show i+j+n-(j+n) = i by omega] at h
    exact ⟨p.property.1.flip,h⟩
  apply PowerSeries.ext
  intro n
  let e : Row a b n ≃ Row b a n :=
    ⟨fun p => ⟨_,dual _ _ _ p⟩,fun q => ⟨_,dual _ _ _ q⟩,
      fun p => Subtype.ext (show flipW (b+a+n) (flipW (a+b+n) p.val) = p.val by
        rw [show b+a+n = a+b+n by omega];exact p.property.1.flip_flip),
      fun q => Subtype.ext (show flipW (a+b+n) (flipW (b+a+n) q.val) = q.val by
        rw [show a+b+n = b+a+n by omega];exact q.property.1.flip_flip)⟩
  simp only [rows, coeff_mk,Nat.card_congr e]

lemma pieces_count (a b n m : ℕ) :
    (Nat.card ((d : Fin m) × piece a b n m d) : ℤ) =
    ∑ d ∈ range m, coeff m (flank d) * coeff (n-m) (rows a (b+d)) := by
  rw [Nat.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro d _
  simp only [piece,Nat.card_prod,flank,rows,coeff_mk,if_pos d.isLt,Nat.cast_mul,mul_comm]

lemma row_count (a b n : ℕ) :
    coeff n (rows (a+1) b) - coeff n (rows a b) =
    ∑ m ∈ range (n+1), ∑ d ∈ range m,
      coeff m (flank d) * coeff (n-m) (rows a (b+d)) := by
  have e : Nat.card (Row (a+1) b n) = Nat.card (Row a b n) + Nat.card (Pieces a b n) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.ofBijective _ (joined a b n)).symm
  simp only [rows,coeff_mk,e,Nat.cast_add,add_sub_cancel_left]
  rw [Pieces,Nat.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun m _ => by simpa only [rows,coeff_mk] using pieces_count a b n m

lemma rows_step : Step flank rows := by
  intro a b k
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub,map_sub,row_count,map_sum,sub_eq_zero]
  simp_rw [mul_comm (rows _ _) (flank _), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_comm (s := range k)]
  apply sum_congr rfl
  intro m hm
  have mk := mem_range.mp hm
  refine sum_subset (range_mono (show m ≤ k by omega)) ?_
  intro d _ h
  have md : ¬ d < m := fun he => h (mem_range.mpr he)
  simp [flank,md]

end MarkedTails

namespace MarkedTails
open PowerSeries Finset

def Outside (n c : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ {i j k}, i < j → j < k → k < n → c ≤ f i → f j = 0 → c ≤ f k → False

def BorderWord (n c : ℕ) (f : ℕ → ℕ) : Prop :=
  Layout n f ∧ Borders (cut n) f c 0

def Internal (n c : ℕ) (f : ℕ → ℕ) : Prop :=
  (BorderWord (n+1) c f ∧ Outside (n+1) c f) ∧ f 0 ≠ 0 ∧ f n ≠ 0

noncomputable def mass (P : (ℕ → ℕ) → Prop) : ℤ := Nat.card {f // P f}

lemma mass_split {P : (ℕ → ℕ) → Prop} (h : Finite {f // P f}) (Q : (ℕ → ℕ) → Prop) :
    mass P = mass (fun f => P f ∧ Q f) + mass (fun f => P f ∧ ¬ Q f) := by
  classical
  let q (f : {f // P f}) := Q f.val
  let e : {f // P f ∧ Q f} ≃ {f : {f // P f} // q f} :=
    ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
      fun f => ⟨f.val.val,f.val.property,f.property⟩,fun _ => rfl,fun _ => rfl⟩
  let d : {f // P f ∧ ¬Q f} ≃ {f : {f // P f} // ¬ q f} :=
    ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
      fun f => ⟨f.val.val,f.val.property,f.property⟩,fun _ => rfl,fun _ => rfl⟩
  unfold mass
  rw [Nat.card_congr e,Nat.card_congr d,← Nat.cast_add,← Nat.card_sum,Nat.card_congr (Equiv.sumCompl q)]

lemma mass_congr {P Q : (ℕ → ℕ) → Prop} (h : ∀ f, P f ↔ Q f) : mass P = mass Q :=
  congrArg mass (funext fun f => propext (h f))

lemma finite_sub {P : (ℕ → ℕ) → Prop} (n : ℕ) (hp : ∀ f, P f → Layout n f) :
    Finite {f // P f} := by
  letI := finiteLayouts n
  exact Finite.of_injective (fun f : {f // P f} => (⟨f.val,hp f.val f.property⟩ : {f // Layout n f}))
    (fun _ _ e => Subtype.ext (congrArg (fun p : {f // Layout n f} => p.val) e))

variable {n a b c : ℕ} {f : ℕ → ℕ}

lemma BorderWord.nonfinal (p : BorderWord (n+1) c f) (he : f n ≠ n) :
    Outside (n+1) c f := by
  intro i j k ij jk kn ci jz ck
  have kn' : k ≤ n := by omega
  obtain ⟨r,hr,er⟩ := p.1.onto n (by omega)
  have rn : r < n := by
    by_contra! h
    have : r = n := by omega
    subst r;omega
  have bound := p.1.lt k kn
  have low : f n < c := by
    by_contra! h
    have := p.2.high (i := r) (j := n) hr (show n < n+1 by omega) rn (by omega) h
    have := p.1.lt n (by omega)
    omega
  have ht : k < n := by
    by_contra! h
    have : k = n := by omega
    subst k;omega
  have jn : f j < f n := by
    have hne : f j ≠ f n := fun h => (jk.trans ht).ne (p.1.inj h)
    omega
  exact p.2.upper (i := i) (j := j) (k := k) (l := n)
    (by unfold cut;omega) (by unfold cut;omega) kn (by unfold cut;omega) ij jk ht ci ck jn low

lemma BorderWord.last_iff (hc : c ≤ n) :
    BorderWord (n+1) c f ∧ f n = n ↔ BorderWord n c f := by
  constructor
  · rintro ⟨⟨w,h⟩,he⟩
    exact ⟨w.trim he,h.subset (fun i hi => show i < n+1 from Nat.lt_succ_of_lt hi)⟩
  · rintro ⟨w,h⟩
    exact ⟨w.end_cap h (Nat.zero_le n),w.tail n le_rfl⟩

lemma BorderWord.external_last (hc : c ≤ n) (hn : 0 < n) :
    (BorderWord (n+1) c f ∧ Outside (n+1) c f) ∧ f n = n ↔
    Layout n f ∧ Borders (cut n) f c 1 := by
  constructor
  · rintro ⟨⟨p,out⟩,e⟩
    obtain ⟨w,h⟩ := (last_iff hc).mp ⟨p,e⟩
    refine ⟨w,⟨h.toClean,h.high,?_,?_,h.upper,?_⟩⟩
    · intro i j hi hj ij li lj
      have := w.inj (show f i = f j by omega)
      omega
    · intro i j hi hj ij ci lj
      exact out ij hj (by omega) ci (by omega) (by omega)
    · intro i j k l hi hj hk hl ij jk kl bi ik fj fl
      have := w.inj (show f j = f l by omega)
      omega
  · rintro ⟨w,h⟩
    have p : BorderWord n c f :=
      ⟨w,⟨h.toClean,h.high,fun _ _ _ h' => (Nat.not_lt_zero _ h').elim,
        fun _ _ _ _ h' => (Nat.not_lt_zero _ h').elim,h.upper,
        fun _ _ _ _ _ _ _ _ _ h' => (Nat.not_lt_zero _ h').elim⟩⟩
    obtain ⟨hh,e⟩ := (last_iff hc).mpr p
    refine ⟨⟨hh,?_⟩,e⟩
    intro i j k ij jk kn ci jz ck
    exact h.order (i := i) (j := j) (by unfold cut;omega) (by unfold cut;omega) ij ci (by omega)

lemma outside_count (hc : c ≤ n) (hn : 0 < n) :
    mass (fun f => BorderWord (n+1) c f ∧ Outside (n+1) c f) =
      mass (BorderWord (n+1) c) - mass (BorderWord n c) +
      mass (fun f => Layout n f ∧ Borders (cut n) f c 1) := by
  have w1 := mass_split (P := BorderWord (n+1) c) (finite_sub _ (fun _ h => h.1))
    (fun f => f n = n)
  have w2 := mass_split (P := fun f => BorderWord (n+1) c f ∧ Outside (n+1) c f)
    (finite_sub _ (fun _ h => h.1.1)) (fun f => f n = n)
  have shift : mass (fun f => (BorderWord (n+1) c f ∧ Outside (n+1) c f) ∧ ¬f n = n) =
      mass (fun f => BorderWord (n+1) c f ∧ ¬f n = n) :=
    mass_congr fun f => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.1.nonfinal h.2⟩,h.2⟩⟩
  rw [mass_congr (fun _ => BorderWord.last_iff hc)] at w1
  rw [mass_congr (fun _ => BorderWord.external_last hc hn),shift] at w2
  rw [w1,w2];ring

end MarkedTails

namespace MarkedTails

variable {n c z : ℕ} {f g : ℕ → ℕ}

def hole (n z i : ℕ) := i < n ∧ i ≠ z

lemma Borders.returnZero (e : z = 0 ∨ z = n) (w : Layout (n+1) g) (hz : g z = 0)
    (p : Borders (hole (n+1) z) g (c+1) 0) :
    Borders (cut (n+1)) g (c+1) 0 := by
  have nz {i} (hi : 0 < g i) : i ≠ z := fun h => by subst i;omega
  have middle {i j k} (ij : i < j) (jk : j < k) (hk : cut (n+1) k) : j ≠ z := by
    unfold cut at hk;omega
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i j k l hi hj hk hl ij jk kl ji il lk
    exact p.four ⟨hi,nz (by omega)⟩ ⟨hj,middle ij jk hk⟩ ⟨hk,nz (by omega)⟩
      ⟨hl,nz (by omega)⟩ ij jk kl ji il lk
  · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
    exact p.six ⟨hi,nz (by omega)⟩ ⟨hj,middle ij jk hk⟩ ⟨hk,nz (by omega)⟩
      ⟨hl,nz (by omega)⟩ ⟨hu,nz (by omega)⟩ ⟨hv,nz (by omega)⟩
      ij jk kl lu uv jl lv vi ik ku
  · intro i j hi hj ij ci cj
    exact p.high ⟨hi,nz (by omega)⟩ ⟨hj,nz (by omega)⟩ ij ci cj
  · intro i j hi hj ij li lj;omega
  · intro i j hi hj ij ci lj;omega
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc
    exact p.upper ⟨hi,nz (by omega)⟩ ⟨hj,middle ij jk hk⟩ ⟨hk,nz (by omega)⟩
      ⟨hl,nz (by omega)⟩ ij jk kl ci ck jl lc
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl;omega

lemma outside_end (e : z = 0 ∨ z = n) (w : Layout (n+1) g) (hz : g z = 0) :
    Outside (n+1) (c+1) g := by
  intro i j k ij jk kn ci jz ck
  have := w.inj (jz.trans hz.symm)
  omega

def omitAt (z i : ℕ) := if i < z then i else i+1

lemma omitted (h : z ≤ n) : OrdList n (hole (n+1) z) (omitAt z) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi;unfold hole omitAt;split <;> omega
  · rintro i ⟨hi,ne⟩
    by_cases iz : i < z
    · exact ⟨i,by omega,if_pos iz⟩
    exact ⟨i-1,by omega,by unfold omitAt;split <;>omega⟩
  · intro i j ij _;unfold omitAt;split_ifs <;> omega

def addMin (z : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i = z then 0 else f (if i < z then i else i-1) + 1

lemma inserted (z : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    addMin z f (omitAt z i) = f i + 1 := by
  unfold addMin omitAt
  split_ifs <;> simp_all <;> omega

lemma minMatch (h : z ≤ n) (t : ∀ i, i < n → g (omitAt z i) = f i + 1) :
    Borders (cut n) f c 0 ↔ Borders (hole (n+1) z) g (c+1) 0 := by
  have p := omitted h
  have e : Match (cut n) (hole (n+1) z) f g (omitAt z) := by
    refine ⟨fun hi => p.inside _ hi,fun hi => p.covers _ hi,
      fun hi hj => (p.reflect hi hj).symm,?_⟩
    intro i j hi hj
    rw [t i hi,t j hj];omega
  exact e.borders_iff (fun i hi => by rw [t i hi];omega) (fun _ _ => by omega)

lemma insert_min (p : BorderWord n c f) (e : z = 0 ∨ z = n) :
    BorderWord (n+1) (c+1) (addMin z f) ∧ addMin z f z = 0 := by
  have le : z ≤ n := by omega
  have w : Layout (n+1) (addMin z f) := by
    apply Layout.of_local
    · intro i hi
      unfold addMin;split_ifs <;> first | omega |
        (have := p.1.lt i (by omega);omega) | (have := p.1.lt (i-1) (by omega);omega)
    · intro i j hi hj he
      unfold addMin at he
      split_ifs at he <;> first | omega | (have := p.1.inj (Nat.succ.inj he);omega)
    · intro i hi
      rw [addMin,if_neg (by omega),if_neg (by omega),p.1.tail _ (by omega)]
      omega
  have h0 : addMin z f z = 0 := by simp [addMin]
  exact ⟨⟨w,Borders.returnZero e w h0 ((minMatch le (fun i _ => inserted z f i)).mp p.2)⟩,h0⟩

lemma remove_min (p : BorderWord (n+1) (c+1) g) (e : z = 0 ∨ z = n) (hz : g z = 0) :
    ∃ f, BorderWord n c f ∧ addMin z f = g := by
  have h : z ≤ n := by omega
  let f i := g (omitAt z i)-1
  have t (i : ℕ) : g (omitAt z i) = f i + 1 := by
    have hn : g (omitAt z i) ≠ 0 := by
      intro hh
      have := p.1.inj (hh.trans hz.symm)
      unfold omitAt at this;split at this <;> omega
    dsimp [f];omega
  have w : Layout n f := by
    apply Layout.of_local
    · intro i hi
      have := p.1.lt _ ((omitted h).inside _ hi).1
      rw [t] at this
      omega
    · intro i j hi hj he
      have := p.1.inj (show g (omitAt z i) = g (omitAt z j) by rw [t,t,he])
      unfold omitAt at this;split_ifs at this <;> omega
    · intro i hi
      have hh := t i
      rw [omitAt,if_neg (by omega),p.1.tail _ (by omega)] at hh
      omega
  refine ⟨f,⟨w,(minMatch h (fun i _ => t i)).mpr (p.2.subset (fun i hi => hi.1))⟩,?_⟩
  funext i
  by_cases he : i = z
  · subst i;simp [addMin,hz]
  obtain ⟨j,hj⟩ : ∃ j, i = omitAt z j := by
    by_cases hl : i < z
    · exact ⟨i,by simp [omitAt,hl]⟩
    exact ⟨i-1,by unfold omitAt;split <;>omega⟩
  rw [hj,inserted,t]

lemma endpoint_count (e : z = 0 ∨ z = n) :
    mass (fun f => BorderWord (n+1) (c+1) f ∧ f z = 0) = mass (BorderWord n c) := by
  let lift : {f // BorderWord n c f} →
      {g // BorderWord (n+1) (c+1) g ∧ g z = 0} := fun f => ⟨_,insert_min f.property e⟩
  have h : Function.Bijective lift := by
    constructor
    · intro i j h
      have eq : addMin z i.val = addMin z j.val :=
        congrArg (fun g : {g // BorderWord (n+1) (c+1) g ∧ g z = 0} => g.val) h
      apply Subtype.ext
      funext k
      have := congrFun eq (omitAt z k)
      rw [inserted,inserted] at this
      omega
    · rintro ⟨g,hg,hz⟩
      obtain ⟨f,hf,he⟩ := remove_min hg e hz
      exact ⟨⟨f,hf⟩,Subtype.ext he⟩
  unfold mass
  rw [Nat.card_congr (Equiv.ofBijective lift h)]

end MarkedTails

namespace MarkedTails
open PowerSeries Finset

lemma middle_count {n c : ℕ} (hn : 0 < n) :
    mass (Internal n (c+1)) =
    mass (fun f => BorderWord (n+1) (c+1) f ∧ Outside (n+1) (c+1) f) -
      2 * mass (BorderWord n c) := by
  let P (f : ℕ → ℕ) := BorderWord (n+1) (c+1) f ∧ Outside (n+1) (c+1) f
  have v := mass_split (P := P) (finite_sub (n+1) (fun _ h => h.1.1)) (fun f => f 0 = 0)
  have w := mass_split (P := fun f => P f ∧ f 0 ≠ 0)
    (finite_sub (n+1) (fun _ h => h.1.1.1)) (fun f => f n = 0)
  have u : mass (fun f => P f ∧ f 0 = 0) = mass (BorderWord n c) := by
    rw [← endpoint_count (z := 0) (.inl rfl)]
    exact mass_congr fun f => ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,outside_end (.inl rfl) h.1.1 h.2⟩,h.2⟩⟩
  have t : mass (fun f => (P f ∧ f 0 ≠ 0) ∧ f n = 0) = mass (BorderWord n c) := by
    rw [← endpoint_count (z := n) (.inr rfl)]
    apply mass_congr
    intro f
    constructor
    · exact fun h => ⟨h.1.1.1,h.2⟩
    rintro ⟨h,e⟩
    exact ⟨⟨⟨h,outside_end (.inr rfl) h.1 e⟩,fun he => hn.ne (h.1.inj (he.trans e.symm))⟩,e⟩
  have r : mass (fun f => (P f ∧ f 0 ≠ 0) ∧ f n ≠ 0) = mass (Internal n (c+1)) :=
    mass_congr fun _ => and_assoc
  change _ = mass P - _
  rw [v,w,u,t,r];ring

noncomputable def internal (a : ℕ) : PS :=
  PowerSeries.mk fun n => mass (Internal (a+n) (n+1))

lemma oneRow (n : ℕ) :
    coeff (n+1) (rows 0 0) = coeff n (rows 1 0) := by
  simp only [rows,coeff_mk]
  change mass (BorderWord (0+0+(n+1)) (0+(n+1))) =
    mass (BorderWord (1+0+n) (0+n))
  rw [show 1+0+n = n+1 by omega]
  simp only [Nat.zero_add]
  apply mass_congr
  intro f
  have iff (c : ℕ) (hc : n ≤ c) :
      BorderWord (n+1) c f ↔ Layout (n+1) f ∧ Clean (cut (n+1)) f := by
    refine ⟨fun h => ⟨h.1,h.2.toClean⟩,?_⟩
    rintro ⟨w,h⟩
    have single {i j} (hi : cut (n+1) i) (hj : cut (n+1) j) (ij : i < j)
        (ci : c ≤ f i) (cj : c ≤ f j) : False := by
      have := w.lt _ hi
      have := w.lt _ hj
      exact ij.ne (w.inj (by omega))
    refine ⟨w,h,?_,?_,?_,?_,?_⟩
    · intro i j hi hj ij ci cj;exact (single hi hj ij ci cj).elim
    · intro i j hi hj ij li lj;omega
    · intro i j hi hj ij ci lj;omega
    · intro i j k l hi hj hk hl ij jk kl ci ck jl lc;exact single hi hk (ij.trans jk) ci ck
    · intro i j k l hi hj hk hl ij jk kl bi ik fj fl;omega
  rw [iff _ (by omega),iff _ (by omega)]

lemma uniqueCaps (a : ℕ) : coeff 0 (rows a 0) = 1 := by
  have w : BorderWord a 0 id := by
    refine ⟨⟨fun _ hi => hi,Function.injective_id,fun _ _ => rfl⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
    · intro i j k l _ _ _ _ ij _ _ ji; exact (lt_asymm ij ji).elim
    · intro i j k l u v _ _ _ _ _ _ ij jk kl lu uv _ _ vi; exact (lt_asymm
        (ij.trans (jk.trans (kl.trans (lu.trans uv)))) vi).elim
    · intro i j _ _ ij _ _;exact ij
    · intro i j _ _ _ hi;omega
    · intro i j _ _ _ _ hj;omega
    · intro i j k l _ _ _ _ _ _ _ _ _ _ hl;omega
    · intro i j k l _ _ _ _ _ _ _ _ _ hj;omega
  letI : Unique (Row a 0 0) := by
    refine ⟨⟨⟨id,w⟩⟩,?_⟩
    intro p
    apply Subtype.ext
    funext i
    change p.val i = i
    have h : OrdList a (cut a) p.val := by
      refine ⟨p.property.1.lt,fun j hj => p.property.1.onto _ hj,?_⟩
      intro i j ij hj
      exact p.property.2.high (i := i) (j := j) (ij.trans hj) hj ij (Nat.zero_le _) (Nat.zero_le _)
    have q : OrdList a (cut a) id :=
      ⟨fun _ hi => hi,fun j hj => ⟨j,hj,rfl⟩,fun _ _ ij _ => ij⟩
    by_cases hi : i < a
    · exact h.unique q hi
    exact p.property.1.tail _ (by omega)
  simp [rows,Nat.card_unique]

lemma initial_series : rows 0 0 = 1+X*rows 1 0 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [uniqueCaps,map_add,coeff_zero_X_mul];simp
  | succ n => rw [oneRow,map_add,coeff_succ_X_mul];simp

lemma internal_coeff (a n : ℕ) :
    coeff n (internal (a+1)) =
    coeff (n+1) (rows (a+1) 0) - coeff (n+1) (rows a 0) - coeff n (rows (a+1) 0) := by
  have e := congrArg (coeff n) (rows_step.slide flank_low row_symm a 0)
  have st : mass (fun f => Layout (a+1+n) f ∧ Borders (cut (a+1+n)) f (n+1) 1) =
      coeff n (rows (a+1) 0) := by
    rw [e,rows,coeff_mk]
    change _ = mass (fun f => Layout (a+1+n) f ∧ Borders (cut (a+1+n)) f (1+n) 1)
    rw [Nat.add_comm 1 n]
  rw [internal,coeff_mk,middle_count (by omega),outside_count (by omega) (by omega),st]
  have key (b k : ℕ) : coeff k (rows b 0) = mass (BorderWord (b+k) k) := by
    rw [rows,coeff_mk]
    change mass (BorderWord (b+0+k) (0+k)) = _
    simp only [Nat.zero_add,Nat.add_zero]
  simp only [key]
  rw [show a+1+n+1 = a+1+(n+1) by omega,show a+(n+1) = a+1+n by omega]
  ring

end MarkedTails

namespace MarkedTails
open PowerSeries Finset

lemma internal_series (a : ℕ) :
    X * internal (a+1) = rows (a+1) 0 - rows a 0 - X * rows (a+1) 0 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [map_sub,coeff_zero_X_mul,uniqueCaps];ring
  | succ n => rw [coeff_succ_X_mul,map_sub,map_sub,coeff_succ_X_mul,internal_coeff]

lemma alone (n : ℕ) :
    mass (fun f => BorderWord (n+1) (n+1) f ∧ Outside (n+1) (n+1) f) =
      coeff (n+1) (rows 0 0) := by
  rw [rows,coeff_mk]
  change _ = mass (BorderWord (0+0+(n+1)) (0+(n+1)))
  simp only [Nat.zero_add]
  apply mass_congr
  intro f
  refine ⟨And.left,fun w => ⟨w,?_⟩⟩
  intro i j k ij jk kn ci jz ck
  exact not_le.mpr (w.1.lt k kn) ck

lemma alone_series :
    X * (internal 0 + 2 * (rows 0 0 - 1)) = rows 0 0 - 1 - X := by
  have empty : coeff 0 (internal 0) = 0 := by
    haveI : IsEmpty {f // Internal (0+0) (0+1) f} := by
      refine ⟨fun f => ?_⟩
      have h : f.val 0 < 1 := f.property.1.1.1.lt 0 (by decide)
      exact f.property.2.1 (by omega)
    simp [internal,mass]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [coeff_zero_X_mul,map_sub,uniqueCaps];simp
  | succ n =>
    rw [coeff_succ_X_mul,map_add,two_mul,map_add,map_sub,map_sub,map_sub]
    cases n with
    | zero => rw [empty,oneRow,uniqueCaps,uniqueCaps];simp
    | succ n =>
      rw [internal,coeff_mk,Nat.zero_add,middle_count (by omega),alone]
      change coeff (n+1+1) (rows 0 0) - 2 * mass (BorderWord (n+1) (n+1)) + _ = _
      have he : mass (BorderWord (n+1) (n+1)) = coeff (n+1) (rows 0 0) := by
        rw [rows,coeff_mk]
        change _ = mass (BorderWord (0+0+(n+1)) (0+(n+1)))
        simp
      rw [he]
      simp [coeff_X]
      ring

noncomputable def ordinary (a : ℕ) : PS :=
  if a=0 then rows 0 0 - 1 else rows a 0

noncomputable def shifted : PS := PowerSeries.mk fun i => coeff (i+1) (rows 1 0)

lemma shift_series : X * shifted = rows 1 0 - 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [coeff_zero_X_mul,map_sub,uniqueCaps];simp
  | succ n => rw [coeff_succ_X_mul,map_sub,shifted,coeff_mk];simp

lemma ratio (a : ℕ) :
    rows 1 0 * internal a = (shifted - 2 * rows 1 0) * ordinary a := by
  cases a with
  | zero =>
    rw [ordinary,if_pos rfl]
    exact noCaps _ _ _ _ initial_series shift_series alone_series
  | succ a =>
    rw [ordinary,if_neg (Nat.succ_ne_zero _)]
    apply X_mul_cancel
    have e := rows_step.geometric flank_low row_symm a
    rw [initial_series] at e
    rw [mul_left_comm X,internal_series]
    linear_combination e - rows (a+1) 0 * shift_series

end MarkedTails
namespace MarkedTails
open OMA.S_oeis_a022558
variable {n k : ℕ} {f : ℕ → ℕ}
def Avoid (n : ℕ) (f : ℕ → ℕ) (p : Fin k → ℕ) : Prop :=
  ¬ ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i < n) ∧
    ∀ i j, f (a i) < f (a j) ↔ p i < p j

def readP (p : Equiv.Perm (Fin n)) (i : ℕ) := if h : i < n then (p ⟨i,h⟩).val else i

lemma read_at (p : Equiv.Perm (Fin n)) (i : Fin n) : readP p i = (p i).val := by
  simp [readP]

lemma read_lt (p : Equiv.Perm (Fin n)) {i} (hi : i < n) : readP p i < n := by
  simp [readP,hi]

lemma read_inj (p : Equiv.Perm (Fin n)) : Function.Injective (readP p) := by
  intro i j he
  by_cases hi : i < n <;> by_cases hj : j < n
  · simp only [readP,dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (p.injective (Fin.ext he))
  · rw [show readP p j = j by simp [readP,hj]] at he
    have := read_lt p hi
    omega
  · rw [show readP p i = i by simp [readP,hi]] at he
    have := read_lt p hj
    omega
  · simpa [readP,hi,hj] using he

lemma read_surj (p : Equiv.Perm (Fin n)) : Function.Surjective (readP p) := by
  intro i
  by_cases hi : i < n
  · exact ⟨(p.symm ⟨i,hi⟩).val,by rw [read_at,p.apply_symm_apply]⟩
  exact ⟨i,by simp [readP,hi]⟩

lemma read_avoid (p : Equiv.Perm (Fin n)) (b : Fin k → ℕ) :
    Avoid n (readP p) b ↔ AvoidsPattern p b := by
  constructor
  · intro h
    rintro ⟨a,ha⟩
    apply h
    refine ⟨fun i => (a i).val,fun i j e => a.strictMono e,fun i => (a i).isLt,?_⟩
    intro i j
    rw [read_at, read_at]
    exact ha i j
  · intro h
    rintro ⟨a,hm,hb,he⟩
    apply h
    let t : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono (fun i => ⟨a i,hb i⟩)
      (fun _ _ hij => hm hij)
    refine ⟨t,?_⟩
    intro i j
    have hh := he i j
    simp only [readP,dif_pos (hb i),dif_pos (hb j)] at hh
    exact hh


lemma clean_avoid : Clean (cut n) f ↔ Avoid n f ![2,1,4,3] ∧ Avoid n f ![4,1,5,2,6,3] := by
  constructor
  · intro h
    constructor
    · rintro ⟨p,hp,hn,e⟩
      exact h.four (i := p 0) (j := p 1) (k := p 2) (l := p 3)
        (hn _) (hn _) (hn _) (hn _)
        (hp (by decide)) (hp (by decide)) (hp (by decide))
        ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
    · rintro ⟨p,hp,hn,e⟩
      exact h.six (i := p 0) (j := p 1) (k := p 2) (l := p 3) (u := p 4) (v := p 5)
        (hn _) (hn _) (hn _) (hn _) (hn _) (hn _)
        (hp (by decide)) (hp (by decide)) (hp (by decide)) (hp (by decide)) (hp (by decide))
        ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
        ((e _ _).mpr (by decide)) ((e _ _).mpr (by decide))
  · rintro ⟨a,b⟩
    constructor
    · intro i j k l hi hj hk hl ij jk kl ji il lk
      apply a
      refine ⟨![i,j,k,l],?_,?_,?_⟩
      · rw [Fin.strictMono_iff_lt_succ]
        intro t;fin_cases t <;> assumption
      · intro t;fin_cases t <;> assumption
      · intro s t;fin_cases s <;> fin_cases t <;> simp <;> omega
    · intro i j k l u v hi hj hk hl hu hv ij jk kl lu uv jl lv vi ik ku
      apply b
      refine ⟨![i,j,k,l,u,v],?_,?_,?_⟩
      · rw [Fin.strictMono_iff_lt_succ]
        intro t;fin_cases t <;> assumption
      · intro t;fin_cases t <;> assumption
      · intro s t;fin_cases s <;> fin_cases t <;> simp <;> omega

lemma read_clean (p : Equiv.Perm (Fin n)) :
    Clean (cut n) (readP p) ↔ AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] := by
  rw [clean_avoid,read_avoid,read_avoid]

lemma read_layout (p : Equiv.Perm (Fin n)) : Layout n (readP p) :=
  ⟨fun _ h => read_lt p h,read_inj p,fun _ h => by simp [readP,not_lt.mpr h]⟩

lemma finiteTransfer (P : (ℕ → ℕ) → Prop) (Q : Equiv.Perm (Fin n) → Prop)
    (w : ∀ f, P f → Layout n f) (e : ∀ p, P (readP p) ↔ Q p) :
    mass P = (Nat.card {p // Q p} : ℤ) := by
  let F : {p // Q p} → {f // P f} := fun p => ⟨readP p.val,(e p.val).mpr p.property⟩
  have h : Function.Bijective F := by
    constructor
    · intro p q he
      apply Subtype.ext
      ext i
      have hh : readP p.val i = readP q.val i := congrFun (congrArg Subtype.val he) i
      simpa only [read_at] using hh
    · rintro ⟨f,h⟩
      have hw := w _ h
      let t (i : Fin n) : Fin n := ⟨f i,hw.lt i i.isLt⟩
      have hi : Function.Injective t := fun _ _ he => Fin.ext (hw.inj (congrArg Fin.val he))
      let p := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi)
      have eq : readP p = f := by
        funext i
        by_cases hn : i < n
        · rw [readP,dif_pos hn];rfl
        rw [readP,dif_neg hn,hw.tail i (by omega)]
      exact ⟨⟨p,(e p).mp (by rw [eq];exact h)⟩,Subtype.ext eq⟩
  unfold mass
  rw [Nat.card_congr (Equiv.ofBijective F h)]

lemma rows_avoid (n : ℕ) : PowerSeries.coeff n (rows 0 0) =
    (Nat.card {p : Equiv.Perm (Fin n) //
      AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3]} : ℤ) := by
  rw [rows,PowerSeries.coeff_mk]
  change mass (BorderWord (0+0+n) (0+n)) = _
  simp only [Nat.zero_add]
  apply finiteTransfer _ _ (fun _ w => w.1)
  intro p
  rw [← read_clean]
  constructor
  · exact fun h => h.2.toClean
  intro h
  have hp := read_layout p
  refine ⟨hp,h,?_,?_,?_,?_,?_⟩
  · intro i j hi hj ij ci cj;exact (not_le.mpr (hp.lt _ hi) ci).elim
  · intro i j hi hj ij li lj;omega
  · intro i j hi hj ij ci lj;omega
  · intro i j k l hi hj hk hl ij jk kl ci ck jl lc;exact not_le.mpr (hp.lt _ hi) ci
  · intro i j k l hi hj hk hl ij jk kl bi ik fj fl;omega

end MarkedTails

namespace MarkedTails
open OMA.S_oeis_a022558

structure Shape (k m w : ℕ) (f : ℕ → ℕ) : Prop where
  layout : Layout (k+1+m) f
  clean : Clean (cut (k+1+m)) f
  last : f (k+m) = k
  order : ∀ i j, i < j → f i < k → f j < k → f i < f j
  gap : ∀ i, f i < k → k < f (i+1)
  start : k < f 0
  width : w ≤ k+1+m
  inc : ∀ i j, i < j → j < w → f i < f j

def FinShape (k m w : ℕ) (p : Equiv.Perm (Fin (k+1+m))) :=
  AvoidsPattern p ![2,1,4,3] ∧ AvoidsPattern p ![4,1,5,2,6,3] ∧
  (∀ i : Fin (k+1+m), i.val=k+m → (p i).val=k) ∧
  (∀ i j : Fin (k+1+m), i < j → (p i).val < k → (p j).val < k → p i < p j) ∧
  (∀ i j : Fin (k+1+m), j.val = i.val+1 → (p i).val < k → k ≤ (p j).val) ∧
  (∀ i : Fin (k+1+m), i.val = 0 → k ≤ (p i).val) ∧
  (∀ i : Fin (k+1+m), i.val+2 = k+1+m → k ≤ (p i).val) ∧
  w ≤ k+1+m ∧ ∀ i j : Fin (k+1+m), i < j → j.val < w → p i < p j

variable {k m w : ℕ} {p : Equiv.Perm (Fin (k+1+m))} {f : ℕ → ℕ}
lemma first_e (hm : 1 ≤ m)
    (hl : ∀ i, i.val = k+m → (p i).val = k)
    (hf : ∀ i, i.val = 0 → k ≤ (p i).val) :
    k < readP p 0 := by
  let z : Fin (k+1+m) := ⟨0,by omega⟩
  change k < readP p z.val
  rw [read_at]
  have h := hf z rfl
  by_contra! hh
  have he := p.injective (Fin.ext ((le_antisymm hh h).trans (hl ⟨k+m,by omega⟩ rfl).symm))
  have : (0 : ℕ) = k+m := congrArg Fin.val he
  omega

lemma gap_e
    (hl : ∀ i, i.val = k+m → (p i).val = k)
    (hg : ∀ i j, j.val = i.val+1 → (p i).val < k → k ≤ (p j).val)
    (he : ∀ i, i.val+2 = k+1+m → k ≤ (p i).val) :
    ∀ i, readP p i < k → k < readP p (i+1) := by
  intro i hi
  by_cases h : i < k+1+m
  · rw [readP,dif_pos h] at hi
    by_cases h' : i+1 < k+1+m
    · rw [readP,dif_pos h']
      have hj := hg ⟨i,h⟩ ⟨i+1,h'⟩ rfl hi
      by_contra! hn
      have hh := p.injective (Fin.ext ((le_antisymm hn hj).trans (hl ⟨k+m,by omega⟩ rfl).symm))
      have : i+1 = k+m := congrArg Fin.val hh
      exact (not_le.mpr hi) (he _ (by simp;omega))
    rw [readP,dif_neg h'];omega
  rw [readP,dif_neg h] at hi;omega

lemma finiteShape (hk : 1 ≤ k) :
    mass (Shape k m w) = (Nat.card {p // FinShape k m w p} : ℤ) := by
  apply finiteTransfer _ _ (fun _ h => h.layout)
  intro p
  constructor
  · intro h
    obtain ⟨a,b⟩ := (read_clean _).mp h.clean
    refine ⟨a,b,?_,?_,?_,?_,?_,h.width,?_⟩
    · intro i he;rw [← read_at,he,h.last]
    · intro i j ij hi hj
      rw [← read_at] at hi hj
      have he := h.order _ _ (show i.val < j.val from ij) hi hj
      rw [read_at,read_at] at he;exact he
    · intro i j ij hi
      rw [← read_at] at hi
      rw [← read_at,ij];exact (h.gap _ hi).le
    · intro i hi;rw [← read_at,hi];exact h.start.le
    · intro i hi
      rw [← read_at]
      by_contra! hh
      have e := h.gap _ hh
      rw [show i.val+1 = k+m by omega,h.last] at e
      omega
    · intro i j ij hj
      have he := h.inc _ _ (show i.val < j.val from ij) hj
      rw [read_at,read_at] at he;exact he
  · rintro ⟨a,b,c,d,e,h,i,j,t⟩
    have hm : 1 ≤ m := by
      by_contra! hn
      have h0 := h ⟨0,by omega⟩ rfl
      have he := c ⟨k+m,by omega⟩ rfl
      have hc := (p ⟨0,by omega⟩).isLt
      have hh := p.injective (Fin.ext (show (p ⟨0,by omega⟩).val = (p ⟨k+m,by omega⟩).val by omega))
      have : 0 = k+m := congrArg Fin.val hh
      omega
    refine ⟨read_layout p,(read_clean _).mpr ⟨a,b⟩,?_,?_,gap_e c e i,first_e hm c h,j,?_⟩
    · simpa [readP,show k+m < k+1+m by omega] using c ⟨k+m,by omega⟩ rfl
    · intro r s rs lr ls
      have hs : s < k+1+m := by
        by_contra! hh
        rw [(read_layout p).tail s hh] at ls;omega
      have hr := rs.trans hs
      simp only [readP,dif_pos hr,dif_pos hs] at lr ls ⊢
      exact d ⟨r,hr⟩ ⟨s,hs⟩ rs lr ls
    · intro r s rs sw
      have hs := sw.trans_le j
      have hr := rs.trans hs
      simp only [readP,dif_pos hr,dif_pos hs]
      exact t ⟨r,hr⟩ ⟨s,hs⟩ rs sw

lemma Shape.below (h : Shape k m w f) {i} (hi : f i < k) :
    0 < i ∧ i+1 < k+m := by
  have zero := h.start
  have hg := h.gap i hi
  have hl := h.last
  by_cases he : i = 0
  · subst i;omega
  by_cases he' : k+1+m ≤ i
  · rw [h.layout.tail _ he'] at hi;omega
  by_cases e : i = k+m
  · rw [e] at hi;omega
  by_cases e' : i+1 = k+m
  · rw [e'] at hg;omega
  omega

lemma Shape.boundary (h : Shape k m w f) {x t r}
    (hx : f x = r) (hr : r+1 = k ∨ r+2 = k)
    (ht : t < x) (hi : k < f t) (least : ∀ i, i ≤ x → k < f i → f t ≤ f i) :
    Boundary f x (k+m) t := by
  have hl := h.last
  have xl := h.below (i := x) (by omega)
  refine ⟨h.layout.inj,ht,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i he he';apply least i he;omega
  · intro i j ij jy li lj
    have li' : f i < k := by
      by_contra! hh
      have := h.layout.inj (show f i = f (k+m) by omega)
      omega
    by_cases hj : f j < k
    · exact h.order i j ij li' hj
    omega
  · intro i j xi ij jy li lj
    have := h.order x i xi (by omega) (by omega)
    have := h.order i j ij (by omega) (by omega)
    omega

end MarkedTails

namespace MarkedTails

/-- k is the number of lows already used by position x, y the final index,
d either zero or one, and t the position of the least prefix high. -/
structure Stem (k w x y d t : ℕ) (f : ℕ → ℕ) : Prop where
  dx : x < y
  endval : f y = k+d
  xpos : f x + 1 = k
  left : ∀ i, i ≤ x → f i < k ∨ f t ≤ f i
  least : t < x
  top : f y < f t
  order : ∀ i j, i < j → j ≤ x → f i < k → f j < k → f i < f j
  gap : ∀ i, i < x → f i < k → f y < f (i+1)
  start : f y < f 0
  width : w ≤ x
  inc : ∀ i j, i < j → j < w → f i < f j

def Plain (k x y : ℕ) (f : ℕ → ℕ) :=
  ∀ i, x < i → i < y → k ≤ f i

def FreeGap (k x y d : ℕ) (f : ℕ → ℕ) :=
  x+1 < y ∧ (d = 1 → f (x+1) ≠ k ∧ f (y-1) ≠ k)

variable {k w x y d t : ℕ} {f : ℕ → ℕ}

lemma Stem.combine (e : Stem k w x y d t f) (wf : Layout (y+1) f) (hd : d ≤ 1)
    (p : Plain k x y f) (g : FreeGap k x y d f) (h : Clean (· ≤ y) f)
    (m : ℕ) (my : y = k+d+m) : Shape (k+d) m w f := by
  have hy := e.endval
  have hx := e.xpos
  have xy := e.dx
  have ty := e.top
  have first := e.start
  have free := g.1
  have low (i) (hi : f i < k+d) : i < y := by
    by_contra! hh
    rcases hh.eq_or_lt with he|he
    · subst i;omega
    rw [wf.tail i (by omega)] at hi;omega
  have left (i) (ix : i ≤ x) (hi : f i < k+d) : f i < k := by
    have := e.left i ix;omega
  have size : k+d+1+m = y+1 := by omega
  refine ⟨by rw [size];exact wf,?_,by rw [← my,hy],?_,?_,by omega,by have := e.width;omega,e.inc⟩
  · rw [size]
    convert h using 1
    funext i;apply propext;unfold cut;omega
  · intro i j ij hi hj
    by_cases jx : j ≤ x
    · exact e.order i j ij jx (left i (by omega) hi) (left j jx hj)
    have hj' := p j (by omega) (low j hj)
    by_cases ix : i ≤ x
    · have := left i ix hi;omega
    have hi' := p i (by omega) (low i hi)
    have := wf.inj (show f i = f j by omega)
    omega
  · intro i hi
    rcases lt_trichotomy i x with ix|ix|ix
    · have := e.gap i ix (left i ix.le hi);omega
    · subst i
      have l := p (x+1) (by omega) free
      have ne := fun he : f (x+1) = f y => free.ne (wf.inj he)
      by_contra! hn
      have e1 : f (x+1) ≠ f y := ne
      have := (g.2 (by omega)).1
      omega
    have ii := low i hi
    have l := p i ix ii
    have one : d = 1 := by omega
    have near := (g.2 one).2
    have iy : i+1 < y := by
      by_contra! hn
      rw [show y-1 = i by omega] at near
      omega
    have le := p (i+1) (by omega) iy
    have ni : f (i+1) ≠ f i := fun he => (Nat.succ_ne_self i) (wf.inj he)
    have ny : f (i+1) ≠ f y := fun he => iy.ne (wf.inj he)
    omega

lemma Shape.stem (hk : 0 < k) (hd : d ≤ 1) {m : ℕ} (h : Shape (k+d) m w f) :
    ∃ x t, Stem k w x (k+d+m) d t f ∧ Plain k x (k+d+m) f ∧ FreeGap k x (k+d+m) d f := by
  obtain ⟨x,_,hx⟩ := h.layout.onto (k-1) (by omega)
  have low := h.below (i := x) (by omega)
  have first := h.start
  have last := h.last
  let J := (Finset.range x).filter fun i => k+d < f i
  have nonempty : J.Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low.1,first⟩⟩
  obtain ⟨t,ht,hmin⟩ := J.exists_min_image f nonempty
  obtain ⟨tx,ty⟩ := Finset.mem_filter.mp ht
  have left (i) (ix : i ≤ x) : f i < k ∨ f t ≤ f i := by
    rcases ix.eq_or_lt with e|e
    · subst i;omega
    by_cases lt : f i < k+d
    · have := h.order i x e lt (by omega);omega
    have ne : f i ≠ f (k+d+m) := fun hh => (show i ≠ k+d+m by omega) (h.layout.inj hh)
    exact .inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,by omega⟩))
  refine ⟨x,t,⟨by omega,last,by omega,left,Finset.mem_range.mp tx,by omega,?_,?_,by omega,?_,h.inc⟩,
    ?_,low.2,?_⟩
  · intro i j ij _ li lj;exact h.order i j ij (by omega) (by omega)
  · intro i _ hi;have := h.gap i (by omega);omega
  · by_contra! hh
    have := h.inc 0 x low.1 hh
    omega
  · intro i xi iy
    by_contra! hi
    have := h.order x i xi (by omega) (by omega)
    omega
  · intro one
    have := h.gap x (by omega)
    refine ⟨by omega,?_⟩
    intro he
    have hh := h.gap (k+d+m-1) (by omega)
    rw [show k+d+m-1+1 = k+d+m by omega] at hh
    omega

end MarkedTails

namespace MarkedTails

/-- The template includes the kth low at x, the minimum high k+1 in the
prefix and a sorted run of a larger suffix highs just before its final low. -/
structure Pattern (k w x a t : ℕ) (u : ℕ → ℕ) : Prop where
  layout : Layout (x+1+a+1) u
  stem : Stem k w x (x+1+a) 0 t u
  least : u t = k+1
  clean : Clean (cut (x+1+a+1)) u
  high : ∀ i, i < a → k+1 ≤ u (x+1+i)
  sorted : ∀ i j, i < j → j < a → u (x+1+i) < u (x+1+j)

def liftRank (k d s i : ℕ) :=
  if i < k then i else if i = k then k+d else i+s

def lowRank (k d i : ℕ) := if i < d then k+i else k+i+1

def expandRank (k d s x : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  if i < s then lowRank k d i else u (x+1+(i-s)) + s

def weave (k d s x a : ℕ) (u g : ℕ → ℕ) (i : ℕ) :=
  if i ≤ x then liftRank k d s (u i) else
    if i < x+1+a+s then expandRank k d s x u (g (i-x-1)) else
    if i = x+1+a+s then k+d else i

variable {k w x a t d s : ℕ} {u f g : ℕ → ℕ}

lemma lift_mono (k : ℕ) (hd : d ≤ s) : StrictMono (liftRank k d s) := by
  intro i j ij;unfold liftRank;split_ifs <;> omega

lemma Pattern.inc (p : Pattern k w x a t u) (d s : ℕ)
    {i j} (ij : i < j) (hj : j < a+s) :
    expandRank k d s x u i < expandRank k d s x u j := by
  unfold expandRank
  split_ifs
  · unfold lowRank;split_ifs <;> omega
  · have := p.high (j-s) (by omega)
    unfold lowRank;split <;> omega
  · omega
  · have := p.sorted (i-s) (j-s) (by omega) (by omega)
    omega

lemma Pattern.range (p : Pattern k w x a t u) (hd : d ≤ s)
    {i} (hi : i < a+s) :
    k ≤ expandRank k d s x u i ∧ expandRank k d s x u i ≠ k+d ∧
    expandRank k d s x u i < x+1+a+s+1 ∧
    (k+1+s ≤ expandRank k d s x u i ↔ s ≤ i) := by
  have h := p.layout.lt t (by have := p.stem.least;omega)
  rw [p.least] at h
  unfold expandRank
  split
  · unfold lowRank;split <;> omega
  · have := p.high (i-s) (by omega)
    have := p.layout.lt (x+1+(i-s)) (by omega)
    have hn : u (x+1+(i-s)) ≠ k := by omega
    have hl : u (x+1+(i-s)) ≠ u (x+1+a) :=
      fun e => (show x+1+(i-s) ≠ x+1+a by omega) (p.layout.inj e)
    rw [p.stem.endval] at hl
    have hh : u (x+1+(i-s)) < x+1+a+1 := p.layout.lt _ (by omega)
    -- The maximum value can itself occupy a cap.
    omega

lemma Pattern.disjoint (p : Pattern k w x a t u) (hd : d ≤ s)
    {i j} (hi : i ≤ x) (hj : j < a+s) :
    liftRank k d s (u i) ≠ expandRank k d s x u j := by
  have := p.stem.left _ hi
  have ht := p.least
  unfold expandRank
  split
  · unfold liftRank lowRank;split_ifs <;> omega
  have hne : u i ≠ u (x+1+(j-s)) := fun eq =>
    (show i ≠ x+1+(j-s) by omega) (p.layout.inj eq)
  have := p.high (j-s) (by omega)
  unfold liftRank;split_ifs <;> omega

lemma Pattern.shift (p : Pattern k w x a t u) (hd : d ≤ s)
    (h : ∀ i, i ≤ x → f i = liftRank k d s (u i)) (endd : f (x+1+a+s) = k+d) :
    Stem k w x (x+1+a+s) d t f := by
  have hx := p.stem.xpos
  have ht := p.stem.least
  have hu := p.stem.top
  have he := p.stem.endval
  have hl := p.least
  refine ⟨by omega,endd,?_,?_,ht,?_,?_,?_,?_,p.stem.width,?_⟩
  · rw [h x le_rfl];unfold liftRank;split_ifs <;> omega
  · intro i hi
    rw [h i hi,h t ht.le]
    have := p.stem.left _ hi
    unfold liftRank;split_ifs <;> omega
  · rw [h t ht.le];unfold liftRank;split_ifs <;> omega
  · intro i j ij jx il jl
    rw [h i (by omega)] at il ⊢
    rw [h j jx] at jl ⊢
    apply lift_mono k hd
    exact p.stem.order i j ij jx (by unfold liftRank at il;split_ifs at il <;> omega)
      (by unfold liftRank at jl;split_ifs at jl <;> omega)
  · intro i ix il
    rw [h i ix.le] at il
    rw [endd,h (i+1) (by omega)]
    have := p.stem.gap i ix (by unfold liftRank at il;split_ifs at il <;> omega)
    unfold liftRank;split_ifs <;> omega
  · rw [endd,h 0 (by omega)]
    have := p.stem.start
    unfold liftRank;split_ifs <;> omega
  · intro i j ij jw
    have := p.stem.width
    rw [h i (by omega),h j (by omega)]
    exact lift_mono k hd (p.stem.inc i j ij jw)

end MarkedTails

namespace MarkedTails

variable {k w x a t d s : ℕ} {u f g : ℕ → ℕ}

lemma weave_init (k d s a : ℕ) (u g : ℕ → ℕ) (i : ℕ) (hi : i ≤ x) :
    weave k d s x a u g i = liftRank k d s (u i) := by rw [weave,if_pos hi]

lemma weave_end (k d s x a : ℕ) (u g : ℕ → ℕ) :
    weave k d s x a u g (x+1+a+s) = k+d := by
  rw [weave,if_neg (by omega),if_neg (by omega),if_pos rfl]

lemma weave_mid (k d s x a : ℕ) (u g : ℕ → ℕ) (i : ℕ) (hi : i < a+s) :
    weave k d s x a u g (x+1+i) = expandRank k d s x u (g i) := by
  rw [weave,if_neg (by omega),if_pos (by omega),show x+1+i-x-1 = i by omega]

lemma Pattern.comp (p : Pattern k w x a t u) (hd : d ≤ s) {i j}
    (hi : i < a+s) (hj : j < a+s) :
    expandRank k d s x u i < expandRank k d s x u j ↔ i < j := by
  refine ⟨fun he => ?_,fun ij => p.inc d s ij hj⟩
  by_contra! h
  rcases h.eq_or_lt with e|e
  · subst j;omega
  exact lt_asymm he (p.inc d s e hi)

lemma Pattern.weaveLayout (p : Pattern k w x a t u) (hd : d ≤ s)
    (wg : Layout (a+s) g) : Layout (x+1+a+s+1) (weave k d s x a u g) := by
  let N := x+1+a+s
  let F := weave k d s x a u g
  have l (i) (hi : i ≤ x) : F i = liftRank k d s (u i) := weave_init _ _ _ _ _ _ i hi
  have q (i) (hi : x < i) (in' : i < N) :
      F i = expandRank k d s x u (g (i-x-1)) := by
    change _ < x+1+a+s at in'
    rw [show i = x+1+(i-x-1) by omega]
    unfold F
    rw [weave_mid _ _ _ _ _ _ _ _ (by omega),show x+1+(i-x-1)-x-1 = i-x-1 by omega]
  have r : F N = k+d := weave_end _ _ _ _ _ _ _
  have h0 := p.stem.endval
  have ht := p.stem.least
  have hl := p.layout.lt t (by omega)
  have hh := p.least
  have neq (i) (hi : i ≤ x) : u i ≠ k := by have := p.stem.left i hi;omega
  have bound (i) (hi : i < N) : F i < N+1 ∧ F i ≠ k+d := by
    by_cases ix : i ≤ x
    · rw [l i ix]
      have := p.layout.lt i (by omega)
      have := neq i ix
      unfold liftRank N;split_ifs <;> omega
    rw [q i (by omega) hi]
    have := p.range hd (wg.lt (i-x-1) (by unfold N at hi;omega))
    exact ⟨this.2.2.1,this.2.1⟩
  have inj (i j) (ij : i < j) (hj : j < N+1) (eq : F i = F j) : False := by
    by_cases je : j = N
    · subst j;exact (bound i ij).2 (eq.trans r)
    by_cases ix : i ≤ x
    · rw [l i ix] at eq
      by_cases jx : j ≤ x
      · rw [l j jx] at eq
        exact ij.ne (p.layout.inj ((lift_mono k hd).injective eq))
      rw [q j (by omega) (by omega)] at eq
      exact p.disjoint hd ix (wg.lt _ (by unfold N at *;omega)) eq
    rw [q i (by omega) (by omega),q j (by omega) (by omega)] at eq
    have a1 := wg.lt (i-x-1) (by unfold N at *;omega)
    have a2 := wg.lt (j-x-1) (by unfold N at *;omega)
    have ai : g (i-x-1) ≠ g (j-x-1) := fun e =>
      (show i-x-1 ≠ j-x-1 by omega) (wg.inj e)
    rcases lt_or_gt_of_ne ai with h|h
    · exact (p.inc d s h a2).ne eq
    exact (p.inc d s h a1).ne eq.symm
  apply Layout.of_local
  · intro i hi
    change i < N+1 at hi
    by_cases h : i = N
    · subst i
      change F N < N+1
      rw [r];unfold N;omega
    exact (bound i (by omega)).1
  · intro i j hi hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (inj i j h hj eq).elim
    · exact h
    exact (inj j i h hi eq.symm).elim
  · intro i hi;unfold weave;split_ifs <;> omega

lemma Pattern.sectionMatch (p : Pattern k w x a t u) (hd : d ≤ s) (wg : Layout (a+s) g) :
    Match (cut (a+s)) (sectionAt x (x+1+a+s)) g (weave k d s x a u g) (fun i => x+1+i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi;unfold cut at hi;unfold sectionAt;omega
  · rintro i ⟨xi,iy⟩;exact ⟨i-x-1,by unfold cut;omega,by omega⟩
  · intro i j hi hj;omega
  · intro i j hi hj
    rw [weave_mid _ _ _ _ _ _ _ i hi,weave_mid _ _ _ _ _ _ _ j hj]
    exact (p.comp hd (wg.lt _ hi) (wg.lt _ hj)).symm

end MarkedTails

namespace MarkedTails

variable {k w x a t d s : ℕ} {u f g : ℕ → ℕ}

lemma BorderWord.caps (h : BorderWord (a+s) s g) :
    ∃ v : ℕ → ℕ, (∀ i, i < a → v i < a+s ∧ g (v i) = s+i) ∧
      (∀ i j, i < j → j < a → v i < v j) := by
  classical
  have e (i : ℕ) : ∃ j, i < a → j < a+s ∧ g j = s+i := by
    by_cases hi : i < a
    · obtain ⟨j,hj,r⟩ := h.1.onto (s+i) (by omega)
      exact ⟨j,fun _ => ⟨hj,r⟩⟩
    exact ⟨0,fun w => (hi w).elim⟩
  choose v hv using e
  refine ⟨v,hv,?_⟩
  intro i j ij ja
  obtain ⟨li,hi⟩ := hv _ (ij.trans ja)
  obtain ⟨lj,hj⟩ := hv _ ja
  by_contra! hh
  rcases hh.eq_or_lt with e|e
  · rw [e] at hj;omega
  have := h.2.high (i := v j) (j := v i) lj li e (by omega) (by omega)
  omega

lemma Pattern.templateMatch (p : Pattern k w x a t u) (hd : d ≤ s)
    (h : BorderWord (a+s) s g) :
    Clean (skeleton (weave k d s x a u g) x (x+1+a+s) t) (weave k d s x a u g) := by
  obtain ⟨v,hv,vm⟩ := h.caps
  let ι i := if i ≤ x then i else if i < x+1+a then x+1+v (i-x-1) else x+1+a+s
  let F := weave k d s x a u g
  have mid (j) (hj : j < a) : ι (x+1+j) = x+1+v j := by
    simp only [ι,if_neg (show ¬x+1+j ≤ x by omega),if_pos (show x+1+j < x+1+a by omega)]
    rw [show x+1+j-x-1 = j by omega]
  have cap (j) (hj : j < a) : F (x+1+v j) = u (x+1+j)+s := by
    obtain ⟨jj,eq⟩ := hv j hj
    unfold F;rw [weave_mid _ _ _ _ _ _ _ _ jj,eq,expandRank,if_neg (by omega),
      Nat.add_sub_cancel_left]
  have ev (i) (hi : i < x+1+a+1) : F (ι i) = liftRank k d s (u i) := by
    by_cases ix : i ≤ x
    · simp only [ι,if_pos ix]
      exact weave_init _ _ _ _ _ _ i ix
    by_cases iy : i < x+1+a
    · obtain ⟨j,hj,e⟩ : ∃ j, j < a ∧ i = x+1+j := ⟨i-x-1,by omega,by omega⟩
      subst i
      rw [mid j hj,cap j hj]
      have := p.high j hj
      unfold liftRank;split_ifs <;> omega
    have ee : i = x+1+a := by omega
    simp only [ι,if_neg ix,if_neg iy]
    rw [show F (x+1+a+s) = k+d from weave_end _ _ _ _ _ _ _,ee,p.stem.endval]
    simp [liftRank]
  have ft : F t = k+1+s := by
    rw [show F t = liftRank k d s (u t) from weave_init _ _ _ _ _ _ _ p.stem.least.le,p.least]
    unfold liftRank;split_ifs <;>omega
  have ord (i j) (ij : i < j) (hj : j < x+1+a+1) : ι i < ι j := by
    unfold ι
    split_ifs <;> first | omega |
      (have := vm (i-x-1) (j-x-1) (by omega) (by omega);omega) |
      (have := (hv (i-x-1) (by omega)).1;omega)
  have r : Match (cut (x+1+a+1)) (skeleton F x (x+1+a+s) t) u F ι := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      change i < x+1+a+1 at hi
      unfold skeleton
      by_cases ix : i ≤ x
      · simp only [ι,if_pos ix];omega
      by_cases iy : i < x+1+a
      · obtain ⟨j,hj,e⟩ : ∃ j, j < a ∧ i = x+1+j := ⟨i-x-1,by omega,by omega⟩
        subst i
        rw [mid j hj,cap j hj,ft]
        have := (hv j hj).1;have := p.high j hj;omega
      rw [show ι i = x+1+a+s by simp [ι,ix,iy]];exact ⟨le_rfl,.inr (.inl rfl)⟩
    · rintro i ⟨hi,ix|e|ci⟩
      · exact ⟨i,by unfold cut;omega,by simp [ι,ix]⟩
      · exact ⟨x+1+a,by unfold cut;omega,by unfold ι;split_ifs <;>omega⟩
      by_cases ix : i ≤ x
      · exact ⟨i,by unfold cut;omega,by simp [ι,ix]⟩
      by_cases iy : i = x+1+a+s
      · exact ⟨x+1+a,by unfold cut;omega,by unfold ι;split_ifs <;>omega⟩
      let r := i-x-1
      have rh : r < a+s := by unfold r;omega
      have e : i = x+1+r := by unfold r;omega
      have gi : k+1+s ≤ expandRank k d s x u (g r) := by
        rw [← ft,← weave_mid _ _ _ _ _ _ _ r rh,← e];exact ci
      have vi := h.1.lt _ rh
      have sr := (p.range hd vi).2.2.2.mp gi
      have j : g r-s < a := by omega
      have vr : v (g r-s) = r := h.1.inj (by rw [(hv _ j).2];omega)
      exact ⟨x+1+(g r-s),by unfold cut;omega,by rw [mid _ j,vr,← e]⟩
    · intro i j hi hj
      refine ⟨fun ij => ord _ _ ij hj,fun he => ?_⟩
      rcases lt_trichotomy i j with h'|h'|h'
      · exact h'
      · subst i;omega
      exact (lt_asymm he (ord _ _ h' hi)).elim
    · intro i j hi hj
      rw [ev _ hi,ev _ hj];exact (lift_mono k hd).lt_iff_lt.symm
  exact r.clean_iff.mp p.clean

end MarkedTails

namespace MarkedTails
open PowerSeries

def admissible (a s d : ℕ) (g : ℕ → ℕ) :=
  BorderWord (a+s) s g ∧ 0 < a+s ∧ (d = 1 → Outside (a+s) s g ∧ g 0 ≠ 0 ∧ g (a+s-1) ≠ 0)

variable {k w x a t d s m : ℕ} {u f g : ℕ → ℕ}

lemma admissible_mass (a r : ℕ) (hd : d ≤ 1) :
    mass (admissible a (r+d) d) = coeff r (if d=0 then ordinary a else internal a) := by
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · rw [if_pos rfl,ordinary]
    split
    · next h =>
      subst a
      rw [map_sub]
      cases r with
      | zero =>
        have : IsEmpty {g // admissible 0 (0+0) 0 g} :=
          ⟨fun g => (Nat.lt_irrefl 0 g.property.2.1).elim⟩
        rw [uniqueCaps];simp [mass]
      | succ r =>
        simp only [rows,coeff_mk,coeff_one,if_neg (Nat.succ_ne_zero r),sub_zero]
        change _ = mass (BorderWord (0+0+(r+1)) (0+(r+1)))
        apply mass_congr
        intro g
        simp [admissible]
    · next h =>
      simp only [rows,coeff_mk]
      change _ = mass (BorderWord (a+0+r) (0+r))
      apply mass_congr
      intro g
      simp [admissible,show 0 < a+r by omega]
  · rw [if_neg (by decide),internal,coeff_mk]
    apply mass_congr
    intro g
    simp only [admissible,Internal,show a+(r+1) = a+r+1 by omega, Nat.zero_lt_succ,
      Nat.add_sub_cancel,true_and,and_assoc,forall_const]

lemma Stem.toBoundary (e : Stem k w x y d t f) (wf : Layout (y+1) f)
    (p : Plain k x y f) (hd : d ≤ 1) : Boundary f x y t := by
  have hx := e.xpos
  have hy := e.endval
  have ht := e.top
  refine ⟨wf.inj,e.least,e.dx,by omega,ht,?_,?_,?_⟩
  · intro i hi h;have := e.left _ hi;omega
  · intro i j ij jy li lj
    by_cases jx : j ≤ x
    · have := e.left _ jx
      have := e.left i (by omega)
      exact e.order i j ij jx (by omega) (by omega)
    by_cases je : j=y
    · subst j;exact lt_of_le_of_ne li (fun he => ij.ne (wf.inj he))
    have pj := p j (by omega) (by omega)
    have ny : f j ≠ f y := fun he => je (wf.inj he)
    by_cases ix : i ≤ x
    · have := e.left _ ix;omega
    have := p i (by omega) (by omega)
    have ni : f i ≠ f y := fun he => (show i ≠ y by omega) (wf.inj he)
    have nj : f i ≠ f j := fun he => ij.ne (wf.inj he)
    omega
  · intro i j xi ij jy li lj
    have := p i xi (by omega)
    have := p j (by omega) jy
    exact ij.ne (wf.inj (by omega))

lemma near_zero (p : Pattern k w x a t u) (hd : d ≤ s) (hd' : d ≤ 1)
    (hg : BorderWord (a+s) s g) (i : ℕ) (hi : i < a+s) :
    weave k d s x a u g (x+1+i) < k+d ↔ d = 1 ∧ g i = 0 := by
  rw [weave_mid _ _ _ _ _ _ _ _ hi]
  unfold expandRank
  split
  · unfold lowRank;split <;> omega
  have := p.high (g i-s) (by have := hg.1.lt _ hi;omega)
  omega

lemma weave_criterion (p : Pattern k w x a t u) (hd : d ≤ s)
    (hg : Layout (a+s) g) :
    Borders (sectionAt x (x+1+a+s)) (weave k d s x a u g) (k+1+s) 0 ↔
    Borders (cut (a+s)) g s 0 := by
  symm
  apply (p.sectionMatch hd hg).borders_iff
  · intro i hi
    rw [weave_mid _ _ _ _ _ _ _ i hi]
    exact (p.range hd (hg.lt _ hi)).2.2.2.symm
  intro i hi;omega

lemma weave_split (p : Pattern k w x a t u) (hd : d ≤ s) (hd' : d ≤ 1)
    (hg : BorderWord (a+s) s g) :
    NoSplit (weave k d s x a u g) x (x+1+a+s) t ↔ (d = 1 → Outside (a+s) s g) := by
  let F := weave k d s x a u g
  have ft : F t = k+1+s := by
    rw [show F t = _ from weave_init k d s a u g t p.stem.least.le,p.least]
    unfold liftRank;split_ifs <;>omega
  have cap (i) (hi : i < a+s) : F t ≤ F (x+1+i) ↔ s ≤ g i := by
    rw [ft];unfold F
    rw [weave_mid _ _ _ _ _ _ _ i hi]
    exact (p.range hd (hg.1.lt _ hi)).2.2.2
  have lo (i) (hi : i < a+s) : F (x+1+i) < F (x+1+a+s) ↔ d=1 ∧ g i=0 := by
    rw [show F (x+1+a+s) = k+d from weave_end _ _ _ _ _ _ _]
    exact near_zero p hd hd' hg i hi
  constructor
  · intro H one i j l ij jl ll ci jz cl
    exact H (i := x+1+i) (j := x+1+j) (k := x+1+l)
      (by omega) (by omega) (by omega) (by omega)
      ((cap i (by omega)).mpr ci) ((lo j (by omega)).mpr ⟨one,jz⟩) ((cap l ll).mpr cl)
  · intro H i j l xi ij jl ll ci lj cl
    obtain ⟨i',rfl⟩ : ∃ i', i = x+1+i' := ⟨i-x-1,by omega⟩
    obtain ⟨j',rfl⟩ : ∃ j', j = x+1+j' := ⟨j-x-1,by omega⟩
    obtain ⟨l',rfl⟩ : ∃ l', l = x+1+l' := ⟨l-x-1,by omega⟩
    obtain ⟨e,z⟩ := (lo j' (by omega)).mp lj
    exact H e (i := i') (j := j') (k := l') (by omega) (by omega) (by omega)
      ((cap i' (by omega)).mp ci) z ((cap l' (by omega)).mp cl)

end MarkedTails

namespace MarkedTails

variable {k w x a t d s m : ℕ} {u f g : ℕ → ℕ}

lemma Pattern.weaveShape (p : Pattern k w x a t u) (hd : d ≤ s) (hd' : d ≤ 1)
    (hg : admissible a s d g) (my : x+1+a+s = k+d+m) :
    Shape (k+d) m w (weave k d s x a u g) := by
  let F := weave k d s x a u g
  have wf := p.weaveLayout hd hg.1.1
  have st : Stem k w x (x+1+a+s) d t F :=
    p.shift hd (fun i hi => weave_init _ _ _ _ _ _ i hi) (weave_end _ _ _ _ _ _ _)
  have plain : Plain k x (x+1+a+s) F := by
    intro i ix iy
    obtain ⟨j,hj,rfl⟩ : ∃ j, j < a+s ∧ i = x+1+j := ⟨i-x-1,by omega,by omega⟩
    unfold F;rw [weave_mid _ _ _ _ _ _ _ j hj]
    exact (p.range hd (hg.1.1.lt j hj)).1
  have e := st.toBoundary wf plain hd'
  have nz := hg.2.1
  refine st.combine wf hd' plain ⟨by omega,?_⟩ ?_ m my
  · intro one
    obtain ⟨_,z,r⟩ := hg.2.2 one
    constructor
    · intro he
      exact z (((near_zero p hd hd' hg.1 0 nz).mp (by change F (x+1) < _;omega)).2)
    intro he
    exact r (((near_zero p hd hd' hg.1 (a+s-1) (by omega)).mp (by
      change F (x+1+(a+s-1)) < _
      rw [show x+1+(a+s-1) = x+1+a+s-1 by omega];omega)).2)
  apply e.backward (p.templateMatch hd hg.1)
  · have ft : F t = k+1+s := by
      rw [show F t = _ from weave_init k d s a u g t p.stem.least.le,p.least]
      unfold liftRank;split_ifs <;> omega
    rw [ft];exact (weave_criterion p hd hg.1.1).mpr hg.1.2
  exact (weave_split p hd hd' hg.1).mpr fun h => (hg.2.2 h).1

lemma Pattern.ofWeave (p : Pattern k w x a t u) (hd : d ≤ s) (hd' : d ≤ 1)
    (wg : Layout (a+s) g)
    (h : Shape (k+d) m w (weave k d s x a u g)) (my : x+1+a+s = k+d+m)
    (plain : Plain k x (x+1+a+s) (weave k d s x a u g))
    (gap : FreeGap k x (x+1+a+s) d (weave k d s x a u g)) :
    admissible a s d g := by
  let F := weave k d s x a u g
  have wf := p.weaveLayout hd wg
  have st : Stem k w x (x+1+a+s) d t F :=
    p.shift hd (fun i hi => weave_init _ _ _ _ _ _ i hi) (weave_end _ _ _ _ _ _ _)
  have e := st.toBoundary wf plain hd'
  have H : Clean (· ≤ x+1+a+s) F := by
    convert h.clean using 1
    funext i;apply propext;unfold cut;omega
  obtain ⟨_,q,z⟩ := e.forward H
  have ft : F t = k+1+s := by
    rw [show F t = _ from weave_init k d s a u g t p.stem.least.le,p.least]
    unfold liftRank;split_ifs <;>omega
  rw [ft] at q
  have hg : BorderWord (a+s) s g := ⟨wg,(weave_criterion p hd wg).mp q⟩
  have free := gap.1
  refine ⟨hg,by omega,?_⟩
  intro one
  refine ⟨(weave_split p hd hd' hg).mp z one,?_,?_⟩
  · intro he
    have ht := (near_zero p hd hd' hg 0 (by omega)).mpr ⟨one,he⟩
    have hp := plain (x+1) (by omega) free
    have hne := (gap.2 one).1
    simp only [Nat.add_zero] at ht
    omega
  intro he
  have ht := (near_zero p hd hd' hg (a+s-1) (by omega)).mpr ⟨one,he⟩
  rw [show x+1+(a+s-1) = x+1+a+s-1 by omega] at ht
  have hp := plain (x+1+a+s-1) (by omega) (by omega)
  have hne := (gap.2 one).2
  omega

end MarkedTails

namespace MarkedTails
open Finset

variable {k w x a t d s : ℕ} {u f g ι : ℕ → ℕ}

lemma Stem.mask (h : Stem k w x (x+1+a+s) d t f) (hd : d ≤ s)
    (wf : Layout (x+1+a+s+1) f) (ft : f t = k+1+s) (pl : Plain k x (x+1+a+s) f) :
    ∃ ι, OrdList (x+1+a+1) (skeleton f x (x+1+a+s) t) ι := by
  classical
  let N := x+1+a+s
  let L := x+1+a+1
  let I := (range (N+1)).filter (skeleton f x N t)
  have mem (i) : i ∈ I ↔ skeleton f x N t i := by
    simp only [I,mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.1,h⟩⟩
  have ny : f N = k+d := h.endval
  have kl : k < L := by
    have := wf.lt t (by have := h.least;omega)
    unfold L;omega
  have im : I.image f = (range L).image (liftRank k d s) := by
    ext z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨il,ix|e|ci⟩ := (mem i).mp hi
      · rcases h.left i ix with li|ci
        · exact ⟨f i,mem_range.mpr (by omega),by simp [liftRank,li]⟩
        have := wf.lt i (by omega)
        exact ⟨f i-s,mem_range.mpr (by unfold L;omega),by unfold liftRank;split_ifs <;> omega⟩
      · subst i;exact ⟨k,mem_range.mpr kl,by simp [liftRank,ny]⟩
      have := wf.lt i (by change i < N+1;omega)
      exact ⟨f i-s,mem_range.mpr (by unfold L;unfold N at il;omega),
        by unfold liftRank;split_ifs <;> omega⟩
    · rintro ⟨i,hi,rfl⟩
      have il := mem_range.mp hi
      have bound : liftRank k d s i < x+1+a+s+1 := by
        unfold L at il kl;unfold liftRank;split_ifs <;> omega
      obtain ⟨j,hj,eq⟩ := wf.onto _ bound
      change j < N+1 at hj
      refine ⟨j,(mem j).mpr ⟨by omega,?_⟩,eq⟩
      by_cases ix : j ≤ x
      · exact .inl ix
      by_cases jn : j = N
      · exact .inr (.inl jn)
      have lo := pl j (by omega) (show j < N by omega)
      have ne : f j ≠ f N := fun hh => jn (wf.inj hh)
      exact .inr (.inr (by unfold liftRank at eq;split_ifs at eq <;> omega))
  have sz : I.card = L := by
    rw [← card_image_of_injective I wf.inj,im,card_image_of_injective _ (lift_mono k hd).injective,card_range]
  obtain ⟨ι,e⟩ := OrdList.exists' I sz
  exact ⟨ι,fun i hi => (mem _).mp (e.inside i hi),fun i hi => e.covers _ ((mem _).mpr hi),e.mono⟩

lemma OrdList.fixedInitial {n : ℕ} {S : ℕ → Prop} (e : OrdList n S ι)
    (incl : ∀ i, i ≤ x → S i) (i : ℕ) (ix : i ≤ x) :
    i < n ∧ ι i = i := by
  induction i with
  | zero =>
    obtain ⟨j,hj,z⟩ := e.covers _ (incl _ ix)
    have h : j = 0 := by
      by_contra! ne
      have := e.mono 0 j (by omega) hj
      omega
    subst j;exact ⟨hj,z⟩
  | succ i ih =>
    obtain ⟨hi,ie⟩ := ih (by omega)
    obtain ⟨j,hj,r⟩ := e.covers _ (incl _ ix)
    have ij : i < j := (e.reflect hi hj).mp (by omega)
    have je : j = i+1 := by
      by_contra! ne
      have := e.mono i (i+1) (by omega) (by omega)
      have := e.mono (i+1) j (by omega) hj
      omega
    subst j;exact ⟨hj,r⟩

lemma OrdList.skeleton_bounds (e : OrdList (x+1+a+1) (skeleton f x (x+1+a+s) t) ι) :
    (∀ i, i ≤ x → ι i = i) ∧ ι (x+1+a) = x+1+a+s ∧
    ∀ j, j < a → sectionAt x (x+1+a+s) (ι (x+1+j)) ∧ f t ≤ f (ι (x+1+j)) := by
  have p (i) (hi : i ≤ x) : ι i = i :=
    (e.fixedInitial (fun i hx => ⟨by omega,.inl hx⟩) _ hi).2
  have q : ι (x+1+a) = x+1+a+s := by
    obtain ⟨i,hi,r⟩ := e.covers _ ⟨le_rfl,.inr (.inl rfl)⟩
    have h : i = x+1+a := by
      by_contra! ne
      have := e.mono i (x+1+a) (by omega) (by omega)
      have := (e.inside (x+1+a) (by omega)).1
      omega
    rw [h] at r;exact r
  refine ⟨p,q,?_⟩
  intro j hj
  have := e.mono x (x+1+j) (by omega) (by omega)
  have := e.mono (x+1+j) (x+1+a) (by omega) (by omega)
  have := p x le_rfl
  have := (e.inside (x+1+j) (by omega)).2
  unfold sectionAt;omega

end MarkedTails

namespace MarkedTails

variable {k w x a t d s : ℕ} {u f g ι : ℕ → ℕ}

lemma Stem.unlift (h : Stem k w x (x+1+a+s) d t f) (hd : d ≤ s)
    (ft : f t = k+1+s)
    (pre : ∀ i, i ≤ x → liftRank k d s (u i) = f i)
    (en : liftRank k d s (u (x+1+a)) = f (x+1+a+s)) :
    Stem k w x (x+1+a) 0 t u ∧ u t = k+1 := by
  have ht := h.least
  have hx := h.xpos
  have he := h.endval
  have ut : u t = k+1 := by
    apply (lift_mono k hd).injective
    rw [pre _ ht.le,ft]
    unfold liftRank;split_ifs <;>omega
  have ue : u (x+1+a) = k := by
    apply (lift_mono k hd).injective
    rw [en,he];simp [liftRank]
  have lo (i) (hi : i ≤ x) : u i < k ↔ f i < k := by
    rw [← pre _ hi]
    unfold liftRank;split_ifs <;> omega
  refine ⟨⟨by omega,by omega,?_,?_,h.least,by omega,?_,?_,?_,h.width,?_⟩,ut⟩
  · have e := pre x le_rfl
    unfold liftRank at e;split_ifs at e <;> omega
  · intro i hi
    rcases h.left _ hi with hl|hl
    · exact .inl ((lo i hi).mpr hl)
    exact .inr ((lift_mono k hd).le_iff_le.mp (by rw [pre _ ht.le,pre _ hi];exact hl))
  · intro i j ij jx li lj
    have ix := ij.le.trans jx
    apply (lift_mono k hd).lt_iff_lt.mp
    rw [pre _ ix,pre _ jx]
    exact h.order _ _ ij jx ((lo i ix).mp li) ((lo j jx).mp lj)
  · intro i ix li
    have hh := h.gap _ ix ((lo i ix.le).mp li)
    apply (lift_mono k hd).lt_iff_lt.mp
    rw [en,pre (i+1) (by omega)];exact hh
  · apply (lift_mono k hd).lt_iff_lt.mp
    rw [en,pre 0 (by omega)];exact h.start
  · intro i j ij jw
    apply (lift_mono k hd).lt_iff_lt.mp
    have := h.width
    rw [pre i (by omega),pre j (by omega)]
    exact h.inc _ _ ij jw

lemma Stem.pattern (h : Stem k w x (x+1+a+s) d t f) (hd : d ≤ s)
    (wf : Layout (x+1+a+s+1) f) (ft : f t = k+1+s) (pl : Plain k x (x+1+a+s) f)
    (cl : Clean (skeleton f x (x+1+a+s) t) f)
    (bo : Borders (sectionAt x (x+1+a+s)) f (f t) 0) :
    ∃ u ι, Pattern k w x a t u ∧ OrdList (x+1+a+1) (skeleton f x (x+1+a+s) t) ι ∧
    ∀ i, i < x+1+a+1 → liftRank k d s (u i) = f (ι i) := by
  obtain ⟨ι,e⟩ := h.mask hd wf ft pl
  let V j := ∃ i, i < x+1+a+1 ∧ liftRank k d s i = j
  have ev : OrdList (x+1+a+1) V (liftRank k d s) :=
    ⟨fun i hi => ⟨i,hi,rfl⟩,fun _ hi => hi,fun _ _ ij _ => lift_mono k hd ij⟩
  have hit (i) (hi : skeleton f x (x+1+a+s) t i) : V (f i) := by
    have hh := h.least
    have kk := wf.lt t (by omega)
    have high (ci : f t ≤ f i) : V (f i) := by
      have := wf.lt i (by have := hi.1;omega)
      exact ⟨f i-s,by omega,by unfold liftRank;split_ifs <;> omega⟩
    rcases hi.2 with ix|e'|ci
    · rcases h.left i ix with li|ci
      · exact ⟨f i,by omega,by simp [liftRank,li]⟩
      exact high ci
    · subst i;exact ⟨k,by omega,by simp [liftRank,h.endval]⟩
    exact high ci
  obtain ⟨u,wu,r,hu⟩ := e.standardize ev wf.inj hit
  obtain ⟨pre,en,z⟩ := e.skeleton_bounds
  have init (i) (hi : i ≤ x) : liftRank k d s (u i) = f i := by
    rw [hu i (by omega),pre i hi]
  obtain ⟨st,ut⟩ := h.unlift hd ft init (by rw [hu _ (by omega),en])
  refine ⟨u,ι,⟨wu,st,ut,r.clean cl,?_,?_⟩,e,hu⟩
  · intro i hi
    rw [← ut]
    apply (lift_mono k hd).le_iff_le.mp
    rw [init _ h.least.le,hu _ (by omega)]
    exact (z i hi).2
  · intro i j ij ja
    apply (lift_mono k hd).lt_iff_lt.mp
    rw [hu _ (by omega),hu _ (by omega)]
    have v := z i (by omega)
    have q := z j ja
    exact bo.high v.1 q.1 (e.mono _ _ (by omega) (by omega)) v.2 q.2

end MarkedTails

namespace MarkedTails

variable {k w x a t d s m : ℕ} {u f g ι : ℕ → ℕ}

lemma Pattern.unweave (p : Pattern k w x a t u) (hd : d ≤ s)
    (wf : Layout (x+1+a+s+1) f) (ft : f t = k+1+s) (pl : Plain k x (x+1+a+s) f)
    (endd : f (x+1+a+s) = k+d)
    (e : OrdList (x+1+a+1) (skeleton f x (x+1+a+s) t) ι)
    (hu : ∀ i, i < x+1+a+1 → liftRank k d s (u i) = f (ι i)) :
    ∃ g, Layout (a+s) g ∧ f = weave k d s x a u g := by
  obtain ⟨pre,en,z⟩ := e.skeleton_bounds
  let V j := ∃ r, r < a+s ∧ expandRank k d s x u r = j
  have ev : OrdList (a+s) V (expandRank k d s x u) :=
    ⟨fun i hi => ⟨i,hi,rfl⟩,fun _ h => h,fun _ _ ij ja => p.inc _ _ ij ja⟩
  have pos : OrdList (a+s) (sectionAt x (x+1+a+s)) (fun i => x+1+i) := by
    refine ⟨fun i hi => by unfold sectionAt;omega,?_,fun i j ij _ => by omega⟩
    rintro i ⟨xi,iy⟩;exact ⟨i-x-1,by omega,by omega⟩
  have hit (i) (hi : sectionAt x (x+1+a+s) i) : V (f i) := by
    have xi := hi.1
    have iy := hi.2
    have fi := pl i xi iy
    have ne : f i ≠ k+d := fun h => iy.ne (wf.inj (h.trans endd.symm))
    by_cases ci : f t ≤ f i
    · obtain ⟨j,hj,rj⟩ := e.covers i ⟨iy.le,.inr (.inr ci)⟩
      have xj : x < j := by
        by_contra! h
        have := pre j h
        omega
      have jy : j < x+1+a := by
        by_contra! h
        rw [show j = x+1+a by omega,en] at rj
        omega
      let l := j-x-1
      have la : l < a := by unfold l;omega
      have je : x+1+l = j := by unfold l;omega
      have hc := p.high l la
      rw [je] at hc
      have hj' := hu _ hj
      rw [rj] at hj'
      refine ⟨s+l,by omega,?_⟩
      rw [expandRank,if_neg (by omega),Nat.add_sub_cancel_left,je]
      unfold liftRank at hj';split_ifs at hj' <;> omega
    by_cases lt : f i < k+d
    · refine ⟨f i-k,by omega,?_⟩
      unfold expandRank lowRank;split_ifs <;>omega
    refine ⟨f i-k-1,by omega,?_⟩
    unfold expandRank lowRank;split_ifs <;>omega
  obtain ⟨g,wg,_,hg⟩ := pos.standardize ev wf.inj hit
  refine ⟨g,wg,?_⟩
  funext i
  by_cases ix : i ≤ x
  · rw [weave_init _ _ _ _ _ _ i ix,hu _ (by omega),pre i ix]
  by_cases iy : i < x+1+a+s
  · obtain ⟨j,hj,rfl⟩ : ∃ j, j<a+s ∧ i=x+1+j := ⟨i-x-1,by omega,by omega⟩
    rw [weave_mid _ _ _ _ _ _ _ j hj];exact (hg j hj).symm
  by_cases eq : i=x+1+a+s
  · subst i;rw [weave_end,endd]
  rw [wf.tail i (by omega),weave,if_neg ix,if_neg iy,if_neg eq]

lemma Stem.factor (h : Stem k w x (x+1+a+s) d t f) (hd : d ≤ s) (hd' : d ≤ 1)
    (ft : f t = k+1+s) (pl : Plain k x (x+1+a+s) f)
    (gap : FreeGap k x (x+1+a+s) d f)
    (my : x+1+a+s = k+d+m) (hf : Shape (k+d) m w f) :
    ∃ u g, Pattern k w x a t u ∧ admissible a s d g ∧ f = weave k d s x a u g := by
  have wf := hf.layout
  rw [show k+d+1+m = x+1+a+s+1 by omega] at wf
  have ch : Clean (· ≤ x+1+a+s) f := by
    convert hf.clean using 1
    funext i;apply propext;unfold cut;omega
  obtain ⟨cl,bo,_⟩ := (h.toBoundary wf pl hd').forward ch
  obtain ⟨u,ι,p,e,hu⟩ := h.pattern hd wf ft pl cl bo
  obtain ⟨g,wg,rfl⟩ := p.unweave hd wf ft pl h.endval e hu
  exact ⟨u,g,p,p.ofWeave hd hd' wg hf my pl gap,rfl⟩

lemma Stem.room {y} (h : Stem k w x y d t f) (wf : Layout (y+1) f) :
    f t + x ≤ y + k := by
  have xy := h.dx
  have low (i) (hi : i ≤ x) : f i < k ∨ f t ≤ f i := h.left i hi
  have bound := wf.lt _ (show t < y+1 by have := h.least;omega)
  have hk := h.top
  rw [h.endval] at hk
  let q := (Finset.range (x+1)).image f
  have qsize : q.card = x+1 := by simp [q,Finset.card_image_of_injective _ wf.inj]
  have inc : q ⊆ Finset.range k ∪ Finset.Ico (f t) (y+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have ih := Finset.mem_range.mp hi
    rw [Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    have := low i (by omega)
    have := wf.lt i (by omega)
    omega
  have sz := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  rw [qsize,Finset.card_range,Nat.card_Ico] at sz
  omega

end MarkedTails

namespace MarkedTails

variable {k w x a t d s m j : ℕ} {u v g f l : ℕ → ℕ}

lemma Pattern.rigid (p : Pattern k w x a t u) (q : Pattern k w x a t v)
    (h : ∀ i, i ≤ x → u i = v i) : u = v := by
  let S r := r < x+1+a+1 ∧ r ≠ k ∧ ∀ i, i ≤ x → u i ≠ r
  have ord (z : ℕ → ℕ) (wz : Pattern k w x a t z) (e : ∀ i, i ≤ x → u i = z i) :
      OrdList a S (fun i => z (x+1+i)) := by
    refine ⟨?_,?_,wz.sorted⟩
    · intro i hi
      have := wz.high _ hi
      refine ⟨wz.layout.lt _ (by omega),by omega,?_⟩
      intro j hj
      rw [e j hj]
      exact fun he => (show j ≠ x+1+i by omega) (wz.layout.inj he)
    · rintro r ⟨hr,ne,rp⟩
      obtain ⟨i,hi,he⟩ := wz.layout.onto _ hr
      have ix : x < i := by
        by_contra! hh
        exact rp i hh ((e _ hh).trans he)
      have iy : i ≠ x+1+a := by
        intro hh
        subst i
        rw [wz.stem.endval] at he;omega
      exact ⟨i-x-1,by omega,by rw [show x+1+(i-x-1) = i by omega,he]⟩
  funext i
  by_cases ix : i ≤ x
  · exact h i ix
  by_cases iy : i < x+1+a
  · have he := (ord _ p (fun _ _ => rfl)).unique (ord _ q h) (i := i-x-1) (by omega)
    rwa [show x+1+(i-x-1) = i by omega] at he
  by_cases eq : i=x+1+a
  · subst i;rw [p.stem.endval,q.stem.endval]
  rw [p.layout.tail _ (by omega),q.layout.tail _ (by omega)]

lemma Pattern.unique {t'} (p : Pattern k w x a t u) (q : Pattern k w x a t' v)
    (hd : d ≤ s) (wg : Layout (a+s) g) (wl : Layout (a+s) l)
    (he : weave k d s x a u g = weave k d s x a v l) : u=v ∧ g=l := by
  have init (i) (hi : i ≤ x) : u i = v i := by
    have e := congrFun he i
    rw [weave_init _ _ _ _ _ _ _ hi,weave_init _ _ _ _ _ _ _ hi] at e
    exact (lift_mono k hd).injective e
  have ht := init t p.stem.least.le
  rw [p.least] at ht
  have et := q.layout.inj (ht.symm.trans q.least.symm)
  subst t'
  have eu := p.rigid q init
  subst v
  refine ⟨rfl,?_⟩
  funext i
  by_cases hi : i < a+s
  · have e := congrFun he (x+1+i)
    rw [weave_mid _ _ _ _ _ _ _ _ hi,weave_mid _ _ _ _ _ _ _ _ hi] at e
    rcases lt_trichotomy (g i) (l i) with h|h|h
    · exact (p.inc d s h (wl.lt _ hi)).ne e |>.elim
    · exact h
    exact (p.inc d s h (wg.lt _ hi)).ne e.symm |>.elim
  rw [wg.tail _ (by omega),wl.tail _ (by omega)]

def stamp (k w j a : ℕ) (u : ℕ → ℕ) :=
  a < k+j ∧ ∃ t, Pattern k w (k+j-a-1) a t u

def Pairing (k w m d j a : ℕ) :=
  {u // stamp k w j a u} × {g // admissible a (m-j+d) d g}

abbrev Index (k w m d : ℕ) :=
  (j : Fin (m+1)) × (a : Fin (k+j.val+1)) × Pairing k w m d j a

instance pairingFinite {m j k w a d} : Finite (Pairing k w m d j a) := by
  have hu := finite_sub (P := stamp k w j a) (k+j-a-1+1+a+1)
    (fun _ h => h.2.choose_spec.layout)
  have hg := finite_sub (P := admissible a (m-j+d) d) (a+(m-j+d)) (fun _ h => h.1.1)
  unfold Pairing;infer_instance

def whole (p : Index k w m d) :=
  weave k d (m-p.1.val+d) (k+p.1.val-p.2.1.val-1) p.2.1.val p.2.2.1.val p.2.2.2.val

lemma whole_shape (hd : d ≤ 1) (p : Index k w m d) :
    Shape (k+d) m w (whole p) := by
  rcases p with ⟨j,a,u,g⟩
  have aj := u.property.1
  have jm := j.isLt
  obtain ⟨t,tp⟩ := u.property.2
  exact tp.weaveShape (s := m-j.val+d) (by omega) hd g.property (by omega)

def slot (p : Index k w m d) := k+p.1.val-p.2.1.val-1

lemma marks (p : Index k w m d) :
    whole p (slot p) + 1 = k ∧
    (∃ i, i < slot p ∧ whole p i = k+1+(m-p.1.val+d)) ∧
    ∀ i, i ≤ slot p → whole p i < k ∨ k+1+(m-p.1.val+d) ≤ whole p i := by
  rcases p with ⟨j,a,u,g⟩
  obtain ⟨t,tp⟩ := u.property.2
  have sh := tp.shift (show d ≤ m-j.val+d by omega)
    (fun i hi => weave_init k d (m-j.val+d) a.val u.val g.val i hi)
    (weave_end _ _ _ _ _ _ _)
  have eq : weave k d (m-j.val+d) (k+j.val-a.val-1) a.val u.val g.val t = k+1+(m-j.val+d) := by
    rw [weave_init _ _ _ _ _ _ _ tp.stem.least.le,tp.least]
    unfold liftRank;split_ifs <;>omega
  exact ⟨sh.xpos,⟨t,tp.stem.least,eq⟩,fun i hi => by
    have h := sh.left i hi
    rw [eq] at h
    exact h⟩

lemma whole_inj (hd : d ≤ 1) : Function.Injective (whole (k := k) (w := w) (m := m) (d := d)) := by
  intro p q he
  obtain ⟨px,⟨i,hi,pi⟩,pl⟩ := marks p
  obtain ⟨qx,⟨j,hj,qj⟩,ql⟩ := marks q
  rw [he] at px pi pl
  have sx := (whole_shape hd q).layout.inj (Nat.add_right_cancel (px.trans qx.symm))
  rw [sx] at hi pl
  have := pl j hj.le
  have := ql i hi.le
  have := p.1.isLt
  have := q.1.isLt
  have ej : p.1 = q.1 := Fin.ext (by omega)
  have ap := p.2.2.1.property.1
  have aq := q.2.2.1.property.1
  rcases p with ⟨r,a,u,g⟩
  rcases q with ⟨r',a',v,l⟩
  change r = r' at ej
  subst r'
  simp only [slot] at sx ap aq
  have ea : a = a' := Fin.ext (by omega)
  subst a'
  obtain ⟨_,hp⟩ := u.property.2
  obtain ⟨_,hq⟩ := v.property.2
  obtain ⟨eu,eg⟩ := hp.unique hq (by omega) g.property.1.1 l.property.1.1 he
  have eu' : u = v := Subtype.ext eu
  have eg' : g = l := Subtype.ext eg
  subst v;subst l;rfl

end MarkedTails

namespace MarkedTails

variable {k w d m : ℕ} {f : ℕ → ℕ}

lemma whole_surj (hk : 0 < k) (hd : d ≤ 1) (h : Shape (k+d) m w f) :
    ∃ p : Index k w m d, whole p = f := by
  obtain ⟨x,t,st,pl,gap⟩ := h.stem hk hd
  have top := st.top
  have endd := st.endval
  have wf := h.layout
  rw [show k+d+1+m=k+d+m+1 by omega] at wf
  have room := st.room wf
  have xo : k ≤ x+1 := by
    have hpre (i) (hi : i < k) : ∃ j, j < x+1 ∧ f j = i := by
      obtain ⟨j,hj,e⟩ := wf.onto i (by omega)
      have jy : j ≠ k+d+m := fun he => by subst j;omega
      by_cases l : j ≤ x
      · exact ⟨j,by omega,e⟩
      have := pl j (by omega) (by omega)
      omega
    have inc : Finset.range k ⊆ (Finset.range (x+1)).image f := by
      intro i hi
      obtain ⟨j,hj,e⟩ := hpre i (Finset.mem_range.mp hi)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,e⟩
    have z := (Finset.card_le_card inc).trans Finset.card_image_le
    simpa using z
  let s := f t-k-1
  have sd : d ≤ s := by unfold s;omega
  have et : f t = k+1+s := by unfold s;omega
  let A := k+d+m-(x+1+s)
  have my : x+1+A+s = k+d+m := by unfold A;omega
  have hs : Stem k w x (x+1+A+s) d t f := by rw [my];exact st
  obtain ⟨u,g,p,hg,eq⟩ := hs.factor sd hd et (by rw [my];exact pl)
    (by rw [my];exact gap) my h
  let j : Fin (m+1) := ⟨m+d-s,by omega⟩
  have hj : j.val=m+d-s := rfl
  let a : Fin (k+j.val+1) := ⟨A,by omega⟩
  have ha : a.val=A := rfl
  have ha' : a.val < k+j.val := by omega
  have hx : k+j.val-a.val-1 = x := by omega
  have sr : m-j.val+d=s := by omega
  have hu : stamp k w j.val a.val u := ⟨ha',t,by rw [hx,ha];exact p⟩
  have hv : admissible a.val (m-j.val+d) d g := by rw [sr,ha];exact hg
  refine ⟨⟨j,a,⟨⟨u,hu⟩,⟨g,hv⟩⟩⟩,?_⟩
  change weave k d (m-j.val+d) (k+j.val-a.val-1) a.val u g = f
  rw [hx,sr,ha];exact eq.symm

noncomputable def allShapes (hk : 0 < k) (hd : d ≤ 1) :
    Index k w m d ≃ {f // Shape (k+d) m w f} := by
  apply Equiv.ofBijective (fun p => ⟨whole p,whole_shape hd p⟩)
  refine ⟨fun _ _ e => whole_inj hd (congrArg Subtype.val e),?_⟩
  rintro ⟨f,h⟩
  obtain ⟨p,e⟩ := whole_surj hk hd h
  exact ⟨p,Subtype.ext e⟩

open PowerSeries Finset

noncomputable def shapeCount (k w m : ℕ) : ℤ := mass (Shape k m w)

lemma shape_sum (hk : 0 < k) (hd : d ≤ 1) (m w : ℕ) :
    shapeCount (k+d) w m = ∑ j ∈ range (m+1), ∑ a ∈ range (k+j+1),
      mass (stamp k w j a) * coeff (m-j) (if d=0 then ordinary a else internal a) := by
  rw [shapeCount,mass,← Nat.card_congr (allShapes hk hd),Index,Nat.card_sigma,Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [Nat.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro a _
  rw [Pairing,Nat.card_prod,Nat.cast_mul,← admissible_mass _ _ hd]
  rfl

lemma shape_zero (hk : 0 < k) (w : ℕ) : shapeCount k w 0 = 0 := by
  have h : IsEmpty {f // Shape k 0 w f} := by
    refine ⟨fun f => ?_⟩
    have := f.property.start
    have := f.property.layout.lt 0 (by omega)
    omega
  simp [shapeCount,mass]

end MarkedTails

namespace MarkedTails
open PowerSeries Finset

noncomputable def prefixSum (k w m : ℕ) (A : ℕ → PS) : PS :=
  ∑ j ∈ range (m+1), ∑ a ∈ range (k+j+1), (C (mass (stamp k w j a)) * A a) * X^j

lemma coefficient_sum {k w m n d : ℕ} (hk : 0 < k) (hd : d ≤ 1) (hn : n ≤ m) :
    coeff n (prefixSum k w m (if d=0 then ordinary else internal)) =
      shapeCount (k+d) w n := by
  rw [shape_sum hk hd,prefixSum,map_sum]
  have e : ∀ j, j ≤ n → coeff n (∑ a ∈ range (k+j+1),
      (C (mass (stamp k w j a)) * (if d=0 then ordinary else internal) a) * X^j) =
      ∑ a ∈ range (k+j+1),
        mass (stamp k w j a) * coeff (n-j) (if d=0 then ordinary a else internal a) := by
    intro j le
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    rw [coeff_mul_X_pow',if_pos le,coeff_C_mul]
    split <;> rfl
  symm
  refine Eq.trans (sum_congr rfl fun j hj => (e _ (by have := mem_range.mp hj;omega)).symm) ?_
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have nj : ¬j ≤ n := fun h => hj (mem_range.mpr (by omega))
  rw [map_sum]
  exact sum_eq_zero fun a _ => by rw [coeff_mul_X_pow',if_neg nj]

lemma multiplied (k w m : ℕ) :
    rows 1 0 * prefixSum k w m internal =
      (shifted-2*rows 1 0) * prefixSum k w m ordinary := by
  unfold prefixSum
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  linear_combination (C (mass (stamp k w j a)) * (X : PS)^j) * ratio a

lemma step_count (k m w : ℕ) :
    ∑ j ∈ range m, coeff j (rows 1 0) * shapeCount (k+2) w (m-j) =
    ∑ j ∈ range m, (coeff j shifted - 2 * coeff j (rows 1 0)) * shapeCount (k+1) w (m-j) := by
  have t (n : ℕ) (h : n ≤ m) :
      coeff n (prefixSum (k+1) w m ordinary) = shapeCount (k+1) w n := by
    simpa using coefficient_sum (k := k+1) (d := 0) (w := w) (by omega) (by omega) h
  have u (n : ℕ) (h : n ≤ m) :
      coeff n (prefixSum (k+1) w m internal) = shapeCount (k+2) w n := by
    simpa using coefficient_sum (k := k+1) (d := 1) (w := w) (by omega) (by omega) h
  have s := convolve (rows 1 0) shifted (prefixSum (k+1) w m ordinary)
    (prefixSum (k+1) w m internal) m
    (by rw [t _ (by omega),shape_zero (by omega)])
    (by rw [u _ (by omega),shape_zero (by omega)])
    (congrArg (coeff m) (multiplied (k+1) w m))
  exact Eq.trans (sum_congr rfl fun j _ => congrArg (_ * ·) (u (m-j) (by omega)).symm)
    (s.trans (sum_congr rfl fun j _ => congrArg (_ * ·) (t (m-j) (by omega))))

end MarkedTails

open OMA.S_oeis_a022558 MarkedTails PowerSeries

theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H2 := by
  intro h E hh hE k m w
  have hv (i : ℕ) : h i 0 = coeff i (rows 0 0) := by
    rw [hh,rows_avoid]
    congr 2
    apply congrArg Subtype
    funext p
    apply propext
    constructor
    · exact fun v => ⟨v.1,v.2.1⟩
    · exact fun v => ⟨v.1,v.2,Nat.zero_le _,fun _ _ _ he => (Nat.not_lt_zero _ he).elim⟩
  have ev (i n : ℕ) (hi : 0 < i) : E i n w = shapeCount i w n := by
    rw [hE,shapeCount,finiteShape hi]
    rfl
  have h1 (j : ℕ) : h (j+1) 0 = coeff j (rows 1 0) := (hv _).trans (oneRow j)
  simp only [h1,ev (k+1) _ (by omega),ev (k+2) _ (by omega)]
  simpa only [shifted,coeff_mk] using step_count k m w

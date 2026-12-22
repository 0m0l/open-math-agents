import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- We treat both parities by one uniform estimate on 63814 ≤ n ≤ 790000.
The chord-counting argument uses a second moment, with no pointwise
circle estimate in the wide regime. In the small regime we count
long edges separately by orientation, then by two nested cutoffs.
The prior corner framework and calculations reused below are from
@mathceo, open-math-agents 10beb9078865617c6cffce58a4e4e0e27a77cc83,
proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H3.lean. -/

/- Count equal distances inside a corner by primitive directions of the
chords. For a fixed step k(a,-b), all chords lie on parallel orthogonal
lines, and along the line of their initial points the coordinate sum
changes by at least max(a,b) per lattice step. -/
namespace Chords
open Finset
variable {α : Type} {S : Finset α} {A B : ℤ} {h : ℕ} {X Y : α → ℤ}

structure Triangle (S : Finset α) (X Y : α → ℤ) (A B : ℤ) (h : ℕ) : Prop where
  pos : ∀ p ∈ S, 0 < X p ∧ 0 < Y p
  cap : ∀ p ∈ S, X p ≤ A ∧ Y p ≤ B
  corner : ∀ p ∈ S, A - X p + (B - Y p) < h
  inj : ∀ p ∈ S, ∀ q ∈ S, X p = X q → Y p = Y q → p = q

def norm (X Y : α → ℤ) (p : α) := X p ^ 2 + Y p ^ 2
def axis (S : Finset α) (X Y : α → ℤ) :=
  (S ×ˢ S).filter fun p => X p.1 < X p.2 ∧ Y p.2 < Y p.1 ∧
    norm X Y p.1 = norm X Y p.2 ∧ X p.2 - X p.1 ≠ Y p.1 - Y p.2

abbrev Ch (S : Finset α) (X Y : α → ℤ) := ↥(axis S X Y)
variable {p q : Ch S X Y}
def dx (p : Ch S X Y) := (X p.val.2 - X p.val.1).toNat
def dy (p : Ch S X Y) := (Y p.val.1 - Y p.val.2).toNat
def scale (p : Ch S X Y) := Nat.gcd (dx p) (dy p)
def a (p : Ch S X Y) := dx p / scale p
def b (p : Ch S X Y) := dy p / scale p
def den (p : Ch S X Y) := max (a p) (b p)
def off (p : Ch S X Y) : ℤ := (a p : ℤ) - b p

lemma chord (p : Ch S X Y) :
    p.val.1 ∈ S ∧ p.val.2 ∈ S ∧ X p.val.1 < X p.val.2 ∧ Y p.val.2 < Y p.val.1 ∧
      norm X Y p.val.1 = norm X Y p.val.2 ∧ X p.val.2 - X p.val.1 ≠ Y p.val.1 - Y p.val.2 := by
  simpa only [axis,mem_filter,mem_product,and_assoc] using p.property

lemma scale_pos (p : Ch S X Y) : 0 < scale p :=
  Nat.gcd_pos_of_pos_left _ (by have := chord p; unfold dx; omega)

lemma factors (p : Ch S X Y) :
    X p.val.2 - X p.val.1 = (scale p : ℤ) * a p ∧
    Y p.val.1 - Y p.val.2 = (scale p : ℤ) * b p := by
  have := chord p
  constructor
  · rw [← Nat.cast_mul, a, scale, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    unfold dx; omega
  · rw [← Nat.cast_mul, b, scale, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    unfold dy; omega

lemma ab (p : Ch S X Y) : 0 < a p ∧ 0 < b p ∧ 0 < den p ∧ off p ≠ 0 := by
  have := chord p
  obtain ⟨e,f⟩ := factors p
  have a0 : a p ≠ 0 := by intro z; rw [z] at e; simp at e;omega
  have b0 : b p ≠ 0 := by intro z; rw [z] at f; simp at f;omega
  have e' : a p ≠ b p := by intro z; rw [z] at e;omega
  unfold den off; omega

lemma chordline (p : Ch S X Y) :
    (X p.val.2 + X p.val.1) * a p = (Y p.val.1 + Y p.val.2) * b p := by
  obtain ⟨e,f⟩ := factors p
  have eq := (chord p).2.2.2.2.1
  unfold norm at eq
  apply mul_left_cancel₀ (show (scale p : ℤ) ≠ 0 by have := scale_pos p;omega)
  rw [mul_left_comm,mul_left_comm (scale p : ℤ) (Y _ + Y _),← e,← f]
  nlinarith

variable (t : Triangle S X Y A B h)
include t

lemma span (p : Ch S X Y) :
    -(h : ℤ) * den p ≤ A*a p - B*b p ∧ A*a p - B*b p ≤ (h : ℤ)*den p := by
  have h1 := t.corner _ (chord p).1
  have h2 := t.corner _ (chord p).2.1
  have h3 := t.cap _ (chord p).1
  have h4 := t.cap _ (chord p).2.1
  have le : (a p : ℤ) ≤ den p := by unfold den;omega
  have lf : (b p : ℤ) ≤ den p := by unfold den;omega
  have L : 0 ≤ (2*A-X p.val.1-X p.val.2)*(a p : ℤ) :=
    mul_nonneg (by omega) (by positivity)
  have U : 0 ≤ (2*B-Y p.val.1-Y p.val.2)*(b p : ℤ) :=
    mul_nonneg (by omega) (by positivity)
  have L' := mul_le_mul (show 2*A-X p.val.1-X p.val.2 ≤ 2*(h : ℤ) by omega)
    le (by positivity) (by positivity)
  have U' := mul_le_mul (show 2*B-Y p.val.1-Y p.val.2 ≤ 2*(h : ℤ) by omega)
    lf (by positivity) (by positivity)
  constructor <;> linarith [chordline p]

def stamp (A B : ℤ) (p : Ch S X Y) :=
  ((A - X p.val.2 + (B - Y p.val.1)).toNat / den p)
lemma slots (p : Ch S X Y) :
    (stamp A B p + scale p) * den p < h := by
  obtain ⟨l,r,_⟩ := chord p
  have := t.corner _ l
  have := t.corner _ r
  have := t.cap _ l
  have := t.cap _ r
  obtain ⟨e,f⟩ := factors p
  rw [← Nat.cast_mul] at e f
  rw [Nat.add_mul]
  have z := Nat.div_mul_le_self (A - X p.val.2 + (B - Y p.val.1)).toNat (den p)
  unfold stamp
  rcases le_total (a p) (b p) with h' | h'
  · have k : den p = b p := max_eq_right h'
    rw [← k] at f;omega
  · have k : den p = a p := max_eq_left h'
    rw [← k] at e;omega

omit t in
lemma jump {x y : ℤ} {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b)
    (eq : x*a = y*b) (ord : 0 < x) : (max a b : ℕ) ≤ x+y := by
  have pos : 0 < y := by
    have e : 0 < y*(b:ℤ) := eq ▸ mul_pos ord (by exact_mod_cast ha)
    by_contra! bad;exact e.not_ge (mul_nonpos_of_nonpos_of_nonneg bad (by positivity))
  have e : x.toNat * a = y.toNat * b := by
    exact_mod_cast (show (x.toNat:ℤ)*a=(y.toNat:ℤ)*b by rw [Int.toNat_of_nonneg ord.le, Int.toNat_of_nonneg pos.le,eq])
  have := Nat.le_of_dvd (show 0 < x.toNat by omega)
    (hc.symm.dvd_of_dvd_mul_right (show b ∣ x.toNat*a by rw [e];exact dvd_mul_left _ _))
  have := Nat.le_of_dvd (show 0 < y.toNat by omega)
    (hc.dvd_of_dvd_mul_right (show a ∣ y.toNat*b by rw [← e];exact dvd_mul_left _ _))
  omega

lemma coded (p q : Ch S X Y) (hd : den p = den q) (he : off p = off q)
    (hk : scale p = scale q) (hj : stamp A B p = stamp A B q) : p = q := by
  have ea : a p = a q := by unfold den at hd;unfold off at he;omega
  have eb : b p = b q := by unfold den at hd;unfold off at he;omega
  obtain ⟨p1,p2,_⟩ := chord p
  obtain ⟨q1,q2,_⟩ := chord q
  obtain ⟨xp,yp⟩ := factors p
  obtain ⟨xq,yq⟩ := factors q
  rw [← hk,← ea] at xq
  rw [← hk,← eb] at yq
  have cp := chordline p
  have cq := chordline q
  rw [← ea,← eb] at cq
  have e : (X p.val.2-X q.val.2) * a p = (Y p.val.1-Y q.val.1) * b p := by
    have m := congrArg (fun r => (a p : ℤ)*r) (xp.trans xq.symm)
    have n := congrArg (fun r => (b p : ℤ)*r) (yp.trans yq.symm)
    linarith only [cp,cq,m,n]
  have d1 := t.cap _ p2
  have d2 := t.cap _ q2
  have d3 := t.cap _ p1
  have d4 := t.cap _ q1
  have abp := ab p
  have hc : Nat.Coprime (a p) (b p) := Nat.coprime_div_gcd_div_gcd (scale_pos p)
  let U (r : Ch S X Y) := (A-X r.val.2+(B-Y r.val.1)).toNat
  have jp : U p / den p = U q / den p := by simpa [stamp,U,hd] using hj
  have gap (i j : ℕ) (eq : i / den p = j / den p) : i < j + den p := by
    have h1 := Nat.mod_add_div i (den p)
    have h2 := Nat.mod_add_div j (den p)
    rw [eq] at h1
    have := Nat.mod_lt i abp.2.2.1
    omega
  have g1 := gap _ _ jp
  have g2 := gap _ _ jp.symm
  unfold U at g1 g2
  rcases lt_trichotomy (X p.val.2) (X q.val.2) with h|h|h
  · have e' : (X q.val.2-X p.val.2)*a p = (Y q.val.1-Y p.val.1)*b p := by linarith
    have := jump abp.1 abp.2.1 hc e' (by omega)
    unfold den at g1;omega
  · rw [h,sub_self,zero_mul] at e
    have y := (mul_eq_zero.mp e.symm).resolve_right (show (b p : ℤ) ≠ 0 by omega)
    exact Subtype.ext (Prod.ext (t.inj _ p1 _ q1 (by omega) (by omega))
      (t.inj _ p2 _ q2 h (by omega)))
  · have := jump abp.1 abp.2.1 hc e (by omega)
    unfold den at g2;omega

def dirs (S : Finset α) (X Y : α → ℤ) (d : ℕ) :=
  ((univ : Finset (Ch S X Y)).filter (fun p => den p = d)).image off

lemma fiber (d : ℕ) (hd : 0 < d) (e : ℤ) :
    (((univ : Finset (Ch S X Y)).filter (fun p => den p = d)).filter
      (fun p => off p = e)).card ≤ (h / d + 1).choose 2 := by
  let U := range (h/d+1)
  have hc : (U ×ˢ U |>.filter (fun p => p.1 < p.2)).card = (h/d+1).choose 2 := by
    rw [card_product_filter_lt,show U.card = _ from card_range _]
  rw [← hc]
  apply card_le_card_of_injOn (fun p => (stamp A B p,stamp A B p+scale p))
  · intro p hp
    have e' := slots t p
    rw [(mem_filter.mp (mem_filter.mp hp).1).2] at e'
    have := (Nat.le_div_iff_mul_le hd).mpr e'.le
    have := scale_pos p
    simp only [mem_coe,mem_product,mem_filter,U,mem_range]
    omega
  · intro p hp q hq eq
    simp only [mem_coe,mem_filter,Prod.mk.injEq] at hp hq eq
    exact coded t p q (by grind) (by grind) (by omega) eq.1

lemma count (d : ℕ) (hd : 0 < d) :
    (((univ : Finset (Ch S X Y)).filter (fun p => den p = d))).card ≤
      (dirs S X Y d).card * (h/d+1).choose 2 := by
  let T := (univ : Finset (Ch S X Y)).filter (fun p => den p = d)
  have h' := sum_le_sum (s := dirs S X Y d) (fun e _ => fiber t d hd e)
  unfold dirs at h'
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun p hp => mem_image_of_mem off hp),
      sum_const,smul_eq_mul] at h'
  exact h'
end Chords

namespace Chords
open Finset
variable {α : Type} {S : Finset α} {A B : ℤ} {h : ℕ} {X Y : α → ℤ}
variable (t : Triangle S X Y A B h)
include t
lemma wide (d : ℕ) (N : ℕ) (hN : 0 < N) (hA : (N:ℤ) ≤ 2*A) (hB : (N:ℤ) ≤ 2*B) :
    ((dirs S X Y d).card:ℝ) ≤ 4*h/(N:ℝ)*d + 1 := by
  let D := dirs S X Y d
  by_cases hn : D.Nonempty
  · let l := D.min' hn
    let u := D.max' hn
    have hsub : D ⊆ Icc l u := fun e he => mem_Icc.mpr ⟨min'_le D _ he,le_max' D _ he⟩
    have cap := card_le_card hsub
    rw [Int.card_Icc] at cap
    have lu : l ≤ u := min'_le D _ (max'_mem D hn)
    obtain ⟨p,hp,ep⟩ := mem_image.mp (show l ∈ dirs S X Y d from min'_mem D hn)
    obtain ⟨q,hq,eq⟩ := mem_image.mp (show u ∈ dirs S X Y d from max'_mem D hn)
    have dp := (mem_filter.mp hp).2
    have dq := (mem_filter.mp hq).2
    have e1 := (span t p).1
    have e2 := (span t q).2
    rw [dp] at e1
    rw [dq] at e2
    have ax : a p ≤ a q ∧ b q ≤ b p := by
      unfold den at dp dq
      unfold off at ep eq
      omega
    have ia := mul_le_mul_of_nonneg_right hA (show 0 ≤ (a q:ℤ)-a p by omega)
    have ib := mul_le_mul_of_nonneg_right hB (show 0 ≤ (b p:ℤ)-b q by omega)
    have diff : (N:ℤ) * (u-l) ≤ 4*h*(d:ℤ) := by
      rw [← eq,← ep,off,off];linarith
    have z : (N:ℤ) * ((D.card:ℤ)-1) ≤ 4*h*(d:ℤ) :=
      (mul_le_mul_of_nonneg_left (by omega) (by positivity)).trans diff
    have zz : (N:ℝ) * ((D.card:ℝ)-1) ≤ 4*h*(d:ℝ) := by exact_mod_cast z
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm]
    exact zz
  · rw [show dirs S X Y d = ∅ from not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

lemma narrow (d : ℕ) (N : ℕ) (hN : 0 < N) (hA : A ≤ N) (hB : B ≤ N)
    (u : ℝ) (hu : 0 ≤ u) (h1 : (N:ℝ)-A+h ≤ u) (h2 : (N:ℝ)-B+h ≤ u) :
    ((dirs S X Y d).card:ℝ) ≤ (2*u/(N:ℝ))*d := by
  let k := ⌊u*d/N⌋
  have sub : dirs S X Y d ⊆ (Icc (-k) k).erase 0 := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have dp := (mem_filter.mp hp).2
    have e1 := span t p
    rw [dp] at e1
    have z : ((N:ℤ)*off p) ≤ (N-A + h)*(d:ℤ) ∧ -((N:ℤ)*off p) ≤ (N-B+h)*(d:ℤ) := by
      unfold off
      have ad : (a p:ℤ) ≤ d := by unfold den at dp;omega
      have bd : (b p:ℤ) ≤ d := by unfold den at dp;omega
      have aa : 0 ≤ (N:ℤ)-A := by omega
      have bb : 0 ≤ (N:ℤ)-B := by omega
      have a0 : 0 ≤ (a p : ℤ) := by positivity
      have b0 : 0 ≤ (b p : ℤ) := by positivity
      constructor <;> linarith [mul_nonneg aa a0,mul_nonneg bb b0,
        mul_le_mul_of_nonneg_left ad aa,mul_le_mul_of_nonneg_left bd bb]
    have z1 : (N:ℝ) * (off p : ℝ) ≤ (N-(A:ℝ)+h)*d := by exact_mod_cast z.1
    have z2 : -((N:ℝ) * (off p : ℝ)) ≤ (N-(B:ℝ)+h)*d := by exact_mod_cast z.2
    refine mem_erase.mpr ⟨(ab p).2.2.2,mem_Icc.mpr ⟨?_,?_⟩⟩
    · rw [neg_le]
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (by positivity),Int.cast_neg,neg_mul,mul_comm]
      exact z2.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    · apply Int.le_floor.mpr
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact z1.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hc := card_le_card sub
  rw [card_erase_of_mem (mem_Icc.mpr (show -k ≤ 0 ∧ 0 ≤ k by omega)),Int.card_Icc] at hc
  have e : ((dirs S X Y d).card:ℤ) ≤ 2*k := by omega
  have z : ((dirs S X Y d).card:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast e
  exact z.trans ((mul_le_mul_of_nonneg_left (Int.floor_le (u*d/N)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
end Chords

namespace Chords
open Finset

lemma telescope (n : ℕ) :
    ∑ i ∈ range n, (1:ℝ) / (i+1 : ℝ)^2 ≤ 2 - 2/(n+1 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith

lemma logs (n : ℕ) (_hn : 0 < n) (b : ℝ) (hb : 1 + Real.log n ≤ b) :
    ∑ i ∈ range n, (1:ℝ)/(i+1:ℝ) ≤ b := by
  have h := (harmonic_le_one_add_log n).trans hb
  simpa [harmonic,one_div] using h

lemma logbound (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : n ≤ 2^k) :
    1 + Real.log n ≤ 1 + k*(7/10:ℝ) := by
  have h := Real.log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ 2^k by exact_mod_cast hk)
  rw [Real.log_pow] at h
  linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

lemma per (d h m r : ℕ) (hd : 0 < d) (L C : ℝ) (lm : (m:ℝ) ≤ L*d + C)
    (hr : r ≤ m * (h/d+1).choose 2) :
    2*(r:ℝ) ≤ (L*h^2+C*h)*(1/d) + C*h^2*(1/(d:ℝ)^2) + L*h := by
  have h0 : 2*r ≤ m*((h/d+1)*(h/d)) := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel] at hr
    have z := Nat.div_mul_le_self ((h/d+1)*(h/d)) 2
    nlinarith [Nat.mul_le_mul_left m z]
  let k := h/d
  have h1 : 2*(r:ℝ) ≤ m*((k+1:ℝ)*k) := by exact_mod_cast h0
  have h2 : (k:ℝ) ≤ (h:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self h d
  calc
    _ ≤ (m:ℝ)*((h/d+1:ℝ)*(h/d:ℝ)) := h1.trans (by gcongr)
    _ ≤ (L*d+C)*((h/d+1:ℝ)*(h/d:ℝ)) := by gcongr
    _ = _ := by field_simp; ring

variable {α : Type} {S : Finset α} {A B : ℤ} {h : ℕ} {X Y : α → ℤ}
variable (t : Triangle S X Y A B h)
include t

lemma total (L C b : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hp : 0 < h)
    (hb : 1 + Real.log h ≤ b)
    (hw : ∀ d, ((dirs S X Y d).card:ℝ) ≤ L*d + C) :
    2*((axis S X Y).card:ℝ) ≤ (L*h^2+C*h)*b + C*h^2*2 + L*h^2 := by
  let U := (univ : Finset (Ch S X Y))
  let f := fun p : Ch S X Y => den p - 1
  have all : ∀ p ∈ U, f p ∈ range h := by
    intro p _
    have z := slots t p
    have := Nat.mul_le_mul_right (den p) (show 1 ≤ stamp A B p + scale p by have := scale_pos p;omega)
    apply mem_range.mpr;unfold f;omega
  have each (i : ℕ) (hi : i ∈ range h) :
      2*(((U.filter (fun p => f p = i)).card:ℝ)) ≤
        (L*h^2+C*h)*(1/(i+1:ℝ)) + C*h^2*(1/(i+1:ℝ)^2) + L*h := by
    have e : U.filter (fun p => f p = i) = U.filter (fun p => den p = i+1) := by
      apply filter_congr
      intro p _
      have := ab p
      unfold f;omega
    rw [e]
    simpa only [Nat.cast_add,Nat.cast_one,U] using
      per (i+1) h _ _ (by omega) L C (hw _) (count t (i+1) (by omega))
  have z := sum_le_sum each
  rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,filter_true_of_mem all,
      sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul] at z
  have hu : U.card = (axis S X Y).card := by simp [U,Ch]
  rw [hu] at z
  apply z.trans
  have q := (telescope h).trans (sub_le_self _ (by positivity))
  rw [show (h:ℝ)*(L*h) = L*h^2 by ring]
  gcongr
  exact logs h hp b hb
end Chords

namespace Chords
open Finset
variable {α : Type} {S : Finset α} {A B : ℤ} {h : ℕ} {X Y : α → ℤ}
variable (t : Triangle S X Y A B h)
include t

lemma partition (U : Finset α) (hs : U ⊆ S) (c : ℤ)
    (hu : ∀ p ∈ U, norm X Y p = c) :
    U.card ^ 2 ≤ 2 * U.card + 2 * ((axis S X Y).filter (fun p => norm X Y p.1 = c)).card := by
  classical
  let T := (axis S X Y).filter (fun p => norm X Y p.1 = c)
  let R := (U ×ˢ U).filter (fun p => X p.1 = Y p.2 ∧ Y p.1 = X p.2)
  have rc : R.card ≤ U.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp;exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq eq
      obtain ⟨pU,e1,e2⟩ := mem_filter.mp hp
      obtain ⟨qU,e3,e4⟩ := mem_filter.mp hq
      apply Prod.ext eq
      apply t.inj _ (hs (mem_product.mp pU).2) _ (hs (mem_product.mp qU).2)
      · rw [← e2,eq,e4]
      · rw [← e1,eq,e3]
  have step (p q : α) (hp : p ∈ U) (hq : q ∈ U) (lt : X p < X q)
      (ne : ¬ (X p = Y q ∧ Y p = X q)) : (p,q) ∈ T := by
    have e := (hu p hp).trans (hu q hq).symm
    have e' := e
    unfold norm at e'
    have pp := t.pos _ (hs hp)
    have qp := t.pos _ (hs hq)
    have leg : Y q < Y p := by nlinarith
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs hp,hs hq⟩,lt,leg,e,?_⟩,hu _ hp⟩
    intro diff
    change X q-X p = Y p-Y q at diff
    have dh : (X q-X p) * ((X q+X p)-(Y p+Y q)) = 0 := by
      nlinarith [congrArg (fun z => z * (Y p+Y q)) diff]
    have dh' := (mul_eq_zero.mp dh).resolve_left (by omega)
    exact ne ⟨by omega,by omega⟩
  have sub : U ×ˢ U ⊆ (U.image (fun p => (p,p)) ∪ R) ∪ (T ∪ T.image Prod.swap) := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    by_cases ne : X p = Y q ∧ Y p = X q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpq,ne⟩))
    rcases lt_trichotomy (X p) (X q) with l|l|l
    · exact mem_union_right _ (mem_union_left _ (step _ _ hp hq l ne))
    · have e := (hu p hp).trans (hu q hq).symm
      unfold norm at e
      rw [l] at e
      have pp := (t.pos _ (hs hp)).2
      have qp := (t.pos _ (hs hq)).2
      have eq : p = q := t.inj _ (hs hp) _ (hs hq) l (by nlinarith)
      subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(q,p),
        step _ _ hq hp l (fun e => ne ⟨e.2.symm,e.1.symm⟩),rfl⟩))
  rw [sq,← card_product]
  apply (card_le_card sub).trans
  rw [two_mul,two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (card_union_le _ _).trans (Nat.add_le_add card_image_le rc)
  · exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)

lemma hits (old : Finset ℤ) :
    (S.filter (fun p => norm X Y p ∈ old)).card ^ 2 ≤ old.card *
      (2 * (S.filter (fun p => norm X Y p ∈ old)).card + 2 * (axis S X Y).card) := by
  let r (c : ℤ) := (S.filter fun p => norm X Y p = c).card
  have m : ∑ c ∈ old, r c = (S.filter (fun p => norm X Y p ∈ old)).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  rw [← m]
  apply (sq_sum_le_card_mul_sum_sq (s := old) (f := r)).trans
  apply Nat.mul_le_mul_left
  have each (c : ℤ) (_ : c ∈ old) := partition t _ (filter_subset (fun p => norm X Y p = c) S)
    c (fun _ hp => (mem_filter.mp hp).2)
  have z := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_card_fiberwise_eq_card_filter (axis S X Y) old (fun p => norm X Y p.1)] at z
  exact z.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (card_filter_le _ _)))
end Chords

namespace Chords
open Finset
variable {α : Type} {S : Finset α} {A B : ℤ} {h : ℕ} {X Y : α → ℤ}

lemma hit_bound (t : Triangle S X Y A B h) (old : Finset ℤ) (r C : ℝ)
    (hC : 0 ≤ C) (hr : 0 < r) (hp : 0 < h)
    (hz : 2*((axis S X Y).card:ℝ) ≤ C*h^2)
    (budget : (old.card:ℝ)*(2*r+C) < r^2*h^2) :
    ((S.filter (fun p => norm X Y p ∈ old)).card:ℝ) < r*h^2 := by
  let H := ((S.filter (fun p => norm X Y p ∈ old)).card:ℝ)
  let m := (old.card:ℝ)
  have q : H^2 ≤ m*(2*H+2*((axis S X Y).card:ℝ)) := by
    unfold H m;exact_mod_cast hits t old
  have aux : H^2 ≤ m*(2*H+C*h^2) :=
    q.trans (mul_le_mul_of_nonneg_left (by linarith) (by unfold m;positivity))
  change m*(2*r+C) < _ at budget
  have mm : 0 ≤ m := by unfold m;positivity
  have less : 2*m < r*h^2 := by
    apply lt_of_mul_lt_mul_right _ hr.le
    nlinarith only [budget,mul_nonneg mm hC]
  change H < _
  by_contra! bad
  have inc := mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ H+r*h^2-2*m by linarith)
  have up := mul_lt_mul_of_pos_right budget (show (0:ℝ) < h^2 by positivity)
  linarith only [aux,inc,up]

lemma broad (t : Triangle S X Y A B h) (N : ℕ) (hn : 63813 ≤ N)
    (hA : (N:ℤ) ≤ 2*A) (hB : (N:ℤ) ≤ 2*B) (old : Finset ℤ)
    (hm : (old.card:ℝ) ≤ 40*h-N+520) (lo : 2900 ≤ h) (hi : h ≤ 100000) :
    ((S.filter (fun p => norm X Y p ∈ old)).card:ℝ) < 198/1000*h^2 := by
  have ng : (63813:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have hp : (2900:ℝ) ≤ h := by exact_mod_cast lo
  have b : 1+Real.log h ≤ 13 := by
    have z := logbound h (by omega) 17 (by omega)
    norm_num at z; linarith
  apply hit_bound t old _ (201/100 + 56*h/(N:ℝ)) (by positivity) (by norm_num) (by omega)
  · apply (total t _ _ _ (by positivity) (by norm_num) (by omega) b
      (wide t · N (by omega) hA hB)).trans
    ring_nf
    nlinarith only [hp]
  · have cap : (old.card:ℝ) ≤ 40*h-99*(N:ℝ)/100 := by linarith
    apply lt_of_mul_lt_mul_right _ np.le
    have w := mul_le_mul_of_nonneg_right cap
      (show 0 ≤ 2406/1000*(N:ℝ)+56*h by positivity)
    have z := mul_le_mul_of_nonneg_right ng (sq_nonneg (h:ℝ))
    field_simp
    nlinarith only [w,z,sq_nonneg ((h:ℝ)-N/10),sq_pos_of_pos np]

lemma middle (t : Triangle S X Y A B h) (N : ℕ) (hn : 63813 ≤ N)
    (hA : A ≤ N) (hB : B ≤ N) (old : Finset ℤ) (u : ℝ)
    (hu : 350 ≤ u) (up : u ≤ (N:ℝ)/20)
    (lo : 37*u/40 ≤ h) (hi : (h:ℝ) ≤ 37*u/40+1)
    (ax : (N:ℝ) - A ≤ u) (ay : (N:ℝ)-B ≤ u)
    (hm : (old.card:ℝ) ≤ 8*(2*u+1)) :
    ((S.filter (fun p => norm X Y p ∈ old)).card:ℝ) < 19/100*h^2 := by
  have ng : (63813:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ) < N := by linarith
  have hp : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith)
  have pu : 0 < u := by linarith
  apply hit_bound t old _ (7*u/10000) (by positivity) (by norm_num) hp
  · let b := 1 + Real.log h
    have ratio : (b+1)*4 ≤ 7*(N:ℝ)/10000 := by
      by_cases e : h ≤ 4096
      · have z := logbound h hp 12 (by omega)
        norm_num at z;unfold b;linarith
      · have z : b ≤ 1 + 7*(Real.log h / 4) := by
          unfold b
          have := Real.log_nonneg (show (1:ℝ) ≤ h by exact_mod_cast hp)
          linarith
        have hh : (4096:ℝ) ≤ h := by exact_mod_cast (show 4096 ≤ h by omega)
        have xr := Real.log_le_sub_one_of_pos (show (0:ℝ) < h/4096 by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at xr
        have l : Real.log 4096 ≤ 84/10 := by
          rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow]
          norm_num;linarith [Real.log_two_lt_d9]
        unfold b;linarith
    have cw (d : ℕ) := narrow t d N (by omega) hA hB (2*u) (by linarith) (by linarith) (by linarith)
    apply (total t (2*(2*u)/N) 0 b (by positivity) le_rfl hp le_rfl (fun d => by simpa using cw d)).trans
    have r := mul_le_mul_of_nonneg_right ratio (show 0 ≤ u*(h:ℝ) by positivity)
    field_simp
    linarith
  · have hh : (37*u/40)^2 ≤ (h:ℝ)^2 := by gcongr
    have w := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*(19/100)+7*u/10000 by positivity)
    nlinarith only [w,hh,hu,mul_nonneg (sub_nonneg.mpr hu) pu.le]
end Chords

/- The corner setup, upper-representative lemmas and transfer to a swap are adapted
from @mathceo, proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H3.lean,
open-math-agents at 10beb9078865617c6cffce58a4e4e0e27a77cc83.
Here the budget is for all old hits at once. -/
namespace H2UniformCorners
open Finset
private theorem square_mod_two (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem deficit_sum_parity (N a b : ℤ) :
    ((N-a)^2+(N-b)^2) % 2 = (a+b) % 2 := by
  rw [Int.add_emod, square_mod_two, square_mod_two]
  omega

/-- The sum of deficits and the color determine the unordered coordinates. -/
theorem ordered_coordinates (N a b c d : ℤ) (sums : a+b = c+d)
    (colors : (N-a)^2+(N-b)^2 = (N-c)^2+(N-d)^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [show b = c+d-a by omega] at colors
  have prod : (a-c)*(a-d) = 0 := by nlinarith only [colors]
  rcases mul_eq_zero.mp prod with h | h
  · left; omega
  · right; omega

/-- A fixed color in a deficit-sum interval of width h occupies at most
h+2 lattice points. The coding assigns the two possible orders of each sum
to adjacent integer slots. Consecutive eligible sums differ by at least two. -/
theorem circle_points (S : Finset (ℕ × ℕ)) (N lo hi : ℕ) (color : ℤ)
    (bounds : ∀ p ∈ S, lo ≤ p.1+p.2 ∧ p.1+p.2 ≤ hi)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color) :
    S.card ≤ hi-lo+2 := by
  let code (p : ℕ × ℕ) := p.1+p.2-lo + if p.1 ≤ p.2 then 0 else 1
  suffices S.card ≤ (Finset.range (hi-lo+2)).card by simpa using this
  apply Finset.card_le_card_of_injOn code
  · intro p hp
    apply Finset.mem_range.mpr
    obtain ⟨hl, hh⟩ := bounds p hp
    dsimp [code]
    split <;> omega
  · intro p hp q hq heq
    have bp := bounds p hp
    have bq := bounds q hq
    have eqNorm := (norm p hp).trans (norm q hq).symm
    have eqParity : ((p.1:ℤ)+p.2)%2 = ((q.1:ℤ)+q.2)%2 := by
      rw [← deficit_sum_parity N p.1 p.2, ← deficit_sum_parity N q.1 q.2, eqNorm]
    dsimp [code] at heq
    split at heq <;> split at heq
    all_goals
      have sums : (p.1:ℤ)+p.2 = (q.1:ℤ)+q.2 := by omega
      rcases ordered_coordinates N p.1 p.2 q.1 q.2 sums eqNorm with h | h <;>
        apply Prod.ext <;> omega

/-- The small-radius choice of s satisfies the constraint on anchor weights. -/
theorem small_radius (N u : ℝ) (hu : 0 ≤ u) (ht : u ≤ N/20) :
    N*(37*u/40) ≤ N*u-3*u^2/2 := by
  nlinarith only [mul_nonneg hu (show 0 ≤ N-20*u by linarith)]
/-- Each of the first nine rows has normalized weight at most N/4+8. -/
theorem first_nine_weight (N i b : ℝ) (hn : 0 ≤ N) (hi : i ≤ 8) :
    N*(i+b)-(i^2+b^2) ≤ N*(N/4+8) := by
  nlinarith only [mul_nonneg hn (sub_nonneg.mpr hi), sq_nonneg i, sq_nonneg (b-N/2)]

/-- If both orientations of an old rook orbit yield eligible colors, its
upper representative lies in one of the first 64 rows. Here P and Q are the
normalized weights of the two rook orbits. -/
theorem two_orientations_depth (N t P Q i L L' : ℝ) (hn : 0 < N)
    (ht : t ≤ N/4+8) (hp : 0 ≤ P) (hi : i ≤ 2*Q)
    (hL : 2*N^2-4*N*t < L) (hL' : 2*N^2-4*N*t < L')
    (parallelogram : L+L' = 2*N^2-2*N*(P+Q)) : i < 64 := by
  have hQ : Q < 4*t-N-P := by
    by_contra! hc
    have h := mul_nonneg hn.le (sub_nonneg.mpr hc)
    nlinarith only [hL, hL', parallelogram, h]
  linarith

/-- Count each eligible orbit once and then count the double orientations.
A central singleton contributes to at most one of these two sets. -/
theorem count_orientations {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (k : ℕ) (orbits : (S ∪ T).card ≤ k) (both : (S ∩ T).card ≤ 64) :
    S.card+T.card ≤ k+64 := by
  have h := Finset.card_union_add_card_inter S T
  omega

/-- The affine choice joins the two endpoints of the allowed parabola. -/
theorem middle_radius (N u : ℝ) (lo : N/20 ≤ u) (hi : u ≤ N/6) :
    N*(N/80+27*u/40) ≤ N*u-3*u^2/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- The local row count fits the same linear cap as the large-radius count. -/
theorem middle_old_colors (N u : ℝ) (hn : 0 ≤ N) (lo : N/20 ≤ u) :
    8*(2*u+1) ≤ 40*(N/80+27*u/40)-N+520 := by linarith

/-- At s=N/8 each of the eight possible first orbits has at most N/2+1
choices of second orbit, and at most 64 choices of an additional orientation. -/
theorem wide_old_colors (N : ℝ) :
    8*(N/2+1+64) = 40*(N/8)-N+520 := by linarith
end H2UniformCorners
noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, (s.filter (fun x => f x i ∈ old)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) B circle
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, (s.filter (fun p => view σ p i ∈ old)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩
end H2Bridge
end

noncomputable section
/-! Selecting upper-half representatives and corner anchors on a half-turn
invariant rook board. The integer weight below equals N times the normalized
weight P in the corner proof. The parameter k gives rank 2k+1. -/

namespace H2CornerAnchors
open Finset

variable {N : ℕ}

def weight (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) : ℤ :=
  (i:ℤ)*(N-i)+(σ i:ℤ)*(N-σ i)

def upper (N : ℕ) : Finset (Fin (N+1)) :=
  univ.filter (fun i => i < i.rev)

def below (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset (Fin (N+1)) :=
  (upper N).filter (fun i => weight σ i < t)

def edge (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) : ℤ :=
  ((i:ℤ)-j)^2+((σ i:ℤ)-σ j)^2

theorem reverse_column (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    σ i.rev = (σ i).rev := by
  have h := DFunLike.congr_fun hs i.rev
  change (σ i.rev.rev).rev = σ i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem revval (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem weight_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    weight σ i.rev = weight σ i := by
  unfold weight
  rw [reverse_column σ hs, revval, revval]
  ring

theorem edge_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i j : Fin (N+1)) :
    edge σ i.rev j.rev = edge σ i j := by
  unfold edge
  simp only [reverse_column σ hs, revval]
  ring

private theorem first_rows_cap (σ : Equiv.Perm (Fin (N+1))) (k : ℕ)
    (i : Fin (N+1)) (hi : i.val ≤ 2*k) :
    4*weight σ i ≤ (N:ℤ)^2+8*k*N := by
  have le : (i:ℤ) ≤ 2*(k:ℤ) := by exact_mod_cast hi
  have h := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr le)
  unfold weight
  nlinarith only [h, sq_nonneg (i:ℤ), sq_nonneg ((N:ℤ)-2*σ i)]

/-- Among upper rows the (2k+1)st weight admits k+1 upper anchors in a
single strict quadrant. The estimate on the strict lower set allows ties.
The first 2k+1 rows give an explicit cap on the weight. -/
theorem rank (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (k : ℕ) (hn : 4*k < N) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 2*k+1 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧
      A ⊆ R ∧ A.card = k+1 ∧ (below σ t).card ≤ 2*k ∧
      4*t ≤ (N:ℤ)^2+8*k*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) := by
  let emb (r : Fin (2*k+1)) : Fin (N+1) := ⟨r.val, by have := r.isLt; omega⟩
  let U := (univ : Finset (Fin (2*k+1))).image emb
  have cardU : U.card = 2*k+1 := by
    have inj : Function.Injective emb := by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (N+1) => z.val) h)
    rw [show U = univ.image emb from rfl, card_image_of_injective _ inj, card_univ,
      Fintype.card_fin]
  have upperU (i : Fin (N+1)) (hi : i ∈ U) : i ∈ upper N ∧ i.val ≤ 2*k := by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    have rlt := r.isLt
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change r.val < (emb r).rev.val
      rw [Fin.val_rev]
      change r.val < N+1-(r.val+1)
      omega
    · change r.val ≤ 2*k
      omega
  let B := fun t : ℤ => (upper N).filter (fun i => weight σ i ≤ t)
  let T := (upper N).filter (fun i => 2*k+1 ≤ (B (weight σ i)).card)
  obtain ⟨j, jU, largest⟩ := U.exists_max_image (weight σ) (card_pos.mp (by omega))
  have jT : j ∈ T := by
    apply mem_filter.mpr
    refine ⟨(upperU j jU).1, ?_⟩
    rw [← cardU]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨(upperU i hi).1, largest i hi⟩)
  obtain ⟨r, rT, least⟩ := T.exists_min_image (weight σ) ⟨j,jT⟩
  let t := weight σ r
  have many : 2*k+1 ≤ (B t).card := (mem_filter.mp rT).2
  have few : (below σ t).card ≤ 2*k := by
    by_contra! bad
    obtain ⟨v, hv, largestV⟩ :=
      (below σ t).exists_max_image (weight σ) (card_pos.mp (by omega))
    have sub : below σ t ⊆ B (weight σ v) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, largestV i hi⟩
    have vT : v ∈ T :=
      mem_filter.mpr ⟨(mem_filter.mp hv).1, le_trans (by omega) (card_le_card sub)⟩
    exact ((mem_filter.mp hv).2).not_ge (least v vT)
  have cap : 4*t ≤ (N:ℤ)^2+8*k*N := by
    have low := least j jT
    have high := first_rows_cap σ k j (upperU _ jU).2
    change 4*weight σ r ≤ _
    linarith
  have lowSet : below σ t ⊆ B t := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
  have tieSize := card_sdiff_add_card_eq_card lowSet
  have room : 2*k+1-(below σ t).card ≤ (B t \ below σ t).card := by omega
  obtain ⟨E, subE, sizeE⟩ := exists_subset_card_eq room
  let R := below σ t ∪ E
  have dis : Disjoint (below σ t) E :=
    disjoint_left.mpr (fun _ hi he => (mem_sdiff.mp (subE he)).2 hi)
  have sizeR : R.card = 2*k+1 := by
    change (below σ t ∪ E).card = _
    rw [card_union_of_disjoint dis]
    omega
  have lowR : below σ t ⊆ R := subset_union_left
  have subR : R ⊆ B t :=
    union_subset lowSet (fun _ hi => (mem_sdiff.mp (subE hi)).1)
  let L := R.filter (fun i => σ i < (σ i).rev)
  have splitCard := card_sdiff_add_card_eq_card (show L ⊆ R from filter_subset _ _)
  have members (A : Finset (Fin (N+1))) (sub : A ⊆ B t) (i : Fin (N+1)) (hi : i ∈ A) :
      i < i.rev ∧ weight σ i ≤ t := by
    obtain ⟨hup, hle⟩ := mem_filter.mp (sub hi)
    exact ⟨(mem_filter.mp hup).2, hle⟩
  by_cases left : k+1 ≤ L.card
  · obtain ⟨A, sub, size⟩ := exists_subset_card_eq left
    have aR : A ⊆ R := sub.trans (filter_subset _ _)
    exact ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A (aR.trans subR),
      Or.inl (fun i hi => (mem_filter.mp (sub hi)).2)⟩
  · have right : k+1 ≤ (R \ L).card := by omega
    obtain ⟨A, sub, size⟩ := exists_subset_card_eq right
    have aR : A ⊆ R := fun i hi => (mem_sdiff.mp (sub hi)).1
    have bA : A ⊆ B t := aR.trans subR
    refine ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A bA, Or.inr ?_⟩
    intro i hi
    have hm := mem_sdiff.mp (sub hi)
    have neq : σ i ≠ (σ i).rev := by
      intro eq
      exact (members A bA i hi).1.ne (σ.injective (eq.trans (reverse_column σ hs i).symm))
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hm.2 (mem_filter.mpr ⟨hm.1,h⟩))) neq.symm

/-- Every row strictly below a threshold at most the central weight has
an upper representative strictly below it. -/
theorem rare_representative (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i : Fin (N+1)) (hi : weight σ i < t) : i ∈ below σ t ∨ i.rev ∈ below σ t := by
  rcases lt_trichotomy i i.rev with h | h | h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩)
  · exfalso
    have e : σ i = (σ i).rev := (congrArg σ h).trans (reverse_column σ hs i)
    have h₁ := revval i
    have h₂ := revval (σ i)
    rw [← h] at h₁
    rw [← e] at h₂
    have center : 2*weight σ i = (N:ℤ)^2 := by
      unfold weight
      nlinarith only [congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*i = 0 by omega),
        congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*σ i = 0 by omega)]
    omega
  · right
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using h⟩,
      by rwa [weight_rev σ hs]⟩

/-- An actual long old-edge color is realized from a rare upper row after
at most one half-turn. Both endpoints and the color live on the original board. -/
theorem edge_from_rare (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i j : Fin (N+1)) (far : 2*(N:ℤ)^2-4*t < edge σ i j) :
    ∃ r ∈ below σ t, ∃ w, edge σ r w = edge σ i j := by
  have low : weight σ i < t ∨ weight σ j < t := by
    by_contra! bad
    unfold weight at bad
    unfold edge at far
    nlinarith only [bad.1, bad.2, far, sq_nonneg ((N:ℤ)-i-j),
      sq_nonneg ((N:ℤ)-σ i-σ j)]
  have comm : edge σ j i = edge σ i j := by unfold edge; ring
  rcases low with hi | hj
  · rcases rare_representative σ hs ht i hi with h | h
    · exact ⟨i,h,j,rfl⟩
    · exact ⟨i.rev,h,j.rev,edge_rev σ hs i j⟩
  · rcases rare_representative σ hs ht j hj with h | h
    · exact ⟨j,h,i,comm⟩
    · exact ⟨j.rev,h,i.rev,(edge_rev σ hs j i).trans comm⟩

def farPartners (σ : Equiv.Perm (Fin (N+1))) (r : Fin (N+1)) (t : ℤ) :
    Finset (Fin (N+1)) :=
  univ.filter (fun j => 2*(N:ℤ)^2-4*t < edge σ r j)

def highColors (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset ℤ :=
  ((univ : Finset (Fin (N+1) × Fin (N+1))).filter (fun p =>
    p.1 < p.2 ∧ 2*(N:ℤ)^2-4*t < edge σ p.1 p.2)).image (fun p => edge σ p.1 p.2)

private theorem prefix_card (S : Finset (Fin (N+1))) (m : ℕ)
    (bound : ∀ i ∈ S, i.val < m) : S.card ≤ m := by
  rw [← card_range m]
  exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (bound i hi))
    (fun _ _ _ _ h => Fin.ext h)

private theorem double_short (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r j : Fin (N+1)) (ordered : j ≤ j.rev)
    (one : j ∈ farPartners σ r t) (two : j.rev ∈ farPartners σ r t) : j.val < 64 := by
  have h₁ := (mem_filter.mp one).2
  have h₂ := (mem_filter.mp two).2
  have para : edge σ r j + edge σ r j.rev =
      2*(N:ℤ)^2-2*(weight σ r+weight σ j) := by
    unfold edge weight
    rw [reverse_column σ hs, revval, revval]
    ring
  have nonneg (i : Fin (N+1)) : 0 ≤ (i:ℤ)*((N:ℤ)-i) := by
    have h := i.isLt
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have rpos : 0 ≤ weight σ r := add_nonneg (nonneg r) (nonneg (σ r))
  have half : (j:ℤ) ≤ (j.rev:ℤ) := by exact_mod_cast ordered
  rw [revval] at half
  have rowBound : (N:ℤ)*j ≤ 2*weight σ j := by
    unfold weight
    nlinarith only [nonneg (σ j),
      mul_nonneg (Int.natCast_nonneg j.val) (show 0 ≤ (N:ℤ)-2*j by omega)]
  by_contra! h
  have deep : (64:ℤ) ≤ j := by exact_mod_cast h
  have scaled := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr deep)
  nlinarith only [h₁, h₂, para, cap, rpos, rowBound, scaled]

/-- At the ninth-weight threshold every first row has at most N/2+65
possible far partners, counting both orientations and a central singleton. -/
theorem far_partners_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r : Fin (N+1)) : (farPartners σ r t).card ≤ N/2+65 := by
  let E := farPartners σ r t
  let U := E.filter (fun j => j ≤ j.rev)
  let V := (E \ U).image Fin.rev
  have subsetU : U ⊆ E := filter_subset _ _
  have inject : Function.Injective (Fin.rev : Fin (N+1) → Fin (N+1)) := by
    intro i j h
    simpa only [Fin.rev_rev] using congrArg Fin.rev h
  have cardV : V.card = (E \ U).card := card_image_of_injective _ inject
  have upperV (i : Fin (N+1)) (hi : i ∈ V) : i ≤ i.rev := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_sdiff.mp hj
    have hlt : j.rev < j := lt_of_not_ge (fun le => h.2 (mem_filter.mpr ⟨h.1,le⟩))
    simpa only [Fin.rev_rev] using hlt.le
  have unionCap : (U ∪ V).card ≤ N/2+1 := by
    apply prefix_card
    intro i hi
    have h : i ≤ i.rev := (mem_union.mp hi).elim (fun h => (mem_filter.mp h).2) (upperV i)
    change i.val ≤ i.rev.val at h
    rw [Fin.val_rev] at h
    have := i.isLt
    omega
  have interCap : (U ∩ V).card ≤ 64 := by
    apply prefix_card
    intro i hi
    obtain ⟨ui, vi⟩ := mem_inter.mp hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp vi
    have jmem : j ∈ E := (mem_sdiff.mp hj).1
    have revmem : i.rev ∈ E := by rwa [← eq, Fin.rev_rev]
    exact double_short σ hs cap r i (mem_filter.mp ui).2 (subsetU ui) revmem
  have h₁ := card_union_add_card_inter U V
  have h₂ := card_sdiff_add_card_eq_card subsetU
  change E.card ≤ N/2+65
  omega

/-- Count actual old colors of all long edges of the half-turn board. -/
theorem high_colors_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (hn : 32 ≤ N)
    (cap : 4*t ≤ (N:ℤ)^2+32*N) (few : (below σ t).card ≤ 8) :
    (highColors σ t).card ≤ 4*N+520 := by
  have cap' : 2*t ≤ (N:ℤ)^2 := by
    have h : 0 ≤ (N:ℤ)-32 := by omega
    nlinarith only [cap, mul_nonneg (Int.natCast_nonneg N) h]
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap' i j far
    apply mem_biUnion.mpr
    exact ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  have one (r : Fin (N+1)) : (C r).card ≤ N/2+65 :=
    card_image_le.trans (far_partners_card σ hs cap r)
  calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, (N/2+65) := sum_le_sum (fun r _ => one r)
    _ = (below σ t).card*(N/2+65) := by simp
    _ ≤ 8*(N/2+65) := Nat.mul_le_mul_right _ few
    _ ≤ _ := by omega

/-- The five upper-quadrant anchors and the uniform global old-color count
for their ninth-weight threshold on the actual board. -/
theorem five_anchors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 32 ≤ N) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 9 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧ A ⊆ R ∧
      A.card = 5 ∧ (below σ t).card ≤ 8 ∧ 4*t ≤ (N:ℤ)^2+32*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) ∧
      (highColors σ t).card ≤ 4*N+520 := by
  obtain ⟨t,R,A,sizeR,low,sub,aR,size,few,cap,members,side⟩ := rank σ hs 4 (by omega)
  have cap' : 4*t ≤ (N:ℤ)^2+32*N := by simpa using cap
  exact ⟨t,R,A,sizeR,low,sub,aR,size,few,cap',members,side,high_colors_card σ hs hn cap' few⟩

end H2CornerAnchors
end

noncomputable section
/-! A corner cell specifies an ordered pair of rows. The first row carries
the rook whose distances are tested. Reversing the order may describe the same
transposition, while specifying a different cell. -/
namespace H2CornerCells
open Finset

variable {N : ℕ}

/-- For upper-left anchors the candidate column is measured from the right. -/
def flip (left : Bool) (j : Fin (N+1)) : Fin (N+1) := if left then j.rev else j

def anchorSide (left : Bool) (j : Fin (N+1)) : Prop :=
  if left then j < j.rev else j.rev < j

theorem common_side (σ : Equiv.Perm (Fin (N+1))) (A : Finset (Fin (N+1)))
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    ∃ left, ∀ i ∈ A, anchorSide left (σ i) := by
  rcases side with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

def offsets (N h : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter (fun d => d.1.val+d.2.val < h)

/-- Place the new rook at physical row d₁.rev and physical column flip left d₂. -/
def toRows (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) : Fin (N+1) × Fin (N+1) :=
  (d.1.rev, σ.symm (flip left d.2))

theorem toRows_injective (σ : Equiv.Perm (Fin (N+1))) (left : Bool) :
    Function.Injective (toRows σ left) := by
  intro p q h
  have h₁ := congrArg (fun z : Fin (N+1) × Fin (N+1) => z.1.rev) h
  have h₂ := congrArg (fun z : Fin (N+1) × Fin (N+1) => flip left (σ z.2)) h
  apply Prod.ext
  · simpa [toRows] using h₁
  · cases left <;> simpa [toRows,flip] using h₂

theorem swapped_position (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) :
    (σ * Equiv.swap (toRows σ left d).1 (toRows σ left d).2) (toRows σ left d).1 =
      flip left d.2 := by
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
  exact σ.apply_symm_apply _

def triangle (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (offsets N h).image (toRows σ left)

def cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (triangle σ left h).filter (fun p => p.1 ≠ p.2 ∧ p.1.rev ≠ p.2)

/-- The exact integer triangle size; h can be the ceiling of a real cutoff. -/
theorem triangle_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ)
    (fits : h ≤ N+1) : (triangle σ left h).card = (h+1).choose 2 := by
  let code (d : Fin (N+1) × Fin (N+1)) := (d.1.val,h-d.2.val)
  have img : (offsets N h).image code = H2Counting.pairs (range (h+1)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      have z := (mem_filter.mp hd).2
      change (d.1.val,h-d.2.val) ∈ H2Counting.pairs (range (h+1))
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      change d.1.val < h-d.2.val
      omega
    · intro hp
      obtain ⟨both,lt⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp both
      have u := mem_range.mp hu
      have v := mem_range.mp hv
      let a : Fin (N+1) := ⟨p.1,by omega⟩
      let b : Fin (N+1) := ⟨h-p.2,by omega⟩
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change p.1+(h-p.2) < h
        omega
      · exact Prod.ext rfl (show h-(h-p.2) = p.2 by omega)
  have inj : Set.InjOn code ↑(offsets N h) := by
    intro p hp q hq eq
    have bp := (mem_filter.mp hp).2
    have bq := (mem_filter.mp hq).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p.1.val,h-p.2.val)=(q.1.val,h-q.2.val) from eq)
    exact Prod.ext (Fin.ext e₁) (Fin.ext (by omega))
  have c := congrArg Finset.card img
  rw [card_image_of_injOn inj,
    show (H2Counting.pairs (range (h+1))).card = (range (h+1)).card.choose 2 from
      card_product_filter_lt, card_range] at c
  exact (card_image_of_injective _ (toRows_injective σ left)).trans c

/-- A row in the projected triangle is recovered from a single offset below h. -/
theorem triangle_rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((triangle σ left h).image Prod.fst).card ≤ h := by
  suffices ((triangle σ left h).image Prod.fst).card ≤ (range h).card by simpa using this
  apply card_le_card_of_injOn (fun i : Fin (N+1) => i.rev.val)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have z := (mem_filter.mp hd).2
    apply mem_range.mpr
    simp only [toRows,Fin.rev_rev]
    omega
  · intro i _ j _ eq
    have e : i.rev = j.rev := Fin.ext eq
    simpa only [Fin.rev_rev] using congrArg Fin.rev e

theorem rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((cells σ left h).image Prod.fst).card ≤ h :=
  (card_le_card (image_subset_image (filter_subset _ _))).trans (triangle_rows σ left h)

/-- Excluded cells are covered by the unchanged and opposite mate choices
in each projected row. -/
theorem excluded_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    (triangle σ left h \ cells σ left h).card ≤ 2*h := by
  let R := (triangle σ left h).image Prod.fst
  let D := R.image (fun i => (i,i))
  let E := R.image (fun i => (i,i.rev))
  have cover : triangle σ left h \ cells σ left h ⊆ D ∪ E := by
    intro p hp
    obtain ⟨pt,pc⟩ := mem_sdiff.mp hp
    have rmem : p.1 ∈ R := mem_image_of_mem _ pt
    apply mem_union.mpr
    by_cases eq : p.1 = p.2
    · exact Or.inl (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl eq⟩)
    · have opposite : p.1.rev = p.2 := by
        by_contra hne
        exact pc (mem_filter.mpr ⟨pt,eq,hne⟩)
      exact Or.inr (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl opposite⟩)
  have hc := (card_le_card cover).trans (card_union_le D E)
  have d : D.card ≤ R.card := card_image_le
  have e : E.card ≤ R.card := card_image_le
  have r : R.card ≤ h := triangle_rows σ left h
  omega

theorem cell_count (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) (fits : h ≤ N+1) :
    (h+1).choose 2 ≤ (cells σ left h).card + 2*h := by
  have count := card_sdiff_add_card_eq_card
    (show cells σ left h ⊆ triangle σ left h from filter_subset _ _)
  rw [triangle_card σ left h fits] at count
  have bound := excluded_card σ left h
  omega

private theorem near_half {h : ℕ} (fits : 2*h ≤ N+1) (i : Fin (N+1))
    (small : i.val < h) : i < i.rev := by
  change i.val < i.rev.val
  rw [Fin.val_rev]
  omega

private theorem position (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ triangle σ left h) :
    p.1.rev < p.1 ∧ σ p.2 ≠ (σ p.2).rev ∧ ¬anchorSide left (σ p.2) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have a := near_half fits d.1 (by omega)
  have b := near_half fits d.2 (by omega)
  cases left <;> simp only [toRows,flip,anchorSide,Bool.false_eq_true,if_false,if_true,
    Equiv.apply_symm_apply,Fin.rev_rev] <;> omega

/-- The two rows and their half-turn mates are four distinct original rows. -/
theorem admissible (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) {h : ℕ} (fits : 2*h ≤ N+1)
    {p} (hp : p ∈ cells σ left h) : p.1 ≠ p.2 ∧
    ∀ i, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2) := by
  obtain ⟨pt,ne,mate⟩ := mem_filter.mp hp
  obtain ⟨row,col,_⟩ := position σ left fits pt
  have second : p.2.rev ≠ p.2 := by
    intro eq
    exact col ((congrArg σ eq).symm.trans (H2CornerAnchors.reverse_column σ hs p.2))
  have other : p.2.rev ≠ p.1 := by
    intro eq
    apply mate
    simpa only [Fin.rev_rev] using (congrArg Fin.rev eq).symm
  refine ⟨ne,?_⟩
  rintro i (rfl | rfl)
  · exact fun bad => bad.elim row.ne mate
  · exact fun bad => bad.elim other second

theorem anchor_stays (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) : i ≠ p.1 ∧ i ≠ p.2 := by
  obtain ⟨row,_,col⟩ := position σ left fits (mem_filter.mp hp).1
  constructor
  · intro eq
    exact row.not_gt (eq ▸ upper)
  · intro eq
    exact col (eq ▸ side)

theorem swapped_anchor (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) :
    (σ * Equiv.swap p.1 p.2) i = σ i := by
  obtain ⟨a,b⟩ := anchor_stays σ left fits hp upper side
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a b]

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have eq : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

def columnDepth (left : Bool) (j : Fin (N+1)) : ℕ := if left then j.val else j.rev.val

/-- Twice N times the anchor's normalized corner deficit F. -/
def cornerCost (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) : ℤ :=
  2*(N:ℤ)*(i+columnDepth left (σ i))-(i:ℤ)^2-(columnDepth left (σ i):ℤ)^2

theorem cornerCost_weight (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    cornerCost σ left i = (N:ℤ)*(i+columnDepth left (σ i))+H2CornerAnchors.weight σ i := by
  cases left <;> simp only [cornerCost,columnDepth,H2CornerAnchors.weight,Bool.false_eq_true,
    if_false,if_true,rev_number] <;> ring

theorem view_offsets (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    H2Bridge.view σ (toRows σ left d) i =
      ((N:ℤ)-i-d.1)^2+((N:ℤ)-columnDepth left (σ i)-d.2)^2 := by
  cases left <;> simp only [H2Bridge.view,toRows,flip,columnDepth,Bool.false_eq_true,if_false,
    if_true,Equiv.apply_symm_apply,rev_number] <;> ring

/-- An integer cutoff valid for real s too: every occupied depth sum is
at most ceil(s)-1. This gives the needed strict bound on the old color. -/
theorem view_high (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ} {t : ℤ}
    {p} (hp : p ∈ triangle σ left h) (i : Fin (N+1))
    (height : cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    2*(N:ℤ)^2-4*t < H2Bridge.view σ p i := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have bound : (d.1:ℤ)+d.2 ≤ (h-1:ℕ) := by omega
  have sumBound := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg N)
  unfold cornerCost at height
  rw [view_offsets]
  nlinarith only [height, sumBound, sq_nonneg (d.1:ℤ), sq_nonneg (d.2:ℤ),
    mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg d.1.val),
    mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (Int.natCast_nonneg d.2.val)]

theorem old_high {σ : Equiv.Perm (Fin (N+1))} {t c : ℤ}
    (present : c ∈ H2Bridge.colors σ) (large : 2*(N:ℤ)^2-4*t < c) :
    c ∈ H2CornerAnchors.highColors σ t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp present
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,large⟩,rfl⟩

/-- The three remaining certificate conditions refer to actual cell/anchor
labels, their multiplicity, and the scalar incidence budget. -/
theorem certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (old : Finset ℤ) (B : ℕ)
    (cover : ∀ p ∈ cells σ left h, ∀ i ∈ A,
      H2Bridge.view σ p i ∈ H2Bridge.colors σ → H2Bridge.view σ p i ∈ old)
    (circle : ∀ i ∈ A, 
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ old)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B + A.card.choose 2*h + (A.card-3)*(2*h) <
      (A.card-3)*(h+1).choose 2) : H2Bridge.certificate σ := by
  refine ⟨cells σ left h,A,old,B,h,fun _ hp => admissible σ hs left fits hp,
    fun _ hp i hi => anchor_stays σ left fits hp (anchors i hi).1 (anchors i hi).2,
    cover,circle,rows σ left h,?_⟩
  have many := Nat.mul_le_mul_left (A.card-3) (cell_count σ left h (by omega))
  rw [Nat.mul_add] at many
  have eq := congrArg (fun v => v*(cells σ left h).card) (Nat.sub_add_cancel three)
  simp only [Nat.add_mul] at eq
  omega

/-- Specialize the bridge to the actual long old colors of the ranked frame.
Only the anchor height, circle bound and scalar budget are geometric inputs. -/
theorem high_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (B : ℕ)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (circle : ∀ i ∈ A, 
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ H2CornerAnchors.highColors σ t)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B +
      A.card.choose 2*h + (A.card-3)*(2*h) < (A.card-3)*(h+1).choose 2) :
    H2Bridge.certificate σ :=
  certificate σ hs left h fits A anchors _ B
    (fun _ hp i hi present =>
      old_high present (view_high σ left (mem_filter.mp hp).1 i (height i hi)))
    circle three budget

theorem twice_triangle (h : ℕ) : 2*(h+1).choose 2 = h*(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 2*(h+1+1).choose (1+1) = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith only [ih]

end H2CornerCells
end

noncomputable section
/- The real inequalities used in the corner argument. Here N is the maximum
   coordinate. The geometric and number-theoretic hypotheses are separate. -/
namespace H2Bounds

/-- Difference between the squared corner radius and the squared rook radius. -/
def deficit (N a b : ℝ) := a * (N-a) + b * (N-b)

/-- Twice N times the normalized squared-distance deficit of an anchor
    seen from its opposite corner. -/
def corner (N a b : ℝ) := 2*N*(a+b) - a^2 - b^2

theorem weight (N a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 2*a ≤ N) (hb' : 2*b ≤ N) :
    N*(a+b) ≤ 2 * deficit N a b ∧
    (a+b)*(N-(a+b)) ≤ deficit N a b ∧
    corner N a b = N*(a+b) + deficit N a b ∧
    corner N a b ≤ 3 * deficit N a b := by
  unfold deficit corner
  have h₁ := mul_nonneg ha (sub_nonneg.mpr ha')
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hb')
  have h₃ := mul_nonneg ha hb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem opposite_cell (N a b i j : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    2*N^2 - ((N-a-i)^2 + (N-b-j)^2) ≤ corner N a b + 2*N*(i+j) := by
  unfold corner
  nlinarith [mul_nonneg ha hi, mul_nonneg hb hj]

/-- For actual coordinates on [0,N] the deficit is invariant under reversal. -/
theorem reflect (N a b : ℝ) : deficit N (N-a) b = deficit N a b := by
  unfold deficit
  ring

theorem old_edge (N a b c d : ℝ) :
    2 * (deficit N a b + deficit N c d) ≤ 2*N^2 - ((a-c)^2+(b-d)^2) := by
  unfold deficit
  nlinarith [sq_nonneg (N-a-c), sq_nonneg (N-b-d)]

theorem two_orientations (N a b c d : ℝ) :
    (a-c)^2+(b-d)^2 + ((a-(N-c))^2+(b-(N-d))^2) =
      2*N^2 - 2*(deficit N a b + deficit N c d) := by
  unfold deficit
  ring

theorem weight_inverse (N w u : ℝ) (hn : 0 < N) (_hu : 0 ≤ u) (_hut : 2*u ≤ N)
    (h₁ : N*w ≤ 2*u*(N-u)) (h₂ : w*(N-w) ≤ u*(N-u)) : w ≤ u := by
  have hmid : 2*w ≤ N := by
    by_contra! h
    nlinarith [mul_pos hn (show 0 < 2*w-N by linarith), sq_nonneg (N-2*u)]
  by_contra! h
  have hp := mul_pos (show 0 < w-u by linarith) (show 0 < N-w-u by linarith)
  nlinarith
theorem gap (N u : ℝ) (h₁ : N/6 ≤ u) (h₂ : u ≤ N/2) :
    N^2/8 ≤ N*u - 3*u^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
end H2Bounds
end

noncomputable section
namespace H2RankedCorners

open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem floor_between {x : ℝ} (positive : 0 ≤ x) {K : ℕ} (bound : x < (K:ℝ)) :
    ∃ k : ℕ, (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := by
  classical
  have existsN : ∃ n : ℕ, x < (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    refine ⟨k,?_,?_⟩
    · by_contra! h
      have m := Nat.find_min' existsN h
      omega
    · simpa [e] using above

theorem ceil_between {x : ℝ} (positive : 0 < x) {K : ℕ} (bound : x ≤ (K:ℝ)) :
    ∃ h : ℕ, x ≤ (h:ℝ) ∧ ((h-1:ℕ):ℝ) < x ∧ (h:ℝ) ≤ x+1 := by
  classical
  have existsN : ∃ n : ℕ, x ≤ (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    have lower : (k:ℝ) < x := by
      by_contra! h
      have m := Nat.find_min' existsN h
      omega
    exact ⟨k+1,by simpa [e] using above,by simpa using lower,by push_cast; linarith⟩

private theorem rev_coe (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem coordinate_bounds (left : Bool) (i j : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left j) :
    2*(i:ℝ) ≤ N ∧ 2*(columnDepth left j:ℝ) ≤ N := by
  have h : i.val < i.rev.val := upper
  have r := rev_coe i
  have c := rev_coe j
  constructor
  · exact_mod_cast (show 2*(i:ℤ) ≤ N by omega)
  · cases left
    · change j.rev.val < j.val at side
      change 2*(j.rev.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j.rev:ℤ) ≤ N by omega)
    · change j.val < j.rev.val at side
      change 2*(j.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j:ℤ) ≤ N by omega)

private theorem weight_eq (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    (weight σ i:ℝ) = (i:ℝ)*(N-i) + (columnDepth left (σ i):ℝ)*(N-columnDepth left (σ i)) := by
  have e : weight σ i = (i:ℤ)*(N-i) +
      (columnDepth left (σ i):ℤ)*(N-columnDepth left (σ i)) := by
    cases left <;> simp only [columnDepth,weight,Bool.false_eq_true,if_false,if_true,rev_coe] <;> ring
  exact_mod_cast e

/-- The rank bound on an actual corner anchor bounds its sum of depths. -/
theorem depth_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left (σ i)) {u : ℝ}
    (hn : 0 < (N:ℝ)) (rank : (weight σ i:ℝ) ≤ u*(N-u)) :
    (i:ℝ)+columnDepth left (σ i) ≤ u := by
  obtain ⟨a,b⟩ := coordinate_bounds left i (σ i) upper side
  let x : ℝ := i
  let y : ℝ := columnDepth left (σ i)
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have yp : 0 ≤ y := Nat.cast_nonneg _
  change 2*x ≤ N at a
  change 2*y ≤ N at b
  rw [weight_eq σ left i] at rank
  change x*(N-x)+y*(N-y) ≤ u*(N-u) at rank
  change x+y ≤ u
  have mid : 2*(x+y) ≤ N := by
    by_contra! h
    nlinarith only [mul_pos hn (sub_pos.mpr h),mul_nonneg xp (sub_nonneg.mpr a),
      mul_nonneg yp (sub_nonneg.mpr b),rank,sq_nonneg ((N:ℝ)-2*u)]
  by_contra! fail
  have sep : 0 < (N:ℝ)-(x+y)-u := by linarith
  nlinarith only [mul_pos (sub_pos.mpr fail) sep, mul_nonneg xp yp,rank]

/-- For h=ceil(s), every depth actually occurring in the triangular set is
strictly below s. This strictness survives the integer rank cutoff. -/
theorem height_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {u s : ℝ} {t : ℤ} {h : ℕ} (hn : 0 < (N:ℝ))
    (rank : weight σ i ≤ t) (threshold : (t:ℝ) = u*(N-u))
    (depth : (i:ℝ)+columnDepth left (σ i) ≤ u)
    (scale : (N:ℝ)*s ≤ N*u-3*u^2/2) (rounding : ((h-1:ℕ):ℝ) < s) :
    cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t := by
  rw [cornerCost_weight]
  have rank' : (weight σ i:ℝ) ≤ t := by exact_mod_cast rank
  have z := mul_le_mul_of_nonneg_left depth hn.le
  have r := mul_lt_mul_of_pos_left rounding hn
  have e : (N:ℝ)*(i+columnDepth left (σ i))+(weight σ i:ℝ)+2*N*(h-1:ℕ) < 4*(t:ℝ) := by
    nlinarith only [z,r,scale,rank',threshold]
  exact_mod_cast e


private theorem opposite_row (σ : Equiv.Perm (Fin (N+1))) (r j : Fin (N+1))
    (upper : r < r.rev) {u : ℝ} {t : ℤ} (hi : 4*u ≤ N)
    (threshold : (t:ℝ) = u*(N-u)) (far : 2*(N:ℤ)^2-4*t < edge σ r j) :
    (j.rev:ℝ) < 2*u := by
  have revR : (r.rev:ℝ) = N-r := by exact_mod_cast rev_coe r
  have revJ : (j.rev:ℝ) = N-j := by exact_mod_cast rev_coe j
  have rle : (r:ℝ) ≤ r.rev := by exact_mod_cast (show r.val ≤ r.rev.val from upper.le)
  have rn : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have jn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have pc (a : Fin (N+1)) : (σ a:ℝ) ≤ N := by
    exact_mod_cast (show (σ a).val ≤ N from Nat.le_of_lt_succ (σ a).isLt)
  have p0 (a : Fin (N+1)) : 0 ≤ (σ a:ℝ) := Nat.cast_nonneg _
  have bound : 2*(N:ℝ)^2-4*(t:ℝ) < ((r:ℝ)-j)^2+((σ r:ℝ)-σ j)^2 := by
    unfold edge at far
    exact_mod_cast far
  by_contra! fail
  have h₁ : 0 ≤ (N:ℝ)-2*u-((r:ℝ)-j) := by linarith
  have h₂ : 0 ≤ (N:ℝ)-2*u+((r:ℝ)-j) := by linarith
  have h₃ : 0 ≤ (N:ℝ)-((σ r:ℝ)-σ j) := by linarith [pc r,p0 j]
  have h₄ : 0 ≤ (N:ℝ)+((σ r:ℝ)-σ j) := by linarith [pc j,p0 r]
  nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₃ h₄,bound,threshold]

/-- The opposite row of every sufficiently long edge lies in a single
boundary strip after choosing the rare upper representative. -/
theorem local_colors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} {u : ℝ}
    (pos : 0 ≤ u) (hi : 4*u ≤ N) (threshold : (t:ℝ) = u*(N-u))
    (few : (below σ t).card ≤ 8) : ((highColors σ t).card:ℝ) ≤ 8*(2*u+1) := by
  have cap : 2*t ≤ (N:ℤ)^2 := by
    have e : 2*(t:ℝ) ≤ (N:ℝ)^2 := by nlinarith only [threshold,sq_nonneg ((N:ℝ)-u),sq_nonneg u]
    exact_mod_cast e
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap i j far
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  obtain ⟨k,klow,khigh⟩ := floor_between (show 0≤2*u by linarith)
    (K := N+1) (by push_cast; linarith)
  let m := k+1
  have one (r : Fin (N+1)) (hr : r ∈ below σ t) : (C r).card ≤ m := by
    apply card_image_le.trans
    rw [← card_range m]
    apply card_le_card_of_injOn (fun j : Fin (N+1) => j.rev.val)
    · intro j hj
      have e := opposite_row σ r j (mem_filter.mp (mem_filter.mp hr).1).2 hi threshold (mem_filter.mp hj).2
      apply mem_range.mpr
      have v : (j.rev.val:ℝ) < (k+1:ℕ) := by push_cast; linarith
      exact_mod_cast v
    · intro i _ j _ h
      simpa using congrArg Fin.rev (Fin.ext h : i.rev=j.rev)
  have count : (highColors σ t).card ≤ 8*m := calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, m := sum_le_sum one
    _ = (below σ t).card*m := by simp
    _ ≤ 8*m := Nat.mul_le_mul_right _ few
  have realCount : ((highColors σ t).card:ℝ) ≤ 8*(m:ℝ) := by exact_mod_cast count
  have fm : (m:ℝ) ≤ 2*u+1 := by
    dsimp [m]
    push_cast
    linarith
  linarith

theorem radius {N t : ℝ} (np : 0 ≤ N) (tn : 0 ≤ t) (low : 4*t ≤ N^2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ N/2 ∧ t=u*(N-u) := by
  let r := Real.sqrt (N^2-4*t)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2=N^2-4*t := Real.sq_sqrt (by linarith)
  have upper : r≤ N := by
    by_contra! bad
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ r+N by linarith),
       mul_pos (sub_pos.mpr bad) (show 0 < r+N by linarith),eq,tn]
  exact ⟨(N-r)/2,by linarith,by linarith,by nlinarith only [eq]⟩

end H2RankedCorners
end

noncomputable section
namespace CornerGain
open Finset H2CornerCells H2CornerAnchors H2RankedCorners
variable {N : ℕ}

private theorem flip_flip (left : Bool) (j : Fin (N+1)) : flip left (flip left j)=j := by
  cases left <;> simp [H2CornerCells.flip]

def rowLeg (i r : Fin (N+1)) : ℤ := (N:ℤ)-i-r.rev
def colLeg (left : Bool) (j c : Fin (N+1)) : ℤ := (N:ℤ)-columnDepth left j-flip left c

theorem both_legs (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    rowLeg i (toRows σ left d).1 = (N:ℤ)-i-d.1 ∧
    colLeg left (σ i) (σ (toRows σ left d).2) = (N:ℤ)-columnDepth left (σ i)-d.2 := by
  simp only [rowLeg,colLeg,toRows,Equiv.apply_symm_apply,Fin.rev_rev,flip_flip,and_self]

theorem legs_inj (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {p q : Fin (N+1) × Fin (N+1)} (x : rowLeg i p.1 = rowLeg i q.1)
    (y : colLeg left (σ i) (σ p.2) = colLeg left (σ i) (σ q.2)) : p=q := by
  unfold rowLeg at x
  unfold colLeg at y
  have a : p.1.rev = q.1.rev := Fin.ext (by omega)
  have b : flip left (σ p.2) = flip left (σ q.2) := Fin.ext (by omega)
  have r := congrArg Fin.rev a
  have c := congrArg (flip left) b
  rw [flip_flip,flip_flip] at c
  exact Prod.ext (by simpa only [Fin.rev_rev] using r) (σ.injective c)

lemma legs (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (hi : i < i.rev ∧ anchorSide left (σ i)) {h : ℕ} (fits : 2*h ≤ N)
    (old : Finset ℤ) :
    ∃ X Y : Fin (N+1) × Fin (N+1) → ℤ,
      Chords.Triangle (cells σ left h) X Y ((N:ℤ)-i) ((N:ℤ)-columnDepth left (σ i)) h ∧
      ((cells σ left h).filter fun p => H2Bridge.view σ p i ∈ old) =
      ((cells σ left h).filter fun p => Chords.norm X Y p ∈ old) := by
  let X (p : Fin (N+1) × Fin (N+1)) := rowLeg i p.1
  let Y (p : Fin (N+1) × Fin (N+1)) := colLeg left (σ i) (σ p.2)
  have coord := coordinate_bounds left i _ hi.1 hi.2
  have x : 2*i.val ≤ N := by exact_mod_cast coord.1
  have y : 2*columnDepth left (σ i) ≤ N := by exact_mod_cast coord.2
  have bound (p) (hp : p ∈ cells σ left h) :
      (0 < X p ∧ 0 < Y p) ∧ (X p ≤ (N:ℤ)-i ∧ Y p ≤ (N:ℤ)-columnDepth left (σ i)) ∧
        (N:ℤ)-i-X p+((N:ℤ)-columnDepth left (σ i)-Y p) < h ∧
        H2Bridge.view σ p i = Chords.norm X Y p := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    have dlt := (mem_filter.mp hd).2
    unfold Chords.norm X Y
    rw [view_offsets,(both_legs σ left d i).1,(both_legs σ left d i).2]
    exact ⟨by omega,by omega,by omega,rfl⟩
  exact ⟨X,Y,⟨fun p hp => (bound p hp).1,fun p hp => (bound p hp).2.1,
    fun p hp => (bound p hp).2.2.1,fun _ _ _ _ => legs_inj σ left i⟩,
    filter_congr (fun p hp => by rw [(bound p hp).2.2.2])⟩

theorem five (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N)
    (A : Finset (Fin (N+1))) (size : A.card=5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (r : ℝ)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (cap : ∀ i ∈ A,
      (((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card:ℝ) < r*h^2)
    (budget : 5*r*(h:ℝ)^2 + 14*h < h^2) : H2Bridge.certificate σ := by
  let f := fun i => ((cells σ left h).filter fun p => H2Bridge.view σ p i ∈ highColors σ t).card
  apply high_certificate σ hs left h (by omega) A anchors t (A.sup f) height
    (fun i hi => le_sup (f := f) hi) (by omega)
  rw [size,twice_triangle]
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup A (card_pos.mp (by omega)) f
  rw [eq]
  have c : (f i : ℝ) < r*h^2 := cap i hi
  have c' : 5*(f i:ℝ)+10*h+2*(2*h) < (h:ℝ)*(h+1) := by
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  exact_mod_cast c'

private theorem at_scale (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N) (endN : N ≤ 790000)
    (A : Finset (Fin (N+1))) (size : A.card=5) (left : Bool)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (s : ℝ) (sp : (N:ℝ)*37/800 ≤ s) (fits : s ≤ (N:ℝ)/8)
    (height : ∀ i∈A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < s →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (old : ((highColors σ t).card:ℝ) ≤ 40*s-N+520) : H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  have en : (N:ℝ) ≤ 790000 := by exact_mod_cast endN
  obtain ⟨h,lo,strict,hi⟩ := ceil_between (show 0 < s by linarith) (K:=N) (by linarith)
  have fit : 2*h ≤ N := by exact_mod_cast (show 2*(h:ℝ) ≤ N by linarith)
  have hlo : 2900 ≤ h := by exact_mod_cast (show 2900 ≤ (h:ℝ) by linarith)
  have hhi : h ≤ 100000 := by exact_mod_cast (show (h:ℝ) ≤ 100000 by linarith)
  apply five σ hs left h fit A size anchors t (198/1000) (fun i hi => height i hi h strict)
  · intro i hi
    obtain ⟨X,Y,tri,e⟩ := legs σ left i (anchors i hi) fit (highColors σ t)
    rw [e]
    have c := coordinate_bounds left i _ (anchors i hi).1 (anchors i hi).2
    have ca : 2*i.val ≤ N := by exact_mod_cast c.1
    have cb : 2*columnDepth left (σ i) ≤ N := by exact_mod_cast c.2
    exact Chords.broad tri N big (by omega) (by omega) _ (by linarith) hlo hhi
  · nlinarith [show (2900:ℝ) ≤ h by exact_mod_cast hlo]
/-- A moderately wide corner uses the affine radius between N/20 and N/6.
For larger u, a triangle of width N/8 and the global old-color bound suffice. -/
theorem wide_rank (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N) (endN : N ≤ 790000)
    {u : ℝ} {t : ℤ} (lo : (N:ℝ)/20 ≤ u) (hi : u ≤ (N:ℝ)/2)
    (threshold : (t:ℝ)=u*(N-u)) (few : (below σ t).card ≤ 8)
    (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i))
    (globalOld : (highColors σ t).card ≤ 4*N+520) : H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  have np : 0 < (N:ℝ) := by linarith
  obtain ⟨left,sides⟩ := common_side σ A side
  have members' : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i) :=
    fun i h => ⟨(members i h).1,sides i h⟩
  have depth (i) (h : i∈A) : (i:ℝ)+columnDepth left (σ i) ≤ u := by
    apply depth_of_rank σ left i (members i h).1 (sides i h) np
    rw [← threshold]
    exact_mod_cast (members i h).2
  by_cases mid : u ≤ (N:ℝ)/6
  · let s := (N:ℝ)/80+27*u/40
    apply at_scale σ hs big endN A five left members' t s (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    · intro i h k strict
      exact height_of_rank σ left i np (members i h).2 threshold (depth i h)
        (H2UniformCorners.middle_radius N u lo mid) strict
    · exact (local_colors σ hs (by linarith) (by linarith) threshold few).trans
        (H2UniformCorners.middle_old_colors N u np.le lo)
  · apply at_scale σ hs big endN A five left members' t ((N:ℝ)/8) (by linarith) (by linarith)
    · intro i h k strict
      apply height_of_rank σ left i np (members i h).2 threshold (depth i h) _ strict
      have gap := H2Bounds.gap N u (by linarith) hi
      nlinarith only [gap]
    · have old : ((highColors σ t).card:ℝ) ≤ 4*N+520 := by exact_mod_cast globalOld
      linarith

/-- Above the quadratic threshold, corner cost is at most three times
the anchor weight, and radius N/8 fits the remaining height. -/
theorem above_quarter (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N) (endN : N ≤ 790000)
    {t : ℤ} (large : (N:ℤ)^2 ≤ 4*t) (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i))
    (globalOld : (highColors σ t).card ≤ 4*N+520) : H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  obtain ⟨left,sides⟩ := common_side σ A side
  apply at_scale σ hs big endN A five left (fun i h => ⟨(members i h).1,sides i h⟩) t
    ((N:ℝ)/8) (by linarith) (by linarith)
  · intro i hi h strict
    obtain ⟨bx,by'⟩ := coordinate_bounds left i (σ i) (members i hi).1 (sides i hi)
    have bx' : 2*(i:ℤ) ≤ N := by exact_mod_cast bx
    have by'' : 2*(columnDepth left (σ i):ℤ) ≤ N := by exact_mod_cast by'
    have nonx := mul_nonneg (Int.natCast_nonneg i.val) (sub_nonneg.mpr bx')
    have nony := mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (sub_nonneg.mpr by'')
    have eq := cornerCost_weight σ left i
    have height := eq
    unfold cornerCost at eq
    have d : cornerCost σ left i ≤ 3*weight σ i := by nlinarith only [eq,height,nonx,nony]
    have less : 8*((h-1:ℕ):ℤ) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ) < N by linarith)
    have prod := mul_lt_mul_of_pos_left less (show 0<(N:ℤ) by omega)
    nlinarith only [d,(members i hi).2,large,prod]
  · have old : ((highColors σ t).card:ℝ) ≤ 4*N+520 := by exact_mod_cast globalOld
    linarith
theorem small_rank_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N)
    {u : ℝ} {t : ℤ} (hu : 350 ≤ u) (hi : u ≤ (N:ℝ)/20)
    (threshold : (t:ℝ) = u*(N-u)) (few : (below σ t).card ≤ 8)
    (A : Finset (Fin (N+1))) (five : A.card=5)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    H2Bridge.certificate σ := by
  obtain ⟨left,sides⟩ := common_side σ A side
  have big : (63813:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  let s := 37*u/40
  have sp : 0 < s := by dsimp [s]; linarith
  obtain ⟨h,hlo,hstrict,hhi⟩ := ceil_between sp (K := N) (by dsimp [s]; linarith)
  have fits : 2*h ≤ N := by exact_mod_cast (show 2*(h:ℝ) ≤ N by dsimp [s] at hhi;linarith)
  have depth (i) (hiA : i ∈ A) : (i:ℝ)+columnDepth left (σ i) ≤ u := by
    apply depth_of_rank σ left i (members i hiA).1 (sides i hiA) np
    rw [← threshold]
    exact_mod_cast (members i hiA).2
  have anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i) :=
    fun i hi => ⟨(members i hi).1,sides i hi⟩
  apply CornerGain.five σ hs left h fits A five anchors t (19/100)
  · intro i hiA
    exact height_of_rank σ left i np (members i hiA).2 threshold (depth i hiA)
      (H2UniformCorners.small_radius N u (by linarith) hi) hstrict
  · intro i hiA
    obtain ⟨X,Y,tri,e⟩ := legs σ left i (anchors i hiA) fits (highColors σ t)
    rw [e]
    have d := depth i hiA
    apply Chords.middle tri N hn (by omega) (by omega) _ u hu hi hlo hhi
    · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (columnDepth left (σ i))]
    · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
    · exact local_colors σ hs (by linarith) (by linarith) threshold few
  · have l : (320:ℝ) ≤ h := by dsimp [s] at hlo;linarith
    nlinarith
theorem alternatives {N : ℕ} (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N) (endN : N ≤ 790000) :
    H2Bridge.certificate σ ∨
      ∃ (u : ℝ) (t : ℤ) (A : Finset (Fin (N+1))), u < 350 ∧ 0 ≤ u ∧
        (t:ℝ)=u*(N-u) ∧ A.card=5 ∧ (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
        ((∀ i∈A, σ i<(σ i).rev) ∨ (∀ i∈A, (σ i).rev<σ i)) := by
  obtain ⟨t,R,A,_,_,_,_,five,few,_,members,side,globalOld⟩ := five_anchors σ hs (by omega)
  by_cases high : (N:ℤ)^2 ≤ 4*t
  · exact Or.inl (above_quarter σ hs hn endN high A five members side globalOld)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0< A.card by omega)
  have wi := (members i hi).2
  have w0 : 0 ≤ weight σ i := by
    unfold weight
    have x := i.isLt
    have y := (σ i).isLt
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega))
      (mul_nonneg (Int.natCast_nonneg _) (by omega))
  have tr : 0 ≤ (t:ℝ) := by exact_mod_cast w0.trans wi
  have low : 4*(t:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (le_of_not_ge high)
  obtain ⟨u,u0,umax,eq⟩ := radius (Nat.cast_nonneg N) tr low
  by_cases wide : (N:ℝ)/20 ≤ u
  · exact Or.inl (wide_rank σ hs hn endN wide umax eq few A five members side globalOld)
  by_cases small : 350 ≤ u
  · exact Or.inl (small_rank_certificate σ hs hn small (by linarith) eq few A five members side)
  exact Or.inr ⟨u,t,A,by linarith,u0,eq,five,members,side⟩

end CornerGain
end

noncomputable section
namespace CornerGain
open Finset H2CornerCells H2CornerAnchors H2RankedCorners
variable {N : ℕ}
theorem one_sum (N d e : ℝ) (hn : 63813 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 709) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 709-d by linarith) (show 0 ≤ 709+d by linarith)
  nlinarith

theorem other_sum_le {N a b x y : ℤ} (hn : 63813 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 709)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ N) (yn : y ≤ N)
    (eq : (N-a)^2+(N-b)^2 = (N-x)^2+(N-y)^2) : x+y ≤ a+b := by
  have eN : x+y ≤ N := by
    by_contra! bad
    have c := mul_nonneg (show 0 ≤ N-x by omega) (show 0 ≤ N-y by omega)
    have d := mul_nonneg (show 0 ≤ x+y-N by omega) (show 0 ≤ 3*N-x-y by omega)
    have p := mul_pos (show 0 < N by omega) (show 0 < N-2*(a+b) by omega)
    nlinarith only [c,d,p,eq,sq_nonneg a,sq_nonneg b]
  have band : 4*N*((x+y)-(a+b)) ≤ 2*(x+y)^2-(a+b)^2 := by
    nlinarith only [eq,mul_nonneg hx hy,sq_nonneg (a-b)]
  have bandR : 4*(N:ℝ)*(((x+y:ℤ):ℝ)-((a+b:ℤ):ℝ)) ≤
      2*((x+y:ℤ):ℝ)^2-((a+b:ℤ):ℝ)^2 := by exact_mod_cast band
  have sep := one_sum (N:ℝ) ((a+b:ℤ):ℝ) ((x+y:ℤ):ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 ≤ a+b by omega))
    (by exact_mod_cast short) (by exact_mod_cast eN) (by linarith only [bandR])
  have lt : x+y-(a+b) < 2 := by exact_mod_cast sep
  have parity := congrArg (fun z : ℤ => z%2) eq
  change ((N-a)^2+(N-b)^2)%2 = ((N-x)^2+(N-y)^2)%2 at parity
  rw [H2UniformCorners.deficit_sum_parity,H2UniformCorners.deficit_sum_parity] at parity
  omega

 def deficits (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (p : Fin (N+1) × Fin (N+1)) : ℕ × ℕ :=
  (i.val+p.1.rev.val, columnDepth left (σ i)+(flip left (σ p.2)).val)

 theorem cell_data (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h) :
    let z := deficits σ left i p
    ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 = H2Bridge.view σ p i ∧
      z.1+z.2 ≤ i.val+columnDepth left (σ i)+(h-1) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  have small := (mem_filter.mp hd).2
  have inv (j : Fin (N+1)) : flip left (flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  simp only [deficits,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv,Nat.cast_add]
  rw [show H2Bridge.view σ (d.1.rev,σ.symm (flip left d.2)) i =
    H2Bridge.view σ (toRows σ left d) i from rfl, view_offsets]
  exact ⟨by ring,by omega⟩

theorem circle_two (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (c : ℤ) (hn : 63813 ≤ N)
    (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 709) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card ≤ 2 := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let S := T.image (deficits σ left i)
  have count : S.card=T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply legs_inj σ left i
    · unfold rowLeg
      omega
    · unfold colLeg
      omega
  have data (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=c ∧ z.1+z.2 ≤ 709 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    have e := cell_data σ left i pc
    exact ⟨e.1.trans col,e.2.trans depth⟩
  have compare {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : q.1+q.2 ≤ p.1+p.2 := by
    have a := data p hp
    have b := data q hq
    have upper : (q.1:ℤ) ≤ N ∧ (q.2:ℤ) ≤ N := by omega
    have e := other_sum_le (by exact_mod_cast hn) (Int.natCast_nonneg p.1)
      (Int.natCast_nonneg p.2) (by exact_mod_cast a.2) (Int.natCast_nonneg q.1)
      (Int.natCast_nonneg q.2) upper.1 upper.2 (a.1.trans b.1.symm)
    exact_mod_cast e
  change T.card ≤ 2
  rw [← count]
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · simp [empty]
  · have e := H2UniformCorners.circle_points S N (p.1+p.2) (p.1+p.2) c
        (fun q hq => ⟨compare hq hp,compare hp hq⟩) (fun q hq => (data q hq).1)
    simpa using e

 theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have e : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

 def rowDef (i j : Fin (N+1)) : ℤ := (N:ℤ)-|(i:ℤ)-j|

 theorem rowDef_range (i j : Fin (N+1)) :
    0 ≤ rowDef i j ∧ rowDef i j ≤ N := by
  have a := i.isLt
  have b := j.isLt
  unfold rowDef
  constructor
  · apply sub_nonneg.mpr
    rw [abs_le]
    omega
  · linarith only [abs_nonneg ((i:ℤ)-j)]

 theorem edge_norm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    ((N:ℤ)-rowDef i j)^2+((N:ℤ)-rowDef (σ i) (σ j))^2 = edge σ i j := by
  simp only [rowDef,sub_sub_cancel,sq_abs,edge]

 theorem old_sum (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h)
    (hn : 63813 ≤ N) (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 709)
    {r w : Fin (N+1)} (eq : H2Bridge.view σ p i = edge σ r w) :
    rowDef r w + rowDef (σ r) (σ w) ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by
  have v := cell_data σ left i hp
  let z := deficits σ left i p
  have a := rowDef_range r w
  have b := rowDef_range (σ r) (σ w)
  have short : z.1+z.2 ≤ 709 := v.2.trans depth
  have e := other_sum_le (by exact_mod_cast hn) (Int.natCast_nonneg z.1)
    (Int.natCast_nonneg z.2) (by exact_mod_cast short) a.1 b.1 a.2 b.2
    ((v.1.trans eq).trans (edge_norm σ r w).symm)
  have bound : (z.1:ℤ)+z.2 ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by exact_mod_cast v.2
  exact e.trans bound

/-- A pair of opposite row depths is unordered under half-turn symmetry.
The two parity diagonals of this triangle fold into the complementary
halves of a square of side 178. -/
 def longPairs (N : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter fun p => p.1.val ≤ p.2.val ∧ p.1.val+p.2.val ≤ 354

 theorem mem_longPairs (p : Fin (N+1) × Fin (N+1)) :
    p ∈ longPairs N ↔ p.1.val ≤ p.2.val ∧ p.1.val+p.2.val ≤ 354 := by
  simp [longPairs]

 def foldPair (x y : ℕ) : ℕ × ℕ :=
  if (y-x)%2=0 then (x+(y-x)/2,(y-x)/2) else ((y-x)/2,x+(y-x)/2+1)

set_option maxRecDepth 6000 in
theorem longPairs_card (N : ℕ) : (longPairs N).card ≤ 178^2 := by
  let S := (range 178) ×ˢ (range 178)
  have count : (longPairs N).card ≤ S.card := by
    apply card_le_card_of_injOn (fun p : Fin (N+1) × Fin (N+1) => foldPair p.1.val p.2.val)
    · intro p hp
      obtain ⟨ord,short⟩ := (mem_longPairs p).mp hp
      apply mem_product.mpr
      by_cases P : (p.2.val-p.1.val)%2=0 <;>
        simp only [foldPair,P,if_true,if_false,mem_range] <;> omega
    · intro p hp q hq eq
      obtain ⟨ordp,_⟩ := (mem_longPairs p).mp hp
      obtain ⟨ordq,_⟩ := (mem_longPairs q).mp hq
      change foldPair p.1.val p.2.val = foldPair q.1.val q.2.val at eq
      by_cases P : (p.2.val-p.1.val)%2=0 <;> by_cases Q : (q.2.val-q.1.val)%2=0 <;>
        simp only [foldPair,P,Q,if_true,if_false,Prod.mk.injEq] at eq <;>
        apply Prod.ext <;> apply Fin.ext <;> omega
  simpa [S,pow_two] using count

 def longColors (σ : Equiv.Perm (Fin (N+1))) : Finset ℤ :=
  (longPairs N).image (fun p => edge σ p.1 p.2.rev)

 theorem edge_comm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    edge σ i j = edge σ j i := by unfold edge; ring

 theorem long_mem_aux (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {i j : Fin (N+1)} (ord : i ≤ j)
    (short : rowDef i j ≤ 354) : edge σ i j ∈ longColors σ := by
  have h : (i:ℤ) ≤ j := by exact_mod_cast (show i.val ≤ j.val from ord)
  rw [rowDef,abs_of_nonpos (sub_nonpos.mpr h)] at short
  have rev := rev_number j
  have bound : i.val+j.rev.val ≤ 354 := by omega
  by_cases le : i.val ≤ j.rev.val
  · exact mem_image.mpr ⟨(i,j.rev),mem_filter.mpr ⟨mem_univ _,le,bound⟩,by simp⟩
  · refine mem_image.mpr ⟨(j.rev,i),(mem_longPairs _).mpr
      ⟨show j.rev.val ≤ i.val by omega,show j.rev.val+i.val ≤ 354 by omega⟩,?_⟩
    exact (edge_rev σ hs j i).trans (edge_comm σ j i)

 theorem long_mem (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i j : Fin (N+1))
    (short : rowDef i j ≤ 354) : edge σ i j ∈ longColors σ := by
  rcases le_total i j with h | h
  · exact long_mem_aux σ hs h short
  · rw [edge_comm σ i j]
    apply long_mem_aux σ hs h
    simpa only [rowDef,abs_sub_comm (j:ℤ) (i:ℤ)] using short

 theorem symmetry_inverse (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ.symm * Fin.revPerm = σ.symm := by
  apply Equiv.ext
  intro i
  change (σ.symm i.rev).rev = σ.symm i
  apply σ.injective
  rw [reverse_column σ hs,Equiv.apply_symm_apply,Fin.rev_rev,Equiv.apply_symm_apply]

 def denseColors (σ : Equiv.Perm (Fin (N+1))) : Finset ℤ :=
  longColors σ ∪ longColors σ.symm

theorem denseColors_card (σ : Equiv.Perm (Fin (N+1))) : (denseColors σ).card ≤ 63368 := by
  have one (π : Equiv.Perm (Fin (N+1))) : (longColors π).card ≤ 178^2 :=
    card_image_le.trans (longPairs_card N)
  exact (card_union_le _ _).trans (Nat.add_le_add (one σ) (one σ.symm))

 theorem dense_cover (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h)
    (hn : 63813 ≤ N) (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 709)
    (present : H2Bridge.view σ p i ∈ H2Bridge.colors σ) :
    H2Bridge.view σ p i ∈ denseColors σ := by
  obtain ⟨⟨r,w⟩,_,eq⟩ := mem_image.mp present
  change edge σ r w = H2Bridge.view σ p i at eq
  have e := old_sum σ left i hp hn depth eq.symm
  have bound : rowDef r w + rowDef (σ r) (σ w) ≤ 709 := by omega
  rw [← eq]
  apply mem_union.mpr
  by_cases row : rowDef r w ≤ 354
  · exact Or.inl (long_mem σ hs r w row)
  · right
    have old := long_mem σ.symm (symmetry_inverse σ hs) (σ r) (σ w) (by omega)
    have transposed : edge σ.symm (σ r) (σ w) = edge σ r w := by
      simp only [edge,Equiv.symm_apply_apply]
      ring
    rwa [transposed] at old

def depth (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) :=
  i.val + min (σ i).val (σ i).rev.val
def side (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) :=
  decide (σ i < (σ i).rev)
def box (σ : Equiv.Perm (Fin (N+1))) (l : Bool) (r : ℕ) :=
  univ.filter fun i => side σ i = l ∧ depth σ i < r

lemma box_coordinates (σ : Equiv.Perm (Fin (N+1))) {l : Bool} {r : ℕ}
    (hn : 63813 ≤ N) (hr : r ≤ 711) (i : Fin (N+1)) (hi : i ∈ box σ l r) :
    (i < i.rev ∧ anchorSide l (σ i)) ∧ i.val+columnDepth l (σ i) < r := by
  obtain ⟨e,d⟩ := (mem_filter.mp hi).2
  have v := rev_number i
  have u := rev_number (σ i)
  unfold depth at d
  unfold side at e
  cases l <;> simp only [anchorSide,columnDepth,if_true,if_false,Bool.false_eq_true,
    decide_eq_true_eq,decide_eq_false_iff_not,Fin.lt_def] at * <;> omega

def edgeSet (σ : Equiv.Perm (Fin (N+1))) (r D : ℕ) :=
  (univ.filter (fun z : Fin (N+1) => z.val < D)).biUnion fun z =>
    (box σ (side σ z) (min r (D-z.val))).image (fun y => edge σ y z.rev)

lemma edgeSet_count (σ : Equiv.Perm (Fin (N+1))) (r D a b M m : ℕ) (ab : a+b=D)
    (c1 : ∀ l, (box σ l r).card ≤ M) (c2 : ∀ l, (box σ l b).card ≤ m) :
    (edgeSet σ r D).card ≤ a*M+b*m := by
  let L := univ.filter (fun z : Fin (N+1) => z.val < D)
  let f := fun z : Fin (N+1) =>
    (box σ (side σ z) (min r (D-z.val))).image (fun y => edge σ y z.rev)
  have inc (l : Bool) (r s : ℕ) (h : r ≤ s) : box σ l r ⊆ box σ l s := by
    intro i hi
    obtain ⟨u,e,d⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨u,e,lt_of_lt_of_le d h⟩
  have p : (L.filter (fun z => z.val < a)).card ≤ a := by
    apply le_trans _ (card_range a).le
    exact card_le_card_of_injOn Fin.val (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      (fun _ _ _ _ h => Fin.ext h)
  have q : (L.filter (fun z => ¬ z.val < a)).card ≤ b := by
    rw [← card_range b]
    apply card_le_card_of_injOn (fun z => z.val-a)
    · intro z hz;obtain ⟨hz',w⟩ := mem_filter.mp hz
      have := (mem_filter.mp hz').2
      exact mem_range.mpr (show z.val-a < b by omega)
    · intro z hz y hy h
      have := (mem_filter.mp hz).2
      have := (mem_filter.mp hy).2
      change z.val-a = y.val-a at h; apply Fin.ext;omega
  change (L.biUnion f).card ≤ _
  apply card_biUnion_le.trans
  rw [← sum_filter_add_sum_filter_not L (fun z => z.val < a)]
  apply Nat.add_le_add
  · apply (sum_le_card_nsmul _ _ M ?_).trans
    · simpa only [smul_eq_mul] using Nat.mul_le_mul_right M p
    intro z _
    exact card_image_le.trans ((card_le_card (inc _ _ r (min_le_left _ _))).trans (c1 _))
  · apply (sum_le_card_nsmul _ _ m ?_).trans
    · simpa only [smul_eq_mul] using Nat.mul_le_mul_right m q
    intro z hz
    have := (mem_filter.mp hz).2
    exact card_image_le.trans ((card_le_card (inc _ _ b (by omega))).trans (c2 _))

lemma edgeSet_mem (σ : Equiv.Perm (Fin (N+1))) (hs : Fin.revPerm * σ * Fin.revPerm = σ)
    (hn : 63813 ≤ N) {r D : ℕ} (d : D ≤ 710) (rD : D ≤ 2*r)
    {i j : Fin (N+1)} (ord : i < j)
    (sum : rowDef i j + rowDef (σ i) (σ j) < D) :
    edge σ i j ∈ edgeSet σ r D := by
  have xv := rev_number i
  have yv := rev_number j
  have xv' := rev_number (σ i)
  have yv' := rev_number (σ j)
  have h1 := i.isLt
  have h2 := j.isLt
  have h3 := (σ i).isLt
  have h4 := (σ j).isLt
  have eq : side σ i = side σ j.rev ∧ depth σ i + depth σ j.rev < D := by
    unfold rowDef at sum
    unfold side depth
    rw [reverse_column σ hs, Fin.rev_rev]
    simp only [Fin.lt_def,decide_eq_decide]
    rw [Fin.lt_def] at ord
    simp only [abs_eq_max_neg] at sum
    constructor <;> omega
  have place (y z : Fin (N+1)) (e : side σ y = side σ z)
      (sm : depth σ y + depth σ z < D) (lo : depth σ y < r) :
      edge σ y z.rev ∈ edgeSet σ r D := by
    have v : z.val ≤ depth σ z := Nat.le_add_right _ _
    apply mem_biUnion.mpr
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,by omega⟩,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e,by omega⟩,rfl⟩⟩
  by_cases h : depth σ i < r
  · simpa using place i j.rev eq.1 eq.2 h
  · have f := place j.rev i eq.1.symm (by omega) (by omega)
    rw [edge_rev σ hs,edge_comm σ j i] at f
    exact f
end CornerGain
end

namespace CornerGain
open Finset H2CornerCells H2CornerAnchors H2RankedCorners
variable {N : ℕ} (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N)

def crowded (k d : ℕ) := ∃ l, k ≤ (box σ l (d+1)).card

lemma available {k d : ℕ} (hd : d ≤ 709) (many : crowded σ k d) (hn : 63813 ≤ N) :
    ∃ l, ∃ A : Finset (Fin (N+1)), A.card = k ∧
      (∀ i ∈ A, i < i.rev ∧ anchorSide l (σ i)) ∧
      ∀ i ∈ A, i.val+columnDepth l (σ i) ≤ d := by
  obtain ⟨l,m⟩ := many
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq m
  exact ⟨l,A,card,fun i hi => (box_coordinates σ hn (by omega) i (sub hi)).1,
    fun i hi => Nat.le_of_lt_succ (box_coordinates σ hn (by omega) i (sub hi)).2⟩

include hs hn
lemma use_hits (l : Bool) (h : ℕ) (A : Finset (Fin (N+1)))
    (anchor : ∀ i ∈ A, i < i.rev ∧ anchorSide l (σ i))
    (bound : ∀ i ∈ A, i.val+columnDepth l (σ i)+(h-1) ≤ 709)
    (old : Finset ℤ) (M : ℕ) (hm : old.card ≤ M)
    (cover : ∀ p ∈ cells σ l h, ∀ i ∈ A,
      H2Bridge.view σ p i ∈ H2Bridge.colors σ → H2Bridge.view σ p i ∈ old)
    (three : 3 ≤ A.card)
    (budget : A.card*(2*M) + A.card.choose 2*h + (A.card-3)*(2*h) <
      (A.card-3)*(h+1).choose 2) : H2Bridge.certificate σ := by
  obtain ⟨i,hi⟩ := card_pos.mp (show A.card > 0 by omega)
  have := bound i hi
  apply H2CornerCells.certificate σ hs l h (by omega) A anchor old (2*M) cover _ three budget
  intro j hj
  rw [← sum_card_fiberwise_eq_card_filter _ old (fun p => H2Bridge.view σ p j)]
  have z := sum_le_sum (s:=old) (fun c _ => circle_two σ l j h c hn (bound j hj))
  rw [sum_const,smul_eq_mul] at z
  exact z.trans (by omega)

lemma sparse_case {k d h r D M : ℕ} (many : crowded σ k d)
    (k3 : 3 ≤ k) (hd : d+h ≤ D) (hp : 0 < h) (sm : D ≤ 710) (split : D ≤ 2*r)
    (cap : (edgeSet σ r D).card ≤ M)
    (budget : k*(2*M) + k.choose 2*h + (k-3)*(2*h) < (k-3)*(h+1).choose 2) :
    H2Bridge.certificate σ := by
  obtain ⟨l,A,card,anchor,near⟩ := available σ (by omega) many hn
  apply use_hits σ hs hn l h A anchor (fun i hi => by have := near i hi;omega)
    (edgeSet σ r D) M cap _ (by omega) (by rw [card];exact budget)
  intro p hp' i hi present
  obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp present
  change edge σ x y = H2Bridge.view σ p i at eq
  have := near i hi
  have e := old_sum σ l i hp' hn (by omega) eq.symm
  rw [← eq]
  exact edgeSet_mem σ hs hn sm split (mem_filter.mp hxy).2 (by omega)

lemma dense_case (many : crowded σ 14 130) : H2Bridge.certificate σ := by
  obtain ⟨l,A,card,anchor,near⟩ := available σ (by decide) many hn
  apply use_hits σ hs hn l 580 A anchor (fun i hi => by have := near i hi;omega)
    (denseColors σ) 63368 (denseColors_card σ) _ (by omega) (by rw [card];norm_num [Nat.choose_two_right])
  intro p hp i hi present
  exact dense_cover σ hs l i hp hn (by have := near i hi;omega) present

omit hs hn in
lemma plain (r D k : ℕ) (cap : ∀ l, (box σ l r).card ≤ k) :
    (edgeSet σ r D).card ≤ D*k := by
  have z : ∀ l, (box σ l 0).card ≤ 0 := by simp [box]
  simpa using edgeSet_count σ r D D 0 k 0 rfl cap z

lemma finish (endN : N ≤ 790000) : H2Bridge.certificate σ := by
  classical
  rcases alternatives σ hs hn endN with done | ⟨u,t,A,small,_,eq,five,mem,side'⟩
  · exact done
  have f : crowded σ 5 349 := by
    obtain ⟨l,sides⟩ := common_side σ A side'
    refine ⟨l, ?_⟩; rw [← five]
    apply card_le_card
    intro i hi
    have d : (i:ℝ)+columnDepth l (σ i) ≤ u := by
      apply depth_of_rank σ l i (mem i hi).1 (sides i hi) (by positivity)
      rw [← eq]; exact_mod_cast (mem i hi).2
    have di : i.val+columnDepth l (σ i) < 350 := by exact_mod_cast (show
        (i:ℝ)+columnDepth l (σ i) < 350 by linarith)
    have si := sides i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    cases l <;> simp only [side,anchorSide,depth,columnDepth,if_true,if_false,
      Bool.false_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Fin.lt_def] at si di ⊢ <;> omega
  by_cases dense : crowded σ 14 130
  · exact dense_case σ hs hn dense
  have narrow : ∀ l, (box σ l 130).card ≤ 13 := by
    intro l
    have a : ¬14 ≤ (box σ l 131).card := fun e => dense ⟨l,e⟩
    have e : box σ l 130 ⊆ box σ l 131 := by
      intro i hi
      simp only [box,mem_filter] at *
      exact ⟨hi.1,hi.2.1,by omega⟩
    have := card_le_card e
    omega
  by_cases ex : ∃ d, d ≤ 350 ∧ crowded σ 6 d
  · let d := Nat.find ex
    obtain ⟨up,hit⟩ := Nat.find_spec ex
    change d ≤ 350 at up
    change crowded σ 6 d at hit
    have few (r : ℕ) (hr : r ≤ d) (l : Bool) : (box σ l r).card ≤ 5 := by
      by_contra! more
      by_cases h : r = 0
      · simp [h,box] at more
      have e : crowded σ 6 (r-1) := ⟨l,by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)];exact more⟩
      have : d ≤ r-1 := Nat.find_min' ex ⟨by omega,e⟩
      omega
    by_cases large : 100 ≤ d
    · apply sparse_case σ hs hn (h:=d) (D:=2*d) hit (by decide) (by omega) (by omega) (by omega)
        le_rfl (plain σ d (2*d) 5 (few d le_rfl))
      have eq := twice_triangle d
      norm_num [show Nat.choose 6 2 = 15 by decide]
      nlinarith [Nat.mul_le_mul_right d large]
    by_cases low : d ≤ 80
    · exact sparse_case σ hs hn (h:=180) hit (by decide) (by omega) (by decide) (by norm_num [Nat.choose_two_right])
        (by decide) (plain σ 130 260 13 narrow) (by norm_num [Nat.choose_two_right])
    · exact sparse_case σ hs hn (h:=160) hit (by decide) (by omega) (by decide) (by norm_num [Nat.choose_two_right])
        (by decide) (edgeSet_count σ 130 260 180 80 13 5 rfl narrow (few 80 (by omega))) (by norm_num [Nat.choose_two_right])
  · have cap (l : Bool) : (box σ l 350).card ≤ 5 := by
      by_contra! more
      exact ex ⟨349,by decide,l,more⟩
    exact sparse_case σ hs hn (h:=350) f (by decide) (by decide) (by decide) (by norm_num [Nat.choose_two_right])
      (by decide) (plain σ 350 700 5 cap) (by norm_num [Nat.choose_two_right])
end CornerGain

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro n _ lo hi σ hs
  cases n with
  | zero => omega
  | succ N =>
    exact H2Bridge.certified_swap σ (CornerGain.finish σ hs (by omega) (by omega))

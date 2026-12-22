import OMAStatements.S_oeis_a062693
import Mathlib

/-!
# OEIS A062693. Rank three through 20366

Source: OEIS Foundation, A062693 (CC BY-SA 4.0). Statement by @speech115.

Kummer classes give upper bounds and certify independence of the 105 supplied points.
All finite tests below are checked by the kernel. The initial sieve leaves 594 integers.
The tangent test over the rationals removes 529 by a single-prime test and 49 by combining
several local square classes. Higher descents remove the last 16. In particular, 15558
uses two successive quadratic extensions and a tangent test over the biquadratic order.
No implication from an analytic rank or unverified point search is used.
-/

/-! Kummer square-class multiplicativity for two roots of y²=x³-n²x.
This file does not assume the Mordell-Weil or descent theorems. -/
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
abbrev E (n : ℕ) := (curve n).Point
def repl (c x : ℚ) := if x = 0 then c else x
def k {n : ℕ} (r : ℚ) : E n → ℚ
| .zero => 1
| .some x _ _ => repl (3*r^2 - (n:ℚ)^2) (x-r)
variable {n : ℕ} {r : ℚ}
lemma k_zero : k (n:=n) r 0 = 1 := rfl
structure Root (n : ℕ) (r : ℚ) : Prop where
  root : r^3 = (n:ℚ)^2*r
  simple : 3*r^2 - (n:ℚ)^2 ≠ 0
lemma k_ne (hr : Root n r) (P : E n) : k r P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    simp only [k, repl]
    split
    · exact hr.simple
    · assumption
lemma replTriple {u v w c t m : ℚ} (hc : c ≠ 0)
    (hv : u*v*w = t^2) (hd : u*v + u*w + v*w = c - 2*m*t) :
    IsSquare (repl c u * repl c v * repl c w) := by
  by_cases h : u = 0
  · subst u
    simp only [zero_mul, eq_comm (a := (0:ℚ)), sq_eq_zero_iff] at hv
    subst t
    simp only [zero_mul, zero_add, mul_zero, sub_zero] at hd
    have h' := mul_ne_zero_iff.mp (hd ▸ hc : v*w ≠ 0)
    rw [repl, repl, repl, if_pos rfl, if_neg h'.1, if_neg h'.2, mul_assoc, hd]
    exact IsSquare.mul_self c
  by_cases h' : v = 0
  · subst v
    simp only [mul_zero, zero_mul, eq_comm (a := (0:ℚ)), sq_eq_zero_iff] at hv
    subst t
    simp only [mul_zero, zero_mul, zero_add, add_zero, sub_zero] at hd
    have hw := (mul_ne_zero_iff.mp (hd ▸ hc : u*w ≠ 0)).2
    rw [repl, repl, repl, if_neg h, if_pos rfl, if_neg hw, mul_comm u c, mul_assoc, hd]
    exact IsSquare.mul_self c
  by_cases hw : w = 0
  · subst w
    simp only [mul_zero, eq_comm (a := (0:ℚ)), sq_eq_zero_iff] at hv
    subst t
    simp only [mul_zero, add_zero, sub_zero] at hd
    rw [repl, repl, repl, if_neg h, if_neg h', if_pos rfl, hd]
    exact IsSquare.mul_self c
  rw [repl, repl, repl, if_neg h, if_neg h', if_neg hw, hv]
  exact IsSquare.sq t
lemma k_add (hr : Root n r) (P Q : E n) :
    IsSquare (k r P * k r Q * k r (P+Q)) := by
  cases P with
  | zero =>
    change IsSquare (k r (0:E n) * k r Q * k r (0+Q))
    rw [k_zero, one_mul, zero_add]
    exact IsSquare.mul_self _
  | some x y h =>
    cases Q with
    | zero =>
      rw [← zero_def, k_zero, mul_one, add_zero]
      exact IsSquare.mul_self _
    | some u v g =>
      by_cases hh : x = u ∧ y = (curve n).negY u v
      · rw [add_of_Y_eq hh.1 hh.2, k_zero, mul_one]
        simp only [k, hh.1]
        exact IsSquare.mul_self _
      rw [add_some hh]
      simp only [k]
      have h0 := congrArg (Polynomial.eval r) (addPolynomial_slope h.1 g.1 hh)
      have h1 := congrArg (Polynomial.eval r) (derivative_addPolynomial_slope h.1 g.1 hh)
      let m := (curve n).slope x u y v
      let z := (curve n).addX x u m
      change IsSquare (repl _ (x-r) * repl _ (u-r) * repl _ (z-r))
      rw [addPolynomial_eq] at h0 h1
      change Polynomial.eval r (-Cubic.toPoly ⟨1, -m^2 - _ + _, _, _⟩) =
        Polynomial.eval r (-((X-C x)*(X-C u)*(X-C z))) at h0
      change Polynomial.eval r (derivative (-Cubic.toPoly ⟨1, -m^2 - _ + _, _, _⟩)) =
        Polynomial.eval r (-((X-C x)*(X-C u)+(X-C x)*(X-C z)+(X-C u)*(X-C z))) at h1
      rw [show (curve n).slope x u y v = m from rfl] at h0 h1
      simp [Cubic.toPoly, curve, derivative_mul, derivative_pow] at h0 h1
      apply replTriple (t := m*(r-x)+y) (m := m) hr.simple
      · linear_combination -h0 - hr.root
      · linear_combination h1
def SC (a b : ℚ) := IsSquare (a * b)
lemma transSC {x y z : ℚ} (hy : y ≠ 0) (h : SC x y) (g : SC y z) : SC x z := by
  rcases h with ⟨a, ha⟩
  rcases g with ⟨b, hb⟩
  refine ⟨a*b/y, ?_⟩
  field_simp
  linear_combination z*y*ha + a^2*hb
lemma prodSC {x y z w : ℚ} (h : SC x y) (g : SC z w) : SC (x*z) (y*w) := by
  unfold SC at *
  rw [mul_mul_mul_comm]
  exact h.mul g
lemma sumSC (hr : Root n r) {P Q : E n} {x y : ℚ} (h : SC (k r P) x)
    (g : SC (k r Q) y) : SC (k r (P+Q)) (x*y) := by
  apply transSC (mul_ne_zero (k_ne hr P) (k_ne hr Q)) _ (prodSC h g)
  rw [SC, mul_comm]
  exact k_add hr P Q
def par (a : ℤ) : Bool := decide (a%2 ≠ 0)
def pick (b : Bool) (u : ℕ) : ℕ := if b then u else 1
lemma scalarSC (hr : Root n r) {P : E n} {u : ℕ} (h : SC (k r P) u)
    (a : ℤ) : SC (k r (a • P)) (pick (par a) u) := by
  let U := (a/2) • P
  have h2 : SC (k r (U+U)) 1 := by
    have su := sumSC hr (P:=U) (Q:=U) (x:=k r U) (y:=1/(k r U)) (IsSquare.mul_self _)
      (by unfold SC; rw [mul_one_div_cancel (k_ne hr U)]; exact IsSquare.one)
    rwa [mul_one_div_cancel (k_ne hr U)] at su
  by_cases ha : a%2=0
  · have hA : a • P = U+U := by
      rw [show a = 2*(a/2) by omega, mul_zsmul, two_zsmul]
    simpa [hA, par, ha, pick] using h2
  · have hA : a • P = U+U+P := by
      rw [show a = 2*(a/2)+1 by omega, add_zsmul, mul_zsmul, two_zsmul, one_zsmul]
    simpa [hA, par, ha, pick] using sumSC hr h2 h
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {n : ℕ}
lemma r0 (hn : 0 < n) : Root n 0 := by
  constructor
  · simp
  · simp [hn.ne']
lemma rn (hn : 0 < n) : Root n n := by
  constructor
  · ring
  · have h : 0 < (n:ℚ)^2 := by positivity
    linarith
lemma negSC {x : ℚ} {u : ℕ} (hu : 0 < u) (hx : x < 0) (h : SC x u) : False := by
  have hh := mul_neg_of_neg_of_pos hx (show (0:ℚ)<u by exact_mod_cast hu)
  obtain ⟨t, ht⟩ := h
  rw [ht] at hh
  exact absurd (mul_self_nonneg t) (not_le.mpr hh)
lemma torsion (hn : 0 < n) (P : E n) {u v : ℕ} (hu : 0 < u)
    (hv : ¬ IsSquare (2*n^2*v))
    (h0 : SC (k 0 P) u) (h1 : SC (k n P) v) (he : P+P=0) :
    P=0 ∧ IsSquare u ∧ IsSquare v := by
  have hn' : (0:ℚ)<n := by exact_mod_cast hn
  cases P with
  | zero =>
    simp only [k, SC, one_mul, Rat.isSquare_natCast_iff] at h0 h1
    exact ⟨rfl,h0,h1⟩
  | some x y h =>
    have hy := eq_neg_of_add_eq_zero_left he
    rw [neg_some, Point.some.injEq] at hy
    have hy0 : y = 0 := by
      have hy' := hy.2
      simp [curve,negY] at hy'
      linarith
    have heq := (equation_iff x y).mp h.1
    simp [curve,hy0] at heq
    have hc : x*(x-n)*(x+n)=0 := by linear_combination -heq
    rcases mul_eq_zero.mp hc with hc | hc
    · rcases mul_eq_zero.mp hc with hx | hx
      · have hk : k 0 (Point.some x y h) < 0 := by
          simp [k,repl,hx]
          positivity
        exact (negSC hu hk h0).elim
      · have hk : k n (Point.some x y h) = 2*(n:ℚ)^2 := by
          simp only [k,repl,hx,if_pos]
          ring
        rw [hk, SC] at h1
        exact (hv (Rat.isSquare_natCast_iff.mp (by push_cast; exact h1))).elim
    · have hx : x < 0 := by linarith
      have hk : k 0 (Point.some x y h) < 0 := by simp [k,repl,hx.ne,hx]
      exact (negSC hu hk h0).elim
def mult (a b c : Bool) (u v w : ℕ) : ℕ := pick a u * pick b v * pick c w
lemma combine (r : ℚ) (hr : Root n r) {P Q R : E n} {u v w : ℕ}
    (p : SC (k r P) u) (q : SC (k r Q) v) (t : SC (k r R) w) (a b c : ℤ) :
    SC (k r (a • P + b • Q + c • R)) (mult (par a) (par b) (par c) u v w) := by
  simpa only [mult,Nat.cast_mul] using
    sumSC hr (sumSC hr (scalarSC hr p a) (scalarSC hr q b)) (scalarSC hr t c)
def Checks (n u v w i j k : ℕ) : Prop :=
  ∀ a b c : Bool,
    0 < mult a b c u v w ∧ ¬ IsSquare (2*n^2*mult a b c i j k) ∧
    (IsSquare (mult a b c u v w) → IsSquare (mult a b c i j k) →
     a=false ∧ b=false ∧ c=false)
instance instChecks (n u v w i j k : ℕ) : Decidable (Checks n u v w i j k) := by
  unfold Checks
  infer_instance
lemma even_zero {a : ℤ} (h : par a = false) : a = 2 * (a/2) := by
  simp [par] at h
  omega
lemma independent_criterion {P Q R : E n} {u v w i j l : ℕ}
    (hn : 0<n)
    (p : SC (k 0 P) u) (q : SC (k 0 Q) v) (t : SC (k 0 R) w)
    (p' : SC (k n P) i) (q' : SC (k n Q) j) (t' : SC (k n R) l)
    (hc : Checks n u v w i j l) (a b c : ℤ)
    (e : (a • P+b • Q+c • R)+(a • P+b • Q+c • R)=0) :
    (a • P+b • Q+c • R)=0 ∧ a=2*(a/2) ∧ b=2*(b/2) ∧ c=2*(c/2) := by
  obtain ⟨hp,hv,hs⟩ := hc (par a) (par b) (par c)
  obtain ⟨hu,hx,hy⟩ := torsion hn _ hp hv
    (combine 0 (r0 hn) p q t a b c) (combine n (rn hn) p' q' t' a b c) e
  obtain ⟨ea,eb,ec⟩ := hs hx hy
  exact ⟨hu,even_zero ea,even_zero eb,even_zero ec⟩
lemma linear {P Q R : E n}
    (crit : ∀ a b c : ℤ,
      (a • P+b • Q+c • R)+(a • P+b • Q+c • R)=0 →
      (a • P+b • Q+c • R)=0 ∧ a=2*(a/2) ∧ b=2*(b/2) ∧ c=2*(c/2)) :
    LinearIndependent ℤ ![P,Q,R] := by
  have step : ∀ N : ℕ, ∀ a b c : ℤ, a.natAbs+b.natAbs+c.natAbs ≤ N →
      (a • P+b • Q+c • R)+(a • P+b • Q+c • R)=0 → a=0 ∧ b=0 ∧ c=0 := by
    intro N
    induction N with
    | zero =>
      intro a b c bound _
      omega
    | succ N ih =>
      intro a b c bound h
      obtain ⟨hz,ha,hb,hc⟩ := crit a b c h
      have next : ((a/2) • P+(b/2) • Q+(c/2) • R)+((a/2) • P+(b/2) • Q+(c/2) • R)=0 := by
        rw [← two_zsmul, zsmul_add, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
            ← ha, ← hb, ← hc]
        exact hz
      obtain ⟨za,zb,zc⟩ := ih (a/2) (b/2) (c/2) (by omega) next
      omega
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one] at h
  have eq : g 0 • P + g 1 • Q + g 2 • R = 0 := by rw [add_assoc]; exact h
  obtain ⟨h₀,h₁,h₂⟩ := step _ (g 0) (g 1) (g 2) le_rfl (by rw [eq,add_zero])
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
structure Row where
  X : ℕ
  Y : ℕ
  z : ℕ
  u : ℕ
  v : ℕ
  i : ℕ
  j : ℕ
def Valid (n : ℕ) (p : Row) : Prop :=
    0<p.Y ∧ 0<p.z ∧ 0<p.u ∧ 0<p.v ∧ 0<p.i ∧ 0<p.j ∧
    p.Y^2+n^2*p.X*p.z^4=p.X^3 ∧ p.X=p.u*p.i^2 ∧ p.X=n*p.z^2+p.v*p.j^2
instance (n : ℕ) (p : Row) : Decidable (Valid n p) := by
  unfold Valid
  infer_instance
lemma row_point {n : ℕ} {p : Row} (hp : Valid n p) :
    ∃ P : E n, SC (k 0 P) p.u ∧ SC (k n P) p.v := by
  obtain ⟨hy,hz,hu,hv,hi,hj,eq,hx,hn⟩ := hp
  have z0 : (p.z:ℚ) ≠ 0 := by positivity
  have eq' : (p.Y:ℚ)^2+(n:ℚ)^2*p.X*(p.z:ℚ)^4=(p.X:ℚ)^3 := by exact_mod_cast eq
  have hx' : (p.X:ℚ)=(p.u:ℚ)*(p.i:ℚ)^2 := by exact_mod_cast hx
  have hn' : (p.X:ℚ)=n*(p.z:ℚ)^2+(p.v:ℚ)*(p.j:ℚ)^2 := by exact_mod_cast hn
  let x := (p.X:ℚ)/p.z^2
  let y := (p.Y:ℚ)/p.z^3
  have hx0 : x-0=(p.u:ℚ)*(p.i/p.z:ℚ)^2 := by
    unfold x
    rw [hx']
    ring
  have hxn : x-n=(p.v:ℚ)*(p.j/p.z:ℚ)^2 := by
    unfold x
    rw [hn']
    field_simp
    ring
  have hs : (curve n).Nonsingular x y := by
    rw [nonsingular_iff, equation_iff]
    simp only [curve, zero_mul, mul_zero, add_zero, sub_zero]
    constructor
    · unfold x y
      field_simp
      linear_combination eq'
    · right
      have h : 0<y := by unfold y; positivity
      linarith
  refine ⟨Point.some x y hs, ?_, ?_⟩
  · simp only [k,repl,hx0,if_neg (show (p.u:ℚ)*(p.i/p.z:ℚ)^2 ≠ 0 by positivity)]
    exact ⟨(p.u:ℚ)*(p.i/p.z:ℚ),by ring⟩
  · simp only [k,repl,hxn,if_neg (show (p.v:ℚ)*(p.j/p.z:ℚ)^2 ≠ 0 by positivity)]
    exact ⟨(p.v:ℚ)*(p.j/p.z:ℚ),by ring⟩
def Three (n : ℕ) : Prop := ∃ f : Fin 3 → E n, LinearIndependent ℤ f
def Cert (n : ℕ) (p q r : Row) : Prop :=
    0<n ∧ Valid n p ∧ Valid n q ∧ Valid n r ∧ Checks n p.u q.u r.u p.v q.v r.v
instance (n : ℕ) (p q r : Row) : Decidable (Cert n p q r) := by
  unfold Cert
  infer_instance
theorem cert_three {n : ℕ} (p q r : Row) (h : Cert n p q r) : Three n := by
  obtain ⟨hn,hp,hq,hr,hc⟩ := h
  obtain ⟨P,p0,pn⟩ := row_point hp
  obtain ⟨Q,q0,qn⟩ := row_point hq
  obtain ⟨R,r0',rn'⟩ := row_point hr
  exact ⟨![P,Q,R], linear (independent_criterion hn p0 q0 r0' pn qn rn' hc)⟩
lemma rank_ge_three {n : ℕ} (h : Three n) : 3 ≤ Module.rank ℤ (curve n).Point := by
  obtain ⟨f,hf⟩ := h
  simpa [E] using hf.cardinal_le_rank
lemma rank_zero_or_ge_three {n : ℕ} (h : Three n) :
    Module.finrank ℤ (curve n).Point = 0 ∨ 3 ≤ Module.finrank ℤ (curve n).Point := by
  by_cases hr : Module.rank ℤ (curve n).Point < Cardinal.aleph0
  · right
    simpa [Module.finrank] using Cardinal.toNat_le_toNat (rank_ge_three h) hr
  · left
    exact Cardinal.toNat_apply_of_aleph0_le (not_lt.mp hr)
end A062693Local
end
/-! The 105 points were found by parametric conic search and checked using the
   group law of the exact Weierstrass models from the statement. -/
namespace A062693Local
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem all_three : ∀ n ∈ entries, Three n := by
  intro n hn
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert_three ⟨47652,9435096,4,33,57,38,22⟩
      ⟨27588,3145032,4,57,209,22,6⟩
      ⟨786258,695052072,7,2,627,627,34⟩ (by decide +kernel)
  · exact cert_three ⟨7541889062500,17305408797291225000,39884,1,5,2746250,824382⟩
      ⟨228281881,2999458608771,208,1,521,15109,471⟩
      ⟨340142144,1979182735872,352,521,1,808,4168⟩ (by decide +kernel)
  · exact cert_three ⟨72948681,39644802405,162,1,73,8541,45⟩
      ⟨392756242500,240864512446125000,5400,73,1,73350,558450⟩
      ⟨42633378,278367536088,9,2,19,4617,1494⟩ (by decide +kernel)
  · exact cert_three ⟨1734722500,72033588534600,196,1,17,41650,9702⟩
      ⟨18428169676388,49863041242791354600,63916,17,1,1041158,2030174⟩
      ⟨11338071698,387825334332240,1751,2,1,75293,24514⟩ (by decide +kernel)
  · exact cert_three ⟨405136384,8036153917440,128,1,17,20128,4448⟩
      ⟨7297879680000,1822755497472000000,41600,17,1,655200,176800⟩
      ⟨2231900892,1945983695994,729,247,13,3006,171⟩ (by decide +kernel)
  · exact cert_three ⟨333792900,2801056499640,252,1,29,18270,1134⟩
      ⟨12456892,41724359754,29,7,23,1334,609⟩
      ⟨2414448,1321120368,22,23,23,324,82⟩ (by decide +kernel)
  · exact cert_three ⟨6457729600,459176705702400,784,1,5,80360,26264⟩
      ⟨921169970176,883836924829925376,2176,1,89,959776,100448⟩
      ⟨4370973696,288931021357056,128,89,1,7008,65504⟩ (by decide +kernel)
  · exact cert_three ⟨3407056900,195800205402360,308,1,449,58370,2502⟩
      ⟨2075502500,61765506375000,500,449,1,2150,22450⟩
      ⟨167408402,497140704144,161,2,1,9149,2114⟩ (by decide +kernel)
  · exact cert_three ⟨2551159081,51569274068565,592,1,953,50509,473⟩
      ⟨8730538992,745472951000316,729,7,1,35316,72009⟩
      ⟨1571506209792,602627024338845696,14976,953,1,40608,274464⟩ (by decide +kernel)
  · exact cert_three ⟨52272900,327751083000,60,1,241,7230,330⟩
      ⟨2267172180,100531812490200,338,5,15,21294,9802⟩
      ⟨4559123930121,9379015497295312869,12996,241,1,137541,1827021⟩ (by decide +kernel)
  · exact cert_three ⟨38244495844,1229441803960680,2204,1,353,195562,1214⟩
      ⟨75345732,640862093256,44,353,1,462,7766⟩
      ⟨237797526978,61004621812336488,5103,2,11,344817,56862⟩ (by decide +kernel)
  · exact cert_three ⟨205348900,2934257515800,44,1,5,14330,6162⟩
      ⟨64080025,512319799875,20,1,1601,8005,195⟩
      ⟨13624314679601,50091103518840079401,12280,1601,1,92249,3523801⟩ (by decide +kernel)
  · exact cert_three ⟨81270225,671698409625,60,1,601,9015,285⟩
      ⟨2376060,3253799250,11,15,5,398,507⟩
      ⟨1937591507671225,85193248334673756417875,100920,601,1,1795535,42962485⟩ (by decide +kernel)
  · exact cert_three ⟨28665155380225,130038804853745253375,40180,1,41,5353985,572565⟩
      ⟨160064820,1859419659000,82,5,23,5658,2050⟩
      ⟨48349002560900,335313549580099077000,19220,41,1,1085930,6698170⟩ (by decide +kernel)
  · exact cert_three ⟨258888100,1749772890280,156,1,1609,16090,122⟩
      ⟨127954116,1392962955336,60,1609,1,282,9654⟩
      ⟨1305455179098312,33061915721164477650624,310554,2,3,25548534,11171196⟩ (by decide +kernel)
  · exact cert_three ⟨4435407088,66270296735972,651,7,1,25172,10633⟩
      ⟨3518466359296,6161257690707001344,11120,31,329,336896,82832⟩
      ⟨462221312,1277860340736,212,47,329,3136,108⟩ (by decide +kernel)
  · exact cert_three ⟨28714786869924,153815606196645101400,8568,1,137,5358618,451602⟩
      ⟨1017429952,31832712444456,137,7,11,12056,8631⟩
      ⟨14359526562500,23726692048828125000,35000,137,1,323750,1198750⟩ (by decide +kernel)
  · exact cert_three ⟨422500,249639000,4,1,5,650,222⟩
      ⟨15627100,61766112750,5,31,71,710,465⟩
      ⟨7189832131164,16400821231393333938,18531,71,71,318222,219177⟩ (by decide +kernel)
  · exact cert_three ⟨3040971025,167644475248815,82,1,269,55145,3321⟩
      ⟨6603651039049,10589978120393523907,21630,1,11029,2569757,11441⟩
      ⟨3330225,5939216745,8,41,41,285,253⟩ (by decide +kernel)
  · exact cert_three ⟨1922228,2664208008,2,77,79,158,154⟩
      ⟨10277350713,72293953101363,918,553,1,4311,4977⟩
      ⟨5994468018,363906836020728,553,2,11,54747,14378⟩ (by decide +kernel)
  · exact cert_three ⟨150552900,1765985517000,60,1,409,12270,510⟩
      ⟨5575743360180,7888745458313105400,19074,5,15,1056006,272238⟩
      ⟨50614848666025,76986910673194704875,63480,409,1,351785,1081805⟩ (by decide +kernel)
  · exact cert_three ⟨2727450625,86354032434175,416,1,2089,52225,517⟩
      ⟨337590756,5241837171096,120,2089,1,402,12534⟩
      ⟨478242,330614856,1,2,3,489,394⟩ (by decide +kernel)
  · exact cert_three ⟨2704000000,133519626240000,256,1,65,52000,5344⟩
      ⟨4759446185,296363519428275,398,65,5,8557,23283⟩
      ⟨164690505201600,1407067857377924364000,97470,199,1,909720,6465510⟩ (by decide +kernel)
  · exact cert_three ⟨8943484900,823347952075880,392,1,193,94570,5978⟩
      ⟨1973899008,84883208934960,193,23,3,9264,22195⟩
      ⟨827418825536452,22538756171904712749640,141288,193,1,2070542,23697698⟩ (by decide +kernel)
  · exact cert_three ⟨2301120900,59406091173000,360,1,41,47970,2970⟩
      ⟨333062500,2879658375000,140,1,365,18250,330⟩
      ⟨5589925837124,12970932497168645832,8464,41,1,369242,2125522⟩ (by decide +kernel)
  · exact cert_three ⟨227529000000,49123081800000000,3600,1,5,477000,70200⟩
      ⟨72395436096,12709836679417344,1872,1,101,269064,13176⟩
      ⟨342087551424,73331715165265368,4509,31,1,105048,154287⟩ (by decide +kernel)
  · exact cert_three ⟨8123957689,675826827666387,440,1,521,90133,3097⟩
      ⟨9059616900,834474986135160,376,521,1,4170,82318⟩
      ⟨25841600,125210304480,22,16151,521,40,186⟩ (by decide +kernel)
  · exact cert_three ⟨44385219684,9326734497152280,444,1,73,210678,23754⟩
      ⟨3457420452,77720358107736,444,73,1,6882,16206⟩
      ⟨88727850,191723138280,73,74,111,1095,146⟩ (by decide +kernel)
  · exact cert_three ⟨3197902500,176420553028200,204,1,13,56550,13854⟩
      ⟨4799718400,331971563192320,128,1,433,69280,3232⟩
      ⟨102967647634432,653010994674475171840,68992,433,1,487648,4752608⟩ (by decide +kernel)
  · exact cert_three ⟨8062244100,609670123739640,492,1,73,89790,7134⟩
      ⟨235732257,509789699055,114,73,1,1797,1533⟩
      ⟨161244882,1647922694040,73,2,123,8979,730⟩ (by decide +kernel)
  · exact cert_three ⟨621704356,15435962691240,56,1,137,24934,2030⟩
      ⟨47757808,330008866768,6,7,7,2612,2594⟩
      ⟨10154859189260625,181416398357890483265625,740600,137,1,8609475,12682775⟩ (by decide +kernel)
  · exact cert_three ⟨4144259719605625,245682548000186317921875,291250,1,89,64375925,5330275⟩
      ⟨4114025,8343070485,2,89,89,215,213⟩
      ⟨181375058,1355959933608,89,2,107,9523,534⟩ (by decide +kernel)
  · exact cert_three ⟨389115076,866170159176,140,1,1409,19726,42⟩
      ⟨124022890916,41369851568965464,1420,1409,1,9382,290254⟩
      ⟨53644082,308847469104,41,2,1,5179,4526⟩ (by decide +kernel)
  · exact cert_three ⟨400200025,1602801100125,140,1,4001,20005,45⟩
      ⟨108927225,1096147868475,38,4001,5,165,4001⟩
      ⟨39628921875109903424,244869942869272689873819898368,19459232,4001,1,99522632,5661607048⟩ (by decide +kernel)
  · exact cert_three ⟨2152310449,99286179597495,106,1,17,46393,10637⟩
      ⟨3789890937,218843088886611,254,17,1,14931,49759⟩
      ⟨169362,69192816,1,2,1,291,386⟩ (by decide +kernel)
theorem all_rank (n : ℕ) (hn : n ∈ entries) : 3 ≤ Module.rank ℤ (curve n).Point :=
  rank_ge_three (all_three n hn)
theorem all_finrank (n : ℕ) (hn : n ∈ entries) [Module.Finite ℤ (curve n).Point] :
    3 ≤ Module.finrank ℤ (curve n).Point := by
  obtain ⟨f,hf⟩ := all_three n hn
  simpa [E] using hf.fintype_card_le_finrank
end A062693Local
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693 WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
lemma natGcdSquare {a b : ℕ} (ha : a ≠ 0) (h : IsSquare ((a:ℚ)*b)) :
    IsSquare ((a:ℚ)*a.gcd b) := by
  by_cases hb : b = 0
  · subst b
    rw [Nat.gcd_zero_right]
    exact IsSquare.mul_self _
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have h₁ : A*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have h₂ : B*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  have hB : 0<B := Nat.pos_of_ne_zero fun hh => hb (by rw [← h₂,hh,zero_mul])
  have cp : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have he : IsSquare ((A:ℚ)/B) := by
    have heq : (A:ℚ)/B = ((a:ℚ)*b)/((b:ℚ)*b) := by
      rw [← h₁,← h₂]
      push_cast
      field_simp
    rw [heq]
    exact h.div (IsSquare.mul_self _)
  have hnum := (Rat.isSquare_iff.mp he).1
  rw [← Int.cast_natCast A,← Int.cast_natCast B,
      Rat.num_div_eq_of_coprime (by exact_mod_cast hB) (by simpa using cp),
      Int.isSquare_natCast_iff] at hnum
  have hh := (Rat.isSquare_natCast_iff.mpr hnum).mul (IsSquare.mul_self (g:ℚ))
  rw [← mul_assoc, ← Nat.cast_mul, h₁] at hh
  exact hh
lemma intGcdSquare {a b : ℤ} (ha : a ≠ 0) (h : IsSquare ((a:ℚ)*b)) :
    ∃ s : ℤ, s ≠ 0 ∧ s ∣ a ∧ s ∣ b ∧ SC a s := by
  have hcast (u : ℤ) : (u.natAbs:ℚ) = |(u:ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h' : IsSquare ((a.natAbs:ℚ)*b.natAbs) := by
    simpa only [hcast, ← abs_mul,abs_of_nonneg h.nonneg] using h
  have hh := natGcdSquare (a:=a.natAbs) (b:=b.natAbs) (by simpa using ha) h'
  let g := (a.gcd b : ℤ)
  have hg : g ≠ 0 := by
    unfold g
    have hp : 0<a.gcd b := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  have hd : g ∣ a := Int.gcd_dvd_left a b
  have he : g ∣ b := Int.gcd_dvd_right a b
  change IsSquare ((a.natAbs:ℚ)*((a.gcd b:ℕ):ℚ)) at hh
  rw [hcast] at hh
  by_cases hpos : 0≤a
  · refine ⟨g,hg,hd,he,?_⟩
    rw [abs_of_nonneg (by exact_mod_cast hpos : (0:ℚ)≤a)] at hh
    simpa [SC,g] using hh
  · refine ⟨-g,neg_ne_zero.mpr hg,neg_dvd.mpr hd,neg_dvd.mpr he,?_⟩
    rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hpos) : (a:ℚ)<0)] at hh
    simpa [SC,g] using hh
lemma support {u v : ℤ} {x y : ℚ} (hz : x ≠ 0)
    (he : y^2 = x*(x+u)*(x+v)) :
    ∃ s : ℤ, s ≠ 0 ∧ s ∣ u*v ∧ SC x s := by
  let Z := x.num
  let D : ℤ := x.den
  have hh : IsCoprime Z D := Rat.isCoprime_num_den x
  have hD : (D:ℚ) ≠ 0 := by simp [D, x.den_ne_zero]
  have hx : (Z:ℚ)/D=x := by simpa [Z,D] using Rat.num_div_den x
  have hZ : Z ≠ 0 := by intro hz'; exact hz (by rw [← hx,hz'];simp)
  have ha : Z*D ≠ 0 := mul_ne_zero hZ (by exact_mod_cast hD)
  have hs : IsSquare (((Z*D:ℤ):ℚ)*(((Z+u*D)*(Z+v*D):ℤ):ℚ)) := by
    refine ⟨y*D^2,?_⟩
    push_cast
    rw [← hx] at he
    field_simp at he
    linear_combination -(D:ℚ)*he
  obtain ⟨s,h0,h1,h2,h3⟩ := intGcdSquare ha hs
  have cp (a : ℤ) : IsCoprime (Z+a*D) D := by
    obtain ⟨p,q,h⟩ := hh
    exact ⟨p,q-p*a,by linear_combination h⟩
  have hcop := ((cp u).mul_left (cp v)).of_isCoprime_of_dvd_left h2
  have hSZ := hcop.dvd_of_dvd_mul_right h1
  refine ⟨s,h0,hcop.pow_right (n:=2) |>.dvd_of_dvd_mul_right ?_,?_⟩
  · convert dvd_sub h2 (dvd_mul_of_dvd_left hSZ (Z+(u+v)*D)) using 1
    ring
  · apply transSC (y:=((Z*D:ℤ):ℚ)) (by exact_mod_cast ha) _ h3
    rw [SC,← hx]
    exact ⟨Z, by push_cast; field_simp⟩
def Marker (n : ℕ) := Set.Icc (-(2*(n:ℤ)^2)) (2*(n:ℤ)^2)
instance markerFinite (n : ℕ) : Finite (Marker n) := by
  unfold Marker
  infer_instance
lemma mark {n : ℕ} (hn : 0<n) {x : ℚ} {s : ℤ} (hd : s ∣ 2*(n:ℤ)^2) (hs : SC x s) :
    ∃ a : Marker n, (a.val : ℚ) ≠ 0 ∧ SC x a.val := by
  have hN : 0<2*(n:ℤ)^2 := by positivity
  have h0 : s ≠ 0 := by rintro rfl; simp [hN.ne'] at hd
  have hab : |s| ≤ 2*(n:ℤ)^2 := Int.le_of_dvd hN (by
    rcases le_total 0 s with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, neg_dvd] )
  exact ⟨⟨s,abs_le.mp hab⟩,by exact_mod_cast h0,hs⟩
lemma markers {n : ℕ} (hn : 0<n) (P : E n) :
    (∃ a : Marker n, (a.val : ℚ) ≠ 0 ∧ SC (k 0 P) a.val) ∧
    (∃ b : Marker n, (b.val : ℚ) ≠ 0 ∧ SC (k n P) b.val) := by
  cases P with
  | zero =>
    have h : SC 1 ((1:ℤ):ℚ) := by simp [SC]
    exact ⟨mark hn (one_dvd _) h,mark hn (one_dvd _) h⟩
  | some x y h =>
    have he := (equation_iff _ _).mp h.1
    simp only [curve,zero_mul,add_zero] at he
    simp only [k, repl]
    constructor
    · split
      · refine mark hn (s := -(n:ℤ)^2) (by simp) ?_
        push_cast
        simp only [pow_succ, pow_zero, one_mul, mul_zero, sub_eq_add_neg, zero_add]
        exact IsSquare.mul_self _
      · rename_i hx
        obtain ⟨a,_,ha,hb⟩ := support (u:=-(n:ℤ)) (v:=n) (y:=y) (x:=x)
          (by simpa using hx) (by push_cast; linear_combination he)
        refine mark hn (ha.trans ?_) ?_
        · simp [sq]
        · simpa only [sub_zero] using hb
    · split
      · refine mark hn (s := 2*(n:ℤ)^2) (dvd_refl _) ?_
        push_cast
        rw [show 3*(n:ℚ)^2-n^2 = 2*(n:ℚ)^2 by ring]
        exact IsSquare.mul_self _
      · rename_i hx
        obtain ⟨a,_,ha,hb⟩ := support (u:=(n:ℤ)) (v:=2*n) (y:=y) hx
          (by push_cast; linear_combination he)
        refine mark hn (ha.trans ?_) hb
        apply dvd_of_eq
        ring
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693 WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {n : ℕ}
lemma half_aux (hn : 0<n) {x y : ℚ} (h : (curve n).Nonsingular x y)
    (ha : IsSquare x) (hb : IsSquare (x-n)) (hc : IsSquare (x+n)) :
    ∃ P : E n, P+P = Point.some x y h := by
  obtain ⟨a,ha⟩ := ha.exists_sq
  obtain ⟨b,hb⟩ := hb.exists_sq
  obtain ⟨c,hc⟩ := hc.exists_sq
  have hn' : (0:ℚ)<n := by exact_mod_cast hn
  have ab : a+b ≠ 0 := by
    intro he
    rw [show b = -a by linarith] at hb
    nlinarith
  have ac : a+c ≠ 0 := by
    intro he
    rw [show c = -a by linarith] at hc
    nlinarith
  have bc : b+c ≠ 0 := by
    intro he
    rw [show c = -b by linarith] at hc
    nlinarith
  let X := (a+b)*(a+c)
  let Y := -(a+b)*(a+c)*(b+c)
  have Y0 : Y ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ab) ac) bc
  have hnY : Y ≠ (curve n).negY X Y := by
    simp [curve,negY]
    intro h'
    exact Y0 (by linarith)
  have hm : X-n=(a+b)*(b+c) := by
    unfold X
    linear_combination hb - ha
  have hp : X+n=(a+c)*(b+c) := by
    unfold X
    linear_combination hc - ha
  have hh : (curve n).Nonsingular X Y := by
    rw [nonsingular_iff,equation_iff]
    refine ⟨?_, Or.inr hnY⟩
    simp only [curve,zero_mul,add_zero]
    rw [show X^3 + -(n:ℚ)^2 * X = X*(X-n)*(X+n) by ring, hm,hp]
    unfold X Y
    ring
  have hs : (curve n).slope X X Y Y = -(a+b+c) := by
    rw [slope_of_Y_ne rfl hnY, div_eq_iff (sub_ne_zero.mpr hnY)]
    simp only [curve,negY,mul_zero,zero_mul,sub_zero,add_zero]
    rw [show 3*X^2 + -(n:ℚ)^2 = X*(X-n)+X*(X+n)+(X-n)*(X+n) by ring,hm,hp]
    unfold X Y
    ring
  have hX : (curve n).addX X X ((curve n).slope X X Y Y) = x := by
    rw [hs]
    simp only [curve,addX,zero_mul,add_zero,sub_zero]
    unfold X
    linear_combination ha-hb-hc
  have eq : Point.some X Y hh + Point.some X Y hh = Point.some x y h ∨
      Point.some X Y hh + Point.some X Y hh = -Point.some x y h := by
    rw [add_self_of_Y_ne hnY]
    exact X_eq_iff.mp hX
  rcases eq with e|e
  · exact ⟨_,e⟩
  · exact ⟨-Point.some X Y hh,by rw [← neg_add,e,neg_neg]⟩
lemma half (hn : 0<n) {P : E n} (h0 : IsSquare (k 0 P)) (h1 : IsSquare (k n P)) :
    ∃ Q : E n, Q+Q=P := by
  cases P with
  | zero => exact ⟨0,zero_add _⟩
  | some x y h =>
    have hn' : (0:ℚ)<n := by exact_mod_cast hn
    have hx : x ≠ 0 := by
      intro he
      have hh := h0.nonneg
      simp [k,repl,he] at hh
      nlinarith
    have ha : IsSquare x := by simpa [k,repl,hx] using h0
    apply half_aux hn h ha
    · by_cases he : x-n=0
      · rw [he]
        exact IsSquare.zero
      · simpa only [k,repl,if_neg he] using h1
    · by_cases he : x-n=0
      · rw [k,repl,if_pos he] at h1
        rw [show x+n = (3*(n:ℚ)^2-n^2)/x by rw [eq_div_iff hx,sub_eq_zero.mp he]; ring]
        exact h1.div ha
      · simp only [k,repl,if_neg he] at h1
        have hh := (equation_iff _ _).mp h.1
        simp only [curve,zero_mul,add_zero] at hh
        rw [show x+n = y^2/(x*(x-n)) by
          rw [eq_div_iff (mul_ne_zero hx he)]; linear_combination -hh]
        exact (IsSquare.sq y).div (ha.mul h1)
lemma sqdiff {P Q : E n} {r u : ℚ} (hr : Root n r)
    (hPu : SC (k r P) u) (hQu : SC (k r Q) u) (hu : u ≠ 0) :
    IsSquare (k r (P-Q)) := by
  have hk : k r (-Q) = k r Q := by cases Q <;> rfl
  have h := sumSC hr (Q:=-Q) hPu (show SC (k r (-Q)) u by rw [hk];exact hQu)
  rw [← sub_eq_add_neg] at h
  have hh : SC (u*u) 1 := by rw [SC,mul_one];exact IsSquare.mul_self _
  simpa [SC] using transSC (mul_ne_zero hu hu) h hh
abbrev doubleRange (n : ℕ) := (nsmulAddMonoidHom (α:=E n) 2).range
theorem weak (hn : 0<n) : (doubleRange n).FiniteIndex := by
  choose f hf using fun P : E n => (markers hn P).1
  choose g hg using fun P : E n => (markers hn P).2
  have hfin : Finite (E n ⧸ doubleRange n) := by
    refine Finite.of_injective (fun x : E n ⧸ doubleRange n => (f x.out,g x.out)) ?_
    intro x y hxy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    have h0 := sqdiff (P:=x.out) (Q:=y.out) (r0 hn) (hf x.out).2
      (by rw [h₁];exact (hf y.out).2) (hf x.out).1
    have hn' := sqdiff (P:=x.out) (Q:=y.out) (rn hn) (hg x.out).2
      (by rw [h₂];exact (hg y.out).2) (hg x.out).1
    obtain ⟨P,hP⟩ := half hn h0 hn'
    have eq : (x.out : E n ⧸ doubleRange n) = (y.out : E n ⧸ doubleRange n) := by
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨P,by change (2:ℕ) • P = _;rw [two_nsmul,hP]⟩
    exact x.out_eq.symm.trans (eq.trans y.out_eq)
  exact AddSubgroup.finiteIndex_of_finite_quotient
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Height
variable {n : ℕ}
lemma elliptic (hn : 0<n) : (curve n).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  simp [curve, Δ, b₂,b₄,b₆,b₈,hn.ne']
def outMap (n : ℕ) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => MvPolynomial.eval x (addSubMap (curve n) i)
lemma outMap_eq (x z t : ℚ) :
    outMap n ![x,z,t] =
      ![(x+n^2*t)^2,2*z*(x-n^2*t),z^2-4*x*t] := by
  ext i
  fin_cases i <;>
    simp [outMap,addSubMap,curve,b₂,b₄,b₆,b₈] <;> ring
lemma outMap_diff {x y u v : ℚ}
    (h : (curve n).Nonsingular x y) (g : (curve n).Nonsingular u v) (hx : x ≠ u) :
    outMap n ((Point.some x y h).sym2x (Point.some u v g)) =
    (x-u)^2 • ((Point.some x y h + Point.some u v g).sym2x
      (Point.some x y h - Point.some u v g)) := by
  have h1 := (equation_iff _ _).mp h.1
  have h2 := (equation_iff _ _).mp g.1
  simp only [curve, zero_mul,add_zero] at h1 h2
  have D := sub_ne_zero.mpr hx
  let p := ((y-v)/(x-u))^2-x-u
  let m := ((y+v)/(x-u))^2-x-u
  let Z := (x+u)*(x*u-n^2)
  have hp : (x-u)^2*p = Z-2*y*v := by
    unfold p Z
    field_simp
    linear_combination h1+h2
  have hm : (x-u)^2*m = Z+2*y*v := by
    unfold m Z
    field_simp
    linear_combination h1+h2
  have hpm : (x*u+n^2)^2 = (x-u)^2*(p*m) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 D)
    rw [show (x-u)^2*((x-u)^2*(p*m))=((x-u)^2*p)*((x-u)^2*m) by ring,hp,hm]
    unfold Z
    linear_combination 4*v^2*h1 + 4*(x^3 + -(n:ℚ)^2*x)*h2
  rw [sym2x_some_some,outMap_eq, sub_eq_add_neg (Point.some x y h) (Point.some u v g),neg_some,add_of_X_ne hx,add_of_X_ne hx,sym2x_some_some,
      slope_of_X_ne hx,slope_of_X_ne hx]
  have hu : (curve n).negY u v = -v := by simp [curve,negY]
  rw [hu,sub_neg_eq_add]
  simp only [addX,curve,zero_mul, add_zero, sub_zero, mul_one]
  change ![_,_,_] = (x-u)^2 • ![p*m,p+m,1]
  ext i
  fin_cases i
  · exact hpm
  · change 2*(x+u)*(x*u-(n:ℚ)^2)=(x-u)^2*(p+m)
    rw [mul_add ((x-u)^2) p m,hp,hm]
    unfold Z
    ring
  · change (x+u)^2-4*(x*u)=(x-u)^2*1
    ring
lemma outMap_same (hn : 0<n) {x y : ℚ} (h : (curve n).Nonsingular x y) :
    ∃ c : ℚ, c ≠ 0 ∧ outMap n ((Point.some x y h).sym2x (Point.some x y h)) =
      c • ((Point.some x y h + Point.some x y h).sym2x 0) := by
  have h1 := (equation_iff _ _).mp h.1
  simp only [curve, zero_mul,add_zero] at h1
  rw [sym2x_some_some,outMap_eq]
  by_cases hy : y = 0
  · refine ⟨(x*x+n^2)^2,?_,?_⟩
    · have hh := mul_self_nonneg x
      positivity
    rw [add_self_of_Y_eq (show y = (curve n).negY x y by simp [curve,negY,hy]),sym2x_zero_zero]
    ext i
    fin_cases i <;> simp
    · subst y
      apply mul_eq_zero.mp
      linear_combination -h1
    · ring
  have hy' : y ≠ (curve n).negY x y := by
    simp [curve,negY]
    intro eq
    exact hy (by linarith)
  refine ⟨4*y^2,by positivity,?_⟩
  rw [add_self_of_Y_ne hy',sym2x_some_zero,slope_of_Y_ne rfl hy']
  ext i
  fin_cases i <;> simp [addX,curve,negY]
  · field_simp
    linear_combination 32*x*h1
  · linear_combination -4*h1
  · ring
lemma outMap_all (hn : 0<n) (P Q : E n) :
    ∃ c : ℚ, c ≠ 0 ∧ outMap n (P.sym2x Q) = c • ((P+Q).sym2x (P-Q)) := by
  cases P with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [← zero_def,zero_add,zero_sub,one_smul,sym2x_neg_right]
    cases Q with
    | zero => simp [← zero_def,outMap_eq]
    | some x y h =>
      rw [sym2x_zero_some,sym2x_some_some,outMap_eq]
      ext i
      fin_cases i <;> simp <;> ring
  | some x y h =>
    cases Q with
    | zero =>
      refine ⟨1,one_ne_zero,?_⟩
      rw [← zero_def, add_zero, sub_zero, one_smul,sym2x_some_zero,sym2x_some_some,outMap_eq]
      ext i
      fin_cases i <;> simp <;> ring
    | some u v g =>
      by_cases hx : x = u
      · rcases (X_eq_iff (h₁:=g) (h₂:=h)).mp hx.symm with hp|hp
        · rw [hp,sub_self]
          exact outMap_same hn h
        · rw [hp, sym2x_neg_right,add_neg_cancel,sub_neg_eq_add,sym2x_comm 0]
          exact outMap_same hn h
      · exact ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr hx),outMap_diff h g hx⟩
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Height
variable {n : ℕ}
def ht (P : E n) : ℝ := logHeight P.xRep
instance north (n : ℕ) : Northcott (ht (n:=n)) := by
  constructor
  intro B
  apply Set.Finite.of_finite_fibers (fun P : E n => P.xRep)
  · have h : {x : ℚ | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
    apply Set.Finite.subset ((h.image (fun x => ![x,1])).insert ![1,0])
    rintro _ ⟨P,hP,rfl⟩
    cases P with
    | zero => exact Or.inl rfl
    | some x y hxy =>
      right
      exact ⟨x,by simpa only [Set.mem_ofPred_eq,ht,xRep_some,logHeight₁_eq_logHeight] using hP,
        (xRep_some hxy).symm⟩
  · rintro _ ⟨P,hP,rfl⟩
    apply Set.Finite.subset ((Set.finite_singleton (-P)).insert P)
    intro Q hQ
    exact eq_or_eq_neg_of_xRep_eq_xRep hQ.2
lemma pair_bound :
    ∃ C, ∀ P Q : E n, |logHeight (P.sym2x Q) - (ht P + ht Q)| ≤ C := by
  obtain ⟨C,h⟩ := abs_logHeight_sym2_sub_le ℚ
  refine ⟨C,fun P Q => ?_⟩
  have hp : ![P.xRep 0,P.xRep 1] = P.xRep := by ext i; fin_cases i <;> rfl
  have hq : ![Q.xRep 0,Q.xRep 1] = Q.xRep := by ext i; fin_cases i <;> rfl
  have hh := h (hp ▸ P.xRep_ne_zero : ![P.xRep 0,P.xRep 1] ≠ 0)
    (hq ▸ Q.xRep_ne_zero : ![Q.xRep 0,Q.xRep 1] ≠ 0)
  rw [hp,hq] at hh
  exact hh
lemma para (hn : 0<n) :
    ∃ C, ∀ P Q : E n, |ht (P+Q) + ht (P-Q) - 2*(ht P+ht Q)| ≤ C := by
  let _ := elliptic hn
  obtain ⟨B,hB⟩ := pair_bound (n:=n)
  obtain ⟨C,hC⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (curve n)
  refine ⟨3*B+C,fun P Q => ?_⟩
  have h1 := abs_le.mp (hB P Q)
  have h2 := abs_le.mp (hB (P+Q) (P-Q))
  obtain ⟨c,hc,he⟩ := outMap_all hn P Q
  specialize hC (P.sym2x Q)
  change |logHeight (outMap n (P.sym2x Q)) - 2*logHeight (P.sym2x Q)| ≤ C at hC
  rw [he,logHeight_smul_eq_logHeight _ hc] at hC
  have h3 := abs_le.mp hC
  rw [abs_le]
  constructor <;> linarith
theorem finite (hn : 0<n) : Module.Finite ℤ (curve n).Point := by
  obtain ⟨C,hC⟩ := para hn
  apply Module.Finite.iff_addGroup_fg.mpr
  exact AddCommGroup.fg_of_descent' (h:=ht) (weak hn) (fun P => logHeight_nonneg P.xRep) hC
theorem finrank_lower (n : ℕ) (hn : n ∈ entries) :
    3 ≤ Module.finrank ℤ (curve n).Point := by
  have hn' : 0<n := by
    by_contra! h
    have h0 : n=0 := by omega
    subst n
    exact (by decide : 0 ∉ entries) hn
  let _ := finite hn'
  exact all_finrank n hn
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693 WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {n : ℕ}
abbrev FreePart (n : ℕ) := E n ⧸ Submodule.torsion ℤ (E n)
abbrev Twice (n : ℕ) := (nsmulAddMonoidHom (α:=FreePart n) 2).range
abbrev Residue (n : ℕ) := FreePart n ⧸ Twice n
def project (n : ℕ) : E n →+ Residue n :=
  (QuotientAddGroup.mk' (Twice n)).comp (Submodule.torsion ℤ (E n)).mkQ.toAddMonoidHom
lemma order_residue (hn : 0<n) :
    Nat.card (Residue n) = 2^Module.finrank ℤ (curve n).Point := by
  let _ : Module.Finite ℤ (E n) := finite hn
  have h := AddSubgroup.index_range_nsmul (FreePart n) 2
  rw [AddSubgroup.index_eq_card] at h
  have he : Module.finrank ℤ (FreePart n) = Module.finrank ℤ (E n) :=
    finrank_quotient_eq_of_le_torsion le_rfl
  rwa [he] at h
lemma onto (n : ℕ) : Function.Surjective (project n) :=
  (QuotientAddGroup.mk'_surjective (Twice n)).comp (Submodule.torsion ℤ (E n)).mkQ_surjective
lemma project_torsion {P : E n} (h : P+P=0) : project n P=0 := by
  have h' : P ∈ Submodule.torsion ℤ (E n) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2,by simp⟩,?_⟩
    change (2:ℤ) • P = 0
    rwa [two_zsmul]
  have hh := (Submodule.Quotient.mk_eq_zero (Submodule.torsion ℤ (E n))).mpr h'
  unfold project
  rw [AddMonoidHom.comp_apply]
  change QuotientAddGroup.mk' (Twice n) (Submodule.Quotient.mk P)=0
  rw [hh,_root_.map_zero]
lemma project_halved {P : E n} : project n (P+P)=0 := by
  let f := (Submodule.torsion ℤ (E n)).mkQ
  change QuotientAddGroup.mk' (Twice n) (f (P+P)) = 0
  rw [map_add]
  change ((f P + f P : FreePart n) : Residue n) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨f P, two_nsmul _⟩
lemma project_match (hn : 0<n) {P Q : E n} {a b : ℕ}
    (ha : 0<a) (hb : 0<b)
    (hp : SC (k 0 P) a) (hq : SC (k 0 Q) a)
    (hp' : SC (k n P) b) (hq' : SC (k n Q) b) :
    project n P=project n Q := by
  obtain ⟨S,hS⟩ := half hn (sqdiff (r0 hn) hp hq (by positivity))
    (sqdiff (rn hn) hp' hq' (by positivity))
  rw [← sub_eq_zero, ← map_sub, ← hS]
  exact project_halved
lemma sign_mul {r : ℚ} (hr : Root n r) (P Q : E n) (h : 0 < k r P * k r Q) :
    0< k r (P+Q) := by
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right (k_add hr P Q).nonneg h)
    (k_ne hr (P+Q)).symm
lemma torsion_zero (hn : 0<n) :
    ∃ T : E n, project n T=0 ∧ k 0 T < 0 := by
  have h : (curve n).Nonsingular 0 0 := by
    simp [nonsingular_iff,equation_iff,curve,hn.ne']
  refine ⟨Point.some 0 0 h,project_torsion (add_self_of_Y_eq (by simp [negY,curve])),?_⟩
  simp [k,repl]
  positivity
lemma torsion_n (hn : 0<n) :
    ∃ T : E n, project n T=0 ∧ k 0 T = n ∧ k n T = 2*n^2 := by
  have h : (curve n).Nonsingular n 0 := by
    simp only [nonsingular_iff,equation_iff,curve]
    constructor
    · ring
    · left
      have hh : 0<(n:ℚ)^2 := by positivity
      linarith
  refine ⟨Point.some n 0 h,project_torsion (add_self_of_Y_eq (by simp [negY,curve])),?_,?_⟩
  · simp [k,repl,hn.ne']
  · simp [k,repl]
    ring
lemma positive_rep (hn : 0<n) {w : Residue n} (_hw : w≠0) :
    ∃ P : E n, project n P=w ∧ 0<k 0 P := by
  obtain ⟨P,hP⟩ := onto n w
  rcases lt_or_gt_of_ne (k_ne (r0 hn) P) with h|h
  · obtain ⟨T,hT,ht⟩ := torsion_zero hn
    exact ⟨P+T,by rw [map_add,hP,hT,add_zero],sign_mul (r0 hn) P T (mul_pos_of_neg_of_neg h ht)⟩
  · exact ⟨P,hP,h⟩
lemma normal_rep (hn : 0<n) {P : E n} (hw : project n P ≠ 0) (hx : 0<k 0 P) :
    ∃ x y : ℚ, ∃ h : (curve n).Nonsingular x y, P=Point.some x y h ∧ n<x := by
  cases P with
  | zero => exact (hw (_root_.map_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      intro he
      exact hw (project_torsion (add_self_of_Y_eq (by simp [curve,negY,he])))
    have eq := (equation_iff _ _).mp h.1
    simp only [curve,zero_mul,add_zero] at eq
    have h0 : x ≠ 0 := by
      intro he
      simp [he,hy] at eq
    have hx' : 0<x := by simpa [k,repl,h0] using hx
    refine ⟨x,y,h,rfl,?_⟩
    have hm : 0<(x+n)*x*(x-n) := by
      rw [show (x+n)*x*(x-n)=y^2 by linear_combination -eq]
      positivity
    exact sub_pos.mp (pos_of_mul_pos_right hm (by positivity))
lemma pos_factor {x : ℚ} {s : ℤ} {m : ℕ}
    (hx : 0<x) (hs : s ≠ 0) (h : SC x s) (hd : s ∣ (m:ℤ)^2) :
    ∃ d : ℕ, 0<d ∧ Squarefree d ∧ d ∣ m ∧ SC x d := by
  have hs' : 0 ≤ s := by
    exact_mod_cast (nonneg_of_mul_nonneg_right (show IsSquare (x*s) from h).nonneg hx)
  have hp : 0<s.natAbs := by omega
  obtain ⟨d,b,hd',_,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hp
  have hdd : d ∣ m^2 := by
    have h' : s.natAbs ∣ m^2 := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    rw [← he] at h'
    exact dvd_trans (dvd_mul_left _ _) h'
  have hs'' : (s:ℚ) = (b:ℚ)^2*d := by
    exact_mod_cast (show s=(b:ℤ)^2*d by
      rw [← Int.natAbs_of_nonneg hs',← he]
      push_cast; rfl)
  refine ⟨d,hd',hf,(hf.dvd_pow_iff_dvd (by decide : 2≠0)).mp hdd,
    transSC (show (s:ℚ)≠0 by exact_mod_cast hs) h ?_⟩
  exact ⟨b*(d:ℚ), by rw [hs''];ring⟩
lemma first_factor (hn : 0<n) {P : E n} (hw : project n P ≠ 0) (hx : 0<k 0 P) :
    ∃ d : ℕ, 0<d ∧ Squarefree d ∧ d ∣ n ∧ SC (k 0 P) d := by
  obtain ⟨x,y,h,rfl,he⟩ := normal_rep hn hw hx
  have h0 : 0<x := lt_trans (by positivity) he
  have eq := (equation_iff _ _).mp h.1
  simp only [curve,zero_mul,add_zero] at eq
  obtain ⟨a,ha,hd,hs⟩ := support (u:=-(n:ℤ)) (v:=n) (y:=y) (x:=x)
    h0.ne' (by push_cast; linear_combination eq)
  simp only [k,repl,sub_zero,if_neg h0.ne']
  exact pos_factor h0 ha hs (by simpa [sq] using hd)
lemma second_factor (hn : 0<n) {P : E n} (hw : project n P ≠ 0) (hx : 0<k 0 P) :
    ∃ d : ℕ, 0<d ∧ Squarefree d ∧ d ∣ (2*n) ∧ SC (k n P) d := by
  obtain ⟨x,y,h,rfl,he⟩ := normal_rep hn hw hx
  have h0 := sub_pos.mpr he
  have eq := (equation_iff _ _).mp h.1
  simp only [curve,zero_mul,add_zero] at eq
  obtain ⟨a,ha,hd,hs⟩ := support (u:=(n:ℤ)) (v:=2*n) (y:=y) h0.ne'
    (by push_cast; linear_combination eq)
  simp only [k,repl,if_neg h0.ne']
  refine pos_factor h0 ha hs (hd.trans ?_)
  exact ⟨2,by push_cast;ring⟩
lemma odd_second (hn : 0<n) {w : Residue n} (hw : w≠0) :
    ∃ (P : E n) (e : ℕ), project n P=w ∧ 0<k 0 P ∧ 0<e ∧ e ∣ n ∧ ¬2∣e ∧ SC (k n P) e := by
  obtain ⟨P,he,hx⟩ := positive_rep hn hw
  obtain ⟨b,hb,hs,hd,hk⟩ := second_factor hn (by rwa [he]) hx
  by_cases hh : 2∣b
  · obtain ⟨e,rfl⟩ := hh
    have he' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd
    have he2 : ¬ 2∣e := fun h => Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      (mul_dvd_mul_left 2 h)
    obtain ⟨T,hT,ht0,htn⟩ := torsion_n hn
    refine ⟨P+T,e,by rw [map_add,he,hT,add_zero],
      sign_mul (r0 hn) P T (by rw [ht0]; positivity),by omega,he',he2,?_⟩
    have hh := sumSC (rn hn) (P:=P) (Q:=T) hk (show SC (k n T) (k n T) from IsSquare.mul_self _)
    rw [htn] at hh
    refine transSC (by positivity) hh ?_
    exact ⟨2*(n:ℚ)*e,by push_cast;ring⟩
  · have hc : b.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm
    exact ⟨P,b,he,hx,hb,hc.dvd_of_dvd_mul_left hd,hh,hk⟩
end A062693Local
end
noncomputable section
namespace A062693Local
open OMA.S_oeis_a062693 WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
def third (a b : ℕ) := a*b / (a.gcd b)^2
def Quad (n a b c T : ℕ) : Prop :=
    0 < T ∧ ∃ X Y Z : ℕ, a*X^2=b*Y^2+n*T^2 ∧ c*Z^2=a*X^2+n*T^2
def Sol (n a b : ℕ) : Prop := ∃ T, Quad n a b (third a b) T
lemma as_ratio {x : ℚ} {a : ℕ} (ha : 0<a) (h : SC x a) :
    ∃ A D : ℕ, 0<D ∧ x=(a:ℚ)*A^2/D^2 := by
  obtain ⟨q,hq⟩ := h.exists_sq
  let t : ℚ := q/a
  have he : x = a*t^2 := by
    dsimp only [t]
    field_simp
    exact hq
  have ht : (t.num.natAbs:ℚ)^2=(t.num:ℚ)^2 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]
  refine ⟨t.num.natAbs,t.den,t.den_pos,?_⟩
  rw [ht, he, mul_div_assoc, ← div_pow, Rat.num_div_den]
lemma curve_sol {n a b : ℕ} {x y : ℚ} (h : (curve n).Nonsingular x y) (hn : n<x)
    (ha : 0<a) (hb : 0<b) (ha' : SC x a) (hb' : SC (x-n) b) : Sol n a b := by
  have hx : 0<x := lt_of_le_of_lt (by positivity) hn
  have hxn : 0<x-n := sub_pos.mpr hn
  have he := (equation_iff _ _).mp h.1
  simp only [curve,zero_mul,add_zero] at he
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have heq : third a b * g^2 = a*b := by
    unfold third
    apply Nat.div_mul_cancel
    rw [sq]
    exact mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hc : 0 < third a b := Nat.pos_of_ne_zero fun h0 => by
    rw [h0,zero_mul] at heq
    exact (Nat.mul_pos ha hb).ne heq
  have hc' : SC (x+n) (third a b) := by
    have H := prodSC ha' hb'
    rw [SC] at H
    have hh : ((third a b:ℕ):ℚ)*(g:ℚ)^2=(a:ℚ)*b := by exact_mod_cast heq
    apply transSC (y:=x*(x-n)) (by positivity)
    · exact ⟨y,by linear_combination -he⟩
    apply transSC (by positivity : (a:ℚ)*b ≠ 0) H
    exact ⟨(third a b:ℚ)*g,by rw [← hh]; ring⟩
  obtain ⟨U,A,hA,hu⟩ := as_ratio ha ha'
  obtain ⟨V,B,hB,hv⟩ := as_ratio hb hb'
  obtain ⟨W,C,hC,hw⟩ := as_ratio hc hc'
  refine ⟨A*B*C,by positivity,U*B*C,V*A*C,W*A*B,?_,?_⟩
  · have eq : (a:ℚ)*(U*B*C:ℚ)^2=b*(V*A*C:ℚ)^2+n*(A*B*C:ℚ)^2 := by
      field_simp at hu hv
      linear_combination -(B:ℚ)^2*C^2*hu + (A:ℚ)^2*C^2*hv
    exact_mod_cast eq
  · have eq : (third a b:ℚ)*(W*A*B:ℚ)^2=a*(U*B*C:ℚ)^2+n*(A*B*C:ℚ)^2 := by
      field_simp at hu hw
      linear_combination (B:ℚ)^2*C^2*hu - (A:ℚ)^2*B^2*hw
    exact_mod_cast eq
lemma residue_rep {n : ℕ} (hn : 0<n) (w : Residue n) :
    ∃ (P : E n) (a b : ℕ), project n P=w ∧ 0<a ∧ 0<b ∧
      a∣n ∧ b∣n ∧ ¬2∣b ∧ SC (k 0 P) a ∧ SC (k n P) b ∧
      ((a=1 ∧ b=1) ∨ Sol n a b) := by
  by_cases hw : w=0
  · refine ⟨0,1,1,?_⟩
    simp [hw,k_zero,SC]
  obtain ⟨P,b,hP,hx,hb,hbn,hbo,hsb⟩ := odd_second hn hw
  have h0 : project n P ≠ 0 := by rwa [hP]
  obtain ⟨a,ha,_,han,hsa⟩ := first_factor hn h0 hx
  refine ⟨P,a,b,hP,ha,hb,han,hbn,hbo,hsa,hsb,Or.inr ?_⟩
  obtain ⟨x,y,h,rfl,he⟩ := normal_rep hn h0 hx
  have hx' : 0<x := lt_of_le_of_lt (by positivity) he
  apply curve_sol h he ha hb
  · simpa [k,repl,hx'.ne'] using hsa
  · simpa only [k,repl,if_neg (sub_ne_zero.mpr he.ne')] using hsb
def Conic (A B C T : ℕ) : Prop :=
    0<T ∧ ∃ X Y : ℕ, A*X^2=B*Y^2+C*T^2
lemma prim_conic {A B C : ℕ} (h : ∃ T, Conic A B C T) (p : ℕ) (hp : 1<p) :
    ∃ X Y T : ℕ, A*X^2=B*Y^2+C*T^2 ∧ ¬ (p∣X ∧ p∣Y ∧ p∣T) := by
  classical
  let T := Nat.find h
  obtain ⟨hT,X,Y,he⟩ := (Nat.find_spec h : Conic A B C T)
  refine ⟨X,Y,T,he,?_⟩
  rintro ⟨⟨U,rfl⟩,⟨V,rfl⟩,⟨t,ht⟩⟩
  change Nat.find h=p*t at ht
  have ht0 : 0<t := Nat.pos_of_ne_zero (by intro h0; rw [ht,h0,mul_zero] at hT;omega)
  have lt : t<T := by change t < Nat.find h; rw [ht]; nlinarith
  apply Nat.find_min h lt
  refine ⟨by nlinarith,U,V,?_⟩
  rw [ht] at he
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<p^2)
  convert he using 1 <;> ring
lemma prim_quad {n a b c : ℕ} (h : ∃ T, Quad n a b c T) :
    ∃ X Y Z T : ℕ, a*X^2=b*Y^2+n*T^2 ∧ c*Z^2=a*X^2+n*T^2 ∧
      ¬ (2∣X ∧ 2∣Y ∧ 2∣Z ∧ 2∣T) := by
  classical
  let T := Nat.find h
  obtain ⟨hT,X,Y,Z,he,hf⟩ := (Nat.find_spec h : Quad n a b c T)
  refine ⟨X,Y,Z,T,he,hf,?_⟩
  rintro ⟨⟨U,rfl⟩,⟨V,rfl⟩,⟨W,rfl⟩,⟨t,ht⟩⟩
  change Nat.find h=2*t at ht
  have lt : t<T := by omega
  apply Nat.find_min h lt
  rw [ht] at he hf
  refine ⟨by omega,U,V,W,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
    convert he using 1 <;> ring
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
    convert hf using 1 <;> ring
end A062693Local
end
namespace A062693Local
def sq8 : List ℕ := [0,1,4]
def test8 (n a b : ℕ) : Bool :=
  sq8.any fun x => sq8.any fun y => sq8.any fun z => sq8.any fun t =>
    decide ((a*x)%8=(b*y+n*t)%8 ∧ (third a b*z)%8=(a*x+n*t)%8 ∧
      ¬(2∣x ∧ 2∣y ∧ 2∣z ∧ 2∣t))
lemma sq8_mem (x : ℕ) : x^2%8 ∈ sq8 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<8)
  interval_cases x%8 <;> decide
lemma even_sq8 (x : ℕ) (h : 2 ∣ x^2%8) : 2∣x := by
  apply Nat.prime_two.dvd_of_dvd_pow (m:=x)
  show 2∣x^2
  omega
lemma test8_valid {n a b : ℕ} (h : Sol n a b) : test8 n a b := by
  obtain ⟨X,Y,Z,T,e,f,g⟩ := prim_quad h
  simp only [test8,List.any_eq_true,decide_eq_true_eq]
  refine ⟨X^2%8,sq8_mem _,Y^2%8,sq8_mem _,Z^2%8,sq8_mem _,T^2%8,sq8_mem _,?_,?_,?_⟩
  · rw [Nat.mul_mod_mod,e, Nat.add_mod (b*Y^2), Nat.add_mod (b*(Y^2%8)),
        Nat.mul_mod_mod, Nat.mul_mod_mod]
  · rw [Nat.mul_mod_mod,f, Nat.add_mod (a*X^2), Nat.add_mod (a*(X^2%8)),
        Nat.mul_mod_mod, Nat.mul_mod_mod]
  · exact fun hh => g ⟨even_sq8 _ hh.1,even_sq8 _ hh.2.1,
      even_sq8 _ hh.2.2.1,even_sq8 _ hh.2.2.2⟩
def qr (p a : ℕ) : Bool := decide (a^((p-1)/2)%p=1)
variable {p A B C X Y T : ℕ} [Fact p.Prime]
lemma cast_nz {a : ℕ} (h : ¬p∣a) : (a : ZMod p) ≠ 0 := by
  rwa [Ne,ZMod.natCast_eq_zero_iff]
lemma qr_pair (hp : 2<p) (hA : ¬ p∣A) (hB : ¬ p∣B) (hY : ¬p∣Y)
    (e : (A:ZMod p)*X^2=(B:ZMod p)*Y^2) : qr p (A*B) := by
  have hp' : p.Prime := Fact.out
  have a := cast_nz hA
  have b := cast_nz hB
  have y := cast_nz hY
  let z : ZMod p := A*X/Y
  have h : (A:ZMod p)*B=z^2 := by
    unfold z
    field_simp
    linear_combination -e
  have hz : z ≠ 0 := fun h0 => (mul_ne_zero a b) (by rw [h,h0]; simp)
  have ho := hp'.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := ho
  have hw : (((A*B)^((p-1)/2):ℕ):ZMod p)=1 := by
    push_cast
    rw [h,←pow_mul, show 2*((p-1)/2)=p-1 by omega,ZMod.pow_card_sub_one_eq_one hz]
  apply congrArg ZMod.val at hw
  rw [ZMod.val_natCast,ZMod.val_one] at hw
  simpa only [qr,decide_eq_true_eq] using hw
def pairTest (p a b c : ℕ) : Bool :=
  if p∣c ∧ ¬ p∣c/p then
    if p∣a then
      if p∣b ∨ p∣a/p then true else qr p ((a/p)*(c/p))
    else if p∣b then
      if p∣b/p then true else qr p (((p-1)*(b/p))*(c/p))
    else qr p (a*b)
  else true
lemma dvd_cast_sq {a x : ℕ} (ha : ¬ p∣a) (e : (a:ZMod p)*x^2=0) : p∣x := by
  rw [← ZMod.natCast_eq_zero_iff]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (cast_nz ha))
lemma pairTest_valid (hp : 2<p) (h : ∃ T, Conic A B C T) : pairTest p A B C := by
  obtain ⟨X,Y,T,e,hprim⟩ := prim_conic h p (by omega)
  unfold pairTest
  split
  case isFalse => rfl
  rename_i hc'
  obtain ⟨hc,hc1⟩ := hc'
  have pc : (C : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff C p).mpr hc
  have em := congrArg (fun t : ℕ => (t:ZMod p)) e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,pc,zero_mul,add_zero] at em
  by_cases ha : p∣A
  · rw [if_pos ha]
    split
    case isTrue => rfl
    rename_i h'
    obtain ⟨hb,ha1⟩ := not_or.mp h'
    have pa := (ZMod.natCast_eq_zero_iff A p).mpr ha
    obtain ⟨y,hy⟩ := dvd_cast_sq hb (x:=Y) (by rw [←em,pa,zero_mul])
    have ee : (A/p)*X^2 = p*B*y^2+(C/p)*T^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<p)
      rw [← mul_assoc,Nat.mul_div_cancel' ha, mul_add,
          ← mul_assoc p (C/p),Nat.mul_div_cancel' hc]
      rw [hy] at e
      convert e using 1
      ring
    have hq := congrArg (fun t : ℕ => (t:ZMod p)) ee
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,
      zero_mul,zero_add] at hq
    have ht : ¬p∣T := by
      intro ht
      have hx := dvd_cast_sq ha1 (x:=X) (by
        rw [hq,(ZMod.natCast_eq_zero_iff T p).mpr ht]; simp)
      exact hprim ⟨hx,⟨y,hy⟩,ht⟩
    exact qr_pair hp ha1 hc1 ht hq
  rw [if_neg ha]
  by_cases hb : p∣B
  · rw [if_pos hb]
    split
    case isTrue => rfl
    rename_i hb1
    have pb := (ZMod.natCast_eq_zero_iff B p).mpr hb
    obtain ⟨x,hx⟩ := dvd_cast_sq ha (x:=X) (by rw [em,pb,zero_mul])
    have ee : p*A*x^2 = (B/p)*Y^2+(C/p)*T^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<p)
      rw [mul_add,← mul_assoc p (B/p),Nat.mul_div_cancel' hb,
          ← mul_assoc p (C/p),Nat.mul_div_cancel' hc]
      rw [hx] at e
      convert e using 1
      ring
    have hq := congrArg (fun t : ℕ => (t:ZMod p)) ee
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,zero_mul] at hq
    have ht : ¬p∣T := by
      intro ht
      rw [(ZMod.natCast_eq_zero_iff T p).mpr ht] at hq
      have hy := dvd_cast_sq hb1 (x:=Y) (by simpa using hq.symm)
      exact hprim ⟨⟨x,hx⟩,hy,ht⟩
    have he : ((p-1:ℕ):ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
    have hn : ¬p∣((p-1)*(B/p)) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,he]
      exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (cast_nz hb1)
    apply qr_pair (X:=Y) hp hn hc1 ht
    rw [Nat.cast_mul,he]
    linear_combination hq
  rw [if_neg hb]
  have hy : ¬p∣Y := by
    intro hy
    have hx := dvd_cast_sq ha (x:=X) (by rw [em,(ZMod.natCast_eq_zero_iff Y p).mpr hy];simp)
    have hd : p^2 ∣ C*T^2 := by
      apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) B)).mp
      rw [← e]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hx 2) _
    have hd' : p ∣ (C/p)*T^2 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p)
      rw [←mul_assoc,Nat.mul_div_cancel' hc,←sq]
      exact hd
    have pp : p.Prime := Fact.out
    have ht := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp hd').resolve_left hc1)
    exact hprim ⟨hx,hy,ht⟩
  exact qr_pair hp ha hb hy em
end A062693Local
namespace A062693Local
open OMA.S_oeis_a062693
def divisors : List ℕ → List ℕ
  | [] => [1]
  | p::ps => divisors ps ++ (divisors ps).map (p * ·)
lemma div_mem {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) {a : ℕ}
    (h : a ∣ ps.prod) : a ∈ divisors ps := by
  induction ps generalizing a with
  | nil => simp_all [divisors]
  | cons p ps ih =>
    have hP := hp p (by simp)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at h
    rw [divisors,List.mem_append]
    by_cases hpa : p ∣ a
    · obtain ⟨b,rfl⟩ := hpa
      right
      exact List.mem_map.mpr ⟨b,ih hps (Nat.dvd_of_mul_dvd_mul_left hP.pos h),rfl⟩
    · left
      exact ih hps ((hP.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left h)
def sieveP (n a b p : ℕ) : Bool :=
  if 2<p then
    pairTest p a b n && pairTest p (third a b) a n && pairTest p (third a b) b (2*n)
  else true
def admissible (n : ℕ) (ps : List ℕ) (checkEight : Bool) (a b : ℕ) : Bool :=
  decide (¬2∣b) && (ps.all (sieveP n a b)) && (!checkEight || test8 n a b)
def filtered (n : ℕ) (ps : List ℕ) (checkEight : Bool) : List (ℕ × ℕ) :=
  ((divisors ps).flatMap fun a => (divisors ps).map (fun b => (a,b))).filter
    (fun t => if t=(1,1) then true else admissible n ps checkEight t.1 t.2)
lemma sieveP_ok {n a b p : ℕ} (hp : p.Prime) (h : Sol n a b) : sieveP n a b p := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold sieveP
  split
  case isFalse => rfl
  rename_i hp2
  obtain ⟨T,hT,X,Y,Z,he,hf⟩ := h
  simp only [Bool.and_eq_true]
  exact ⟨⟨pairTest_valid hp2 ⟨T,hT,X,Y,he⟩,pairTest_valid hp2 ⟨T,hT,Z,X,hf⟩⟩,
    pairTest_valid hp2 ⟨T,hT,Z,Y,by rw [hf,he];ring⟩⟩
lemma filter_mem {n a b : ℕ} {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (eq : n=ps.prod) (checkEight : Bool)
    (ha : a∣n) (hb : b∣n) (hb' : ¬2∣b) (h : (a=1 ∧ b=1) ∨ Sol n a b) :
    (a,b) ∈ filtered n ps checkEight := by
  apply List.mem_filter.mpr
  constructor
  · rw [eq] at ha hb
    exact List.mem_flatMap.mpr ⟨a,div_mem hp ha,List.mem_map.mpr ⟨b,div_mem hp hb,rfl⟩⟩
  · split
    case isTrue => rfl
    rename_i hne
    have H := h.resolve_left (fun h => hne (Prod.ext h.1 h.2))
    unfold admissible
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨hb',fun p h => sieveP_ok (hp p h) H⟩,Or.inr (test8_valid H)⟩
lemma upper_of_filter {n : ℕ} (hn : 0<n) {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (eq : n=ps.prod) (checkEight : Bool) :
    2^Module.finrank ℤ (curve n).Point ≤ (filtered n ps checkEight).length := by
  rw [← order_residue hn]
  choose P a b he using residue_rep hn
  let S := (filtered n ps checkEight).toFinset
  have mem (w : Residue n) : (a w,b w) ∈ S := by
    obtain ⟨_,_,_,ha,hb,ho,_,_,h⟩ := he w
    exact List.mem_toFinset.mpr (filter_mem hp eq checkEight ha hb ho h)
  let f : Residue n → S := fun w => ⟨(a w,b w),mem w⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h' : (a x,b x) = (a y,b y) := congrArg Subtype.val h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h'
    obtain ⟨ex,ax,bx,_,_,_,hx,hx',_⟩ := he x
    obtain ⟨ey,_,_,_,_,_,hy,hy',_⟩ := he y
    rw [← ha] at hy
    rw [← hb] at hy'
    exact ex.symm.trans ((project_match hn ax bx hx hy hx' hy').trans ey)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α:=↥S), Fintype.card_coe] at hle
  exact hle.trans (List.toFinset_card_le _)
def Checked (n : ℕ) (ps : List ℕ) (test : Bool) : Prop :=
    0<n ∧ (∀ p ∈ ps, Nat.Prime p) ∧ n=ps.prod ∧ (filtered n ps test).length ≤ 8
instance (n : ℕ) (ps : List ℕ) (test : Bool) : Decidable (Checked n ps test) := by
  unfold Checked
  infer_instance
lemma upper {n : ℕ} (ps : List ℕ) (test : Bool) (h : Checked n ps test) :
    Module.finrank ℤ (curve n).Point ≤ 3 := by
  obtain ⟨hn,hp,e,h⟩ := h
  have ht := (upper_of_filter hn hp e test).trans h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^_ ≤ 2^3 from ht)
end A062693Local
namespace A062693Local
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem all_upper (n : ℕ) (hn : n ∈ entries) :
    Module.finrank ℤ (curve n).Point ≤ 3 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact upper [2,3,11,19] false (by decide +kernel)
  · exact upper [5,521] false (by decide +kernel)
  · exact upper [2,19,73] false (by decide +kernel)
  · exact upper [2,17,103] true (by decide +kernel)
  · exact upper [13,17,19] false (by decide +kernel)
  · exact upper [7,23,29] false (by decide +kernel)
  · exact upper [5,11,89] false (by decide +kernel)
  · exact upper [2,7,449] true (by decide +kernel)
  · exact upper [7,953] false (by decide +kernel)
  · exact upper [2,3,5,241] false (by decide +kernel)
  · exact upper [2,11,353] false (by decide +kernel)
  · exact upper [5,1601] false (by decide +kernel)
  · exact upper [3,5,601] false (by decide +kernel)
  · exact upper [2,5,23,41] false (by decide +kernel)
  · exact upper [2,3,1609] false (by decide +kernel)
  · exact upper [7,31,47] false (by decide +kernel)
  · exact upper [7,11,137] false (by decide +kernel)
  · exact upper [5,31,71] false (by decide +kernel)
  · exact upper [41,269] false (by decide +kernel)
  · exact upper [2,7,11,79] false (by decide +kernel)
  · exact upper [2,3,5,409] false (by decide +kernel)
  · exact upper [2,3,2089] false (by decide +kernel)
  · exact upper [5,13,199] false (by decide +kernel)
  · exact upper [3,23,193] false (by decide +kernel)
  · exact upper [5,41,73] false (by decide +kernel)
  · exact upper [5,31,101] false (by decide +kernel)
  · exact upper [31,521] false (by decide +kernel)
  · exact upper [2,3,37,73] false (by decide +kernel)
  · exact upper [3,13,433] false (by decide +kernel)
  · exact upper [2,3,41,73] false (by decide +kernel)
  · exact upper [7,19,137] false (by decide +kernel)
  · exact upper [2,89,107] false (by decide +kernel)
  · exact upper [2,7,1409] true (by decide +kernel)
  · exact upper [5,4001] false (by decide +kernel)
  · exact upper [2,17,599] true (by decide +kernel)
theorem rank_three (n : ℕ) (hn : n ∈ entries) :
    Module.finrank ℤ (curve n).Point = 3 :=
  le_antisymm (all_upper n hn) (finrank_lower n hn)
theorem squarefree_entries : ∀ n ∈ entries, Squarefree n := by
  unfold entries
  decide +kernel
theorem forward (n : ℕ) (hn : n ∈ entries) :
    Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3 :=
  ⟨squarefree_entries n hn,rank_three n hn⟩
end A062693Local

/- Initial sieve. Trial division only proposes factorizations for caseOK. -/
namespace A062693Local
open OMA.S_oeis_a062693
def basicPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun j => decide (j < 2 ∨ ¬j∣p))
lemma basicPrime_ok (p : ℕ) (h : basicPrime p) : p.Prime := by
  simp only [basicPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,fun m hm hm' => (h.2 m (by omega)).resolve_left (by omega)⟩
def goodFactors (n : ℕ) (ps : List ℕ) : Bool :=
  decide (ps.prod=n) && ps.all basicPrime &&
    (decide (ps.length ≤ 1) || decide ((filtered n ps false).length<8)
       || decide ((filtered n ps true).length<8))
lemma goodFactors_ok {n : ℕ} (hn : 0<n) {ps : List ℕ} (h : goodFactors n ps) :
    Module.finrank ℤ (curve n).Point < 3 := by
  simp only [goodFactors, Bool.and_eq_true, Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hp⟩,hc⟩ := h
  have h' := upper_of_filter hn (fun p hm => basicPrime_ok p (hp p hm)) he.symm
  have le : 2^Module.finrank ℤ (curve n).Point < 8 := by
    rcases hc with (hl|hs)|ht
    · apply lt_of_le_of_lt (h' false)
      unfold filtered
      apply lt_of_le_of_lt (List.length_filter_le _ _)
      rcases ps with _|⟨p,ps⟩
      · decide
      · cases ps with
        | nil => simp [divisors]
        | cons q qs => simp at hl
    · exact lt_of_le_of_lt (h' false) hs
    · exact lt_of_le_of_lt (h' true) ht
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^_ < 2^3 from le)
def caseOK (R : List ℕ) (n : ℕ) (ps : List ℕ) : Bool :=
  match ps with
  | [] => decide (n ∈ R ∨ n ∈ entries)
  | [p] => if p=0 then goodFactors n [] else if n=p then basicPrime p else decide (1<p ∧ p*p∣n)
  | p::q::t => goodFactors n (p::q::t)
def Result (R : List ℕ) (n : ℕ) : Prop :=
  Squarefree n → Module.finrank ℤ (curve n).Point = 3 → n ∈ R ∨ n ∈ entries
lemma caseOK_valid {n : ℕ} (hn : 0<n) {R ps : List ℕ} (h : caseOK R n ps) : Result R n := by
  intro hs hr
  have no (t : List ℕ) (ht : goodFactors n t) : False := (goodFactors_ok hn ht).ne hr
  match ps with
  | [] => simpa [caseOK] using h
  | [p] =>
    simp only [caseOK] at h
    split at h
    · exact (no [] h).elim
    split at h
    · rename_i he
      exact (no [p] (by simp [goodFactors,he,h])).elim
    · have hh := of_decide_eq_true h
      have hp := hs p hh.2
      exact absurd hp (by rw [Nat.isUnit_iff];omega)
  | p::q::t => exact (no _ h).elim
structure Span (lo hi : ℕ) where
  rem : List ℕ
  valid : ∀ n, lo ≤ n → n < hi → Result rem n
def stitch {i j k : ℕ} (a : Span i j) (b : Span j k) : Span i k :=
  ⟨a.rem ++ b.rem,by
    intro n h0 h1 hs hr
    rcases lt_or_ge n j with h|h
    · exact (a.valid n h0 h hs hr).imp_left (List.mem_append_left _)
    · exact (b.valid n h h1 hs hr).imp_left (List.mem_append_right _)⟩
def small := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
  73,79,83,89,97,101,103,107,109,113,127,131,137,139]
def trial (n:ℕ) : List ℕ → List ℕ
  | [] => [n]
  | p::t => if n<p*p then [n] else if p∣n then p::trial (n/p) t else trial n t
def suggested (n:ℕ) : List ℕ := if n=1 then [0] else
  match small.find? (fun p ↦ decide (p*p∣n)) with
  | some p => [p]
  | none => trial n small
def fast (R:List ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,n => (caseOK R n (suggested n) || caseOK R n []) && fast R k (n+1)
lemma fast_valid {R:List ℕ} {n k:ℕ} (h:fast R k n) (hn:0<n)
    (m:ℕ) (hl:n ≤ m) (hh:m < n+k) : Result R m := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [fast,Bool.and_eq_true,Bool.or_eq_true] at h
    by_cases he : n=m
    · subst m
      exact h.1.elim (caseOK_valid hn) (caseOK_valid hn)
    exact ih h.2 (by omega) (by omega) (by omega)
def spanSeg (n k:ℕ) (R:List ℕ) (h:0<n ∧ fast R k n) : Span n (n+k) :=
  ⟨R,fast_valid h.2 h.1⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s1 := spanSeg 1 256 [205,221] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s257 := spanSeg 257 256 [438,445] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s513 := spanSeg 513 256 [582,646] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s769 := spanSeg 769 256 [791,799,901,943,959] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s1025 := spanSeg 1025 256 [1158,1205,1271] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s1281 := spanSeg 1281 256 [1351,1405,1446,1462,1469,1513,1517] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s1537 := spanSeg 1537 256 [1582,1598,1631,1679,1717,1751] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s1793 := spanSeg 1793 256 [1878,1885,1886,1918,1958,1967,2005,2006,2022,2045] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s2049 := spanSeg 2049 256 [2134,2159,2245,2278] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s2305 := spanSeg 2305 256 [2329,2359,2454,2486,2501,2533,2542] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s2561 := spanSeg 2561 256 [2567,2598,2669,2701,2702,2742,2807] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s2817 := spanSeg 2817 256 [2822,2838,2845,2993,3005,3007,3014,3026,3029] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s3073 := spanSeg 3073 256 [3143,3199,3205,3247,3262] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s3329 := spanSeg 3329 256 [3341,3358,3462,3503,3526] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s3585 := spanSeg 3585 256 [3606,3615,3791,3805] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s3841 := spanSeg 3841 256 [3845,3893,3934,3965,3983,4038,4045,4053,4063,4069] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s4097 := spanSeg 4097 256 [4183,4223,4318,4319] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s4353 := spanSeg 4353 256 [4369,4381,4405,4439,4453,4471,4487,4559,4607] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s4609 := spanSeg 4609 256 [4614,4633,4645,4658,4711,4717,4718,4777,4838] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s4865 := spanSeg 4865 256 [4981,5037,5045,5069] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s5121 := spanSeg 5121 256 [5134,5135,5141,5183,5206,5207,5245,5359] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s5377 := spanSeg 5377 256 [5614,5622,5629] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s5633 := spanSeg 5633 256 [5645,5654,5663,5767] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s5889 := spanSeg 5889 256 [5911,5917,5933,5983,5986,5989,6001,6005,6014,6054,6086,6103,6135] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s6145 := spanSeg 6145 256 [6198,6245,6319,6341,6355,6398] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s6401 := spanSeg 6401 256 [6445,6486,6494,6497,6511,6565,6605,6613] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s6657 := spanSeg 6657 256 [6757,6773,6774,6805,6806,6839,6886,6893] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s6913 := spanSeg 6913 256 [6918,6953,6989,7006,7031,7045,7063,7077,7081,7093,7157] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s7169 := spanSeg 7169 256 [7206,7223,7231,7361,7397,7405] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s7425 := spanSeg 7425 256 [7445,7453,7494,7511,7565,7582,7585,7663] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s7681 := spanSeg 7681 256 [7685,7769,7782,7813,7837,7871,7903,7926] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s7937 := spanSeg 7937 256 [7957,7966,7967,8045,8077,8103,8119,8126,8149] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s8193 := spanSeg 8193 256 [8333,8342,8357,8366,8398,8407,8446] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s8449 := spanSeg 8449 256 [8534,8605,8621,8633,8638,8653,8671,8701] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s8705 := spanSeg 8705 256 [8711,8738,8749,8774,8815,8822,8845,8854,8878,8934,8942] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s8961 := spanSeg 8961 256 [8974,9005,9021,9023,9077,9079,9118,9143,9174,9214] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s9217 := spanSeg 9217 256 [9266,9271,9407,9422,9445,9462,9469] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s9473 := spanSeg 9473 256 [9503,9526,9554,9597,9673,9701] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s9729 := spanSeg 9729 256 [9782,9790,9797,9798,9809,9863,9878,9881,9942] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s9985 := spanSeg 9985 256 [9991,10001,10074,10081,10183,10237] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s10241 := spanSeg 10241 256 [10295,10327,10366,10367,10405,10414,10421,10438,10445] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s10497 := spanSeg 10497 256 [10517,10518,10573,10645,10662,10718,10727,10742] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s10753 := spanSeg 10753 256 [10759,10805,10806,10877,10961,10999] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s11009 := spanSeg 11009 256 [11111,11141,11237,11238,11254] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s11265 := spanSeg 11265 256 [11326,11327,11357,11398,11405,11431,11453,11462] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s11521 := spanSeg 11521 256 [11534,11535,11629,11713,11765] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s11777 := spanSeg 11777 256 [11822,11894,11917,11926,11958,11966,12002] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s12033 := spanSeg 12033 256 [12095,12102,12173,12181,12205,12206,12207,12245] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s12289 := spanSeg 12289 256 [12317,12359,12389,12415,12461,12469,12505] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s12545 := spanSeg 12545 256 [12605,12607,12629,12638,12678,12694,12710,12719,12773] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s12801 := spanSeg 12801 256 [12822,12869,12937,12966,12994,13022,13039,13045] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s13057 := spanSeg 13057 256 [13073,13111,13135,13141,13143,13213,13253,13271] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s13313 := spanSeg 13313 256 [13342,13359,13366,13391,13414,13445,13549] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s13569 := spanSeg 13569 256 [13574,13637,13639,13645,13677,13678,13685,13686,13727,13817,13823] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s13825 := spanSeg 13825 256 [13837,13906,13926,13973,14005,14062] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s14081 := spanSeg 14081 256 [14093,14102,14111,14119,14126,14133,14162,14262,14309] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s14337 := spanSeg 14337 256 [14351,14413,14446,14462,14473,14567] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s14593 := spanSeg 14593 256 [14637,14645,14647,14671,14701,14719,14722,14807,14838,14845] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s14849 := spanSeg 14849 256 [14863,14893,14903,14933,14934,14959,14989,15005,15047,15062,15071] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s15105 := spanSeg 15105 256 [15109,15126,15135,15181,15205,15222,15245,15293,15326] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s15361 := spanSeg 15361 256 [15397,15407,15423,15445,15479,15509,15538,15549,15558,15605] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s15617 := spanSeg 15617 256 [15623,15677,15702,15742,15805,15806,15839,15845] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s15873 := spanSeg 15873 256 [15878,15929,15934,15949,16021,16045,16079,16095] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s16129 := spanSeg 16129 256 [16134,16159,16166,16199,16201,16237,16238,16278,16279,16303] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s16385 := spanSeg 16385 256 [16439,16441,16543,16583,16591,16598,16609,16639] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s16641 := spanSeg 16641 256 [16645,16694,16769,16805,16814,16837,16861,16895] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s16897 := spanSeg 16897 256 [16919,16935,16998,17015,17119,17142] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s17153 := spanSeg 17153 256 [17197,17245,17266,17301,17311,17357,17366,17402] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s17409 := spanSeg 17409 256 [17422,17437,17485,17503,17561,17630,17645,17647,17663] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s17665 := spanSeg 17665 256 [17671,17693,17711,17718,17741,17751,17753,17782,17887] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s17921 := spanSeg 17921 256 [17949,18006,18015,18030,18046,18071,18158,18173] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s18177 := spanSeg 18177 256 [18183,18245,18286,18294,18343,18383,18389,18409,18431] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s18433 := spanSeg 18433 256 [18479,18527,18542,18599,18607,18629,18649,18678,18685] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s18689 := spanSeg 18689 256 [18721,18726,18735,18751,18758,18761,18805,18814,18823,18845,18847,18853,18901] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s18945 := spanSeg 18945 256 [18991,19006,19014,19039,19109,19127,19142] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s19201 := spanSeg 19201 256 [19253,19271,19277,19302,19346,19382,19405,19445] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s19457 := spanSeg 19457 256 [19493,19517,19549,19558,19607,19618,19637,19645,19669,19670,19711] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s19713 := spanSeg 19713 256 [19762,19815,19847,19878,19958,19967] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s19969 := spanSeg 19969 256 [19981,19982,19999,20002,20022,20077,20162,20166,20215] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def s20225 := spanSeg 20225 142 [20245,20262,20303] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def allSegments : Span 1 20367 := (stitch (stitch (stitch (stitch (stitch (stitch s1 s257) (stitch s513 (stitch s769 s1025))) (stitch (stitch s1281 s1537) (stitch s1793 (stitch s2049 s2305)))) (stitch (stitch (stitch s2561 s2817) (stitch s3073 (stitch s3329 s3585))) (stitch (stitch s3841 s4097) (stitch s4353 (stitch s4609 s4865))))) (stitch (stitch (stitch (stitch s5121 s5377) (stitch s5633 (stitch s5889 s6145))) (stitch (stitch s6401 s6657) (stitch s6913 (stitch s7169 s7425)))) (stitch (stitch (stitch s7681 s7937) (stitch s8193 (stitch s8449 s8705))) (stitch (stitch s8961 s9217) (stitch s9473 (stitch s9729 s9985)))))) (stitch (stitch (stitch (stitch (stitch s10241 s10497) (stitch s10753 (stitch s11009 s11265))) (stitch (stitch s11521 s11777) (stitch s12033 (stitch s12289 s12545)))) (stitch (stitch (stitch s12801 s13057) (stitch s13313 (stitch s13569 s13825))) (stitch (stitch s14081 s14337) (stitch s14593 (stitch s14849 s15105))))) (stitch (stitch (stitch (stitch s15361 s15617) (stitch s15873 (stitch s16129 s16385))) (stitch (stitch s16641 s16897) (stitch s17153 (stitch s17409 s17665)))) (stitch (stitch (stitch s17921 s18177) (stitch s18433 (stitch s18689 s18945))) (stitch (stitch s19201 s19457) (stitch s19713 (stitch s19969 s20225)))))))
def rest : List ℕ := [205,221,438,445,582,646,791,799,901,943,959,1158,1205,1271,1351,1405,1446,1462,1469,1513,1517,1582,1598,1631,1679,1717,1751,1878,1885,1886,1918,1958,1967,2005,2006,2022,2045,2134,2159,2245,2278,2329,2359,2454,2486,2501,2533,2542,2567,2598,2669,2701,2702,2742,2807,2822,2838,2845,2993,3005,3007,3014,3026,3029,3143,3199,3205,3247,3262,3341,3358,3462,3503,3526,3606,3615,3791,3805,3845,3893,3934,3965,3983,4038,4045,4053,4063,4069,4183,4223,4318,4319,4369,4381,4405,4439,4453,4471,4487,4559,4607,4614,4633,4645,4658,4711,4717,4718,4777,4838,4981,5037,5045,5069,5134,5135,5141,5183,5206,5207,5245,5359,5614,5622,5629,5645,5654,5663,5767,5911,5917,5933,5983,5986,5989,6001,6005,6014,6054,6086,6103,6135,6198,6245,6319,6341,6355,6398,6445,6486,6494,6497,6511,6565,6605,6613,6757,6773,6774,6805,6806,6839,6886,6893,6918,6953,6989,7006,7031,7045,7063,7077,7081,7093,7157,7206,7223,7231,7361,7397,7405,7445,7453,7494,7511,7565,7582,7585,7663,7685,7769,7782,7813,7837,7871,7903,7926,7957,7966,7967,8045,8077,8103,8119,8126,8149,8333,8342,8357,8366,8398,8407,8446,8534,8605,8621,8633,8638,8653,8671,8701,8711,8738,8749,8774,8815,8822,8845,8854,8878,8934,8942,8974,9005,9021,9023,9077,9079,9118,9143,9174,9214,9266,9271,9407,9422,9445,9462,9469,9503,9526,9554,9597,9673,9701,9782,9790,9797,9798,9809,9863,9878,9881,9942,9991,10001,10074,10081,10183,10237,10295,10327,10366,10367,10405,10414,10421,10438,10445,10517,10518,10573,10645,10662,10718,10727,10742,10759,10805,10806,10877,10961,10999,11111,11141,11237,11238,11254,11326,11327,11357,11398,11405,11431,11453,11462,11534,11535,11629,11713,11765,11822,11894,11917,11926,11958,11966,12002,12095,12102,12173,12181,12205,12206,12207,12245,12317,12359,12389,12415,12461,12469,12505,12605,12607,12629,12638,12678,12694,12710,12719,12773,12822,12869,12937,12966,12994,13022,13039,13045,13073,13111,13135,13141,13143,13213,13253,13271,13342,13359,13366,13391,13414,13445,13549,13574,13637,13639,13645,13677,13678,13685,13686,13727,13817,13823,13837,13906,13926,13973,14005,14062,14093,14102,14111,14119,14126,14133,14162,14262,14309,14351,14413,14446,14462,14473,14567,14637,14645,14647,14671,14701,14719,14722,14807,14838,14845,14863,14893,14903,14933,14934,14959,14989,15005,15047,15062,15071,15109,15126,15135,15181,15205,15222,15245,15293,15326,15397,15407,15423,15445,15479,15509,15538,15549,15558,15605,15623,15677,15702,15742,15805,15806,15839,15845,15878,15929,15934,15949,16021,16045,16079,16095,16134,16159,16166,16199,16201,16237,16238,16278,16279,16303,16439,16441,16543,16583,16591,16598,16609,16639,16645,16694,16769,16805,16814,16837,16861,16895,16919,16935,16998,17015,17119,17142,17197,17245,17266,17301,17311,17357,17366,17402,17422,17437,17485,17503,17561,17630,17645,17647,17663,17671,17693,17711,17718,17741,17751,17753,17782,17887,17949,18006,18015,18030,18046,18071,18158,18173,18183,18245,18286,18294,18343,18383,18389,18409,18431,18479,18527,18542,18599,18607,18629,18649,18678,18685,18721,18726,18735,18751,18758,18761,18805,18814,18823,18845,18847,18853,18901,18991,19006,19014,19039,19109,19127,19142,19253,19271,19277,19302,19346,19382,19405,19445,19493,19517,19549,19558,19607,19618,19637,19645,19669,19670,19711,19762,19815,19847,19878,19958,19967,19981,19982,19999,20002,20022,20077,20162,20166,20215,20245,20262,20303]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma exact_rest : allSegments.rem = rest := by decide +kernel
lemma rest_length : rest.length = 594 := by decide +kernel
theorem screened (n : ℕ) (h : 0<n) (h' : n ≤ 20366) :
    Squarefree n → Module.finrank ℤ (curve n).Point = 3 → n ∈ rest ∨ n ∈ entries := by
  rw [← exact_rest]
  exact allSegments.valid n h (by omega)
theorem reduction (remaining : ∀ n ∈ rest, Module.finrank ℤ (curve n).Point ≠ 3) :
    ∀ n : ℕ, 0<n → n ≤ 20366 →
      (n ∈ entries ↔ Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3) := by
  intro n hn hb
  exact ⟨forward n,fun h => (screened n hn hb h.1 h.2).resolve_left (fun h' => remaining n h' h.2)⟩
end A062693Local

namespace A062693Local.Extra
open OMA.S_oeis_a062693
lemma castSquare {q : ℕ} [Fact q.Prime] {A B H : ℤ}
    (h : A * B = H ^ 2) (ha : (A : ZMod q) ≠ 0)
    (hm : IsSquare (-1 : ZMod q))
    (ht : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ A → (p:ℤ) ∣ B → IsSquare (p : ZMod q)) :
    IsSquare (A : ZMod q) := by
  have ha' : A ≠ 0 := by intro h0; simp [h0] at ha
  have hs : IsSquare ((A:ℚ)*B) := by
    rw [← Int.cast_mul,h, Int.cast_pow]
    exact IsSquare.sq _
  obtain ⟨s, _, hsA, hsB, hAs⟩ := intGcdSquare ha' hs
  have hs' : (s : ZMod q) ≠ 0 := by
    intro h0
    apply ha
    obtain ⟨x, eq⟩ := hsA
    simp [eq, h0]
  have main (n : ℕ) : (n:ℤ) ∣ s → IsSquare (n : ZMod q) := by
    induction n using Nat.recOnMul with
    | zero => intro; simp
    | one => intro; simp
    | prime p hp => exact fun hps ↦ ht p hp (hps.trans hsA) (hps.trans hsB)
    | mul a b ia ib =>
      intro hd
      rw [Nat.cast_mul] at hd ⊢
      exact (ia ((dvd_mul_right _ _).trans hd)).mul (ib ((dvd_mul_left _ _).trans hd))
  have hsq := main s.natAbs (by rw [Int.natCast_natAbs]; exact abs_dvd_self s)
  rw [← Int.cast_natCast, Int.natCast_natAbs] at hsq
  have hsq' : IsSquare (s : ZMod q) := by
    rcases le_total 0 s with h₁|h₁
    · rwa [abs_of_nonneg h₁] at hsq
    rw [abs_of_nonpos h₁, Int.cast_neg] at hsq
    simpa using hm.mul hsq
  unfold SC at hAs
  rw [← Int.cast_mul, Rat.isSquare_intCast_iff] at hAs
  have ht' : IsSquare ((A:ZMod q)*s) := by
    rw [← Int.cast_mul]
    exact hAs.map (Int.castRingHom (ZMod q))
  simpa [mul_div_cancel_right₀ _ hs'] using ht'.div hsq'
def PrimitiveZ (U Y Z T : ℤ) := ∀ p : ℕ, p.Prime →
    ¬ ((U:ZMod p) = 0 ∧ (Y:ZMod p) = 0 ∧ (Z:ZMod p) = 0 ∧ (T:ZMod p) = 0)
/-- Remove one obstructed square class from the explicit upper bound. -/
lemma upperOmit {n : ℕ} (hn : 0<n) {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (eq : n=ps.prod) (checkEight : Bool) (a₀ b₀ : ℕ) (ht : (a₀,b₀)≠(1,1))
    (bad : ¬ Sol n a₀ b₀) :
    2^Module.finrank ℤ (curve n).Point ≤
      ((filtered n ps checkEight).erase (a₀,b₀)).length := by
  rw [← order_residue hn]
  choose P a b he using residue_rep hn
  let S := ((filtered n ps checkEight).erase (a₀,b₀)).toFinset
  have mem (w : Residue n) : (a w,b w) ∈ S := by
    obtain ⟨_,_,_,ha,hb,ho,_,_,h⟩ := he w
    have heq : (a w,b w) ≠ (a₀,b₀) := by
      intro ha'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha'
      exact h.elim (fun h' ↦ ht (Prod.ext h'.1 h'.2)) bad
    apply List.mem_toFinset.mpr
    exact (List.mem_erase_of_ne heq).mpr (filter_mem hp eq checkEight ha hb ho h)
  let f : Residue n → S := fun w ↦ ⟨(a w,b w),mem w⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h' : (a x,b x) = (a y,b y) := congrArg Subtype.val h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h'
    obtain ⟨ex,ax,bx,_,_,_,hx,hx',_⟩ := he x
    obtain ⟨ey,_,_,_,_,_,hy,hy',_⟩ := he y
    rw [← ha] at hy
    rw [← hb] at hy'
    exact ex.symm.trans ((project_match hn ax bx hx hy hx' hy').trans ey)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α:=↥S), Fintype.card_coe] at hle
  exact hle.trans (List.toFinset_card_le _)
end A062693Local.Extra
/- Tangent.lean -/
/-!
A tangent with nonzero reduction at q has square value whenever all primes
in the support of the three coefficients, and also 2 and -1, are squares modulo q.
-/
namespace A062693Local.Extra
private lemma clipSC {X Y Z : ℤ} (hx : X ≠ 0) (hy : Y ≠ 0)
    (hxy : SC X Y) (hxz : SC X Z) :
    ∃ s : ℤ, s ≠ 0 ∧ s ∣ Y ∧ s ∣ Z ∧ SC X s := by
  have hyz : SC Y Z := transSC (by exact_mod_cast hx)
    (by simpa [SC, mul_comm] using hxy) hxz
  obtain ⟨s,h0,h1,h2,h3⟩ := intGcdSquare hy hyz
  exact ⟨s,h0,h1,h2,transSC (by exact_mod_cast hy) hxy h3⟩
private lemma gcdSC {L D₁ D₂ D₃ : ℤ} (hl : L ≠ 0)
    (h₁ : IsSquare (L*D₁)) (h₂ : IsSquare (L*D₂)) (h₃ : IsSquare (L*D₃)) :
    ∃ s : ℤ, s ∣ D₁ ∧ s ∣ D₂ ∧ s ∣ D₃ ∧ IsSquare (L*s) := by
  have c (D : ℤ) (h : IsSquare (L*D)) : SC L D := by
    rwa [SC, ← Int.cast_mul, Rat.isSquare_intCast_iff]
  obtain ⟨s,hs,_,hs1,h⟩ := intGcdSquare hl (c _ h₁)
  obtain ⟨t,ht,hts,ht2,h'⟩ := clipSC hl hs h (c _ h₂)
  obtain ⟨r,_,hrt,hr3,h''⟩ := clipSC hl ht h' (c _ h₃)
  refine ⟨r,hrt.trans (hts.trans hs1),hrt.trans ht2,hr3,?_⟩
  rwa [SC, ← Int.cast_mul, Rat.isSquare_intCast_iff] at h''
private lemma cover {p : ℕ} [Fact p.Prime] (a b c u v w x y z : ZMod p)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (e : a*u^2=b*v^2+c*w^2) (f : a*x^2=b*y^2+c*z^2)
    (h : ¬(u=0 ∧ v=0 ∧ w=0)) (k : ¬(x=0 ∧ y=0 ∧ z=0))
    (hx : u*x=0) (hy : v*y=0) (hz : w*z=0) : False := by
  simp only [mul_eq_zero] at hx hy hz
  have non {i j : ZMod p} (hi : i≠0) (e : i*j^2=0) : j=0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hi)
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact h ⟨hx,hy,hz⟩
  · exact h ⟨hx,hy,non hc (by simpa [hx,hy] using e.symm)⟩
  · exact h ⟨hx,non hb (by simpa [hx,hz] using e.symm),hz⟩
  · exact k ⟨non ha (by simpa [hy,hz] using f),hy,hz⟩
  · exact h ⟨non ha (by simpa [hy,hz] using e),hy,hz⟩
  · exact k ⟨hx,non hb (by simpa [hx,hz] using f.symm),hz⟩
  · exact k ⟨hx,hy,non hc (by simpa [hx,hy] using f.symm)⟩
  · exact k ⟨hx,hy,hz⟩
def Regular (q : ℕ) (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬IsSquare (p : ZMod q) →
    ¬((x : ZMod p)=0 ∧ (y : ZMod p)=0 ∧ (z : ZMod p)=0)
def Supported (q : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬IsSquare (p : ZMod q) → (a:ZMod p)≠0
def lin (a b c u v w x y z : ℤ) := a*u*x+b*v*y+c*w*z
set_option maxHeartbeats 1000000 in
theorem tangentQR {q : ℕ} [Fact q.Prime] (hm : IsSquare (-1 : ZMod q))
    (h₂ : Supported q 2) {a b c u v w x y z : ℤ}
    (ha : Supported q a) (hb : Supported q b) (hc : Supported q c)
    (e : a*u^2=b*v^2+c*w^2) (f : a*x^2=b*y^2+c*z^2)
    (h : Regular q u v w) (k : Regular q x y z)
    (hn : ((lin a b c u v w x y z:ℤ):ZMod q) ≠ 0) :
    IsSquare ((lin a b c u v w x y z:ℤ):ZMod q) := by
  let L := lin a b c u v w x y z
  let D₁ := (b*c)*(2*a*u*x-L)
  let D₂ := (-a*c)*(2*b*v*y-L)
  let D₃ := (-a*b)*(2*c*w*z-L)
  have h₁ : IsSquare (L*D₁) := by
    refine ⟨b*c*(v*z-w*y),?_⟩
    dsimp [D₁,L,lin]
    linear_combination b*c*a*x^2*e + b*c*(b*v^2+c*w^2)*f
  have h₂' : IsSquare (L*D₂) := by
    refine ⟨a*c*(u*z+w*x),?_⟩
    dsimp [D₂,L,lin]
    linear_combination a*c*b*y^2*e + a*c*(a*u^2-c*w^2)*f
  have h₃ : IsSquare (L*D₃) := by
    refine ⟨a*b*(u*y+v*x),?_⟩
    dsimp [D₃,L,lin]
    linear_combination a*b*c*z^2*e + a*b*(a*u^2-b*v^2)*f
  have hl : L ≠ 0 := by intro hL; apply hn; change (L:ZMod q)=0; rw [hL];simp
  obtain ⟨s,h₁s,h₂s,h₃s,t,ht⟩ := gcdSC hl h₁ h₂' h₃
  apply castSquare (B:=s) (H:=t) (by rw [sq];exact ht) hn hm
  intro p hp hL hs
  by_contra he
  let _ : Fact p.Prime := ⟨hp⟩
  have a₀ := ha p hp he
  have b₀ := hb p hp he
  have c₀ := hc p hp he
  have two := h₂ p hp he
  have L₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hL
  have r₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hs.trans h₁s)
  have r₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hs.trans h₂s)
  have r₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hs.trans h₃s)
  change (L : ZMod p)=0 at L₀
  have e₀ := congrArg (fun t:ℤ ↦ (t:ZMod p)) e
  have f₀ := congrArg (fun t:ℤ ↦ (t:ZMod p)) f
  dsimp only [D₁,D₂,D₃] at r₁ r₂ r₃
  push_cast at r₁ r₂ r₃ e₀ f₀ two
  simp only [L₀, sub_zero, mul_eq_zero, neg_eq_zero, two, a₀, b₀, c₀, false_or] at r₁ r₂ r₃
  exact cover _ _ _ _ _ _ _ _ _ a₀ b₀ c₀ e₀ f₀ (h p hp he) (k p hp he)
    (mul_eq_zero.mpr r₁) (mul_eq_zero.mpr r₂) (mul_eq_zero.mpr r₃)
end A062693Local.Extra
/- Lift.lean -/
namespace A062693Local.Extra
def Joint (a b c r t : ℕ) : Prop := 0<t ∧
  ∃ x y z : ℕ, a*x^2=b*y^2+r*t^2 ∧ c*z^2=a*x^2+r*t^2
def PrimN (x y z t : ℕ) := ∀ p : ℕ, p.Prime → ¬ (p∣x ∧ p∣y ∧ p∣z ∧ p∣t)
lemma scale {n a b c r : ℕ} (h : Sol n (b*c) (a*c))
    (he : n=a*b*c*r) (hn : 0<n) (hc : third (b*c) (a*c)=a*b) :
    ∃ x y z t : ℕ, a*x^2=b*y^2+r*t^2 ∧ c*z^2=a*x^2+r*t^2 ∧ PrimN x y z t := by
  classical
  have h' : ∃ t, Joint a b c r t := by
    obtain ⟨T,hT,X,Y,Z,e,f⟩ := h
    rw [hc] at f
    rw [he] at e f hn
    have h0 : 0<a*b*c := Nat.pos_of_ne_zero (fun h₀ ↦ (by rw [h₀, zero_mul] at hn; omega))
    refine ⟨a*b*c*T,Nat.mul_pos h0 hT,b*c*X,a*c*Y,a*b*Z,?_,?_⟩
    · convert congrArg (fun v : ℕ ↦ a*b*c*v) e using 1 <;> ring
    · convert congrArg (fun v : ℕ ↦ a*b*c*v) f using 1 <;> ring
  obtain ⟨ht,x,y,z,e,f⟩ := Nat.find_spec h'
  refine ⟨x,y,z,Nat.find h',e,f,?_⟩
  rintro p hp ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨t,h⟩⟩
  have hp' := hp.one_lt
  have ht' : 0<t := by
    by_contra! h₀
    rw [h,show t=0 by omega,mul_zero] at ht
    omega
  have lt : t < Nat.find h' := by rw [h]; nlinarith
  apply Nat.find_min h' lt
  refine ⟨ht',u,v,w,?_ ,?_⟩
  · rw [h] at e
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p^2)
    convert e using 1 <;> ring
  · rw [h] at f
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p^2)
    convert f using 1 <;> ring
end A062693Local.Extra
/- Trial.lean -/
namespace A062693Local.Extra
structure Triple where
  u : ℕ
  v : ℕ
  w : ℕ
def On (P : Triple) (a b c : ℕ) : Prop :=
    a*P.u^2=b*P.v^2+c*P.w^2 ∧ (P.u.gcd P.v).gcd P.w=1
instance (P : Triple) (a b c : ℕ) : Decidable (On P a b c) := by
  unfold On
  infer_instance
lemma on_reg {q a b c : ℕ} {P : Triple} (h : On P a b c) :
    Regular q P.u P.v P.w := by
  rintro p hp - ⟨x,y,z⟩
  push_cast at x y z
  rw [ZMod.natCast_eq_zero_iff] at x y z
  have hd := Nat.dvd_gcd (Nat.dvd_gcd x y) z
  rw [h.2] at hd
  exact hp.not_dvd_one hd
lemma regulars {q a b c r : ℕ} {x y z t : ℤ}
    (ha : Supported q a) (hb : Supported q b) (hc : Supported q c)
    (e : a*x^2=b*y^2+r*t^2) (f : c*z^2=a*x^2+r*t^2) (h : PrimitiveZ x y z t) :
    Regular q x y t ∧ Regular q z x t ∧ Regular q z y t := by
  refine ⟨?_,?_,?_⟩
  · rintro p hp hq ⟨hx,hy,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have f' := congrArg (fun z : ℤ ↦ (z:ZMod p)) f
    have h₀ := hc p hp hq
    push_cast at f' h₀
    have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (c:ZMod p)*z^2=0 by simpa [hx,ht] using f')).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
  · rintro p hp hq ⟨hz,hx,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have e' := congrArg (fun z : ℤ ↦ (z:ZMod p)) e
    have h₀ := hb p hp hq
    push_cast at e' h₀
    have hy := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (b:ZMod p)*y^2=0 by simpa [hx,ht] using e'.symm)).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
  · rintro p hp hq ⟨hz,hy,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have e' := congrArg (fun z : ℤ ↦ (z:ZMod p)) e
    have h₀ := ha p hp hq
    push_cast at e' h₀
    have hx := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (a:ZMod p)*x^2=0 by simpa [hy,ht] using e')).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
def FiltQR (q x : ℕ) : Prop := q ∣ x ∨ (x%q)^(q/2)%q=1
instance (q x : ℕ) : Decidable (FiltQR q x) := by
  unfold FiltQR
  infer_instance
variable {q : ℕ} [Fact q.Prime]
lemma filtQR_ok (x : ℕ) : FiltQR q x ↔ IsSquare (x:ZMod q) := by
  by_cases h : q∣x
  · have hc := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp [FiltQR,h,hc]
  have hx := cast_nz h
  rw [ZMod.euler_criterion q hx]
  unfold FiltQR
  rw [or_iff_right h,← Nat.pow_mod,← Nat.cast_pow]
  exact ⟨fun h' ↦ by
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_one]; exact h', fun h' ↦ by
    have h'' := congrArg ZMod.val h'
    rw [ZMod.val_natCast,ZMod.val_one] at h''; exact h''⟩
theorem factoredSupport {ps : List ℕ} (h : ∀ p ∈ ps, p.Prime ∧ FiltQR q p) :
    Supported q ps.prod := by
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Int.cast_natCast]
  apply cast_nz
  induction ps with
  | nil => simpa using hp.not_dvd_one
  | cons a ps ih =>
    rw [List.prod_cons]
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · obtain ⟨ha,h'⟩ := h a (by simp)
      rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp hd] at hn
      exact hn ((filtQR_ok a).mp h')
    exact ih (fun t ht ↦ h t (by simp [ht])) hd
theorem supportedMul {q : ℕ} {a b : ℤ} (ha : Supported q a) (hb : Supported q b) :
    Supported q (a*b) := by
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Int.cast_mul]
  exact mul_ne_zero (ha _ hp hn) (hb _ hp hn)
theorem decompose {q a b c r : ℕ} (hn : Supported q ((a*b*c*r:ℕ):ℤ)) :
    Supported q a ∧ Supported q b ∧ Supported q c ∧ Supported q r := by
  have h (p:ℕ) (hp:p.Prime) (h' : ¬IsSquare (p:ZMod q)) :
      ((a:ℤ):ZMod p)≠0 ∧ ((b:ℤ):ZMod p)≠0 ∧ ((c:ℤ):ZMod p)≠0 ∧ ((r:ℤ):ZMod p)≠0 := by
    let _ : Fact p.Prime := ⟨hp⟩
    have ht := hn p hp h'
    simpa only [Int.cast_natCast,Nat.cast_mul,Int.cast_mul,mul_ne_zero_iff,and_assoc] using ht
  exact ⟨fun p hp u ↦ (h p hp u).1, fun p hp u ↦ (h p hp u).2.1,
    fun p hp u ↦ (h p hp u).2.2.1, fun p hp u ↦ (h p hp u).2.2.2⟩
end A062693Local.Extra
namespace A062693Local.Extra
open OMA.S_oeis_a062693
structure Ranks where
  cases : List ℕ
  below : ∀ n ∈ cases, Module.finrank ℤ (curve n).Point < 3
def mergeRanks (x y : Ranks) : Ranks :=
  ⟨x.cases ++ y.cases, fun n hn ↦ (List.mem_append.mp hn).elim (x.below n) (y.below n)⟩
/-- Merge the two increasing sublists, retaining the order in the old list. -/
def joined : List ℕ → List ℕ → List ℕ → Bool
  | [], ys, zs => ys.isEmpty && zs.isEmpty
  | x::xs, [], z::zs => x == z && joined xs [] zs
  | x::xs, y::ys, [] => x == y && joined xs ys []
  | x::xs, y::ys, z::zs =>
      if x==y then joined xs ys (z::zs) else x==z && joined xs (y::ys) zs
  | _::_, [], [] => false
lemma joined_ok {xs ys zs : List ℕ} (h : joined xs ys zs) (n : ℕ) :
    n ∈ xs ↔ n ∈ ys ∨ n ∈ zs := by
  induction xs generalizing ys zs with
  | nil =>
    simp [joined] at h
    simp [h.1,h.2]
  | cons x xs ih =>
    cases ys <;> cases zs <;> simp only [joined,Bool.and_eq_true,beq_iff_eq] at h
    · contradiction
    · obtain ⟨rfl,h⟩ := h
      simp [ih h]
    · obtain ⟨rfl,h⟩ := h
      simp [ih h]
    · split at h
      · rename_i he
        subst x
        simp only [List.mem_cons, ih h, or_assoc]
      · simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨rfl,h⟩ := h
        simp only [List.mem_cons, ih h]
        tauto
end A062693Local.Extra
namespace A062693Local.Extra
def Shape (q a b c r x t : ℕ) : Prop :=
  (q∣a ∧ ¬q∣a/q ∧ ¬q∣b ∧ ¬q∣c ∧ t=1) ∨
  (q∣b ∧ ¬q∣b/q ∧ ¬q∣a ∧ ¬q∣c ∧ t=1) ∨
  (q∣c ∧ ¬q∣c/q ∧ ¬q∣a ∧ ¬q∣b ∧ t=1) ∨
  (q∣r ∧ ¬q∣r/q ∧ ¬q∣a ∧ ¬q∣b ∧ ¬q∣c ∧ x=1)
instance (q a b c r x t : ℕ) : Decidable (Shape q a b c r x t) := by
  unfold Shape
  infer_instance
variable {q : ℕ} [Fact q.Prime]
private lemma extract {a x : ℕ} (ha : q∣a) (hb : ¬q∣a/q) (h : q^2∣a*x^2) : q∣x := by
  have hp : q.Prime := Fact.out
  have hd : q ∣ a/q*x^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [←mul_assoc,Nat.mul_div_cancel' ha,←sq]
    exact h
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left hb)
private lemma vanish {x a : ℕ} (ha : ¬q∣a) (h : (a:ZMod q)*x^2=0) : q∣x :=
  (ZMod.natCast_eq_zero_iff _ _).mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (cast_nz ha)))
omit [Fact q.Prime] in
private lemma dvdsq {x : ℕ} (h : q∣x) (a : ℕ) : q^2∣a*x^2 :=
  dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) a
set_option maxHeartbeats 1000000 in
lemma proportional {a b c r X Y Z T x y z t : ℕ}
    (e : a*X^2=b*Y^2+r*T^2) (f : c*Z^2=a*X^2+r*T^2)
    (prim : PrimN X Y Z T) (h : Shape q a b c r x t)
    (ev : (a:ZMod q)*x^2=b*y^2+r*t^2) (fv : (c:ZMod q)*z^2=a*x^2+r*t^2) :
    ∃ s : ZMod q, s≠0 ∧
      (a:ZMod q)*X^2=a*(s*x)^2 ∧ (b:ZMod q)*Y^2=b*(s*y)^2 ∧
      (c:ZMod q)*Z^2=c*(s*z)^2 ∧ (r:ZMod q)*T^2=r*(s*t)^2 := by
  have hq : q.Prime := Fact.out
  have e' := congrArg (fun z : ℕ ↦ (z : ZMod q)) e
  have f' := congrArg (fun z : ℕ ↦ (z : ZMod q)) f
  push_cast at e' f'
  suffices hs : ∃ s : ZMod q, s≠0 ∧ (a:ZMod q)*X^2=a*(s*x)^2 ∧
      (r:ZMod q)*T^2=r*(s*t)^2 by
    obtain ⟨s,hs,hsx,hst⟩ := hs
    refine ⟨s,hs,hsx,?_,?_,hst⟩
    · linear_combination -e'+hsx-hst+s^2*ev
    · linear_combination f'+hsx+hst-s^2*fv
  rcases h with ⟨ha,h₁,hb,hc,rfl⟩|⟨hb,h₁,ha,hc,rfl⟩|⟨hc,h₁,ha,hb,rfl⟩|
      ⟨hr,h₁,ha,hb,hc,rfl⟩
  · have a₀ := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    refine ⟨T,?_, by simp [a₀],by simp⟩
    intro ht
    have hy : q∣Y := vanish hb (by simpa [ht,a₀] using e'.symm)
    have hz : q∣Z := vanish hc (by simpa [ht,a₀] using f')
    have ht' := (ZMod.natCast_eq_zero_iff _ _).mp ht
    have hx : q∣X := extract ha h₁ (by rw [e]; exact dvd_add (dvdsq hy _) (dvdsq ht' _))
    exact prim q hq ⟨hx,hy,hz,ht'⟩
  · have b₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    refine ⟨T,?_,?_,by simp⟩
    · intro ht
      have hx : q∣X := vanish ha (by simpa [ht,b₀] using e')
      have x₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hx
      have hz : q∣Z := vanish hc (by simpa [ht,x₀] using f')
      have ht' := (ZMod.natCast_eq_zero_iff _ _).mp ht
      have hy : q∣Y := extract hb h₁ ((Nat.dvd_add_left (dvdsq ht' r)).mp
        (by rw [← e]; exact dvdsq hx _))
      exact prim q hq ⟨hx,hy,hz,ht'⟩
    · simp only [b₀, zero_mul,zero_add,Nat.cast_one,one_pow,mul_one] at ev e'
      linear_combination e'-(T:ZMod q)^2*ev
  · have c₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hc
    refine ⟨T,?_,?_,by simp⟩
    · intro ht
      have hx : q∣X := vanish ha (by simpa [ht,c₀] using f'.symm)
      have x₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hx
      have hy : q∣Y := vanish hb (by simpa [ht,x₀] using e'.symm)
      have ht' := (ZMod.natCast_eq_zero_iff _ _).mp ht
      have hz : q∣Z := extract hc h₁ (by rw [f]; exact dvd_add (dvdsq hx _) (dvdsq ht' _))
      exact prim q hq ⟨hx,hy,hz,ht'⟩
    · simp only [c₀,zero_mul,Nat.cast_one,one_pow,mul_one] at fv f'
      linear_combination -f'+(T:ZMod q)^2*fv
  · have r₀ := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    refine ⟨X,?_,by simp,by simp [r₀]⟩
    intro hx
    have hy : q∣Y := vanish hb (by simpa [hx,r₀] using e'.symm)
    have hz : q∣Z := vanish hc (by simpa [hx,r₀] using f')
    have hx' := (ZMod.natCast_eq_zero_iff _ _).mp hx
    have ht : q∣T := extract hr h₁ ((Nat.dvd_add_right (dvdsq hy b)).mp
      (by rw [← e]; exact dvdsq hx' _))
    exact prim q hq ⟨hx',hy,hz,ht⟩
private lemma sign (a X : ℕ) (u : ZMod q)
    (h : (a:ZMod q)*X^2=a*u^2) :
    ∃ x:ℤ, x^2=(X:ℤ)^2 ∧ (a:ZMod q)*x=a*u := by
  by_cases ha : (a:ZMod q)=0
  · exact ⟨X,rfl,by simp [ha]⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (mul_left_cancel₀ ha h) with h'|h'
  · exact ⟨X,rfl,by simp [h']⟩
  · exact ⟨-(X:ℤ),neg_sq _, by simp [h']⟩
set_option maxHeartbeats 1000000 in
theorem align {a b c r x y z t n : ℕ} (h : Sol n (b*c) (a*c))
    (he : n=a*b*c*r) (hn : 0<n) (hc : third (b*c) (a*c)=a*b)
    (hshape : Shape q a b c r x t)
    (ev : (a:ZMod q)*x^2=b*y^2+r*t^2) (fv : (c:ZMod q)*z^2=a*x^2+r*t^2) :
    ∃ (X Y Z T : ℤ) (s : ZMod q), a*X^2=b*Y^2+r*T^2 ∧ c*Z^2=a*X^2+r*T^2 ∧
      PrimitiveZ X Y Z T ∧ s≠0 ∧
      (a:ZMod q)*X=a*(s*x) ∧ (b:ZMod q)*Y=b*(s*y) ∧
      (c:ZMod q)*Z=c*(s*z) ∧ (r:ZMod q)*T=r*(s*t) := by
  obtain ⟨U,V,W,D,e,f,prim⟩ := scale h he hn hc
  obtain ⟨s,hs,hx,hy,hz,ht⟩ := proportional e f prim hshape ev fv
  obtain ⟨X,eX,vX⟩ := sign _ _ _ hx
  obtain ⟨Y,eY,vY⟩ := sign _ _ _ hy
  obtain ⟨Z,eZ,vZ⟩ := sign _ _ _ hz
  obtain ⟨T,eT,vT⟩ := sign _ _ _ ht
  refine ⟨X,Y,Z,T,s,?_,?_,?_,hs,vX,vY,vZ,vT⟩
  · rw [eX,eY,eT]; exact_mod_cast e
  · rw [eX,eZ,eT]; exact_mod_cast f
  intro p hp h₀
  let _ : Fact p.Prime := ⟨hp⟩
  have back (x : ℕ) (v : ℤ) (h₁ : v^2=(x:ℤ)^2) (h₂ : (v : ZMod p)=0) : p∣x := by
    have h₃ := congrArg (fun t : ℤ ↦ (t:ZMod p)) h₁
    push_cast at h₃
    rw [h₂,zero_pow (by decide : 2≠0)] at h₃
    exact (ZMod.natCast_eq_zero_iff _ _).mp (sq_eq_zero_iff.mp h₃.symm)
  exact prim p hp ⟨back U _ eX h₀.1,back V _ eY h₀.2.1,back W _ eZ h₀.2.2.1,
    back D _ eT h₀.2.2.2⟩
end A062693Local.Extra
/- Many.lean -/
namespace A062693Local.Extra
open OMA.S_oeis_a062693
structure Mark where
  q : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
  left : Triple
  right : Triple
  omitX : Bool
namespace Mark
def l (d : Mark) : ℕ :=
    d.a*d.left.u*d.x + d.b*d.left.v*d.y + d.r*d.left.w*d.t
def m (d : Mark) : ℕ := if d.omitX then
    d.c*d.right.u*d.z + d.b*d.right.v*d.y + (2*d.r)*d.right.w*d.t
  else d.c*d.right.u*d.z + d.a*d.right.v*d.x + d.r*d.right.w*d.t
def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun j ↦ decide (j < 2 ∨ ¬j∣p))
lemma smallPrime_ok {p : ℕ} (h : smallPrime p) : p.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,fun m hm hm' ↦ (h.2 m (by omega)).resolve_left (by omega)⟩
def key (d : Mark) := (d.b*d.c,d.a*d.c)
def Valid (d : Mark) (n : ℕ) (ps : List ℕ) : Prop :=
  (∀ p ∈ ps, FiltQR d.q p) ∧ n=d.a*d.b*d.c*d.r ∧
  third (d.b*d.c) (d.a*d.c)=d.a*d.b ∧
  smallPrime d.q ∧ FiltQR d.q (d.q-1) ∧ FiltQR d.q 2 ∧
  Shape d.q d.a d.b d.c d.r d.x d.t ∧
  (d.a*d.x^2)%d.q=(d.b*d.y^2+d.r*d.t^2)%d.q ∧
  (d.c*d.z^2)%d.q=(d.a*d.x^2+d.r*d.t^2)%d.q ∧
  On d.left d.a d.b d.r ∧
  (if d.omitX then On d.right d.c d.b (2*d.r) else On d.right d.c d.a d.r) ∧
  ¬ FiltQR d.q (d.l*d.m) ∧ d.key≠(1,1)
instance (d : Mark) (n : ℕ) (ps : List ℕ) : Decidable (d.Valid n ps) := by
  unfold Valid
  infer_instance
private lemma applyT {q a b c : ℕ} [Fact q.Prime] (hm : IsSquare (-1 : ZMod q))
    (h₂ : Supported q 2) {P : Triple} {x y z : ℤ}
    (ha : Supported q a) (hb : Supported q b) (hc : Supported q c)
    (hP : On P a b c) (e : a*x^2=b*y^2+c*z^2) (h : Regular q x y z)
    (L : ZMod q) (he : (a:ZMod q)*P.u*x + (b:ZMod q)*P.v*y + c*P.w*(z:ZMod q) = L) :
    IsSquare L := by
  by_cases hl : L=0
  · simp [hl]
  have hh : ((lin a b c P.u P.v P.w x y z : ℤ):ZMod q) = L := by
    simp only [lin,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact he
  rw [← hh]
  apply tangentQR hm h₂ ha hb hc _ e (on_reg hP) h
  · rwa [hh]
  · exact_mod_cast hP.1
set_option maxHeartbeats 1500000 in
theorem blocked (d : Mark) {n : ℕ} {ps : List ℕ} (hn : 0<n)
    (hnp : n=ps.prod) (hp : ∀ p ∈ ps, p.Prime) (h : d.Valid n ps) :
    d.key≠(1,1) ∧ ¬ Sol n d.key.1 d.key.2 := by
  obtain ⟨hps',he,hc,hq,hm,h₂,ha,hy,hz,hP,hQ,hno,hneq⟩ := h
  have hq := smallPrime_ok hq
  have hps : ∀ p ∈ ps, p.Prime ∧ FiltQR d.q p := fun p hp' ↦ ⟨hp p hp', hps' p hp'⟩
  let _ : Fact d.q.Prime := ⟨hq⟩
  refine ⟨hneq,?_⟩
  show ¬ Sol n (d.b*d.c) (d.a*d.c)
  intro H
  have coe (a b : ℕ) (heq : a%d.q=b%d.q) : (a:ZMod d.q)=b := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,ZMod.val_natCast,heq]
  have hy' := coe _ _ hy
  have hz' := coe _ _ hz
  push_cast at hy' hz'
  obtain ⟨x,y,z,t,s,e,f,hprim,hs,ex,ey,ez,et⟩ := align H he hn hc ha hy' hz'
  have hsup : Supported d.q ((d.a*d.b*d.c*d.r:ℕ):ℤ) := by
    rw [← he,hnp]
    exact factoredSupport hps
  obtain ⟨sa,sb,sc,sr⟩ := decompose hsup
  obtain ⟨reg₁,reg₂,reg₃⟩ := regulars sa sb sc e f hprim
  have hneg : IsSquare (-1 : ZMod d.q) := by
    have h' := (filtQR_ok _).mp hm
    rw [Nat.cast_sub hq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at h'
    exact h'
  have stwo : Supported d.q 2 := by
    intro p hp hp'
    have h' : ¬p ∣ 2 := by
      intro hd
      rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd] at hp'
      exact hp' ((filtQR_ok _).mp h₂)
    let _ : Fact p.Prime := ⟨hp⟩
    exact_mod_cast cast_nz h'
  have s₁ : IsSquare ((d.l:ZMod d.q)*s) := by
    apply applyT hneg stwo sa sb sr hP e reg₁
    unfold l
    push_cast
    linear_combination (d.left.u:ZMod d.q)*ex+d.left.v*ey+d.left.w*et
  have s₂ : IsSquare ((d.m:ZMod d.q)*s) := by
    unfold m
    split
    · rename_i hi
      rw [if_pos hi] at hQ
      have se : Supported d.q ((2*d.r:ℕ):ℤ) := by
        rw [Nat.cast_mul,Nat.cast_ofNat]
        exact supportedMul stwo sr
      have eq : (d.c:ℤ)*z^2=d.b*y^2+((2*d.r:ℕ):ℤ)*t^2 := by
        push_cast
        linear_combination e+f
      apply applyT hneg stwo sc sb se hQ eq reg₃
      push_cast
      linear_combination (d.right.u:ZMod d.q)*ez+d.right.v*ey+(2:ZMod d.q)*d.right.w*et
    · rename_i hi
      rw [if_neg hi] at hQ
      apply applyT hneg stwo sc sa sr hQ f reg₂
      push_cast
      linear_combination (d.right.u:ZMod d.q)*ez+d.right.v*ex+d.right.w*et
  apply hno
  rw [filtQR_ok,Nat.cast_mul]
  have sd := (s₁.mul s₂).div (IsSquare.mul_self (s:ZMod d.q))
  rwa [mul_mul_mul_comm (d.l:ZMod d.q) _ (d.m:ZMod d.q),mul_div_cancel_right₀ _
    (mul_ne_zero hs hs)] at sd
end Mark
end A062693Local.Extra
/- Drop.lean -/
namespace A062693Local.Extra
open OMA.S_oeis_a062693
def withoutKeys (xs keys : List (ℕ × ℕ)) := xs.filter fun k ↦ decide (k ∉ keys)
/-- The same injection as upperOmit, with a list of excluded nontrivial classes. -/
lemma upperWithout {n : ℕ} (hn : 0<n) {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (eq : n=ps.prod) (checkEight : Bool) (keys : List (ℕ × ℕ))
    (bad : ∀ k ∈ keys, k≠(1,1) ∧ ¬ Sol n k.1 k.2) :
    2^Module.finrank ℤ (curve n).Point ≤
      (withoutKeys (filtered n ps checkEight) keys).length := by
  rw [← order_residue hn]
  choose P a b he using residue_rep hn
  let S := (withoutKeys (filtered n ps checkEight) keys).toFinset
  have mem (w : Residue n) : (a w,b w) ∈ S := by
    obtain ⟨_,_,_,ha,hb,ho,_,_,h⟩ := he w
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨filter_mem hp eq checkEight ha hb ho h, decide_eq_true ?_⟩
    intro hh
    have heq := bad _ hh
    exact h.elim (fun h' ↦ heq.1 (Prod.ext h'.1 h'.2)) heq.2
  let f : Residue n → S := fun w ↦ ⟨(a w,b w),mem w⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h' : (a x,b x) = (a y,b y) := congrArg Subtype.val h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h'
    obtain ⟨ex,ax,bx,_,_,_,hx,hx',_⟩ := he x
    obtain ⟨ey,_,_,_,_,_,hy,hy',_⟩ := he y
    rw [← ha] at hy
    rw [← hb] at hy'
    exact ex.symm.trans ((project_match hn ax bx hx hy hx' hy').trans ey)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α:=↥S), Fintype.card_coe] at hle
  exact hle.trans (List.toFinset_card_le _)
structure Row where
  n : ℕ
  ps : List ℕ
  useEight : Bool
  marks : List Mark
def Row.Valid (d : Row) : Prop :=
  0<d.n ∧ d.n=d.ps.prod ∧ (∀ p ∈ d.ps, Mark.smallPrime p) ∧
  (∀ m ∈ d.marks, m.Valid d.n d.ps) ∧
  (withoutKeys (filtered d.n d.ps d.useEight) (d.marks.map Mark.key)).length < 8
instance (d : Row) : Decidable d.Valid := by unfold Row.Valid; infer_instance
theorem Row.sound (d : Row) (h : d.Valid) : Module.finrank ℤ (curve d.n).Point < 3 := by
  obtain ⟨hn,hp,hps,hms,hle⟩ := h
  have hp' : ∀ p ∈ d.ps, p.Prime := fun p h ↦ Mark.smallPrime_ok (hps p h)
  have h := upperWithout hn hp' hp d.useEight (d.marks.map Mark.key) (by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
    exact m.blocked hn hp hp' (hms m hm))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^_ < 2^3 from lt_of_le_of_lt h hle)
end A062693Local.Extra
/- Extra.lean -/
namespace A062693Local.Extra
open OMA.S_oeis_a062693
def blockExtra (ds : List Row) (h : ∀ d ∈ ds, d.Valid) : Ranks :=
  ⟨ds.map Row.n, by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
    exact d.sound (h d hd)⟩
set_option maxRecDepth 8192 in
/- A mark has a mixed radix encoding. The low digit selects a prime of n.
   The next flag selects the second conic. One base-four digit per prime
   assigns it to a,b,c,r. Two digits modulo q give the local parameters.
   Four base-512 digits specify the two pairs of conic coordinates.
   Only Row.Valid is trusted, checked below by kernel reduction. -/
def alloc (i:ℕ) : List ℕ → ℕ → ℕ
 | [],_ => 1
 | p::ps,m => (if m%4=i then p else 1)*alloc i ps (m/4)
def point (a b c m:ℕ) : Triple :=
 let v := m%512
 let w := m/512%512
 ⟨Nat.sqrt ((b*v^2+c*w^2)/a),v,w⟩
def readMark (ps:List ℕ) (w:ℕ) : Mark :=
 let q := ps[w%4]?.getD 1
 let f := w/4%2==1
 let a := alloc 0 ps (w/8)
 let b := alloc 1 ps (w/8)
 let c := alloc 2 ps (w/8)
 let r := alloc 3 ps (w/8)
 let t := w/8/4^ps.length
 let i := t%q
 let j := t/q%q
 let h := t/q/q
 ⟨q,a,b,c,r,if q∣r then 1 else if q∣a then 0 else i,if q∣b then 0 else if q∣c then j else i,
   if q∣c then 0 else j,if q∣r then 0 else 1,point a b r h,
   point c (if f then b else a) (if f then 2*r else r) (h/512^2),f⟩
namespace Packets
def g (n:ℕ) (ws:List ℕ) : Row :=
 let ps := trial (n/2) small
 ⟨n/2,ps,n%2==1,ws.map (readMark ps)⟩
def o (n w:ℕ) := g n [w]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c0 := blockExtra [
  o 410 56516529949,
  o 442 9716264093,
  o 876 366221477284874,
  o 890 266844184581,
  o 1164 1272727619710,
  o 1292 38940612509,
  o 1582 219799049548045,
  o 1598 9716743396,
  o 1802 9717283204,
  o 1886 28935876135181,
  o 1918 634715541789,
  o 2316 2564741354095630,
  o 2410 997850879658369,
  o 2542 86695037854733,
  o 2702 1259678013725,
  o 2810 1356571073390849,
  o 2892 7887005495422,
  o 2924 38941785501,
  o 2938 429310264093] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c1 := blockExtra [
  g 3026 [9716472292,19869645989528,4965210844416,9716329960,5042560085744,9940097410060,19869777566244,5236504712536,114233398498624],
  o 3034 28881460574721,
  o 3165 882630553457258,
  o 3197 19898945202569,
  o 3262 932717082684297,
  o 3358 91557462728201,
  o 3434 9716847460,
  o 3502 9716654436,
  o 3756 13201402337918,
  o 3773 226526564478,
  o 3837 1292330146794090,
  o 3916 1067296361598,
  o 3934 1356606963366409] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c2 := blockExtra [
  o 4010 5470556929693,
  o 4012 38943297437,
  o 4044 15422268940926,
  o 4090 2874020098740609,
  o 4268 1267803743870,
  o 4318 4965077044640,
  o 4490 6831138954269,
  o 4556 19899402951181,
  g 4658 [9716322660,5003848060824,4965078672000,9716479976,5003771171568,9940040700300,9959075205692,20160543005016,99367543591232],
  o 4718 3840737937309,
  o 4908 11496034830317066,
  o 4972 1720554617982,
  o 5002 56530308324] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c3 := blockExtra [
  o 5066 9716264164,
  o 5085 226511055998,
  o 5134 4965190572704,
  o 5196 12884492417744906,
  o 5338 9717138020,
  o 5402 179165060253,
  o 5405 7684243736452714,
  o 5484 14352598904099338,
  o 5614 2762719377403785,
  o 5644 38942437277,
  o 5690 5562301131364865,
  g 5986 [56524712036,87089761250968,28881244115712,56516072424,31361180379376,183282209319181,115686987772436,56737225272,28881234648992],
  o 6010 6205719782972801] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c4 := blockExtra [
  o 6014 161655886297353,
  o 6028 1292349692240910,
  g 6053 [1089721287816090,39758807745657,39759560870425,1067295627194,79478958754873,79556234803801,1089725407115930,42241137801081,119198513576729],
  o 6058 1829134562437,
  o 6286 6870339038365,
  o 6398 3595047584120717,
  o 6410 7059342437797633,
  o 6494 9716509156,
  o 6525 14944778356537450,
  o 6682 2233611153693,
  o 6717 368353241472110,
  o 6924 22879322541452298,
  o 7006 431920085789] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c5 := blockExtra [
  o 7052 115747051358733,
  o 7212 49426717907582,
  o 7230 7842992607870,
  o 7582 4965114814240,
  o 7690 19886231126277,
  o 7786 4965117070848,
  o 7869 27162651419320426,
  o 7966 11033818096541,
  o 8076 31128729924086794,
  o 8090 22134581280669,
  o 8106 5028813500542,
  o 8126 9717912164,
  o 8138 3306734910237,
  o 8366 136083312305929,
  o 8446 56849818852,
  o 8637 38943297437,
  o 8638 6540511944598921] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c6 := blockExtra [
  g 8738 [1143582660267233,19869778835352,4965211881344,2276079440362861,1187902868850417,4965285654408,119169289439632,9773030072,4965436792608],
  o 8762 1951138737145857,
  o 8810 26705527728541,
  o 8878 640018430449289,
  o 8906 91559249176961,
  o 8942 4965039054496,
  o 8974 7059501373130121,
  o 9118 318193569437,
  o 9214 9716218596,
  o 9228 40721273936548366] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c7 := blockExtra [
  g 9266 [877908318591841,29105424964120,28879705237120,431805519721,28881454207496,462126939517200,429300580025,116589135816920,548933903814336],
  o 9290 29195151609117,
  g 9317 [2592197525022618,39836376000121,119199731424281,1330111867980222,2657684843123162,79480779357241,238358540837977,38940895993,39759555839641],
  o 9422 7781706680912649,
  o 9434 136091673841281] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c8 := blockExtra [
  o 9437 15365151249022,
  g 9554 [2654793749861,9773108380,9775545604,2654747188329,1388333568086641,9939718611596,9959151388436,9829961784,4965209513120],
  o 9676 226559134621,
  o 9962 9717730020,
  o 10074 716649441406,
  o 10090 34303824107141,
  o 10138 631037938973,
  o 10269 38942437277,
  o 10282 161651640958721,
  o 10366 179875098141,
  o 10412 1290017430474762,
  o 10414 202214459729188,
  o 10490 38519598816261] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c9 := blockExtra [
  o 10718 1846896625309,
  o 11229 21759127071358,
  o 11244 118772875180670,
  o 11258 6317461432197,
  o 11290 21899263663472001,
  o 11308 4539494263061514,
  o 11326 11266674321282957,
  o 11534 91563048542752,
  o 11822 1136994455191181,
  o 11834 316337951261,
  o 11866 9737961732,
  o 11966 639979386337929,
  g 11973 [733130281512346,233066391753849,462301595274265,747432358812634,231262264362041,1619728630740569,226509115641,231266680059545,773181224663930]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c10 := blockExtra [
  o 11978 219397479400193,
  g 12002 [9717372260,9984143492,9716326376,5275293629552,4965152814600,158889279608976,19889096302652,11200301671004,9716183976],
  o 12010 48688835053853,
  o 12029 1267908876926,
  o 12108 138792710734974,
  o 12172 38944157597,
  o 12206 4965493611424,
  o 12270 22628629159038,
  o 12490 52468420283549,
  o 12638 136098878534025,
  o 12682 9718029284] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c11 := blockExtra [
  g 12710 [118450943929314,226063560318,346778431356514,226063269306,115971767052346,346778397369382,226061700858,231261824264422,116194301485946],
  o 12797 28698609327230,
  o 12890 57836881670277,
  o 12989 20131680577417,
  g 12994 [179881162084,266308311453,184453329284,179166443496,280376539745392,91552920835080,2930186918692496,183998852550588,136098358680737]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c12 := blockExtra [
  o 13022 4965039165344,
  o 13210 60272502288157,
  o 13226 4965420700032,
  o 13514 1846723369629,
  o 13546 9197489974941,
  o 13548 87765439421039118,
  o 13610 64098041097629,
  o 13612 226518044573,
  o 13678 16400123118223625,
  o 13772 13201298011774,
  o 13786 429414613661,
  o 13836 182623895901310,
  g 13906 [9716322660,9851824260,9716775912,5003771171568,4965285358728,19869683582864,19889039561404,50900764793180,9716183976]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c13 := blockExtra [
  o 13978 1987556020741,
  o 14013 1727250857598,
  o 14062 136097840314761,
  o 14090 69497922275205,
  o 14126 34961917298973,
  o 14154 85863787877609050,
  g 14162 [165435866086241,275370238112408,91553326398464,324869977651181,501353278521969,91554671811720,4120535179160848,179862037176,91567241482528],
  o 14186 56518197860,
  o 14314 9716264164,
  o 14412 99136567645453834,
  o 14446 932845187359113,
  o 14462 18332800730695305] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c14 := blockExtra [
  g 14722 [3271377959217889,39729708276504,4965572293248,3346858256682097,4965588765960,99309569038736,9848790200,4965361032864,26101719586954201],
  o 14794 10949284934301,
  o 14810 37682110430373889,
  o 14890 74840948153629,
  o 14906 2233917381405,
  o 14988 210225877596798,
  o 15130 1065224178814,
  o 15165 38945347997] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c15 := blockExtra [
  g 15170 [226071251334,226109127806,233517586901430,462298026772046,226064143610,115522729591938,128152161499514,348359055267586,115969121164466],
  o 15326 161657119557001,
  g 15538 [3616044501040353,19869647338008,4965080152832,3868310933436657,4966024198536,198609061551376,9773031224,4965739831328,197395993729332289],
  o 15564 115836482387153422,
  o 15626 6206170885456897] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c16 := blockExtra [
  o 15674 10098152836,
  o 15742 9717101156,
  o 15806 43774090311581,
  o 15852 236076560646270,
  o 15914 180214730724,
  o 15933 22292904994310766,
  o 15934 2234203690653,
  o 16090 88265254337821,
  o 16154 56848562148,
  o 16206 366935443098650,
  o 16238 4190548094493,
  o 16253 19898947932553,
  o 16298 2655176025373,
  o 16666 13975479897629,
  o 16684 647871759707150,
  o 16714 631153337245,
  o 16733 549644879331438,
  o 16796 155767142014,
  o 16814 48783171765917,
  o 16893 115744388675977,
  o 17068 19901375072269] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c17 := blockExtra [
  o 17210 101564342330653,
  o 17242 1825294172445,
  g 17266 [267915280100,544593307830552,136088585538432,266307872744,558413563480688,544607296280844,326134678763925,545126407654588,161672526992289],
  o 17277 26212743275299950,
  o 17306 9716847460,
  o 17402 1717214097534,
  o 17422 1356731319984137] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c18 := blockExtra [
  g 17477 [38940612509,39913955375225,278079164595737,38940938169,39758646655449,19860690393661,4609842072024670,39758798746365,9087089849215642],
  o 17498 15405926186013,
  o 17548 226512588189,
  o 17630 231265349427857,
  o 17644 21751540599422,
  o 17708 7315265611902,
  o 17757 5019065087614,
  o 17868 304580276156030,
  o 17885 38948328349,
  o 17949 56035081781374,
  o 18010 55727443336691585,
  o 18042 1265332984446,
  o 18046 56628682541469] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c19 := blockExtra [
  o 18154 3339052343965,
  o 18158 28902007313576073,
  o 18429 20441996389769,
  g 18533 [226511056285,231262319838841,924375770382873,226509102521,233516701852633,115520085283901,1763540578972254,1720528936698,115518324670109],
  o 18542 91553271145760,
  o 18814 5701730286109,
  o 18845 61506623093886,
  o 18890 61304735412145153,
  o 18938 9718629988,
  o 19006 99338512982401,
  o 19052 25361825366654] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c20 := blockExtra [
  g 19109 [38944157597,39708010013,38940947385,40689580854233,39759253022777,714996983886425,79478807953661,39836224524669,40607325369],
  o 19194 28206828586110,
  g 19346 [10886833496933,9792401948,10306750724,10885000305769,6083625295487089,9939889108236,9959303055508,9773030968,4965721001376],
  o 19402 136095337018624,
  o 19564 366246726342666] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c21 := blockExtra [
  o 19580 2181751734145099,
  o 19594 317638235748,
  g 19618 [9716771556,44723839111448,4965364584320,9716630504,5120137938032,9940211493900,9959226690748,55157849109336,144139658442560],
  o 19726 67663778360093,
  o 19756 13884094506034190] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c22 := blockExtra [
  g 19762 [56521224164,56985125404,2101807388165,56519575400,30458700404592,28880574600072,808678931704464,56736365112,28882444969632],
  o 19884 380047006397054,
  o 19982 317594181220,
  g 20002 [179212733796,179229035908,179862365416,105141202965360,91554317801608,5585359546633232,185071372034748,372106874040796,179161108648]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c23 := blockExtra [
  g 20148 [2872764678655,1484856870496203,7329849445964235,1467690993796847,1467690951110363,1467713302223067,2872177060859,3087002923693563,10325300797609423],
  g 20162 [11823693683557,9717074716,9871391876,11822788327017,6371666596667505,9940116238476,9959208466580,9848789944,4965512551072],
  o 20366 9717766884,
  o 20474 2140816928397313,
  o 20654 6817698486429] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c24 := blockExtra [
  o 20733 721055884926,
  o 20734 74182443814685,
  o 20810 150990724093853,
  o 20829 226504067997,
  o 20842 9717580388,
  o 20876 19862889775625,
  o 20890 154777455714309,
  o 21034 22177047526429,
  o 21146 161653528178304,
  o 21290 77872021503834753,
  o 21324 427201070315646,
  o 21437 7315208469630,
  o 21454 4965417962784,
  o 21484 115523212949001,
  o 21610 80232978119345537,
  o 21612 447294513601662,
  o 21754 91560672062592] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c25 := blockExtra [
  g 21922 [316436312804,334949582852,317573691240,189428191978480,161647857052680,1781892170732048,648164446092988,345075021704540,316330452904],
  o 21998 9716951524,
  o 22222 86697240315428,
  o 22282 25029573002781,
  o 22474 9720095748,
  o 22476 472769681207934,
  o 22508 38942697885,
  o 22653 88214671153790,
  o 22654 997850693804041,
  o 22714 28880594738688,
  o 22796 226542094237,
  o 22810 89390692699998977,
  o 22906 26451292839581] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c26 := blockExtra [
  o 22924 18654927175400970,
  o 23069 371214259372429,
  o 23070 284625031675213898,
  o 23258 5511721270045,
  o 23645 18164327960821866,
  o 23788 13254271631998,
  o 23834 9717138020,
  o 23852 1071482362494,
  o 23916 551876454421630,
  o 23933 5040850715262,
  g 24005 [16790529333150,38959909501,39254930461,16790387182010,17243203820978650,19860686840381,20170848540253,39092415737,39759101285529],
  o 24190 226077176221,
  o 24204 561027852223102] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c27 := blockExtra [
  o 24362 29692986059421,
  o 24410 207461389257501,
  o 24413 38940612509,
  o 24414 13358314055294,
  o 24634 219408408846977,
  o 24718 9716893028,
  o 24778 30951892068637,
  o 24922 10061161988,
  o 24938 1951384918390529,
  o 25210 217039432857117,
  o 25214 112239769026973,
  o 25258 186919166596,
  o 25277 545392203915374,
  o 25356 620348876635262,
  o 25388 45036659027070,
  o 25421 1387113574709707,
  o 25546 1957327880453,
  o 25644 629774911925886,
  o 25738 4965175776000] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c28 := blockExtra [
  g 25874 [9717521892,39729878411032,4966046493696,9716474472,5314082554608,9939794964236,39749100804668,84831375499864,34948839098432],
  o 25932 646434031820926,
  g 25989 [720908499869,720959528573,718048716217,1484136018328025,1465578735671865,9524937430275161,718053892345,733163765635225,1497010451769721],
  o 26045 38946816413,
  o 26078 139213673503893] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c29 := blockExtra [
  o 26090 234237016075677,
  g 26146 [9716472292,5004132046104,4965421957760,9716921832,5042560085744,9939870722956,20379004555549717,29838398410428,10159814752793505],
  o 26222 121396010547869,
  o 26282 4965857316608,
  o 26286 15336431884414,
  o 26426 91566264016768,
  o 26506 3588302636921601,
  o 26542 11240761973661,
  o 26685 122862801886846,
  o 26718 716826645118,
  o 26732 226566122909,
  o 26782 62873562353651081,
  o 26828 16793594288254] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c30 := blockExtra [
  o 26890 124235266157510273,
  o 27098 10042405892,
  o 27148 26162456510374410,
  o 27274 37215941338909,
  o 27278 6053429066336397,
  o 27290 256386671721373,
  o 27354 646645767899170,
  o 27357 130121007169150,
  o 27372 357592635961925642,
  g 27634 [56529815268,29331378167960,28881478218496,56517805672,32714900370416,3906250143290637,115687650488468,56516894648,28880573651488],
  o 27646 6207066802666505,
  o 27674 631028522653] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c31 := blockExtra [
  g 27813 [22545363294110,39565755005,39861600797,22540721566650,24450310606790618,19860989582397,20171150988893,39092422905,39760313437337],
  o 27946 136085497235584,
  o 28010 267012821484701,
  o 28125 551771100992622,
  o 28186 9716264164,
  o 28204 28240169579850762,
  o 28222 967990227021197,
  o 28238 69896680445862409,
  o 28253 1399652746365277290,
  o 28266 31186315784089694] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c32 := blockExtra [
  g 28325 [1299487510065050,740282733501049,10254519547466265,1267811766714,1349991579878366,2197979737557049,1474130963799641,738852226168573,366211716061341],
  o 28524 388293333967906826,
  o 28618 56520825572,
  o 28702 1536051015462564,
  o 28893 3738098319875182,
  o 28925 293751970602549354] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c33 := blockExtra [
  g 28946 [8609066543747809,231317028029720,28882469927808,4214025247337,4678745166800245,28885529703816,115574730438416,115687538011964,57815566082596],
  o 29134 74403305072752265,
  o 29294 318184183268,
  o 29342 9716743396,
  o 29402 998018926112641] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c34 := blockExtra [
  g 29445 [38943297437,238358554127993,635558037055001,38940654009,40456847306713,20170697612381,39698199289,39760768589465,119819136394525],
  o 29614 38873435549,
  o 29676 849769549257342,
  o 29690 309088398233629,
  o 29726 268419934436,
  o 29786 1356556408099841,
  o 29806 154490620288029,
  o 29866 634802975133,
  o 29918 154459053837341,
  o 29978 45393454462749,
  o 30094 56518884964,
  o 30124 19903194187277,
  o 30142 79797040181262861] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c35 := blockExtra [
  o 30218 4663591947454209,
  o 30252 886369572817022,
  o 30270 136977619247742,
  o 30362 59618652158816,
  o 30410 158902569411046529,
  o 30490 323656358031109,
  o 30653 1268198849662,
  o 30794 291336676996,
  o 30846 1270307958910,
  o 30890 324754057083421,
  o 30958 15673462741533,
  o 31018 50110388584069,
  g 31077 [38942437277,119198831152249,317798419920921,38941509049,40224113750489,14352213544315966,20171151281757,39243640569,39760162217113]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c36 := blockExtra [
  o 31098 366213095518754,
  o 31246 9716654436,
  o 31354 2220684742941,
  o 31404 471677971617374222,
  o 31613 701258290606675562,
  o 31678 3870362141085,
  o 31690 357531882996741,
  o 31756 38947728797,
  g 31858 [29522304043621,9755111708,10686362628,29518188847977,16379621838627697,9940192073228,9959416842772,9848791096,4965815589792],
  o 31869 8899680089214,
  o 31898 56535474532,
  o 32042 3221715029707521,
  o 32090 176921751854720385] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c37 := blockExtra [
  o 32158 179835503649181,
  o 32268 1008463909818494,
  o 32318 1756742126619722,
  o 32332 2529733695102,
  o 32398 161649709182368,
  g 32402 [9718838116,19869761844504,4965441378560,9716332008,5663182869232,9940893330828,31298024011430165,30712691067449,9940286786724],
  o 32474 53267923258013,
  o 32477 16790911815294,
  o 32556 505918581457161738,
  o 32558 180210605540,
  o 32606 1292408628668974,
  o 32878 4965190572704] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c38 := blockExtra [
  g 32882 [56541060324,231092065632408,28887644933376,56516931432,35647960389488,5530897549844237,115686770022420,57286549176,28885199766560],
  o 33086 1836084995997,
  o 33182 4246723501597,
  o 33196 2559918517985802,
  g 33218 [32093746254693,9830281756,9986068228,32093189541865,17039257061348081,9939889182220,9959133003284,9905721272,4965361032864]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c39 := blockExtra [
  o 33290 373493864128773,
  o 33388 38947468189,
  g 33538 [3008589982879969,144622873162648,28886544994560,5624495836777,5787022560228085,28885420180232,1155231143791632,173897167289148,115578252254628],
  o 33610 385214726700701,
  o 33629 197448659306110,
  o 33674 431838271844,
  o 33722 64076175356293,
  o 33838 202165912193565,
  o 33870 172837072465534,
  o 33996 551549887096015370,
  o 34030 226101407645,
  o 34238 38866036708,
  o 34284 560943032919918090] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c40 := blockExtra [
  o 34394 6041427989233793,
  o 34490 418667408137117,
  g 34533 [1067311990685,2180501897796217,7621732438035481,1071465216953,1093969648466905,2182636073920093,1071456643833,2178425040349849,603862742926717],
  o 34602 716944245661,
  o 34622 105085466466615049,
  o 34714 9719798756,
  o 34732 28375277378174] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c41 := blockExtra [
  g 34804 [6883322321407,6868772734891,14046559494449579,3516784837148527,3557916601976635,31596166296793403,6882120150011,7342031336273403,31596139447118767],
  o 34845 5479210582720618,
  o 35006 20041629317917,
  g 35122 [9717372260,59589562853400,4965365842048,9716622312,5275293629552,9941404375180,89379982843300,20781165748824,456846261602368],
  o 35260 906065127038] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c42 := blockExtra [
  o 35290 436046236102277,
  o 35294 109410156990741261,
  o 35326 4965114814240,
  o 35342 56518460132,
  o 35386 63130193243549,
  o 35422 136099913712544,
  o 35436 1220730206062718,
  o 35482 431894456164,
  o 35502 1294460855029274,
  g 35506 [6328146306333,6392577034757,6473540828654701,7291369743265781,57928376287036,57815236233508,352023606602588,174348297360836,808678598044844],
  o 35564 19900318281229,
  o 35774 17170397786251917,
  o 35898 2584797999197278] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c43 := blockExtra [
  o 36012 620108554486111758,
  o 36030 195131466771070,
  o 36060 99486557784748315,
  o 36093 226640904488574,
  o 36142 4965076934176,
  o 36317 227638574405246,
  o 36346 4965403794688,
  o 36573 226514371997,
  o 36588 638875812098474506,
  o 36766 18136181654209037,
  g 36818 [56520390244,56996443164,7362455683589,56845975400,30233080330864,28882338115976,693161822886416,56516034104,28882004306848],
  o 36862 119348502634031629,
  o 36958 9716218596] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c44 := blockExtra [
  o 37054 161659586069792,
  o 37085 368358917196169,
  o 37214 22134102301085,
  o 37258 69451216675613,
  g 37298 [40470932223333,9848867996,10365013124,40459188379625,23904785914622193,9939718759564,9959360208276,9773030456,4965569482272]] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c45 := blockExtra [
  g 37442 [317684256100,165438954910360,161654802389504,316344945128,516507533916144,970212725565708,3845864175159445,650686465170492,640140503541409],
  o 37452 1317855293276286,
  o 37470 107414710862715982,
  o 37502 4966061809696,
  o 37516 877723646870538] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c46 := blockExtra [
  g 37522 [3413008986213089,366744041616152,91565581907200,1179037922199537,91557119910152,1831209629474064,180210589880,91558508407840,18184235008233025],
  o 37610 486781252499997,
  o 37629 137968493203220074,
  o 37646 248347507279133,
  o 37690 244078138250649857,
  o 37694 2762824903990153,
  o 37706 9717730020,
  o 37802 28882253468800,
  o 37982 248950603169565,
  o 38012 155774510718,
  o 38028 691528320965616654,
  o 38078 998086653224201,
  o 38218 344851758212] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c47 := blockExtra [
  o 38254 12874152339485,
  o 38284 38950378909,
  o 38506 74325286629917,
  o 38542 262286761203229,
  o 38554 4664143724032897,
  o 38604 1432657773721214,
  g 38693 [38943297437,39092747901,44997968302110,38941842361,40456847306713,278081433755705,119354126532185,39546681593,39759101871257],
  o 38764 104997679796862,
  o 38890 510582081803037,
  o 38986 640075139516545,
  o 39034 15621398178181,
  o 39098 219432704678656,
  o 39214 273539198626333] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c48 := blockExtra [
  g 39237 [45981019481416602,39836379065465,278077958022681,23951321448809918,47500127570034138,317798259739705,397238276163673,38940897529,39760161918617],
  o 39274 193221879044,
  o 39290 546314857927709,
  o 39338 38869133213,
  o 39340 42557684906495] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c49 := blockExtra [
  g 39525 [7919722545278,8315759751198,4303146701219774,4427843953408478,348359046448893,115520966925981,638955843183485,234420946135837,115529779898557],
  o 39630 237892108301950,
  o 39694 268032819044,
  o 39756 1525170685296254,
  o 39916 38951847325,
  o 39934 56517998564,
  o 39965 1941020018141065,
  o 39998 140252820752217097] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c50 := blockExtra [
  g 40005 [718115229085,720926635645,720842936249,751723835375065,1465567576317497,14657553047226457,718070258425,733183344961689,1488427496163193],
  o 40154 4965252572544,
  g 40325 [38942437277,39093062269,38940621753,40224113750489,79481540205113,397316155867737,38940605689,39760162217113,79711237762937],
  o 40332 1575573491536510,
  o 40490 554535632678429] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def c51 := blockExtra [
  o 40606 2251180639645] (by decide +kernel)
def collected := (mergeRanks (mergeRanks (mergeRanks (mergeRanks (mergeRanks c0 (mergeRanks c1 c2)) (mergeRanks c3 (mergeRanks c4 c5))) (mergeRanks (mergeRanks c6 (mergeRanks c7 c8)) (mergeRanks (mergeRanks c9 c10) (mergeRanks c11 c12)))) (mergeRanks (mergeRanks (mergeRanks c13 (mergeRanks c14 c15)) (mergeRanks c16 (mergeRanks c17 c18))) (mergeRanks (mergeRanks c19 (mergeRanks c20 c21)) (mergeRanks (mergeRanks c22 c23) (mergeRanks c24 c25))))) (mergeRanks (mergeRanks (mergeRanks (mergeRanks c26 (mergeRanks c27 c28)) (mergeRanks c29 (mergeRanks c30 c31))) (mergeRanks (mergeRanks c32 (mergeRanks c33 c34)) (mergeRanks (mergeRanks c35 c36) (mergeRanks c37 c38)))) (mergeRanks (mergeRanks (mergeRanks c39 (mergeRanks c40 c41)) (mergeRanks c42 (mergeRanks c43 c44))) (mergeRanks (mergeRanks c45 (mergeRanks c46 c47)) (mergeRanks (mergeRanks c48 c49) (mergeRanks c50 c51))))))
end Packets
open Packets
def leftOver : List ℕ := [1885,2838,3805,3965,5135,6198,6486,6565,7511,7685,8671,8845,9118,9143,9174,9462,9798,10295,10518,10759,11431,11713,11765,12173,12245,12415,12505,12719,13135,13685,13727,13926,14413,14637,14645,14719,14934,15005,15222,15293,15407,15558,15605,15742,15805,16095,16583,16639,16895,17437,17485,18183,18245,18343,18389,18599,18678,18685,19405,19558,19711,19981,20022,20215,20262]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem splitRest : joined rest collected.cases leftOver := by decide +kernel
theorem reducedAgain (remaining : ∀ n ∈ leftOver, Module.finrank ℤ (curve n).Point ≠ 3) :
    ∀ n : ℕ, 0<n → n ≤ 20366 →
      (n ∈ entries ↔ Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3) := by
  apply reduction
  intro n hn
  rcases (joined_ok splitRest n).mp hn with h|h
  · exact (collected.below n h).ne
  · exact remaining n h
end A062693Local.Extra
/- SquarePart.lean -/
namespace A062693Local.Extra.Multi
open OMA.S_oeis_a062693
lemma forceDvd {p d : ℕ} {k : ℤ} (hp : p.Prime) (hs : ¬p∣d/p)
    (hd : p∣d) (h : IsSquare ((d:ℤ)*k)) : (p:ℤ)∣k := by
  have hP : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  obtain ⟨x,hx⟩ := h.exists_sq
  have hx' : (p:ℤ)∣x := by
    apply hP.dvd_of_dvd_pow
    rw [← hx]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) k
  obtain ⟨u,rfl⟩ := hx'
  have hv : (p:ℤ) ∣ ((d/p:ℕ):ℤ)*k := by
    apply (mul_dvd_mul_iff_left hP.ne_zero).mp
    rw [← mul_assoc,←Nat.cast_mul p (d/p),Nat.mul_div_cancel' hd,hx,mul_pow,sq (p:ℤ)]
    exact dvd_mul_right _ _
  exact (hP.dvd_or_dvd hv).resolve_left (mt Int.natCast_dvd_natCast.mp hs)
lemma cutDvd {p d : ℕ} (hp : p.Prime) (hs : Squarefree d) (hd : p∣d) : ¬p∣d/p := by
  intro h
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
    (by simpa [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left p h)
lemma pass {L V : ℤ} {s : ℕ} (hL : L ≠ 0)
    (h₁ : IsSquare ((s:ℤ)*L)) (h₂ : IsSquare (L*V)) : IsSquare ((s:ℤ)*V) := by
  have h : SC s V := by
    apply transSC (y:=L) (by exact_mod_cast hL)
    · rwa [SC,← Int.cast_natCast,←Int.cast_mul,Rat.isSquare_intCast_iff]
    · rwa [SC,←Int.cast_mul,Rat.isSquare_intCast_iff]
  rw [SC,← Int.cast_natCast, ← Int.cast_mul, Rat.isSquare_intCast_iff] at h
  exact h
def Secant (s : ℕ) (L : ℤ) := IsSquare ((s:ℤ)*L)
structure Shared (s : ℕ) (a b c u v w x y z : ℤ) : Prop where
  sf : Squarefree s
  base : Secant s (lin a b c u v w x y z)
  one : Secant s ((b*c)*(2*a*u*x-lin a b c u v w x y z))
  two : Secant s ((-a*c)*(2*b*v*y-lin a b c u v w x y z))
  three : Secant s ((-a*b)*(2*c*w*z-lin a b c u v w x y z))
set_option maxHeartbeats 700000 in
lemma shared_of {a b c u v w x y z : ℤ}
    (e : a*u^2=b*v^2+c*w^2) (f : a*x^2=b*y^2+c*z^2)
    (hL : 0 < lin a b c u v w x y z) : ∃ s : ℕ, Shared s a b c u v w x y z := by
  let L := lin a b c u v w x y z
  have hpos : 0<L := hL
  obtain ⟨s,k,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0<L.natAbs by omega)
  have hl : L=(k:ℤ)^2*s := by
    rw [← Int.natAbs_of_nonneg hpos.le, ← he]
    push_cast
    rfl
  have h : IsSquare ((s:ℤ)*L) := ⟨(s:ℤ)*k,by rw [hl];ring⟩
  refine ⟨s,hs,h,pass hpos.ne' h ?_,pass hpos.ne' h ?_,pass hpos.ne' h ?_⟩
  · refine ⟨b*c*(v*z-w*y),?_⟩
    dsimp [L,lin]
    linear_combination b*c*a*x^2*e + b*c*(b*v^2+c*w^2)*f
  · refine ⟨a*c*(u*z+w*x),?_⟩
    dsimp [L,lin]
    linear_combination a*c*b*y^2*e + a*c*(a*u^2-c*w^2)*f
  · refine ⟨a*b*(u*y+v*x),?_⟩
    dsimp [L,lin]
    linear_combination a*b*c*z^2*e + a*b*(a*u^2-b*v^2)*f
lemma support_of_prime {s m : ℕ} (hs : Squarefree s) (hm : 0 < m)
    (H : ∀ p : ℕ, p.Prime → p∣s → p∣m) : s∣m := by
  have incl : s.primeFactors ⊆ m.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      H p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hm.ne'⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ incl).trans m.prod_primeFactors_dvd
end A062693Local.Extra.Multi
/- Support.lean -/
namespace A062693Local.Extra.Multi
private lemma cover {p : ℕ} [Fact p.Prime] (a b c u v w x y z : ZMod p)
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (e : a*u^2=b*v^2+c*w^2) (f : a*x^2=b*y^2+c*z^2)
    (h : ¬(u=0 ∧ v=0 ∧ w=0)) (k : ¬(x=0 ∧ y=0 ∧ z=0))
    (hx : u*x=0) (hy : v*y=0) (hz : w*z=0) : False := by
  simp only [mul_eq_zero] at hx hy hz
  have non {i j : ZMod p} (hi : i≠0) (e : i*j^2=0) : j=0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hi)
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact h ⟨hx,hy,hz⟩
  · exact h ⟨hx,hy,non hc (by simpa [hx,hy] using e.symm)⟩
  · exact h ⟨hx,non hb (by simpa [hx,hz] using e.symm),hz⟩
  · exact k ⟨non ha (by simpa [hy,hz] using f),hy,hz⟩
  · exact h ⟨non ha (by simpa [hy,hz] using e),hy,hz⟩
  · exact k ⟨hx,non hb (by simpa [hx,hz] using f.symm),hz⟩
  · exact k ⟨hx,hy,non hc (by simpa [hx,hy] using f.symm)⟩
  · exact k ⟨hx,hy,hz⟩
def GoodPoint (m : ℕ) (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p∣m →
    ¬((x : ZMod p)=0 ∧ (y : ZMod p)=0 ∧ (z : ZMod p)=0)
def GoodCoefficient (m : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p∣m → (a:ZMod p)≠0
lemma onReg {q a b c : ℕ} {P : Triple} (h : On P a b c) :
    GoodPoint q P.u P.v P.w := by
  rintro p hp - ⟨x,y,z⟩
  push_cast at x y z
  rw [ZMod.natCast_eq_zero_iff] at x y z
  have hd := Nat.dvd_gcd (Nat.dvd_gcd x y) z
  rw [h.2] at hd
  exact hp.not_dvd_one hd
lemma regulars {q a b c r : ℕ} {x y z t : ℤ}
    (ha : GoodCoefficient q a) (hb : GoodCoefficient q b) (hc : GoodCoefficient q c)
    (e : a*x^2=b*y^2+r*t^2) (f : c*z^2=a*x^2+r*t^2) (h : PrimitiveZ x y z t) :
    GoodPoint q x y t ∧ GoodPoint q z x t ∧ GoodPoint q z y t := by
  refine ⟨?_,?_,?_⟩
  · rintro p hp hq ⟨hx,hy,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have f' := congrArg (fun z : ℤ ↦ (z:ZMod p)) f
    have h₀ := hc p hp hq
    push_cast at f' h₀
    have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (c:ZMod p)*z^2=0 by simpa [hx,ht] using f')).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
  · rintro p hp hq ⟨hz,hx,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have e' := congrArg (fun z : ℤ ↦ (z:ZMod p)) e
    have h₀ := hb p hp hq
    push_cast at e' h₀
    have hy := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (b:ZMod p)*y^2=0 by simpa [hx,ht] using e'.symm)).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
  · rintro p hp hq ⟨hz,hy,ht⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have e' := congrArg (fun z : ℤ ↦ (z:ZMod p)) e
    have h₀ := ha p hp hq
    push_cast at e' h₀
    have hx := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (a:ZMod p)*x^2=0 by simpa [hy,ht] using e')).resolve_left h₀)
    exact h p hp ⟨hx,hy,hz,ht⟩
lemma goodOfDvd {a m : ℕ} (h : a∣m) : GoodCoefficient m a := by
  intro p hp hn
  rw [Int.cast_natCast]
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp (fun h' ↦ hn (h'.trans h))
set_option maxHeartbeats 700000 in
lemma shared_dvd {m s a b c : ℕ} {x y z : ℤ} {P : Triple} (hm : 0 < m)
    (h₂ : GoodCoefficient m 2)
    (ha : GoodCoefficient m a) (hb : GoodCoefficient m b) (hc : GoodCoefficient m c)
    (he : On P a b c) (f : a*x^2=b*y^2+c*z^2) (k : GoodPoint m x y z)
    (h : Shared s a b c P.u P.v P.w x y z) : s∣m := by
  refine support_of_prime h.sf hm ?_
  intro p hp hs
  by_contra hn
  let _ : Fact p.Prime := ⟨hp⟩
  have common (V : ℤ) (hv : Secant s V) : (V:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (forceDvd hp (cutDvd hp h.sf hs) hs hv)
  have two := h₂ p hp hn
  have a₀ := ha p hp hn
  have b₀ := hb p hp hn
  have c₀ := hc p hp hn
  have hL := common _ h.base
  have r₁ := common _ h.one
  have r₂ := common _ h.two
  have r₃ := common _ h.three
  have e : (a:ℤ)*P.u^2=b*(P.v:ℤ)^2+c*(P.w:ℤ)^2 := by exact_mod_cast he.1
  have e₀ := congrArg (fun t:ℤ ↦ (t:ZMod p)) e
  have f₀ := congrArg (fun t:ℤ ↦ (t:ZMod p)) f
  have hp₁ := onReg he p hp hn
  have hp₂ := k p hp hn
  push_cast at r₁ r₂ r₃ e₀ f₀ hL a₀ b₀ c₀ two hp₁
  simp only [hL,sub_zero,mul_eq_zero,neg_eq_zero,two,a₀,b₀,c₀,false_or] at r₁ r₂ r₃
  exact cover _ _ _ _ _ _ _ _ _ a₀ b₀ c₀ e₀ f₀ hp₁ hp₂
    (mul_eq_zero.mpr r₁) (mul_eq_zero.mpr r₂) (mul_eq_zero.mpr r₃)
end A062693Local.Extra.Multi
/- LocalClass.lean -/
namespace A062693Local.Extra.Multi
/-!
At q compare valuation parity and quadratic residue of the unit part.
The common multiplier of the local projective solution has character chi.
-/
def matchOne (q s : ℕ) (chi : Bool) (dw : ℕ × ℕ) : Bool :=
  let d := dw.1
  let w := dw.2
  if q∣w then true else
  if q∣d then
    if q∣d/q then true else
      decide (q∣s) && (decide (FiltQR q (s/q*(d/q)*w)) == chi)
  else decide (¬ q∣s) && (decide (FiltQR q (s*d*w)) == chi)
variable {q : ℕ} [Fact q.Prime]
private lemma qr_match {s d w : ℕ} {K : ℤ} {m : ZMod q} {chi : Bool}
    (hm : m≠0) (he : (K:ZMod q)=m*w) (hc : (chi=true ↔ IsSquare m))
    (hs : ¬q∣s) (hd : ¬q∣d) (hw : ¬q∣w)
    (h : IsSquare ((s:ℤ)*d*K)) : decide (FiltQR q (s*d*w)) = chi := by
  let u := ((s*d*w:ℕ):ZMod q)
  have hu : u≠0 := by
    dsimp [u]
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (cast_nz hs) (cast_nz hd)) (cast_nz hw)
  have h' : IsSquare (u*m) := by
    have e : IsSquare (((s:ℤ)*d*K:ℤ):ZMod q) := h.map (Int.castRingHom _)
    push_cast at e
    rw [he] at e
    dsimp [u]
    push_cast
    simpa only [mul_comm,mul_left_comm,mul_assoc] using e
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,filtQR_ok,hc]
  change IsSquare u ↔ IsSquare m
  constructor
  · intro ha
    simpa [mul_comm,hu] using h'.div ha
  · intro hb
    simpa [hm] using h'.div hb
lemma match_ok {s : ℕ} {K : ℤ} {m : ZMod q} {chi : Bool}
    (hm : m≠0) (hc : chi=true ↔ IsSquare m) (hs : Squarefree s)
    (dw : ℕ × ℕ) (he : (K:ZMod q)=m*dw.2)
    (h : IsSquare ((s:ℤ)*dw.1*K)) : matchOne q s chi dw := by
  obtain ⟨d,w⟩ := dw
  dsimp only at h he
  have hp : q.Prime := Fact.out
  unfold matchOne
  dsimp only
  by_cases hw : q∣w
  · rw [if_pos hw]
  rw [if_neg hw]
  have hk : ¬(q:ℤ)∣K := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,he]
    exact mul_ne_zero hm (cast_nz hw)
  have hQ : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  by_cases hd : q∣d
  · rw [if_pos hd]
    by_cases hd' : q∣d/q
    · rw [if_pos hd']
    rw [if_neg hd',Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    have hq : q∣s := by
      have h' : IsSquare ((d:ℤ)*(s*K)) := by
        rwa [← mul_assoc,mul_comm (d:ℤ) s]
      have ht := forceDvd hp hd' hd h'
      exact Int.natCast_dvd_natCast.mp ((hQ.dvd_or_dvd ht).resolve_right hk)
    refine ⟨hq,qr_match hm he hc (cutDvd hp hs hq) hd' hw ?_⟩
    obtain ⟨t,ht⟩ := h.exists_sq
    have hdv : (q:ℤ)∣t := hQ.dvd_of_dvd_pow
      (show (q:ℤ)∣t^2 by
        rw [←ht]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq) (d:ℤ)) K)
    obtain ⟨u,hu⟩ := hdv
    rw [hu] at ht
    refine ⟨u,?_⟩
    have eqs : (q:ℤ)*((s/q:ℕ):ℤ) = s := by exact_mod_cast Nat.mul_div_cancel' hq
    have eqd : (q:ℤ)*((d/q:ℕ):ℤ) = d := by exact_mod_cast Nat.mul_div_cancel' hd
    apply mul_left_cancel₀ (pow_ne_zero 2 hQ.ne_zero)
    calc
      _ = ((q:ℤ)*((s/q:ℕ):ℤ))*((q:ℤ)*((d/q:ℕ):ℤ))*K := by ring
      _ = _ := by rw [eqs,eqd,ht];ring
  rw [if_neg hd,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  have hq : ¬q∣s := by
    intro hs'
    rw [mul_assoc] at h
    have ht := forceDvd hp (cutDvd hp hs hs') hs' h
    exact hd (Int.natCast_dvd_natCast.mp ((hQ.dvd_or_dvd ht).resolve_right hk))
  exact ⟨hq,qr_match hm he hc hq hd hw h⟩
end A062693Local.Extra.Multi
/- Observe.lean -/
namespace A062693Local.Extra.Multi
def observe (p a b c x y z : ℕ) : ℕ × ℕ :=
  if ¬p∣x+y+z then (1,x+y+z)
  else if ¬p∣x then (b*c,2*x)
  else if ¬p∣y then (a*c,(p-1)*2*y)
  else (a*b,(p-1)*2*z)
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 700000 in
lemma observed {s a b c : ℕ} {u v w X Y Z : ℤ} {x y z : ℕ}
    {m : ZMod p} {chi : Bool} (hm : m≠0)
    (hc : chi=true ↔ IsSquare m)
    (h : Shared s a b c u v w X Y Z)
    (hx : (a:ZMod p)*u*X=m*x) (hy : (b:ZMod p)*v*Y=m*y) (hz : (c:ZMod p)*w*Z=m*z) :
    matchOne p s chi (observe p a b c x y z) := by
  let L := lin a b c u v w X Y Z
  have hL : (L:ZMod p) = m*((x+y+z:ℕ):ZMod p) := by
    dsimp [L,lin]
    push_cast
    rw [hx,hy,hz]
    ring
  unfold observe
  by_cases h₀ : ¬p∣x+y+z
  · rw [if_pos h₀]
    apply match_ok (K:=L) hm hc h.sf _ hL
    simpa [L,Secant] using h.base
  rw [if_neg h₀] -- prefer the complementary factor, before reduction
  have hzero : (L:ZMod p)=0 := by
    rw [hL,(ZMod.natCast_eq_zero_iff _ _).mpr (not_not.mp h₀),mul_zero]
  have hp : p.Prime := Fact.out
  have hprev : ((p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
  by_cases h₁ : ¬p∣x
  · rw [if_pos h₁]
    apply match_ok (K:=2*(a:ℤ)*u*X-L) hm hc h.sf
    · dsimp only
      push_cast
      rw [hzero]
      linear_combination 2*hx
    · dsimp only
      rw [Nat.cast_mul,mul_assoc]
      exact h.one
  rw [if_neg h₁]
  by_cases h₂ : ¬p∣y
  · rw [if_pos h₂]
    apply match_ok (K:=-(2*(b:ℤ)*v*Y-L)) hm hc h.sf
    · dsimp only
      simp only [Nat.cast_mul,hprev,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
        Int.cast_ofNat,Nat.cast_ofNat,hzero]
      linear_combination -2*hy
    · dsimp only
      rw [Nat.cast_mul,mul_assoc,mul_neg,← neg_mul, ← neg_mul]
      exact h.two
  rw [if_neg h₂]
  apply match_ok (K:=-(2*(c:ℤ)*w*Z-L)) hm hc h.sf
  · dsimp only
    simp only [Nat.cast_mul,hprev,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      Int.cast_ofNat,Nat.cast_ofNat,hzero]
    linear_combination -2*hz
  · dsimp only
    rw [Nat.cast_mul,mul_assoc,mul_neg,← neg_mul, ← neg_mul]
    exact h.three
end A062693Local.Extra.Multi
/- Character.lean -/
namespace A062693Local.Extra.Multi
/-- Coefficients of the two reduced equations and points on the three conics. -/
structure Seed where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  P : Triple
  Q : Triple
  S : Triple
structure Signs where
  x : ℕ
  y : ℕ
  z : ℕ
  t : ℕ
/-- The three weights select a linear form on three local square classes. -/
structure Test where
  p : ℕ
  u : Signs
  i : ℕ
  j : ℕ
  k : ℕ
  want : Bool
def options (p x : ℕ) := [x,p-x]
def choices (e : Test) : List Signs :=
  (options e.p e.u.x).flatMap fun x ↦
    (options e.p e.u.y).flatMap fun y ↦
      (options e.p e.u.z).flatMap fun z ↦
        (options e.p e.u.t).map fun t ↦ ⟨x,y,z,t⟩
def bit (i p s : ℕ) : Bool :=
  let odd := decide (p∣s)
  let cut := if odd then s/p else s
  ((i%2==1) && !decide (FiltQR p cut)) ^^ ((i/2==1) && odd)
def first (f : Seed) (p : ℕ) (u : Signs) := observe p f.a f.b f.r
  (f.a*f.P.u*u.x) (f.b*f.P.v*u.y) (f.r*f.P.w*u.t)
def second (f : Seed) (p : ℕ) (u : Signs) := observe p f.c f.a f.r
  (f.c*f.Q.u*u.z) (f.a*f.Q.v*u.x) (f.r*f.Q.w*u.t)
def thirdObs (f : Seed) (p : ℕ) (u : Signs) := observe p f.c f.b (2*f.r)
  (f.c*f.S.u*u.z) (f.b*f.S.v*u.y) ((2*f.r)*f.S.w*u.t)
def allowed (D : List ℕ) (p : ℕ) (chi : Bool) (w : ℕ×ℕ) :=
  D.filter fun s ↦ matchOne p s chi w
def forced (L : List ℕ) (p i : ℕ) : Bool := L.any (bit i p)
def fixed (L : List ℕ) (p i : ℕ) : Bool :=
  L.all fun s ↦ bit i p s == forced L p i
def checkParity (e : Test) (A B C : List ℕ) : Bool :=
  A.isEmpty || B.isEmpty || C.isEmpty ||
    (fixed A e.p e.i && fixed B e.p e.j && fixed C e.p e.k &&
      ((forced A e.p e.i ^^ forced B e.p e.j ^^ forced C e.p e.k) == e.want))
def verified (D : List ℕ) (f : Seed) (e : Test) : Bool :=
  (choices e).all fun u ↦ [true,false].all fun chi ↦
    checkParity e (allowed D e.p chi (first f e.p u))
      (allowed D e.p chi (second f e.p u)) (allowed D e.p chi (thirdObs f e.p u))
def foldBit (f : Test → Bool) : List Test → Bool
  | [] => false
  | e::es => f e ^^ foldBit f es
def fid (e : Test) (s u v : ℕ) : Bool :=
    bit e.i e.p s ^^ bit e.j e.p u ^^ bit e.k e.p v
lemma foldBit_three (ls : List Test) (a b c f : Test → Bool)
    (h : ∀ e ∈ ls, f e = (a e ^^ b e ^^ c e)) :
    foldBit f ls = (foldBit a ls ^^ foldBit b ls ^^ foldBit c ls) := by
  induction ls with
  | nil => rfl
  | cons e es ih =>
    simp only [foldBit,h e (by simp),ih (fun d hd ↦ h d (by simp [hd]))]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
lemma checkParity_ok {e : Test} {A B C : List ℕ} {s u v : ℕ}
    (h : checkParity e A B C) (hs : s∈A) (hu : u∈B) (hv : v∈C) :
    e.want = fid e s u v := by
  have ne {L : List ℕ} {x : ℕ} (h : x ∈ L) : L.isEmpty=false :=
    by cases L <;> simp_all
  simp only [checkParity,ne hs,ne hu,ne hv,Bool.false_or,Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  unfold fixed at a b c
  simp only [List.all_eq_true,beq_iff_eq] at a b c
  rw [fid,a s hs,b u hu,c v hv]
  exact d.symm
def voteCheck (D : List ℕ) (ls : List Test) : Prop :=
  foldBit Test.want ls = true ∧
  (∀ s∈D, foldBit (fun e ↦ bit e.i e.p s) ls = false) ∧
  (∀ s∈D, foldBit (fun e ↦ bit e.j e.p s) ls = false) ∧
  (∀ s∈D, foldBit (fun e ↦ bit e.k e.p s) ls = false)
instance (D : List ℕ) (ls : List Test) : Decidable (voteCheck D ls) := by
  unfold voteCheck
  infer_instance
lemma vote_no {ls : List Test} {D : List ℕ} {s u v : ℕ} (h : voteCheck D ls)
    (hs : s∈D) (hu : u∈D) (hv : v∈D) (h' : ∀ e∈ls, e.want=fid e s u v) : False := by
  have h₀ := foldBit_three ls (fun e ↦ bit e.i e.p s) (fun e ↦ bit e.j e.p u)
    (fun e ↦ bit e.k e.p v) Test.want h'
  rw [h.1,h.2.1 s hs,h.2.2.1 u hu,h.2.2.2 v hv] at h₀
  contradiction
end A062693Local.Extra.Multi
/- Ballot.lean -/
namespace A062693Local.Extra.Multi
structure Witness (f : Seed) (X Y Z T s u v : ℕ) : Prop where
  prim : PrimN X Y Z T
  one : f.a*X^2=f.b*Y^2+f.r*T^2
  two : f.c*Z^2=f.a*X^2+f.r*T^2
  c₁ : Shared s f.a f.b f.r f.P.u f.P.v f.P.w X Y T
  c₂ : Shared u f.c f.a f.r f.Q.u f.Q.v f.Q.w Z X T
  c₃ : Shared v f.c f.b (2*f.r:ℕ) f.S.u f.S.v f.S.w Z Y T
def Test.Valid (e : Test) (f : Seed) (D : List ℕ) : Prop :=
  Mark.smallPrime e.p ∧ Shape e.p f.a f.b f.c f.r e.u.x e.u.t ∧
  (f.a*e.u.x^2)%e.p=(f.b*e.u.y^2+f.r*e.u.t^2)%e.p ∧
  (f.c*e.u.z^2)%e.p=(f.a*e.u.x^2+f.r*e.u.t^2)%e.p ∧
  e.u.x ≤ e.p ∧ e.u.y ≤ e.p ∧ e.u.z ≤ e.p ∧ e.u.t ≤ e.p ∧ verified D f e
instance (e : Test) (f : Seed) (D : List ℕ) : Decidable (e.Valid f D) := by
  unfold Test.Valid
  infer_instance
private lemma opt {p : ℕ} [Fact p.Prime] {a X x : ℕ} {m : ZMod p}
    (hx : x≤p) (h : (a:ZMod p)*X^2=a*(m*x)^2) :
    ∃ u ∈ options p x, (a:ZMod p)*X=m*(a*u) := by
  by_cases ha : (a:ZMod p)=0
  · exact ⟨x,by simp [options],by simp [ha]⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (mul_left_cancel₀ ha h) with h'|h'
  · exact ⟨x,by simp [options],by rw [h'];ring⟩
  · refine ⟨p-x,by simp [options],?_⟩
    rw [Nat.cast_sub hx,ZMod.natCast_self,h']
    ring
set_option maxHeartbeats 1500000 in
lemma Test.castVote {f : Seed} {e : Test} {D : List ℕ} {X Y Z T s u v : ℕ}
    (h : e.Valid f D) (hs : s∈D) (hu : u∈D) (hv : v∈D) (h' : Witness f X Y Z T s u v) :
    e.want = fid e s u v := by
  classical
  obtain ⟨hp,hsh,he,hf,hx,hy,hz,ht,hvfy⟩ := h
  let _ : Fact e.p.Prime := ⟨Mark.smallPrime_ok hp⟩
  have coe (a b : ℕ) (hab : a%e.p=b%e.p) : (a:ZMod e.p)=b := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,ZMod.val_natCast,hab]
  have ev := coe _ _ he
  have fv := coe _ _ hf
  push_cast at ev fv
  obtain ⟨m,hm,ax,by',cz,rt⟩ := proportional h'.one h'.two h'.prim hsh ev fv
  obtain ⟨x,h₁,x₀⟩ := opt hx ax
  obtain ⟨y,h₂,y₀⟩ := opt hy by'
  obtain ⟨z,h₃,z₀⟩ := opt hz cz
  obtain ⟨t,h₄,t₀⟩ := opt ht rt
  let χ := decide (IsSquare m)
  have hχ : χ=true ↔ IsSquare m := by simp [χ]
  let r : Signs := ⟨x,y,z,t⟩
  have hr : r ∈ choices e := List.mem_flatMap.mpr ⟨x,h₁,List.mem_flatMap.mpr
    ⟨y,h₂,List.mem_flatMap.mpr ⟨z,h₃,List.mem_map.mpr ⟨t,h₄,rfl⟩⟩⟩⟩
  simp only [verified,List.all_eq_true] at hvfy
  apply checkParity_ok (hvfy r hr χ (by cases χ <;> simp))
  · refine List.mem_filter.mpr ⟨hs,?_⟩
    unfold first
    apply observed hm hχ h'.c₁
    · dsimp only [r]; push_cast; linear_combination (f.P.u:ZMod e.p)*x₀
    · dsimp only [r]; push_cast; linear_combination (f.P.v:ZMod e.p)*y₀
    · dsimp only [r]; push_cast; linear_combination (f.P.w:ZMod e.p)*t₀
  · refine List.mem_filter.mpr ⟨hu,?_⟩
    unfold second
    apply observed hm hχ h'.c₂
    · dsimp only [r]; push_cast; linear_combination (f.Q.u:ZMod e.p)*z₀
    · dsimp only [r]; push_cast; linear_combination (f.Q.v:ZMod e.p)*x₀
    · dsimp only [r]; push_cast; linear_combination (f.Q.w:ZMod e.p)*t₀
  · refine List.mem_filter.mpr ⟨hv,?_⟩
    unfold thirdObs
    apply observed hm hχ h'.c₃
    · dsimp only [r]; push_cast; linear_combination (f.S.u:ZMod e.p)*z₀
    · dsimp only [r]; push_cast; linear_combination (f.S.v:ZMod e.p)*y₀
    · dsimp only [r]; push_cast; linear_combination 2*(f.S.w:ZMod e.p)*t₀
end A062693Local.Extra.Multi
/- Joint.lean -/
namespace A062693Local.Extra.Multi
def candidates (ps : List ℕ) := (divisors (2::ps)).eraseDups
def Seed.key (f : Seed) := (f.b*f.c,f.a*f.c)
def Seed.Valid (f : Seed) (n : ℕ) : Prop :=
    f.key≠(1,1) ∧ n=f.a*f.b*f.c*f.r ∧ third (f.b*f.c) (f.a*f.c)=f.a*f.b ∧
    0<f.a ∧ 0<f.b ∧ 0<f.c ∧ 0<f.r ∧ 0<f.P.u ∧ 0<f.Q.u ∧ 0<f.S.u ∧
    On f.P f.a f.b f.r ∧ On f.Q f.c f.a f.r ∧ On f.S f.c f.b (2*f.r)
instance (f : Seed) (n : ℕ) : Decidable (f.Valid n) := by unfold Seed.Valid; infer_instance
private lemma single {a b c X Y T n : ℕ} {ps : List ℕ} {P : Triple}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hnp : n=ps.prod) (hn : 0<n)
    (h₂ : GoodCoefficient (2*n) 2)
    (ha : GoodCoefficient (2*n) a) (hb : GoodCoefficient (2*n) b)
    (hc : GoodCoefficient (2*n) c) (ha' : 0<a) (hX : 0<X) (hu : 0<P.u)
    (hP : On P a b c) (e : a*(X:ℤ)^2=b*(Y:ℤ)^2+c*(T:ℤ)^2)
    (h : GoodPoint (2*n) X Y T) :
    ∃ s ∈ candidates ps, Shared s a b c P.u P.v P.w X Y T := by
  have hL : 0 < lin a b c P.u P.v P.w X Y T := by
    unfold lin
    positivity
  obtain ⟨s,hs⟩ := shared_of (by exact_mod_cast hP.1) e hL
  have hd := shared_dvd (by positivity : 0<2*n) h₂ ha hb hc hP e h hs
  have hps : ∀ p ∈ 2::ps, Nat.Prime p := by
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.prime_two
    · exact hp p h
  refine ⟨s,?_,hs⟩
  rw [candidates,List.mem_eraseDups]
  apply div_mem hps
  rwa [List.prod_cons,← hnp]
set_option maxHeartbeats 1600000 in
theorem witness {n : ℕ} {ps : List ℕ} {f : Seed}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hnp : n=ps.prod) (hn : 0<n)
    (h : f.Valid n) (sol : Sol n f.key.1 f.key.2) :
    ∃ (X Y Z T : ℕ), ∃ s ∈ candidates ps, ∃ u ∈ candidates ps, ∃ v ∈ candidates ps,
      Witness f X Y Z T s u v := by
  obtain ⟨_,he,hc,a,b,c,r,u₁,u₂,u₃,p₁,p₂,p₃⟩ := h
  obtain ⟨X,Y,Z,T,e,g,h₀⟩ := scale sol he hn hc
  have dx : 0<X := by
    by_contra! hx
    have hX : X=0 := by omega
    rw [hX,zero_pow (by decide : 2 ≠ 0),mul_zero] at e g
    have hY : Y=0 := by
      by_contra hy
      have : 0<f.b*Y^2 := by positivity
      omega
    have hT : T=0 := by
      by_contra ht
      have : 0<f.r*T^2 := by positivity
      omega
    have hZ : Z=0 := by
      by_contra hz
      have : 0<f.c*Z^2 := by positivity
      simp [hT] at g
      omega
    exact h₀ 2 Nat.prime_two (by simp [hX,hY,hZ,hT])
  have dz : 0<Z := by
    by_contra! hz
    have : 0<f.a*X^2 := by positivity
    rw [show Z=0 by omega,zero_pow (by decide : 2≠0),mul_zero] at g
    omega
  have two : GoodCoefficient (2*n) 2 := by
    exact_mod_cast goodOfDvd (dvd_mul_right 2 n)
  have sa : GoodCoefficient (2*n) f.a :=
    goodOfDvd (by rw [he]; exact ⟨2*f.b*f.c*f.r,by ring⟩)
  have sb : GoodCoefficient (2*n) f.b :=
    goodOfDvd (by rw [he]; exact ⟨2*f.a*f.c*f.r,by ring⟩)
  have sc : GoodCoefficient (2*n) f.c :=
    goodOfDvd (by rw [he]; exact ⟨2*f.a*f.b*f.r,by ring⟩)
  have sr : GoodCoefficient (2*n) f.r :=
    goodOfDvd (by rw [he]; exact ⟨2*f.a*f.b*f.c,by ring⟩)
  have s₂ : GoodCoefficient (2*n) ((2*f.r:ℕ):ℤ) :=
    goodOfDvd (by rw [he]; exact ⟨f.a*f.b*f.c,by ring⟩)
  have E : f.a*(X:ℤ)^2=f.b*(Y:ℤ)^2+f.r*(T:ℤ)^2 := by exact_mod_cast e
  have G : f.c*(Z:ℤ)^2=f.a*(X:ℤ)^2+f.r*(T:ℤ)^2 := by exact_mod_cast g
  have J : f.c*(Z:ℤ)^2=f.b*(Y:ℤ)^2+((2*f.r:ℕ):ℤ)*(T:ℤ)^2 := by
    push_cast
    linear_combination E+G
  have H : PrimitiveZ X Y Z T := by
    intro p hp' h
    simp only [Int.cast_natCast,ZMod.natCast_eq_zero_iff] at h
    exact h₀ p hp' h
  obtain ⟨reg₁,reg₂,reg₃⟩ := regulars sa sb sc E G H
  obtain ⟨s,hs,s₁⟩ := single hp hnp hn two sa sb sr a dx u₁ p₁ E reg₁
  obtain ⟨u,hu,s₂'⟩ := single hp hnp hn two sc sa sr c dz u₂ p₂ G reg₂
  obtain ⟨v,hv,s₃⟩ := single hp hnp hn two sc sb s₂ c dz u₃ p₃ J reg₃
  exact ⟨X,Y,Z,T,s,hs,u,hu,v,hv,h₀,e,g,s₁,s₂',s₃⟩
end A062693Local.Extra.Multi
/- Exclude.lean -/
namespace A062693Local.Extra.Multi
open OMA.S_oeis_a062693
structure Exclusion where
  f : Seed
  tests : List Test
def Exclusion.Valid (e : Exclusion) (n : ℕ) (D : List ℕ) : Prop :=
  e.f.Valid n ∧ (∀ t ∈ e.tests, t.Valid e.f D) ∧ voteCheck D e.tests
instance (e : Exclusion) (n : ℕ) (D : List ℕ) : Decidable (e.Valid n D) := by
  unfold Exclusion.Valid
  infer_instance
lemma Exclusion.rejected (d : Exclusion) {n : ℕ} {ps : List ℕ} (hn : 0<n)
    (hnp : n=ps.prod) (hp : ∀ p ∈ ps, p.Prime) (h : d.Valid n (candidates ps)) :
    d.f.key≠(1,1) ∧ ¬ Sol n d.f.key.1 d.f.key.2 := by
  refine ⟨h.1.1,?_⟩
  intro sol
  obtain ⟨X,Y,Z,T,s,hs,u,hu,v,hv,w⟩ := witness hp hnp hn h.1 sol
  exact vote_no h.2.2 hs hu hv (fun e he ↦ Test.castVote (h.2.1 e he) hs hu hv w)
structure Batch where
  n : ℕ
  ps : List ℕ
  useEight : Bool
  obs : List Exclusion
def Batch.Valid (d : Batch) : Prop :=
  0<d.n ∧ d.n=d.ps.prod ∧ (∀ p ∈ d.ps, Mark.smallPrime p) ∧
  (∀ e ∈ d.obs, e.Valid d.n (candidates d.ps)) ∧
  (withoutKeys (filtered d.n d.ps d.useEight) (d.obs.map fun e ↦ e.f.key)).length < 8
instance (d : Batch) : Decidable d.Valid := by unfold Batch.Valid; infer_instance
theorem Batch.sound (d : Batch) (h : d.Valid) : Module.finrank ℤ (curve d.n).Point < 3 := by
  obtain ⟨hn,hp,hps,hms,hle⟩ := h
  have hp' : ∀ p ∈ d.ps, p.Prime := fun p h ↦ Mark.smallPrime_ok (hps p h)
  have h := upperWithout hn hp' hp d.useEight (d.obs.map fun e ↦ e.f.key) (by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
    exact m.rejected hn hp hp' (hms m hm))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show 2^_ < 2^3 from lt_of_le_of_lt h hle)
end A062693Local.Extra.Multi
/- AllTangent.lean -/
namespace A062693Local.Extra.Multi
open OMA.S_oeis_a062693
def batchRanks (ds : List Batch) (h : ∀ d ∈ ds, d.Valid) : Ranks :=
  ⟨ds.map Batch.n, by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hn
    exact d.sound (h d hd)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch0 : Ranks := batchRanks [
  ⟨1885,[5,13,29],false,[⟨⟨29,1,1,65,⟨3,14,1⟩,⟨23,4,1⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,2,2,0⟩,3,3,0,true⟩,⟨13,⟨1,4,4,0⟩,3,3,0,false⟩]⟩]⟩,
  ⟨2838,[2,3,11,43],false,[⟨⟨1419,2,1,1,⟨1,25,13⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,1,2,3,false⟩,⟨11,⟨0,4,1,1⟩,3,1,2,true⟩,⟨43,⟨0,8,1,1⟩,2,3,1,false⟩]⟩]⟩,
  ⟨3965,[5,13,61],false,[⟨⟨61,1,1,65,⟨3,22,1⟩,⟨63,8,1⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,1,1,0⟩,3,3,0,false⟩,⟨13,⟨1,3,3,0⟩,3,3,0,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch1 : Ranks := batchRanks [
  ⟨5135,[5,13,79],false,[⟨⟨65,1,1,79,⟨4,31,1⟩,⟨12,1,1⟩,⟨1,1,0⟩⟩,[⟨79,⟨1,12,12,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨6486,[2,3,23,47],false,[⟨⟨3,2,1,1081,⟨19,1,1⟩,⟨34,5,1⟩,⟨50,13,1⟩⟩,[⟨23,⟨1,6,7,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨6565,[5,13,101],false,[⟨⟨1,13,5,101,⟨27,5,2⟩,⟨7,12,1⟩,⟨17,7,2⟩⟩,[⟨5,⟨2,1,0,1⟩,3,3,0,false⟩,⟨13,⟨6,0,2,1⟩,3,3,0,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch2 : Ranks := batchRanks [
  ⟨7511,[7,29,37],false,[⟨⟨1,37,29,7,⟨19,3,2⟩,⟨1,1,2⟩,⟨17,15,2⟩⟩,[⟨7,⟨1,2,1,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨7685,[5,29,53],false,[⟨⟨29,1,1,265,⟨7,34,1⟩,⟨27,4,1⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,2,2,0⟩,3,3,0,true⟩,⟨53,⟨1,20,20,0⟩,3,3,0,false⟩]⟩]⟩,
  ⟨8671,[13,23,29],false,[⟨⟨13,1,1,667,⟨22,75,1⟩,⟨28,3,1⟩,⟨1,1,0⟩⟩,[⟨23,⟨1,6,6,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch3 : Ranks := batchRanks [
  ⟨8845,[5,29,61],false,[⟨⟨5,1,1,1769,⟨19,6,1⟩,⟨43,4,1⟩,⟨1,1,0⟩⟩,[⟨29,⟨1,11,11,0⟩,3,3,0,true⟩,⟨61,⟨1,26,26,0⟩,3,3,0,false⟩]⟩]⟩,
  ⟨9174,[2,3,11,139],false,[⟨⟨4587,2,1,1,⟨1,47,13⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,2,3,1,true⟩,⟨11,⟨0,4,1,1⟩,1,2,3,false⟩,⟨139,⟨0,25,1,1⟩,3,1,2,false⟩]⟩]⟩,
  ⟨9462,[2,3,19,83],false,[⟨⟨4731,2,1,1,⟨1,41,37⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,3,1,2,false⟩,⟨19,⟨0,3,1,1⟩,1,2,3,true⟩,⟨83,⟨0,37,1,1⟩,2,3,1,false⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch4 : Ranks := batchRanks [
  ⟨9798,[2,3,23,71],false,[⟨⟨71,69,1,2,⟨1,1,1⟩,⟨11,1,5⟩,⟨2,0,1⟩⟩,[⟨23,⟨1,0,2,1⟩,0,1,1,true⟩]⟩]⟩,
  ⟨10295,[5,29,71],false,[⟨⟨29,1,1,355,⟨14,73,1⟩,⟨52,9,1⟩,⟨1,1,0⟩⟩,[⟨71,⟨1,10,10,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨10759,[7,29,53],false,[⟨⟨29,1,1,371,⟨18,95,1⟩,⟨20,1,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,1,1,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch5 : Ranks := batchRanks [
  ⟨11431,[7,23,71],false,[⟨⟨1,71,1,161,⟨44,5,1⟩,⟨1,1,0⟩,⟨31,3,1⟩⟩,[⟨7,⟨1,1,1,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨11713,[13,17,53],false,[⟨⟨13,1,1,901,⟨13,36,1⟩,⟨37,6,1⟩,⟨1,1,0⟩⟩,[⟨17,⟨1,8,8,0⟩,1,1,0,true⟩]⟩,⟨⟨221,1,1,53,⟨3,44,1⟩,⟨47,2,5⟩,⟨1,1,0⟩⟩,[⟨17,⟨0,7,6,1⟩,1,1,0,true⟩]⟩,⟨⟨689,1,1,17,⟨3,77,4⟩,⟨31,1,4⟩,⟨1,1,0⟩⟩,[⟨17,⟨1,3,3,0⟩,1,1,0,true⟩]⟩,⟨⟨11713,1,1,1,⟨1,108,7⟩,⟨1,0,1⟩,⟨1,1,0⟩⟩,[⟨17,⟨0,4,1,1⟩,1,1,0,true⟩]⟩,⟨⟨13,17,1,53,⟨5,4,1⟩,⟨15,1,2⟩,⟨21,1,2⟩⟩,[⟨17,⟨5,0,2,1⟩,1,1,0,true⟩]⟩,⟨⟨13,1,17,53,⟨3,8,1⟩,⟨9,2,5⟩,⟨5,1,2⟩⟩,[⟨17,⟨3,8,0,1⟩,1,1,0,true⟩]⟩,⟨⟨689,17,1,1,⟨3,19,8⟩,⟨1,0,1⟩,⟨5,1,2⟩⟩,[⟨17,⟨6,0,6,1⟩,1,1,0,true⟩]⟩,⟨⟨689,1,17,1,⟨1,25,8⟩,⟨7,1,12⟩,⟨1,3,2⟩⟩,[⟨17,⟨7,7,0,1⟩,1,1,0,true⟩]⟩,⟨⟨17,1,1,689,⟨7,12,1⟩,⟨31,4,1⟩,⟨1,1,0⟩⟩,[⟨13,⟨1,2,2,0⟩,1,1,0,true⟩,⟨53,⟨1,21,21,0⟩,1,1,0,false⟩]⟩]⟩,
  ⟨11765,[5,13,181],false,[⟨⟨181,1,1,65,⟨3,37,2⟩,⟨21,1,2⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,1,1,0⟩,3,3,0,true⟩,⟨13,⟨1,5,5,0⟩,3,3,0,false⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch6 : Ranks := batchRanks [
  ⟨12173,[7,37,47],false,[⟨⟨37,1,1,329,⟨3,2,1⟩,⟨99,16,1⟩,⟨1,1,0⟩⟩,[⟨47,⟨1,15,15,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨12245,[5,31,79],false,[⟨⟨1,1,31,395,⟨1,1,0⟩,⟨9,46,1⟩,⟨7,27,1⟩⟩,[⟨79,⟨1,1,29,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨12415,[5,13,191],false,[⟨⟨1,13,5,191,⟨42,11,1⟩,⟨12,23,1⟩,⟨41,23,2⟩⟩,[⟨191,⟨1,23,41,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch7 : Ranks := batchRanks [
  ⟨12505,[5,41,61],false,[⟨⟨5,1,1,2501,⟨23,12,1⟩,⟨59,14,1⟩,⟨1,1,0⟩⟩,[⟨41,⟨1,13,13,0⟩,1,1,0,true⟩]⟩,⟨⟨205,1,1,61,⟨1,12,1⟩,⟨37,2,3⟩,⟨1,1,0⟩⟩,[⟨41,⟨0,12,15,1⟩,1,1,0,true⟩]⟩,⟨⟨305,1,1,41,⟨3,52,1⟩,⟨31,1,4⟩,⟨1,1,0⟩⟩,[⟨41,⟨1,10,10,0⟩,1,1,0,true⟩]⟩,⟨⟨12505,1,1,1,⟨1,108,29⟩,⟨1,0,1⟩,⟨1,1,0⟩⟩,[⟨41,⟨0,9,1,1⟩,1,1,0,true⟩]⟩,⟨⟨5,41,1,61,⟨47,16,3⟩,⟨9,2,1⟩,⟨23,1,2⟩⟩,[⟨41,⟨2,0,9,1⟩,1,1,0,true⟩]⟩,⟨⟨5,1,41,61,⟨5,8,1⟩,⟨3,5,2⟩,⟨7,39,2⟩⟩,[⟨41,⟨18,1,0,1⟩,1,1,0,true⟩]⟩,⟨⟨305,41,1,1,⟨3,8,11⟩,⟨1,0,1⟩,⟨7,1,2⟩⟩,[⟨41,⟨4,0,17,1⟩,1,1,0,true⟩]⟩,⟨⟨305,1,41,1,⟨1,17,4⟩,⟨3,1,8⟩,⟨1,3,4⟩⟩,[⟨41,⟨5,11,0,1⟩,1,1,0,true⟩]⟩,⟨⟨41,1,1,305,⟨3,8,1⟩,⟨31,4,1⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,1,1,0⟩,1,1,0,true⟩,⟨61,⟨1,23,23,0⟩,1,1,0,false⟩]⟩]⟩,
  ⟨12719,[7,23,79],false,[⟨⟨1,23,1,553,⟨24,1,1⟩,⟨1,1,0⟩,⟨41,5,1⟩⟩,[⟨7,⟨1,2,1,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨13135,[5,37,71],false,[⟨⟨1,37,5,71,⟨69,11,2⟩,⟨4,3,1⟩,⟨11,1,2⟩⟩,[⟨71,⟨1,30,25,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch8 : Ranks := batchRanks [
  ⟨13685,[5,7,17,23],false,[⟨⟨85,1,1,161,⟨9,82,1⟩,⟨39,4,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,1,1,0⟩,3,0,3,true⟩,⟨23,⟨1,4,4,0⟩,1,0,1,false⟩]⟩]⟩,
  ⟨13727,[7,37,53],false,[⟨⟨53,1,1,259,⟨10,71,1⟩,⟨96,13,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,2,2,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨13926,[2,3,11,211],false,[⟨⟨6963,2,1,1,⟨1,59,1⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,1,2,3,true⟩,⟨11,⟨0,4,1,1⟩,3,1,2,false⟩,⟨211,⟨0,59,1,1⟩,2,3,1,false⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch9 : Ranks := batchRanks [
  ⟨14413,[7,29,71],false,[⟨⟨29,1,1,497,⟨9,19,2⟩,⟨31,4,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,1,1,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨14637,[3,7,17,41],false,[⟨⟨697,1,1,21,⟨1,26,1⟩,⟨53,2,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,2,2,0⟩,0,3,3,false⟩,⟨17,⟨0,8,2,1⟩,0,3,3,true⟩]⟩]⟩,
  ⟨14645,[5,29,101],false,[⟨⟨1,101,29,5,⟨11,1,2⟩,⟨3,16,1⟩,⟨3,1,4⟩⟩,[⟨29,⟨13,7,0,1⟩,3,3,0,false⟩,⟨101,⟨45,0,26,1⟩,3,3,0,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch10 : Ranks := batchRanks [
  ⟨14934,[2,3,19,131],false,[⟨⟨7467,2,1,1,⟨1,61,5⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,3,1,2,true⟩,⟨19,⟨0,3,1,1⟩,1,2,3,false⟩,⟨131,⟨0,14,1,1⟩,2,3,1,false⟩]⟩]⟩,
  ⟨15222,[2,3,43,59],false,[⟨⟨7611,2,1,1,⟨1,61,13⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,3,1,2,false⟩,⟨43,⟨0,8,1,1⟩,1,2,3,true⟩,⟨59,⟨0,18,1,1⟩,2,3,1,false⟩]⟩]⟩,
  ⟨15407,[7,31,71],false,[⟨⟨71,1,7,31,⟨4,19,5⟩,⟨51,16,1⟩,⟨3,1,1⟩⟩,[⟨31,⟨1,3,9,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch11 : Ranks := batchRanks [
  ⟨15805,[5,29,109],false,[⟨⟨109,1,1,145,⟨7,69,2⟩,⟨97,9,2⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,2,2,0⟩,1,1,0,true⟩,⟨29,⟨1,14,14,0⟩,1,1,0,false⟩]⟩]⟩,
  ⟨16095,[3,5,29,37],false,[⟨⟨37,145,1,3,⟨2,1,1⟩,⟨7,1,2⟩,⟨13,1,2⟩⟩,[⟨5,⟨2,0,1,1⟩,1,1,0,true⟩,⟨29,⟨2,0,8,1⟩,1,1,0,false⟩]⟩]⟩,
  ⟨16583,[7,23,103],false,[⟨⟨1,23,1,721,⟨33,4,1⟩,⟨1,1,0⟩,⟨65,11,1⟩⟩,[⟨103,⟨1,3,1,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch12 : Ranks := batchRanks [
  ⟨16895,[5,31,109],false,[⟨⟨109,1,1,155,⟨3,19,2⟩,⟨27,1,2⟩,⟨1,1,0⟩⟩,[⟨31,⟨1,4,4,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨17437,[7,47,53],false,[⟨⟨1,1,7,2491,⟨1,1,0⟩,⟨19,6,1⟩,⟨27,11,1⟩⟩,[⟨47,⟨1,1,11,0⟩,0,1,1,true⟩]⟩]⟩,
  ⟨17485,[5,13,269],false,[⟨⟨1,13,5,269,⟨81,22,1⟩,⟨13,24,1⟩,⟨37,19,2⟩⟩,[⟨5,⟨1,2,0,1⟩,3,3,0,false⟩,⟨13,⟨3,0,1,1⟩,3,3,0,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch13 : Ranks := batchRanks [
  ⟨18183,[3,11,19,29],false,[⟨⟨19,11,3,29,⟨4,5,1⟩,⟨4,1,1⟩,⟨9,1,2⟩⟩,[⟨3,⟨1,1,0,1⟩,1,2,3,true⟩,⟨11,⟨4,0,1,1⟩,3,1,2,false⟩,⟨19,⟨0,5,4,1⟩,2,3,1,false⟩]⟩]⟩,
  ⟨18245,[5,41,89],false,[⟨⟨5,1,1,3649,⟨31,34,1⟩,⟨63,8,1⟩,⟨1,1,0⟩⟩,[⟨41,⟨1,13,13,0⟩,3,3,0,false⟩,⟨89,⟨1,19,19,0⟩,3,3,0,true⟩]⟩]⟩,
  ⟨18389,[7,37,71],false,[⟨⟨37,1,1,497,⟨9,50,1⟩,⟨33,4,1⟩,⟨1,1,0⟩⟩,[⟨7,⟨1,3,3,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch14 : Ranks := batchRanks [
  ⟨18678,[2,3,11,283],false,[⟨⟨9339,2,1,1,⟨1,67,19⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,1,2,3,false⟩,⟨11,⟨0,4,1,1⟩,3,1,2,true⟩,⟨283,⟨0,78,1,1⟩,2,3,1,false⟩]⟩]⟩,
  ⟨18685,[5,37,101],false,[⟨⟨101,1,1,185,⟨3,13,2⟩,⟨29,1,2⟩,⟨1,1,0⟩⟩,[⟨5,⟨1,1,1,0⟩,3,3,0,true⟩,⟨37,⟨1,8,8,0⟩,3,3,0,false⟩]⟩]⟩,
  ⟨19558,[2,7,11,127],false,[⟨⟨127,77,1,2,⟨1,1,5⟩,⟨15,1,7⟩,⟨2,0,1⟩⟩,[⟨7,⟨3,0,2,1⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch15 : Ranks := batchRanks [
  ⟨19981,[13,29,53],false,[⟨⟨13,1,1,1537,⟨11,6,1⟩,⟨95,24,1⟩,⟨1,1,0⟩⟩,[⟨13,⟨0,6,4,1⟩,1,1,0,false⟩,⟨29,⟨1,10,10,0⟩,1,1,0,true⟩]⟩]⟩,
  ⟨20022,[2,3,47,71],false,[⟨⟨71,141,1,2,⟨13,9,17⟩,⟨11,1,5⟩,⟨2,0,1⟩⟩,[⟨47,⟨2,0,2,1⟩,0,1,1,true⟩]⟩]⟩,
  ⟨20215,[5,13,311],false,[⟨⟨65,1,1,311,⟨4,27,1⟩,⟨44,5,1⟩,⟨1,1,0⟩⟩,[⟨311,⟨1,71,71,0⟩,0,1,1,true⟩]⟩]⟩] (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def batch16 : Ranks := batchRanks [
  ⟨20262,[2,3,11,307],false,[⟨⟨10131,2,1,1,⟨1,71,7⟩,⟨1,0,1⟩,⟨2,1,1⟩⟩,[⟨3,⟨0,1,1,1⟩,2,3,1,true⟩,⟨11,⟨0,4,1,1⟩,1,2,3,false⟩,⟨307,⟨0,54,1,1⟩,3,1,2,false⟩]⟩]⟩] (by decide +kernel)
def certified : Ranks :=
  (mergeRanks (mergeRanks (mergeRanks (mergeRanks batch0 batch1) (mergeRanks batch2 batch3)) (mergeRanks (mergeRanks batch4 batch5) (mergeRanks batch6 batch7))) (mergeRanks (mergeRanks (mergeRanks batch8 batch9) (mergeRanks batch10 batch11)) (mergeRanks (mergeRanks batch12 batch13) (mergeRanks batch14 (mergeRanks batch15 batch16)))))
def analytic : List ℕ := [3805,6198,9118,9143,10518,14719,15005,15293,15558,15605,15742,16639,18343,18599,19405,19711]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem splitFinal : joined leftOver certified.cases analytic := by decide +kernel
theorem finalCount : certified.cases.length = 49 := by decide +kernel
theorem analyticCount : analytic.length = 16 := by decide +kernel
theorem reduction16 (remaining : ∀ n ∈ analytic, Module.finrank ℤ (curve n).Point ≠ 3) :
    ∀ n : ℕ, 0<n → n ≤ 20366 →
      (n ∈ entries ↔ Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3) := by
  apply reducedAgain
  intro n hn
  rcases (joined_ok splitFinal n).mp hn with h|h
  · exact (certified.below n h).ne
  · exact remaining n h
end A062693Local.Extra.Multi

/- Higher descent over the order of discriminant 5. -/
namespace A062693Local.Higher
open Extra
lemma cancel_power {a b p:ℕ} (ha : Squarefree a) (hp : p.Prime) (h : p*p ∣ a*b^2) :
    p ∣ b := hp.dvd_of_dvd_pow (ha.dvd_of_squarefree_of_mul_dvd_mul_right h)
lemma yz_coprime {q u y z t:ℕ} (hq : Squarefree (2*q))
    (e : 5*u^2=y^2+q*t^2) (f : z^2=5*u^2+q*t^2) (pr : PrimN u y z t) :
    y.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp py pz
  have d₁ : p*p ∣ y^2 := by rw [sq]; exact mul_dvd_mul py py
  have d₂ : p*p ∣ z^2 := by rw [sq]; exact mul_dvd_mul pz pz
  have d₃ : p*p ∣ 2*q*t^2 := by
    apply (Nat.dvd_add_iff_right d₁).mpr
    rw [show y^2+2*q*t^2=z^2 by rw [f,e];ring]
    exact d₂
  have pt := cancel_power hq hp d₃
  have pu : p ∣ u := by
    apply cancel_power (by decide +kernel : Squarefree 5) hp
    rw [e,sq t];exact dvd_add d₁ (dvd_mul_of_dvd_right (mul_dvd_mul pt pt) _)
  exact pr _ hp ⟨pu,py,pz,pt⟩
lemma halves {q u y z t:ℕ} (hq : ¬2∣q)
    (e : 5*u^2=y^2+q*t^2) (f : z^2=5*u^2+q*t^2) (pr : y.Coprime z) :
    ∃ a b v:ℕ, a.Coprime (2*b) ∧ a%2=1 ∧ a^2+4*b^2=5*u^2 ∧ a*b=q*v^2 := by
  have yz : z^2=y^2+2*q*t^2 := by rw [f,e];ring
  have hp : ∀ x:ℕ, x^2%2=x%2 := by
    intro x
    rw [sq,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]
  have h₀ : z%2=y%2 := by
    rw [←hp z,←hp y,yz, Nat.add_mod, mul_assoc]
    simp
  have h₁ : y%2=1 := by
    by_contra h
    have h' := pr.gcd_eq_one
    have : 2∣y.gcd z := Nat.dvd_gcd (by omega) (by omega)
    omega
  have hz : y ≤ z := by nlinarith [Nat.le_add_right (y^2) (2*q*t^2)]
  have h : ∃ a b:ℕ, a%2=1 ∧ z=a+2*b ∧ (a=y+2*b ∨ 2*b=y+a) := by
    let c := (z-y)/2
    have zz : z=y+2*c := by unfold c;omega
    by_cases hh : c%2=1
    · exact ⟨c,(y+c)/2,hh,by omega,Or.inr (by omega)⟩
    exact ⟨y+c,c/2,by omega,by omega,Or.inl (by omega)⟩
  obtain ⟨a,b,ha,hz',hy⟩ := h
  have ht : 4*(a*b) = q*t^2 := by
    rw [hz'] at yz
    rcases hy with hy|hy
    · rw [hy] at yz ⊢;nlinarith
    · nlinarith [congrArg (fun k:ℕ ↦ k^2) hy,congrArg (fun k:ℕ ↦ a*k) hy]
  obtain ⟨v,hv⟩ : 2∣t := Nat.prime_two.dvd_of_dvd_pow
    ((Nat.prime_two.dvd_mul.mp (show 2 ∣ q*t^2 by rw [←ht];omega)).resolve_left hq)
  refine ⟨a,b,v,?_,ha,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have pz : p∣z := by rw [hz'];exact dvd_add h₁ h₂
    have py : p∣y := by
      rcases hy with hy|hy
      · exact (Nat.dvd_add_iff_left h₂).mpr (by rwa [←hy])
      · exact (Nat.dvd_add_iff_left h₁).mpr (by rwa [←hy])
    exact hp.not_dvd_one (pr.gcd_eq_one ▸ Nat.dvd_gcd py pz)
  · rw [hz'] at f
    nlinarith
  rw [hv] at ht
  nlinarith
lemma coprime_square {a b t:ℕ} (h : a.Coprime b) (he : a*b=t^2) : ∃ c:ℕ, a=c^2 :=
  exists_eq_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp h)) he
lemma halves_split {q a b t:ℕ} (hq : q.Prime) (h : a.Coprime (2*b)) (he : a*b=q*t^2) :
    ∃ d e:ℕ, a=d^2 ∧ b=q*e^2 ∨ a=q*d^2 ∧ b=e^2 := by
  have h' := h.of_dvd_right (dvd_mul_left _ _ : b∣2*b)
  rcases hq.dvd_mul.mp (show q ∣ a*b by rw [he];exact dvd_mul_right _ _) with ⟨c,hc⟩|⟨c,hc⟩
  · subst a
    rw [mul_assoc] at he
    let cp := h'.of_dvd_left (dvd_mul_left _ _ : c ∣ q*c)
    have hh := Nat.eq_of_mul_eq_mul_left hq.pos he
    obtain ⟨d,hd⟩ := coprime_square cp hh
    obtain ⟨e,hb⟩ := coprime_square cp.symm ((mul_comm b c).trans hh)
    exact ⟨d,e,Or.inr ⟨by rw [hd],hb⟩⟩
  · subst b
    rw [mul_left_comm] at he
    let cp := h'.of_dvd_right (dvd_mul_left _ _ : c ∣ q*c)
    have hh := Nat.eq_of_mul_eq_mul_left hq.pos he
    obtain ⟨d,hd⟩ := coprime_square cp hh
    obtain ⟨e,hb⟩ := coprime_square cp.symm ((mul_comm c a).trans hh)
    exact ⟨d,e,Or.inl ⟨hd,by rw [hb]⟩⟩
end A062693Local.Higher

/-! A second descent on the square classes above (1,5). -/
namespace A062693Local.Higher
open QuadraticAlgebra
abbrev K := QuadraticAlgebra ℤ 1 1
def g (a b : ℤ) : K := ⟨a,b⟩
abbrev N (x : K) : ℤ := QuadraticAlgebra.norm x
def prim (x : K) := IsCoprime x.re x.im
@[simp] lemma gre (a b : ℤ) : (g a b).re=a := rfl
@[simp] lemma gim (a b : ℤ) : (g a b).im=b := rfl
lemma normEq (x:K) : N x=x.re^2+x.re*x.im-x.im^2 := by
  rw [N,norm_def];ring
lemma conjugate (x:K) : x*star x=(N x:K) := by
  ext <;> simp [normEq,N,norm_def] <;> ring
def ev {R : Type} [CommRing R] (r : R) (x : K) := (x.re:R)+x.im*r
lemma evMul {R : Type} [CommRing R] {r : R} (hr : r^2=r+1) (x y : K) :
    ev r (x*y)=ev r x*ev r y := by
  simp [ev]
  linear_combination -(x.im:R)*y.im*hr
@[simp] lemma evAdd {R : Type} [CommRing R] (r : R) (x y : K) :
    ev r (x+y)=ev r x+ev r y := by simp [ev]; ring
@[simp] lemma evSub {R : Type} [CommRing R] (r : R) (x y : K) :
    ev r (x-y)=ev r x-ev r y := by simp [ev]; ring
@[simp] lemma evNeg {R : Type} [CommRing R] (r : R) (x : K) :
    ev r (-x) = -ev r x := by simp [ev]; ring
@[simp] lemma evCast {R : Type} [CommRing R] (r : R) (n:ℤ) :
    ev r (n:K)=(n:R) := by simp [ev]
@[simp] lemma evTwo {R : Type} [CommRing R] (r : R) : ev r 2=2 := by simp [ev]
lemma evStar {R : Type} [CommRing R] (r : R) (x : K) :
    ev r (star x)=ev (1-r) x := by simp [ev]; ring
lemma evRoot {R : Type} [CommRing R] {r : R} (hr : r^2=r+1) :
    (1-r)^2=1-r+1 := by linear_combination hr
lemma evNorm {R : Type} [CommRing R] {r : R} (hr : r^2=r+1) (x : K) :
    (N x:R)=ev r x*ev (1-r) x := by
  rw [←evStar,←evMul hr,conjugate,evCast]
lemma extractRoot {p : ℕ} [Fact p.Prime] {x : K} (hx : (N x:ZMod p)=0)
    (h : ¬((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0)) :
    ∃ r : ZMod p, r^2=r+1 ∧ ev r x=0 := by
  rw [normEq] at hx
  push_cast at hx
  have hi : (x.im:ZMod p)≠0 := by
    intro h₀
    exact h ⟨sq_eq_zero_iff.mp (by simpa [h₀] using hx),h₀⟩
  refine ⟨-(x.re:ZMod p)/x.im,?_,?_⟩
  · field_simp
    linear_combination hx
  · unfold ev;field_simp;ring
lemma prim.ne_zero {x : K} (h : prim x) {p : ℕ} [Fact p.Prime] :
    ¬ ((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0) := by
  obtain ⟨a,b,he⟩ := h
  rintro ⟨h₁,h₂⟩
  have H := congrArg (fun z:ℤ ↦ (z:ZMod p)) he
  simp [h₁,h₂] at H
lemma prim.eval {x : K} (h : prim x) {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hne : r≠1-r) : ¬(ev r x=0 ∧ ev (1-r) x=0) := by
  rintro ⟨h₁,h₂⟩
  unfold ev at h₁ h₂
  have hi := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(1-r))=0 by linear_combination h₁-h₂)).resolve_right
      (sub_ne_zero.mpr hne)
  exact h.ne_zero ⟨by simpa [hi] using h₁,hi⟩
end A062693Local.Higher

namespace A062693Local.Higher
open Extra
lemma chooseSign {a b u : ℤ} (he : a^2+4*b^2=5*u^2) :
    ∃ w:ℤ, a+5*w=b ∨ a+5*w= -b := by
  have hp : Prime (5:ℤ) := by norm_num
  have hd : (5:ℤ)∣(b-a)*(-b-a) := ⟨u^2-b^2,by linear_combination he⟩
  rcases hp.dvd_mul.mp hd with ⟨w,hw⟩|⟨w,hw⟩
  · exact ⟨w,Or.inl (by omega)⟩
  · exact ⟨w,Or.inr (by omega)⟩
lemma param {a b u : ℤ} (h : IsCoprime a (2*b)) (ho : a%2=1) (hu:0<u)
    (he : a^2+4*b^2=5*u^2) :
    ∃ x y:ℤ, IsCoprime x y ∧ (x+y)%2=1 ∧
       x^2+4*x*y-y^2=a ∧ (x^2-x*y-y^2=b ∨ x^2-x*y-y^2= -b) := by
  obtain ⟨w,hw⟩ := chooseSign he
  have he' : a^2+4*(a+5*w)^2=5*u^2 := by
    rcases hw with hw|hw <;> rw [hw] <;> simpa using he
  have hp : PythagoreanTriple (a+4*w) (2*w) u := by unfold PythagoreanTriple;nlinarith
  have hc : IsCoprime (a+4*w) (2*w) := by
    have hc' : IsCoprime a (2*(a+5*w)) := by
      rcases hw with hw|hw
      · rwa [hw]
      · rw [hw,mul_neg];exact h.neg_right
    obtain ⟨s,t,hs⟩ := hc'
    exact ⟨s+2*t,t-2*s,by linear_combination hs⟩
  obtain ⟨x,y,h₁,h₂,_,hc,ho,_⟩ := hp.coprime_classification'
    (Int.isCoprime_iff_gcd_eq_one.mp hc) (by omega) hu
  refine ⟨x,-y,(Int.isCoprime_iff_gcd_eq_one.mpr hc).neg_right,by omega,?_,?_⟩
  · nlinarith
  have hb : x^2-x*(-y)-(-y)^2=a+5*w := by nlinarith
  rwa [hb]
def F (x y:ℤ) : K := g (x+y) (2*y)
def G (x y:ℤ) : K := g (x-y) y
lemma pF {x y:ℤ} (h : IsCoprime x y) (ho : (x+y)%2=1) : prim (F x y) := by
  have h₂ : IsCoprime (x+y) (2:ℤ) := by
    refine ⟨1,-((x+y)/2),?_⟩
    omega
  exact h₂.mul_right (by simpa using h.add_mul_right_left 1)
lemma pG {x y:ℤ} (h : IsCoprime x y) : prim (G x y) := by
  change IsCoprime (x-y) y
  simpa [sub_eq_add_neg] using h.add_mul_right_left (-1)
set_option maxRecDepth 4096 in
lemma posSign {q a b d e:ℕ} (hq : (q:ZMod 8)=1) (ho : a%2=1)
    (hc : a=d^2 ∧ b=q*e^2 ∨ a=q*d^2 ∧ b=e^2)
    {x y:ℤ} (hF : x^2+4*x*y-y^2=a) (hG : x^2-x*y-y^2=b ∨ x^2-x*y-y^2= -(b:ℤ)) :
    x^2-x*y-y^2=b := by
  rcases hG with hG|hG
  · exact hG
  have he : (a:ZMod 8)=d^2 ∧ (b:ZMod 8)=e^2 := by
    rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,hq]
  have ha : (a:ZMod 8)=1 := by
    obtain ⟨k,hk⟩ := Nat.odd_iff.mpr ho
    rw [hk] at he ⊢
    push_cast at he ⊢
    have hv : ∀ k d:ZMod 8, 2*k+1=d^2 → 2*k+1=1 := by decide +kernel
    exact hv _ _ he.1
  have ht : ∀ x y t:ZMod 8, x^2+4*x*y-y^2=1 → x^2-x*y-y^2≠ -t^2 := by decide +kernel
  have h₁ := congrArg (fun n:ℤ ↦ (n:ZMod 8)) hF
  have h₂ := congrArg (fun n:ℤ ↦ (n:ZMod 8)) hG
  push_cast at h₁ h₂
  exact False.elim (ht x y e (h₁.trans ha) (by rw [h₂,he.2]))
lemma project {q:ℕ} (hq : q.Prime) (hs : Squarefree (2*q)) (h₂ : ¬2∣q)
    (hc : (q:ZMod 8)=1) (sol : Sol (5*q) 1 5) :
    ∃ x y d e:ℤ, prim (F x y) ∧ prim (G x y) ∧ 0 < N (F x y)+N (G x y) ∧
    (N (F x y)=d^2 ∧ N (G x y)=q*e^2 ∨ N (F x y)=q*d^2 ∧ N (G x y)=e^2) := by
  have hpos := hq.pos
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=5) (b:=1) (c:=1) (r:=q)
    sol (by simp) (by positivity) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halves h₂ h f (yz_coprime hs h f pr)
  obtain ⟨d,e,hd⟩ := halves_split hq cp ab
  have hu : 0<u := by
    by_contra! h₀
    have ha : 0<a := by omega
    nlinarith
  have ca : IsCoprime (a:ℤ) (2*(b:ℤ)) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa [Int.natAbs_mul] using cp
  obtain ⟨x,y,hxy,hodd,hF,hG⟩ := param (u:=u) ca (by omega) (by omega) (by exact_mod_cast eq)
  have hf : N (F x y)=a := by simp [normEq,F];linear_combination hF
  have hg : N (G x y)=b := by simp [normEq,G];linear_combination posSign hc ho hd hF hG
  refine ⟨x,y,d,e,pF hxy hodd,pG hxy,?_,?_⟩
  · rw [hf,hg];omega
  rw [hf,hg];exact_mod_cast hd
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra
lemma prim_mul {x y : K} (h : prim (x*y)) : prim y := by
  obtain ⟨c,d,e⟩ := h
  refine ⟨c*x.re+d*x.im, c*x.im+d*(x.re+x.im),?_⟩
  simp only [re_mul,im_mul] at e
  linear_combination e
lemma normalize (x y:ℤ) (hy : y≠0) :
    ∃ d u v:ℤ, d≠0 ∧ IsCoprime u v ∧ x=d*u ∧ y=d*v := by
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  have hg : (x.gcd y:ℤ) ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hv
    contradiction
  refine ⟨x.gcd y,u,v,hg,⟨x.gcdA y,x.gcdB y,?_⟩,hu,hv⟩
  apply mul_left_cancel₀ hg
  calc
    _ = x*x.gcdA y+y*x.gcdB y := by
      rw [mul_add, mul_left_comm _ _ u, mul_left_comm (x.gcd y:ℤ) _ v,← hu,←hv]
      ring
    _ = _ := by rw [← Int.gcd_eq_gcd_ab,mul_one]
lemma five {k u v : ℤ} (h : IsCoprime u v) (hp : k∣u^2+v^2) (hq : k∣2*u*v+v^2) :
    k∣5 ∧ k∣2*u+v := by
  have h' : IsCoprime k v := by
    have hh : IsCoprime (u^2+v^2) v := by
      rw [sq v]
      exact h.pow_left.add_mul_right_left v
    exact hh.of_isCoprime_of_dvd_left hp
  have hd : k∣2*u+v := h'.dvd_of_dvd_mul_right (by rw [show (2*u+v)*v=2*u*v+v^2 by ring];exact hq)
  have hv : k∣5*v^2 := by
    rw [show 5*v^2=4*(u^2+v^2)+(v-2*u)*(2*u+v) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hp 4) (dvd_mul_of_dvd_right hd (v-2*u))
  exact ⟨h'.pow_right.dvd_of_dvd_mul_right hv,hd⟩
lemma divide5 (u v : ℤ) (h : (5:ℤ)∣2*u+v) :
    ∃ s:K, g u v ^2 = 5*s^2 := by
  obtain ⟨b,hb⟩ := h
  have he : v=5*b-2*u := by omega
  subst v
  refine ⟨g (2*b-u) b,?_⟩
  ext <;> simp [sq] <;> ring
lemma sq_unit {x : K} (hp : prim x) {c : ℤ} (hn : N x=c^2) :
    ∃ h : ℤ, (h=1 ∨ h= -1) ∧ ∃ s:K, x=(h:K)*s^2 := by
  by_cases hy : x.im=0
  · obtain ⟨a,b,h⟩ := hp
    rw [hy,mul_zero,add_zero] at h
    have hu : IsUnit x.re := isUnit_of_dvd_one ⟨a,by rw [mul_comm,h]⟩
    refine ⟨x.re,Int.isUnit_iff.mp hu,1,?_⟩
    ext <;> simp [hy]
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize (x.re+c) x.im hy
  rw [normEq] at hn
  have eq : (u^2+v^2)*x.im=(2*u*v+v^2)*x.re := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    have e : ((x.re+c)^2+x.im^2)*x.im=(2*(x.re+c)*x.im+x.im^2)*x.re := by
      linear_combination -x.im*hn
    rw [he,hf] at e
    rw [hf]
    convert e using 1 <;> ring
  obtain ⟨a,b,hab⟩ := hp
  let k := a*(u^2+v^2)+b*(2*u*v+v^2)
  have h₁ : u^2+v^2=k*x.re := by
    unfold k
    linear_combination -(u^2+v^2)*hab+b*eq
  have h₂ : 2*u*v+v^2=k*x.im := by
    unfold k
    linear_combination -(2*u*v+v^2)*hab-a*eq
  obtain ⟨hk,hl⟩ := five h ⟨_,h₁⟩ ⟨_,h₂⟩
  have hv : g u v ^2=(k:K)*x := by
    ext <;> simp [sq]
    · linear_combination h₁
    · linear_combination h₂
  have opt : k=1 ∨ k= -1 ∨ k=5 ∨ k= -5 := by
    have hb : |k| ≤ 5 := Int.le_of_dvd (by decide) (abs_dvd_self k |>.trans hk)
    rw [abs_le] at hb
    obtain ⟨hl,hu⟩ := hb
    revert hk; interval_cases k <;> decide
  rcases opt with h₀|h₀|h₀|h₀
  · exact ⟨1,Or.inl rfl,g u v,by rw [hv,h₀];simp⟩
  · exact ⟨-1,Or.inr rfl,g u v,by rw [hv,h₀];simp⟩
  · rw [h₀] at hl hv
    obtain ⟨s,hs⟩ := divide5 u v hl
    refine ⟨1,Or.inl rfl,s,?_⟩
    rw [hs] at hv
    norm_num at hv ⊢
    ext <;> first | have t := congrArg QuadraticAlgebra.re hv; simp at t;omega
                   | have t := congrArg QuadraticAlgebra.im hv; simp at t;omega
  · rw [h₀,neg_dvd] at hl
    rw [h₀] at hv
    obtain ⟨s,hs⟩ := divide5 u v hl
    refine ⟨-1,Or.inr rfl,s,?_⟩
    rw [hs] at hv
    norm_num at hv ⊢
    ext <;> simp only [re_neg,im_neg] <;>
      first | have t := congrArg QuadraticAlgebra.re hv; simp at t;omega
            | have t := congrArg QuadraticAlgebra.im hv; simp at t;omega
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra
lemma prim_conj {x:K} (h: prim x) : prim (star x) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a,a-b,by simp;linear_combination he⟩
lemma clear {p : ℕ} [Fact p.Prime] {r : ZMod p} (hne : r≠1-r)
    {x : K} (h : ev r x=0) (h' : ev (1-r) x=0) : ∃ y : K, x=(p:K)*y := by
  unfold ev at h h'
  have e := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(1-r))=0 by linear_combination h-h')).resolve_right
      (sub_ne_zero.mpr hne)
  have f : (x.re:ZMod p)=0 := by simpa [e] using h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp f
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact ⟨g a b,by ext <;> simp [ha,hb]⟩
lemma coord_cancel {p : ℤ} {x y : K} (hp : p≠0) (h : (p:K)*x=(p:K)*y) : x=y := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp at hre him
  exact QuadraticAlgebra.ext (hre.resolve_right hp) (him.resolve_right hp)
lemma split {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^2=r+1) (hne : r≠1-r)
    {π x : K} (hπ : N π=p) (hx : (N x:ZMod p)=0) :
    ∃ δ y : K, (δ=π ∨ δ=star π) ∧ x=δ*y := by
  have e : ev r x * ev (1-r) x=0 := by rwa [← evNorm hr]
  have f : ev r π * ev (1-r) π=0 := by rw [←evNorm hr,hπ];simp
  have h : ∃ δ : K, (δ=π ∨ δ=star π) ∧ ∃ y:K, x*star δ=(p:K)*y := by
    rcases mul_eq_zero.mp e with ha|ha <;> rcases mul_eq_zero.mp f with hb|hb
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [evMul (evRoot hr),evStar,sub_sub_cancel,hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [star_star,evMul (evRoot hr),hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [star_star,evMul hr,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,evStar,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
  obtain ⟨δ,hδ,y,hy⟩ := h
  have hd : N δ=p := hδ.elim (fun h ↦ h ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star]; exact hπ)
  refine ⟨δ,y,hδ,?_⟩
  have hp : Nat.Prime p := Fact.out
  apply coord_cancel (p:=(p:ℤ)) (by exact_mod_cast hp.ne_zero)
  calc
    _ = δ*(x*star δ) := by rw [←hd,←conjugate];ring
    _ = _ := by rw [hy];push_cast;ring
lemma factor {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^2=r+1) (hne : r≠1-r)
    {π x : K} {C : ℤ} (hπ : N π=p) (hp : prim x) (hx : N x=p*C^2 ∨ N x= -(p:ℤ)*C^2) :
    ∃ (δ : K) (j k : ℤ) (s : K), (δ=π ∨ δ=star π) ∧
      (j=1 ∨ j= -1) ∧ (k=0 ∨ k=1) ∧ x=(j:K)*δ*(g 1 0+(k:K)*g (-1) 1)*s^2 := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ
    (show (N x:ZMod p)=0 by rcases hx with hx|hx <;> rw [hx] <;> simp)
  have hd : N δ=p := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star]; exact hπ)
  have hq : Nat.Prime p := Fact.out
  have h0 : (p:ℤ)≠0 := by exact_mod_cast hq.ne_zero
  have hy' : prim y := prim_mul (x:=δ) (by rwa [←hy])
  rw [hy,N,map_mul] at hx
  change N δ * N y = _ ∨ N δ * N y = _ at hx
  rcases hx with hx|hx
  · rw [hd] at hx
    obtain ⟨j,hj,s,hs⟩ := sq_unit hy' (mul_left_cancel₀ h0 hx)
    refine ⟨δ,j,0,s,hδ,hj,Or.inl rfl,?_⟩
    rw [hy,hs,show g 1 0=1 by rfl]
    push_cast;ring
  · have hx' : N y= -C^2 := by
      apply mul_left_cancel₀ h0
      rw [hd] at hx
      linear_combination hx
    let v := g (-1) 1 * y
    have he : y=g 0 1*v := by
      unfold v
      rw [←mul_assoc,show g 0 1*g (-1) 1=1 by decide,one_mul]
    have hV : N v=C^2 := by
      change QuadraticAlgebra.norm (g (-1) 1*y)=_
      rw [map_mul, show QuadraticAlgebra.norm (g (-1) 1)= -1 by decide]
      change -1*N y=_
      rw [hx'];ring
    obtain ⟨j,hj,s,hs⟩ := sq_unit (prim_mul (x:=g 0 1) (by rwa [←he])) hV
    refine ⟨δ,j,1,s,hδ,hj,Or.inr rfl,?_⟩
    rw [hy,he,hs]
    push_cast
    rw [one_mul,show g 1 0+g (-1) 1=g 0 1 by decide]
    ring
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra
structure V (α : Type) where
  x : α
  y : α
  z : α
variable {R : Type} [CommRing R]
def dot (a b c : V R) : R :=
  a.x*b.x*c.x+a.y*b.y*c.y+a.z*b.z*c.z
def partner (a b c h : V R) : R :=
  a.x*a.y*a.z*(2*dot a b h*dot a c h-dot a h h*dot a b c)
def det (a b c : V R) : R :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)
set_option maxHeartbeats 2000000 in
lemma gram (a b c h : V R) (hb : dot a b b=0) (hc : dot a c c=0) :
    dot a b c * partner a b c h=(a.x*a.y*a.z*det b c h)^2 := by
  have e : dot a b c * (2*dot a b h*dot a c h-dot a h h*dot a b c) =
      a.x*a.y*a.z*(det b c h)^2 := by
    unfold dot det at *
    linear_combination ((a.x*c.x*h.x+a.y*c.y*h.y+a.z*c.z*h.z)^2 - (a.x*c.x*c.x+a.y*c.y*c.y+a.z*c.z*c.z) * (a.x*h.x*h.x+a.y*h.y*h.y+a.z*h.z*h.z)) * hb + (a.x*b.x*h.x+a.y*b.y*h.y+a.z*b.z*h.z)^2 * hc
  unfold partner
  rw [mul_left_comm,e]
  ring
def E {S : Type} [CommRing S] (r : S) (x:V K) := V.mk (ev r x.x) (ev r x.y) (ev r x.z)
lemma evDot {r:R} (hr : r^2=r+1) (a b c:V K) :
    ev r (dot a b c)=dot (E r a) (E r b) (E r c) := by
  simp only [dot,E,evAdd,evMul hr]
lemma evPartner {r:R} (hr : r^2=r+1) (a b c h:V K) :
    ev r (partner a b c h)=partner (E r a) (E r b) (E r c) (E r h) := by
  simp only [partner,evMul hr,evSub,evTwo,evDot hr,E]
lemma gram_instance {p : ℕ} [Fact p.Prime] {a b c : V (ZMod p)}
    (h2 : (2:ZMod p)≠0)
    (ha : a.x≠0 ∧ a.y≠0 ∧ a.z≠0)
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : b.z≠0) (hX : ¬(c.x=0 ∧ c.y=0)) :
    ∃ h : V (ZMod p), partner a b c h≠0 := by
  obtain ⟨hx,hy,hz⟩ := ha
  by_contra! no
  have h₁ := no ⟨1,0,0⟩
  have h₂ := no ⟨0,1,0⟩
  have h₃ := no ⟨0,0,1⟩
  have hd := mul_ne_zero (mul_ne_zero hx hy) hz
  simp only [partner,dot,mul_one,mul_zero,zero_add,add_zero] at h₁ h₂ h₃
  replace h₁ := (mul_eq_zero.mp h₁).resolve_left hd
  replace h₂ := (mul_eq_zero.mp h₂).resolve_left hd
  replace h₃ := (mul_eq_zero.mp h₃).resolve_left hd
  have aux (a v w t:ZMod p) (h : 2*(a*v)*(a*w)-a*t=0) (ha : a≠0) :
      2*a*v*w=t := by
    apply mul_left_cancel₀ ha
    linear_combination h
  have e₁ := aux _ _ _ _ h₁ hx
  have e₂ := aux _ _ _ _ h₂ hy
  have e₃ := aux _ _ _ _ h₃ hz
  have h0 : dot a b c=0 := by
    unfold dot
    linear_combination -e₁-e₂-e₃
  unfold dot at h0 hb hc
  rw [h0] at e₁ e₂ e₃
  simp only [mul_eq_zero,h2,hx,hy,hz,hP,false_or] at e₁ e₂ e₃
  rw [e₃,mul_zero,add_zero] at hc
  have X : c.x≠0 := by
    intro hh
    have Y : c.y=0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show a.y*c.y^2=0 by simpa [hh,sq] using hc)).resolve_left hy)
    exact hX ⟨hh,Y⟩
  have Y : c.y≠0 := by
    intro hh
    have Z : c.x=0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show a.x*c.x^2=0 by simpa [hh,sq] using hc)).resolve_left hx)
    exact X Z
  have x₀ := e₁.resolve_right X
  have y₀ := e₂.resolve_right Y
  simp [x₀,y₀,hz,hP] at hb
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime]
lemma interpolate {r : ZMod p} (h : r ≠ 1-r) (x y : ZMod p) :
    ∃ z:K, ev r z=x ∧ ev (1-r) z=y := by
  let b := (x-y)/(r-(1-r))
  have hb : b*(r-(1-r))=x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨g (x-b*r).val b.val, ?_,?_⟩
  · simp [ev]
  · simp [ev]
    linear_combination -hb
lemma interpolateV {r : ZMod p} (h : r ≠ 1-r) (x y : V (ZMod p)) :
    ∃ z:V K, E r z=x ∧ E (1-r) z=y := by
  obtain ⟨a,ha,ha'⟩ := interpolate h x.x y.x
  obtain ⟨b,hb,hb'⟩ := interpolate h x.y y.y
  obtain ⟨c,hc,hc'⟩ := interpolate h x.z y.z
  exact ⟨⟨a,b,c⟩,by simp [E,ha,hb,hc],by simp [E,ha',hb',hc']⟩
lemma simple {r : ZMod p} (hr : r^2=r+1) (h5 : (5:ZMod p)≠0) : r≠1-r := by
  intro he
  exact h5 (by linear_combination (2*r-1)*he-4*hr)
lemma splitPartner {a b c : V K}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0) (h5 : (5:ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    {r:ZMod p} (hr : r^2=r+1) :
    ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
  have G (t:ZMod p) (ht:t^2=t+1) :
      ∃ h:V (ZMod p), partner (E t a) (E t b) (E t c) h≠0 := by
    have au (x:K) (h : (N x:ZMod p)≠0) : ev t x≠0 :=
      left_ne_zero_of_mul (by rw [← evNorm ht];exact h : ev t x * ev (1-t) x≠0)
    apply gram_instance h2
    · exact ⟨au _ ha.1,au _ ha.2.1,au _ ha.2.2⟩
    · rw [←evDot ht,hb];simp [ev]
    · rw [←evDot ht,hc];simp [ev]
    · exact au _ hP
    · dsimp only [E]
      rw [hC,evStar]
      exact hX.eval (simple ht h5)
  obtain ⟨u,hu⟩ := G _ hr
  obtain ⟨v,hv⟩ := G _ (evRoot hr)
  obtain ⟨h,h₁,h₂⟩ := interpolateV (simple hr h5) u v
  refine ⟨h,?_⟩
  rw [evNorm hr,evPartner hr,evPartner (evRoot hr),h₁,h₂]
  exact mul_ne_zero hu hv
lemma inertPartner {a b c : V K}
    (hL : (N (dot a b c):ZMod p)=0) (hb : dot a b b=0)
    (hP : (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    (hi : ¬ ∃ r:ZMod p, r^2=r+1) :
    ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
  have red {x:K} (h : (N x:ZMod p)=0) :
      (x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0 := by
    by_contra hh
    obtain ⟨r,hr,_⟩ := extractRoot h hh
    exact hi ⟨r,hr⟩
  have cx : (N c.x:ZMod p)≠0 := fun h ↦ hX.ne_zero (red h)
  have cy : (N c.y:ZMod p)≠0 := by rw [hC,N,QuadraticAlgebra.norm_star];exact cx
  have xy : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 := by
    by_contra! hx
    obtain ⟨hx₁,hx₂⟩ := red hx.1
    obtain ⟨hy₁,hy₂⟩ := red hx.2
    have eq : a.z*b.z*b.z = -(a.x*b.x*b.x+a.y*b.y*b.y) := by
      unfold dot at hb
      linear_combination hb
    apply mul_ne_zero (mul_ne_zero ha.2.2 hP) hP
    have h₀ : (N (a.z*b.z*b.z):ZMod p)=0 := by
      rw [eq,normEq]
      simp [hx₁,hx₂,hy₁,hy₂]
    simpa only [N,map_mul,Int.cast_mul] using h₀
  have G {u v w:K} (hu : (N u:ZMod p)≠0) (hv : (N v:ZMod p)≠0) (hw : (N w:ZMod p)≠0) :
      (N (a.x*a.y*a.z*(2*(u*v)*(u*w)-u*dot a b c)):ZMod p)≠0 := by
    obtain ⟨h₁,h₂⟩ := red hL
    have he : (N (2*(u*v)*(u*w)-u*dot a b c):ZMod p) =
        (N (2*(u*v)*(u*w)):ZMod p) := by
      rw [normEq,normEq]
      simp only [re_sub,im_sub,re_mul,im_mul]
      push_cast
      simp [h₁,h₂]
    rw [N,map_mul,Int.cast_mul]
    refine mul_ne_zero ?_ ?_
    · rw [map_mul,map_mul,Int.cast_mul,Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero ha.1 ha.2.1) ha.2.2
    · change (N _:ZMod p)≠0
      rw [he,N,map_mul,map_mul,map_mul,map_mul]
      have hn2 : (N (2:K):ZMod p)≠0 := by
        rw [show N (2:K)=(2:ℤ)^2 by decide]
        rw [Int.cast_pow,Int.cast_ofNat]
        exact pow_ne_zero _ h2
      simp only [Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero hn2 (mul_ne_zero hu hv)) (mul_ne_zero hu hw)
  rcases xy with h|h
  · exact ⟨⟨1,0,0⟩, by simpa [partner,dot] using G ha.1 h cx⟩
  · exact ⟨⟨0,1,0⟩, by simpa [partner,dot] using G ha.2.1 h cy⟩
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra A062693Local.Extra A062693Local.Extra.Multi
variable {q : ℕ} [Fact q.Prime]
lemma many (m : ℤ) (hm : IsSquare (-1:ZMod q))
    (h : ∀ p:ℕ, p.Prime → ¬IsSquare (p:ZMod q) →
      ∃ d:ℤ, IsSquare (m*d) ∧ (d:ZMod p)≠0) : IsSquare (m:ZMod q) := by
  by_cases h₀ : m=0
  · simp [h₀]
  obtain ⟨s,k,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < m.natAbs by omega)
  have hab : |m|=(k:ℤ)^2*s := by
    rw [← Int.natCast_natAbs,←he];push_cast;rfl
  have sq : IsSquare ((s:ℤ)*|m|) := ⟨(s:ℤ)*k,by rw [hab];ring⟩
  have prime (p : ℕ) (hp:p.Prime) (hd:p∣s) : IsSquare (p:ZMod q) := by
    by_contra hn
    obtain ⟨d,hm,hd'⟩ := h p hp hn
    have hsD : IsSquare (|m| * |d|) := by rwa [←abs_mul,abs_of_nonneg hm.nonneg]
    have h₁ := forceDvd hp (cutDvd hp hs hd) hd (pass (abs_ne_zero.mpr h₀) sq hsD)
    rw [dvd_abs] at h₁
    exact hd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁)
  have allsq (n:ℕ) : n∣s → IsSquare (n:ZMod q) := by
    induction n using Nat.recOnMul with
    | zero => intro;simp
    | one => intro;simp
    | prime p hp => exact prime p hp
    | mul a b ha hb =>
      intro h
      rw [Nat.cast_mul]
      exact (ha ((dvd_mul_right _ _).trans h)).mul (hb ((dvd_mul_left _ _).trans h))
  have hsabs : IsSquare ((|m|:ℤ):ZMod q) := by
    rw [hab,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    exact (IsSquare.sq _).mul (by simpa using allsq s (dvd_refl _))
  rcases le_total 0 m with hm'|hm'
  · rwa [abs_of_nonneg hm'] at hsabs
  rw [abs_of_nonpos hm',Int.cast_neg] at hsabs
  simpa using hm.mul hsabs
lemma norm_square {a b c : V K}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x)
    (hm : IsSquare (-1:ZMod q))
    (h₂ : Supported q 2) (h₅ : Supported q 5)
    (ha : Supported q (N a.x) ∧ Supported q (N a.y) ∧ Supported q (N a.z))
    (hw : Supported q (N b.z)) :
    IsSquare (N (dot a b c):ZMod q) := by
  apply many _ hm
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using h₂ p hp hn
    have hs : (5:ZMod p)≠0 := by simpa using h₅ p hp hn
    have hk := And.intro (ha.1 p hp hn) (And.intro (ha.2.1 p hp hn) (ha.2.2 p hp hn))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+1
      · obtain ⟨r,hr⟩ := h
        exact splitPartner hb hc (hw p hp hn) hX hC ht hs hk hr
      · exact inertPartner hL hb (hw p hp hn) hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨N (partner a b c v),?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
    exact IsSquare.sq _
  exact ⟨N (dot a b c), IsSquare.mul_self _, hL⟩
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra A062693Local.Extra
variable {q:ℕ} [Fact q.Prime]
def Allowed (q:ℕ) (a:ℤ) : Prop := a=1 ∨ a= -1 ∨ a=q ∨ a=4*q
instance (q:ℕ) (a:ℤ) : Decidable (Allowed q a) := by unfold Allowed;infer_instance
structure Good (q:ℕ) : Prop where
  one : IsSquare (-1:ZMod q)
  two : Supported q 2
  five : Supported q 5
lemma Good.ofFinite (hn : FiltQR q (q-1)) (h₂ : FiltQR q 2) (h₅ : FiltQR q 5) : Good q := by
  have hq : q.Prime := Fact.out
  have h' := (filtQR_ok _).mp hn
  rw [Nat.cast_sub hq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at h'
  refine ⟨h',?_,?_⟩
  · simpa using factoredSupport (q:=q) (ps:=[2]) (by simp [h₂,Nat.prime_two])
  · simpa using factoredSupport (q:=q) (ps:=[5]) (by simp [h₅,show Nat.Prime 5 by decide])
lemma Good.hSupport (gq : Good q) {a:ℤ} (ha : Allowed q a) : Supported q a := by
  have hq : q.Prime := Fact.out
  have hq' : Supported q q := by
    simpa using factoredSupport (q:=q) (ps:=[q]) (by simp [hq,FiltQR])
  rcases ha with h|h|h|h
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  · rwa [h]
  rw [h,show (4:ℤ)=2*2 by decide]
  exact supportedMul (supportedMul gq.two gq.two) hq'
def chi (a b : V K) (r y z : ZMod q) : ZMod q :=
   (ev r a.x*ev r b.x+ev r a.y*ev r b.y*y)*
   (ev (1-r) a.x*ev (1-r) b.x*y+ev (1-r) a.y*ev (1-r) b.y+ev (1-r) a.z*ev (1-r) b.z*z)
def Check (a b : V K) (r y z : ZMod q) (l:ℕ) : Prop :=
  dot a b b=0 ∧ Allowed q (N a.x) ∧ Allowed q (N a.y) ∧ Allowed q (N a.z) ∧ Allowed q (N b.z) ∧
  r^2=r+1 ∧ r≠1-r ∧ ev r a.y≠0 ∧ ev r a.z=0 ∧ ev (1-r) a.z≠0 ∧
  ev r a.x+ev r a.y*y^2=0 ∧ ev (1-r) a.x*y^2+ev (1-r) a.y+ev (1-r) a.z*z^2=0 ∧
  chi a b r y z=l ∧ ¬FiltQR q l
instance (a b : V K) (r y z : ZMod q) (l:ℕ) : Decidable (Check a b r y z l) := by
  unfold Check;infer_instance
lemma orient (a b : ZMod q) (h : a^2=b^2) :
    ∃ e:ℤ, (e=1 ∨ e= -1) ∧ a=e*b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩
lemma excluded (gq : Good q) {a b : V K} {r y z : ZMod q} {l:ℕ}
    (h : Check a b r y z l) (s u:K) (hs : prim s)
    (hc : dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩=0) : False := by
  obtain ⟨hb,h₁,h₂,h₃,hw,hr,hne,hyr,hzr,hzs,ey,ez,hval,hbad⟩ := h
  have h₀ := congrArg (ev r) hc
  have h₀' := congrArg (ev (1-r)) hc
  rw [evDot hr] at h₀
  rw [evDot (evRoot hr)] at h₀'
  simp only [dot,E,evStar,sub_sub_cancel,hzr,zero_mul,add_zero] at h₀ h₀'
  have hrv : ev r 0=(0:ZMod q) := by simp [ev]
  have hsv : ev (1-r) 0=(0:ZMod q) := by simp [ev]
  rw [hrv] at h₀
  rw [hsv] at h₀'
  have hv : ev (1-r) s ^ 2 = (ev r s*y)^2 := by
    apply mul_left_cancel₀ hyr
    linear_combination h₀-(ev r s)^2*ey
  have hX : ev r s≠0 := by
    intro h
    apply hs.eval hne
    exact ⟨h,sq_eq_zero_iff.mp (by simpa [h] using hv)⟩
  have hw' : ev (1-r) u ^2=(ev r s*z)^2 := by
    apply mul_left_cancel₀ hzs
    linear_combination h₀'-(ev r s)^2*ez-ev (1-r) a.x*hv
  obtain ⟨e,he,hev⟩ := orient _ _ hv
  obtain ⟨f,hf,hew⟩ := orient _ _ hw'
  let d : V K := ⟨b.x,e*b.y,e*f*b.z⟩
  have hd : dot a d d=0 := by
    simp only [d,dot] at *
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> linear_combination hb
  have hs' : Supported q (N d.z) := by
    have t := gq.hSupport hw
    dsimp only [d]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simpa [N,norm_def] using t
  have sq := norm_square hd hc hs rfl gq.one gq.two gq.five
    ⟨gq.hSupport h₁,gq.hSupport h₂,gq.hSupport h₃⟩ hs'
  have eq : (N (dot a d ⟨s,star s,u⟩):ZMod q) = (e:ZMod q)*(ev r s)^2*chi a b r y z := by
    rw [evNorm hr,evDot hr,evDot (evRoot hr)]
    simp only [dot,E,d,evStar,sub_sub_cancel,evMul hr,evMul (evRoot hr),evCast,hzr,
      zero_mul,add_zero,hev,hew,chi]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> ring
  rw [eq,hval] at sq
  have he' : IsSquare (e:ZMod q) := by
    rcases he with rfl|rfl
    · simp
    · simpa using gq.one
  have hz : (e:ZMod q)≠0 := by rcases he with rfl|rfl <;> simp
  apply hbad
  rw [filtQR_ok]
  have H := sq.div (he'.mul (IsSquare.sq (ev r s)))
  rw [mul_comm (_ * _),mul_div_cancel_right₀ _ (mul_ne_zero hz (pow_ne_zero _ hX))] at H
  exact H
end A062693Local.Higher

namespace A062693Local.Higher
open QuadraticAlgebra Extra OMA.S_oeis_a062693
def tr (a:K) := 2*a.re+a.im
lemma trsq (s:K) : 0 ≤ tr (s^2) := by
  simp [tr,sq]
  nlinarith [sq_nonneg (2*s.re+s.im)]
lemma trmul {δ:K} (hd : 0<tr δ) (hn : 0 ≤ N δ) (u:K) : 0 ≤ tr (δ*u^2) := by
  have id : 4*tr δ*tr (δ*u^2) =
      (tr δ*tr u+5*δ.im*u.im)^2+20*N δ*u.im^2 := by
    simp [tr,sq,normEq];ring
  exact nonneg_of_mul_nonneg_right (by rw [id];positivity) (by positivity : 0 < 4*tr δ)
variable {q:ℕ} [Fact q.Prime]
lemma positive_split {r : ZMod q} (hr : r^2=r+1) (hne : r≠1-r)
    {π x:K} {C:ℤ} (hπ : N π=q) (hp : prim x) (hx : N x=q*C^2) :
    ∃ (δ : K) (j : ℤ) (u : K), (δ=π ∨ δ=star π) ∧
      (j=1 ∨ j= -1) ∧ x=(j:K)*(δ*u^2) := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ (show (N x:ZMod q)=0 by rw [hx];simp)
  have hd : N δ=q := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hπ)
  have hq : q.Prime := Fact.out
  have h0 : (q:ℤ)≠0 := by exact_mod_cast hq.ne_zero
  have hy' : prim y := prim_mul (x:=δ) (by rwa [←hy])
  rw [hy,N,map_mul] at hx
  change N δ*N y=_ at hx
  rw [hd] at hx
  obtain ⟨j,hj,u,hu⟩ := sq_unit hy' (mul_left_cancel₀ h0 hx)
  refine ⟨δ,j,u,hδ,hj,?_⟩
  rw [hy,hu];ring
lemma aligned {r : ZMod q} (hr : r^2=r+1) (hne : r≠1-r)
    {π a b:K} {C D:ℤ} (hπ : N π=q) (ht : 0<tr π)
    (ha : prim a) (hb : prim b) (hs : 0 < tr a*tr b)
    (hx : N a=C^2) (hy : N b=q*D^2) :
    ∃ (δ : K) (j : ℤ) (s u : K), (δ=π ∨ δ=star π) ∧
      (j=1 ∨ j= -1) ∧ a=(j:K)*s^2 ∧ b=(j:K)*(δ*u^2) ∧ prim s := by
  obtain ⟨δ,k,u,hδ,hk,he⟩ := positive_split hr hne hπ hb hy
  obtain ⟨j,hj,s,hf⟩ := sq_unit ha hx
  have hd : 0<tr δ ∧ 0 ≤ N δ := by
    have hnn : 0 ≤ N π := by rw [hπ];positivity
    rcases hδ with rfl|rfl
    · exact ⟨ht,hnn⟩
    · exact ⟨by simp [tr] at *;omega,by rw [N,QuadraticAlgebra.norm_star];exact hnn⟩
  have hprim : prim s := by
    rw [hf,sq] at ha
    exact prim_mul (prim_mul ha)
  have eq : j=k := by
    rw [hf,he] at hs
    have non := mul_nonneg (trsq s) (trmul hd.1 hd.2 u)
    have neg (x:K) : tr (-x)= -tr x := by simp [tr];ring
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
    all_goals simp [neg] at hs;linarith
  rw [←eq] at he
  exact ⟨δ,j,s,u,hδ,hj,hf,he,hprim⟩
def cF (δ:K) : V K := ⟨g 2 (-1),g 0 1,-(2*δ)⟩
def cG (δ:K) : V K := ⟨g 1 1,g 0 (-1),-δ⟩
def Block (a:V K) := ∀ s u:K, prim s → dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩ ≠ 0
lemma block (gq : Good q) {a : V K} (b : V K) (r y z : ZMod q) (l:ℕ)
    (h : Check a b r y z l) : Block a := fun s u hs hc ↦ excluded gq h s u hs hc
theorem close {r : ZMod q} (hr : r^2=r+1) (hne : r≠1-r)
    {π:K} (hπ : N π=q) (ht : 0<tr π)
    (hf : Block (cF π)) (hf' : Block (cF (star π)))
    (hg : Block (cG π)) (hg' : Block (cG (star π)))
    (hs : Squarefree (2*q)) (h₂ : ¬2∣q) (hc : (q:ZMod 8)=1)
    (hlen : ((filtered (5*q) [5,q] true).erase (1,5)).length < 8) :
    Module.finrank ℤ (curve (5*q)).Point < 3 := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=5*q) (by positivity) (ps:=[5,q])
    (by simp [hq,show Nat.Prime 5 by decide]) (by simp) true 1 5 (by decide) ?_) hlen
  intro sol
  obtain ⟨x,y,d,e,hF,hG,hp,h⟩ := project hq hs h₂ hc sol
  have hs : 0<tr (F x y)*tr (G x y) := by
    simp [tr,F,G,normEq] at hp ⊢;nlinarith
  rcases h with h|h
  · obtain ⟨δ,j,s,u,hδ,hj,he,hu,hP⟩ := aligned hr hne hπ ht hF hG hs h.1 h.2
    have heq : g 2 (-1)*F x y+g 0 1*star (F x y)=2*G x y := by
      ext <;> simp [F,G] <;> ring
    rw [he,hu] at heq
    apply (hδ.elim (fun e ↦ e ▸ hf) (fun e ↦ e ▸ hf')) s u hP
    simp only [cF,dot]
    rcases hj with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
      star_pow] at heq
    · linear_combination heq
    · linear_combination -heq
  · rw [mul_comm] at hs
    obtain ⟨δ,j,s,u,hδ,hj,he,hu,hP⟩ := aligned hr hne hπ ht hG hF hs h.2 h.1
    have heq : g 1 1*G x y+g 0 (-1)*star (G x y)=F x y := by
      ext <;> simp [F,G]
      ring
    rw [he,hu] at heq
    apply (hδ.elim (fun e ↦ e ▸ hg) (fun e ↦ e ▸ hg')) s u hP
    simp only [cG,dot]
    rcases hj with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
      star_pow] at heq
    · linear_combination heq
    · linear_combination -heq
end A062693Local.Higher

namespace A062693Local.Higher
open Extra.Multi OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank3805 : Module.finrank ℤ (curve 3805).Point < 3 := by
  let _ : Fact (Nat.Prime 761) := ⟨by decide +kernel⟩
  have gq : Good 761 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine close (q:=761) (π:=g 25 8) (r:=92) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact block gq ⟨g 8 9,g 0 1,g 0 1⟩ 92 222 13 151 (by decide +kernel)
  · exact block gq ⟨g 6 3,g 2 (-5),g 0 1⟩ 670 586 223 114 (by decide +kernel)
  · exact block gq ⟨g 4 3,g 0 5,g 0 1⟩ 92 705 278 518 (by decide +kernel)
  · exact block gq ⟨g 7 2,g 2 6,g 0 1⟩ 670 123 207 424 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank15005 : Module.finrank ℤ (curve 15005).Point < 3 := by
  let _ : Fact (Nat.Prime 3001) := ⟨by decide +kernel⟩
  have gq : Good 3001 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine close (q:=3001) (π:=g 49 24) (r:=123) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact block gq ⟨g 9 1,g 1 (-3),g 1 (-1)⟩ 123 1185 1353 2582 (by decide +kernel)
  · exact block gq ⟨g 2 (-5),g 2 5,g 0 1⟩ 2879 1374 123 604 (by decide +kernel)
  · exact block gq ⟨g 0 7,g 0 5,g 0 1⟩ 123 428 952 1261 (by decide +kernel)
  · exact block gq ⟨g 8 3,g 0 9,g 0 1⟩ 2879 1707 905 1605 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank15605 : Module.finrank ℤ (curve 15605).Point < 3 := by
  let _ : Fact (Nat.Prime 3121) := ⟨by decide +kernel⟩
  have gq : Good 3121 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine close (q:=3121) (π:=g 73 96) (r:=812) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact block gq ⟨g 1 (-7),g 1 5,g 1 (-1)⟩ 812 2561 864 1552 (by decide +kernel)
  · exact block gq ⟨g 4 (-7),g 4 1,g 0 1⟩ 2310 2235 1154 1020 (by decide +kernel)
  · exact block gq ⟨g 3 8,g 0 4,g 0 1⟩ 812 716 552 2834 (by decide +kernel)
  · exact block gq ⟨g 5 (-8),g 4 (-8),g 0 1⟩ 2310 2175 1170 2713 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank19405 : Module.finrank ℤ (curve 19405).Point < 3 := by
  let _ : Fact (Nat.Prime 3881) := ⟨by decide +kernel⟩
  have gq : Good 3881 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine close (q:=3881) (π:=g 69 80) (r:=1406) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact block gq ⟨g 1 (-9),g 1 (-5),g 1 (-1)⟩ 1406 2679 1702 3588 (by decide +kernel)
  · exact block gq ⟨g 8 (-1),g 4 (-7),g 0 1⟩ 2476 2270 1706 3875 (by decide +kernel)
  · exact block gq ⟨g 6 5,g 2 (-1),g 0 1⟩ 1406 832 766 1096 (by decide +kernel)
  · exact block gq ⟨g 6 (-9),g 2 (-7),g 0 1⟩ 2476 2104 1704 2829 (by decide +kernel)
def dozen : List ℕ := [6198, 9118, 9143, 10518, 14719, 15293, 15558, 15742, 16639, 18343, 18599, 19711]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reduction12 (remaining : ∀ n ∈ dozen, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply reduction16
  intro n hn
  have h : n ∈ dozen ∨ n=3805 ∨ n=15005 ∨ n=15605 ∨ n=19405 := by
    have H : ∀ n ∈ analytic, n ∈ dozen ∨ n=3805 ∨ n=15005 ∨ n=15605 ∨ n=19405 := by decide +kernel
    exact H n hn
  rcases h with h|rfl|rfl|rfl|rfl
  · exact remaining n h
  · exact rank3805.ne
  · exact rank15005.ne
  · exact rank15605.ne
  · exact rank19405.ne
end A062693Local.Higher

/- Real quadratic orders with a generator of trace zero. -/
namespace A062693Local.Radical
open QuadraticAlgebra
abbrev K (D : ℤ) := QuadraticAlgebra ℤ D 0
variable {D:ℤ}
def g (a b : ℤ) : K D := ⟨a,b⟩
abbrev N (x : K D) : ℤ := QuadraticAlgebra.norm x
def prim (x : K D) := IsCoprime x.re x.im
@[simp] lemma gre (a b : ℤ) : (g (D:=D) a b).re=a := rfl
@[simp] lemma gim (a b : ℤ) : (g (D:=D) a b).im=b := rfl
lemma normEq (x:K D) : N x=x.re^2-D*x.im^2 := by
  rw [N,norm_def];ring
lemma conjugate (x:K D) : x*star x=(N x:K D) := by
  ext <;> simp [N,norm_def] <;> ring
def ev {R : Type} [CommRing R] (r : R) (x : K D) := (x.re:R)+x.im*r
lemma evMul {R : Type} [CommRing R] {r : R} (hr : r^2=D) (x y : K D) :
    ev r (x*y)=ev r x*ev r y := by
  simp [ev]
  linear_combination -(x.im:R)*y.im*hr
@[simp] lemma evAdd {R : Type} [CommRing R] (r : R) (x y : K D) :
    ev r (x+y)=ev r x+ev r y := by simp [ev]; ring
@[simp] lemma evSub {R : Type} [CommRing R] (r : R) (x y : K D) :
    ev r (x-y)=ev r x-ev r y := by simp [ev]; ring
@[simp] lemma evNeg {R : Type} [CommRing R] (r : R) (x : K D) :
    ev r (-x) = -ev r x := by simp [ev]; ring
@[simp] lemma evCast {R : Type} [CommRing R] (r : R) (n:ℤ) :
    ev r (n:K D)=(n:R) := by simp [ev]
@[simp] lemma evTwo {R : Type} [CommRing R] (r : R) : ev r (2:K D)=2 := by simp [ev]
lemma evStar {R : Type} [CommRing R] (r : R) (x : K D) :
    ev r (star x)=ev (-r) x := by simp [ev]
lemma evRoot {R : Type} [CommRing R] {r : R} (hr : r^2=D) :
    (-r)^2=D := by linear_combination hr
lemma evNorm {R : Type} [CommRing R] {r : R} (hr : r^2=D) (x : K D) :
    (N x:R)=ev r x*ev (-r) x := by
  rw [←evStar,←evMul hr,conjugate,evCast]
lemma extractRoot {p : ℕ} [Fact p.Prime] {x : K D} (hx : (N x:ZMod p)=0)
    (h : ¬((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0)) :
    ∃ r : ZMod p, r^2=D ∧ ev r x=0 := by
  rw [normEq] at hx
  push_cast at hx
  have hi : (x.im:ZMod p)≠0 := by
    intro h₀
    exact h ⟨sq_eq_zero_iff.mp (by simpa [h₀] using hx),h₀⟩
  refine ⟨-(x.re:ZMod p)/x.im,?_,?_⟩
  · field_simp
    linear_combination hx
  · unfold ev;field_simp;ring
lemma prim.ne_zero {x : K D} (h : prim x) {p : ℕ} [Fact p.Prime] :
    ¬ ((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0) := by
  obtain ⟨a,b,he⟩ := h
  rintro ⟨h₁,h₂⟩
  have H := congrArg (fun z:ℤ ↦ (z:ZMod p)) he
  simp [h₁,h₂] at H
lemma prim.eval {x : K D} (h : prim x) {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hne : r≠ -r) : ¬(ev r x=0 ∧ ev (-r) x=0) := by
  rintro ⟨h₁,h₂⟩
  unfold ev at h₁ h₂
  have hi := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(-r))=0 by linear_combination h₁-h₂)).resolve_right
      (sub_ne_zero.mpr hne)
  exact h.ne_zero ⟨by simpa [hi] using h₁,hi⟩
open QuadraticAlgebra
lemma prim_mul {x y : K D} (h : prim (x*y)) : prim y := by
  obtain ⟨c,d,e⟩ := h
  refine ⟨c*x.re+d*x.im, c*D*x.im+d*x.re,?_⟩
  simp only [re_mul,im_mul] at e
  linear_combination e
lemma clear {p : ℕ} [Fact p.Prime] {r : ZMod p} (hne : r≠ -r)
    {x : K D} (h : ev r x=0) (h' : ev (-r) x=0) : ∃ y : K D, x=(p:K D)*y := by
  unfold ev at h h'
  have e := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(-r))=0 by linear_combination h-h')).resolve_right
      (sub_ne_zero.mpr hne)
  have f : (x.re:ZMod p)=0 := by simpa [e] using h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp f
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact ⟨g a b,by ext <;> simp [ha,hb]⟩
lemma coord_cancel {p : ℤ} {x y : K D} (hp : p≠0) (h : (p:K D)*x=(p:K D)*y) : x=y := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp at hre him
  exact QuadraticAlgebra.ext (hre.resolve_right hp) (him.resolve_right hp)
lemma split {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^2=D) (hne : r≠ -r)
    {π x : K D} (hπ : N π=p) (hx : (N x:ZMod p)=0) :
    ∃ δ y : K D, (δ=π ∨ δ=star π) ∧ x=δ*y := by
  have e : ev r x * ev (-r) x=0 := by rwa [← evNorm hr]
  have f : ev r π * ev (-r) π=0 := by rw [←evNorm hr,hπ];simp
  have h : ∃ δ : K D, (δ=π ∨ δ=star π) ∧ ∃ y:K D, x*star δ=(p:K D)*y := by
    rcases mul_eq_zero.mp e with ha|ha <;> rcases mul_eq_zero.mp f with hb|hb
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [evMul (evRoot hr),evStar,neg_neg,hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [star_star,evMul (evRoot hr),hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [star_star,evMul hr,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,evStar,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
  obtain ⟨δ,hδ,y,hy⟩ := h
  have hd : N δ=p := hδ.elim (fun h ↦ h ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star]; exact hπ)
  refine ⟨δ,y,hδ,?_⟩
  have hp : Nat.Prime p := Fact.out
  apply coord_cancel (p:=(p:ℤ)) (by exact_mod_cast hp.ne_zero)
  calc
    _ = δ*(x*star δ) := by rw [←hd,←conjugate];ring
    _ = _ := by rw [hy];push_cast;ring
open A062693Local.Higher (V dot partner det gram gram_instance many)
variable {R : Type} [CommRing R]
def E {S : Type} [CommRing S] (r : S) (x:V (K D)) := V.mk (ev r x.x) (ev r x.y) (ev r x.z)
lemma evDot {r:R} (hr : r^2=D) (a b c:V (K D)) :
    ev r (dot a b c)=dot (E r a) (E r b) (E r c) := by
  simp only [dot,E,evAdd,evMul hr]
lemma evPartner {r:R} (hr : r^2=D) (a b c h:V (K D)) :
    ev r (partner a b c h)=partner (E r a) (E r b) (E r c) (E r h) := by
  simp only [partner,evMul hr,evSub,evTwo,evDot hr,E]
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime]
lemma interpolate {r : ZMod p} (h : r ≠ -r) (x y : ZMod p) :
    ∃ z:K D, ev r z=x ∧ ev (-r) z=y := by
  let b := (x-y)/(r-(-r))
  have hb : b*(r-(-r))=x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨g (x-b*r).val b.val, ?_,?_⟩
  · simp [ev]
  · simp [ev]
    linear_combination -hb
lemma interpolateV {r : ZMod p} (h : r ≠ -r) (x y : V (ZMod p)) :
    ∃ z:V (K D), E r z=x ∧ E (-r) z=y := by
  obtain ⟨a,ha,ha'⟩ := interpolate h x.x y.x
  obtain ⟨b,hb,hb'⟩ := interpolate h x.y y.y
  obtain ⟨c,hc,hc'⟩ := interpolate h x.z y.z
  exact ⟨⟨a,b,c⟩,by simp [E,ha,hb,hc],by simp [E,ha',hb',hc']⟩
lemma simple {r : ZMod p} (hr : r^2=D) (h2 : (2:ZMod p)≠0) (h5 : (D:ZMod p)≠0) : r≠ -r := by
  intro he
  have hh := (mul_eq_zero.mp (show (2:ZMod p)*r=0 by linear_combination he)).resolve_left h2
  simp [hh,h5.symm] at hr
lemma splitPartner {a b c : V (K D)}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0) (h5 : (D:ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    {r:ZMod p} (hr : r^2=D) :
    ∃ h:V (K D), (N (partner a b c h):ZMod p)≠0 := by
  have G (t:ZMod p) (ht:t^2=D) :
      ∃ h:V (ZMod p), partner (E t a) (E t b) (E t c) h≠0 := by
    have au (x:K D) (h : (N x:ZMod p)≠0) : ev t x≠0 :=
      left_ne_zero_of_mul (by rw [← evNorm ht];exact h : ev t x * ev (-t) x≠0)
    apply gram_instance h2
    · exact ⟨au _ ha.1,au _ ha.2.1,au _ ha.2.2⟩
    · rw [←evDot ht,hb];simp [ev]
    · rw [←evDot ht,hc];simp [ev]
    · exact au _ hP
    · dsimp only [E]
      rw [hC,evStar]
      exact hX.eval (simple ht h2 h5)
  obtain ⟨u,hu⟩ := G _ hr
  obtain ⟨v,hv⟩ := G _ (evRoot hr)
  obtain ⟨h,h₁,h₂⟩ := interpolateV (simple hr h2 h5) u v
  refine ⟨h,?_⟩
  rw [evNorm hr,evPartner hr,evPartner (evRoot hr),h₁,h₂]
  exact mul_ne_zero hu hv
lemma inertPartner {a b c : V (K D)}
    (hL : (N (dot a b c):ZMod p)=0) (hb : dot a b b=0)
    (hP : (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    (hi : ¬ ∃ r:ZMod p, r^2=D) :
    ∃ h:V (K D), (N (partner a b c h):ZMod p)≠0 := by
  have red {x:K D} (h : (N x:ZMod p)=0) :
      (x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0 := by
    by_contra hh
    obtain ⟨r,hr,_⟩ := extractRoot h hh
    exact hi ⟨r,hr⟩
  have cx : (N c.x:ZMod p)≠0 := fun h ↦ hX.ne_zero (red h)
  have cy : (N c.y:ZMod p)≠0 := by rw [hC,N,QuadraticAlgebra.norm_star];exact cx
  have xy : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 := by
    by_contra! hx
    obtain ⟨hx₁,hx₂⟩ := red hx.1
    obtain ⟨hy₁,hy₂⟩ := red hx.2
    have eq : a.z*b.z*b.z = -(a.x*b.x*b.x+a.y*b.y*b.y) := by
      unfold dot at hb
      linear_combination hb
    apply mul_ne_zero (mul_ne_zero ha.2.2 hP) hP
    have h₀ : (N (a.z*b.z*b.z):ZMod p)=0 := by
      rw [eq,normEq]
      simp [hx₁,hx₂,hy₁,hy₂]
    simpa only [N,map_mul,Int.cast_mul] using h₀
  have G {u v w:K D} (hu : (N u:ZMod p)≠0) (hv : (N v:ZMod p)≠0) (hw : (N w:ZMod p)≠0) :
      (N (a.x*a.y*a.z*(2*(u*v)*(u*w)-u*dot a b c)):ZMod p)≠0 := by
    obtain ⟨h₁,h₂⟩ := red hL
    have he : (N (2*(u*v)*(u*w)-u*dot a b c):ZMod p) =
        (N (2*(u*v)*(u*w)):ZMod p) := by
      rw [normEq,normEq]
      simp only [re_sub,im_sub,re_mul,im_mul]
      push_cast
      simp [h₁,h₂]
    rw [N,map_mul,Int.cast_mul]
    refine mul_ne_zero ?_ ?_
    · rw [map_mul,map_mul,Int.cast_mul,Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero ha.1 ha.2.1) ha.2.2
    · change (N _:ZMod p)≠0
      rw [he,N,map_mul,map_mul,map_mul,map_mul]
      have hn2 : (N (2:K D):ZMod p)≠0 := by
        rw [show N (2:K D)=(2:ℤ)^2 by simp [normEq]]
        rw [Int.cast_pow,Int.cast_ofNat]
        exact pow_ne_zero _ h2
      simp only [Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero hn2 (mul_ne_zero hu hv)) (mul_ne_zero hu hw)
  rcases xy with h|h
  · exact ⟨⟨1,0,0⟩, by simpa [partner,dot] using G ha.1 h cx⟩
  · exact ⟨⟨0,1,0⟩, by simpa [partner,dot] using G ha.2.1 h cy⟩
open A062693Local.Extra A062693Local.Extra.Multi
variable {q:ℕ} [Fact q.Prime]
lemma norm_square {a b c : V (K D)}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x)
    (hm : IsSquare (-1:ZMod q))
    (h₂ : Supported q 2) (h₅ : Supported q D)
    (ha : Supported q (N a.x) ∧ Supported q (N a.y) ∧ Supported q (N a.z))
    (hw : Supported q (N b.z)) :
    IsSquare (N (dot a b c):ZMod q) := by
  apply many _ hm
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using h₂ p hp hn
    have hs : (D:ZMod p)≠0 := by simpa using h₅ p hp hn
    have hk := And.intro (ha.1 p hp hn) (And.intro (ha.2.1 p hp hn) (ha.2.2 p hp hn))
    have hv : ∃ h:V (K D), (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=D
      · obtain ⟨r,hr⟩ := h
        exact splitPartner hb hc (hw p hp hn) hX hC ht hs hk hr
      · exact inertPartner hL hb (hw p hp hn) hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨N (partner a b c v),?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
    exact IsSquare.sq _
  exact ⟨N (dot a b c), IsSquare.mul_self _, hL⟩
end A062693Local.Radical

namespace A062693Local.Radical
open QuadraticAlgebra
variable {D:ℤ}
lemma dmul {k u v:ℤ} (h : IsCoprime u v)
    (hp : k∣u^2+D*v^2) (hq : k∣2*u*v) : k∣2*D := by
  have h' : IsCoprime k v := by
    have hh : IsCoprime (u^2+D*v^2) v := by
      rw [sq v,←mul_assoc]
      exact h.pow_left.add_mul_right_left (D*v)
    exact hh.of_isCoprime_of_dvd_left hp
  have hd : k∣2*u := h'.dvd_of_dvd_mul_right hq
  have hv : k∣2*D*v^2 := by
    rw [show 2*D*v^2=2*(u^2+D*v^2)-u*(2*u) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hp 2) (dvd_mul_of_dvd_right hd u)
  exact h'.pow_right.dvd_of_dvd_mul_right hv
lemma strip {x:K D} {k u v:ℤ} (hd : Prime D) (h : IsCoprime u v)
    (he : (g u v : K D)^2=(k:K D)*x) :
    ∃ (j:ℤ) (s:K D), j∣2 ∧ prim s ∧ s^2=(j:K D)*x := by
  have hp := congrArg QuadraticAlgebra.re he
  have hq := congrArg QuadraticAlgebra.im he
  simp [sq] at hp hq
  have hr : u^2+D*v^2=k*x.re := by linear_combination hp
  have hk : k∣2*D := dmul h ⟨_,hr⟩ ⟨x.im,by linear_combination hq⟩
  obtain ⟨w,hw⟩ := hk
  rcases hd.dvd_mul.mp (show D∣k*w by rw [←hw];exact dvd_mul_left _ _) with ⟨l,hl⟩|⟨l,hl⟩
  · have hj : l∣2 := by
      refine ⟨w,mul_left_cancel₀ hd.ne_zero ?_⟩
      rw [hl] at hw
      linear_combination hw
    have hu : D∣u := hd.dvd_of_dvd_pow (n:=2) (by
      rw [show u^2=k*x.re-D*v^2 by linear_combination hr,hl]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _))
    obtain ⟨t,ht⟩ := hu
    refine ⟨l,g v t,hj,?_,?_⟩
    · exact h.symm.of_isCoprime_of_dvd_right (show t∣u by rw [ht];exact dvd_mul_left _ _)
    apply coord_cancel hd.ne_zero
    rw [←mul_assoc,←Int.cast_mul,←hl,←he,ht]
    ext <;> simp [sq] <;> ring
  · have hj : k∣2 := by
      refine ⟨l,mul_left_cancel₀ hd.ne_zero ?_⟩
      rw [hl] at hw
      linear_combination hw
    exact ⟨k,g u v,hj,h,he⟩
lemma extracted {x:K D} {c:ℤ} (hd : Prime D) (hp : prim x) (hn : N x=c^2) :
    ∃ (j:ℤ) (s:K D), j∣2 ∧ prim s ∧ s^2=(j:K D)*x := by
  by_cases hy : x.im=0
  · obtain ⟨a,b,h⟩ := hp
    rw [hy,mul_zero,add_zero] at h
    have hu : IsUnit x.re := isUnit_of_dvd_one ⟨a,by rw [mul_comm,h]⟩
    refine ⟨x.re,1,hu.dvd,⟨1,0,by simp⟩,?_⟩
    ext <;> simp [hy]
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  obtain ⟨d,u,v,hd',h,he,hf⟩ := Higher.normalize (x.re+c) x.im hy
  rw [normEq] at hn
  have eq : (u^2+D*v^2)*x.im=(2*u*v)*x.re := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    have e : ((x.re+c)^2+D*x.im^2)*x.im=(2*(x.re+c)*x.im)*x.re := by
      linear_combination -x.im*hn
    rw [he,hf] at e
    rw [hf]
    convert e using 1 <;> ring
  obtain ⟨a,b,hab⟩ := hp
  let k := a*(u^2+D*v^2)+b*(2*u*v)
  have h₁ : u^2+D*v^2=k*x.re := by
    unfold k
    linear_combination -(u^2+D*v^2)*hab+b*eq
  have h₂ : 2*u*v=k*x.im := by
    unfold k
    linear_combination -(2*u*v)*hab-a*eq
  apply strip (k:=k) hd h
  ext <;> simp [sq]
  · linear_combination h₁
  · linear_combination h₂
def M (x:K D) : ℤ := if x.re%2=1 then 1 else 2
lemma parity {x:K D} (hod : D%2=1) (hn : N x%2=1) : (x.re+x.im)%2=1 := by
  have e : N x=x.re^2-D*x.im^2 := normEq _
  rw [e,sq,sq] at hn
  rw [Int.sub_emod,Int.mul_emod x.re,Int.mul_emod D,Int.mul_emod x.im,hod] at hn
  rcases Int.emod_two_eq_zero_or_one x.re with hx|hx <;>
    rcases Int.emod_two_eq_zero_or_one x.im with hy|hy <;> rw [hx,hy] at hn <;> omega
lemma canon {x:K D} {c:ℤ} (hd : Prime D) (hod : D%2=1)
    (hp : prim x) (hn : N x=c^2) (ho : N x%2=1) :
    ∃ (j:ℤ) (s:K D), (j=1 ∨ j= -1) ∧ prim s ∧ (M x:K D)*x=(j:K D)*s^2 := by
  obtain ⟨k,s,hk,hs,he⟩ := extracted hd hp hn
  have hj : k=1 ∨ k= -1 ∨ k=2 ∨ k= -2 := by
    have h : |k|≤2 := Int.le_of_dvd (by decide) ((abs_dvd_self k).trans hk)
    rw [abs_le] at h
    obtain ⟨_,_⟩ := h
    revert hk;interval_cases k <;> decide
  have hx := parity hod ho
  have him : 2*(s.re*s.im)=k*x.im := by
    have h := congrArg QuadraticAlgebra.im he
    simp [sq] at h
    linear_combination h
  have h₂ (ht : k=2 ∨ k= -2) : M x=2 := by
    have re : s.re*s.re +D*(s.im*s.im) = k*x.re := by
      have h := congrArg QuadraticAlgebra.re he
      simp [sq] at h
      linear_combination h
    have hm : (s.re*s.re +D*(s.im*s.im))%2=0 := by
      rw [re];rcases ht with h|h <;> rw [h] <;> omega
    have no : ¬(s.re%2=0 ∧ s.im%2=0) := by
      rintro ⟨hr,hi⟩
      have h := hs.ne_zero (p:=2)
      apply h
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega),
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)⟩
    have odd : (s.re*s.im)%2=1 := by
      rw [Int.add_emod,Int.mul_emod s.re,Int.mul_emod D,Int.mul_emod s.im,hod] at hm
      rw [Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one s.re with hr|hr <;>
        rcases Int.emod_two_eq_zero_or_one s.im with hi|hi <;>
          rw [hr,hi] at hm ⊢ <;> omega
    unfold M
    rcases ht with h|h <;> rw [h] at him <;> split <;> omega
  rcases hj with h|h|h|h
  · rw [h] at him he
    have hm : M x=1 := by unfold M;split <;> omega
    exact ⟨1,s,Or.inl rfl,hs,by rw [hm,he];simp⟩
  · rw [h] at him he
    have hm : M x=1 := by unfold M;split <;> omega
    exact ⟨-1,s,Or.inr rfl,hs,by rw [hm,he];simp⟩
  · exact ⟨1,s,Or.inl rfl,hs,by rw [h₂ (Or.inl h),he,h];simp⟩
  · exact ⟨-1,s,Or.inr rfl,hs,by rw [h₂ (Or.inr h),he,h];simp⟩
end A062693Local.Radical

namespace A062693Local.Radical
open Extra
open Higher (cancel_power halves_split)
variable {D q:ℕ}
lemma xz_cp {x y z t:ℕ} (hd : D.Prime) (hq : q.Prime)
    (e : x^2=D*y^2+q*t^2) (f : z^2=x^2+q*t^2) (pr : PrimN x y z t) :
    x.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp px pz
  have d₁ : p*p ∣ x^2 := by rw [sq];exact mul_dvd_mul px px
  have d₂ : p*p ∣ z^2 := by rw [sq];exact mul_dvd_mul pz pz
  have dt : p*p ∣ q*t^2 := (Nat.dvd_add_iff_right d₁).mpr (by rwa [←f])
  have pt := cancel_power hq.prime.squarefree hp dt
  have py := cancel_power hd.prime.squarefree hp ((Nat.dvd_add_iff_left dt).mpr
    (show p*p∣D*y^2+q*t^2 by rwa [←e]))
  exact pr _ hp ⟨px,py,pz,pt⟩
lemma xz_parity {x y z t:ℕ} (hd : (D:ZMod 4)=3) (hq : (q:ZMod 4)=1)
    (e : x^2=D*y^2+q*t^2) (f : z^2=x^2+q*t^2) (pr : x.Coprime z) :
    x%2=0 ∧ z%2=1 ∧ y%2=1 := by
  have he := congrArg (fun i:ℕ ↦ (i:ZMod 4)) e
  have hf := congrArg (fun i:ℕ ↦ (i:ZMod 4)) f
  push_cast at he hf
  rw [hd,hq,one_mul] at he
  rw [hq,one_mul] at hf
  have test : ∀ X Y Z T:ZMod 4, X^2=3*Y^2+T^2 → Z^2=X^2+T^2 →
      X.val%2=0 ∧ Z.val%2=1 ∧ Y.val%2=1 ∨ X.val%2=0 ∧ Z.val%2=0 := by decide +kernel
  have ht := test _ _ _ _ he hf
  simp only [ZMod.val_natCast] at ht
  rcases ht with ht|ht
  · omega
  have : 2∣x.gcd z := Nat.dvd_gcd (by omega) (by omega)
  rw [pr.gcd_eq_one] at this;omega
lemma raw (hd : D.Prime) (hq : q.Prime) (hd₄ : (D:ZMod 4)=3) (hq₄ : (q:ZMod 4)=1)
    (sol : Sol (D*q) D 1) :
    ∃ A B U Y a b:ℤ, IsCoprime A B ∧ U%2=1 ∧ Y%2=1 ∧ A%2=1 ∧ B%2=1 ∧
    A=q*a^2 ∧ B=b^2 ∧ 2*U=A-3*B ∧ U^2-D*Y^2=2*B^2 := by
  have h₁ := hd.pos
  have h₂ := hq.pos
  have k : third (D*1) (1*1)=1*D := by simp [third]
  obtain ⟨x,y,z,t,e,f,pr⟩ := scale (a:=1) (b:=D) (c:=1) (r:=q)
    (by simpa only [mul_one] using sol) (by simp) (by positivity) k
  simp only [one_mul] at e f
  have cp := xz_cp hd hq e f pr
  obtain ⟨hx,hz,hy⟩ := xz_parity hd₄ hq₄ e f cp
  have h : x≤z := by nlinarith [Nat.le_add_right (x^2) (q*t^2)]
  have hh : (z+x).Coprime (2*(z-x)) := by
    apply Nat.coprime_of_dvd
    intro p hp hk hl
    have h2 : p≠2 := by rintro rfl;omega
    have hdv : ¬p∣2 := fun hv ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv)
    have hc := (hp.dvd_mul.mp hl).resolve_left hdv
    have pz := (hp.dvd_mul.mp (show p∣2*z by rw [show 2*z=z+x+(z-x) by omega];exact dvd_add hk hc)).resolve_left hdv
    have px := (Nat.dvd_add_iff_right pz).mpr hk
    exact hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd px pz)
  have he : (z+x)*(z-x)=q*t^2 := by rw [←Nat.sq_sub_sq,f];omega
  obtain ⟨d,c,H⟩ := halves_split hq hh he
  have cp' : IsCoprime ((z:ℤ)+x) ((z:ℤ)-x) := by
    have hl := hh.of_dvd_right (dvd_mul_left _ _ : z-x∣2*(z-x))
    rw [←Nat.cast_sub h,←Nat.cast_add,Int.isCoprime_iff_nat_coprime];simpa only [Int.natAbs_natCast] using hl
  have ef : 2*(x:ℤ)^2-z^2=D*y^2 := by
    have e' : (x:ℤ)^2=D*y^2+q*t^2 := by exact_mod_cast e
    have f' : (z:ℤ)^2=x^2+q*t^2 := by exact_mod_cast f
    linear_combination e'-f'
  rcases H with ⟨hd,hc⟩|⟨hd,hc⟩
  · refine ⟨(z:ℤ)-x,(z:ℤ)+x,-2*x-z,y,c,d,cp'.symm,by omega,by omega,by omega,by omega,
        ?_,by exact_mod_cast hd,by omega,?_⟩
    · rw [←Nat.cast_sub h];exact_mod_cast hc
    · linear_combination ef
  · refine ⟨(z:ℤ)+x,(z:ℤ)-x,2*x-z,y,d,c,cp',by omega,by omega,by omega,by omega,
        by exact_mod_cast hd,?_,by omega,?_⟩
    · rw [←Nat.cast_sub h];exact_mod_cast hc
    · linear_combination ef
end A062693Local.Radical

namespace A062693Local.Radical
open QuadraticAlgebra
variable {D w:ℤ}
lemma tform {A B U Y:ℤ} (he : w^2-D=2) (hw : w%2=1) (cp : IsCoprime A B)
    (ho : U%2=1) (hy : Y%2=1) (hA : 2*U=A-3*B) (hn : U^2-D*Y^2=2*B^2) :
    ∃ t:K D, prim t ∧ N t=B^2 ∧ t.re%2=1 ∧ w*t.re-D*t.im=U := by
  have hym : (w*Y)%2=1 := by rw [Int.mul_emod,hw,hy];decide
  obtain ⟨z,v,hz,hv,hu⟩ : ∃ z v:ℤ, z^2=Y^2 ∧ v%2=0 ∧ U=2*v-w*z := by
    by_cases h : (U+w*Y)%4=0
    · exact ⟨Y,(U+w*Y)/2,rfl,by omega,by omega⟩
    · exact ⟨-Y,(U-w*Y)/2,neg_sq _,by omega,by rw [mul_neg];omega⟩
  let t : K D := g (w*v-z) v
  have ht : t.re%2=1 := by
    have hv' : (w*v)%2=0 := by rw [Int.mul_emod,hv];simp
    have hz' : z%2=1 := by rcases eq_or_eq_neg_of_sq_eq_sq _ _ hz with hh|hh <;> omega
    simp only [t,gre];omega
  have ht' : w*t.re-D*t.im=U := by
    simp only [t,gre,gim];linear_combination v*he-hu
  have hn' : N t=B^2 := by
    rw [←hz,hu] at hn
    simp only [normEq,t,gre,gim]
    have hh : 2*((w*v-z)^2-D*v^2-B^2)=0 := by
      linear_combination hn+(2*v^2-z^2)*he
    omega
  have hp : IsCoprime U (B^2) := by
    have h : IsCoprime (2*U) B := by rw [hA];simpa [sub_eq_add_neg] using cp.add_mul_right_left (-3)
    exact h.of_mul_left_right.pow_right
  rw [←ht',←hn',normEq] at hp
  obtain ⟨a,b,h⟩ := hp
  exact ⟨t,⟨a*w+b*t.re,-a*D-b*D*t.im,by linear_combination h⟩,hn',ht,ht'⟩
def transform (w σ:ℤ) (x:K D) := x+(σ:K D)*g w 1*star x
lemma transprim {x:K D} {σ:ℤ} (he : w^2-D=2) (hσ : σ=1 ∨ σ= -1)
    (hp : prim x) : prim (transform w σ x) := by
  obtain ⟨a,b,h⟩ := hp
  refine ⟨a*(σ*w-1)+b*σ,-a*σ*D-b*(1+σ*w),?_⟩
  rcases hσ with rfl|rfl <;> simp [transform] <;>
    linear_combination h+(a*x.re+b*x.im)*he
lemma posnorm {x:K D} {B b:ℤ} (hd : (D:ZMod 4)=3) (h : N x ^2=B^2)
    (hb : B=b^2) (ho : B%2=1) : N x=B := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact h
  rw [normEq,hb] at h
  have hh := congrArg (fun n:ℤ ↦ (n:ZMod 4)) h
  push_cast at hh
  rw [hd] at hh
  have aux : ∀ x y b:ZMod 4, x^2-3*y^2= -b^2 → (b^2).val=0 := by decide +kernel
  have tt := aux _ _ _ hh
  rw [←Int.cast_pow,←hb] at tt
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (ZMod.val_injective 4 (show (B:ZMod 4).val=(0:ZMod 4).val from tt))
  omega
lemma quad {A B U Y b:ℤ} (he : w^2-D=2) (hw : w%2=1) (hd : Prime D)
    (hd₄ : (D:ZMod 4)=3) (hd₂ : D%2=1)
    (cp : IsCoprime A B) (ho : U%2=1) (hy : Y%2=1)
    (hA : 2*U=A-3*B) (hn : U^2-D*Y^2=2*B^2) (hb : B=b^2) (hoB : B%2=1) :
    ∃ (x:K D) (σ:ℤ), (σ=1 ∨ σ= -1) ∧ prim x ∧ N x=B ∧
      prim (transform w σ x) ∧ N (transform w σ x)=A := by
  obtain ⟨t,ht,ht',ht₁,hu⟩ := tform he hw cp ho hy hA hn
  have hodd : N t%2=1 := by rw [ht',sq,Int.mul_emod,hoB];decide
  obtain ⟨σ,x,hσ,hx,hs⟩ := canon hd hd₂ ht ht' hodd
  rw [M,if_pos ht₁,Int.cast_one,one_mul] at hs
  have hh : N x=B := by
    apply posnorm hd₄ _ hb hoB
    rw [←ht',hs]
    rcases hσ with rfl|rfl <;> simp [N]
  refine ⟨x,σ,hσ,hx,hh,transprim he hσ hx,?_⟩
  rw [hs] at hu
  rw [←hu,←hh] at hA
  rcases hσ with rfl|rfl <;> simp [transform,normEq,sq] at hA ⊢ <;>
    linear_combination hA+(x.re^2-D*x.im^2)*he
end A062693Local.Radical

namespace A062693Local.Radical
open QuadraticAlgebra Extra
open Higher (V dot)
variable {q:ℕ} [Fact q.Prime] {D:ℤ}
def Allowed (q:ℕ) (a:ℤ) : Prop := a=1 ∨ a.natAbs.Prime ∧ FiltQR q a.natAbs
instance (q:ℕ) (a:ℤ) : Decidable (Allowed q a) := by unfold Allowed;infer_instance
structure Good (q:ℕ) (D:ℤ) : Prop where
  one : IsSquare (-1:ZMod q)
  two : Supported q 2
  rad : Supported q D
lemma hSupport {a:ℤ} (ha : Allowed q a) : Supported q a := by
  rcases ha with h|⟨hp,hf⟩
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  intro p hp' hn hh
  have h : p ∣ a.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp h] at hn
  exact hn ((filtQR_ok _).mp hf)
lemma Good.ofFinite (hn : FiltQR q (q-1)) (h₂ : Allowed q 2) (hd : Allowed q D) : Good q D := by
  have hq : q.Prime := Fact.out
  have h' := (filtQR_ok _).mp hn
  rw [Nat.cast_sub hq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at h'
  exact ⟨h',hSupport h₂,hSupport hd⟩
def chi (a b : V (K D)) (r y z : ZMod q) : ZMod q :=
   (ev r a.x*ev r b.x+ev r a.y*ev r b.y*y)*
   (ev (-r) a.x*ev (-r) b.x*y+ev (-r) a.y*ev (-r) b.y+ev (-r) a.z*ev (-r) b.z*z)
def Check (a b : V (K D)) (r y z : ZMod q) (l:ℕ) : Prop :=
  dot a b b=0 ∧ Allowed q (N a.x) ∧ Allowed q (N a.y) ∧ Allowed q (N a.z) ∧ Allowed q (N b.z) ∧
  r^2=D ∧ r≠ -r ∧ ev r a.y≠0 ∧ ev r a.z=0 ∧ ev (-r) a.z≠0 ∧
  ev r a.x+ev r a.y*y^2=0 ∧ ev (-r) a.x*y^2+ev (-r) a.y+ev (-r) a.z*z^2=0 ∧
  chi a b r y z=l ∧ ¬FiltQR q l
instance (a b : V (K D)) (r y z : ZMod q) (l:ℕ) : Decidable (Check a b r y z l) := by
  unfold Check;infer_instance
lemma orient (a b : ZMod q) (h : a^2=b^2) :
    ∃ e:ℤ, (e=1 ∨ e= -1) ∧ a=e*b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩
lemma excluded (gq : Good q D) {a b : V (K D)} {r y z : ZMod q} {l:ℕ}
    (h : Check a b r y z l) (s u:K D) (hs : prim s)
    (hc : dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩=0) : False := by
  obtain ⟨hb,h₁,h₂,h₃,hw,hr,hne,hyr,hzr,hzs,ey,ez,hval,hbad⟩ := h
  have h₀ := congrArg (ev r) hc
  have h₀' := congrArg (ev (-r)) hc
  rw [evDot hr] at h₀
  rw [evDot (evRoot hr)] at h₀'
  simp only [dot,E,evStar,neg_neg,hzr,zero_mul,add_zero] at h₀ h₀'
  have hrv : ev r (0:K D)=(0:ZMod q) := by simp [ev]
  have hsv : ev (-r) (0:K D)=(0:ZMod q) := by simp [ev]
  rw [hrv] at h₀
  rw [hsv] at h₀'
  have hv : ev (-r) s ^ 2 = (ev r s*y)^2 := by
    apply mul_left_cancel₀ hyr
    linear_combination h₀-(ev r s)^2*ey
  have hX : ev r s≠0 := by
    intro h
    apply hs.eval hne
    exact ⟨h,sq_eq_zero_iff.mp (by simpa [h] using hv)⟩
  have hw' : ev (-r) u ^2=(ev r s*z)^2 := by
    apply mul_left_cancel₀ hzs
    linear_combination h₀'-(ev r s)^2*ez-ev (-r) a.x*hv
  obtain ⟨e,he,hev⟩ := orient _ _ hv
  obtain ⟨f,hf,hew⟩ := orient _ _ hw'
  let d : V (K D) := ⟨b.x,e*b.y,e*f*b.z⟩
  have hd : dot a d d=0 := by
    simp only [d,dot] at *
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> linear_combination hb
  have hs' : Supported q (N d.z) := by
    have t := hSupport hw
    dsimp only [d]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simpa [N,norm_def] using t
  have sq := norm_square hd hc hs rfl gq.one gq.two gq.rad
    ⟨hSupport h₁,hSupport h₂,hSupport h₃⟩ hs'
  have eq : (N (dot a d ⟨s,star s,u⟩):ZMod q) = (e:ZMod q)*(ev r s)^2*chi a b r y z := by
    rw [evNorm hr,evDot hr,evDot (evRoot hr)]
    simp only [dot,E,d,evStar,neg_neg,evMul hr,evMul (evRoot hr),evCast,hzr,
      zero_mul,add_zero,hev,hew,chi]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> ring
  rw [eq,hval] at sq
  have he' : IsSquare (e:ZMod q) := by
    rcases he with rfl|rfl
    · simp
    · simpa using gq.one
  have hz : (e:ZMod q)≠0 := by rcases he with rfl|rfl <;> simp
  apply hbad
  rw [filtQR_ok]
  have H := sq.div (he'.mul (IsSquare.sq (ev r s)))
  rw [mul_comm (_ * _),mul_div_cancel_right₀ _ (mul_ne_zero hz (pow_ne_zero _ hX))] at H
  exact H
def Block (a:V (K D)) := ∀ s u:K D, prim s → dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩ ≠ 0
lemma block (gq : Good q D) {a : V (K D)} (b : V (K D)) (r y z : ZMod q) (l:ℕ)
    (h : Check a b r y z l) : Block a := fun s u hs hc ↦ excluded gq h s u hs hc
end A062693Local.Radical

namespace A062693Local.Radical
open QuadraticAlgebra
open Higher (dot V)
variable {D w σ:ℤ} {x y δ:K D}
lemma sameM (hd : D%2=1) (hw : w%2=1) (hσ : σ=1 ∨ σ= -1)
    (hx : N x%2=1) (hy : N y%2=1) (hδ : δ.re%2=0) (hn : N δ%2=1)
    (he : transform w σ x=δ*y) : M x=M y := by
  have h₁ := parity hd hx
  have h₂ := parity hd hy
  have h₃ := parity hd hn
  have h₄ : δ.im%2=1 := by omega
  have aux (a b:ℤ) (ha : a%2=1) : (a*b)%2=b%2 := by rw [Int.mul_emod,ha,one_mul];omega
  have aux' (a b:ℤ) (ha : a%2=0) : (a*b)%2=0 := by rw [Int.mul_emod,ha,zero_mul];decide
  have h : x.re+σ*(w*x.re-D*x.im)=δ.re*y.re+D*(δ.im*y.im) := by
    have h := congrArg QuadraticAlgebra.re he
    simp [transform] at h
    linear_combination h
  have hσ₁ : σ%2=1 := by omega
  have hv := congrArg (fun x:ℤ ↦ x%2) h
  rw [Int.add_emod,Int.add_emod (δ.re*y.re),aux _ _ hσ₁,aux' _ _ hδ,
    aux _ _ hd,aux _ _ h₄,Int.sub_emod,aux _ _ hw,aux _ _ hd] at hv
  unfold M
  split <;> split <;> omega
lemma rePositive (hd : 0<D) (hδ : 0<δ.re) (hn : 0 ≤ N δ) (u:K D) :
    0 ≤ (δ*u^2).re := by
  have id : δ.re*(δ*u^2).re=(δ.re*u.re+D*δ.im*u.im)^2+D*N δ*u.im^2 := by
    simp [normEq,sq];ring
  exact nonneg_of_mul_nonneg_right (by rw [id];positivity) hδ
def Seal (w:ℤ) (δ:K D) : Prop :=
  Block ⟨1,g w 1,-δ⟩ ∧ Block ⟨1,-g w 1,-δ⟩ ∧ Block ⟨1,-g w 1,δ⟩
lemma noConic {s u:K D} {j k:ℤ} (hw : 0<w) (he : w^2-D=2) (hd : 0<D)
    (hs : prim s) (hδ : 0<δ.re) (hn : 0 ≤ N δ) (guards : Seal w δ)
    (hσ : σ=1 ∨ σ= -1) (hj : j=1 ∨ j= -1) (hk : k=1 ∨ k= -1)
    (eq : transform w σ ((j:K D)*s^2)=δ*((k:K D)*u^2)) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := guards
  have h : s^2 + (σ:K D)*g w 1*star s^2= (j*k:K D)*δ*u^2 := by
    rcases hj with rfl|rfl <;> simp only [transform,Int.cast_neg, Int.cast_one,neg_mul,one_mul,
        star_neg,star_pow] at eq ⊢
    · linear_combination eq
    · linear_combination -eq
  have eq' : (j*k:K D)=1 ∨ (j*k:K D)= -1 := by
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> simp
  rcases hσ with rfl|rfl <;> rcases eq' with h'|h' <;>
    rw [h'] at h <;> simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul] at h
  · apply h₁ s u hs
    simp only [dot];linear_combination h
  · have hw' : 0 < (g (D:=D) w 1).re := hw
    have ha := rePositive hd hw' (by simp [normEq];omega) (star s)
    have hb := rePositive hd hδ hn u
    have hc : 0 < (s^2).re := by
      simp [sq]
      by_cases hz : s.re=0
      · have hi : s.im ≠ 0 := by
          intro hi
          obtain ⟨a,b,hv⟩ := hs
          simp [hz,hi] at hv
        nlinarith [mul_pos hd (mul_self_pos.mpr hi)]
      nlinarith [mul_self_pos.mpr hz,mul_nonneg hd.le (mul_self_nonneg s.im)]
    have hh := congrArg QuadraticAlgebra.re h
    rw [re_add,re_neg] at hh
    linarith
  · apply h₂ s u hs
    simp only [dot];linear_combination h
  · apply h₃ s u hs
    simp only [dot];linear_combination h
variable {q : ℕ} [Fact q.Prime]
lemma finish {r : ZMod q} (hr : r^2=D) (hne : r≠ -r)
    {π:K D} (hπ : N π=q) (hp : 0<π.re) (hπ' : π.re%2=0)
    (H : Seal w π) (H' : Seal w (star π))
    (hd : Prime D) (hd' : 0<D) (hod : D%2=1) (hoq : (q:ℤ)%2=1)
    (hw : 0<w) (hw' : w%2=1) (he : w^2-D=2)
    (hσ : σ=1 ∨ σ= -1) (hx : prim x) (hy : prim (transform w σ x))
    {a b:ℤ} (hx' : N x=b^2) (hy' : N (transform w σ x)=q*a^2)
    (ox : N x%2=1) (oy : N (transform w σ x)%2=1) : False := by
  obtain ⟨δ,y,hδ,ht⟩ := split hr hne hπ
    (show (N (transform w σ x):ZMod q)=0 by rw [hy'];simp)
  have h₁ : N δ=q ∧ 0<δ.re ∧ δ.re%2=0 ∧ Seal w δ := by
    rcases hδ with rfl|rfl
    · exact ⟨hπ,hp,hπ',H⟩
    · exact ⟨by rw [N,QuadraticAlgebra.norm_star];exact hπ,by simpa using hp,by simpa using hπ',H'⟩
  obtain ⟨hd₁,hd₂,hd₃,hseal⟩ := h₁
  rw [ht] at hy hy' oy
  have hδy : N (δ*y) = q*N y := by rw [N,map_mul];change N δ*N y=_;rw [hd₁]
  rw [hδy] at hy' oy
  have hq : q.Prime := Fact.out
  have hq' : (q:ℤ)≠0 := by exact_mod_cast hq.ne_zero
  have oy' : N y%2=1 := by rw [Int.mul_emod,hoq,one_mul] at oy;omega
  have hm := sameM hod hw' hσ ox oy' hd₃ (by rw [hd₁];exact hoq) ht
  obtain ⟨j,s,hj,hs,hs'⟩ := canon hd hod hx hx' ox
  obtain ⟨k,u,hk,_,hu⟩ := canon hd hod (prim_mul hy) (mul_left_cancel₀ hq' hy') oy'
  apply noConic (s:=s) (u:=u) hw he hd' hs hd₂ (by rw [hd₁];positivity) hseal hσ hj hk
  rw [←hs',←hu,←hm]
  have hl : transform w σ ((M x:K D)*x)=(M x:K D)*transform w σ x := by
    simp [transform,star_mul];ring
  rw [hl,ht];ring
open OMA.S_oeis_a062693 Extra
lemma rank {d:ℕ} (hd : d.Prime) (hd' : (d:ZMod 4)=3) (hq' : (q:ZMod 4)=1)
    (hd₂ : (d:ℤ)%2=1) (hq₂ : (q:ℤ)%2=1)
    {r : ZMod q} (hr : r^2=(d:ℤ)) (hne : r≠ -r)
    {π:K d} (hπ : N π=q) (hp : 0<π.re) (hπ' : π.re%2=0)
    (hw : 0<w) (hw' : w%2=1) (he : w^2-d=2)
    (H : Seal w π) (H' : Seal w (star π))
    (hlen : ((filtered (d*q) [d,q] true).erase (d,1)).length < 8) :
    Module.finrank ℤ (curve (d*q)).Point < 3 := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  have hdpos := hd.pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=d*q) (by positivity) (ps:=[d,q])
    (by simp [hd,hq]) (by simp) true d 1 (by simp [hd.ne_one]) ?_) hlen
  intro sol
  obtain ⟨A,B,U,Y,a,b,cp,ho,hy,oa,ob,ha,hb,hu,hn⟩ := raw hd hq hd' hq' sol
  have hD : Prime (d:ℤ) := Nat.prime_iff_prime_int.mp hd
  obtain ⟨x,σ,hσ,hx,hNX,ht,hNT⟩ := quad he hw' hD (by simpa using hd') hd₂ cp ho hy hu hn hb ob
  exact finish hr hne hπ hp hπ' H H' hD (by positivity) hd₂ hq₂ hw hw' he hσ hx ht
    (hNX.trans hb) (hNT.trans ha) (by rw [hNX];exact ob) (by rw [hNT];exact oa)
end A062693Local.Radical

namespace A062693Local.Radical
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank16639 : Module.finrank ℤ (curve 16639).Point < 3 := by
  let _ : Fact (Nat.Prime 2377) := ⟨by decide +kernel⟩
  have gq : Good 2377 7 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine rank (d:=7) (q:=2377) (π:=g 100 33) (w:=3) (r:=69)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · refine ⟨?_,?_,?_⟩
    · exact block gq ⟨g 4 (-1),g 2 5,g 0 1⟩ 69 883 931 730 (by decide +kernel)
    · exact block gq ⟨g 7 4,g 2 1,g 1 0⟩ 69 1772 366 205 (by decide +kernel)
    · exact block gq ⟨g 16 5,g 3 4,g 1 0⟩ 69 605 931 1289 (by decide +kernel)
  · refine ⟨?_,?_,?_⟩
    · exact block gq ⟨g 15 (-8),g 3 0,g 0 1⟩ 2308 2050 199 1053 (by decide +kernel)
    · exact block gq ⟨g 4 (-5),g 7 (-4),g 1 0⟩ 2308 6 149 2061 (by decide +kernel)
    · exact block gq ⟨g 18 5,g 1 (-6),g 2 1⟩ 2308 2371 199 996 (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rank19711 : Module.finrank ℤ (curve 19711).Point < 3 := by
  let _ : Fact (Nat.Prime 857) := ⟨by decide +kernel⟩
  have gq : Good 857 23 := Good.ofFinite (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine rank (d:=23) (q:=857) (π:=g 380 79) (w:=5) (r:=223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · refine ⟨?_,?_,?_⟩
    · exact block gq ⟨g 1 0,g 4 1,g 1 0⟩ 223 630 44 726 (by decide +kernel)
    · exact block gq ⟨g 59 12,g 17 4,g 1 0⟩ 223 146 319 494 (by decide +kernel)
    · exact block gq ⟨g 28 5,g 14 1,g 1 0⟩ 223 146 44 384 (by decide +kernel)
  · refine ⟨?_,?_,?_⟩
    · exact block gq ⟨g 21 (-2),g 14 (-3),g 6 1⟩ 634 817 30 419 (by decide +kernel)
    · exact block gq ⟨g 16 (-3),g 14 (-3),g 1 0⟩ 634 567 211 230 (by decide +kernel)
    · exact block gq ⟨g 27 0,g 47 (-8),g 1 0⟩ 634 567 30 595 (by decide +kernel)
def ten : List ℕ := [6198, 9118, 9143, 10518, 14719, 15293, 15558, 15742, 18343, 18599]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reduction10 (remaining : ∀ n ∈ ten, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Higher.reduction12
  intro n hn
  have H : ∀ n ∈ Higher.dozen, n ∈ ten ∨ n=16639 ∨ n=19711 := by decide +kernel
  rcases H n hn with h|rfl|rfl
  · exact remaining n h
  · exact rank16639.ne
  · exact rank19711.ne
end A062693Local.Radical

/- Uniform arithmetic in quadratic orders with a generator of trace one. -/
namespace A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev QK (D:ℤ) := QuadraticAlgebra ℤ D 1
variable {D:ℤ}
def g (a b : ℤ) : QK D := ⟨a,b⟩
abbrev N (x : QK D) : ℤ := QuadraticAlgebra.norm x
def prim (x : QK D) := IsCoprime x.re x.im
@[simp] lemma gre (a b : ℤ) : (g (D:=D) a b).re=a := rfl
@[simp] lemma gim (a b : ℤ) : (g (D:=D) a b).im=b := rfl
lemma normEq (x:QK D) : N x=x.re^2+x.re*x.im-D*x.im^2 := by
  rw [N,norm_def];ring
lemma conjugate (x:QK D) : x*star x=(N x:QK D) := by
  ext <;> simp [N,norm_def] <;> ring
def ev {R : Type} [CommRing R] (r : R) (x : QK D) := (x.re:R)+x.im*r
lemma evMul {R : Type} [CommRing R] {r : R} (hr : r^2=r+D) (x y : QK D) :
    ev r (x*y)=ev r x*ev r y := by
  simp [ev]
  linear_combination -(x.im:R)*y.im*hr
@[simp] lemma evAdd {R : Type} [CommRing R] (r : R) (x y : QK D) :
    ev r (x+y)=ev r x+ev r y := by simp [ev]; ring
@[simp] lemma evSub {R : Type} [CommRing R] (r : R) (x y : QK D) :
    ev r (x-y)=ev r x-ev r y := by simp [ev]; ring
@[simp] lemma evNeg {R : Type} [CommRing R] (r : R) (x : QK D) :
    ev r (-x) = -ev r x := by simp [ev]; ring
@[simp] lemma evCast {R : Type} [CommRing R] (r : R) (n:ℤ) :
    ev r (n:QK D)=(n:R) := by simp [ev]
@[simp] lemma evTwo {R : Type} [CommRing R] (r : R) : ev r (2:QK D)=2 := by simp [ev]
lemma evStar {R : Type} [CommRing R] (r : R) (x : QK D) :
    ev r (star x)=ev (1-r) x := by simp [ev]; ring
lemma evRoot {R : Type} [CommRing R] {r : R} (hr : r^2=r+D) :
    (1-r)^2=1-r+D := by linear_combination hr
lemma evNorm {R : Type} [CommRing R] {r : R} (hr : r^2=r+D) (x : QK D) :
    (N x:R)=ev r x*ev (1-r) x := by
  rw [←evStar,←evMul hr,conjugate,evCast]
lemma extractRoot {p : ℕ} [Fact p.Prime] {x : QK D} (hx : (N x:ZMod p)=0)
    (h : ¬((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0)) :
    ∃ r : ZMod p, r^2=r+D ∧ ev r x=0 := by
  rw [normEq] at hx
  push_cast at hx
  have hi : (x.im:ZMod p)≠0 := by
    intro h₀
    exact h ⟨sq_eq_zero_iff.mp (by simpa [h₀] using hx),h₀⟩
  refine ⟨-(x.re:ZMod p)/x.im,?_,?_⟩
  · field_simp
    linear_combination hx
  · unfold ev;field_simp;ring
lemma prim.ne_zero {x : QK D} (h : prim x) {p : ℕ} [Fact p.Prime] :
    ¬ ((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0) := by
  obtain ⟨a,b,he⟩ := h
  rintro ⟨h₁,h₂⟩
  have H := congrArg (fun z:ℤ ↦ (z:ZMod p)) he
  simp [h₁,h₂] at H
lemma prim.eval {x : QK D} (h : prim x) {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hne : r≠1-r) : ¬(ev r x=0 ∧ ev (1-r) x=0) := by
  rintro ⟨h₁,h₂⟩
  unfold ev at h₁ h₂
  have hi := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(1-r))=0 by linear_combination h₁-h₂)).resolve_right
      (sub_ne_zero.mpr hne)
  exact h.ne_zero ⟨by simpa [hi] using h₁,hi⟩
open QuadraticAlgebra
lemma prim_mul {x y : QK D} (h : prim (x*y)) : prim y := by
  obtain ⟨c,d,e⟩ := h
  refine ⟨c*x.re+d*x.im, c*D*x.im+d*(x.re+x.im),?_⟩
  simp only [re_mul,im_mul] at e
  linear_combination e
lemma coord_cancel {p : ℤ} {x y : QK D} (hp : p≠0) (h : (p:QK D)*x=(p:QK D)*y) : x=y := by
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp at hre him
  exact QuadraticAlgebra.ext (hre.resolve_right hp) (him.resolve_right hp)
lemma five {k u v : ℤ} (h : IsCoprime u v) (hp : k∣u^2+D*v^2) (hq : k∣2*u*v+v^2) :
    k∣(4*D+1) ∧ k∣2*u+v := by
  have h' : IsCoprime k v := by
    have hh : IsCoprime (u^2+D*v^2) v := by
      rw [sq v,←mul_assoc]
      exact h.pow_left.add_mul_right_left (D*v)
    exact hh.of_isCoprime_of_dvd_left hp
  have hd : k∣2*u+v := h'.dvd_of_dvd_mul_right (by rw [show (2*u+v)*v=2*u*v+v^2 by ring];exact hq)
  have hv : k∣(4*D+1)*v^2 := by
    rw [show (4*D+1)*v^2=4*(u^2+D*v^2)+(v-2*u)*(2*u+v) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hp 4) (dvd_mul_of_dvd_right hd (v-2*u))
  exact ⟨h'.pow_right.dvd_of_dvd_mul_right hv,hd⟩
lemma divide5 (u v : ℤ) (h : ((4*D+1):ℤ)∣2*u+v) :
    ∃ s:QK D, (g u v:QK D)^2 = ((4*D+1:ℤ):QK D)*s^2 := by
  obtain ⟨b,hb⟩ := h
  have he : v=(4*D+1)*b-2*u := by linear_combination hb
  subst v
  refine ⟨g (2*D*b-u) b,?_⟩
  ext <;> simp [sq] <;> ring
lemma sq_unit (pp:Prime (4*D+1)) {x : QK D} (hp : prim x) {c : ℤ} (hn : N x=c^2) :
    ∃ h : ℤ, (h=1 ∨ h= -1) ∧ ∃ s:QK D, x=(h:QK D)*s^2 := by
  by_cases hy : x.im=0
  · obtain ⟨a,b,h⟩ := hp
    rw [hy,mul_zero,add_zero] at h
    have hu : IsUnit x.re := isUnit_of_dvd_one ⟨a,by rw [mul_comm,h]⟩
    refine ⟨x.re,Int.isUnit_iff.mp hu,1,?_⟩
    ext <;> simp [hy]
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize (x.re+c) x.im hy
  rw [normEq] at hn
  have eq : (u^2+D*v^2)*x.im=(2*u*v+v^2)*x.re := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    have e : ((x.re+c)^2+D*x.im^2)*x.im=(2*(x.re+c)*x.im+x.im^2)*x.re := by
      linear_combination -x.im*hn
    rw [he,hf] at e
    rw [hf]
    convert e using 1 <;> ring
  obtain ⟨a,b,hab⟩ := hp
  let k := a*(u^2+D*v^2)+b*(2*u*v+v^2)
  have h₁ : u^2+D*v^2=k*x.re := by
    unfold k
    linear_combination -(u^2+D*v^2)*hab+b*eq
  have h₂ : 2*u*v+v^2=k*x.im := by
    unfold k
    linear_combination -(2*u*v+v^2)*hab-a*eq
  obtain ⟨hk,hl⟩ := five (D:=D) h ⟨_,h₁⟩ ⟨_,h₂⟩
  have hv : g u v ^2=(k:QK D)*x := by
    ext <;> simp [sq]
    · linear_combination h₁
    · linear_combination h₂
  have opt : k=1 ∨ k= -1 ∨ k=(4*D+1) ∨ k= -(4*D+1) := by
    have hn : IsUnit k ∨ Associated ((4*D+1):ℤ) k := pp.irreducible.dvd_iff.mp hk
    rcases hn with hn|hn
    · exact (Int.isUnit_iff.mp hn).imp_right (fun h ↦ Or.inl h)
    · rcases Int.associated_iff.mp hn with h|h <;> omega
  rcases opt with h₀|h₀|h₀|h₀
  · exact ⟨1,Or.inl rfl,g u v,by rw [hv,h₀];simp⟩
  · exact ⟨-1,Or.inr rfl,g u v,by rw [hv,h₀];simp⟩
  · rw [h₀] at hl hv
    obtain ⟨s,hs⟩ := divide5 (D:=D) u v hl
    refine ⟨1,Or.inl rfl,s,?_⟩
    rw [hs] at hv
    apply coord_cancel pp.ne_zero
    rw [Int.cast_one,one_mul]
    exact hv.symm
  · rw [h₀,neg_dvd] at hl
    rw [h₀] at hv
    obtain ⟨s,hs⟩ := divide5 (D:=D) u v hl
    refine ⟨-1,Or.inr rfl,s,?_⟩
    rw [hs,Int.cast_neg] at hv
    apply coord_cancel pp.ne_zero
    rw [Int.cast_neg,Int.cast_one]
    linear_combination hv
lemma prim_conj {x:QK D} (h: prim x) : prim (star x) := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨a,a-b,by simp;linear_combination he⟩
lemma clear {p : ℕ} [Fact p.Prime] {r : ZMod p} (hne : r≠1-r)
    {x : QK D} (h : ev r x=0) (h' : ev (1-r) x=0) : ∃ y : QK D, x=(p:QK D)*y := by
  unfold ev at h h'
  have e := (mul_eq_zero.mp
    (show (x.im:ZMod p)*(r-(1-r))=0 by linear_combination h-h')).resolve_right
      (sub_ne_zero.mpr hne)
  have f : (x.re:ZMod p)=0 := by simpa [e] using h
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp f
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  exact ⟨g a b,by ext <;> simp [ha,hb]⟩
lemma split {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^2=r+D) (hne : r≠1-r)
    {π x : QK D} (hπ : N π=p) (hx : (N x:ZMod p)=0) :
    ∃ δ y : QK D, (δ=π ∨ δ=star π) ∧ x=δ*y := by
  have e : ev r x * ev (1-r) x=0 := by rwa [← evNorm hr]
  have f : ev r π * ev (1-r) π=0 := by rw [←evNorm hr,hπ];simp
  have h : ∃ δ : QK D, (δ=π ∨ δ=star π) ∧ ∃ y:QK D, x*star δ=(p:QK D)*y := by
    rcases mul_eq_zero.mp e with ha|ha <;> rcases mul_eq_zero.mp f with hb|hb
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [evMul (evRoot hr),evStar,sub_sub_cancel,hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,ha,zero_mul]
      · rw [star_star,evMul (evRoot hr),hb,mul_zero]
    · refine ⟨star π,Or.inr rfl,clear hne ?_ ?_⟩
      · rw [star_star,evMul hr,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
    · refine ⟨π,Or.inl rfl,clear hne ?_ ?_⟩
      · rw [evMul hr,evStar,hb,mul_zero]
      · rw [evMul (evRoot hr),ha,zero_mul]
  obtain ⟨δ,hδ,y,hy⟩ := h
  have hd : N δ=p := hδ.elim (fun h ↦ h ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star]; exact hπ)
  refine ⟨δ,y,hδ,?_⟩
  have hp : Nat.Prime p := Fact.out
  apply coord_cancel (p:=(p:ℤ)) (by exact_mod_cast hp.ne_zero)
  calc
    _ = δ*(x*star δ) := by rw [←hd,←conjugate];ring
    _ = _ := by rw [hy];push_cast;ring
variable {R : Type} [CommRing R]
def embed {S : Type} [CommRing S] (r : S) (x:V (QK D)) := V.mk (ev r x.x) (ev r x.y) (ev r x.z)
lemma evDot {r:R} (hr : r^2=r+D) (a b c:V (QK D)) :
    ev r (dot a b c)=dot (embed r a) (embed r b) (embed r c) := by
  simp only [dot,embed,evAdd,evMul hr]
lemma evPartner {r:R} (hr : r^2=r+D) (a b c h:V (QK D)) :
    ev r (partner a b c h)=partner (embed r a) (embed r b) (embed r c) (embed r h) := by
  simp only [partner,evMul hr,evSub,evTwo,evDot hr,embed]
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime]
lemma interpolate {r : ZMod p} (h : r ≠ 1-r) (x y : ZMod p) :
    ∃ z:QK D, ev r z=x ∧ ev (1-r) z=y := by
  let b := (x-y)/(r-(1-r))
  have hb : b*(r-(1-r))=x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨g (x-b*r).val b.val, ?_,?_⟩
  · simp [ev]
  · simp [ev]
    linear_combination -hb
lemma interpolateV {r : ZMod p} (h : r ≠ 1-r) (x y : V (ZMod p)) :
    ∃ z:V (QK D), embed r z=x ∧ embed (1-r) z=y := by
  obtain ⟨a,ha,ha'⟩  := interpolate (D:=D) h x.x y.x
  obtain ⟨b,hb,hb'⟩  := interpolate (D:=D) h x.y y.y
  obtain ⟨c,hc,hc'⟩  := interpolate (D:=D) h x.z y.z
  exact ⟨⟨a,b,c⟩,by simp [embed,ha,hb,hc],by simp [embed,ha',hb',hc']⟩
lemma simple {r : ZMod p} (hr : r^2=r+D) (h5 : ((4*D+1:ℤ):ZMod p)≠0) : r≠1-r := by
  intro he
  push_cast at h5
  exact h5 (by linear_combination (2*r-1)*he-4*hr)
lemma gram_instance {p : ℕ} [Fact p.Prime] {a b c : V (ZMod p)}
    (h2 : (2:ZMod p)≠0)
    (ha : a.x≠0 ∧ a.y≠0 ∧ a.z≠0)
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : b.x≠0 ∨ b.y≠0 ∨ b.z≠0) (hX : ¬(c.x=0 ∧ c.y=0)) :
    ∃ h : V (ZMod p), partner a b c h≠0 := by
  obtain ⟨hx,hy,hz⟩ := ha
  by_contra! no
  have h₁ := no ⟨1,0,0⟩
  have h₂ := no ⟨0,1,0⟩
  have h₃ := no ⟨0,0,1⟩
  have hd := mul_ne_zero (mul_ne_zero hx hy) hz
  simp only [partner,dot,mul_one,mul_zero,zero_add,add_zero] at h₁ h₂ h₃
  replace h₁ := (mul_eq_zero.mp h₁).resolve_left hd
  replace h₂ := (mul_eq_zero.mp h₂).resolve_left hd
  replace h₃ := (mul_eq_zero.mp h₃).resolve_left hd
  have aux (a v w t:ZMod p) (h : 2*(a*v)*(a*w)-a*t=0) (ha : a≠0) :
      2*a*v*w=t := by
    apply mul_left_cancel₀ ha
    linear_combination h
  have e₁ := aux _ _ _ _ h₁ hx
  have e₂ := aux _ _ _ _ h₂ hy
  have e₃ := aux _ _ _ _ h₃ hz
  have h0 : dot a b c=0 := by
    unfold dot
    linear_combination -e₁-e₂-e₃
  unfold dot at h0 hb hc
  rw [h0] at e₁ e₂ e₃
  simp only [mul_eq_zero,h2,hx,hy,hz,false_or] at e₁ e₂ e₃
  rcases e₁ with h₁|h₁ <;> rcases e₂ with h₂|h₂ <;> rcases e₃ with h₃|h₃
  · exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· h₂) (· h₃)))
  · simp [h₁,h₂,hz] at hb
    exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· h₂) (· hb)))
  · simp [h₁,h₃,hy] at hb
    exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· hb) (· h₃)))
  · simp [h₂,h₃,hx] at hc
    exact False.elim (hX ⟨hc,h₂⟩)
  · simp [h₂,h₃,hx] at hb
    exact False.elim (hP.elim (· hb) (fun h ↦ h.elim (· h₂) (· h₃)))
  · simp [h₁,h₃,hy] at hc
    exact False.elim (hX ⟨h₁,hc⟩)
  · exact False.elim (hX ⟨h₁,h₂⟩)
  · exact False.elim (hX ⟨h₁,h₂⟩)
lemma splitPartner {a b c : V (QK D)}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0) (h5 : ((4*D+1:ℤ):ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    {r:ZMod p} (hr : r^2=r+D) :
    ∃ h:V (QK D), (N (partner a b c h):ZMod p)≠0 := by
  have G (t:ZMod p) (ht:t^2=t+D) :
      ∃ h:V (ZMod p), partner (embed t a) (embed t b) (embed t c) h≠0 := by
    have au (x:QK D) (h : (N x:ZMod p)≠0) : ev t x≠0 :=
      left_ne_zero_of_mul (by rw [← evNorm ht];exact h : ev t x * ev (1-t) x≠0)
    apply gram_instance h2
    · exact ⟨au _ ha.1,au _ ha.2.1,au _ ha.2.2⟩
    · rw [←evDot ht,hb];simp [ev]
    · rw [←evDot ht,hc];simp [ev]
    · exact hP.imp (au _) (Or.imp (au _) (au _))
    · dsimp only [embed]
      rw [hC,evStar]
      exact hX.eval (simple ht h5)
  obtain ⟨u,hu⟩ := G _ hr
  obtain ⟨v,hv⟩ := G _ (evRoot hr)
  obtain ⟨h,h₁,h₂⟩  := interpolateV (D:=D) (simple hr h5) u v
  refine ⟨h,?_⟩
  rw [evNorm hr,evPartner hr,evPartner (evRoot hr),h₁,h₂]
  exact mul_ne_zero hu hv
lemma inertPartner {a b c : V (QK D)}
    (hL : (N (dot a b c):ZMod p)=0) (hb : dot a b b=0)
    (hP : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0) (hX : prim c.x) (hC : c.y=star c.x)
    (h2 : (2:ZMod p)≠0)
    (ha : (N a.x:ZMod p)≠0 ∧ (N a.y:ZMod p)≠0 ∧ (N a.z:ZMod p)≠0)
    (hi : ¬ ∃ r:ZMod p, r^2=r+D) :
    ∃ h:V (QK D), (N (partner a b c h):ZMod p)≠0 := by
  have red {x:QK D} (h : (N x:ZMod p)=0) :
      (x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0 := by
    by_contra hh
    obtain ⟨r,hr,_⟩ := extractRoot h hh
    exact hi ⟨r,hr⟩
  have cx : (N c.x:ZMod p)≠0 := fun h ↦ hX.ne_zero (red h)
  have cy : (N c.y:ZMod p)≠0 := by rw [hC,N,QuadraticAlgebra.norm_star];exact cx
  have xy : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 := by
    by_contra! hx
    obtain ⟨hx₁,hx₂⟩ := red hx.1
    obtain ⟨hy₁,hy₂⟩ := red hx.2
    have eq : a.z*b.z*b.z = -(a.x*b.x*b.x+a.y*b.y*b.y) := by
      unfold dot at hb
      linear_combination hb
    have hP := (hP.resolve_left (by simp [hx.1])).resolve_left (by simp [hx.2])
    apply mul_ne_zero (mul_ne_zero ha.2.2 hP) hP
    have h₀ : (N (a.z*b.z*b.z):ZMod p)=0 := by
      rw [eq,normEq]
      simp [hx₁,hx₂,hy₁,hy₂]
    simpa only [N,map_mul,Int.cast_mul] using h₀
  have G {u v w:QK D} (hu : (N u:ZMod p)≠0) (hv : (N v:ZMod p)≠0) (hw : (N w:ZMod p)≠0) :
      (N (a.x*a.y*a.z*(2*(u*v)*(u*w)-u*dot a b c)):ZMod p)≠0 := by
    obtain ⟨h₁,h₂⟩ := red hL
    have he : (N (2*(u*v)*(u*w)-u*dot a b c):ZMod p) =
        (N (2*(u*v)*(u*w)):ZMod p) := by
      rw [normEq,normEq]
      simp only [re_sub,im_sub,re_mul,im_mul]
      push_cast
      simp [h₁,h₂]
    rw [N,map_mul,Int.cast_mul]
    refine mul_ne_zero ?_ ?_
    · rw [map_mul,map_mul,Int.cast_mul,Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero ha.1 ha.2.1) ha.2.2
    · change (N _:ZMod p)≠0
      rw [he,N,map_mul,map_mul,map_mul,map_mul]
      have hn2 : (N (2:QK D):ZMod p)≠0 := by
        rw [show N (2:QK D)=(2:ℤ)^2 by simp [normEq]]
        rw [Int.cast_pow,Int.cast_ofNat]
        exact pow_ne_zero _ h2
      simp only [Int.cast_mul]
      exact mul_ne_zero (mul_ne_zero hn2 (mul_ne_zero hu hv)) (mul_ne_zero hu hw)
  rcases xy with h|h
  · exact ⟨⟨1,0,0⟩, by simpa [partner,dot] using G ha.1 h cx⟩
  · exact ⟨⟨0,1,0⟩, by simpa [partner,dot] using G ha.2.1 h cy⟩
end A062693Local.Gauss

namespace A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power)
variable {R:ℤ}
def tr (a:QK R) := 2*a.re+a.im
lemma trsq (hR:0 ≤ R) (s:QK R) : 0 ≤ tr (s^2) := by
  have he : 2*tr (s^2)=(tr s)^2+(4*R+1)*s.im^2 := by simp [tr,sq];ring
  have h : 0≤2*tr (s^2) := by rw [he];positivity
  omega
lemma trmul (hR:0 ≤ R) {δ:QK R} (hd : 0<tr δ) (hn : 0 ≤ N δ) (u:QK R) : 0 ≤ tr (δ*u^2) := by
  have id : 4*tr δ*tr (δ*u^2) =
      (tr δ*tr u+(4*R+1)*δ.im*u.im)^2+4*(4*R+1)*N δ*u.im^2 := by
    simp [tr,sq,normEq];ring
  exact nonneg_of_mul_nonneg_right (by rw [id];positivity) (by positivity : 0 < 4*tr δ)
variable {q:ℕ} [Fact q.Prime]
lemma positive_split (pp:Prime (4*R+1)) {r : ZMod q} (hr : r^2=r+R) (hne : r≠1-r)
    {π x:QK R} {C:ℤ} (hπ : N π=q) (hp : prim x) (hx : N x=q*C^2) :
    ∃ (δ : QK R) (j : ℤ) (u : QK R), (δ=π ∨ δ=star π) ∧
      (j=1 ∨ j= -1) ∧ x=(j:QK R)*(δ*u^2) := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ (show (N x:ZMod q)=0 by rw [hx];simp)
  have hd : N δ=q := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hπ)
  have hq : q.Prime := Fact.out
  have h0 : (q:ℤ)≠0 := by exact_mod_cast hq.ne_zero
  have hy' : prim y := prim_mul (x:=δ) (by rwa [←hy])
  rw [hy,N,map_mul] at hx
  change N δ*N y=_ at hx
  rw [hd] at hx
  obtain ⟨j,hj,u,hu⟩ := sq_unit pp hy' (mul_left_cancel₀ h0 hx)
  refine ⟨δ,j,u,hδ,hj,?_⟩
  rw [hy,hu];ring
lemma alignedOne (pp:Prime (4*R+1)) (hR:0 ≤ R) {r : ZMod q} (hr : r^2=r+R) (hne : r≠1-r)
    {π a b:QK R} {C D:ℤ} (hπ : N π=q) (ht : 0<tr π)
    (ha : prim a) (hb : prim b) (hs : 0 < tr a*tr b)
    (hx : N a=C^2) (hy : N b=q*D^2) :
    ∃ (δ : QK R) (j : ℤ) (s u : QK R), (δ=π ∨ δ=star π) ∧
      (j=1 ∨ j= -1) ∧ a=(j:QK R)*s^2 ∧ b=(j:QK R)*(δ*u^2) ∧ prim s ∧ prim u := by
  obtain ⟨δ,k,u,hδ,hk,he⟩ := positive_split pp hr hne hπ hb hy
  obtain ⟨j,hj,s,hf⟩ := sq_unit pp ha hx
  have hd : 0<tr δ ∧ 0 ≤ N δ := by
    have hnn : 0 ≤ N π := by rw [hπ];positivity
    rcases hδ with rfl|rfl
    · exact ⟨ht,hnn⟩
    · exact ⟨by simp [tr] at *;omega,by rw [N,QuadraticAlgebra.norm_star];exact hnn⟩
  have hprim : prim s := by
    rw [hf,sq] at ha
    exact prim_mul (prim_mul ha)
  have eq : j=k := by
    rw [hf,he] at hs
    have non := mul_nonneg (trsq hR s) (trmul hR hd.1 hd.2 u)
    have neg (x:QK R) : tr (-x)= -tr x := by simp [tr];ring
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
    all_goals simp [neg] at hs;linarith
  rw [←eq] at he
  rw [he,sq] at hb
  exact ⟨δ,j,s,u,hδ,hj,hf,he,hprim,prim_mul (prim_mul (prim_mul hb))⟩
lemma yz_coprime {P q u y z t:ℕ} (hP:Squarefree P) (hq : Squarefree (2*q))
    (e : P*u^2=y^2+q*t^2) (f : z^2=P*u^2+q*t^2) (pr : PrimN u y z t) :
    y.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp py pz
  have d₁ : p*p ∣ y^2 := by rw [sq]; exact mul_dvd_mul py py
  have d₂ : p*p ∣ z^2 := by rw [sq]; exact mul_dvd_mul pz pz
  have d₃ : p*p ∣ 2*q*t^2 := by
    apply (Nat.dvd_add_iff_right d₁).mpr
    rw [show y^2+2*q*t^2=z^2 by rw [f,e];ring]
    exact d₂
  have pt := cancel_power hq hp d₃
  have pu : p ∣ u := by
    apply cancel_power hP hp
    rw [e,sq t];exact dvd_add d₁ (dvd_mul_of_dvd_right (mul_dvd_mul pt pt) _)
  exact pr _ hp ⟨pu,py,pz,pt⟩
lemma halves {P q u y z t:ℕ} (hq : ¬2∣q ∨ q=6)
    (e : P*u^2=y^2+q*t^2) (f : z^2=P*u^2+q*t^2) (pr : y.Coprime z) :
    ∃ a b v:ℕ, a.Coprime (2*b) ∧ a%2=1 ∧ a^2+4*b^2=P*u^2 ∧ a*b=q*v^2 := by
  have yz : z^2=y^2+2*q*t^2 := by rw [f,e];ring
  have hp : ∀ x:ℕ, x^2%2=x%2 := by
    intro x
    rw [sq,Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h]
  have h₀ : z%2=y%2 := by
    rw [←hp z,←hp y,yz, Nat.add_mod, mul_assoc]
    simp
  have h₁ : y%2=1 := by
    by_contra h
    have h' := pr.gcd_eq_one
    have : 2∣y.gcd z := Nat.dvd_gcd (by omega) (by omega)
    omega
  have hz : y ≤ z := by nlinarith [Nat.le_add_right (y^2) (2*q*t^2)]
  have h : ∃ a b:ℕ, a%2=1 ∧ z=a+2*b ∧ (a=y+2*b ∨ 2*b=y+a) := by
    let c := (z-y)/2
    have zz : z=y+2*c := by unfold c;omega
    by_cases hh : c%2=1
    · exact ⟨c,(y+c)/2,hh,by omega,Or.inr (by omega)⟩
    exact ⟨y+c,c/2,by omega,by omega,Or.inl (by omega)⟩
  obtain ⟨a,b,ha,hz',hy⟩ := h
  have ht : 4*(a*b) = q*t^2 := by
    rw [hz'] at yz
    rcases hy with hy|hy
    · rw [hy] at yz ⊢;nlinarith
    · nlinarith [congrArg (fun k:ℕ ↦ k^2) hy,congrArg (fun k:ℕ ↦ a*k) hy]
  obtain ⟨v,hv⟩ : 2∣t  := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    rcases hq with hq|rfl
    · exact (Nat.prime_two.dvd_mul.mp (show 2 ∣ q*t^2 by rw [←ht];omega)).resolve_left hq
    omega
  refine ⟨a,b,v,?_,ha,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have pz : p∣z := by rw [hz'];exact dvd_add h₁ h₂
    have py : p∣y := by
      rcases hy with hy|hy
      · exact (Nat.dvd_add_iff_left h₂).mpr (by rwa [←hy])
      · exact (Nat.dvd_add_iff_left h₁).mpr (by rwa [←hy])
    exact hp.not_dvd_one (pr.gcd_eq_one ▸ Nat.dvd_gcd py pz)
  · rw [hz'] at f
    nlinarith
  rw [hv] at ht
  nlinarith
lemma prim_link {x y v:QK R} (he : y=x+v*star x) (hc : IsCoprime (N x) (N y)) : prim x := by
  rw [prim,Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hr hi
  let _ : Fact p.Prime := ⟨hp⟩
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hr)
  have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hi)
  obtain ⟨a,b,h⟩ := hc
  rw [he,normEq,normEq] at h
  have H := congrArg (fun x:ℤ ↦ (x:ZMod p)) h
  simp [h₁,h₂] at H
lemma large_square (pp:Prime (4*R+1)) {eps:QK R} (eN:N eps= -1) (unitId:(-star eps)*eps=1) {A B U:ℤ} (ho : A%2=1)
    (he : A^2+4*B^2=(4*R+1)*U^2) (cp : IsCoprime A B) :
    ∃ (j:ℤ) (x:QK R), (j=1 ∨ j= -1) ∧ N x=B ∧ N (x+(j:QK R)*eps*star x)=A := by
  have hU : U%2=1 := by
    have hh := congrArg (fun a:ℤ ↦ a%2) he
    have hm (a:ℤ) : a^2%2=a%2 := by
      rw [sq,Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide
    rw [Int.add_emod,hm,ho,Int.mul_emod 4,Int.mul_emod (4*R+1),hm U,show (4*R+1)%2=1 by omega] at hh
    omega
  let z : QK R := g ((A-U)/2) U
  have ht : tr z=A := by unfold tr;simp [z];omega
  have hn : N z= -B^2 := by
    have hi : z.im=U := rfl
    have id : 4*N z=(tr z)^2-(4*R+1)*z.im^2 := by rw [normEq,tr];ring
    rw [ht,hi] at id
    nlinarith
  have hp : prim z := by
    have h : IsCoprime (tr z) (N z) := by rw [ht,hn];exact cp.pow_right.neg_right
    obtain ⟨c,d,h⟩ := h
    rw [tr,normEq] at h
    exact ⟨2*c+d*(z.re+z.im), c-d*R*z.im,by linear_combination h⟩
  have h₀ : z=(-star eps)*(eps*z) := by rw [←mul_assoc,unitId,one_mul]
  have hn' : N (eps*z)=B^2 := by
    rw [N,map_mul];change N eps*N z=_
    rw [eN,hn];ring
  obtain ⟨j,hj,s,hs⟩ := sq_unit pp (prim_mul (x:=-star eps) (by rwa [←h₀])) hn'
  have hA : N (s-(j:QK R)*eps*star s)=A := by
    rw [←ht,h₀,hs]
    rw [normEq] at eN
    rcases hj with rfl|rfl <;> simp [tr,normEq,sq] <;>
        linear_combination (s.re^2+s.re*s.im-R*s.im^2)*eN
  have hb : N s ^2=B^2 := by
    rw [←hn',hs]
    rcases hj with rfl|rfl <;> simp [N]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hb with hb|hb
  · refine ⟨-j,s,by omega,hb,?_⟩
    simpa [sub_eq_add_neg] using hA
  · refine ⟨j,eps*star s,hj,?_,?_⟩
    · rw [N,map_mul,QuadraticAlgebra.norm_star];change N eps*N s=_
      rw [eN,hb];ring
    · have h' : eps*star s+(j:QK R)*eps*star (eps*star s)= -(j:QK R)*(s-(j:QK R)*eps*star s) := by
        rcases hj with rfl|rfl <;> simp [star_mul]
        · linear_combination -s*unitId
        · linear_combination s*unitId
      have hx : QuadraticAlgebra.norm (-(j:QK R))=1 := by rcases hj with rfl|rfl <;> simp
      rw [h',N,map_mul,hx,one_mul];exact hA
lemma posTrace {eps:QK R} (he:N eps= -1) (x:QK R) :
    tr x*tr (x+eps*star x)=tr x^2+tr eps*N x+N (x+eps*star x) := by
  rw [normEq] at he
  simp [tr,normEq]
  linear_combination -(x.re^2+x.re*x.im-R*x.im^2)*he
lemma bridge (pp:Prime (4*R+1)) {eps:QK R} (eN:N eps= -1) (unitId:(-star eps)*eps=1)
    (et:0<tr eps) {a b u:ℕ} (cp:a.Coprime (2*b)) (ho:a%2=1)
    (eq:(a:ℤ)^2+4*b^2=(4*R+1)*u^2) :
    ∃ (j:ℤ) (x w:QK R), (j=1 ∨ j= -1) ∧ prim x ∧ prim w ∧ w=x+(j:QK R)*eps*star x ∧
      0<tr x*tr w ∧ N x=b ∧ N w=a := by
  have ca : IsCoprime (a:ℤ) (2*(b:ℤ)) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa [Int.natAbs_mul] using cp
  obtain ⟨j,x,hj,hX,hY⟩ := large_square pp eN unitId (A:=a) (U:=u) (by omega) eq ca.of_mul_right_right
  let w := x+(j:QK R)*eps*star x
  change N w=a at hY
  have hw : w=x+(j:QK R)*eps*star x := rfl
  have hw' : 2*x=w+(-(j:QK R)*eps)*star w := by
    rcases hj with rfl|rfl <;> simp [w,star_mul]
    · linear_combination -x*unitId
    · linear_combination -x*unitId
  refine ⟨j,x,w,hj,prim_link hw ?_,prim_link hw' ?_,hw,?_,hX,hY⟩
  · rw [hX,hY];exact ca.of_mul_right_right.symm
  · rw [hY,N,map_mul];change IsCoprime _ (N (2:QK R)*N x)
    rw [hX,show N (2:QK R)=2*2 by simp [normEq],mul_assoc]
    exact ca.of_mul_right_left.mul_right ca
  have height : 0<(a:ℤ) := by omega
  rcases hj with h|h
  · have id := posTrace eN x
    rw [h,Int.cast_one,one_mul] at hw
    rw [←hw] at id
    rw [id,hX,hY]
    positivity
  · have id := posTrace eN w
    rw [h,Int.cast_neg,Int.cast_one,neg_neg,one_mul] at hw'
    rw [←hw',N,N,map_mul] at id
    have hh : tr (2*x)=2*tr x := by simp [tr];ring
    rw [hh,show QuadraticAlgebra.norm (2:QK R)=4 by simp [QuadraticAlgebra.norm_def]] at id
    change tr w * (2*tr x) = tr w ^ 2 + tr eps * N w + 4*N x at id
    rw [hX,hY] at id
    have hp : 0<tr eps*(a:ℤ) := mul_pos et height
    nlinarith [sq_nonneg (tr w)]
end A062693Local.Gauss

/- The case of discriminant 373. -/
namespace A062693Local.Large
open A062693Local.Gauss
open Higher (V dot partner det gram gram_instance many normalize)
open QuadraticAlgebra
abbrev K := QK 93
abbrev g := @A062693Local.Gauss.g 93
lemma disc : Prime (4*(93:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
lemma norm_square {a b c : V K}
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x)
    (hm : IsSquare (-1:ZMod q))
    (h₂ : Supported q 2) (h₅ : Supported q 373)
    (ha : Supported q (N a.x) ∧ Supported q (N a.y) ∧ Supported q (N a.z))
    (hw : Supported q (N b.z)) :
    IsSquare (N (dot a b c):ZMod q) := by
  apply many _ hm
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using h₂ p hp hn
    have hs : (373:ZMod p)≠0 := by simpa using h₅ p hp hn
    have hk := And.intro (ha.1 p hp hn) (And.intro (ha.2.1 p hp hn) (ha.2.2 p hp hn))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(93:ℤ)
      · obtain ⟨r,hr⟩ := h
        exact splitPartner hb hc (Or.inr (Or.inr (hw p hp hn))) hX hC ht (by norm_num;exact hs) hk hr
      · exact inertPartner hL hb (Or.inr (Or.inr (hw p hp hn))) hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨N (partner a b c v),?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
    exact IsSquare.sq _
  exact ⟨N (dot a b c), IsSquare.mul_self _, hL⟩
end A062693Local.Large
namespace A062693Local.Large
open A062693Local.Gauss
open QuadraticAlgebra A062693Local.Extra
open Higher (V dot)
variable {q:ℕ} [Fact q.Prime]
def Allowed (q:ℕ) (a:ℤ) : Prop := a=1 ∨ a= -1 ∨ a=q ∨ a=4*q ∨ a=25 ∨ a= -37
instance (q:ℕ) (a:ℤ) : Decidable (Allowed q a) := by unfold Allowed;infer_instance
structure Good (q:ℕ) : Prop where
  one : IsSquare (-1:ZMod q)
  two : Supported q 2
  five : Supported q 373
  s25 : Supported q 25
  s37 : Supported q (-37)
lemma Good.ofFinite (hn : FiltQR q (q-1)) (h₂ : FiltQR q 2) (h₅ : FiltQR q 373) (hx : FiltQR q 5) (hy : FiltQR q 37) : Good q := by
  have hq : q.Prime := Fact.out
  have h' := (filtQR_ok _).mp hn
  rw [Nat.cast_sub hq.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub] at h'
  refine ⟨h',?_,?_,?_,?_⟩
  · simpa using factoredSupport (q:=q) (ps:=[2]) (by simp [h₂,Nat.prime_two])
  · simpa using factoredSupport (q:=q) (ps:=[373]) (by simp [h₅,show Nat.Prime 373 by decide +kernel])
  · have t := factoredSupport (q:=q) (ps:=[5,5]) (by simp [hx, show Nat.Prime 5 by decide])
    norm_num at t;exact t
  · have t := factoredSupport (q:=q) (ps:=[37]) (by simp [hy, show Nat.Prime 37 by decide +kernel])
    intro p hp hn
    simpa using t p hp hn
lemma Good.hSupport (gq : Good q) {a:ℤ} (ha : Allowed q a) : Supported q a := by
  have hq : q.Prime := Fact.out
  have hq' : Supported q q := by
    simpa using factoredSupport (q:=q) (ps:=[q]) (by simp [hq,FiltQR])
  rcases ha with h|h|h|h|h|h
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  · rwa [h]
  · rw [h,show (4:ℤ)=2*2 by decide]
    exact supportedMul (supportedMul gq.two gq.two) hq'
  · rw [h];exact gq.s25
  · rw [h];exact gq.s37
def chi (a b : V K) (r y z : ZMod q) : ZMod q :=
   (ev r a.x*ev r b.x+ev r a.y*ev r b.y*y)*
   (ev (1-r) a.x*ev (1-r) b.x*y+ev (1-r) a.y*ev (1-r) b.y+ev (1-r) a.z*ev (1-r) b.z*z)
def Check (a b : V K) (r y z : ZMod q) (l:ℕ) : Prop :=
  dot a b b=0 ∧ Allowed q (N a.x) ∧ Allowed q (N a.y) ∧ Allowed q (N a.z) ∧ Allowed q (N b.z) ∧
  r^2=r+↑(93:ℤ) ∧ r≠1-r ∧ ev r a.y≠0 ∧ ev r a.z=0 ∧ ev (1-r) a.z≠0 ∧
  ev r a.x+ev r a.y*y^2=0 ∧ ev (1-r) a.x*y^2+ev (1-r) a.y+ev (1-r) a.z*z^2=0 ∧
  chi a b r y z=l ∧ ¬FiltQR q l
instance (a b : V K) (r y z : ZMod q) (l:ℕ) : Decidable (Check a b r y z l) := by
  unfold Check;infer_instance
lemma orient (a b : ZMod q) (h : a^2=b^2) :
    ∃ e:ℤ, (e=1 ∨ e= -1) ∧ a=e*b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩
lemma excluded (gq : Good q) {a b : V K} {r y z : ZMod q} {l:ℕ}
    (h : Check a b r y z l) (s u:K) (hs : prim s)
    (hc : dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩=0) : False := by
  obtain ⟨hb,h₁,h₂,h₃,hw,hr,hne,hyr,hzr,hzs,ey,ez,hval,hbad⟩ := h
  have h₀ := congrArg (ev r) hc
  have h₀' := congrArg (ev (1-r)) hc
  rw [evDot hr] at h₀
  rw [evDot (evRoot hr)] at h₀'
  simp only [dot,embed,evStar,sub_sub_cancel,hzr,zero_mul,add_zero] at h₀ h₀'
  have hrv : ev r (0:K)=(0:ZMod q) := by simp [ev]
  have hsv : ev (1-r) (0:K)=(0:ZMod q) := by simp [ev]
  rw [hrv] at h₀
  rw [hsv] at h₀'
  have hv : ev (1-r) s ^ 2 = (ev r s*y)^2 := by
    apply mul_left_cancel₀ hyr
    linear_combination h₀-(ev r s)^2*ey
  have hX : ev r s≠0 := by
    intro h
    apply hs.eval hne
    exact ⟨h,sq_eq_zero_iff.mp (by simpa [h] using hv)⟩
  have hw' : ev (1-r) u ^2=(ev r s*z)^2 := by
    apply mul_left_cancel₀ hzs
    linear_combination h₀'-(ev r s)^2*ez-ev (1-r) a.x*hv
  obtain ⟨e,he,hev⟩ := orient _ _ hv
  obtain ⟨f,hf,hew⟩ := orient _ _ hw'
  let d : V K := ⟨b.x,e*b.y,e*f*b.z⟩
  have hd : dot a d d=0 := by
    simp only [d,dot] at *
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> linear_combination hb
  have hs' : Supported q (N d.z) := by
    have t := gq.hSupport hw
    dsimp only [d]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simpa [N,norm_def] using t
  have sq := norm_square hd hc hs rfl gq.one gq.two gq.five
    ⟨gq.hSupport h₁,gq.hSupport h₂,gq.hSupport h₃⟩ hs'
  have eq : (N (dot a d ⟨s,star s,u⟩):ZMod q) = (e:ZMod q)*(ev r s)^2*chi a b r y z := by
    rw [evNorm hr,evDot hr,evDot (evRoot hr)]
    simp only [dot,embed,d,evStar,sub_sub_cancel,evMul hr,evMul (evRoot hr),evCast,hzr,
      zero_mul,add_zero,hev,hew,chi]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> ring
  rw [eq,hval] at sq
  have he' : IsSquare (e:ZMod q) := by
    rcases he with rfl|rfl
    · simp
    · simpa using gq.one
  have hz : (e:ZMod q)≠0 := by rcases he with rfl|rfl <;> simp
  apply hbad
  rw [filtQR_ok]
  have H := sq.div (he'.mul (IsSquare.sq (ev r s)))
  rw [mul_comm (_ * _),mul_div_cancel_right₀ _ (mul_ne_zero hz (pow_ne_zero _ hX))] at H
  exact H
def Block (a:V K) := ∀ s u:K, prim s → dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩ ≠ 0
lemma block (gq : Good q) {a : V K} (b : V K) (r y z : ZMod q) (l:ℕ)
    (h : Check a b r y z l) : Block a := fun s u hs hc ↦ excluded gq h s u hs hc
end A062693Local.Large
namespace A062693Local.Large
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
def eps : K := g 4853 530
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project (sol : Sol 15293 1 373) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧
    (N x=d^2 ∧ N y=41*e^2 ∨ N x=41*d^2 ∧ N y=e^2) := by
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=373) (b:=1) (c:=1) (r:=41)
    sol (by decide) (by decide) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halves (Or.inl (by decide)) h f (yz_coprime (by decide +kernel) (by decide +kernel) h f pr)
  obtain ⟨d,e,hd⟩ := halves_split (by decide +kernel) cp ab
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,e,d,x,w,hj,px,pw,hw,ht,?_⟩
  · rw [hX,hY]
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · right;exact_mod_cast And.intro hb ha
    · left;exact_mod_cast And.intro hb ha
end A062693Local.Large
namespace A062693Local.Large
open A062693Local.Gauss
open OMA.S_oeis_a062693 Extra
open Higher (dot V)
def π₀ : K := g 229 25
def Alt (π:K) : Prop :=
  Block ⟨1,eps,-π⟩ ∧ Block ⟨1,-eps,-π⟩ ∧ Block ⟨1,eps,-(2*π)⟩ ∧ Block ⟨1,-eps,-(2*π)⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma certify : Alt π₀ ∧ Alt (star π₀) := by
  have gq : Good 41 := Good.ofFinite (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact block gq ⟨g 1 0,g (-51) 5,g 1 0⟩ 22 23 16 24 (by decide +kernel)
  · exact block gq ⟨g 81 9,g (-19) 2,g 5 0⟩ 22 39 20 29 (by decide +kernel)
  · exact block gq ⟨g 21 0,g (-1117) 110,g 1 0⟩ 22 18 13 11 (by decide +kernel)
  · exact block gq ⟨g 43 4,g (-163) 16,g (-8) 1⟩ 22 2 6 34 (by decide +kernel)
  · exact block gq ⟨g (-90) 9,g (-7069) 696,g 5 0⟩ 20 20 5 38 (by decide +kernel)
  · exact block gq ⟨g 1 0,g (-1168) 115,g 1 0⟩ 20 16 4 38 (by decide +kernel)
  · exact block gq ⟨g (-47) 4,g (-2661) 262,g 7 1⟩ 20 20 19 34 (by decide +kernel)
  · exact block gq ⟨g 21 0,g (-1219) 120,g 1 0⟩ 20 16 7 35 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rank15293 : Module.finrank ℤ (curve 15293).Point < 3 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=15293) (by decide) (ps:=[373,41])
    (by decide +kernel) (by decide) true 1 373 (by decide) ?_) (by decide +kernel)
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht,h⟩ := project sol
  have hr : (22:ZMod 41)^2=22+↑(93:ℤ) := by decide +kernel
  have hn : (22:ZMod 41)≠1-22 := by decide +kernel
  have hp : N π₀=41 := by decide +kernel
  have hπ : 0<tr π₀ := by decide +kernel
  have both (δ:K) (hδ:δ=π₀ ∨ δ=star π₀) : Alt δ :=
    hδ.elim (fun e ↦ e ▸ certify.1) (fun e ↦ e ▸ certify.2)
  rcases h with h|h
  · obtain ⟨δ,k,s,u,hδ,hk,hs,hu,hP,_⟩ := alignedOne disc (by decide) hr hn (π:=π₀)
      (by exact hp) hπ hx hy ht h.1 h.2
    obtain ⟨h₁,h₂,_,_⟩ := both δ hδ
    rw [hu,hs] at he
    have h' : s^2+(j:K)*eps*star s^2=δ*u^2 := by
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at he
      · linear_combination -he
      · linear_combination he
    rcases hj with rfl|rfl
    · apply h₁ s u hP
      simp only [dot];push_cast at h';linear_combination h'
    · apply h₂ s u hP
      simp only [dot];push_cast at h';linear_combination h'
  · rw [mul_comm] at ht
    obtain ⟨δ,k,s,u,hδ,hk,hs,hu,hP,_⟩ := alignedOne disc (by decide) hr hn (π:=π₀)
      (by exact hp) hπ hy hx ht h.2 h.1
    obtain ⟨_,_,h₁,h₂⟩ := both δ hδ
    have hh : 2*x=y+(-(j:K)*eps)*star y := by
      rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -x*unitId
    rw [hu,hs] at hh
    have h' : s^2+(-(j:K))*eps*star s^2=2*δ*u^2 := by
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at hh
      · linear_combination -hh
      · linear_combination hh
    rcases hj with rfl|rfl
    · apply h₂ s u hP
      simp only [dot];push_cast at h';linear_combination h'
    · apply h₁ s u hP
      simp only [dot];push_cast at h';linear_combination h'
def nine : List ℕ := [6198,9118,9143,10518,14719,15558,15742,18343,18599]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem reduction9 (remaining : ∀ n ∈ nine, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Radical.reduction10
  intro n hn
  have H : ∀ n ∈ Radical.ten, n ∈ nine ∨ n=15293 := by decide +kernel
  rcases H n hn with h|rfl
  · exact remaining n h
  · exact rank15293.ne
end A062693Local.Large

/- Two pairs of odd prime factors in the order of discriminant 8. -/
namespace A062693Local.Even
open Radical
open Extra
open Higher (cancel_power halves_split)
variable {D p q:ℕ}
lemma xz_cp {x y z t:ℕ} (hd : D.Prime) (hq : Squarefree q)
    (e : x^2=D*y^2+q*t^2) (f : z^2=x^2+q*t^2) (pr : PrimN x y z t) :
    x.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp px pz
  have d₁ : p*p ∣ x^2 := by rw [sq];exact mul_dvd_mul px px
  have d₂ : p*p ∣ z^2 := by rw [sq];exact mul_dvd_mul pz pz
  have dt : p*p ∣ q*t^2 := (Nat.dvd_add_iff_right d₁).mpr (by rwa [←f])
  have pt := cancel_power hq hp dt
  have py := cancel_power hd.prime.squarefree hp ((Nat.dvd_add_iff_left dt).mpr
    (show p*p∣D*y^2+q*t^2 by rwa [←e]))
  exact pr _ hp ⟨px,py,pz,pt⟩
lemma xz_parity {x y z t:ℕ} (hd : (D:ZMod 4)=2) (hq : (q:ZMod 4)=3)
    (e : x^2=D*y^2+q*t^2) (f : z^2=x^2+q*t^2) (pr : x.Coprime z) :
    x%2=1 ∧ z%2=0 ∧ y%2=1 := by
  have he := congrArg (fun i:ℕ ↦ (i:ZMod 4)) e
  have hf := congrArg (fun i:ℕ ↦ (i:ZMod 4)) f
  push_cast at he hf
  rw [hd,hq] at he
  rw [hq] at hf
  have test : ∀ X Y Z T:ZMod 4, X^2=2*Y^2+3*T^2 → Z^2=X^2+3*T^2 →
      X.val%2=1 ∧ Z.val%2=0 ∧ Y.val%2=1 ∨ X.val%2=0 ∧ Z.val%2=0 := by decide +kernel
  have ht := test _ _ _ _ he hf
  simp only [ZMod.val_natCast] at ht
  rcases ht with ht|ht
  · omega
  have : 2∣x.gcd z := Nat.dvd_gcd (by omega) (by omega)
  rw [pr.gcd_eq_one] at this;omega
def Dir (p q a b:ℕ) : Prop :=
  ∃ u v:ℕ, a=q*u^2 ∧ b=p*v^2 ∨ a=p*q*u^2 ∧ b=v^2
lemma dir {a b t:ℕ} (hp : p.Prime) (hq : q.Prime) (he : a*b=(p*q)*t^2)
    (hc : a.Coprime b) (ha : a%2=1) (hd : q∣a) : Dir p q a b := by
  obtain ⟨c,h⟩ := hd
  have hc' : c.Coprime (2*b) := by
    have h' : a.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
    exact (h'.mul_right hc).of_dvd_left (by rw [h];exact dvd_mul_left _ _)
  have ht : c*b=p*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [h] at he
    convert he using 1 <;> ring
  obtain ⟨u,v,hv⟩ := halves_split hp hc' ht
  refine ⟨u,v,?_⟩
  rcases hv with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨by rw [h,hu],hv⟩
  · exact Or.inr ⟨by rw [h,hu];ring,hv⟩
def Form (p q:ℕ) (a b:ℤ) : Prop :=
  ∃ u v:ℤ, a=q*u^2 ∧ b=p*v^2 ∨ a=p*q*u^2 ∧ b=v^2
lemma dir_cast {a b:ℕ} (h : Dir p q a b) : Form p q a b := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v,by exact_mod_cast h⟩
lemma raw (hp : p.Prime) (hq : q.Prime) (hs : Squarefree (p*q)) (h₄ : ((p*q:ℕ):ZMod 4)=3)
    (sol : Sol (2*(p*q)) 2 1) :
    ∃ A B U Y:ℤ, IsCoprime A B ∧ U%2=0 ∧ Y%2=1 ∧ A%2=1 ∧ B%2=1 ∧
    Form p q A B ∧ 2*U=A-3*B ∧ U^2-2*Y^2=2*B^2 := by
  have h₁ := hp.pos
  have h₂ := hq.pos
  have k : third (2*1) (1*1)=1*2 := by decide +kernel
  obtain ⟨x,y,z,t,e,f,pr⟩ := scale (a:=1) (b:=2) (c:=1) (r:=p*q)
    sol (by simp) (by positivity) k
  simp only [one_mul] at e f
  have cp := xz_cp Nat.prime_two hs e f pr
  obtain ⟨hx,hz,hy⟩ := xz_parity (by decide +kernel) h₄ e f cp
  have h : x≤z := by nlinarith [Nat.le_add_right (x^2) (q*t^2)]
  have hh : (z+x).Coprime (2*(z-x)) := by
    apply Nat.coprime_of_dvd
    intro p hp hk hl
    have h2 : p≠2 := by rintro rfl;omega
    have hdv : ¬p∣2 := fun hv ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hv)
    have hc := (hp.dvd_mul.mp hl).resolve_left hdv
    have pz := (hp.dvd_mul.mp (show p∣2*z by rw [show 2*z=z+x+(z-x) by omega];exact dvd_add hk hc)).resolve_left hdv
    have px := (Nat.dvd_add_iff_right pz).mpr hk
    exact hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd px pz)
  have he : (z+x)*(z-x)=(p*q)*t^2 := by rw [←Nat.sq_sub_sq,f];omega
  have cc := hh.of_dvd_right (dvd_mul_left _ _ : z-x∣2*(z-x))
  have cp' : IsCoprime ((z:ℤ)+x) ((z:ℤ)-x) := by
    have hl := hh.of_dvd_right (dvd_mul_left _ _ : z-x∣2*(z-x))
    rw [←Nat.cast_sub h,←Nat.cast_add,Int.isCoprime_iff_nat_coprime];simpa only [Int.natAbs_natCast] using hl
  have ef : 2*(x:ℤ)^2-z^2=2*y^2 := by
    have e' : (x:ℤ)^2=2*y^2+(p:ℤ)*q*t^2 := by exact_mod_cast e
    have f' : (z:ℤ)^2=x^2+(p:ℤ)*q*t^2 := by exact_mod_cast f
    linear_combination e'-f'
  have dv : q∣(z+x)*(z-x) := by rw [he];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rcases hq.dvd_mul.mp dv with hq'|hq'
  · refine ⟨(z:ℤ)+x,(z:ℤ)-x,2*x-z,y,cp',by omega,by omega,by omega,by omega,?_,by omega,?_⟩
    · rw [←Nat.cast_add,←Nat.cast_sub h]
      exact dir_cast (dir hp hq he cc (by omega) hq')
    · linear_combination ef
  · refine ⟨(z:ℤ)-x,(z:ℤ)+x,-2*x-z,y,cp'.symm,by omega,by omega,by omega,by omega,?_,by omega,?_⟩
    · rw [←Nat.cast_add,←Nat.cast_sub h]
      exact dir_cast (dir hp hq ((mul_comm _ _).trans he) cc.symm (by omega) hq')
    · linear_combination ef
end A062693Local.Even

namespace A062693Local.Even
open QuadraticAlgebra Radical
abbrev R := K 2
def lam : R := g 2 1
def alt (σ:ℤ) (x:R) : R := x+(σ:R)*lam*star x
lemma halve {s x:R} (h : s^2=2*x) : ∃ z:R, x=z^2 := by
  have hr := congrArg QuadraticAlgebra.re h
  simp [sq] at hr
  have hd : 2∣s.re := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow (n:=2)
    (by rw [sq];rw [mul_assoc] at hr;omega)
  obtain ⟨v,hv⟩ := hd
  refine ⟨g s.im v,?_⟩
  apply coord_cancel (p:=2) (by decide)
  rw [Int.cast_ofNat,←h]
  ext <;> simp [sq,hv] <;> ring
lemma sqUnit {x:R} {c:ℤ} (hp : prim x) (hn : N x=c^2) :
    ∃ (j:ℤ) (s:R), (j=1 ∨ j= -1) ∧ prim s ∧ x=(j:R)*s^2 := by
  obtain ⟨k,t,hk,_,he⟩ := extracted (by norm_num : Prime (2:ℤ)) hp hn
  have hj : k=1 ∨ k= -1 ∨ k=2 ∨ k= -2 := by
    have h : |k|≤2 := Int.le_of_dvd (by decide) ((abs_dvd_self k).trans hk)
    rw [abs_le] at h
    obtain ⟨_,_⟩ := h
    revert hk;interval_cases k <;> decide
  have hh : ∃ (j:ℤ) (s:R), (j=1 ∨ j= -1) ∧ x=(j:R)*s^2 := by
    rcases hj with h|h|h|h <;> rw [h] at he
    · exact ⟨1,t,Or.inl rfl,by rw [he];simp⟩
    · exact ⟨-1,t,Or.inr rfl,by rw [he];simp⟩
    · obtain ⟨s,hs⟩ := halve (by simpa using he : t^2=2*x)
      exact ⟨1,s,Or.inl rfl,by simp [hs]⟩
    · obtain ⟨s,hs⟩ := halve (by simpa using he : t^2=2*(-x))
      exact ⟨-1,s,Or.inr rfl,by simp [←hs]⟩
  obtain ⟨j,s,hj,hs⟩ := hh
  rw [hs,sq] at hp
  exact ⟨j,s,hj,prim_mul (prim_mul hp),hs⟩
lemma reduce {A B U Y:ℤ} (cp : IsCoprime A B) (ho : U%2=0)
    (hA : 2*U=A-3*B) (hn : U^2-2*Y^2=2*B^2) :
    ∃ (x:R) (σ:ℤ), (σ=1 ∨ σ= -1) ∧ prim x ∧ N x=B ∧ prim (alt σ x) ∧ N (alt σ x)=A := by
  let t:R := g (U+Y) (U/2+Y)
  have ht : 2*t.re-2*t.im=U := by simp [t];omega
  have hN : N t=B^2 := by
    have hv : U=2*(U/2) := by omega
    simp only [normEq,t,gre,gim];nlinarith [congrArg (fun u:ℤ ↦ u^2) hv,
      congrArg (fun u:ℤ ↦ u*Y) hv]
  have h : IsCoprime (2*U) B := by rw [hA];simpa [sub_eq_add_neg] using cp.add_mul_right_left (-3)
  have h' : IsCoprime U (N t) := by rw [hN];exact h.of_mul_left_right.pow_right
  rw [←ht,normEq] at h'
  obtain ⟨a,b,hb⟩ := h'
  have pr : prim t := ⟨2*a+b*t.re,-2*a-2*b*t.im,by linear_combination hb⟩
  obtain ⟨j,x,hj,hx,he⟩ := sqUnit pr hN
  have he' : N x ^2=B^2 := by rw [←hN,he];rcases hj with rfl|rfl <;> simp [N]
  have hh : ∃ s:R, prim s ∧ N s=B ∧ 2*(s^2).re-2*(s^2).im=j*U := by
    have e : 2*(x^2).re-2*(x^2).im=j*U := by
      rw [he] at ht
      rcases hj with rfl|rfl <;> simp at ht ⊢ <;> omega
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he' with h|h
    · exact ⟨x,hx,h,e⟩
    · let s := (g 1 1:R)*star x
      have hp : prim s := by
        obtain ⟨c,d,h⟩ := hx
        refine ⟨-c-d,2*c+d,?_⟩
        simp [s];linear_combination h
      refine ⟨s,hp,?_,?_⟩
      · unfold s;rw [N,map_mul,QuadraticAlgebra.norm_star]
        rw [show QuadraticAlgebra.norm (g 1 1:R)= -1 by decide +kernel]
        change -1*N x=_;rw [h];ring
      · rw [←e];simp [s,sq];ring
  obtain ⟨s,hs,ns,es⟩ := hh
  refine ⟨s,j,hj,hs,ns,?_,?_⟩
  · obtain ⟨c,d,h⟩ := hs
    refine ⟨c*(j*2-1)+d*j,-c*j*2-d*(1+j*2),?_⟩
    rcases hj with rfl|rfl <;> simp [alt,lam] <;> linear_combination h
  · rw [←ns] at hA
    rcases hj with rfl|rfl <;> simp [alt,lam,normEq,sq] at hA es ⊢ <;>
      first | linear_combination hA+2*es | linear_combination hA-2*es
end A062693Local.Even

namespace A062693Local.Even
open QuadraticAlgebra Radical
abbrev T := QuadraticAlgebra (ZMod 8) 2 0
def red (x:R) : T := ⟨x.re,x.im⟩
@[simp] lemma redAdd (x y:R) : red (x+y)=red x+red y := by ext <;> simp [red]
@[simp] lemma redMul (x y:R) : red (x*y)=red x*red y := by ext <;> simp [red]
@[simp] lemma redStar (x:R) : red (star x)=star (red x) := by ext <;> simp [red]
def ss : List T := [⟨1,0⟩,⟨1,4⟩,⟨3,2⟩,⟨3,6⟩]
def jj : List ℤ := [1,-1]
lemma shape (s:R) (ho : N s%2=1) : red (s^2) ∈ ss := by
  have hh : s.re%2=1 := by
    rw [normEq, sq,Int.sub_emod,Int.mul_emod s.re,Int.mul_emod 2] at ho
    rcases Int.emod_two_eq_zero_or_one s.re with h|h
    · rw [h] at ho;norm_num at ho
    exact h
  obtain ⟨k,hk⟩ := Int.odd_iff.mpr hh
  have H : ∀ a b:ZMod 8, (⟨2*a+1,b⟩:T)^2 ∈ ss := by decide +kernel
  rw [sq,redMul,←sq]
  have he : red s=⟨2*(k:ZMod 8)+1,(s.im:ZMod 8)⟩ := by ext <;> simp [red,hk]
  rw [he]
  exact H _ _
def necessary (A B:R) (j e:ℤ) : Prop :=
  ∀ a∈ss, ∀ b∈ss, ∀ k∈jj, ∀ h∈jj,
    red A*a+red (k:R)*red lam*star (red A*a)=red (h:R)*red B*b →
      k=j ∧ h=e
instance (A B:R) (j e:ℤ) : Decidable (necessary A B j e) := by unfold necessary;infer_instance
def Impossible (A B:R) : Prop := ∀ (j e:ℤ) (s t:R), (j=1 ∨ j= -1) → (e=1 ∨ e= -1) →
    prim s → N s%2=1 → N t%2=1 →
    alt j (A*s^2)=(e:R)*B*t^2 → False
lemma force {A B:R} (j e:ℤ) (h : necessary A B j e)
    (H : ∀ s t:R, prim s → alt j (A*s^2)=(e:R)*B*t^2 → False) :
    Impossible A B := by
  intro k f s t hk hf hp hs ht he
  have hv := congrArg red he
  simp only [alt,redAdd,redMul,redStar] at hv
  obtain ⟨rfl,rfl⟩ := h _ (shape s hs) _ (shape t ht) k (by simpa [jj]) f (by simpa [jj]) hv
  exact H s t hp he
lemma forceBlock {A B:R} (j e:ℤ) (h : necessary A B j e)
    (H : Block ⟨A,(j:R)*lam*star A,-(e:R)*B⟩) : Impossible A B := by
  apply force j e h
  intro s t hp he
  apply H s t hp
  simp only [Higher.dot]
  simp only [alt,star_mul,star_pow] at he
  linear_combination he
lemma forceReal {A B:R} (h : necessary A B 1 (-1))
    (hA : 0<A.re) (hB : 0<B.re) (hnA : 0<N A) (hnB : 0<N B)
    (hL : 0<(lam*star A).re) (hnL : 0<N (lam*star A)) : Impossible A B := by
  apply force 1 (-1) h
  intro s t hp he
  have ha : 0 < (A*s^2).re := by
    have H : 0 < A.re*(A*s^2).re := by
      have id : A.re*(A*s^2).re=(A.re*s.re+2*A.im*s.im)^2+2*N A*s.im^2 := by
        simp [normEq,sq];ring
      rw [id]
      by_cases hi : s.im=0
      · have hr : s.re≠0 := by
          intro hr
          obtain ⟨a,b,hv⟩ := hp
          simp [hi,hr] at hv
        rw [hi];simp;positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    exact pos_of_mul_pos_right H hA.le
  have hb := rePositive (by decide : (0:ℤ)<2) hB hnB.le t
  have hl := rePositive (by decide : (0:ℤ)<2) hL hnL.le (star s)
  simp only [alt,Int.cast_neg,Int.cast_one,one_mul,neg_mul,star_mul,star_pow] at he
  rw [mul_comm (star s^2),←mul_assoc] at he
  have hh := congrArg QuadraticAlgebra.re he
  rw [re_add,re_neg] at hh
  linarith
end A062693Local.Even

namespace A062693Local.Even
open QuadraticAlgebra Radical Extra OMA.S_oeis_a062693
def choice (a b:R) := a=b ∨ a=star b
structure Data (q:ℕ) (π:R) (r:ZMod q) : Prop where
  prime : q.Prime
  odd : (q:ℤ)%2=1
  root : r^2=2
  sep : r≠ -r
  norm : N π=q
variable {p q:ℕ} {P Q:R} {r:ZMod p} {s:ZMod q}
lemma peel {x:R} {m:ℤ} (hp : Data p P r) (hx : prim x)
    (ho : N x%2=1) (hn : N x=p*m) :
    ∃ a y:R, choice a P ∧ x=a*y ∧ prim y ∧ N y=m ∧ N y%2=1 := by
  let _ : Fact p.Prime := ⟨hp.prime⟩
  obtain ⟨a,y,ha,hy⟩ := Radical.split (D:=2) (by exact_mod_cast hp.root : r^2=((2:ℤ):ZMod p))
    hp.sep hp.norm (show (N x:ZMod p)=0 by rw [hn];simp)
  have hna : N a=p := ha.elim (fun h ↦ h ▸ hp.norm)
    (fun h ↦ by rw [h,N,QuadraticAlgebra.norm_star];exact hp.norm)
  rw [hy] at hx ho hn
  have he : N (a*y)=p*N y := by rw [N,map_mul];change N a*N y=_;rw [hna]
  rw [he] at ho hn
  rw [Int.mul_emod,hp.odd,one_mul] at ho
  exact ⟨a,y,ha,hy,prim_mul hx,
    mul_left_cancel₀ (by exact_mod_cast hp.prime.ne_zero : (p:ℤ)≠0) hn,by omega⟩
lemma toSq {x:R} {m:ℤ} (hx : prim x) (ho : N x%2=1) (hn : N x=m^2) :
    ∃ (i:ℤ) (s:R), (i=1 ∨ i= -1) ∧ x=(i:R)*s^2 ∧ prim s ∧ N s%2=1 := by
  obtain ⟨i,s,hi,hs,h⟩ := sqUnit hx hn
  have hv : N x=N s ^2 := by rw [h];rcases hi with rfl|rfl <;> simp [N]
  rw [hv,sq,Int.mul_emod] at ho
  refine ⟨i,s,hi,h,hs,?_⟩
  rcases Int.emod_two_eq_zero_or_one (N s) with h|h
  · rw [h] at ho;norm_num at ho
  exact h
lemma finish {A B x y:R} {m n:ℤ} (H : Impossible A B)
    (hx : prim x) (hy : prim y) (ox : N x%2=1) (oy : N y%2=1)
    (nx : N x=m^2) (ny : N y=n^2)
    {j:ℤ} (hj : j=1 ∨ j= -1) (he : alt j (A*x)=B*y) : False := by
  obtain ⟨i,s,hi,hs,hp,ho⟩ := toSq hx ox nx
  obtain ⟨k,t,hk,ht,_,ho'⟩ := toSq hy oy ny
  apply H j (i*k) s t hj (by rcases hi with rfl|rfl <;> rcases hk with rfl|rfl <;> decide)
    hp ho ho'
  rw [hs,ht] at he
  rcases hi with rfl|rfl <;> simp only [alt,Int.cast_one,Int.cast_neg,Int.cast_mul,
    neg_mul,one_mul,mul_neg,star_neg] at he ⊢
  · linear_combination he
  · linear_combination -he
def Chart (P Q:R) := ∀ a b:R, choice a P → choice b Q →
    Impossible a b ∧ Impossible 1 (a*b)
theorem rank (hp : Data p P r) (hq : Data q Q s) (hs : Squarefree (p*q))
    (h₄ : ((p*q:ℕ):ZMod 4)=3) (h : Chart P Q)
    (hlen : ((filtered (2*(p*q)) [2,p,q] true).erase (2,1)).length < 8) :
    Module.finrank ℤ (curve (2*(p*q))).Point < 3 := by
  have h₁ := hp.prime.pos
  have h₂ := hq.prime.pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=2*(p*q)) (by positivity) (ps:=[2,p,q])
    (by simp [hp.prime,hq.prime,Nat.prime_two]) (by simp) true 2 1 (by decide) ?_) hlen
  intro sol
  obtain ⟨A,B,U,Y,cp,ho,_,ha,hb,⟨m,n,hf⟩,hu,hn⟩ := raw hp.prime hq.prime hs h₄ sol
  obtain ⟨x,j,hj,hx,nx,hy,ny⟩ := reduce cp ho hu hn
  rcases hf with ⟨hA,hB⟩|⟨hA,hB⟩
  · obtain ⟨a,v,ca,ev,hv,nv,ov⟩ := peel hp hx (by rwa [nx]) (nx.trans hB)
    obtain ⟨b,w,cb,ew,hw,nw,ow⟩ := peel hq hy (by rwa [ny]) (ny.trans hA)
    rw [ev] at ew
    exact finish (h a b ca cb).1 hv hw ov ow nv nw hj ew
  · rw [mul_assoc] at hA
    obtain ⟨a,v,ca,ev,hv,nv,ov⟩ := peel hp hy (by rwa [ny]) (ny.trans hA)
    obtain ⟨b,w,cb,ew,hw,nw,ow⟩ := peel hq hv ov nv
    rw [ew,←mul_assoc] at ev
    exact finish (h a b ca cb).2 hx hw (by rwa [nx]) ow (nx.trans hB) nw hj (by rw [one_mul];exact ev)
end A062693Local.Even

namespace A062693Local.Even
open QuadraticAlgebra Extra
open Higher (V dot)
variable {q:ℕ} [Fact q.Prime] {D:ℤ}
open Radical
def Allowed (q:ℕ) (a:ℤ) : Prop :=
  Radical.Allowed q a ∨ a= -1 ∨ (2 ∣ a ∧ Radical.Allowed q (a/2) ∧ Radical.Allowed q 2)
    ∨ ((q:ℤ)∣a ∧ Radical.Allowed q (a/q) ∧ Radical.Allowed q q)
instance (q:ℕ) (a:ℤ) : Decidable (Allowed q a) := by unfold Allowed;infer_instance
lemma hSupport {a:ℤ} (h : Allowed q a) : Supported q a := by
  rcases h with h|h|⟨hd,h,k⟩|⟨hd,h,k⟩
  · exact Radical.hSupport h
  · intro p hp _;let _ : Fact p.Prime := ⟨hp⟩;simp [h]
  · have H := supportedMul (Radical.hSupport h) (Radical.hSupport k)
    rwa [Int.ediv_mul_cancel hd] at H
  · have H := supportedMul (Radical.hSupport h) (Radical.hSupport k)
    rwa [Int.ediv_mul_cancel hd] at H
def chi (a b : V (K D)) (r y z : ZMod q) : ZMod q :=
   (ev r a.x*ev r b.x+ev r a.y*ev r b.y*y)*
   (ev (-r) a.x*ev (-r) b.x*y+ev (-r) a.y*ev (-r) b.y+ev (-r) a.z*ev (-r) b.z*z)
def Check (a b : V (K D)) (r y z : ZMod q) (l:ℕ) : Prop :=
  dot a b b=0 ∧ Allowed q (N a.x) ∧ Allowed q (N a.y) ∧ Allowed q (N a.z) ∧ Allowed q (N b.z) ∧
  r^2=D ∧ r≠ -r ∧ ev r a.y≠0 ∧ ev r a.z=0 ∧ ev (-r) a.z≠0 ∧
  ev r a.x+ev r a.y*y^2=0 ∧ ev (-r) a.x*y^2+ev (-r) a.y+ev (-r) a.z*z^2=0 ∧
  chi a b r y z=l ∧ ¬FiltQR q l
instance (a b : V (K D)) (r y z : ZMod q) (l:ℕ) : Decidable (Check a b r y z l) := by
  unfold Check;infer_instance
lemma orient (a b : ZMod q) (h : a^2=b^2) :
    ∃ e:ℤ, (e=1 ∨ e= -1) ∧ a=e*b := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨1,Or.inl rfl,by simp [h]⟩
  · exact ⟨-1,Or.inr rfl,by simp [h]⟩
lemma excluded (gq : Good q D) {a b : V (K D)} {r y z : ZMod q} {l:ℕ}
    (h : Check a b r y z l) (s u:K D) (hs : prim s)
    (hc : dot a ⟨s,star s,u⟩ ⟨s,star s,u⟩=0) : False := by
  obtain ⟨hb,h₁,h₂,h₃,hw,hr,hne,hyr,hzr,hzs,ey,ez,hval,hbad⟩ := h
  have h₀ := congrArg (ev r) hc
  have h₀' := congrArg (ev (-r)) hc
  rw [evDot hr] at h₀
  rw [evDot (evRoot hr)] at h₀'
  simp only [dot,Radical.E,evStar,neg_neg,hzr,zero_mul,add_zero] at h₀ h₀'
  have hrv : ev r (0:K D)=(0:ZMod q) := by simp [ev]
  have hsv : ev (-r) (0:K D)=(0:ZMod q) := by simp [ev]
  rw [hrv] at h₀
  rw [hsv] at h₀'
  have hv : ev (-r) s ^ 2 = (ev r s*y)^2 := by
    apply mul_left_cancel₀ hyr
    linear_combination h₀-(ev r s)^2*ey
  have hX : ev r s≠0 := by
    intro h
    apply hs.eval hne
    exact ⟨h,sq_eq_zero_iff.mp (by simpa [h] using hv)⟩
  have hw' : ev (-r) u ^2=(ev r s*z)^2 := by
    apply mul_left_cancel₀ hzs
    linear_combination h₀'-(ev r s)^2*ez-ev (-r) a.x*hv
  obtain ⟨e,he,hev⟩ := orient _ _ hv
  obtain ⟨f,hf,hew⟩ := orient _ _ hw'
  let d : V (K D) := ⟨b.x,e*b.y,e*f*b.z⟩
  have hd : dot a d d=0 := by
    simp only [d,dot] at *
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> linear_combination hb
  have hs' : Supported q (N d.z) := by
    have t := hSupport hw
    dsimp only [d]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simpa [N,norm_def] using t
  have sq := norm_square hd hc hs rfl gq.one gq.two gq.rad
    ⟨hSupport h₁,hSupport h₂,hSupport h₃⟩ hs'
  have eq : (N (dot a d ⟨s,star s,u⟩):ZMod q) = (e:ZMod q)*(ev r s)^2*chi a b r y z := by
    rw [evNorm hr,evDot hr,evDot (evRoot hr)]
    simp only [dot,Radical.E,d,evStar,neg_neg,evMul hr,evMul (evRoot hr),evCast,hzr,
      zero_mul,add_zero,hev,hew,chi]
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> push_cast <;> ring
  rw [eq,hval] at sq
  have he' : IsSquare (e:ZMod q) := by
    rcases he with rfl|rfl
    · simp
    · simpa using gq.one
  have hz : (e:ZMod q)≠0 := by rcases he with rfl|rfl <;> simp
  apply hbad
  rw [filtQR_ok]
  have H := sq.div (he'.mul (IsSquare.sq (ev r s)))
  rw [mul_comm (_ * _),mul_div_cancel_right₀ _ (mul_ne_zero hz (pow_ne_zero _ hX))] at H
  exact H
lemma block (gq : Good q D) {a : V (K D)} (b : V (K D)) (r y z : ZMod q) (l:ℕ)
    (h : Check a b r y z l) : Block a := fun s u hs hc ↦ excluded gq h s u hs hc
end A062693Local.Even

namespace A062693Local.Even
open OMA.S_oeis_a062693
open Radical (g)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rank9118 : Module.finrank ℤ (curve 9118).Point < 3 := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide +kernel⟩
  have gq : Radical.Good 97 2 := Radical.Good.ofFinite (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have dp : Data 47 (g 7 1) 7 := by constructor <;> decide +kernel
  have dq : Data 97 (g 13 6) 14 := by constructor <;> decide +kernel
  refine rank dp dq (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rintro a b (rfl|rfl) (rfl|rfl) <;> constructor
  · apply forceReal <;> decide +kernel
  · apply forceBlock (-1) 1 (by decide +kernel)
    exact block gq ⟨g 8 13,g 0 7,g 0 1⟩ 14 73 7 57 (by decide +kernel)
  · apply forceReal <;> decide +kernel
  · apply forceBlock (-1) 1 (by decide +kernel)
    exact block gq ⟨g 4 (-9),g 4 (-3),g 0 1⟩ 83 28 37 71 (by decide +kernel)
  · apply forceBlock 1 1 (by decide +kernel)
    exact block gq ⟨g 1 (-6),g 3 (-4),g 5 (-7)⟩ 14 80 11 84 (by decide +kernel)
  · apply forceBlock (-1) (-1) (by decide +kernel)
    exact block gq ⟨g 1 1,g 1 (-5),g 1 0⟩ 14 24 9 78 (by decide +kernel)
  · apply forceBlock 1 1 (by decide +kernel)
    exact block gq ⟨g 5 (-2),g 3 2,g 5 7⟩ 83 86 22 76 (by decide +kernel)
  · apply forceBlock (-1) (-1) (by decide +kernel)
    exact block gq ⟨g 1 4,g 1 (-6),g 1 1⟩ 83 28 18 87 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rank15742 : Module.finrank ℤ (curve 15742).Point < 3 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
  have gq : Radical.Good 17 2 := Radical.Good.ofFinite (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have dp : Data 463 (g 25 9) 203 := by constructor <;> decide +kernel
  have dq : Data 17 (g 5 2) 6 := by constructor <;> decide +kernel
  refine rank dp dq (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rintro a b (rfl|rfl) (rfl|rfl) <;> constructor
  · apply forceReal <;> decide +kernel
  · apply forceBlock (-1) 1 (by decide +kernel)
    exact block gq ⟨g 6 13,g 6 (-5),g 0 1⟩ 6 10 7 12 (by decide +kernel)
  · apply forceReal <;> decide +kernel
  · apply forceBlock (-1) 1 (by decide +kernel)
    exact block gq ⟨g 7 (-12),g 5 0,g 1 (-1)⟩ 11 15 5 5 (by decide +kernel)
  · apply forceBlock 1 1 (by decide +kernel)
    exact block gq ⟨g 9 (-3),g 5 5,g 3 (-37)⟩ 6 2 4 5 (by decide +kernel)
  · apply forceBlock (-1) (-1) (by decide +kernel)
    exact block gq ⟨g 7 5,g 5 7,g 1 1⟩ 6 7 2 12 (by decide +kernel)
  · apply forceBlock 1 1 (by decide +kernel)
    exact block gq ⟨g 1 (-3),g 7 (-5),g 5 (-9)⟩ 11 7 1 11 (by decide +kernel)
  · apply forceBlock (-1) (-1) (by decide +kernel)
    exact block gq ⟨g 3 (-4),g 11 (-10),g 1 0⟩ 11 15 8 3 (by decide +kernel)
def seven : List ℕ := [6198,9143,10518,14719,15558,18343,18599]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem reduction7 (remaining : ∀ n ∈ seven, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Large.reduction9
  intro n hn
  have H : ∀ n ∈ Large.nine, n ∈ seven ∨ n=9118 ∨ n=15742 := by decide +kernel
  rcases H n hn with h|rfl|rfl
  · exact remaining n h
  · exact rank9118.ne
  · exact rank15742.ne
end A062693Local.Even

/- Fourth powers of tangent norms for discriminant 41. -/
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev K := QK 10
abbrev g := @A062693Local.Gauss.g 10
lemma disc : Prime (4*(10:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot partner det gram normalize)
open QuadraticAlgebra
scoped instance p41 : Fact (Nat.Prime 41) := ⟨by decide +kernel⟩
lemma inertVal {p:ℕ} (hp : p.Prime) (h₂ : p≠2) (hi : ¬IsSquare (p:ZMod 41))
    (z:K) (hz : N z≠0) : 2∣(N z).natAbs.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : z.im=0
  · have hzn : N z=z.re^2 := by simp [normEq,h₀]
    rw [hzn,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize z.re z.im h₀
  let w := g u v
  have hw : prim w := h
  have hn : ¬p∣(N w).natAbs := by
    intro hn
    obtain ⟨r,hr,_⟩ := extractRoot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hn)) hw.ne_zero
    apply hi
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 41%4=1) h₂]
    refine ⟨2*r-1,?_⟩
    push_cast
    linear_combination -4*hr
  have hzn : N z=d^2*N w := by
    simp only [normEq,w,gre,gim,he,hf];ring
  rw [hzn,Int.natAbs_mul,Int.natAbs_pow]
  rw [hzn] at hz
  rw [Nat.factorization_mul (by simp [hd]) (by simpa using right_ne_zero_of_mul hz),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
def Rest (p:ℕ) := p≠2 ∧ p≠41 ∧ p≠223 ∧ p≠359
lemma val {p:ℕ} (hp : p.Prime) (hb : Rest p) {m:ℤ} (hm : m≠0)
    (h : ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    ((p:ZMod 41)^m.natAbs.factorization p)^10=1 := by
  obtain ⟨d,z,hg,h0⟩ := h
  have hd : ¬p∣(N d).natAbs := fun h ↦ h0
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hd' : N d≠0 := by intro h;simp [h] at h0
  have hz : N z≠0 := by
    intro h;apply mul_ne_zero hm hd';rw [hg,h];simp
  have hv := congrArg (fun n:ℤ ↦ n.natAbs.factorization p) hg
  change (m*N d).natAbs.factorization p=(N z^2).natAbs.factorization p at hv
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by simpa using hm) (by simpa using hd'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at hv
  have hp' : (p:ZMod 41)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (by decide) hp)]
    exact Ne.symm hb.2.1
  rw [hv,←pow_mul]
  by_cases hq : IsSquare (p:ZMod 41)
  · have h₁ : (p:ZMod 41)^20=1 := (ZMod.euler_criterion 41 hp').mp hq
    rw [show 2*(N z).natAbs.factorization p*10=20*(N z).natAbs.factorization p by ring,
        pow_mul,h₁,one_pow]
  obtain ⟨k,hk⟩ := inertVal hp hb.1 hq z hz
  rw [hk,show 2*(2*k)*10=(41-1)*k by ring,pow_mul,ZMod.pow_card_sub_one_eq_one hp',one_pow]
lemma fourth {m:ℤ} (hm : (m:ZMod 41)≠0)
    (h : ∀ p:ℕ, p.Prime → Rest p → ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    (m:ZMod 41)^10=(-1:ZMod 41)^m.natAbs.factorization 2 := by
  have h₀ : m≠0 := by intro he;simp [he] at hm
  have hn : m.natAbs≠0 := by simpa using h₀
  have eq (p:ℕ) (hp : p∈m.natAbs.primeFactors) :
      ((p:ZMod 41)^m.natAbs.factorization p)^10 =
        if p=2 then (-1:ZMod 41)^m.natAbs.factorization 2 else 1 := by
    obtain ⟨hp',hp,_⟩ := Nat.mem_primeFactors.mp hp
    split
    · subst p
      rw [pow_right_comm]
      congr 1
    rename_i h2
    have h41 : p≠41 := by
      rintro rfl
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    by_cases h223 : p=223
    · subst p; rw [pow_right_comm,show ((223:ℕ):ZMod 41)^10=1 by decide +kernel,one_pow]
    by_cases h359 : p=359
    · subst p; rw [pow_right_comm,show ((359:ℕ):ZMod 41)^10=1 by decide +kernel,one_pow]
    have hb : Rest p := ⟨h2,h41,h223,h359⟩
    exact val hp' hb h₀ (h p hp' hb)
  have H := Finset.prod_congr (s₁:=m.natAbs.primeFactors) rfl eq
  rw [Finset.prod_ite_eq',Finset.prod_pow] at H
  have he : (m.natAbs:ZMod 41)= ∏ p ∈ m.natAbs.primeFactors,(p:ZMod 41)^m.natAbs.factorization p := by
    have t := Nat.prod_primeFactors_pow_factorization hn
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n:ℕ ↦ (n:ZMod 41)) t
  rw [←he] at H
  have hab : (m.natAbs:ZMod 41)^10=(m:ZMod 41)^10 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg];ring
  rw [hab] at H
  by_cases ht : 2∈m.natAbs.primeFactors
  · rwa [if_pos ht] at H
  rw [if_neg ht] at H
  have hh : ¬2∣m.natAbs := fun hd ↦ ht (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero];exact H
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot partner det gram)
open QuadraticAlgebra
def Valid (a b : V K) : Prop :=
  dot a b b=0 ∧ (N a.x).natAbs ∣ (4*223*359:ℕ) ∧
    (N a.y).natAbs ∣ (4*223*359:ℕ) ∧ (N a.z).natAbs ∣ (4*223*359:ℕ) ∧
    Nat.gcd (N b.x).natAbs (Nat.gcd (N b.y).natAbs (N b.z).natAbs)=1
instance (a b : V K) : Decidable (Valid a b) := by unfold Valid;infer_instance
lemma clean {p:ℕ} (hp : p.Prime) (hb : Rest p) {a:ℤ} (h : a.natAbs∣4*223*359) :
    (a:ZMod p)≠0 := by
  intro h0
  have hd := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).trans h
  obtain ⟨h₂,_,h₃,h₅⟩ := hb
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=2) (by exact hd : p ∣ (2:ℕ)^2)))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
  exact h₅ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
lemma tangent {a b c:V K} (h : Valid a b) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x) (h₀ : (N (dot a b c):ZMod 41)≠0) :
    (N (dot a b c):ZMod 41)^10=(-1:ZMod 41)^(N (dot a b c)).natAbs.factorization 2 := by
  obtain ⟨hb,h₁,h₂,h₃,hw⟩ := h
  apply fourth h₀
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using clean hp hn (a:=2) (by decide +kernel)
    have hs : (41:ZMod p)≠0 := by
      have h : ¬p∣41 := fun hh ↦ hn.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hh)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 41 p).mp h
    have hk := And.intro (clean hp hn h₁) (And.intro (clean hp hn h₂) (clean hp hn h₃))
    have hr : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0 := by
      by_contra! he
      have lift (x:K) (h : (N x:ZMod p)=0) := Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      exact hp.not_dvd_one (hw ▸ Nat.dvd_gcd (lift _ he.1)
        (Nat.dvd_gcd (lift _ he.2.1) (lift _ he.2.2)))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(10:ℤ)
      · obtain ⟨r,hr'⟩ := h
        exact splitPartner hb hc hr hX hC ht (by norm_num;exact hs) hk hr'
      · exact inertPartner hL hb hr hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨partner a b c v,a.x*a.y*a.z*det b c v,?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
  exact ⟨dot a b c,dot a b c,(sq _).symm,hL⟩
abbrev Z := ZMod 41
abbrev M := ZMod 16
def vr (x:M) : Z :=
  if x.val%2=1 then 1 else if x.val%4=2 then -1 else if x.val%8=4 then 1
  else if x.val=8 then -1 else 0
lemma modTwo {n:ℤ} (h : (n:M)≠0) : vr n=(-1:Z)^n.natAbs.factorization 2 := by
  have hz : n.natAbs≠0 := by
    intro hn;rw [Int.natAbs_eq_zero] at hn;simp [hn] at h
  have hr : ¬2^4 ∣ n.natAbs := fun hd ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr hd))
  have ht : n.natAbs.factorization 2 < 4 := Nat.lt_of_not_ge
    (mt (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr hr)
  have help (k:ℕ) : k ≤ n.natAbs.factorization 2 ↔ ((2:ℤ)^k ∣ n) := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization hz, ←Int.natCast_dvd]
    norm_cast
  have hv : (((n:M).val:ℕ):ℤ)=n%16 := by exact ZMod.val_intCast n
  have h₁ := help 1
  have h₂ := help 2
  have h₃ := help 3
  norm_num at h₁ h₂ h₃
  unfold vr
  generalize he : n.natAbs.factorization 2=k at *
  interval_cases k <;> split_ifs <;> first | omega | decide +kernel | norm_num
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot)
def vary (b:V K) : List (V K) := [b,⟨b.x,b.y,-b.z⟩,⟨b.x,-b.y,b.z⟩,⟨b.x,-b.y,-b.z⟩]
lemma variant {a b v : V K} (h : Valid a b) (hv : v∈vary b) : Valid a v := by
  simp only [Valid,dot] at h ⊢
  simp only [vary,List.mem_cons,List.not_mem_nil,or_false] at hv
  have hn (x:K) : N (-x)=N x := by simp [normEq]
  rcases hv with rfl|rfl|rfl|rfl <;> simpa only [mul_neg,neg_mul,neg_neg,hn] using h
def oneSide {R:Type} [CommRing R] (a b:V K) (r x y z:R) :=
   dot (embed r a) (embed r b) ⟨x,y,z⟩
def obs (a b:V K) (x y z u:M) : Z := vr
  (oneSide a b 7 x y z * oneSide a b 10 y x u)
def pin (a b:V K) (s t:K) := dot a b ⟨s,star s,t⟩
def admiss (a:V K) (s t:K) := dot a ⟨s,star s,t⟩ ⟨s,star s,t⟩=0
lemma redpin {R:Type} [CommRing R] {r:R} (hr : r^2=r+↑(10:ℤ))
    (a b:V K) (s t:K) :
    ev r (pin a b s t)=oneSide a b r (ev r s) (ev (1-r) s) (ev r t) := by
  unfold pin oneSide;rw [evDot hr];simp only [embed,evStar]
lemma readM (a b:V K) (s t:K) :
    obs a b (ev 7 s) (ev 10 s) (ev 7 t) (ev 10 t)=vr (N (pin a b s t)) := by
  have h₁ : (7:M)^2=7+↑(10:ℤ) := by decide +kernel
  have h₂ : (10:M)^2=10+↑(10:ℤ) := by decide +kernel
  unfold obs
  rw [evNorm h₁,redpin h₁,show (1:M)-7=10 by decide +kernel,redpin h₂,
    show (1:M)-10=7 by decide +kernel]
lemma readZ (a b:V K) (s t:K) :
    (N (pin a b s t):Z)= (oneSide a b (21:Z) (ev 21 s) (ev 21 s) (ev 21 t))^2 := by
  have hr : (21:Z)^2=21+↑(10:ℤ) := by decide +kernel
  rw [evNorm hr,show (1:Z)-21=21 by decide +kernel,redpin hr,
    show (1:Z)-21=21 by decide +kernel,sq]
lemma pinTest {a b:V K} (h : Valid a b) {s t:K} (hp : prim s) (he : admiss a s t)
    (ho : obs a b (ev 7 s) (ev 10 s) (ev 7 t) (ev 10 t)≠0)
    (hz : oneSide a b (21:Z) (ev 21 s) (ev 21 s) (ev 21 t)≠0) :
    obs a b (ev 7 s) (ev 10 s) (ev 7 t) (ev 10 t) =
      (oneSide a b (21:Z) (ev 21 s) (ev 21 s) (ev 21 t))^20 := by
  rw [readM] at ho ⊢
  have hm : (N (pin a b s t):M)≠0 := by
    intro h₀;apply ho;rw [h₀];decide +kernel
  have h₀ : (N (pin a b s t):Z)≠0 := by rw [readZ];exact pow_ne_zero _ hz
  unfold pin at hm h₀ ⊢;rw [modTwo hm,←tangent h he hp rfl h₀]
  rw [show (N (dot a b ⟨s,star s,t⟩):Z)=_ from readZ a b s t,←pow_mul]
def on (a:V K) {R:Type} [CommRing R] (r x y z:R) : Prop :=
  dot (embed r a) ⟨x,y,z⟩ ⟨x,y,z⟩=0
instance {R:Type} [CommRing R] [DecidableEq R] (a:V K) (r x y z:R) : Decidable (on a r x y z) := by
  unfold on;infer_instance
lemma onEv {R:Type} [CommRing R] {a:V K} {s t:K} (he : admiss a s t) {r:R} (hr : r^2=r+↑(10:ℤ)) :
    on a r (ev r s) (ev (1-r) s) (ev r t) := by
  have h := congrArg (ev r) he
  rw [evDot hr] at h
  unfold on;simpa only [embed,evStar,show ev r (0:K)=0 by simp [ev]] using h
def Anchor (a b c d:V K) (v:Z) : Prop :=
  v≠0 ∧ ∀ z:Z, on a 21 1 1 z → ∀ p∈vary b, ∀ q∈vary d,
    (oneSide a p (21:Z) 1 1 z)^20 * (oneSide c q (21:Z) z z 1)^20=v
instance (a b c d:V K) (v:Z) : Decidable (Anchor a b c d v) := by unfold Anchor;infer_instance
def Clash (a b c d:V K) (v:Z) (x y z u:M) : Prop :=
  ∃ p∈vary b, ∃ q∈vary d, obs a p x y z u≠0 ∧ obs c q z u x y≠0 ∧
     obs a p x y z u*obs c q z u x y≠v
instance (a b c d:V K) (v:Z) (x y z u:M) : Decidable (Clash a b c d v x y z u) := by
  unfold Clash;infer_instance
def Dyad (a b c d:V K) (v:Z) (k:ℕ) : Prop :=
  ∀ x y:M, (x*y).val%2=k → ∀ z:M, on a 7 x y z → ∀ u:M, on a 10 y x u →
    (z*u).val%2≠k → Clash a b c d v x y z u
instance (a b c d:V K) (v:Z) (k:ℕ) : Decidable (Dyad a b c d v k) := by
  unfold Dyad;infer_instance
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot)
def Exit (a c:V K) (k:ℕ) := ∀ s t:K, prim s → prim t → prim (s^2) →
    N s%2=k → N t%2≠k → admiss a s t → admiss c t s → False
lemma pNon {s:K} (hs : prim (s^2)) : ev (21:Z) s ≠ 0 := by
  intro hx
  apply hs.ne_zero (p:=41)
  rw [sq]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  unfold ev at hx
  push_cast at hx ⊢
  have hh : (s.re:Z) = -s.im*21 := by linear_combination hx
  rw [hh]
  constructor
  · convert (mul_zero ((s.im:Z)^2)).trans (Eq.refl 0) using 1
    calc
      _ = (s.im:Z)^2*(21^2+10) := by ring
      _ = _ := by rw [show (21:Z)^2+10=0 by decide +kernel]
  · calc
      _ = (s.im:Z)^2*(-2*21+1) := by ring
      _ = 0 := by rw [show -2*(21:Z)+1=0 by decide +kernel,mul_zero]
lemma normM (s:K) : ((ev 7 s:M)*ev 10 s).val%2=(N s%2).toNat := by
  have h₁ : (7:M)^2=7+↑(10:ℤ) := by decide +kernel
  rw [←show (1:M)-7=10 by decide +kernel,←evNorm h₁]
  have h : ((((N s:M).val):ℕ):ℤ)=N s%16 := ZMod.val_intCast _
  omega
lemma dyadRead {a:V K} {s t:K} (he : admiss a s t) :
    on a 7 (ev 7 s:M) (ev 10 s) (ev 7 t) ∧ on a 10 (ev 10 s:M) (ev 7 s) (ev 10 t) := by
  exact ⟨by simpa only [show (1:M)-7=10 by decide +kernel] using onEv he (by decide +kernel : (7:M)^2=7+↑(10:ℤ)),
    by simpa only [show (1:M)-10=7 by decide +kernel] using onEv he (by decide +kernel : (10:M)^2=10+↑(10:ℤ))⟩
def Shut (a:V K) (k:ℕ) := ∀ x y:M, (x*y).val%2=k → ∀ z:M, on a 7 x y z →
    ∀ u:M, on a 10 y x u → (z*u).val%2=k
instance (a:V K) (k:ℕ) : Decidable (Shut a k) := by unfold Shut;infer_instance
lemma shut {a c:V K} {k:ℕ} (h : Shut a k) : Exit a c k := by
  intro s t _ _ _ hp hn he _
  obtain ⟨h₁,h₂⟩ := dyadRead he
  have H := h _ _ (by rw [normM s,hp];simp) _ h₁ _ h₂
  rw [normM] at H
  omega
lemma anchorZ {a b c d:V K} {v x y:Z} (ha : Anchor a b c d v)
    {p q:V K} (hp:p∈vary b) (hq:q∈vary d) (hx:x≠0) (he : on a 21 x x y) :
    (oneSide a p 21 x x y)^20*(oneSide c q 21 y y x)^20=v := by
  obtain ⟨_,ha⟩ := ha
  let z := y/x
  have hz : y=z*x := (div_mul_cancel₀ y hx).symm
  have h : on a (21:Z) 1 1 z := by
    unfold on dot at he ⊢
    rw [hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  have hm := ha z h p hp q hq
  rw [hz,show oneSide a p 21 x x (z*x)=x*oneSide a p 21 1 1 z by unfold oneSide dot;ring,
    show oneSide c q 21 (z*x) (z*x) x=x*oneSide c q 21 z z 1 by unfold oneSide dot;ring,
    mul_pow,mul_pow,mul_mul_mul_comm,hm,←pow_add]
  rw [show 20+20=41-1 by decide,ZMod.pow_card_sub_one_eq_one hx,one_mul]
lemma conflict {a c:V K} {k:ℕ} (b d:V K) (v:Z) (hb : Valid a b) (hd : Valid c d)
    (ha : Anchor a b c d v) (h : Dyad a b c d v k) : Exit a c k := by
  intro s t hs ht hp h₁ h₂ he hf
  obtain ⟨h₃,h₄⟩ := dyadRead he
  obtain ⟨p,hp',q,hq,hl,hm,hh⟩ := h (ev 7 s) (ev 10 s) (by rw [normM,h₁];simp)
    _ h₃ _ h₄ (by rw [normM];omega)
  have hr : (21:Z)^2=21+↑(10:ℤ) := by decide +kernel
  have he' := onEv he hr
  rw [show (1:Z)-21=21 by decide +kernel] at he'
  have H := anchorZ ha hp' hq (pNon hp) he'
  have ht₁ : oneSide a p 21 (ev 21 s:Z) (ev 21 s) (ev 21 t)≠0 := by
    intro h₀
    apply ha.1;rw [←H,h₀,zero_pow (by decide : 20≠0),zero_mul]
  have ht₂ : oneSide c q 21 (ev 21 t:Z) (ev 21 t) (ev 21 s)≠0 := by
    intro h₀
    apply ha.1;rw [←H,h₀,zero_pow (by decide : 20≠0),mul_zero]
  apply hh
  rw [pinTest (variant hb hp') hs he hl ht₁,pinTest (variant hd hq) ht hf hm ht₂,H]
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
def eps : K := g 27 10
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project {q:ℕ} [Fact q.Prime] (h₂ : ¬2∣q) (hs : Squarefree (2*q))
    (sol : Sol (41*q) 1 41) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧ N x%2=0 ∧ N y%2=1 ∧
    (N x=d^2 ∧ N y=q*e^2 ∨ N x=q*d^2 ∧ N y=e^2) := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=41) (b:=1) (c:=1) (r:=q)
    sol (by simp) (by positivity) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halves (Or.inl h₂) h f (yz_coprime (by decide +kernel) hs h f pr)
  obtain ⟨d,e,hd⟩ := halves_split hq cp ab
  have hb : b%2=0 := by
    have e := congrArg (fun n:ℕ ↦ (n:ZMod 8)) eq
    push_cast at e
    have test : ∀ a b u:ZMod 8, a.val%2=1 → a^2+4*b^2=41*u^2 → b.val%2=0 := by decide +kernel
    have ht := test _ _ _ (show (a:ZMod 8).val%2=1 by rw [ZMod.val_natCast];omega) e
    rw [ZMod.val_natCast] at ht;omega
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,e,d,x,w,hj,px,pw,hw,ht,by rw [hX];omega,by rw [hY];omega,?_⟩
  · rw [hX,hY]
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · right;exact_mod_cast And.intro hb ha
    · left;exact_mod_cast And.intro hb ha
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open Higher (V dot)
open QuadraticAlgebra Extra OMA.S_oeis_a062693
def left (e δ:K) : V K := ⟨1,e,-δ⟩
def right (e δ:K) (m:ℤ) : V K := ⟨δ,-e*star δ,-m⟩
def Rows (δ:K) :=
  Exit (left eps δ) (right eps δ 2) 0 ∧
  Exit (left (-eps) δ) (right (-eps) δ 2) 0 ∧
  Exit (left eps (2*δ)) (right eps δ 1) 1 ∧
  Exit (left (-eps) (2*δ)) (right (-eps) δ 1) 1
lemma Mpar {q:ℕ} {s u x y δ:K} {j:ℤ} (hq : (q:ℤ)%2=1) (hδ : N δ=q)
    (hj : j=1 ∨ j= -1) (hs : x=(j:K)*s^2) (hu : y=(j:K)*(δ*u^2)) :
    N s%2=N x%2 ∧ N u%2=N y%2 := by
  have hh (a:ℤ) : a^2%2=a%2 := by
    rw [sq,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide
  have he : N x=N s ^2 ∧ N y=q*N u ^2 := by
    rw [hs,hu,←hδ];rcases hj with rfl|rfl <;> simp [N]
  rw [he.1,he.2,hh,Int.mul_emod (q:ℤ),hq,one_mul,hh];omega
lemma rank {q:ℕ} [Fact q.Prime] (h₂ : ¬2∣q) (hs : Squarefree (2*q))
    {r:ZMod q} (hr : r^2=r+↑(10:ℤ)) (hne : r≠1-r)
    {π:K} (hp : N π=q) (ht : 0<tr π)
    (hp₁ : Rows π) (hp₂ : Rows (star π))
    (hlen : ((filtered (41*q) [41,q] true).erase (1,41)).length < 8) :
    Module.finrank ℤ (curve (41*q)).Point < 3 := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=41*q) (by positivity) (ps:=[41,q])
    (by simp [hq,show Nat.Prime 41 by decide]) (by simp) true 1 41 (by decide) ?_) hlen
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht',ox,oy,h⟩ := project h₂ hs sol
  have he' : 2*x=y+(-(j:K)*eps)*star y := by
    rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -x*unitId
  have both (δ:K) (hδ:δ=π ∨ δ=star π) : Rows δ ∧ N δ=q := by
    rcases hδ with rfl|rfl
    · exact ⟨hp₁,hp⟩
    · exact ⟨hp₂,by rw [N,QuadraticAlgebra.norm_star];exact hp⟩
  rcases h with h|h
  · obtain ⟨δ,k,s,u,hδ,hk,hx',hy',hs',hu⟩ := alignedOne disc (by decide) hr hne hp ht hx hy ht' h.1 h.2
    obtain ⟨⟨ha,hb,_,_⟩,nd⟩ := both δ hδ
    obtain ⟨oa,ob⟩ := Mpar (by omega) nd hk hx' hy'
    have H : Exit (left ((j:K)*eps) δ) (right ((j:K)*eps) δ 2) 0 := by
      rcases hj with rfl|rfl
      · simpa using ha
      · simpa using hb
    rw [hx'] at hx
    apply H s u hs' hu (prim_mul hx) (by omega) (by omega)
    · rw [hx',hy'] at he
      simp only [admiss,left,dot]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at he
      · linear_combination -he
      · linear_combination he
    · rw [hx',hy'] at he'
      simp only [admiss,right,dot,Int.cast_ofNat]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow,star_mul] at he'
      · linear_combination -he'
      · linear_combination he'
  · rw [mul_comm] at ht'
    obtain ⟨δ,k,s,u,hδ,hk,hy',hx',hs',hu⟩ := alignedOne disc (by decide) hr hne hp ht hy hx ht' h.2 h.1
    obtain ⟨⟨_,_,ha,hb⟩,nd⟩ := both δ hδ
    obtain ⟨oa,ob⟩ := Mpar (by omega) nd hk hy' hx'
    have H : Exit (left (-(j:K)*eps) (2*δ)) (right (-(j:K)*eps) δ 1) 1 := by
      rcases hj with rfl|rfl
      · simpa using hb
      · simpa using ha
    rw [hy'] at hy
    apply H s u hs' hu (prim_mul hy) (by omega) (by omega)
    · rw [hx',hy'] at he'
      simp only [admiss,left,dot]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at he'
      · linear_combination -he'
      · linear_combination he'
    · rw [hx',hy'] at he
      simp only [admiss,right,dot,Int.cast_one]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow,star_mul] at he
      · linear_combination -he
      · linear_combination he
end A062693Local.Mirror
namespace A062693Local.Mirror
open A062693Local.Gauss
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem rank9143 : Module.finrank ℤ (curve 9143).Point < 3 := by
  let _ : Fact (Nat.Prime 223) := ⟨by decide +kernel⟩
  refine rank (q:=223) (π:=g 61 22) (r:=95)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact shut (by decide +kernel)
    · exact conflict ⟨g 7 3,g (-2) 1,g 1 0⟩ ⟨g (-13) 4,g (-7) 2,g (-3) 5⟩ 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g 9 2,g (-43) 12,g (-3) 1⟩ ⟨g 1 0,g 2 1,g 25 9⟩ (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact conflict ⟨g (-10) 3,g (-63) 17,g 1 0⟩ ⟨g 5 2,g (-111) 30,g (-8) 5⟩ (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g (-11) 2,g (-53) 14,g 2 1⟩ ⟨g 1 0,g (-211) 57,g (-34) 9⟩ 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem rank14719 : Module.finrank ℤ (curve 14719).Point < 3 := by
  let _ : Fact (Nat.Prime 359) := ⟨by decide +kernel⟩
  refine rank (q:=359) (π:=g 19 2) (r:=170)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact conflict ⟨g 4 0,g (-7) 2,g 1 0⟩ ⟨g (-1) 2,g 1 0,g (-14) 1⟩ (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g (-21) 6,g (-59) 16,g (-4) 1⟩ ⟨g (-2) 1,g (-41) 11,g (-27) 8⟩ 1
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact shut (by decide +kernel)
    · exact conflict ⟨g 3 3,g (-2) 1,g 1 0⟩ ⟨g (-1) 2,g (-37) 10,g 13 1⟩ (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g (-19) 4,g (-133) 36,g (-3) 1⟩ ⟨g (-9) 3,g (-26) 7,g (-53) 12⟩ (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def openFive : List ℕ := [6198,10518,15558,18343,18599]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reduction5 (remaining : ∀ n ∈ openFive, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Even.reduction7
  intro n hn
  have H : ∀ n ∈ Even.seven, n ∈ openFive ∨ n=9143 ∨ n=14719 := by decide +kernel
  rcases H n hn with h|rfl|rfl
  · exact remaining n h
  · exact rank9143.ne
  · exact rank14719.ne
end A062693Local.Mirror

/- Discriminant 2657. -/
namespace A062693Local.Huge
open A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev K := QK 664
abbrev g := @A062693Local.Gauss.g 664
lemma disc : Prime (4*(664:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open Higher (V dot partner det gram normalize)
open QuadraticAlgebra
scoped instance p2657 : Fact (Nat.Prime 2657) := ⟨by decide +kernel⟩
lemma inertVal {p:ℕ} (hp : p.Prime) (h₂ : p≠2) (hi : ¬IsSquare (p:ZMod 2657))
    (z:K) (hz : N z≠0) : 2∣(N z).natAbs.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : z.im=0
  · have hzn : N z=z.re^2 := by simp [normEq,h₀]
    rw [hzn,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize z.re z.im h₀
  let w := g u v
  have hw : prim w := h
  have hn : ¬p∣(N w).natAbs := by
    intro hn
    obtain ⟨r,hr,_⟩ := extractRoot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hn)) hw.ne_zero
    apply hi
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 2657%4=1) h₂]
    refine ⟨2*r-1,?_⟩
    push_cast
    linear_combination -4*hr
  have hzn : N z=d^2*N w := by
    simp only [normEq,w,gre,gim,he,hf];ring
  rw [hzn,Int.natAbs_mul,Int.natAbs_pow]
  rw [hzn] at hz
  rw [Nat.factorization_mul (by simp [hd]) (by simpa using right_ne_zero_of_mul hz),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
def Rest (p:ℕ) := p≠2 ∧ p≠2657 ∧ p≠7 ∧ p≠7
lemma val {p:ℕ} (hp : p.Prime) (hb : Rest p) {m:ℤ} (hm : m≠0)
    (h : ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    ((p:ZMod 2657)^m.natAbs.factorization p)^664=1 := by
  obtain ⟨d,z,hg,h0⟩ := h
  have hd : ¬p∣(N d).natAbs := fun h ↦ h0
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hd' : N d≠0 := by intro h;simp [h] at h0
  have hz : N z≠0 := by
    intro h;apply mul_ne_zero hm hd';rw [hg,h];simp
  have hv := congrArg (fun n:ℤ ↦ n.natAbs.factorization p) hg
  change (m*N d).natAbs.factorization p=(N z^2).natAbs.factorization p at hv
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by simpa using hm) (by simpa using hd'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at hv
  have hp' : (p:ZMod 2657)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (by decide +kernel) hp)]
    exact Ne.symm hb.2.1
  rw [hv,←pow_mul]
  by_cases hq : IsSquare (p:ZMod 2657)
  · have h₁ : (p:ZMod 2657)^1328=1 := (ZMod.euler_criterion 2657 hp').mp hq
    rw [show 2*(N z).natAbs.factorization p*664=1328*(N z).natAbs.factorization p by ring,
        pow_mul,h₁,one_pow]
  obtain ⟨k,hk⟩ := inertVal hp hb.1 hq z hz
  rw [hk,show 2*(2*k)*664=(2657-1)*k by ring,pow_mul,ZMod.pow_card_sub_one_eq_one hp',one_pow]
lemma fourth {m:ℤ} (hm : (m:ZMod 2657)≠0)
    (h : ∀ p:ℕ, p.Prime → Rest p → ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    (m:ZMod 2657)^664=1 := by
  have h₀ : m≠0 := by intro he;simp [he] at hm
  have hn : m.natAbs≠0 := by simpa using h₀
  have eq (p:ℕ) (hp : p∈m.natAbs.primeFactors) :
      ((p:ZMod 2657)^m.natAbs.factorization p)^664 =
        1 := by
    obtain ⟨hp',hp,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases h2 : p=2
    · subst p; rw [pow_right_comm,show ((2:ℕ):ZMod 2657)^664=1 by decide +kernel,one_pow]
    have h2657 : p≠2657 := by
      rintro rfl
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    by_cases haP : p=7
    · subst p; rw [pow_right_comm,show ((7:ℕ):ZMod 2657)^664=1 by decide +kernel,one_pow]
    by_cases hbP : p=7
    · subst p; rw [pow_right_comm,show ((7:ℕ):ZMod 2657)^664=1 by decide +kernel,one_pow]
    have hb : Rest p := ⟨h2,h2657,haP,hbP⟩
    exact val hp' hb h₀ (h p hp' hb)
  have H := Finset.prod_congr (s₁:=m.natAbs.primeFactors) rfl eq
  rw [Finset.prod_const_one,Finset.prod_pow] at H
  have he : (m.natAbs:ZMod 2657)= ∏ p ∈ m.natAbs.primeFactors,(p:ZMod 2657)^m.natAbs.factorization p := by
    have t := Nat.prod_primeFactors_pow_factorization hn
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n:ℕ ↦ (n:ZMod 2657)) t
  rw [←he] at H
  have hab : (m.natAbs:ZMod 2657)^664=(m:ZMod 2657)^664 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg];ring
  rw [hab] at H
  exact H
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open Higher (V dot partner det gram)
open QuadraticAlgebra
def Valid (a b : V K) : Prop :=
  dot a b b=0 ∧ (N a.x).natAbs ∣ (4*7*7:ℕ) ∧
    (N a.y).natAbs ∣ (4*7*7:ℕ) ∧ (N a.z).natAbs ∣ (4*7*7:ℕ) ∧
    Nat.gcd (N b.x).natAbs (Nat.gcd (N b.y).natAbs (N b.z).natAbs)∣8
instance (a b : V K) : Decidable (Valid a b) := by unfold Valid;infer_instance
lemma clean {p:ℕ} (hp : p.Prime) (hb : Rest p) {a:ℤ} (h : a.natAbs∣4*7*7) :
    (a:ZMod p)≠0 := by
  intro h0
  have hd := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).trans h
  obtain ⟨h₂,_,h₃,h₅⟩ := hb
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=2) (by exact hd : p ∣ (2:ℕ)^2)))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
  exact h₅ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
lemma tangent {a b c:V K} (h : Valid a b) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x) (h₀ : (N (dot a b c):ZMod 2657)≠0) :
    (N (dot a b c):ZMod 2657)^664=1 := by
  obtain ⟨hb,h₁,h₂,h₃,hw⟩ := h
  apply fourth h₀
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using clean hp hn (a:=2) (by decide +kernel)
    have hs : (2657:ZMod p)≠0 := by
      have h : ¬p∣2657 := fun hh ↦ hn.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hh)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2657 p).mp h
    have hk := And.intro (clean hp hn h₁) (And.intro (clean hp hn h₂) (clean hp hn h₃))
    have hr : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0 := by
      by_contra! he
      have lift (x:K) (h : (N x:ZMod p)=0) := Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have hh : p∣8 := (Nat.dvd_gcd (lift _ he.1)
        (Nat.dvd_gcd (lift _ he.2.1) (lift _ he.2.2))).trans hw
      exact hn.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=3) (by exact hh : p ∣ (2:ℕ)^3)))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(664:ℤ)
      · obtain ⟨r,hr'⟩ := h
        exact splitPartner hb hc hr hX hC ht (by norm_num;exact hs) hk hr'
      · exact inertPartner hL hb hr hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨partner a b c v,a.x*a.y*a.z*det b c v,?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
  exact ⟨dot a b c,dot a b c,(sq _).symm,hL⟩
abbrev Z := ZMod 2657
abbrev M := ZMod 16
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
def eps : K := g 324071762773615 12822820720802
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project {q:ℕ} [Fact q.Prime] (h₂ : ¬2∣q) (hs : Squarefree (2*q))
    (sol : Sol (2657*q) 1 2657) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧ N x%2=0 ∧ N y%2=1 ∧
    (N x=d^2 ∧ N y=q*e^2 ∨ N x=q*d^2 ∧ N y=e^2) := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=2657) (b:=1) (c:=1) (r:=q)
    sol (by simp) (by positivity) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halves (Or.inl h₂) h f (yz_coprime (by decide +kernel) hs h f pr)
  obtain ⟨d,e,hd⟩ := halves_split hq cp ab
  have hb : b%2=0 := by
    have e := congrArg (fun n:ℕ ↦ (n:ZMod 8)) eq
    push_cast at e
    have test : ∀ a b u:ZMod 8, a.val%2=1 → a^2+4*b^2=2657*u^2 → b.val%2=0 := by decide +kernel
    have ht := test _ _ _ (show (a:ZMod 8).val%2=1 by rw [ZMod.val_natCast];omega) e
    rw [ZMod.val_natCast] at ht;omega
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,e,d,x,w,hj,px,pw,hw,ht,by rw [hX];omega,by rw [hY];omega,?_⟩
  · rw [hX,hY]
    rcases hd with ⟨ha,hb⟩|⟨ha,hb⟩
    · right;exact_mod_cast And.intro hb ha
    · left;exact_mod_cast And.intro hb ha
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open Higher (V dot)
def oneSide {R:Type} [CommRing R] (a b:V K) (r x y z:R) :=
   dot (embed r a) (embed r b) ⟨x,y,z⟩
def pin (a b:V K) (s t:K) := dot a b ⟨s,star s,t⟩
def admiss (a:V K) (s t:K) := dot a ⟨s,star s,t⟩ ⟨s,star s,t⟩=0
lemma redpin {R:Type} [CommRing R] {r:R} (hr : r^2=r+↑(664:ℤ))
    (a b:V K) (s t:K) :
    ev r (pin a b s t)=oneSide a b r (ev r s) (ev (1-r) s) (ev r t) := by
  unfold pin oneSide;rw [evDot hr];simp only [embed,evStar]
lemma readZ (a b:V K) (s t:K) :
    (N (pin a b s t):Z)= (oneSide a b (1329:Z) (ev 1329 s) (ev 1329 s) (ev 1329 t))^2 := by
  have hr : (1329:Z)^2=1329+↑(664:ℤ) := by decide +kernel
  rw [evNorm hr,show (1:Z)-1329=1329 by decide +kernel,redpin hr,
    show (1:Z)-1329=1329 by decide +kernel,sq]
def on (a:V K) {R:Type} [CommRing R] (r x y z:R) : Prop :=
  dot (embed r a) ⟨x,y,z⟩ ⟨x,y,z⟩=0
instance {R:Type} [CommRing R] [DecidableEq R] (a:V K) (r x y z:R) : Decidable (on a r x y z) := by
  unfold on;infer_instance
lemma onEv {R:Type} [CommRing R] {a:V K} {s t:K} (he : admiss a s t) {r:R} (hr : r^2=r+↑(664:ℤ)) :
    on a r (ev r s) (ev (1-r) s) (ev r t) := by
  have h := congrArg (ev r) he
  rw [evDot hr] at h
  unfold on;simpa only [embed,evStar,show ev r (0:K)=0 by simp [ev]] using h
def Exit (a c:V K) (k:ℕ) := ∀ s t:K, prim s → prim t → prim (s^2) →
    N s%2=k → N t%2≠k → admiss a s t → admiss c t s → False
lemma pNon {s:K} (hs : prim (s^2)) : ev (1329:Z) s ≠ 0 := by
  intro hx
  apply hs.ne_zero (p:=2657)
  rw [sq]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  unfold ev at hx
  push_cast at hx ⊢
  have hh : (s.re:Z) = -s.im*1329 := by linear_combination hx
  rw [hh]
  constructor
  · convert (mul_zero ((s.im:Z)^2)).trans (Eq.refl 0) using 1
    calc
      _ = (s.im:Z)^2*(1329^2+664) := by ring
      _ = _ := by rw [show (1329:Z)^2+664=0 by decide +kernel]
  · calc
      _ = (s.im:Z)^2*(-2*1329+1) := by ring
      _ = 0 := by rw [show -2*(1329:Z)+1=0 by decide +kernel,mul_zero]
lemma normM (s:K) : ((ev 8 s:M)*ev 9 s).val%2=(N s%2).toNat := by
  have h₁ : (8:M)^2=8+↑(664:ℤ) := by decide +kernel
  rw [←show (1:M)-8=9 by decide +kernel,←evNorm h₁]
  have h : ((((N s:M).val):ℕ):ℤ)=N s%16 := ZMod.val_intCast _
  omega
lemma dyadRead {a:V K} {s t:K} (he : admiss a s t) :
    on a 8 (ev 8 s:M) (ev 9 s) (ev 8 t) ∧ on a 9 (ev 9 s:M) (ev 8 s) (ev 9 t) := by
  exact ⟨by simpa only [show (1:M)-8=9 by decide +kernel] using onEv he (by decide +kernel : (8:M)^2=8+↑(664:ℤ)),
    by simpa only [show (1:M)-9=8 by decide +kernel] using onEv he (by decide +kernel : (9:M)^2=9+↑(664:ℤ))⟩
def Shut (a:V K) (k:ℕ) := ∀ x y:M, (x*y).val%2=k → ∀ z:M, on a 8 x y z →
    ∀ u:M, on a 9 y x u → (z*u).val%2=k
instance (a:V K) (k:ℕ) : Decidable (Shut a k) := by unfold Shut;infer_instance
lemma shut {a c:V K} {k:ℕ} (h : Shut a k) : Exit a c k := by
  intro s t _ _ _ hp hn he _
  obtain ⟨h₁,h₂⟩ := dyadRead he
  have H := h _ _ (by rw [normM s,hp];simp) _ h₁ _ h₂
  rw [normM] at H
  omega
def Cert (a b c d:V K) (r:Z) : Prop :=
  (embed (1329:Z) a).z≠0 ∧ on a 1329 1 1 r ∧ ∀ v∈[r,-r],
    (oneSide a b (1329:Z) 1 1 v)^1328*(oneSide c d (1329:Z) v v 1)^1328= -1
instance (a b c d:V K) (r:Z) : Decidable (Cert a b c d r) := by unfold Cert;infer_instance
lemma anchorZ {a b c d:V K} {v x y:Z} (ha : Cert a b c d v)
    (hx:x≠0) (he : on a 1329 x x y) :
    (oneSide a b 1329 x x y)^1328*(oneSide c d 1329 y y x)^1328= -1 := by
  obtain ⟨hz₁,hv,ha⟩ := ha
  let z := y/x
  have hz : y=z*x := (div_mul_cancel₀ y hx).symm
  have h : on a (1329:Z) 1 1 z := by
    unfold on dot at he ⊢
    rw [hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  have hh : z^2=v^2 := by
    unfold on dot at h hv
    apply mul_left_cancel₀ hz₁
    linear_combination h-hv
  have hm := ha z (by simpa using eq_or_eq_neg_of_sq_eq_sq _ _ hh)
  rw [hz,show oneSide a b 1329 x x (z*x)=x*oneSide a b 1329 1 1 z by unfold oneSide dot;ring,
    show oneSide c d 1329 (z*x) (z*x) x=x*oneSide c d 1329 z z 1 by unfold oneSide dot;ring,
    mul_pow,mul_pow,mul_mul_mul_comm,hm,←pow_add]
  rw [show 1328+1328=2657-1 by decide,ZMod.pow_card_sub_one_eq_one hx,one_mul]
lemma obs {a b:V K} {s t:K} (h : Valid a b) (hp : prim s) (he : admiss a s t) :
    (oneSide a b 1329 (ev 1329 s:Z) (ev 1329 s) (ev 1329 t))^1328=0 ∨
    (oneSide a b 1329 (ev 1329 s:Z) (ev 1329 s) (ev 1329 t))^1328=1 := by
  rw [pow_mul _ 2 664,←readZ]
  by_cases hz : (N (pin a b s t):Z)=0
  · left;rw [hz,zero_pow (by decide : 664≠0)]
  · right; exact tangent h he hp rfl hz
lemma conflict {a c:V K} {k:ℕ} (b d:V K) (r:Z) (hb : Valid a b) (hd : Valid c d)
    (h : Cert a b c d r) : Exit a c k := by
  intro s t hs ht hp _ _ he hf
  have he' := onEv he (by decide +kernel : (1329:Z)^2=1329+↑(664:ℤ))
  rw [show (1:Z)-1329=1329 by decide +kernel] at he'
  have H := anchorZ h (pNon hp) he'
  rcases obs hb hs he with e|e <;> rcases obs hd ht hf with f|f <;>
    rw [e,f] at H <;> revert H <;> decide +kernel
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open Higher (V dot)
open QuadraticAlgebra Extra OMA.S_oeis_a062693
def left (e δ:K) : V K := ⟨1,e,-δ⟩
def right (e δ:K) (m:ℤ) : V K := ⟨δ,-e*star δ,-m⟩
def Rows (δ:K) :=
  Exit (left eps δ) (right eps δ 2) 0 ∧
  Exit (left (-eps) δ) (right (-eps) δ 2) 0 ∧
  Exit (left eps (2*δ)) (right eps δ 1) 1 ∧
  Exit (left (-eps) (2*δ)) (right (-eps) δ 1) 1
lemma Mpar {q:ℕ} {s u x y δ:K} {j:ℤ} (hq : (q:ℤ)%2=1) (hδ : N δ=q)
    (hj : j=1 ∨ j= -1) (hs : x=(j:K)*s^2) (hu : y=(j:K)*(δ*u^2)) :
    N s%2=N x%2 ∧ N u%2=N y%2 := by
  have hh (a:ℤ) : a^2%2=a%2 := by
    rw [sq,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide
  have he : N x=N s ^2 ∧ N y=q*N u ^2 := by
    rw [hs,hu,←hδ];rcases hj with rfl|rfl <;> simp [N]
  rw [he.1,he.2,hh,Int.mul_emod (q:ℤ),hq,one_mul,hh];omega
lemma rank {q:ℕ} [Fact q.Prime] (h₂ : ¬2∣q) (hs : Squarefree (2*q))
    {r:ZMod q} (hr : r^2=r+↑(664:ℤ)) (hne : r≠1-r)
    {π:K} (hp : N π=q) (ht : 0<tr π)
    (hp₁ : Rows π) (hp₂ : Rows (star π))
    (hlen : ((filtered (2657*q) [2657,q] true).erase (1,2657)).length < 8) :
    Module.finrank ℤ (curve (2657*q)).Point < 3 := by
  have hq : q.Prime := Fact.out
  have hpos := hq.pos
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=2657*q) (by positivity) (ps:=[2657,q])
    (by simp [hq,show Nat.Prime 2657 by decide +kernel]) (by simp) true 1 2657 (by decide +kernel) ?_) hlen
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht',ox,oy,h⟩ := project h₂ hs sol
  have he' : 2*x=y+(-(j:K)*eps)*star y := by
    rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -x*unitId
  have both (δ:K) (hδ:δ=π ∨ δ=star π) : Rows δ ∧ N δ=q := by
    rcases hδ with rfl|rfl
    · exact ⟨hp₁,hp⟩
    · exact ⟨hp₂,by rw [N,QuadraticAlgebra.norm_star];exact hp⟩
  rcases h with h|h
  · obtain ⟨δ,k,s,u,hδ,hk,hx',hy',hs',hu⟩ := alignedOne disc (by decide) hr hne hp ht hx hy ht' h.1 h.2
    obtain ⟨⟨ha,hb,_,_⟩,nd⟩ := both δ hδ
    obtain ⟨oa,ob⟩ := Mpar (by omega) nd hk hx' hy'
    have H : Exit (left ((j:K)*eps) δ) (right ((j:K)*eps) δ 2) 0 := by
      rcases hj with rfl|rfl
      · simpa using ha
      · simpa using hb
    rw [hx'] at hx
    apply H s u hs' hu (prim_mul hx) (by omega) (by omega)
    · rw [hx',hy'] at he
      simp only [admiss,left,dot]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at he
      · linear_combination -he
      · linear_combination he
    · rw [hx',hy'] at he'
      simp only [admiss,right,dot,Int.cast_ofNat]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow,star_mul] at he'
      · linear_combination -he'
      · linear_combination he'
  · rw [mul_comm] at ht'
    obtain ⟨δ,k,s,u,hδ,hk,hy',hx',hs',hu⟩ := alignedOne disc (by decide) hr hne hp ht hy hx ht' h.2 h.1
    obtain ⟨⟨_,_,ha,hb⟩,nd⟩ := both δ hδ
    obtain ⟨oa,ob⟩ := Mpar (by omega) nd hk hy' hx'
    have H : Exit (left (-(j:K)*eps) (2*δ)) (right (-(j:K)*eps) δ 1) 1 := by
      rcases hj with rfl|rfl
      · simpa using hb
      · simpa using ha
    rw [hy'] at hy
    apply H s u hs' hu (prim_mul hy) (by omega) (by omega)
    · rw [hx',hy'] at he'
      simp only [admiss,left,dot]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow] at he'
      · linear_combination -he'
      · linear_combination he'
    · rw [hx',hy'] at he
      simp only [admiss,right,dot,Int.cast_one]
      rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,star_neg,
        star_pow,star_mul] at he
      · linear_combination -he
      · linear_combination he
end A062693Local.Huge
namespace A062693Local.Huge
open A062693Local.Gauss
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem rank18599 : Module.finrank ℤ (curve 18599).Point < 3 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  refine rank (q:=7) (π:=g 7127 282) (r:=3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_ (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact conflict ⟨g 8 0,g 14785184 (-562751),g 184 (-7)⟩ ⟨g 79 (-3),g (-491595) 18711,g 4 0⟩ 58
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g 1 1,g 122482401 (-4661903),g 368 (-14)⟩ ⟨g 53 (-2),g (-163865) 6237,g 28 1⟩ 352
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
  · refine ⟨?_,?_,?_,?_⟩
    · exact shut (by decide +kernel)
    · exact conflict ⟨g 8 0,g 92912033 (-3536401),g (-177) (-7)⟩ ⟨g (-76) (-3),g (-12574877220) 478622703,g 4 0⟩ 726
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact shut (by decide +kernel)
    · exact conflict ⟨g (-2) 1,g 171038882 (-6510051),g (-354) (-14)⟩ ⟨g (-2224) (-88),g 1716772146 (-65343471),g (-74) (-3)⟩ 558
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
def openFour : List ℕ := [6198,10518,15558,18343]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reduction4 (remaining : ∀ n ∈ openFour, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Mirror.reduction5
  intro n hn
  have H : ∀ n ∈ Mirror.openFive, n ∈ openFour ∨ n=18599 := by decide +kernel
  rcases H n hn with h|rfl
  · exact remaining n h
  · exact rank18599.ne
end A062693Local.Huge

/- Discriminant 1033. -/
namespace A062693Local.First
open A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev K := QK 258
abbrev g := @A062693Local.Gauss.g 258
lemma disc : Prime (4*(258:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open Higher (V dot partner det gram normalize)
open QuadraticAlgebra
scoped instance p1033 : Fact (Nat.Prime 1033) := ⟨by decide +kernel⟩
lemma inertVal {p:ℕ} (hp : p.Prime) (h₂ : p≠2) (hi : ¬IsSquare (p:ZMod 1033))
    (z:K) (hz : N z≠0) : 2∣(N z).natAbs.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : z.im=0
  · have hzn : N z=z.re^2 := by simp [normEq,h₀]
    rw [hzn,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize z.re z.im h₀
  let w := g u v
  have hw : prim w := h
  have hn : ¬p∣(N w).natAbs := by
    intro hn
    obtain ⟨r,hr,_⟩ := extractRoot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hn)) hw.ne_zero
    apply hi
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 1033%4=1) h₂]
    refine ⟨2*r-1,?_⟩
    push_cast
    linear_combination -4*hr
  have hzn : N z=d^2*N w := by
    simp only [normEq,w,gre,gim,he,hf];ring
  rw [hzn,Int.natAbs_mul,Int.natAbs_pow]
  rw [hzn] at hz
  rw [Nat.factorization_mul (by simp [hd]) (by simpa using right_ne_zero_of_mul hz),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
def Rest (p:ℕ) := p≠2 ∧ p≠1033 ∧ p≠3 ∧ p≠3
lemma val {p:ℕ} (hp : p.Prime) (hb : Rest p) {m:ℤ} (hm : m≠0)
    (h : ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    ((p:ZMod 1033)^m.natAbs.factorization p)^258=1 := by
  obtain ⟨d,z,hg,h0⟩ := h
  have hd : ¬p∣(N d).natAbs := fun h ↦ h0
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hd' : N d≠0 := by intro h;simp [h] at h0
  have hz : N z≠0 := by
    intro h;apply mul_ne_zero hm hd';rw [hg,h];simp
  have hv := congrArg (fun n:ℤ ↦ n.natAbs.factorization p) hg
  change (m*N d).natAbs.factorization p=(N z^2).natAbs.factorization p at hv
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by simpa using hm) (by simpa using hd'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at hv
  have hp' : (p:ZMod 1033)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (by decide +kernel) hp)]
    exact Ne.symm hb.2.1
  rw [hv,←pow_mul]
  by_cases hq : IsSquare (p:ZMod 1033)
  · have h₁ : (p:ZMod 1033)^516=1 := (ZMod.euler_criterion 1033 hp').mp hq
    rw [show 2*(N z).natAbs.factorization p*258=516*(N z).natAbs.factorization p by ring,
        pow_mul,h₁,one_pow]
  obtain ⟨k,hk⟩ := inertVal hp hb.1 hq z hz
  rw [hk,show 2*(2*k)*258=(1033-1)*k by ring,pow_mul,ZMod.pow_card_sub_one_eq_one hp',one_pow]
set_option maxRecDepth 8192 in
lemma fourth {m:ℤ} (hm : (m:ZMod 1033)≠0)
    (h : ∀ p:ℕ, p.Prime → Rest p → ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    (m:ZMod 1033)^258=(-1:ZMod 1033)^m.natAbs.factorization 3 := by
  have h₀ : m≠0 := by intro he;simp [he] at hm
  have hn : m.natAbs≠0 := by simpa using h₀
  have eq (p:ℕ) (hp : p∈m.natAbs.primeFactors) :
      ((p:ZMod 1033)^m.natAbs.factorization p)^258 =
        if p=3 then (-1:ZMod 1033)^m.natAbs.factorization 3 else 1 := by
    obtain ⟨hp',hp,_⟩ := Nat.mem_primeFactors.mp hp
    split
    · subst p
      rw [pow_right_comm]
      rw [show ((3:ℕ):ZMod 1033)^258= -1 by decide +kernel]
    rename_i h3
    by_cases h2 : p=2
    · subst p; rw [pow_right_comm,show ((2:ℕ):ZMod 1033)^258=1 by decide +kernel,one_pow]
    have h1033 : p≠1033 := by
      rintro rfl
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    have hb : Rest p := ⟨h2,h1033,h3,h3⟩
    exact val hp' hb h₀ (h p hp' hb)
  have H := Finset.prod_congr (s₁:=m.natAbs.primeFactors) rfl eq
  rw [Finset.prod_ite_eq',Finset.prod_pow] at H
  have he : (m.natAbs:ZMod 1033)= ∏ p ∈ m.natAbs.primeFactors,(p:ZMod 1033)^m.natAbs.factorization p := by
    have t := Nat.prod_primeFactors_pow_factorization hn
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n:ℕ ↦ (n:ZMod 1033)) t
  rw [←he] at H
  have hab : (m.natAbs:ZMod 1033)^258=(m:ZMod 1033)^258 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg];ring
  rw [hab] at H
  by_cases ht : 3∈m.natAbs.primeFactors
  · rwa [if_pos ht] at H
  rw [if_neg ht] at H
  have hh : ¬3∣m.natAbs := fun hd ↦ ht (Nat.mem_primeFactors.mpr ⟨by decide,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero];exact H
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open Higher (V dot partner det gram)
open QuadraticAlgebra
def Valid (a b : V K) : Prop :=
  dot a b b=0 ∧ (N a.x).natAbs ∣ (8*3*3:ℕ) ∧
    (N a.y).natAbs ∣ (8*3*3:ℕ) ∧ (N a.z).natAbs ∣ (8*3*3:ℕ) ∧
    Nat.gcd (N b.x).natAbs (Nat.gcd (N b.y).natAbs (N b.z).natAbs)∣24
instance (a b : V K) : Decidable (Valid a b) := by unfold Valid;infer_instance
lemma clean {p:ℕ} (hp : p.Prime) (hb : Rest p) {a:ℤ} (h : a.natAbs∣8*3*3) :
    (a:ZMod p)≠0 := by
  intro h0
  have hd := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).trans h
  obtain ⟨h₂,_,h₃,h₅⟩ := hb
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=3) (by exact hd : p ∣ (2:ℕ)^3)))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
  exact h₅ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
lemma tangent {a b c:V K} (h : Valid a b) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x) (h₀ : (N (dot a b c):ZMod 1033)≠0) :
    (N (dot a b c):ZMod 1033)^258=(-1:ZMod 1033)^(N (dot a b c)).natAbs.factorization 3 := by
  obtain ⟨hb,h₁,h₂,h₃,hw⟩ := h
  apply fourth h₀
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using clean hp hn (a:=2) (by decide +kernel)
    have hs : (1033:ZMod p)≠0 := by
      have h : ¬p∣1033 := fun hh ↦ hn.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hh)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 1033 p).mp h
    have hk := And.intro (clean hp hn h₁) (And.intro (clean hp hn h₂) (clean hp hn h₃))
    have hr : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0 := by
      by_contra! he
      have lift (x:K) (h : (N x:ZMod p)=0) := Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have hh : p∣24 := (Nat.dvd_gcd (lift _ he.1)
        (Nat.dvd_gcd (lift _ he.2.1) (lift _ he.2.2))).trans hw
      exact clean hp hn (a:=24) (by decide +kernel)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hh))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(258:ℤ)
      · obtain ⟨r,hr'⟩ := h
        exact splitPartner hb hc hr hX hC ht (by norm_num;exact hs) hk hr'
      · exact inertPartner hL hb hr hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨partner a b c v,a.x*a.y*a.z*det b c v,?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
  exact ⟨dot a b c,dot a b c,(sq _).symm,hL⟩
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
lemma halvesSix {u y z t:ℕ}
    (e : 1033*u^2=y^2+6*t^2) (f : z^2=1033*u^2+6*t^2) (pr₀ : PrimN u y z t) :
    ∃ a b v:ℕ, a.Coprime (2*b) ∧ a%2=1 ∧ a^2+4*b^2=1033*u^2 ∧ a*b=6*v^2 := by
  have yz : z^2=y^2+2*6*t^2 := by rw [f,e];ring
  have pr : y.Coprime z := by
    apply Nat.coprime_of_dvd
    intro p hp py pz
    have d₁ : p*p ∣ y^2 := by rw [sq]; exact mul_dvd_mul py py
    have d₂ : p*p ∣ z^2 := by rw [sq]; exact mul_dvd_mul pz pz
    have d₃ : p*p∣2*(6*t^2) := (Nat.dvd_add_iff_right d₁).mpr
      (by rw [←mul_assoc,←yz];exact d₂)
    have dt : p*p∣6*t^2 := by
      by_cases he : p=2
      · subst p
        have he := congrArg (fun i:ℕ ↦ (i:ZMod 4)) e
        have hj := (ZMod.natCast_eq_zero_iff (y^2) 4).mpr (by exact d₁)
        push_cast at he hj
        rw [hj,zero_add] at he
        have aux : ∀ x t:ZMod 4, 1033*x^2=6*t^2 → 6*t^2=0 := by decide +kernel
        have hh := aux _ _ he
        apply (ZMod.natCast_eq_zero_iff _ 4).mp
        push_cast;exact hh
      have cc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
        (fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      exact (cc.mul_left cc).dvd_of_dvd_mul_left d₃
    have pt := cancel_power (by decide +kernel : Squarefree 6) hp dt
    have pu := cancel_power (by decide +kernel : Squarefree 1033) hp
      (show p*p ∣ 1033*u^2 by rw [e];exact dvd_add d₁ dt)
    exact pr₀ p hp ⟨pu,py,pz,pt⟩
  exact halves (Or.inr rfl) e f pr
def eps : K := g 181046474550150103 11627786092048186
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project
    (sol : Sol (1033*6) 1 1033) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧ N x%2=0 ∧ N y%2=1 ∧
    (N x=2*d^2 ∧ N y=3*e^2 ∨ N x=6*d^2 ∧ N y=e^2) := by
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=1033) (b:=1) (c:=1) (r:=6)
    sol (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halvesSix h f pr
  obtain ⟨c,hc⟩ : 2∣b := (Nat.prime_two.dvd_mul.mp
      (show 2∣a*b by rw [ab];omega)).resolve_left (by omega)
  have hd : a*c=3*v^2 := by rw [hc] at ab;nlinarith
  have cp' : a.Coprime (2*c) := by rw [←hc];exact cp.of_dvd_right (dvd_mul_left _ _)
  obtain ⟨d,e,hde⟩ := halves_split (by decide : Nat.Prime 3) cp' hd
  have hb : b%2=0 := by omega
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,e,d,x,w,hj,px,pw,hw,ht,by rw [hX];omega,by rw [hY];omega,?_⟩
  · rw [hX,hY]
    rcases hde with ⟨ha,he⟩|⟨ha,he⟩
    · right;rw [hc,ha,he];push_cast;constructor <;> ring
    · left;rw [hc,ha,he];push_cast;constructor <;> ring
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open QuadraticAlgebra Extra OMA.S_oeis_a062693
open Higher (V dot)
def admiss (a:V K) (s t:K) := dot a ⟨s,star s,t⟩ ⟨s,star s,t⟩=0
def Exit (a c:V K) := ∀ s t:K, prim s → prim t → prim (s^2) → N t%2=1 →
    admiss a s t → admiss c t s → False
def fst (A B embed:K) : V K := ⟨A,embed*star A,-B⟩
def snd (A B embed:K) : V K := ⟨B,-embed*star B,-(2*A)⟩
def Rows (A B:K) := Exit (fst A B eps) (snd A B eps) ∧ Exit (fst A B (-eps)) (snd A B (-eps))
def Alt (A B:K) := A=B ∨ A=star B
lemma peel {p:ℕ} [Fact p.Prime] {r:ZMod p} (hr : r^2=r+↑(258:ℤ)) (hne : r≠1-r)
    {π x:K} {m:ℤ} (hπ : N π=p) (hx : prim x) (hn : N x=p*m) :
    ∃ δ y:K, Alt δ π ∧ x=δ*y ∧ prim y ∧ N y=m := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ (show (N x:ZMod p)=0 by rw [hn];simp)
  have hd : N δ=p := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hπ)
  have hp : p.Prime := Fact.out
  rw [hy] at hx hn
  rw [N,map_mul] at hn
  change N δ*N y=_ at hn
  rw [hd] at hn
  exact ⟨δ,y,hδ,hy,prim_mul hx,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0) hn⟩
lemma aligned {A B a b:K} {C D:ℤ} (ht : 0<tr A) (ht' : 0<tr B)
    (hn : 0 ≤ N A) (hn' : 0 ≤ N B) (ha : prim a) (hb : prim b)
    (hs : 0 < tr (A*a)*tr (B*b))
    (hx : N a=C^2) (hy : N b=D^2) :
    ∃ (j : ℤ) (s u : K), (j=1 ∨ j= -1) ∧ a=(j:K)*s^2 ∧ b=(j:K)*u^2 ∧
      prim s ∧ prim u ∧ prim (s^2) := by
  obtain ⟨j,hj,s,hf⟩ := sq_unit disc ha hx
  obtain ⟨k,hk,u,he⟩ := sq_unit disc hb hy
  have eq : j=k := by
    rw [hf,he] at hs
    have non := mul_nonneg (trmul (by decide) ht hn s) (trmul (by decide) ht' hn' u)
    have neg (x:K) : tr (-x)= -tr x := by simp [tr];ring
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
    all_goals simp [neg] at hs;linarith
  rw [←eq] at he
  rw [hf] at ha
  rw [he,sq] at hb
  have ha' := prim_mul ha
  have hs' : prim s := by rw [sq] at ha';exact prim_mul ha'
  exact ⟨j,s,u,hj,hf,he,hs',prim_mul (prim_mul hb),ha'⟩
def Positive (A B:K) := 0<tr A ∧ 0<tr B ∧ 0 ≤ N A ∧ 0 ≤ N B
instance (A B:K) : Decidable (Positive A B) := by unfold Positive;infer_instance
lemma rule {A B x y:K} {j c d:ℤ} (h : Rows A B) (hp : Positive A B)
    (hx : prim x) (hy : prim y) (nx : N x=c^2) (ny : N y=d^2)
    (oy : N (B*y)%2=1) (ht : 0<tr (A*x)*tr (B*y))
    (hj : j=1 ∨ j= -1) (he : B*y=A*x+(j:K)*eps*star (A*x)) : False := by
  obtain ⟨k,s,u,hk,hu,hv,hs,ht',hsq⟩ := aligned hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hx hy ht nx ny
  have hh : 2*(A*x)=B*y+(-(j:K)*eps)*star (B*y) := by
    rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -(A*x)*unitId
  have odd : N u%2=1 := by
    have hmul : N (B*y)=N B*N u ^2 := by rw [hv];rcases hk with rfl|rfl <;> simp [N]
    rw [hmul,sq,Int.mul_emod,Int.mul_emod (N u)] at oy
    rcases Int.emod_two_eq_zero_or_one (N u) with h'|h'
    · simp [h'] at oy
    exact h'
  have H : Exit (fst A B ((j:K)*eps)) (snd A B ((j:K)*eps)) := by
    rcases hj with rfl|rfl
    · simpa using h.1
    · simpa using h.2
  apply H s u hs ht' hsq odd
  · rw [hu,hv] at he
    simp only [admiss,fst,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at he
    · linear_combination -he
    · linear_combination he
  · rw [hu,hv] at hh
    simp only [admiss,snd,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at hh
    · linear_combination -hh
    · linear_combination hh
def Good (A B:K) := (Rows A B ∧ Positive A B) ∧ (Rows (A*B) 1 ∧ Positive (A*B) 1)
lemma rank {P Q:K} (hp : N P=2) (hq : N Q=3)
    {r:ZMod 3} (hr : r^2=r+↑(258:ℤ)) (hne : r≠1-r)
    (h : ∀ A B:K, Alt A P → Alt B Q → Good A B)
    (hlen : ((filtered (1033*6) [2,3,1033] true).erase (1,1033)).length < 8) :
    Module.finrank ℤ (curve (1033*6)).Point < 3 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=1033*6) (by decide +kernel) (ps:=[2,3,1033])
    (by decide +kernel) (by decide +kernel) true 1 1033 (by decide +kernel) ?_) hlen
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht,_,oy,hf⟩ := project sol
  have hp' : N P=(↑(2:ℕ):ℤ) := hp
  have hq' : N Q=(↑(3:ℕ):ℤ) := hq
  rcases hf with ⟨fx,fy⟩|⟨fx,fy⟩
  · obtain ⟨a,u,ha,hu,cu,nu⟩ := peel (r:=(0:ZMod 2)) (by decide +kernel)
      (by decide +kernel) hp' hx (m:=d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hr hne hq' hy (m:=e^2) fy
    rw [hu,hv] at he ht
    rw [hv] at oy
    exact rule (h a b ha hb).1.1 (h a b ha hb).1.2 cu cv nu nv oy ht hj he
  · rw [show (6:ℤ)=2*3 by decide,mul_assoc] at fx
    obtain ⟨a,u,ha,hu,cu,nu⟩ := peel (r:=(0:ZMod 2)) (by decide +kernel)
      (by decide +kernel) hp' hx (m:=3*d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hr hne hq' cu (m:=d^2) nu
    rw [hu,hv,←mul_assoc] at he ht
    exact rule (h a b ha hb).2.1 (h a b ha hb).2.2 cv hy nv fy (by simpa)
      (by simpa using ht) hj (by simpa using he)
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open Higher (V dot)
abbrev Z := ZMod 1033
abbrev M := ZMod 9
def vr (x:M) : Z := if x=0 then 0 else if x.val%3=0 then -1 else 1
lemma modTwo {n:ℤ} (h : (n:M)≠0) : vr n=(-1:Z)^n.natAbs.factorization 3 := by
  have hz : n.natAbs≠0 := by intro hn;rw [Int.natAbs_eq_zero] at hn;simp [hn] at h
  have hr : ¬3^2 ∣ n.natAbs := fun hd ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr hd))
  have ht : n.natAbs.factorization 3 < 2 := Nat.lt_of_not_ge
    (mt ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hz).mpr hr)
  have h₁ : 1 ≤ n.natAbs.factorization 3 ↔ ((3:ℤ) ∣ n) := by
    rw [←(by decide : Nat.Prime 3).dvd_iff_one_le_factorization hz, ←Int.natCast_dvd];norm_cast
  have hv : (((n:M).val:ℕ):ℤ)=n%9 := ZMod.val_intCast _
  rw [vr,if_neg h]
  generalize he : n.natAbs.factorization 3=k at *
  interval_cases k <;> split_ifs <;> first | omega | decide +kernel
def oneSide {R:Type} [CommRing R] (a b:V K) (r x y z:R) :=
   dot (embed r a) (embed r b) ⟨x,y,z⟩
def obs (a b:V K) (x y z u:M) : Z := vr
  (oneSide a b 3 x y z * oneSide a b 7 y x u)
def pin (a b:V K) (s t:K) := dot a b ⟨s,star s,t⟩
lemma redpin {R:Type} [CommRing R] {r:R} (hr : r^2=r+↑(258:ℤ))
    (a b:V K) (s t:K) :
    ev r (pin a b s t)=oneSide a b r (ev r s) (ev (1-r) s) (ev r t) := by
  unfold pin oneSide;rw [evDot hr];simp only [embed,evStar]
lemma readM (a b:V K) (s t:K) :
    obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t)=vr (N (pin a b s t)) := by
  have h₁ : (3:M)^2=3+↑(258:ℤ) := by decide +kernel
  have h₂ : (7:M)^2=7+↑(258:ℤ) := by decide +kernel
  unfold obs
  rw [evNorm h₁,redpin h₁,show (1:M)-3=7 by decide +kernel,redpin h₂,
    show (1:M)-7=3 by decide +kernel]
lemma readZ (a b:V K) (s t:K) :
    (N (pin a b s t):Z)= (oneSide a b (517:Z) (ev 517 s) (ev 517 s) (ev 517 t))^2 := by
  have hr : (517:Z)^2=517+↑(258:ℤ) := by decide +kernel
  rw [evNorm hr,show (1:Z)-517=517 by decide +kernel,redpin hr,
    show (1:Z)-517=517 by decide +kernel,sq]
lemma pinTest {a b:V K} (h : Valid a b) {s t:K} (hp : prim s) (he : admiss a s t)
    (ho : obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t)≠0)
    (hz : oneSide a b (517:Z) (ev 517 s) (ev 517 s) (ev 517 t)≠0) :
    obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t) =
      (oneSide a b (517:Z) (ev 517 s) (ev 517 s) (ev 517 t))^516 := by
  rw [readM] at ho ⊢
  have hm : (N (pin a b s t):M)≠0 := by
    intro h₀;apply ho;rw [h₀];decide +kernel
  have h₀ : (N (pin a b s t):Z)≠0 := by rw [readZ];exact pow_ne_zero _ hz
  unfold pin at hm h₀ ⊢;rw [modTwo hm,←tangent h he hp rfl h₀]
  rw [show (N (dot a b ⟨s,star s,t⟩):Z)=_ from readZ a b s t,←pow_mul]
def on (a:V K) {R:Type} [CommRing R] (r x y z:R) : Prop :=
  dot (embed r a) ⟨x,y,z⟩ ⟨x,y,z⟩=0
instance {R:Type} [CommRing R] [DecidableEq R] (a:V K) (r x y z:R) : Decidable (on a r x y z) := by
  unfold on;infer_instance
lemma onEv {R:Type} [CommRing R] {a:V K} {s t:K} (he : admiss a s t) {r:R} (hr : r^2=r+↑(258:ℤ)) :
    on a r (ev r s) (ev (1-r) s) (ev r t) := by
  have h := congrArg (ev r) he
  rw [evDot hr] at h
  unfold on;simpa only [embed,evStar,show ev r (0:K)=0 by simp [ev]] using h
lemma pNon {s:K} (hs : prim (s^2)) : ev (517:Z) s ≠ 0 := by
  intro hx
  apply hs.ne_zero (p:=1033)
  rw [sq]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  unfold ev at hx
  push_cast at hx ⊢
  have hh : (s.re:Z) = -s.im*517 := by linear_combination hx
  rw [hh]
  constructor
  · convert (mul_zero ((s.im:Z)^2)).trans (Eq.refl 0) using 1
    calc
      _ = (s.im:Z)^2*(517^2+258) := by ring
      _ = _ := by rw [show (517:Z)^2+258=0 by decide +kernel]
  · calc
      _ = (s.im:Z)^2*(-2*517+1) := by ring
      _ = 0 := by rw [show -2*(517:Z)+1=0 by decide +kernel,mul_zero]
abbrev J := ZMod 16
lemma normM (s:K) : ((ev 2 s:J)*ev 15 s).val%2=(N s%2).toNat := by
  have h₁ : (2:J)^2=2+↑(258:ℤ) := by decide +kernel
  rw [←show (1:J)-2=15 by decide +kernel,←evNorm h₁]
  have h : ((((N s:J).val):ℕ):ℤ)=N s%16 := ZMod.val_intCast _
  omega
lemma dyadRead {a:V K} {s t:K} (he : admiss a s t) :
    on a 2 (ev 2 s:J) (ev 15 s) (ev 2 t) ∧ on a 15 (ev 15 s:J) (ev 2 s) (ev 15 t) := by
  exact ⟨by simpa only [show (1:J)-2=15 by decide +kernel] using onEv he (by decide +kernel : (2:J)^2=2+↑(258:ℤ)),
    by simpa only [show (1:J)-15=2 by decide +kernel] using onEv he (by decide +kernel : (15:J)^2=15+↑(258:ℤ))⟩
def Shut (a:V K) := ∀ x y z:J, on a 2 x y z → ∀ u:J, on a 15 y x u → (z*u).val%2≠1
instance (a:V K) : Decidable (Shut a) := by unfold Shut;infer_instance
lemma shut {a c:V K} (h : Shut a) : Exit a c := by
  intro s t _ _ _ hn he _
  obtain ⟨h₁,h₂⟩ := dyadRead he
  exact h _ _ _ h₁ _ h₂ (by rw [normM,hn];rfl)
structure Row where
  p : V K
  q : V K
  v : Z
def OK (a c:V K) (z:Z) (d:Row) := Valid a d.p ∧ Valid c d.q ∧ d.v≠0 ∧ ∀ x∈[z,-z],
    (oneSide a d.p (517:Z) 1 1 x)^516 * (oneSide c d.q (517:Z) x x 1)^516=d.v
def Clash (a c:V K) (rows:List Row) (x y z u:M) : Prop :=
  ∃ d ∈ rows, obs a d.p x y z u≠0 ∧ obs c d.q z u x y≠0 ∧
     obs a d.p x y z u*obs c d.q z u x y≠d.v
def Pro (x y:M) : Prop := ¬(x.val%3=0 ∧ y.val%3=0)
instance (a c:V K) (v:Z) (d:Row) : Decidable (OK a c v d) := by unfold OK;infer_instance
instance (a c:V K) (rows:List Row) (x y z u:M) : Decidable (Clash a c rows x y z u) := by
  unfold Clash;infer_instance
instance (x y:M) : Decidable (Pro x y) := by unfold Pro;infer_instance
def Grid (a c:V K) (v:Z) (rows:List Row) : Prop :=
  (embed (517:Z) a).z≠0 ∧ on a 517 1 1 v ∧ (∀ d∈rows, OK a c v d) ∧
  ∀ x y:M, Pro x y → ∀ z:M, on a 3 x y z → ∀ u:M, on a 7 y x u →
      Pro z u → Clash a c rows x y z u
instance (a c:V K) (v:Z) (rows:List Row) : Decidable (Grid a c v rows) := by
  unfold Grid;infer_instance
lemma pro (s:K) (h : prim s) : Pro (ev 3 s) (ev 7 s) := by
  rintro ⟨h₁,h₂⟩
  have h (a:ℤ) : ((a:M).val:ℤ)=a%9 := ZMod.val_intCast _
  rw [show ev (3:M) s=((s.re+3*s.im:ℤ):M) by simp [ev];ring] at h₁
  rw [show ev (7:M) s=((s.re+7*s.im:ℤ):M) by simp [ev];ring] at h₂
  have e := h (s.re+3*s.im)
  have f := h (s.re+7*s.im)
  apply ‹prim s›.ne_zero (p:=3)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)⟩
lemma anchorZ {a c:V K} {d:Row} {v x y:Z} (hd : OK a c v d)
    (h₀ : (embed (517:Z) a).z ≠ 0) (hv : on a 517 1 1 v)
    (hx:x≠0) (he : on a 517 x x y) :
    (oneSide a d.p 517 x x y)^516*(oneSide c d.q 517 y y x)^516=d.v := by
  let z := y/x
  have hz : y=z*x := (div_mul_cancel₀ y hx).symm
  have h : on a (517:Z) 1 1 z := by
    unfold on dot at he ⊢
    rw [hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  have hh : z^2=v^2 := by
    unfold on dot at h hv
    apply mul_left_cancel₀ h₀
    linear_combination h-hv
  have hm := hd.2.2.2 z (by simpa using eq_or_eq_neg_of_sq_eq_sq _ _ hh)
  rw [hz,show oneSide a d.p 517 x x (z*x)=x*oneSide a d.p 517 1 1 z by unfold oneSide dot;ring,
    show oneSide c d.q 517 (z*x) (z*x) x=x*oneSide c d.q 517 z z 1 by unfold oneSide dot;ring,
    mul_pow,mul_pow,mul_mul_mul_comm,hm,←pow_add]
  rw [show 516+516=1033-1 by decide,ZMod.pow_card_sub_one_eq_one hx,one_mul]
lemma conflict {a c:V K} (v:Z) (rows:List Row) (h : Grid a c v rows) : Exit a c := by
  intro s t hs ht hp _ he hf
  obtain ⟨h₀,hv,hV,h⟩ := h
  have h₃ := onEv he (by decide +kernel : (3:M)^2=3+↑(258:ℤ))
  have h₄ := onEv he (by decide +kernel : (7:M)^2=7+↑(258:ℤ))
  rw [show (1:M)-3=7 by decide +kernel] at h₃
  rw [show (1:M)-7=3 by decide +kernel] at h₄
  obtain ⟨d,hd,hl,hm,hh⟩ := h _ _ (pro s hs) _ h₃ _ h₄ (pro t ht)
  have dd := hV d hd
  have he' := onEv he (by decide +kernel : (517:Z)^2=517+↑(258:ℤ))
  rw [show (1:Z)-517=517 by decide +kernel] at he'
  have H := anchorZ dd h₀ hv (pNon hp) he'
  have ht₁ : oneSide a d.p 517 (ev 517 s:Z) (ev 517 s) (ev 517 t)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 516≠0),zero_mul]
  have ht₂ : oneSide c d.q 517 (ev 517 t:Z) (ev 517 t) (ev 517 s)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 516≠0),mul_zero]
  apply hh
  rw [pinTest dd.1 hs he hl ht₁,pinTest dd.2.1 ht hf hm ht₂,H]
end A062693Local.First
namespace A062693Local.First
open A062693Local.Gauss
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem rank6198 : Module.finrank ℤ (curve 6198).Point < 3 := by
  refine rank (P:=g 109 7) (Q:=g 110935917 7124906) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  rintro a b (rfl|rfl) (rfl|rfl)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact conflict 30
          [⟨⟨g (-598365) 36111,g 9329 (-563),g 5 1⟩,⟨g 10 0,g (-2406092062) 145206338,g (-425008) 25649⟩,1⟩,
           ⟨⟨g (-598365) 36111,g 9329 (-563),g (-5) (-1)⟩,⟨g 10 0,g (-2406092062) 145206338,g 425008 (-25649)⟩,1⟩,
           ⟨⟨g (-598365) 36111,g (-9329) 563,g 5 1⟩,⟨g 10 0,g 2406092062 (-145206338),g (-425008) 25649⟩,1⟩,
           ⟨⟨g (-598365) 36111,g (-9329) 563,g (-5) (-1)⟩,⟨g 10 0,g 2406092062 (-145206338),g 425008 (-25649)⟩,1⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict 482
          [⟨⟨g (-83) 5,g 236121646 (-14249812),g 6991 449⟩,⟨g (-57812) (-3713),g 24473339608340 (-1476952640043),g 34 (-2)⟩,1⟩,
           ⟨⟨g (-83) 5,g 236121646 (-14249812),g (-6991) (-449)⟩,⟨g (-57812) (-3713),g 24473339608340 (-1476952640043),g (-34) 2⟩,1⟩,
           ⟨⟨g (-83) 5,g (-236121646) 14249812,g 6991 449⟩,⟨g (-57812) (-3713),g (-24473339608340) 1476952640043,g 34 (-2)⟩,1⟩,
           ⟨⟨g (-83) 5,g (-236121646) 14249812,g (-6991) (-449)⟩,⟨g (-57812) (-3713),g (-24473339608340) 1476952640043,g (-34) 2⟩,1⟩] (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact conflict 302
          [⟨⟨g 78 5,g (-5048305770) 304662488,g (-7440) 449⟩,⟨g 61525 (-3713),g (-251651) 15187,g 32 2⟩,(-1)⟩,
           ⟨⟨g 78 5,g 5048305770 (-304662488),g (-7440) 449⟩,⟨g 61525 (-3713),g (-251651) 15187,g 32 2⟩,1⟩,
           ⟨⟨g 78 5,g 5048305770 (-304662488),g (-7440) 449⟩,⟨g 61525 (-3713),g (-251651) 15187,g (-32) (-2)⟩,1⟩,
           ⟨⟨g 78 5,g (-5048305770) 304662488,g (-7440) 449⟩,⟨g 61525 (-3713),g 251651 (-15187),g 32 2⟩,1⟩,
           ⟨⟨g 78 5,g (-5048305770) 304662488,g (-7440) 449⟩,⟨g 61525 (-3713),g 251651 (-15187),g (-32) (-2)⟩,1⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict 301
          [⟨⟨g 562254 36111,g 127775142992130 (-7711159890487),g (-6) 1⟩,⟨g 10 0,g (-2642213708) 159456150,g 399359 25649⟩,1⟩,
           ⟨⟨g 562254 36111,g 127775142992130 (-7711159890487),g 6 (-1)⟩,⟨g 10 0,g (-2642213708) 159456150,g 399359 25649⟩,1⟩,
           ⟨⟨g 562254 36111,g (-127775142992130) 7711159890487,g (-6) 1⟩,⟨g 10 0,g 2642213708 (-159456150),g 399359 25649⟩,1⟩,
           ⟨⟨g 562254 36111,g (-127775142992130) 7711159890487,g 6 (-1)⟩,⟨g 10 0,g 2642213708 (-159456150),g 399359 25649⟩,1⟩] (by decide +kernel)
end A062693Local.First

/- Discriminant 1753. -/
namespace A062693Local.Next
open A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev K := QK 438
abbrev g := @A062693Local.Gauss.g 438
lemma disc : Prime (4*(438:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open Higher (V dot partner det gram normalize)
open QuadraticAlgebra
scoped instance p1753 : Fact (Nat.Prime 1753) := ⟨by decide +kernel⟩
lemma inertVal {p:ℕ} (hp : p.Prime) (h₂ : p≠2) (hi : ¬IsSquare (p:ZMod 1753))
    (z:K) (hz : N z≠0) : 2∣(N z).natAbs.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : z.im=0
  · have hzn : N z=z.re^2 := by simp [normEq,h₀]
    rw [hzn,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize z.re z.im h₀
  let w := g u v
  have hw : prim w := h
  have hn : ¬p∣(N w).natAbs := by
    intro hn
    obtain ⟨r,hr,_⟩ := extractRoot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hn)) hw.ne_zero
    apply hi
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 1753%4=1) h₂]
    refine ⟨2*r-1,?_⟩
    push_cast
    linear_combination -4*hr
  have hzn : N z=d^2*N w := by
    simp only [normEq,w,gre,gim,he,hf];ring
  rw [hzn,Int.natAbs_mul,Int.natAbs_pow]
  rw [hzn] at hz
  rw [Nat.factorization_mul (by simp [hd]) (by simpa using right_ne_zero_of_mul hz),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
def Rest (p:ℕ) := p≠2 ∧ p≠1753 ∧ p≠3 ∧ p≠3
lemma val {p:ℕ} (hp : p.Prime) (hb : Rest p) {m:ℤ} (hm : m≠0)
    (h : ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    ((p:ZMod 1753)^m.natAbs.factorization p)^438=1 := by
  obtain ⟨d,z,hg,h0⟩ := h
  have hd : ¬p∣(N d).natAbs := fun h ↦ h0
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hd' : N d≠0 := by intro h;simp [h] at h0
  have hz : N z≠0 := by
    intro h;apply mul_ne_zero hm hd';rw [hg,h];simp
  have hv := congrArg (fun n:ℤ ↦ n.natAbs.factorization p) hg
  change (m*N d).natAbs.factorization p=(N z^2).natAbs.factorization p at hv
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by simpa using hm) (by simpa using hd'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at hv
  have hp' : (p:ZMod 1753)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (by decide +kernel) hp)]
    exact Ne.symm hb.2.1
  rw [hv,←pow_mul]
  by_cases hq : IsSquare (p:ZMod 1753)
  · have h₁ : (p:ZMod 1753)^876=1 := (ZMod.euler_criterion 1753 hp').mp hq
    rw [show 2*(N z).natAbs.factorization p*438=876*(N z).natAbs.factorization p by ring,
        pow_mul,h₁,one_pow]
  obtain ⟨k,hk⟩ := inertVal hp hb.1 hq z hz
  rw [hk,show 2*(2*k)*438=(1753-1)*k by ring,pow_mul,ZMod.pow_card_sub_one_eq_one hp',one_pow]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma fourth {m:ℤ} (hm : (m:ZMod 1753)≠0)
    (h : ∀ p:ℕ, p.Prime → Rest p → ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    (m:ZMod 1753)^438=(-1:ZMod 1753)^m.natAbs.factorization 3 := by
  have h₀ : m≠0 := by intro he;simp [he] at hm
  have hn : m.natAbs≠0 := by simpa using h₀
  have eq (p:ℕ) (hp : p∈m.natAbs.primeFactors) :
      ((p:ZMod 1753)^m.natAbs.factorization p)^438 =
        if p=3 then (-1:ZMod 1753)^m.natAbs.factorization 3 else 1 := by
    obtain ⟨hp',hp,_⟩ := Nat.mem_primeFactors.mp hp
    split
    · subst p
      rw [pow_right_comm]
      rw [show ((3:ℕ):ZMod 1753)^438= -1 by decide +kernel]
    rename_i h3
    by_cases h2 : p=2
    · subst p; rw [pow_right_comm,show ((2:ℕ):ZMod 1753)^438=1 by decide +kernel,one_pow]
    have h1753 : p≠1753 := by
      rintro rfl
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    have hb : Rest p := ⟨h2,h1753,h3,h3⟩
    exact val hp' hb h₀ (h p hp' hb)
  have H := Finset.prod_congr (s₁:=m.natAbs.primeFactors) rfl eq
  rw [Finset.prod_ite_eq',Finset.prod_pow] at H
  have he : (m.natAbs:ZMod 1753)= ∏ p ∈ m.natAbs.primeFactors,(p:ZMod 1753)^m.natAbs.factorization p := by
    have t := Nat.prod_primeFactors_pow_factorization hn
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n:ℕ ↦ (n:ZMod 1753)) t
  rw [←he] at H
  have hab : (m.natAbs:ZMod 1753)^438=(m:ZMod 1753)^438 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg];ring
  rw [hab] at H
  by_cases ht : 3∈m.natAbs.primeFactors
  · rwa [if_pos ht] at H
  rw [if_neg ht] at H
  have hh : ¬3∣m.natAbs := fun hd ↦ ht (Nat.mem_primeFactors.mpr ⟨by decide,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero];exact H
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open Higher (V dot partner det gram)
open QuadraticAlgebra
def Valid (a b : V K) : Prop :=
  dot a b b=0 ∧ (N a.x).natAbs ∣ (8*3*3:ℕ) ∧
    (N a.y).natAbs ∣ (8*3*3:ℕ) ∧ (N a.z).natAbs ∣ (8*3*3:ℕ) ∧
    Nat.gcd (N b.x).natAbs (Nat.gcd (N b.y).natAbs (N b.z).natAbs)∣24
instance (a b : V K) : Decidable (Valid a b) := by unfold Valid;infer_instance
lemma clean {p:ℕ} (hp : p.Prime) (hb : Rest p) {a:ℤ} (h : a.natAbs∣8*3*3) :
    (a:ZMod p)≠0 := by
  intro h0
  have hd := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).trans h
  obtain ⟨h₂,_,h₃,h₅⟩ := hb
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=3) (by exact hd : p ∣ (2:ℕ)^3)))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
  exact h₅ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
lemma tangent {a b c:V K} (h : Valid a b) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x) (h₀ : (N (dot a b c):ZMod 1753)≠0) :
    (N (dot a b c):ZMod 1753)^438=(-1:ZMod 1753)^(N (dot a b c)).natAbs.factorization 3 := by
  obtain ⟨hb,h₁,h₂,h₃,hw⟩ := h
  apply fourth h₀
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using clean hp hn (a:=2) (by decide +kernel)
    have hs : (1753:ZMod p)≠0 := by
      have h : ¬p∣1753 := fun hh ↦ hn.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hh)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 1753 p).mp h
    have hk := And.intro (clean hp hn h₁) (And.intro (clean hp hn h₂) (clean hp hn h₃))
    have hr : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0 := by
      by_contra! he
      have lift (x:K) (h : (N x:ZMod p)=0) := Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have hh : p∣24 := (Nat.dvd_gcd (lift _ he.1)
        (Nat.dvd_gcd (lift _ he.2.1) (lift _ he.2.2))).trans hw
      exact clean hp hn (a:=24) (by decide +kernel)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hh))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(438:ℤ)
      · obtain ⟨r,hr'⟩ := h
        exact splitPartner hb hc hr hX hC ht (by norm_num;exact hs) hk hr'
      · exact inertPartner hL hb hr hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨partner a b c v,a.x*a.y*a.z*det b c v,?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
  exact ⟨dot a b c,dot a b c,(sq _).symm,hL⟩
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
lemma halvesSix {u y z t:ℕ}
    (e : 1753*u^2=y^2+6*t^2) (f : z^2=1753*u^2+6*t^2) (pr₀ : PrimN u y z t) :
    ∃ a b v:ℕ, a.Coprime (2*b) ∧ a%2=1 ∧ a^2+4*b^2=1753*u^2 ∧ a*b=6*v^2 := by
  have yz : z^2=y^2+2*6*t^2 := by rw [f,e];ring
  have pr : y.Coprime z := by
    apply Nat.coprime_of_dvd
    intro p hp py pz
    have d₁ : p*p ∣ y^2 := by rw [sq]; exact mul_dvd_mul py py
    have d₂ : p*p ∣ z^2 := by rw [sq]; exact mul_dvd_mul pz pz
    have d₃ : p*p∣2*(6*t^2) := (Nat.dvd_add_iff_right d₁).mpr
      (by rw [←mul_assoc,←yz];exact d₂)
    have dt : p*p∣6*t^2 := by
      by_cases he : p=2
      · subst p
        have he := congrArg (fun i:ℕ ↦ (i:ZMod 4)) e
        have hj := (ZMod.natCast_eq_zero_iff (y^2) 4).mpr (by exact d₁)
        push_cast at he hj
        rw [hj,zero_add] at he
        have aux : ∀ x t:ZMod 4, 1753*x^2=6*t^2 → 6*t^2=0 := by decide +kernel
        have hh := aux _ _ he
        apply (ZMod.natCast_eq_zero_iff _ 4).mp
        push_cast;exact hh
      have cc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
        (fun hd ↦ he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
      exact (cc.mul_left cc).dvd_of_dvd_mul_left d₃
    have pt := cancel_power (by decide +kernel : Squarefree 6) hp dt
    have pu := cancel_power (by decide +kernel : Squarefree 1753) hp
      (show p*p ∣ 1753*u^2 by rw [e];exact dvd_add d₁ dt)
    exact pr₀ p hp ⟨pu,py,pz,pt⟩
  exact halves (Or.inr rfl) e f pr
def eps : K := g 878436123717399202807 42988059503014651114
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project
    (sol : Sol (1753*6) 1 1753) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧ N x%2=0 ∧ N y%2=1 ∧
    (N x=2*d^2 ∧ N y=3*e^2 ∨ N x=6*d^2 ∧ N y=e^2) := by
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=1753) (b:=1) (c:=1) (r:=6)
    sol (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halvesSix h f pr
  obtain ⟨c,hc⟩ : 2∣b := (Nat.prime_two.dvd_mul.mp
      (show 2∣a*b by rw [ab];omega)).resolve_left (by omega)
  have hd : a*c=3*v^2 := by rw [hc] at ab;nlinarith
  have cp' : a.Coprime (2*c) := by rw [←hc];exact cp.of_dvd_right (dvd_mul_left _ _)
  obtain ⟨d,e,hde⟩ := halves_split (by decide : Nat.Prime 3) cp' hd
  have hb : b%2=0 := by omega
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,e,d,x,w,hj,px,pw,hw,ht,by rw [hX];omega,by rw [hY];omega,?_⟩
  · rw [hX,hY]
    rcases hde with ⟨ha,he⟩|⟨ha,he⟩
    · right;rw [hc,ha,he];push_cast;constructor <;> ring
    · left;rw [hc,ha,he];push_cast;constructor <;> ring
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open QuadraticAlgebra Extra OMA.S_oeis_a062693
open Higher (V dot)
def admiss (a:V K) (s t:K) := dot a ⟨s,star s,t⟩ ⟨s,star s,t⟩=0
def Exit (a c:V K) := ∀ s t:K, prim s → prim t → prim (s^2) → N t%2=1 →
    admiss a s t → admiss c t s → False
def fst (A B embed:K) : V K := ⟨A,embed*star A,-B⟩
def snd (A B embed:K) : V K := ⟨B,-embed*star B,-(2*A)⟩
def Rows (A B:K) := Exit (fst A B eps) (snd A B eps) ∧ Exit (fst A B (-eps)) (snd A B (-eps))
def Alt (A B:K) := A=B ∨ A=star B
lemma peel {p:ℕ} [Fact p.Prime] {r:ZMod p} (hr : r^2=r+↑(438:ℤ)) (hne : r≠1-r)
    {π x:K} {m:ℤ} (hπ : N π=p) (hx : prim x) (hn : N x=p*m) :
    ∃ δ y:K, Alt δ π ∧ x=δ*y ∧ prim y ∧ N y=m := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ (show (N x:ZMod p)=0 by rw [hn];simp)
  have hd : N δ=p := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hπ)
  have hp : p.Prime := Fact.out
  rw [hy] at hx hn
  rw [N,map_mul] at hn
  change N δ*N y=_ at hn
  rw [hd] at hn
  exact ⟨δ,y,hδ,hy,prim_mul hx,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0) hn⟩
lemma aligned {A B a b:K} {C D:ℤ} (ht : 0<tr A) (ht' : 0<tr B)
    (hn : 0 ≤ N A) (hn' : 0 ≤ N B) (ha : prim a) (hb : prim b)
    (hs : 0 < tr (A*a)*tr (B*b))
    (hx : N a=C^2) (hy : N b=D^2) :
    ∃ (j : ℤ) (s u : K), (j=1 ∨ j= -1) ∧ a=(j:K)*s^2 ∧ b=(j:K)*u^2 ∧
      prim s ∧ prim u ∧ prim (s^2) := by
  obtain ⟨j,hj,s,hf⟩ := sq_unit disc ha hx
  obtain ⟨k,hk,u,he⟩ := sq_unit disc hb hy
  have eq : j=k := by
    rw [hf,he] at hs
    have non := mul_nonneg (trmul (by decide) ht hn s) (trmul (by decide) ht' hn' u)
    have neg (x:K) : tr (-x)= -tr x := by simp [tr];ring
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
    all_goals simp [neg] at hs;linarith
  rw [←eq] at he
  rw [hf] at ha
  rw [he,sq] at hb
  have ha' := prim_mul ha
  have hs' : prim s := by rw [sq] at ha';exact prim_mul ha'
  exact ⟨j,s,u,hj,hf,he,hs',prim_mul (prim_mul hb),ha'⟩
def Positive (A B:K) := 0<tr A ∧ 0<tr B ∧ 0 ≤ N A ∧ 0 ≤ N B
instance (A B:K) : Decidable (Positive A B) := by unfold Positive;infer_instance
lemma rule {A B x y:K} {j c d:ℤ} (h : Rows A B) (hp : Positive A B)
    (hx : prim x) (hy : prim y) (nx : N x=c^2) (ny : N y=d^2)
    (oy : N (B*y)%2=1) (ht : 0<tr (A*x)*tr (B*y))
    (hj : j=1 ∨ j= -1) (he : B*y=A*x+(j:K)*eps*star (A*x)) : False := by
  obtain ⟨k,s,u,hk,hu,hv,hs,ht',hsq⟩ := aligned hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hx hy ht nx ny
  have hh : 2*(A*x)=B*y+(-(j:K)*eps)*star (B*y) := by
    rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -(A*x)*unitId
  have odd : N u%2=1 := by
    have hmul : N (B*y)=N B*N u ^2 := by rw [hv];rcases hk with rfl|rfl <;> simp [N]
    rw [hmul,sq,Int.mul_emod,Int.mul_emod (N u)] at oy
    rcases Int.emod_two_eq_zero_or_one (N u) with h'|h'
    · simp [h'] at oy
    exact h'
  have H : Exit (fst A B ((j:K)*eps)) (snd A B ((j:K)*eps)) := by
    rcases hj with rfl|rfl
    · simpa using h.1
    · simpa using h.2
  apply H s u hs ht' hsq odd
  · rw [hu,hv] at he
    simp only [admiss,fst,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at he
    · linear_combination -he
    · linear_combination he
  · rw [hu,hv] at hh
    simp only [admiss,snd,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at hh
    · linear_combination -hh
    · linear_combination hh
def Good (A B:K) := (Rows A B ∧ Positive A B) ∧ (Rows (A*B) 1 ∧ Positive (A*B) 1)
lemma rank {P Q:K} (hp : N P=2) (hq : N Q=3)
    {r:ZMod 3} (hr : r^2=r+↑(438:ℤ)) (hne : r≠1-r)
    (h : ∀ A B:K, Alt A P → Alt B Q → Good A B)
    (hlen : ((filtered (1753*6) [2,3,1753] true).erase (1,1753)).length < 8) :
    Module.finrank ℤ (curve (1753*6)).Point < 3 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=1753*6) (by decide +kernel) (ps:=[2,3,1753])
    (by decide +kernel) (by decide +kernel) true 1 1753 (by decide +kernel) ?_) hlen
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht,_,oy,hf⟩ := project sol
  have hp' : N P=(↑(2:ℕ):ℤ) := hp
  have hq' : N Q=(↑(3:ℕ):ℤ) := hq
  rcases hf with ⟨fx,fy⟩|⟨fx,fy⟩
  · obtain ⟨a,u,ha,hu,cu,nu⟩ := peel (r:=(0:ZMod 2)) (by decide +kernel)
      (by decide +kernel) hp' hx (m:=d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hr hne hq' hy (m:=e^2) fy
    rw [hu,hv] at he ht
    rw [hv] at oy
    exact rule (h a b ha hb).1.1 (h a b ha hb).1.2 cu cv nu nv oy ht hj he
  · rw [show (6:ℤ)=2*3 by decide,mul_assoc] at fx
    obtain ⟨a,u,ha,hu,cu,nu⟩ := peel (r:=(0:ZMod 2)) (by decide +kernel)
      (by decide +kernel) hp' hx (m:=3*d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hr hne hq' cu (m:=d^2) nu
    rw [hu,hv,←mul_assoc] at he ht
    exact rule (h a b ha hb).2.1 (h a b ha hb).2.2 cv hy nv fy (by simpa)
      (by simpa using ht) hj (by simpa using he)
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open Higher (V dot)
abbrev Z := ZMod 1753
abbrev M := ZMod 9
def vr (x:M) : Z := if x=0 then 0 else if x.val%3=0 then -1 else 1
lemma modTwo {n:ℤ} (h : (n:M)≠0) : vr n=(-1:Z)^n.natAbs.factorization 3 := by
  have hz : n.natAbs≠0 := by intro hn;rw [Int.natAbs_eq_zero] at hn;simp [hn] at h
  have hr : ¬3^2 ∣ n.natAbs := fun hd ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr hd))
  have ht : n.natAbs.factorization 3 < 2 := Nat.lt_of_not_ge
    (mt ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hz).mpr hr)
  have h₁ : 1 ≤ n.natAbs.factorization 3 ↔ ((3:ℤ) ∣ n) := by
    rw [←(by decide : Nat.Prime 3).dvd_iff_one_le_factorization hz, ←Int.natCast_dvd];norm_cast
  have hv : (((n:M).val:ℕ):ℤ)=n%9 := ZMod.val_intCast _
  rw [vr,if_neg h]
  generalize he : n.natAbs.factorization 3=k at *
  interval_cases k <;> split_ifs <;> first | omega | decide +kernel
def oneSide {R:Type} [CommRing R] (a b:V K) (r x y z:R) :=
   dot (embed r a) (embed r b) ⟨x,y,z⟩
def obs (a b:V K) (x y z u:M) : Z := vr
  (oneSide a b 3 x y z * oneSide a b 7 y x u)
def pin (a b:V K) (s t:K) := dot a b ⟨s,star s,t⟩
lemma redpin {R:Type} [CommRing R] {r:R} (hr : r^2=r+↑(438:ℤ))
    (a b:V K) (s t:K) :
    ev r (pin a b s t)=oneSide a b r (ev r s) (ev (1-r) s) (ev r t) := by
  unfold pin oneSide;rw [evDot hr];simp only [embed,evStar]
lemma readM (a b:V K) (s t:K) :
    obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t)=vr (N (pin a b s t)) := by
  have h₁ : (3:M)^2=3+↑(438:ℤ) := by decide +kernel
  have h₂ : (7:M)^2=7+↑(438:ℤ) := by decide +kernel
  unfold obs
  rw [evNorm h₁,redpin h₁,show (1:M)-3=7 by decide +kernel,redpin h₂,
    show (1:M)-7=3 by decide +kernel]
lemma readZ (a b:V K) (s t:K) :
    (N (pin a b s t):Z)= (oneSide a b (877:Z) (ev 877 s) (ev 877 s) (ev 877 t))^2 := by
  have hr : (877:Z)^2=877+↑(438:ℤ) := by decide +kernel
  rw [evNorm hr,show (1:Z)-877=877 by decide +kernel,redpin hr,
    show (1:Z)-877=877 by decide +kernel,sq]
lemma pinTest {a b:V K} (h : Valid a b) {s t:K} (hp : prim s) (he : admiss a s t)
    (ho : obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t)≠0)
    (hz : oneSide a b (877:Z) (ev 877 s) (ev 877 s) (ev 877 t)≠0) :
    obs a b (ev 3 s) (ev 7 s) (ev 3 t) (ev 7 t) =
      (oneSide a b (877:Z) (ev 877 s) (ev 877 s) (ev 877 t))^876 := by
  rw [readM] at ho ⊢
  have hm : (N (pin a b s t):M)≠0 := by
    intro h₀;apply ho;rw [h₀];decide +kernel
  have h₀ : (N (pin a b s t):Z)≠0 := by rw [readZ];exact pow_ne_zero _ hz
  unfold pin at hm h₀ ⊢;rw [modTwo hm,←tangent h he hp rfl h₀]
  rw [show (N (dot a b ⟨s,star s,t⟩):Z)=_ from readZ a b s t,←pow_mul]
def on (a:V K) {R:Type} [CommRing R] (r x y z:R) : Prop :=
  dot (embed r a) ⟨x,y,z⟩ ⟨x,y,z⟩=0
instance {R:Type} [CommRing R] [DecidableEq R] (a:V K) (r x y z:R) : Decidable (on a r x y z) := by
  unfold on;infer_instance
lemma onEv {R:Type} [CommRing R] {a:V K} {s t:K} (he : admiss a s t) {r:R} (hr : r^2=r+↑(438:ℤ)) :
    on a r (ev r s) (ev (1-r) s) (ev r t) := by
  have h := congrArg (ev r) he
  rw [evDot hr] at h
  unfold on;simpa only [embed,evStar,show ev r (0:K)=0 by simp [ev]] using h
lemma pNon {s:K} (hs : prim (s^2)) : ev (877:Z) s ≠ 0 := by
  intro hx
  apply hs.ne_zero (p:=1753)
  rw [sq]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  unfold ev at hx
  push_cast at hx ⊢
  have hh : (s.re:Z) = -s.im*877 := by linear_combination hx
  rw [hh]
  constructor
  · convert (mul_zero ((s.im:Z)^2)).trans (Eq.refl 0) using 1
    calc
      _ = (s.im:Z)^2*(877^2+438) := by ring
      _ = _ := by rw [show (877:Z)^2+438=0 by decide +kernel]
  · calc
      _ = (s.im:Z)^2*(-2*877+1) := by ring
      _ = 0 := by rw [show -2*(877:Z)+1=0 by decide +kernel,mul_zero]
abbrev J := ZMod 16
lemma normM (s:K) : ((ev 3 s:J)*ev 14 s).val%2=(N s%2).toNat := by
  have h₁ : (3:J)^2=3+↑(438:ℤ) := by decide +kernel
  rw [←show (1:J)-3=14 by decide +kernel,←evNorm h₁]
  have h : ((((N s:J).val):ℕ):ℤ)=N s%16 := ZMod.val_intCast _
  omega
lemma dyadRead {a:V K} {s t:K} (he : admiss a s t) :
    on a 3 (ev 3 s:J) (ev 14 s) (ev 3 t) ∧ on a 14 (ev 14 s:J) (ev 3 s) (ev 14 t) := by
  exact ⟨by simpa only [show (1:J)-3=14 by decide +kernel] using onEv he (by decide +kernel : (3:J)^2=3+↑(438:ℤ)),
    by simpa only [show (1:J)-14=3 by decide +kernel] using onEv he (by decide +kernel : (14:J)^2=14+↑(438:ℤ))⟩
def Shut (a:V K) := ∀ x y z:J, on a 3 x y z → ∀ u:J, on a 14 y x u → (z*u).val%2≠1
instance (a:V K) : Decidable (Shut a) := by unfold Shut;infer_instance
lemma shut {a c:V K} (h : Shut a) : Exit a c := by
  intro s t _ _ _ hn he _
  obtain ⟨h₁,h₂⟩ := dyadRead he
  exact h _ _ _ h₁ _ h₂ (by rw [normM,hn];rfl)
structure Row where
  p : V K
  q : V K
  v : Z
def OK (a c:V K) (z:Z) (d:Row) := Valid a d.p ∧ Valid c d.q ∧ d.v≠0 ∧ ∀ x∈[z,-z],
    (oneSide a d.p (877:Z) 1 1 x)^876 * (oneSide c d.q (877:Z) x x 1)^876=d.v
def Clash (a c:V K) (rows:List Row) (x y z u:M) : Prop :=
  ∃ d ∈ rows, obs a d.p x y z u≠0 ∧ obs c d.q z u x y≠0 ∧
     obs a d.p x y z u*obs c d.q z u x y≠d.v
def Pro (x y:M) : Prop := ¬(x.val%3=0 ∧ y.val%3=0)
instance (a c:V K) (v:Z) (d:Row) : Decidable (OK a c v d) := by unfold OK;infer_instance
instance (a c:V K) (rows:List Row) (x y z u:M) : Decidable (Clash a c rows x y z u) := by
  unfold Clash;infer_instance
instance (x y:M) : Decidable (Pro x y) := by unfold Pro;infer_instance
def Grid (a c:V K) (v:Z) (rows:List Row) : Prop :=
  (embed (877:Z) a).z≠0 ∧ on a 877 1 1 v ∧ (∀ d∈rows, OK a c v d) ∧
  ∀ x y:M, Pro x y → ∀ z:M, on a 3 x y z → ∀ u:M, on a 7 y x u →
      Pro z u → Clash a c rows x y z u
instance (a c:V K) (v:Z) (rows:List Row) : Decidable (Grid a c v rows) := by
  unfold Grid;infer_instance
lemma pro (s:K) (h : prim s) : Pro (ev 3 s) (ev 7 s) := by
  rintro ⟨h₁,h₂⟩
  have h (a:ℤ) : ((a:M).val:ℤ)=a%9 := ZMod.val_intCast _
  rw [show ev (3:M) s=((s.re+3*s.im:ℤ):M) by simp [ev];ring] at h₁
  rw [show ev (7:M) s=((s.re+7*s.im:ℤ):M) by simp [ev];ring] at h₂
  have e := h (s.re+3*s.im)
  have f := h (s.re+7*s.im)
  apply ‹prim s›.ne_zero (p:=3)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by omega)⟩
lemma anchorZ {a c:V K} {d:Row} {v x y:Z} (hd : OK a c v d)
    (h₀ : (embed (877:Z) a).z ≠ 0) (hv : on a 877 1 1 v)
    (hx:x≠0) (he : on a 877 x x y) :
    (oneSide a d.p 877 x x y)^876*(oneSide c d.q 877 y y x)^876=d.v := by
  let z := y/x
  have hz : y=z*x := (div_mul_cancel₀ y hx).symm
  have h : on a (877:Z) 1 1 z := by
    unfold on dot at he ⊢
    rw [hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  have hh : z^2=v^2 := by
    unfold on dot at h hv
    apply mul_left_cancel₀ h₀
    linear_combination h-hv
  have hm := hd.2.2.2 z (by simpa using eq_or_eq_neg_of_sq_eq_sq _ _ hh)
  rw [hz,show oneSide a d.p 877 x x (z*x)=x*oneSide a d.p 877 1 1 z by unfold oneSide dot;ring,
    show oneSide c d.q 877 (z*x) (z*x) x=x*oneSide c d.q 877 z z 1 by unfold oneSide dot;ring,
    mul_pow,mul_pow,mul_mul_mul_comm,hm,←pow_add]
  rw [show 876+876=1753-1 by decide,ZMod.pow_card_sub_one_eq_one hx,one_mul]
lemma conflict {a c:V K} (v:Z) (rows:List Row) (h : Grid a c v rows) : Exit a c := by
  intro s t hs ht hp _ he hf
  obtain ⟨h₀,hv,hV,h⟩ := h
  have h₃ := onEv he (by decide +kernel : (3:M)^2=3+↑(438:ℤ))
  have h₄ := onEv he (by decide +kernel : (7:M)^2=7+↑(438:ℤ))
  rw [show (1:M)-3=7 by decide +kernel] at h₃
  rw [show (1:M)-7=3 by decide +kernel] at h₄
  obtain ⟨d,hd,hl,hm,hh⟩ := h _ _ (pro s hs) _ h₃ _ h₄ (pro t ht)
  have dd := hV d hd
  have he' := onEv he (by decide +kernel : (877:Z)^2=877+↑(438:ℤ))
  rw [show (1:Z)-877=877 by decide +kernel] at he'
  have H := anchorZ dd h₀ hv (pNon hp) he'
  have ht₁ : oneSide a d.p 877 (ev 877 s:Z) (ev 877 s) (ev 877 t)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 876≠0),zero_mul]
  have ht₂ : oneSide c d.q 877 (ev 877 t:Z) (ev 877 t) (ev 877 s)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 876≠0),mul_zero]
  apply hh
  rw [pinTest dd.1 hs he hl ht₁,pinTest dd.2.1 ht hf hm ht₂,H]
end A062693Local.Next
namespace A062693Local.Next
open A062693Local.Gauss
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem rank10518 : Module.finrank ℤ (curve 10518).Point < 3 := by
  refine rank (P:=g 14625803552041 715743463183) (Q:=g 2493 122) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  rintro a b (rfl|rfl) (rfl|rfl)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact conflict 373
          [⟨⟨g (-2671008649) 124613051,g 493 (-23),g (-11) 1⟩,⟨g 0 1,g 9010306644 (-420366217),g 1181766312 (-55134043)⟩,1⟩,
           ⟨⟨g (-2671008649) 124613051,g 493 (-23),g 11 (-1)⟩,⟨g 0 1,g 9010306644 (-420366217),g (-1181766312) 55134043⟩,1⟩,
           ⟨⟨g (-2671008649) 124613051,g (-493) 23,g (-11) 1⟩,⟨g 0 1,g (-9010306644) 420366217,g 1181766312 (-55134043)⟩,1⟩,
           ⟨⟨g (-2671008649) 124613051,g (-493) 23,g 11 (-1)⟩,⟨g 0 1,g (-9010306644) 420366217,g (-1181766312) 55134043⟩,1⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict 94
          [⟨⟨g (-2518223) 117485,g (-10460) 488,g 143 7⟩,⟨g 2350 115,g (-2640388817922) 123184515539,g (-510868) 23834⟩,1⟩,
           ⟨⟨g (-2518223) 117485,g (-10460) 488,g (-143) (-7)⟩,⟨g 2350 115,g (-2640388817922) 123184515539,g 510868 (-23834)⟩,1⟩,
           ⟨⟨g (-2518223) 117485,g 10460 (-488),g 143 7⟩,⟨g 2350 115,g 2640388817922 (-123184515539),g (-510868) 23834⟩,1⟩,
           ⟨⟨g (-2518223) 117485,g 10460 (-488),g (-143) (-7)⟩,⟨g 2350 115,g 2640388817922 (-123184515539),g 510868 (-23834)⟩,1⟩] (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact conflict 330
          [⟨⟨g 2400738 117485,g 2164661603363589396 (-100989971289938992),g (-150) 7⟩,⟨g 4 0,g 614952050 (-28689930),g (-305865301) (-14968141)⟩,(-1)⟩,
           ⟨⟨g 2400738 117485,g (-2164661603363589396) 100989971289938992,g (-150) 7⟩,⟨g 4 0,g 614952050 (-28689930),g (-305865301) (-14968141)⟩,1⟩,
           ⟨⟨g 2400738 117485,g (-2164661603363589396) 100989971289938992,g (-150) 7⟩,⟨g 4 0,g 614952050 (-28689930),g 305865301 14968141⟩,1⟩,
           ⟨⟨g 2400738 117485,g 2164661603363589396 (-100989971289938992),g (-150) 7⟩,⟨g 4 0,g (-614952050) 28689930,g (-305865301) (-14968141)⟩,1⟩,
           ⟨⟨g 2400738 117485,g 2164661603363589396 (-100989971289938992),g (-150) 7⟩,⟨g 4 0,g (-614952050) 28689930,g 305865301 14968141⟩,1⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict 85
          [⟨⟨g (-2546395598) (-124613051),g 7654680224916020434 (-357120916704359019),g 10 1⟩,⟨g 7 0,g 50209064903 (-2342450208),g 1185258481 58003036⟩,1⟩,
           ⟨⟨g (-2546395598) (-124613051),g 7654680224916020434 (-357120916704359019),g (-10) (-1)⟩,⟨g 7 0,g (-50209064903) 2342450208,g 1185258481 58003036⟩,(-1)⟩,
           ⟨⟨g (-2546395598) (-124613051),g 7654680224916020434 (-357120916704359019),g 10 1⟩,⟨g 7 0,g (-50209064903) 2342450208,g (-1185258481) (-58003036)⟩,(-1)⟩,
           ⟨⟨g (-2546395598) (-124613051),g 7654680224916020434 (-357120916704359019),g (-10) (-1)⟩,⟨g 7 0,g 50209064903 (-2342450208),g (-1185258481) (-58003036)⟩,1⟩] (by decide +kernel)
end A062693Local.Next

namespace A062693Local.Twin
open OMA.S_oeis_a062693
def openTwo : List ℕ := [15558,18343]
theorem reduction2 (remaining : ∀ n ∈ openTwo, Module.finrank ℤ (curve n).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Huge.reduction4
  intro n hn
  have H : ∀ n ∈ Huge.openFour, n ∈ openTwo ∨ n=6198 ∨ n=10518 := by decide +kernel
  rcases H n hn with h|rfl|rfl
  · exact remaining n h
  · exact First.rank6198.ne
  · exact Next.rank10518.ne
end A062693Local.Twin

/- Discriminant 17. -/
namespace A062693Local.Last
open A062693Local.Gauss
open Higher (V dot partner det gram many normalize)
open QuadraticAlgebra
abbrev K := QK 4
abbrev g := @A062693Local.Gauss.g 4
lemma disc : Prime (4*(4:ℤ)+1) := by norm_num
open Extra Extra.Multi
variable {q:ℕ} [Fact q.Prime]
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open Higher (V dot partner det gram normalize)
open QuadraticAlgebra
scoped instance p17 : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
lemma inertVal {p:ℕ} (hp : p.Prime) (h₂ : p≠2) (hi : ¬IsSquare (p:ZMod 17))
    (z:K) (hz : N z≠0) : 2∣(N z).natAbs.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h₀ : z.im=0
  · have hzn : N z=z.re^2 := by simp [normEq,h₀]
    rw [hzn,Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize z.re z.im h₀
  let w := g u v
  have hw : prim w := h
  have hn : ¬p∣(N w).natAbs := by
    intro hn
    obtain ⟨r,hr,_⟩ := extractRoot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hn)) hw.ne_zero
    apply hi
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 17%4=1) h₂]
    refine ⟨2*r-1,?_⟩
    push_cast
    linear_combination -4*hr
  have hzn : N z=d^2*N w := by
    simp only [normEq,w,gre,gim,he,hf];ring
  rw [hzn,Int.natAbs_mul,Int.natAbs_pow]
  rw [hzn] at hz
  rw [Nat.factorization_mul (by simp [hd]) (by simpa using right_ne_zero_of_mul hz),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _
def Rest (p:ℕ) := p≠2 ∧ p≠17 ∧ p≠13 ∧ p≠83
lemma val {p:ℕ} (hp : p.Prime) (hb : Rest p) {m:ℤ} (hm : m≠0)
    (h : ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    ((p:ZMod 17)^m.natAbs.factorization p)^4=1 := by
  obtain ⟨d,z,hg,h0⟩ := h
  have hd : ¬p∣(N d).natAbs := fun h ↦ h0
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hd' : N d≠0 := by intro h;simp [h] at h0
  have hz : N z≠0 := by
    intro h;apply mul_ne_zero hm hd';rw [hg,h];simp
  have hv := congrArg (fun n:ℤ ↦ n.natAbs.factorization p) hg
  change (m*N d).natAbs.factorization p=(N z^2).natAbs.factorization p at hv
  rw [Int.natAbs_mul,Int.natAbs_pow,Nat.factorization_mul (by simpa using hm) (by simpa using hd'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul] at hv
  have hp' : (p:ZMod 17)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,(Nat.prime_dvd_prime_iff_eq (by decide +kernel) hp)]
    exact Ne.symm hb.2.1
  rw [hv,←pow_mul]
  by_cases hq : IsSquare (p:ZMod 17)
  · have h₁ : (p:ZMod 17)^8=1 := (ZMod.euler_criterion 17 hp').mp hq
    rw [show 2*(N z).natAbs.factorization p*4=8*(N z).natAbs.factorization p by ring,
        pow_mul,h₁,one_pow]
  obtain ⟨k,hk⟩ := inertVal hp hb.1 hq z hz
  rw [hk,show 2*(2*k)*4=(17-1)*k by ring,pow_mul,ZMod.pow_card_sub_one_eq_one hp',one_pow]
lemma fourth {m:ℤ} (hm : (m:ZMod 17)≠0)
    (hx : (m:ZMod 83)≠0)
    (h : ∀ p:ℕ, p.Prime → Rest p → ∃ d z:K, m*N d=N z^2 ∧ (N d:ZMod p)≠0) :
    (m:ZMod 17)^4=(-1:ZMod 17)^m.natAbs.factorization 2 := by
  have h₀ : m≠0 := by intro he;simp [he] at hm
  have hn : m.natAbs≠0 := by simpa using h₀
  have eq (p:ℕ) (hp : p∈m.natAbs.primeFactors) :
      ((p:ZMod 17)^m.natAbs.factorization p)^4 =
        if p=2 then (-1:ZMod 17)^m.natAbs.factorization 2 else 1 := by
    obtain ⟨hp',hp,_⟩ := Nat.mem_primeFactors.mp hp
    split
    · subst p
      rw [pow_right_comm]
      congr 1
    rename_i h2
    have h17 : p≠17 := by
      rintro rfl
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    by_cases h13 : p=13
    · subst p; rw [pow_right_comm,show ((13:ℕ):ZMod 17)^4=1 by decide +kernel,one_pow]
    have h83 : p≠83 := by
      rintro rfl
      exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hp))
    have hb : Rest p := ⟨h2,h17,h13,h83⟩
    exact val hp' hb h₀ (h p hp' hb)
  have H := Finset.prod_congr (s₁:=m.natAbs.primeFactors) rfl eq
  rw [Finset.prod_ite_eq',Finset.prod_pow] at H
  have he : (m.natAbs:ZMod 17)= ∏ p ∈ m.natAbs.primeFactors,(p:ZMod 17)^m.natAbs.factorization p := by
    have t := Nat.prod_primeFactors_pow_factorization hn
    simpa only [Nat.cast_prod,Nat.cast_pow] using congrArg (fun n:ℕ ↦ (n:ZMod 17)) t
  rw [←he] at H
  have hab : (m.natAbs:ZMod 17)^4=(m:ZMod 17)^4 := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Int.cast_neg];ring
  rw [hab] at H
  by_cases ht : 2∈m.natAbs.primeFactors
  · rwa [if_pos ht] at H
  rw [if_neg ht] at H
  have hh : ¬2∣m.natAbs := fun hd ↦ ht (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero];exact H
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open Higher (V dot partner det gram)
open QuadraticAlgebra
def Valid (a b : V K) : Prop :=
  dot a b b=0 ∧ (N a.x).natAbs ∣ (4*13*83:ℕ) ∧
    (N a.y).natAbs ∣ (4*13*83:ℕ) ∧ (N a.z).natAbs ∣ (4*13*83:ℕ) ∧
    Nat.gcd (N b.x).natAbs (Nat.gcd (N b.y).natAbs (N b.z).natAbs)∣16
instance (a b : V K) : Decidable (Valid a b) := by unfold Valid;infer_instance
lemma clean {p:ℕ} (hp : p.Prime) (hb : Rest p) {a:ℤ} (h : a.natAbs∣4*13*83) :
    (a:ZMod p)≠0 := by
  intro h0
  have hd := (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)).trans h
  obtain ⟨h₂,_,h₃,h₅⟩ := hb
  rcases hp.dvd_mul.mp hd with hd|hd
  · rcases hp.dvd_mul.mp hd with hd|hd
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=2) (by exact hd : p ∣ (2:ℕ)^2)))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
  exact h₅ ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hd)
lemma tangent {a b c:V K} (h : Valid a b) (hc : dot a c c=0)
    (hX : prim c.x) (hC : c.y=star c.x) (h₀ : (N (dot a b c):ZMod 17)≠0)
    (hx : (N (dot a b c):ZMod 83)≠0) :
    (N (dot a b c):ZMod 17)^4=(-1:ZMod 17)^(N (dot a b c)).natAbs.factorization 2 := by
  obtain ⟨hb,h₁,h₂,h₃,hw⟩ := h
  apply fourth h₀ hx
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hL : (N (dot a b c):ZMod p)=0
  · have ht : (2:ZMod p)≠0 := by simpa using clean hp hn (a:=2) (by decide +kernel)
    have hs : (17:ZMod p)≠0 := by
      have h : ¬p∣17 := fun hh ↦ hn.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by decide +kernel)).mp hh)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 17 p).mp h
    have hk := And.intro (clean hp hn h₁) (And.intro (clean hp hn h₂) (clean hp hn h₃))
    have hr : (N b.x:ZMod p)≠0 ∨ (N b.y:ZMod p)≠0 ∨ (N b.z:ZMod p)≠0 := by
      by_contra! he
      have lift (x:K) (h : (N x:ZMod p)=0) := Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      have hh : p∣16 := (Nat.dvd_gcd (lift _ he.1)
        (Nat.dvd_gcd (lift _ he.2.1) (lift _ he.2.2))).trans hw
      exact hn.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (n:=4) (by exact hh : p ∣ (2:ℕ)^4)))
    have hv : ∃ h:V K, (N (partner a b c h):ZMod p)≠0 := by
      by_cases h : ∃ r:ZMod p, r^2=r+↑(4:ℤ)
      · obtain ⟨r,hr'⟩ := h
        exact splitPartner hb hc hr hX hC ht (by norm_num;exact hs) hk hr'
      · exact inertPartner hL hb hr hX hC ht hk h
    obtain ⟨v,hv⟩ := hv
    refine ⟨partner a b c v,a.x*a.y*a.z*det b c v,?_,hv⟩
    rw [N,N,←map_mul,gram a b c v hb hc,map_pow]
  exact ⟨dot a b c,dot a b c,(sq _).symm,hL⟩
abbrev Z := ZMod 17
abbrev M := ZMod 16
def vr (x:M) : Z :=
  if x.val%2=1 then 1 else if x.val%4=2 then -1 else if x.val%8=4 then 1
  else if x.val=8 then -1 else 0
lemma modTwo {n:ℤ} (h : (n:M)≠0) : vr n=(-1:Z)^n.natAbs.factorization 2 := by
  have hz : n.natAbs≠0 := by
    intro hn;rw [Int.natAbs_eq_zero] at hn;simp [hn] at h
  have hr : ¬2^4 ∣ n.natAbs := fun hd ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (Int.natCast_dvd.mpr hd))
  have ht : n.natAbs.factorization 2 < 4 := Nat.lt_of_not_ge
    (mt (Nat.prime_two.pow_dvd_iff_le_factorization hz).mpr hr)
  have help (k:ℕ) : k ≤ n.natAbs.factorization 2 ↔ ((2:ℤ)^k ∣ n) := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization hz, ←Int.natCast_dvd]
    norm_cast
  have hv : (((n:M).val:ℕ):ℤ)=n%16 := by exact ZMod.val_intCast n
  have h₁ := help 1
  have h₂ := help 2
  have h₃ := help 3
  norm_num at h₁ h₂ h₃
  unfold vr
  generalize he : n.natAbs.factorization 2=k at *
  interval_cases k <;> split_ifs <;> first | omega | decide +kernel | norm_num
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open QuadraticAlgebra Extra
open Higher (cancel_power halves_split)
def eps : K := g 3 2
lemma eN : N eps= -1 := by decide +kernel
lemma unitId : (-star eps)*eps=1 := by decide +kernel
lemma project
    (sol : Sol (17*1079) 1 17) :
    ∃ (j d e:ℤ) (x y:K), (j=1 ∨ j= -1) ∧ prim x ∧ prim y ∧ y=x+(j:K)*eps*star x ∧
    0 < tr x*tr y ∧ N x%2=0 ∧ N y%2=1 ∧
    (N x=13*d^2 ∧ N y=83*e^2 ∨ N x=83*d^2 ∧ N y=13*e^2 ∨
     N x=1079*d^2 ∧ N y=e^2 ∨ N x=d^2 ∧ N y=1079*e^2) := by
  obtain ⟨u,y,z,t,h,f,pr⟩ := scale (a:=17) (b:=1) (c:=1) (r:=1079)
    sol (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [one_mul] at h f
  obtain ⟨a,b,v,cp,ho,eq,ab⟩ := halves (Or.inl (by decide +kernel)) h f (yz_coprime (by decide +kernel) (by decide +kernel) h f pr)
  have split : ∃ d e:ℕ, b=13*d^2 ∧ a=83*e^2 ∨ b=83*d^2 ∧ a=13*e^2 ∨
      b=1079*d^2 ∧ a=e^2 ∨ b=d^2 ∧ a=1079*e^2 := by
    have hp : Nat.Prime 13 := by decide
    have hq : Nat.Prime 83 := by decide
    rcases hp.dvd_mul.mp (show 13∣a*b by rw [ab];omega) with ⟨c,hc⟩|⟨c,hc⟩
    · have he : c*b=83*v^2 := by rw [hc] at ab;nlinarith
      obtain ⟨u,w,hu⟩ := halves_split hq (cp.of_dvd_left
        (show c∣a by rw [hc];exact dvd_mul_left _ _)) he
      refine ⟨w,u,?_⟩
      rcases hu with ⟨hu,hw⟩|⟨hu,hw⟩
      · exact Or.inr (Or.inl ⟨hw,by rw [hc,hu]⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hw,by rw [hc,hu];ring⟩))
    · have he : a*c=83*v^2 := by rw [hc] at ab;nlinarith
      obtain ⟨u,w,hu⟩ := halves_split hq (cp.of_dvd_right
        (mul_dvd_mul_left 2 (show c∣b by rw [hc];exact dvd_mul_left _ _))) he
      refine ⟨w,u,?_⟩
      rcases hu with ⟨hu,hw⟩|⟨hu,hw⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [hc,hw];ring,hu⟩))
      · exact Or.inl ⟨by rw [hc,hw],hu⟩
  obtain ⟨d,e,hd⟩ := split
  have hb : b%2=0 := by
    have e := congrArg (fun n:ℕ ↦ (n:ZMod 8)) eq
    push_cast at e
    have test : ∀ a b u:ZMod 8, a.val%2=1 → a^2+4*b^2=17*u^2 → b.val%2=0 := by decide +kernel
    have ht := test _ _ _ (show (a:ZMod 8).val%2=1 by rw [ZMod.val_natCast];omega) e
    rw [ZMod.val_natCast] at ht;omega
  obtain ⟨j,x,w,hj,px,pw,hw,ht,hX,hY⟩ := bridge disc eN unitId (by decide +kernel) cp ho
    (u:=u) (by norm_num;exact_mod_cast eq)
  refine ⟨j,d,e,x,w,hj,px,pw,hw,ht,by rw [hX];omega,by rw [hY];omega,?_⟩
  · rw [hX,hY];exact_mod_cast hd
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open QuadraticAlgebra Extra OMA.S_oeis_a062693
open Higher (V dot)
def admiss (a:V K) (s t:K) := dot a ⟨s,star s,t⟩ ⟨s,star s,t⟩=0
def Exit (a c:V K) := ∀ s t:K, prim s → prim t → prim (s^2) → N t%2=1 →
    admiss a s t → admiss c t s → False
def fst (A B embed:K) : V K := ⟨A,embed*star A,-B⟩
def snd (A B embed:K) : V K := ⟨B,-embed*star B,-(2*A)⟩
def Rows (A B:K) := Exit (fst A B eps) (snd A B eps) ∧ Exit (fst A B (-eps)) (snd A B (-eps))
def Alt (A B:K) := A=B ∨ A=star B
lemma peel {p:ℕ} [Fact p.Prime] {r:ZMod p} (hr : r^2=r+↑(4:ℤ)) (hne : r≠1-r)
    {π x:K} {m:ℤ} (hπ : N π=p) (hx : prim x) (hn : N x=p*m) :
    ∃ δ y:K, Alt δ π ∧ x=δ*y ∧ prim y ∧ N y=m := by
  obtain ⟨δ,y,hδ,hy⟩ := split hr hne hπ (show (N x:ZMod p)=0 by rw [hn];simp)
  have hd : N δ=p := hδ.elim (fun e ↦ e ▸ hπ) (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hπ)
  have hp : p.Prime := Fact.out
  rw [hy] at hx hn
  rw [N,map_mul] at hn
  change N δ*N y=_ at hn
  rw [hd] at hn
  exact ⟨δ,y,hδ,hy,prim_mul hx,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0) hn⟩
lemma ordered {A B a b:K} {C D:ℤ} (ht : 0<tr A) (ht' : 0<tr B)
    (hn : 0 ≤ N A) (hn' : 0 ≤ N B) (ha : prim a) (hb : prim b)
    (hs : 0 < tr (A*a)*tr (B*b))
    (hx : N a=C^2) (hy : N b=D^2) :
    ∃ (j : ℤ) (s u : K), (j=1 ∨ j= -1) ∧ a=(j:K)*s^2 ∧ b=(j:K)*u^2 ∧
      prim s ∧ prim u ∧ prim (s^2) := by
  obtain ⟨j,hj,s,hf⟩ := sq_unit disc ha hx
  obtain ⟨k,hk,u,he⟩ := sq_unit disc hb hy
  have eq : j=k := by
    rw [hf,he] at hs
    have non := mul_nonneg (trmul (by decide) ht hn s) (trmul (by decide) ht' hn' u)
    have neg (x:K) : tr (-x)= -tr x := by simp [tr];ring
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
    all_goals simp [neg] at hs;linarith
  rw [←eq] at he
  rw [hf] at ha
  rw [he,sq] at hb
  have ha' := prim_mul ha
  have hs' : prim s := by rw [sq] at ha';exact prim_mul ha'
  exact ⟨j,s,u,hj,hf,he,hs',prim_mul (prim_mul hb),ha'⟩
def Positive (A B:K) := 0<tr A ∧ 0<tr B ∧ 0 ≤ N A ∧ 0 ≤ N B
instance (A B:K) : Decidable (Positive A B) := by unfold Positive;infer_instance
lemma rule {A B x y:K} {j c d:ℤ} (h : Rows A B) (hp : Positive A B)
    (hx : prim x) (hy : prim y) (nx : N x=c^2) (ny : N y=d^2)
    (oy : N (B*y)%2=1) (ht : 0<tr (A*x)*tr (B*y))
    (hj : j=1 ∨ j= -1) (he : B*y=A*x+(j:K)*eps*star (A*x)) : False := by
  obtain ⟨k,s,u,hk,hu,hv,hs,ht',hsq⟩ := ordered hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hx hy ht nx ny
  have hh : 2*(A*x)=B*y+(-(j:K)*eps)*star (B*y) := by
    rw [he];rcases hj with rfl|rfl <;> simp [star_mul] <;> linear_combination -(A*x)*unitId
  have odd : N u%2=1 := by
    have hmul : N (B*y)=N B*N u ^2 := by rw [hv];rcases hk with rfl|rfl <;> simp [N]
    rw [hmul,sq,Int.mul_emod,Int.mul_emod (N u)] at oy
    rcases Int.emod_two_eq_zero_or_one (N u) with h'|h'
    · simp [h'] at oy
    exact h'
  have H : Exit (fst A B ((j:K)*eps)) (snd A B ((j:K)*eps)) := by
    rcases hj with rfl|rfl
    · simpa using h.1
    · simpa using h.2
  apply H s u hs ht' hsq odd
  · rw [hu,hv] at he
    simp only [admiss,fst,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at he
    · linear_combination -he
    · linear_combination he
  · rw [hu,hv] at hh
    simp only [admiss,snd,dot]
    rcases hk with rfl|rfl <;> simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg,star_neg,
        star_pow,star_mul] at hh
    · linear_combination -hh
    · linear_combination hh
def Ball (A B:K) := Rows A B ∧ Positive A B
def Good (A B:K) := Ball A B ∧ Ball B A ∧ Ball (A*B) 1 ∧ Ball 1 (A*B)
scoped instance p13 : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
scoped instance p83 : Fact (Nat.Prime 83) := ⟨by decide +kernel⟩
lemma rank {P Q:K} (hp : N P=13) (hq : N Q=83)
    {r:ZMod 13} (hr : r^2=r+↑(4:ℤ)) (hne : r≠1-r)
    {s:ZMod 83} (hs : s^2=s+↑(4:ℤ)) (hne' : s≠1-s)
    (h : ∀ A B:K, Alt A P → Alt B Q → Good A B) :
    Module.finrank ℤ (curve 18343).Point < 3 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  refine lt_of_le_of_lt (upperOmit (n:=18343) (by decide +kernel) (ps:=[13,17,83])
    (by decide +kernel) (by decide +kernel) true 1 17 (by decide) ?_) (by decide +kernel)
  intro sol
  obtain ⟨j,d,e,x,y,hj,hx,hy,he,ht,_,oy,hf⟩ := project sol
  have hp' : N P=(↑(13:ℕ):ℤ) := hp
  have hq' : N Q=(↑(83:ℕ):ℤ) := hq
  rcases hf with ⟨fx,fy⟩|⟨fx,fy⟩|⟨fx,fy⟩|⟨fx,fy⟩
  · obtain ⟨a,u,ha,hu,cu,nu⟩ := peel hr hne hp' hx (m:=d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hs hne' hq' hy (m:=e^2) fy
    rw [hu,hv] at he ht
    rw [hv] at oy
    exact rule (h a b ha hb).1.1 (h a b ha hb).1.2 cu cv nu nv oy ht hj he
  · obtain ⟨b,u,hb,hu,cu,nu⟩ := peel hs hne' hq' hx (m:=d^2) fx
    obtain ⟨a,v,ha,hv,cv,nv⟩ := peel hr hne hp' hy (m:=e^2) fy
    rw [hu,hv] at he ht
    rw [hv] at oy
    exact rule (h a b ha hb).2.1.1 (h a b ha hb).2.1.2 cu cv nu nv oy ht hj he
  · rw [show (1079:ℤ)=13*83 by decide,mul_assoc] at fx
    obtain ⟨a,u,ha,hu,cu,nu⟩ := peel hr hne hp' hx (m:=83*d^2) fx
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hs hne' hq' cu (m:=d^2) nu
    rw [hu,hv,←mul_assoc] at he ht
    exact rule (h a b ha hb).2.2.1.1 (h a b ha hb).2.2.1.2 cv hy nv fy (by simpa)
      (by simpa using ht) hj (by simpa using he)
  · rw [show (1079:ℤ)=13*83 by decide,mul_assoc] at fy
    obtain ⟨a,u,ha,hu,cu,nu⟩ := peel hr hne hp' hy (m:=83*e^2) fy
    obtain ⟨b,v,hb,hv,cv,nv⟩ := peel hs hne' hq' cu (m:=e^2) nu
    rw [hu,hv,←mul_assoc] at ht oy
    rw [hu,hv,←mul_assoc a b] at he
    exact rule (h a b ha hb).2.2.2.1 (h a b ha hb).2.2.2.2 hx cv fx nv oy
      (by simpa using ht) hj (by simpa using he)
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open Higher (V dot)
def oneSide {R:Type} [CommRing R] (a b:V K) (r x y z:R) :=
   dot (embed r a) (embed r b) ⟨x,y,z⟩
def obs (a b:V K) (x y z u:M) : Z := vr
  (oneSide a b 5 x y z * oneSide a b 12 y x u)
def pin (a b:V K) (s t:K) := dot a b ⟨s,star s,t⟩
lemma redpin {R:Type} [CommRing R] {r:R} (hr : r^2=r+↑(4:ℤ))
    (a b:V K) (s t:K) :
    ev r (pin a b s t)=oneSide a b r (ev r s) (ev (1-r) s) (ev r t) := by
  unfold pin oneSide;rw [evDot hr];simp only [embed,evStar]
lemma readM (a b:V K) (s t:K) :
    obs a b (ev 5 s) (ev 12 s) (ev 5 t) (ev 12 t)=vr (N (pin a b s t)) := by
  have h₁ : (5:M)^2=5+↑(4:ℤ) := by decide +kernel
  have h₂ : (12:M)^2=12+↑(4:ℤ) := by decide +kernel
  unfold obs
  rw [evNorm h₁,redpin h₁,show (1:M)-5=12 by decide +kernel,redpin h₂,
    show (1:M)-12=5 by decide +kernel]
lemma readZ (a b:V K) (s t:K) :
    (N (pin a b s t):Z)= (oneSide a b (9:Z) (ev 9 s) (ev 9 s) (ev 9 t))^2 := by
  have hr : (9:Z)^2=9+↑(4:ℤ) := by decide +kernel
  rw [evNorm hr,show (1:Z)-9=9 by decide +kernel,redpin hr,
    show (1:Z)-9=9 by decide +kernel,sq]
lemma pinTest {a b:V K} (h : Valid a b) {s t:K} (hp : prim s) (he : admiss a s t)
    (hu : (N (pin a b s t):ZMod 83)≠0)
    (ho : obs a b (ev 5 s) (ev 12 s) (ev 5 t) (ev 12 t)≠0)
    (hz : oneSide a b (9:Z) (ev 9 s) (ev 9 s) (ev 9 t)≠0) :
    obs a b (ev 5 s) (ev 12 s) (ev 5 t) (ev 12 t) =
      (oneSide a b (9:Z) (ev 9 s) (ev 9 s) (ev 9 t))^8 := by
  rw [readM] at ho ⊢
  have hm : (N (pin a b s t):M)≠0 := by
    intro h₀;apply ho;rw [h₀];decide +kernel
  have h₀ : (N (pin a b s t):Z)≠0 := by rw [readZ];exact pow_ne_zero _ hz
  unfold pin at hm h₀ ⊢;rw [modTwo hm,←tangent h he hp rfl h₀ hu]
  rw [show (N (dot a b ⟨s,star s,t⟩):Z)=_ from readZ a b s t,←pow_mul]
def on (a:V K) {R:Type} [CommRing R] (r x y z:R) : Prop :=
  dot (embed r a) ⟨x,y,z⟩ ⟨x,y,z⟩=0
instance {R:Type} [CommRing R] [DecidableEq R] (a:V K) (r x y z:R) : Decidable (on a r x y z) := by
  unfold on;infer_instance
lemma onEv {R:Type} [CommRing R] {a:V K} {s t:K} (he : admiss a s t) {r:R} (hr : r^2=r+↑(4:ℤ)) :
    on a r (ev r s) (ev (1-r) s) (ev r t) := by
  have h := congrArg (ev r) he
  rw [evDot hr] at h
  unfold on;simpa only [embed,evStar,show ev r (0:K)=0 by simp [ev]] using h
lemma pNon {s:K} (hs : prim (s^2)) : ev (9:Z) s ≠ 0 := by
  intro hx
  apply hs.ne_zero (p:=17)
  rw [sq]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  unfold ev at hx
  push_cast at hx ⊢
  have hh : (s.re:Z) = -s.im*9 := by linear_combination hx
  rw [hh]
  constructor
  · convert (mul_zero ((s.im:Z)^2)).trans (Eq.refl 0) using 1
    calc
      _ = (s.im:Z)^2*(9^2+4) := by ring
      _ = _ := by rw [show (9:Z)^2+4=0 by decide +kernel]
  · calc
      _ = (s.im:Z)^2*(-2*9+1) := by ring
      _ = 0 := by rw [show -2*(9:Z)+1=0 by decide +kernel,mul_zero]
lemma normM (s:K) : ((ev 5 s:M)*ev 12 s).val%2=(N s%2).toNat := by
  have h₁ : (5:M)^2=5+↑(4:ℤ) := by decide +kernel
  rw [←show (1:M)-5=12 by decide +kernel,←evNorm h₁]
  have h : ((((N s:M).val):ℕ):ℤ)=N s%16 := ZMod.val_intCast _
  omega
lemma dyadRead {a:V K} {s t:K} (he : admiss a s t) :
    on a 5 (ev 5 s:M) (ev 12 s) (ev 5 t) ∧ on a 12 (ev 12 s:M) (ev 5 s) (ev 12 t) := by
  exact ⟨by simpa only [show (1:M)-5=12 by decide +kernel] using onEv he (by decide +kernel : (5:M)^2=5+↑(4:ℤ)),
    by simpa only [show (1:M)-12=5 by decide +kernel] using onEv he (by decide +kernel : (12:M)^2=12+↑(4:ℤ))⟩
def Shut (a:V K) := ∀ x y z:M, on a 5 x y z → ∀ u:M, on a 12 y x u → (z*u).val%2≠1
instance (a:V K) : Decidable (Shut a) := by unfold Shut;infer_instance
lemma shut {a c:V K} (h : Shut a) : Exit a c := by
  intro s t _ _ _ hn he _
  obtain ⟨h₁,h₂⟩ := dyadRead he
  exact h _ _ _ h₁ _ h₂ (by rw [normM,hn];rfl)
abbrev P := ZMod 13
def Fails (a:V K) (r:P) := r^2=r+↑(4:ℤ) ∧ r≠1-r ∧ ev r a.z=0 ∧
    ∀ x y z:P, on a r x y 0 → on a (1-r) y x z → x=0 ∧ y=0
instance (a:V K) (r:P) : Decidable (Fails a r) := by unfold Fails;infer_instance
lemma fail {a:V K} {s t:K} (r:P) (h : Fails a r) (hp:prim s) (he:admiss a s t) : False := by
  obtain ⟨hr,hn,hz,h⟩ := h
  have h₁ := onEv he hr
  have h₂ := onEv he (evRoot hr)
  rw [sub_sub_cancel] at h₂
  apply hp.eval hn
  apply h _ _ _ _ h₂
  simpa [on,embed,dot,hz] using h₁
lemma failL {a c:V K} (r:P) (h : Fails a r) : Exit a c :=
  fun _ _ hs _ _ _ he _ ↦ fail r h hs he
lemma failR {a c:V K} (r:P) (h : Fails c r) : Exit a c :=
  fun _ _ _ ht _ _ _ hf ↦ fail r h ht hf
abbrev W := ZMod 83
def Mode (a:V K) (r y z:W) := r^2=r+↑(4:ℤ) ∧ r≠1-r ∧ ev r a.y≠0 ∧ ev r a.z=0 ∧ ev (1-r) a.z≠0 ∧
    ev r a.x+ev r a.y*y^2=0 ∧ ev (1-r) a.x*y^2+ev (1-r) a.y+ev (1-r) a.z*z^2=0
instance (a:V K) (r y z:W) : Decidable (Mode a r y z) := by unfold Mode;infer_instance
lemma choose {a:V K} {s t:K} (hp:prim s) (he:admiss a s t)
    {r y z:W} (h : Mode a r y z) :
    ∃ x v w:W, x≠0 ∧ v∈[y,-y] ∧ w∈[z,-z] ∧ ev r s=x ∧ ev (1-r) s=x*v ∧ ev (1-r) t=x*w := by
  obtain ⟨hr,hn,ha,hb,hc,ey,ez⟩ := h
  have h₁ := onEv he hr
  have h₂ := onEv he (evRoot hr)
  simp only [on,embed,dot,sub_sub_cancel,hb,zero_mul,add_zero] at h₁ h₂
  have hv : ev (1-r) s ^ 2 = (ev r s*y)^2 := by
    apply mul_left_cancel₀ ha
    linear_combination h₁-(ev r s)^2*ey
  have hX : ev r s≠0 := by
    intro h
    exact hp.eval hn ⟨h,sq_eq_zero_iff.mp (by simpa [h] using hv)⟩
  have hw : ev (1-r) t ^2=(ev r s*z)^2 := by
    apply mul_left_cancel₀ hc
    linear_combination h₂-(ev r s)^2*ez-ev (1-r) a.x*hv
  have aux {x y z:W} (h:x^2=(y*z)^2) : ∃ w∈[z,-z], x=y*w := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
    · exact ⟨z,by simp,h⟩
    · exact ⟨-z,by simp,by simpa using h⟩
  obtain ⟨v,hv,ev⟩ := aux hv
  obtain ⟨w,hw,ew⟩ := aux hw
  exact ⟨_,v,w,hX,hv,hw,rfl,ev,ew⟩
def Watch (a b c d:V K) (r v w:W) :=
  ev r a.z=0 ∧ ev r c.x=0 ∧ ev (1-r) c.y=0 ∧
  oneSide a b r 1 v 0≠0 ∧ oneSide a b (1-r) v 1 w≠0 ∧
  oneSide c d r 0 w 1≠0 ∧ oneSide c d (1-r) w 0 v≠0
instance (a b c d:V K) (r v w:W) : Decidable (Watch a b c d r v w) := by unfold Watch;infer_instance
lemma watched {a b c d:V K} {s t:K} {r x v w:W} (hr:r^2=r+↑(4:ℤ)) (hs:ev r s=x)
    (hv:ev (1-r) s=x*v) (hw:ev (1-r) t=x*w) (hx:x≠0) (h:Watch a b c d r v w) :
    (N (pin a b s t):W)≠0 ∧ (N (pin c d t s):W)≠0 := by
  obtain ⟨hz,hc,hy,h₁,h₂,h₃,h₄⟩ := h
  rw [evNorm hr,evNorm hr,redpin hr,redpin hr,redpin (evRoot hr),redpin (evRoot hr),
    sub_sub_cancel,hs,hv,hw]
  constructor <;> apply mul_ne_zero
  · convert mul_ne_zero hx h₁ using 1
    simp [oneSide,dot,embed,hz];ring
  · convert mul_ne_zero hx h₂ using 1
    simp [oneSide,dot,embed];ring
  · convert mul_ne_zero hx h₃ using 1
    simp [oneSide,dot,embed,hc];ring
  · convert mul_ne_zero hx h₄ using 1
    simp [oneSide,dot,embed,hy];ring
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open Higher (V dot)
structure Row where
  p : V K
  q : V K
  v : Z
def OK (a c:V K) (z:Z) (d:Row) := Valid a d.p ∧ Valid c d.q ∧ d.v≠0 ∧ ∀ x∈[z,-z],
    (oneSide a d.p (9:Z) 1 1 x)^8 * (oneSide c d.q (9:Z) x x 1)^8=d.v
lemma anchorZ {a c:V K} {d:Row} {v x y:Z} (hd : OK a c v d)
    (h₀ : (embed (9:Z) a).z ≠ 0) (hv : on a 9 1 1 v)
    (hx:x≠0) (he : on a 9 x x y) :
    (oneSide a d.p 9 x x y)^8*(oneSide c d.q 9 y y x)^8=d.v := by
  let z := y/x
  have hz : y=z*x := (div_mul_cancel₀ y hx).symm
  have h : on a (9:Z) 1 1 z := by
    unfold on dot at he ⊢
    rw [hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  have hh : z^2=v^2 := by
    unfold on dot at h hv
    apply mul_left_cancel₀ h₀
    linear_combination h-hv
  have hm := hd.2.2.2 z (by simpa using eq_or_eq_neg_of_sq_eq_sq _ _ hh)
  rw [hz,show oneSide a d.p 9 x x (z*x)=x*oneSide a d.p 9 1 1 z by unfold oneSide dot;ring,
    show oneSide c d.q 9 (z*x) (z*x) x=x*oneSide c d.q 9 z z 1 by unfold oneSide dot;ring,
    mul_pow,mul_pow,mul_mul_mul_comm,hm,←pow_add]
  rw [show 8+8=17-1 by decide,ZMod.pow_card_sub_one_eq_one hx,one_mul]
def gate (swap:Bool) (a c:V K) (d:Row) (r u v:W) := if swap then
    Watch c d.q a d.p r u v else Watch a d.p c d.q r u v
def Clash (swap:Bool) (a c:V K) (rows:List Row) (r y z:W) (x₁ x₂ y₁ y₂:M) : Prop :=
  ∀ u∈[y,-y], ∀ v∈[z,-z], ∃ d ∈ rows, gate swap a c d r u v ∧
    obs a d.p x₁ x₂ y₁ y₂≠0 ∧ obs c d.q y₁ y₂ x₁ x₂≠0 ∧
    obs a d.p x₁ x₂ y₁ y₂ * obs c d.q y₁ y₂ x₁ x₂ ≠ d.v
instance (a c:V K) (v:Z) (d:Row) : Decidable (OK a c v d) := by unfold OK;infer_instance
instance (swap:Bool) (a c:V K) (d:Row) (r u v:W) : Decidable (gate swap a c d r u v) := by
  unfold gate;split <;> infer_instance
instance (swap:Bool) (a c:V K) (rows:List Row) (r y z:W) (x₁ x₂ y₁ y₂:M) :
    Decidable (Clash swap a c rows r y z x₁ x₂ y₁ y₂) := by unfold Clash;infer_instance
def Grid (a c:V K) (swap:Bool) (v:Z) (r y z:W) (rows:List Row) : Prop :=
  (embed (9:Z) a).z≠0 ∧ on a 9 1 1 v ∧ (∀ d∈rows, OK a c v d) ∧ Mode (if swap then c else a) r y z ∧
  ∀ x₁ x₂ y₁:M, on a 5 x₁ x₂ y₁ → ∀ y₂:M, on a 12 x₂ x₁ y₂ → (y₁*y₂).val%2=1 →
      Clash swap a c rows r y z x₁ x₂ y₁ y₂
instance (a c:V K) (swap:Bool) (v:Z) (r y z:W) (rows:List Row) :
    Decidable (Grid a c swap v r y z rows) := by unfold Grid;infer_instance
lemma pair {a c:V K} {s t:K} (hs:prim s) (ht:prim t)
    (he:admiss a s t) (hf:admiss c t s)
    {swap:Bool} {r y z:W} (hM:Mode (if swap then c else a) r y z) :
    ∃ u∈[y,-y], ∃ v∈[z,-z], ∀ d:Row, gate swap a c d r u v →
      (N (pin a d.p s t):W)≠0 ∧ (N (pin c d.q t s):W)≠0 := by
  cases swap
  · change Mode a _ _ _ at hM
    obtain ⟨x,u,v,hx,hu,hv,hs',e,f⟩ := choose hs he hM
    exact ⟨u,hu,v,hv,fun _ h ↦ watched hM.1 hs' e f hx h⟩
  · change Mode c _ _ _ at hM
    obtain ⟨x,u,v,hx,hu,hv,hs',e,f⟩ := choose ht hf hM
    exact ⟨u,hu,v,hv,fun d h ↦ (watched (a:=c) (b:=d.q) (c:=a) (d:=d.p) hM.1 hs' e f hx h).symm⟩
lemma conflict {a c:V K} (swap:Bool) (v:Z) (r y z:W) (rows:List Row)
    (h : Grid a c swap v r y z rows) : Exit a c := by
  intro s t hs ht hp ho he hf
  obtain ⟨h₀,hv,hV,hM,h⟩ := h
  obtain ⟨h₃,h₄⟩ := dyadRead he
  obtain ⟨u,hu,w,hw,huw⟩ := pair hs ht he hf hM
  obtain ⟨d,hd,gw,hl,hm,hh⟩ := h _ _ _ h₃ _ h₄ (by rw [normM,ho];rfl) u hu w hw
  obtain ⟨hn₁,hn₂⟩ := huw d gw
  have dd := hV d hd
  have he' := onEv he (by decide +kernel : (9:Z)^2=9+↑(4:ℤ))
  rw [show (1:Z)-9=9 by decide +kernel] at he'
  have H := anchorZ dd h₀ hv (pNon hp) he'
  have ht₁ : oneSide a d.p 9 (ev 9 s:Z) (ev 9 s) (ev 9 t)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 8≠0),zero_mul]
  have ht₂ : oneSide c d.q 9 (ev 9 t:Z) (ev 9 t) (ev 9 s)≠0 := by
    intro h₀;apply dd.2.2.1;rw [←H,h₀,zero_pow (by decide : 8≠0),mul_zero]
  apply hh
  rw [pinTest dd.1 hs he hn₁ hl ht₁,pinTest dd.2.1 ht hf hn₂ hm ht₂,H]
end A062693Local.Last
namespace A062693Local.Last
open A062693Local.Gauss
open OMA.S_oeis_a062693
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem rank18343 : Module.finrank ℤ (curve 18343).Point < 3 := by
  refine rank (P:=g 7 4) (Q:=g 9 2) (r:=6) (s:=37)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rintro a b (rfl|rfl) (rfl|rfl)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact conflict false 8 37 3 36
          [⟨⟨g (-3) 3,g 1 2,g 4 1⟩,⟨g 5 0,g (-7) 2,g (-10) 3⟩,1⟩,
           ⟨⟨g (-3) 3,g 1 2,g 4 1⟩,⟨g 5 0,g (-7) 2,g 10 (-3)⟩,1⟩,
           ⟨⟨g (-9) 5,g 7 (-1),g 0 2⟩,⟨g 5 0,g 7 (-2),g (-10) 3⟩,(-1)⟩,
           ⟨⟨g (-9) 5,g 7 (-1),g 0 2⟩,⟨g 5 0,g 7 (-2),g 10 (-3)⟩,(-1)⟩,
           ⟨⟨g (-3) 3,g 1 2,g 4 1⟩,⟨g 5 4,g 1 0,g 2 3⟩,(-1)⟩,
           ⟨⟨g (-3) 3,g 1 2,g 4 1⟩,⟨g 5 4,g 1 0,g (-2) (-3)⟩,(-1)⟩,
           ⟨⟨g (-9) 5,g 7 (-1),g 0 2⟩,⟨g 5 4,g (-1) 0,g 2 3⟩,1⟩,
           ⟨⟨g (-9) 5,g 7 (-1),g 0 2⟩,⟨g 5 4,g (-1) 0,g (-2) (-3)⟩,1⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact failL 8 (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact failR 8 (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact conflict true 7 47 28 10
          [⟨⟨g 10 5,g (-1) 0,g (-11) (-1)⟩,⟨g (-7) 6,g (-3) 4,g (-1) (-3)⟩,1⟩,
           ⟨⟨g 10 5,g (-1) 0,g 11 1⟩,⟨g (-7) 6,g (-3) 4,g (-1) (-3)⟩,1⟩,
           ⟨⟨g 10 5,g 1 0,g (-11) (-1)⟩,⟨g (-7) 6,g 3 (-4),g (-1) (-3)⟩,1⟩,
           ⟨⟨g 10 5,g 1 0,g 11 1⟩,⟨g (-7) 6,g 3 (-4),g (-1) (-3)⟩,1⟩,
           ⟨⟨g 2 0,g 4 (-2),g 2 (-2)⟩,⟨g 3 2,g (-1) (-4),g (-3) (-1)⟩,(-1)⟩,
           ⟨⟨g 2 0,g (-4) 2,g 2 (-2)⟩,⟨g 3 2,g 1 4,g 3 1⟩,(-1)⟩,
           ⟨⟨g 10 5,g (-1) 0,g 11 1⟩,⟨g (-7) 6,g (-3) 4,g 1 3⟩,1⟩,
           ⟨⟨g 10 5,g 1 0,g 11 1⟩,⟨g (-7) 4,g 5 0,g 1 (-1)⟩,(-1)⟩] (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact failR 6 (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict true 5 37 23 26
          [⟨⟨g 3 5,g (-11) 1,g 8 2⟩,⟨g 1 0,g 5 (-4),g 4 3⟩,1⟩,
           ⟨⟨g 3 5,g (-11) 1,g (-8) (-2)⟩,⟨g 1 0,g 5 (-4),g 4 3⟩,1⟩,
           ⟨⟨g 3 5,g 11 (-1),g (-8) (-2)⟩,⟨g 1 0,g (-5) 4,g 4 3⟩,1⟩,
           ⟨⟨g 3 5,g 11 (-1),g 8 2⟩,⟨g 1 0,g (-5) 4,g 4 3⟩,1⟩,
           ⟨⟨g 10 4,g (-11) 0,g 1 (-2)⟩,⟨g (-9) 2,g 1 0,g (-10) 3⟩,(-1)⟩,
           ⟨⟨g 3 5,g (-11) 1,g 8 2⟩,⟨g (-9) 2,g 1 0,g 10 (-3)⟩,(-1)⟩,
           ⟨⟨g 3 5,g (-11) 1,g (-8) (-2)⟩,⟨g (-9) 2,g 1 0,g (-10) 3⟩,(-1)⟩,
           ⟨⟨g 10 4,g (-11) 0,g (-1) 2⟩,⟨g (-9) 2,g 1 0,g 10 (-3)⟩,(-1)⟩,
           ⟨⟨g 3 5,g 11 (-1),g (-8) (-2)⟩,⟨g (-9) 2,g (-1) 0,g (-10) 3⟩,(-1)⟩,
           ⟨⟨g 10 4,g 11 0,g (-1) 2⟩,⟨g (-9) 2,g (-1) 0,g 10 (-3)⟩,(-1)⟩,
           ⟨⟨g 10 4,g 11 0,g 1 (-2)⟩,⟨g (-9) 2,g (-1) 0,g (-10) 3⟩,(-1)⟩,
           ⟨⟨g 3 5,g 11 (-1),g 8 2⟩,⟨g (-9) 2,g (-1) 0,g 10 (-3)⟩,(-1)⟩] (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
  · refine ⟨⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩,⟨?_,by decide +kernel⟩⟩
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact conflict false 4 47 18 33
          [⟨⟨g 12 7,g 7 (-2),g 3 1⟩,⟨g 5 2,g (-1) 0,g 9 5⟩,1⟩,
           ⟨⟨g 12 7,g 7 (-2),g 3 1⟩,⟨g 5 2,g (-1) 0,g (-9) (-5)⟩,1⟩,
           ⟨⟨g 12 7,g (-7) 2,g 3 1⟩,⟨g 5 2,g 1 0,g 9 5⟩,1⟩,
           ⟨⟨g 12 7,g (-7) 2,g 3 1⟩,⟨g 5 2,g 1 0,g (-9) (-5)⟩,1⟩,
           ⟨⟨g 1 2,g 8 (-3),g (-1) 1⟩,⟨g 5 0,g (-9) 4,g (-7) (-3)⟩,1⟩,
           ⟨⟨g 1 2,g 8 (-3),g 1 (-1)⟩,⟨g 5 0,g (-9) 4,g 7 3⟩,1⟩,
           ⟨⟨g 16 0,g 3 (-1),g 13 (-3)⟩,⟨g 5 0,g 9 (-4),g (-7) (-3)⟩,(-1)⟩,
           ⟨⟨g 16 0,g 3 (-1),g (-13) 3⟩,⟨g 5 0,g 9 (-4),g 7 3⟩,(-1)⟩] (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact failL 6 (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
    · refine ⟨?_,?_⟩
      · exact shut (by decide +kernel)
      · exact shut (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem reduction1 (remaining : Module.finrank ℤ (curve 15558).Point ≠ 3) :
    type_of% @OMA.S_oeis_a062693.main := by
  apply Twin.reduction2
  intro n hn
  simp [Twin.openTwo] at hn
  rcases hn with rfl|rfl
  · exact remaining
  · exact rank18343.ne
end A062693Local.Last

/- The final case 15558. Euclidean arithmetic in Z[sqrt 2]. -/
namespace A062693Local.Tower
open Radical (K g N normEq)
open QuadraticAlgebra
abbrev R := K 2
abbrev L := QuadraticAlgebra R 3 0
def mk (a b:R) : L := ⟨a,b⟩
def bi (a b c d:ℤ) : L := mk (g a b) (g c d)
abbrev up : R →+* L := algebraMap R L
abbrev n (x:L) : R := QuadraticAlgebra.norm x
abbrev absN (x:L) : ℤ := N (n x)
abbrev q : ℕ := 2593
abbrev F := ZMod q
@[simp] lemma mkReal (a b:R) : (mk a b).re=a := rfl
@[simp] lemma mkImag (a b:R) : (mk a b).im=b := rfl
@[simp] lemma upReal (a:R) : (up a).re=a := rfl
@[simp] lemma upImag (a:R) : (up a).im=0 := rfl
lemma nEq (x:L) : n x=x.re^2-3*x.im^2 := by rw [n,norm_def];ring
lemma mul_star (x:L) : x*star x=up (n x) := (algebraMap_norm_eq_mul_star _).symm
lemma conjugate (x:R) : x*star x=(N x:R) := by ext <;> simp [N,norm_def] <;> ring
lemma nz {x:R} (hx : x≠0) : N x≠0 := by
  rw [normEq]
  intro h
  have h₀ : x.im≠0 := by
    intro hi
    apply hx
    have hr := sq_eq_zero_iff.mp (show x.re^2=0 by simpa [hi] using h)
    ext <;> simp [hi,hr]
  have hh : IsSquare ((2:ℕ):ℚ) := by
    have h' : (x.re:ℚ)^2=2*x.im^2 := by exact_mod_cast sub_eq_zero.mp h
    have hi : (x.im:ℚ)≠0 := by exact_mod_cast h₀
    refine ⟨(x.re:ℚ)/x.im,?_⟩
    rw [←sq,div_pow,h'];field_simp;norm_num
  exact (by norm_num : ¬IsSquare (2:ℕ)) (Rat.isSquare_natCast_iff.mp hh)
scoped instance domainR : IsDomain R := by
  let _ : NoZeroDivisors R := ⟨by
    intro a b h
    by_contra! he
    apply mul_ne_zero (nz he.1) (nz he.2)
    rw [N,N,←map_mul,h];rfl⟩
  exact NoZeroDivisors.to_isDomain _
lemma up_cancel {d:R} (hd : d≠0) {x y:L} (e : up d*x=up d*y) : x=y := by
  have h := congrArg QuadraticAlgebra.re e
  have t := congrArg QuadraticAlgebra.im e
  simp only [re_mul,im_mul,upReal,upImag,mul_zero,zero_mul,add_zero] at h t
  exact QuadraticAlgebra.ext (mul_left_cancel₀ hd h) (mul_left_cancel₀ hd t)
lemma nearest (a d:ℤ) (hd : d≠0) : ∃ u:ℤ, 4*(a-d*u)^2≤d^2 := by
  have aux (b:ℤ) (hb : 0<b) : ∃ u:ℤ, 4*(a-b*u)^2≤b^2 := by
    let u := (a+b/2)/b
    have h := Int.emod_add_mul_ediv (a+b/2) b
    have h₁ := Int.emod_nonneg (a+b/2) hb.ne'
    have h₂ := Int.emod_lt_of_pos (a+b/2) hb
    change (a+b/2)%b+b*u=_ at h
    have gt : 0 ≤ b + 2*(a-b*u) := by omega
    have lt : 0 ≤ b - 2*(a-b*u) := by omega
    exact ⟨u,by nlinarith [mul_nonneg gt lt]⟩
  rcases lt_or_gt_of_ne hd with hd|hd
  · obtain ⟨u,hu⟩ := aux (-d) (by omega)
    exact ⟨-u,by simpa using hu⟩
  exact aux d hd
lemma normDrop (a b:R) (hb:b≠0) : ∃ v:R, (N (a-b*v)).natAbs<(N b).natAbs := by
  let w := a*star b
  obtain ⟨u,hu⟩ := nearest w.re (N b) (nz hb)
  obtain ⟨v,hv⟩ := nearest w.im (N b) (nz hb)
  let z : R := g u v
  have he : (a-b*z)*star b=w-(N b:R)*z := by unfold w;rw [←conjugate];ring
  have lt : |N ((a-b*z)*star b)| < (N b)^2 := by
    have hp : 0<(N b)^2 := sq_pos_of_ne_zero (nz hb)
    rw [he,normEq,abs_lt]
    simp only [z,re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,Radical.gre,Radical.gim,
      Int.cast_id,mul_zero,zero_mul,add_zero]
    constructor <;> nlinarith [sq_nonneg (w.re-N b*u),sq_nonneg (w.im-N b*v)]
  rw [N,map_mul,QuadraticAlgebra.norm_star,abs_mul,←sq_abs,sq] at lt
  have h := lt_of_mul_lt_mul_right lt (abs_nonneg _)
  exact ⟨z,by rwa [←Int.natCast_natAbs,←Int.natCast_natAbs,Int.ofNat_lt] at h⟩
lemma normalize (a b:R) (hb:b≠0) :
    ∃ d u v:R, d≠0 ∧ IsCoprime u v ∧ a=d*u ∧ b=d*v := by
  classical
  let P (k:ℕ) := ∃ x y:R, x*a+y*b≠0 ∧ (N (x*a+y*b)).natAbs=k
  have hp : ∃ k,P k := ⟨_,0,1,by simpa, rfl⟩
  obtain ⟨x,y,hd,hv⟩ := Nat.find_spec hp
  let d := x*a+y*b
  have dv (u v:R) : d∣u*a+v*b := by
    obtain ⟨z,hz⟩ := normDrop (u*a+v*b) d hd
    by_contra hn
    have hi : u*a+v*b-d*z≠0 := sub_ne_zero.mpr (fun h ↦ hn ⟨z,h⟩)
    rw [show u*a+v*b-d*z=(u-x*z)*a+(v-y*z)*b by unfold d;ring] at hz hi
    apply Nat.find_min hp (hz.trans_eq hv)
    exact ⟨u-x*z,v-y*z,hi,rfl⟩
  obtain ⟨u,hu⟩ : d∣a := by simpa using dv 1 0
  obtain ⟨v,hv⟩ : d∣b := by simpa using dv 0 1
  refine ⟨d,u,v,hd,⟨x,y,?_⟩,hu,hv⟩
  apply mul_left_cancel₀ hd
  change d*(x*u+y*v)=d*1
  calc
    _ = x*a+y*b := by rw [hu,hv];ring
    _ = _ := (mul_one d).symm
end A062693Local.Tower

/- Extracting a square in the quadratic extension obtained by adjoining sqrt 3. -/
namespace A062693Local.Tower
open QuadraticAlgebra
open Radical (N g)
def prim (x:L):= IsCoprime x.re x.im
lemma prim_mul {x y:L} (h:prim (x*y)) : prim y := by
  obtain ⟨c,d,e⟩ := h
  refine ⟨c*x.re+d*x.im, c*3*x.im+d*x.re,?_⟩
  simp only [re_mul,im_mul] at e
  linear_combination e
lemma twoDiv {a:R} (hx:2∣a.re) (hy:2∣a.im) : (2:R)∣a := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨g x y,by ext <;> simp [hx,hy]⟩
lemma threeDiv {a:R} (h:3∣N a) : (3:R)∣a := by
  have h' : (N a:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [Radical.normEq] at h'
  push_cast at h'
  have aux : ∀ a b:ZMod 3, a^2-2*b^2=0 → a=0 ∧ b=0 := by decide +kernel
  obtain ⟨hr,hi⟩ := aux _ _ h'
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  exact ⟨g x y,by ext <;> simp [hx,hy]⟩
lemma evenOf {a:R} (h : 2∣N a) : 2∣a.re := by
  rw [Radical.normEq] at h
  exact (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow (n:=2) (by omega)
lemma dmul {k u v:R} (h:IsCoprime u v)
    (hp:k∣u^2+3*v^2) (hq:k∣2*u*v) : k∣6 := by
  have h' : IsCoprime k v := by
    have hh : IsCoprime (u^2+3*v^2) v := by
      rw [sq v,←mul_assoc]
      exact h.pow_left.add_mul_right_left (3*v)
    exact hh.of_isCoprime_of_dvd_left hp
  have hd : k∣2*u := h'.dvd_of_dvd_mul_right hq
  have hv : k∣6*v^2 := by
    rw [show 6*v^2=2*(u^2+3*v^2)-u*(2*u) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hp 2) (dvd_mul_of_dvd_right hd u)
  exact h'.pow_right.dvd_of_dvd_mul_right hv
lemma extract {x:L} {c:R} (hp:prim x) (hn:n x=c^2) :
    ∃ (k:R) (s:L), k∣6 ∧ s^2=up k*x := by
  by_cases hy : x.im=0
  · obtain ⟨a,b,h⟩ := hp
    rw [hy,mul_zero,add_zero] at h
    have hu : IsUnit a := isUnit_of_dvd_one ⟨x.re,h.symm⟩
    exact ⟨a,1,hu.dvd,by ext <;> simp [h,hy]⟩
  obtain ⟨d,u,v,hd,h,he,hf⟩ := normalize (x.re+c) x.im hy
  rw [nEq] at hn
  have eq : (u^2+3*v^2)*x.im=(2*u*v)*x.re := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    have e : ((x.re+c)^2+3*x.im^2)*x.im=(2*(x.re+c)*x.im)*x.re := by
      linear_combination -x.im*hn
    rw [he,hf] at e
    rw [hf]
    convert e using 1 <;> ring
  obtain ⟨a,b,hab⟩ := hp
  let k := a*(u^2+3*v^2)+b*(2*u*v)
  have h₁ : u^2+3*v^2=k*x.re := by
    unfold k
    linear_combination -(u^2+3*v^2)*hab+b*eq
  have h₂ : 2*u*v=k*x.im := by
    unfold k
    linear_combination -(2*u*v)*hab-a*eq
  refine ⟨k,mk u v,dmul h ⟨_,h₁⟩ ⟨_,h₂⟩,?_⟩
  ext1 <;> simp [sq]
  · linear_combination h₁
  · linear_combination h₂
lemma evenK {k:R} {x s:L} (hp:prim x) (he:s^2=up k*x) (hn:2∣N k) : (2:R)∣k := by
  have hr := congrArg QuadraticAlgebra.re he
  have hi := congrArg QuadraticAlgebra.im he
  simp [sq] at hr hi
  have h₁ : (2:R)∣k*x.im := ⟨s.re*s.im,by linear_combination -hi⟩
  have h₂ : (2:R)∣k*x.re := by
    apply twoDiv
    · have h := evenOf hn
      simp [re_mul]
      rw [mul_assoc (2:ℤ)];exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right _ _)
    · rw [←hr]
      simp
      ring_nf
      exact ⟨s.re.re*s.re.im+3*s.im.re*s.im.im,by ring⟩
  obtain ⟨a,b,h⟩ := hp
  rw [show k=a*(k*x.re)+b*(k*x.im) by linear_combination -k*h]
  exact dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)
lemma strip {k:R} (hd:k∣6) (h₂:2∣N k → (2:R)∣k) :
    ∃ (t:R) (d:L), (N t=1 ∨ N t= -1) ∧ up k*d^2=6*up t := by
  have hm : N k ∣ 36 := by
    obtain ⟨y,hy⟩ := hd
    exact ⟨N y,by rw [N,N,←map_mul,←hy];decide +kernel⟩
  have hn : N k=1 ∨ N k= -1 ∨ N k=2 ∨ N k= -2 ∨ N k=3 ∨ N k= -3 ∨
      N k=4 ∨ N k= -4 ∨ N k=6 ∨ N k= -6 ∨ N k=9 ∨ N k= -9 ∨
      N k=12 ∨ N k= -12 ∨ N k=18 ∨ N k= -18 ∨ N k=36 ∨ N k= -36 := by
    have h : |N k|≤36 := Int.le_of_dvd (by decide) ((abs_dvd_self _).trans hm)
    rw [abs_le] at h
    generalize N k=z at *
    obtain ⟨_,_⟩ := h
    revert hm;interval_cases z <;> decide
  by_cases he : 2∣N k
  · by_cases ht : 3∣N k
    · obtain ⟨t,ht'⟩ : (6:R)∣k := by
        rw [show (6:R)=2*3 by decide +kernel]
        exact (show IsCoprime (2:R) 3 from ⟨-1,1,by ring⟩).mul_dvd (h₂ he) (threeDiv ht)
      refine ⟨t,1,?_,by rw [ht'];simp; rfl⟩
      have hk : N k=36*N t := by rw [ht',N,map_mul,show QuadraticAlgebra.norm (6:R)=36 by decide]
      omega
    obtain ⟨t,ht'⟩ := h₂ he
    refine ⟨t,mk 0 1,?_,?_⟩
    · have hk : N k=4*N t := by rw [ht',N,map_mul,show QuadraticAlgebra.norm (2:R)=4 by decide]
      omega
    · rw [ht',map_mul,show up 2=2 by rfl,show mk 0 1^2=3 by decide +kernel];push_cast;ring
  by_cases ht : 3∣N k
  · obtain ⟨t,ht'⟩ := threeDiv ht
    refine ⟨t,up (g 0 1),?_,?_⟩
    · have hk : N k=9*N t := by rw [ht',N,map_mul,show QuadraticAlgebra.norm (3:R)=9 by decide]
      omega
    · rw [ht',map_mul,show up 3=3 by rfl,show up (g 0 1)^2=2 by decide +kernel];push_cast;ring
  exact ⟨k,bi 0 0 0 1,by omega,by rw [show bi 0 0 0 1^2=6 by decide +kernel,mul_comm]⟩
end A062693Local.Tower

namespace A062693Local.Tower
open QuadraticAlgebra
open Radical (N g)
def eps : R := g 1 1
def eta : L := bi 0 1 1 0
def π : L := bi 1 (-1) 0 (-3)
def κ : L := bi 4 (-3) (-2) 2
def sq1 (x:R) : Prop := N x=1 ∨ N x= -1
lemma εN : N eps= -1 := by decide
lemma ηN : n eta= -1 := by decide +kernel
lemma unitPrim {x:R} (h:sq1 x) : Radical.prim x := by
  rcases h with h|h <;> rw [Radical.normEq] at h
  · exact ⟨x.re,-2*x.im,by linear_combination h⟩
  · exact ⟨-x.re,2*x.im,by linear_combination -h⟩
lemma invUnit {x:R} (h:sq1 x) : ∃ y:R, sq1 y ∧ y*x=1 := by
  have he : star x*x=(N x:R) := by rw [mul_comm,conjugate]
  rcases h with h|h
  · exact ⟨star x,Or.inl (by rw [N,QuadraticAlgebra.norm_star];exact h),by rw [he,h];simp⟩
  · refine ⟨-star x,Or.inr ?_,by rw [neg_mul,he,h];simp⟩
    rw [N,QuadraticAlgebra.norm_neg,QuadraticAlgebra.norm_star];exact h
lemma asUnit {v:R} (hv:sq1 v) :
    ∃ (j:ℤ) (e z:R), (j=1 ∨ j= -1) ∧ (e=1 ∨ e=eps) ∧ v=(j:R)*e*z^2 := by
  rcases hv with h|h
  · obtain ⟨j,z,hj,_,he⟩ := Even.sqUnit (unitPrim (Or.inl h))
      (c:=1) (by rw [h,one_pow])
    exact ⟨j,1,z,hj,Or.inl rfl,by rwa [mul_one]⟩
  · let w := (g (-1) 1:R)*v
    have hn : N w=1 := by
      rw [N];unfold w;rw [map_mul,show QuadraticAlgebra.norm (g (-1) 1:R)= -1 by decide]
      change -1*N v=_;rw [h];ring
    have hu : v=eps*w := by
      unfold w;rw [←mul_assoc,show eps*g (-1) 1=1 by decide,one_mul]
    obtain ⟨j,z,hj,_,he⟩ := Even.sqUnit (unitPrim (Or.inl hn))
      (c:=1) (by rw [hn,one_pow])
    refine ⟨j,eps,z,hj,Or.inr rfl,?_⟩
    rw [hu,he];ring
lemma unitsL {x:L} {c:R} (hp:prim x) (hn:n x=c^2) :
    ∃ (j:ℤ) (e:R) (s:L), (j=1 ∨ j= -1) ∧ (e=1 ∨ e=eps) ∧
      6*x=(j:L)*up e*s^2 := by
  obtain ⟨k,s,hk,hs⟩ := extract hp hn
  obtain ⟨t,d,ht,hd⟩ := strip hk (evenK hp hs)
  obtain ⟨v,hv,he⟩ := invUnit ht
  obtain ⟨j,e,z,hj,he',hu⟩ := asUnit hv
  refine ⟨j,e,up z*d*s,hj,he',?_⟩
  have h : up v*up t=1 := by rw [←map_mul,he,map_one]
  calc
    6*x = up v*(6*up t*x) := by rw [←mul_assoc,mul_left_comm (up v),h];ring
    _ = up v*(d*s)^2 := by rw [←hd,mul_pow,hs];ring
    _ = _ := by rw [hu,map_mul,map_mul,map_intCast,map_pow];ring
end A062693Local.Tower

namespace A062693Local.Tower
open Radical (K g N)
open Extra
abbrev H := K (-2)
lemma halve {s x:H} (h:s^2= -2*x) :
    ∃ z:H, x=z^2 := by
  have hr := congrArg QuadraticAlgebra.re h
  simp [sq,show (2:H).re=2 by rfl,show (2:H).im=0 by rfl] at hr
  have hd : 2∣s.re := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow (n:=2)
    (by rw [sq]; rw [mul_assoc] at hr;omega)
  obtain ⟨v,hv⟩ := hd
  refine ⟨g s.im (-v),?_⟩
  apply Radical.coord_cancel (p:= -2) (by decide)
  rw [Int.cast_neg,Int.cast_ofNat,←h]
  ext <;> simp [sq,hv,show (2:H).re=2 by rfl,show (2:H).im=0 by rfl] <;> ring
lemma minusSq {x:H} {c:ℤ} (hp:Radical.prim x) (hn:N x=c^2) :
    ∃ (j:ℤ) (s:H), (j=1 ∨ j= -1) ∧ Radical.prim s ∧ x=(j:H)*s^2 := by
  obtain ⟨k,t,hk,_,he⟩ := Radical.extracted ((by norm_num : Prime (2:ℤ)).neg) hp hn
  have hj : k=1 ∨ k= -1 ∨ k=2 ∨ k= -2 := by
    have h : |k|≤2 := Int.le_of_dvd (by decide) ((abs_dvd_self k).trans hk)
    rw [abs_le] at h
    obtain ⟨_,_⟩ := h
    revert hk;interval_cases k <;> decide
  have hh : ∃ (j:ℤ) (s:H), (j=1 ∨ j= -1) ∧ x=(j:H)*s^2 := by
    rcases hj with h|h|h|h <;> rw [h] at he
    · exact ⟨1,t,Or.inl rfl,by rw [he];simp⟩
    · exact ⟨-1,t,Or.inr rfl,by rw [he];simp⟩
    · obtain ⟨s,hs⟩ := halve (by simpa using he : t^2= -2*(-x))
      exact ⟨-1,s,Or.inr rfl,by simp [←hs]⟩
    · obtain ⟨s,hs⟩ := halve (by simpa using he : t^2= -2*x)
      exact ⟨1,s,Or.inl rfl,by simp [hs]⟩
  obtain ⟨j,s,hj,hs⟩ := hh
  rw [hs,sq] at hp
  exact ⟨j,s,hj,Radical.prim_mul (Radical.prim_mul hp),hs⟩
lemma initial (sol:Sol 15558 2 3) :
    ∃ x y u t:ℤ, IsCoprime y u ∧ y%2=1 ∧ 3*x^2=y^2+2*u^2 ∧ 2*u^2-y^2=q*t^2 := by
  obtain ⟨x,y,z,t,e,f,pr⟩ := scale (a:=3) (b:=2) (c:=1) (r:=q)
    sol (by decide) (by decide) (by decide +kernel)
  rw [one_mul] at f
  obtain ⟨u,hu⟩ : 2∣z := Nat.prime_two.dvd_of_dvd_pow (n:=2)
    (show 2∣z^2 by omega)
  subst z
  have e₁ : 3*x^2=y^2+2*u^2 := by nlinarith
  have e₂ : 2*u^2=y^2+q*t^2 := by nlinarith
  have hc : y.Coprime u := by
    apply Nat.coprime_of_dvd
    intro p hp py pu
    have d₁ : p*p∣y^2 := by rw [sq];exact mul_dvd_mul py py
    have d₂ : p*p∣2*u^2 := by rw [sq];exact dvd_mul_of_dvd_right (mul_dvd_mul pu pu) _
    have px := Higher.cancel_power (by decide +kernel : Squarefree 3) hp
      (show p*p∣3*x^2 by rw [e₁];exact dvd_add d₁ d₂)
    have pt := Higher.cancel_power (by decide +kernel : Squarefree q) hp
      ((Nat.dvd_add_iff_right d₁).mpr (show p*p∣y^2+q*t^2 by rwa [←e₂]))
    exact pr _ hp ⟨px,py,dvd_mul_of_dvd_right pu _,pt⟩
  have odd : y%2=1 := by
    have h := congrArg (fun n:ℕ ↦ (n:ZMod 4)) e₁
    push_cast at h
    have ht : ∀ x y u:ZMod 4, 3*x^2=y^2+2*u^2 →
        y.val%2=1 ∨ (y.val%2=0 ∧ u.val%2=0) := by decide +kernel
    have H := ht _ _ _ h
    simp only [ZMod.val_natCast] at H
    rcases H with H|H
    · omega
    have h₀ : 2∣y.gcd u := Nat.dvd_gcd (by omega) (by omega)
    rw [hc.gcd_eq_one] at h₀;omega
  refine ⟨x,y,u,t,by rw [Int.isCoprime_iff_nat_coprime];simpa,by omega,
    by exact_mod_cast e₁,sub_eq_iff_eq_add.mpr ?_⟩
  rw [add_comm]
  exact_mod_cast e₂
def fY (m n:ℤ) := m^2-4*m*n-2*n^2
def fU (m n:ℤ) := m^2+2*m*n-2*n^2
lemma param (sol:Sol 15558 2 3) :
    ∃ m b t:ℤ, IsCoprime m b ∧ m%2=1 ∧ IsCoprime (fY m b) (fU m b) ∧
      2*(fU m b)^2-(fY m b)^2=q*t^2 := by
  obtain ⟨x,y,u,t,cp,ho,he,ht⟩ := initial sol
  have hp : Prime (3:ℤ) := by norm_num
  have hv : (3:ℤ)∣(u-y)*(u+y) := ⟨u^2-x^2,by linear_combination he⟩
  obtain ⟨Y,Q,cp',ho',he',ht',hQ⟩ :
      ∃ Y Q:ℤ, IsCoprime Y u ∧ Y%2=1 ∧ 3*x^2=Y^2+2*u^2 ∧
        2*u^2-Y^2=q*t^2 ∧ u-Y=3*Q := by
    rcases hp.dvd_mul.mp hv with ⟨v,hv⟩|⟨v,hv⟩
    · exact ⟨y,v,cp,ho,he,ht,hv⟩
    exact ⟨-y,v,cp.neg_left,by omega,by simpa using he,by simpa using ht,by omega⟩
  let P := u-Q
  have ey : Y=P-2*Q := by unfold P;omega
  have eu : u=P+Q := by unfold P;omega
  let z:H := g P Q
  have hz : Radical.prim z := by
    obtain ⟨a,c,h⟩ := cp'
    refine ⟨a+c,c-2*a,?_⟩
    change (a+c)*P+(c-2*a)*Q=1
    linear_combination h-a*ey-c*eu
  have hn : N z=x^2 := by
    simp [z,Radical.normEq]
    have h' : 3*x^2=(P-2*Q)^2+2*(P+Q)^2 := by
      nth_rw 1 [eu] at he'
      rw [ey] at he'
      exact he'
    nlinarith
  obtain ⟨j,s,hj,hs,h⟩ := minusSq hz hn
  have hP := congrArg QuadraticAlgebra.re h
  have hQ' := congrArg QuadraticAlgebra.im h
  simp [z,sq] at hP hQ'
  have eY : Y=j*fY s.re s.im := by unfold fY;linear_combination ey+hP-2*hQ'
  have eU : u=j*fU s.re s.im := by unfold fU;linear_combination eu+hP+hQ'
  rw [eY] at ho' cp' ht'
  rw [eU] at cp' ht'
  have hh : s.re%2=1 := by
    by_contra h
    have hd : 2∣fY s.re s.im := by
      have h₂ : 2∣s.re := by omega
      unfold fY
      exact dvd_sub (dvd_sub (dvd_pow h₂ (by decide))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣4) _) _)) (dvd_mul_right _ _)
    have hi := dvd_mul_of_dvd_right hd j
    omega
  refine ⟨s.re,s.im,t,hs,hh,cp'.of_mul_left_right.of_mul_right_right,?_⟩
  rcases hj with rfl|rfl <;> simpa using ht'
end A062693Local.Tower

namespace A062693Local.Tower
open QuadraticAlgebra
open Radical (N g)
variable {A:Type} [CommRing A] {r s:A}
def sx : L →+* L where
  toFun x := mk (star x.re) (star x.im)
  map_one' := by ext1 <;> simp
  map_zero' := by ext1 <;> simp
  map_add' := by intros;ext1 <;> simp
  map_mul' := by intros;ext1 <;> simp [star_mul] <;> ring
def sy : L →+* L where
  toFun x := star x
  map_one' := star_one _
  map_zero' := star_zero _
  map_add' := star_add
  map_mul' := by intros;simp [star_mul,mul_comm]
def val (h:r^2=2) : R →+* A where
  toFun x := (x.re:A)+x.im*r
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intros;simp;ring
  map_mul' := by
    intro x y
    simp
    linear_combination -(x.im:A)*y.im*h
def ev (h:r^2=2) (k:s^2=3) : L →+* A where
  toFun x := val h x.re+val h x.im*s
  map_one' := by simp
  map_zero' := by simp
  map_add' := by intros;simp;ring
  map_mul' := by
    intro x y
    simp;rw [map_ofNat]
    linear_combination -(val h x.im)*(val h y.im)*k
lemma negRoot {a:A} (h:r^2=a) : (-r)^2=a := by rwa [neg_sq]
lemma val_eq (h:r^2=2) (x:R) : val h x=(x.re:A)+x.im*r := rfl
lemma ev_eq (h:r^2=2) (k:s^2=3) (x:L) : ev h k x=val h x.re+val h x.im*s := rfl
lemma valStar (h:r^2=2) (x:R) : val h (star x)=val (negRoot h) x := by
  simp [val_eq]
lemma evStar (h:r^2=2) (k:s^2=3) (x:L) : ev h k (star x)=ev h (negRoot k) x := by
  simp [ev_eq]
lemma evX (h:r^2=2) (k:s^2=3) (x:L) : ev h k (sx x)=ev (negRoot h) k x := by
  rw [ev_eq,ev_eq]
  change val h (star x.re)+val h (star x.im)*s=_
  rw [valStar,valStar]
lemma evY (h:r^2=2) (k:s^2=3) (x:L) : ev h k (sy x)=ev h (negRoot k) x := evStar _ _ _
lemma evUp (h:r^2=2) (k:s^2=3) (x:R) : ev h k (up x)=val h x := by simp [ev_eq]
lemma valN (h:r^2=2) (x:R) : (N x:A)=val h x * val (negRoot h) x := by
  rw [←valStar h,←map_mul,conjugate,map_intCast]
lemma evN (h:r^2=2) (k:s^2=3) (x:L) : val h (n x)=ev h k x*ev h (negRoot k) x := by
  rw [←evStar h k,←map_mul,mul_star,evUp]
lemma evTotal (h:r^2=2) (k:s^2=3) (x:L) :
    (absN x:A)=(ev h k x*ev h (negRoot k) x)*
      (ev (negRoot h) k x*ev (negRoot h) (negRoot k) x) := by
  rw [absN,valN h,evN h k,evN (negRoot h) k]
scoped instance pq : Fact q.Prime := ⟨by decide +kernel⟩
lemma h₂ : (1271:F)^2=2 := by decide +kernel
lemma h₃ : (1085:F)^2=3 := by decide +kernel
def S0 := ev h₂ h₃
def S1 := ev h₂ (negRoot h₃)
def S2 := ev (negRoot h₂) h₃
def S3 := ev (negRoot h₂) (negRoot h₃)
def πs : List L := [π,sy π,sx π,sy (sx π)]
def xline (m b:ℤ) : L := m+κ*b
lemma nline (m b:ℤ) :
    n (xline m b)=(g (-1) 1:R)*g (fY m b) (fU m b) := by
  ext <;> simp [xline,κ,bi,n,norm_def,fY,fU] <;> ring
lemma input (h:Sol 15558 2 3) :
    ∃ m b t:ℤ, IsCoprime m b ∧ m%2=1 ∧ Radical.prim (n (xline m b)) ∧
      absN (xline m b)=q*t^2 := by
  obtain ⟨m,b,t,hc,ho,hf,he⟩ := param h
  refine ⟨m,b,t,hc,ho,?_,?_⟩
  · rw [nline]
    obtain ⟨a,c,ha⟩ := hf
    exact ⟨a+c,2*a+c,by simp;linear_combination ha⟩
  · rw [absN,nline,N,map_mul]
    simp only [norm_def,Radical.gre,Radical.gim]
    linear_combination he
end A062693Local.Tower

namespace A062693Local.Tower
open QuadraticAlgebra
open Radical (N g)
lemma primX {m b:ℤ} (h:IsCoprime m b) (hm:m%2=1) : prim (xline m b) := by
  let a := (xline m b).re
  have h₁ : a=(m:R)+g 4 (-3)*(b:R) := by ext <;> simp [a,xline,κ,bi]
  have h₂ : IsCoprime a (b:R) := by
    rw [h₁]
    apply IsCoprime.add_mul_right_left
    exact h.map (Int.castRingHom R)
  have h₃ : IsCoprime a (2:R) := by
    have ho : N a%2=1 := by
      have hh : a.re%2=1 := by simp [a,xline,κ,bi];omega
      rw [Radical.normEq,sq,Int.sub_emod,Int.mul_emod a.re,Int.mul_emod 2,hh]
      norm_num
    refine ⟨star a,(-((N a)/2):ℤ),?_⟩
    rw [mul_comm (star a),conjugate]
    have he : N a + -((N a)/2)*2=1 := by omega
    exact_mod_cast congrArg (fun n:ℤ ↦ (n:R)) he
  have h₄ : IsCoprime a (g (-1) 1:R) := ⟨0,eps,by rw [zero_mul,zero_add];decide +kernel⟩
  have he : (xline m b).im=2*g (-1) 1*(b:R) := by
    ext <;> simp [xline,κ,bi]
  unfold prim;rw [he]
  exact (h₃.mul_right h₄).mul_right h₂
lemma qdivide {r:F} (hr:r^2=2) (hne:r≠ -r)
    {β x:R} (hn:N β=q) (hb:val hr β=0) (hx:val hr x=0) : β∣x := by
  have h1 : val hr (x*star β)=0 := by rw [map_mul,hx,zero_mul]
  have h2 : val (negRoot hr) (x*star β)=0 := by
    rw [map_mul,valStar, val_eq _ β,neg_neg,←val_eq hr,hb,mul_zero]
  obtain ⟨y,hy⟩ := Radical.clear (D:=2) (x:=x*star β) hne h1 h2
  refine ⟨y,?_⟩
  apply Radical.coord_cancel (p:=(q:ℤ)) (by decide)
  calc
    _ = β*(x*star β) := by rw [←hn,←conjugate];ring
    _ = _ := by rw [hy];push_cast;ring
lemma liftDiv {r s:F} (hr:r^2=2) (hs:s^2=3) (hne:r≠ -r) (hns:s≠ -s)
    {P x:L} (hn:absN P=q) (hp:ev hr hs P=0) (hx:ev hr hs x=0) : P∣x := by
  have h1 : ev hr hs (x*star P)=0 := by rw [map_mul,hx,zero_mul]
  have h2 : ev hr (negRoot hs) (x*star P)=0 := by
    rw [map_mul,evStar,ev_eq _ _ P,neg_neg,←ev_eq hr hs,hp,mul_zero]
  have h3 : val hr (n P)=0 := by rw [evN hr hs,hp,zero_mul]
  rw [ev_eq] at h1 h2
  have hi := (mul_eq_zero.mp (show val hr (x*star P).im*(s- -s)=0 by
    linear_combination h1-h2)).resolve_right (sub_ne_zero.mpr hns)
  have hre : val hr (x*star P).re=0 := by rw [hi,zero_mul,add_zero] at h1;exact h1
  obtain ⟨a,ha⟩ := qdivide hr hne hn h3 hre
  obtain ⟨b,hb⟩ := qdivide hr hne hn h3 hi
  have he : x*star P=up (n P)*mk a b := by
    ext1 <;> simp only [re_mul,im_mul,upReal,upImag,mkReal,mkImag,zero_mul,mul_zero,add_zero,ha,hb]
  have h0 : n P≠0 := by intro h;rw [absN,h] at hn;revert hn;decide +kernel
  refine ⟨mk a b,?_⟩
  apply up_cancel h0
  calc
    _ = P*(x*star P) := by rw [←mul_star];ring
    _ = _ := by rw [he];ring
lemma chooseDiv {r s:F} (hr:r^2=2) (hs:s^2=3) (hne:r≠ -r) (hns:s≠ -s)
    {P x:L} (hn:absN P=q) (hp:ev hr hs P=0) (hx:val hr (n x)=0)
    (hm:P∈πs) (hs':star P∈πs) :
    ∃ δ y:L, δ∈πs ∧ x=δ*y ∧ n δ=n P := by
  rw [evN hr hs] at hx
  rcases mul_eq_zero.mp hx with hx|hx
  · obtain ⟨y,hy⟩ := liftDiv hr hs hne hns hn hp hx
    exact ⟨P,y,hm,hy,rfl⟩
  · have nn : n (star P)=n P := QuadraticAlgebra.norm_star _
    have hh : ev hr (negRoot hs) (star P)=0 := by rw [evStar,ev_eq,neg_neg,←ev_eq hr hs,hp]
    obtain ⟨y,hy⟩ := liftDiv hr (negRoot hs) hne (by rw [neg_neg];exact hns.symm)
      (by rw [absN,nn];exact hn) hh hx
    exact ⟨star P,y,hs',hy,nn⟩
lemma decomposition {x:L} {t:ℤ} (hp:prim x) (hc:Radical.prim (n x)) (ht:absN x=q*t^2) :
    ∃ (δ y:L) (i:ℤ) (u:R), δ∈πs ∧ prim y ∧ x=δ*y ∧ (i=1 ∨ i= -1) ∧ n y=i*u^2 := by
  let β := n π
  have hβ : N β=q := by decide +kernel
  obtain ⟨a,b,ha,hb⟩ := Radical.split (D:=2) (r:=(1271:F))
    (by decide +kernel) (by decide +kernel) hβ (x:=n x)
    (by change (absN x:F)=0;rw [ht];push_cast;rw [show (2593:F)=0 by decide,zero_mul])
  have ha' : N a=q := ha.elim (fun e ↦ e ▸ hβ)
    (fun e ↦ by rw [e,N,QuadraticAlgebra.norm_star];exact hβ)
  obtain ⟨δ,y,hδ,hy,hny⟩ : ∃ δ y:L, δ∈πs ∧ x=δ*y ∧ n δ=a := by
    rcases ha with ha|ha
    · rw [ha] at hb ⊢
      exact chooseDiv h₂ (negRoot h₃) (by decide +kernel) (by decide +kernel)
        (P:=π) hβ (by decide +kernel) (by rw [hb,map_mul,show val h₂ β=0 by decide +kernel,zero_mul])
        (by decide +kernel) (by decide +kernel)
    · rw [ha] at hb ⊢
      rw [show star β=n (sx π) by decide +kernel] at hb ⊢
      exact chooseDiv (negRoot h₂) (negRoot h₃) (by decide +kernel) (by decide +kernel)
        (P:=sx π) (by decide +kernel) (by decide +kernel)
        (by rw [hb,map_mul,show val (negRoot h₂) (n (sx π))=0 by decide +kernel,zero_mul])
        (by decide +kernel) (by decide +kernel)
  have h0 : a≠0 := by intro h;rw [h] at ha';revert ha';decide +kernel
  have hd : b=n y := by
    apply mul_left_cancel₀ h0
    rw [←hb,hy,n,map_mul];change n δ*n y=_;rw [hny]
  have hnb : N b=t^2 := by
    rw [absN,hb,N,map_mul] at ht
    change N a*N b=_ at ht
    rw [ha'] at ht
    exact mul_left_cancel₀ (by decide : (q:ℤ)≠0) ht
  rw [hb] at hc
  obtain ⟨j,w,hj,_,hw⟩ := Even.sqUnit (Radical.prim_mul hc) hnb
  exact ⟨δ,y,j,w,hδ,prim_mul (x:=δ) (by rwa [←hy]),hy,hj,hd.symm.trans hw⟩
end A062693Local.Tower

namespace A062693Local.Tower
open QuadraticAlgebra
open Radical (N g)
open Higher (dot partner V)
def data : List L := πs.flatMap fun d ↦ [d,d*up eps*eta,d*up eps,d*eta]
lemma rep {x:L} {t:ℤ} (hp:prim x) (hc:Radical.prim (n x)) (ht:absN x=q*t^2) :
    ∃ (δ S:L) (j:ℤ), δ∈data ∧ (j=1 ∨ j= -1) ∧ 6*x=(j:L)*δ*S^2 := by
  obtain ⟨δ,y,i,u,hδ,hy,hx,hi,hu⟩ := decomposition hp hc ht
  obtain ⟨f,z,hf,hz,hn,hp'⟩ : ∃ f z:L, (f=1 ∨ f=eta) ∧ y=f*z ∧ n z=u^2 ∧ prim z := by
    rcases hi with rfl|rfl
    · exact ⟨1,y,Or.inl rfl,(one_mul _).symm,by simpa using hu,hy⟩
    · have he : eta*(-star eta*y)=y := by
        rw [←mul_assoc,show eta*(-star eta)=1 by decide +kernel,one_mul]
      refine ⟨eta,-star eta*y,Or.inr rfl,he.symm,?_,prim_mul (he.symm ▸ hy : prim (eta*(-star eta*y)))⟩
      rw [n,map_mul,show QuadraticAlgebra.norm (-star eta)= -1 by decide +kernel]
      change -1*n y=_
      rw [hu];simp
  obtain ⟨j,e,S,hj,he,hs⟩ := unitsL hp' hn
  refine ⟨δ*up e*f,S,j,List.mem_flatMap.mpr ⟨δ,hδ,?_⟩,hj,?_⟩
  · rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> simp
  · rw [hx,hz]
    linear_combination δ*f*hs
def tri (S:L) : V L := ⟨S,sy S,sx S⟩
def co (d:L) : V L := ⟨d*(sy κ-sx κ),sy d*(sx κ-κ),sx d*(κ-sy κ)⟩
def Link (m b j:ℤ) (d S:L) := 6*xline m b=(j:L)*d*S^2
lemma iso {m b j:ℤ} {d S:L} (hj:j=1 ∨ j= -1) (h:Link m b j d S) :
    dot (co d) (tri S) (tri S)=0 := by
  unfold Link xline at h
  have h₁ := congrArg sy h
  have h₂ := congrArg sx h
  simp only [map_mul,map_add,map_pow,map_intCast,map_ofNat] at h₁ h₂
  have hh : (j:L)*dot (co d) (tri S) (tri S)=0 := by
    simp only [dot,co,tri]
    linear_combination (sx κ-sy κ)*h+(κ-sx κ)*h₁+(sy κ-κ)*h₂
  rcases hj with rfl|rfl <;> simpa using hh
end A062693Local.Tower

/- Square classes of a relative norm modulo 2593. -/
namespace A062693Local.Tower
open Radical (N g)
open Extra.Multi QuadraticAlgebra
def away (p:ℕ) := p≠2 ∧ p≠3 ∧ p≠q
def localSq (D:R) := ∀ p:ℕ, p.Prime → away p → ∃ V G:R, D*V=G^2 ∧ (N V:ZMod p)≠0
lemma primitive {D:R} (h:D≠0) : ∃ (d:ℤ) (u:R), d≠0 ∧ Radical.prim u ∧ D=(d:R)*u := by
  by_cases hy : D.im=0
  · have hx : D.re≠0 := by intro hr;exact h (by ext <;> simp [hr,hy])
    exact ⟨D.re,1,hx,⟨1,0,by simp⟩,by ext <;> simp [hy]⟩
  obtain ⟨d,u,v,hd,hp,hu,hv⟩ := Higher.normalize D.re _ hy
  exact ⟨d,g u v,hd,hp,by ext <;> simp [hu,hv]⟩
lemma normLocal {D:R} (hd:D≠0) (h:localSq D) (p:ℕ) (hp:p.Prime) (h₂:p≠2) (hq:p≠q) :
    ∃ d:ℤ, IsSquare (N D*d) ∧ (d:ZMod p)≠0 := by
  by_cases h₃ : p=3
  · subst p
    obtain ⟨a,u,_,hu,hD⟩ := primitive hd
    refine ⟨N u,⟨a*N u,?_⟩,?_⟩
    · have he : N D=a^2*N u := by rw [hD];simp [Radical.normEq];ring
      rw [he];ring
    · intro he
      obtain ⟨x,hx⟩ := threeDiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
      have := hu.ne_zero (p:=3)
      rw [hx] at this
      exact this (by simp [show (3:ZMod 3)=0 by decide])
  obtain ⟨V,G,he,hv⟩ := h p hp ⟨h₂,h₃,hq⟩
  refine ⟨N V,?_,hv⟩
  rw [N,N,←map_mul,he,map_pow];exact IsSquare.sq _
def OK (β:R) : Prop := val h₂ β≠0 ∧ IsSquare (val h₂ β)
lemma ok_mul {a b:R} (ha:OK a) (hb:OK b) : OK (a*b) := by
  rw [OK,map_mul]
  exact ⟨mul_ne_zero ha.1 hb.1,ha.2.mul hb.2⟩
lemma ok_unit : OK eps := ⟨by decide +kernel,252,by decide +kernel⟩
lemma ok_build (s:ℕ) (hs:Squarefree s) (h:∀ p:ℕ,p.Prime → p∣s → p=2 ∨ p=q) :
    ∃ β:R, OK β ∧ N β=s := by
  have aux (d:ℕ) : d∣s → ∃ β:R, OK β ∧ N β=d := by
    induction d using Nat.recOnMul with
    | zero => intro hd;exact False.elim (hs.ne_zero (zero_dvd_iff.mp hd))
    | one => intro;exact ⟨1,⟨by decide,1,by decide⟩,by decide⟩
    | prime p hp =>
      intro hd
      rcases h _ hp hd with rfl|rfl
      · exact ⟨eps*g 0 1,ok_mul ok_unit ⟨by decide,328,by decide⟩,by decide⟩
      · exact ⟨eps*g 47 49,ok_mul ok_unit ⟨by decide,1091,by decide⟩,by decide⟩
    | mul a b ha hb =>
      intro hd
      obtain ⟨u,hu,hn⟩ := ha ((dvd_mul_right _ _).trans hd)
      obtain ⟨v,hv,hm⟩ := hb ((dvd_mul_left _ _).trans hd)
      refine ⟨u*v,ok_mul hu hv,?_⟩
      rw [N,map_mul];change N u*N v=_;rw [hn,hm,Nat.cast_mul]
  exact aux _ (dvd_refl _)
lemma support {D:R} (hd:D≠0) (h:localSq D) :
    ∃ (β:R) (w:ℤ), OK β ∧ N (D*β)=w^2 ∧
      ∀ p:ℕ,p.Prime → away p → (N β:ZMod p)≠0 := by
  have hn := nz hd
  obtain ⟨s,k,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < (N D).natAbs by omega)
  have hab : |N D|=(k:ℤ)^2*s := by
    rw [←Int.natCast_natAbs,←he];push_cast;rfl
  have sq : IsSquare ((s:ℤ)*|N D|) := ⟨(s:ℤ)*k,by rw [hab];ring⟩
  have prime (p:ℕ) (hp:p.Prime) (hps:p∣s) : p=2 ∨ p=q := by
    by_contra! hneq
    obtain ⟨d,hm,hd'⟩ := normLocal hd h p hp hneq.1 hneq.2
    have hsD : IsSquare (|N D| * |d|) := by rwa [←abs_mul,abs_of_nonneg hm.nonneg]
    have h₁ := forceDvd hp (cutDvd hp hs hps) hps (pass (abs_ne_zero.mpr hn) sq hsD)
    rw [dvd_abs] at h₁
    exact hd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁)
  obtain ⟨β,hβ,hnb⟩ := ok_build s hs prime
  have hnv (p:ℕ) (hp:p.Prime) (ha:away p) : (N β:ZMod p)≠0 := by
    rw [hnb,Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact fun hv ↦ (prime p hp hv).elim ha.1 ha.2.2
  rcases le_total 0 (N D) with hl|hl
  · refine ⟨β,(k:ℤ)*s,hβ,?_,hnv⟩
    rw [abs_of_nonneg hl] at hab
    rw [N,map_mul];change N D*N β=_;rw [hab,hnb];ring
  · refine ⟨eps*β,(k:ℤ)*s,ok_mul ok_unit hβ,?_,?_⟩
    · rw [abs_of_nonpos hl] at hab
      rw [N,map_mul,map_mul];change N D*(N eps*N β)=_
      rw [εN,hnb]
      linear_combination (s:ℤ)*hab
    · intro p hp ha
      rw [N,map_mul];change ((N eps*N β:ℤ):ZMod p)≠0
      simpa [εN] using hnv p hp ha
end A062693Local.Tower

namespace A062693Local.Tower
open Radical (N g)
open QuadraticAlgebra
variable {p:ℕ} [Fact p.Prime]
def red (p:ℕ) (x:R) := ¬((x.re:ZMod p)=0 ∧ (x.im:ZMod p)=0)
lemma red_sq {x:R} (h2:(2:ZMod p)≠0) (h:Radical.prim x) : red p (x^2) := by
  rintro ⟨a,b⟩
  apply h.ne_zero (p:=p)
  simp only [sq,re_mul,im_mul] at a b
  push_cast at a b
  have he : (2:ZMod p)*x.re*x.im=0 := by linear_combination b
  rcases (mul_eq_zero.mp he) with h|h
  · have hr := (mul_eq_zero.mp h).resolve_left h2
    exact ⟨hr,by simpa [hr,h2] using a⟩
  exact ⟨by simpa [h] using a,h⟩
lemma red_mul {x y:R} (hn:(N x:ZMod p)≠0) (hy:red p y) : red p (x*y) := by
  rintro ⟨h1,h2⟩
  have he : star x*(x*y)=(N x:R)*y := by rw [←mul_assoc,mul_comm (star x),conjugate]
  have hr := congrArg (fun t:R ↦ (t.re:ZMod p)) he
  have hi := congrArg (fun t:R ↦ (t.im:ZMod p)) he
  change (((star x*(x*y)).re:ℤ):ZMod p)=_ at hr
  change (((star x*(x*y)).im:ℤ):ZMod p)=_ at hi
  rw [re_mul (star x),re_mul (N x:R)] at hr
  rw [im_mul (star x),im_mul (N x:R)] at hi
  apply hy
  simp only [Int.cast_add,Int.cast_mul,h1,h2,mul_zero,add_zero,re_intCast,im_intCast,
           Int.cast_id,Int.cast_zero,zero_mul] at hr hi
  exact ⟨(mul_eq_zero.mp hr.symm).resolve_left hn,(mul_eq_zero.mp hi.symm).resolve_left hn⟩
lemma scalar {x y:R} {d e c:ℤ} (he:e≠0) (hx:red p x) (hy:red p y)
    (h:(d:R)^2*x=(c:R)*e^2*y) : ∃ a:ℤ, IsSquare (c*a) ∧ (a:ZMod p)≠0 := by
  have get (X Y:ℤ) (hX:(X:ZMod p)≠0) (hY:(Y:ZMod p)≠0)
      (hh:d^2*X=c*e^2*Y) : ∃ a:ℤ, IsSquare (c*a) ∧ (a:ZMod p)≠0 := by
    refine ⟨X*Y,?_,by rw [Int.cast_mul];exact mul_ne_zero hX hY⟩
    rw [←Rat.isSquare_intCast_iff]
    refine ⟨(d:ℚ)*X/e,?_⟩
    have hh' : (d:ℚ)^2*X=c*e^2*Y := by exact_mod_cast hh
    have h0 : (e:ℚ)≠0 := by exact_mod_cast he
    push_cast
    field_simp
    linear_combination -(X:ℚ)*hh'
  rw [←Int.cast_pow,←Int.cast_pow,←Int.cast_mul] at h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id,zero_mul,mul_zero,add_zero] at hr hi
  by_cases h₁ : (x.re:ZMod p)=0
  · have h₂ : (x.im:ZMod p)≠0 := fun h ↦ hx ⟨h₁,h⟩
    by_cases h₃ : (y.im:ZMod p)=0
    · have h₄ : (y.re:ZMod p)≠0 := fun h ↦ hy ⟨h,h₃⟩
      exact get (x.re+x.im) (y.re+y.im) (by simp [h₁,h₂]) (by simp [h₃,h₄])
        (by rw [mul_add,mul_add,hr,hi])
    exact get _ _ h₂ h₃ hi
  by_cases h₃ : (y.re:ZMod p)=0
  · have h₄ : (y.im:ZMod p)≠0 := fun h ↦ hy ⟨h₃,h⟩
    by_cases h₂ : (x.im:ZMod p)=0
    · exact get (x.re+x.im) (y.re+y.im) (by simp [h₁,h₂]) (by simp [h₃,h₄])
        (by rw [mul_add,mul_add,hr,hi])
    exact get _ _ h₂ h₄ hi
  exact get _ _ h₁ h₃ hr
lemma transfer {D β z:R} {c:ℤ} (hd:D≠0) (h:localSq D)
    (hβ:∀ p:ℕ,p.Prime → away p → (N β:ZMod p)≠0) (hz:z^2=(c:R)*(D*β)) :
    IsSquare (c:F) := by
  by_cases h₀ : c=0
  · simp [h₀]
  apply Higher.many c ⟨918,by decide⟩
  intro p hp hn
  let _ : Fact p.Prime := ⟨hp⟩
  have ha : away p := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply hn
    · exact ⟨1271,by decide⟩
    · exact ⟨1085,by decide⟩
    exact ⟨0,by rw [ZMod.natCast_self,zero_mul]⟩
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact ha.1
  obtain ⟨V,G,he,hv⟩ := h p hp ha
  have hV : V≠0 := by intro h;rw [h] at hv;exact hv (by simp [N])
  have hb : β≠0 := by intro h;apply hβ p hp ha;rw [h];simp [N]
  have hg : G≠0 := by intro h;exact mul_ne_zero hd hV (by rw [he,h];simp)
  have hZ : z≠0 := by
    intro h
    exact mul_ne_zero (show (c:R)≠0 by exact_mod_cast h₀) (mul_ne_zero hd hb) (by rw [←hz,h];simp)
  obtain ⟨d,x,_,hx,hx'⟩ := primitive (mul_ne_zero hZ hV)
  obtain ⟨e,y,he',hy,hy'⟩ := primitive hg
  have hβv : (N (β*V):ZMod p)≠0 := by
    rw [N,map_mul,Int.cast_mul];exact mul_ne_zero (hβ p hp ha) hv
  apply scalar (d:=d) he' (red_sq h2 hx) (red_mul hβv (red_sq h2 hy))
  calc
    _ = (z*V)^2 := by rw [hx',mul_pow]
    _ = (c:R)*(β*V)*(D*V) := by rw [mul_pow,hz];ring
    _ = _ := by rw [he,hy'];ring
end A062693Local.Tower

namespace A062693Local.Tower
open Radical (N g)
open QuadraticAlgebra
lemma trace_choice {z:R} {w:ℤ} (hz:val h₂ z≠0) (h:N z=w^2) :
    ∃ (u:R) (c:ℤ), u^2=(c:R)*z ∧ (c:F)≠0 := by
  have htrace : z+star z=((2*z.re:ℤ):R) := by ext <;> simp <;> ring
  have ex : ∃ t:ℤ, N z=t^2 ∧ ((2*z.re+2*t:ℤ):F)≠0 := by
    by_contra! ht
    have h₁ := ht w h
    have h₂' := ht (-w) (by rwa [neg_sq])
    push_cast at h₁ h₂'
    have h4 : (4:F)≠0 := by decide
    have hw := (mul_eq_zero.mp (show (4:F)*w=0 by linear_combination h₁-h₂')).resolve_left h4
    have hr := (mul_eq_zero.mp (show (4:F)*z.re=0 by linear_combination h₁+h₂')).resolve_left h4
    have hn := valN h₂ z
    rw [h,Int.cast_pow,hw,zero_pow (by decide)] at hn
    have hv := (mul_eq_zero.mp hn.symm).resolve_left hz
    have htr := congrArg (val h₂) htrace
    rw [map_add,valStar,hv,add_zero,map_intCast,Int.cast_mul,hr,mul_zero] at htr
    exact hz htr
  obtain ⟨t,ht,hc⟩ := ex
  refine ⟨z+t,2*z.re+2*t,?_,hc⟩
  have hn : z*star z=(t:R)^2 := by rw [conjugate,ht,Int.cast_pow]
  rw [Int.cast_add,←htrace,Int.cast_mul,Int.cast_ofNat]
  linear_combination -hn
lemma QR {D:R} (h:localSq D) : IsSquare (val h₂ D) := by
  by_cases hv : val h₂ D=0
  · simp [hv]
  have hd : D≠0 := by intro he;rw [he,map_zero] at hv;contradiction
  obtain ⟨β,w,hb,hn,ha⟩ := support hd h
  obtain ⟨u,c,hu,hc⟩ := trace_choice (by rw [map_mul];exact mul_ne_zero hv hb.1) hn
  have hs := transfer hd h ha hu
  have he : IsSquare (val h₂ D*((c:F)*val h₂ β)) := by
    rw [show val h₂ D*((c:F)*val h₂ β)=val h₂ ((c:R)*(D*β)) by
        rw [map_mul,map_intCast,map_mul];ring,←hu,map_pow]
    exact IsSquare.sq _
  simpa [mul_div_cancel_right₀ _ (mul_ne_zero hc hb.1)] using he.div (hs.mul hb.2)
end A062693Local.Tower

/- A simultaneous choice of a nonzero Gram partner at four embeddings. -/
namespace A062693Local.Tower
open Higher (V dot partner)
variable {A:Type} [Field A]
def e₁ (A:Type) [Zero A] [One A] : V A := ⟨1,0,0⟩
def e₂ (A:Type) [Zero A] [One A] : V A := ⟨0,1,0⟩
def e₃ (A:Type) [Zero A] [One A] : V A := ⟨0,0,1⟩
lemma pick {a b c : V A}
    (h2 : (2:A)≠0) (ha : a.x≠0 ∧ a.y≠0 ∧ a.z≠0)
    (hb : dot a b b=0) (hc : dot a c c=0)
    (hP : b.x≠0 ∨ b.y≠0 ∨ b.z≠0) (hX : ¬(c.x=0 ∧ c.y=0)) :
    partner a b c (e₁ A)≠0 ∨ partner a b c (e₂ A)≠0 ∨ partner a b c (e₃ A)≠0 := by
  obtain ⟨hx,hy,hz⟩ := ha
  by_contra! he
  obtain ⟨h₁,h₂,h₃⟩ := he
  have hd := mul_ne_zero (mul_ne_zero hx hy) hz
  simp only [partner,dot,e₁,e₂,e₃,mul_one,mul_zero,zero_add,add_zero] at h₁ h₂ h₃
  replace h₁ := (mul_eq_zero.mp h₁).resolve_left hd
  replace h₂ := (mul_eq_zero.mp h₂).resolve_left hd
  replace h₃ := (mul_eq_zero.mp h₃).resolve_left hd
  have aux (a v w t:A) (h : 2*(a*v)*(a*w)-a*t=0) (ha : a≠0) :
      2*a*v*w=t := by
    apply mul_left_cancel₀ ha
    linear_combination h
  have e₁ := aux _ _ _ _ h₁ hx
  have e₂ := aux _ _ _ _ h₂ hy
  have e₃ := aux _ _ _ _ h₃ hz
  have h0 : dot a b c=0 := by
    unfold dot
    linear_combination -e₁-e₂-e₃
  unfold dot at h0 hb hc
  rw [h0] at e₁ e₂ e₃
  simp only [mul_eq_zero,h2,hx,hy,hz,false_or] at e₁ e₂ e₃
  rcases e₁ with h₁|h₁ <;> rcases e₂ with h₂|h₂ <;> rcases e₃ with h₃|h₃
  · exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· h₂) (· h₃)))
  · simp [h₁,h₂,hz] at hb
    exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· h₂) (· hb)))
  · simp [h₁,h₃,hy] at hb
    exact False.elim (hP.elim (· h₁) (fun h ↦ h.elim (· hb) (· h₃)))
  · simp [h₂,h₃,hx] at hc
    exact False.elim (hX ⟨hc,h₂⟩)
  · simp [h₂,h₃,hx] at hb
    exact False.elim (hP.elim (· hb) (fun h ↦ h.elim (· h₂) (· h₃)))
  · simp [h₁,h₃,hy] at hc
    exact False.elim (hX ⟨h₁,hc⟩)
  · exact False.elim (hX ⟨h₁,h₂⟩)
  · exact False.elim (hX ⟨h₁,h₂⟩)
def run (u:L →+* A) (v:V L) : V A := ⟨u v.x,u v.y,u v.z⟩
lemma map_dot (u:L →+* A) (a b c:V L) : u (dot a b c)=dot (run u a) (run u b) (run u c) := by
  simp only [dot,run,map_add,map_mul]
lemma map_p (u:L →+* A) (a b c h:V L) :
    u (partner a b c h)=partner (run u a) (run u b) (run u c) (run u h) := by
  simp only [partner,map_mul,map_ofNat,map_sub,map_dot,run]
variable {p:ℕ} [Fact p.Prime] [CharP A p] {r s:A}
lemma twice (p:ℕ) [Fact p.Prime] [CharP A p] {x:A} (h:(frobenius A p) (x^2)=x^2) :
    frobenius A p (frobenius A p x)=x := by
  rw [map_pow] at h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · rw [h,h]
  rw [h,map_neg,h,neg_neg]
lemma mask (p:ℕ) [Fact p.Prime] [CharP A p] (hr:r^2=2) (hs:s^2=3) (x:L)
    (hx:ev hr hs x≠0) : ev hr hs (x^(p*p-1))=1 := by
  have htt : frobenius A p (frobenius A p (ev hr hs x))=ev hr hs x := by
    simp only [ev_eq,val_eq,map_add,map_mul,map_intCast,
      twice p (x:=r) (by rw [hr,map_ofNat]),twice p (x:=s) (by rw [hs,map_ofNat])]
  rw [frobenius_def,frobenius_def,←pow_mul] at htt
  rw [map_pow]
  apply mul_right_cancel₀ hx
  rw [←pow_succ,Nat.sub_add_cancel (show 1≤p*p by
    have := (Fact.out (p:=p.Prime)).pos;exact Nat.mul_pos this this),htt,one_mul]
def picker (p:ℕ) (a b c:V L) : V L :=
  let x := (partner a b c (e₁ L))^(p*p-1)
  let y := (partner a b c (e₂ L))^(p*p-1)
  ⟨x,(1-x)*y,(1-x)*(1-y)⟩
lemma pick_ok (p:ℕ) [Fact p.Prime] [CharP A p] (hr:r^2=2) (hs:s^2=3)
    (a b c:V L)
    (h:ev hr hs (partner a b c (e₁ L))≠0 ∨ ev hr hs (partner a b c (e₂ L))≠0 ∨
       ev hr hs (partner a b c (e₃ L))≠0) :
    ev hr hs (partner a b c (picker p a b c))≠0 := by
  have hp := (Fact.out (p:=p.Prime)).two_le
  have hn : p*p-1≠0 := by have : 4≤p*p := Nat.mul_le_mul hp hp;omega
  rw [map_p]
  by_cases hx : ev hr hs (partner a b c (e₁ L))=0
  · have h₁ : ev hr hs ((partner a b c (e₁ L))^(p*p-1))=0 := by rw [map_pow,hx,zero_pow hn]
    by_cases hy : ev hr hs (partner a b c (e₂ L))=0
    · have h₂ : ev hr hs ((partner a b c (e₂ L))^(p*p-1))=0 := by rw [map_pow,hy,zero_pow hn]
      have he : run (ev hr hs) (picker p a b c)=run (ev hr hs) (e₃ L) := by
        simp only [run,picker,e₃,map_mul,map_sub,map_one,map_zero,h₁,h₂,sub_zero,mul_zero,mul_one]
      rw [he,←map_p]
      exact (h.resolve_left (not_ne_iff.mpr hx)).resolve_left (not_ne_iff.mpr hy)
    have he : run (ev hr hs) (picker p a b c)=run (ev hr hs) (e₂ L) := by
      simp only [run,picker,map_mul,map_sub,map_one,h₁,mask p hr hs _ hy,
        sub_zero,sub_self,mul_zero,mul_one]
      simp only [e₂,map_one,map_zero]
    rw [he,←map_p]
    exact hy
  have he : run (ev hr hs) (picker p a b c)=run (ev hr hs) (e₁ L) := by
    simp only [run,picker,map_mul,map_sub,map_one,mask p hr hs _ hx,sub_self,zero_mul]
    simp only [e₁,map_one,map_zero]
  rw [he,←map_p]
  exact hx
end A062693Local.Tower

namespace A062693Local.Tower
open Higher (V dot partner gram)
open Radical (N)
open QuadraticAlgebra
variable {A:Type} [Field A] {r s:A}
lemma coprime_nonzero {m b:ℤ} (h:IsCoprime m b) : ¬((m:A)=0 ∧ (b:A)=0) := by
  obtain ⟨u,v,hu⟩ := h
  rintro ⟨hm,hb⟩
  have he := congrArg (fun z:ℤ ↦ (z:A)) hu
  simp [hm,hb] at he
lemma ev_link {m b j:ℤ} {d S:L} (u:L →+* A) (h:Link m b j d S) :
    6*((m:A)+u κ*b)=j*u d*(u S)^2 := by
  unfold Link xline at h
  simpa only [map_mul,map_add,map_ofNat,map_intCast,map_pow] using congrArg u h
lemma no_pair {m b j:ℤ} {d S:L} (u:L →+* A)
    (h6:(6:A)≠0) (hk:u (κ-sy κ)≠0) (hm:IsCoprime m b) (h:Link m b j d S) :
    ¬(u S=0 ∧ u (sy S)=0) := by
  rintro ⟨h1,h2⟩
  have H := ev_link u h
  have H' := ev_link (u.comp sy) h
  simp only [RingHom.comp_apply,h1,h2,zero_pow (by decide : 2≠0),mul_zero,mul_eq_zero,h6,false_or] at H H'
  rw [map_sub] at hk
  have hb := (mul_eq_zero.mp (show (u κ-u (sy κ))*b=0 by
    linear_combination H-H')).resolve_left hk
  exact coprime_nonzero hm (A:=A) ⟨by simpa [hb] using H,hb⟩
def Anorm (a:V L) := absN a.x=1493568 ∧ absN a.y=1493568 ∧ absN a.z=5974272
def Bnorm (y:V L) (u v:ℤ) := u*absN y.x+v*absN y.y=32
lemma fromN (hr:r^2=2) (hs:s^2=3) {x:L} (h:(absN x:A)≠0) : ev hr hs x≠0 := by
  intro he;apply h;rw [evTotal hr hs,he,zero_mul,zero_mul]
set_option maxHeartbeats 900000 in
lemma pick_all (p:ℕ) [Fact p.Prime] [CharP A p] (hr:r^2=2) (hs:s^2=3)
    {m b j u v:ℤ} {d S:L} {y:V L} (hm:IsCoprime m b) (h:Link m b j d S)
    (ha:Anorm (co d)) (hy:Bnorm y u v)
    (hb:dot (co d) y y=0) (hc:dot (co d) (tri S) (tri S)=0)
    (h2:(2:A)≠0) (h3:(3:A)≠0) (hq:(q:A)≠0) :
    ev hr hs (partner (co d) y (tri S) (picker p (co d) y (tri S)))≠0 := by
  let e := ev hr hs
  have h6 : (6:A)≠0 := by rw [show (6:A)=2*3 by norm_num];exact mul_ne_zero h2 h3
  have h32 : (32:A)≠0 := by rw [show (32:A)=2^5 by norm_num];exact pow_ne_zero 5 h2
  have h576 : (576:A)≠0 := by rw [show (576:A)=2^6*3^2 by norm_num]
                              exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 2 h3)
  have h2304 : (2304:A)≠0 := by rw [show (2304:A)=2^2*576 by norm_num]
                                exact mul_ne_zero (pow_ne_zero 2 h2) h576
  have h1 : (1493568:A)≠0 := by
    rw [show (1493568:A)=576*(q:A) by norm_num [q]]
    exact mul_ne_zero h576 hq
  have h4 : (5974272:A)≠0 := by
    rw [show (5974272:A)=2304*(q:A) by norm_num [q]]
    exact mul_ne_zero h2304 hq
  have hA : e (co d).x≠0 ∧ e (co d).y≠0 ∧ e (co d).z≠0 := by
    refine ⟨fromN hr hs ?_,fromN hr hs ?_,fromN hr hs ?_⟩
    · rw [ha.1,Int.cast_ofNat];exact h1
    · rw [ha.2.1,Int.cast_ofNat];exact h1
    rw [ha.2.2,Int.cast_ofNat];exact h4
  have hY : e y.x≠0 ∨ e y.y≠0 ∨ e y.z≠0 := by
    suffices (absN y.x:A)≠0 ∨ (absN y.y:A)≠0 from
      this.elim (fun hx ↦ Or.inl (fromN hr hs hx)) (fun hy' ↦ Or.inr (Or.inl (fromN hr hs hy')))
    by_contra! hx
    unfold Bnorm at hy
    have ht := congrArg (fun k:ℤ ↦ (k:A)) hy
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,hx.1,hx.2,mul_zero,add_zero] at ht
    exact h32 ht.symm
  have hK : e (κ-sy κ)≠0 := by
    apply fromN hr hs
    rw [show absN (κ-sy κ)=2304 by decide +kernel,Int.cast_ofNat];exact h2304
  have hB := congrArg e hb
  have hC := congrArg e hc
  rw [map_dot,map_zero] at hB hC
  have he := pick h2 hA hB hC hY (no_pair e h6 hK hm h)
  apply pick_ok p hr hs
  rw [map_p,map_p,map_p]
  simpa only [e,run,e₁,e₂,e₃,map_zero,map_one,ne_eq] using he
lemma nonzero_at (p:ℕ) (hp:p.Prime) [CharP A p] (a:ℕ) (ha:a.Prime) (hne:p≠a) :
    (a:A)≠0 := by
  rw [Ne,CharP.cast_eq_zero_iff A p,Nat.prime_dvd_prime_iff_eq hp ha]
  exact hne
lemma abs_good (A:Type) [Field A] [IsAlgClosed A]
    {m b j u v:ℤ} {d S:L} {y:V L}
    (hm:IsCoprime m b) (h:Link m b j d S)
    (ha:Anorm (co d)) (hy:Bnorm y u v) (hb:dot (co d) y y=0) (hc:dot (co d) (tri S) (tri S)=0)
    (p:ℕ) [Fact p.Prime] [CharP A p] (hap:away p) :
    (absN (partner (co d) y (tri S) (picker p (co d) y (tri S))):A)≠0 := by
  have hp := Fact.out (p:=p.Prime)
  let V := partner (co d) y (tri S) (picker p (co d) y (tri S))
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (2:A) (show 0<2 by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (3:A) (show 0<2 by decide)
  have aux {r s:A} (hr:r^2=2) (hs:s^2=3) : ev hr hs V≠0 := by
    exact pick_all (A:=A) p hr hs hm h ha hy hb hc
      (nonzero_at p hp 2 Nat.prime_two hap.1)
      (nonzero_at p hp 3 Nat.prime_three hap.2.1)
      (nonzero_at p hp q pq.out hap.2.2)
  have he : (absN V:A)≠0 := by
    rw [evTotal hr hs]
    exact mul_ne_zero (mul_ne_zero (aux hr hs) (aux hr (negRoot hs)))
      (mul_ne_zero (aux (negRoot hr) hs) (aux (negRoot hr) (negRoot hs)))
  exact he
lemma reduce_algebra {p:ℕ} [Fact p.Prime] {z:ℤ}
    (h:∀ (A:Type) [Field A] [IsAlgClosed A] [CharP A p], (z:A)≠0) :
    (z:ZMod p)≠0 := by
  let A := AlgebraicClosure (ZMod p)
  intro h₀
  apply h A
  have h' := congrArg (algebraMap (ZMod p) A) h₀
  rwa [map_intCast,map_zero] at h'
lemma gram_n {a b c h:V L} (hb:dot a b b=0) (hc:dot a c c=0) :
    ∃ G:R, n (dot a b c)*n (partner a b c h)=G^2 := by
  refine ⟨n (a.x*a.y*a.z*Higher.det b c h),?_⟩
  rw [n,n,←map_mul,gram _ _ _ _ hb hc,map_pow]
set_option maxHeartbeats 700000 in
lemma tangent {m b j u v:ℤ} {d S:L} {y:V L}
    (hm:IsCoprime m b) (hj:j=1 ∨ j= -1) (h:Link m b j d S)
    (ha:Anorm (co d)) (hy:Bnorm y u v) (hb:dot (co d) y y=0) :
    IsSquare (val h₂ (n (dot (co d) y (tri S)))) := by
  apply QR
  intro p hp hap
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := iso hj h
  have hg : (absN (partner (co d) y (tri S) (picker p (co d) y (tri S))):ZMod p)≠0 :=
    reduce_algebra (fun A _ _ _ ↦ abs_good A hm h ha hy hb hc p hap)
  obtain ⟨G,hG⟩ := gram_n (h:=picker p (co d) y (tri S)) hb hc
  exact ⟨_,G,hG,hg⟩
end A062693Local.Tower

namespace A062693Local.Tower
open Higher (V dot)
open QuadraticAlgebra
lemma sign {x y:F} (h:x^2=y^2) : ∃ i:ℤ, i^2=1 ∧ x=(i:F)*y := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h|h
  · exact ⟨1,by decide,by simpa⟩
  exact ⟨-1,by decide,by simpa⟩
lemma orient {a b c d x y z w:F}
    (ha:x^2=a^2) (hb:y^2=b^2) (hc:z^2=c^2) (hd:w^2=d^2)
    (hn:a=0 ∨ b=0 ∨ c=0 ∨ d=0) :
    ∃ i j k:ℤ, i^2=1 ∧ j^2=1 ∧ k^2=1 ∧ x=i*a ∧ y=j*b ∧ z=k*c ∧ w=i*j*k*d := by
  obtain ⟨i,hi,hx⟩ := sign ha
  obtain ⟨j,hj,hy⟩ := sign hb
  obtain ⟨k,hk,hz⟩ := sign hc
  obtain ⟨l,hl,hw⟩ := sign hd
  rcases hn with rfl|rfl|rfl|rfl
  · refine ⟨l*j*k,j,k,by rw [mul_pow,mul_pow,hl,hj,hk,one_mul,one_mul],hj,hk,
        by simp [hx],hy,hz,?_⟩
    rw [←Int.cast_mul,←Int.cast_mul,show l*j*k*j*k=l by
       rw [show l*j*k*j*k=l*j^2*k^2 by ring,hj,hk,mul_one,mul_one],hw]
  · refine ⟨i,l*i*k,k,hi,by rw [mul_pow,mul_pow,hl,hi,hk,one_mul,one_mul],hk,
        hx,by simp [hy],hz,?_⟩
    rw [←Int.cast_mul,←Int.cast_mul,show i*(l*i*k)*k=l by
       rw [show i*(l*i*k)*k=l*i^2*k^2 by ring,hi,hk,mul_one,mul_one],hw]
  · refine ⟨i,j,l*i*j,hi,hj,by rw [mul_pow,mul_pow,hl,hi,hj,one_mul,one_mul],
        hx,hy,by simp [hz],?_⟩
    rw [←Int.cast_mul,←Int.cast_mul,show i*j*(l*i*j)=l by
       rw [show i*j*(l*i*j)=l*i^2*j^2 by ring,hi,hj,mul_one,mul_one],hw]
  exact ⟨i,j,k,hi,hj,hk,hx,hy,hz,by simp [hw]⟩
def flip (i j k:ℤ) (a:V L) : V L := ⟨(i:L)*a.x,(j:L)*a.y,(k:L)*a.z⟩
lemma flipN {i:ℤ} (hi:i^2=1) (x:L) : absN ((i:L)*x)=absN x := by
  rcases eq_or_eq_neg_of_sq_eq_sq i 1 (by rw [hi,one_pow]) with rfl|rfl
  · simp
  simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,absN,n,QuadraticAlgebra.norm_neg]
lemma flipD {i j k:ℤ} (hi:i^2=1) (hj:j^2=1) (hk:k^2=1) (a b:V L) :
    dot a (flip i j k b) (flip i j k b)=dot a b b := by
  have h (x y:L) (u:ℤ) (h:u^2=1) : x*((u:L)*y)*((u:L)*y)=x*y*y := by
    rw [show x*((u:L)*y)*((u:L)*y)=x*y*y*(u:L)^2 by ring,←Int.cast_pow,h,Int.cast_one,mul_one]
  simp only [dot,flip,h _ _ _ hi,h _ _ _ hj,h _ _ _ hk]
lemma tangent_flip {m b j u v:ℤ} {d S:L} {y:V L}
    (hm:IsCoprime m b) (hj:j=1 ∨ j= -1) (h:Link m b j d S)
    (ha:Anorm (co d)) (hy:Bnorm y u v) (hb:dot (co d) y y=0)
    {i k l:ℤ} (hi:i^2=1) (hk:k^2=1) (hl:l^2=1) :
    IsSquare (val h₂ (n (dot (co d) (flip i k l y) (tri S)))) := by
  apply tangent (u:=u) (v:=v) hm hj h ha
  · simp only [Bnorm,flip,flipN hi,flipN hk];exact hy
  rw [flipD hi hk hl,hb]
end A062693Local.Tower

namespace A062693Local.Tower
open Higher (V dot)
def lin (e:L →+* F) (y:V L) (a b c:F) : F :=
  e ((sy κ-sx κ)*y.x)*a+e ((sx κ-κ)*y.y)*b+e ((κ-sy κ)*y.z)*c
def obs (y:V L) (a b c d:F) := lin S0 y a b c * lin S1 y b a d
lemma image (e:L →+* F) (y:V L) (i j k:ℤ) (d S:L) :
    e (dot (co d) (flip i j k y) (tri S)) =
      lin e y (i*e (d*S)) (j*e (sy (d*S))) (k*e (sx (d*S))) := by
  simp only [lin,dot,co,flip,tri,map_mul,map_add,map_intCast]
  ring
lemma image_obs (y:V L) (i j k:ℤ) (d S:L) :
    val h₂ (n (dot (co d) (flip i j k y) (tri S))) =
      lin S0 y (i*S0 (d*S)) (j*S1 (d*S)) (k*S2 (d*S)) *
      lin S1 y (i*S1 (d*S)) (j*S0 (d*S)) (k*S3 (d*S)) := by
  have he (z:L) : S1 (sy z)=S0 z := by
    unfold S1 S0;rw [evY,ev_eq,neg_neg]
  rw [evN h₂ h₃,image,image]
  change lin S0 y _ (j*S0 (sy (d*S))) _ *
        lin S1 y _ (j*S1 (sy (d*S))) _=_
  rw [he]
  have hi (z:L) : S0 (sy z)=S1 z := evY _ _ _
  rw [hi]
  unfold S0 S1 S2 S3;rw [evX,evX]
lemma sqSign {i:ℤ} (h:i^2=1) : (i:F)≠0 ∧ IsSquare (i:F) := by
  rcases eq_or_eq_neg_of_sq_eq_sq i 1 (by rw [h,one_pow]) with rfl|rfl
  · exact ⟨by decide,1,by decide⟩
  exact ⟨by decide,918,by decide⟩
set_option maxHeartbeats 500000 in
lemma oriented {m b j u v:ℤ} {d S:L} {y:V L}
    (hm:IsCoprime m b) (hj:j=1 ∨ j= -1) (h:Link m b j d S)
    (ha:Anorm (co d)) (hy:Bnorm y u v) (hb:dot (co d) y y=0)
    {a₀ a₁ a₂ a₃ T:F} (hT:T≠0)
    (h₀:S0 (d*S)^2=(a₀*T)^2) (h₁:S1 (d*S)^2=(a₁*T)^2)
    (h₂:S2 (d*S)^2=(a₂*T)^2) (h₃:S3 (d*S)^2=(a₃*T)^2)
    (hn:a₀=0 ∨ a₁=0 ∨ a₂=0 ∨ a₃=0) : IsSquare (obs y a₀ a₁ a₂ a₃) := by
  obtain ⟨i,k,l,hi,hk,hl,e0,e1,e2,e3⟩ := orient h₀ h₁ h₂ h₃ (by simpa [hT])
  have he := tangent_flip hm hj h ha hy hb hi hk hl
  have si : (i:F)^2=1 := by rw [←Int.cast_pow,hi,Int.cast_one]
  have sk : (k:F)^2=1 := by rw [←Int.cast_pow,hk,Int.cast_one]
  have sl : (l:F)^2=1 := by rw [←Int.cast_pow,hl,Int.cast_one]
  rw [image_obs,e0,e1,e2,e3,←mul_assoc (i:F) i,←mul_assoc (k:F) k,←mul_assoc (l:F) l,
      ←sq,←sq,←sq,si,sk,sl,one_mul,one_mul,one_mul] at he
  rw [show (l:F)*(i*k*l*(a₃*T))=i*k*(a₃*T) by
        rw [show (l:F)*(i*k*l*(a₃*T))=l^2*(i*k*(a₃*T)) by ring,sl,one_mul]] at he
  have eq : IsSquare (obs y a₀ a₁ a₂ a₃*((i:F)*k*T^2)) := by
    convert he using 1
    unfold obs lin
    ring
  have hh := (sqSign hi).2.mul (sqSign hk).2
  have hz := mul_ne_zero (mul_ne_zero (sqSign hi).1 (sqSign hk).1) (pow_ne_zero 2 hT)
  simpa [mul_div_cancel_right₀ _ hz] using eq.div (hh.mul (IsSquare.sq T))
end A062693Local.Tower

/- The obstruction from one vanishing coordinate and three nonzero coordinates. -/
namespace A062693Local.Tower
open Higher (V dot)
open Extra (FiltQR filtQR_ok)
def Cert (δ:L) (y:V L) (u v:ℤ) (e:L →+* F) (a b c d:F) : Prop :=
    Anorm (co δ) ∧ Bnorm y u v ∧ dot (co δ) y y=0 ∧ e δ=0 ∧
    (a≠0 ∨ b≠0) ∧ (a=0 ∨ b=0 ∨ c=0 ∨ d=0) ∧
    a^2=S0 δ*(S0 κ-e κ) ∧ b^2=S1 δ*(S1 κ-e κ) ∧
    c^2=S2 δ*(S2 κ-e κ) ∧ d^2=S3 δ*(S3 κ-e κ) ∧
    ¬FiltQR q (obs y a b c d).val
instance (δ:L) (y:V L) (u v:ℤ) (e:L →+* F) (a b c d:F) :
    Decidable (Cert δ y u v e a b c d) := by
  unfold Cert Anorm Bnorm;infer_instance
def Ban (δ:L) := ∀ m b j:ℤ, ∀ S:L, IsCoprime m b → (j=1 ∨ j= -1) → Link m b j δ S → False
lemma ban {δ:L} (y:V L) (u v:ℤ) (e:L →+* F) (a b c d:F)
    (hc:Cert δ y u v e a b c d) : Ban δ := by
  intro m t j S hm hj h
  obtain ⟨ha,hy,hb,he,hp,hn,h₀,h₁,h₂,h₃,hq⟩ := hc
  have hz := ev_link e h
  rw [he,mul_zero,zero_mul] at hz
  replace hz := (mul_eq_zero.mp hz).resolve_left (by decide)
  have ht : (t:F)≠0 := by
    intro h₀
    apply coprime_nonzero hm (A:=F)
    exact ⟨by simpa [h₀] using hz,h₀⟩
  have hj₁ : (j:F)^2=1 := by rcases hj with rfl|rfl <;> decide
  have hj₀ : (j:F)≠0 := by intro h;rw [h,zero_pow (by decide)] at hj₁;exact zero_ne_one hj₁
  let r := (j:F)*6*t
  have hr : r≠0 := mul_ne_zero (mul_ne_zero hj₀ (by decide)) ht
  have aux (f:L →+* F) (x:F) (hx:x^2=f δ*(f κ-e κ)) :
      f (δ*S)^2=x^2*r := by
    have he := ev_link f h
    have ht : (j:F)*(f δ*(f S)^2)=6*((f κ-e κ)*t) := by linear_combination 6*hz-he
    rw [map_mul,hx]
    unfold r
    linear_combination (j:F)*f δ*ht-(f δ)^2*(f S)^2*hj₁
  obtain ⟨T,hT⟩ : ∃ T:F,T^2=r := by
    have hs (f:L →+* F) (x:F) (hx:x^2=f δ*(f κ-e κ)) (h₀:x≠0) : ∃ T:F,T^2=r := by
      refine ⟨f (δ*S)/x,?_⟩
      rw [div_pow,aux f x hx,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 h₀)]
    exact hp.elim (hs _ _ h₀) (hs _ _ h₁)
  have hT' : T≠0 := by intro he;rw [←hT,he,zero_pow (by decide)] at hr;contradiction
  apply hq
  rw [filtQR_ok,ZMod.natCast_zmod_val]
  apply oriented hm hj h ha hy hb hT' _ _ _ _ hn
  · rw [mul_pow,hT];exact aux _ _ h₀
  · rw [mul_pow,hT];exact aux _ _ h₁
  · rw [mul_pow,hT];exact aux _ _ h₂
  · rw [mul_pow,hT];exact aux _ _ h₃
end A062693Local.Tower

namespace A062693Local.Tower
open Higher (V dot)
set_option maxHeartbeats 1000000 in
lemma ban00 : Ban (bi 1 (-1) 0 (-3)) :=
  ban ⟨bi 8 10 6 2,bi 4 10 6 6,bi (-8) (-4) 6 2⟩ 314 24 S1 549 0 2475 1930
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban05 : Ban (bi (-18) (-10) (-7) (-6)) :=
  ban ⟨bi (-4) (-2) 10 (-4),bi 4 0 (-6) 4,bi 6 0 (-4) (-2)⟩ 176 210 S1 1103 0 204 1087
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban10 : Ban (bi 1 (-1) 0 3) :=
  ban ⟨bi (-12) 1 0 (-3),bi (-10) 1 (-6) (-1),bi (-6) (-3) 2 (-1)⟩ 176 210 S0 0 940 2243 2036
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban15 : Ban (bi 18 8 5 6) :=
  ban ⟨bi 2 (-5) 4 1,bi (-8) 13 2 1,bi 10 9 8 3⟩ (-157) (-12) S0 0 311 186 2110
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban20 : Ban (bi 1 1 0 3) :=
  ban ⟨bi 6 2 4 2,bi 4 12 (-2) 6,bi (-8) (-6) 2 4⟩ 413 (-3) S3 505 1872 307 0
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban25 : Ban (bi 22 12 9 8) :=
  ban ⟨bi 12 (-7) 2 1,bi 10 (-13) 0 (-3),bi 12 9 10 5⟩ (-88) (-105) S3 1076 829 311 0
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban30 : Ban (bi 1 1 0 (-3)) :=
  ban ⟨bi (-2) (-3) (-6) (-1),bi 10 1 6 (-1),bi 0 (-3) 4 3⟩ 176 210 S2 232 582 0 811
    (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma ban35 : Ban (bi (-14) (-6) (-3) (-4)) :=
  ban ⟨bi (-8) 3 6 (-5),bi 2 9 12 (-1),bi (-22) (-15) (-8) (-5)⟩ (-157) (-12) S2 1272 1446 0 1103
    (by decide +kernel)
end A062693Local.Tower

/- Real sign bounds for the remaining conjugates. -/
namespace A062693Local.Tower
open Higher (V dot)
def Pos (x:L) := |x.re.im|+|x.im.re|+|x.im.im| <
  10000*x.re.re+14142*x.re.im+17320*x.im.re+24494*x.im.im
lemma pos_ev {r s:ℝ} (hr:r^2=2) (hs:s^2=3) (hr':0 ≤ r) (hs':0 ≤ s)
    {x:L} (hp:Pos x) : 0<ev hr hs x := by
  have est (a:ℤ) (t k:ℝ) (h:k-1≤10000*t) (h':10000*t ≤ k+1) :
      k*a-|(a:ℝ)| ≤10000*t*a := by
    rcases le_total 0 (a:ℝ) with ha|ha
    · rw [abs_of_nonneg ha];linear_combination mul_le_mul_of_nonneg_right h ha
    rw [abs_of_nonpos ha];linear_combination mul_le_mul_of_nonpos_right h' ha
  have h₁ := est x.re.im r 14142 (by nlinarith) (by nlinarith)
  have h₂ := est x.im.re s 17320 (by nlinarith) (by nlinarith)
  have h₆ : (r*s)^2=6 := by rw [mul_pow,hr,hs];norm_num
  have h₀ := mul_nonneg hr' hs'
  have h₃ := est x.im.im (r*s) 24494 (by nlinarith only [h₆,h₀]) (by nlinarith only [h₆,h₀])
  unfold Pos at hp
  have h := (Int.cast_lt (R:=ℝ)).mpr hp
  push_cast at h
  simp only [ev_eq,val_eq]
  linarith only [h₁,h₂,h₃,h]
def AllPos (d:L) (e:L →+* L) (a:L) := absN (e (κ-sy κ))=2304 ∧
  Pos (a*e (co d).x) ∧ Pos (a*e (co d).y) ∧ Pos (a*e (co d).z)
instance (d:L) (e:L →+* L) (a:L) : Decidable (AllPos d e a) := by
  unfold AllPos Pos;infer_instance
lemma realBan {d:L} (e:L →+* L) (a:L) (hp:AllPos d e a) : Ban d := by
  intro m b j S hm hj h
  have hr : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
  let t := ev hr hs
  let u := t.comp e
  have hn : u (κ-sy κ)≠0 := by
    apply fromN hr hs
    rw [hp.1];norm_num
  have he := no_pair u (by norm_num) hn hm h
  have eq := congrArg u (iso hj h)
  simp only [dot,tri,map_zero,map_mul,map_add] at eq
  have aux (v:L) (hv:Pos (a*e v)) : 0<t a*u v := by
    have ht : 0<t (a*e v) := pos_ev hr hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hv
    rw [map_mul] at ht;exact ht
  have hx := aux _ hp.2.1
  have hy := aux _ hp.2.2.1
  have hz := aux _ hp.2.2.2
  have e0 : t a*u (co d).x*(u S)^2+t a*u (co d).y*(u (sy S))^2+
      t a*u (co d).z*(u (sx S))^2=0 := by linear_combination t a*eq
  have x0 := mul_nonneg hx.le (sq_nonneg (u S))
  have y0 := mul_nonneg hy.le (sq_nonneg (u (sy S)))
  have z0 := mul_nonneg hz.le (sq_nonneg (u (sx S)))
  apply he
  constructor
  · apply sq_eq_zero_iff.mp
    exact (mul_eq_zero.mp (show t a*u (co d).x*(u S)^2=0 by linarith only [x0,y0,z0,e0])).resolve_left hx.ne'
  apply sq_eq_zero_iff.mp
  exact (mul_eq_zero.mp (show t a*u (co d).y*(u (sy S))^2=0 by linarith only [x0,y0,z0,e0])).resolve_left hy.ne'
end A062693Local.Tower

namespace A062693Local.Tower
open OMA.S_oeis_a062693
open Extra (upperOmit)
lemma ban01 : Ban (bi (-1) 0 (-6) (-3)) := realBan sy (-1) (by decide +kernel)
lemma ban04 : Ban (bi (-2) (-8) (-5) (-1)) := realBan (RingHom.id L) 1 (by decide +kernel)
lemma ban11 : Ban (bi (-1) 0 6 3) := realBan sy 1 (by decide +kernel)
lemma ban14 : Ban (bi (-2) 10 7 (-1)) := realBan (RingHom.id L) (-1) (by decide +kernel)
lemma ban21 : Ban (bi 3 2 6 3) := realBan sy 1 (by decide +kernel)
lemma ban24 : Ban (bi 2 10 7 1) := realBan (RingHom.id L) (-1) (by decide +kernel)
lemma ban31 : Ban (bi 3 2 (-6) (-3)) := realBan sy (-1) (by decide +kernel)
lemma ban34 : Ban (bi 2 (-8) (-5) 1) := realBan (RingHom.id L) 1 (by decide +kernel)
set_option maxHeartbeats 1000000 in
lemma banAll : ∀ d∈data, Ban d := by
  rw [show data=[bi 1 (-1) 0 (-3),
        bi (-18) (-10) (-7) (-6),
        bi (-1) 0 (-6) (-3),
        bi (-2) (-8) (-5) (-1),
        bi 1 (-1) 0 3,
        bi 18 8 5 6,
        bi (-1) 0 6 3,
        bi (-2) 10 7 (-1),
        bi 1 1 0 3,
        bi 22 12 9 8,
        bi 3 2 6 3,
        bi 2 10 7 1,
        bi 1 1 0 (-3),
        bi (-14) (-6) (-3) (-4),
        bi 3 2 (-6) (-3),
        bi 2 (-8) (-5) 1] by decide +kernel]
  simp only [List.forall_mem_cons]
  exact ⟨ban00,ban05,ban01,ban04,ban10,ban15,ban11,ban14,ban20,ban25,ban21,ban24,ban30,ban35,ban31,ban34,by simp⟩
lemma fail : ¬Sol 15558 2 3 := by
  intro sol
  obtain ⟨m,b,t,hc,ho,hp,hn⟩ := input sol
  obtain ⟨d,S,j,hd,hj,h⟩ := rep (primX hc ho) hp hn
  exact banAll d hd m b j S hc hj h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem rank15558 : Module.finrank ℤ (curve 15558).Point < 3 := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  exact lt_of_le_of_lt (upperOmit (n:=15558) (by decide +kernel) (ps:=[2,3,2593])
    (by decide +kernel) (by decide +kernel) true 2 3 (by decide +kernel) fail) (by decide +kernel)
end A062693Local.Tower
theorem OMA.solution : type_of% @OMA.S_oeis_a062693.main :=
  A062693Local.Last.reduction1 A062693Local.Tower.rank15558.ne


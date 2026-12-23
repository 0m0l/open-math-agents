import OMAReductions.R_mo_80550_R2
import Mathlib

/-
# Short intervals in a single Pascal row

Credit for the statement goes to @max-otc and for the parent reduction
to @bigdegenenergy. We use the product coordinates in the first
reduction, the curvature idea in that file, and the large-prime argument
from @mariebks in PR 259559, inspired by @PianothShaveck's valuations.

Put P(w,t)=(t+1)...(t+w), X=t+w, Y=s+w and q=w/gcd(w,v).
A collision, reflected if necessary, has t<s and i<r. The outer
quotient P(w,s)/P(w,t) is a rational qth power. A positive valuation
difference forces a multiple of p^q in the upper interval by Kummer's
carry formula. For K^(q+1) ≤ Y < (K+1)^(q+1) and w ≤ K^q this gives
at most 4K primes in the reduced numerator. The main point is a short
interval count for the bases with the same cofactor. Combining this
with midpoint and endpoint comparisons gives n^q ≤ (7 b w)^(q+1)
in the near window, where b is the number of bits of Y.

When q ≥ 3 the near window Y < 2X is forced unconditionally. For
q = 2 a far exception must have Y < 2^60. We reduce the exclusion of
those exceptions to H3, a finite prime-gap bound from Table 8 of
Oliveira e Silva, Herzog and Pardi (Math. Comp. 83, 2014). H3 is an
explicit open Lean obligation. A separate integer certificate covers
Y < 5000. We also exclude the simultaneous unit offsets for q = 2
without any gap assumption by descent to odd Fibonacci squares.
The two near-window noncoincidences remain open.
-/

namespace OMA.R_mo_80550_R2_H2_R1

open Finset

/-- The square case, after cancelling the exponent v. -/
def H1 : Prop :=
  ∀ i v r t s : ℕ, 0 < i → 0 < v → i < r → t < s →
  let w := i+v+r
  let n := t+w+s
  let b := Nat.log 2 (s+w)+1
  let P (m z : ℕ) := ∏ j ∈ range m, (z+j+1)
  w = 2*v → (s ≠ t+1 ∨ r ≠ i+1) →
  n^2 ≤ (7*b*w)^3 → (r-i)^2*n ≤ (7*w)^2 →
  s+w < 2*(t+w) → 4*(t+w) < w^2 →
  4*(r-i)*(s+1)*(t+w) ≤ (s-t)*(w-1+(r-i))^2 →
  (∀ p : ℕ, p.Prime → p ≤ s+w → min w (s-t) ≤ s+w-p) →
  (∀ p : ℕ, p.Prime → p ≤ s+r+v → min v (s-t+(r-i)) ≤ s+r+v-p) →
  (∀ p : ℕ, p.Prime → w ≤ p → (P w s).factorization p = (P w t).factorization p) →
  (∀ p : ℕ, p.Prime →
    let l := min w (s-t)
    let z := t+max w (s-t)
    2 ∣ (P l z).factorization p - (P l t).factorization p ∧
    2 ∣ (P l t).factorization p - (P l z).factorization p) →
  P w t * P v (s+r)^2 ≠ P w s * P v (t+i)^2

/-- Higher exponents. Even when q=3 the new exponent on w in the
row bound is 4/3 up to a logarithm. -/
def H2 : Prop :=
  ∀ i v r t s : ℕ, 0 < i → 0 < v → i < r → t < s →
  let w := i+v+r
  let n := t+w+s
  let b := Nat.log 2 (s+w)+1
  let P (m z : ℕ) := ∏ j ∈ range m, (z+j+1)
  let q := w/w.gcd v
  3 ≤ q → 2^q ≤ s+w → q < w →
  n^q ≤ (7*b*w)^(q+1) → (r-i)^3*n^2 ≤ (10*w)^3 →
  s+w < 2*(t+w) → 4*(t+w) < w^2 →
  4*(r-i)*(s+1)*(t+w) ≤ (s-t)*(w-1+(r-i))^2 →
  (∀ p : ℕ, p.Prime → p ≤ s+w → min w (s-t) ≤ s+w-p) →
  (∀ p : ℕ, p.Prime → p ≤ s+r+v → min v (s-t+(r-i)) ≤ s+r+v-p) →
  (∀ p : ℕ, p.Prime → w ≤ p → (P w s).factorization p = (P w t).factorization p) →
  (∀ p : ℕ, p.Prime →
    let l := min w (s-t)
    let z := t+max w (s-t)
    q ∣ (P l z).factorization p - (P l t).factorization p ∧
    q ∣ (P l t).factorization p - (P l z).factorization p) →
  P w t ^ v * P v (s+r)^w ≠ P w s ^ v * P v (t+i)^w

/-- A finite prime-gap certificate would close this step independently
of the two Diophantine questions. See Table 8 in
https://doi.org/10.1090/S0025-5718-2013-02787-1 . -/
def H3 : Prop :=
  ∀ Y : ℕ, 5000 ≤ Y → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476

/- Common arithmetic identities for consecutive products. -/
lemma band_pos (w t : ℕ) : 0 < ∏ j ∈ range w, (t+j+1) :=
  prod_pos (fun _ _ => Nat.succ_pos _)

lemma band_choose (w t : ℕ) : (∏ j ∈ range w, (t+j+1)) = w.factorial*(t+w).choose w := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl (fun i _ => by omega)

lemma band_mul (w t : ℕ) : t.factorial * (∏ j ∈ range w, (t+j+1)) = (t+w).factorial := by
  rw [band_choose]
  have h := Nat.choose_mul_factorial_mul_factorial (show w ≤ t+w by omega)
  rw [show t+w-w=t by omega] at h
  exact (by rw [← h];ring)

lemma row_identity (t w s : ℕ) :
    let P (n u : ℕ) := ∏ k ∈ range n, (u+k+1)
    (t+w+s).choose t * P w s=(t+w+s).choose (t+w)*P w t := by
  intro P
  have a := Nat.choose_mul_factorial_mul_factorial (show t ≤ t+w+s by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show t+w ≤ t+w+s by omega)
  rw [show t+w+s-t=s+w by omega,← band_mul] at a
  rw [show t+w+s-(t+w)=s by omega,← band_mul] at b
  apply Nat.mul_right_cancel (show 0 < t.factorial*s.factorial by positivity)
  unfold P
  calc
    _ = (t+w+s).factorial := by rw [← a];ring
    _ = _ := by rw [← b];ring

lemma products_of_nested {i r v w s t : ℕ} (hw : w = i+v+r)
    (e : (t+w+s).choose t ^ v * (t+w+s).choose (t+i+v) ^ w =
      (t+w+s).choose (t+i) ^ w * (t+w+s).choose (t+w) ^ v) :
    let P (n u : ℕ) := ∏ k ∈ range n, (u+k+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w := by
  intro P
  let n := t+w+s
  have h₁ : n.choose t * P w s=n.choose (t+w)*P w t := row_identity t w s
  have h₂ : n.choose (t+i) * P v (s+r)=n.choose (t+i+v)*P v (t+i) := by
    rw [show n=t+i+v+(s+r) by unfold n;omega]
    exact row_identity _ _ _
  have cp : 0 < n.choose (t+w) := Nat.choose_pos (by unfold n;omega)
  have cq : 0 < n.choose (t+i) := Nat.choose_pos (by unfold n;omega)
  have h₃ := congrArg (fun a => a^v) h₁
  have h₄ := congrArg (fun a => a^w) h₂
  simp only [mul_pow] at h₃ h₄
  have last : 0 < n.choose (t+w)^v * n.choose (t+i)^w := by positivity
  apply Nat.mul_left_cancel last
  calc
    _ = n.choose (t+i)^w * (P v (s+r))^w * (n.choose (t+w)^v * (P w t)^v) := by ring
    _ = (n.choose (t+i+v)^w * (P v (t+i))^w) * (n.choose t ^ v * (P w s)^v) := by rw [h₄,← h₃]
    _ = _ := by
      have r : n.choose t^v*n.choose (t+i+v)^w = n.choose (t+i)^w*n.choose (t+w)^v := e
      rw [show n.choose (t+i+v)^w * P v (t+i)^w * (n.choose t^v * P w s^v) =
        n.choose t^v*n.choose (t+i+v)^w * (P w s^v * P v (t+i)^w) by ring,r]
      ring

lemma normal_form (n a b c d : ℕ) (ac : a<c) (cd : c<d) (db : d<b) (bn : b≤n)
    (notmid : a+b≠n)
    (eq : n.choose a ^ (d-c)*n.choose d ^ (b-a)=n.choose c ^ (b-a)*n.choose b ^ (d-c)) :
    let P (m x : ℕ) := ∏ k ∈ range m, (x+k+1)
    ∃ i r s t : ℕ, 0 < i ∧ 0 < r ∧ t<s ∧ b-a=i+(d-c)+r ∧ n=t+(b-a)+s ∧
      P (b-a) t ^ (d-c) * P (d-c) (s+r)^(b-a) =
        P (b-a) s ^ (d-c) * P (d-c) (t+i)^(b-a) := by
  intro P
  have e : P (b-a) a ^ (d-c)*P (d-c) (n-b+(b-d))^(b-a)=
      P (b-a) (n-b) ^ (d-c)*P (d-c) (a+(c-a))^(b-a) := by
    apply products_of_nested (by omega)
    rw [show a+(b-a)+(n-b)=n by omega,show a+(c-a)+(d-c)=d by omega,
      show a+(c-a)=c by omega,show a+(b-a)=b by omega]
    exact eq
  rcases lt_or_gt_of_ne notmid with h|h
  · exact ⟨c-a,b-d,n-b,a,by omega,by omega,by omega,by omega,by omega,e⟩
  · exact ⟨b-d,c-a,a,n-b,by omega,by omega,by omega,by omega,by omega,e.symm⟩

/- The logarithmic comparison is adapted from the first reduction of
the same problem, originally supplied in PR 120702. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4eea16f3eaf1e05c4c195972e17459e43e859dc2/reductions/mo-80550.R1.lean (via LTS Wiki)
lemma slope_symmetric_log {A u v : ℝ} (hu : 0<u) (huv : u<v) (hv : v<A) :
      (Real.log (A+u)-Real.log (A-u))/u < (Real.log (A+v)-Real.log (A-v))/v := by
    let F (x:ℝ) := Real.log (A+x)-Real.log (A-x)
    have ha : 0<A := by linarith
    have der (x : ℝ) (hx : x∈Set.Ico 0 A) : HasDerivAt F (2*A/(A^2-x^2)) x := by
      have hx1 : 0<A+x := by linarith [hx.1]
      have hx2 : 0<A-x := by linarith [hx.2]
      have hz : A^2-x^2≠0 := by nlinarith [mul_pos hx1 hx2]
      have h1 := (((hasDerivAt_const x A).add (hasDerivAt_id x)).log hx1.ne').sub
        (((hasDerivAt_const x A).sub (hasDerivAt_id x)).log hx2.ne')
      have hs : 2*A/(A^2-x^2) = (0+1)/(A+x)-(0-1)/(A-x) := by
        field_simp
        ring
      rw [hs]
      exact h1
    have convexF : StrictConvexOn ℝ (Set.Ico 0 A) F := by
      apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico ..)
      · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
      · intro a ha' b hb' hab
        have h1 := interior_subset ha'
        have h2 := interior_subset hb'
        rw [(der a h1).deriv,(der b h2).deriv]
        apply div_lt_div_of_pos_left (by positivity)
        · nlinarith [mul_pos (by linarith [h2.1] : 0<A+b) (by linarith [h2.2] : 0<A-b)]
        · nlinarith [mul_pos (by linarith [h1.1] : 0<a+b) (sub_pos.mpr hab)]
    have h := convexF.slope_strict_mono_adjacent (x := 0) (y := u) (z := v)
      (show (0:ℝ)∈Set.Ico 0 A from ⟨le_rfl,ha⟩) (show v∈Set.Ico 0 A from ⟨by linarith,hv⟩) hu huv
    simp only [F,add_zero,sub_zero,sub_self] at h
    rw [div_lt_div_iff₀ hu (sub_pos.mpr huv)] at h
    exact (div_lt_div_iff₀ hu (by linarith)).mpr (by linarith)

lemma endpoint_ratio_lt (x : ℝ) (hx : 0<x) {i v w : ℕ} (hv : 0<v) (hvw : v<w)
      (hmid : w≤2*i+v) :
      ((x+i+v)/(x+i))^w < ((x+w)/x)^v := by
    let A := x+(w:ℝ)/2
    have v' : (0:ℝ)<v := by exact_mod_cast hv
    have w' : (v:ℝ)<w := by exact_mod_cast hvw
    have mid : (w:ℝ)≤2*i+v := by exact_mod_cast hmid
    have h := slope_symmetric_log (A:=A) (u:=(v:ℝ)/2) (v:=(w:ℝ)/2) (by linarith) (by linarith) (by dsimp [A]; linarith)
    have ha0 : 0 < A-v/2 := by dsimp [A]; linarith
    have ha1 : 0 < A+v/2 := by dsimp [A]; linarith
    have hxi : 0 < x+i := by positivity
    have hxi' : 0 < x+i+v := by positivity
    have hxw : 0 < x+w := by positivity
    have hvw' : (0:ℝ)<w := by linarith
    rw [show A+(w:ℝ)/2=x+w by dsimp [A]; ring,show A-(w:ℝ)/2=x by dsimp [A]; ring,
      div_lt_div_iff₀ (by linarith : (0:ℝ)<v/2) (by linarith : (0:ℝ)<w/2)] at h
    have ratio : (x+i+v)/(x+i) ≤ (A+v/2)/(A-v/2) := by
      apply (div_le_div_iff₀ hxi ha0).mpr
      dsimp [A]
      nlinarith [mul_nonneg (show (0:ℝ)≤v by linarith) (show (0:ℝ)≤2*i+v-w by linarith)]
    have logR := Real.log_le_log (div_pos hxi' hxi) ratio
    rw [Real.log_div ha1.ne' ha0.ne'] at logR
    apply (Real.log_lt_log_iff (pow_pos (div_pos hxi' hxi) _) (pow_pos (div_pos hxw hx) _)).mp
    rw [Real.log_pow, Real.log_pow,Real.log_div hxw.ne' hx.ne']
    nlinarith [mul_le_mul_of_nonneg_left logR hvw'.le]

lemma natural_slope (x i v w : ℕ) (hx : 0<x) (hv : 0<v) (hvw : v<w)
    (hmid : w≤2*i+v) :
    (x+i+v)^w * x^v < (x+w)^v * (x+i)^w := by
  have a := endpoint_ratio_lt (i:=i) (x:ℝ) (by positivity) hv hvw hmid
  rw [div_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at a
  exact_mod_cast a

lemma exchange_band (t w h : ℕ) :
    let P (n u : ℕ) := ∏ j ∈ range n, (u+j+1)
    P w (t+h) * P h t=P h (t+w) * P w t := by
  intro P
  have step (x y : ℕ) : P (x+y) t=P x t*P y (t+x) := by
    simp only [P,prod_range_add,Nat.add_assoc]
  rw [mul_comm,← step,mul_comm (P h _),← step,Nat.add_comm h w]

lemma orient {i r v w t s : ℕ} (hw : w=i+v+r)
    (hi : 0 < i) (hr : 0 < r) (hv : 0<v) (lt : t < s) :
    let P (n u : ℕ) := ∏ j ∈ range n, (u+j+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w → i < r := by
  intro P eq
  by_contra! bad
  let h := s-t
  have sh : s=t+h := by unfold h;omega
  have pos : 0 < h := by unfold h;omega
  have e : P h (t+i+v)^w * P h t^v < P h (t+w)^v * P h (t+i)^w := by
    unfold P
    rw [← prod_pow,← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_lt_prod_of_nonempty _ _ (nonempty_range_iff.mpr pos.ne')
    · intro j _
      positivity
    · intro j _
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        natural_slope (t+j+1) i v w (by omega) hv (by omega) (by omega)
  have z : P v (s+r) ≤ P v (s+i) := by
    exact prod_le_prod' (fun j _ => by omega)
  have a : P w s * P h t=P h (t+w) * P w t := by
    rw [sh]
    exact exchange_band t w h
  have b : P v (s+i)*P h (t+i)=P h (t+i+v)*P v (t+i) := by
    rw [show s+i=t+i+h by omega]
    exact exchange_band (t+i) v h
  have pn (a b) : 0<P a b := band_pos a b
  have l : P w t^v * P v (s+i)^w < P w s^v * P v (t+i)^w := by
    suffices P w t^v * P v (s+i)^w * (P h (t+i)^w * P h t^v) <
        P w s^v * P v (t+i)^w * (P h (t+i)^w * P h t^v) from Nat.lt_of_mul_lt_mul_right this
    calc
      _ = P w t^v * (P v (s+i)*P h (t+i))^w * P h t^v := by ring
      _ = (P h (t+i+v)^w * P h t^v)*(P w t^v * P v (t+i)^w) := by rw [b];ring
      _ < (P h (t+w)^v * P h (t+i)^w)*(P w t^v * P v (t+i)^w) :=
        Nat.mul_lt_mul_of_pos_right e (Nat.mul_pos (pow_pos (pn _ _) _) (pow_pos (pn _ _) _))
      _ = (P h (t+w)*P w t)^v * P v (t+i)^w * P h (t+i)^w := by ring
      _ = _ := by rw [← a];ring
  exact (Nat.mul_le_mul_left (P w t ^ v) (Nat.pow_le_pow_left z w)).not_gt (l.trans_eq eq.symm)

/- The geometric mean of the ratios lies between the ratio at the
midpoint and the geometric mean of the two endpoint ratios. -/
lemma outside_pair (x y j k : ℕ) (h : x ≤ y) :
    (y+j+1)*(y+k+1)*((x+1)*(x+(j+k+1))) ≤
    (x+j+1)*(x+k+1)*((y+1)*(y+(j+k+1))) := by
  have a : (x+1)*(x+(j+k+1)) ≤ (y+1)*(y+(j+k+1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  linarith only [Nat.mul_le_mul_right (j*k) a]

lemma inside_pair (x y j k : ℕ) (h : x ≤ y) :
    (x+j+1)*(x+k+1)*(2*y+(j+k+1)+1)^2 ≤
    (y+j+1)*(y+k+1)*(2*x+(j+k+1)+1)^2 := by
  have a := Nat.pow_le_pow_left
    (show 2*x+(j+k+1)+1 ≤ 2*y+(j+k+1)+1 by omega) 2
  have z : (j:ℤ)^2 + k^2 ≥ 2*(j:ℤ)*k := by nlinarith [sq_nonneg ((j:ℤ)-k)]
  have g : 2*j*k ≤ j^2+k^2 := by exact_mod_cast z
  have diff := sub_nonneg.mpr (show (2:ℤ)*j*k ≤ (j:ℤ)^2+k^2 by exact_mod_cast g)
  have t : ((2:ℤ)*x+(j+k+1)+1)^2 ≤ (2*y+((j:ℤ)+k+1)+1)^2 := by exact_mod_cast a
  zify
  linarith only [mul_nonneg (sub_nonneg.mpr t) diff]

lemma prod_opp (w x : ℕ) :
    (∏ j ∈ range w, (x+j+1))^2 = ∏ j ∈ range w, ((x+j+1)*(x+(w-1-j)+1)) := by
  rw [prod_mul_distrib,prod_range_reflect (fun i => x+i+1) w,sq]

lemma mean_bounds (m x y : ℕ) (lt : x ≤ y) :
    let P (n u : ℕ) := ∏ k ∈ range n, (u+k+1)
    (P m y)^2*((x+1)*(x+m))^m ≤ (P m x)^2*((y+1)*(y+m))^m ∧
    (P m x)^2*((2*y+m+1)^2)^m ≤ (P m y)^2*((2*x+m+1)^2)^m := by
  intro P
  have paired (u) : (P m u)^2 = ∏ j ∈ range m, ((u+j+1)*(u+(m-1-j)+1)) := prod_opp m u
  have n (z : ℕ) : z^m=∏ _i ∈ range m,z := by simp
  rw [paired x,paired y,n ((x+1)*(x+m)),n ((y+1)*(y+m)),n ((2*y+m+1)^2),
    n ((2*x+m+1)^2),← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  constructor
  · apply prod_le_prod'
    intro j hj
    have z := mem_range.mp hj
    have h := outside_pair x y j (m-1-j) lt
    rwa [show j+(m-1-j)+1=m by omega] at h
  · apply prod_le_prod'
    intro j hj
    have z := mem_range.mp hj
    have h := inside_pair x y j (m-1-j) lt
    rwa [show j+(m-1-j)+1=m by omega] at h

lemma sandwich {A B C D X Y U V w v : ℕ} (pw : 0 < w) (pv : 0 < v)
    (pb : 0 < B) (pc : 0 < C)
    (e : A^v * D^w=B^v * C^w)
    (a : B^2 * X^w ≤ A^2 * Y^w)
    (b : C^2 * U^v ≤ D^2 * V^v) :
    X*U ≤ Y*V := by
  have eq := Nat.mul_le_mul (Nat.pow_le_pow_left a v) (Nat.pow_le_pow_left b w)
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos pw pv).ne').mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (B^v*C^w)^2 by positivity)
  calc
    _ = (B^2 * X^w)^v * (C^2 * U^v)^w := by ring
    _ ≤ (A^2 * Y^w)^v * (D^2 * V^v)^w := eq
    _ = _ := by rw [← e];ring

/-- Endpoint bound for the difference between the two margins.
The real-valued mean comparison disappears after cross multiplication. -/
lemma curvature {w t s : ℕ} (lt : t < s)
    (e : ((t+1)*(t+w))*(2*s+w+2)^2 ≤ ((s+1)*(s+w))*(2*t+w)^2) :
    4*(s+1)*(t+w) ≤ (s-t)*w^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s+t+w+1 by omega)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [Nat.add_sub_cancel_left]
  linarith only [e]

lemma collision_geometry {i r v w t s : ℕ} (hw : w=i+v+r)
    (hi : 0 < i) (hr : 0 < r) (hv : 0 < v) (lt : t < s) :
    let P (n u : ℕ) := ∏ j ∈ range n, (u+j+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    i < r ∧ 4*(s+1)*(t+w) ≤ (s-t)*w^2 ∧ 4*(t+w)<w^2 := by
  intro P eq
  have ir := orient hw hi hr hv lt eq
  have h : t+i ≤ s+r := by omega
  have a := (mean_bounds w t s lt.le).1
  have b := (mean_bounds v (t+i) (s+r) h).2
  have e : (t+1)*(t+w)*(2*(s+r)+v+1)^2 ≤ (s+1)*(s+w)*(2*(t+i)+v+1)^2 :=
    sandwich (B:=P w s) (C:=P v (t+i)) (by omega : 0 < w) hv
      (band_pos _ _) (band_pos _ _) eq a b
  have lower : 2*s+w+2≤2*(s+r)+v+1 := by omega
  have upper : 2*(t+i)+v+1≤2*t+w := by omega
  have g := curvature lt (le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 2))
    (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2))))
  refine ⟨ir,g,?_⟩
  have bound := Nat.mul_lt_mul_of_pos_right (show s-t < s+1 by omega)
    (by have : 0 < w := by omega
        positivity : 0 < w^2)
  exact Nat.lt_of_mul_lt_mul_left ((show (s+1)*(4*(t+w))=4*(s+1)*(t+w) by ring).trans_lt (g.trans_lt bound))

/-- Retaining the whole margin difference rather than rounding it to one. -/
lemma exact_gap (w t h δ : ℕ) (hw : 0 < w) (hδ : δ ≤ w)
    (e : (t+1)*(t+w)*(2*(t+h)+w+1+δ)^2 ≤
      (t+h+1)*(t+h+w)*(2*t+w+1-δ)^2) :
    4*δ*(t+h+1)*(t+w) ≤ h*(w-1+δ)^2 := by
  have h₁ : 1 ≤ w := hw
  have h₂ : δ ≤ 2*t+w+1 := by omega
  zify [h₁,h₂] at e ⊢
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < h+2*t+w+1)
  linarith only [e]

lemma margin_scale {i r v w t s : ℕ} (hw : w=i+v+r) (hir : i < r)
    (hv : 0 < v) (lt : t < s) :
    let P (n u : ℕ) := ∏ j ∈ range n, (u+j+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    4*(r-i)*(s+1)*(t+w) ≤ (s-t)*(w-1+(r-i))^2 ∧
      (r-i)*(s+1)*(t+w) ≤ (s-t)*w^2 := by
  intro P eq
  have h : t+i ≤ s+r := by omega
  have a := (mean_bounds w t s lt.le).1
  have b := (mean_bounds v (t+i) (s+r) h).2
  have e : (t+1)*(t+w)*(2*(s+r)+v+1)^2 ≤ (s+1)*(s+w)*(2*(t+i)+v+1)^2 :=
    sandwich (B:=P w s) (C:=P v (t+i)) (by omega : 0 < w) hv
      (band_pos _ _) (band_pos _ _) eq a b
  have g := exact_gap w t (s-t) (r-i) (by omega) (by omega) (by
    rw [show t+(s-t)=s by omega,show 2*s+w+1+(r-i)=2*(s+r)+v+1 by omega,
      show 2*t+w+1-(r-i)=2*(t+i)+v+1 by omega]
    exact e)
  rw [show t+(s-t)=s by omega] at g
  refine ⟨g,?_⟩
  have bound := Nat.mul_le_mul_left (s-t) (Nat.pow_le_pow_left (by omega :
    w-1+(r-i) ≤ 2*w) 2)
  linarith only [g,bound]

/-- Multiplicity gaps of all primes are multiples of the reduced outer
width, including primes smaller than either margin. -/
lemma cancel_width {v w d : ℕ} (hw : 0 < w) (h : w ∣ v*d) :
    w / w.gcd v ∣ d := by
  have g : 0 < w.gcd v := Nat.gcd_pos_of_pos_left v hw
  have cop : (w / w.gcd v).Coprime (v / w.gcd v) := Nat.coprime_div_gcd_div_gcd g
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left g).mp
  rwa [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left w v),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right w v)]

lemma width_ge {w v : ℕ} (hv : 0 < v) (h : v<w) :
    2 ≤ w / w.gcd v ∧ (w / w.gcd v=2 ↔ w=2*v) := by
  let g := w.gcd v
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  have dv : g ∣ v := Nat.gcd_dvd_right _ _
  have dw : g ∣ w := Nat.gcd_dvd_left _ _
  have vg := Nat.le_of_dvd hv dv
  have ww : w/g*g=w := Nat.div_mul_cancel dw
  change 2 ≤ w/g ∧ (w/g=2 ↔ w=2*v)
  constructor
  · by_contra! lt
    have a := Nat.mul_le_mul_right g (by omega : w/g ≤ 1)
    omega
  constructor
  · intro he
    rw [he] at ww
    obtain ⟨t,ht⟩ := dv
    have : t < 2 := by nlinarith
    interval_cases t <;> simp_all
  · intro he
    have eq : g=v := Nat.gcd_eq_right (show v ∣ w by rw [he];simp)
    rw [eq,he,Nat.mul_div_cancel _ hv]

lemma gap_pow {w v t s i r p : ℕ} (hp : p.Prime) (hw : 0 < w) :
    let P (u x : ℕ) := ∏ k ∈ range u, (x+k+1)
    let d := (P w s).factorization p - (P w t).factorization p
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    w / w.gcd v ∣ d ∧ p^d ≤ s+w := by
  intro P d e
  have hv (n x) : P n x ≠ 0 := (band_pos _ _).ne'
  constructor
  · apply cancel_width hw
    by_cases diff : (P w t).factorization p ≤ (P w s).factorization p
    · have rel := congrArg (fun u : ℕ => u.factorization p) e
      rw [Nat.factorization_mul (pow_ne_zero _ (hv _ _)) (pow_ne_zero _ (hv _ _)),
          Nat.factorization_mul (pow_ne_zero _ (hv _ _)) (pow_ne_zero _ (hv _ _))] at rel
      simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at rel
      have c : v*(P w t).factorization p ≡ v*(P w s).factorization p [MOD w] := by
        have q := congrArg (fun u => u%w) rel
        simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using q
      unfold d
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left v diff)).mp c
    · simp [d,Nat.sub_eq_zero_of_le (le_of_not_ge diff)]
  · have small : d ≤ ((s+w).choose w).factorization p := by
      have step (x) : P w x=w.factorial*(x+w).choose w := band_choose _ _
      unfold d
      rw [step,step,Nat.factorization_mul w.factorial_ne_zero
        (Nat.choose_pos (Nat.le_add_left _ s)).ne',
        Nat.factorization_mul w.factorial_ne_zero
        (Nat.choose_pos (Nat.le_add_left _ t)).ne',
        Finsupp.add_apply,Finsupp.add_apply]
      omega
    exact (Nat.pow_le_pow_right hp.pos small).trans (Nat.pow_factorization_choose_le (by omega))

/-- Pick the largest prime-power unit in the reduced outer ratio.
Raising this unit to the reduced width still fits below the endpoint. -/
lemma root_lcm {A B q Y : ℕ} (ha : 0 < A) (hb : 0 < B) (lt : B < A)
    (pq : 0 < q) (law : ∀ p : ℕ, p.Prime →
      q ∣ A.factorization p - B.factorization p ∧
        p^(A.factorization p-B.factorization p) ≤ Y) :
    ∃ u : ℕ, 2 ≤ u ∧ u^q ≤ Y ∧ A ∣ B * u.lcmUpto^q := by
  let u := Nat.findGreatest (fun z => z^q ≤ Y) Y
  have any (x : ℕ) (h : x^q ≤ Y) : x ≤ u :=
    Nat.le_findGreatest ((Nat.le_self_pow pq.ne' x).trans h) h
  have good : u^q≤Y :=
    Nat.findGreatest_spec (P:=fun z => z^q≤Y) (Nat.zero_le Y) (by simp [pq.ne'])
  have bc : 0 < B*u.lcmUpto^q := Nat.mul_pos hb (pow_pos (Nat.lcmUpto_pos u) _)
  have dv : A ∣ B*u.lcmUpto^q := by
    apply (Nat.factorization_le_iff_dvd ha.ne' bc.ne').mp
    intro p
    by_cases hp : Nat.Prime p
    · obtain ⟨⟨k,eq⟩,size⟩ := law p hp
      rw [eq,Nat.mul_comm q k,pow_mul] at size
      have le := Nat.le_log_of_pow_le hp.one_lt (any _ size)
      rw [Nat.factorization_mul hb.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
        Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_lcmUpto _ hp]
      have t := Nat.mul_le_mul_left q le
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨u,?_,good,dv⟩
  have le := Nat.le_of_dvd bc dv
  by_contra! low
  have key : u.lcmUpto=1 := by
    rcases (show u=0 ∨ u=1 by omega) with h|h <;> rw [h] <;> decide
  rw [key,one_pow,mul_one] at le
  omega

lemma prime_jump {a b m p : ℕ} (hp : p.Prime) (hi : max b (a+m) < p)
    (lo : p ≤ b+m) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    (P m a).factorization p < (P m b).factorization p := by
  intro P
  have d : p ∣ P m b := by
    have i : p-b-1 ∈ range m := mem_range.mpr (by omega)
    have f := dvd_prod_of_mem (fun j => b+j+1) i
    rwa [show b+(p-b-1)+1=p by omega] at f
  have notdvd : ¬ p ∣ P m a := by
    intro h
    obtain ⟨j,hj,z⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hl := mem_range.mp hj
    have lb := Nat.le_of_dvd (by omega : 0 < a+j+1) z
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd notdvd]
  exact hp.factorization_pos_of_dvd (band_pos m b).ne' d

lemma inner_prime_jump {w v t s i r p : ℕ} (hv : 0 < v) (lt : v < w)
    (hp : p.Prime) (lo : max (s+r) (t+i+v) < p) (hi : p ≤ s+r+v) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w t^v * P v (s+r)^w = P w s^v * P v (t+i)^w →
    p^(w/w.gcd v) ≤ s+w := by
  intro P e
  have strict := prime_jump hp lo hi
  change (P v (t+i)).factorization p < (P v (s+r)).factorization p at strict
  have rel := congrArg (fun n : ℕ => n.factorization p) e
  have nz (a b) : P a b ≠ 0 := (band_pos a b).ne'
  rw [Nat.factorization_mul (pow_ne_zero _ (nz _ _)) (pow_ne_zero _ (nz _ _)),
    Nat.factorization_mul (pow_ne_zero _ (nz _ _)) (pow_ne_zero _ (nz _ _))] at rel
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at rel
  have pw : 0 < w := by omega
  have gain : (P w t).factorization p < (P w s).factorization p := by
    by_contra! h
    have a := Nat.mul_lt_mul_of_pos_left strict pw
    have b := Nat.mul_le_mul_left v h
    omega
  have key := gap_pow (i:=i) (r:=r) hp pw e
  exact (Nat.pow_le_pow_right hp.pos
    (Nat.le_of_dvd (Nat.sub_pos_of_lt gain) key.1)).trans key.2

lemma inner_free {w v t s i r : ℕ} (hv : 0 < v) (lt : v<w) (hw : w=i+v+r) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w t^v * P v (s+r)^w = P w s^v * P v (t+i)^w →
    ∀ p : ℕ, max (s+r) (t+i+v) < p → p ≤ s+r+v → ¬ p.Prime := by
  intro P e p lo hi hp
  have d := inner_prime_jump hv lt hp lo hi e
  have sq := (Nat.pow_le_pow_right hp.pos (width_ge hv lt).1).trans d
  have h : s+w < 2*p := by omega
  nlinarith [hp.two_le]

/-- Integral divisibility survives swapping the width and the
distance from the centre, which is useful in an exact finite search. -/
lemma equal_gap {A B C D p q : ℕ} (nzA : A ≠ 0) (nzB : B ≠ 0)
    (nzC : C ≠ 0) (nzD : D ≠ 0)
    (e : A*D=B*C) (h : q ∣ A.factorization p - B.factorization p) :
    q ∣ C.factorization p - D.factorization p := by
  have rel := congrArg (fun n : ℕ => n.factorization p) e
  rw [Nat.factorization_mul nzA nzD,Nat.factorization_mul nzB nzC,
    Finsupp.add_apply,Finsupp.add_apply] at rel
  rwa [show C.factorization p-D.factorization p=A.factorization p-B.factorization p by omega]

/-- A necessary condition used by the numerical search. The two blocks
can always be taken to have the shorter length. -/
lemma short_gaps {w v i r t s : ℕ} (pw : 0 < w) (lt : t < s) :
    let P (m z : ℕ) := ∏ j ∈ range m, (z+j+1)
    let l := min w (s-t)
    let z := t + max w (s-t)
    let q := w / w.gcd v
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    ∀ p : ℕ, Nat.Prime p →
      q ∣ (P l z).factorization p - (P l t).factorization p ∧
      q ∣ (P l t).factorization p - (P l z).factorization p := by
  intro P l z q e p hp
  have first := (gap_pow (w:=w) (v:=v) (i:=i) (r:=r) hp pw e).1
  have second := (gap_pow (w:=w) (v:=v) (i:=r) (r:=i) hp pw e.symm).1
  have nz (a b) : P a b ≠ 0 := (band_pos _ _).ne'
  by_cases le : w ≤ s-t
  · rw [show l=w by unfold l; omega,show z=s by unfold z; omega]
    exact ⟨first,second⟩
  have swap : P w s * P l t = P w t * P l z := by
    have E := exchange_band t w (s-t)
    rw [show l=s-t by unfold l; omega,show z=t+w by unfold z; omega, Nat.mul_comm (P w t)]
    rwa [show t+(s-t)=s by omega] at E
  constructor
  · exact equal_gap (nz _ _) (nz _ _) (nz _ _) (nz _ _) swap first
  · exact equal_gap (nz _ _) (nz _ _) (nz _ _) (nz _ _) swap.symm second

/- The factorization comparison and the prime count estimate in this
lemma are adapted from @mariebks on the other reduction tree. The bound
below compares the upper endpoints by cancelling a common product. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/259559
set_option maxHeartbeats 2000000 in
lemma endpoint_control {v w t s i r : ℕ} (hv : 0 < v)
    (hw : w=i+v+r) (hi : 0 < i) (hr : 0 < r) (lt : t<s) :
    let P (width z : ℕ) := ∏ k ∈ range width, (z+k+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    (∀ p : ℕ, Nat.Prime p → w ≤ p → (P w s).factorization p = (P w t).factorization p) ∧
      s+w ≤ (t+w)^2 ∧ (s+w)^w ≤ (t+w)^w*(s+w)^w.primesBelow.card := by
  intro P he
  have pos (w t : ℕ) : 0 < P w t :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _

  have pne (w t : ℕ) : P w t ≠ 0 := (pos w t).ne'

  have split (u v t : ℕ) : P (u+v) t = P u t * P v (t+u) := by
    simp only [P,prod_range_add,Nat.add_assoc]

  have choose_eq (w z : ℕ) : P w z=w.factorial*(z+w).choose w := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => by omega)
  have interval {p w t : ℕ} (hp : Nat.Prime p) (h : p ∣ P w t) :
      ∃ m, t < m ∧ m ≤ t+w ∧ p ∣ m := by
    induction w with
    | zero =>
      simp [P,hp.ne_one] at h
    | succ w ih =>
      simp only [P,prod_range_succ] at h
      rcases hp.dvd_mul.mp h with ha|hb
      · obtain ⟨m,hm,hm',hd⟩ := ih ha
        exact ⟨m,hm,by omega,hd⟩
      · exact ⟨_,by omega,by omega,hb⟩

  have only_one {t a b p : ℕ} (ha : t < a) (hb : b ≤ t+p) (hab : a < b)
      (hpa : p ∣ a) (hpb : p ∣ b) : False := by
    have h := Nat.le_of_dvd (show 0 < b-a by omega) (Nat.dvd_sub hpb hpa)
    omega

  have nested {p w v a z : ℕ} (hp : Nat.Prime p) (hw : w ≤ p) (ha : a+v ≤ w) :
      let x := (P w z).factorization p
      let y := (P v (z+a)).factorization p
      y ≤ x ∧ (0 < y → x = y) := by
    dsimp only
    let r := w-(a+v)
    have e : P w z = P a z * P v (z+a) * P r (z+(a+v)) := by
      conv_lhs => rw [show w = a+v+r by omega,split,split]
    rw [e,Nat.factorization_mul (mul_ne_zero (pne _ _) (pne _ _)) (pne _ _),
      Nat.factorization_mul (pne _ _) (pne _ _),Finsupp.add_apply,Finsupp.add_apply]
    refine ⟨by omega,fun hy => ?_⟩
    obtain ⟨b,hb,hb',hpb⟩ := interval hp (Nat.dvd_of_factorization_pos hy.ne')
    have h₁ : ¬p ∣ P a z := by
      intro h
      obtain ⟨c,hc,hc',hpc⟩ := interval hp h
      exact only_one hc (by omega : b ≤ z+p) (by omega) hpc hpb
    have h₂ : ¬p ∣ P r (z+(a+v)) := by
      intro h
      obtain ⟨c,hc,hc',hpc⟩ := interval hp h
      exact only_one (show z < b by omega) (by omega : c ≤ z+p) (by omega) hpb hpc
    rw [Nat.factorization_eq_zero_of_not_dvd h₁,Nat.factorization_eq_zero_of_not_dvd h₂]
    omega

  have compare {x y z u v w : ℕ} (hv : 0 < v) (hw : v < w)
      (hy : y ≤ x) (hu : 0 < u → z = u)
      (he : v*x + w*u = v*z + w*y) : z ≤ x := by
    by_contra! h
    have hu' : 0 < u := by nlinarith
    rw [← hu hu'] at he
    nlinarith

  /- Large prime valuations on the two full intervals must agree exactly.
  The argument needs no upper bound on either endpoint. -/
  have rigidity {i r v w t s p : ℕ} (hv : 0 < v) (hw : v < w)
      (hi : i+v ≤ w) (hr : r+v ≤ w)
      (he : P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w)
      (hp : Nat.Prime p) (hwp : w ≤ p) :
      (P w s).factorization p = (P w t).factorization p := by
    have eqn := congrArg (fun x : ℕ => x.factorization p) he
    rw [Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _)),
      Nat.factorization_mul (pow_ne_zero _ (pne _ _)) (pow_ne_zero _ (pne _ _))] at eqn
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at eqn
    have ht := nested (z:=t) hp hwp hi
    have hs := nested (z:=s) hp hwp hr
    exact le_antisymm (compare hv hw ht.1 hs.2 eqn) (compare hv hw hs.1 ht.2 eqn.symm)

  have smooth_bound {A B w N : ℕ} (ha : 0 < A) (hb : 0 < B)
      (h : ∀ p : ℕ, Nat.Prime p → w ≤ p → A.factorization p = B.factorization p)
      (hN : ∀ p : ℕ, p ^ A.factorization p ≤ N) :
      A ≤ B * N ^ w.primesBelow.card := by
    let f := fun p : ℕ => p ^ A.factorization p
    let m := ∏ p ∈ w.primesBelow, f p
    have hm : 0 < m := Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primesBelow hp).pos _)
    have hd : A ∣ B*m := by
      rw [← Nat.factorization_le_iff_dvd ha.ne' (mul_pos hb hm).ne']
      intro p
      by_cases hp : Nat.Prime p
      · apply (hp.pow_dvd_iff_le_factorization (mul_pos hb hm).ne').mp
        by_cases hlt : p < w
        · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f
            (Nat.mem_primesBelow.mpr ⟨hlt,hp⟩)) B
        · rw [h p hp (by omega)]
          exact dvd_mul_of_dvd_left (Nat.ordProj_dvd B p) m
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
    refine (Nat.le_of_dvd (mul_pos hb hm) hd).trans (Nat.mul_le_mul_left B ?_)
    rw [← prod_const]
    exact prod_le_prod' (fun p _ => hN p)

  have half (w : ℕ) : w.primesBelow.card * 2 ≤ w := by
    let f (p : ℕ) := if p = 2 then 0 else p / 2
    have h : w.primesBelow.card ≤ (range (w/2)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro p hp
        have hlt := Nat.lt_of_mem_primesBelow hp
        have hor := (Nat.prime_of_mem_primesBelow hp).eq_two_or_odd
        simp only [mem_coe,mem_range,f]
        split <;> omega
      · intro p hp q hq e
        have h₁ := (Nat.prime_of_mem_primesBelow hp).eq_two_or_odd
        have h₂ := (Nat.prime_of_mem_primesBelow hq).eq_two_or_odd
        have h₃ := Nat.two_le_of_mem_primesBelow hp
        have h₄ := Nat.two_le_of_mem_primesBelow hq
        unfold f at e
        split_ifs at e <;> omega
    rw [card_range] at h
    omega

  have hw' : 0 < w := by omega
  have rel (p : ℕ) := rigidity (p:=p) hv (by omega : v < w)
    (by omega : i+v ≤ w) (by omega : r+v ≤ w) he
  refine ⟨rel,?_⟩
  have ha := Nat.choose_pos (Nat.le_add_left w s)
  have hb := Nat.choose_pos (Nat.le_add_left w t)
  have hc : ∀ p, Nat.Prime p → w ≤ p →
      ((s+w).choose w).factorization p = ((t+w).choose w).factorization p := by
    intro p hp hh
    have h := rel p hp hh
    rw [choose_eq,choose_eq,Nat.factorization_mul w.factorial_ne_zero ha.ne',
      Nat.factorization_mul w.factorial_ne_zero hb.ne',Finsupp.add_apply,Finsupp.add_apply] at h
    omega
  have cmp := smooth_bound ha hb hc (N:=s+w) (fun _ => Nat.pow_factorization_choose_le (by omega))
  have bound : P w s ≤ P w t * (s+w)^w.primesBelow.card := by
    rw [choose_eq,choose_eq,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cmp
  have ratio : P w t*(s+w)^w ≤ P w s*(t+w)^w := by
    have e (x : ℕ) : x^w=∏ _j ∈ range w, x := by simp
    rw [e,e]
    unfold P
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro j hj
    have h := mem_range.mp hj
    nlinarith
  have main : (s+w)^w ≤ (t+w)^w*(s+w)^w.primesBelow.card := by
    apply Nat.le_of_mul_le_mul_left _ (pos w t)
    exact ratio.trans ((Nat.mul_le_mul_right _ bound).trans_eq (by ring))
  have sw : 0 < s+w := by omega
  have up : s+w ≤ (t+w)^2 := by
    apply (Nat.pow_le_pow_iff_left hw'.ne').mp
    apply Nat.le_of_mul_le_mul_right _ (pow_pos sw w)
    rw [← pow_add,← two_mul,pow_mul',pow_right_comm (t+w) 2 w]
    apply (Nat.pow_le_pow_left main 2).trans
    rw [mul_pow,← pow_mul (s+w)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right sw (half w))
  exact ⟨up,main⟩

/- Inject the primes below w into the slots for residues 1,5 mod 6.
Place 2 and 3 in the two unused slots corresponding to 25 and 35. -/
set_option maxHeartbeats 1200000 in
lemma thirds {w : ℕ} (hw : 36 ≤ w) : w.primesBelow.card*3 ≤ w := by
  let f (p : ℕ) := if p=2 then 7 else if p=3 then 10 else p/3-1
  have facts (p : ℕ) (hp : p ∈ w.primesBelow) :
      2 ≤ p ∧ p < w ∧ (p=2 ∨ p%2=1) ∧ (p=3 ∨ p%3≠0) ∧ p ≠ 25 ∧ p ≠ 35 := by
    have pr := Nat.prime_of_mem_primesBelow hp
    refine ⟨pr.two_le,Nat.lt_of_mem_primesBelow hp,pr.eq_two_or_odd,?_,?_,?_⟩
    · by_cases e : p%3=0
      · have t := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero e)
        omega
      · exact Or.inr e
    · rintro rfl; exact (by decide : ¬Nat.Prime 25) pr
    · rintro rfl; exact (by decide : ¬Nat.Prime 35) pr
  have h : w.primesBelow.card ≤ (range (w/3)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have := facts p hp
      simp only [mem_coe,mem_range,f]
      split_ifs <;> omega
    · intro p hp q hq e
      have a := facts p hp
      have b := facts q hq
      unfold f at e
      split_ifs at e <;> omega
  rw [card_range] at h
  omega

/-- A prime power above the upper half incurs a carry in a middle
binomial coefficient. This gives the sharp elementary base 4 with
neither logarithms nor a lower cutoff. -/
lemma halve_lcm {N : ℕ} (hN : 2 ≤ N) :
    N.lcmUpto ∣ (N-N/2).lcmUpto * N.choose (N/2) := by
  let k := N/2
  let m := N-k
  have km : k ≤ m := by unfold m k; omega
  have kn : k ≤ N := by omega
  have cn : N.choose k ≠ 0 := (Nat.choose_pos kn).ne'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero N)
    (mul_ne_zero (Nat.lcmUpto_ne_zero m) cn)).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero m) cn,Finsupp.add_apply,
      Nat.factorization_lcmUpto N hp,Nat.factorization_lcmUpto m hp]
  by_cases hi : p.log N ≤ p.log m
  · exact hi.trans (Nat.le_add_right _ _)
  have big : m < p^(p.log N) := lt_of_not_ge fun e => hi (Nat.le_log_of_pow_le hp.one_lt e)
  have small := Nat.pow_log_le_self p (show N ≠ 0 by omega)
  have pn : 1 ≤ p.log N := by omega
  have inc : p.log N ≤ p.log m+1 := by
    have low : p^(p.log N-1) ≤ m := by
      have u : p^(p.log N-1) * p ≤ N := by
        rw [← pow_succ,Nat.sub_add_cancel pn]; exact small
      have l := Nat.mul_le_mul_left (p^(p.log N-1)) hp.two_le
      unfold m k at *
      omega
    have := Nat.le_log_of_pow_le hp.one_lt low
    omega
  refine inc.trans (Nat.add_le_add_left ?_ _)
  rw [Nat.factorization_choose hp kn (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨p.log N,mem_filter.mpr ⟨mem_Ico.mpr ⟨pn,Nat.lt_succ_self _⟩,?_⟩⟩
  rw [Nat.mod_eq_of_lt (km.trans_lt big),Nat.mod_eq_of_lt big,Nat.add_sub_of_le kn]
  exact small

lemma lcm_four (n : ℕ) : n.lcmUpto ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have step := Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos (n-n/2)) (Nat.choose_pos (by omega : n/2 ≤ n)))
        (halve_lcm hn)
      have mid : n.choose (n/2) ≤ 4^(n/2) := by
        have h := Nat.choose_succ_le_two_pow (n-1) (n/2)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
        rw [show (4:ℕ)=2^2 from rfl,← pow_mul]
        exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact step.trans ((Nat.mul_le_mul (ih _ (by omega)) mid).trans_eq
        (by rw [← pow_add,Nat.sub_add_cancel (by omega)]))
    · interval_cases n <;> decide

lemma cube_tight {q u : ℕ} (hq : 3 ≤ q) (hu : 2 ≤ u) :
    (q*u)^3 ≤ 32*u^q := by
  have key : q^3 ≤ 32*2^(q-3) := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q h ih =>
      rw [show q+1-3=q-3+1 by omega,pow_succ 2 (q-3)]
      by_cases e : q=3
      · subst q;decide
      have t : (q+1)^3 ≤ 2*q^3 := by
        have f : 4*(q+1) ≤ 5*q := by omega
        have g := Nat.pow_le_pow_left f 3
        linarith only [g,Nat.zero_le (q^3)]
      exact t.trans (by linarith)
  rw [mul_pow]
  calc
    _ ≤ 32*u^(q-3)*u^3 :=
      Nat.mul_le_mul_right _ (key.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)))
    _ = _ := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hq]

lemma two_thirds {w X Y : ℕ} (hw : 36 ≤ w) (py : 0 < Y)
    (bound : Y^w ≤ X^w * Y^w.primesBelow.card) :
    Y^2 ≤ X^3 := by
  apply (Nat.pow_le_pow_iff_left (by omega : w ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos py w)
  rw [pow_right_comm Y 2 w,pow_right_comm X 3 w]
  calc
    _ = (Y^w)^3 := by ring
    _ ≤ (X^w * Y^w.primesBelow.card)^3 := Nat.pow_le_pow_left bound _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul Y]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right py (thirds hw))

/-- Use the lcm certificate without loss through natural logarithms.
If Y/X lies in the kth dyadic range, the exponent must pay for k
binary digits per factor. -/
lemma dyadic_width {X Y w q u k : ℕ} (px : 0 < X)
    (hx : 4*X < w^2) (a : 2^k * X ≤ Y) (b : Y < 2^(k+1)*X)
    (lcm : Y^w ≤ X^w*u.lcmUpto^q) (hu : 2 ≤ u) (hq : 3 ≤ q)
    (uy : u^q ≤ Y) : k^3*w < 128*2^k := by
  have bits : k*w ≤ 2*u*q := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_of_mul_le_mul_right _ (pow_pos px w)
    calc
      _ = (2^k * X)^w := by rw [mul_pow,pow_mul]
      _ ≤ Y^w := Nat.pow_le_pow_left a _
      _ ≤ X^w*u.lcmUpto^q := lcm
      _ ≤ X^w*(4^u)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lcm_four _) _)
      _ = _ := by rw [pow_mul,pow_mul,mul_comm,show (2:ℕ)^2=4 by decide]
  have h₁ := Nat.pow_le_pow_left bits 3
  rw [mul_pow,show 2*u*q=2*(q*u) by ring,mul_pow] at h₁
  have h₂ := (cube_tight hq hu).trans (Nat.mul_le_mul_left _ uy)
  have h₃ : 2*Y < 2^k*w^2 := by
    rw [pow_succ] at b
    have l := Nat.mul_lt_mul_of_pos_left hx (show 0 < (2:ℕ)^k by positivity)
    linarith only [b,l]
  apply Nat.lt_of_mul_lt_mul_right (show (k^3*w)*w^2 < 128*2^k*w^2 from ?_)
  linarith only [h₁,h₂,h₃]

lemma finite_height {X Y w q u : ℕ} (px : 0 < X) (far : 2*X ≤ Y)
    (hx : 4*X < w^2) (hy : Y ≤ X^2) (main : Y^w ≤ X^w*Y^w.primesBelow.card)
    (lcm : Y^w ≤ X^w*u.lcmUpto^q) (hu : 2 ≤ u) (hq : 3 ≤ q)
    (uy : u^q ≤ Y) : w ≤ 255 ∧ Y < 94000 := by
  by_cases small : w < 36
  · have b := Nat.pow_le_pow_left (by omega : w ≤ 35) 2
    have c := Nat.pow_le_pow_left (by omega : X ≤ 306) 2
    omega
  have big := two_thirds (le_of_not_gt small) (by omega) main
  let k := Nat.log 2 (Y/X)
  have g : 1 ≤ k := Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le px).mpr far)
  have a : 2^k * X ≤ Y := (Nat.le_div_iff_mul_le px).mp
    (Nat.pow_log_le_self _ (by have h : 2 ≤ Y/X := (Nat.le_div_iff_mul_le px).mpr far; omega))
  have b : Y < 2^(k+1)*X :=
    (Nat.div_lt_iff_lt_mul px).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y/X))
  have wmax := dyadic_width px hx a b lcm hu hq uy
  have sub : (2^k)^2 ≤ X := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos px 2)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left a _).trans (big.trans_eq (by ring))
  have lower : 2*2^k < w := by nlinarith
  have smallk : k ≤ 3 := by
    by_contra! wrong
    have h := Nat.pow_le_pow_left wrong 3
    change 64 ≤ k^3 at h
    have f := Nat.mul_le_mul_right w h
    omega
  interval_cases k
  · have top := Nat.pow_le_pow_left (by omega : w ≤ 255) 2
    omega
  · have top := Nat.pow_le_pow_left (by omega : w ≤ 63) 2
    omega
  · have top := Nat.pow_le_pow_left (by omega : w ≤ 37) 2
    omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma finite_bits :
    (List.range 14).all (fun a =>
      let q := a+3
      (List.range 44).all (fun b =>
        let u := b+2
        let y := u^q
        let A := ((List.range u).foldl (fun (m k : ℕ) => m.lcm (k+1)) 1)^q
        decide (94000 ≤ y) ||
          (List.range (255/q)).all (fun j =>
            let w := q*(j+1)
            let x := (w^2-1)/4
            decide (w<5) || decide (A < 2^w) || decide (x^2 < y) ||
              decide (x^w*A < y^w) || decide (w=15 ∧ q=3 ∧ u=5)))) = true := by
  decide +kernel

lemma fold_lcm (n : ℕ) :
    (List.range n).foldl (fun (m k : ℕ) => m.lcm (k+1)) 1=n.lcmUpto := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      Nat.lcmUpto,Nat.lcmUpto,step,Finset.lcm_insert,Nat.lcm_comm]
    rfl

lemma only_fifteen {w u q X Y : ℕ} (px : 0 < X) (wh : 5 ≤ w)
    (far : 2*X ≤ Y) (hx : 4*X < w^2) (hy : Y ≤ X^2)
    (main : Y^w ≤ X^w*Y^w.primesBelow.card) (bound : Y^w ≤ X^w*u.lcmUpto^q)
    (hu : 2 ≤ u) (hq : 3 ≤ q) (uy : u^q ≤ Y) (dvd : q ∣ w) :
    w=15 ∧ q=3 ∧ u=5 := by
  obtain ⟨m,n⟩ := finite_height px far hx hy main bound hu hq uy
  have qu : q < 17 := by
    by_contra! bad
    have bad' := Nat.pow_le_pow_left hu q
    have bad'' := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have uu : u < 46 := by
    by_contra! bad
    have bad' := Nat.pow_le_pow_left bad 3
    have bad'' := Nat.pow_le_pow_right (by omega : 0 < u) hq
    omega
  have lo : 2^w ≤ u.lcmUpto^q := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos px w)
    rw [← mul_pow,mul_comm X]
    exact (Nat.pow_le_pow_left far _).trans bound
  have xl : X ≤ (w^2-1)/4 := by omega
  have sq := hy.trans (Nat.pow_le_pow_left xl _)
  have e := (Nat.pow_le_pow_left uy w).trans
    (bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xl _)))
  have first := List.all_eq_true.mp finite_bits (q-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hq] at first
  have next := List.all_eq_true.mp first (u-2) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hu,fold_lcm,Bool.or_eq_true,decide_eq_true_eq] at next
  obtain ⟨j,hj⟩ := dvd
  have jp : 1 ≤ j := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hj;omega)
  have jj : j ≤ 255/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm,← hj];exact m)
  have fin := List.all_eq_true.mp (next.resolve_left (by omega)) (j-1)
    (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel jp,← hj,Bool.or_eq_true,decide_eq_true_eq] at fin
  omega

lemma root_ratio {w s t u q : ℕ} (lt : t<s) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w s ∣ P w t*u.lcmUpto^q →
    (s+w)^w ≤ (t+w)^w*u.lcmUpto^q := by
  intro P dvd
  have leap : P w t*(s+w)^w ≤ P w s*(t+w)^w := by
    have top (y : ℕ) : y^w=∏ _j ∈ range w, y := by simp
    rw [top,top]
    unfold P
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro j hj
    have := mem_range.mp hj
    nlinarith
  have ub : (s+w)^w ≤ (t+w)^w * u.lcmUpto^q := by
    apply Nat.le_of_mul_le_mul_left _ (band_pos w t)
    have div := Nat.le_of_dvd (Nat.mul_pos (band_pos w t) (pow_pos (Nat.lcmUpto_pos u) q)) dvd
    exact leap.trans ((Nat.mul_le_mul_right _ div).trans_eq (by ring))
  exact ub

/-- Large powers force the two endpoints into a single factor-of-two
window. The lone (w,q,u) surviving the small integer check would
require the prime 113 to lie in the unpaired tail. -/
lemma near_forced {X Y w u q : ℕ} (pw : 0 < w) (xw : w ≤ X)
    (hx : 4*X < w^2) (hy : Y ≤ X^2)
    (main : Y^w ≤ X^w*Y^w.primesBelow.card)
    (bound : Y^w ≤ X^w*u.lcmUpto^q)
    (hu : 2 ≤ u) (hq : 3 ≤ q) (uy : u^q ≤ Y) (dvd : q ∣ w)
    (tail : ∀ p : ℕ, p.Prime → p ≤ Y → min w (Y-X) ≤ Y-p) : Y < 2*X := by
  by_contra! far
  have wh : 5 ≤ w := by nlinarith
  obtain ⟨rfl,rfl,rfl⟩ := only_fifteen (by omega) wh far hx hy main bound hu hq uy dvd
  have low : 125 ≤ Y := uy
  have high : Y < 128 := by
    by_contra! bad
    have p := Nat.pow_le_pow_left bad 15
    have last := bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : X ≤ 56) 15))
    have absurd : 56^15 * (5:ℕ).lcmUpto^3 < 128^15 := by decide +kernel
    exact (not_lt_of_ge (p.trans last)) absurd
  have impossible := tail 113 (by decide) (by omega)
  omega

/-- q carries in the upper binomial coefficient force a multiple
of p^q among the upper factors. This is stronger than p^q ≤ Y. -/
lemma high_carry {p q s w : ℕ} (hp : Nat.Prime p) (hq : 0 < q)
    (top : q ≤ ((s+w).choose w).factorization p) :
    ∃ j : ℕ, s < j*p^q ∧ j*p^q ≤ s+w := by
  rw [Nat.factorization_choose hp (Nat.le_add_left w s) (Nat.lt_succ_self _),
    Nat.add_sub_cancel] at top
  let T := (Ico 1 (p.log (s+w)+1)).filter
    (fun a => p^a ≤ w%p^a+s%p^a)
  have big : ∃ a ∈ T, q ≤ a := by
    by_contra! small
    have incl : T ⊆ Ico 1 q := by
      intro a ha
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp ha).1).1,small _ ha⟩
    have n := card_le_card incl
    rw [Nat.card_Ico] at n
    change q ≤ T.card at top
    omega
  obtain ⟨a,ha,qa⟩ := big
  have carry := (mem_filter.mp ha).2
  have pos := pow_pos hp.pos a
  have upper := Nat.mod_lt s pos
  have lower := Nat.mod_le w (p^a)
  have split := Nat.div_add_mod s (p^a)
  obtain ⟨k,he⟩ := pow_dvd_pow p qa
  refine ⟨(s/p^a+1)*k,?_⟩
  rw [mul_assoc,mul_comm k,← he,mul_comm, mul_add,mul_one]
  omega

/-- In an interval of length at most K^q ending at Y ≥ K^(q+1),
the bases in a fixed cofactor class j have diameter at most
sqrt(K/j). Use only natural numbers. -/
lemma fiber_size {s w j a b K q : ℕ}
    (pos : 0 < K) (hq : 2 ≤ q) (kw : w ≤ K^q) (ky : K^(q+1) ≤ s+w)
    (ab : a ≤ b) (first : s < j*a^q) (last : j*b^q ≤ s+w) :
    j*(b-a)^2 ≤ K := by
  by_cases eq : a=b
  · simp [eq]
  have yp : 0 < s+w := (pow_pos pos _).trans_le ky
  have small : j*a^q*b ≤ j*b^q*a := by
    have h := Nat.mul_le_mul_left (j*a*b) (Nat.pow_le_pow_left ab (q-1))
    rw [show q=(q-1)+1 by omega,pow_succ,pow_succ]
    linarith only [h]
  have line : (s+w)*(b-a) ≤ K^q*b := by
    rw [Nat.mul_sub]
    have h := Nat.mul_le_mul_right b first.le
    have g := Nat.mul_le_mul_right a last
    have m := Nat.mul_le_mul_right b kw
    exact Nat.sub_le_of_le_add (by linarith only [h,g,m,small])
  have high : (s+w)^(q-1) * (j*(b-a)^q) ≤ (K^q)^q := by
    apply Nat.le_of_mul_le_mul_left _ yp
    calc
      _ = j*((s+w)*(b-a))^q := by
        rw [mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
        ac_rfl
      _ ≤ j*(K^q*b)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left line _)
      _ = (j*b^q)*(K^q)^q := by rw [mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ last
  have low := Nat.pow_le_pow_left ky (q-1)
  have smallq : j*(b-a)^q ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (K^(q+1))^(q-1) by positivity)
    refine (Nat.mul_le_mul_right _ low).trans (high.trans_eq ?_)
    rw [← pow_mul,← pow_mul,← pow_succ]
    have h := Nat.sub_add_cancel (by omega : 1 ≤ q)
    exact congrArg (K^·) (by nlinarith [congrArg (fun z => z*q) h])
  exact (Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) hq)).trans smallq

/-- An integral telescoping estimate, used to count all possible
pairs of a cofactor and a distance from the first base. -/
lemma count_tails (K n : ℕ) :
    (∑ i ∈ range n, K/(i+1)^2) + 2*K/(n+1) ≤ 2*K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    refine (Nat.add_le_add_left ?_ _).trans ih
    let a := n+1
    have ap : 0 < a := Nat.succ_pos _
    change K/a^2 + 2*K/(a+1) ≤ 2*K/a
    apply (Nat.le_div_iff_mul_le ap).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a+1 by omega)
    have t : K/a^2*(a*(a+1)) ≤ 2*K := by
      calc
        _ ≤ K/a^2*(2*a^2) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 2*(K/a^2*a^2) := by ring
        _ ≤ 2*K := Nat.mul_le_mul_left _ (Nat.div_mul_le_self K (a^2))
    have h := Nat.mul_le_mul_right a (Nat.div_mul_le_self (2*K) (a+1))
    linarith only [h,t]

lemma grid_count (K : ℕ) :
    ((range (K+1)).sigma (fun d => Icc 1 (if d=0 then K else K/d^2))).card ≤ 3*K := by
  rw [card_sigma,sum_range_succ']
  simp only [Nat.card_Icc,Nat.add_sub_cancel,if_true,Nat.succ_ne_zero,if_false]
  have t := Nat.le_of_add_right_le (count_tails K K)
  omega

/-- Count the possible bases p > K, without using primality. A base
is determined by its cofactor j and its distance to the first possible
base in that fiber. -/
lemma few_large_bases {s w q K : ℕ}
    (pos : 0 < K) (hq : 2 ≤ q) (kw : w ≤ K^q)
    (ky : K^(q+1) ≤ s+w) (yk : s+w < (K+1)^(q+1))
    (T : Finset ℕ) (all : ∀ p ∈ T, K < p ∧ ∃ j : ℕ, s < j*p^q ∧ j*p^q ≤ s+w) :
    T.card ≤ 3*K := by
  classical
  have pick : ∀ p ∈ T, ∃ j : ℕ, s < j*p^q ∧ j*p^q ≤ s+w :=
    fun p hp => (all p hp).2
  choose! j hj using pick
  let a (m : ℕ) := if h : ∃ b : ℕ, s < m*b^q then Nat.find h else 0
  have first (p : ℕ) (hp : p ∈ T) : a (j p) ≤ p ∧ s < j p*(a (j p))^q := by
    have h : ∃ b : ℕ, s < j p*b^q := ⟨p,(hj p hp).1⟩
    unfold a
    rw [dif_pos h]
    exact ⟨Nat.find_min' h (hj p hp).1,Nat.find_spec h⟩
  let f : ℕ → Σ _d : ℕ, ℕ := fun p => ⟨p-a (j p),j p⟩
  apply le_trans _ (grid_count K)
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨lo,hi⟩ := hj p hp
    obtain ⟨small,big⟩ := first p hp
    have bound := fiber_size pos hq kw ky small big hi
    have jp : 0 < j p := by
      by_contra! bad
      rw [show j p=0 by omega,zero_mul] at lo
      omega
    have jq : j p ≤ K := by
      have k := (all p hp).1
      have z := (Nat.mul_le_mul_left (j p)
        (Nat.pow_le_pow_left (show K+1 ≤ p by omega) q)).trans hi
      have lt := z.trans_lt yk
      rw [pow_succ'] at lt
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr ?_, mem_Icc.mpr ⟨jp,?_⟩⟩
    · have l := Nat.le_mul_of_pos_left ((p-a (j p))^2) jp
      dsimp only [f]
      nlinarith [Nat.le_self_pow (by decide : 2≠0) (p-a (j p))]
    · dsimp only [f]
      split
      · exact jq
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr bound
  · intro p hp b hb e
    have d := (first p hp).1
    have g := (first b hb).1
    have v : j p = j b := congrArg (fun z : Σ _d : ℕ, ℕ => z.2) e
    have u : p-a (j p)=b-a (j b) := congrArg Sigma.fst e
    rw [v] at d u
    omega

lemma sparse_support {s w q K : ℕ}
    (pos : 0 < K) (hq : 2 ≤ q) (kw : w ≤ K^q)
    (ky : K^(q+1) ≤ s+w) (yk : s+w < (K+1)^(q+1))
    (T : Finset ℕ) (all : ∀ p ∈ T, Nat.Prime p ∧ q ≤ ((s+w).choose w).factorization p) :
    T.card ≤ 4*K := by
  let S := T.filter fun p => K < p
  have large : S.card ≤ 3*K := by
    apply few_large_bases pos hq kw ky yk
    intro p hp
    obtain ⟨h,g⟩ := mem_filter.mp hp
    obtain ⟨pr,hi⟩ := all p h
    exact ⟨g,high_carry pr (by omega : 0 < q) hi⟩
  have incl : T ⊆ S ∪ Icc 1 K := by
    intro p hp
    have := (all p hp).1.pos
    simp only [S,mem_union,mem_filter,mem_Icc]
    exact or_iff_not_imp_left.mpr fun h => ⟨this,not_lt.mp fun z => h ⟨hp,z⟩⟩
  have n := (card_le_card incl).trans (card_union_le _ _)
  rw [Nat.card_Icc] at n
  omega

/-- When w is not already large, any qth-power ratio of binomial
coefficients on the same diagonal has sparse numerator support. -/
lemma sparse_height {s t w q K : ℕ}
    (pos : 0 < K) (hq : 2 ≤ q) (kw : w ≤ K^q)
    (ky : K^(q+1) ≤ s+w) (yk : s+w < (K+1)^(q+1)) :
    let P (m z : ℕ) := ∏ j ∈ range m,(z+j+1)
    (∀ p : ℕ, Nat.Prime p → q ∣ (P w s).factorization p - (P w t).factorization p) →
    P w s ≤ P w t * (s+w)^(4*K) := by
  intro P law
  let A := (s+w).choose w
  let B := (t+w).choose w
  have ha : 0 < A := Nat.choose_pos (by omega)
  have hb : 0 < B := Nat.choose_pos (by omega)
  have py : 0 < s+w := (pow_pos pos _).trans_le ky
  let T := A.primeFactors.filter fun p => B.factorization p < A.factorization p
  have top : T.card ≤ 4*K := by
    apply sparse_support pos hq kw ky yk
    intro p hp
    obtain ⟨mem,d⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    refine ⟨pr,?_⟩
    have dv := law p pr
    have hs : P w s=w.factorial*A := band_choose _ _
    have ht : P w t=w.factorial*B := band_choose _ _
    rw [hs,ht,Nat.factorization_mul w.factorial_ne_zero ha.ne',
      Nat.factorization_mul w.factorial_ne_zero hb.ne',Finsupp.add_apply,
      Finsupp.add_apply,Nat.add_sub_add_left] at dv
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt d) dv).trans (Nat.sub_le _ _)
  let f (p : ℕ) := p ^ A.factorization p
  let m := ∏ p ∈ T, f p
  have hm : 0 < m := prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
  have hd : A ∣ B*m := by
    rw [← Nat.factorization_prime_le_iff_dvd ha.ne' (mul_pos hb hm).ne']
    intro p hp
    by_cases inc : B.factorization p < A.factorization p
    · apply (hp.pow_dvd_iff_le_factorization (mul_pos hb hm).ne').mp
      have mem : p ∈ T := mem_filter.mpr
        ⟨hp.mem_primeFactors (Nat.dvd_of_factorization_pos (by omega : A.factorization p ≠ 0))
          ha.ne',inc⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f mem) B
    · rw [Nat.factorization_mul hb.ne' hm.ne',Finsupp.add_apply]
      omega
  have bnd : m ≤ (s+w)^(4*K) := by
    apply le_trans _ (Nat.pow_le_pow_right py top)
    rw [← prod_const]
    exact prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le py)
  have left : P w s=w.factorial*A := band_choose _ _
  have right : P w t=w.factorial*B := band_choose _ _
  rw [left,right,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd (Nat.mul_pos hb hm) hd).trans (Nat.mul_le_mul_left _ bnd))

/-- A binary size estimate for a symmetric ratio. The first term of
the odd power series is a lower bound for the logarithm. -/
lemma slope_bits {x h w L : ℕ} (hx : h < x)
    (le : (x+h)^w ≤ (x-h)^w*2^L) :
    72*w*h ≤ 25*L*x := by
  have xp : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hh : (h:ℝ) < x := by exact_mod_cast hx
  have pos : 0 < (x:ℝ)-h := by linarith
  have hle : ((x:ℝ)+h)^w ≤ (x-h:ℝ)^w * (2:ℝ)^L := by
    have t := Nat.cast_le (α:=ℝ) |>.mpr le
    push_cast [Nat.cast_sub hx.le] at t
    exact t
  have logle := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_pow] at logle
  have ub : (w:ℝ)*(Real.log (x+h)-Real.log (x-h)) ≤ L*(25/36:ℝ) := by
    linarith only [logle,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 25/36 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg L)]
  have series := Real.sum_range_le_log_div (show (0:ℝ) ≤ h/(x:ℝ) by positivity)
    ((div_lt_one xp).mpr hh) 1
  have eq : ((1:ℝ)+h/(x:ℝ))/(1-h/(x:ℝ))=(x+h)/(x-h:ℝ) := by
    have ne : 1-h/(x:ℝ) ≠ 0 := (sub_pos.mpr ((div_lt_one xp).mpr hh)).ne'
    field_simp
  rw [eq,Real.log_div (by positivity) pos.ne'] at series
  norm_num at series
  have low := (div_le_iff₀ xp).mp series
  have final : 72*(w:ℝ)*h ≤ 25*L*x := by
    linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg w),
      mul_le_mul_of_nonneg_right ub xp.le]
  exact_mod_cast final

lemma binary_moment {w t s n δ : ℕ} (hn : n=t+w+s)
    (lt : t<s) (near : s+w < 2*(t+w))
    (moment : δ*(s+1)*(t+w) ≤ (s-t)*w^2) :
    2*δ*(n+1)^2 ≤ 9*((s-t)+δ)*w^2 := by
  have upper : 2*(n+1)^2 ≤ 9*((s+1)*(t+w) + w^2) := by
    zify
    have e : (t:ℤ) ≤ s := by exact_mod_cast lt.le
    have a : (s:ℤ)+1 ≤ 2*(t+w) := by
      exact_mod_cast (by omega : s+1 ≤ 2*(t+w))
    have b : (t:ℤ)+w - (s+1) ≤ w := by linarith
    rw [hn]
    push_cast
    by_cases h : (t:ℤ)+w ≤ s+1
    · nlinarith [mul_nonneg
        (show 0 ≤ 2*((t:ℤ)+w)-(s+1) by linarith)
        (show 0 ≤ 2*((s:ℤ)+1)-(t+w) by linarith)]
    · nlinarith [sq_le_sq' (by linarith : -(w:ℤ) ≤ t+w-(s+1)) b]
  linarith only [Nat.mul_le_mul_left δ upper,moment]

/-- The product identity allows us to use a single bit budget for
both widths. The inner comparison is evaluated at its midpoint. -/
lemma bit_cost {i r v w t s n L : ℕ} (hn : n=t+w+s)
    (hv : 0 < v) (hw : w=i+v+r) (ir : i<r) (lt : t<s) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    P w s ≤ P w t * 2^L →
    72*w*((s-t)+(r-i)) ≤ 25*L*(n+1) := by
  intro P e bound
  have transfer : P v (s+r)^w ≤ P v (t+i)^w * (2^L)^v := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (band_pos w t) v)
    change P w t^v * P v (s+r)^w ≤ P w t^v * _
    rw [e]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound v)).trans_eq (by rw [mul_pow];ring)
  let d := s-t+(r-i)
  have leap : P v (t+i)^2 * ((n+1+d)^2)^v ≤ P v (s+r)^2 * ((n+1-d)^2)^v := by
    rw [show n+1+d=2*(s+r)+v+1 by unfold d; omega,
      show n+1-d=2*(t+i)+v+1 by unfold d; omega]
    exact (mean_bounds v _ _ (by omega)).2
  apply slope_bits (by omega)
  apply (Nat.pow_le_pow_iff_left (show 2*v≠0 by omega)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (P v (t+i)^w)^2 from pow_pos
    (pow_pos (band_pos _ _) _) _)
  have reindex (x y : ℕ) : (x^w)^2 * (y^w)^(2*v) = (x^2*(y^2)^v)^w := by ring
  calc
    _ = (P v (t+i)^2*((n+1+d)^2)^v)^w := reindex _ _
    _ ≤ (P v (s+r)^2*((n+1-d)^2)^v)^w := Nat.pow_le_pow_left leap _
    _ = (P v (s+r)^w)^2*(((n+1-d)^2)^v)^w := by ring
    _ ≤ (P v (t+i)^w*(2^L)^v)^2*(((n+1-d)^2)^v)^w :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left transfer _)
    _ = _ := by unfold d; ring

lemma bit_budget {i r v w t s n L : ℕ} (hn : n=t+w+s)
    (hv : 0 < v) (hw : w=i+v+r) (ir : i<r) (lt : t<s) (near : s+w < 2*(t+w)) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    P w s ≤ P w t * 2^L →
    16*(r-i)*n ≤ 25*L*w := by
  intro P e bound
  have h := bit_cost hn hv hw ir lt e bound
  have g := binary_moment hn lt near (margin_scale hw ir hv lt e).2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
  linarith only [Nat.mul_le_mul_right w h,g,
    Nat.zero_le ((r-i)*(n+1))]

lemma floor_root {Y a : ℕ} (py : 0 < Y) (pa : 0 < a) :
    ∃ K : ℕ, 0 < K ∧ K^a ≤ Y ∧ Y < (K+1)^a := by
  let K := Nat.findGreatest (fun k => k^a ≤ Y) Y
  have l : 1 ≤ K := Nat.le_findGreatest py (by simp; omega)
  refine ⟨K,l,Nat.findGreatest_spec (P:=fun k => k^a ≤ Y)
    py (by simp; omega),?_⟩
  by_contra! bad
  have u : K+1 ≤ K :=
    Nat.le_findGreatest ((Nat.le_self_pow pa.ne' _).trans bad) bad
  omega

lemma natural_linear_term (A B q : ℕ) :
    A^(q+1)+(q+1)*B*A^q ≤ (A+B)^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := Nat.mul_le_mul_right (A+B) ih
    rw [pow_succ _ (q+1),pow_succ _ (q+1)]
    nlinarith only [h,Nat.zero_le ((q+1)*B^2*A^q),
      congrArg (fun x => x*((q+1)*B)) (pow_succ A q)]

lemma low_unit {u K q : ℕ} (big : K < q) (top : u^q < (K+1)^(q+1)) : u ≤ 2*K := by
  by_contra! bad
  have h : (K+1)^(q+1) ≤ (2*K+1)^q := by
    have a := natural_linear_term (K+1) K (q-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q),show K+1+K=2*K+1 by omega] at a
    have b := Nat.mul_le_mul_right (K*(K+1)^(q-1)) big
    have pow : (K+1)^q=(K+1)^(q-1)*(K+1) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_succ _ q]
    linarith only [a,b,congrArg (fun z => z*K) pow]
  exact (not_le_of_gt top) (h.trans (Nat.pow_le_pow_left bad _))

lemma high_unit {q K : ℕ} (hk : 0 < K) (le : q ≤ K) :
    (K+1)^q ≤ 3*K^q := by
  have p : (0:ℝ) < K := by exact_mod_cast hk
  have a := Real.add_one_le_exp ((1:ℝ)/K)
  have t : ((K:ℝ)+1)^q ≤ 3*K^q := by
    apply (div_le_iff₀ (pow_pos p q)).mp
    rw [← div_pow,add_div,div_self p.ne',add_comm]
    refine (pow_le_pow_left₀ (by positivity) a _).trans ?_
    rw [← Real.exp_nat_mul]
    apply (Real.exp_le_exp.mpr (show (q:ℝ)*(1/(K:ℝ)) ≤ 1 by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ p,one_mul];exact_mod_cast le)).trans
    linarith [Real.exp_one_lt_d9]
  exact_mod_cast t

/-- The first height inequality below uses the lcm budget, the
second uses the sparse power count. The latter wins in the exponent.
Only the integer binary length b of the upper endpoint is needed. -/
lemma budgets {i r v w t s n q u : ℕ} (hn : n=t+w+s)
    (hv : 0 < v) (hw : w=i+v+r) (ir : i<r) (lt : t<s) (near : s+w < 2*(t+w))
    (hq : 2 ≤ q) (hu : 2 ≤ u) (uy : u^q ≤ s+w) :
    let P (m z : ℕ) := ∏ j ∈ range m,(z+j+1)
    let b := Nat.log 2 (s+w)+1
    P w t ^ v * P v (s+r)^w = P w s ^ v * P v (t+i)^w →
    P w s ∣ P w t * u.lcmUpto^q →
    (∀ p : ℕ, Nat.Prime p → q ∣ (P w s).factorization p - (P w t).factorization p) →
    8*(r-i)*n ≤ 25*q*u*w ∧ n^q ≤ (7*b*w)^(q+1) := by
  intro P b eq dvd law
  have np : 0 < n := by omega
  have basic : P w s ≤ P w t*2^(2*u*q) := by
    have le := Nat.le_of_dvd (Nat.mul_pos (show 0 < P w t from band_pos _ _)
      (pow_pos (Nat.lcmUpto_pos _) _)) dvd
    refine le.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (lcm_four u) q).trans_eq ?_))
    rw [pow_mul,pow_mul,show (2:ℕ)^2=4 by decide]
  have cost := bit_budget hn hv hw ir lt near eq basic
  have base : 8*(r-i)*n ≤ 25*q*u*w := by linarith only [cost]
  refine ⟨base,?_⟩
  have ql : q ≤ b := (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hu _).trans uy)).trans (Nat.le_succ _)
  obtain ⟨K,pk,kl,ku⟩ := floor_root (by omega : 0 < s+w) (by omega : 0 < q+1)
  have d : n ≤ (r-i)*n := Nat.le_mul_of_pos_left _ (by omega)
  have bw : n ≤ 7*b*w*K := by
    by_cases small : w ≤ K^q
    · have t₁ := sparse_height pk hq small kl ku law
      have h₂ : P w s ≤ P w t*2^(b*(4*K)) := by
        rw [pow_mul]
        have s₂ : s+w ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
        exact t₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s₂ _))
      have h₃ := bit_budget hn hv hw ir lt near eq h₂
      linarith only [h₃,d,Nat.zero_le (b*w*K)]
    by_cases le : q ≤ K
    · have z := high_unit pk le
      rw [pow_succ] at ku
      have a : s+w ≤ 6*w*K := by
        have m := Nat.mul_le_mul (z.trans (Nat.mul_le_mul_left 3 (lt_of_not_ge small).le))
          (by omega : K+1 ≤ 2*K)
        linarith only [m,ku]
      have f := Nat.mul_le_mul_right (w*K) (show 2 ≤ b by omega)
      linarith only [Nat.mul_le_mul_left 2 a,f,Nat.zero_le (w*K),show n≤2*(s+w) by omega]
    · have z := low_unit (lt_of_not_ge le) (uy.trans_lt ku)
      have m := Nat.mul_le_mul_right w (Nat.mul_le_mul ql z)
      linarith only [m,base,d,Nat.zero_le (b*w*K)]
  apply Nat.le_of_mul_le_mul_right _ np
  rw [← pow_succ]
  apply (Nat.pow_le_pow_left bw (q+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (kl.trans (by omega))

/- This elementary estimate adapts the primorial argument in PR 259559
by @mariebks to a lemma reused below. -/
lemma primes_exp (w : ℕ) : w ^ w.primesBelow.card ≤ 16 ^ w := by
  let S := w.primesBelow
  let T := Ico 1 (w+1)
  have hst : S ⊆ T := by
    intro p hp
    have := Nat.lt_of_mem_primesBelow hp
    have := Nat.two_le_of_mem_primesBelow hp
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have fac : (∏ p ∈ T, p) = w.factorial := by
    unfold T
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel, Nat.factorial_eq_prod_range_add_one]
    exact prod_congr rfl (fun i _ => Nat.add_comm _ _)
  have top : (∏ p ∈ T, (w+p)) = w.factorial * (w+w).choose w := by
    unfold T
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel,← band_choose]
    exact prod_congr rfl (fun i _ => by omega)
  have hp : (∏ p ∈ S, p) ≤ 4^w := by
    unfold S
    rw [Nat.primesBelow_eq_primesLE_sub_one,← primorial_eq_prod_primesLE]
    exact (primorial_le_four_pow _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : (w+w).choose w ≤ 4^w := by
    have h := Nat.choose_le_two_pow (w+w) w
    rw [← two_mul,pow_mul,two_mul] at h
    exact h
  have hmain : w ^ S.card * (∏ p ∈ T, p) ≤ (∏ p ∈ S, p) * ∏ p ∈ T, (w+p) := by
    rw [← prod_sdiff (f:=fun p => p) hst, ← prod_sdiff (f:=fun p => w+p) hst]
    calc
      _ = (∏ p ∈ S, p) * ((∏ p ∈ T \ S, p) * (∏ _p ∈ S, w)) := by rw [prod_const]; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (prod_le_prod' (fun i _ => Nat.le_add_left i w))
          (prod_le_prod' (fun i _ => Nat.le_add_right w i))
  rw [fac,top] at hmain
  apply Nat.le_of_mul_le_mul_right _ w.factorial_pos
  refine hmain.trans ((Nat.mul_le_mul hp (Nat.mul_le_mul_left _ hc)).trans_eq ?_)
  rw [← mul_assoc,mul_right_comm,← mul_pow]
  rfl

lemma ratio_ceiling {w X Y C Z : ℕ} (pw : 0 < w) (py : 0 < Y)
    (h : w.primesBelow.card * 3 ≤ w) (ex : w ^ w.primesBelow.card ≤ C^w)
    (cmp : Y^w ≤ X^w * Y^w.primesBelow.card)
    (slack : X*(Z*C^2) < Z^3*w^2) : Y < Z^3*w^2 := by
  by_contra! big
  let L := Z^3*w^2
  let d := w.primesBelow.card
  have hd : d ≤ w := by unfold d; omega
  have up : Y^(w-d) ≤ X^w := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos py d)
    rw [← pow_add,Nat.sub_add_cancel hd]
    exact cmp
  have zp : 0 < Z := by
    by_contra! bad
    rw [show Z=0 by omega] at slack
    simp at slack
  have aux : L^d ≤ (Z*C^2)^w := by
    unfold L
    rw [mul_pow,mul_pow,← pow_mul Z, mul_comm 3,pow_right_comm w 2 d,pow_right_comm C 2 w]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right zp h) (Nat.pow_le_pow_left ex _)
  have low : L ≤ X*(Z*C^2) := by
    apply (Nat.pow_le_pow_iff_left pw.ne').mp
    rw [mul_pow X]
    have a := Nat.mul_le_mul ((Nat.pow_le_pow_left (show L ≤ Y from big) (w-d)).trans up) aux
    rwa [← pow_add,Nat.sub_add_cancel hd] at a
  exact (not_lt_of_ge low) slack

lemma uniform_ceiling {X Y w : ℕ} (hw : 0 < w)
    (py : 0 < Y) (hx : 4*X < w^2) (hy : Y ≤ X^2)
    (main : Y^w ≤ X^w * Y^w.primesBelow.card) :
    Y < 512*w^2 := by
  by_cases small : w < 36
  · have a := Nat.pow_le_pow_left (show w ≤ 35 by omega) 2
    have b := Nat.mul_le_mul_right X (show X ≤ 306 by omega)
    nlinarith
  exact ratio_ceiling (Z:=8) hw py (thirds (le_of_not_gt small)) (primes_exp w) main
    (by norm_num; omega)

lemma far_bits {w s t L k : ℕ} (pw : 0 < w) (hk : 0 < k) (far : 2^k*(t+w) ≤ s+w) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w s ≤ P w t * 2^L → k*w ≤ L := by
  intro P div
  have inc := Nat.mul_le_mul_right (t+w) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have lt : t<s := by omega
  have leap : P w t*(s+w)^w ≤ P w s*(t+w)^w := by
    have top (y : ℕ) : y^w=∏ _j ∈ range w, y := by simp
    rw [top,top]
    unfold P
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod'
    intro j hj
    have := mem_range.mp hj
    nlinarith
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (t+w)^w by positivity)
  apply Nat.le_of_mul_le_mul_left _ (band_pos w t)
  rw [pow_mul,← mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left far _)).trans
    (leap.trans ((Nat.mul_le_mul_right _ div).trans_eq (by ring)))

lemma cutoff_bits {b : ℕ} (hb : 61 ≤ b) : 2^24*b^6 < (2:ℕ)^(b-1) := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have step : (b+1)^6 ≤ 2*b^6 := by
      have a := Nat.pow_le_pow_left (show 10*(b+1) ≤ 11*b by omega) 6
      linarith only [a,Nat.zero_le (b^6)]
    rw [show b+1-1=b-1+1 by omega,pow_succ 2 (b-1)]
    linarith only [ih,step]

/-- Even the square case has an absolute cutoff outside the near
window. The bound follows from the sparse count, not a prime-gap
hypothesis or a numerical search. -/
lemma far_square_finite {s t w u : ℕ} (pw : 0 < w)
    (far : 2*(t+w) ≤ s+w) (xmax : 4*(t+w)<w^2) (ymax : s+w < 512*w^2) (uy : u^2 ≤ s+w) :
    let P (m z : ℕ) := ∏ j ∈ range m,(z+j+1)
    P w s ∣ P w t * u.lcmUpto^2 →
    (∀ p : ℕ, Nat.Prime p → 2 ∣ (P w s).factorization p - (P w t).factorization p) →
    w < 2^28 ∧ s+w < 2^60 := by
  intro P dvd law
  let b := Nat.log 2 (s+w)+1
  obtain ⟨K,pk,kl,ku⟩ := floor_root (by omega : 0 < s+w) (by decide : 0 < 3)
  by_cases small : w ≤ K^2
  · have u := sparse_height pk (le_refl 2) small kl ku law
    have budget : P w s ≤ P w t * 2^(b*(4*K)) := by
      rw [pow_mul]
      exact u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+w)).le _))
    have f := far_bits (k:=1) pw (by decide) far budget
    have z : s+w ≤ 256*(K*b)^2 := by
      by_cases hi : 64*(t+w) ≤ s+w
      · have f' := far_bits (k:=6) pw (by decide) hi budget
        have x : 6*w ≤ 4*(K*b) := by linarith only [f']
        linarith only [Nat.pow_le_pow_left x 2,ymax,Nat.zero_le ((K*b)^2)]
      · have x : w ≤ 4*(K*b) := by linarith only [f]
        linarith only [Nat.pow_le_pow_left x 2,xmax,lt_of_not_ge hi]
    have upper : K ≤ 256*b^2 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
      linarith only [kl,z]
    have ys : s+w ≤ 2^24*b^6 := by
      have e := Nat.mul_le_mul_right b upper
      exact z.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)).trans_eq (by ring))
    have cut : b < 61 := by
      by_contra! ge
      have g := cutoff_bits ge
      have lo : 2^(b-1) ≤ s+w := Nat.pow_log_le_self 2 (by omega)
      omega
    have t₂ := Nat.pow_le_pow_left (show b ≤ 60 by omega) 2
    have t₆ := Nat.pow_le_pow_left (show b ≤ 60 by omega) 6
    have wb := Nat.mul_le_mul_left (4*K) (show b ≤ 60 by omega)
    rw [mul_comm b] at f
    omega
  · have budget : P w s ≤ P w t*2^(4*u) := by
      have le := Nat.le_of_dvd (Nat.mul_pos (show 0 < P w t from band_pos _ _)
        (pow_pos (Nat.lcmUpto_pos _) _)) dvd
      refine le.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (lcm_four u) 2).trans_eq ?_))
      rw [← pow_mul,show 4*u=2*(u*2) by ring,pow_mul 2,show (2:ℕ)^2=4 by decide]
    have f := far_bits (k:=1) pw (by decide) far budget
    rw [one_mul] at f
    have z : K < 128 := by
      have a : s+w < (2*K)^3 := ku.trans_le (Nat.pow_le_pow_left (by omega) _)
      have h := Nat.pow_lt_pow_left (lt_of_not_ge small) (by decide : 2≠0)
      apply Nat.lt_of_mul_lt_mul_right (show K*K^3 < 128*K^3 from ?_)
      linarith only [a,h,uy,Nat.pow_le_pow_left f 2]
    have wy := Nat.pow_le_pow_left (show K+1 ≤ 128 by omega) 3
    omega

/- These are pure integer upper bounds for the endpoint, assuming
only the prime-count ratio estimate. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma small_width_table :
    (List.range 102).all (fun i =>
      let v := i+3
      let w := 2*v
      let x := v^2-1
      let d := w.primesBelow.card
      let bound := if w < 36 then 5000 else if w < 52 then 11000
        else if w < 86 then 31000 else 200000
      decide (d ≤ w ∧ x^w < bound^(w-d))) = true := by
  decide +kernel

lemma narrow_bounds {v w X Y : ℕ} (vv : w=2*v) (vw : 6 ≤ w) (wmax : w < 210)
    (xmax : 4*X < w^2) (py : 0 < Y)
    (main : Y^w ≤ X^w * Y^w.primesBelow.card) :
    Y < if w < 36 then 5000 else if w < 52 then 11000
        else if w < 86 then 31000 else 200000 := by
  have lower : 3 ≤ v := by omega
  have data := List.all_eq_true.mp small_width_table (v-3) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel lower,← vv,decide_eq_true_eq] at data
  by_contra! hi
  have y := Nat.pow_le_pow_left hi (w-w.primesBelow.card)
  have x : X ≤ v^2-1 := by
    rw [vv,mul_pow] at xmax
    omega
  have cap := (Nat.pow_le_pow_left x w).trans_lt (data.2.trans_le y)
  apply (not_le_of_gt cap)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos py w.primesBelow.card)
  rw [← pow_add, Nat.sub_add_cancel data.1]
  exact main

lemma no_high_factor {w t s : ℕ} (rigid : ∀ p : ℕ, Nat.Prime p → w ≤ p →
    (∏ j ∈ range w, (s+j+1)).factorization p =
      (∏ j ∈ range w, (t+j+1)).factorization p)
    {p z : ℕ} (hp : Nat.Prime p) (big : t+w < p)
    (lo : s < z) (hi : z ≤ s+w) (dv : p ∣ z) : False := by
  have d : p ∣ ∏ j ∈ range w,(s+j+1) := by
    have i : z-s-1 ∈ range w := mem_range.mpr (by omega)
    have a := dvd_prod_of_mem (fun j => s+j+1) i
    rw [show s+(z-s-1)+1=z by omega] at a
    exact dv.trans a
  have high := hp.factorization_pos_of_dvd (band_pos w s).ne' d
  rw [rigid p hp (by omega)] at high
  obtain ⟨j,hj,dj⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_factorization_pos high.ne')
  have hl := mem_range.mp hj
  have lb := Nat.le_of_dvd (by omega : 0 < t+j+1) dj
  omega

lemma prime_gcd {a : ℕ}
    (h : (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70) = 1)) :
    a.Prime := by
  rcases h with sm|⟨pa,ha,g⟩
  · exact sm.2
  by_contra np
  have m := Nat.minFac_sq_le_self (by omega : 0 < a) np
  have low := (Nat.minFac_prime (by omega : a≠1)).two_le
  have hi : a.minFac ≤ 70 := by nlinarith
  have d := Nat.dvd_gcd (Nat.minFac_dvd a) (Nat.dvd_factorial (by omega : 0 < a.minFac) hi)
  rw [g] at d
  exact (by omega : a.minFac≠1) (Nat.eq_one_of_dvd_one d)

/-- Each row in the certificate lowers an upper bound on the endpoint.
Either a prime p lies in the band or a prime b dividing z is too large
to divide any factor of the lower band. -/
lemma check_cover {v w s t : ℕ} (vv : w=2*v) (large : 6 ≤ w)
    (xmax : 4*(t+w) < w^2) (far : 2*(t+w) ≤ s+w)
    (rigid : ∀ p : ℕ, Nat.Prime p → w ≤ p →
      (∏ j ∈ range w, (s+j+1)).factorization p =
        (∏ j ∈ range w, (t+j+1)).factorization p)
    (rows : List (ℕ × ℕ × ℕ)) {N : ℕ} {B : ℕ} (top : s+w ≤ N)
    (h : ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ B ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (N :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true)) : s+w ≤ B := by
  induction rows generalizing N with
  | nil =>
    simp at h
    omega
  | cons row rows ih =>
    obtain ⟨p,z,b⟩ := row
    simp only [List.map_cons,List.cons_append,List.zipWith_cons_cons,
        List.all_cons,id_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hb|⟨hp,hb,bz,lg,sh,lim⟩,next⟩
    · exact top.trans hb
    apply ih _ next
    by_contra! bad
    by_cases hi : s < p
    · exact no_high_factor rigid (prime_gcd hp) (by omega) hi (by omega) (dvd_refl _)
    · have vbound : v ≤ (N-p)/2 := by omega
      have step := (Nat.pow_le_pow_left vbound 2).trans lim
      rw [vv] at xmax
      exact no_high_factor rigid (prime_gcd hb) (by nlinarith) (by omega) (by omega) bz

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_0 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 4372 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (4999 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (4999,4999,4999),(4993,4993,4993),(4987,4987,4987),(4973,4981,293),(4973,4975,199),(4973,4973,4973),(4969,4969,4969),
      (4967,4967,4967),(4957,4961,41),(4957,4957,4957),(4951,4951,4951),(4943,4945,43),(4943,4943,4943),(4937,4937,4937),
      (4933,4933,4933),(4931,4931,4931),(4919,4925,197),(4919,4919,4919),(4909,4913,17),(4909,4909,4909),(4903,4903,4903),
      (4889,4897,83),(4889,4891,73),(4889,4889,4889),(4877,4883,257),(4877,4877,4877),(4871,4871,4871),(4861,4865,139),
      (4861,4861,4861),(4831,4855,971),(4831,4849,373),(4831,4843,167),(4831,4837,691),(4831,4831,4831),(4817,4825,193),
      (4817,4819,79),(4817,4817,4817),(4813,4813,4813),(4801,4808,601),(4801,4803,1601),(4801,4801,4801),(4799,4799,4799),
      (4793,4793,4793),(4789,4789,4789),(4787,4787,4787),(4783,4783,4783),(4759,4777,281),(4759,4771,367),(4759,4765,953),
      (4759,4759,4759),(4751,4753,97),(4751,4751,4751),(4733,4745,73),(4733,4739,677),(4733,4733,4733),(4729,4729,4729),
      (4723,4723,4723),(4721,4721,4721),(4703,4716,131),(4703,4710,157),(4703,4705,941),(4703,4703,4703),(4691,4697,61),
      (4691,4691,4691),(4679,4685,937),(4679,4679,4679),(4673,4673,4673),(4663,4667,359),(4663,4663,4663),(4657,4657,4657),
      (4651,4651,4651),(4649,4649,4649),(4643,4643,4643),(4639,4639,4639),(4637,4637,4637),(4621,4631,421),(4621,4625,37),
      (4621,4621,4621),(4603,4615,71),(4603,4609,419),(4603,4603,4603),(4597,4597,4597),(4591,4591,4591),(4583,4585,131),
      (4583,4583,4583),(4567,4577,199),(4567,4571,653),(4567,4567,4567),(4561,4561,4561),(4549,4555,911),(4549,4549,4549),
      (4547,4547,4547),(4523,4541,239),(4523,4535,907),(4523,4529,647),(4523,4523,4523),(4519,4519,4519),(4517,4517,4517),
      (4513,4513,4513),(4507,4507,4507),(4493,4501,643),(4493,4495,31),(4493,4493,4493),(4483,4487,641),(4483,4483,4483),
      (4481,4481,4481),(4463,4475,179),(4463,4469,109),(4463,4463,4463),(4457,4457,4457),(4451,4451,4451),(4447,4447,4447),
      (4441,4441,4441),(4423,4435,887),(4423,4429,103),(4423,4423,4423),(4421,4421,4421),(4409,4415,883),(4409,4409,4409),
      (4397,4403,37),(4397,4397,4397),(4391,4391,4391),(4373,4385,877),(4373,4379,151),(4373,4373,4373)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_1 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 3778 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (4372 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (4363,4367,397),(4363,4363,4363),(4357,4357,4357),(4349,4351,229),(4349,4349,4349),(4339,4343,101),(4339,4339,4339),
      (4337,4337,4337),(4327,4331,71),(4327,4327,4327),(4297,4322,2161),(4297,4317,1439),(4297,4311,479),(4297,4305,41),
      (4297,4299,1433),(4297,4297,4297),(4289,4291,613),(4289,4289,4289),(4283,4283,4283),(4273,4277,47),(4273,4273,4273),
      (4271,4271,4271),(4261,4265,853),(4261,4261,4261),(4259,4259,4259),(4253,4253,4253),(4243,4247,137),(4243,4243,4243),
      (4241,4241,4241),(4231,4236,353),(4231,4231,4231),(4229,4229,4229),(4219,4223,103),(4219,4219,4219),(4217,4217,4217),
      (4211,4211,4211),(4201,4205,29),(4201,4201,4201),(4177,4195,839),(4177,4189,71),(4177,4183,89),(4177,4177,4177),
      (4159,4171,97),(4159,4166,2083),(4159,4160,13),(4159,4159,4159),(4157,4157,4157),(4153,4153,4153),(4139,4148,61),
      (4139,4142,109),(4139,4139,4139),(4133,4133,4133),(4129,4129,4129),(4127,4127,4127),(4111,4121,317),(4111,4115,823),
      (4111,4111,4111),(4099,4105,821),(4099,4099,4099),(4093,4093,4093),(4091,4091,4091),(4079,4085,43),(4079,4079,4079),
      (4073,4073,4073),(4057,4067,83),(4057,4061,131),(4057,4057,4057),(4051,4051,4051),(4049,4049,4049),(4027,4043,311),
      (4027,4037,367),(4027,4031,139),(4027,4027,4027),(4021,4021,4021),(4019,4019,4019),(4013,4013,4013),(4007,4007,4007),
      (4003,4003,4003),(4001,4001,4001),(3989,3995,47),(3989,3989,3989),(3967,3983,569),(3967,3977,97),(3967,3971,19),
      (3967,3967,3967),(3947,3961,233),(3947,3955,113),(3947,3949,359),(3947,3947,3947),(3943,3943,3943),(3931,3937,127),
      (3931,3931,3931),(3929,3929,3929),(3923,3923,3923),(3919,3919,3919),(3917,3917,3917),(3911,3911,3911),(3907,3907,3907),
      (3889,3901,83),(3889,3895,41),(3889,3889,3889),(3881,3883,353),(3881,3881,3881),(3877,3877,3877),(3863,3871,79),
      (3863,3865,773),(3863,3863,3863),(3853,3857,29),(3853,3853,3853),(3851,3851,3851),(3847,3847,3847),(3833,3841,167),
      (3833,3835,59),(3833,3833,3833),(3823,3827,89),(3823,3823,3823),(3821,3821,3821),(3803,3815,109),(3803,3809,293),
      (3803,3803,3803),(3797,3797,3797),(3793,3793,3793),(3779,3787,541),(3779,3781,199),(3779,3779,3779)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_2 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 3190 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (3778 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (3769,3774,37),(3769,3769,3769),(3767,3767,3767),(3761,3761,3761),(3739,3755,751),(3739,3749,163),(3739,3743,197),
      (3739,3739,3739),(3733,3733,3733),(3727,3727,3727),(3719,3721,61),(3719,3719,3719),(3709,3713,79),(3709,3709,3709),
      (3701,3703,23),(3701,3701,3701),(3697,3697,3697),(3691,3691,3691),(3677,3685,67),(3677,3679,283),(3677,3677,3677),
      (3673,3673,3673),(3671,3671,3671),(3659,3665,733),(3659,3659,3659),(3643,3653,281),(3643,3647,521),(3643,3643,3643),
      (3637,3637,3637),(3631,3631,3631),(3623,3625,29),(3623,3623,3623),(3617,3617,3617),(3613,3613,3613),(3607,3607,3607),
      (3593,3601,277),(3593,3595,719),(3593,3593,3593),(3583,3587,211),(3583,3583,3583),(3581,3581,3581),(3571,3576,149),
      (3571,3571,3571),(3559,3565,31),(3559,3559,3559),(3557,3557,3557),(3547,3551,67),(3547,3547,3547),(3541,3541,3541),
      (3539,3539,3539),(3533,3533,3533),(3529,3529,3529),(3527,3527,3527),(3517,3521,503),(3517,3517,3517),(3511,3511,3511),
      (3499,3505,701),(3499,3499,3499),(3491,3493,499),(3491,3491,3491),(3469,3487,317),(3469,3482,1741),(3469,3476,79),
      (3469,3470,347),(3469,3469,3469),(3467,3467,3467),(3463,3463,3463),(3461,3461,3461),(3457,3457,3457),(3449,3451,29),
      (3449,3449,3449),(3433,3443,313),(3433,3437,491),(3433,3433,3433),(3413,3427,149),(3413,3421,311),(3413,3415,683),
      (3413,3413,3413),(3407,3407,3407),(3391,3401,179),(3391,3395,97),(3391,3391,3391),(3389,3389,3389),(3373,3383,199),
      (3373,3377,307),(3373,3373,3373),(3371,3371,3371),(3361,3365,673),(3361,3361,3361),(3359,3359,3359),(3347,3353,479),
      (3347,3347,3347),(3343,3343,3343),(3331,3337,71),(3331,3331,3331),(3329,3329,3329),(3323,3323,3323),(3319,3319,3319),
      (3313,3313,3313),(3307,3307,3307),(3301,3301,3301),(3299,3299,3299),(3271,3295,659),(3271,3291,1097),(3271,3287,173),
      (3271,3281,193),(3271,3275,131),(3271,3271,3271),(3259,3265,653),(3259,3259,3259),(3257,3257,3257),(3253,3253,3253),
      (3251,3251,3251),(3229,3246,541),(3229,3241,463),(3229,3235,647),(3229,3229,3229),(3221,3223,293),(3221,3221,3221),
      (3217,3217,3217),(3209,3211,19),(3209,3209,3209),(3203,3203,3203),(3191,3197,139),(3191,3191,3191)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_3 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 2610 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (3190 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (3187,3187,3187),(3181,3181,3181),(3169,3175,127),(3169,3169,3169),(3167,3167,3167),(3163,3163,3163),(3137,3158,1579),
      (3137,3152,197),(3137,3147,1049),(3137,3141,349),(3137,3137,3137),(3121,3131,101),(3121,3126,521),(3121,3121,3121),
      (3119,3119,3119),(3109,3113,283),(3109,3109,3109),(3089,3103,107),(3089,3097,163),(3089,3091,281),(3089,3089,3089),
      (3083,3083,3083),(3079,3079,3079),(3067,3073,439),(3067,3067,3067),(3061,3061,3061),(3049,3055,47),(3049,3049,3049),
      (3041,3043,179),(3041,3041,3041),(3037,3037,3037),(3023,3031,433),(3023,3025,11),(3023,3023,3023),(3019,3019,3019),
      (3011,3013,131),(3011,3011,3011),(3001,3005,601),(3001,3001,3001),(2999,2999,2999),(2971,2994,499),(2971,2991,997),
      (2971,2985,199),(2971,2979,331),(2971,2973,991),(2971,2971,2971),(2969,2969,2969),(2963,2963,2963),(2957,2957,2957),
      (2953,2953,2953),(2939,2947,421),(2939,2941,173),(2939,2939,2939),(2927,2933,419),(2927,2927,2927),(2917,2921,127),
      (2917,2917,2917),(2909,2911,71),(2909,2909,2909),(2903,2903,2903),(2897,2897,2897),(2887,2891,59),(2887,2887,2887),
      (2879,2881,67),(2879,2879,2879),(2861,2874,479),(2861,2868,239),(2861,2862,53),(2861,2861,2861),(2857,2857,2857),
      (2851,2851,2851),(2843,2845,569),(2843,2843,2843),(2837,2837,2837),(2833,2833,2833),(2819,2827,257),(2819,2821,31),
      (2819,2819,2819),(2803,2813,97),(2803,2807,401),(2803,2803,2803),(2801,2801,2801),(2797,2797,2797),(2791,2791,2791),
      (2789,2789,2789),(2777,2784,29),(2777,2778,463),(2777,2777,2777),(2767,2771,163),(2767,2767,2767),(2753,2761,251),
      (2753,2755,29),(2753,2753,2753),(2749,2749,2749),(2741,2743,211),(2741,2741,2741),(2731,2735,547),(2731,2731,2731),
      (2729,2729,2729),(2719,2723,389),(2719,2719,2719),(2713,2713,2713),(2711,2711,2711),(2707,2707,2707),(2699,2701,73),
      (2699,2699,2699),(2693,2693,2693),(2689,2689,2689),(2687,2687,2687),(2683,2683,2683),(2677,2677,2677),(2671,2671,2671),
      (2663,2665,41),(2663,2663,2663),(2659,2659,2659),(2657,2657,2657),(2647,2651,241),(2647,2647,2647),(2633,2641,139),
      (2633,2635,31),(2633,2633,2633),(2621,2627,71),(2621,2621,2621),(2617,2617,2617),(2609,2611,373)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_4 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 2016 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (2610 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (2609,2609,2609),(2593,2603,137),(2593,2597,53),(2593,2593,2593),(2591,2591,2591),(2579,2585,47),(2579,2579,2579),
      (2557,2575,103),(2557,2569,367),(2557,2563,233),(2557,2557,2557),(2551,2551,2551),(2549,2549,2549),(2543,2543,2543),
      (2539,2539,2539),(2531,2533,149),(2531,2531,2531),(2521,2525,101),(2521,2521,2521),(2503,2515,503),(2503,2509,193),
      (2503,2503,2503),(2477,2497,227),(2477,2492,89),(2477,2486,113),(2477,2480,31),(2477,2477,2477),(2473,2473,2473),
      (2467,2467,2467),(2459,2461,107),(2459,2459,2459),(2447,2453,223),(2447,2447,2447),(2441,2441,2441),(2437,2437,2437),
      (2423,2433,811),(2423,2427,809),(2423,2423,2423),(2417,2417,2417),(2411,2411,2411),(2399,2405,37),(2399,2399,2399),
      (2393,2393,2393),(2389,2389,2389),(2383,2383,2383),(2381,2381,2381),(2377,2377,2377),(2371,2371,2371),(2357,2365,43),
      (2357,2359,337),(2357,2357,2357),(2351,2351,2351),(2347,2347,2347),(2341,2341,2341),(2339,2339,2339),(2333,2333,2333),
      (2311,2327,179),(2311,2321,211),(2311,2315,463),(2311,2311,2311),(2309,2309,2309),(2297,2303,47),(2297,2297,2297),
      (2293,2293,2293),(2287,2287,2287),(2281,2281,2281),(2273,2275,13),(2273,2273,2273),(2269,2269,2269),(2267,2267,2267),
      (2251,2263,73),(2251,2257,61),(2251,2251,2251),(2243,2245,449),(2243,2243,2243),(2239,2239,2239),(2237,2237,2237),
      (2221,2231,97),(2221,2225,89),(2221,2221,2221),(2213,2215,443),(2213,2213,2213),(2207,2207,2207),(2203,2203,2203),
      (2179,2198,157),(2179,2192,137),(2179,2186,1093),(2179,2180,109),(2179,2179,2179),(2161,2174,1087),(2161,2168,271),
      (2161,2162,47),(2161,2161,2161),(2153,2155,431),(2153,2153,2153),(2143,2147,113),(2143,2143,2143),(2141,2141,2141),
      (2137,2137,2137),(2131,2131,2131),(2129,2129,2129),(2113,2123,193),(2113,2117,73),(2113,2113,2113),(2111,2111,2111),
      (2099,2105,421),(2099,2099,2099),(2089,2093,23),(2089,2089,2089),(2087,2087,2087),(2083,2083,2083),(2081,2081,2081),
      (2069,2075,83),(2069,2069,2069),(2063,2063,2063),(2053,2057,17),(2053,2053,2053),(2039,2047,89),(2039,2041,157),
      (2039,2039,2039),(2029,2033,107),(2029,2029,2029),(2027,2027,2027),(2017,2021,47),(2017,2017,2017)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_5 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 1438 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (2016 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (2011,2011,2011),(2003,2005,401),(2003,2003,2003),(1999,1999,1999),(1997,1997,1997),(1993,1993,1993),(1987,1987,1987),
      (1979,1981,283),(1979,1979,1979),(1973,1973,1973),(1951,1967,281),(1951,1961,53),(1951,1955,23),(1951,1951,1951),
      (1949,1949,1949),(1933,1943,67),(1933,1937,149),(1933,1933,1933),(1931,1931,1931),(1913,1926,107),(1913,1921,113),
      (1913,1915,383),(1913,1913,1913),(1907,1907,1907),(1901,1901,1901),(1889,1895,379),(1889,1889,1889),(1879,1883,269),
      (1879,1879,1879),(1877,1877,1877),(1873,1873,1873),(1871,1871,1871),(1867,1867,1867),(1861,1861,1861),(1847,1855,53),
      (1847,1849,43),(1847,1847,1847),(1831,1841,263),(1831,1835,367),(1831,1831,1831),(1823,1825,73),(1823,1823,1823),
      (1811,1817,79),(1811,1811,1811),(1801,1805,19),(1801,1801,1801),(1789,1795,359),(1789,1789,1789),(1787,1787,1787),
      (1783,1783,1783),(1777,1777,1777),(1759,1772,443),(1759,1766,883),(1759,1760,11),(1759,1759,1759),(1753,1753,1753),
      (1747,1747,1747),(1741,1741,1741),(1733,1735,347),(1733,1733,1733),(1723,1727,157),(1723,1723,1723),(1721,1721,1721),
      (1709,1717,101),(1709,1711,59),(1709,1709,1709),(1699,1703,131),(1699,1699,1699),(1697,1697,1697),(1693,1693,1693),
      (1669,1687,241),(1669,1684,421),(1669,1678,839),(1669,1672,19),(1669,1669,1669),(1667,1667,1667),(1663,1663,1663),
      (1657,1657,1657),(1637,1651,127),(1637,1645,47),(1637,1639,149),(1637,1637,1637),(1627,1631,233),(1627,1627,1627),
      (1621,1621,1621),(1619,1619,1619),(1613,1613,1613),(1609,1609,1609),(1607,1607,1607),(1601,1601,1601),(1597,1597,1597),
      (1583,1591,43),(1583,1585,317),(1583,1583,1583),(1579,1579,1579),(1571,1573,13),(1571,1571,1571),(1567,1567,1567),
      (1559,1561,223),(1559,1559,1559),(1553,1553,1553),(1549,1549,1549),(1543,1543,1543),(1531,1537,53),(1531,1531,1531),
      (1523,1525,61),(1523,1523,1523),(1511,1517,41),(1511,1511,1511),(1499,1505,43),(1499,1499,1499),(1493,1493,1493),
      (1489,1489,1489),(1487,1487,1487),(1483,1483,1483),(1481,1481,1481),(1471,1475,59),(1471,1471,1471),(1459,1465,293),
      (1459,1459,1459),(1453,1453,1453),(1451,1451,1451),(1447,1447,1447),(1439,1441,131),(1439,1439,1439)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_6 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 852 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (1438 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (1433,1433,1433),(1429,1429,1429),(1427,1427,1427),(1423,1423,1423),(1409,1417,109),(1409,1411,83),(1409,1409,1409),
      (1399,1403,61),(1399,1399,1399),(1381,1393,199),(1381,1387,73),(1381,1381,1381),(1373,1375,11),(1373,1373,1373),
      (1367,1367,1367),(1361,1361,1361),(1327,1355,271),(1327,1351,193),(1327,1345,269),(1327,1339,103),(1327,1333,43),
      (1327,1327,1327),(1321,1321,1321),(1319,1319,1319),(1307,1313,101),(1307,1307,1307),(1303,1303,1303),(1301,1301,1301),
      (1297,1297,1297),(1291,1291,1291),(1289,1289,1289),(1283,1283,1283),(1279,1279,1279),(1277,1277,1277),(1259,1273,67),
      (1259,1267,181),(1259,1261,97),(1259,1259,1259),(1249,1253,179),(1249,1249,1249),(1237,1243,113),(1237,1237,1237),
      (1231,1231,1231),(1229,1229,1229),(1223,1223,1223),(1217,1217,1217),(1213,1213,1213),(1201,1207,71),(1201,1201,1201),
      (1193,1195,239),(1193,1193,1193),(1187,1187,1187),(1181,1181,1181),(1171,1175,47),(1171,1171,1171),(1163,1165,233),
      (1163,1163,1163),(1153,1157,89),(1153,1153,1153),(1151,1151,1151),(1129,1145,229),(1129,1139,67),(1129,1133,103),
      (1129,1129,1129),(1123,1123,1123),(1117,1117,1117),(1109,1111,101),(1109,1109,1109),(1103,1103,1103),(1097,1097,1097),
      (1093,1093,1093),(1091,1091,1091),(1087,1087,1087),(1069,1082,541),(1069,1076,269),(1069,1070,107),(1069,1069,1069),
      (1063,1063,1063),(1061,1061,1061),(1051,1055,211),(1051,1051,1051),(1049,1049,1049),(1039,1043,149),(1039,1039,1039),
      (1033,1033,1033),(1031,1031,1031),(1021,1025,41),(1021,1021,1021),(1019,1019,1019),(1013,1013,1013),(1009,1009,1009),
      (997,1003,59),(997,997,997),(991,991,991),(983,985,197),(983,983,983),(977,977,977),(971,971,971),
      (967,967,967),(953,962,37),(953,956,239),(953,953,953),(947,947,947),(941,941,941),(937,937,937),
      (929,931,19),(929,929,929),(919,923,71),(919,919,919),(911,913,83),(911,911,911),(907,907,907),
      (887,904,113),(887,898,449),(887,892,223),(887,887,887),(883,883,883),(881,881,881),(877,877,877),
      (863,871,67),(863,865,173),(863,863,863),(859,859,859),(857,857,857),(853,853,853)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_7 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 286 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (852 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (839,848,53),(839,842,421),(839,839,839),(829,833,17),(829,829,829),(827,827,827),(823,823,823),
      (821,821,821),(811,815,163),(811,811,811),(809,809,809),(797,803,73),(797,797,797),(787,791,113),
      (787,787,787),(773,781,71),(773,775,31),(773,773,773),(769,769,769),(761,763,109),(761,761,761),
      (757,757,757),(751,751,751),(743,745,149),(743,743,743),(739,739,739),(733,733,733),(727,727,727),
      (719,721,103),(719,719,719),(709,713,31),(709,709,709),(701,703,37),(701,701,701),(691,695,139),
      (691,691,691),(683,685,137),(683,683,683),(677,677,677),(673,673,673),(661,667,29),(661,661,661),
      (659,659,659),(653,653,653),(647,647,647),(643,643,643),(641,641,641),(631,635,127),(631,631,631),
      (619,626,313),(619,620,31),(619,619,619),(617,617,617),(613,613,613),(607,607,607),(601,601,601),
      (599,599,599),(593,593,593),(587,587,587),(577,581,83),(577,577,577),(571,571,571),(569,569,569),
      (563,563,563),(557,557,557),(547,551,29),(547,547,547),(541,541,541),(523,535,107),(523,530,53),
      (523,524,131),(523,523,523),(521,521,521),(509,515,103),(509,509,509),(503,503,503),(499,499,499),
      (491,493,29),(491,491,491),(487,487,487),(479,481,37),(479,479,479),(467,473,43),(467,467,467),
      (463,463,463),(461,461,461),(457,457,457),(449,451,41),(449,449,449),(443,443,443),(439,439,439),
      (433,433,433),(431,431,431),(421,425,17),(421,421,421),(419,419,419),(409,413,59),(409,409,409),
      (401,403,31),(401,401,401),(397,397,397),(389,391,23),(389,389,389),(383,383,383),(379,379,379),
      (373,373,373),(367,367,367),(359,361,19),(359,359,359),(353,353,353),(349,349,349),(347,347,347),
      (337,341,31),(337,337,337),(331,331,331),(317,326,163),(317,321,107),(317,317,317),(313,313,313),
      (311,311,311),(307,307,307),(293,301,43),(293,295,59),(293,293,293),(283,287,41)],?_⟩
  decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma cover_8 :
    ∃ rows : List (ℕ × ℕ × ℕ),
    ((List.zipWith (fun (y : ℕ) (row : ℕ × ℕ × ℕ) =>
      let p := row.1
      let z := row.2.1
      let b := row.2.2
      let valid (a : ℕ) := (a ≤ 70 ∧ a.Prime) ∨ (2 ≤ a ∧ a ≤ 5000 ∧ a.gcd (Nat.factorial 70)=1)
      decide (y ≤ 10 ∨ (valid p ∧ valid b ∧ b ∣ z ∧ y < 2*p ∧ y < z+6 ∧ ((y-p)/2)^2 ≤ b)))
      (286 :: rows.map (fun r => max r.1 r.2.1 - 1)) (rows ++ [(0,0,0)])).all id = true) := by
  refine ⟨[
      (283,283,283),(281,281,281),(277,277,277),(271,271,271),(269,269,269),(263,263,263),(257,257,257),
      (251,251,251),(241,246,41),(241,241,241),(239,239,239),(233,233,233),(229,229,229),(227,227,227),
      (223,223,223),(211,217,31),(211,211,211),(199,205,41),(199,199,199),(197,197,197),(193,193,193),
      (191,191,191),(181,185,37),(181,181,181),(179,179,179),(173,173,173),(167,167,167),(163,163,163),
      (157,157,157),(151,151,151),(149,149,149),(139,145,29),(139,139,139),(137,137,137),(131,131,131),
      (127,127,127),(113,122,61),(113,116,29),(113,113,113),(109,109,109),(107,107,107),(103,103,103),
      (101,101,101),(97,97,97),(89,91,13),(89,89,89),(83,83,83),(79,79,79),(73,73,73),
      (71,71,71),(67,67,67),(61,61,61),(59,59,59),(53,53,53),(47,47,47),(43,43,43),
      (41,41,41),(37,37,37),(31,31,31),(29,29,29),(23,23,23),(19,19,19),(17,17,17),
      (13,13,13),(11,11,11)],?_⟩
  decide +kernel

lemma small_far_impossible {v w s t : ℕ} (vv : w=2*v) (large : 6 ≤ w)
    (xmax : 4*(t+w) < w^2) (far : 2*(t+w) ≤ s+w)
    (rigid : ∀ p : ℕ, Nat.Prime p → w ≤ p →
      (∏ j ∈ range w, (s+j+1)).factorization p =
        (∏ j ∈ range w, (t+j+1)).factorization p)
    (bound : s+w < 5000) : False := by
  have b0 : s+w ≤ 4999 := by omega
  obtain ⟨r0,h0⟩ := cover_0
  have b1 := check_cover vv large xmax far rigid r0 b0 h0
  obtain ⟨r1,h1⟩ := cover_1
  have b2 := check_cover vv large xmax far rigid r1 b1 h1
  obtain ⟨r2,h2⟩ := cover_2
  have b3 := check_cover vv large xmax far rigid r2 b2 h2
  obtain ⟨r3,h3⟩ := cover_3
  have b4 := check_cover vv large xmax far rigid r3 b3 h3
  obtain ⟨r4,h4⟩ := cover_4
  have b5 := check_cover vv large xmax far rigid r4 b4 h4
  obtain ⟨r5,h5⟩ := cover_5
  have b6 := check_cover vv large xmax far rigid r5 b5 h5
  obtain ⟨r6,h6⟩ := cover_6
  have b7 := check_cover vv large xmax far rigid r6 b6 h6
  obtain ⟨r7,h7⟩ := cover_7
  have b8 := check_cover vv large xmax far rigid r7 b7 h7
  obtain ⟨r8,h8⟩ := cover_8
  have b9 := check_cover vv large xmax far rigid r8 b8 h8
  omega

lemma reduce_tail {v w X Y : ℕ} (vv : w=2*v) (large : 6 ≤ w)
    (xmax : 4*X < w^2) (far : 2*X ≤ Y) (xw : w ≤ X)
    (ymax : Y < 512*w^2) (yc : Y < 2^60)
    (main : Y^w ≤ X^w * Y^w.primesBelow.card)
    (tail : ∀ p : ℕ, p.Prime → p ≤ Y → min w (Y-X) ≤ Y-p)
    (gaps : ∀ Y : ℕ, 5000 ≤ Y → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476) :
    Y < 5000 := by
  by_contra! big
  obtain ⟨p,hp,le,hg⟩ := gaps Y big yc
  have low : w ≤ Y-p := by have := tail p hp le;omega
  have m : w < 1476 := by split_ifs at hg <;> omega
  have u := Nat.pow_le_pow_left (show w ≤ 1475 by omega) 2
  rw [if_pos (show Y < 1200000000 by omega)] at hg
  have a : w < 282 := by split_ifs at hg <;> omega
  have c := Nat.pow_le_pow_left (show w ≤ 281 by omega) 2
  rw [if_pos (show Y < 42000000 by omega)] at hg
  have d : w < 210 := by split_ifs at hg <;> omega
  have r := narrow_bounds vv large d xmax (by omega) main
  have z : Y < 200000 := by split_ifs at r <;> omega
  rw [if_pos z] at hg
  have z₁ : w < 86 := by split_ifs at hg <;> omega
  rw [if_pos z₁] at r
  have z₂ : Y < 31000 := by split_ifs at r <;> omega
  rw [if_pos z₂] at hg
  have z₃ : w < 52 := by split_ifs at hg <;> omega
  rw [if_pos z₃] at r
  have z₄ : Y < 11000 := by split_ifs at r <;> omega
  rw [if_pos z₄] at hg
  rw [if_pos (by omega : w < 36)] at r
  omega

/-- The only external numerical input needed here is the specified
finite list of prime-gap bounds. The cover up to 4999 is checked
directly above. -/
lemma close_window {s t w v u q : ℕ} (hw : 0 < w) (hv : 0 < v) (vw : v < w)
    (lt : t<s) (hx : 4*(t+w) < w^2)
    (hy : s+w ≤ (t+w)^2) (main : (s+w)^w ≤ (t+w)^w*(s+w)^w.primesBelow.card)
    (hu : 2 ≤ u) (hq : q=w/w.gcd v) (uy : u^q ≤ s+w)
    (tail : ∀ p : ℕ, Nat.Prime p → p ≤ s+w → min w (s-t) ≤ s+w-p)
    (gaps : q=2 → ∀ Y : ℕ, 5000 ≤ Y → Y < 2^60 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ Y ∧ Y-p <
      if Y < 11000 then 36 else if Y < 31000 then 52 else
      if Y < 200000 then 86 else if Y < 42000000 then 210 else
      if Y < 1200000000 then 282 else 1476) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w s ∣ P w t*u.lcmUpto^q →
    (∀ p : ℕ, Nat.Prime p → q ∣ (P w s).factorization p - (P w t).factorization p) →
    (∀ p : ℕ, Nat.Prime p → w ≤ p → (P w s).factorization p = (P w t).factorization p) →
    s+w < 2*(t+w) := by
  intro P dvd law rigid
  have top : ∀ p : ℕ, Nat.Prime p → p ≤ s+w → min w (s+w-(t+w)) ≤ s+w-p := by
    rw [show s+w-(t+w)=s-t by omega]
    exact tail
  have qdv : q ∣ w := by
    rw [hq]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have wq := width_ge hv vw
  rw [← hq] at wq
  by_cases higher : 3 ≤ q
  · exact near_forced hw (by omega) hx hy main (root_ratio lt dvd) hu higher uy qdv top
  have sq : q=2 := by omega
  have wv := wq.2.mp sq
  have large : 6 ≤ w := by
    have : 5 ≤ w := by nlinarith
    omega
  rw [sq] at uy law dvd
  by_contra! far
  have ymax := uniform_ceiling hw (by omega) hx hy main
  have yc := (far_square_finite hw far hx ymax uy dvd law).2
  have final := reduce_tail wv large hx far (by omega) ymax yc main top (gaps sq)
  exact small_far_impossible wv large hx far rigid final

lemma cubic_height {q u w n δ : ℕ} (pn : 0 < n) (hu : 2 ≤ u)
    (hq : 3 ≤ q) (un : u^q ≤ n) (le : 8*δ*n ≤ 25*q*u*w) :
    δ^3*n^2 ≤ (10*w)^3 := by
  have a := Nat.pow_le_pow_left le 3
  have c := (cube_tight hq hu).trans (Nat.mul_le_mul_left _ un)
  apply Nat.le_of_mul_le_mul_right _ pn
  linarith only [a,Nat.mul_le_mul_right (w^3) c,Nat.zero_le (w^3*n)]

lemma quadratic_height {u w n δ : ℕ} (pn : 0 < n) (un : u^2 ≤ n)
    (le : 8*δ*n ≤ 25*2*u*w) : δ^2*n ≤ (7*w)^2 := by
  have a := Nat.pow_le_pow_left le 2
  apply Nat.le_of_mul_le_mul_right _ pn
  linarith only [a,Nat.mul_le_mul_right (w^2) un,Nat.zero_le (w^2*n)]

/- A short form of Cohn's argument for odd Fibonacci indices.
The only recurrence needed for the Lucas modulus is L -> L^2-2.
See J. H. E. Cohn, Square Fibonacci Numbers, Etc., Fibonacci Quarterly 2 (1964). -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/mo-498971.R2.lean (via LTS Wiki)
-- Prime-divisor lemma adapted from @UlteriorAI.
lemma prime_three_mod_four (N : ℕ) : N % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 4 = 3 := by
  induction N using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime q hq => exact fun h => ⟨q, hq, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h
    have tab : ∀ i j : Fin 4, (i.val * j.val) % 4 = 3 → i.val = 3 ∨ j.val = 3 := by decide
    rcases tab ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨b % 4, Nat.mod_lt _ (by decide)⟩
      (by simpa only [← Nat.mul_mod] using h) with ha | hb
    · obtain ⟨q, hq, hd, h4⟩ := iha ha
      exact ⟨q, hq, dvd_mul_of_dvd_left hd _, h4⟩
    · obtain ⟨q, hq, hd, h4⟩ := ihb hb
      exact ⟨q, hq, dvd_mul_of_dvd_right hd _, h4⟩

lemma fib_double_shift (k : ℕ) :
    ∃ L : ℕ, L%4=3 ∧ ∀ a : ℕ,
      Nat.fib (a+2*(2^(k+1)))+Nat.fib a = L * Nat.fib (a+2^(k+1)) := by
  induction k with
  | zero =>
    refine ⟨3,rfl,?_⟩
    intro a
    change Nat.fib (a+2+2)+Nat.fib a=3*Nat.fib (a+2)
    rw [Nat.fib_add_two,Nat.fib_add_two (n:=a+1),Nat.fib_add_two]
    omega
  | succ k ih =>
    obtain ⟨L,hL,step⟩ := ih
    refine ⟨L^2-2,?_,?_⟩
    · have lo : 2 ≤ L^2 := by nlinarith [show 3 ≤ L by omega]
      have m : L^2%4=1 := by rw [Nat.pow_mod,hL]
      omega
    intro a
    let d := 2^(k+1)
    have u := step a
    have v := step (a+d)
    have w := step (a+2*d)
    change Nat.fib (a+2*d)+Nat.fib a=L*Nat.fib (a+d) at u
    change Nat.fib (a+d+2*d)+Nat.fib (a+d)=L*Nat.fib (a+d+d) at v
    change Nat.fib (a+2*d+2*d)+Nat.fib (a+2*d)=L*Nat.fib (a+2*d+d) at w
    rw [show 2^(k+1+1)=2*d by unfold d;rw [pow_succ];ring]
    rw [show a+2*(2*d)=a+2*d+2*d by omega,Nat.sub_mul]
    rw [show a+d+2*d=a+2*d+d by omega,show a+d+d=a+2*d by omega] at v
    have eq : Nat.fib (a+2*d+2*d)+Nat.fib a+2*Nat.fib (a+2*d) =
        L^2*Nat.fib (a+2*d) := by
      linarith only [u,w,congrArg (fun t => L*t) v]
    omega

lemma odd_stride (m : ℕ) (pos : 0 < m) :
    ∃ q : ℕ, q.Prime ∧ q%4=3 ∧
      (Nat.fib (4*m) : ZMod q)=0 ∧ (Nat.fib (4*m+1) : ZMod q)= -1 := by
  obtain ⟨k,u,odd,h⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨L,r,step⟩ := fib_double_shift k
  obtain ⟨q,hq,dq,qr⟩ := prime_three_mod_four L r
  have hz : (L:ZMod q)=0 := (ZMod.natCast_eq_zero_iff L q).mpr dq
  let d := 2*(2^(k+1))
  have shift (i : ℕ) : (Nat.fib (i+d):ZMod q) = -(Nat.fib i:ZMod q) := by
    have z := congrArg (fun t : ℕ => (t:ZMod q)) (step i)
    rw [Nat.cast_add,Nat.cast_mul,hz,zero_mul] at z
    exact eq_neg_of_add_eq_zero_left z
  have rep (j i : ℕ) :
      (Nat.fib (i+d*(2*j+1)):ZMod q) = -(Nat.fib i:ZMod q) := by
    induction j with
    | zero => simpa using shift i
    | succ j ih =>
      rw [show i+d*(2*(j+1)+1) = i+d*(2*j+1)+d+d by ring,
        shift,shift,neg_neg]
      exact ih
  obtain ⟨j,hj⟩ := odd
  have e : 4*m=d*(2*j+1) := by rw [h,hj];unfold d;rw [pow_succ];ring
  refine ⟨q,hq,qr,?_,?_⟩
  · simpa [← e] using rep j 0
  · simpa only [← e,Nat.add_comm 1,Nat.fib_one,Nat.cast_one] using rep j 1

theorem fib_odd_square {n a : ℕ} (hn : Odd n) (sq : Nat.fib n=a^2) : n=1 := by
  by_contra b
  have step : ∃ m, 0 < m ∧ (n=4*m+1 ∨ n+1=4*m) := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨(n+1)/4,by omega,by omega⟩
  obtain ⟨m,pos,e⟩ := step
  obtain ⟨q,hq,qr,zero,one⟩ := odd_stride m pos
  have : Fact q.Prime := ⟨hq⟩
  have neg : (Nat.fib n : ZMod q)= -1 := by
    rcases e with e|e
    · rwa [e]
    rw [← e] at zero one
    rw [Nat.fib_add_two,Nat.cast_add,zero,add_zero] at one
    exact one
  rw [sq,Nat.cast_pow,pow_two] at neg
  exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(a:ZMod q),neg.symm⟩) qr

/-- Descend by two Fibonacci steps to preserve the sign of the norm. -/
lemma fib_norm {x y : ℕ} (le : y ≤ x) (positive : 0 < y)
    (eq : x^2+1=x*y+y^2) :
    ∃ k : ℕ, x=Nat.fib (2*k+2) ∧ y=Nat.fib (2*k+1) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases same : y=x
    · subst y
      have lx : x=1 := by nlinarith
      exact ⟨0,by simp [lx],by simp [lx]⟩
    have xlt : x < 2*y := by
      by_contra! a
      nlinarith
    have hi : 3*y ≤ 2*x := by
      by_contra! a
      have hy : 2 ≤ y := by omega
      have p : (2*(x:ℤ)-y)^2 < (2*(y:ℤ))^2 := by
        have ex : (y:ℤ) ≤ x := by exact_mod_cast le
        have h' : 3*(y:ℤ)>2*x := by exact_mod_cast a
        have pos : (0:ℤ)<y := by positivity
        nlinarith only [mul_pos (show (0:ℤ)<2*y-(2*x-y) by linarith) (show (0:ℤ)<2*y+(2*x-y) by linarith)]
      zify at eq hy
      nlinarith
    let a := x-y
    let b := 2*y-x
    have ax : x=a+y := by unfold a;omega
    have by' : y=a+b := by unfold b;omega
    have small : a^2+1=a*b+b^2 := by
      rw [ax,by'] at eq
      linarith only [eq]
    obtain ⟨k,ka,kb⟩ := ih a (by omega) (by omega : b ≤ a) (by omega) small
    refine ⟨k+1,?_,?_⟩
    · rw [show 2*(k+1)+2=2*k+2+2 by omega,Nat.fib_add_two,← ka,
        show 2*k+2+1=2*k+1+2 by omega,Nat.fib_add_two,← kb,
        show 2*k+1+1=2*k+2 by omega,← ka]
      omega
    · rw [show 2*(k+1)+1=2*k+1+2 by omega,Nat.fib_add_two,← kb,
        show 2*k+1+1=2*k+2 by omega,← ka]
      omega

lemma square_norm {x y v : ℕ} (le : y ≤ x) (pos : 0 < y)
    (eq : x^2+1=x*y+y^2) (prod : x*y=v^2) : v=1 := by
  have cop : y.Coprime x := by
    apply Nat.coprime_of_dvd
    intro p hp py px
    have d := dvd_add (dvd_mul_of_dvd_right py x) (dvd_pow py (by decide : 2≠0))
    rw [← eq] at d
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow px (by decide : 2≠0))).mpr d)
  have unit : IsUnit (GCDMonoid.gcd y x) := by
    rw [show GCDMonoid.gcd y x=1 from cop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow unit ((mul_comm _ _).trans prod)
  obtain ⟨k,hx,hy⟩ := fib_norm le pos eq
  have fk := fib_odd_square (show Odd (2*k+1) from ⟨k,rfl⟩) (hy.symm.trans hu)
  have kz : k=0 := by omega
  subst k
  norm_num at hx hy
  nlinarith

lemma minus_square {x v : ℕ} (pos : 0 < x) (pv : 1 < v)
    (h : (2*x)^4=4*v^2*(2*x)^2+(v^2-1)^2) : False := by
  have sq : (2*x)^2 ∣ (v^2-1)^2 := by
    have d : (2*x)^2 ∣ (2*x)^4 := pow_dvd_pow _ (by decide)
    rw [h] at d
    exact (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr d
  obtain ⟨y,e⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp sq
  rw [e] at h
  have h₂ : (2*x)^2=4*v^2+y^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (2*x)^2 by positivity)
    linarith only [h]
  have yy : y%2=0 := by
    by_contra z
    have odd : y%2=1 := by omega
    have y1 : y^2%2=1 := by rw [Nat.pow_mod,odd]
    have s : (2*x)^2%2=0 := by rw [Nat.pow_mod];simp
    omega
  let b := y/2
  have yb : y=2*b := by unfold b;omega
  rw [yb] at h₂ e
  have eq : v^2=4*x*b+1 := by
    have e' : 1 ≤ v^2 := by nlinarith
    rw [show 2*x*(2*b)=4*x*b by ring] at e
    omega
  have core : x^2=v^2+b^2 := by linarith only [h₂]
  have bx : b < x := by nlinarith
  let X := x+b
  let Y := x-b
  have diff : x=Y+b := by unfold Y;omega
  have sum : X=Y+2*b := by unfold X;omega
  have norm : X^2+1=X*Y+Y^2 := by
    rw [sum]
    rw [diff] at eq core
    linarith only [eq,core]
  have product : X*Y=v^2 := by
    rw [sum]
    rw [diff] at core
    linarith only [core]
  have := square_norm (by omega) (by omega) norm product
  omega

lemma quadratic_form {t i v : ℕ} (h : v=2*i+1) (pv : 1 < v)
    (eq : (t+1)*((t+i+v+1)*(t+i+v+2))^2 =
      (t+2*v+1)*((t+i+1)*(t+i+2))^2) : False := by
  let x := t+v+1
  have pos : 0 < x := by unfold x; omega
  apply minus_square pos pv
  have one : 1 ≤ v^2 := by nlinarith
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < v)
  unfold x
  zify [one] at eq ⊢
  rw [h] at eq ⊢
  push_cast at eq ⊢
  linarith only [eq]

lemma unit_margin_case {t i v r w s : ℕ} (hi : 0 < i) (hw : w=i+v+r)
    (sym : w=2*v) (close : s=t+1) (near : r=i+1) :
    let P (n u : ℕ) := ∏ j ∈ range n, (u+j+1)
    P w t ^ v * P v (s+r)^w ≠ P w s ^ v * P v (t+i)^w := by
  intro P e
  have shape : v=2*i+1 := by omega
  have same : P w t * P v (s+r)^2=P w s * P v (t+i)^2 := by
    apply Nat.pow_left_injective (by omega : v≠0)
    dsimp only
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← sym]
    exact e
  have short (u x : ℕ) : P u (x+1)*(x+1)=(x+u+1)*P u x := by
    have a := exchange_band x u 1
    simpa [P] using a
  have outer : P w s*(t+1)=(t+2*v+1)*P w t := by
    rw [close]
    exact (short w t).trans (by rw [sym])
  have inner : P v (s+r)*((t+i+1)*(t+i+2)) =
      ((t+i+v+1)*(t+i+v+2))*P v (t+i) := by
    have g := exchange_band (t+i) v 2
    rw [show s+r=t+i+2 by omega]
    have two (x : ℕ) : (∏ j ∈ range 2, (x+j+1))=(x+1)*(x+2) := by
      simp [prod_range_succ]
    simpa only [two] using g
  apply quadratic_form (t:=t) shape (by omega)
  have p : 0 < P w t * P v (t+i)^2 := Nat.mul_pos (band_pos _ _) (pow_pos (band_pos _ _) _)
  apply Nat.mul_left_cancel p
  calc
    _ = (t+1)*P w t*(((t+i+v+1)*(t+i+v+2))*P v (t+i))^2 := by ring
    _ = (t+1)*(P w t*P v (s+r)^2)*((t+i+1)*(t+i+2))^2 := by rw [← inner];ring
    _ = (P w s*(t+1))*P v (t+i)^2*((t+i+1)*(t+i+2))^2 := by rw [same];ring
    _ = _ := by rw [outer];ring

lemma proper_power {w q : ℕ} (hw : 4 ≤ w) (limit : 2*2^q < w^2) : q<w := by
  have fact (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have t : (m+1)^2 ≤ 2*m^2 := by nlinarith
      rw [pow_succ 2]
      linarith only [ih,t]
  by_contra! bad
  have := (fact w hw).trans (Nat.pow_le_pow_right (by decide : 0 < 2) bad)
  omega

/- In the higher-power case even the auxiliary hypothesis q=2 → H3
is vacuous. This makes that part of the reduction independent of any
external table. -/
set_option maxHeartbeats 1800000 in
lemma window_cases {i r t s v w : ℕ}
    (hv : 0 < v) (hi : 0 < i) (hr : 0 < r) (lt : t < s)
    (hw : w=i+v+r) (square : H1) (higher : H2) (data : w=2*v → H3) :
    let P (n z : ℕ) := ∏ j ∈ range n,(z+j+1)
    P w t ^ v * P v (s+r)^w ≠ P w s ^ v * P v (t+i)^w := by
  intro P eq
  let q := w/w.gcd v
  let n := t+w+s
  have pw : 0 < w := by omega
  have vw : v<w := by omega
  have pn : 0 < n := by unfold n; omega
  obtain ⟨ir,_,hx⟩ := collision_geometry hw hi hr hv lt eq
  have full := (margin_scale hw ir hv lt eq).1
  have defq : 2 ≤ q ∧ (q=2 ↔ w=2*v) := width_ge hv vw
  have law (p : ℕ) (hp : Nat.Prime p) :
      q ∣ (P w s).factorization p - (P w t).factorization p ∧
        p^((P w s).factorization p - (P w t).factorization p) ≤ s+w :=
    gap_pow (i:=i) (r:=r) hp pw eq
  have inc : P w t < P w s := prod_lt_prod_of_nonempty
    (fun j _ => by omega) (fun j _ => by omega) (nonempty_range_iff.mpr pw.ne')
  obtain ⟨u,hu,up,dvd⟩ := root_lcm (band_pos w s) (band_pos w t) inc
    (by omega : 0 < q) (Y:=s+w) law
  obtain ⟨rigid,hy,cmp⟩ := endpoint_control hv hw hi hr lt eq
  have tail (p : ℕ) (hp : p.Prime) (le : p ≤ s+w) : min w (s-t) ≤ s+w-p := by
    by_contra! h
    exact no_high_factor rigid hp (by omega) (by omega) le (dvd_refl p)
  have inn (p : ℕ) (hp : p.Prime) (le : p ≤ s+r+v) : min v (s-t+(r-i)) ≤ s+r+v-p := by
    by_contra! h
    exact inner_free hv vw hw eq p (by omega) le hp
  have sieve := short_gaps (v:=v) (r:=r) (i:=i) pw lt eq
  have close := close_window pw hv vw lt hx hy cmp hu rfl up tail
    (fun h => data (defq.2.mp h)) dvd (fun p hp => (law p hp).1) rigid
  have un : u^q ≤ n := up.trans (by unfold n; omega)
  obtain ⟨cost,bound⟩ := budgets (n:=n) rfl hv hw ir lt close defq.1 hu up eq dvd
    (fun p hp => (law p hp).1)
  by_cases sq : q=2
  · have sym := defq.2.mp sq
    have off : s≠t+1 ∨ r≠i+1 := by
      by_contra! both
      exact unit_margin_case hi hw sym both.1 both.2 eq
    rw [sq] at cost bound un
    have height := quadratic_height pn un cost
    rw [show w/w.gcd v=2 from sq] at sieve
    have same : P w t * P v (s+r)^2 = P w s * P v (t+i)^2 := by
      apply Nat.pow_left_injective hv.ne'
      dsimp only
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← sym]
      exact eq
    subst w
    exact square i v r t s hi hv ir lt sym off bound height close hx full tail inn rigid sieve same
  · have q3 : 3 ≤ q := by omega
    have height := cubic_height pn hu q3 un cost
    have limit := (Nat.pow_le_pow_left hu q).trans up
    have index := proper_power (w:=w) (q:=q) (by omega) (by omega)
    subst w
    exact higher i v r t s hi hv ir lt q3 limit index bound height close hx full tail inn rigid sieve eq

theorem main : H1 → H2 → H3 → OMA.R_mo_80550_R2.H2 := by
  intro sq high gaps n a b c d ac cd db bn mid _ e
  obtain ⟨i,r,s,t,hi,hr,lt,hw,_,eq⟩ := normal_form n a b c d ac cd db bn mid e
  exact window_cases (by omega : 0 < d-c) hi hr lt hw sq high (fun _ => gaps) eq

end OMA.R_mo_80550_R2_H2_R1

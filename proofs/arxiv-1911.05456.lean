import OMAStatements.S_arxiv_1911_05456

/- Zhi-Wei Sun posed the mixed trinomial series identity. Evyrrun formalized its statement. -/

namespace OMA.SunProof
open Filter Topology Real

/- An integer polynomial of bounded coefficient size is determined by one sufficiently large integer evaluation. Applying this twice verifies identities of bivariate polynomial expressions. -/

open Polynomial

private def zero_of_digit_test (p : ℤ[X]) {B : ℤ} (h : ∀ j, |p.coeff j| < B)
    (he : p.eval B = 0) : p = 0 := by
  have pos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h 0)
  have step := congrArg (Polynomial.eval B) p.divX_mul_X_add
  simp only [eval_add,eval_mul,eval_X,eval_C,he] at step
  have h0 : p.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd
    ⟨-p.divX.eval B,by linarith only [step]⟩ (h 0)
  by_cases hc : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hc,h0,C_0]
  have hd : p.divX = 0 := zero_of_digit_test p.divX (fun j => by simpa [coeff_divX] using h (j+1))
    (by rw [h0,add_zero] at step; exact (mul_eq_zero.mp step).resolve_right pos.ne')
  rw [← p.divX_mul_X_add,hd,h0]; simp
termination_by p.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one]; omega

private structure ZnTerm where
  coeff : ℤ
  xdeg : ℕ
  ydeg : ℕ

private def ZnTerm.val {R : Type*} [CommRing R] (x y : R) (m : ZnTerm) : R :=
  (m.coeff:R)*x^m.xdeg*y^m.ydeg

private def ZnTerm.wt (x y : ℤ) (m : ZnTerm) : ℤ := |m.coeff| * x^m.xdeg*y^m.ydeg

private def sumTerms {R : Type*} [CommRing R] (x y : R) (ms : List ZnTerm) : R :=
  (ms.map (ZnTerm.val x y)).sum
private def massTerms (x y : ℤ) (ms : List ZnTerm) : ℤ := (ms.map (ZnTerm.wt x y)).sum

private noncomputable def colPoly {R : Type*} [CommRing R] (x : R) (ms : List ZnTerm) : R[X] :=
  (ms.map (fun m => Polynomial.monomial m.ydeg ((m.coeff:R)*x^m.xdeg))).sum
private noncomputable def rowPoly (j : ℕ) (ms : List ZnTerm) : ℤ[X] :=
  (ms.map (fun m => Polynomial.monomial m.xdeg (if m.ydeg = j then m.coeff else 0))).sum

private def col_eval {R : Type*} [CommRing R] (x y : R) (ms : List ZnTerm) :
    (colPoly x ms).eval y = sumTerms x y ms := by
  induction ms with
  | nil => simp [colPoly,sumTerms]
  | cons m ms ih =>
    change (monomial m.ydeg ((m.coeff:R)*x^m.xdeg) + colPoly x ms).eval y = m.val x y + sumTerms x y ms
    rw [eval_add,eval_monomial,ih]; rfl

private def col_coeff {R : Type*} [CommRing R] (x : R) (j : ℕ) (ms : List ZnTerm) :
    (colPoly x ms).coeff j = (rowPoly j ms).eval₂ (Int.castRingHom R) x := by
  induction ms with
  | nil => simp [colPoly,rowPoly]
  | cons m ms ih =>
    change ((monomial m.ydeg ((m.coeff:R)*x^m.xdeg)) + colPoly x ms).coeff j =
      (monomial m.xdeg (if m.ydeg=j then m.coeff else 0) + rowPoly j ms).eval₂ _ _
    rw [coeff_add,coeff_monomial,eval₂_add,eval₂_monomial,ih]; split_ifs <;> simp_all

private def col_bound (x : ℤ) (hx : 0 ≤ x) (j : ℕ) (ms : List ZnTerm) :
    |(colPoly x ms).coeff j| ≤ massTerms x 1 ms := by
  induction ms with
  | nil => simp [colPoly,massTerms]
  | cons m ms ih =>
    change |(monomial m.ydeg (m.coeff*x^m.xdeg) + colPoly x ms).coeff j| ≤ ZnTerm.wt x 1 m + _
    rw [coeff_add]; apply (abs_add_le _ _).trans; apply add_le_add _ ih
    rw [coeff_monomial]; split_ifs
    · simp [ZnTerm.wt,abs_mul,abs_pow,abs_of_nonneg hx]
    · simp [ZnTerm.wt]; positivity

private def row_bound (i j : ℕ) (ms : List ZnTerm) : |(rowPoly j ms).coeff i| ≤ massTerms 1 1 ms := by
  induction ms with
  | nil => simp [rowPoly,massTerms]
  | cons m ms ih =>
    change |(monomial m.xdeg (if m.ydeg=j then m.coeff else 0) + rowPoly j ms).coeff i| ≤ ZnTerm.wt 1 1 m + _
    rw [coeff_add]; apply (abs_add_le _ _).trans; apply add_le_add _ ih
    simp [ZnTerm.wt,coeff_monomial]; split_ifs <;> simp

private def two_digit_test (ms : List ZnTerm) (a b : ℤ) (ha : 0 ≤ a)
    (hx : massTerms 1 1 ms < a) (hy : massTerms a 1 ms < b) (hv : sumTerms a b ms = 0)
    {R : Type*} [CommRing R] (x y : R) : sumTerms x y ms = 0 := by
  have z := zero_of_digit_test (colPoly a ms) (fun j => (col_bound a ha j ms).trans_lt hy)
    (by rwa [col_eval])
  have gz (j : ℕ) : rowPoly j ms = 0 := by
    apply zero_of_digit_test _ (fun i => (row_bound i j ms).trans_lt hx)
    have h := congrArg (fun p : ℤ[X] => p.coeff j) z
    rw [col_coeff] at h
    rw [show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _, coeff_zero] at h
    exact h
  rw [← col_eval]; have c : colPoly x ms = 0 := by
    ext j; simp [col_coeff,gz]
  simp [c]

private inductive ZnExpr where
  | num (n : ℤ)
  | x | y
  | neg (a : ZnExpr)
  | add (a b : ZnExpr)
  | mul (a b : ZnExpr)
  | pwr (a : ZnExpr) (k : ℕ)

private instance (n : ℕ) : OfNat ZnExpr n := ⟨ZnExpr.num n⟩
private instance : Add ZnExpr := ⟨.add⟩
private instance : Mul ZnExpr := ⟨.mul⟩
private instance : Neg ZnExpr := ⟨.neg⟩
private instance : Sub ZnExpr := ⟨fun a b => .add a (.neg b)⟩
private instance : HPow ZnExpr ℕ ZnExpr := ⟨.pwr⟩

private def ZnExpr.val {R : Type*} [CommRing R] (u v : R) : ZnExpr → R
  | .num n => n
  | .x => u
  | .y => v
  | .neg a => -a.val u v
  | .add a b => a.val u v + b.val u v
  | .mul a b => a.val u v * b.val u v
  | .pwr a n => a.val u v ^ n

private def ZnExpr.mass (u v : ℤ) : ZnExpr → ℤ
  | .num n => n.natAbs
  | .x => u
  | .y => v
  | .neg a => a.mass u v
  | .add a b => a.mass u v + b.mass u v
  | .mul a b => a.mass u v * b.mass u v
  | .pwr a n => a.mass u v ^ n

private def termTimes (a b : ZnTerm) : ZnTerm := ⟨a.coeff*b.coeff,a.xdeg+b.xdeg,a.ydeg+b.ydeg⟩
private def termNeg (a : ZnTerm) : ZnTerm := ⟨-a.coeff,a.xdeg,a.ydeg⟩
private def termProd (a b : List ZnTerm) := a.flatMap (fun m => b.map (termTimes m))
private def termPwr (a : List ZnTerm) : ℕ → List ZnTerm
  | 0 => [⟨1,0,0⟩]
  | n+1 => termProd (termPwr a n) a

private def ZnExpr.terms : ZnExpr → List ZnTerm
  | .num n => [⟨n,0,0⟩]
  | .x => [⟨1,1,0⟩]
  | .y => [⟨1,0,1⟩]
  | .neg a => a.terms.map termNeg
  | .add a b => a.terms ++ b.terms
  | .mul a b => termProd a.terms b.terms
  | .pwr a n => termPwr a.terms n

private def product_sum {R : Type*} [CommRing R] (f : ZnTerm → R)
    (hf : ∀ a b, f (termTimes a b) = f a * f b) (a b : List ZnTerm) :
    ((termProd a b).map f).sum = (a.map f).sum * (b.map f).sum := by
  induction a with
  | nil => simp [termProd]
  | cons m ms ih =>
    change (((b.map (termTimes m) ++ termProd ms b).map f).sum) = _
    rw [List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp
    | cons q qs hq => simp only [List.map_cons,List.sum_cons,hf,mul_add,hq]

private def power_sum {R : Type*} [CommRing R] (f : ZnTerm → R)
    (hf : ∀ a b, f (termTimes a b) = f a * f b) (ho : f ⟨1,0,0⟩ = 1) (a : List ZnTerm)
    (k : ℕ) : ((termPwr a k).map f).sum = (a.map f).sum^k := by
  induction k with
  | zero => simp [termPwr,ho]
  | succ n ih => rw [termPwr,product_sum f hf,ih,pow_succ]

private def neg_sum {R : Type*} [CommRing R] (f : ZnTerm → R) (e : R)
    (hf : ∀ a, f (termNeg a) = e * f a) (as : List ZnTerm) :
    ((as.map termNeg).map f).sum = e * (as.map f).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,hf,mul_add,ih]

private def terms_val {R : Type*} [CommRing R] (u v : R) (e : ZnExpr) :
    sumTerms u v e.terms = e.val u v := by
  have m (a b : ZnTerm) : (termTimes a b).val u v = a.val u v * b.val u v := by
    simp [ZnTerm.val,termTimes,pow_add]; ring
  have n (a : ZnTerm) : (termNeg a).val u v = -1 * a.val u v := by simp [ZnTerm.val,termNeg]
  induction e with
  | num k => simp [sumTerms,ZnExpr.terms,ZnTerm.val,ZnExpr.val]
  | x | y => simp [sumTerms,ZnExpr.terms,ZnTerm.val,ZnExpr.val]
  | neg a ih => simpa [sumTerms,ZnExpr.terms,ZnExpr.val,← ih] using neg_sum (ZnTerm.val u v) (-1) n a.terms
  | add a b ha hb => simp_all [sumTerms,ZnExpr.terms,ZnExpr.val]
  | mul a b ha hb => simpa [sumTerms,ZnExpr.terms,ZnExpr.val,← ha,← hb] using product_sum (ZnTerm.val u v) m a.terms b.terms
  | pwr a k ha => simpa [sumTerms,ZnExpr.terms,ZnExpr.val,← ha] using power_sum (ZnTerm.val u v) m (by simp [ZnTerm.val]) a.terms k

private def terms_mass (u v : ℤ) (e : ZnExpr) : massTerms u v e.terms = e.mass u v := by
  have m (a b : ZnTerm) : (termTimes a b).wt u v = a.wt u v * b.wt u v := by
    simp [ZnTerm.wt,termTimes,pow_add,abs_mul]; ring
  have n (a : ZnTerm) : (termNeg a).wt u v = 1 * a.wt u v := by simp [ZnTerm.wt,termNeg]
  induction e with
  | num k => simp [massTerms,ZnExpr.terms,ZnTerm.wt,ZnExpr.mass]
  | x | y => simp [massTerms,ZnExpr.terms,ZnTerm.wt,ZnExpr.mass]
  | neg a ih => simpa [massTerms,ZnExpr.terms,ZnExpr.mass,← ih] using neg_sum (ZnTerm.wt u v) 1 n a.terms
  | add a b ha hb => simp_all [massTerms,ZnExpr.terms,ZnExpr.mass]
  | mul a b ha hb => simpa [massTerms,ZnExpr.terms,ZnExpr.mass,← ha,← hb] using product_sum (ZnTerm.wt u v) m a.terms b.terms
  | pwr a k ha => simpa [massTerms,ZnExpr.terms,ZnExpr.mass,← ha] using power_sum (ZnTerm.wt u v) m (by simp [ZnTerm.wt]) a.terms k

private def decode_ident (e : ZnExpr) (a b : ℤ) (ha : 0 ≤ a) (h1 : e.mass 1 1 < a)
    (h2 : e.mass a 1 < b) (hv : e.val a b = 0) {R : Type*} [CommRing R] (x y : R) : e.val x y = 0 := by
  rw [← terms_val] at hv ⊢
  exact two_digit_test e.terms a b ha (by rwa [terms_mass]) (by rwa [terms_mass]) hv x y

private def yDegree : ZnExpr → ℕ
  | .num _ | .x => 0
  | .y => 1
  | .neg e => yDegree e
  | .add f g => max (yDegree f) (yDegree g)
  | .mul f g => yDegree f + yDegree g
  | .pwr f k => k * yDegree f

private def degree_bound (a : ℤ) (e : ZnExpr) :
    (e.val (Polynomial.C a) (Polynomial.X : ℤ[X])).natDegree ≤ yDegree e := by
  induction e with
  | num n => simp [ZnExpr.val,yDegree]
  | x | y => simp [ZnExpr.val,yDegree]
  | neg f ih => simpa [ZnExpr.val,yDegree] using ih
  | add f g ih jh => exact natDegree_add_le_of_degree_le (ih.trans (le_max_left _ _)) (jh.trans (le_max_right _ _))
  | mul f g ih jh => exact natDegree_mul_le.trans (Nat.add_le_add ih jh)
  | pwr f k ih => exact (natDegree_pow_le).trans (Nat.mul_le_mul_left k ih)

private def val_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (u v : R) (e : ZnExpr) : h (e.val u v) = e.val (h u) (h v) := by
  induction e <;> simp_all [ZnExpr.val]

private def grid_decode (e : ZnExpr) (a : ℤ) (N : ℕ) (h1 : e.mass 1 1 < a)
    (hdeg : yDegree e ≤ N) (hv : ∀ i : Fin (N+1), e.val a (i:ℤ) = 0)
    {R : Type*} [CommRing R] (x y : R) : e.val x y = 0 := by
  let p : ℤ[X] := e.val (Polynomial.C a) X
  have hE (i : ℤ) : p.eval i = e.val a i := by
    simpa [p] using (val_map (evalRingHom i) (Polynomial.C a) X e)
  have z : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun i : Fin (N+1) => (i.val:ℤ))
    (by intro i j h; change (i.val:ℤ) = (j.val:ℤ) at h; exact Fin.ext (by exact_mod_cast h))
    (fun i => (hE _).trans (hv i)) (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le ((degree_bound a e).trans hdeg))
  have Z : colPoly a e.terms = 0 := by
    apply Polynomial.funext; intro t
    rw [col_eval,terms_val,← hE,z,eval_zero]
  have gz (j : ℕ) : rowPoly j e.terms = 0 := by
    apply zero_of_digit_test _ (fun i => (row_bound i j e.terms).trans_lt (by simpa [terms_mass] using h1))
    have h := congrArg (fun v : ℤ[X] => v.coeff j) Z
    rw [col_coeff,show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _,coeff_zero] at h
    exact h
  rw [← terms_val,← col_eval]
  have c : colPoly x e.terms = 0 := by ext j; simp [col_coeff,gz]
  simp [c]

/- Construct the implicit curves and their partial derivatives from integer coefficient tables. Recover the quotient in a polynomial divisibility identity using balanced integer digits. -/

private def znHorner (v : ZnExpr) : ℕ → (ℕ → ZnExpr) → ZnExpr
  | 0, _ => 0
  | k+1, a => a 0 + v * znHorner v k (fun i => a (i+1))

private def tabExpr (data : List (List ℤ)) (nx ny a b : ℕ) : ZnExpr :=
  znHorner .y (ny+1-b) (fun j => znHorner .x (nx+1-a) (fun i => .num
    ((data[j+b]?.getD [])[i+a]?.getD 0 * ((i+a).descFactorial a) * ((j+b).descFactorial b))))

private def connNum (v : ZnExpr) := v^8-2*v^7+15*v^6-112*v^5+311*v^4-1386*v^3+2613*v^2+2340*v+2700
private def connDen (v : ZnExpr) := 2*v^2*(v-4)^2*(v-3)^2*(v+1)^2*(v+5)^2
private def bNum (v : ZnExpr) := v^2+48*v+38912
private def bDen (v : ZnExpr) := 2*(v-128)^2*(v+128)^2

private def schwarzExpr (P : ℕ → ℕ → ZnExpr) (n d m e : ZnExpr) : ZnExpr :=
  let u := -P 1 0
  let v := P 0 1
  let w := -(P 2 0*v^2+2*P 1 1*u*v+P 0 2*u^2)
  let k := -(P 3 0*v^3+3*P 2 1*u*v^2+3*P 1 2*u^2*v+P 0 3*u^3)*v-3*(P 1 1*v+P 0 2*u)*w
  2*u^2*v^4*e*n-2*u^4*v^2*d*m-(2*u*k-3*w^2)*d*e

/- A simple root of a weighted leading polynomial gives an increasing real analytic branch near infinity. -/

open scoped ContDiff

private def analytic_scalar_branch {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f (0,1))
    (hz : f (0,1) = 0) (hp : HasDerivAt (fun y => f (0,y)) 1 1) :
    ∃ h : ℝ → ℝ, h 0 = 1 ∧ AnalyticAt ℝ h 0 ∧ ∀ᶠ t in 𝓝 0, f (t,h t) = 0 := by
  let L := fderiv ℝ f (0,1) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have H := hf.differentiableAt.hasFDerivAt.comp (1:ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) (1:ℝ))
  have e := H.unique hp.hasFDerivAt
  have eq : L = (1 : ℝ →L[ℝ] ℝ) := by
    change _ = _ at e; rw [show L = ContinuousLinearMap.toSpanSingleton ℝ 1 from e]; ext x; simp
  have hL : L.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ ℝ,eq.symm⟩
  have hc : ContDiffAt ℝ ω f (0,1) := hf.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hL,hc.implicitFunction_apply_self hn hL,
    (hc.contDiffAt_implicitFunction hn hL).analyticAt,by simpa only [hz] using hc.eventually_apply_implicitFunction hn hL⟩

private def branch_tail_derivative {h : ℝ → ℝ} (hn : AnalyticAt ℝ h 0) (h0 : h 0 = 1)
    {n : ℕ} (hp : 0 < n) :
    (∀ᶠ z:ℝ in atTop, 0 < deriv (fun x => x^n * h x⁻¹) z) ∧
    Tendsto (fun z:ℝ => (z^n * h z⁻¹)/z^n) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hH : Tendsto (fun z : ℝ => h z⁻¹) atTop (𝓝 1) := h0 ▸ hn.continuousAt.tendsto.comp hi
  have hd : ContinuousAt (deriv h) 0 := hn.deriv.continuousAt
  have lim : Tendsto (fun x : ℝ => (n:ℝ)*h x⁻¹ - (deriv h x⁻¹)*x⁻¹) atTop (𝓝 (n:ℝ)) := by
    simpa using (tendsto_const_nhds.mul hH).sub ((hd.tendsto.comp hi).mul hi)
  have pos := lim.eventually (lt_mem_nhds (show (0:ℝ) < (n:ℝ) by exact_mod_cast hp))
  constructor
  · filter_upwards [pos,eventually_gt_atTop (0:ℝ),hi.eventually hn.eventually_analyticAt] with z hz hz0 ha
    have H := ((hasDerivAt_id z).pow n).mul (ha.differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz0.ne'))
    have eq : deriv (fun x : ℝ => x^n * h x⁻¹) z = z^(n-1)*((n:ℝ)*h z⁻¹ - deriv h z⁻¹*z⁻¹) := by
      rw [show deriv (fun x : ℝ => x^n * h x⁻¹) z = _ from H.deriv]
      change (n:ℝ)*z^(n-1)*1*h z⁻¹+z^n*(deriv h z⁻¹ * _) = _
      rw [show z^n = z^(n-1)*z by rw [← pow_succ, Nat.sub_add_cancel hp]]
      field_simp; ring
    rw [eq]; exact mul_pos (pow_pos hz0 _) hz
  · apply hH.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz; field_simp

private def ZnExpr.dif (isY : Bool) : ZnExpr → ZnExpr
  | .num _ => 0 | .x => if isY then 0 else 1 | .y => if isY then 1 else 0
  | .neg e => -(e.dif isY)
  | .add e f => e.dif isY + f.dif isY
  | .mul e f => e.dif isY*f+e*f.dif isY
  | .pwr e n => (.num n)*e^(n-1)*e.dif isY

private def ZnExpr.derivative (e : ZnExpr) {f g : ℝ → ℝ} {x p q : ℝ}
    (hf : HasDerivAt f p x) (hg : HasDerivAt g q x) :
    HasDerivAt (fun z=>e.val (f z) (g z))
      ((e.dif false).val (f x) (g x)*p+(e.dif true).val (f x) (g x)*q) x := by
  induction e with
  | num n => simpa [ZnExpr.dif,ZnExpr.val] using hasDerivAt_const x (n:ℝ)
  | x => simpa [ZnExpr.dif,ZnExpr.val] using hf
  | y => simpa [ZnExpr.dif,ZnExpr.val] using hg
  | neg e H => apply H.neg.congr_deriv; change _ = -_ * _ + -_ * _; ring
  | add e f H J => apply (H.add J).congr_deriv; change _=(_+_)*_+(_+_)*_; ring
  | mul e f H J => apply (H.mul J).congr_deriv; change _=(_*_+_*_)*_+(_*_+_*_)*_; ring
  | pwr e n H => apply (H.pow n).congr_deriv; change _=(n:ℝ)*_^_*_*_+(n:ℝ)*_^_*_*_; ring

private def ZnExpr.analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ZnExpr)
    {f g : E → ℝ} {p : E} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    AnalyticAt ℝ (fun z=>e.val (f z) (g z)) p := by
  induction e with
  | num => exact analyticAt_const
  | x => exact hf
  | y => exact hg
  | neg _ h => exact h.neg
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact h.mul j
  | pwr _ n h => exact h.pow n

private def ZnExpr.cast_val (p : ZnExpr) (a b : ℤ) : ((p.val a b:ℤ):ℝ) = p.val (a:ℝ) (b:ℝ) := by
  induction p <;> simp_all [ZnExpr.val]

private def weightCheck (d M : ℕ) (l : List ZnTerm) := l.all fun m => m.coeff == 0 || m.xdeg+d*m.ydeg ≤ M

private def faceTerms (d M : ℕ) : List ZnTerm → ZnExpr
  | [] => 0
  | m::l => (.num m.coeff)*ZnExpr.x^(M-(m.xdeg+d*m.ydeg))*ZnExpr.y^m.ydeg + faceTerms d M l

private def face_eval (l : List ZnTerm) (d M : ℕ) (h : weightCheck d M l = true)
    {t : ℝ} (ht : t ≠ 0) (z : ℝ) :
    (faceTerms d M l).val t z = t^M * sumTerms t⁻¹ (z/t^d) l := by
  induction l with
  | nil => simp [faceTerms,sumTerms,ZnExpr.val]
  | cons a l IH =>
    have ha : (a.coeff=0 ∨ a.xdeg+d*a.ydeg ≤ M) ∧ weightCheck d M l = true := by
      simpa [weightCheck] using h
    change (a.coeff:ℝ)*t^(M-(a.xdeg+d*a.ydeg))*z^a.ydeg+(faceTerms d M l).val t z =
      t^M*(a.val t⁻¹ (z/t^d)+sumTerms t⁻¹ (z/t^d) l)
    rw [IH ha.2,mul_add]; congr 1
    rcases ha.1 with hz|hw
    · simp [ZnTerm.val,hz]
    · have ex : t^M=t^(M-(a.xdeg+d*a.ydeg))*(t^a.xdeg*(t^d)^a.ydeg) := by
        rw [← pow_mul,← pow_add,← pow_add,Nat.sub_add_cancel hw]
      rw [ex]; unfold ZnTerm.val; rw [div_pow,inv_pow]; field_simp <;> ring

private def curveFace (p : ZnExpr) (d M : ℕ) := faceTerms d M p.terms

private def curveFace_eq (p : ZnExpr) (d M : ℕ) (hw : weightCheck d M p.terms = true)
    {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    (curveFace p d M).val x s = x^M * p.val x⁻¹ (s/x^d) := by
  rw [curveFace,face_eval _ _ _ hw hx,terms_val]

private structure CurveBranch (p : ZnExpr) (d : ℕ) where
  branch : ℝ → ℝ
  analytic : ∀ᶠ x in atTop, AnalyticAt ℝ branch x
  positive : ∀ᶠ x in atTop, 0 < deriv branch x
  root : ∀ᶠ x in atTop, p.val x (branch x) = 0
  regular : ∀ᶠ x in atTop, (p.dif true).val x (branch x) ≠ 0
  leading : Tendsto (fun x : ℝ => branch x / x^d) atTop (𝓝 1)
  divergent : Tendsto branch atTop atTop

private def make_curve_branch (p : ZnExpr) {d M : ℕ} (hd : 0 < d) (hw : weightCheck d M p.terms=true)
    (h0 : (curveFace p d M).val (0:ℤ) 1=0) (h1 : ((curveFace p d M).dif true).val (0:ℤ) 1 ≠0) :
    Nonempty (CurveBranch p d) := by
  let P := curveFace p d M
  let D := P.dif true
  let c : ℝ := D.val 0 1
  have hz : P.val (0:ℝ) 1=0 := by
    have e := P.cast_val 0 1
    rw [show P.val (0:ℤ) 1=0 from h0] at e; simpa using e.symm
  have hc : c≠0 := by
    rw [show c=((D.val (0:ℤ) 1:ℤ):ℝ) by simpa [c] using (D.cast_val 0 1).symm]
    exact_mod_cast h1
  let f := fun v : ℝ×ℝ => P.val v.1 v.2/c
  have ha : AnalyticAt ℝ f (0,1) := (P.analyticAt analyticAt_fst analyticAt_snd).div_const
  have hy : HasDerivAt (fun y=>P.val 0 y) c 1 := by
    simpa [c,D] using P.derivative (hasDerivAt_const (1:ℝ) (0:ℝ)) (hasDerivAt_id (1:ℝ))
  obtain ⟨h,hz0,hh,hhP⟩ := analytic_scalar_branch ha (by simp [f,hz]) (by simpa [f,hc] using hy.div_const c)
  let b := fun x : ℝ => x^d*h x⁻¹
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hhval : Tendsto (fun x : ℝ => h x⁻¹) atTop (𝓝 1) := hz0 ▸ hh.continuousAt.tendsto.comp hi
  have nr : ∀ᶠ x : ℝ in atTop, D.val x⁻¹ (h x⁻¹) ≠ 0 := by
    have cd : ContinuousAt (fun x : ℝ×ℝ => D.val x.1 x.2) ((0,1):ℝ×ℝ) := (D.analyticAt analyticAt_fst analyticAt_snd).continuousAt
    have hlim := cd.tendsto.comp (hi.prodMk_nhds hhval)
    exact hlim.eventually (isOpen_ne.mem_nhds hc)
  obtain ⟨dp,lead⟩ := branch_tail_derivative hh hz0 hd
  refine ⟨⟨b,?_,dp,?_,?_,lead,?_⟩⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ),hi.eventually hh.eventually_analyticAt] with x hx ha
    exact (analyticAt_id.pow _).mul (ha.comp (analyticAt_id.inv hx.ne'))
  · filter_upwards [hi.eventually hhP,eventually_gt_atTop (0:ℝ)] with x hx hx0
    change P.val x⁻¹ (h x⁻¹)/c=0 at hx
    have e := (div_eq_zero_iff.mp hx).resolve_right hc
    rw [curveFace_eq _ _ _ hw (inv_ne_zero hx0.ne'),inv_inv] at e
    simpa [b,inv_pow,div_eq_mul_inv,mul_comm] using (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (inv_ne_zero hx0.ne'))
  · filter_upwards [nr,eventually_gt_atTop (0:ℝ)] with x hd0 hx
    have H := P.derivative (hasDerivAt_const (h x⁻¹) x⁻¹) (hasDerivAt_id (h x⁻¹))
    simp only [mul_zero,zero_add,id_eq,mul_one] at H
    have J := (p.derivative (hasDerivAt_const (h x⁻¹) x)
      ((hasDerivAt_id (h x⁻¹)).div_const ((x⁻¹)^d))).const_mul (x⁻¹^M)
    have ce : (fun z => P.val x⁻¹ z) = fun z => (x⁻¹)^M*p.val x (z/(x⁻¹)^d) := by
      funext z; rw [curveFace_eq _ _ _ hw (inv_ne_zero hx.ne'),inv_inv]
    rw [ce] at H
    have he := H.unique J
    intro zero
    have ee : h x⁻¹ / (x⁻¹)^d=b x := by simp [b,inv_pow,div_eq_mul_inv,mul_comm]
    change D.val x⁻¹ (h x⁻¹) = (x⁻¹)^M * ((p.dif false).val x _ * 0+(p.dif true).val x (h x⁻¹/(x⁻¹)^d)*(1/(x⁻¹)^d)) at he
    exact hd0 (by simpa only [ee,zero,mul_zero,zero_mul,add_zero] using he)
  · have H := tendsto_pow_atTop (α := ℝ) hd.ne'
    exact H.atTop_mul_pos (by norm_num : (0:ℝ)<1) hhval

/- Two functions with the same Schwarzian and the prescribed logarithmic asymptotics differ by the required affine change of parameter. -/

private noncomputable def schwarz (a b c : ℝ) : ℝ := c/a - (3/2)*(b/a)^2

private def schwarz_comp (a b c p q r : ℝ) (ha : a ≠ 0) (hp : p ≠ 0) :
    schwarz (a*p) (b*p^2+a*q) (c*p^3+3*b*p*q+a*r) =
      schwarz a b c * p^2 + schwarz p q r := by
  unfold schwarz; field_simp; ring

private noncomputable def slopeDiff (a b p q : ℝ) : ℝ := (q/p-b/a)/2

private def slope_invariant_at {f1 f2 g1 g2 : ℝ → ℝ} {x f3 g3 : ℝ}
    (ha : HasDerivAt f1 (f2 x) x) (hb : HasDerivAt f2 f3 x)
    (hp : HasDerivAt g1 (g2 x) x) (hq : HasDerivAt g2 g3 x)
    (hf : 0 < f1 x) (hg : 0 < g1 x) (he : schwarz (f1 x) (f2 x) f3 = schwarz (g1 x) (g2 x) g3) :
    let M := fun z => Real.sqrt (g1 z/f1 z)
    let U := fun z => slopeDiff (f1 z) (f2 z) (g1 z) (g2 z)
    HasDerivAt M (M x * U x) x ∧ HasDerivAt (fun z => M z * U z / g1 z) 0 x := by
  dsimp only
  let m := Real.sqrt (g1 x/f1 x)
  have hm : 0 < m := Real.sqrt_pos.2 (div_pos hg hf)
  have ms : m^2 = g1 x/f1 x := Real.sq_sqrt (div_nonneg hg.le hf.le)
  have dh := (hp.div ha hf.ne').sqrt (div_ne_zero hg.ne' hf.ne')
  have dh1 : HasDerivAt (fun z => Real.sqrt (g1 z / f1 z))
      (m * slopeDiff (f1 x) (f2 x) (g1 x) (g2 x)) x := by
    apply dh.congr_deriv
    change ((g2 x * f1 x - g1 x * f2 x) / f1 x^2) / (2*m) = _
    unfold slopeDiff; field_simp at ms ⊢; linear_combination -(f1 x*g2 x - g1 x*f2 x)*ms
  refine ⟨dh1,?_⟩
  have du := ((hq.div hp hg.ne').sub (hb.div ha hf.ne')).div_const 2
  have H := (dh1.mul du).div hp hg.ne'
  apply H.congr_deriv
  change ((m * slopeDiff (f1 x) (f2 x) (g1 x) (g2 x) * slopeDiff (f1 x) (f2 x) (g1 x) (g2 x) +
    m * (((g3 * g1 x - g2 x * g2 x)/(g1 x)^2 - (f3 * f1 x - f2 x * f2 x)/(f1 x)^2)/2)) * g1 x -
    m * slopeDiff (f1 x) (f2 x) (g1 x) (g2 x) * g2 x) / (g1 x)^2 = 0
  unfold slopeDiff schwarz at *
  field_simp at he ⊢
  linear_combination -m * he

private structure PosJet (f : ℝ → ℝ) (a : ℝ) where
  d1 : ℝ → ℝ
  d2 : ℝ → ℝ
  d3 : ℝ → ℝ
  d0_has : ∀ x, a < x → HasDerivAt f (d1 x) x
  d1_has : ∀ x, a < x → HasDerivAt d1 (d2 x) x
  d2_has : ∀ x, a < x → HasDerivAt d2 (d3 x) x
  positive : ∀ x, a < x → 0 < d1 x

private def const_on_tail {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, a < x → HasDerivAt f 0 x) :
    ∃ C, ∀ x, a < x → f x = C := by
  apply isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
  · exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  · exact fun x hx => (h x hx).deriv

private def tail_slope {f g : ℝ → ℝ} {a : ℝ} (F : PosJet f a) (G : PosJet g a)
    (h : ∀ x, a < x → schwarz (F.d1 x) (F.d2 x) (F.d3 x) = schwarz (G.d1 x) (G.d2 x) (G.d3 x)) :
    ∃ k d : ℝ, ∀ x, a < x → Real.sqrt (G.d1 x/F.d1 x) = k * g x + d := by
  let M := fun z => Real.sqrt (G.d1 z/F.d1 z)
  let U := fun z => slopeDiff (F.d1 z) (F.d2 z) (G.d1 z) (G.d2 z)
  have hjet (x : ℝ) (hx : a < x) := slope_invariant_at (F.d1_has x hx) (F.d2_has x hx)
    (G.d1_has x hx) (G.d2_has x hx) (F.positive x hx) (G.positive x hx) (h x hx)
  obtain ⟨k,hk⟩ := const_on_tail (f := fun z => M z * U z / G.d1 z) fun x hx => (hjet x hx).2
  have hz (x : ℝ) (hx : a < x) : HasDerivAt (fun z => M z - k * g z) 0 x := by
    apply ((hjet x hx).1.sub ((G.d0_has x hx).const_mul k)).congr_deriv
    exact sub_eq_zero.mpr ((div_eq_iff (G.positive x hx).ne').mp (hk x hx))
  obtain ⟨d,hd⟩ := const_on_tail hz
  exact ⟨k,d,fun x hx => by have := hd x hx; change M x = _; linarith⟩

private def affine_tail {f g : ℝ → ℝ} {a : ℝ} (F : PosJet f a) (G : PosJet g a)
    (hh : ∀ x, a < x → schwarz (F.d1 x) (F.d2 x) (F.d3 x) = schwarz (G.d1 x) (G.d2 x) (G.d3 x))
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    ∃ A B : ℝ, ∀ x, a < x → f x = A*g x+B := by
  obtain ⟨k,d,hd⟩ := tail_slope F G hh
  have hpos (x : ℝ) (hx : a < x) : 0 < k*g x+d :=
    hd x hx ▸ Real.sqrt_pos.2 (div_pos (G.positive x hx) (F.positive x hx))
  have hsq (x : ℝ) (hx : a < x) : (k*g x+d)^2 * F.d1 x = G.d1 x := by
    rw [← hd x hx, Real.sq_sqrt (div_nonneg (G.positive x hx).le (F.positive x hx).le),div_mul_cancel₀ _ (F.positive x hx).ne']
  have hk : 0 ≤ k := by
    by_contra! hneg
    obtain ⟨x,hx,hgx⟩ := ((eventually_gt_atTop a).and (hg.eventually (eventually_gt_atTop (-d/k)))).exists
    have e := mul_lt_mul_of_neg_left hgx hneg
    rw [show k * (-d/k) = -d by field_simp [hneg.ne]] at e
    linarith [hpos x hx]
  have hz : k = 0 := by
    by_contra hkn
    have kp := lt_of_le_of_ne hk (Ne.symm hkn)
    have dc (x : ℝ) (hx : a < x) : HasDerivAt (fun z => f z + (k*g z+d)⁻¹/k) 0 x := by
      apply ((F.d0_has x hx).add ((((G.d0_has x hx).const_mul k).add_const d).inv (hpos x hx).ne' |>.div_const k)).congr_deriv
      field_simp [hkn,(hpos x hx).ne']; linear_combination hsq x hx
    obtain ⟨B,hB⟩ := const_on_tail dc
    obtain ⟨x,hx,hfx⟩ := ((eventually_gt_atTop a).and (hf.eventually (eventually_gt_atTop B))).exists
    have e := hB x hx
    have hp : 0 < (k*g x+d)⁻¹/k := div_pos (inv_pos.2 (hpos x hx)) kp
    linarith
  subst k
  simp only [zero_mul,zero_add] at hpos hsq
  have dp := hpos (a+1) (by linarith)
  have dc (x : ℝ) (hx : a < x) : HasDerivAt (fun z => f z - (1/d^2)*g z) 0 x := by
    apply ((F.d0_has x hx).sub ((G.d0_has x hx).const_mul _)).congr_deriv
    field_simp; linarith only [hsq x hx]
  obtain ⟨B,hB⟩ := const_on_tail dc
  exact ⟨1/d^2,B,fun x hx => by have e := hB x hx; linarith only [e]⟩

private def match_log_tail {f g : ℝ → ℝ} {a c : ℝ} (F : PosJet f a) (G : PosJet g a)
    (hh : ∀ x, a < x → schwarz (F.d1 x) (F.d2 x) (F.d3 x) = schwarz (G.d1 x) (G.d2 x) (G.d3 x))
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun x => f x-c*g x) atTop (𝓝 0)) : ∀ x, a < x → f x = c*g x := by
  obtain ⟨A,B,H⟩ := affine_tail F G hh hf hg
  have lim0 : Tendsto (fun x => ((f x-c*g x)-B)*(g x)⁻¹) atTop (𝓝 0) := by
    simpa using (hd.sub_const B).mul (tendsto_inv_atTop_zero.comp hg)
  have limA : Tendsto (fun x => ((f x-c*g x)-B)*(g x)⁻¹) atTop (𝓝 (A-c)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a,hg.eventually (eventually_gt_atTop 0)] with x hx hgx
    rw [H x hx]; field_simp; ring
  have ac := tendsto_nhds_unique limA lim0
  have he : A = c := by linarith
  subst A
  have limB : Tendsto (fun x => f x-c*g x) atTop (𝓝 B) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with x hx; rw [H x hx]; ring
  have hz := tendsto_nhds_unique limB hd
  intro x hx; rw [H x hx,hz,add_zero]

private def znZeroTest (e : ZnExpr) : Bool :=
  let a : ℤ := 2^152
  decide (e.mass 1 1<a) && (List.range (yDegree e+1)).all (fun i=>(e.val a (i:ℤ)==0))
private def znZero_sound (e : ZnExpr) (h : znZeroTest e=true) (x y : ℝ) : e.val x y=0 := by
  simp only [znZeroTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact grid_decode e _ _ h.1 le_rfl (fun j=>h.2 j.val j.isLt) x y

private def checkGrad (P : ℕ→ℕ→ZnExpr) (i j : ℕ) :=
  znZeroTest ((P i j).dif false-P (i+1) j) && znZeroTest ((P i j).dif true-P i (j+1))

private def curve_grad (P : ℕ→ℕ→ZnExpr) (i j : ℕ) (hg : checkGrad P i j=true)
    {y : ℝ → ℝ} {t p : ℝ} (hd : HasDerivAt y p t) :
    HasDerivAt (fun x => (P i j).val x (y x)) ((P (i+1) j).val t (y t)+(P i (j+1)).val t (y t)*p) t := by
  have both : znZeroTest ((P i j).dif false-P (i+1) j)=true ∧ znZeroTest ((P i j).dif true-P i (j+1))=true := by simpa only [checkGrad,Bool.and_eq_true] using hg
  obtain ⟨hx,hy⟩ := both
  have A := znZero_sound _ hx t (y t)
  have B := znZero_sound _ hy t (y t)
  change ((P i j).dif false).val t (y t)+ -(P (i+1) j).val t (y t)=0 at A
  change ((P i j).dif true).val t (y t)+ -(P i (j+1)).val t (y t)=0 at B
  apply ((P i j).derivative (hasDerivAt_id t) hd).congr_deriv
  simp only [id_eq]; linear_combination A + p*B

private def deriv_zero_germ {f : ℝ → ℝ} {z d : ℝ} (h : f =ᶠ[𝓝 z] fun _=>0) (hd : HasDerivAt f d z) : d=0 := by
  have he := h.deriv_eq
  rw [hd.deriv,deriv_const] at he; exact he

private def implicit_jets (P : ℕ→ℕ→ZnExpr) (hg : ∀ i j, i+j≤2 → checkGrad P i j=true)
    {b : ℝ→ℝ} {x : ℝ} (ha : AnalyticAt ℝ b x)
    (hz : (fun z => (P 0 0).val z (b z)) =ᶠ[𝓝 x] fun _=>0) :
    let V := fun i j => (P i j).val x (b x)
    let p := deriv b x
    let q := deriv (deriv b) x
    V 1 0+V 0 1*p=0 ∧ V 2 0+2*V 1 1*p+V 0 2*p^2+V 0 1*q=0 ∧
      V 3 0+3*V 2 1*p+3*V 1 2*p^2+V 0 3*p^3+3*(V 1 1+V 0 2*p)*q+V 0 1*deriv (deriv (deriv b)) x=0 := by
  let E := fun i j z => (P i j).val z (b z)
  let u := deriv b
  let v := deriv u
  let w := deriv v
  let A := fun z => E 1 0 z+E 0 1 z*u z
  let B := fun z => E 2 0 z+2*E 1 1 z*u z+E 0 2 z*(u z)^2+E 0 1 z*v z
  have D (i j : ℕ) (h : i+j≤2) (z : ℝ) (az : AnalyticAt ℝ b z) :
      HasDerivAt (E i j) (E (i+1) j z+E i (j+1) z*u z) z :=
    curve_grad P _ _ (hg _ _ h) az.differentiableAt.hasDerivAt
  have Ah : A =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [eventually_eventually_nhds.2 hz,ha.eventually_analyticAt] with z h K
    exact deriv_zero_germ h (D 0 0 (by decide) z K)
  have Bh : B =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [eventually_eventually_nhds.2 Ah,ha.eventually_analyticAt] with z h K
    apply deriv_zero_germ h
    apply ((D 1 0 (by decide) z K).add ((D 0 1 (by decide) z K).mul K.deriv.differentiableAt.hasDerivAt)).congr_deriv
    change (E 2 0 z+E 1 1 z*u z)+((E 1 1 z+E 0 2 z*u z)*u z+E 0 1 z*v z)=_
    dsimp only [B]; ring
  refine ⟨Ah.self_of_nhds,Bh.self_of_nhds,deriv_zero_germ Bh ?_⟩
  let du := ha.deriv.differentiableAt.hasDerivAt
  let dv := ha.deriv.deriv.differentiableAt.hasDerivAt
  apply ((((D 2 0 (by decide) x ha).add (((D 1 1 (by decide) x ha).const_mul 2).mul du)).add
    ((D 0 2 (by decide) x ha).mul (du.pow 2))).add ((D 0 1 (by decide) x ha).mul dv)).congr_deriv
  change (E 3 0 x+E 2 1 x*u x)+((2*(E 2 1 x+E 1 2 x*u x))*u x+2*E 1 1 x*v x)+
    ((E 1 2 x+E 0 3 x*u x)*u x^2+E 0 2 x*(2*u x^1*v x))+
    ((E 1 1 x+E 0 2 x*u x)*v x+E 0 1 x*w x) =
      E 3 0 x+3*E 2 1 x*u x+3*E 1 2 x*u x^2+E 0 3 x*u x^3+3*(E 1 1 x+E 0 2 x*u x)*v x+E 0 1 x*w x
  ring

private def curve_schwarz (P : ℕ→ℕ→ZnExpr) (N Dn M De : ZnExpr)
    (hg : ∀ i j, i+j≤2 → checkGrad P i j=true)
    {b : ℝ→ℝ} {x : ℝ} (ha : AnalyticAt ℝ b x)
    (hz : (fun z => (P 0 0).val z (b z)) =ᶠ[𝓝 x] fun _=>0) (he : (schwarzExpr P N Dn M De).val x (b x) = 0)
    (hv : (P 0 1).val x (b x) ≠ 0) (hp : deriv b x ≠ 0)
    (hd : Dn.val x (b x) ≠ 0) (hh : De.val x (b x) ≠ 0) :
    N.val x (b x)/Dn.val x (b x) = M.val x (b x)/De.val x (b x)*(deriv b x)^2+
      schwarz (deriv b x) (deriv (deriv b) x) (deriv (deriv (deriv b)) x) := by
  let V := fun i j => (P i j).val x (b x)
  let u := -V 1 0
  let v := V 0 1
  let p := deriv b x
  let q := deriv (deriv b) x
  let r := deriv (deriv (deriv b)) x
  let w := -(V 2 0*v^2+2*V 1 1*u*v+V 0 2*u^2)
  let k := -(V 3 0*v^3+3*V 2 1*u*v^2+3*V 1 2*u^2*v+V 0 3*u^3)*v-3*(V 1 1*v+V 0 2*u)*w
  obtain ⟨h1,h2,h3⟩ := implicit_jets P hg ha hz
  change V 1 0+v*p=0 at h1
  change V 2 0+2*V 1 1*p+V 0 2*p^2+v*q=0 at h2
  change V 3 0+3*V 2 1*p+3*V 1 2*p^2+V 0 3*p^3+3*(V 1 1+V 0 2*p)*q+v*r=0 at h3
  have hu : u=v*p := by dsimp only [u]; linarith only [h1]
  have hw : w=v^3*q := by dsimp only [w]; rw [hu]; linear_combination -v^2*h2
  have hk : k=v^5*r := by dsimp only [k]; rw [hw,hu]; linear_combination -v^4*h3
  let n := N.val x (b x)
  let d := Dn.val x (b x)
  let m := M.val x (b x)
  let e := De.val x (b x)
  change 2*u^2*v^4*e*n-2*u^4*v^2*d*m-(2*u*k-3*w^2)*d*e=0 at he
  rw [hu,hw,hk] at he
  have core : 2*p^2*e*n -2*p^4*d*m -(2*p*r-3*q^2)*d*e=0 :=
    (mul_eq_zero.mp (show v^6*(2*p^2*e*n-2*p^4*d*m-(2*p*r-3*q^2)*d*e)=0 by linear_combination he)).resolve_left (pow_ne_zero _ hv)
  change n/d=m/e*p^2+schwarz p q r
  unfold schwarz; field_simp [show p≠0 from hp,show d≠0 from hd,show e≠0 from hh]; linear_combination core

private def face_separates {I : Type*} {l : Filter I} (P : ZnExpr)
    (h0 : (P.dif true).val (0:ℝ) 1≠0) {t u v : I→ℝ}
    (ht : Tendsto t l (𝓝 0)) (hu : Tendsto u l (𝓝 1)) (hv : Tendsto v l (𝓝 1))
    (eu : ∀ᶠ i in l, P.val (t i) (u i)=0) (ev : ∀ᶠ i in l, P.val (t i) (v i)=0) : u=ᶠ[l] v := by
  let D := P.dif true
  have dc : ContinuousAt (fun p : ℝ×ℝ => D.val p.1 p.2) ((0,1):ℝ×ℝ) :=
    (D.analyticAt analyticAt_fst analyticAt_snd).continuousAt
  obtain ⟨r,hr,hbox⟩ := Metric.nhds_basis_ball.mem_iff.1 (dc.tendsto.eventually (isOpen_ne.mem_nhds h0))
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hr),hu.eventually (Metric.ball_mem_nhds 1 hr),
    hv.eventually (Metric.ball_mem_nhds 1 hr),eu,ev] with i hi hU hV hz1 hz2
  have separate {a b : ℝ} (ha : a ∈ Metric.ball (1:ℝ) r) (hb : b ∈ Metric.ball (1:ℝ) r)
      (h : P.val (t i) a=P.val (t i) b) (hab : a<b) : False := by
    have d (z : ℝ) : HasDerivAt (fun w=>P.val (t i) w) (D.val (t i) z) z := by
      simpa [D] using P.derivative (hasDerivAt_const z (t i)) (hasDerivAt_id z)
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero hab (fun x _ => (d x).continuousAt.continuousWithinAt) h
    have zr := (convex_ball (1:ℝ) r).ordConnected.out ha hb ⟨hz.1.le,hz.2.le⟩
    exact hbox (show (t i,z) ∈ Metric.ball ((0,1):ℝ×ℝ) r from max_lt hi zr) ((d z).deriv.symm.trans he)
  exact le_antisymm (le_of_not_gt (separate hV hU (hz2.trans hz1.symm))) (le_of_not_gt (separate hU hV (hz1.trans hz2.symm)))

private def branch_matches {p : ZnExpr} {d M : ℕ} (B : CurveBranch p d)
    (hw : weightCheck d M p.terms=true) (hs : ((curveFace p d M).dif true).val (0:ℤ) 1≠0)
    {I : Type*} {l : Filter I} {x y : I→ℝ} (hx : Tendsto x l atTop)
    (hy : Tendsto (fun i=>y i/(x i)^d) l (𝓝 1)) (hxy : ∀ᶠ i in l, p.val (x i) (y i)=0) :
    (fun i=>B.branch (x i))=ᶠ[l] y := by
  let P := curveFace p d M
  have nz : (P.dif true).val (0:ℝ) 1≠0 := by
    have hInt : ((P.dif true).val (0:ℤ) 1:ℤ)≠0 := hs
    have castN : ((((P.dif true).val (0:ℤ) 1):ℤ):ℝ)≠0 := Int.cast_ne_zero.mpr hInt
    have eq := (P.dif true).cast_val 0 1
    push_cast at eq; exact eq ▸ castN
  have conv {f : I→ℝ} (hf : ∀ᶠ i in l, p.val (x i) (f i)=0) : ∀ᶠ i in l, P.val (x i)⁻¹ (f i/(x i)^d)=0 := by
    filter_upwards [hx.eventually (eventually_gt_atTop 0),hf] with i hi he
    have ec : f i/(x i)^d/((x i)⁻¹)^d=f i := by
      rw [inv_pow,div_inv_eq_mul,div_mul_cancel₀ _ (pow_ne_zero _ hi.ne')]
    rw [curveFace_eq _ _ _ hw (inv_ne_zero hi.ne'),inv_inv,ec,he,mul_zero]
  have e := face_separates P nz (tendsto_inv_atTop_zero.comp hx) (B.leading.comp hx) hy (conv (hx.eventually B.root)) (conv hxy)
  filter_upwards [e,hx.eventually (eventually_gt_atTop 0)] with i h hi
  exact (div_left_inj' (pow_ne_zero _ hi.ne')).mp h

private def dimCheck (l : List ZnTerm) (nx ny : ℕ) := l.all fun m => m.coeff==0 || (m.xdeg≤nx && m.ydeg≤ny)
private def homTerms {R : Type*} [CommRing R] (nx ny : ℕ) (a b c d : R) : List ZnTerm → R
  | [] => 0
  | m::l => (m.coeff:R)*a^m.xdeg*b^(nx-m.xdeg)*c^m.ydeg*d^(ny-m.ydeg)+homTerms nx ny a b c d l

private def hom_values (l : List ZnTerm) (nx ny : ℕ) (h : dimCheck l nx ny=true)
    (a b c d : ℝ) (hb : b≠0) (hd : d≠0) : homTerms nx ny a b c d l=b^nx*d^ny*sumTerms (a/b) (c/d) l := by
  induction l with
  | nil => simp [homTerms,sumTerms]
  | cons m l H =>
    have hh : (m.coeff=0 ∨ m.xdeg≤nx ∧ m.ydeg≤ny) ∧ dimCheck l nx ny=true := by simpa [dimCheck] using h
    change (m.coeff:ℝ)*a^m.xdeg*b^(nx-m.xdeg)*c^m.ydeg*d^(ny-m.ydeg)+homTerms nx ny a b c d l=
      b^nx*d^ny*(m.val (a/b) (c/d)+sumTerms (a/b) (c/d) l)
    rw [H hh.2,mul_add]; congr 1
    rcases hh.1 with h0|⟨hx,hy⟩
    · simp [ZnTerm.val,h0]
    have ex : b^nx=b^m.xdeg*b^(nx-m.xdeg) := by rw [← pow_add,Nat.add_sub_of_le hx]
    have ey : d^ny=d^m.ydeg*d^(ny-m.ydeg) := by rw [← pow_add,Nat.add_sub_of_le hy]
    rw [ex,ey]; simp only [ZnTerm.val,div_pow]; field_simp <;> ring

private def hom_analytic (l : List ZnTerm) (nx ny : ℕ) {a b c d : ℝ→ℝ} {x : ℝ}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x) (hd : AnalyticAt ℝ d x) :
    AnalyticAt ℝ (fun t=>homTerms nx ny (a t) (b t) (c t) (d t) l) x := by
  induction l with
  | nil => exact analyticAt_const
  | cons m l H => exact ((((analyticAt_const.mul (ha.pow _)).mul (hb.pow _)).mul (hc.pow _)).mul (hd.pow _)).add H

private def homExpr (nx ny : ℕ) (a b c d : ZnExpr) : List ZnTerm → ZnExpr
  | [] => 0
  | m::l => (.num m.coeff)*a^m.xdeg*b^(nx-m.xdeg)*c^m.ydeg*d^(ny-m.ydeg)+homExpr nx ny a b c d l
private def homExpr_val (nx ny : ℕ) (a b c d : ZnExpr) (l : List ZnTerm) (x y : ℝ) :
    (homExpr nx ny a b c d l).val x y = homTerms nx ny (a.val x y) (b.val x y) (c.val x y) (d.val x y) l := by
  induction l with
  | nil => simp [homExpr,homTerms,ZnExpr.val]
  | cons m l H => change _+_= _+_; rw [H]; rfl

/- The two theta series and their parity decompositions follow the merged A014549 proof by treybeathard-jpg. -/

private noncomputable def theta3 (q : ℝ) : ℝ :=
  ∑' m : ℤ, q ^ (m.natAbs ^ 2)

private noncomputable def theta4 (q : ℝ) : ℝ :=
  ∑' m : ℤ, (-1 : ℝ) ^ m.natAbs * q ^ (m.natAbs ^ 2)

private lemma summable_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ => q ^ (m.natAbs ^ 2) := by
  have hnat : Summable fun m : ℕ => q ^ (m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => pow_nonneg hq0 _) (fun m => ?_)
      (summable_geometric_of_lt_one hq0 hq1)
    exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  have hneg : Summable fun m : ℕ => q ^ ((-m : ℤ).natAbs ^ 2) := by
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.natAbs_natCast] using hnat, hneg⟩

private lemma summable_norm_theta3 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ => ‖q ^ (m.natAbs ^ 2)‖ :=
  (summable_theta3 hq0 hq1).norm

private lemma summable_norm_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ => ‖(-1 : ℝ) ^ m.natAbs * q ^ (m.natAbs ^ 2)‖ := by
  refine (summable_theta3 hq0 hq1).norm.congr fun m => ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul]

private lemma summable_theta4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ => (-1 : ℝ) ^ m.natAbs * q ^ (m.natAbs ^ 2) :=
  (summable_norm_theta4 hq0 hq1).of_norm

private lemma summable_succ_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ => q ^ ((n + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => pow_nonneg hq0 _) (fun n => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left q)
  calc
    q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
    _ = q * q ^ n := pow_succ' q n

private lemma tsum_succ_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ q / (1 - q) := by
  have hgeom : Summable fun n : ℕ => q * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q * q ^ n := fun n => by
    calc
      q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
      _ = q * q ^ n := pow_succ' q n
  calc
    (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q * q ^ n :=
      (summable_succ_sq hq0 hq1).tsum_le_tsum hle hgeom
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := (div_eq_mul_inv q (1 - q)).symm

private lemma theta3_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ theta3 q ∧ theta3 q ≤ 1 + 2 * (q / (1 - q)) := by
  have heven : Function.Even (fun m : ℤ => q ^ (m.natAbs ^ 2)) :=
    fun m => by simp only [Int.natAbs_neg]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_theta3 hq0 hq1)
  have h0 : q ^ ((0 : ℤ).natAbs ^ 2) = 1 := by simp
  have hpnat : (∑' n : ℕ+, q ^ ((↑(n : ℕ) : ℤ).natAbs ^ 2)) = ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
    have hcongr : (∑' n : ℕ+, q ^ ((↑(n : ℕ) : ℤ).natAbs ^ 2)) = ∑' n : ℕ+, q ^ ((n : ℕ) ^ 2) :=
      tsum_congr fun n => by simp only [Int.natAbs_natCast]
    rw [hcongr, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => q ^ (n ^ 2))]
  have htheta : theta3 q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
    rw [theta3, hsplit, h0, hpnat, nsmul_eq_mul]
    norm_num
  rw [htheta]
  have hnonneg : 0 ≤ ∑' n : ℕ, q ^ ((n + 1) ^ 2) := tsum_nonneg fun _ => pow_nonneg hq0 _
  have hle := tsum_succ_sq_le hq0 hq1
  constructor <;> linarith

private lemma theta3_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < theta3 q := by
  linarith [(theta3_bounds hq0 hq1).1]

private lemma neg_one_pow_add_natAbs (x y : ℤ) :
    (-1 : ℝ) ^ x.natAbs * (-1 : ℝ) ^ y.natAbs = (-1 : ℝ) ^ (x + y).natAbs := by
  have h (z : ℤ) : (-1 : ℝ) ^ z = (-1 : ℝ) ^ z.natAbs := by
    simp only [neg_one_zpow_eq_ite, neg_one_pow_eq_ite, Int.natAbs_even]
  simp only [← h, zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))]

private lemma natAbs_sq_add_sub (u v : ℤ) :
    (u + v).natAbs ^ 2 + (u - v).natAbs ^ 2 = 2 * (u.natAbs ^ 2 + v.natAbs ^ 2) := by
  zify
  simp only [sq_abs]
  ring

private lemma summable_prod_of_nonneg_mul {a b : ℤ → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y)
    (ha : Summable a) (hb : Summable b) :
    Summable fun p : ℤ × ℤ => a p.1 * b p.2 := by
  refine (summable_prod_of_nonneg fun p => mul_nonneg (ha0 p.1) (hb0 p.2)).mpr ?_
  refine ⟨fun x => hb.mul_left (a x), ?_⟩
  simp only [tsum_mul_left]
  exact ha.mul_right (∑' y, b y)

private lemma summable_q_pair {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  have hp := summable_prod_of_nonneg_mul (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
    (summable_theta3 hq0 hq1) (summable_theta3 hq0 hq1)
  refine hp.congr fun p => ?_
  rw [pow_add]

private lemma summable_q_pair_signed {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun p : ℤ × ℤ => (-1 : ℝ) ^ (p.1 + p.2).natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  refine ((summable_q_pair hq0 hq1).norm.congr fun p => ?_).of_norm
  simp only [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul]

private lemma summable_q_pair_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun p : ℤ × ℤ => (-1 : ℝ) ^ p.2.natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  refine ((summable_q_pair hq0 hq1).norm.congr fun p => ?_).of_norm
  simp only [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul]

private lemma theta3_sq_eq_prod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (theta3 q) ^ 2 = ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, theta3, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
    (summable_norm_theta3 hq0 hq1)]
  refine tsum_congr fun p => ?_
  rw [← pow_add]

private lemma theta4_sq_eq_prod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (theta4 q) ^ 2 = ∑' p : ℤ × ℤ,
      (-1 : ℝ) ^ (p.1 + p.2).natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [sq, theta4, tsum_mul_tsum_of_summable_norm (summable_norm_theta4 hq0 hq1)
    (summable_norm_theta4 hq0 hq1)]
  refine tsum_congr fun p => ?_
  calc
    (-1 : ℝ) ^ p.1.natAbs * q ^ (p.1.natAbs ^ 2) * ((-1 : ℝ) ^ p.2.natAbs * q ^ (p.2.natAbs ^ 2))
        = ((-1 : ℝ) ^ p.1.natAbs * (-1 : ℝ) ^ p.2.natAbs) *
          (q ^ (p.1.natAbs ^ 2) * q ^ (p.2.natAbs ^ 2)) := by ring
    _ = (-1 : ℝ) ^ (p.1 + p.2).natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
          rw [neg_one_pow_add_natAbs, ← pow_add]

private lemma theta3_mul_theta4_eq_prod {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    theta3 q * theta4 q = ∑' p : ℤ × ℤ,
      (-1 : ℝ) ^ p.2.natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
  rw [theta3, theta4, tsum_mul_tsum_of_summable_norm (summable_norm_theta3 hq0 hq1)
    (summable_norm_theta4 hq0 hq1)]
  refine tsum_congr fun p => ?_
  calc
    q ^ (p.1.natAbs ^ 2) * ((-1 : ℝ) ^ p.2.natAbs * q ^ (p.2.natAbs ^ 2))
        = (-1 : ℝ) ^ p.2.natAbs * (q ^ (p.1.natAbs ^ 2) * q ^ (p.2.natAbs ^ 2)) := by ring
    _ = (-1 : ℝ) ^ p.2.natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by rw [← pow_add]

private def parityPairEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))
  invFun q := if (q.1 + q.2) % 2 = 0 then Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
    else Sum.inr ((q.1 + q.2 - 1) / 2, (q.1 - q.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨u, v⟩ | ⟨u, v⟩
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; ext <;> omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; ext <;> omega
  right_inv q := by
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> ext <;> omega

private def swapOddEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, -p.2 - 1)
  invFun p := (p.1, -p.2 - 1)
  left_inv p := by
    ext
    · rfl
    · dsimp only; omega
  right_inv p := by
    ext
    · rfl
    · dsimp only; omega

private lemma tsum_split {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    (∑' c, f c) = (∑' a, f (e (Sum.inl a))) + ∑' b, f (e (Sum.inr b)) := by
  have hs := (e.summable_iff (f := f)).mpr hf
  exact (e.tsum_eq f).symm.trans
    ((hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective))

private lemma agm_step_arith {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ((theta3 q) ^ 2 + (theta4 q) ^ 2) / 2 = (theta3 (q ^ 2)) ^ 2 := by
  have hq2_0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  let F : ℤ × ℤ → ℝ := fun p => q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
  let G : ℤ × ℤ → ℝ := fun p => (-1 : ℝ) ^ (p.1 + p.2).natAbs * F p
  have h3split : (theta3 q) ^ 2 =
      (theta3 (q ^ 2)) ^ 2 + ∑' p : ℤ × ℤ, F (parityPairEquiv (Sum.inr p)) := by
    rw [theta3_sq_eq_prod hq0 hq1]
    change (∑' p : ℤ × ℤ, F p) = _
    rw [tsum_split parityPairEquiv (f := F) (summable_q_pair hq0 hq1), theta3_sq_eq_prod hq2_0 hq2_1]
    congr 1
    refine tsum_congr fun p => ?_
    simp only [parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl, F,
      natAbs_sq_add_sub, pow_mul]
  have h4split : (theta4 q) ^ 2 =
      (theta3 (q ^ 2)) ^ 2 - ∑' p : ℤ × ℤ, F (parityPairEquiv (Sum.inr p)) := by
    rw [theta4_sq_eq_prod hq0 hq1]
    change (∑' p : ℤ × ℤ, G p) = _
    rw [tsum_split parityPairEquiv (f := G) (summable_q_pair_signed hq0 hq1),
      theta3_sq_eq_prod hq2_0 hq2_1, sub_eq_add_neg, ← tsum_neg]
    congr 1
    · refine tsum_congr fun p => ?_
      have hev : Even ((p.1 + p.2 + (p.1 - p.2)).natAbs) := Int.natAbs_even.mpr ⟨p.1, by ring⟩
      simp only [parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl, G, F]
      rw [hev.neg_one_pow, one_mul, natAbs_sq_add_sub, pow_mul]
    · refine tsum_congr fun p => ?_
      have hodd : Odd ((p.1 + p.2 + 1 + (p.1 - p.2)).natAbs) := Int.natAbs_odd.mpr ⟨p.1, by ring⟩
      simp only [parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inr, G, F]
      rw [hodd.neg_one_pow]
      ring
  linarith

private lemma agm_step_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    theta3 q * theta4 q = (theta4 (q ^ 2)) ^ 2 := by
  have hq2_0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  let H : ℤ × ℤ → ℝ := fun p =>
    (-1 : ℝ) ^ p.2.natAbs * q ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)
  have hsplit : theta3 q * theta4 q =
      (theta4 (q ^ 2)) ^ 2 + ∑' p : ℤ × ℤ, H (parityPairEquiv (Sum.inr p)) := by
    rw [theta3_mul_theta4_eq_prod hq0 hq1]
    change (∑' p : ℤ × ℤ, H p) = _
    rw [tsum_split parityPairEquiv (f := H) (summable_q_pair_half hq0 hq1),
      theta4_sq_eq_prod hq2_0 hq2_1]
    congr 1
    refine tsum_congr fun p => ?_
    have hsign : (-1 : ℝ) ^ (p.1 - p.2).natAbs = (-1 : ℝ) ^ (p.1 + p.2).natAbs := by
      have h1 : p.1 - p.2 = p.1 + (-p.2) := by ring
      rw [h1, ← neg_one_pow_add_natAbs, Int.natAbs_neg, neg_one_pow_add_natAbs]
    simp only [parityPairEquiv, Equiv.coe_fn_mk, Sum.elim_inl, H]
    rw [hsign, natAbs_sq_add_sub, pow_mul]
  have hodd_zero : (∑' p : ℤ × ℤ, H (parityPairEquiv (Sum.inr p))) = 0 := by
    let T : ℝ := ∑' p : ℤ × ℤ, H (parityPairEquiv (Sum.inr p))
    have hneg : T = -T := by
      calc
        T = ∑' p : ℤ × ℤ, H (parityPairEquiv (Sum.inr (swapOddEquiv p))) :=
            (swapOddEquiv.tsum_eq (fun p => H (parityPairEquiv (Sum.inr p)))).symm
        _ = ∑' p : ℤ × ℤ, -(H (parityPairEquiv (Sum.inr p))) := by
            refine tsum_congr fun p => ?_
            have h1 : p.1 + (-p.2 - 1) + 1 = p.1 - p.2 := by ring
            have h2 : p.1 - (-p.2 - 1) = p.1 + p.2 + 1 := by ring
            have hpar : (-1 : ℝ) ^ (p.1 + p.2 + 1).natAbs = -((-1 : ℝ) ^ (p.1 - p.2).natAbs) := by
              have heq : p.1 + p.2 + 1 = (p.1 - p.2) + (2 * p.2 + 1) := by ring
              have hodd : Odd ((2 * p.2 + 1).natAbs) := Int.natAbs_odd.mpr ⟨p.2, rfl⟩
              rw [heq, ← neg_one_pow_add_natAbs, hodd.neg_one_pow]
              ring
            simp only [parityPairEquiv, swapOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr, H]
            rw [h1, h2, hpar, add_comm ((p.1 - p.2).natAbs ^ 2)]
            ring
        _ = -T := tsum_neg
    linarith
  linarith

private lemma exp_pow_natAbs_sq (c : ℝ) (m : ℤ) :
    Real.exp c ^ (m.natAbs ^ 2) = Real.exp (c * (m : ℝ) ^ 2) := by
  rw [← Real.exp_nat_mul]
  have h : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  rw [← Int.cast_natCast, h, Int.cast_pow, mul_comm]

private def evenOddIntEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun n => 2 * n) (fun n => 2 * n + 1)
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv x := by
    rcases x with n | n
    · dsimp only [Sum.elim_inl]
      split_ifs
      · congr 1; omega
      · omega
    · dsimp only [Sum.elim_inr]
      split_ifs
      · omega
      · congr 1; omega
  right_inv m := by
    dsimp only
    split_ifs <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> omega

private def even_odd_split {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    theta3 q + theta4 q = 2 * theta3 (q^4) ∧ theta3 (q^4) < theta3 q := by
  have h2 : q^2 < 1 := by nlinarith
  have h4 : q^4 < q := by simpa using (pow_lt_pow_right_of_lt_one₀ hq h1 (by norm_num : 1 < 4))
  have a := agm_step_arith hq.le h1
  have b := agm_step_geom hq.le h1
  have c := agm_step_arith (sq_nonneg q) h2
  rw [show (q^2)^2 = q^4 by ring] at c
  have hp := theta3_pos hq.le h1
  have hp4 := theta3_pos (pow_nonneg hq.le 4) (h4.trans h1)
  have hb : 0 ≤ theta4 q := (nonneg_of_mul_nonneg_right (b.symm ▸ sq_nonneg _) hp)
  constructor
  · apply (sq_eq_sq₀ (by linarith : 0 ≤ theta3 q + theta4 q) (by positivity)).mp
    nlinarith only [a,b,c]
  · apply Summable.tsum_lt_tsum (i := (1:ℤ)) (fun n => pow_le_pow_left₀ (pow_nonneg hq.le _) h4.le _) _
      (summable_theta3 (pow_nonneg hq.le _) (h4.trans h1)) (summable_theta3 hq.le h1)
    simpa using h4

private noncomputable def nome (y : ℝ) : ℝ := Real.exp (-Real.pi*y)
private noncomputable def th (y : ℝ) : ℝ := theta3 (nome y)
private noncomputable def thAlt (y : ℝ) : ℝ := 2*th (4*y) - th y
private noncomputable def thHalf (y : ℝ) : ℝ := th (y/4) - th y

private def nome_pos (y : ℝ) : 0 < nome y := Real.exp_pos _
private def nome_lt {y : ℝ} (hy : 0 < y) : nome y < 1 := by
  apply Real.exp_lt_one_iff.mpr; nlinarith [Real.pi_pos]
private def nome_mult (n : ℕ) (y : ℝ) : nome ((n:ℝ)*y) = (nome y)^n := by
  unfold nome; rw [← Real.exp_nat_mul]; congr 1; ring

private def th_poisson {y : ℝ} (hy : 0 < y) : th (1/y) = Real.sqrt y * th y := by
  have expand (z : ℝ) : th z = ∑' n : ℤ, Real.exp (-Real.pi*z*(n:ℝ)^2) :=
    tsum_congr (exp_pow_natAbs_sq (-Real.pi*z))
  have h := Real.tsum_exp_neg_mul_int_sq hy
  rw [← Real.sqrt_eq_rpow] at h
  rw [expand,expand,h]; have hs := (Real.sqrt_pos.2 hy).ne'
  rw [← mul_assoc]; field_simp [hs]

private def th_alt_eq {y : ℝ} (hy : 0 < y) : thAlt y = theta4 (nome y) := by
  have e := (even_odd_split (nome_pos y) (nome_lt hy)).1
  change 2 * theta3 (nome (4*y)) - theta3 (nome y) = _
  rw [show nome (4*y) = (nome y)^4 from nome_mult 4 y]; linarith

private def th_half_pos {y : ℝ} (hy : 0 < y) : 0 < thHalf y := by
  have h := (even_odd_split (nome_pos (y/4)) (nome_lt (show 0 < y/4 by positivity))).2
  have e : nome y = (nome (y/4))^4 := by convert nome_mult 4 (y/4) using 2 <;> ring
  unfold thHalf th; rwa [sub_pos,e]

private def th_invert {y : ℝ} (hy : 0 < y) :
    thHalf (1/y) = Real.sqrt y * thAlt y := by
  unfold thHalf thAlt
  rw [show (1/y)/4 = 1/(4*y) by ring, th_poisson (by positivity : 0 < 4*y),th_poisson hy,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num; ring

private def th_alt_pos {y : ℝ} (hy : 0 < y) : 0 < thAlt y := by
  have h := th_half_pos (one_div_pos.mpr hy)
  rw [th_invert hy] at h
  exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.2 hy)).mp h

private def theta_quartic {y : ℝ} (hy : 0 < y) :
    (th y)^4 = (thHalf y)^4 + (thAlt y)^4 := by
  let q := nome (y/4)
  have hq : 0 < q := nome_pos _
  have h1 : q < 1 := nome_lt (by positivity : 0 < y/4)
  have h2 : q^2 < 1 := by nlinarith
  have e : nome y = q^4 := by dsimp [q]; convert nome_mult 4 (y/4) using 2 <;> ring
  have he := (even_odd_split hq h1).1
  have ar := agm_step_arith hq.le h1
  have ge := agm_step_geom hq.le h1
  have ge2 := agm_step_geom (sq_nonneg q) h2
  rw [show (q^2)^2 = q^4 by ring] at ge2
  rw [th_alt_eq hy]; unfold thHalf th; rw [e]
  change (theta3 (q^4))^4 = (theta3 q - theta3 (q^4))^4 + (theta4 (q^4))^4
  have htt : theta3 (q^4) = (theta3 q + theta4 q)/2 := by linarith
  rw [htt, show (theta4 (q^4))^4 = ((theta4 (q^4))^2)^2 by ring,← ge2,mul_pow,← ge,← ar]
  ring

private def theta_axis (y : ℝ) : jacobiTheta ((y:ℂ)*Complex.I) = (th y:ℂ) := by
  unfold th theta3 jacobiTheta
  rw [Complex.ofReal_tsum]
  apply tsum_congr; intro n
  have e : (Real.pi:ℂ)*Complex.I*(n:ℂ)^2*((y:ℂ)*Complex.I) = ((-Real.pi*y*(n:ℝ)^2:ℝ):ℂ) := by
    push_cast; linear_combination (Real.pi:ℂ)*(n:ℂ)^2*(y:ℂ)*Complex.I_sq
  rw [e, ← Complex.ofReal_exp,← exp_pow_natAbs_sq]; rfl

private def th_analytic {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ th y := by
  have hc : AnalyticAt ℂ jacobiTheta ((y:ℂ)*Complex.I) := by
    apply DifferentiableOn.analyticAt (s := {u : ℂ | 0 < u.im})
      (fun u hu => (differentiableAt_jacobiTheta hu).differentiableWithinAt)
    exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simpa using hy)
  have hf := (hc.comp (f := fun z : ℂ => z*Complex.I) (analyticAt_id.mul analyticAt_const : AnalyticAt ℂ (fun z : ℂ => z*Complex.I) y)).re_ofReal
  exact hf.congr (Filter.Eventually.of_forall fun x => by change (jacobiTheta ((x:ℂ)*Complex.I)).re=th x; rw [theta_axis,Complex.ofReal_re])

private def th_pos {y : ℝ} (hy : 0 < y) : 0 < th y := theta3_pos (nome_pos _).le (nome_lt hy)

private noncomputable def tLambda (y : ℝ) := (thHalf y/th y)^4
private noncomputable def tH (y : ℝ) := (thAlt y/th y)^2
private noncomputable def levelB (s : ℝ) := 16/(s*(1-s))+256*s*(1-s)
private noncomputable def thetaB (y : ℝ) := levelB (tLambda y)

private def tH_lambda {y : ℝ} (hy : 0 < y) : 1-(tH y)^2=tLambda y := by
  have h := theta_quartic hy
  dsimp only [tH,tLambda]; field_simp [(th_pos hy).ne']; linear_combination h

private def lambda_range {y : ℝ} (hy : 0 < y) : tLambda y ∈ Set.Ioo (0:ℝ) 1 := by
  have H : 0 < tH y := by unfold tH; exact pow_pos (div_pos (th_alt_pos hy) (th_pos hy)) _
  exact ⟨pow_pos (div_pos (th_half_pos hy) (th_pos hy)) _,by rw [← tH_lambda hy]; nlinarith [sq_pos_of_pos H]⟩

private def lambda_inversion {y : ℝ} (hy : 0 < y) : tLambda (1/y) = 1-tLambda y := by
  rw [← tH_lambda hy]
  unfold tLambda tH; rw [th_invert hy,th_poisson hy,mul_div_mul_left _ _ (Real.sqrt_pos.mpr hy).ne']
  ring

private def thetaB_inversion {y : ℝ} (hy : 0 < y) : thetaB (1/y) = thetaB y := by
  unfold thetaB; rw [lambda_inversion hy]; unfold levelB; ring_nf

private def thetaB_analytic {y : ℝ} (hy : 0 < y) : AnalyticAt ℝ thetaB y := by
  have pos := lambda_range hy
  have hH : AnalyticAt ℝ thHalf y := ((th_analytic (by positivity : 0 < y/4)).comp (f := fun z : ℝ => z/4) (analyticAt_id.div_const (c := (4:ℝ)))).sub (th_analytic hy)
  have hL : AnalyticAt ℝ tLambda y := (hH.div (th_analytic hy) (th_pos hy).ne').pow 4
  have d := (analyticAt_const.sub hL : AnalyticAt ℝ (fun z=>1-tLambda z) y)
  exact (analyticAt_const.div (hL.mul d) (mul_ne_zero pos.1.ne' (sub_pos.mpr pos.2).ne')).add ((analyticAt_const.mul hL).mul d)

private def lambda_dup {y : ℝ} (hy : 0 < y) : tLambda (2*y) = ((1-tH y)/(1+tH y))^2 := by
  let q := nome y
  have q0 : 0 < q := nome_pos _
  have q1 : q < 1 := nome_lt hy
  have den := agm_step_arith q0.le q1
  have num := agm_step_geom q0.le q1
  rw [← tH_lambda (show 0<2*y by positivity)]
  have e : nome (2*y)=q^2 := nome_mult 2 y
  unfold tH; rw [th_alt_eq (by positivity : 0<2*y), th_alt_eq hy]
  unfold th; rw [e]
  change 1-((theta4 (q^2)/theta3 (q^2))^2)^2 = ((1-(theta4 q/theta3 q)^2)/(1+(theta4 q/theta3 q)^2))^2
  rw [div_pow,← num,← den]
  have h3 := theta3_pos q0.le q1
  have h2 : 0 < (theta3 q)^2 + (theta4 q)^2 := by positivity
  have h0 : 1+(theta4 q/theta3 q)^2 ≠ 0 := by positivity
  field_simp [h0,h2.ne',h3.ne'] <;> ring

private def theta3_linear_bound {q : ℝ} (hq : 0 < q) (h1 : q < 1) :
    2 ≤ (theta3 q-1)/q ∧ (theta3 q-1)/q ≤ 2/(1-q) := by
  have L := theta3_bounds hq.le h1
  have hs := (summable_theta3 hq.le h1).sum_le_tsum (s := ({0,1,-1}:Finset ℤ)) fun n _ => pow_nonneg hq.le _
  norm_num [Finset.sum_insert,theta3] at hs
  constructor
  · apply (le_div_iff₀ hq).mpr; change _ ≤ (∑' n : ℤ,q^(n.natAbs^2))-1; linarith
  · apply (div_le_iff₀ hq).mpr; calc
      _ ≤ 2*(q/(1-q)) := by linarith [L.2]
      _ = _ := by ring

private def nome_tendsto : Tendsto nome atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))

private def theta_first : Tendsto (fun y => (th y-1)/nome y) atTop (𝓝 2) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 2) (h := fun y => 2/(1-nome y)) tendsto_const_nhds
  · have L : Tendsto (fun y : ℝ => 2/(1-nome y)) atTop (𝓝 ((2:ℝ)/(1-0))) :=
      (tendsto_const_nhds (x := (2:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).sub nome_tendsto) (by norm_num)
    norm_num only [sub_zero, div_one] at L; exact L
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using (theta3_linear_bound (nome_pos y) (nome_lt hy)).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using (theta3_linear_bound (nome_pos y) (nome_lt hy)).2

private def theta_tendsto : Tendsto th atTop (𝓝 1) := by
  have H := (theta_first.mul nome_tendsto).add_const 1
  norm_num at H
  exact H.congr' (Filter.Eventually.of_forall fun x => by rw [div_mul_cancel₀ _ (nome_pos _).ne']; ring)

private def lambda_lead : Tendsto (fun y => tLambda y / nome y) atTop (𝓝 16) := by
  have div4 : Tendsto (fun y : ℝ => y/4) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have l4 := nome_tendsto.comp div4
  have lim := ((theta_first.comp div4).sub (theta_first.mul (l4.pow 3))).div theta_tendsto (by norm_num)
  have lim4 := lim.pow 4; norm_num at lim4
  apply lim4.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have e : nome y=(nome (y/4))^4 := by convert nome_mult 4 (y/4) using 2 <;> ring
  have nz := (nome_pos (y/4)).ne'
  change ((((th (y/4)-1)/nome (y/4)-(th y-1)/nome y*(nome (y/4))^3)/th y)^4) = tLambda y/nome y
  rw [e]; unfold tLambda thHalf
  field_simp [nz,(th_pos hy).ne'] <;> ring

private def thetaB_lead : Tendsto (fun y => thetaB y*nome y) atTop (𝓝 1) := by
  have s0 : Tendsto tLambda atTop (𝓝 0) := by
    have e := lambda_lead.mul nome_tendsto; norm_num at e
    exact e.congr' (Filter.Eventually.of_forall fun y => div_mul_cancel₀ _ (nome_pos _).ne')
  have L := ((tendsto_const_nhds (x := (16:ℝ))).div
    (lambda_lead.mul ((tendsto_const_nhds (x := (1:ℝ))).sub s0)) (by norm_num : 16*(1-(0:ℝ))≠0)).add
    ((((tendsto_const_nhds (x := (256:ℝ))).mul s0).mul ((tendsto_const_nhds (x := (1:ℝ))).sub s0)).mul nome_tendsto)
  norm_num at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  have H := lambda_range hy
  change 16/((tLambda y/nome y)*(1-tLambda y))+256*tLambda y*(1-tLambda y)*nome y=thetaB y*nome y
  unfold thetaB levelB; field_simp [(nome_pos y).ne',H.1.ne',(sub_pos.mpr H.2).ne'] <;> ring

open Set
private structure TailChart (f : ℝ → ℝ) (a : ℝ) : Prop where
  ana : ∀ x, a≤x → AnalyticAt ℝ f x
  pos : ∀ x, a≤x → 0<deriv f x
  top : Tendsto f atTop atTop

private noncomputable def tailInverse (f : ℝ→ℝ) (a y : ℝ) : ℝ := by
  classical
  exact if h : ∃ x, a≤x ∧ f x=y then h.choose else a

private def TailChart.mono {f a} (H : TailChart f a) : StrictMonoOn f (Ici a) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (fun x h => (H.ana x h).continuousAt.continuousWithinAt)
    fun x hx => H.pos x (interior_subset hx)

private def TailChart.cover {f a} (H : TailChart f a) {y : ℝ} (hy : f a≤y) : ∃ x, a≤x ∧ f x=y := by
  obtain ⟨b,hb,hf⟩ := ((eventually_gt_atTop a).and (H.top.eventually (eventually_gt_atTop y))).exists
  have hc : ContinuousOn f (Icc a b) := fun x hx => (H.ana x hx.1).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hb.le hc (⟨hy,hf.le⟩ : y ∈ Icc (f a) (f b))
  exact ⟨x,hx.1,hfx⟩

private def TailChart.right {f a} (H : TailChart f a) {y : ℝ} (hy : f a≤y) :
    a≤tailInverse f a y ∧ f (tailInverse f a y)=y := by
  have h := H.cover hy; simp only [tailInverse,dif_pos h]; exact h.choose_spec

private def TailChart.left {f a} (H : TailChart f a) {x : ℝ} (hx : a≤x) :
    tailInverse f a (f x)=x := by
  have h := H.right (H.mono.monotoneOn (Set.self_mem_Ici : a ∈ Ici a) hx hx)
  exact H.mono.injOn h.1 hx h.2

private def TailChart.gt {f a} (H : TailChart f a) {y : ℝ} (hy : f a<y) : a<tailInverse f a y := by
  obtain ⟨h,e⟩ := H.right hy.le
  exact h.lt_of_ne (by intro z; rw [←z] at e; linarith)

private def TailChart.inv_top {f a} (H : TailChart f a) : Tendsto (tailInverse f a) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  let m := max z a
  have am : a ≤ m := le_max_right _ _
  filter_upwards [eventually_ge_atTop (f m)] with y hy
  have h := H.right ((H.mono.monotoneOn (Set.self_mem_Ici : a ∈ Ici a) am am).trans hy)
  apply (le_max_left z a).trans
  apply (H.mono.le_iff_le am h.1).mp
  rw [h.2]; exact hy

private def TailChart.inv_analytic {f a} (H : TailChart f a) {y : ℝ} (hy : f a<y) :
    AnalyticAt ℝ (tailInverse f a) y := by
  let x := tailInverse f a y
  have xx : a<x := H.gt hy
  have e : f x=y := (H.right hy.le).2
  rw [←e]
  apply (analyticAt_comp_iff_of_deriv_ne_zero (H.ana _ xx.le) (H.pos _ xx.le).ne').mp
  apply analyticAt_id.congr
  filter_upwards [lt_mem_nhds xx] with v hv
  exact (H.left hv.le).symm

private def TailChart.d_inverse {f a} (H : TailChart f a) {y : ℝ} (hy : f a<y) :
    HasDerivAt (tailInverse f a) (deriv f (tailInverse f a y))⁻¹ y := by
  let x := tailInverse f a y
  have xx := H.gt hy
  have e := (H.right hy.le).2
  have h := (H.ana _ xx.le).differentiableAt.hasDerivAt.comp y (H.inv_analytic hy).differentiableAt.hasDerivAt
  have eh : f ∘ tailInverse f a =ᶠ[𝓝 y] id := by
    filter_upwards [lt_mem_nhds hy] with v hv using (H.right hv.le).2
  have eq := h.deriv.symm.trans (eh.deriv_eq.trans (deriv_id y))
  apply (H.inv_analytic hy).differentiableAt.hasDerivAt.congr_deriv
  rw [← one_div]; apply (eq_div_iff (H.pos _ xx.le).ne').mpr; simpa [mul_comm] using eq

private noncomputable def schwarzAt (f : ℝ→ℝ) (x : ℝ) :=
  schwarz (deriv f x) (deriv (deriv f) x) (deriv (deriv (deriv f)) x)

private def analytic_posjet (f : ℝ→ℝ) (a : ℝ) (hf : ∀ x, a<x → AnalyticAt ℝ f x)
    (hp : ∀ x, a<x → 0<deriv f x) : Nonempty (PosJet f a) := by
  exact ⟨⟨deriv f,deriv (deriv f),deriv (deriv (deriv f)),fun x h => (hf x h).differentiableAt.hasDerivAt,
    fun x h => (hf x h).deriv.differentiableAt.hasDerivAt,fun x h => (hf x h).deriv.deriv.differentiableAt.hasDerivAt,hp⟩⟩

private def schwarzAt_comp {f g : ℝ→ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x) (hf : AnalyticAt ℝ f (g x))
    (hn : deriv f (g x)≠0) (hm : deriv g x≠0) :
    schwarzAt (f ∘ g) x = schwarzAt f (g x)*(deriv g x)^2+schwarzAt g x := by
  let f1 := deriv f
  let f2 := deriv f1
  let f3 := deriv f2
  let p := deriv g
  let q := deriv p
  let r := deriv q
  let G := f ∘ g
  let U := fun x => f1 (g x)*p x
  let V := fun x => f2 (g x)*(p x)^2+f1 (g x)*q x
  have near0 : ∀ᶠ z in 𝓝 x, AnalyticAt ℝ f (g z) ∧ AnalyticAt ℝ g z :=
    (hg.continuousAt.tendsto.eventually hf.eventually_analyticAt).and hg.eventually_analyticAt
  have near1 : deriv G =ᶠ[𝓝 x] U := by
    filter_upwards [near0] with z h
    exact (h.1.differentiableAt.hasDerivAt.comp z h.2.differentiableAt.hasDerivAt).deriv
  have near2 : deriv (deriv G)=ᶠ[𝓝 x] V := by
    filter_upwards [near0,eventually_eventually_nhds.2 near1] with z h e
    change deriv G =ᶠ[𝓝 z] U at e
    rw [e.deriv_eq]
    have d := (h.1.deriv.differentiableAt.hasDerivAt.comp z h.2.differentiableAt.hasDerivAt).mul h.2.deriv.differentiableAt.hasDerivAt
    change deriv U z=_
    rw [show deriv U z=_ from d.deriv]; change f2 (g z)*p z*p z+f1 (g z)*q z=_; dsimp only [V]; ring
  have d3 := (((hf.deriv.deriv.differentiableAt.hasDerivAt.comp x hg.differentiableAt.hasDerivAt).mul
    (hg.deriv.differentiableAt.hasDerivAt.pow 2)).add
    ((hf.deriv.differentiableAt.hasDerivAt.comp x hg.differentiableAt.hasDerivAt).mul hg.deriv.deriv.differentiableAt.hasDerivAt))
  have h3 : deriv (deriv (deriv G)) x=f3 (g x)*(p x)^3+3*f2 (g x)*p x*q x+f1 (g x)*r x := by
    rw [near2.deriv_eq,show deriv V x=_ from d3.deriv]
    change (f3 (g x)*p x*(p x)^2+f2 (g x)*(2*(p x)^1*q x))+(f2 (g x)*p x*q x+f1 (g x)*r x)=_
    ring
  change schwarz (deriv G x) (deriv (deriv G) x) (deriv (deriv (deriv G)) x)=_
  rw [near1.self_of_nhds,near2.self_of_nhds,h3]; exact schwarz_comp _ _ _ _ _ _ hn hm

private def schwarzAt_local {f g : ℝ→ℝ} {x : ℝ} (h : f=ᶠ[𝓝 x] g) : schwarzAt f x=schwarzAt g x := by
  unfold schwarzAt
  rw [h.deriv_eq,h.deriv.deriv_eq,h.deriv.deriv.deriv_eq]

private def match_eventual {f g : ℝ→ℝ} {c : ℝ}
    (af : ∀ᶠ x in atTop, AnalyticAt ℝ f x) (ag : ∀ᶠ x in atTop, AnalyticAt ℝ g x)
    (pf : ∀ᶠ x in atTop, 0<deriv f x) (pg : ∀ᶠ x in atTop, 0<deriv g x)
    (hs : ∀ᶠ x in atTop, schwarzAt f x=schwarzAt g x) (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun z => f z-c*g z) atTop (𝓝 0)) : f=ᶠ[atTop] fun z => c*g z := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (af.and (ag.and (pf.and (pg.and hs))))
  let jet (H : ℝ→ℝ) (h : ∀ x, a<x→AnalyticAt ℝ H x) (p : ∀ x, a<x→0<deriv H x) : PosJet H a :=
    ⟨deriv H,deriv (deriv H),deriv (deriv (deriv H)),fun x e => (h x e).differentiableAt.hasDerivAt,
      fun x e => (h x e).deriv.differentiableAt.hasDerivAt,fun x e => (h x e).deriv.deriv.differentiableAt.hasDerivAt,p⟩
  have H := match_log_tail (jet f (fun x h => (ha x h.le).1) (fun x h => (ha x h.le).2.2.1))
    (jet g (fun x h => (ha x h.le).2.1) (fun x h => (ha x h.le).2.2.2.1))
    (fun x h => (ha x h.le).2.2.2.2) hf hg hd
  filter_upwards [eventually_gt_atTop a] with x h using H x h

private structure LogCoordinate (C W : ℝ→ℝ) : Prop where
  analytic : ∀ᶠ x in atTop, AnalyticAt ℝ W x
  positive : ∀ᶠ x in atTop, 0<deriv W x
  divergent : Tendsto W atTop atTop
  asymptotic : Tendsto (fun x=>W x-Real.log x) atTop (𝓝 0)
  connection : ∀ᶠ x in atTop, schwarzAt W x = C x

private structure Correspondence (C D b : ℝ→ℝ) (d : ℕ) : Prop where
  analytic : ∀ᶠ x in atTop, AnalyticAt ℝ b x
  positive : ∀ᶠ x in atTop, 0<deriv b x
  divergent : Tendsto b atTop atTop
  leading : Tendsto (fun x : ℝ=>b x/x^d) atTop (𝓝 1)
  preserves : ∀ᶠ x in atTop, C x=D (b x)*(deriv b x)^2+schwarzAt b x

private def log_leading {b : ℝ→ℝ} {d : ℕ} (S : Tendsto b atTop atTop)
    (h : Tendsto (fun x : ℝ=>b x/x^d) atTop (𝓝 1)) :
    Tendsto (fun x=>Real.log (b x)-(d:ℝ)*Real.log x) atTop (𝓝 0) := by
  have H := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp h
  rw [Real.log_one] at H; apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),S.eventually (eventually_gt_atTop 0)] with x hx hb
  change Real.log (b x/x^d)=_
  rw [Real.log_div hb.ne' (pow_ne_zero _ hx.ne'),Real.log_pow]

private def match_coordinate {C D W B b : ℝ→ℝ} {d : ℕ}
    (H : LogCoordinate C W) (J : LogCoordinate D B) (E : Correspondence C D b d) :
    (B ∘ b)=ᶠ[atTop] fun x=>(d:ℝ)*W x := by
  have pre := E.divergent.eventually (J.analytic.and (J.positive.and J.connection))
  have A : ∀ᶠ x in atTop, AnalyticAt ℝ (B ∘ b) x := by
    filter_upwards [pre,E.analytic] with x h hb using h.1.comp hb
  have P : ∀ᶠ x in atTop, 0<deriv (B ∘ b) x := by
    filter_upwards [pre,E.analytic,E.positive] with x h hb hp
    rw [(h.1.differentiableAt.hasDerivAt.comp x hb.differentiableAt.hasDerivAt).deriv]; exact mul_pos h.2.1 hp
  have S : ∀ᶠ x in atTop, schwarzAt (B ∘ b) x=schwarzAt W x := by
    filter_upwards [pre,E.analytic,E.positive,E.preserves,H.connection] with x h hb hp he hw
    rw [schwarzAt_comp hb h.1 h.2.1.ne' hp.ne',h.2.2,hw,he]
  have L := ((J.asymptotic.comp E.divergent).add (log_leading E.divergent E.leading)).sub (H.asymptotic.const_mul (d:ℝ))
  norm_num only [add_zero,mul_zero,sub_zero] at L
  apply match_eventual A H.analytic P H.positive S (J.divergent.comp E.divergent) H.divergent
  apply L.congr' (Filter.Eventually.of_forall _)
  intro x; change ((B (b x)-Real.log (b x))+(Real.log (b x)-(d:ℝ)*Real.log x))-(d:ℝ)*(W x-Real.log x)= B (b x)-(d:ℝ)*W x; ring

private def next_coordinate {C D W b : ℝ→ℝ} (H : LogCoordinate C W)
    (E : Correspondence C D b 1) : ∃ B, LogCoordinate D B := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (E.analytic.and E.positive)
  let F : TailChart b a := ⟨fun x h => (ha x h).1,fun x h => (ha x h).2,E.divergent⟩
  let inv := tailInverse b a
  let B := W ∘ inv
  have invT : Tendsto inv atTop atTop := F.inv_top
  have left : B ∘ b =ᶠ[atTop] W := by
    filter_upwards [eventually_ge_atTop a] with x hx; change W (inv (b x))=_; rw [show inv (b x)=x from F.left hx]
  have an : ∀ᶠ y in atTop, AnalyticAt ℝ B y := by
    filter_upwards [eventually_gt_atTop (b a),invT.eventually H.analytic] with y h ha
    exact ha.comp (F.inv_analytic h)
  have ps : ∀ᶠ y in atTop, 0<deriv B y := by
    filter_upwards [eventually_gt_atTop (b a),invT.eventually H.analytic,invT.eventually H.positive] with y h wa wp
    have e := (wa.differentiableAt.hasDerivAt.comp y (F.d_inverse h)).deriv
    change 0 < deriv (W ∘ inv) y; rw [e]; exact mul_pos wp (inv_pos.mpr (F.pos _ (F.gt h).le))
  have eqlog := (log_leading E.divergent E.leading).comp invT
  have asy := (H.asymptotic.comp invT).sub eqlog
  norm_num only [sub_zero,Nat.cast_one,one_mul] at asy
  refine ⟨B,⟨an,ps,H.divergent.comp invT,asy.congr' ?_,?_⟩⟩
  · filter_upwards [eventually_gt_atTop (b a)] with y h
    change (W (inv y)-Real.log (inv y))-(Real.log (b (inv y))-Real.log (inv y))=_
    rw [(F.right h.le).2]; change _ = W (inv y)-Real.log y; ring
  · have tail : ∀ᶠ x in atTop, schwarzAt B (b x)=D (b x) := by
      obtain ⟨A,hA⟩ := eventually_atTop.1 left
      filter_upwards [E.divergent.eventually an,E.divergent.eventually ps,E.analytic,E.positive,E.preserves,H.connection,eventually_gt_atTop A]
        with x hB hP hb hp he hw hA0
      have loc : (B ∘ b)=ᶠ[𝓝 x] W := by filter_upwards [lt_mem_nhds hA0] with w h using hA w h.le
      have s := schwarzAt_local loc
      rw [schwarzAt_comp hb hB hP.ne' hp.ne',hw,he] at s
      exact (mul_left_inj' (pow_ne_zero _ hp.ne')).mp (add_right_cancel s)
    filter_upwards [invT.eventually tail,eventually_gt_atTop (b a)] with y h hy
    have ee : b (inv y)=y := (F.right hy.le).2
    rwa [ee] at h

private def coordinate_injective {C W : ℝ→ℝ} (H : LogCoordinate C W) :
    ∃ a, Set.InjOn W (Ici a) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (H.analytic.and H.positive)
  exact ⟨a,(show TailChart W a from ⟨fun x h=>(ha x h).1,fun x h=>(ha x h).2,H.divergent⟩).mono.injOn⟩

private def doubling_rigidity (f : ℝ→ℝ) (h : ∀ᶠ y in atTop, f (2*y)=2*f y)
    (hz : Tendsto f atTop (𝓝 0)) : f =ᶠ[atTop] fun _=>0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (max 0 a)] with y hy
  have yp : 0<y := (le_max_left ..).trans_lt hy
  have ay : a≤y := (le_max_right ..).trans hy.le
  have iter (n : ℕ) : f (2^n*y)=2^n*f y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (2:ℝ),mul_assoc,ha _ (ay.trans (le_mul_of_one_le_left yp.le (one_le_pow₀ (by norm_num)))),ih,mul_assoc]
  have two : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have L := (hz.comp (two.atTop_mul_const yp)).mul (tendsto_inv_atTop_zero.comp two)
  norm_num only [zero_mul] at L
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun _ => f y) tendsto_const_nhds
  apply L.congr' (Filter.Eventually.of_forall _)
  intro n; change f (2^n*y)*(2^n)⁻¹=f y; rw [iter]; field_simp

private noncomputable def thetaLevel (w : ℝ) := thetaB (w/Real.pi)

private def theta_level_lead : Tendsto (fun w=>thetaLevel w*Real.exp (-w)) atTop (𝓝 1) := by
  have h := thetaB_lead.comp (tendsto_id.atTop_div_const Real.pi_pos)
  apply h.congr' (Filter.Eventually.of_forall _)
  intro x; unfold thetaLevel
  change thetaB (x/Real.pi)*Real.exp (-Real.pi*(x/Real.pi))=_
  rw [show -Real.pi*(x/Real.pi) = -x by field_simp]

private def theta_level_positive {w : ℝ} (hw : 0<w) : 0<thetaLevel w := by
  have R := lambda_range (div_pos hw Real.pi_pos)
  unfold thetaLevel thetaB levelB
  have := sub_pos.mpr R.2; have := R.1; positivity

private def theta_level_top : Tendsto thetaLevel atTop atTop := by
  have h := theta_level_lead.pos_mul_atTop (by norm_num : (0:ℝ)<1) Real.tendsto_exp_atTop
  apply h.congr' (Filter.Eventually.of_forall _)
  intro x; change thetaLevel x*Real.exp (-x)*Real.exp x=thetaLevel x
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

private def theta_level_log : Tendsto (fun w=>Real.log (thetaLevel w)-w) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp theta_level_lead
  rw [Real.log_one] at h; apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Real.log (thetaLevel x*Real.exp (-x))=_
  rw [Real.log_mul (theta_level_positive hx).ne' (Real.exp_ne_zero _),Real.log_exp]; ring

private def theta_level_two_lead : Tendsto (fun w=>thetaLevel (2*w)/(thetaLevel w)^2) atTop (𝓝 1) := by
  have lt2 : Tendsto (fun x : ℝ=>2*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h := (theta_level_lead.comp lt2).div (theta_level_lead.pow 2) (by norm_num)
  norm_num only [one_pow,div_one] at h; apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change (thetaLevel (2*x)*Real.exp (-(2*x)))/(thetaLevel x*Real.exp (-x))^2=_
  rw [show -(2*x)=(-x)+(-x) by ring,Real.exp_add,mul_pow,← sq]
  field_simp [(theta_level_positive hx).ne',Real.exp_ne_zero] <;> ring

private def level_identified {C W : ℝ→ℝ} {P : ZnExpr} (H : LogCoordinate C W)
    (B : CurveBranch P 2) (K : Correspondence C C B.branch 2)
    (hw : weightCheck 2 18 P.terms=true) (hs : ((curveFace P 2 18).dif true).val (0:ℤ) 1≠0)
    (hth : ∀ w : ℝ, 0<w → P.val (thetaLevel w) (thetaLevel (2*w))=0) :
    (fun w=>W (thetaLevel w))=ᶠ[atTop] id := by
  have matchD := branch_matches B hw hs theta_level_top theta_level_two_lead
    (Filter.mem_of_superset (eventually_gt_atTop (0:ℝ)) fun w h=>hth w h)
  have rel := theta_level_top.eventually (match_coordinate H H K)
  let f := fun x => W (thetaLevel x)-x
  have dup : ∀ᶠ x in atTop, f (2*x)=2*f x := by
    filter_upwards [matchD,rel] with x hx hr
    change W (B.branch (thetaLevel x))=(2:ℝ)*W (thetaLevel x) at hr
    change B.branch (thetaLevel x)=thetaLevel (2*x) at hx
    dsimp only [f]; rw [← hx,hr]; ring
  have ht := (H.asymptotic.comp theta_level_top).add theta_level_log
  have hl : Tendsto f atTop (𝓝 0) := by
    norm_num only [add_zero] at ht
    apply ht.congr' (Filter.Eventually.of_forall _)
    intro x; change (W (thetaLevel x)-Real.log (thetaLevel x))+(Real.log (thetaLevel x)-x)=_; dsimp only [f]; ring
  filter_upwards [doubling_rigidity f dup hl] with x hx using sub_eq_zero.mp hx

private def recognized_cover {C D W V b : ℝ→ℝ} {d : ℕ} (dp : 0<d)
    (H : LogCoordinate C W) (J : LogCoordinate D V) (E : Correspondence C D b d)
    {X : ℝ→ℝ} (xtop : Tendsto X atTop atTop) (xw : (W ∘ X)=ᶠ[atTop] id)
    (ht : (fun w=>V (thetaLevel w))=ᶠ[atTop] id) :
    (fun w=>b (X w))=ᶠ[atTop] fun w=>thetaLevel ((d:ℝ)*w) := by
  obtain ⟨a,ha⟩ := coordinate_injective J
  have m : Tendsto (fun w : ℝ=>(d:ℝ)*w) atTop atTop := tendsto_id.const_mul_atTop (by exact_mod_cast dp)
  filter_upwards [(E.divergent.comp xtop).eventually (eventually_ge_atTop a),(theta_level_top.comp m).eventually (eventually_ge_atTop a),
    xtop.eventually (match_coordinate H J E),xw,m.eventually ht] with w h1 h2 h3 h4 h5
  apply ha h1 h2
  change V (b (X w))=(d:ℝ)*W (X w) at h3
  change W (X w)=w at h4
  exact h3.trans ((congrArg (fun z=>(d:ℝ)*z) h4).trans h5.symm)

private def recognized_self {C W b : ℝ→ℝ} {d : ℕ} (dp : 0<d)
    (H : LogCoordinate C W) (E : Correspondence C C b d) {X : ℝ→ℝ}
    (xtop : Tendsto X atTop atTop) (xw : (W ∘ X)=ᶠ[atTop] id) :
    (fun w=>b (X w))=ᶠ[atTop] fun w=>X ((d:ℝ)*w) := by
  obtain ⟨a,ha⟩ := coordinate_injective H
  have m : Tendsto (fun w : ℝ=>(d:ℝ)*w) atTop atTop := tendsto_id.const_mul_atTop (by exact_mod_cast dp)
  filter_upwards [(E.divergent.comp xtop).eventually (eventually_ge_atTop a),(xtop.comp m).eventually (eventually_ge_atTop a),
    xtop.eventually (match_coordinate H H E),xw,m.eventually xw] with w h1 h2 h3 h4 h5
  apply ha h1 h2
  change W (b (X w))=(d:ℝ)*W (X w) at h3
  change W (X w)=w at h4
  exact h3.trans ((congrArg (fun z=>(d:ℝ)*z) h4).trans h5.symm)

private def curve_correspondence (P : ℕ→ℕ→ZnExpr) (N Q M R : ZnExpr) (C D : ℝ→ℝ) {d : ℕ}
    (B : CurveBranch (P 0 0) d)
    (grad : ∀ i j, i+j≤2 → checkGrad P i j=true)
    (cert : ∀ x y : ℝ, (P 0 0).val x y=0 → (schwarzExpr P N Q M R).val x y=0)
    (H1 : ∀ x y : ℝ, N.val x y/Q.val x y=C x)
    (H2 : ∀ x y : ℝ, M.val x y/R.val x y=D y)
    (qn : ∀ᶠ x in atTop, ∀ y : ℝ, Q.val x y≠0)
    (rn : ∀ᶠ y in atTop, ∀ x : ℝ, R.val x y≠0) :
    Correspondence C D B.branch d := by
  refine ⟨B.analytic,B.positive,B.divergent,B.leading,?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.1 B.root
  filter_upwards [B.analytic,B.positive,B.regular,qn,B.divergent.eventually rn,eventually_gt_atTop a] with x ax px rx qx ry hx
  have hz : (fun z=>(P 0 0).val z (B.branch z))=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [lt_mem_nhds hx] with t ht using ha _ ht.le
  have gc := grad 0 0 (by decide)
  have g0 : znZeroTest ((P 0 0).dif true-P 0 1)=true := by simpa only [checkGrad,Bool.and_eq_true] using (show _ ∧ _ from by simpa only [checkGrad,Bool.and_eq_true] using gc).2
  have e := znZero_sound _ g0 x (B.branch x)
  have vv : (P 0 1).val x (B.branch x)≠0 := by
    change ((P 0 0).dif true).val x (B.branch x) + -((P 0 1).val x (B.branch x))=0 at e
    intro h; apply rx; simpa [h] using e
  have z := curve_schwarz P N Q M R grad ax hz (cert x _ hz.self_of_nhds) vv px.ne' (qx _) (ry _)
  rwa [H1,H2] at z

/- Polynomials of coprime degrees 15 and 23 generate the rational function field. Clear their inverse denominator before continuing the relation between two real analytic branches. -/

open Polynomial

private def rational_degree_divides {K : Type*} [Field K] (p : K[X])
    (A : IntermediateField K (RatFunc K)) (hp : algebraMap K[X] (RatFunc K) p ∈ A) :
    Module.finrank A (RatFunc K) ∣ p.natDegree := by
  let f := algebraMap K[X] (RatFunc K) p
  let L := IntermediateField.adjoin K {f}
  have inc : L ≤ A := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hp)
  letI : Algebra L A := (Subalgebra.inclusion (show L.toSubalgebra ≤ A.toSubalgebra from inc)).toAlgebra
  letI : IsScalarTower L A (RatFunc K) := Subalgebra.inclusion.isScalarTower_right (show L.toSubalgebra ≤ A.toSubalgebra from inc) _
  have deg : Module.finrank L (RatFunc K) = p.natDegree := by
    simpa [L,f,RatFunc.num_algebraMap,RatFunc.denom_algebraMap] using f.finrank_eq_max_natDegree
  exact ⟨Module.finrank L A,by rw [mul_comm,Module.finrank_mul_finrank,deg]⟩

private def trace_inverse (v : Bool → ℝ[X]) (h0 : (v false).natDegree = 15)
    (h1 : (v true).natDegree = 23) : ∃ r s : MvPolynomial Bool ℝ,
    MvPolynomial.aeval v s ≠ 0 ∧ (Polynomial.X:ℝ[X])*MvPolynomial.aeval v s = MvPolynomial.aeval v r := by
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  let f := fun i => ι (v i)
  let A := IntermediateField.adjoin ℝ (Set.range f)
  have ha (i : Bool) : f i ∈ A := IntermediateField.subset_adjoin ℝ _ ⟨i,rfl⟩
  have d0 := rational_degree_divides (v false) A (ha false)
  have d1 := rational_degree_divides (v true) A (ha true)
  rw [h0] at d0; rw [h1] at d1
  have hg := Nat.dvd_gcd d0 d1
  have ho : Module.finrank A (RatFunc ℝ) = 1 := Nat.dvd_one.mp (by simpa using hg)
  have top : A = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp ho
  have mem : ι Polynomial.X ∈ A := top ▸ IntermediateField.mem_top
  obtain ⟨r,s,H⟩ := (IntermediateField.mem_adjoin_range_iff ℝ f _).mp mem
  have comm (t : MvPolynomial Bool ℝ) : ι (MvPolynomial.aeval v t) = MvPolynomial.aeval f t := by
    induction t using MvPolynomial.induction_on with
    | C a => simp [ι,IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => simp [hp,f]
  have hi : Function.Injective ι := IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  have xn : ι Polynomial.X ≠ 0 := (map_ne_zero_iff ι hi).mpr Polynomial.X_ne_zero
  have hn : MvPolynomial.aeval f s ≠ 0 := fun h => xn (by simpa [h] using H)
  refine ⟨r,s,fun hs => hn (by rw [← comm,hs,map_zero]),hi ?_⟩
  rw [map_mul,comm,comm]; exact (eq_div_iff hn).mp H

open Set Polynomial
private def analytic_tail_identity {f g : ℝ→ℝ} {a : ℝ} (hf : AnalyticOnNhd ℝ f (Ioi a))
    (hg : AnalyticOnNhd ℝ g (Ioi a)) (h : f=ᶠ[atTop] g) : EqOn f g (Ioi a) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  let t := max a b+1
  have p : a<t := by dsimp [t]; linarith [le_max_left a b]
  have q : b<t := by dsimp [t]; linarith [le_max_right a b]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi p (by
    filter_upwards [lt_mem_nhds q] with x hx using hb _ hx.le)

private def mvp_analytic (r : MvPolynomial Bool ℝ) {v : Bool→ℝ→ℝ} {x : ℝ}
    (h : ∀ i, AnalyticAt ℝ (v i) x) : AnalyticAt ℝ (fun t=>MvPolynomial.aeval (fun i=>v i t) r) x := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const (𝕜 := ℝ) (x := x) (v := a))
  | add p q A B => simp only [map_add]; exact A.add B
  | mul_X q i H => simp only [map_mul,MvPolynomial.aeval_X]; exact H.mul (h i)

private def simple_poly_analytic (p : ℝ[X]) {f : ℝ→ℝ} {z : ℝ} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun w=>p.eval (f w)) z := by
  induction p using Polynomial.induction_on' with
  | add a b A B => simp only [eval_add]; exact A.add B
  | monomial n a => simp only [eval_monomial]; exact analyticAt_const.mul (h.pow n)

private def mvp_eval_comm (v : Bool→ℝ[X]) (r : MvPolynomial Bool ℝ) (x : ℝ) :
    (MvPolynomial.aeval v r).eval x=MvPolynomial.aeval (fun i=>(v i).eval x) r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q I J => simp [I,J]
  | mul_X p i H => simp [H]

private def poly_nonzero_tail (p : ℝ[X]) (hp : p≠0) : ∀ᶠ x : ℝ in atTop, p.eval x≠0 := by
  obtain ⟨m,hm⟩ := p.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [eventually_gt_atTop m] with x hx
  intro h
  have r : x ∈ p.roots := (mem_roots hp).2 h
  exact hx.not_ge (hm (Multiset.mem_toFinset.mpr r))

private def global_curve_inversion {a k : ℝ} (hk : 0<k) (P : ZnExpr) {nx ny : ℕ}
    (dim : dimCheck P.terms nx ny=true) (v : Bool→ℝ[X]) (deg0 : (v false).natDegree=15) (deg1 : (v true).natDegree=23)
    (X : ℝ→ℝ) (Xa : AnalyticOnNhd ℝ X (Ioi a)) (Xt : Tendsto X atTop atTop)
    (Z : Bool→ℝ→ℝ) (Za : ∀ i, AnalyticOnNhd ℝ (Z i) (Ioi 0))
    (sym : ∀ i w, 0<w → Z i (k/w)=Z i w)
    (localZ : ∀ i, Z i=ᶠ[atTop] fun w=>(v i).eval (X w))
    (localP : ∀ᶠ w in atTop, P.val (X w) (X (11*w))=0)
    {w : ℝ} (wp : 0<w) (wa : a<w) (wb : a<11*k/w) : P.val (X (11*k/w)) (X w)=0 := by
  obtain ⟨r,s,hs,hr⟩ := trace_inverse v deg0 deg1
  let R := fun w=>MvPolynomial.aeval (fun i=>Z i w) r
  let S := fun w=>MvPolynomial.aeval (fun i=>Z i w) s
  have A (p : MvPolynomial Bool ℝ) {y : ℝ} (hy : 0<y) :
      AnalyticAt ℝ (fun t=>MvPolynomial.aeval (fun i=>Z i t) p) y := mvp_analytic p (fun i=>Za i y hy)
  have l (i : Bool) {y : ℝ} (hy : max 0 a<y) : Z i y=(v i).eval (X y) := by
    apply analytic_tail_identity (a := max 0 a) _ _ (localZ i) hy
    · exact fun z hz=>Za i z ((le_max_left (0:ℝ) a).trans_lt (show max 0 a<z from hz))
    · exact fun z hz=>simple_poly_analytic _ (Xa z ((le_max_right (0:ℝ) a).trans_lt (show max 0 a<z from hz)))
  have ev (p : MvPolynomial Bool ℝ) {y : ℝ} (hy : max 0 a<y) :
      MvPolynomial.aeval (fun i=>Z i y) p=(MvPolynomial.aeval v p).eval (X y) := by
    rw [mvp_eval_comm,show (fun i=>Z i y)=(fun i=>(v i).eval (X y)) from funext fun i=>l i hy]
  have qr {y : ℝ} (hy : max 0 a<y) : R y=X y*S y := by
    have h := congrArg (Polynomial.eval (X y)) hr
    simp only [eval_mul,eval_X] at h
    exact (ev r hy).trans (h.symm.trans (congrArg (X y*·) (ev s hy).symm))
  have nz : ∀ᶠ y in atTop, S y≠0 := by
    filter_upwards [eventually_gt_atTop (max 0 a),Xt.eventually (poly_nonzero_tail _ hs)] with y hy he
    exact (ev s hy).trans_ne he
  have up : Tendsto (fun y : ℝ=>11*y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  let U := fun y=>homTerms nx ny (R y) (S y) (R (11*y)) (S (11*y)) P.terms
  have Ua : AnalyticOnNhd ℝ U (Ioi 0) := by
    intro y hy
    have hi : 0<11*y := by have h : 0<y := hy; positivity
    exact hom_analytic _ _ _ (A r hy) (A s hy)
      ((A r hi).comp (f := fun t : ℝ=>11*t) (analyticAt_const.mul analyticAt_id))
      ((A s hi).comp (f := fun t : ℝ=>11*t) (analyticAt_const.mul analyticAt_id))
  have Uz : U=ᶠ[atTop] fun _=>0 := by
    filter_upwards [nz,up.eventually nz,eventually_gt_atTop (max 0 a),up.eventually (eventually_gt_atTop (max 0 a)),localP]
      with y hn hN hy hY hP
    unfold U; rw [hom_values _ _ _ dim _ _ _ _ hn hN,terms_val,qr hy,qr hY,mul_div_cancel_right₀ _ hn,mul_div_cancel_right₀ _ hN,hP,mul_zero]
  have zero := analytic_tail_identity Ua analyticOnNhd_const Uz
  have fr (p : MvPolynomial Bool ℝ) {y : ℝ} (hy : 0<y) :
      MvPolynomial.aeval (fun i=>Z i (k/y)) p=MvPolynomial.aeval (fun i=>Z i y) p := by
    rw [show (fun i=>Z i (k/y))=(fun i=>Z i y) from funext fun i=>sym i y hy]
  let V := fun y=>S (y/11)*S y
  have vAna : AnalyticOnNhd ℝ V (Ioi 0) := fun y hy=>
    ((A s (div_pos hy (by norm_num : (0:ℝ)<11))).comp (f := fun t : ℝ=>t/11) analyticAt_id.div_const).mul (A s hy)
  have vt : ∀ᶠ y in atTop, V y≠0 := by
    have dn : Tendsto (fun y : ℝ=>y/11) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    filter_upwards [nz,dn.eventually nz] with y h h' using mul_ne_zero h' h
  have nn : ∀ᶠ y in 𝓝[≠] w, V y≠0 := by
    apply (vAna w wp).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro loc
    have all := vAna.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioi wp loc
    obtain ⟨z,hz,hp⟩ := (vt.and (eventually_gt_atTop (0:ℝ))).exists
    exact hz (all hp)
  let J := fun y=>11*k/y
  have ca : ContinuousAt J w := continuousAt_const.div continuousAt_id wp.ne'
  have cj : 0<J w := div_pos (mul_pos (by norm_num) hk) wp
  have rel : ∀ᶠ y in 𝓝 w, 0<y ∧ max 0 a<y ∧ max 0 a<J y := by
    exact ((lt_mem_nhds wp).and ((lt_mem_nhds (max_lt wp wa)).and (ca.tendsto.eventually (lt_mem_nhds (max_lt cj wb)))))
  have punct : ∀ᶠ y in 𝓝[≠] w, P.val (X (J y)) (X y)=0 := by
    filter_upwards [nn,rel.filter_mono nhdsWithin_le_nhds] with y hn h
    have y0 := h.1; have d0 : 0<y/11 := by positivity
    have e := zero (x := y/11) d0
    dsimp only [U] at e; rw [show 11*(y/11)=y by ring] at e
    have he : k/(y/11)=J y := by dsimp [J]; ring
    have Rj : R (J y)=R (y/11) := he ▸ fr r d0
    have Sj : S (J y)=S (y/11) := he ▸ fr s d0
    have n1 : S (y/11)≠0 := left_ne_zero_of_mul hn
    have n2 : S y≠0 := right_ne_zero_of_mul hn
    rw [← Rj,← Sj,hom_values _ _ _ dim _ _ _ _ (Sj.trans_ne n1) n2,terms_val,qr h.2.2,qr h.2.1,
      mul_div_cancel_right₀ _ (Sj.trans_ne n1),mul_div_cancel_right₀ _ n2] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ (Sj.trans_ne n1)) (pow_ne_zero _ n2))
  have ct := (P.analyticAt ((Xa (J w) wb).comp (f := J) (analyticAt_const.div analyticAt_id wp.ne')) (Xa w wa)).continuousAt
  change (fun y=>P.val (X (J y)) (X y))=ᶠ[𝓝[≠] w] fun _=>0 at punct
  exact tendsto_nhds_unique (ct.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' punct.symm)

private inductive Tri where
  | lit (n : ℤ) | t | x | y
  | neg (e : Tri) | add (a b : Tri) | mul (a b : Tri) | pwr (a : Tri) (k : ℕ)
private instance (n : ℕ) : OfNat Tri n := ⟨.lit n⟩
private instance : Add Tri := ⟨.add⟩
private instance : Mul Tri := ⟨.mul⟩
private instance : Neg Tri := ⟨.neg⟩
private instance : Sub Tri := ⟨fun a b => .add a (.neg b)⟩
private instance : HPow Tri ℕ Tri := ⟨.pwr⟩

private def Tri.value {R : Type*} [CommRing R] (t x y : R) : Tri → R
  | .lit n => n | .t => t | .x => x | .y => y
  | .neg a => -a.value t x y
  | .add a b => a.value t x y + b.value t x y
  | .mul a b => a.value t x y * b.value t x y
  | .pwr a k => a.value t x y ^ k

private def Tri.slice (i : ℤ) : Tri → ZnExpr
  | .lit n => .num n | .t => .x | .x => .y | .y => .num i
  | .neg a => -(a.slice i)
  | .add a b => a.slice i + b.slice i
  | .mul a b => a.slice i * b.slice i
  | .pwr a k => .pwr (a.slice i) k

private def Tri.degreeY : Tri → ℕ
  | .lit _ | .t | .x => 0 | .y => 1
  | .neg a => a.degreeY
  | .add a b => max a.degreeY b.degreeY
  | .mul a b => a.degreeY+b.degreeY
  | .pwr a k => k*a.degreeY

private def Tri.coordinateDeriv (k : Fin 3) : Tri → Tri
  | .lit _ => 0 | .t => if k=0 then 1 else 0 | .x => if k=1 then 1 else 0 | .y => if k=2 then 1 else 0
  | .neg a => -(a.coordinateDeriv k)
  | .add a b => a.coordinateDeriv k + b.coordinateDeriv k
  | .mul a b => a.coordinateDeriv k*b + a*b.coordinateDeriv k
  | .pwr a n => (.lit n) * a^(n-1) * a.coordinateDeriv k

private def Tri.value_map {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (t x y : R) (e : Tri) : h (e.value t x y) = e.value (h t) (h x) (h y) := by
  induction e <;> simp_all [Tri.value]

private def Tri.slice_eval {R : Type*} [CommRing R] (t x : R) (i : ℤ) (e : Tri) :
    (e.slice i).val t x = e.value t x (i:R) := by induction e <;> simp_all [Tri.slice,Tri.value,ZnExpr.val]

private def Tri.degree_bound {R : Type*} [CommRing R] [Nontrivial R] (t x : R) (e : Tri) :
    (e.value (Polynomial.C t) (Polynomial.C x) (Polynomial.X:R[X])).natDegree ≤ e.degreeY := by
  induction e with
  | t | x | y | lit => simp [Tri.value,Tri.degreeY]
  | neg _ ih => simpa [Tri.value,Tri.degreeY] using ih
  | add a b i j => exact natDegree_add_le_of_degree_le (i.trans (le_max_left _ _)) (j.trans (le_max_right _ _))
  | mul a b i j => exact natDegree_mul_le.trans (Nat.add_le_add i j)
  | pwr a n i => exact natDegree_pow_le.trans (Nat.mul_le_mul_left n i)

private def triSliceTest (e : Tri) (a b : ℤ) (i : ℕ) : Bool :=
  let f := e.slice i
  (f.mass 1 1 < a) && (f.mass a 1 < b) && (f.val a b == 0)

private def tri_decode (e : Tri) (N : ℕ) (a b : ℤ) (ha : 0 ≤ a) (hd : e.degreeY ≤ N)
    (checks : ∀ i : Fin (N+1), triSliceTest e a b i = true) (t x y : ℝ) : e.value t x y = 0 := by
  let p : ℝ[X] := e.value (Polynomial.C t) (Polynomial.C x) X
  have eval (z : ℝ) : p.eval z = e.value t x z := by simpa [p] using e.value_map (evalRingHom z) (Polynomial.C t) (Polynomial.C x) X
  have hroot (i : Fin (N+1)) : p.eval (i:ℝ) = 0 := by
    let f := e.slice (i:ℤ)
    have h : (f.mass 1 1 < a ∧ f.mass a 1 < b) ∧ f.val a b = 0 := by simpa only [triSliceTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using checks i
    have z := decode_ident f a b ha h.1.1 h.1.2 h.2 t x
    rw [eval]; simpa [f,Tri.slice_eval] using z
  have z : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun i : Fin (N+1) => (i.val:ℝ))
    (by intro i j h; change (i.val:ℝ) = (j.val:ℝ) at h; exact Fin.ext (by exact_mod_cast h)) hroot
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le ((e.degree_bound t x).trans hd))
  rw [← eval,z,eval_zero]

private def Tri.along (e : Tri) {a b c : ℝ → ℝ} {z u v w : ℝ}
    (ha : HasDerivAt a u z) (hb : HasDerivAt b v z) (hc : HasDerivAt c w z) :
    HasDerivAt (fun s => e.value (a s) (b s) (c s))
      ((e.coordinateDeriv 0).value (a z) (b z) (c z)*u+(e.coordinateDeriv 1).value (a z) (b z) (c z)*v+
        (e.coordinateDeriv 2).value (a z) (b z) (c z)*w) z := by
  let val := fun f : Tri => f.value (a z) (b z) (c z)
  induction e with
  | lit n => simpa [Tri.value,Tri.coordinateDeriv] using (hasDerivAt_const z (n:ℝ))
  | t => simpa [Tri.value,Tri.coordinateDeriv] using ha
  | x => simpa [Tri.value,Tri.coordinateDeriv] using hb
  | y => simpa [Tri.value,Tri.coordinateDeriv] using hc
  | neg f df => apply df.neg.congr_deriv; change _ = -_ * _ + -_ * _ + -_ * _; ring
  | add f g df dg => apply (df.add dg).congr_deriv; change _ = (_+_) * _ + (_+_) * _ + (_+_) * _; ring
  | mul f g df dg => apply (df.mul dg).congr_deriv; change _ = (_*_+_*_)*_+(_*_+_*_)*_+(_*_+_*_)*_; ring
  | pwr f n df => apply (df.pow n).congr_deriv; change _ = (n:ℝ)*_^_ * _ * _ + (n:ℝ)*_^_ * _ * _ + (n:ℝ)*_^_ * _ * _; ring

/- Arcsine means realize the generalized trinomial moments. Integration by parts removes the two total derivatives in the period equations. -/

open MeasureTheory Set

private noncomputable def arcPoint (t : ℝ) : ℝ := (1+Real.cos t)/2
private def arc_mem (x : ℝ) : arcPoint x ∈ Icc (0:ℝ) 1 := by
  unfold arcPoint; constructor <;> linarith [Real.cos_le_one x,Real.neg_one_le_cos x]
private def arc_deriv (x : ℝ) : HasDerivAt arcPoint (-Real.sin x/2) x := by
  unfold arcPoint; exact ((Real.hasDerivAt_cos x).const_add 1).div_const 2
private def arc_cont : Continuous arcPoint := continuous_iff_continuousAt.mpr fun x => (arc_deriv x).continuousAt

private noncomputable def arcMean (f : ℝ → ℝ) : ℝ := (∫ u in 0..Real.pi, f (arcPoint u))/Real.pi

private def arc_mean_one : arcMean (fun _ => 1) = 1 := by simp [arcMean,Real.pi_ne_zero]

private def arc_integrable {f : ℝ → ℝ} (H : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun u => f (arcPoint u)) volume 0 Real.pi := by
  have h : Continuous (fun u => f (arcPoint u)) := by
    rw [← continuousOn_univ]
    exact H.comp arc_cont.continuousOn (fun x _ => arc_mem x)
  exact h.intervalIntegrable ..

private def arc_by_parts {f g : ℝ → ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc 0 1)) :
    arcMean (fun x => (1-2*x)*f x+2*x*(1-x)*g x) = 0 := by
  let P := fun u => -(Real.sin u * f (arcPoint u))
  let D := fun u => (1-2*arcPoint u)*f (arcPoint u) + 2*arcPoint u*(1-arcPoint u)*g (arcPoint u)
  have hd (u : ℝ) : HasDerivAt P (D u) u := by
    apply ((Real.hasDerivAt_sin u).mul ((hf _ (arc_mem u)).comp u (arc_deriv u))).neg.congr_deriv
    dsimp [D,arcPoint]; linear_combination (g ((1+Real.cos u)/2)/2)*(Real.sin_sq_add_cos_sq u)
  have cf : ContinuousOn f (Icc (0:ℝ) 1) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have contD : ContinuousOn (fun x : ℝ => (1-2*x)*f x+2*x*(1-x)*g x) (Icc 0 1) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (arc_integrable contD)
  unfold arcMean; change (∫ u in 0..Real.pi,D u)/Real.pi = 0
  rw [he]; simp [P]

private def arc_congr {f g : ℝ → ℝ} (h : Set.EqOn f g (Icc 0 1)) : arcMean f = arcMean g := by
  unfold arcMean; congr 1; apply intervalIntegral.integral_congr; exact fun x _ => h (arc_mem x)

private def arc_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    arcMean (fun x => f x+g x) = arcMean f + arcMean g := by
  unfold arcMean; rw [intervalIntegral.integral_add (arc_integrable hf) (arc_integrable hg)]; ring

private def arc_smul (a : ℝ) (f : ℝ → ℝ) : arcMean (fun x => a * f x) = a * arcMean f := by
  unfold arcMean; rw [intervalIntegral.integral_const_mul]; ring

private noncomputable def arcM (n : ℕ) := arcMean fun x => (12+4*x)^n

private def arcM_rec (n : ℕ) : ((n:ℝ)+2)*arcM (n+2) =
    (2*(n:ℝ)+3)*14*arcM (n+1) - ((n:ℝ)+1)*192*arcM n := by
  let p : ℝ → ℝ := fun x => 12+4*x
  have d (x : ℝ) : HasDerivAt p 4 x := by simpa [p] using ((hasDerivAt_id x).const_mul 4).const_add 12
  have dg (x : ℝ) : HasDerivAt (fun u => p u^(n+1)) (((n:ℝ)+1) * p x^n * 4) x := by
    have H := (d x).pow (n+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at H; exact H
  have hg : ContinuousOn (fun x => ((n:ℝ)+1)*p x^n*4) (Icc 0 1) := by dsimp [p]; fun_prop
  have h := arc_by_parts (fun x _ => dg x) hg
  have eqn : arcMean (fun x => (1-2*x)*p x^(n+1)+2*x*(1-x)*(((n:ℝ)+1)*p x^n*4)) =
      arcMean (fun x => (-(n:ℝ)-2)/2*p x^(n+2) + ((2*(n:ℝ)+3)*14/2)*p x^(n+1) + (-((n:ℝ)+1)*192/2)*p x^n) := by
    apply arc_congr; intro x _; dsimp [p]; rw [show n+2=(n+1)+1 by omega,pow_succ,pow_succ]; ring
  rw [eqn] at h
  rw [arc_add,arc_add,arc_smul,arc_smul,arc_smul] at h <;> try (dsimp [p]; fun_prop)
  change _*arcMean (fun x => p x^(n+2)) = _*arcMean (fun x => p x^(n+1)) - _ * arcMean (fun x => p x^n)
  linarith only [h]

open MeasureTheory Set Metric

private def compact_integral_deriv {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] [T2Space K]
    (μ : Measure K) [IsFiniteMeasure μ] {S : Set 𝕜} (ho : IsOpen S) {z : 𝕜} (hz : z ∈ S)
    {f d : 𝕜 → K → 𝕜} (hc : ContinuousOn (Function.uncurry f) (S ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry d) (S ×ˢ univ))
    (hp : ∀ x ∈ S, ∀ u, HasDerivAt (fun q => f q u) (d x u) x) :
    HasDerivAt (fun x => ∫ u, f x u ∂μ) (∫ u, d z u ∂μ) z := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hz)
  have hK := (isCompact_closedBall z r).prod (isCompact_univ (X := K))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hd.mono (Set.prod_mono hs (by rfl)))
  have fiber {F : 𝕜 → K → 𝕜} (hF : ContinuousOn F.uncurry (S ×ˢ univ)) {w : 𝕜} (hw : w ∈ S) : Continuous (F w) := by
    rw [← continuousOn_univ]
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hw,Set.mem_univ _⟩)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z hr) _ _ _ _ (integrable_const _) _).2
  · filter_upwards [ho.mem_nhds hz] with w hw; exact (fiber hc hw).aestronglyMeasurable
  · exact (fiber hc hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (fiber hd hz).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u w hw => hC (w,u) ⟨hw,Set.mem_univ _⟩
  · exact Filter.Eventually.of_forall fun u w hw => hp w (hs hw) u

private noncomputable def arcLift (t : ℝ) : unitInterval := ⟨arcPoint t,arc_mem t⟩
private def arc_lift_cont : Continuous arcLift := arc_cont.subtype_mk _
private noncomputable def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
private instance angleFinite : IsFiniteMeasure angleMeasure := by dsimp [angleMeasure]; infer_instance
private noncomputable def arcMeasure : Measure unitInterval := Measure.map arcLift angleMeasure
private instance arcFinite : IsFiniteMeasure arcMeasure := by dsimp [arcMeasure]; infer_instance

private def integral_arc_eq (f : unitInterval → ℝ) (hf : Continuous f) :
    (∫ u, f u ∂arcMeasure) = ∫ u in 0..Real.pi, f (arcLift u) := by
  rw [arcMeasure,integral_map arc_lift_cont.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le Real.pi_pos.le]; rfl

private def mean_measure (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    arcMean f = (∫ u : unitInterval, f u ∂arcMeasure) / Real.pi := by
  rw [integral_arc_eq]; rfl
  exact continuousOn_iff_continuous_restrict.mp hf

private def analytic_mean_power {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K] [CompactSpace K] [T2Space K]
    (μ : Measure K) [IsFiniteMeasure μ] {S : Set ℂ} (ho : IsOpen S) {z : ℂ} (hz : z ∈ S)
    {f d : ℂ → K → ℂ} (hc : ContinuousOn f.uncurry (S ×ˢ univ))
    (hd : ContinuousOn d.uncurry (S ×ˢ univ)) (hm : ∀ w ∈ S, ∀ k, f w k ∈ Complex.slitPlane)
    (hp : ∀ w ∈ S, ∀ k, HasDerivAt (fun s => f s k) (d w k) w) (r : ℂ) :
    AnalyticAt ℂ (fun w => ∫ k, (f w k)^r ∂μ) z := by
  have cont (u : ℂ) : ContinuousOn (fun p : ℂ × K => f p.1 p.2 ^ u) (S ×ˢ univ) :=
    fun p h => (continuousAt_cpow_const (b := u) (hm p.1 h.1 p.2)).comp_continuousWithinAt (f := f.uncurry) (hc p h)
  apply DifferentiableOn.analyticAt _ (ho.mem_nhds hz)
  intro w hw
  exact (compact_integral_deriv μ (f := fun s k => f s k ^ r)
    (d := fun s k => r * (f s k)^(r-1) * d s k) ho hw (cont r)
    ((continuousOn_const.mul (cont (r-1))).mul hd) fun s hs k => (hp s hs k).cpow_const (hm s hs k)).differentiableAt.differentiableWithinAt

private noncomputable def cup (z x : ℂ) : ℂ := z+4*z^2*x/(1-3*z)
private noncomputable def cupD (z x y : ℂ) : ℂ := (1+cup z x)^2 - 16*z*cup z x*y

private def cup_bound {z x : ℂ} (hz : ‖z‖ < 1/8) (hx : ‖x‖ ≤ 1) : ‖cup z x‖ ≤ 9/40 := by
  have e : 5/8 ≤ ‖(1:ℂ)-3*z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (3*z); rw [norm_one,norm_mul] at h; norm_num at h; linarith
  calc
    _ ≤ ‖z‖ + ‖(4:ℂ)*z^2*x/(1-3*z)‖ := norm_add_le _ _
    _ ≤ (1/8:ℝ) + 4*(1/8)^2*1/(5/8) := by
      simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
      apply add_le_add hz.le
      apply div_le_div₀ (by positivity) _ (by norm_num) e
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le 2) (by norm_num)) hx (norm_nonneg _) (by positivity)
    _ = _ := by norm_num

private def cup_slit {z x y : ℂ} (hz : ‖z‖ < 1/8) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    cupD z x y ∈ Complex.slitPlane := by
  let u := cup z x
  have hu : ‖u‖ ≤ 9/40 := cup_bound hz hx
  rw [show cupD z x y = 1 + (2*u+u^2-16*z*u*y) by unfold cupD; dsimp [u]; ring]
  apply Complex.mem_slitPlane_of_norm_lt_one
  calc
    _ ≤ (‖(2:ℂ)*u‖+‖u^2‖) + ‖(16:ℂ)*z*u*y‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2*(9/40:ℝ)+(9/40)^2+16*(1/8)*(9/40)*1 := by
      simp only [norm_mul,norm_pow,Complex.norm_ofNat]; gcongr
    _ < _ := by norm_num

private noncomputable def arcPair : Measure (unitInterval × unitInterval) := arcMeasure.prod arcMeasure
private instance : IsFiniteMeasure arcPair := by dsimp [arcPair]; infer_instance
private noncomputable def cdensity (z : ℂ) (p : unitInterval × unitInterval) :=
  cupD z (p.1:ℝ) (p.2:ℝ)
private noncomputable def cPeriod (z : ℂ) := (∫ p, (cdensity z p)^(-(1/2):ℂ) ∂arcPair) / (Real.pi:ℂ)^2

private def cperiod_analytic {z : ℂ} (hz : ‖z‖ < 1/8) : AnalyticAt ℂ cPeriod z := by
  let S := Metric.ball (0:ℂ) (1/8)
  have nz {w : ℂ} (h : w ∈ S) : 1-3*w ≠ 0 := by
    have hw : ‖w‖ < 1/8 := by simpa [S] using h
    intro h0; have he : (1:ℂ)=3*w := sub_eq_zero.mp h0
    have e := congrArg norm he; rw [norm_one,norm_mul] at e; norm_num at e; linarith
  let du := fun (w x : ℂ) => 1+((8*w*x)*(1-3*w)+12*w^2*x)/(1-3*w)^2
  let d := fun (w : ℂ) (p : unitInterval × unitInterval) =>
    let x : ℂ := (p.1:ℝ)
    let y : ℂ := (p.2:ℝ)
    2*(1+cup w x)*du w x-16*(cup w x + w*du w x)*y
  have slope (w : ℂ) (hw : w ∈ S) (x : ℂ) : HasDerivAt (fun t => cup t x) (du w x) w := by
    let D := hasDerivAt_id w
    apply (D.add ((((D.pow 2).const_mul 4).mul_const x).div ((D.const_mul 3).const_sub 1) (nz hw))).congr_deriv
    dsimp [du]; ring
  have dp (w : ℂ) (hw : w ∈ S) (p : unitInterval × unitInterval) : HasDerivAt (fun s => cdensity s p) (d w p) w := by
    have A := slope w hw (p.1:ℝ); let D := hasDerivAt_id w
    apply (((A.const_add 1).pow 2).sub (((D.const_mul 16).mul A).mul_const ((p.2:ℝ):ℂ))).congr_deriv
    dsimp [d]; ring
  let Dst := S ×ˢ (univ : Set (unitInterval × unitInterval))
  let w : ℂ × (unitInterval × unitInterval) → ℂ := Prod.fst
  let x : ℂ × (unitInterval × unitInterval) → ℂ := fun p => (p.2.1:ℝ)
  let y : ℂ × (unitInterval × unitInterval) → ℂ := fun p => (p.2.2:ℝ)
  have cw : ContinuousOn w Dst := continuous_fst.continuousOn
  have cx : ContinuousOn x Dst := (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).continuousOn
  have cy : ContinuousOn y Dst := (Complex.continuous_ofReal.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).continuousOn
  have den := (continuousOn_const.sub (continuousOn_const.mul cw) : ContinuousOn (fun p => 1-3*w p) Dst)
  have nn (p) (h : p ∈ Dst) : 1-3*w p ≠ 0 := nz h.1
  have cu : ContinuousOn (fun p => cup (w p) (x p)) Dst :=
    cw.add (((continuousOn_const.mul (cw.pow 2)).mul cx).div den nn)
  have cdu : ContinuousOn (fun p => du (w p) (x p)) Dst :=
    continuousOn_const.add (((((continuousOn_const.mul cw).mul cx).mul den).add
      ((continuousOn_const.mul (cw.pow 2)).mul cx)).div (den.pow 2) fun p h => pow_ne_zero _ (nn p h))
  have C0 : ContinuousOn cdensity.uncurry (S ×ˢ univ) := by
    exact ((continuousOn_const.add cu).pow 2).sub (((continuousOn_const.mul cw).mul cu).mul cy)
  have C1 : ContinuousOn d.uncurry (S ×ˢ univ) := by
    exact ((continuousOn_const.mul (continuousOn_const.add cu)).mul cdu).sub ((continuousOn_const.mul (cu.add (cw.mul cdu))).mul cy)
  have H := analytic_mean_power arcPair Metric.isOpen_ball (show z ∈ S by simpa [S] using hz) C0 C1
    (fun w hw p => cup_slit (by simpa [S] using hw) (by simpa [abs_of_nonneg p.1.2.1] using p.1.2.2) (by simpa [abs_of_nonneg p.2.2.1] using p.2.2.2)) dp (-(1/2):ℂ)
  exact H.div_const

/- Integer expressions for the density, the Picard-Fuchs equation and the equation for the transverse derivative. Interpolation in the last variable certifies each identity. -/

private def aa : Tri := (1 + ((-3) * Tri.t))
private def uu : Tri := (Tri.t * (1 + ((-3) * Tri.t) + (4 * Tri.t * Tri.x)))
private def dd : Tri := (aa+uu)^2-16*Tri.t*uu*aa*Tri.y
private def dl : Tri := 2*(aa+uu)*uu-16*Tri.t*uu*aa*Tri.y
private def nextNum (k : ℕ) (e : Tri) : Tri := 2*dd*e.coordinateDeriv 0 - (.lit (2*k+1 : ℕ))*e*dd.coordinateDeriv 0
private def areaOne (k : Fin 3) (s e : Tri) : Tri :=
  (1-2*s)*dd*e+2*s*(1-s)*dd*e.coordinateDeriv k-5*s*(1-s)*e*dd.coordinateDeriv k
private def area (a b : Tri) : Tri := areaOne 1 .x a + areaOne 2 .y b
private def op0 : Tri := (1 + ((-999) * (Tri.t ^ 4)) + ((-36) * (Tri.t ^ 3)) + ((-24) * Tri.t) + (102 * (Tri.t ^ 2)) + (1620 * (Tri.t ^ 5)))
private def op1 : Tri := (((-1) + (3 * Tri.t)) * ((-1) + ((-606) * (Tri.t ^ 3)) + ((-207) * (Tri.t ^ 4)) + ((-2) * Tri.t) + (168 * (Tri.t ^ 2)) + (2160 * (Tri.t ^ 5))))
private def op2 : Tri := (3 * Tri.t * (((-1) + (3 * Tri.t)) ^ 3) * ((-1) + ((-3) * Tri.t) + (38 * (Tri.t ^ 2)) + (50 * (Tri.t ^ 3))))
private def op3 : Tri := ((Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + Tri.t) * (1 + (5 * Tri.t)) * ((-1) + (4 * Tri.t)))
private def z0 : Tri := ((-15) * ((-1) + Tri.t) * ((-1) + (3 * Tri.t)) * ((-1) + (2 * Tri.t) + (7 * (Tri.t ^ 2))))
private def z1 : Tri := (Tri.t * (9 + ((-55) * Tri.t) + (61 * (Tri.t ^ 2)) + (81 * (Tri.t ^ 3))))
private def z2 : Tri := (2 * Tri.t * ((-1) + (3 * Tri.t)) * ((-1) + (4 * Tri.t)) * ((-3) + (4 * Tri.t) + (11 * (Tri.t ^ 2))))
private def thirdA : Tri :=
  ((-8) * Tri.t * ((1 + Tri.t) ^ 2) * (((-1) + (3 * Tri.t)) ^ 4) * ((-2) + ((-180) * (Tri.t ^ 3)) + (4 * Tri.t) + (53 * (Tri.t ^ 2)) + (129 * (Tri.t ^ 4)))) * Tri.x^0 * Tri.y^0 +
  ((-8) * (Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 5) * ((-51) + ((-516) * (Tri.t ^ 3)) + ((-429) * (Tri.t ^ 4)) + (155 * Tri.t) + (360 * (Tri.t ^ 2)) + (1233 * (Tri.t ^ 5)))) * Tri.x^0 * Tri.y^1 +
  (64 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 4) * ((-45) + ((-630) * (Tri.t ^ 2)) + ((-102) * (Tri.t ^ 3)) + (310 * Tri.t) + (1323 * (Tri.t ^ 4)))) * Tri.x^0 * Tri.y^2 +
  ((-16) * (Tri.t ^ 3) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + Tri.t) * ((-1) + Tri.t) * ((-4) + ((-435) * (Tri.t ^ 3)) + ((-5) * Tri.t) + (81 * (Tri.t ^ 4)) + (195 * (Tri.t ^ 2)))) * Tri.x^1 * Tri.y^0 +
  (64 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 3) * ((-17) + ((-1875) * (Tri.t ^ 4)) + (29 * Tri.t) + (76 * (Tri.t ^ 2)) + (288 * (Tri.t ^ 3)) + (3051 * (Tri.t ^ 5)))) * Tri.x^1 * Tri.y^1 +
  ((-256) * (Tri.t ^ 5) * (((-1) + (3 * Tri.t)) ^ 3) * ((-51) + ((-498) * (Tri.t ^ 2)) + ((-498) * (Tri.t ^ 3)) + (322 * Tri.t) + (1485 * (Tri.t ^ 4)))) * Tri.x^1 * Tri.y^2 +
  (128 * (Tri.t ^ 5) * (((-1) + (3 * Tri.t)) ^ 2) * ((-2) + ((-129) * (Tri.t ^ 4)) + ((-41) * (Tri.t ^ 2)) + (13 * Tri.t) + (81 * (Tri.t ^ 5)) + (90 * (Tri.t ^ 3)))) * Tri.x^2 * Tri.y^0 +
  ((-128) * (Tri.t ^ 6) * (((-1) + (3 * Tri.t)) ^ 2) * ((-53) + ((-1230) * (Tri.t ^ 3)) + ((-366) * (Tri.t ^ 2)) + (326 * Tri.t) + (2403 * (Tri.t ^ 4)))) * Tri.x^2 * Tri.y^1 +
  (6144 * (Tri.t ^ 8) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + (9 * Tri.t))) * Tri.x^2 * Tri.y^2 +
  ((-256) * (Tri.t ^ 7) * (((-1) + (3 * Tri.t)) ^ 3) * ((-4) + ((-3) * Tri.t) + (9 * (Tri.t ^ 2)))) * Tri.x^3 * Tri.y^0
private def thirdB : Tri :=
  (4 * Tri.t * ((1 + Tri.t) ^ 2) * (((-1) + (3 * Tri.t)) ^ 4) * ((-8) + ((-1218) * (Tri.t ^ 4)) + ((-278) * (Tri.t ^ 2)) + (67 * Tri.t) + (774 * (Tri.t ^ 3)) + (783 * (Tri.t ^ 5)))) * Tri.x^0 * Tri.y^0 +
  ((-64) * (Tri.t ^ 3) * (((-1) + (3 * Tri.t)) ^ 4) * (4 + ((-846) * (Tri.t ^ 3)) + ((-89) * Tri.t) + (78 * (Tri.t ^ 4)) + (478 * (Tri.t ^ 2)) + (783 * (Tri.t ^ 5)))) * Tri.x^0 * Tri.y^1 +
  ((-8) * (Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + Tri.t) * ((-3) + ((-3720) * (Tri.t ^ 5)) + ((-677) * (Tri.t ^ 2)) + (124 * Tri.t) + (879 * (Tri.t ^ 4)) + (988 * (Tri.t ^ 3)) + (2889 * (Tri.t ^ 6)))) * Tri.x^1 * Tri.y^0 +
  (128 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 3) * (65 + ((-1545) * (Tri.t ^ 4)) + ((-948) * (Tri.t ^ 3)) + ((-505) * Tri.t) + (1328 * (Tri.t ^ 2)) + (2133 * (Tri.t ^ 5)))) * Tri.x^1 * Tri.y^1 +
  (32 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 2) * ((-3) + ((-1284) * (Tri.t ^ 5)) + ((-811) * (Tri.t ^ 2)) + ((-669) * (Tri.t ^ 4)) + (140 * Tri.t) + (1323 * (Tri.t ^ 6)) + (1544 * (Tri.t ^ 3)))) * Tri.x^2 * Tri.y^0 +
  ((-768) * (Tri.t ^ 5) * (((-1) + (3 * Tri.t)) ^ 3) * ((-1) + ((-98) * (Tri.t ^ 3)) + ((-14) * (Tri.t ^ 2)) + (10 * Tri.t) + (207 * (Tri.t ^ 4)))) * Tri.x^2 * Tri.y^1 +
  (6144 * (Tri.t ^ 8) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + (9 * Tri.t))) * Tri.x^3 * Tri.y^1
set_option maxHeartbeats 1800000 in
private def res2A : Tri :=
  ((-4) * ((1 + Tri.t) ^ 2) * (((-1) + (3 * Tri.t)) ^ 4) * (3 + ((-24274) * (Tri.t ^ 6)) + ((-17025) * (Tri.t ^ 9)) + ((-4908) * (Tri.t ^ 4)) + ((-39) * Tri.t) + (90 * (Tri.t ^ 2)) + (690 * (Tri.t ^ 3)) + (3993 * (Tri.t ^ 8)) + (4968 * (Tri.t ^ 10)) + (14424 * (Tri.t ^ 5)) + (20030 * (Tri.t ^ 7)))) * Tri.x^0 * Tri.y^0 +
  (16 * Tri.t * (((-1) + (3 * Tri.t)) ^ 5) * (18 + ((-36204) * (Tri.t ^ 8)) + ((-33416) * (Tri.t ^ 7)) + ((-18942) * (Tri.t ^ 4)) + ((-16260) * (Tri.t ^ 6)) + ((-195) * Tri.t) + (563 * (Tri.t ^ 2)) + (2208 * (Tri.t ^ 3)) + (38733 * (Tri.t ^ 9)) + (42526 * (Tri.t ^ 5)) + (135657 * (Tri.t ^ 10)))) * Tri.x^0 * Tri.y^1 +
  (128 * (Tri.t ^ 3) * (((-1) + (3 * Tri.t)) ^ 4) * ((-18) + ((-61584) * (Tri.t ^ 7)) + ((-36198) * (Tri.t ^ 4)) + ((-2936) * (Tri.t ^ 2)) + (333 * Tri.t) + (14064 * (Tri.t ^ 8)) + (14128 * (Tri.t ^ 3)) + (15184 * (Tri.t ^ 6)) + (23571 * (Tri.t ^ 9)) + (39088 * (Tri.t ^ 5)))) * Tri.x^0 * Tri.y^2 +
  (16 * (Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + Tri.t) * ((-3) + ((-41223) * (Tri.t ^ 9)) + ((-40506) * (Tri.t ^ 6)) + ((-12549) * (Tri.t ^ 8)) + ((-12520) * (Tri.t ^ 4)) + ((-572) * (Tri.t ^ 2)) + (47 * Tri.t) + (3698 * (Tri.t ^ 3)) + (25624 * (Tri.t ^ 5)) + (26406 * (Tri.t ^ 10)) + (48526 * (Tri.t ^ 7)))) * Tri.x^1 * Tri.y^0 +
  ((-128) * (Tri.t ^ 3) * (((-1) + (3 * Tri.t)) ^ 3) * ((-30) + ((-141819) * (Tri.t ^ 9)) + ((-66048) * (Tri.t ^ 8)) + ((-56164) * (Tri.t ^ 7)) + ((-28538) * (Tri.t ^ 4)) + ((-3511) * (Tri.t ^ 2)) + (489 * Tri.t) + (5882 * (Tri.t ^ 5)) + (14076 * (Tri.t ^ 3)) + (73420 * (Tri.t ^ 6)) + (360963 * (Tri.t ^ 10)))) * Tri.x^1 * Tri.y^1 +
  (1024 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 3) * (18 + ((-22583) * (Tri.t ^ 6)) + ((-10020) * (Tri.t ^ 8)) + ((-8552) * (Tri.t ^ 5)) + ((-8315) * (Tri.t ^ 3)) + ((-291) * Tri.t) + (2119 * (Tri.t ^ 2)) + (5103 * (Tri.t ^ 9)) + (16506 * (Tri.t ^ 4)) + (33183 * (Tri.t ^ 7)))) * Tri.x^1 * Tri.y^2 +
  ((-64) * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 2) * ((-1) + Tri.t) * (15 + ((-30540) * (Tri.t ^ 7)) + ((-4108) * (Tri.t ^ 3)) + ((-1768) * (Tri.t ^ 5)) + ((-196) * Tri.t) + (1218 * (Tri.t ^ 2)) + (6208 * (Tri.t ^ 4)) + (6422 * (Tri.t ^ 6)) + (6537 * (Tri.t ^ 8)) + (37908 * (Tri.t ^ 9)))) * Tri.x^2 * Tri.y^0 +
  (256 * (Tri.t ^ 5) * (((-1) + (3 * Tri.t)) ^ 2) * ((-18) + ((-264180) * (Tri.t ^ 8)) + ((-74048) * (Tri.t ^ 6)) + ((-65962) * (Tri.t ^ 4)) + ((-3648) * (Tri.t ^ 2)) + (377 * Tri.t) + (20392 * (Tri.t ^ 3)) + (56352 * (Tri.t ^ 7)) + (111012 * (Tri.t ^ 5)) + (314955 * (Tri.t ^ 9)))) * Tri.x^2 * Tri.y^1 +
  ((-6144) * (Tri.t ^ 6) * (((-1) + (3 * Tri.t)) ^ 3) * ((-3) + ((-1309) * (Tri.t ^ 4)) + ((-1085) * (Tri.t ^ 6)) + ((-339) * (Tri.t ^ 2)) + (9 * (Tri.t ^ 5)) + (47 * Tri.t) + (1103 * (Tri.t ^ 3)) + (3753 * (Tri.t ^ 7)))) * Tri.x^2 * Tri.y^2 +
  (256 * (Tri.t ^ 6) * (((-1) + (3 * Tri.t)) ^ 3) * ((-9) + ((-1407) * (Tri.t ^ 6)) + ((-796) * (Tri.t ^ 5)) + ((-325) * (Tri.t ^ 2)) + (80 * Tri.t) + (221 * (Tri.t ^ 4)) + (534 * (Tri.t ^ 3)) + (1830 * (Tri.t ^ 7)))) * Tri.x^3 * Tri.y^0
set_option maxHeartbeats 1800000 in
private def res2B : Tri :=
  ((-8) * ((1 + Tri.t) ^ 2) * (((-1) + (3 * Tri.t)) ^ 4) * ((-3) + ((-62736) * (Tri.t ^ 9)) + ((-58438) * (Tri.t ^ 6)) + ((-13022) * (Tri.t ^ 4)) + ((-600) * (Tri.t ^ 2)) + (66 * Tri.t) + (3352 * (Tri.t ^ 3)) + (8673 * (Tri.t ^ 8)) + (34710 * (Tri.t ^ 5)) + (46062 * (Tri.t ^ 10)) + (49616 * (Tri.t ^ 7)))) * Tri.x^0 * Tri.y^0 +
  (128 * (Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 4) * (6 + ((-32928) * (Tri.t ^ 9)) + ((-20572) * (Tri.t ^ 6)) + ((-2960) * (Tri.t ^ 3)) + ((-102) * Tri.t) + (765 * (Tri.t ^ 2)) + (1614 * (Tri.t ^ 5)) + (5116 * (Tri.t ^ 4)) + (9726 * (Tri.t ^ 8)) + (13743 * (Tri.t ^ 10)) + (24056 * (Tri.t ^ 7)))) * Tri.x^0 * Tri.y^1 +
  (16 * (Tri.t ^ 2) * (((-1) + (3 * Tri.t)) ^ 3) * (1 + Tri.t) * (63 + ((-197464) * (Tri.t ^ 6)) + ((-183678) * (Tri.t ^ 9)) + ((-71631) * (Tri.t ^ 8)) + ((-25322) * (Tri.t ^ 3)) + ((-1116) * Tri.t) + (7653 * (Tri.t ^ 2)) + (33328 * (Tri.t ^ 4)) + (37002 * (Tri.t ^ 5)) + (166995 * (Tri.t ^ 10)) + (264890 * (Tri.t ^ 7)))) * Tri.x^1 * Tri.y^0 +
  ((-256) * (Tri.t ^ 3) * (((-1) + (3 * Tri.t)) ^ 3) * (12 + ((-160113) * (Tri.t ^ 9)) + ((-46832) * (Tri.t ^ 7)) + ((-22902) * (Tri.t ^ 5)) + ((-3832) * (Tri.t ^ 3)) + ((-177) * Tri.t) + (1053 * (Tri.t ^ 2)) + (10790 * (Tri.t ^ 4)) + (32848 * (Tri.t ^ 6)) + (90747 * (Tri.t ^ 10)) + (104550 * (Tri.t ^ 8)))) * Tri.x^1 * Tri.y^1 +
  ((-64) * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 2) * (69 + ((-88977) * (Tri.t ^ 8)) + ((-80588) * (Tri.t ^ 6)) + ((-58206) * (Tri.t ^ 9)) + ((-32418) * (Tri.t ^ 5)) + ((-32026) * (Tri.t ^ 3)) + ((-1248) * Tri.t) + (8853 * (Tri.t ^ 2)) + (59372 * (Tri.t ^ 4)) + (74871 * (Tri.t ^ 10)) + (165658 * (Tri.t ^ 7)))) * Tri.x^2 * Tri.y^0 +
  (1536 * (Tri.t ^ 4) * (((-1) + (3 * Tri.t)) ^ 3) * (3 + ((-22309) * (Tri.t ^ 8)) + ((-18634) * (Tri.t ^ 6)) + ((-4982) * (Tri.t ^ 4)) + ((-34) * Tri.t) + (82 * (Tri.t ^ 2)) + (634 * (Tri.t ^ 3)) + (14054 * (Tri.t ^ 7)) + (14192 * (Tri.t ^ 5)) + (27234 * (Tri.t ^ 9)))) * Tri.x^2 * Tri.y^1 +
  ((-6144) * (Tri.t ^ 6) * (((-1) + (3 * Tri.t)) ^ 3) * ((-3) + ((-1309) * (Tri.t ^ 4)) + ((-1085) * (Tri.t ^ 6)) + ((-339) * (Tri.t ^ 2)) + (9 * (Tri.t ^ 5)) + (47 * Tri.t) + (1103 * (Tri.t ^ 3)) + (3753 * (Tri.t ^ 7)))) * Tri.x^3 * Tri.y^1
private def resDen : Tri := ((((-1) + (3 * Tri.t)) ^ 2) * (1 + Tri.t) * ((-1) + ((-14) * (Tri.t ^ 2)) + (6 * Tri.t) + (6 * (Tri.t ^ 3)) + (19 * (Tri.t ^ 4))))
private def resPrev0 : Tri := (58 + ((-1530) * (Tri.t ^ 4)) + ((-1026) * (Tri.t ^ 5)) + ((-374) * Tri.t) + (528 * (Tri.t ^ 3)) + (648 * (Tri.t ^ 2)))
private def resPrev1 : Tri := (((-4) + (12 * Tri.t)) * ((-3) + ((-35) * (Tri.t ^ 2)) + ((-22) * (Tri.t ^ 3)) + (19 * Tri.t) + (57 * (Tri.t ^ 5)) + (80 * (Tri.t ^ 4))))
private def fNum1 := nextNum 0 aa
private def fNum2 := nextNum 1 fNum1
private def fNum3 := nextNum 2 fNum2
private def rNum := -(z0*aa*dl) + 2*z1*aa*dd + z2*fNum1
private def rNum1 := nextNum 1 rNum
private def rNum2 := nextNum 2 rNum1
private def thirdErr : Tri := 8*op0*aa*dd^3 + 4*op1*fNum1*dd^2 + 2*op2*fNum2*dd + op3*fNum3 - 8*area thirdA thirdB
private def resErr : Tri := resDen*rNum2 - 4*resPrev0*rNum*dd^2 - 2*resPrev1*rNum1*dd - 8*area res2A res2B

private noncomputable def densityR (t x y : ℝ) := dd.value t x y
private def physicalRegion := Ioo (-(1/8:ℝ)) (1/8)

private def Tri.continuousOn_value {K : Type*} [TopologicalSpace K] (e : Tri)
    {a b c : K → ℝ} {s : Set K} (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun p => e.value (a p) (b p) (c p)) s := by
  induction e with
  | lit n => exact continuousOn_const
  | t => exact ha
  | x => exact hb
  | y => exact hc
  | neg g H => exact H.neg
  | add f g H K => exact H.add K
  | mul f g H K => exact H.mul K
  | pwr f n H => exact H.pow n

private def Tri.vadd (a b : Tri) (t x y : ℝ) : (a+b).value t x y = a.value t x y + b.value t x y := rfl
private def Tri.vsub (a b : Tri) (t x y : ℝ) : (a-b).value t x y = a.value t x y - b.value t x y := by
  change _ + -_ = _; ring
private def Tri.vmul (a b : Tri) (t x y : ℝ) : (a*b).value t x y = a.value t x y * b.value t x y := rfl
private def Tri.vneg (a : Tri) (t x y : ℝ) : (-a).value t x y = -a.value t x y := rfl
private def Tri.vpow (a : Tri) (n : ℕ) (t x y : ℝ) : (a^n).value t x y = a.value t x y ^ n := rfl
private def Tri.vnat (n : ℕ) (t x y : ℝ) : (OfNat.ofNat n : Tri).value t x y = (n:ℝ) := by
  change ((n:ℤ):ℝ) = _; simp

private def dose_positive {t x y : ℝ} (ht : t ∈ physicalRegion)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : 0 < densityR t x y := by
  have hab : |t|<1/8 := abs_lt.mpr ht
  have H := cup_slit (z := (t:ℂ)) (x := (x:ℂ)) (y := (y:ℂ))
    (by simpa using hab) (by simpa [abs_of_nonneg hx.1] using hx.2) (by simpa [abs_of_nonneg hy.1] using hy.2)
  let A : ℝ := 1-3*t
  let U : ℝ := t*(1-3*t+4*t*x)
  have ha : 0 < A := by dsimp [A]; linarith [ht.2]
  have ce : cupD (t:ℂ) x y = (((1+U/A)^2-16*t*(U/A)*y : ℝ):ℂ) := by
    have nn : (1:ℂ)-3*(t:ℂ) ≠ 0 := by exact_mod_cast (show 1-3*t ≠ 0 from ha.ne')
    have cu : cup (t:ℂ) x = ((U/A:ℝ):ℂ) := by
      rw [Complex.ofReal_div]; apply (eq_div_iff (by exact_mod_cast ha.ne' : (A:ℂ) ≠ 0)).mpr
      dsimp only [cup,A,U]; push_cast
      rw [add_mul,div_mul_cancel₀ _ nn]; ring
    unfold cupD; rw [cu]; push_cast; rfl
  rw [ce, Complex.ofReal_mem_slitPlane] at H
  have de : densityR t x y = A^2 * ((1+U/A)^2-16*t*(U/A)*y) := by
    have d0 : densityR t x y = (A+U)^2-16*t*U*A*y := by
      simp only [densityR,dd,aa,uu,A,U,Tri.vpow,Tri.vsub,Tri.vmul,Tri.vadd,Tri.vneg,Tri.vnat,Tri.value]; norm_num; ring
    have hq : U/A*A=U := div_mul_cancel₀ _ ha.ne'
    have hq1 : (1+U/A)*A=A+U := by rw [add_mul,one_mul,hq]
    rw [d0]
    calc
      _ = ((1+U/A)*A)^2-16*t*(U/A*A)*A*y := by rw [hq,hq1]
      _ = _ := by ring
  rw [de]; positivity

private noncomputable def kernelFrame (k : ℕ) (e D : ℝ) := e / (2^k * D^k * Real.sqrt D)

private def frame_deriv {f b : ℝ → ℝ} {s f' b' : ℝ} (hf : HasDerivAt f f' s)
    (hb : HasDerivAt b b' s) (pos : 0 < b s) (k : ℕ) :
    HasDerivAt (fun t => kernelFrame k (f t) (b t))
      (kernelFrame (k+1) (2*b s*f'-(2*(k:ℝ)+1)*f s*b') (b s)) s := by
  have H := hf.div (((hb.pow k).const_mul ((2:ℝ)^k)).mul (hb.sqrt pos.ne')) (by
    change (2:ℝ)^k*b s^k*√(b s) ≠ 0; positivity)
  apply H.congr_deriv
  have idk : (k:ℝ) * b s^(k-1) * b s = (k:ℝ) * b s^k := by
    cases k with
    | zero => simp
    | succ j => simp [pow_succ,mul_assoc]
  have hh := Real.sq_sqrt pos.le
  have hs := Real.sqrt_pos.mpr pos
  change (f'*(2^k*b s^k*√(b s))-f s*(2^k*((k:ℝ)*b s^(k-1)*b')*√(b s) + 2^k*b s^k*(b'/(2*√(b s))))) /
    (2^k*b s^k*√(b s))^2 = _
  unfold kernelFrame
  rw [pow_succ (2:ℝ),pow_succ (b s)]
  field_simp
  ring_nf
  rw [hh]
  linear_combination -(2*b s*f s*b') * idk

private noncomputable def frameAt (k : ℕ) (e : Tri) (t x y : ℝ) :=
  kernelFrame k (e.value t x y) (densityR t x y)

private def frameAt_cont {K : Type*} [TopologicalSpace K] {a b c : K → ℝ} {S : Set K}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hc : ContinuousOn c S)
    (hp : ∀ p ∈ S, 0 < densityR (a p) (b p) (c p)) (k : ℕ) (e : Tri) :
    ContinuousOn (fun p => frameAt k e (a p) (b p) (c p)) S := by
  let H := dd.continuousOn_value ha hb hc
  apply (e.continuousOn_value ha hb hc).div ((continuousOn_const.mul (H.pow k)).mul H.sqrt)
  intro p h
  have hd := hp p h
  change (2:ℝ)^k * densityR (a p) (b p) (c p)^k * √(densityR (a p) (b p) (c p)) ≠ 0
  positivity

private def along_t (e : Tri) (t x y : ℝ) : HasDerivAt (fun s => e.value s x y)
    ((e.coordinateDeriv 0).value t x y) t := by
  simpa using e.along (hasDerivAt_id t) (hasDerivAt_const t x) (hasDerivAt_const t y)

private def along_x (e : Tri) (t x y : ℝ) : HasDerivAt (fun s => e.value t s y)
    ((e.coordinateDeriv 1).value t x y) x := by
  simpa using e.along (hasDerivAt_const x t) (hasDerivAt_id x) (hasDerivAt_const x y)

private def along_y (e : Tri) (t x y : ℝ) : HasDerivAt (fun s => e.value t x s)
    ((e.coordinateDeriv 2).value t x y) y := by
  simpa using e.along (hasDerivAt_const y t) (hasDerivAt_const y x) (hasDerivAt_id y)

private def frameAt_t {t x y : ℝ} (ht : t ∈ physicalRegion) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (k : ℕ) (e : Tri) :
    HasDerivAt (fun s => frameAt k e s x y) (frameAt (k+1) (nextNum k e) t x y) t := by
  apply (frame_deriv (along_t e t x y) (along_t dd t x y) (dose_positive ht hx hy) k).congr_deriv
  change kernelFrame _ _ _ = kernelFrame _ (2*densityR t x y*(e.coordinateDeriv 0).value t x y-
    (((2*k+1:ℕ):ℤ):ℝ)*e.value t x y*(dd.coordinateDeriv 0).value t x y) _
  push_cast; rfl

private noncomputable def pairMean (f : unitInterval × unitInterval → ℝ) := (∫ p, f p ∂arcPair)/Real.pi^2
private noncomputable def meanFrame (k : ℕ) (e : Tri) (t : ℝ) :=
  pairMean fun p => frameAt k e t p.1 p.2

private def meanFrame_deriv {t : ℝ} (ht : t ∈ physicalRegion) (k : ℕ) (e : Tri) :
    HasDerivAt (meanFrame k e) (meanFrame (k+1) (nextNum k e) t) t := by
  have cf (j : ℕ) (q : Tri) : ContinuousOn (Function.uncurry (fun (s : ℝ) (p : unitInterval × unitInterval) =>
      frameAt j q s p.1 p.2)) (physicalRegion ×ˢ univ) :=
    frameAt_cont continuous_fst.continuousOn (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousOn
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn
      (fun p h => dose_positive h.1 p.2.1.2 p.2.2.2) j q
  exact (compact_integral_deriv arcPair isOpen_Ioo ht (cf k e) (cf (k+1) (nextNum k e))
    (fun s hs p => frameAt_t hs p.1.2 p.2.2 k e)).div_const _

private def arc_frame_zero (f b df db : ℝ → ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (df x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt b (db x) x)
    (hdf : ContinuousOn df (Icc 0 1)) (hdb : ContinuousOn db (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < b x) :
    arcMean (fun x => kernelFrame 3 ((1-2*x)*b x*f x + 2*x*(1-x)*b x*df x - 5*x*(1-x)*f x*db x) (b x)) = 0 := by
  let g := fun x => kernelFrame 2 (f x) (b x)
  let d := fun x => kernelFrame 3 (2*b x*df x-5*f x*db x) (b x)
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt g (d x) x := by
    simpa only [g,d,Nat.cast_ofNat,show 2*(2:ℝ)+1=5 by norm_num] using
      frame_deriv (hf x hx) (hb x hx) (hp x hx) 2
  have cf : ContinuousOn f (Icc 0 1) := fun x h => (hf x h).continuousAt.continuousWithinAt
  have cb : ContinuousOn b (Icc 0 1) := fun x h => (hb x h).continuousAt.continuousWithinAt
  have cd : ContinuousOn d (Icc 0 1) := by
    apply (((continuousOn_const.mul cb).mul hdf).sub ((continuousOn_const.mul cf).mul hdb)).div
      ((continuousOn_const.mul (cb.pow 3)).mul cb.sqrt)
    intro x hx; have := hp x hx; change (2:ℝ)^3*(b x)^3*√(b x) ≠ 0; positivity
  calc
    _ = arcMean (fun x => (1/2)*((1-2*x)*g x+2*x*(1-x)*d x)) := by
      apply arc_congr; intro x hx; have pos := hp x hx; have sqpos := Real.sqrt_pos.2 pos
      dsimp [d,g,kernelFrame]; field_simp; ring
    _ = 0 := by rw [arc_smul,arc_by_parts hd cd,mul_zero]

private def area_zero_x {t : ℝ} (ht : t ∈ physicalRegion) (e : Tri) (y : unitInterval) :
    arcMean (fun x => frameAt 3 (areaOne 1 .x e) t x y) = 0 := by
  simp only [frameAt,areaOne,Tri.vadd,Tri.vsub,Tri.vmul,Tri.vneg,Tri.vnat,Tri.value,densityR]
  norm_num
  exact arc_frame_zero _ _ _ _ (fun x _ => along_x e t x y) (fun x _ => along_x dd t x y)
    ((e.coordinateDeriv 1).continuousOn_value continuousOn_const continuousOn_id continuousOn_const)
    ((dd.coordinateDeriv 1).continuousOn_value continuousOn_const continuousOn_id continuousOn_const)
    (fun x hx => dose_positive ht hx y.2)

private def area_zero_y {t : ℝ} (ht : t ∈ physicalRegion) (e : Tri) (x : unitInterval) :
    arcMean (fun y => frameAt 3 (areaOne 2 .y e) t x y) = 0 := by
  simp only [frameAt,areaOne,Tri.vadd,Tri.vsub,Tri.vmul,Tri.vneg,Tri.vnat,Tri.value,densityR]
  norm_num
  exact arc_frame_zero _ _ _ _ (fun y _ => along_y e t x y) (fun y _ => along_y dd t x y)
    ((e.coordinateDeriv 2).continuousOn_value continuousOn_const continuousOn_const continuousOn_id)
    ((dd.coordinateDeriv 2).continuousOn_value continuousOn_const continuousOn_const continuousOn_id)
    (fun y hy => dose_positive ht x.2 hy)

private def frame_at_fixed {t : ℝ} (ht : t ∈ physicalRegion) (k : ℕ) (e : Tri) :
    Continuous (fun p : unitInterval × unitInterval => frameAt k e t p.1 p.2) := by
  rw [← continuousOn_univ]
  exact frameAt_cont continuousOn_const (continuous_subtype_val.comp continuous_fst).continuousOn
    (continuous_subtype_val.comp continuous_snd).continuousOn (fun p _ => dose_positive ht p.1.2 p.2.2) k e

private def mean_area_zero {t : ℝ} (ht : t ∈ physicalRegion) (a b : Tri) :
    meanFrame 3 (area a b) t = 0 := by
  let f := fun p : unitInterval × unitInterval => frameAt 3 (areaOne 1 .x a) t p.1 p.2
  let g := fun p : unitInterval × unitInterval => frameAt 3 (areaOne 2 .y b) t p.1 p.2
  have fi : Integrable f arcPair := (frame_at_fixed ht _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gi : Integrable g arcPair := (frame_at_fixed ht _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (y : unitInterval) : (∫ x, f (x,y) ∂arcMeasure) = 0 := by
    have h := area_zero_x ht a y
    rw [mean_measure (fun x => frameAt 3 (areaOne 1 .x a) t x y) (frameAt_cont continuousOn_const continuousOn_id continuousOn_const
      (fun x hx => dose_positive ht hx y.2) _ _),div_eq_zero_iff] at h
    exact h.resolve_right Real.pi_ne_zero
  have hg (x : unitInterval) : (∫ y, g (x,y) ∂arcMeasure) = 0 := by
    have h := area_zero_y ht b x
    rw [mean_measure (fun y => frameAt 3 (areaOne 2 .y b) t x y) (frameAt_cont continuousOn_const continuousOn_const continuousOn_id
      (fun y hy => dose_positive ht x.2 hy) _ _),div_eq_zero_iff] at h
    exact h.resolve_right Real.pi_ne_zero
  have e : (fun p : unitInterval × unitInterval => frameAt 3 (area a b) t p.1 p.2) = fun p => f p+g p := by
    funext p; change (_+_)/_ = _/_ + _/_; exact add_div .. 
  unfold meanFrame pairMean
  rw [e,integral_add fi gi,arcPair,integral_prod_symm f fi,integral_prod g gi]
  simp_rw [hf,hg]; simp

private def pairMean_lin4 (a b c d : ℝ) (w x y z : unitInterval × unitInterval → ℝ)
    (hw : Continuous w) (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    pairMean (fun p => a*w p+b*x p+c*y p+d*z p) =
      a*pairMean w+b*pairMean x+c*pairMean y+d*pairMean z := by
  have I (f : unitInterval × unitInterval → ℝ) (hf : Continuous f) : Integrable f arcPair :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw' := (I w hw).const_mul a
  have hx' := (I x hx).const_mul b
  have hy' := (I y hy).const_mul c
  have hz' := (I z hz).const_mul d
  unfold pairMean
  have I1 : Integrable (fun p => a*w p+b*x p) arcPair := hw'.add hx'
  have I2 : Integrable (fun p => a*w p+b*x p+c*y p) arcPair := I1.add hy'
  simp only
  rw [integral_add I2 hz',integral_add I1 hy',integral_add hw' hx']
  simp_rw [integral_const_mul]; ring

private def pairMean_scale (u : ℝ) (f : unitInterval × unitInterval → ℝ) :
    pairMean (fun p => u*f p) = u*pairMean f := by
  unfold pairMean; rw [integral_const_mul]; ring

private noncomputable def periodF := meanFrame 0 aa
private noncomputable def period1 := meanFrame 1 fNum1
private noncomputable def period2 := meanFrame 2 fNum2
private noncomputable def period3 := meanFrame 3 fNum3
private noncomputable def periodG := meanFrame 1 (-(aa*dl))
private noncomputable def residualR := meanFrame 1 rNum
private noncomputable def residual1 := meanFrame 2 rNum1
private noncomputable def residual2 := meanFrame 3 rNum2

private def ode_from_third (h3 : ∀ t x y : ℝ, thirdErr.value t x y = 0)
    {t : ℝ} (ht : t ∈ physicalRegion) :
    op0.value t 0 0 * periodF t + op1.value t 0 0 * period1 t +
    op2.value t 0 0 * period2 t + op3.value t 0 0 * period3 t = 0 := by
  let f := fun k (e : Tri) (v : unitInterval × unitInterval) => frameAt k e t v.1 v.2
  have point : (fun v => op0.value t 0 0*f 0 aa v+op1.value t 0 0*f 1 fNum1 v+
      op2.value t 0 0*f 2 fNum2 v+op3.value t 0 0*f 3 fNum3 v) = fun v => 8*f 3 (area thirdA thirdB) v := by
    funext v
    let x : ℝ := v.1
    let y : ℝ := v.2
    let D := densityR t x y
    have pos : 0 < D := dose_positive ht v.1.2 v.2.2
    have sqpos := Real.sqrt_pos.mpr pos
    have H := h3 t x y
    simp only [thirdErr,Tri.vsub,Tri.vadd,Tri.vmul,Tri.vpow,Tri.vnat] at H
    change 8*op0.value t 0 0*aa.value t x y*D^3+4*op1.value t 0 0*fNum1.value t x y*D^2+
      2*op2.value t 0 0*fNum2.value t x y*D+op3.value t 0 0*fNum3.value t x y-8*(area thirdA thirdB).value t x y = 0 at H
    change op0.value t 0 0*kernelFrame 0 (aa.value t x y) D+op1.value t 0 0*kernelFrame 1 (fNum1.value t x y) D+
      op2.value t 0 0*kernelFrame 2 (fNum2.value t x y) D+op3.value t 0 0*kernelFrame 3 (fNum3.value t x y) D =
      8*kernelFrame 3 ((area thirdA thirdB).value t x y) D
    unfold kernelFrame; norm_num only [pow_zero,pow_one,one_mul,one_pow,Nat.reducePow]; field_simp; linear_combination 8*H
  have hh := congrArg pairMean point
  rw [pairMean_lin4,pairMean_scale] at hh
  rotate_left
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  change _ = 8*meanFrame 3 (area thirdA thirdB) t at hh
  rw [mean_area_zero ht,mul_zero] at hh; exact hh

private def ode_from_residual (hr : ∀ t x y : ℝ, resErr.value t x y = 0)
    {t : ℝ} (ht : t ∈ physicalRegion) : resDen.value t 0 0 * residual2 t =
    resPrev0.value t 0 0 * residualR t + resPrev1.value t 0 0 * residual1 t := by
  let f := fun k (e : Tri) (v : unitInterval × unitInterval) => frameAt k e t v.1 v.2
  have point : (fun v => resDen.value t 0 0*f 3 rNum2 v+(-resPrev0.value t 0 0)*f 1 rNum v+
      (-resPrev1.value t 0 0)*f 2 rNum1 v+0*f 2 rNum1 v) = fun v => 8*f 3 (area res2A res2B) v := by
    funext v
    let x : ℝ := v.1
    let y : ℝ := v.2
    let D := densityR t x y
    have pos : 0 < D := dose_positive ht v.1.2 v.2.2
    have sqpos := Real.sqrt_pos.mpr pos
    have H := hr t x y
    simp only [resErr,Tri.vsub,Tri.vadd,Tri.vmul,Tri.vpow,Tri.vnat] at H
    change resDen.value t 0 0*rNum2.value t x y-4*resPrev0.value t 0 0*rNum.value t x y*D^2-
      2*resPrev1.value t 0 0*rNum1.value t x y*D-8*(area res2A res2B).value t x y = 0 at H
    change resDen.value t 0 0*kernelFrame 3 (rNum2.value t x y) D+_ * kernelFrame 1 (rNum.value t x y) D+
      _ * kernelFrame 2 (rNum1.value t x y) D+0*kernelFrame 2 (rNum1.value t x y) D =
      8*kernelFrame 3 ((area res2A res2B).value t x y) D
    unfold kernelFrame; norm_num only [pow_one,zero_mul,add_zero]; field_simp; linear_combination 8*H
  have hh := congrArg pairMean point
  rw [pairMean_lin4,pairMean_scale] at hh
  rotate_left
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  change resDen.value t 0 0*residual2 t+(-resPrev0.value t 0 0)*residualR t+
    (-resPrev1.value t 0 0)*residual1 t+0*residual1 t = 8*meanFrame 3 (area res2A res2B) t at hh
  rw [mean_area_zero ht,mul_zero] at hh; linarith only [hh]

private def residual_linear {t : ℝ} (ht : t ∈ physicalRegion) :
    residualR t = z0.value t 0 0*periodG t+z1.value t 0 0*periodF t+z2.value t 0 0*period1 t := by
  let f := fun k (e : Tri) (p : unitInterval × unitInterval) => frameAt k e t p.1 p.2
  have point : (fun p => z0.value t 0 0*f 1 (-(aa*dl)) p+z1.value t 0 0*f 0 aa p+z2.value t 0 0*f 1 fNum1 p+0*f 0 aa p) =
      f 1 rNum := by
    funext p
    let x : ℝ := p.1
    let y : ℝ := p.2
    let D := densityR t x y
    have pos : 0 < D := dose_positive ht p.1.2 p.2.2
    have sqp := Real.sqrt_pos.2 pos
    change z0.value t 0 0*kernelFrame 1 _ D+z1.value t 0 0*kernelFrame 0 _ D+z2.value t 0 0*kernelFrame 1 _ D+0*_ =
      kernelFrame 1 (rNum.value t x y) D
    simp only [rNum,Tri.vneg,Tri.vadd,Tri.vmul,Tri.vnat,kernelFrame,pow_one,pow_zero,zero_mul,add_zero,one_mul]
    change z0.value t 0 0 * (-(aa.value t x y*dl.value t x y)/(2*D*√D)) + z1.value t 0 0*(aa.value t x y/√D) +
      z2.value t 0 0*(fNum1.value t x y/(2*D*√D)) = (-(z0.value t 0 0*aa.value t x y*dl.value t x y) +
      2*z1.value t 0 0*aa.value t x y*D+z2.value t 0 0*fNum1.value t x y)/(2*D*√D)
    field_simp <;> ring
  have h := congrArg pairMean point
  rw [pairMean_lin4] at h
  rotate_left
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  · exact frame_at_fixed ht _ _
  simp only [zero_mul,add_zero] at h; exact h.symm

private noncomputable def unitDose (t x : ℝ) := t+4*t^2*x/(1-3*t)
private noncomputable def normalDose (t x y : ℝ) := (1+unitDose t x)^2-16*t*unitDose t x*y

private def normalDose_complex (t x y : ℝ) : cupD (t:ℂ) x y = (normalDose t x y:ℂ) := by
  unfold cupD cup normalDose unitDose; push_cast; rfl

private def normalDose_positive {t x y : ℝ} (ht : t ∈ physicalRegion) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) : 0 < normalDose t x y := by
  apply Complex.ofReal_mem_slitPlane.mp
  rw [← normalDose_complex]
  exact cup_slit (by simpa using abs_lt.mpr ht)
    (by simpa [abs_of_nonneg hx.1] using hx.2) (by simpa [abs_of_nonneg hy.1] using hy.2)

private def raw_to_normal {t : ℝ} (ht : t ∈ physicalRegion) (x y : ℝ) :
    densityR t x y = (1-3*t)^2*normalDose t x y := by
  let A := 1-3*t
  let U := t*(1-3*t+4*t*x)
  have hp : 0 < A := by dsimp [A]; linarith [ht.2]
  have H : unitDose t x * A = U := by
    dsimp only [unitDose,A,U]; rw [add_mul,div_mul_cancel₀ _ hp.ne']; ring
  have e : (1+unitDose t x)*A = A+U := by rw [add_mul,one_mul,H]
  have d0 : densityR t x y = (A+U)^2-16*t*U*A*y := by
    simp only [densityR,dd,aa,uu,A,U,Tri.vpow,Tri.vsub,Tri.vmul,Tri.vadd,Tri.vneg,Tri.vnat,Tri.value]; norm_num; ring
  rw [d0]
  calc
    _ = ((1+unitDose t x)*A)^2-16*t*(unitDose t x*A)*A*y := by rw [H,e]
    _ = _ := by dsimp only [normalDose,A]; ring

private def f_kernel_eq {t : ℝ} (ht : t ∈ physicalRegion) (x y : ℝ) :
    frameAt 0 aa t x y = (Real.sqrt (normalDose t x y))⁻¹ := by
  have hp : 0 < 1-3*t := by linarith [ht.2]
  have he : aa.value t x y=1-3*t := by simp only [aa,Tri.vadd,Tri.vneg,Tri.vmul,Tri.vnat,Tri.value]; norm_num; ring
  unfold frameAt kernelFrame; rw [he,raw_to_normal ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  simp only [pow_zero,one_mul,div_eq_mul_inv,mul_inv]
  exact mul_inv_cancel_left₀ hp.ne' _

private def inverse_sqrt_complex {u : ℝ} (hu : 0 < u) :
    (u:ℂ)^(-(1/2):ℂ) = ((Real.sqrt u)⁻¹:ℝ) := by
  have e := Complex.ofReal_cpow hu.le (-(1/2):ℝ)
  push_cast at e
  rw [← e, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]

private def complex_period_real {t : ℝ} (ht : t ∈ physicalRegion) : cPeriod (t:ℂ) = (periodF t:ℂ) := by
  have point (p : unitInterval × unitInterval) : (cdensity (t:ℂ) p)^(-(1/2):ℂ) = (frameAt 0 aa t p.1 p.2:ℂ) := by
    unfold cdensity; rw [normalDose_complex,inverse_sqrt_complex (normalDose_positive ht p.1.2 p.2.2),f_kernel_eq ht]
  unfold cPeriod periodF meanFrame pairMean; simp_rw [point]; rw [integral_complex_ofReal]; push_cast; rfl

private def period_analytic {t : ℝ} (ht : t ∈ physicalRegion) : AnalyticAt ℝ periodF t := by
  apply (cperiod_analytic (z := (t:ℂ)) (by simpa using abs_lt.mpr ht)).re_ofReal.congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  change (cPeriod (u:ℂ)).re=periodF u
  rw [complex_period_real hu,Complex.ofReal_re]

private def pairMean_one : pairMean (fun _ => 1) = 1 := by
  have I : (∫ u : unitInterval, (1:ℝ) ∂arcMeasure)=Real.pi := by
    rw [integral_arc_eq _ continuous_const]; simp
  have J : (∫ p : unitInterval × unitInterval,(1:ℝ) ∂arcPair) = Real.pi^2 := by
    rw [arcPair,integral_prod _ (integrable_const 1)]; simp_rw [I]
    calc
      _ = (∫ x : unitInterval, Real.pi*1 ∂arcMeasure) := by simp
      _ = _ := by rw [integral_const_mul,I]; ring
  unfold pairMean; rw [J,div_self (pow_ne_zero _ Real.pi_ne_zero)]

private def pairMean_const (c : ℝ) : pairMean (fun _ => c) = c := by
  have h := pairMean_scale c (fun _ => 1); simpa [pairMean_one] using h

private def pairMean_mono {f g : unitInterval × unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ p, f p ≤ g p) : pairMean f ≤ pairMean g := by
  unfold pairMean; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact integral_mono (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle

private def F_strict_pos {t : ℝ} (ht : t ∈ physicalRegion) : 0 < periodF t := by
  let f := fun p : unitInterval × unitInterval => frameAt 0 aa t p.1 p.2
  have cf : Continuous f := frame_at_fixed ht _ _
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  have hp : 0 < f p := by dsimp only [f]; rw [f_kernel_eq ht]; exact inv_pos.mpr (Real.sqrt_pos.mpr (normalDose_positive ht p.1.2 p.2.2))
  have le := pairMean_mono (f := fun _ => f p) continuous_const cf (fun x => hm (mem_univ x))
  rw [pairMean_const] at le; exact hp.trans_le le

private def F_bound {t : ℝ} (ht : t ∈ physicalRegion) (ht0 : 0 ≤ t) : periodF t ≤ 1 := by
  rw [← pairMean_one]
  apply pairMean_mono (frame_at_fixed ht _ _) continuous_const
  intro p; rw [f_kernel_eq ht]
  have hA : 0 < 1-3*t := by linarith [ht.2]
  have hu : 0 ≤ unitDose t p.1 := by unfold unitDose; have := p.1.2.1; positivity
  have hty : t*(p.2:ℝ) ≤ t*1 := mul_le_mul_of_nonneg_left p.2.2.2 ht0
  have hs : 0 ≤ (2-16*t*(p.2:ℝ))*unitDose t p.1 := mul_nonneg (by nlinarith [ht.2]) hu
  have hd : 1 ≤ normalDose t p.1 p.2 := by unfold normalDose; nlinarith [sq_nonneg (unitDose t p.1)]
  have hsqrt : 1 ≤ √(normalDose t p.1 p.2) := by simpa using Real.sqrt_le_sqrt hd
  exact inv_le_one_of_one_le₀ hsqrt

private def F_zero : periodF 0 = 1 := by
  have h : (fun p : unitInterval × unitInterval => frameAt 0 aa 0 p.1 p.2) = fun _ => 1 := by
    ext p; rw [f_kernel_eq (by norm_num [physicalRegion])]; norm_num [normalDose,unitDose]
  change pairMean _=1; rw [h,pairMean_one]

/- Uniqueness for the regular second-order equation kills the transverse residual. A first integral of the third-order equation gives the Schwarzian of the logarithmic parameter. -/

open Set

private def scalar_second_order_zero {f g v A B : ℝ → ℝ} {b : ℝ}
    (f0 : f 0=0) (g0 : g 0=0) (hf : ∀ t ∈ Icc 0 b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 b, HasDerivAt g (v t) t)
    (hA : ContinuousOn A (Icc 0 b)) (hB : ContinuousOn B (Icc 0 b))
    (ode : ∀ t ∈ Icc 0 b, v t = A t*f t+B t*g t) :
    ∀ t ∈ Icc 0 b, f t=0 ∧ g t=0 := by
  let U := fun t => (f t,g t)
  let V := fun t => (g t,v t)
  have d (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt U (V t) t := (hf t ht).prodMk (hg t ht)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨J,hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have bound (t : ℝ) (ht : t ∈ Ico 0 b) : ‖V t‖ ≤ max 1 (K+J) * ‖U t‖ := by
    have h := Ico_subset_Icc_self ht
    have ef : ‖f t‖ ≤ ‖U t‖ := le_max_left _ _
    have eg : ‖g t‖ ≤ ‖U t‖ := le_max_right _ _
    change max ‖g t‖ ‖v t‖ ≤ _
    apply max_le
    · calc
        _ ≤ 1*‖U t‖ := by simpa using eg
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
    · rw [ode t h]
      calc
        _ ≤ ‖A t*f t‖ + ‖B t*g t‖ := norm_add_le _ _
        _ ≤ K*‖U t‖ + J*‖U t‖ := by
          simp only [norm_mul]
          exact add_le_add (mul_le_mul (hK t h) ef (norm_nonneg _) ((norm_nonneg _).trans (hK t h)))
            (mul_le_mul (hJ t h) eg (norm_nonneg _) ((norm_nonneg _).trans (hJ t h)))
        _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  have H := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := U) (f' := V) (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (Ico_subset_Icc_self h)).hasDerivWithinAt) (by simp [U,f0,g0]) bound
  exact fun t h => ⟨congrArg Prod.fst (H t h),congrArg Prod.snd (H t h)⟩

private noncomputable def mirrorDisc (t : ℝ) := (1+t)*(1-4*t)*(1+5*t)
private noncomputable def abelK (t : ℝ) := t^2*mirrorDisc t
private noncomputable def abelL (t : ℝ) := 2*t+6*t^2-76*t^3-100*t^4
private noncomputable def abelN (t : ℝ) := t*(-360*t^4+33*t^3+68*t^2-27*t+2)
private noncomputable def abelM (t : ℝ) := abelN t/(3*t-1)^2
private noncomputable def cOp0 (t : ℝ) := 1-999*t^4-36*t^3-24*t+102*t^2+1620*t^5
private noncomputable def cOp1 (t : ℝ) := (3*t-1)*(-1-606*t^3-207*t^4-2*t+168*t^2+2160*t^5)
private noncomputable def cOp2 (t : ℝ) := 3*t*(3*t-1)^3*(-1-3*t+38*t^2+50*t^3)
private noncomputable def cOp3 (t : ℝ) := t^2*(3*t-1)^3*(1+t)*(1+5*t)*(4*t-1)
private noncomputable def factorI (f g h : ℝ → ℝ) (t : ℝ) :=
  abelK t*(2*f t*h t-(g t)^2)+abelL t*f t*g t+abelM t*(f t)^2

private def abelK_d (t : ℝ) : HasDerivAt abelK (abelL t) t := by
  let z := hasDerivAt_id t
  let D := ((z.const_add 1).mul ((z.const_mul 4).const_sub 1)).mul ((z.const_mul 5).const_add 1)
  apply ((z.pow 2).mul D).congr_deriv
  dsimp [abelL]; ring

private def abelL_d (t : ℝ) : HasDerivAt abelL (2+12*t-228*t^2-400*t^3) t := by
  let z := hasDerivAt_id t
  apply ((((z.const_mul 2).add ((z.pow 2).const_mul 6)).sub ((z.pow 3).const_mul 76)).sub ((z.pow 4).const_mul 100)).congr_deriv
  dsimp; ring

private def abelM_d (t : ℝ) (hn : 3*t-1 ≠ 0) :
    HasDerivAt abelM ((-2)/(3*t-1)^3*cOp0 t) t := by
  let z := hasDerivAt_id t
  let den := ((z.const_mul 3).sub_const 1).pow 2
  let num := z.mul ((((((z.pow 4).const_mul (-360)).add ((z.pow 3).const_mul 33)).add
    ((z.pow 2).const_mul 68)).sub (z.const_mul 27)).add_const 2)
  apply (num.div den (pow_ne_zero _ hn)).congr_deriv
  dsimp [cOp0]; field_simp [hn] <;> ring

private def pfaff_invariant_deriv {f g h : ℝ → ℝ} {t k : ℝ}
    (df : HasDerivAt f (g t) t) (dg : HasDerivAt g (h t) t) (dh : HasDerivAt h k t)
    (hn : 3*t-1 ≠ 0) (ode : cOp0 t*f t+cOp1 t*g t+cOp2 t*h t+cOp3 t*k = 0) :
    HasDerivAt (factorI f g h) 0 t := by
  let σ := (-2:ℝ)/(3*t-1)^3
  have H3 : 2*abelK t = σ*cOp3 t := by
    unfold abelK mirrorDisc cOp3; dsimp only [σ]; rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero _ hn)).mpr; ring
  have H2 : 3*abelL t = σ*cOp2 t := by dsimp [abelL,cOp2,σ]; field_simp [hn] <;> ring
  have H1 : 2+12*t-228*t^2-400*t^3+2*abelM t = σ*cOp1 t := by
    unfold abelM abelN cOp1; dsimp only [σ]; rw [div_mul_eq_mul_div]
    apply (eq_div_iff (pow_ne_zero _ hn)).mpr
    generalize he : 3*t-1 = Z at *
    rw [add_mul,mul_assoc (2:ℝ),show Z^3=Z^2*Z by ring,← mul_assoc (_ / _) (Z^2),div_mul_cancel₀ _ (pow_ne_zero _ hn),← he]
    ring
  have Q := (((abelK_d t).mul (((df.const_mul 2).mul dh).sub (dg.pow 2))).add
    (((abelL_d t).mul df).mul dg)).add ((abelM_d t hn).mul (df.pow 2))
  apply Q.congr_deriv
  change abelL t*(2*f t*h t-g t^2)+abelK t*((2*g t*h t+2*f t*k)-2*g t^1*h t)+
    (((2+12*t-228*t^2-400*t^3)*f t+abelL t*g t)*g t+abelL t*f t*h t)+
    (σ*cOp0 t*f t^2+abelM t*(2*f t^1*g t)) = 0
  linear_combination σ*f t*ode + f t*k*H3 + f t*h t*H2 + f t*g t*H1

private def pfaff_invariant {f g h k : ℝ → ℝ}
    (df : ∀ t ∈ Ioo (-(1/8:ℝ)) (1/8), HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Ioo (-(1/8:ℝ)) (1/8), HasDerivAt g (h t) t)
    (dh : ∀ t ∈ Ioo (-(1/8:ℝ)) (1/8), HasDerivAt h (k t) t)
    (ode : ∀ t ∈ Ioo (-(1/8:ℝ)) (1/8), cOp0 t*f t+cOp1 t*g t+cOp2 t*h t+cOp3 t*k t=0) :
    ∀ t ∈ Ioo (-(1/8:ℝ)) (1/8), factorI f g h t = 0 := by
  let S := Ioo (-(1/8:ℝ)) (1/8)
  have d (t : ℝ) (ht : t ∈ S) : HasDerivAt (factorI f g h) 0 t :=
    pfaff_invariant_deriv (df t ht) (dg t ht) (dh t ht) (by linarith [ht.2]) (ode t ht)
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt) (fun t ht => (d t ht).deriv)
  have eq := hc 0 (by norm_num [S])
  simp [factorI,abelK,abelL,abelM,abelN] at eq
  exact fun t ht => (hc t ht).trans eq.symm

private def physicalIcc : Icc (0:ℝ) (1/9) ⊆ physicalRegion :=
  fun t h => ⟨by linarith [h.1],by linarith [h.2]⟩

private def main_first_integral (h3 : ∀ t x y : ℝ, thirdErr.value t x y=0)
    {t : ℝ} (ht : t ∈ physicalRegion) : factorI periodF period1 period2 t=0 := by
  apply pfaff_invariant (f := periodF) (g := period1) (h := period2) (k := period3) (fun s h => meanFrame_deriv h 0 aa)
    (fun s h => meanFrame_deriv h 1 fNum1) (fun s h => meanFrame_deriv h 2 fNum2) _ t ht
  intro s hs
  have H := ode_from_third h3 hs
  convert H using 1 <;>
    simp only [op0,op1,op2,op3,Tri.vmul,Tri.vadd,Tri.vsub,Tri.vneg,Tri.vpow,Tri.vnat,Tri.value,cOp0,cOp1,cOp2,cOp3] <;> norm_num <;> ring

private def Tri.atZero : Tri→ZnExpr
  | .lit n=>.num n | .t=>0 | .x=>.x | .y=>.y | .neg p=> -(p.atZero)
  | .add p q=>p.atZero+q.atZero | .mul p q=>p.atZero*q.atZero | .pwr p n=>.pwr p.atZero n
private def atZero_val (p : Tri) (x y : ℝ) : p.atZero.val x y=p.value 0 x y := by
  induction p <;> simp_all [Tri.atZero,ZnExpr.val,Tri.value]
private def triInitCheck (p : Tri) :=
  let a : ℤ := 2^128
  let b := a^32
  (p.atZero.mass 1 1<a) && (p.atZero.mass a 1<b) && (p.atZero.val a b==0)
private def initial_zero (p : Tri) (h : triInitCheck p=true) (x y : ℝ) : p.value 0 x y=0 := by
  let a : ℤ := 2^128
  let b := a^32
  have H : (p.atZero.mass 1 1<a ∧ p.atZero.mass a 1<b) ∧ p.atZero.val a b=0 := by
    simpa only [triInitCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h
  rw [← atZero_val]
  exact decode_ident _ a b (by dsimp [a]; positivity) H.1.1 H.1.2 H.2 x y
private def residual_init : residualR 0=0 ∧ residual1 0=0 := by
  have h (p : unitInterval × unitInterval) : frameAt 1 rNum 0 p.1 p.2=0 ∧ frameAt 2 rNum1 0 p.1 p.2=0 := by
    simp only [frameAt,kernelFrame,initial_zero rNum (by decide),initial_zero rNum1 (by decide),zero_div,and_self]
  constructor
  · change pairMean _ = 0; convert pairMean_const 0 using 2; funext p; exact (h p).1
  · change pairMean _ = 0; convert pairMean_const 0 using 2; funext p; exact (h p).2

private def residual_zero (hr : ∀ t x y : ℝ, resErr.value t x y=0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/9)) :
    residualR t=0 := by
  let a := fun s : ℝ => resPrev0.value s 0 0/resDen.value s 0 0
  let b := fun s : ℝ => resPrev1.value s 0 0/resDen.value s 0 0
  have hd (s : ℝ) (h : s ∈ Icc (0:ℝ) (1/9)) : resDen.value s 0 0 ≠ 0 := by
    have hz : -1 + -14*s^2+6*s+6*s^3+19*s^4 < 0 := by
      nlinarith [sq_nonneg s,pow_le_pow_left₀ h.1 h.2 3,pow_le_pow_left₀ h.1 h.2 4,h.2]
    have hs : -1+3*s ≠ 0 := by linarith [h.2]
    have h1 : 1+s ≠ 0 := by linarith [h.1]
    simp only [resDen,Tri.vmul,Tri.vadd,Tri.vpow,Tri.vneg,Tri.vnat,Tri.value]; norm_num
    exact ⟨⟨hs,h1⟩,by linarith only [hz]⟩
  have co (e : Tri) : ContinuousOn (fun s : ℝ=>e.value s 0 0) (Icc (0:ℝ) (1/9)) :=
    e.continuousOn_value continuousOn_id continuousOn_const continuousOn_const
  apply (scalar_second_order_zero (A := a) (B := b) residual_init.1 residual_init.2
    (fun s hs => meanFrame_deriv (physicalIcc hs) 1 rNum) (fun s hs => meanFrame_deriv (physicalIcc hs) 2 rNum1)
    ((co _).div (co _) hd) ((co _).div (co _) hd) _ t ht).1
  intro s hs
  have e := ode_from_residual hr (physicalIcc hs)
  change residual2 s = _
  dsimp only [a,b]; field_simp [hd s hs]; linear_combination e

private def disc_pos {t : ℝ} (ht : t ∈ physicalRegion) : 0 < mirrorDisc t := by
  unfold mirrorDisc
  exact mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [ht.1])

private noncomputable def mirrorJ (t : ℝ) := (periodF t * Real.sqrt (mirrorDisc t))⁻¹
private noncomputable def mirrorInt := dslope mirrorJ 0
private noncomputable def mirrorPrimitive (t : ℝ) := ∫ s in 0..t, mirrorInt s
private noncomputable def physicalW (x : ℝ) := Real.log x - mirrorPrimitive x⁻¹
private def J_zero : mirrorJ 0=1 := by simp [mirrorJ,F_zero,mirrorDisc]

private def J_diff {t : ℝ} (ht : t ∈ physicalRegion) : DifferentiableAt ℝ mirrorJ t := by
  have d : DifferentiableAt ℝ mirrorDisc t := by unfold mirrorDisc; fun_prop
  exact ((period_analytic ht).differentiableAt.mul (d.sqrt (disc_pos ht).ne')).inv (mul_ne_zero (F_strict_pos ht).ne' (Real.sqrt_pos.mpr (disc_pos ht)).ne')

private def mirrorInt_cont : ContinuousOn mirrorInt physicalRegion := by
  have zero : (0:ℝ) ∈ physicalRegion := by norm_num [physicalRegion]
  apply (continuousOn_dslope (isOpen_Ioo.mem_nhds zero)).2
  exact ⟨fun t ht => (J_diff ht).continuousAt.continuousWithinAt,J_diff zero⟩

private def primitive_d {t : ℝ} (ht : t ∈ physicalRegion) : HasDerivAt mirrorPrimitive (mirrorInt t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (mirrorInt_cont.mono (ordConnected_Ioo.uIcc_subset (by norm_num [physicalRegion]) ht)).intervalIntegrable
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo mirrorInt_cont _ ht
  · exact mirrorInt_cont.continuousAt (isOpen_Ioo.mem_nhds ht)

private def mirrorInt_val {t : ℝ} (ht : t ≠ 0) : mirrorInt t=(mirrorJ t-1)/t := by
  rw [mirrorInt,dslope_of_ne _ ht,slope_def_module,J_zero,sub_zero,smul_eq_mul]; ring

private def inv_region {x : ℝ} (hx : 8<x) : x⁻¹ ∈ physicalRegion := by
  have hp : 0<x := by linarith
  exact ⟨by linarith [inv_pos.mpr hp],by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hx⟩

private def physical_d {x : ℝ} (hx : 8<x) : HasDerivAt physicalW (mirrorJ x⁻¹/x) x := by
  have hp : 0<x := by linarith
  apply ((Real.hasDerivAt_log hp.ne').sub ((primitive_d (inv_region hx)).comp x (hasDerivAt_inv hp.ne'))).congr_deriv
  rw [mirrorInt_val (inv_ne_zero hp.ne')]; field_simp <;> ring

private def physical_pos {x : ℝ} (hx : 8<x) : 0<deriv physicalW x := by
  rw [(physical_d hx).deriv]; unfold mirrorJ
  have hf := F_strict_pos (inv_region hx)
  have hd := disc_pos (inv_region hx)
  exact div_pos (inv_pos.mpr (mul_pos hf (Real.sqrt_pos.mpr hd))) (by linarith)

private def physical_log : Tendsto (fun x => physicalW x-Real.log x) atTop (𝓝 0) := by
  have e := (primitive_d (t := 0) (by norm_num [physicalRegion])).continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have e0 : mirrorPrimitive 0=0 := by simp [mirrorPrimitive]
  rw [e0] at e
  simpa [physicalW,Function.comp_def] using e.neg

private def physical_top : Tendsto physicalW atTop atTop := by
  have e := physical_log.add_atTop Real.tendsto_log_atTop
  simpa using e

private def analytic_of_complex_slope {F : ℝ→ℝ} {g : ℂ→ℂ} {x : ℝ}
    (hg : AnalyticAt ℂ g (x:ℂ)) (hd : ∀ᶠ (t : ℝ) in 𝓝 x, HasDerivAt F (g (t:ℂ)).re t) : AnalyticAt ℝ F x := by
  obtain ⟨r,hr,hrg⟩ := Metric.nhds_basis_ball.mem_iff.1 hg.eventually_analyticAt
  have dg : DifferentiableOn ℂ g (Metric.ball (x:ℂ) r) := fun z hz => (hrg hz).differentiableAt.differentiableWithinAt
  obtain ⟨P,hP⟩ := dg.isExactOn_ball
  have pa : AnalyticAt ℂ P (x:ℂ) := DifferentiableOn.analyticAt (s := Metric.ball (x:ℂ) r)
    (fun z hz => (hP z hz).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds _ hr)
  have hB : ∀ᶠ t : ℝ in 𝓝 x, (t:ℂ) ∈ Metric.ball (x:ℂ) r :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hd.and hB)
  have dec (t : ℝ) (ht : t ∈ Metric.ball x s) : HasDerivAt (fun z : ℝ => F z-(P (z:ℂ)).re) 0 t := by
    obtain ⟨h1,h2⟩ := hsub ht
    apply (h1.sub (hP _ h2).real_of_complex).congr_deriv
    exact sub_self _
  obtain ⟨C,hC⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball x s).isPreconnected
    (fun t ht => (dec t ht).differentiableAt.differentiableWithinAt) (fun t ht => (dec t ht).deriv)
  apply (pa.re_ofReal.add (analyticAt_const (v := C))).congr
  filter_upwards [Metric.ball_mem_nhds x hs] with t ht
  change (P (t:ℂ)).re+C=F t
  linarith only [hC t ht]

private noncomputable def cDisc (z : ℂ) := (1+z)*(1-4*z)*(1+5*z)
private noncomputable def slopeC (z : ℂ) := (cDisc z⁻¹)^(-(1/2):ℂ) / (z*cPeriod z⁻¹)

private def slopeC_real {x : ℝ} (hx : 8<x) : slopeC (x:ℂ) = ((mirrorJ x⁻¹/x:ℝ):ℂ) := by
  have e : cDisc ((x:ℂ)⁻¹)=(mirrorDisc x⁻¹:ℂ) := by unfold cDisc mirrorDisc; push_cast; rfl
  unfold slopeC; rw [e,inverse_sqrt_complex (disc_pos (inv_region hx)),← Complex.ofReal_inv,complex_period_real (inv_region hx)]
  unfold mirrorJ; push_cast; ring

private def physical_analytic {x : ℝ} (hx : 8<x) : AnalyticAt ℝ physicalW x := by
  have tx := inv_region hx
  have nz : (x:ℂ)≠0 := by exact_mod_cast (show x≠0 by linarith)
  have ci : AnalyticAt ℂ (fun z : ℂ=>z⁻¹) x := analyticAt_id.inv nz
  have an : AnalyticAt ℂ cDisc ((x:ℂ)⁻¹) := by unfold cDisc; fun_prop
  have slit : cDisc ((x:ℂ)⁻¹) ∈ Complex.slitPlane := by
    rw [show cDisc ((x:ℂ)⁻¹)=(mirrorDisc x⁻¹:ℂ) by unfold cDisc mirrorDisc; push_cast; rfl]
    exact Complex.ofReal_mem_slitPlane.mpr (disc_pos tx)
  have ap : AnalyticAt ℂ cPeriod ((x:ℂ)⁻¹) := cperiod_analytic (by rw [← Complex.ofReal_inv]; simpa using abs_lt.mpr tx)
  have cp : cPeriod ((x:ℂ)⁻¹)≠0 := by
    rw [← Complex.ofReal_inv,complex_period_real tx]; exact_mod_cast (F_strict_pos tx).ne'
  apply analytic_of_complex_slope (g := slopeC) (((an.comp (f := fun z : ℂ => z⁻¹) ci).cpow analyticAt_const slit).div
    (analyticAt_id.mul (ap.comp (f := fun z : ℂ => z⁻¹) ci)) (mul_ne_zero nz cp))
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [slopeC_real ht,Complex.ofReal_re]; exact physical_d ht

private def mirror_integrand_lb {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/9)) : -1 ≤ mirrorInt t := by
  have R : t ∈ physicalRegion := physicalIcc ⟨ht.1.le,ht.2.le⟩
  have F := F_strict_pos R
  have D := disc_pos R
  have sq : √(mirrorDisc t) ≤ 1+t := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith [ht.1],?_⟩
    unfold mirrorDisc; nlinarith [sq_nonneg t,mul_nonneg (sq_nonneg t) ht.1.le]
  have K := (mul_le_mul_of_nonneg_right (F_bound R ht.1.le) (Real.sqrt_nonneg _)).trans (by simpa using sq)
  have bound : (1+t)⁻¹ ≤ mirrorJ t := inv_anti₀ (mul_pos F (Real.sqrt_pos.mpr D)) K
  rw [mirrorInt_val ht.1.ne']
  apply (le_div_iff₀ ht.1).mpr
  have aux : 1-t ≤ (1+t)⁻¹ := by
    rw [← one_div]; apply (le_div_iff₀ (by linarith [ht.1])).2; nlinarith [sq_nonneg t]
  linarith only [aux,bound]

private def physical_endpoint : physicalW 9 < Real.pi * Real.sqrt (11/15) := by
  have int : -(1/9:ℝ) ≤ mirrorPrimitive (1/9) := by
    have ht : (1/9:ℝ) ∈ physicalRegion := by norm_num [physicalRegion]
    have cnt : IntervalIntegrable mirrorInt volume 0 (1/9) := (mirrorInt_cont.mono (ordConnected_Ioo.uIcc_subset (show (0:ℝ) ∈ physicalRegion by norm_num [physicalRegion]) ht)).intervalIntegrable
    have e := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : 0≤(1/9:ℝ))
      (f := fun _ : ℝ => -(1:ℝ)) (intervalIntegrable_const) cnt (fun _ h => mirror_integrand_lb h)
    simpa [mirrorPrimitive] using e
  have hlog : Real.log 9 < 7/3 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<9)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : 0≤(7/3:ℝ)) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at h; linarith
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤11/15)
  have rt : 5/6 < √(11/15:ℝ) := by nlinarith [Real.sqrt_nonneg (11/15:ℝ)]
  have pr := mul_lt_mul_of_pos_right Real.pi_gt_three (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<11/15))
  unfold physicalW; rw [inv_eq_one_div]
  linarith

private noncomputable def mirrorX := tailInverse physicalW 9
private def physical_chart : TailChart physicalW 9 :=
  ⟨fun _ h => physical_analytic (lt_of_lt_of_le (by norm_num) h),fun _ h => physical_pos (lt_of_lt_of_le (by norm_num) h),physical_top⟩

private def mirrorX_speed {w : ℝ} (hw : physicalW 9 < w) :
    HasDerivAt mirrorX (mirrorX w * Real.sqrt (mirrorDisc (mirrorX w)⁻¹)*periodF (mirrorX w)⁻¹) w := by
  let x := mirrorX w
  have hx : 9<x := physical_chart.gt hw
  apply (physical_chart.d_inverse hw).congr_deriv
  change (deriv physicalW x)⁻¹=_
  rw [(physical_d (show 8<x by linarith)).deriv]
  unfold mirrorJ; simp [div_eq_mul_inv,x,mirrorX]; ring

private def schwarz_from_square {f U V : ℝ→ℝ} {x p : ℝ} (hf : AnalyticAt ℝ f x)
    (u1 : ∀ᶠ z in 𝓝 x, HasDerivAt U (V z) z) (u2 : HasDerivAt V p x)
    (hn : deriv f x ≠0) (hu : U x≠0)
    (hi : (fun z => (deriv f z)^2*U z)=ᶠ[𝓝 x] fun _=>1) :
    schwarzAt f x = -p/(2*U x)+(3/8)*(V x/U x)^2 := by
  let a := deriv f
  let b := deriv a
  let c := deriv b
  have near1 : (fun z=>2*a z*b z*U z+(a z)^2*V z)=ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [hf.eventually_analyticAt,u1,eventually_eventually_nhds.2 hi] with z h z1 ez
    change (fun t => (deriv f t)^2*U t)=ᶠ[𝓝 z] fun _=>1 at ez
    have aux := ez.deriv_eq
    rw [show deriv (fun t => (deriv f t)^2*U t) z = _ from ((h.deriv.differentiableAt.hasDerivAt.pow 2).mul z1).deriv,deriv_const] at aux
    simpa [a,b] using aux
  have e1 := near1.self_of_nhds
  have d := (((hf.deriv.differentiableAt.hasDerivAt.const_mul 2).mul hf.deriv.deriv.differentiableAt.hasDerivAt).mul u1.self_of_nhds).add
    ((hf.deriv.differentiableAt.hasDerivAt.pow 2).mul u2)
  have e2 := near1.deriv_eq
  rw [show deriv (fun z => 2*a z*b z*U z+(a z)^2*V z) x=_ from d.deriv,deriv_const] at e2
  change (2*a x*b x*U x+a x^2*V x)=0 at e1
  change (2*b x*b x+2*a x*c x)*U x+2*a x*b x*V x+
    (2*a x^1*b x*V x+a x^2*p)=0 at e2
  have a0 : a x≠0 := hn
  have red : 2*b x*U x+a x*V x=0 :=
    (mul_eq_zero.mp (show a x*(2*b x*U x+a x*V x)=0 by linear_combination e1)).resolve_left a0
  have ev : V x/U x = -(2*b x/a x) := by field_simp [a0,hu]; linear_combination red
  have ep : p/U x = 6*(b x/a x)^2-2*c x/a x := by
    field_simp [a0,hu]
    linear_combination e2 - (4*b x)*red
  change schwarz (a x) (b x) (c x)=_
  rw [show -p/(2*U x) = -(p/U x)/2 by ring,ep,ev]; unfold schwarz; ring

private def schwarz_product_simplify (K L Ld M F G H : ℝ) (hk : K≠0) (hf : F≠0)
    (h : K*(2*F*H-G^2)+L*F*G+M*F^2=0) :
    -(Ld*F^2+4*L*F*G+2*K*(G^2+F*H))/(2*(K*F^2))+
      (3/8)*((L*F^2+2*K*F*G)/(K*F^2))^2 =
      (M-Ld)/(2*K)+(3/8)*(L/K)^2 := by
  field_simp [hk,hf]; linear_combination -8*K*h

private def schwarz_inv {x : ℝ} (hx : x≠0) : schwarzAt (fun t : ℝ=>t⁻¹) x=0 := by
  change schwarz (deriv^[1] Inv.inv x) (deriv^[2] Inv.inv x) (deriv^[3] Inv.inv x)=0
  rw [iter_deriv_inv,iter_deriv_inv,iter_deriv_inv]
  norm_num [schwarz, zpow_neg, hx]; field_simp [hx] <;> ring

private noncomputable def wt (t : ℝ) := -Real.log t-mirrorPrimitive t

private def wt_phys : wt = physicalW ∘ (fun t : ℝ=>t⁻¹) := by
  funext t; simp [wt,physicalW,Real.log_inv]

private def wt_d {t : ℝ} (ht : t ∈ physicalRegion) (hp : 0<t) :
    HasDerivAt wt (-(mirrorJ t/t)) t := by
  apply ((Real.hasDerivAt_log hp.ne').neg.sub (primitive_d ht)).congr_deriv
  rw [mirrorInt_val hp.ne']; field_simp <;> ring

private def wt_schwarz (h3 : ∀ t x y : ℝ, thirdErr.value t x y=0) {t : ℝ}
    (ht : t ∈ physicalRegion) (hp : 0<t) :
    schwarzAt wt t=(abelM t-(2+12*t-228*t^2-400*t^3))/(2*abelK t)+(3/8)*(abelL t/abelK t)^2 := by
  let F := periodF
  let G := period1
  let H := period2
  let K := abelK
  let L := abelL
  let U := fun t => K t * F t^2
  let V := fun t => L t*F t^2+2*K t*F t*G t
  let Ld := 2+12*t-228*t^2-400*t^3
  let D := Ld*F t^2+4*L t*F t*G t+2*K t*(G t^2+F t*H t)
  have dF {s : ℝ} (hs : s ∈ physicalRegion) : HasDerivAt F (G s) s := meanFrame_deriv hs 0 aa
  have dG {s : ℝ} (hs : s ∈ physicalRegion) : HasDerivAt G (H s) s := meanFrame_deriv hs 1 fNum1
  have dU {s : ℝ} (hs : s ∈ physicalRegion) : HasDerivAt U (V s) s := by
    apply ((abelK_d s).mul ((dF hs).pow 2)).congr_deriv
    change L s*F s^2+K s*(2*F s^1*G s)=_; dsimp only [V]; ring
  have dV : HasDerivAt V D t := by
    apply (((abelL_d t).mul ((dF ht).pow 2)).add ((((abelK_d t).const_mul 2).mul (dF ht)).mul (dG ht))).congr_deriv
    change Ld*F t^2+L t*(2*F t^1*G t)+((2*L t*F t+2*K t*G t)*G t+2*K t*F t*H t)=_
    dsimp only [D]; ring
  have d : 8<t⁻¹ := by rw [lt_inv_comm₀ (by norm_num : (0:ℝ)<8) hp]; simpa [one_div] using ht.2
  have ana : AnalyticAt ℝ wt t := by rw [wt_phys]; exact (physical_analytic d).comp (f := fun z : ℝ=>z⁻¹) (analyticAt_id.inv hp.ne')
  have kp : 0<K t := mul_pos (sq_pos_of_pos hp) (disc_pos ht)
  have fp : 0<F t := F_strict_pos ht
  have nz : deriv wt t≠0 := by rw [(wt_d ht hp).deriv]; exact neg_ne_zero.mpr (div_ne_zero (inv_ne_zero (mul_ne_zero fp.ne' (Real.sqrt_pos.mpr (disc_pos ht)).ne')) hp.ne')
  have hi : ∀ᶠ s in 𝓝 t, deriv wt s^2*U s=1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,lt_mem_nhds hp] with s R S
    have np := F_strict_pos R; have ss := Real.sqrt_pos.mpr (disc_pos R)
    rw [(wt_d R S).deriv]; dsimp only [mirrorJ,U,K,F,abelK]
    rw [neg_sq,div_pow,inv_pow,mul_pow,Real.sq_sqrt (disc_pos R).le]
    field_simp [S.ne',np.ne',(disc_pos R).ne'] <;> ring
  have main := schwarz_from_square ana (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hs => dU hs)) dV nz (show U t≠0 by dsimp only [U]; positivity) hi
  rw [main]
  apply schwarz_product_simplify (K t) (L t) Ld (abelM t) (F t) (G t) (H t) kp.ne' fp.ne'
  exact main_first_integral h3 ht

private noncomputable def connectionX (x : ℝ) := (x^8-2*x^7+15*x^6-112*x^5+311*x^4-1386*x^3+2613*x^2+2340*x+2700) /
  (2*x^2*(x-4)^2*(x-3)^2*(x+1)^2*(x+5)^2)
private noncomputable def connectionB (x : ℝ) := (x^2+48*x+38912)/(2*(x-128)^2*(x+128)^2)

private def physical_conn_alg (x : ℝ) (hx : 8<x) :
    ((abelM x⁻¹-(2+12*x⁻¹-228*(x⁻¹)^2-400*(x⁻¹)^3))/(2*abelK x⁻¹)+
      (3/8)*(abelL x⁻¹/abelK x⁻¹)^2) * ((x^2)⁻¹)^2 = connectionX x := by
  have h0 : x≠0 := by linarith
  have h3 : 3*x⁻¹-1≠0 := by
    have e := (inv_region hx).2; linarith
  have K : abelK x⁻¹≠0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (disc_pos (inv_region hx)).ne'
  have hn1 : x-4≠0 := by linarith
  have hn2 : x-3≠0 := by linarith
  have hn3 : x+1≠0 := by linarith
  have hn4 : x+5≠0 := by linarith
  unfold abelM connectionX
  field_simp [h0,h3,K,hn1,hn2,hn3,hn4]
  unfold abelN abelK abelL mirrorDisc; field_simp [h0]; ring_nf
  have hn : 9-x*6+x^2 ≠ 0 := by rw [show 9-x*6+x^2=(x-3)^2 by ring]; exact pow_ne_zero _ hn2
  field_simp [hn] <;> ring

private def physical_schwarz (h3 : ∀ t x y : ℝ, thirdErr.value t x y=0) {x : ℝ} (hx : 8<x) :
    schwarzAt physicalW x=connectionX x := by
  have h0 : 0<x := by linarith
  have R := inv_region hx
  have ans : AnalyticAt ℝ wt x⁻¹ := by
    rw [wt_phys]; apply AnalyticAt.comp (f := fun t : ℝ=>t⁻¹) _ (analyticAt_id.inv (inv_ne_zero h0.ne'))
    rw [inv_inv]; exact physical_analytic hx
  have dn : deriv wt x⁻¹≠0 := by rw [(wt_d R (inv_pos.mpr h0)).deriv]; exact neg_ne_zero.mpr (div_ne_zero (inv_ne_zero (mul_ne_zero (F_strict_pos R).ne' (Real.sqrt_pos.mpr (disc_pos R)).ne')) (inv_ne_zero h0.ne'))
  have e : physicalW=wt ∘ (fun t : ℝ=>t⁻¹) := by rw [wt_phys]; funext z; simp
  rw [e,schwarzAt_comp (g := fun t : ℝ=>t⁻¹) (analyticAt_id.inv h0.ne') ans dn (by rw [deriv_inv]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h0.ne'))),
    schwarz_inv h0.ne',add_zero,deriv_inv,neg_sq,wt_schwarz h3 R (inv_pos.mpr h0)]
  exact physical_conn_alg x hx

private def ZnExpr.vadd (a b : ZnExpr) (x y : ℝ) : (a+b).val x y=a.val x y+b.val x y := rfl
private def ZnExpr.vsub (a b : ZnExpr) (x y : ℝ) : (a-b).val x y=a.val x y-b.val x y := by change _ + -_ = _; ring
private def ZnExpr.vmul (a b : ZnExpr) (x y : ℝ) : (a*b).val x y=a.val x y*b.val x y := rfl
private def ZnExpr.vneg (a : ZnExpr) (x y : ℝ) : (-a).val x y= -a.val x y := rfl
private def ZnExpr.vpow (a : ZnExpr) (n : ℕ) (x y : ℝ) : (a^n).val x y=a.val x y^n := rfl
private def ZnExpr.vnat (n : ℕ) (x y : ℝ) : (OfNat.ofNat n : ZnExpr).val x y=(n:ℝ) := by change ((n:ℤ):ℝ)=_; simp
private def zn_along_x (e : ZnExpr) (x y : ℝ) : HasDerivAt (fun z=>e.val z y) ((e.dif false).val x y) x := by
  simpa using e.derivative (hasDerivAt_id x) (hasDerivAt_const x y)
private def zn_along_y (e : ZnExpr) (x y : ℝ) : HasDerivAt (fun z=>e.val x z) ((e.dif true).val x y) y := by
  simpa using e.derivative (hasDerivAt_const y x) (hasDerivAt_id y)

private def connX_val (x y : ℝ) :
    (connNum .x).val x y/(connDen .x).val x y=connectionX x ∧
    (connNum .y).val x y/(connDen .y).val x y=connectionX y := by
  simp only [connectionX,connNum,connDen,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
private def connB_val (x y : ℝ) :
    (bNum .x).val x y/(bDen .x).val x y=connectionB x ∧
    (bNum .y).val x y/(bDen .y).val x y=connectionB y := by
  simp only [connectionB,bNum,bDen,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num

private def connX_den (x y : ℝ) : (9<x → (connDen .x).val x y≠0) ∧ (9<y → (connDen .y).val x y≠0) := by
  constructor <;> intro h <;> simp only [connDen,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vnat,ZnExpr.val] <;> norm_num <;> (repeat' apply And.intro) <;> linarith
private def connB_den (x y : ℝ) : (128<x → (bDen .x).val x y≠0) ∧ (128<y → (bDen .y).val x y≠0) := by
  constructor <;> intro h <;> simp only [bDen,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vnat,ZnExpr.val] <;> norm_num <;> (repeat' apply And.intro) <;> linarith

/- The quartic cover has four branches with exponents 1, 3, 5 and 15. The degree-eleven correspondence relates two values of the physical parameter, and the doubling correspondence identifies the theta branch. -/

private def CoverData : List (List ℤ) := [
  [33991928161, 122147314392, 824743329524, 1280938183016, 809127264034, -300760682808, 241710364644, -1000679693832, 440099169967, 295873517808, -279417336856, 23897692048, 63044770396, -38430228976, 10592086376, -891445904, -418038833, 159768504, -17286364, -2236536, 860834, -98392, 4276, 24, 1],
  [-18068162, -3439163223, -9398505144, -23684855595, -15684959254, 6137146727, 7793228096, 1940724891, -5052167764, 1410695546, 81149456, 414046386, -636156780, 342529934, -81285120, 1851510, 3486966, -847731, 103272, -7831, -94, 91, 0, -1, 0],
  [371139, 2861604, 50984421, 91706148, 84400831, -27523196, -85809284, 41486220, 17659324, -26187500, 15297546, -6007780, 1377440, -49380, -37340, -2252, 2529, 40, -79, 0, 1, 0, 0, 0, 0],
  [-98, 20361, 31310, -111796, -101550, 134486, 69200, -65925, -14850, 13925, 1170, -1350, -30, 60, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def CoverP := tabExpr CoverData 24 4
private def CoverE := schwarzExpr CoverP (connNum .x) (connDen .x) (bNum .y) (bDen .y)

private def ElevenData : List (List ℤ) := [
  [9042800765625, 7957664673750, 4167458462475, 568791920070, -10758939939, -46188996282, 12804249348, -1247299944, 59554990, -330484, 15213, -22, 1],
  [7957664673750, 27331572191175, 4896151367580, -3812018645061, 307248706710, -166592010717, -17483239158, 72846290, 321080914, -11439450, 42328, 2387, 0],
  [4167458462475, 4896151367580, 2298954640455, -5092318731852, -116379187749, 93011583852, 62219745379, 6790574120, -463359512, -22227964, 797962, 2024, 0],
  [568791920070, -3812018645061, -5092318731852, -296794458873, 780887098002, 212556810301, -35629448426, -10725303622, -568479318, 35177912, 654016, -5665, 0],
  [-10758939939, 307248706710, -116379187749, 780887098002, 67390728746, -66034957296, -30035522044, 4110966992, 949720376, 9664402, -603823, -2618, 0],
  [-46188996282, -166592010717, 93011583852, 212556810301, -66034957296, -37609156288, 11047949748, 1619151666, -343671130, -30674083, -9636, 3377, 0],
  [12804249348, -17483239158, 62219745379, -35629448426, -30035522044, 11047949748, 2839271358, -1108441664, -1827804, 15027474, 264143, 506, 0],
  [-1247299944, 72846290, 6790574120, -10725303622, 4110966992, 1619151666, -1108441664, 58100900, 37351292, -3016772, -213972, -638, 0],
  [59554990, 321080914, -463359512, -568479318, 949720376, -343671130, -1827804, 37351292, -8253355, 35112, 79464, -22, 0],
  [-330484, -11439450, -22227964, 35177912, 9664402, -30674083, 15027474, -3016772, 35112, 109197, -14608, 44, 0],
  [15213, 42328, 797962, 654016, -603823, -9636, 264143, -213972, 79464, -14608, 1155, 0, 0],
  [-22, 2387, 2024, -5665, -2618, 3377, 506, -638, -22, 44, 0, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def ElevenP := tabExpr ElevenData 12 12
private def ElevenE := schwarzExpr ElevenP (connNum .x) (connDen .x) (connNum .y) (connDen .y)

private def DoubleData : List (List ℤ) := [
  [-365760893805666376328739819622400, 8467616005068748060092388474880, -92351435014301780002639781888, 44804304058625953143545856, 3443197620274945115904, -2283860392398080512, -651042685302368, -14294848, -1],
  [8467616005068748060092388474880, -36103252722877811325227226880, 207365746955016008626464464, -1160249209236877224100256, 428035737810043960111, 39666468410187120, 9950433725185, -1169200, 0],
  [-92351435014301780002639781888, 207365746955016008626464464, 3102507224292979058358529, 1889911955955230571216, -7424096916648809984, 670020151275664, -43524119696, 14033, 0],
  [44804304058625953143545856, -1160249209236877224100256, 1889911955955230571216, 40273762046921123489, 14316182460175712, -11750658519761, 45405696, 96, 0],
  [3443197620274945115904, 428035737810043960111, -7424096916648809984, 14316182460175712, 94132819562496, 45606559296, -17424, -1, 0],
  [-2283860392398080512, 39666468410187120, 670020151275664, -11750658519761, 45606559296, -42581759, -144, 0, 0],
  [-651042685302368, 9950433725185, -43524119696, 45405696, -17424, -144, 1, 0, 0],
  [-14294848, -1169200, 14033, 96, -1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def DoubleP := tabExpr DoubleData 8 8
private def DoubleE := schwarzExpr DoubleP (bNum .x) (bDen .x) (bNum .y) (bDen .y)

/- The first and third elementary symmetric functions of the four roots are invariant under theta inversion. -/

open Polynomial Set
private def topZn : List ℤ→ZnExpr
  | []=>1 | h::l=>ZnExpr.x*topZn l+.num h
private noncomputable def topPoly : List ℤ→ℝ[X]
  | []=>1 | h::l=>X*topPoly l+C (h:ℝ)
private def top_degree (l : List ℤ) : (topPoly l).natDegree=l.length ∧ topPoly l≠0 := by
  induction l with
  | nil => simp [topPoly]
  | cons h l ih =>
    have deg : (topPoly (h::l)).natDegree=l.length+1 := by
      simp only [topPoly,natDegree_add_C,natDegree_X_mul ih.2,ih.1]
    refine ⟨deg,fun e=>?_⟩; rw [e,natDegree_zero] at deg; omega

private def top_eval (l : List ℤ) (x y : ℝ) : (topZn l).val x y=(topPoly l).eval x := by
  induction l with
  | nil => simp only [topPoly,eval_one]; change ((1:ℤ):ℝ)=1; norm_num
  | cons h l ih => simp only [topPoly,topZn,eval_add,eval_mul,eval_X,eval_C]; change x*(topZn l).val x y+_= _; rw [ih]; rfl
private def coeffRow0 : List ℤ := [33991928161, 122147314392, 824743329524, 1280938183016, 809127264034, -300760682808, 241710364644, -1000679693832, 440099169967, 295873517808, -279417336856, 23897692048, 63044770396, -38430228976, 10592086376, -891445904, -418038833, 159768504, -17286364, -2236536, 860834, -98392, 4276, 24]
private def coeffRow1 : List ℤ := [18068162, 3439163223, 9398505144, 23684855595, 15684959254, -6137146727, -7793228096, -1940724891, 5052167764, -1410695546, -81149456, -414046386, 636156780, -342529934, 81285120, -1851510, -3486966, 847731, -103272, 7831, 94, -91, 0]
private def coeffRow2 : List ℤ := [371139, 2861604, 50984421, 91706148, 84400831, -27523196, -85809284, 41486220, 17659324, -26187500, 15297546, -6007780, 1377440, -49380, -37340, -2252, 2529, 40, -79, 0]
private def coeffRow3 : List ℤ := [98, -20361, -31310, 111796, 101550, -134486, -69200, 65925, 14850, -13925, -1170, 1350, 30, -60, 0]
private def quarticErr := (CoverP 0 0) -
  ((((ZnExpr.y-topZn coeffRow3)*ZnExpr.y+topZn coeffRow2)*ZnExpr.y-topZn coeffRow1)*ZnExpr.y+topZn coeffRow0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private def quarticCheck : znZeroTest quarticErr=true := by decide +kernel

private def quartic_eval (x y : ℝ) : (CoverP 0 0).val x y =
    (((y-(topPoly coeffRow3).eval x)*y+(topPoly coeffRow2).eval x)*y-(topPoly coeffRow1).eval x)*y+(topPoly coeffRow0).eval x := by
  have e := znZero_sound _ quarticCheck x y
  simp only [quarticErr,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vmul,top_eval] at e; exact sub_eq_zero.mp e

private noncomputable def oneTrace (a b c d : ℝ) (k : Bool) : ℝ :=
  if k then a*b*c+a*b*d+a*c*d+b*c*d else a+b+c+d
private noncomputable def thetaTrace (k : Bool) (w : ℝ) :=
  oneTrace (thetaLevel w) (thetaLevel (3*w)) (thetaLevel (5*w)) (thetaLevel (15*w)) k
private noncomputable def tracesPoly (k : Bool) := if k then topPoly coeffRow1 else topPoly coeffRow3

private def four_roots (A B C D a b c d : ℝ)
    (p : ℝ→ℝ) (form : ∀ y,p y=(((y-A)*y+B)*y-C)*y+D)
    (ha : p a=0) (hb : p b=0) (hc : p c=0) (hd : p d=0)
    (ab : b≠a) (ac : c≠a) (ad : d≠a) (bc : c≠b) (bd : d≠b) (cd : d≠c) :
    A=a+b+c+d ∧ C=a*b*c+a*b*d+a*c*d+b*c*d := by
  let Q := fun y=>(y^2+(a-A)*y+(B+a*(a-A)))*y+a*(B+a*(a-A))-C
  let R := fun y=>y^2+(a+b-A)*y+(B+a*(a-A)+b*(a+b-A))
  have q {z : ℝ} (h : p z=0) (n : z≠a) : Q z=0 := by
    apply (mul_eq_zero.mp (show (z-a)*Q z=0 by dsimp [Q]; rw [form] at h ha; linear_combination h-ha)).resolve_left (sub_ne_zero.mpr n)
  have r {z : ℝ} (h : Q z=0) (n : z≠b) : R z=0 := by
    have h1 := q hb ab
    exact (mul_eq_zero.mp (show (z-b)*R z=0 by dsimp [Q] at h h1; dsimp [R]; linear_combination h-h1)).resolve_left (sub_ne_zero.mpr n)
  have v := q hb ab
  have j := r (q hc ac) bc
  have k := r (q hd ad) bd
  have z := (mul_eq_zero.mp (show (d-c)*(d+c+a+b-A)=0 by dsimp [R] at j k; linear_combination k-j)).resolve_left (sub_ne_zero.mpr cd)
  have e : A=a+b+c+d := by linarith only [z]
  refine ⟨e,?_⟩
  dsimp [Q] at v; dsimp [R] at j; rw [e] at v j; linear_combination -v + (a+b)*j

private def theta_trace_analytic (k : Bool) : AnalyticOnNhd ℝ (thetaTrace k) (Ioi 0) := by
  intro w hw; have hp : 0<w := hw
  have a {z : ℝ} (hz : 0<z) : AnalyticAt ℝ thetaLevel z :=
    (thetaB_analytic (div_pos hz Real.pi_pos)).comp (f := fun t : ℝ=>t/Real.pi) analyticAt_id.div_const
  have b (m : ℝ) (hm : 0 < m) : AnalyticAt ℝ (fun t=>thetaLevel (m*t)) w :=
    (a (mul_pos hm hp)).comp (f := fun t : ℝ=>m*t) (analyticAt_const.mul analyticAt_id)
  have A := a hp
  have B := b 3 (by norm_num)
  have C := b 5 (by norm_num)
  have D := b 15 (by norm_num)
  cases k
  · exact ((A.add B).add C).add D
  · exact ((((A.mul B).mul C).add ((A.mul B).mul D)).add ((A.mul C).mul D)).add ((B.mul C).mul D)

private def theta_trace_sym (k : Bool) (w : ℝ) (hw : 0<w) : thetaTrace k (Real.pi^2/15/w)=thetaTrace k w := by
  have swap (a b : ℝ) (hb : 0<b) (hm : a*b=15) : thetaLevel (a*(Real.pi^2/15/w))=thetaLevel (b*w) := by
    unfold thetaLevel
    rw [show a*(Real.pi^2/15/w)/Real.pi=1/(b*w/Real.pi) by field_simp [Real.pi_ne_zero,hw.ne',hb.ne']; linear_combination hm]
    exact thetaB_inversion (div_pos (mul_pos hb hw) Real.pi_pos)
  have I := swap 1 15 (by norm_num) (by norm_num)
  have J := swap 3 5 (by norm_num) (by norm_num)
  have K := swap 5 3 (by norm_num) (by norm_num)
  have L := swap 15 1 (by norm_num) (by norm_num)
  simp only [one_mul] at I L
  unfold thetaTrace; rw [I,J,K,L]; cases k <;> dsimp [oneTrace] <;> ring

private def cover_local_equations {W X : ℝ→ℝ} (H : LogCoordinate connectionX W)
    (xt : Tendsto X atTop atTop) (xw : (W ∘ X)=ᶠ[atTop] id)
    (b1 : CurveBranch (CoverP 0 0) 1) (b3 : CurveBranch (CoverP 0 0) 3)
    (b5 : CurveBranch (CoverP 0 0) 5) (b15 : CurveBranch (CoverP 0 0) 15)
    (b11 : CurveBranch (ElevenP 0 0) 11) (b2 : CurveBranch (DoubleP 0 0) 2)
    (gc : ∀ i j,i+j≤2 → checkGrad CoverP i j=true) (ge : ∀ i j,i+j≤2 → checkGrad ElevenP i j=true)
    (gd : ∀ i j,i+j≤2 → checkGrad DoubleP i j=true)
    (hc : ∀ x y : ℝ,(CoverP 0 0).val x y=0 → CoverE.val x y=0)
    (he : ∀ x y : ℝ,(ElevenP 0 0).val x y=0 → ElevenE.val x y=0)
    (hd : ∀ x y : ℝ,(DoubleP 0 0).val x y=0 → DoubleE.val x y=0)
    (wt : weightCheck 2 18 (DoubleP 0 0).terms=true)
    (sm : ((curveFace (DoubleP 0 0) 2 18).dif true).val (0:ℤ) 1≠0)
    (th : ∀ y : ℝ,0<y → (DoubleP 0 0).val (thetaB y) (thetaB (2*y))=0) :
    (∀ i, thetaTrace i=ᶠ[atTop] fun w=>(tracesPoly i).eval (X w)) ∧
    (∀ᶠ w in atTop,(ElevenP 0 0).val (X w) (X (11*w))=0) := by
  have nx : ∀ᶠ x in atTop,∀ y : ℝ,(connDen .x).val x y≠0 := by
    filter_upwards [eventually_gt_atTop 9] with x hx y using (connX_den x y).1 hx
  have ny : ∀ᶠ y in atTop,∀ x : ℝ,(connDen .y).val x y≠0 := by
    filter_upwards [eventually_gt_atTop 9] with y hy x using (connX_den x y).2 hy
  have mx : ∀ᶠ x in atTop,∀ y : ℝ,(bDen .x).val x y≠0 := by
    filter_upwards [eventually_gt_atTop 128] with x hx y using (connB_den x y).1 hx
  have my : ∀ᶠ y in atTop,∀ x : ℝ,(bDen .y).val x y≠0 := by
    filter_upwards [eventually_gt_atTop 128] with y hy x using (connB_den x y).2 hy
  have C {d : ℕ} (b : CurveBranch (CoverP 0 0) d) : Correspondence connectionX connectionB b.branch d :=
    curve_correspondence CoverP _ _ _ _ _ _ b gc hc (fun x y=>(connX_val x y).1) (fun x y=>(connB_val x y).2) nx my
  have D := curve_correspondence DoubleP _ _ _ _ _ _ b2 gd hd (fun x y=>(connB_val x y).1) (fun x y=>(connB_val x y).2) mx my
  have E := curve_correspondence ElevenP _ _ _ _ _ _ b11 ge he (fun x y=>(connX_val x y).1) (fun x y=>(connX_val x y).2) nx ny
  obtain ⟨V,J⟩ := next_coordinate H (C b1)
  have T := level_identified J b2 D wt sm (by
    intro w hw; unfold thetaLevel; rw [show 2*w/Real.pi=2*(w/Real.pi) by ring]; exact th _ (div_pos hw Real.pi_pos))
  have roots {d : ℕ} (dp : 0<d) (b : CurveBranch (CoverP 0 0) d) :
      ∀ᶠ w in atTop,(CoverP 0 0).val (X w) (thetaLevel ((d:ℝ)*w))=0 := by
    filter_upwards [xt.eventually b.root,recognized_cover dp H J (C b) xt xw T] with w z e
    change b.branch (X w)=_ at e; rw [← e]; exact z
  have values (d : ℝ) (dp : 0<d) : ∀ᶠ w in atTop,V (thetaLevel (d*w))=d*w :=
    (tendsto_id.const_mul_atTop dp).eventually T
  constructor
  · intro i
    filter_upwards [roots (by decide) b1,roots (by decide) b3,roots (by decide) b5,roots (by decide) b15,
      values 1 (by norm_num),values 3 (by norm_num),values 5 (by norm_num),values 15 (by norm_num),eventually_gt_atTop (0:ℝ)] with w a b c d A B C' D' wp
    norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul] at a b c d A
    have z := four_roots _ _ _ _ _ _ _ _ _ (quartic_eval (X w)) a b c d
      (by intro e; rw [e,A] at B; linarith) (by intro e; rw [e,A] at C'; linarith)
      (by intro e; rw [e,A] at D'; linarith) (by intro e; rw [e,B] at C'; linarith)
      (by intro e; rw [e,B] at D'; linarith) (by intro e; rw [e,C'] at D'; linarith)
    cases i
    · exact z.1.symm
    · exact z.2.symm
  · filter_upwards [xt.eventually b11.root,recognized_self (by decide) H E xt xw] with w z e
    change b11.branch (X w)=X (11*w) at e; rw [← e]; exact z

/- The degree-eleven equation on the diagonal has precisely one root above 9. The first and second partial derivatives at that root determine the curvature. -/

private def ZnExpr.diagonal : ZnExpr→ZnExpr
  | .num k=>.num k | .x=>.x | .y=>.x | .neg p=> -(p.diagonal)
  | .add p q=>p.diagonal+q.diagonal | .mul p q=>p.diagonal*q.diagonal | .pwr p n=>p.diagonal^n
private def diagonal_val (p : ZnExpr) (x y : ℝ) : p.diagonal.val x y=p.val x x := by
  induction p <;> simp_all only [ZnExpr.diagonal,ZnExpr.val,ZnExpr.vneg,ZnExpr.vadd,ZnExpr.vmul,ZnExpr.vpow]

private def diagRest (x : ZnExpr) :=
  let h := x-9
  h^2*(x-3)^2*(x+3)^2*(x+5)^2*(x+45)*((x-5)^2+8)*(x^2+2*x+3)^2*
    (h^3+14*h^2+120*h+400)*(h^3+24*h^2+188*h+476)
private def diagErr := (ElevenP 0 0).diagonal+(ZnExpr.x-15)*diagRest .x
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private def diagCheck : znZeroTest diagErr=true := by decide +kernel
private def isolated_fifteen {x : ℝ} (hx : 9<x) (he : (ElevenP 0 0).val x x=0) : x=15 := by
  have t := znZero_sound _ diagCheck x 0
  rw [diagErr,ZnExpr.vadd,diagonal_val,he,zero_add,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vnat] at t
  have hp : 0<(diagRest .x).val x (0:ℝ) := by
    simp only [diagRest,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val,Nat.cast_ofNat]
    have p : 0<x-9 := by linarith
    have q : 0<x-3 := by linarith
    have r : 0<x := by linarith
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right hp.ne')

private def gradInt (i j : ℕ) := (ElevenP i j).val (15:ℤ) 15
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private def cmGradCheck : gradInt 1 0= -715574327413954314240000 ∧ gradInt 0 1= -715574327413954314240000 ∧
    gradInt 2 0-2*gradInt 1 1+gradInt 0 2=139049102258847940608000 := by decide +kernel

private def curve_param (P : ℕ→ℕ→ZnExpr) (i j : ℕ) (h : checkGrad P i j=true)
    {f g : ℝ→ℝ} {x p q : ℝ} (F : HasDerivAt f p x) (G : HasDerivAt g q x) :
    HasDerivAt (fun z=>(P i j).val (f z) (g z)) ((P (i+1) j).val (f x) (g x)*p+(P i (j+1)).val (f x) (g x)*q) x := by
  have test : znZeroTest ((P i j).dif false-P (i+1) j)=true ∧ znZeroTest ((P i j).dif true-P i (j+1))=true := by
    simpa only [checkGrad,Bool.and_eq_true] using h
  have a := sub_eq_zero.mp (show ((P i j).dif false).val (f x) (g x)-(P (i+1) j).val (f x) (g x)=0 by
    rw [← ZnExpr.vsub]; exact znZero_sound _ test.1 _ _)
  have b := sub_eq_zero.mp (show ((P i j).dif true).val (f x) (g x)-(P i (j+1)).val (f x) (g x)=0 by
    rw [← ZnExpr.vsub]; exact znZero_sound _ test.2 _ _)
  simpa only [a,b] using (P i j).derivative F G

private def curve_param_second (P : ℕ→ℕ→ZnExpr) (h : ∀ i j,i+j≤2→checkGrad P i j=true)
    {f g : ℝ→ℝ} {w : ℝ} (F : AnalyticAt ℝ f w) (G : AnalyticAt ℝ g w)
    (zero : (fun z=>(P 0 0).val (f z) (g z))=ᶠ[𝓝 w] fun _=>0) :
    let E := fun i j=>(P i j).val (f w) (g w)
    E 2 0*(deriv f w)^2+2*E 1 1*deriv f w*deriv g w+E 0 2*(deriv g w)^2+
      E 1 0*deriv (deriv f) w+E 0 1*deriv (deriv g) w=0 := by
  let E := fun i j z=>(P i j).val (f z) (g z)
  have dz : (fun z=>E 1 0 z*deriv f z+E 0 1 z*deriv g z)=ᶠ[𝓝 w] fun _=>0 := by
    filter_upwards [F.eventually_analyticAt,G.eventually_analyticAt,eventually_eventually_nhds.2 zero] with z ff gg eq
    exact deriv_zero_germ eq (curve_param P 0 0 (h 0 0 (by decide +kernel)) ff.differentiableAt.hasDerivAt gg.differentiableAt.hasDerivAt)
  have e (i j : ℕ) (ij : i+j≤2) := curve_param P i j (h i j ij) F.differentiableAt.hasDerivAt G.differentiableAt.hasDerivAt
  have phi := deriv_zero_germ dz (((e 1 0 (by decide +kernel)).mul F.deriv.differentiableAt.hasDerivAt).add
    ((e 0 1 (by decide +kernel)).mul G.deriv.differentiableAt.hasDerivAt))
  dsimp only at phi ⊢; linear_combination phi

private def inversion_curvature (H : ∀ i j,i+j≤2→checkGrad ElevenP i j=true)
    {X : ℝ→ℝ} {w : ℝ} (wp : 0<w) (ha : AnalyticAt ℝ X w) (x9 : 9<X w)
    (hz : (fun z=>(ElevenP 0 0).val (X (w^2/z)) (X z))=ᶠ[𝓝 w] fun _=>0) :
    X w=15 ∧ deriv (deriv X) w + deriv X w/w = (171/1760)*(deriv X w)^2 := by
  let I := fun z : ℝ=>w^2/z
  have fixI : I w=w := by dsimp [I]; field_simp
  have root := hz.self_of_nhds
  change (ElevenP 0 0).val (X (I w)) (X w)=0 at root
  rw [fixI] at root; have x15 := isolated_fifteen x9 root
  let B := X ∘ I
  have aa : AnalyticAt ℝ I w := analyticAt_const.div analyticAt_id wp.ne'
  have xx : AnalyticAt ℝ X (I w) := by rw [fixI]; exact ha
  have f := curve_param_second ElevenP H (xx.comp (f := I) aa) ha hz
  let J := fun z : ℝ=> -(w^2/z^2)
  have di {z : ℝ} (z0 : z≠0) : HasDerivAt I (J z) z := by
    apply ((hasDerivAt_const z (w^2)).div (hasDerivAt_id z) z0).congr_deriv
    dsimp only [J,id]; ring
  have jv : J w= -1 := by dsimp [J]; field_simp
  have jD : HasDerivAt J (2/w) w := by
    apply (((hasDerivAt_const w (w^2)).div ((hasDerivAt_id w).pow 2) (pow_ne_zero _ wp.ne')).neg).congr_deriv
    simp only [Pi.pow_apply,id_eq]; field_simp; ring
  have D := xx.differentiableAt.hasDerivAt.comp w (di wp.ne')
  have dB : deriv B w= -deriv X w := by rw [D.deriv,fixI,jv,mul_neg_one]
  have germ : deriv B=ᶠ[𝓝 w] fun z=>deriv X (I z)*J z := by
    filter_upwards [aa.continuousAt.tendsto.eventually xx.eventually_analyticAt,lt_mem_nhds wp] with z hx zp
    exact (hx.differentiableAt.hasDerivAt.comp z (di zp.ne')).deriv
  have dd := ((xx.deriv.differentiableAt.hasDerivAt.comp w (di wp.ne')).mul jD).deriv
  have d2 : deriv (deriv B) w=deriv (deriv X) w+2*deriv X w/w := by
    rw [germ.deriv_eq]; change deriv ((deriv X ∘ I)*J) w = _
    rw [dd]; simp only [Function.comp_apply,fixI,jv]; ring
  change (ElevenP 2 0).val (X (I w)) (X w)*(deriv B w)^2+2*(ElevenP 1 1).val (X (I w)) (X w)*deriv B w*deriv X w+
    (ElevenP 0 2).val (X (I w)) (X w)*(deriv X w)^2+(ElevenP 1 0).val (X (I w)) (X w)*deriv (deriv B) w+
    (ElevenP 0 1).val (X (I w)) (X w)*deriv (deriv X) w=0 at f
  rw [fixI,x15,dB,d2] at f
  have ev (i j : ℕ) : (ElevenP i j).val (15:ℝ) 15=(gradInt i j:ℝ) := by simpa [gradInt] using ((ElevenP i j).cast_val 15 15).symm
  simp only [ev,cmGradCheck.1,cmGradCheck.2.1,Int.cast_neg,Int.cast_ofNat] at f
  have hs : (gradInt 2 0:ℝ)-2*(gradInt 1 1:ℝ)+(gradInt 0 2:ℝ)=139049102258847940608000 := by exact_mod_cast cmGradCheck.2.2
  refine ⟨x15,?_⟩; linear_combination (-f+(deriv X w)^2*hs)/1431148654827908628480000

noncomputable def speedFactor (x : ℝ) : ℝ :=
  Real.sqrt ((x+1)*(x-4)*(x+5)/x)

def speed_at_fifteen : speedFactor 15 = 8 * Real.sqrt (11/3) := by
  unfold speedFactor
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

def speed_deriv : HasDerivAt speedFactor (speedFactor 15 * (361/5280)) 15 := by
  have hd : HasDerivAt (fun x : ℝ => (x+1)*(x-4)*(x+5)/x) (1444/45) 15 := by
    have z := hasDerivAt_id (15:ℝ)
    have g := (((z.add_const 1).mul (z.sub_const 4)).mul (z.add_const 5)).div z (by norm_num)
    norm_num [id, Pi.mul_apply, Pi.div_apply] at g
    exact g
  have hh := hd.sqrt (by norm_num : (15+1)*(15-4)*(15+5)/(15:ℝ) ≠ 0)
  change HasDerivAt (fun x : ℝ => Real.sqrt ((x+1)*(x-4)*(x+5)/x)) _ _
  convert hh using 1
  have hs : (speedFactor 15)^2 = 704/3 := by rw [speed_at_fifteen, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change speedFactor 15 * _ = _ / (2 * speedFactor 15)
  have hp : 0 < speedFactor 15 := by rw [speed_at_fifteen]; positivity
  field_simp; nlinarith

def transverse_at_target (F G Fd : ℝ)
    (h : (10528/1125)*G + (6332/16875)*F - (53152/253125)*Fd = 0) :
    39480*G + 7321*F = 5738*F + (13288/15)*Fd := by linarith

def curvature_value (F Fd : ℝ)
    (h : (171/880)/2 * (speedFactor 15 * F) -
      (speedFactor 15 * (361/5280) * F - speedFactor 15 / 225 * Fd) =
        1/(Real.pi * Real.sqrt (11/15))) :
    5738*F + (13288/15)*Fd = 6795*Real.sqrt 5 / Real.pi := by
  rw [speed_at_fifteen] at h
  have h0 : 0 < Real.sqrt (11/15) := Real.sqrt_pos.2 (by norm_num)
  have h1 : 0 < Real.sqrt (11/3) := Real.sqrt_pos.2 (by norm_num)
  have hc : Real.sqrt (11/3) = Real.sqrt (11/15) * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs : (Real.sqrt (11/3))^2 = 11/3 := Real.sq_sqrt (by norm_num)
  have goal : (5738*F + (13288/15)*Fd) * Real.pi = 6795*Real.sqrt 5 := by
    have h2 := (eq_div_iff (mul_ne_zero Real.pi_ne_zero h0.ne')).mp h
    have hsprod : Real.sqrt 5 * Real.sqrt (11/15) * Real.sqrt (11/3) = 11/3 := by
      rw [mul_comm (Real.sqrt 5) _, ← hc, ← sq, hs]
    calc
      _ = (8 * ((171/880)/2*F - (361/5280)*F + Fd/225) * Real.pi * 6795) * (11/3) := by ring
      _ = (8 * ((171/880)/2*F - (361/5280)*F + Fd/225) * Real.pi * 6795) *
          (Real.sqrt 5 * Real.sqrt (11/15) * Real.sqrt (11/3)) := by rw [hsprod]
      _ = 6795 * Real.sqrt 5 := by linear_combination 6795 * Real.sqrt 5 * h2
  exact (eq_div_iff Real.pi_ne_zero).2 goal

private def speed_equal (x : ℝ) (hx : 9<x) : x*Real.sqrt (mirrorDisc x⁻¹)=speedFactor x := by
  have xp : 0<x := by linarith
  have d := disc_pos (inv_region (show 8<x by linarith))
  apply (sq_eq_sq₀ (mul_nonneg xp.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  have hp : 0<x-4 := by linarith
  rw [mul_pow,Real.sq_sqrt d.le,Real.sq_sqrt (by positivity)]
  unfold mirrorDisc; field_simp <;> ring

private noncomputable def speedPeriod (x : ℝ) := speedFactor x * periodF x⁻¹
private def physical_speed (w : ℝ) (hw : physicalW 9<w) : HasDerivAt mirrorX (speedPeriod (mirrorX w)) w := by
  have t := mirrorX_speed hw
  rwa [speed_equal (mirrorX w) (physical_chart.gt hw)] at t

private def physical_speed_deriv : HasDerivAt speedPeriod
    (speedFactor 15*(361/5280)*periodF (1/15) - speedFactor 15/225*period1 (1/15)) 15 := by
  have p : (1/15:ℝ) ∈ physicalRegion := by constructor <;> norm_num
  have f : HasDerivAt periodF (period1 (1/15)) ((15:ℝ)⁻¹) := by
    rw [inv_eq_one_div]; exact meanFrame_deriv p 0 aa
  apply (speed_deriv.mul (f.comp 15 (hasDerivAt_inv (by norm_num : (15:ℝ)≠0)))).congr_deriv
  change speedFactor 15*(361/5280)*periodF (15:ℝ)⁻¹+speedFactor 15*(period1 (1/15)*_)=_
  rw [inv_eq_one_div]; ring

private def cm_period_value (hr : ∀ t x y : ℝ,resErr.value t x y=0)
    (gr : ∀ i j,i+j≤2→checkGrad ElevenP i j=true)
    (dim : dimCheck (ElevenP 0 0).terms 12 12=true)
    (loc : (∀ i,thetaTrace i=ᶠ[atTop] fun w=>(tracesPoly i).eval (mirrorX w)) ∧
      (∀ᶠ w in atTop,(ElevenP 0 0).val (mirrorX w) (mirrorX (11*w))=0)) :
    39480*periodG (1/15)+7321*periodF (1/15)=6795*Real.sqrt 5/Real.pi := by
  let w := Real.pi*Real.sqrt (11/15)
  let k := Real.pi^2/15
  have wp : 0<w := by dsimp [w]; positivity
  have kp : 0<k := by dsimp [k]; positivity
  have w2 : w^2=11*k := by dsimp [k,w]; rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
  have wa : physicalW 9<w := physical_endpoint
  have cont : ContinuousAt (fun z : ℝ=>w^2/z) w := continuousAt_const.div continuousAt_id wp.ne'
  have fixpt : w^2/w=w := by field_simp
  have nb : ∀ᶠ t in 𝓝 w, physicalW 9<w^2/t :=
    cont.tendsto.eventually (lt_mem_nhds (show physicalW 9<w^2/w from by rw [fixpt]; exact wa))
  have ac : AnalyticOnNhd ℝ mirrorX (Ioi (physicalW 9)) := fun _ ht=>physical_chart.inv_analytic ht
  have hz : (fun t=>(ElevenP 0 0).val (mirrorX (w^2/t)) (mirrorX t))=ᶠ[𝓝 w] fun _=>0 := by
    filter_upwards [nb,lt_mem_nhds wa,lt_mem_nhds wp] with t h1 h2 hp
    rw [w2] at h1 ⊢
    exact global_curve_inversion kp _ dim tracesPoly (top_degree coeffRow3).1 (top_degree coeffRow1).1 mirrorX ac physical_chart.inv_top
      thetaTrace theta_trace_analytic theta_trace_sym loc.1 loc.2 hp h2 h1
  obtain ⟨root,e⟩ := inversion_curvature gr wp (ac w wa) (physical_chart.gt wa) hz
  have der := physical_speed w wa
  have v : deriv mirrorX w=speedFactor 15*periodF (1/15) := by
    rw [der.deriv,root]; unfold speedPeriod; rw [inv_eq_one_div]
  have q : 0<deriv mirrorX w := by
    rw [v,speed_at_fifteen]; have := F_strict_pos (t := 1/15) (by constructor <;> norm_num); positivity
  have vs : deriv mirrorX=ᶠ[𝓝 w] speedPeriod ∘ mirrorX := by
    filter_upwards [lt_mem_nhds wa] with z hz using (physical_speed z hz).deriv
  have dp : HasDerivAt speedPeriod (speedFactor 15*(361/5280)*periodF (1/15)-speedFactor 15/225*period1 (1/15)) (mirrorX w) := by rw [root]; exact physical_speed_deriv
  have d2 := vs.deriv_eq.trans ((dp.comp w (ac w wa).differentiableAt.hasDerivAt).deriv)
  rw [d2] at e
  have h : (171/1760)*deriv mirrorX w -
      (speedFactor 15*(361/5280)*periodF (1/15)-speedFactor 15/225*period1 (1/15))=1/w := by
    apply mul_right_cancel₀ q.ne' 
    linear_combination -e
  rw [v] at h
  have value := curvature_value (periodF (1/15)) (period1 (1/15)) (by
    rw [show (171/880:ℝ)/2=171/1760 by norm_num]; exact h)
  have regn : (1/15:ℝ) ∈ Icc 0 (1/9) := by constructor <;> norm_num
  have r := residual_zero hr regn
  rw [residual_linear (physicalIcc regn)] at r
  simp only [z0,z1,z2,Tri.vadd,Tri.vmul,Tri.vneg,Tri.vpow,Tri.vnat,Tri.value] at r
  norm_num at r
  exact (transverse_at_target (periodF (1/15)) (periodG (1/15)) (period1 (1/15)) (by linarith only [r])).trans value

/- Return to the registered integer coefficients. Their recurrence identifies the squared-coefficient series with a one-variable arcsine integral by uniqueness at its regular singular point. -/

open Polynomial OMA.S_arxiv_1911_05456

private def euler_middle (p : ℤ[X]) (k : ℕ) :
    (X * derivative p).coeff (k+1) = (k+1:ℤ) * p.coeff (k+1) := by
  rw [coeff_X_mul,coeff_derivative]; push_cast; ring

def trinomial_rec (b c : ℤ) (k : ℕ) :
    ((k:ℤ)+2)*T b c (k+2) = (2*(k:ℤ)+3)*b*T b c (k+1) -
      ((k:ℤ)+1)*(b^2-4*c)*T b c k := by
  let p : ℤ[X] := X^2 + C b * X + C c
  let h : ℤ[X] := (X^2 - C c)*p^(k+1)
  have Dp : derivative p = 2*X+C b := by simp [p,derivative_add,derivative_mul]
  have alg : X * derivative h - C ((k:ℤ)+2)*h =
      C ((k:ℤ)+2)*p^(k+2) - C ((2*(k:ℤ)+3)*b)*(X*p^(k+1)) +
        C (((k:ℤ)+1)*(b^2-4*c))*(X^2*p^k) := by
    dsimp only [h]
    rw [derivative_mul,derivative_sub,derivative_C,derivative_X_pow,derivative_pow,Dp]
    simp only [Nat.cast_ofNat, Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.reduceSub,
      pow_one, sub_zero, map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_one]
    rw [show k+2 = (k+1)+1 by omega,pow_succ,pow_succ]
    simp only [Nat.cast_add,Nat.cast_one]; dsimp only [p]; ring
  have eqn := congrArg (fun v : ℤ[X] => v.coeff (k+2)) alg
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul,
    coeff_derivative] at eqn
  change ((k:ℤ)+2)*(p^(k+2)).coeff (k+2) = _
  change _ = (2*(k:ℤ)+3)*b*(p^(k+1)).coeff (k+1) - ((k:ℤ)+1)*(b^2-4*c)*(p^k).coeff k
  push_cast at eqn; linear_combination -eqn

private def square_rec_generic (b c u v w x : ℝ) (k : ℝ)
    (h1 : (k+2)*w=(2*k+3)*b*v-(k+1)*c*u)
    (h2 : (k+3)*x=(2*k+5)*b*w-(k+2)*c*v) :
    (k+3)^2*(2*k+3)*x^2 - (2*k+5)*((2*k+3)*(2*k+5)*b^2-(k+2)^2*c)*w^2 +
    (2*k+3)*c*((2*k+3)*(2*k+5)*b^2-(k+2)^2*c)*v^2 -
    (2*k+5)*(k+1)^2*c^3*u^2 = 0 := by
  linear_combination ((2*k+3)*((k+3)*x + (2*k+5)*b*w - (k+2)*c*v))*h2 +
    ((2*k+5)*c*((k+2)*w-(2*k+3)*b*v-(k+1)*c*u))*h1

open Polynomial OMA.S_arxiv_1911_05456

private def triangle_three (a b c : ℤ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

private def weighted_bound (b c u v w M : ℤ) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hw : |w| ≤ M) : |u+b*v+c*w| ≤ (1+|b|+|c|)*M := by
  calc
    _ ≤ |u|+|b*v|+|c*w| := triangle_three _ _ _
    _ ≤ M + |b| * M + |c| * M := by
      rw [abs_mul, abs_mul]; exact add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left hv (abs_nonneg _))) (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
def coefficient_bound (b c : ℤ) (n m : ℕ) :
    |(((X ^ 2 + C b * X + C c) ^ n : ℤ[X]).coeff m)| ≤ (1 + |b| + |c|) ^ n := by
  induction n generalizing m with
  | zero => simp [coeff_one]; split <;> norm_num
  | succ n ih =>
    let Q : ℤ[X] := X ^ 2 + C b * X + C c
    let M : ℤ := (1 + |b| + |c|) ^ n
    have hm : 0 ≤ M := by dsimp [M]; positivity
    have shifted (j : ℕ) : |((X ^ j * Q ^ n).coeff m)| ≤ M := by
      rw [coeff_X_pow_mul']; split
      · exact ih _
      · simpa using hm
    have h1 : |((X * Q ^ n).coeff m)| ≤ M := by simpa using shifted 1
    have h2 := shifted 2
    have h0 : |((Q ^ n).coeff m)| ≤ M := ih _
    change |(Q ^ (n+1)).coeff m| ≤ _
    rw [pow_succ', show Q * Q ^ n = X ^ 2 * Q ^ n + C b * (X * Q ^ n) + C c * Q ^ n by dsimp [Q]; ring]
    simp only [coeff_add, coeff_C_mul]
    rw [pow_succ' (1 + |b| + |c|) n]
    exact weighted_bound b c ((X^2 * Q^n).coeff m) ((X * Q^n).coeff m) ((Q^n).coeff m) M h2 h1 h0

def term_bound (k : ℕ) :
    |(39480 * (k : ℝ) + 7321) / (-29700 : ℝ) ^ k *
        (T 14 1 k : ℝ) * (T 11 (-11) k : ℝ) ^ 2| ≤ 39480 * (16928 / 29700 : ℝ) ^ k := by
  have bound (b c : ℤ) : |(T b c k : ℝ)| ≤ (1 + |(b:ℝ)| + |(c:ℝ)|)^k := by
    exact_mod_cast coefficient_bound b c k k
  have h1 : |(T 14 1 k : ℝ)| ≤ (16 : ℝ)^k := by convert bound 14 1 using 1 <;> norm_num
  have h2 : |(T 11 (-11) k : ℝ)| ≤ (23 : ℝ)^k := by convert bound 11 (-11) using 1 <;> norm_num
  have hk : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self
  have hw : |39480 * (k:ℝ) + 7321| ≤ 39480 * 2^k := by rw [abs_of_nonneg (by positivity)]; linarith
  have den : 0 < (29700:ℝ)^k := by positivity
  rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow]
  rw [abs_of_neg (by norm_num : (-29700:ℝ) < 0), neg_neg]
  calc
    _ ≤ (39480 * 2^k / (29700:ℝ)^k) * 16^k * (23^k)^2 := by gcongr
    _ = _ := by
      rw [show ((23:ℝ)^k)^2 = (529:ℝ)^k by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num]
      rw [show (16928:ℝ) = 2*16*529 by norm_num, div_pow, mul_pow, mul_pow]; ring

def series_summable :
    Summable (fun k : ℕ => (39480 * (k : ℝ) + 7321) / (-29700 : ℝ) ^ k *
        (T 14 1 k : ℝ) * (T 11 (-11) k : ℝ) ^ 2) := by
  apply Summable.of_norm_bounded (g := fun k : ℕ => 39480 * (16928 / 29700 : ℝ)^k)
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · exact term_bound

private noncomputable def cc (n : ℕ) := (T 11 (-11) n:ℝ)^2/(-165:ℝ)^n
private def cc_bound (n : ℕ) : |cc n| ≤ (4:ℝ)^n := by
  have h : |(T 11 (-11) n:ℝ)| ≤ (23:ℝ)^n := by
    have H := coefficient_bound 11 (-11) n n
    norm_num at H
    exact_mod_cast H
  unfold cc; rw [abs_div,abs_pow,abs_pow]; rw [abs_of_neg (by norm_num : (-165:ℝ)<0),neg_neg]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<165^n)).mpr
  calc
    _ ≤ ((23:ℝ)^n)^2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = (529:ℝ)^n := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    _ ≤ _ := by rw [← mul_pow]; apply pow_le_pow_left₀ <;> norm_num

private noncomputable def csTerm (j n : ℕ) (z : ℂ) := (n:ℂ)^j*(cc n:ℂ)*z^n
private noncomputable def csEuler (j : ℕ) (z : ℂ) := ∑' n : ℕ, csTerm j n z
private noncomputable def rEuler (j : ℕ) (t : ℝ) := ∑' n : ℕ, (n:ℝ)^j*cc n*t^n

private def cs_summable (j : ℕ) {z : ℂ} (hz : ‖z‖<1/8) : Summable (fun n=>csTerm j n z) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ=>(n:ℝ)^j*(1/2:ℝ)^n)
    (summable_pow_mul_geometric_of_norm_lt_one j (by norm_num))
  intro n
  have hc : ‖(cc n:ℂ)‖ ≤ (4:ℝ)^n := by simpa using cc_bound n
  unfold csTerm; simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)^j*4^n*(1/8)^n := by gcongr
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

private def cs_deriv (j : ℕ) {z : ℂ} (hz : ‖z‖<1/8) :
    HasDerivAt (csEuler j) (∑' n : ℕ, (n:ℂ)^j*(cc n:ℂ)*((n:ℂ)*z^(n-1))) z := by
  let u := fun n : ℕ => 8*((n:ℝ)^(j+1)*(1/2:ℝ)^n)
  have su : Summable u := (summable_pow_mul_geometric_of_norm_lt_one (j+1) (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left 8
  have dp (n : ℕ) (w : ℂ) : HasDerivAt (csTerm j n) ((n:ℂ)^j*(cc n:ℂ)*((n:ℂ)*w^(n-1))) w := by
    unfold csTerm; apply (((hasDerivAt_id w).pow n).const_mul ((n:ℂ)^j*(cc n:ℂ))).congr_deriv; simp
  have hu (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (1/8)) :
      ‖(n:ℂ)^j*(cc n:ℂ)*((n:ℂ)*w^(n-1))‖ ≤ u n := by
    have hc : ‖(cc n:ℂ)‖ ≤ (4:ℝ)^n := by simpa using cc_bound n
    have hw' : ‖w‖≤1/8 := by exact (show ‖w‖<1/8 by simpa using hw).le
    simp only [norm_mul,norm_pow,Complex.norm_natCast]; unfold u
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      calc
        _ ≤ ((k+1:ℕ):ℝ)^j*4^(k+1)*(((k+1:ℕ):ℝ)*(1/8)^k) := by gcongr
        _ = _ := by
          rw [pow_succ (4:ℝ),pow_succ (1/2:ℝ),pow_succ _ j]
          rw [show (1/2:ℝ)^k=4^k*(1/8)^k by rw [← mul_pow]; norm_num]; ring
  exact hasDerivAt_tsum_of_isPreconnected (g := csTerm j) su Metric.isOpen_ball
    (convex_ball (0:ℂ) (1/8)).isPreconnected (fun n w _=>dp n w) hu
    (Metric.mem_ball_self (by norm_num)) (cs_summable j (by norm_num : ‖(0:ℂ)‖<1/8)) (by simpa using hz)

private def cs_analytic (j : ℕ) {z : ℂ} (hz : ‖z‖<1/8) : AnalyticAt ℂ (csEuler j) z := by
  apply DifferentiableOn.analyticAt (s := Metric.ball (0:ℂ) (1/8)) _
    (Metric.isOpen_ball.mem_nhds (by simpa using hz))
  exact fun w hw=>(cs_deriv j (by simpa using hw)).differentiableAt.differentiableWithinAt

private def cs_real (j : ℕ) (t : ℝ) : csEuler j (t:ℂ) = (rEuler j t:ℂ) := by
  unfold csEuler rEuler; rw [Complex.ofReal_tsum]; apply tsum_congr; intro k; unfold csTerm; push_cast; rfl

private def reuler_analytic (j : ℕ) {t : ℝ} (ht : |t|<1/8) : AnalyticAt ℝ (rEuler j) t := by
  apply (cs_analytic j (z := (t:ℂ)) (by simpa using ht)).re_ofReal.congr
  filter_upwards with x; rw [cs_real,Complex.ofReal_re]

private def reuler_step (j : ℕ) {t : ℝ} (ht : |t|<1/8) : t*deriv (rEuler j) t=rEuler (j+1) t := by
  have D := (cs_deriv j (z := (t:ℂ)) (by simpa using ht)).real_of_complex
  have eq : (fun x : ℝ=>(csEuler j (x:ℂ)).re)=rEuler j := by funext x; rw [cs_real,Complex.ofReal_re]
  rw [eq] at D; rw [D.deriv]
  have H : (t:ℂ) * (∑' n : ℕ, (n:ℂ)^j*(cc n:ℂ)*((n:ℂ)*(t:ℂ)^(n-1)))=csEuler (j+1) (t:ℂ) := by
    rw [← tsum_mul_left]; apply tsum_congr; intro n
    cases n with
    | zero => simp [csTerm]
    | succ k => simp only [csTerm,Nat.succ_sub_one,pow_succ]; ring
  simpa [cs_real,Complex.re_ofReal_mul] using congrArg Complex.re H

private def rs_summable (j : ℕ) {t : ℝ} (ht : |t|<1/8) : Summable (fun n : ℕ=>(n:ℝ)^j*cc n*t^n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ=>(n:ℝ)^j*(1/2:ℝ)^n)
    (summable_pow_mul_geometric_of_norm_lt_one j (by norm_num))
  intro n; simp only [norm_mul,norm_pow,Real.norm_natCast,Real.norm_eq_abs]
  calc
    _ ≤ (n:ℝ)^j*4^n*(1/8)^n := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; gcongr; exact cc_bound n
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

private noncomputable def sqQ0 (n : ℝ) := -45*n^2+30*n^3
private noncomputable def sqQ1 (n : ℝ) := -11-22*n+29*n^2+58*n^3
private noncomputable def sqQ2 (n : ℝ) := 18+94*n+145*n^2+58*n^3
private noncomputable def sqQ3 (n : ℝ) := 75+180*n+135*n^2+30*n^3

private def square_cc_rec (k : ℕ) : sqQ0 (k+3)*cc (k+3)+sqQ1 (k+2)*cc (k+2)+
    sqQ2 (k+1)*cc (k+1)+sqQ3 k*cc k=0 := by
  let f := fun n : ℕ=>(T 11 (-11) n:ℝ)
  have recurrence (n : ℕ) : ((n:ℝ)+2)*f (n+2)=(2*(n:ℝ)+3)*11*f (n+1)-((n:ℝ)+1)*165*f n := by
    have e := trinomial_rec 11 (-11) n; norm_num at e; dsimp only [f]; exact_mod_cast e
  have R := square_rec_generic 11 165 (f k) (f (k+1)) (f (k+2)) (f (k+3)) k (recurrence k)
    (by convert recurrence (k+1) using 1 <;> push_cast <;> ring)
  change sqQ0 (k+3)*(f (k+3)^2/(-165:ℝ)^(k+3))+sqQ1 (k+2)*(f (k+2)^2/(-165:ℝ)^(k+2))+
    sqQ2 (k+1)*(f (k+1)^2/(-165:ℝ)^(k+1))+sqQ3 k*(f k^2/(-165:ℝ)^k)=0
  unfold sqQ0 sqQ1 sqQ2 sqQ3
  rw [pow_add,pow_add,pow_add]; field_simp; linear_combination -15*R

private noncomputable def sqODE (t a b c d : ℝ) := t*(75*t^2+18*t-11)*a + 2*t*(90*t^2+47*t-11)*b+
  (135*t^3+145*t^2+29*t-45)*c+2*(t+1)*(15*t^2+14*t+15)*d

private def rs_base : cc 0=1 ∧ cc 1=-11/15 ∧ cc 2=9/25 := by
  have t0 : T 11 (-11) 0=1 := by norm_num [T]
  have t1 : T 11 (-11) 1=11 := by norm_num [T,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C]
  have T2 := trinomial_rec 11 (-11) 0
  norm_num [t0,t1] at T2
  have t2 : T 11 (-11) 2=99 := by linarith only [T2]
  norm_num [cc,t0,t1,t2]

private def combo_hasSum (a b c d : ℝ) {t : ℝ} (ht : |t|<1/8) :
    HasSum (fun n : ℕ => (a+b*n+c*(n:ℝ)^2+d*(n:ℝ)^3)*cc n*t^n)
      (a*rEuler 0 t+b*rEuler 1 t+c*rEuler 2 t+d*rEuler 3 t) := by
  have H := ((((rs_summable 0 ht).hasSum.mul_left a).add ((rs_summable 1 ht).hasSum.mul_left b)).add
    ((rs_summable 2 ht).hasSum.mul_left c)).add ((rs_summable 3 ht).hasSum.mul_left d)
  have eq : (fun n : ℕ => (a+b*n+c*(n:ℝ)^2+d*(n:ℝ)^3)*cc n*t^n)=
      fun n : ℕ=>a*((n:ℝ)^0*cc n*t^n)+b*((n:ℝ)^1*cc n*t^n)+c*((n:ℝ)^2*cc n*t^n)+d*((n:ℝ)^3*cc n*t^n) := by funext n; ring
  rw [eq]; exact H

private def rs_ode {t : ℝ} (ht : |t|<1/8) : sqODE t (rEuler 0 t) (rEuler 1 t) (rEuler 2 t) (rEuler 3 t)=0 := by
  let f := fun (Q : ℝ→ℝ) (n : ℕ) => Q n * cc n * t^n
  let a := rEuler 0 t
  let b := rEuler 1 t
  let c := rEuler 2 t
  let d := rEuler 3 t
  have A : HasSum (f sqQ0) (-45*c+30*d) := by simpa [f,sqQ0,a,b,c,d] using combo_hasSum 0 0 (-45) 30 ht
  have B : HasSum (f sqQ1) (-11*a-22*b+29*c+58*d) := by
    simpa [f,sqQ1,a,b,c,d,sub_eq_add_neg,neg_mul] using combo_hasSum (-11) (-22) 29 58 ht
  have C : HasSum (f sqQ2) (18*a+94*b+145*c+58*d) := combo_hasSum 18 94 145 58 ht
  have D : HasSum (f sqQ3) (75*a+180*b+135*c+30*d) := combo_hasSum 75 180 135 30 ht
  have a3 := (hasSum_nat_add_iff' 3).2 A
  have b2 := (hasSum_nat_add_iff' 2).2 B
  have c1 := (hasSum_nat_add_iff' 1).2 C
  have all := (((a3.add (b2.mul_left t)).add (c1.mul_left (t^2))).add (D.mul_left (t^3)))
  have z (n : ℕ) : f sqQ0 (n+3)+t*f sqQ1 (n+2)+t^2*f sqQ2 (n+1)+t^3*f sqQ3 n=0 := by
    dsimp only [f]; push_cast; rw [pow_add,pow_add,pow_add]; linear_combination t^n*t^3*square_cc_rec n
  have ez : (fun n : ℕ=>f sqQ0 (n+3)+t*f sqQ1 (n+2)+t^2*f sqQ2 (n+1)+t^3*f sqQ3 n)=fun _=>0 := funext z
  rw [ez] at all
  have H := all.unique (hasSum_zero (β := ℕ) (α := ℝ))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at H
  simp [f,sqQ0,sqQ1,sqQ2,rs_base.1,rs_base.2.1,rs_base.2.2] at H
  change sqODE t a b c d=0
  unfold sqODE; linear_combination H

private noncomputable def delta (f : ℝ→ℝ) (t : ℝ) := t*deriv f t
private noncomputable def liftDelta (n : ℕ) (g : ℝ→ℝ) (t : ℝ) := (n:ℝ)*g t+t*deriv g t

private def lift_analytic {g : ℝ→ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x) (n : ℕ) :
    AnalyticAt ℝ (liftDelta n g) x := (analyticAt_const.mul hg).add (analyticAt_id.mul hg.deriv)

private def delta_factor {f g : ℝ→ℝ} {n : ℕ} (hg : AnalyticAt ℝ g 0)
    (h : f=ᶠ[𝓝 0] fun t=>t^n*g t) : delta f=ᶠ[𝓝 0] fun t=>t^n*liftDelta n g t := by
  filter_upwards [eventually_eventually_nhds.2 h,hg.eventually_analyticAt] with z eq az
  change f=ᶠ[𝓝 z] fun t=>t^n*g t at eq
  unfold delta liftDelta
  rw [eq.deriv_eq,show deriv (fun t=>t^n*g t) z = _ from (((hasDerivAt_id z).pow n).mul az.differentiableAt.hasDerivAt).deriv]
  change z*((n:ℝ)*z^(n-1)*1*g z+z^n*deriv g z)=_
  cases n with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one,pow_succ]; ring

private def euler_indicial_unique {f a b c : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0=0)
    (h1 : a=ᶠ[𝓝 0] delta f) (h2 : b=ᶠ[𝓝 0] delta a) (h3 : c=ᶠ[𝓝 0] delta b)
    (ode : ∀ᶠ t in 𝓝 0, sqODE t (f t) (a t) (b t) (c t)=0) :
    f=ᶠ[𝓝 0] fun _=>0 := by
  by_contra h
  obtain ⟨n,g,hg,gn,hz⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  simp only [sub_zero,smul_eq_mul] at hz
  have nn : n≠0 := by intro e; subst n; have hh := hz.self_of_nhds; apply gn; simpa [h0] using hh.symm
  let p := liftDelta n g
  let q := liftDelta n p
  let r := liftDelta n q
  have ha : a=ᶠ[𝓝 0] fun t=>t^n*p t := h1.trans (delta_factor hg hz)
  have hb : b=ᶠ[𝓝 0] fun t=>t^n*q t := h2.trans (delta_factor (lift_analytic hg n) ha)
  have hc : c=ᶠ[𝓝 0] fun t=>t^n*r t := h3.trans (delta_factor (lift_analytic (lift_analytic hg n) n) hb)
  let U := fun t=>sqODE t (g t) (p t) (q t) (r t)
  have eq0 : ∀ᶠ t in 𝓝[≠] (0:ℝ), U t=0 := by
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,ha.filter_mono nhdsWithin_le_nhds,hb.filter_mono nhdsWithin_le_nhds,
      hc.filter_mono nhdsWithin_le_nhds,ode.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t e a1 a2 a3 op nz
    rw [e,a1,a2,a3] at op
    exact (mul_eq_zero.mp (show t^n*U t=0 by dsimp only [U,sqODE]; unfold sqODE at op; linear_combination op)).resolve_left (pow_ne_zero _ nz)
  have hp := (lift_analytic hg n).continuousAt
  have hq := (lift_analytic (lift_analytic hg n) n).continuousAt
  have hr := (lift_analytic (lift_analytic (lift_analytic hg n) n) n).continuousAt
  have ct : ContinuousAt U 0 := by unfold U sqODE; change ContinuousAt (fun t : ℝ=>_+_+_+_*r t) 0; fun_prop (disch := first | exact hg.continuousAt | exact hp | exact hq | exact hr)
  change U =ᶠ[𝓝[≠] (0:ℝ)] fun _=>0 at eq0
  have H := tendsto_nhds_unique (ct.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' eq0.symm)
  have v : 15*(n:ℝ)^2*(2*(n:ℝ)-3)*g 0=0 := by
    dsimp [U,sqODE,p,q,r,liftDelta] at H; linear_combination H
  have nonzero : 2*(n:ℝ)-3≠0 := by
    intro z
    have nat : 2*n=3 := by exact_mod_cast (show 2*(n:ℝ)=3 by linarith)
    omega
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.cast_ne_zero.mpr nn))) nonzero) gn) v

private def squareD : ZnExpr := 15*(1+ZnExpr.x)^2-16*ZnExpr.x*ZnExpr.y
private def sqNext (k : ℕ) (e : ZnExpr) := 2*squareD*e.dif false-(.num (2*k+1:ℕ))*e*squareD.dif false
private def sqNum : ℕ→ZnExpr | 0=>1 | n+1=>ZnExpr.x*sqNext n (sqNum n)
private def sqArea (e : ZnExpr) := (1-2*ZnExpr.y)*squareD*e+2*ZnExpr.y*(1-ZnExpr.y)*squareD*e.dif true-
  5*ZnExpr.y*(1-ZnExpr.y)*e*squareD.dif true
private def sqCertificate := -7200*ZnExpr.x*(ZnExpr.x-1)*(ZnExpr.x+1)^2*(ZnExpr.x^2+10*ZnExpr.x+1)+
  30720*ZnExpr.x^2*(ZnExpr.x-1)*(ZnExpr.x^2+ZnExpr.x+1)*ZnExpr.y
private def sqP0 := ZnExpr.x*(75*ZnExpr.x^2+18*ZnExpr.x-11)
private def sqP1 := 2*ZnExpr.x*(90*ZnExpr.x^2+47*ZnExpr.x-11)
private def sqP2 := 135*ZnExpr.x^3+145*ZnExpr.x^2+29*ZnExpr.x-45
private def sqP3 := 2*(ZnExpr.x+1)*(15*ZnExpr.x^2+14*ZnExpr.x+15)
private def sqError := 8*sqP0*sqNum 0*squareD^3+4*sqP1*sqNum 1*squareD^2+2*sqP2*sqNum 2*squareD+
  sqP3*sqNum 3-sqArea sqCertificate
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def sqErrorCheck : znZeroTest sqError=true := by decide +kernel

private def sqD_value (u y : ℝ) : squareD.val u y=15*(1+u)^2-16*u*y := by
  simp only [squareD,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num

private def sqD_pos {u y : ℝ} (hu : u ∈ physicalRegion) (hy : y ∈ Icc (0:ℝ) 1) : 0<squareD.val u y := by
  rw [sqD_value]
  have v : |u*y|≤1/8 := by rw [abs_mul,abs_of_nonneg hy.1]; calc
    _ ≤ (1/8:ℝ)*1 := mul_le_mul (abs_lt.mpr hu).le hy.2 hy.1 (by norm_num)
    _ = _ := by norm_num
  have v1 := (abs_le.mp v).2; nlinarith [hu.1,sq_nonneg u]

private noncomputable def oneFrame (k : ℕ) (e : ZnExpr) (u y : ℝ) := kernelFrame k (e.val u y) (squareD.val u y)
private noncomputable def oneMean (k : ℕ) (e : ZnExpr) (u : ℝ) :=
  (Real.sqrt 15 / Real.pi) * ∫ y : unitInterval, oneFrame k e u y ∂arcMeasure
private noncomputable def sqPeriod (k : ℕ) := oneMean k (sqNum k)

private def one_cont {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (e : ZnExpr) (k : ℕ)
    {f g : T→ℝ} {t : T} (hf : ContinuousAt f t) (hg : ContinuousAt g t) (hp : 0<squareD.val (f t) (g t)) :
    ContinuousAt (fun x=>oneFrame k e (f x) (g x)) t := by
  have cont (a : ZnExpr) : ContinuousAt (fun x=>a.val (f x) (g x)) t :=
    (a.analyticAt (analyticAt_fst (𝕜 := ℝ)) analyticAt_snd).continuousAt.comp (hf.prodMk hg)
  exact (cont e).div ((continuousAt_const.mul ((cont squareD).pow k)).mul (cont squareD).sqrt)
    (by change (2:ℝ)^k*squareD.val (f t) (g t)^k*√(squareD.val (f t) (g t))≠0; positivity)

private def oneFrame_contOn (e : ZnExpr) (k : ℕ) :
    ContinuousOn (Function.uncurry (fun (t : ℝ) (v : unitInterval)=>oneFrame k e t v)) (physicalRegion ×ˢ univ) := by
  intro p hp
  have dc (a : ZnExpr) : ContinuousAt (fun z : ℝ×unitInterval=>a.val z.1 z.2) p :=
    (a.analyticAt (analyticAt_fst (𝕜 := ℝ)) analyticAt_snd).continuousAt.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (dc e).div ((continuousAt_const.mul ((dc squareD).pow k)).mul (dc squareD).sqrt)
  have hh := sqD_pos hp.1 p.2.2; change (2:ℝ)^k*squareD.val p.1 p.2^k*√(squareD.val p.1 p.2)≠0; positivity

private def oneMean_deriv (k : ℕ) (e : ZnExpr) {u : ℝ} (hu : u ∈ physicalRegion) :
    HasDerivAt (oneMean k e) (oneMean (k+1) (sqNext k e) u) u := by
  apply HasDerivAt.const_mul
  apply compact_integral_deriv arcMeasure isOpen_Ioo hu (oneFrame_contOn e k) (oneFrame_contOn (sqNext k e) (k+1))
  intro s hs v
  apply (frame_deriv (zn_along_x e s v) (zn_along_x squareD s v) (sqD_pos hs v.2) k).congr_deriv
  change kernelFrame _ _ _ = kernelFrame _ ((sqNext k e).val s v) _
  simp only [sqNext,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vnat,ZnExpr.val]; push_cast; rfl

private def sqPeriod_step (k : ℕ) {u : ℝ} (hu : u ∈ physicalRegion) :
    u*deriv (sqPeriod k) u=sqPeriod (k+1) u := by
  rw [show deriv (sqPeriod k) u=_ from (oneMean_deriv k (sqNum k) hu).deriv]
  have point (v : unitInterval) : oneFrame (k+1) (sqNum (k+1)) u v=u*oneFrame (k+1) (sqNext k (sqNum k)) u v := by
    unfold oneFrame kernelFrame; change (u*_)/_=u*(_/_); ring
  change u*((√15/Real.pi)*∫ v : unitInterval, oneFrame (k+1) (sqNext k (sqNum k)) u v ∂arcMeasure) = _
  unfold sqPeriod oneMean; simp_rw [point]; rw [integral_const_mul]; ring

private def sq_area (u : ℝ) (hu : u ∈ physicalRegion) (e : ZnExpr) : oneMean 3 (sqArea e) u=0 := by
  have zero := arc_frame_zero _ _ _ _ (fun y _=>zn_along_y e u y) (fun y _=>zn_along_y squareD u y)
    (fun y _=>(zn_along_y (e.dif true) u y).continuousAt.continuousWithinAt)
    (fun y _=>(zn_along_y (squareD.dif true) u y).continuousAt.continuousWithinAt) (fun y hy=>sqD_pos hu hy)
  have eq : arcMean (oneFrame 3 (sqArea e) u)=0 := by
    change arcMean (fun y=>kernelFrame 3 ((sqArea e).val u y) (squareD.val u y))=0
    simp only [sqArea,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vadd,ZnExpr.vnat,ZnExpr.val]; norm_num; exact zero
  have hc : ContinuousOn (oneFrame 3 (sqArea e) u) (Icc 0 1) :=
    fun y hy=>(one_cont _ _ continuousAt_const continuousAt_id (sqD_pos hu hy)).continuousWithinAt
  rw [mean_measure _ hc,div_eq_zero_iff] at eq
  unfold oneMean; rw [eq.resolve_right Real.pi_ne_zero,mul_zero]

private def one_ode {u : ℝ} (hu : u ∈ physicalRegion) :
    sqODE u (sqPeriod 0 u) (sqPeriod 1 u) (sqPeriod 2 u) (sqPeriod 3 u)=0 := by
  let P0 := u*(75*u^2+18*u-11)
  let P1 := 2*u*(90*u^2+47*u-11)
  let P2 := 135*u^3+145*u^2+29*u-45
  let P3 := 2*(u+1)*(15*u^2+14*u+15)
  let f := fun j (y : unitInterval)=>oneFrame j (sqNum j) u y
  have int (j : ℕ) : Integrable (f j) arcMeasure := by
    have cc : Continuous (f j) := by
      rw [← continuousOn_univ]; exact (oneFrame_contOn (sqNum j) j).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun v _=>⟨hu,Set.mem_univ _⟩)
    exact cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (y : unitInterval) : P0*f 0 y+P1*f 1 y+P2*f 2 y+P3*f 3 y=oneFrame 3 (sqArea sqCertificate) u y := by
    have h := znZero_sound _ sqErrorCheck u (y:ℝ)
    let D := squareD.val u y
    have h0 : 0<D := sqD_pos hu y.2
    have hs := Real.sqrt_pos.2 h0
    have p0 : sqP0.val u (y:ℝ)=P0 := by simp only [sqP0,P0,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
    have p1 : sqP1.val u (y:ℝ)=P1 := by simp only [sqP1,P1,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
    have p2 : sqP2.val u (y:ℝ)=P2 := by simp only [sqP2,P2,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
    have p3 : sqP3.val u (y:ℝ)=P3 := by simp only [sqP3,P3,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vadd,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
    simp only [sqError,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,p0,p1,p2,p3] at h
    change 8*P0*(sqNum 0).val u y*D^3+4*P1*(sqNum 1).val u y*D^2+2*P2*(sqNum 2).val u y*D+P3*(sqNum 3).val u y-(sqArea sqCertificate).val u y=0 at h
    change P0*kernelFrame 0 _ D+P1*kernelFrame 1 _ D+P2*kernelFrame 2 _ D+P3*kernelFrame 3 _ D=kernelFrame 3 _ D
    unfold kernelFrame; norm_num only [pow_zero,pow_one,one_mul]; field_simp; linear_combination 8*h
  have H := congrArg (fun g : unitInterval→ℝ=>(Real.sqrt 15/Real.pi)*∫ y, g y ∂arcMeasure) (funext point)
  change (√15/Real.pi)*(∫ y, P0*f 0 y+P1*f 1 y+P2*f 2 y+P3*f 3 y ∂arcMeasure) = oneMean 3 (sqArea sqCertificate) u at H
  have i1 : Integrable (fun y => P0*f 0 y+P1*f 1 y) arcMeasure := ((int 0).const_mul _).add ((int 1).const_mul _)
  have i2 : Integrable (fun y => P0*f 0 y+P1*f 1 y+P2*f 2 y) arcMeasure := i1.add ((int 2).const_mul _)
  rw [sq_area _ hu,integral_add i2 ((int 3).const_mul _),integral_add i1 ((int 2).const_mul _),
    integral_add ((int 0).const_mul _) ((int 1).const_mul _)] at H
  simp_rw [integral_const_mul] at H
  change P0*oneMean 0 _ u+P1*oneMean 1 _ u+P2*oneMean 2 _ u+P3*oneMean 3 _ u=0
  unfold oneMean; dsimp only [f] at H; linear_combination H

private noncomputable def squareC (z : ℂ) (y : unitInterval) := (1+z)^2-(16/15)*z*((y:ℝ):ℂ)
private noncomputable def squareCP (z : ℂ) := (∫ y,(squareC z y)^(-(1/2):ℂ) ∂arcMeasure)/(Real.pi:ℂ)
private def square_analytic {u : ℝ} (hu : u ∈ physicalRegion) : AnalyticAt ℝ (sqPeriod 0) u := by
  let S := Metric.ball (0:ℂ) (1/8)
  let slope := fun (z : ℂ) (y : unitInterval)=>2*(1+z)-(16/15)*((y:ℝ):ℂ)
  have derivs (z : ℂ) (y : unitInterval) : HasDerivAt (fun w=>squareC w y) (slope z y) z := by
    apply ((((hasDerivAt_id z).const_add 1).pow 2).sub (((hasDerivAt_id z).const_mul (16/15)).mul_const ((y:ℝ):ℂ))).congr_deriv
    dsimp only [slope,id]; ring
  have cx : Continuous (fun p : ℂ×unitInterval=>((p.2:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have c : Continuous squareC.uncurry := ((continuous_const.add continuous_fst).pow 2).sub ((continuous_const.mul continuous_fst).mul cx)
  have d : Continuous slope.uncurry := (continuous_const.mul (continuous_const.add continuous_fst)).sub (continuous_const.mul cx)
  have slit (z : ℂ) (hz : z ∈ S) (y : unitInterval) : squareC z y ∈ Complex.slitPlane := by
    have hb : ‖z‖<1/8 := by simpa [S] using hz
    have hy : ‖((y:ℝ):ℂ)‖≤1 := by simpa [abs_of_nonneg y.2.1] using y.2.2
    rw [show squareC z y=1+(2*z+z^2-(16/15)*z*((y:ℝ):ℂ)) by unfold squareC; ring]
    apply Complex.mem_slitPlane_of_norm_lt_one
    calc
      _ ≤ ‖(2:ℂ)*z‖+‖z^2‖+‖(16/15:ℂ)*z*((y:ℝ):ℂ)‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2*(1/8:ℝ)+(1/8)^2+(16/15)*(1/8)*1 := by simp only [norm_mul,norm_pow,norm_div,Complex.norm_ofNat]; gcongr
      _ < _ := by norm_num
  have H : AnalyticAt ℂ squareCP (u:ℂ) :=
    (analytic_mean_power arcMeasure Metric.isOpen_ball (show (u:ℂ) ∈ S by simpa [S] using abs_lt.mpr hu)
      c.continuousOn d.continuousOn slit (fun w _ y=>derivs w y) (-(1/2):ℂ)).div_const
  apply H.re_ofReal.congr
  filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
  have eq (y : unitInterval) : (squareC (t:ℂ) y)^(-(1/2):ℂ) = ((Real.sqrt 15*oneFrame 0 (sqNum 0) t y:ℝ):ℂ) := by
    have p := sqD_pos ht y.2
    have v : squareC (t:ℂ) y=((squareD.val t (y:ℝ)/15:ℝ):ℂ) := by rw [sqD_value]; unfold squareC; push_cast; ring
    rw [v,inverse_sqrt_complex (div_pos p (by norm_num)),Real.sqrt_div p.le]
    congr 1; change (√(squareD.val t (y:ℝ))/√15)⁻¹=√15*(((1:ℤ):ℝ)/((2:ℝ)^0*(squareD.val t (y:ℝ))^0*√(squareD.val t (y:ℝ))))
    norm_num; ring
  change (squareCP (t:ℂ)).re=sqPeriod 0 t
  unfold squareCP sqPeriod oneMean; simp_rw [eq]; rw [integral_complex_ofReal,integral_const_mul]
  push_cast; simp [Complex.div_ofReal_re]; ring

private def square_match : EqOn (sqPeriod 0) (rEuler 0) physicalRegion := by
  have zz : (0:ℝ) ∈ physicalRegion := by constructor <;> norm_num
  let F := fun j (t : ℝ)=>sqPeriod j t-rEuler j t
  have diff (j : ℕ) {t : ℝ} (ht : t ∈ physicalRegion) : DifferentiableAt ℝ (sqPeriod j) t :=
    (oneMean_deriv j (sqNum j) ht).differentiableAt
  have step (j : ℕ) : F (j+1)=ᶠ[𝓝 0] delta (F j) := by
    filter_upwards [isOpen_Ioo.mem_nhds zz] with t ht
    change sqPeriod (j+1) t-rEuler (j+1) t=t*deriv (fun w=>sqPeriod j w-rEuler j w) t
    rw [deriv_fun_sub (diff j ht) (reuler_analytic j (abs_lt.mpr ht)).differentiableAt,mul_sub,
      sqPeriod_step j ht,reuler_step j (abs_lt.mpr ht)]
  have zero : sqPeriod 0 0=1 := by
    have eq (y : unitInterval) : oneFrame 0 (sqNum 0) 0 y=1/Real.sqrt 15 := by
      unfold oneFrame kernelFrame; rw [sqD_value]; norm_num [sqNum,ZnExpr.vnat]; change ((1:ℤ):ℝ)/√15=(√15)⁻¹; norm_num
    unfold sqPeriod oneMean; simp_rw [eq]; rw [integral_arc_eq _ continuous_const]
    simp; field_simp [Real.pi_ne_zero,show Real.sqrt 15≠0 by positivity]
  have germ := euler_indicial_unique (f := F 0) (a := F 1) (b := F 2) (c := F 3)
    ((square_analytic zz).sub (reuler_analytic 0 (abs_lt.mpr zz)))
    (by dsimp only [F]; rw [zero]; simp [rEuler,rs_base.1,zero_pow_eq])
    (step 0) (step 1) (step 2) (by
      filter_upwards [isOpen_Ioo.mem_nhds zz] with t ht
      have a := one_ode ht; have b := rs_ode (abs_lt.mpr ht)
      dsimp only [F,sqODE]; unfold sqODE at a b; linear_combination a-b)
  have an : AnalyticOnNhd ℝ (sqPeriod 0) physicalRegion := fun _ h=>square_analytic h
  apply an.eqOn_of_preconnected_of_eventuallyEq
    (fun t ht=>reuler_analytic 0 (abs_lt.mpr ht)) isPreconnected_Ioo zz
  filter_upwards [germ] with t ht using sub_eq_zero.mp ht

private def square_match_one {t : ℝ} (ht : t ∈ physicalRegion) : sqPeriod 1 t=rEuler 1 t := by
  have e : sqPeriod 0=ᶠ[𝓝 t] rEuler 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun u hu=>square_match hu
  rw [← sqPeriod_step 0 ht,e.deriv_eq,reuler_step 0 (abs_lt.mpr ht)]

/- At t equal to one fifteenth, integrate these one-variable identities against the remaining arcsine measure. A single geometric majorant justifies termwise integration. -/

private noncomputable def atDose (x : ℝ) := (12+4*x)/180
private def atDose_region (x : unitInterval) : atDose x ∈ physicalRegion := by
  constructor <;> dsimp only [atDose] <;> linarith [x.2.1,x.2.2]

private def mean_trinomial (n : ℕ) : arcM n=(T 14 1 n:ℝ) := by
  have zero : arcM 0=(T 14 1 0:ℝ) := by simp [arcM,T,arc_mean_one]
  have first : arcM 1=(T 14 1 1:ℝ) := by
    have m := arc_by_parts (f := fun _=>1) (g := fun _=>0) (fun x _=>hasDerivAt_const x 1) continuousOn_const
    have e : arcMean (fun x=>1+(-2)*x)=0 := by convert m using 2; funext x; ring
    rw [arc_add (f := fun _=>1) (g := fun x : ℝ=>(-2)*x) continuousOn_const (by fun_prop),arc_mean_one,arc_smul (-2) (fun x : ℝ=>x)] at e
    have c : arcMean (fun _=>12)=12 := by simpa [arc_mean_one] using arc_smul 12 (fun _=>1)
    unfold arcM; simp only [pow_one]; rw [arc_add (f := fun _=>12) (g := fun x : ℝ=>4*x) continuousOn_const (by fun_prop),c,arc_smul 4 (fun x : ℝ=>x)]
    norm_num [T,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_one]; linarith
  induction n using Nat.twoStepInduction with
  | zero => exact zero
  | one => exact first
  | more n a b =>
    have h := arcM_rec n
    rw [a,b] at h
    have r := trinomial_rec 14 1 n
    have g : ((n:ℝ)+2)*(T 14 1 (n+2):ℝ)=(2*(n:ℝ)+3)*14*(T 14 1 (n+1):ℝ)-((n:ℝ)+1)*192*(T 14 1 n:ℝ) := by
      norm_num at r; exact_mod_cast r
    exact (mul_left_cancel₀ (by positivity : (n:ℝ)+2≠0) (h.trans g.symm))

private def integrated_term (j : ℕ) :
    HasSum (fun n : ℕ=>(n:ℝ)^j*cc n*(T 14 1 n:ℝ)/180^n)
    ((∫ x : unitInterval,rEuler j (atDose x) ∂arcMeasure)/Real.pi) := by
  let f := fun (n : ℕ) (x : unitInterval)=>(n:ℝ)^j*cc n*(atDose x)^n
  let b := fun n : ℕ=>(n:ℝ)^j*(1/2:ℝ)^n
  have bound (n : ℕ) (x : unitInterval) : ‖f n x‖≤b n := by
    have hl := (abs_lt.mpr (atDose_region x)).le
    simp only [f,b,norm_mul,norm_pow,Real.norm_natCast,Real.norm_eq_abs]
    calc
      _ ≤ (n:ℝ)^j*4^n*(1/8)^n := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; gcongr; exact cc_bound n
      _ = _ := by rw [mul_assoc,← mul_pow]; norm_num
  have hc (n : ℕ) : Continuous (f n) := by dsimp [f,atDose]; fun_prop
  have hs : Summable b := summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)
  have r := hasSum_integral_of_dominated_convergence (μ := arcMeasure) (F := f) (f := fun x=>rEuler j (atDose x)) (fun n _=>b n)
    (fun n=>(hc n).aestronglyMeasurable) (fun n=>Filter.Eventually.of_forall (bound n))
    (Filter.Eventually.of_forall fun _=>hs) (integrable_const _) (Filter.Eventually.of_forall fun x=>(rs_summable j (abs_lt.mpr (atDose_region x))).hasSum)
  apply (r.div_const Real.pi).congr_fun
  intro n
  have t := mean_measure (fun x : ℝ=>(12+4*x)^n) (by fun_prop)
  change arcM n=_ at t
  rw [mean_trinomial] at t
  have e : f n=fun x : unitInterval=>((n:ℝ)^j*cc n/180^n)*(12+4*(x:ℝ))^n := by funext x; dsimp [f,atDose]; rw [div_pow]; ring
  rw [e,integral_const_mul,t]; ring

private def target_frames (x y : unitInterval) :
    frameAt 0 aa (1/15) x y=Real.sqrt 15*oneFrame 0 (sqNum 0) (atDose x) y ∧
    frameAt 1 (-(aa*dl)) (1/15) x y=Real.sqrt 15*oneFrame 1 (sqNum 1) (atDose x) y := by
  let u := atDose x
  let D := squareD.val u (y:ℝ)
  have hp : 0<D := sqD_pos (atDose_region x) y.2
  have hs := Real.sqrt_pos.mpr hp
  have a : aa.value (1/15:ℝ) x y=4/5 := by norm_num [aa,Tri.vadd,Tri.vmul,Tri.vneg,Tri.vnat,Tri.value]
  have v : uu.value (1/15:ℝ) x y=(4/5)*u := by
    simp only [uu,u,atDose,Tri.vadd,Tri.vmul,Tri.vneg,Tri.vnat,Tri.value]; norm_num; ring
  have raw : densityR (1/15) x y=((4/5)^2/15)*D := by
    simp only [densityR,dd,Tri.vsub,Tri.vadd,Tri.vmul,Tri.vpow,Tri.vnat,Tri.value,a,v,D,sqD_value]; norm_num; ring
  have ell : dl.value (1/15:ℝ) x y=((4/5)^2/15)*u*(30*(1+u)-16*(y:ℝ)) := by
    simp only [dl,Tri.vsub,Tri.vadd,Tri.vmul,Tri.vnat,Tri.value,a,v]; norm_num; ring
  have rt : √(densityR (1/15) x y)=(4/5)/√15*√D := by
    rw [raw,Real.sqrt_mul (by norm_num),Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
  let e := sqNum 1+ZnExpr.x*(30*(1+ZnExpr.x)-16*ZnExpr.y)
  have z := znZero_sound e (by decide) u (y:ℝ)
  simp only [e,ZnExpr.vadd,ZnExpr.vmul,ZnExpr.vsub,ZnExpr.vnat,ZnExpr.val] at z
  have N : (sqNum 1).val u (y:ℝ)= -u*(30*(1+u)-16*(y:ℝ)) := by norm_num at z; linarith only [z]
  have K := Real.sq_sqrt (by norm_num : (0:ℝ)≤15)
  have rp : 0<√(15:ℝ) := by positivity
  change kernelFrame 0 (aa.value (1/15) x y) (densityR (1/15) x y)=√15*kernelFrame 0 ((sqNum 0).val u (y:ℝ)) D ∧
    kernelFrame 1 ((-(aa*dl)).value (1/15) x y) (densityR (1/15) x y)=√15*kernelFrame 1 ((sqNum 1).val u (y:ℝ)) D
  simp only [kernelFrame,pow_zero,pow_one,one_mul,a,Tri.vneg,Tri.vmul,ell,N]
  simp only [rt]
  simp only [raw]
  constructor
  · change _=√15*(((1:ℤ):ℝ)/√D); norm_num; field_simp <;> ring
  · field_simp <;> ring

private def integrate_frames (j : ℕ) (e : Tri)
    (eq : ∀ x y : unitInterval,frameAt j e (1/15) x y=√15*oneFrame j (sqNum j) (atDose x) y) :
    meanFrame j e (1/15)=(∫ x : unitInterval,sqPeriod j (atDose x) ∂arcMeasure)/Real.pi := by
  have regn : (1/15:ℝ) ∈ physicalRegion := by constructor <;> norm_num
  have i : Integrable (fun p : unitInterval×unitInterval=>frameAt j e (1/15) p.1 p.2) arcPair := (frame_at_fixed regn j e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold meanFrame pairMean; rw [arcPair,integral_prod _ i]
  simp_rw [eq,integral_const_mul]
  unfold sqPeriod oneMean; rw [integral_const_mul]
  ring

private def weighted_sum : HasSum (fun n : ℕ=>(39480*(n:ℝ)+7321)/(-29700:ℝ)^n*(T 14 1 n:ℝ)*(T 11 (-11) n:ℝ)^2)
    (39480*periodG (1/15)+7321*periodF (1/15)) := by
  have a := integrate_frames 0 aa (fun x y=>(target_frames x y).1)
  have b := integrate_frames 1 (-(aa*dl)) (fun x y=>(target_frames x y).2)
  change periodF _ = _ at a; change periodG _=_ at b
  simp_rw [square_match (atDose_region _)] at a
  simp_rw [square_match_one (atDose_region _)] at b
  rw [a,b]
  apply (((integrated_term 1).mul_left 39480).add ((integrated_term 0).mul_left 7321)).congr_fun
  intro n
  change _=_
  simp only [cc,pow_one,pow_zero,one_mul]
  rw [show (-29700:ℝ)=(-165)*180 by norm_num,mul_pow]; ring

private def radix (k : ℕ) : ℤ := 2^k
private def highPart (k : ℕ) (z : ℤ) := (z+2^(k-1)) / radix k
private def lowPart (k : ℕ) (z : ℤ) := (z+2^(k-1)) % radix k-2^(k-1)
private def parts_recombine (k : ℕ) (z : ℤ) : lowPart k z+radix k*highPart k z=z := by
  unfold lowPart highPart
  linarith only [Int.emod_add_mul_ediv (z+2^(k-1)) (radix k)]

private def digitRow (k : ℕ) : ℕ→ℤ→ZnExpr
  | 0,_=>0
  | n+1,z=>.num (lowPart k z)+ZnExpr.x*digitRow k n (highPart k z)
private def digitRows (k l width : ℕ) : ℕ→ℤ→ZnExpr
  | 0,_=>0
  | n+1,z=>digitRow k width (lowPart l z)+ZnExpr.y*digitRows k l width n (highPart l z)
private def rowFits (k : ℕ) (m : ℤ) : ℕ→ℤ→Bool
  | 0,z=>z==0
  | n+1,z=>decide (|lowPart k z|≤ m) && rowFits k m n (highPart k z)
private def tableFits (k l width : ℕ) (m : ℤ) : ℕ→ℤ→Bool
  | 0,z=>z==0
  | n+1,z=>rowFits k m width (lowPart l z) && tableFits k l width m n (highPart l z)

private def digitRow_val (k : ℕ) (m : ℤ) (n : ℕ) (z y : ℤ) (h : rowFits k m n z=true) :
    (digitRow k n z).val (radix k) y=z := by
  induction n generalizing z with
  | zero => simpa [digitRow,ZnExpr.val] using (beq_iff_eq.mp h).symm
  | succ n ih =>
    simp only [rowFits,Bool.and_eq_true,decide_eq_true_eq] at h
    change lowPart k z+radix k*(digitRow k n (highPart k z)).val (radix k) y=z
    rw [ih _ h.2,parts_recombine]
private def digitRows_val (k l w : ℕ) (m : ℤ) (n : ℕ) (z : ℤ) (h : tableFits k l w m n z=true) :
    (digitRows k l w n z).val (radix k) (radix l)=z := by
  induction n generalizing z with
  | zero => simpa [digitRows,ZnExpr.val] using (beq_iff_eq.mp h).symm
  | succ n ih =>
    simp only [tableFits,Bool.and_eq_true] at h
    change (digitRow k w (lowPart l z)).val _ _ + radix l*(digitRows k l w n (highPart l z)).val _ _=z
    rw [digitRow_val _ _ _ _ _ h.1,ih _ h.2,parts_recombine]

private def digitRow_mass (k : ℕ) {m a : ℤ} (ma : 0≤ m) (aa : 1≤a) (n : ℕ) (z : ℤ)
    (h : rowFits k m n z=true) : (digitRow k n z).mass a 1 ≤ (n:ℤ)*m*a^n := by
  induction n generalizing z with
  | zero => simp [digitRow,ZnExpr.mass]
  | succ n ih =>
    simp only [rowFits,Bool.and_eq_true,decide_eq_true_eq] at h
    have q : |lowPart k z|≤ m := h.1
    have ap : 0≤a := by omega
    have am : 1≤a^(n+1) := one_le_pow₀ aa
    change ((lowPart k z).natAbs:ℤ)+a*(digitRow k n (highPart k z)).mass a 1≤_
    rw [Int.natCast_natAbs]
    calc
      _ ≤ m*a^(n+1)+a*((n:ℤ)*m*a^n) := add_le_add (q.trans (le_mul_of_one_le_right ma am)) (mul_le_mul_of_nonneg_left (ih _ h.2) ap)
      _ = _ := by push_cast; rw [pow_succ]; ring
private def digitRows_mass (k l w : ℕ) {m a : ℤ} (ma : 0≤ m) (aa : 1≤a) (n : ℕ) (z : ℤ)
    (h : tableFits k l w m n z=true) : (digitRows k l w n z).mass a 1 ≤ (n:ℤ)*w*m*a^w := by
  induction n generalizing z with
  | zero => simp [digitRows,ZnExpr.mass]
  | succ n ih =>
    simp only [tableFits,Bool.and_eq_true] at h
    change (digitRow k w (lowPart l z)).mass a 1+1*(digitRows k l w n (highPart l z)).mass a 1≤_
    rw [one_mul]
    calc
      _ ≤ (w:ℤ)*m*a^w+(n:ℤ)*w*m*a^w := add_le_add (digitRow_mass _ ma aa _ _ h.1) (ih _ h.2)
      _ = _ := by push_cast; ring

private def znMass_nonneg (p : ZnExpr) {a b : ℤ} (ha : 0≤a) (hb : 0≤b) : 0≤p.mass a b := by
  induction p <;> simp_all only [ZnExpr.mass] <;> positivity
private def radixBound (e p : ZnExpr) (width rows mbit : ℕ) (a b : ℤ) :=
  decide (e.mass a 1+p.mass a 1*((rows:ℤ)*width*radix mbit*a^width)<b)
private def radixDivides (e p : ZnExpr) (a b : ℤ) := (p.val a b*(e.val a b / p.val a b)==e.val a b)
private def radix_on_curve (e p : ZnExpr) (k l w n m : ℕ)
    (h1 : radixBound e p w n m 1 (radix k)=true)
    (h2 : radixBound e p w n m (radix k) (radix l)=true)
    (hd : radixDivides e p (radix k) (radix l)=true)
    (ht : tableFits k l w (radix m) n (e.val (radix k) (radix l)/p.val (radix k) (radix l))=true)
    (x y : ℝ) (hz : p.val x y=0) : e.val x y=0 := by
  let a := radix k
  let b := radix l
  let z := e.val a b/p.val a b
  let Q := digitRows k l w n z
  have av : 1≤a := one_le_pow₀ (by norm_num)
  have mv : 0≤radix m := by unfold radix; positivity
  have q := digitRows_val _ _ _ _ _ _ ht
  have v := beq_iff_eq.mp hd
  have bound {c d : ℤ} (cc : 1≤c) (vv : radixBound e p w n m c d=true) : (e-p*Q).mass c 1<d := by
    have r := of_decide_eq_true vv
    change e.mass c 1+p.mass c 1*Q.mass c 1<d
    apply lt_of_le_of_lt _ r
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (digitRows_mass _ _ _ mv cc _ _ ht) (znMass_nonneg _ (by omega) (by norm_num)))
  have e0 := decode_ident (e-p*Q) a b (by omega) (bound le_rfl h1) (bound av h2) (by
    change e.val a b+ -(p.val a b*Q.val a b)=0
    change Q.val a b=z at q; change p.val a b*z=e.val a b at v
    rw [q,v]; ring) x y
  change e.val x y+ -(p.val x y*Q.val x y)=0 at e0
  simpa [hz] using e0

private def triSlice_from_values (e : Tri) (a b : ℤ) (j : ℕ)
    (h1 : (e.slice (j:ℤ)).mass 1 1 < a) (h2 : (e.slice (j:ℤ)).mass a 1 < b)
    (hv : e.value a b (j:ℤ)=0) : triSliceTest e a b j=true := by
  simp only [triSliceTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨h1,h2⟩,(e.slice_eval a b j).trans hv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall0 : (thirdErr.slice 0).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge0 : (thirdErr.slice 0).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue0 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (0:ℤ)=0 := by decide +kernel

private def thirdSlice0 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 0=true :=
  triSlice_from_values _ _ _ _ thirdSmall0 thirdLarge0 thirdValue0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall1 : (thirdErr.slice 1).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge1 : (thirdErr.slice 1).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue1 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (1:ℤ)=0 := by decide +kernel

private def thirdSlice1 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 1=true :=
  triSlice_from_values _ _ _ _ thirdSmall1 thirdLarge1 thirdValue1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall2 : (thirdErr.slice 2).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge2 : (thirdErr.slice 2).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue2 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (2:ℤ)=0 := by decide +kernel

private def thirdSlice2 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 2=true :=
  triSlice_from_values _ _ _ _ thirdSmall2 thirdLarge2 thirdValue2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall3 : (thirdErr.slice 3).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge3 : (thirdErr.slice 3).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue3 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (3:ℤ)=0 := by decide +kernel

private def thirdSlice3 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 3=true :=
  triSlice_from_values _ _ _ _ thirdSmall3 thirdLarge3 thirdValue3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall4 : (thirdErr.slice 4).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge4 : (thirdErr.slice 4).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue4 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (4:ℤ)=0 := by decide +kernel

private def thirdSlice4 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 4=true :=
  triSlice_from_values _ _ _ _ thirdSmall4 thirdLarge4 thirdValue4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall5 : (thirdErr.slice 5).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge5 : (thirdErr.slice 5).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue5 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (5:ℤ)=0 := by decide +kernel

private def thirdSlice5 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 5=true :=
  triSlice_from_values _ _ _ _ thirdSmall5 thirdLarge5 thirdValue5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdSmall6 : (thirdErr.slice 6).mass 1 1 < (2^64:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdLarge6 : (thirdErr.slice 6).mass (2^64:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def thirdValue6 : thirdErr.value (2^64:ℤ) (2^3300:ℤ) (6:ℤ)=0 := by decide +kernel

private def thirdSlice6 : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) 6=true :=
  triSlice_from_values _ _ _ _ thirdSmall6 thirdLarge6 thirdValue6

private def thirdChecks (i : Fin 7) : triSliceTest thirdErr (2^64:ℤ) (2^3300:ℤ) i=true := by
  fin_cases i
  · exact thirdSlice0
  · exact thirdSlice1
  · exact thirdSlice2
  · exact thirdSlice3
  · exact thirdSlice4
  · exact thirdSlice5
  · exact thirdSlice6

private def thirdKernel (t x y : ℝ) : thirdErr.value t x y=0 :=
  tri_decode thirdErr 6 (2^64:ℤ) (2^3300:ℤ) (by positivity) (by decide +kernel) thirdChecks t x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall0 : (resErr.slice 0).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge0 : (resErr.slice 0).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue0 : resErr.value (2^72:ℤ) (2^3300:ℤ) (0:ℤ)=0 := by decide +kernel

private def resSlice0 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 0=true :=
  triSlice_from_values _ _ _ _ resSmall0 resLarge0 resValue0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall1 : (resErr.slice 1).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge1 : (resErr.slice 1).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue1 : resErr.value (2^72:ℤ) (2^3300:ℤ) (1:ℤ)=0 := by decide +kernel

private def resSlice1 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 1=true :=
  triSlice_from_values _ _ _ _ resSmall1 resLarge1 resValue1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall2 : (resErr.slice 2).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge2 : (resErr.slice 2).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue2 : resErr.value (2^72:ℤ) (2^3300:ℤ) (2:ℤ)=0 := by decide +kernel

private def resSlice2 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 2=true :=
  triSlice_from_values _ _ _ _ resSmall2 resLarge2 resValue2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall3 : (resErr.slice 3).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge3 : (resErr.slice 3).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue3 : resErr.value (2^72:ℤ) (2^3300:ℤ) (3:ℤ)=0 := by decide +kernel

private def resSlice3 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 3=true :=
  triSlice_from_values _ _ _ _ resSmall3 resLarge3 resValue3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall4 : (resErr.slice 4).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge4 : (resErr.slice 4).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue4 : resErr.value (2^72:ℤ) (2^3300:ℤ) (4:ℤ)=0 := by decide +kernel

private def resSlice4 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 4=true :=
  triSlice_from_values _ _ _ _ resSmall4 resLarge4 resValue4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall5 : (resErr.slice 5).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge5 : (resErr.slice 5).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue5 : resErr.value (2^72:ℤ) (2^3300:ℤ) (5:ℤ)=0 := by decide +kernel

private def resSlice5 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 5=true :=
  triSlice_from_values _ _ _ _ resSmall5 resLarge5 resValue5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resSmall6 : (resErr.slice 6).mass 1 1 < (2^72:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resLarge6 : (resErr.slice 6).mass (2^72:ℤ) 1 < (2^3300:ℤ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def resValue6 : resErr.value (2^72:ℤ) (2^3300:ℤ) (6:ℤ)=0 := by decide +kernel

private def resSlice6 : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) 6=true :=
  triSlice_from_values _ _ _ _ resSmall6 resLarge6 resValue6

private def resChecks (i : Fin 7) : triSliceTest resErr (2^72:ℤ) (2^3300:ℤ) i=true := by
  fin_cases i
  · exact resSlice0
  · exact resSlice1
  · exact resSlice2
  · exact resSlice3
  · exact resSlice4
  · exact resSlice5
  · exact resSlice6

private def resKernel (t x y : ℝ) : resErr.value t x y=0 :=
  tri_decode resErr 6 (2^72:ℤ) (2^3300:ℤ) (by positivity) (by decide +kernel) resChecks t x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverFact0 : radixBound CoverE (CoverP 0 0) 125 19 234 1 (radix 300)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverFact1 : radixBound CoverE (CoverP 0 0) 125 19 234 (radix 300) (radix 45300)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverFact2 : radixDivides CoverE (CoverP 0 0) (radix 300) (radix 45300)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverFact3 : tableFits 300 45300 125 (radix 234) 19 (CoverE.val (radix 300) (radix 45300)/(CoverP 0 0).val (radix 300) (radix 45300))=true := by decide +kernel
private def CoverVerified (x y : ℝ) : (CoverP 0 0).val x y=0 → CoverE.val x y=0 :=
  radix_on_curve CoverE (CoverP 0 0) 300 45300 125 19 234 CoverFact0 CoverFact1 CoverFact2 CoverFact3 x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenFact0 : radixBound ElevenE (ElevenP 0 0) 65 65 256 1 (radix 330)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenFact1 : radixBound ElevenE (ElevenP 0 0) 65 65 256 (radix 330) (radix 26070)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenFact2 : radixDivides ElevenE (ElevenP 0 0) (radix 330) (radix 26070)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenFact3 : tableFits 330 26070 65 (radix 256) 65 (ElevenE.val (radix 330) (radix 26070)/(ElevenP 0 0).val (radix 330) (radix 26070))=true := by decide +kernel
private def ElevenVerified (x y : ℝ) : (ElevenP 0 0).val x y=0 → ElevenE.val x y=0 :=
  radix_on_curve ElevenE (ElevenP 0 0) 330 26070 65 65 256 ElevenFact0 ElevenFact1 ElevenFact2 ElevenFact3 x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleFact0 : radixBound DoubleE (DoubleP 0 0) 39 39 554 1 (radix 675)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleFact1 : radixBound DoubleE (DoubleP 0 0) 39 39 554 (radix 675) (radix 33750)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleFact2 : radixDivides DoubleE (DoubleP 0 0) (radix 675) (radix 33750)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleFact3 : tableFits 675 33750 39 (radix 554) 39 (DoubleE.val (radix 675) (radix 33750)/(DoubleP 0 0).val (radix 675) (radix 33750))=true := by decide +kernel
private def DoubleVerified (x y : ℝ) : (DoubleP 0 0).val x y=0 → DoubleE.val x y=0 :=
  radix_on_curve DoubleE (DoubleP 0 0) 675 33750 39 39 554 DoubleFact0 DoubleFact1 DoubleFact2 DoubleFact3 x y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverBranch1 : Nonempty (CurveBranch (CoverP 0 0) 1) :=
  make_curve_branch (CoverP 0 0) (d := 1) (M := 24) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverBranch3 : Nonempty (CurveBranch (CoverP 0 0) 3) :=
  make_curve_branch (CoverP 0 0) (d := 3) (M := 26) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverBranch5 : Nonempty (CurveBranch (CoverP 0 0) 5) :=
  make_curve_branch (CoverP 0 0) (d := 5) (M := 30) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverBranch15 : Nonempty (CurveBranch (CoverP 0 0) 15) :=
  make_curve_branch (CoverP 0 0) (d := 15) (M := 60) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient00 : checkGrad CoverP 0 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient01 : checkGrad CoverP 0 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient02 : checkGrad CoverP 0 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient10 : checkGrad CoverP 1 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient11 : checkGrad CoverP 1 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def CoverGradient20 : checkGrad CoverP 2 0=true := by decide +kernel
private def CoverGrad : ∀ i j : ℕ, i+j≤2 → checkGrad CoverP i j=true
  | 0, 0, _ => CoverGradient00
  | 0, 1, _ => CoverGradient01
  | 0, 2, _ => CoverGradient02
  | 1, 0, _ => CoverGradient10
  | 1, 1, _ => CoverGradient11
  | 2, 0, _ => CoverGradient20
  | 0, n+3, h => by omega
  | 1, n+2, h => by omega
  | 2, n+1, h => by omega
  | n+3, j, h => by omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenBranch11 : Nonempty (CurveBranch (ElevenP 0 0) 11) :=
  make_curve_branch (ElevenP 0 0) (d := 11) (M := 132) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient00 : checkGrad ElevenP 0 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient01 : checkGrad ElevenP 0 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient02 : checkGrad ElevenP 0 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient10 : checkGrad ElevenP 1 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient11 : checkGrad ElevenP 1 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ElevenGradient20 : checkGrad ElevenP 2 0=true := by decide +kernel
private def ElevenGrad : ∀ i j : ℕ, i+j≤2 → checkGrad ElevenP i j=true
  | 0, 0, _ => ElevenGradient00
  | 0, 1, _ => ElevenGradient01
  | 0, 2, _ => ElevenGradient02
  | 1, 0, _ => ElevenGradient10
  | 1, 1, _ => ElevenGradient11
  | 2, 0, _ => ElevenGradient20
  | 0, n+3, h => by omega
  | 1, n+2, h => by omega
  | 2, n+1, h => by omega
  | n+3, j, h => by omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleBranch2 : Nonempty (CurveBranch (DoubleP 0 0) 2) :=
  make_curve_branch (DoubleP 0 0) (d := 2) (M := 18) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient00 : checkGrad DoubleP 0 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient01 : checkGrad DoubleP 0 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient02 : checkGrad DoubleP 0 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient10 : checkGrad DoubleP 1 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient11 : checkGrad DoubleP 1 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def DoubleGradient20 : checkGrad DoubleP 2 0=true := by decide +kernel
private def DoubleGrad : ∀ i j : ℕ, i+j≤2 → checkGrad DoubleP i j=true
  | 0, 0, _ => DoubleGradient00
  | 0, 1, _ => DoubleGradient01
  | 0, 2, _ => DoubleGradient02
  | 1, 0, _ => DoubleGradient10
  | 1, 1, _ => DoubleGradient11
  | 2, 0, _ => DoubleGradient20
  | 0, n+3, h => by omega
  | 1, n+2, h => by omega
  | 2, n+1, h => by omega
  | n+3, j, h => by omega

private def landD := (ZnExpr.x^2 * (1-ZnExpr.x^2))
private def landA := (4*ZnExpr.x*(1-ZnExpr.x)^2)
private def landB := ((1+ZnExpr.x)^4)
private def doubleParamErr := homExpr 8 8 (16+256*landD^2) landD
  (16*landB^2+256*landA^2) (landA*landB) (DoubleP 0 0).terms

private def doubleTest (e : ZnExpr) : Bool :=
  let a : ℤ := 2^500
  let b : ℤ := a^160
  (e.mass 1 1 < a) && (e.mass a 1 < b) && (e.val a b == 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def doubleParamCheck : doubleTest doubleParamErr=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def doubleDegreeCheck : dimCheck (DoubleP 0 0).terms 8 8 = true := by decide +kernel

set_option maxRecDepth 4000 in
private def double_zero (h : ℝ) (hpos : 0<h) (htop : h<1) :
    (DoubleP 0 0).val (levelB (1-h^2)) (levelB (((1-h)/(1+h))^2))=0 := by
  let a : ℤ := 2^500
  let b : ℤ := a^160
  have H : (doubleParamErr.mass 1 1 < a ∧ doubleParamErr.mass a 1 < b) ∧ doubleParamErr.val a b=0 := by
    simpa only [doubleTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using doubleParamCheck
  have ht := decode_ident doubleParamErr a b (by dsimp [a]; positivity) H.1.1 H.1.2 H.2 h (0:ℝ)
  let D := h^2*(1-h^2)
  let A := 4*h*(1-h)^2
  let B := (1+h)^4
  have pp : 0<1-h^2 := by nlinarith only [mul_pos (sub_pos.mpr htop) (by linarith : 0<1+h)]
  have d0 : D≠0 := (mul_pos (sq_pos_of_pos hpos) pp).ne'
  have a0 : A≠0 := by dsimp [A]; have hh := sub_pos.mpr htop; positivity
  have b0 : B≠0 := by dsimp [B]; positivity
  have numer (z : ℝ) (hz : z≠0) : (16+256*z^2)/z=16/z+256*z := by field_simp <;> ring
  have ef : (16+256*D^2)/D = levelB (1-h^2) := by rw [numer _ d0]; unfold levelB; dsimp only [D]; ring_nf
  have uv : ((1-h)/(1+h))^2*(1-((1-h)/(1+h))^2)=A/B := by
    dsimp only [A,B]; field_simp [show 1+h≠0 by positivity] <;> ring
  have es : (16*B^2+256*A^2)/(A*B)=levelB (((1-h)/(1+h))^2) := by
    unfold levelB; rw [show 256*(((1-h)/(1+h))^2)*(1-((1-h)/(1+h))^2)=256*(A/B) by rw [← uv]; ring,uv]
    field_simp [a0,b0] <;> ring
  rw [doubleParamErr,homExpr_val] at ht
  have zz : landD.val h (0:ℝ)=D := by simp only [landD,D,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
  have za : landA.val h (0:ℝ)=A := by simp only [landA,A,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
  have zb : landB.val h (0:ℝ)=B := by simp only [landB,B,ZnExpr.vadd,ZnExpr.vsub,ZnExpr.vmul,ZnExpr.vpow,ZnExpr.vnat,ZnExpr.val]; norm_num
  change homTerms 8 8 (16+256*(landD.val h 0)^2) (landD.val h 0) (16*(landB.val h 0)^2+256*(landA.val h 0)^2) (landA.val h 0*landB.val h 0) _=0 at ht
  rw [zz,za,zb] at ht
  rw [hom_values _ _ _ doubleDegreeCheck _ _ _ _ d0 (mul_ne_zero a0 b0),terms_val,ef,es] at ht
  exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (pow_ne_zero _ d0) (pow_ne_zero _ (mul_ne_zero a0 b0)))

private def thetaB_double_curve {y : ℝ} (hy : 0<y) :
    (DoubleP 0 0).val (thetaB y) (thetaB (2*y)) = 0 := by
  have hp : 0<tH y := pow_pos (div_pos (th_alt_pos hy) (th_pos hy)) _
  have ht : tH y<1 := by nlinarith [tH_lambda hy,(lambda_range hy).1]
  unfold thetaB; rw [← tH_lambda hy,lambda_dup hy]; exact double_zero _ hp ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def selfDims : dimCheck (ElevenP 0 0).terms 12 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def doubleLeading : weightCheck 2 18 (DoubleP 0 0).terms=true ∧ ((curveFace (DoubleP 0 0) 2 18).dif true).val (0:ℤ) 1≠0 := by decide +kernel

private theorem physical_coordinate : LogCoordinate connectionX physicalW := by
  have h := eventually_gt_atTop (8:ℝ)
  exact ⟨h.mono fun _ p=>physical_analytic p,h.mono fun _ p=>physical_pos p,physical_top,physical_log,h.mono fun _ p=>physical_schwarz thirdKernel p⟩

theorem sun_series_identity : HasSum (fun n : ℕ=>(39480*(n:ℝ)+7321)/(-29700:ℝ)^n*(T 14 1 n:ℝ)*(T 11 (-11) n:ℝ)^2)
    (6795*Real.sqrt 5/Real.pi) := by
  have xw : (physicalW ∘ mirrorX)=ᶠ[atTop] id := (eventually_gt_atTop (physicalW 9)).mono fun _ h=>(physical_chart.right h.le).2
  have localRelations := cover_local_equations physical_coordinate physical_chart.inv_top xw
    (Classical.choice CoverBranch1) (Classical.choice CoverBranch3) (Classical.choice CoverBranch5) (Classical.choice CoverBranch15)
    (Classical.choice ElevenBranch11) (Classical.choice DoubleBranch2) CoverGrad ElevenGrad DoubleGrad
    CoverVerified ElevenVerified DoubleVerified doubleLeading.1 doubleLeading.2 (fun _ hy=>thetaB_double_curve hy)
  rw [← cm_period_value resKernel ElevenGrad selfDims localRelations]
  exact weighted_sum

end OMA.SunProof

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_05456.main := by
  exact OMA.SunProof.sun_series_identity

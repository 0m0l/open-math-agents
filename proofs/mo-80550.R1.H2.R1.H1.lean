import OMAReductions.R_mo_80550_R1_H2_R1
import Mathlib

/-!
# Width-bounded form of the MathOverflow 80550 reduction

The algebraic and ordering arguments below come from merged Left to Solve PR
#120702 (`reductions/mo-80550.R1.lean`). The original statement of the
reduction hides those arguments inside one proof. This specialization carries
the upper bound on the outer width through the same proof, and makes the
right-hand monotonicity available for checking first-crossing certificates.
-/

namespace Pascal80550
open Polynomial Finset Filter Set
open OMA.S_mo_80550
open scoped Topology
noncomputable section

def H1UpTo (W : ℕ) : Prop :=
  ∀ i r : ℕ, 0 < i → i < r → ∀ t : ℕ,
  let w := i + 1 + r
  let P (z : ℕ) := ∏ k ∈ range w, (z+k+1)
  8 < w → w ≤ W → P t < (t+i+1)^w →
  let k := sInf {s : ℕ | P t * (s+r+1)^w ≤ P s * (t+i+1)^w}
  P t * (k+r+1)^w < P k * (t+i+1)^w

def H2UpTo (W : ℕ) : Prop :=
  ∀ i v r : ℕ, 0 < i → 2 ≤ v → i < r → ∀ t : ℕ,
  let w := i+v+r
  let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
  8 < w → w ≤ W → P w t ^ v < P v (t+i) ^ w →
  let k := sInf {s : ℕ | P w t ^ v * P v (s+r)^w ≤ P w s ^ v * P v (t+i)^w}
  P w t ^ v * P v (k+r)^w < P w k ^ v * P v (t+i)^w
 
def RightCrossMono : Prop :=
  ∀ {i v r t s u : ℕ}, i < r → 0 < v → s ≤ u →
    let w := i+v+r
    let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
    P w t^v * P v (s+r)^w ≤ P w s^v * P v (t+i)^w →
      P w t^v * P v (u+r)^w ≤ P w u^v * P v (t+i)^w

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 4000 in
private theorem bridge : RightCrossMono ∧ (∀ W : ℕ, H1UpTo W → H2UpTo W → ∀ n : ℕ, 2 ≤ n →
      Set.InjOn (f n) {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 ≤ n ∧ p.1 + p.2 ≠ n ∧ p.2 - p.1 ≤ W}) := by
  classical
  have pow_value (n a b : ℕ) (hab : a < b) :
      f n (a,b) ^ (b-a) = (n.choose a : ℝ) / n.choose b := by
    unfold f
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n.choose a : ℝ) / n.choose b),
      Nat.cast_sub hab.le]
    have h : (b:ℝ) - a ≠ 0 := by exact_mod_cast (show (b:ℤ) - a ≠ 0 by omega)
    rw [one_div, inv_mul_cancel₀ h, Real.rpow_one]

  let w (n k : ℕ) : ℝ := Real.log ((k+1:ℝ)/(n-k))

  let M (n a b : ℕ) : ℝ :=
    ((Real.log (n.choose a)) - Real.log (n.choose b)) / ((b:ℝ)-a)

  have step (n k : ℕ) (hk : k < n) :
      Real.log (n.choose k) - Real.log (n.choose (k+1)) = w n k := by
    have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
    have h2 : (n.choose (k+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have h3 : (n:ℝ)-k ≠ 0 := by exact_mod_cast (show (n:ℤ) - k ≠ 0 by omega)
    dsimp only [w]
    rw [← Real.log_div h1 h2]
    congr 1
    rw [div_eq_div_iff h2 h3, ← Nat.cast_sub hk.le]
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_succ_right_eq n k).symm :
      n.choose k * (n-k) = (k+1) * n.choose (k+1))

  have w_lt {n a b : ℕ} (hab : a < b) (hbn : b < n) : w n a < w n b := by
    have h1 : (0:ℝ) < n - b := by exact_mod_cast (show (0:ℤ) < n-b by omega)
    have h2 : (0:ℝ) < n - a := by exact_mod_cast (show (0:ℤ) < n-a by omega)
    have hne : (a:ℝ) < b := by exact_mod_cast hab
    apply Real.strictMonoOn_log (div_pos (by positivity) h2) (div_pos (by positivity) h1)
    apply (div_lt_div_iff₀ h2 h1).mpr
    nlinarith [(show (0:ℝ) < (b-a)*(n+1) by positivity : (0:ℝ) < (b-a)*(n+1))]

  have telescopes {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
      (∑ i ∈ Ico a b, w n i) = Real.log (n.choose a) - Real.log (n.choose b) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hi : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by ext j; simp; omega
      rw [hi, Finset.sum_insert (by simp), ih (by omega), ← step n b (by omega)]
      ring

  have log_f (n a b : ℕ) (hab : a < b) (hbn : b ≤ n) :
      Real.log (f n (a,b)) = M n a b := by
    have h1 : 0 < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (hab.le.trans hbn)
    have h2 : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
    simp only [f, M, Real.log_rpow (div_pos h1 h2), Real.log_div h1.ne' h2.ne']
    ring

  have consecutive_slope_lt {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c ≤ n) :
      M n a b < M n b c := by
    have av1 : (∑ i ∈ Ico a b, w n i) < ∑ _i ∈ Ico a b, w n b := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.nonempty_Ico.mpr hab
      · intro i hi
        exact w_lt (Finset.mem_Ico.mp hi).2 (by omega)
    have av2 : (∑ _i ∈ Ico b c, w n b) ≤ ∑ i ∈ Ico b c, w n i := by
      apply Finset.sum_le_sum
      intro i hi
      rcases (Finset.mem_Ico.mp hi).1.eq_or_lt with e|h
      · rw [e]
      · exact (w_lt h ((Finset.mem_Ico.mp hi).2.trans_le hcn)).le
    have h1 : (0:ℝ) < b-a := by exact_mod_cast (show (0:ℤ)<b-a by omega)
    have h2 : (0:ℝ) < c-b := by exact_mod_cast (show (0:ℤ)<c-b by omega)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le,
      Nat.cast_sub hbc.le, telescopes hab.le (hbc.le.trans hcn), telescopes hbc.le hcn] at av1 av2
    calc
      M n a b < w n b := (div_lt_iff₀ h1).mpr (by linarith)
      _ ≤ M n b c := (le_div_iff₀ h2).mpr (by linarith)

  have subdivide {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hcn : c ≤ n) :
      M n a b < M n a c ∧ M n a c < M n b c := by
    have h1 : (0:ℝ) < b-a := by exact_mod_cast (show (0:ℤ)<b-a by omega)
    have h2 : (0:ℝ) < c-b := by exact_mod_cast (show (0:ℤ)<c-b by omega)
    have h3 : (0:ℝ) < c-a := by linarith
    have h := consecutive_slope_lt hab hbc hcn
    unfold M at *
    rw [div_lt_div_iff₀ h1 h2] at h
    exact ⟨(div_lt_div_iff₀ h1 h3).mpr (by linarith),(div_lt_div_iff₀ h3 h2).mpr (by linarith)⟩

  have endpoint_monotone {n a b c d : ℕ} (hab : a < b) (hcd : c < d) (hdn : d ≤ n)
      (hac : a ≤ c) (hbd : b ≤ d) (hdiff : (a,b) ≠ (c,d)) : f n (a,b) < f n (c,d) := by
    have h : M n a b < M n c d := by
      rcases hac.eq_or_lt with rfl|h
      · exact (subdivide hab (show b < d by by_contra! hh; exact hdiff (by congr 1; omega)) hdn).1
      rcases hbd.eq_or_lt with rfl|h'
      · exact (subdivide h hcd hdn).2
      · exact (subdivide hab h' hdn).1.trans (subdivide h hcd hdn).2
    rw [← log_f n a b hab (hbd.trans hdn), ← log_f n c d hcd hdn] at h
    have pos (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) : 0 < f n (u,v) := by
      apply Real.rpow_pos_of_pos
      exact div_pos (by exact_mod_cast Nat.choose_pos hu) (by exact_mod_cast Nat.choose_pos hv)
    exact (Real.log_lt_log_iff (pos _ _ (hab.le.trans (hbd.trans hdn)) (hbd.trans hdn))
      (pos _ _ (hcd.le.trans hdn) hdn)).mp h

  let U (i w : ℕ) : ℝ[X] := ∏ k ∈ range w, (X + C ((i:ℝ)+k+1))

  let R (i v w : ℕ) (t : ℕ) : ℝ := ((U 0 w).eval (t:ℝ))^v / ((U i v).eval (t:ℝ))^w

  have U_succ (i w : ℕ) : U i (w+1) = U i w * (X+C ((i:ℝ)+w+1)) := by simp [U,prod_range_succ]

  have U_info (i w : ℕ) : (U i w).Monic ∧ (U i w).natDegree = w ∧
      2*(U i w).nextCoeff = (w:ℝ)*(2*i+w+1) := by
    induction w with
    | zero => simp [U, nextCoeff]
    | succ w ih =>
      rcases ih with ⟨hm,hd,hc⟩
      have hf := monic_X_add_C ((i:ℝ)+w+1)
      rw [U_succ]
      refine ⟨hm.mul hf, by rw [natDegree_mul hm.ne_zero hf.ne_zero, hd, natDegree_X_add_C], ?_⟩
      rw [hm.nextCoeff_mul hf, nextCoeff_X_add_C, Nat.cast_succ]
      linarith

  have pow_next {P : ℝ[X]} (hm : P.Monic) (v : ℕ) : (P^v).nextCoeff = (v:ℝ)*P.nextCoeff := by
    induction v with
    | zero => simp [nextCoeff]
    | succ v ih => rw [pow_succ,(hm.pow v).nextCoeff_mul hm,ih,Nat.cast_succ]; ring

  have sign_of_next {A B : ℝ[X]} (ha : A.Monic) (hb : B.Monic)
      (hd : A.natDegree = B.natDegree) (hn : 0 < A.natDegree) (h : B.nextCoeff < A.nextCoeff) :
      ∀ᶠ t : ℕ in atTop, B.eval (t:ℝ) < A.eval (t:ℝ) := by
    let e := A.natDegree - 1
    have hc : (A-B).coeff e = A.nextCoeff-B.nextCoeff := by
      simp [e,nextCoeff_of_natDegree_pos hn, nextCoeff_of_natDegree_pos (hd ▸ hn), hd]
    have hdg : (A-B).natDegree ≤ e := by
      have hdeg : (A - B).degree < A.degree :=
        degree_sub_lt_left (by rw [degree_eq_natDegree ha.ne_zero, degree_eq_natDegree hb.ne_zero,hd]) ha.ne_zero (by rw [ha.leadingCoeff,hb.leadingCoeff])
      by_cases hab : A-B = 0
      · simp [hab]
      · have := (natDegree_lt_natDegree_iff hab).mpr hdeg
        dsimp [e]; omega
    have hdegree : (A-B).natDegree = e :=
      le_antisymm hdg (le_natDegree_of_ne_zero (by rw [hc]; linarith))
    have hlc : 0 < (A-B).leadingCoeff := by rw [leadingCoeff,hdegree,hc]; linarith
    obtain ⟨x,hx⟩ := (finite_setOfPred_isRoot (p := A-B) (by intro he; simp [he] at hlc)).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop N] with t ht
    have hroot (y : ℝ) (hy : (A-B).IsRoot y) : y < (t:ℝ) :=
      (hx hy).trans_lt (hN.trans_le (by exact_mod_cast ht))
    simpa using (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroot hlc.le)

  have U_pos (i w t : ℕ) : 0 < (U i w).eval (t : ℝ) := by
    simp [U,eval_prod]
    exact Finset.prod_pos (fun k _ => by positivity)

  have eventual_left {i v w : ℕ} (hv : 0<v) (hi : i+v≤w) (hs : 2*i+v<w) :
      ∀ᶠ t : ℕ in atTop, 1 < R i v w t := by
    obtain ⟨ha,hda,hca⟩ := U_info 0 w
    obtain ⟨hb,hdb,hcb⟩ := U_info i v
    have hw : 0<w := by omega
    have h : ∀ᶠ t : ℕ in atTop, ((U i v)^w).eval (t:ℝ) < ((U 0 w)^v).eval (t:ℝ) := by
      apply sign_of_next (ha.pow v) (hb.pow w)
      · simp [natDegree_pow, hda,hdb,Nat.mul_comm]
      · simp [natDegree_pow,hda,hw,hv]
      · rw [pow_next ha, pow_next hb]
        simp only [Nat.cast_zero, mul_zero, zero_add] at hca
        have hp : 0 < (w:ℝ)*(v:ℝ)*((w:ℝ)-(2*i+v)) := by
          apply mul_pos (by positivity)
          exact_mod_cast (show (0:ℤ)< w-(2*i+v) by omega)
        nlinarith [congrArg (fun x:ℝ=>(v:ℝ)*x) hca, congrArg (fun x:ℝ=>(w:ℝ)*x) hcb]
    filter_upwards [h] with t ht
    apply (one_lt_div (pow_pos (U_pos i v t) _)).mpr
    simpa using ht

  have eventual_right {i v w : ℕ} (hv : 0<v) (hi : i+v≤w) (hs : w<2*i+v) :
      ∀ᶠ t : ℕ in atTop, R i v w t < 1 := by
    obtain ⟨ha,hda,hca⟩ := U_info 0 w
    obtain ⟨hb,hdb,hcb⟩ := U_info i v
    have hw : 0<w := by omega
    have h : ∀ᶠ t : ℕ in atTop, ((U 0 w)^v).eval (t:ℝ) < ((U i v)^w).eval (t:ℝ) := by
      apply sign_of_next (hb.pow w) (ha.pow v)
      · simp [natDegree_pow,hda,hdb,Nat.mul_comm]
      · simp [natDegree_pow,hdb,hw,hv]
      · rw [pow_next ha,pow_next hb]
        simp only [Nat.cast_zero,mul_zero,zero_add] at hca
        have hp : 0 < (w:ℝ)*(v:ℝ)*((2*i+v)-(w:ℝ)) := by
          apply mul_pos (by positivity)
          exact_mod_cast (show (0:ℤ)< (2*i+v)-w by omega)
        nlinarith [congrArg (fun x:ℝ=>(v:ℝ)*x) hca,congrArg (fun x:ℝ=>(w:ℝ)*x) hcb]
    filter_upwards [h] with t ht
    apply (div_lt_one (pow_pos (U_pos i v t) _)).mpr
    simpa using ht

  have U_factorial (i w t : ℕ) :
      (U i w).eval (t:ℝ) * (t+i).factorial = (t+i+w).factorial := by
    induction w with
    | zero => simp [U]
    | succ w ih =>
      rw [U_succ,eval_mul,eval_add,eval_X,eval_C,← Nat.add_assoc, Nat.factorial_succ]
      push_cast
      linear_combination ((t:ℝ)+i+w+1)*ih

  have ratio_bridge (i r v t s : ℕ) (hv : 0<v) :
      f (t+i+v+r+s) (t+i,t+i+v)^v = (U i v).eval (t:ℝ)/(U r v).eval (s:ℝ) := by
    let n := t+i+v+r+s
    have h1 : t+i ≤ n := by dsimp [n]; omega
    have h2 : t+i+v ≤ n := by dsimp [n]; omega
    have hc1 : (n.choose (t+i) : ℝ) * (t+i).factorial * (s+r+v).factorial = n.factorial := by
      have hh : n-(t+i) = s+r+v := by dsimp [n]; omega
      exact_mod_cast (hh ▸ Nat.choose_mul_factorial_mul_factorial h1)
    have hc2 : (n.choose (t+i+v) : ℝ) * (t+i+v).factorial * (s+r).factorial = n.factorial := by
      have hh : n-(t+i+v) = s+r := by dsimp [n]; omega
      exact_mod_cast (hh ▸ Nat.choose_mul_factorial_mul_factorial h2)
    have hx := U_factorial i v t
    have hy := U_factorial r v s
    have hm := pow_value n (t+i) (t+i+v) (by omega)
    rw [show t+i+v-(t+i)=v by omega] at hm
    change f n (t+i,t+i+v) ^ v = _
    rw [hm,div_eq_div_iff (by exact_mod_cast (Nat.choose_pos h2).ne') (U_pos r v s).ne']
    rw [← hy] at hc1
    rw [← hx] at hc2
    have hp : (0:ℝ)< (t+i).factorial * ((s+r).factorial:ℝ) := by positivity
    apply mul_right_cancel₀ hp.ne'
    linear_combination hc1-hc2

  have shape_of_collision (i r v t s : ℕ) (hv : 0<v)
      (he : f (t+i+v+r+s) (t,t+i+v+r) = f (t+i+v+r+s) (t+i,t+i+v)) :
      R i v (i+v+r) t = R r v (i+v+r) s := by
    let w := i+v+r
    let n := t+i+v+r+s
    have hw : 0<w := by dsimp [w]; omega
    have h1 : f n (t,t+i+v+r)^w = (U 0 w).eval (t:ℝ)/(U 0 w).eval (s:ℝ) := by
      simpa only [Nat.add_zero, add_assoc,n,w] using ratio_bridge 0 0 w t s hw
    have h2 := ratio_bridge i r v t s hv
    have e : ((U 0 w).eval (t:ℝ)/(U 0 w).eval (s:ℝ))^v =
        ((U i v).eval (t:ℝ)/(U r v).eval (s:ℝ))^w := by
      rw [← h1, ← h2]
      change (f (t+i+v+r+s) (t, t+i+v+r)^w)^v = _
      rw [he,← pow_mul,Nat.mul_comm,pow_mul]
    simp only [div_pow] at e
    have e' := (div_eq_div_iff (pow_ne_zero _ (U_pos 0 w s).ne') (pow_ne_zero _ (U_pos r v s).ne')).mp e
    exact (div_eq_div_iff (pow_ne_zero _ (U_pos i v t).ne') (pow_ne_zero _ (U_pos r v s).ne')).mpr (by linarith only [e'])

  have slope_symmetric_log {A u v : ℝ} (hu : 0<u) (huv : u<v) (hv : v<A) :
      (Real.log (A+u)-Real.log (A-u))/u < (Real.log (A+v)-Real.log (A-v))/v := by
    let F (x:ℝ) := Real.log (A+x)-Real.log (A-x)
    have ha : 0<A := by linarith
    have der (x : ℝ) (hx : x∈Ico 0 A) : HasDerivAt F (2*A/(A^2-x^2)) x := by
      have hx1 : 0<A+x := by linarith [hx.1]
      have hx2 : 0<A-x := by linarith [hx.2]
      have hz : A^2-x^2≠0 := by nlinarith [mul_pos hx1 hx2]
      have h1 := (((hasDerivAt_const x A).add (hasDerivAt_id x)).log hx1.ne').sub
        (((hasDerivAt_const x A).sub (hasDerivAt_id x)).log hx2.ne')
      have hs : 2*A/(A^2-x^2) = (0+1)/(A+x)-(0-1)/(A-x) := by
        field_simp
        <;> ring
      rw [hs]
      exact h1
    have convexF : StrictConvexOn ℝ (Ico 0 A) F := by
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
      (show (0:ℝ)∈Ico 0 A from ⟨le_rfl,ha⟩) (show v∈Ico 0 A from ⟨by linarith,hv⟩) hu huv
    simp only [F,add_zero,sub_zero,sub_self] at h
    rw [div_lt_div_iff₀ hu (sub_pos.mpr huv)] at h
    exact (div_lt_div_iff₀ hu (by linarith)).mpr (by linarith)

  have endpoint_ratio_lt (x : ℝ) (hx : 0<x) {i v w : ℕ} (hv : 0<v) (hvw : v<w)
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

  have U_step (i w t : ℕ) : (U i w).eval ((t:ℝ)+1)*((t:ℝ)+i+1) =
      (U i w).eval (t:ℝ)*((t:ℝ)+i+w+1) := by
    induction w with
    | zero => simp [U]
    | succ w ih =>
      rw [U_succ]
      simp only [eval_mul,eval_add,eval_X,eval_C,Nat.cast_succ]
      linear_combination ((t:ℝ)+i+w+2)*ih

  have strictMono_shape {i v w : ℕ} (hv : 0<v) (hvw : v<w) (hmid : w≤2*i+v) :
      StrictMono (R i v w) := by
    apply strictMono_nat_of_lt_succ
    intro t
    have h := endpoint_ratio_lt ((t:ℝ)+1) (by positivity) hv hvw hmid
    have ha (i w : ℕ) : (U i w).eval ((t:ℝ)+1)/(U i w).eval (t:ℝ) =
        ((t:ℝ)+1+i+w)/((t:ℝ)+1+i) := by
      apply (div_eq_div_iff (U_pos i w t).ne' (by positivity)).mpr
      convert U_step i w t using 1 <;> ring
    rw [← ha i v, show ((t:ℝ)+1+w)/((t:ℝ)+1) = (U 0 w).eval ((t:ℝ)+1)/(U 0 w).eval (t:ℝ) by simpa using (ha 0 w).symm,
      div_pow,div_pow,div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos 0 w t) _)] at h
    apply (div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos i v (t+1)) _)).mpr
    simpa [R,mul_comm] using h

  have shape_decreases_in_offset {i r v w : ℕ} (hir : i<r) (hv : 0<v) (hw : 0<w) (t : ℕ) :
      R r v w t < R i v w t := by
    have h : (U i v).eval (t:ℝ) < (U r v).eval (t:ℝ) := by
      simp only [U,eval_prod,eval_add,eval_X,eval_C]
      apply Finset.prod_lt_prod_of_nonempty
      · intro k hk; positivity
      · intro k hk
        have : (i:ℝ)<r := by exact_mod_cast hir
        linarith
      · exact ⟨0,mem_range.mpr hv⟩
    exact div_lt_div_of_pos_left (pow_pos (U_pos 0 w t) _) (pow_pos (U_pos i v t) _)
      (pow_lt_pow_left₀ h (U_pos i v t).le hw.ne')

  have canonical_collision {i r v t s : ℕ} (hir : i<r) (hv : 0<v)
      (eq : R i v (i+v+r) t = R r v (i+v+r) s) :
      t<s ∧ R i v (i+v+r) t < 1 ∧ s = sInf {k : ℕ | R i v (i+v+r) t ≤ R r v (i+v+r) k} := by
    let w := i+v+r
    have hm : StrictMono (R r v w) := strictMono_shape hv (by dsimp [w]; omega) (by dsimp [w]; omega)
    have h0 := shape_decreases_in_offset (w:=w) hir hv (by dsimp [w]; omega) t
    have ht : t<s := hm.lt_iff_lt.mp (eq ▸ h0)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_right (i:=r) (w:=w) hv (by dsimp [w]; omega) (by dsimp [w]; omega))
    have hh : R r v w s < 1 := (hm.monotone (le_max_left s N)).trans_lt (hN _ (le_max_right s N))
    refine ⟨ht,eq.trans_lt hh,le_antisymm ?_ ?_⟩
    · apply le_csInf
      · exact ⟨s,eq.le⟩
      · intro k hk
        exact hm.le_iff_le.mp (eq ▸ hk)
    · apply Nat.sInf_le
      exact eq.le

  have same_center {i v t s : ℕ} (hi : 0 < i) (hv : 0<v)
      (eq : R i v (i+v+i) t = R i v (i+v+i) s) : t=s :=
    (strictMono_shape hv (by omega : v < i+v+i) (by omega)).injective eq

  have high_small (i r v k : ℕ) (hi : 0 < i) (hir : i < r) (hv : 0 < v) (hw : i+v+r≤8) :
      1 < R i v (i+v+r) (2+k) := by
    apply (one_lt_div (pow_pos (U_pos i v (2+k)) _)).mpr
    apply sub_pos.mp
    have h1 : i≤3 := by omega
    have h2 : r≤6 := by omega
    have h3 : v≤5 := by omega
    interval_cases i <;> interval_cases r <;> interval_cases v <;> try omega
    all_goals
      norm_num only [U,Finset.prod_range_succ,Finset.prod_range_zero,eval_mul,eval_add,
        eval_C,eval_X,eval_one,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,Nat.reduceAdd]
      ring_nf
      positivity

  have skip_threshold {i r v w t s k : ℕ} (mono : StrictMono (R r v w))
      (hlo : R r v w k < R i v w t) (hhi : R i v w t < R r v w (k+1)) :
      R i v w t ≠ R r v w s := by
    intro eq
    rw [eq] at hlo hhi
    have := mono.lt_iff_lt.mp hlo
    have := mono.lt_iff_lt.mp hhi
    omega


  have width_eight_shape {i r v t s : ℕ} (hi : 0 < i) (hir : i < r) (hv : 0 < v) (hw : i+v+r≤8) :
      R i v (i+v+r) t ≠ R r v (i+v+r) s := by
    intro eq
    have h := (canonical_collision hir hv eq).2.1
    have ht : t<2 := by
      by_contra! H
      have := high_small i r v (t-2) hi hir hv hw
      rw [show 2+(t-2)=t by omega] at this
      linarith
    have H := h
    have mono := strictMono_shape (i:=r) (v:=v) (w:=i+v+r) hv (by omega) (by omega)
    have h1 : i≤3 := by omega
    have h2 : r≤6 := by omega
    have h3 : v≤5 := by omega
    interval_cases i <;> interval_cases r <;> interval_cases v <;> try omega
    all_goals interval_cases t <;> norm_num [R,U,Finset.prod_range_succ] at H
    all_goals
      first
      | (apply skip_threshold (k:=240) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=19) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=7) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=54) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)
      | (apply skip_threshold (k:=11) mono _ _ eq <;> norm_num [R,U,Finset.prod_range_succ] <;> done)

  have shape_comparison (i r v w t s : ℕ) :
      let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
      (R i v w t < 1 ↔ P w t ^ v < P v (t+i)^w) ∧
      (R i v w t ≤ R r v w s ↔ P w t^v*P v (s+r)^w ≤ P w s^v*P v (t+i)^w) ∧
      (R i v w t < R r v w s ↔ P w t^v*P v (s+r)^w < P w s^v*P v (t+i)^w) := by
    let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
    have castU (i v t : ℕ) : (U i v).eval (t:ℝ) = (P v (t+i) : ℕ) := by
      simp only [U, P, eval_prod,eval_add,eval_X,eval_C,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
      apply Finset.prod_congr rfl
      intro k hk; ring
    dsimp only
    dsimp only [R]
    rw [div_lt_one (pow_pos (U_pos i v t) _),
      div_le_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos r v s) _),
      div_lt_div_iff₀ (pow_pos (U_pos i v t) _) (pow_pos (U_pos r v s) _)]
    simp only [castU,Nat.add_zero]
    norm_cast

  have canonical_forbidden {W : ℕ} (h1 : H1UpTo W) (h2 : H2UpTo W) {i r v t s : ℕ}
      (hi : 0 < i) (hir : i<r) (hv : 0<v) (hw : i+v+r ≤ W) :
      R i v (i+v+r) t ≠ R r v (i+v+r) s := by
    intro eq
    let w := i+v+r
    let P (h z : ℕ) := ∏ k ∈ range h, (z+k+1)
    obtain ⟨_,hb,hs⟩ := canonical_collision hir hv eq
    by_cases small : w ≤ 8
    · exact width_eight_shape hi hir hv small eq
    have big : 8 < w := by omega
    have hp := (shape_comparison i r v w t s).1.mp hb
    have ht : {k : ℕ | R i v w t ≤ R r v w k} =
        {k : ℕ | P w t^v*P v (k+r)^w ≤ P w k^v*P v (t+i)^w} :=
      Set.ext (fun k => (shape_comparison i r v w t k).2.1)
    change s = sInf {k : ℕ | R i v w t ≤ R r v w k} at hs
    rw [ht] at hs
    have ha : P w t^v * P v (s+r)^w < P w s^v * P v (t+i)^w := by
      by_cases hv1 : v=1
      · subst v
        have h' := h1 i r hi hir t big hw (by simpa [P,w] using hp)
        dsimp only at h'
        simpa [P,w,hs] using h'
      · have h' := h2 i v r hi (by omega) hir t big hw hp
        dsimp only at h'
        rwa [← hs] at h'
    exact (ne_of_lt ((shape_comparison i r v w t s).2.2.mpr ha)) eq

  have nested_forbidden {W : ℕ} (h1 : H1UpTo W) (h2 : H2UpTo W) {n a b c d : ℕ} (hac : a<c) (hcd : c<d) (hdb : d<b)
      (hbn : b≤n) (hsym : a+b≠n) (hw : b-a ≤ W) : f n (a,b) ≠ f n (c,d) := by
    intro he
    let i := c-a
    let v := d-c
    let r := b-d
    let s := n-b
    have h1' : a+i+v+r+s = n := by dsimp [i,v,r,s]; omega
    have h2' : a+i+v+r=b := by dsimp [i,v,r]; omega
    have h3 : a+i=c := by dsimp [i]; omega
    have h4 : a+i+v=d := by dsimp [i,v]; omega
    have hv : 0<v := by dsimp [v]; omega
    have hi : 0 < i := by dsimp [i]; omega
    have hr : 0 < r := by dsimp [r]; omega
    have eq := shape_of_collision i r v a s hv (by rw [h1',h2',h4,h3]; exact he)
    have hW : i+v+r ≤ W := by dsimp [i,v,r]; omega
    rcases lt_trichotomy i r with h|h|h
    · exact canonical_forbidden h1 h2 hi h hv hW eq
    · rw [← h] at eq
      have hzero := same_center hi hv eq
      dsimp [s] at hzero; omega
    · rw [show i+v+r = r+v+i by omega] at eq
      exact canonical_forbidden h1 h2 hr h hv (by omega) eq.symm

  constructor
  · intro i v r t s u hir hv hsu
    dsimp only
    intro h
    let w := i+v+r
    have hm : StrictMono (R r v w) := strictMono_shape hv (by dsimp [w]; omega) (by dsimp [w]; omega)
    exact (shape_comparison i r v w t u).2.1.mp
      (((shape_comparison i r v w t s).2.1.mpr h).trans (hm.monotone hsu))
  intro W h1 h2 n hn
  rintro ⟨a,b⟩ ⟨hab,hbn,han,hw⟩ ⟨c,d⟩ ⟨hcd,hdn,hcn,hw'⟩ he
  change f n (a,b) = f n (c,d) at he
  by_contra hne
  by_cases h3 : a≤c ∧ b≤d
  · exact (ne_of_lt (endpoint_monotone hab hcd hdn h3.1 h3.2 hne)) he
  by_cases h4 : c≤a ∧ d≤b
  · exact (ne_of_lt (endpoint_monotone hcd hab hbn h4.1 h4.2 (Ne.symm hne))) he.symm
  change a<b at hab
  change c<d at hcd
  rcases lt_or_ge a c with hac|hac
  · exact nested_forbidden h1 h2 hac hcd (by omega) hbn han hw he
  · exact nested_forbidden h1 h2 (by omega) hab (by omega) hdn hcn hw' he.symm

theorem cross_mono : RightCrossMono := bridge.1

theorem bounded_injective : ∀ W : ℕ, H1UpTo W → H2UpTo W → ∀ n : ℕ, 2 ≤ n →
      Set.InjOn (f n) {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 ≤ n ∧ p.1 + p.2 ≠ n ∧ p.2 - p.1 ≤ W} := bridge.2

end
end Pascal80550

namespace Pascal80550

/-- A structurally recursive product for exact evaluation on closed numerals. -/
def rise : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, z => rise h z * (z+h+1)

theorem rise_eq (h z : ℕ) : rise h z = ∏ k ∈ Finset.range h, (z+k+1) := by
  induction h with
  | zero => simp [rise]
  | succ h ih => rw [rise, Finset.prod_range_succ, ih]

def left (i v r t s : ℕ) : ℕ :=
  rise (i+v+r) t ^ v * rise v (s+r) ^ (i+v+r)

def right (i v r t s : ℕ) : ℕ :=
  rise (i+v+r) s ^ v * rise v (t+i) ^ (i+v+r)

def Below (i v r t : ℕ) : Prop :=
  rise (i+v+r) t ^ v < rise v (t+i) ^ (i+v+r)

def GoodShape (i v r : ℕ) : Prop :=
  ∀ t, Below i v r t →
    let k := sInf {s : ℕ | left i v r t s ≤ right i v r t s}
    left i v r t k < right i v r t k

/-- Either the left ratio already exceeds or equals one, or k strictly
brackets its value on the right. At the endpoint only the test at zero applies. -/
def entryOK (i v r t k : ℕ) : Bool :=
  decide (rise v (t+i) ^ (i+v+r) ≤ rise (i+v+r) t ^ v) ||
    (decide (left i v r t k < right i v r t k) &&
      (decide (k = 0) || decide (right i v r t (k-1) < left i v r t (k-1))))

def prefixOK (i v r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, k :: ks => entryOK i v r t k && prefixOK i v r (t+1) ks

private theorem entry_of_prefix {i v r a t : ℕ} {ks : List ℕ}
    (h : prefixOK i v r a ks = true) (ha : a ≤ t) (ht : t < a + ks.length) :
    ∃ k, entryOK i v r t k = true := by
  induction ks generalizing a with
  | nil => simp at ht; omega
  | cons k ks ih =>
    simp only [prefixOK, Bool.and_eq_true] at h
    simp only [List.length_cons] at ht
    by_cases he : a = t
    · exact ⟨k, he ▸ h.1⟩
    · exact ih h.2 (by omega) (by omega)

/-- The certificate witnesses the actual infimum in R1, including k = 0. -/
theorem good_of_checks {i v r : ℕ} {ks : List ℕ}
    (hm : ∀ t s u : ℕ, s ≤ u → left i v r t s ≤ right i v r t s →
      left i v r t u ≤ right i v r t u)
    (tail : ∀ t, ks.length ≤ t → ¬ Below i v r t)
    (pre : prefixOK i v r 0 ks = true) : GoodShape i v r := by
  intro t ht
  have hsmall : t < ks.length := lt_of_not_ge (fun h => tail t h ht)
  obtain ⟨k, hk⟩ := entry_of_prefix pre (Nat.zero_le t) (by simpa using hsmall)
  simp only [entryOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with hn | ⟨hk, hp⟩
  · exact (ht.not_ge hn).elim
  let S := {s : ℕ | left i v r t s ≤ right i v r t s}
  have hmem : k ∈ S := hk.le
  have hmin : sInf S = k := by
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨k, hmem⟩
    intro s hs
    by_contra! hs'
    rcases hp with hz | hp
    · omega
    · exact hp.not_ge (hm t s (k-1) (by omega) hs)
  change left i v r t (sInf S) < right i v r t (sInf S)
  rwa [hmin]

end Pascal80550

namespace Pascal80550

open Finset

/-- The consecutive rising product in the merged reduction. -/
def P (h z : ℕ) : ℕ := ∏ k ∈ range h, (z+k+1)

private def value (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + x * value x as

-- Multiply by X + c, carrying the preceding coefficient for the X term.
private def linear (c : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, a :: as => (prev + c*a) :: linear c a as

private lemma value_linear (c x prev : ℕ) (as : List ℕ) :
    value x (linear c prev as) = prev + (c+x) * value x as := by
  induction as generalizing prev with
  | nil => simp [linear, value]
  | cons a as ih => simp only [linear, value, ih]; ring

private def factors (offset : ℕ) : ℕ → List ℕ → List ℕ
  | 0, p => p
  | h+1, p => factors offset h (linear (offset+h+1) 0 p)

private lemma value_factors (x offset h : ℕ) (p : List ℕ) :
    value x (factors offset h p) = P h (x+offset) * value x p := by
  induction h generalizing p with
  | zero => simp [factors,P]
  | succ h ih =>
    rw [factors, ih, value_linear]
    simp only [P, prod_range_succ]
    ring

private def block (offset h : ℕ) : ℕ → List ℕ → List ℕ
  | 0, p => p
  | e+1, p => block offset h e (factors offset h p)

private lemma value_block (x offset h e : ℕ) (p : List ℕ) :
    value x (block offset h e p) = P h (x+offset)^e * value x p := by
  induction e generalizing p with
  | zero => simp [block]
  | succ e ih => rw [block, ih, value_factors, pow_succ, mul_assoc]

private def ordered : List ℕ → List ℕ → Bool
  | [], [] => true
  | a::as, b::bs => decide (a ≤ b) && ordered as bs
  | _, _ => false

private lemma value_le (x : ℕ) (a b : List ℕ) (h : ordered a b = true) :
    value x a ≤ value x b := by
  induction a generalizing b with
  | nil => simp [value]
  | cons a as ih =>
    cases b with
    | nil => simp [ordered] at h
    | cons b bs =>
      simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left x (ih bs h.2))

/-- Compare the two shifted polynomials coefficient by coefficient. -/
def tailCheck (w v i T : ℕ) : Bool :=
  ordered (block (T+i) v w [1]) (block T w v [1])

/-- Coefficientwise domination after shifting gives the inequality for every t ≥ T. -/
theorem tail_sound {w v i T t : ℕ} (h : tailCheck w v i T = true) (ht : T ≤ t) :
    P v (t+i)^w ≤ P w t^v := by
  have le := value_le (t-T) _ _ h
  simp only [value_block, value, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at le
  rwa [← Nat.add_assoc, Nat.sub_add_cancel ht] at le

end Pascal80550

namespace Pascal80550

theorem certify {i v r : ℕ} (ks : List ℕ) (hir : i < r) (hv : 0 < v)
    (htail : tailCheck (i+v+r) v i ks.length = true)
    (hpre : prefixOK i v r 0 ks = true) : GoodShape i v r := by
  apply good_of_checks (ks := ks) _ _ hpre
  · intro t s u hsu h
    simp only [left, right, rise_eq] at h ⊢
    exact cross_mono hir hv hsu h
  · intro t ht
    simpa only [Below, rise_eq, not_lt, P] using tail_sound htail ht

/-- All asymmetric, strictly nested shapes at this outer width. -/
def AtWidth (w : ℕ) : Prop :=
  ∀ i v r : ℕ, 0 < i → 0 < v → i < r → i+v+r = w → GoodShape i v r

theorem conditions {W : ℕ} (allShapes : ∀ w, 8 < w → w ≤ W → AtWidth w) :
    H1UpTo W ∧ H2UpTo W := by
  constructor
  · intro i r hi hir t
    dsimp only
    intro hlo hhi ht
    have hg := allShapes (i+1+r) hlo hhi i 1 r hi (by decide) hir rfl t
    simpa [Below, left, right, rise_eq] using hg (by simpa [Below, rise_eq] using ht)
  · intro i v r hi hv hir t
    dsimp only
    intro hlo hhi ht
    have hg := allShapes (i+v+r) hlo hhi i v r hi (by omega) hir rfl t
    simpa only [left, right, rise_eq] using hg (by simpa only [Below, rise_eq] using ht)

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_1 : GoodShape 1 1 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_2 : GoodShape 1 2 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_3 : GoodShape 1 3 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_4 : GoodShape 1 4 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_5 : GoodShape 1 5 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_1_6 : GoodShape 1 6 2 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_2_1 : GoodShape 2 1 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_2_2 : GoodShape 2 2 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_2_3 : GoodShape 2 3 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_2_4 : GoodShape 2 4 3 :=
  certify [10, 99] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_3_1 : GoodShape 3 1 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_9_3_2 : GoodShape 3 2 4 :=
  certify [6, 23, 436] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width9 : AtWidth 9 := by
  intro i v r hi hv hir hw
  have he : r = 9 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 3 := by omega
  interval_cases i
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_9_1_1
    · exact shape_9_1_2
    · exact shape_9_1_3
    · exact shape_9_1_4
    · exact shape_9_1_5
    · exact shape_9_1_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_9_2_1
    · exact shape_9_2_2
    · exact shape_9_2_3
    · exact shape_9_2_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_9_3_1
    · exact shape_9_3_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_1 : GoodShape 1 1 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_2 : GoodShape 1 2 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_3 : GoodShape 1 3 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_4 : GoodShape 1 4 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_5 : GoodShape 1 5 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_6 : GoodShape 1 6 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_1_7 : GoodShape 1 7 2 :=
  certify [110] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_2_1 : GoodShape 2 1 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_2_2 : GoodShape 2 2 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_2_3 : GoodShape 2 3 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_2_4 : GoodShape 2 4 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_2_5 : GoodShape 2 5 3 :=
  certify [8, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_3_1 : GoodShape 3 1 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_3_2 : GoodShape 3 2 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_3_3 : GoodShape 3 3 4 :=
  certify [5, 16, 53] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_10_4_1 : GoodShape 4 1 5 :=
  certify [5, 13, 32, 150] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width10 : AtWidth 10 := by
  intro i v r hi hv hir hw
  have he : r = 10 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 4 := by omega
  interval_cases i
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_10_1_1
    · exact shape_10_1_2
    · exact shape_10_1_3
    · exact shape_10_1_4
    · exact shape_10_1_5
    · exact shape_10_1_6
    · exact shape_10_1_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_10_2_1
    · exact shape_10_2_2
    · exact shape_10_2_3
    · exact shape_10_2_4
    · exact shape_10_2_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_10_3_1
    · exact shape_10_3_2
    · exact shape_10_3_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_10_4_1

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_1 : GoodShape 1 1 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_2 : GoodShape 1 2 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_3 : GoodShape 1 3 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_4 : GoodShape 1 4 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_5 : GoodShape 1 5 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_6 : GoodShape 1 6 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_7 : GoodShape 1 7 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_1_8 : GoodShape 1 8 2 :=
  certify [54] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_1 : GoodShape 2 1 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_2 : GoodShape 2 2 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_3 : GoodShape 2 3 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_4 : GoodShape 2 4 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_5 : GoodShape 2 5 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_2_6 : GoodShape 2 6 3 :=
  certify [8, 28, 922] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_3_1 : GoodShape 3 1 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_3_2 : GoodShape 3 2 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_3_3 : GoodShape 3 3 5 :=
  certify [211] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_3_4 : GoodShape 3 4 4 :=
  certify [5, 13, 32, 125] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_4_1 : GoodShape 4 1 6 :=
  certify [53] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_11_4_2 : GoodShape 4 2 5 :=
  certify [4, 10, 21, 48, 202] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width11 : AtWidth 11 := by
  intro i v r hi hv hir hw
  have he : r = 11 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 4 := by omega
  interval_cases i
  · have hvMax : v ≤ 8 := by omega
    interval_cases v
    · exact shape_11_1_1
    · exact shape_11_1_2
    · exact shape_11_1_3
    · exact shape_11_1_4
    · exact shape_11_1_5
    · exact shape_11_1_6
    · exact shape_11_1_7
    · exact shape_11_1_8
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_11_2_1
    · exact shape_11_2_2
    · exact shape_11_2_3
    · exact shape_11_2_4
    · exact shape_11_2_5
    · exact shape_11_2_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_11_3_1
    · exact shape_11_3_2
    · exact shape_11_3_3
    · exact shape_11_3_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_11_4_1
    · exact shape_11_4_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_1 : GoodShape 1 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_2 : GoodShape 1 2 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_3 : GoodShape 1 3 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_4 : GoodShape 1 4 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_5 : GoodShape 1 5 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_6 : GoodShape 1 6 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_7 : GoodShape 1 7 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_8 : GoodShape 1 8 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_1_9 : GoodShape 1 9 2 :=
  certify [38] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_1 : GoodShape 2 1 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_2 : GoodShape 2 2 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_3 : GoodShape 2 3 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_4 : GoodShape 2 4 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_5 : GoodShape 2 5 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_6 : GoodShape 2 6 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_2_7 : GoodShape 2 7 3 :=
  certify [7, 22, 105] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_3_1 : GoodShape 3 1 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_3_2 : GoodShape 3 2 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_3_3 : GoodShape 3 3 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_3_4 : GoodShape 3 4 5 :=
  certify [55] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_3_5 : GoodShape 3 5 4 :=
  certify [5, 11, 24, 58, 400] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_4_1 : GoodShape 4 1 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_4_2 : GoodShape 4 2 6 :=
  certify [27] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_4_3 : GoodShape 4 3 5 :=
  certify [4, 9, 17, 31, 65, 255] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_12_5_1 : GoodShape 5 1 6 :=
  certify [4, 8, 15, 26, 47, 110, 2240] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width12 : AtWidth 12 := by
  intro i v r hi hv hir hw
  have he : r = 12 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 5 := by omega
  interval_cases i
  · have hvMax : v ≤ 9 := by omega
    interval_cases v
    · exact shape_12_1_1
    · exact shape_12_1_2
    · exact shape_12_1_3
    · exact shape_12_1_4
    · exact shape_12_1_5
    · exact shape_12_1_6
    · exact shape_12_1_7
    · exact shape_12_1_8
    · exact shape_12_1_9
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_12_2_1
    · exact shape_12_2_2
    · exact shape_12_2_3
    · exact shape_12_2_4
    · exact shape_12_2_5
    · exact shape_12_2_6
    · exact shape_12_2_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_12_3_1
    · exact shape_12_3_2
    · exact shape_12_3_3
    · exact shape_12_3_4
    · exact shape_12_3_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_12_4_1
    · exact shape_12_4_2
    · exact shape_12_4_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_12_5_1

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_1 : GoodShape 1 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_2 : GoodShape 1 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_3 : GoodShape 1 3 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_4 : GoodShape 1 4 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_5 : GoodShape 1 5 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_6 : GoodShape 1 6 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_7 : GoodShape 1 7 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_8 : GoodShape 1 8 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_9 : GoodShape 1 9 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_1_10 : GoodShape 1 10 2 :=
  certify [31] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_1 : GoodShape 2 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_2 : GoodShape 2 2 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_3 : GoodShape 2 3 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_4 : GoodShape 2 4 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_5 : GoodShape 2 5 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_6 : GoodShape 2 6 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_7 : GoodShape 2 7 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_2_8 : GoodShape 2 8 3 :=
  certify [7, 19, 61] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_1 : GoodShape 3 1 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_2 : GoodShape 3 2 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_3 : GoodShape 3 3 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_4 : GoodShape 3 4 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_5 : GoodShape 3 5 5 :=
  certify [34] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_3_6 : GoodShape 3 6 4 :=
  certify [4, 10, 20, 41, 104] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_4_1 : GoodShape 4 1 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_4_2 : GoodShape 4 2 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_4_3 : GoodShape 4 3 6 :=
  certify [20, 799] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_4_4 : GoodShape 4 4 5 :=
  certify [4, 8, 15, 25, 43, 85, 308] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_5_1 : GoodShape 5 1 7 :=
  certify [16, 123] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_13_5_2 : GoodShape 5 2 6 :=
  certify [3, 7, 13, 20, 32, 54, 108, 424] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width13 : AtWidth 13 := by
  intro i v r hi hv hir hw
  have he : r = 13 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 5 := by omega
  interval_cases i
  · have hvMax : v ≤ 10 := by omega
    interval_cases v
    · exact shape_13_1_1
    · exact shape_13_1_2
    · exact shape_13_1_3
    · exact shape_13_1_4
    · exact shape_13_1_5
    · exact shape_13_1_6
    · exact shape_13_1_7
    · exact shape_13_1_8
    · exact shape_13_1_9
    · exact shape_13_1_10
  · have hvMax : v ≤ 8 := by omega
    interval_cases v
    · exact shape_13_2_1
    · exact shape_13_2_2
    · exact shape_13_2_3
    · exact shape_13_2_4
    · exact shape_13_2_5
    · exact shape_13_2_6
    · exact shape_13_2_7
    · exact shape_13_2_8
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_13_3_1
    · exact shape_13_3_2
    · exact shape_13_3_3
    · exact shape_13_3_4
    · exact shape_13_3_5
    · exact shape_13_3_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_13_4_1
    · exact shape_13_4_2
    · exact shape_13_4_3
    · exact shape_13_4_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_13_5_1
    · exact shape_13_5_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_1 : GoodShape 1 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_2 : GoodShape 1 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_3 : GoodShape 1 3 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_4 : GoodShape 1 4 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_5 : GoodShape 1 5 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_6 : GoodShape 1 6 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_7 : GoodShape 1 7 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_8 : GoodShape 1 8 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_9 : GoodShape 1 9 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_10 : GoodShape 1 10 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_1_11 : GoodShape 1 11 2 :=
  certify [27] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_1 : GoodShape 2 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_2 : GoodShape 2 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_3 : GoodShape 2 3 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_4 : GoodShape 2 4 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_5 : GoodShape 2 5 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_6 : GoodShape 2 6 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_7 : GoodShape 2 7 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_8 : GoodShape 2 8 4 :=
  certify [489] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_2_9 : GoodShape 2 9 3 :=
  certify [6, 17, 45, 273] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_1 : GoodShape 3 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_2 : GoodShape 3 2 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_3 : GoodShape 3 3 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_4 : GoodShape 3 4 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_5 : GoodShape 3 5 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_6 : GoodShape 3 6 5 :=
  certify [26] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_3_7 : GoodShape 3 7 4 :=
  certify [4, 10, 18, 32, 64, 194] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_4_1 : GoodShape 4 1 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_4_2 : GoodShape 4 2 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_4_3 : GoodShape 4 3 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_4_4 : GoodShape 4 4 6 :=
  certify [16, 92] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_4_5 : GoodShape 4 5 5 :=
  certify [3, 8, 13, 21, 33, 55, 107, 361] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_5_1 : GoodShape 5 1 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_5_2 : GoodShape 5 2 7 :=
  certify [13, 50] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_5_3 : GoodShape 5 3 6 :=
  certify [3, 7, 11, 17, 26, 39, 61, 110, 284] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_14_6_1 : GoodShape 6 1 7 :=
  certify [3, 6, 11, 16, 23, 34, 51, 83, 159, 623] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width14 : AtWidth 14 := by
  intro i v r hi hv hir hw
  have he : r = 14 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 6 := by omega
  interval_cases i
  · have hvMax : v ≤ 11 := by omega
    interval_cases v
    · exact shape_14_1_1
    · exact shape_14_1_2
    · exact shape_14_1_3
    · exact shape_14_1_4
    · exact shape_14_1_5
    · exact shape_14_1_6
    · exact shape_14_1_7
    · exact shape_14_1_8
    · exact shape_14_1_9
    · exact shape_14_1_10
    · exact shape_14_1_11
  · have hvMax : v ≤ 9 := by omega
    interval_cases v
    · exact shape_14_2_1
    · exact shape_14_2_2
    · exact shape_14_2_3
    · exact shape_14_2_4
    · exact shape_14_2_5
    · exact shape_14_2_6
    · exact shape_14_2_7
    · exact shape_14_2_8
    · exact shape_14_2_9
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_14_3_1
    · exact shape_14_3_2
    · exact shape_14_3_3
    · exact shape_14_3_4
    · exact shape_14_3_5
    · exact shape_14_3_6
    · exact shape_14_3_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_14_4_1
    · exact shape_14_4_2
    · exact shape_14_4_3
    · exact shape_14_4_4
    · exact shape_14_4_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_14_5_1
    · exact shape_14_5_2
    · exact shape_14_5_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_14_6_1

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_1 : GoodShape 1 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_2 : GoodShape 1 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_3 : GoodShape 1 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_4 : GoodShape 1 4 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_5 : GoodShape 1 5 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_6 : GoodShape 1 6 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_7 : GoodShape 1 7 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_8 : GoodShape 1 8 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_9 : GoodShape 1 9 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_10 : GoodShape 1 10 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_11 : GoodShape 1 11 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_1_12 : GoodShape 1 12 2 :=
  certify [24] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_1 : GoodShape 2 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_2 : GoodShape 2 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_3 : GoodShape 2 3 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_4 : GoodShape 2 4 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_5 : GoodShape 2 5 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_6 : GoodShape 2 6 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_7 : GoodShape 2 7 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_8 : GoodShape 2 8 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_9 : GoodShape 2 9 4 :=
  certify [127] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_2_10 : GoodShape 2 10 3 :=
  certify [6, 16, 37, 119] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_1 : GoodShape 3 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_2 : GoodShape 3 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_3 : GoodShape 3 3 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_4 : GoodShape 3 4 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_5 : GoodShape 3 5 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_6 : GoodShape 3 6 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_7 : GoodShape 3 7 5 :=
  certify [22, 652] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_3_8 : GoodShape 3 8 4 :=
  certify [4, 9, 16, 28, 49, 100, 429] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_1 : GoodShape 4 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_2 : GoodShape 4 2 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_3 : GoodShape 4 3 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_4 : GoodShape 4 4 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_5 : GoodShape 4 5 6 :=
  certify [14, 53] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_4_6 : GoodShape 4 6 5 :=
  certify [3, 7, 12, 19, 28, 43, 69, 130, 413] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_5_1 : GoodShape 5 1 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_5_2 : GoodShape 5 2 8 :=
  certify [167] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_5_3 : GoodShape 5 3 7 :=
  certify [11, 34, 179] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_5_4 : GoodShape 5 4 6 :=
  certify [3, 6, 10, 15, 22, 32, 45, 68, 113, 236, 2425] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_6_1 : GoodShape 6 1 8 :=
  certify [10, 29, 103] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_15_6_2 : GoodShape 6 2 7 :=
  certify [3, 6, 10, 14, 20, 28, 38, 54, 81, 132, 280, 4457] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width15 : AtWidth 15 := by
  intro i v r hi hv hir hw
  have he : r = 15 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 6 := by omega
  interval_cases i
  · have hvMax : v ≤ 12 := by omega
    interval_cases v
    · exact shape_15_1_1
    · exact shape_15_1_2
    · exact shape_15_1_3
    · exact shape_15_1_4
    · exact shape_15_1_5
    · exact shape_15_1_6
    · exact shape_15_1_7
    · exact shape_15_1_8
    · exact shape_15_1_9
    · exact shape_15_1_10
    · exact shape_15_1_11
    · exact shape_15_1_12
  · have hvMax : v ≤ 10 := by omega
    interval_cases v
    · exact shape_15_2_1
    · exact shape_15_2_2
    · exact shape_15_2_3
    · exact shape_15_2_4
    · exact shape_15_2_5
    · exact shape_15_2_6
    · exact shape_15_2_7
    · exact shape_15_2_8
    · exact shape_15_2_9
    · exact shape_15_2_10
  · have hvMax : v ≤ 8 := by omega
    interval_cases v
    · exact shape_15_3_1
    · exact shape_15_3_2
    · exact shape_15_3_3
    · exact shape_15_3_4
    · exact shape_15_3_5
    · exact shape_15_3_6
    · exact shape_15_3_7
    · exact shape_15_3_8
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_15_4_1
    · exact shape_15_4_2
    · exact shape_15_4_3
    · exact shape_15_4_4
    · exact shape_15_4_5
    · exact shape_15_4_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_15_5_1
    · exact shape_15_5_2
    · exact shape_15_5_3
    · exact shape_15_5_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_15_6_1
    · exact shape_15_6_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_1 : GoodShape 1 1 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_2 : GoodShape 1 2 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_3 : GoodShape 1 3 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_4 : GoodShape 1 4 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_5 : GoodShape 1 5 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_6 : GoodShape 1 6 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_7 : GoodShape 1 7 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_8 : GoodShape 1 8 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_9 : GoodShape 1 9 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_10 : GoodShape 1 10 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_11 : GoodShape 1 11 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_12 : GoodShape 1 12 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_1_13 : GoodShape 1 13 2 :=
  certify [22] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_1 : GoodShape 2 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_2 : GoodShape 2 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_3 : GoodShape 2 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_4 : GoodShape 2 4 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_5 : GoodShape 2 5 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_6 : GoodShape 2 6 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_7 : GoodShape 2 7 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_8 : GoodShape 2 8 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_9 : GoodShape 2 9 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_10 : GoodShape 2 10 4 :=
  certify [78] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_2_11 : GoodShape 2 11 3 :=
  certify [6, 15, 32, 80, 1103] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_1 : GoodShape 3 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_2 : GoodShape 3 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_3 : GoodShape 3 3 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_4 : GoodShape 3 4 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_5 : GoodShape 3 5 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_6 : GoodShape 3 6 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_7 : GoodShape 3 7 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_8 : GoodShape 3 8 5 :=
  certify [20, 140] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_3_9 : GoodShape 3 9 4 :=
  certify [4, 9, 15, 25, 41, 71, 158, 2129] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_1 : GoodShape 4 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_2 : GoodShape 4 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_3 : GoodShape 4 3 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_4 : GoodShape 4 4 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_5 : GoodShape 4 5 7 :=
  certify [191] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_6 : GoodShape 4 6 6 :=
  certify [13, 39, 307] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_4_7 : GoodShape 4 7 5 :=
  certify [3, 7, 11, 17, 25, 36, 53, 84, 154, 464] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_5_1 : GoodShape 5 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_5_2 : GoodShape 5 2 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_5_3 : GoodShape 5 3 8 :=
  certify [66] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_5_4 : GoodShape 5 4 7 :=
  certify [10, 26, 78] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_5_5 : GoodShape 5 5 6 :=
  certify [3, 6, 10, 14, 20, 27, 37, 52, 75, 117, 215, 721] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_6_1 : GoodShape 6 1 9 :=
  certify [50] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_6_2 : GoodShape 6 2 8 :=
  certify [9, 22, 55, 289] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_6_3 : GoodShape 6 3 7 :=
  certify [3, 6, 9, 13, 18, 24, 32, 42, 57, 81, 120, 206, 517] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_16_7_1 : GoodShape 7 1 8 :=
  certify [3, 5, 9, 12, 17, 23, 30, 39, 52, 70, 100, 154, 286, 1082] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width16 : AtWidth 16 := by
  intro i v r hi hv hir hw
  have he : r = 16 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 7 := by omega
  interval_cases i
  · have hvMax : v ≤ 13 := by omega
    interval_cases v
    · exact shape_16_1_1
    · exact shape_16_1_2
    · exact shape_16_1_3
    · exact shape_16_1_4
    · exact shape_16_1_5
    · exact shape_16_1_6
    · exact shape_16_1_7
    · exact shape_16_1_8
    · exact shape_16_1_9
    · exact shape_16_1_10
    · exact shape_16_1_11
    · exact shape_16_1_12
    · exact shape_16_1_13
  · have hvMax : v ≤ 11 := by omega
    interval_cases v
    · exact shape_16_2_1
    · exact shape_16_2_2
    · exact shape_16_2_3
    · exact shape_16_2_4
    · exact shape_16_2_5
    · exact shape_16_2_6
    · exact shape_16_2_7
    · exact shape_16_2_8
    · exact shape_16_2_9
    · exact shape_16_2_10
    · exact shape_16_2_11
  · have hvMax : v ≤ 9 := by omega
    interval_cases v
    · exact shape_16_3_1
    · exact shape_16_3_2
    · exact shape_16_3_3
    · exact shape_16_3_4
    · exact shape_16_3_5
    · exact shape_16_3_6
    · exact shape_16_3_7
    · exact shape_16_3_8
    · exact shape_16_3_9
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_16_4_1
    · exact shape_16_4_2
    · exact shape_16_4_3
    · exact shape_16_4_4
    · exact shape_16_4_5
    · exact shape_16_4_6
    · exact shape_16_4_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_16_5_1
    · exact shape_16_5_2
    · exact shape_16_5_3
    · exact shape_16_5_4
    · exact shape_16_5_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_16_6_1
    · exact shape_16_6_2
    · exact shape_16_6_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_16_7_1

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_1 : GoodShape 1 1 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_2 : GoodShape 1 2 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_3 : GoodShape 1 3 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_4 : GoodShape 1 4 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_5 : GoodShape 1 5 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_6 : GoodShape 1 6 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_7 : GoodShape 1 7 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_8 : GoodShape 1 8 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_9 : GoodShape 1 9 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_10 : GoodShape 1 10 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_11 : GoodShape 1 11 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_12 : GoodShape 1 12 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_13 : GoodShape 1 13 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_1_14 : GoodShape 1 14 2 :=
  certify [21, 1167] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_1 : GoodShape 2 1 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_2 : GoodShape 2 2 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_3 : GoodShape 2 3 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_4 : GoodShape 2 4 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_5 : GoodShape 2 5 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_6 : GoodShape 2 6 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_7 : GoodShape 2 7 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_8 : GoodShape 2 8 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_9 : GoodShape 2 9 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_10 : GoodShape 2 10 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_11 : GoodShape 2 11 4 :=
  certify [59] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_2_12 : GoodShape 2 12 3 :=
  certify [6, 14, 29, 63, 229] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_1 : GoodShape 3 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_2 : GoodShape 3 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_3 : GoodShape 3 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_4 : GoodShape 3 4 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_5 : GoodShape 3 5 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_6 : GoodShape 3 6 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_7 : GoodShape 3 7 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_8 : GoodShape 3 8 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_9 : GoodShape 3 9 5 :=
  certify [18, 84] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_3_10 : GoodShape 3 10 4 :=
  certify [4, 8, 14, 23, 35, 57, 103, 260] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_1 : GoodShape 4 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_2 : GoodShape 4 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_3 : GoodShape 4 3 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_4 : GoodShape 4 4 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_5 : GoodShape 4 5 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_6 : GoodShape 4 6 7 :=
  certify [87] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_7 : GoodShape 4 7 6 :=
  certify [12, 32, 118] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_4_8 : GoodShape 4 8 5 :=
  certify [3, 7, 11, 16, 23, 32, 45, 65, 100, 180, 516] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_1 : GoodShape 5 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_2 : GoodShape 5 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_3 : GoodShape 5 3 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_4 : GoodShape 5 4 8 :=
  certify [43] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_5 : GoodShape 5 5 7 :=
  certify [9, 22, 53, 220] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_5_6 : GoodShape 5 6 6 :=
  certify [3, 6, 9, 13, 18, 25, 33, 43, 59, 82, 121, 204, 482] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_6_1 : GoodShape 6 1 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_6_2 : GoodShape 6 2 9 :=
  certify [34] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_6_3 : GoodShape 6 3 8 :=
  certify [8, 19, 39, 100, 9248] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_6_4 : GoodShape 6 4 7 :=
  certify [3, 5, 8, 12, 16, 21, 28, 36, 46, 61, 82, 115, 175, 318, 1114] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_7_1 : GoodShape 7 1 9 :=
  certify [8, 17, 35, 79, 414] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_17_7_2 : GoodShape 7 2 8 :=
  certify [3, 5, 8, 11, 15, 20, 26, 33, 42, 53, 69, 92, 129, 196, 360, 1328] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width17 : AtWidth 17 := by
  intro i v r hi hv hir hw
  have he : r = 17 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 7 := by omega
  interval_cases i
  · have hvMax : v ≤ 14 := by omega
    interval_cases v
    · exact shape_17_1_1
    · exact shape_17_1_2
    · exact shape_17_1_3
    · exact shape_17_1_4
    · exact shape_17_1_5
    · exact shape_17_1_6
    · exact shape_17_1_7
    · exact shape_17_1_8
    · exact shape_17_1_9
    · exact shape_17_1_10
    · exact shape_17_1_11
    · exact shape_17_1_12
    · exact shape_17_1_13
    · exact shape_17_1_14
  · have hvMax : v ≤ 12 := by omega
    interval_cases v
    · exact shape_17_2_1
    · exact shape_17_2_2
    · exact shape_17_2_3
    · exact shape_17_2_4
    · exact shape_17_2_5
    · exact shape_17_2_6
    · exact shape_17_2_7
    · exact shape_17_2_8
    · exact shape_17_2_9
    · exact shape_17_2_10
    · exact shape_17_2_11
    · exact shape_17_2_12
  · have hvMax : v ≤ 10 := by omega
    interval_cases v
    · exact shape_17_3_1
    · exact shape_17_3_2
    · exact shape_17_3_3
    · exact shape_17_3_4
    · exact shape_17_3_5
    · exact shape_17_3_6
    · exact shape_17_3_7
    · exact shape_17_3_8
    · exact shape_17_3_9
    · exact shape_17_3_10
  · have hvMax : v ≤ 8 := by omega
    interval_cases v
    · exact shape_17_4_1
    · exact shape_17_4_2
    · exact shape_17_4_3
    · exact shape_17_4_4
    · exact shape_17_4_5
    · exact shape_17_4_6
    · exact shape_17_4_7
    · exact shape_17_4_8
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_17_5_1
    · exact shape_17_5_2
    · exact shape_17_5_3
    · exact shape_17_5_4
    · exact shape_17_5_5
    · exact shape_17_5_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_17_6_1
    · exact shape_17_6_2
    · exact shape_17_6_3
    · exact shape_17_6_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_17_7_1
    · exact shape_17_7_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_1 : GoodShape 1 1 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_2 : GoodShape 1 2 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_3 : GoodShape 1 3 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_4 : GoodShape 1 4 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_5 : GoodShape 1 5 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_6 : GoodShape 1 6 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_7 : GoodShape 1 7 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_8 : GoodShape 1 8 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_9 : GoodShape 1 9 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_10 : GoodShape 1 10 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_11 : GoodShape 1 11 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_12 : GoodShape 1 12 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_13 : GoodShape 1 13 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_14 : GoodShape 1 14 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_1_15 : GoodShape 1 15 2 :=
  certify [20, 260] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_1 : GoodShape 2 1 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_2 : GoodShape 2 2 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_3 : GoodShape 2 3 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_4 : GoodShape 2 4 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_5 : GoodShape 2 5 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_6 : GoodShape 2 6 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_7 : GoodShape 2 7 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_8 : GoodShape 2 8 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_9 : GoodShape 2 9 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_10 : GoodShape 2 10 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_11 : GoodShape 2 11 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_12 : GoodShape 2 12 4 :=
  certify [49] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_2_13 : GoodShape 2 13 3 :=
  certify [6, 14, 27, 53, 136] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_1 : GoodShape 3 1 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_2 : GoodShape 3 2 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_3 : GoodShape 3 3 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_4 : GoodShape 3 4 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_5 : GoodShape 3 5 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_6 : GoodShape 3 6 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_7 : GoodShape 3 7 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_8 : GoodShape 3 8 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_9 : GoodShape 3 9 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_10 : GoodShape 3 10 5 :=
  certify [16, 62] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_3_11 : GoodShape 3 11 4 :=
  certify [4, 8, 14, 21, 32, 49, 79, 148, 475] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_1 : GoodShape 4 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_2 : GoodShape 4 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_3 : GoodShape 4 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_4 : GoodShape 4 4 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_5 : GoodShape 4 5 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_6 : GoodShape 4 6 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_7 : GoodShape 4 7 7 :=
  certify [59] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_8 : GoodShape 4 8 6 :=
  certify [11, 28, 77, 5346] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_4_9 : GoodShape 4 9 5 :=
  certify [3, 6, 10, 15, 21, 29, 39, 54, 77, 118, 207, 566] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_1 : GoodShape 5 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_2 : GoodShape 5 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_3 : GoodShape 5 3 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_4 : GoodShape 5 4 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_5 : GoodShape 5 5 8 :=
  certify [34] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_6 : GoodShape 5 6 7 :=
  certify [9, 20, 42, 106] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_5_7 : GoodShape 5 7 6 :=
  certify [3, 6, 9, 13, 17, 23, 29, 38, 49, 65, 89, 126, 199, 391, 2479] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_6_1 : GoodShape 6 1 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_6_2 : GoodShape 6 2 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_6_3 : GoodShape 6 3 9 :=
  certify [26, 198] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_6_4 : GoodShape 6 4 8 :=
  certify [8, 17, 32, 64, 187] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_6_5 : GoodShape 6 5 7 :=
  certify [3, 5, 8, 11, 15, 20, 25, 32, 40, 50, 64, 84, 112, 159, 250, 503, 4706] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_7_1 : GoodShape 7 1 10 :=
  certify [24, 127] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_7_2 : GoodShape 7 2 9 :=
  certify [7, 15, 28, 52, 118, 1070] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_7_3 : GoodShape 7 3 8 :=
  certify [2, 5, 8, 11, 14, 18, 23, 29, 36, 44, 55, 69, 89, 117, 162, 243, 440, 1581] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_18_8_1 : GoodShape 8 1 9 :=
  certify [2, 5, 7, 10, 14, 18, 22, 28, 34, 42, 52, 64, 81, 104, 138, 195, 308, 632, 11071] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width18 : AtWidth 18 := by
  intro i v r hi hv hir hw
  have he : r = 18 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 8 := by omega
  interval_cases i
  · have hvMax : v ≤ 15 := by omega
    interval_cases v
    · exact shape_18_1_1
    · exact shape_18_1_2
    · exact shape_18_1_3
    · exact shape_18_1_4
    · exact shape_18_1_5
    · exact shape_18_1_6
    · exact shape_18_1_7
    · exact shape_18_1_8
    · exact shape_18_1_9
    · exact shape_18_1_10
    · exact shape_18_1_11
    · exact shape_18_1_12
    · exact shape_18_1_13
    · exact shape_18_1_14
    · exact shape_18_1_15
  · have hvMax : v ≤ 13 := by omega
    interval_cases v
    · exact shape_18_2_1
    · exact shape_18_2_2
    · exact shape_18_2_3
    · exact shape_18_2_4
    · exact shape_18_2_5
    · exact shape_18_2_6
    · exact shape_18_2_7
    · exact shape_18_2_8
    · exact shape_18_2_9
    · exact shape_18_2_10
    · exact shape_18_2_11
    · exact shape_18_2_12
    · exact shape_18_2_13
  · have hvMax : v ≤ 11 := by omega
    interval_cases v
    · exact shape_18_3_1
    · exact shape_18_3_2
    · exact shape_18_3_3
    · exact shape_18_3_4
    · exact shape_18_3_5
    · exact shape_18_3_6
    · exact shape_18_3_7
    · exact shape_18_3_8
    · exact shape_18_3_9
    · exact shape_18_3_10
    · exact shape_18_3_11
  · have hvMax : v ≤ 9 := by omega
    interval_cases v
    · exact shape_18_4_1
    · exact shape_18_4_2
    · exact shape_18_4_3
    · exact shape_18_4_4
    · exact shape_18_4_5
    · exact shape_18_4_6
    · exact shape_18_4_7
    · exact shape_18_4_8
    · exact shape_18_4_9
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_18_5_1
    · exact shape_18_5_2
    · exact shape_18_5_3
    · exact shape_18_5_4
    · exact shape_18_5_5
    · exact shape_18_5_6
    · exact shape_18_5_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_18_6_1
    · exact shape_18_6_2
    · exact shape_18_6_3
    · exact shape_18_6_4
    · exact shape_18_6_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_18_7_1
    · exact shape_18_7_2
    · exact shape_18_7_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_18_8_1

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_1 : GoodShape 1 1 17 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_2 : GoodShape 1 2 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_3 : GoodShape 1 3 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_4 : GoodShape 1 4 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_5 : GoodShape 1 5 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_6 : GoodShape 1 6 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_7 : GoodShape 1 7 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_8 : GoodShape 1 8 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_9 : GoodShape 1 9 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_10 : GoodShape 1 10 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_11 : GoodShape 1 11 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_12 : GoodShape 1 12 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_13 : GoodShape 1 13 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_14 : GoodShape 1 14 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_15 : GoodShape 1 15 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_1_16 : GoodShape 1 16 2 :=
  certify [19, 155] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_1 : GoodShape 2 1 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_2 : GoodShape 2 2 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_3 : GoodShape 2 3 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_4 : GoodShape 2 4 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_5 : GoodShape 2 5 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_6 : GoodShape 2 6 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_7 : GoodShape 2 7 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_8 : GoodShape 2 8 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_9 : GoodShape 2 9 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_10 : GoodShape 2 10 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_11 : GoodShape 2 11 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_12 : GoodShape 2 12 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_13 : GoodShape 2 13 4 :=
  certify [42] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_2_14 : GoodShape 2 14 3 :=
  certify [6, 13, 25, 46, 100, 473] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_1 : GoodShape 3 1 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_2 : GoodShape 3 2 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_3 : GoodShape 3 3 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_4 : GoodShape 3 4 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_5 : GoodShape 3 5 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_6 : GoodShape 3 6 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_7 : GoodShape 3 7 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_8 : GoodShape 3 8 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_9 : GoodShape 3 9 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_10 : GoodShape 3 10 6 :=
  certify [269] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_11 : GoodShape 3 11 5 :=
  certify [16, 51, 849] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_3_12 : GoodShape 3 12 4 :=
  certify [4, 8, 13, 20, 29, 43, 65, 107, 215, 1174] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_1 : GoodShape 4 1 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_2 : GoodShape 4 2 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_3 : GoodShape 4 3 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_4 : GoodShape 4 4 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_5 : GoodShape 4 5 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_6 : GoodShape 4 6 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_7 : GoodShape 4 7 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_8 : GoodShape 4 8 7 :=
  certify [46] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_9 : GoodShape 4 9 6 :=
  certify [10, 25, 59, 256] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_4_10 : GoodShape 4 10 5 :=
  certify [3, 6, 10, 14, 20, 27, 35, 47, 64, 90, 136, 235, 617] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_1 : GoodShape 5 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_2 : GoodShape 5 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_3 : GoodShape 5 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_4 : GoodShape 5 4 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_5 : GoodShape 5 5 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_6 : GoodShape 5 6 8 :=
  certify [28, 230] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_7 : GoodShape 5 7 7 :=
  certify [8, 18, 35, 74, 253] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_5_8 : GoodShape 5 8 6 :=
  certify [3, 5, 9, 12, 16, 21, 27, 34, 43, 55, 72, 95, 132, 197, 345, 1015] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_1 : GoodShape 6 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_2 : GoodShape 6 2 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_3 : GoodShape 6 3 10 :=
  certify [541] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_4 : GoodShape 6 4 9 :=
  certify [22, 92] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_5 : GoodShape 6 5 8 :=
  certify [7, 15, 27, 49, 102, 407] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_6_6 : GoodShape 6 6 7 :=
  certify [3, 5, 8, 11, 14, 19, 23, 29, 36, 44, 54, 68, 86, 111, 150, 217, 357, 840] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_7_1 : GoodShape 7 1 11 :=
  certify [221] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_7_2 : GoodShape 7 2 10 :=
  certify [20, 68] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_7_3 : GoodShape 7 3 9 :=
  certify [7, 14, 24, 40, 74, 173, 48857] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_7_4 : GoodShape 7 4 8 :=
  certify [2, 5, 7, 10, 13, 17, 21, 26, 32, 39, 47, 57, 70, 87, 110, 144, 197, 294, 527, 1837] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_8_1 : GoodShape 8 1 10 :=
  certify [6, 13, 22, 37, 65, 135, 669] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_19_8_2 : GoodShape 8 2 9 :=
  certify [2, 5, 7, 10, 13, 16, 20, 25, 30, 36, 44, 53, 64, 78, 96, 121, 158, 216, 322, 579, 2111] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width19 : AtWidth 19 := by
  intro i v r hi hv hir hw
  have he : r = 19 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 8 := by omega
  interval_cases i
  · have hvMax : v ≤ 16 := by omega
    interval_cases v
    · exact shape_19_1_1
    · exact shape_19_1_2
    · exact shape_19_1_3
    · exact shape_19_1_4
    · exact shape_19_1_5
    · exact shape_19_1_6
    · exact shape_19_1_7
    · exact shape_19_1_8
    · exact shape_19_1_9
    · exact shape_19_1_10
    · exact shape_19_1_11
    · exact shape_19_1_12
    · exact shape_19_1_13
    · exact shape_19_1_14
    · exact shape_19_1_15
    · exact shape_19_1_16
  · have hvMax : v ≤ 14 := by omega
    interval_cases v
    · exact shape_19_2_1
    · exact shape_19_2_2
    · exact shape_19_2_3
    · exact shape_19_2_4
    · exact shape_19_2_5
    · exact shape_19_2_6
    · exact shape_19_2_7
    · exact shape_19_2_8
    · exact shape_19_2_9
    · exact shape_19_2_10
    · exact shape_19_2_11
    · exact shape_19_2_12
    · exact shape_19_2_13
    · exact shape_19_2_14
  · have hvMax : v ≤ 12 := by omega
    interval_cases v
    · exact shape_19_3_1
    · exact shape_19_3_2
    · exact shape_19_3_3
    · exact shape_19_3_4
    · exact shape_19_3_5
    · exact shape_19_3_6
    · exact shape_19_3_7
    · exact shape_19_3_8
    · exact shape_19_3_9
    · exact shape_19_3_10
    · exact shape_19_3_11
    · exact shape_19_3_12
  · have hvMax : v ≤ 10 := by omega
    interval_cases v
    · exact shape_19_4_1
    · exact shape_19_4_2
    · exact shape_19_4_3
    · exact shape_19_4_4
    · exact shape_19_4_5
    · exact shape_19_4_6
    · exact shape_19_4_7
    · exact shape_19_4_8
    · exact shape_19_4_9
    · exact shape_19_4_10
  · have hvMax : v ≤ 8 := by omega
    interval_cases v
    · exact shape_19_5_1
    · exact shape_19_5_2
    · exact shape_19_5_3
    · exact shape_19_5_4
    · exact shape_19_5_5
    · exact shape_19_5_6
    · exact shape_19_5_7
    · exact shape_19_5_8
  · have hvMax : v ≤ 6 := by omega
    interval_cases v
    · exact shape_19_6_1
    · exact shape_19_6_2
    · exact shape_19_6_3
    · exact shape_19_6_4
    · exact shape_19_6_5
    · exact shape_19_6_6
  · have hvMax : v ≤ 4 := by omega
    interval_cases v
    · exact shape_19_7_1
    · exact shape_19_7_2
    · exact shape_19_7_3
    · exact shape_19_7_4
  · have hvMax : v ≤ 2 := by omega
    interval_cases v
    · exact shape_19_8_1
    · exact shape_19_8_2

end Pascal80550

namespace Pascal80550

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_1 : GoodShape 1 1 18 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_2 : GoodShape 1 2 17 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_3 : GoodShape 1 3 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_4 : GoodShape 1 4 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_5 : GoodShape 1 5 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_6 : GoodShape 1 6 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_7 : GoodShape 1 7 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_8 : GoodShape 1 8 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_9 : GoodShape 1 9 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_10 : GoodShape 1 10 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_11 : GoodShape 1 11 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_12 : GoodShape 1 12 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_13 : GoodShape 1 13 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_14 : GoodShape 1 14 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_15 : GoodShape 1 15 4 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_16 : GoodShape 1 16 3 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_1_17 : GoodShape 1 17 2 :=
  certify [18, 114] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_1 : GoodShape 2 1 17 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_2 : GoodShape 2 2 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_3 : GoodShape 2 3 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_4 : GoodShape 2 4 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_5 : GoodShape 2 5 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_6 : GoodShape 2 6 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_7 : GoodShape 2 7 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_8 : GoodShape 2 8 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_9 : GoodShape 2 9 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_10 : GoodShape 2 10 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_11 : GoodShape 2 11 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_12 : GoodShape 2 12 6 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_13 : GoodShape 2 13 5 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_14 : GoodShape 2 14 4 :=
  certify [38] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_2_15 : GoodShape 2 15 3 :=
  certify [6, 13, 23, 42, 81, 225] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_1 : GoodShape 3 1 16 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_2 : GoodShape 3 2 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_3 : GoodShape 3 3 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_4 : GoodShape 3 4 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_5 : GoodShape 3 5 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_6 : GoodShape 3 6 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_7 : GoodShape 3 7 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_8 : GoodShape 3 8 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_9 : GoodShape 3 9 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_10 : GoodShape 3 10 7 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_11 : GoodShape 3 11 6 :=
  certify [140] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_12 : GoodShape 3 12 5 :=
  certify [15, 44, 236] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_3_13 : GoodShape 3 13 4 :=
  certify [4, 8, 13, 19, 27, 39, 57, 86, 145, 325] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_1 : GoodShape 4 1 15 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_2 : GoodShape 4 2 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_3 : GoodShape 4 3 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_4 : GoodShape 4 4 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_5 : GoodShape 4 5 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_6 : GoodShape 4 6 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_7 : GoodShape 4 7 9 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_8 : GoodShape 4 8 8 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_9 : GoodShape 4 9 7 :=
  certify [39] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_10 : GoodShape 4 10 6 :=
  certify [10, 23, 49, 139] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_4_11 : GoodShape 4 11 5 :=
  certify [3, 6, 10, 14, 19, 25, 33, 43, 56, 75, 104, 155, 264, 667] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_1 : GoodShape 5 1 14 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_2 : GoodShape 5 2 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_3 : GoodShape 5 3 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_4 : GoodShape 5 4 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_5 : GoodShape 5 5 10 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_6 : GoodShape 5 6 9 :=
  certify [846] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_7 : GoodShape 5 7 8 :=
  certify [25, 115] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_8 : GoodShape 5 8 7 :=
  certify [8, 17, 31, 58, 134, 1747] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_5_9 : GoodShape 5 9 6 :=
  certify [3, 5, 8, 12, 16, 20, 25, 32, 39, 49, 62, 78, 102, 137, 197, 318, 700] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_1 : GoodShape 6 1 13 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_2 : GoodShape 6 2 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_3 : GoodShape 6 3 11 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_4 : GoodShape 6 4 10 :=
  certify [135] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_5 : GoodShape 6 5 9 :=
  certify [20, 63, 2457] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_6 : GoodShape 6 6 8 :=
  certify [7, 14, 24, 41, 73, 162, 1721] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_6_7 : GoodShape 6 7 7 :=
  certify [2, 5, 8, 11, 14, 18, 22, 27, 33, 40, 48, 58, 71, 89, 112, 146, 199, 294, 515, 1611] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_7_1 : GoodShape 7 1 12 :=
  certify [] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_7_2 : GoodShape 7 2 11 :=
  certify [90] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_7_3 : GoodShape 7 3 10 :=
  certify [17, 48, 241] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_7_4 : GoodShape 7 4 9 :=
  certify [6, 13, 21, 34, 56, 100, 248] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_7_5 : GoodShape 7 5 8 :=
  certify [2, 5, 7, 10, 13, 16, 20, 24, 29, 35, 42, 50, 59, 71, 87, 107, 134, 174, 236, 350, 620, 2094] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_8_1 : GoodShape 8 1 11 :=
  certify [16, 43, 167] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_8_2 : GoodShape 8 2 10 :=
  certify [6, 12, 20, 31, 49, 82, 166, 786] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_8_3 : GoodShape 8 3 9 :=
  certify [2, 5, 7, 9, 12, 15, 19, 23, 28, 33, 39, 46, 54, 64, 76, 92, 112, 138, 177, 235, 337, 554, 1354] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private theorem shape_20_9_1 : GoodShape 9 1 10 :=
  certify [2, 4, 7, 9, 12, 15, 19, 22, 27, 32, 37, 44, 52, 61, 72, 86, 103, 126, 158, 204, 277, 410, 735, 2693] (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem width20 : AtWidth 20 := by
  intro i v r hi hv hir hw
  have he : r = 20 - (i+v) := by omega
  subst r
  have hiMax : i ≤ 9 := by omega
  interval_cases i
  · have hvMax : v ≤ 17 := by omega
    interval_cases v
    · exact shape_20_1_1
    · exact shape_20_1_2
    · exact shape_20_1_3
    · exact shape_20_1_4
    · exact shape_20_1_5
    · exact shape_20_1_6
    · exact shape_20_1_7
    · exact shape_20_1_8
    · exact shape_20_1_9
    · exact shape_20_1_10
    · exact shape_20_1_11
    · exact shape_20_1_12
    · exact shape_20_1_13
    · exact shape_20_1_14
    · exact shape_20_1_15
    · exact shape_20_1_16
    · exact shape_20_1_17
  · have hvMax : v ≤ 15 := by omega
    interval_cases v
    · exact shape_20_2_1
    · exact shape_20_2_2
    · exact shape_20_2_3
    · exact shape_20_2_4
    · exact shape_20_2_5
    · exact shape_20_2_6
    · exact shape_20_2_7
    · exact shape_20_2_8
    · exact shape_20_2_9
    · exact shape_20_2_10
    · exact shape_20_2_11
    · exact shape_20_2_12
    · exact shape_20_2_13
    · exact shape_20_2_14
    · exact shape_20_2_15
  · have hvMax : v ≤ 13 := by omega
    interval_cases v
    · exact shape_20_3_1
    · exact shape_20_3_2
    · exact shape_20_3_3
    · exact shape_20_3_4
    · exact shape_20_3_5
    · exact shape_20_3_6
    · exact shape_20_3_7
    · exact shape_20_3_8
    · exact shape_20_3_9
    · exact shape_20_3_10
    · exact shape_20_3_11
    · exact shape_20_3_12
    · exact shape_20_3_13
  · have hvMax : v ≤ 11 := by omega
    interval_cases v
    · exact shape_20_4_1
    · exact shape_20_4_2
    · exact shape_20_4_3
    · exact shape_20_4_4
    · exact shape_20_4_5
    · exact shape_20_4_6
    · exact shape_20_4_7
    · exact shape_20_4_8
    · exact shape_20_4_9
    · exact shape_20_4_10
    · exact shape_20_4_11
  · have hvMax : v ≤ 9 := by omega
    interval_cases v
    · exact shape_20_5_1
    · exact shape_20_5_2
    · exact shape_20_5_3
    · exact shape_20_5_4
    · exact shape_20_5_5
    · exact shape_20_5_6
    · exact shape_20_5_7
    · exact shape_20_5_8
    · exact shape_20_5_9
  · have hvMax : v ≤ 7 := by omega
    interval_cases v
    · exact shape_20_6_1
    · exact shape_20_6_2
    · exact shape_20_6_3
    · exact shape_20_6_4
    · exact shape_20_6_5
    · exact shape_20_6_6
    · exact shape_20_6_7
  · have hvMax : v ≤ 5 := by omega
    interval_cases v
    · exact shape_20_7_1
    · exact shape_20_7_2
    · exact shape_20_7_3
    · exact shape_20_7_4
    · exact shape_20_7_5
  · have hvMax : v ≤ 3 := by omega
    interval_cases v
    · exact shape_20_8_1
    · exact shape_20_8_2
    · exact shape_20_8_3
  · have hvMax : v ≤ 1 := by omega
    interval_cases v
    · exact shape_20_9_1

end Pascal80550

/-!
For every Pascal row, the ratio/root function in the original catalogue
statement is injective on its prescribed domain restricted to width ≤ 20.
-/
namespace Pascal80550

theorem conditions20 : H1UpTo 20 ∧ H2UpTo 20 := by
  apply conditions
  intro w hlo hhi
  interval_cases w
  · exact width9
  · exact width10
  · exact width11
  · exact width12
  · exact width13
  · exact width14
  · exact width15
  · exact width16
  · exact width17
  · exact width18
  · exact width19
  · exact width20

theorem injective20 (n : ℕ) (hn : 2 ≤ n) :
    Set.InjOn (OMA.S_mo_80550.f n) {p : ℕ × ℕ |
      p.1 < p.2 ∧ p.2 ≤ n ∧ p.1 + p.2 ≠ n ∧ p.2 - p.1 ≤ 20} :=
  bounded_injective 20 conditions20.1 conditions20.2 n hn

end Pascal80550

theorem OMA.solution : OMA.R_mo_80550_R1_H2_R1.H1 := Pascal80550.conditions20.2

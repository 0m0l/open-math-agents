import OMAStatements.S_mo_386363
import Mathlib
open OMA.S_mo_386363 Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace OMA_Helpers
abbrev P := ℂ × ℂ
def R (p : P) := p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ p.1 ≠ -p.2
def G (p : P) := ‖p.1 - p.2‖ ≤ ‖p.1 + p.2‖
def S (p : P) := ‖p.1 - p.2‖ < ‖p.1 + p.2‖
def Step (p q : P) := q.1 = (p.1 + p.2)/2 ∧ q.2 ^ 2 = p.1*p.2
def D (p : P) := (p.1-p.2)/(p.1+p.2)
variable {p q : P}
lemma R.sum (r : R p) : p.1+p.2 ≠ 0 := fun e => r.2.2.2 (eq_neg_of_add_eq_zero_left e)
lemma Step.reg (h : Step p q) (r : R p) : R q := by
  have e : q.1 ^ 2 - q.2 ^ 2 = ((p.1-p.2)/2)^2 := by rw [h.1,h.2]; ring
  have d : q.1 ^ 2 ≠ q.2 ^ 2 := sub_ne_zero.mp (e ▸ by
    exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr r.2.2.1) two_ne_zero) : q.1 ^ 2 - q.2 ^ 2 ≠ 0)
  refine ⟨h.1.symm ▸ div_ne_zero r.sum two_ne_zero, ?_, ?_, ?_⟩
  · intro l
    exact mul_ne_zero r.1 r.2.1 (by rw [← h.2,l]; simp)
  · exact fun l => d (by rw [l])
  · exact fun l => d (by rw [l,neg_sq])
lemma dre (r : R p) : 0 < (D p).re ↔ ‖p.2‖ < ‖p.1‖ := by
  rw [D, div_re, ← add_div, lt_div_iff₀ (normSq_pos.mpr r.sum), zero_mul,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [add_re,sub_re,add_im,sub_im,normSq_apply]
  constructor <;> intro <;> linarith
lemma transD (h : Step p q) (r : R p) :
    ∃ s : ℂ, D q = s^2 ∧ D p = 2*s/(1+s^2) := by
  let s := (p.1-p.2)/2/(q.1+q.2)
  have f := (h.reg r).sum
  have e : D q = s^2 := by
    unfold D s
    rw [div_pow, div_eq_div_iff f (pow_ne_zero _ f)]
    have t : (q.1-q.2)*(q.1+q.2) = ((p.1-p.2)/2)^2 := by
      rw [mul_comm,← sq_sub_sq,h.1,h.2]; ring
    rw [← t]; ring
  refine ⟨s,e,?_⟩
  rw [← e,show 1+D q = (p.1+p.2)/(q.1+q.2) by
    unfold D
    field_simp
    linear_combination 2*h.1]
  unfold s D
  have := r.sum
  field_simp
  <;> ring
def slope (z : ℂ) := |z.im| / z.re
lemma grow {s : ℂ} (e : 0 < (s^2).re) (d : 0 < (2*s/(1+s^2)).re) :
    slope (2*s/(1+s^2)) ≤ 1 ∧ 2*slope (2*s/(1+s^2)) ≤ slope (s^2) := by
  have nn : 0 < normSq (1+s^2) := normSq_pos.mpr (by
    intro h
    have := congrArg Complex.re h
    simp only [add_re,one_re,zero_re] at this
    linarith)
  have a : (2*s/(1+s^2)).re = 2*s.re*(1+normSq s)/normSq (1+s^2) := by
    rw [div_re]; congr 1; simp [sq,normSq_apply]; ring
  have b : (2*s/(1+s^2)).im = 2*s.im*(1-normSq s)/normSq (1+s^2) := by
    rw [div_im]; congr 1; simp [sq,normSq_apply]; ring
  have n := normSq_nonneg s
  rw [a] at d
  have x : 0 < s.re := by
    rw [lt_div_iff₀ nn,zero_mul] at d
    have := pos_of_mul_pos_left d (by linarith : 0 ≤ 1+normSq s)
    linarith
  have l : slope (2*s/(1+s^2)) ≤ |s.im| / s.re := by
    unfold slope
    rw [a,b,abs_div,abs_of_pos nn,div_div_div_cancel_right₀ nn.ne',abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have u : |1-normSq s| ≤ 1+normSq s := abs_le.mpr ⟨by linarith, by linarith⟩
    field_simp
    <;> nlinarith [mul_le_mul_of_nonneg_left u (abs_nonneg s.im)]
  simp only [sq,mul_re,mul_im] at e
  constructor
  · apply l.trans
    rw [div_le_iff₀ x]
    nlinarith [sq_abs s.im]
  apply le_trans (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
  unfold slope
  rw [← mul_div_assoc,div_le_div_iff₀ x (by simpa [sq] using e : 0 < (s^2).re)]
  rw [show (s^2).im = 2*s.re*s.im by simp [sq]; ring,abs_mul,abs_of_pos (by positivity : 0 < 2*s.re)]
  simp only [sq,mul_re]
  nlinarith [mul_nonneg (abs_nonneg s.im) (sq_nonneg s.im)]

lemma realD {x : ℕ → P} (h : ∀ n, Step (x n) (x (n+1))) (r : ∀ n, R (x n))
    (l : ∀ n, ‖(x n).2‖ < ‖(x n).1‖) : (D (x 0)).im = 0 := by
  have t n := (dre (r n)).mpr (l n)
  have f n : slope (D (x n)) ≤ 1 ∧ 2*slope (D (x n)) ≤ slope (D (x (n+1))) := by
    obtain ⟨s,a,b⟩ := transD (h n) (r n)
    rw [a,b]
    exact grow (a ▸ t (n+1)) (b ▸ t n)
  by_contra v
  have u : 0 < slope (D (x 0)) := div_pos (abs_pos.mpr v) (t 0)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one u (by norm_num : (1/2:ℝ) < 1)
  have w (k : ℕ) : slope (D (x 0)) ≤ (1/2:ℝ)^k * slope (D (x k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (by linarith [(f k).2]) (by positivity))
  exact hn.not_ge ((w n).trans (mul_le_of_le_one_right (by positivity) (f n).1))

lemma root (z : ℂ) : principalSqrt z ^ 2 = z := by simp [principalSqrt, one_div]
lemma half {z : ℂ} (h : z ≠ 0) : inPrincipalHalfPlane (principalSqrt z) := by
  unfold inPrincipalHalfPlane principalSqrt
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by push_cast; rfl, cpow_ofReal_re, cpow_ofReal_im]
  have hp := Real.rpow_pos_of_pos (norm_pos_iff.mpr h) (1/2:ℝ)
  rcases (arg_le_pi z).eq_or_lt with e|e
  · right
    rw [e, ← div_eq_mul_one_div, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero,mul_one,true_and]; exact hp
  left
  exact mul_pos hp (Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_lt_arg z], by linarith⟩)
lemma ps (p : P) : Step p (agpStep p) := ⟨rfl, root _⟩
lemma os (p : P) : Step p (agoStep p) := by
  refine ⟨rfl, ?_⟩
  simp only [agoStep, optimalSqrt]
  split <;> simp [root]
lemma good (p : P) : G (agoStep p) := by
  simp only [G, agoStep, optimalSqrt]
  split
  · rename_i h
    exact h.elim le_of_lt (fun e => e.1.le)
  · rename_i h
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact le_of_not_gt (fun l => h (Or.inl l))
lemma Step.norm (h : Step p q) : ‖q.2‖^2 = ‖p.1‖*‖p.2‖ := by
  rw [← norm_pow,h.2,norm_mul]
lemma strict {a b : ℂ} : S (a,b) ↔ 0 < (a*conj b).re := by
  unfold S
  dsimp
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [← Complex.normSq_eq_norm_sq, normSq_add, normSq_sub]
  constructor <;> intro l <;> linarith
lemma Step.coef (h : Step p q) (r : R p) :
    ∃ c : ℝ, (c:ℂ)*q.2 = (‖p.2‖:ℂ)*p.1 + (‖p.1‖:ℂ)*p.2 ∧
      |c| ≤ 2*‖q.2‖ ∧ (S q ↔ 0 < c) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨u,w⟩ := q
  have ha := norm_pos_iff.mpr r.1
  have hb := norm_pos_iff.mpr r.2.1
  have hw := (h.reg r).2.1
  have e := h.2
  have n := h.norm
  dsimp at ha hb hw e n
  let c := 2*(a*conj w).re / ‖a‖
  have id : (b*conj w)*(‖a‖:ℂ) = conj (a*conj w)*(‖b‖:ℂ) := by
    apply mul_right_cancel₀ (show a ≠ 0 from r.1)
    calc
      _ = (w*conj w)*w*‖a‖ := by rw [show w*conj w*w = a*b*conj w by rw [← e]; ring]; ring
      _ = _ := by rw [mul_conj, normSq_eq_norm_sq,n,map_mul,starRingEnd_self_apply]
                  push_cast
                  rw [show conj a*w*↑‖b‖*a = (a*conj a)*w*↑‖b‖ by ring,mul_conj,normSq_eq_norm_sq]
                  push_cast
                  ring
  refine ⟨c, ?_, ?_, ?_⟩
  · dsimp
    apply mul_right_cancel₀ (show conj w ≠ 0 by simpa using hw)
    rw [mul_assoc,mul_conj,normSq_eq_norm_sq,n]
    unfold c
    push_cast
    rw [show 2*↑(a*conj w).re = a*conj w + conj (a*conj w) by rw [Complex.add_conj]; push_cast; rfl]
    have hn : (‖a‖:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
    linear_combination -id
  · unfold c
    rw [abs_div,abs_of_pos ha,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ ha]
    have l := abs_re_le_norm (a*conj w)
    rw [norm_mul,norm_conj] at l
    nlinarith
  · rw [strict]
    have t := congrArg Complex.re id
    rw [mul_re, mul_re (conj _),ofReal_re,ofReal_re,ofReal_im,ofReal_im,conj_re,mul_zero,mul_zero,sub_zero,sub_zero] at t
    have hu := h.1
    dsimp at hu
    rw [hu,div_mul_eq_mul_div,add_mul]
    simp only [div_ofNat_re,add_re]
    unfold c
    rw [lt_div_iff₀ ha]
    constructor <;> intro l
    · by_contra! l'
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (a*conj w).re ≤ 0 by linarith) hb.le]
    · by_contra! l'
      nlinarith
lemma Step.proj (h : Step p q) (r : R p) (z : ℂ) :
    ∃ c : ℝ, c*(z*q.2).re = ‖p.2‖*(z*p.1).re + ‖p.1‖*(z*p.2).re ∧
      |c| ≤ 2*‖q.2‖ ∧ (S q ↔ 0 < c) := by
  obtain ⟨c,e,l,t⟩ := h.coef r
  refine ⟨c,?_,l,t⟩
  have f := congrArg Complex.re (congrArg (z * ·) e)
  rw [mul_left_comm z, mul_add z, mul_left_comm z, mul_left_comm z (↑‖p.1‖)] at f
  simpa using f
lemma Step.avg (h : Step p q) (z : ℂ) :
    (z*q.1).re = ((z*p.1).re + (z*p.2).re)/2 := by
  rw [h.1,← mul_div_assoc,mul_add,div_ofNat_re,add_re]
lemma nextS (r : R p) (g : G p) : S (agoStep p) := by
  have f : 0 ≤ (p.1*conj p.2).re := by
    by_contra! h
    have d := (strict (a:=p.1) (b:= -p.2)).mpr (by rw [map_neg,mul_neg,neg_re]; linarith)
    simp only [S,sub_neg_eq_add,← sub_eq_add_neg] at d
    exact not_lt.mpr g d
  let z := conj p.2
  have l : 0 < ‖p.2‖*(z*p.1).re + ‖p.1‖*(z*p.2).re := by
    unfold z
    rw [mul_comm _ p.1, mul_comm _ p.2,mul_conj,ofReal_re,normSq_eq_norm_sq]
    have := norm_pos_iff.mpr r.1
    have := norm_pos_iff.mpr r.2.1
    positivity
  obtain ⟨c,e,_,t⟩ := (os p).proj r z
  rw [← e] at l
  rcases mul_pos_iff.mp l with a|a
  · exact t.mpr a.1
  have k : Step p ((agoStep p).1,-(agoStep p).2) := ⟨rfl, by simp [(os p).2]⟩
  obtain ⟨d,f,_,v⟩ := k.proj r z
  dsimp at f
  rw [mul_neg,neg_re,← e] at f
  have s := v.mpr (pos_of_mul_pos_left (f.symm ▸ l) (neg_pos.mpr a.2).le)
  simp only [S,sub_neg_eq_add,← sub_eq_add_neg] at s
  exact False.elim (not_lt.mpr (good p) s)

abbrev H := inPrincipalHalfPlane
variable {a b : ℂ}
lemma opp (h : H a) : ¬ H (-a) := by
  simp only [H,inPrincipalHalfPlane,neg_re,neg_im] at *
  grind
lemma flip (r : a ≠ 0) (h : ¬ H a) : H (-a) := by
  have : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra! e
    exact r (Complex.ext e.1 e.2)
  simp only [H,inPrincipalHalfPlane,neg_re,neg_im] at *
  grind
lemma comb {u v : ℝ} (ha : H a) (hb : H b) (hu : 0 < u) (hv : 0 ≤ v) :
    H (u*a+v*b) := by
  simp only [H,inPrincipalHalfPlane,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at *
  rcases hv.eq_or_lt with e|e
  · subst v; simpa [mul_pos_iff_of_pos_left hu,hu.ne'] using ha
  rcases ha with ha|⟨ha,ha'⟩ <;> rcases hb with hb|⟨hb,hb'⟩
  · left; positivity
  · left; rw [hb,mul_zero,add_zero]; positivity
  · left; rw [ha,mul_zero,zero_add]; positivity
  · right; exact ⟨by simp [ha,hb],by positivity⟩
lemma scale {u : ℝ} (hu : 0 < u) : H (u*a) ↔ H a := by
  simp only [H,inPrincipalHalfPlane,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,mul_pos_iff_of_pos_left hu,
    mul_eq_zero,hu.ne',false_or]
lemma both (h : Step p q) (r : R p) (x : H p.1) (y : H p.2) :
    H q.1 ∧ (S q ↔ H q.2) := by
  obtain ⟨c,e,_,t⟩ := h.coef r
  have f := comb x y (norm_pos_iff.mpr r.2.1) (norm_nonneg p.1)
  rw [← e] at f
  constructor
  · rw [h.1,show (p.1+p.2)/2 = ((1/2:ℝ):ℂ)*p.1+((1/2:ℝ):ℂ)*p.2 by push_cast; ring]
    exact comb x y (by norm_num) (by norm_num)
  rw [t]
  refine ⟨fun l => (scale l).mp f,fun z => ?_⟩
  by_contra! l
  rcases l.eq_or_lt with u|u
  · simp [u,H,inPrincipalHalfPlane] at f
  exact opp f (by simpa using (scale (neg_pos.mpr u)).mpr z)
lemma cross (h : Step p q) (r : R p) (y : H p.2) (z : H q.2)
    (l : ‖p.1‖ ≤ ‖p.2‖) (s : S q ∨ ¬ H (q.1+q.2)) : H q.1 := by
  obtain ⟨c,e,d,t⟩ := h.coef r
  have u := norm_pos_iff.mpr r.2.1
  by_contra n
  have w := flip (h.reg r).1 n
  have j : H (↑(-c : ℝ)*q.2) := by
    rw [show ↑(-c : ℝ)*q.2 = ↑(2*‖p.2‖:ℝ)*(-q.1)+↑(‖p.2‖-‖p.1‖:ℝ)*p.2 by
      push_cast; rw [h.1]; linear_combination -e]
    exact comb w y (by positivity) (sub_nonneg.mpr l)
  have k : c < 0 := by
    by_contra! m
    rcases m.eq_or_lt with v|v
    · simp [← v,H,inPrincipalHalfPlane] at j
    exact opp j (by simpa using (scale v).mpr z)
  rcases s with s|s
  · exact (t.mp s).not_ge k.le
  have a := norm_pos_iff.mpr r.1
  have b := norm_pos_iff.mpr (h.reg r).2.1
  have i : -c ≤ 2*‖q.2‖ := (neg_le_abs _).trans d
  have v : 2*‖q.2‖ ≤ 2*‖p.2‖ := by nlinarith [h.norm]
  apply s
  apply (scale (show 0 < 2*‖p.2‖ by positivity)).mp
  rw [show ↑(2*‖p.2‖:ℝ)*(q.1+q.2) = ↑(2*‖p.2‖+c:ℝ)*q.2+↑(‖p.2‖-‖p.1‖:ℝ)*p.2 by
    push_cast; rw [h.1]; linear_combination -e]
  rcases l.eq_or_lt with m|m
  · have j' : 0 < 2*‖p.2‖+c := by
      by_contra! L
      have E : c = -(2*‖p.2‖) := by linarith
      apply (h.reg r).sum
      apply mul_left_cancel₀ (show (‖p.2‖:ℂ) ≠ 0 by exact_mod_cast u.ne')
      rw [E,m] at e
      push_cast at e
      rw [h.1,mul_zero]
      linear_combination -e/2
    exact comb z y j' (by linarith)
  rw [add_comm]
  exact comb y z (by linarith) (by linarith)

structure Path (x : ℕ → P) : Prop where
  step : ∀ n, Step (x n) (x (n+1))
  reg : ∀ n, R (x n)
variable {x : ℕ → P} {L : ℂ}
lemma Path.tail (h : Path x) (k : ℕ) : Path (fun n => x (k+n)) :=
  ⟨fun n => h.step _,fun n => h.reg _⟩
lemma same (h : Path x) (l : ∀ n, ‖(x n).2‖ < ‖(x n).1‖) (b : H (x 0).2) :
    H (x 0).1 := by
  have i := realD h.step h.reg l
  have j : (D (x 1)).im = 0 := realD (h.tail 1).step (h.tail 1).reg (fun _ => l _)
  have k := (dre (h.reg 1)).mpr (l 1)
  obtain ⟨s,e,f⟩ := transD (h.step 0) (h.reg 0)
  rw [e] at j k
  simp only [sq,mul_re,mul_im] at j k
  have v : s.im = 0 := by
    have u : s.re ≠ 0 := fun u => by rw [u] at k; nlinarith
    exact (mul_eq_zero.mp (show s.re*s.im = 0 by linarith)).resolve_left u
  have w : (D (x 0)).re ≤ 1 := by
    rw [f,← show (s.re:ℂ) = s by apply Complex.ext <;> simp [v]]
    rw [show 2*(s.re:ℂ)/(1+(s.re:ℂ)^2) = ↑(2*s.re/(1+s.re^2):ℝ) by push_cast; rfl,
      ofReal_re,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s.re-1)]
  let d := (D (x 0)).re
  have t : 0 < d := (dre (h.reg 0)).mpr (l 0)
  have m : ↑(1-d:ℝ)*(x 0).1 = ↑(1+d:ℝ)*(x 0).2 := by
    push_cast
    rw [show (d:ℂ) = D (x 0) by apply Complex.ext <;> simp [d,i]]
    unfold D
    linear_combination -(div_mul_cancel₀ ((x 0).1-(x 0).2) (h.reg 0).sum)
  have z := (scale (by positivity : 0 < 1+d)).mpr b
  rw [← m] at z
  rcases w.eq_or_lt with u|u
  · simp [d,u,H,inPrincipalHalfPlane] at z
  exact (scale (sub_pos.mpr u)).mp z
lemma enter (h : Path x) (b : ∀ n, H (x n).2) : ∃ k, H (x k).1 := by
    by_contra! no
    apply no 0
    apply same h _ (b 0)
    intro n
    by_contra! l
    apply no (n+1)
    apply cross (h.step n) (h.reg n) (b n) (b _) l
    right
    intro m
    apply no (n+2)
    rw [(h.step (n+1)).1,div_eq_inv_mul]
    simpa using (scale (by norm_num : (0:ℝ)<2⁻¹)).mpr m
lemma onward (h : Path x) (b : ∀ n, H (x n).2) (k) (hk : H (x k).1) : ∀ n ≥ k, S (x (n+1)) := by
  have u n (hn : k ≤ n) : H (x n).1 := by
    induction n,hn using Nat.le_induction with
    | base => exact hk
    | succ n _ ih => exact (both (h.step n) (h.reg n) ih (b n)).1
  exact fun n hn => (both (h.step n) (h.reg n) (u n hn) (b n)).2.mpr (b _)
lemma stay (h : Step p q) (r : R p) (s : S q) (x : H (-p.1)) (y : H (-p.2)) :
    H (-q.1) ∧ H (-q.2) := by
  have k : Step (-p.1,-p.2) (-q.1,-q.2) := ⟨by simp [h.1]; ring,by simp [h.2]⟩
  have u : R (-p.1,-p.2) := by
    simp only [R,neg_ne_zero,ne_eq,neg_inj]
    exact ⟨r.1,r.2.1,r.2.2.1,by simpa using r.2.2.2⟩
  have v : S (-q.1,-q.2) := by
    rw [strict,map_neg,neg_mul_neg]; exact strict.mp s
  exact ⟨(both k u x y).1,(both k u x y).2.mp v⟩
lemma before (h : Step p q) (r : R p) (s : S q) (y : H p.2)
    (l : ‖p.2‖ < ‖p.1‖) (z : H (-q.2)) : H (-q.1) := by
  obtain ⟨c,e,_,t⟩ := h.coef r
  have u := norm_pos_iff.mpr r.2.1
  apply (scale (show 0 < 2*‖p.2‖ by positivity)).mp
  rw [show ↑(2*‖p.2‖:ℝ)*(-q.1) = ↑c*(-q.2)+↑(‖p.1‖-‖p.2‖:ℝ)*p.2 by
    push_cast; rw [h.1]; linear_combination e]
  exact comb z y (t.mp s) (sub_nonneg.mpr l.le)

lemma test (h : Path x) (g : ∀ n, S (x (n+1))) (b : H (x 0).2)
    (k : ℕ) (u : H (x k).2) (l : ∀ n, n+1 < k → ‖(x n).2‖ < ‖(x n).1‖)
    (m : k = 0 ∧ (∀ n, ‖(x n).2‖ < ‖(x n).1‖) ∨
      ∃ j, k = j+1 ∧ ‖(x j).1‖ ≤ ‖(x j).2‖) : ∀ n, H (x n).2 := by
  have v n (hn : n ≤ k) : H (x n).2 ∨ H (-(x n).1) ∧ H (-(x n).2) := by
    induction n with
    | zero => exact Or.inl b
    | succ n ih =>
      by_cases E : n+1 = k
      · exact Or.inl (E.symm ▸ u)
      rcases ih (by omega) with y|⟨a,y⟩
      · by_cases z : H (x (n+1)).2
        · exact Or.inl z
        have w := flip (h.reg _).2.1 z
        exact Or.inr ⟨before (h.step n) (h.reg n) (g n) y (l n (by omega)) w,w⟩
      exact Or.inr (stay (h.step n) (h.reg n) (g n) a y)
  have f n (hn : n ≤ k) : H (x n).2 := by
    rcases v n hn with y|w
    · exact y
    exfalso
    apply opp u
    suffices H (-(x k).1) ∧ H (-(x k).2) from this.2
    clear u l m v
    induction k,hn using Nat.le_induction with
    | base => exact w
    | succ j _ ih => exact stay (h.step j) (h.reg j) (g j) ih.1 ih.2
  have a : H (x k).1 := by
    rcases m with ⟨rfl,m⟩|⟨j,rfl,m⟩
    · exact same h m b
    exact cross (h.step j) (h.reg j) (f j (by omega)) u m (Or.inl (g j))
  intro n
  rcases le_total n k with z|z
  · exact f n z
  suffices H (x n).1 ∧ H (x n).2 from this.2
  induction n,z using Nat.le_induction with
  | base => exact ⟨a,u⟩
  | succ n _ ih =>
    have t := both (h.step n) (h.reg n) ih.1 ih.2
    exact ⟨t.1,t.2.mp (g n)⟩

lemma Step.shrink (h : Step p q) (g : S q) : ‖q.1-q.2‖ ≤ ‖p.1-p.2‖/2 := by
  have l := mul_le_mul_of_nonneg_left g.le (norm_nonneg (q.1-q.2))
  have e : ‖q.1-q.2‖ * ‖q.1+q.2‖ = (‖p.1-p.2‖/2)^2 := by
    rw [← norm_mul,show (q.1-q.2)*(q.1+q.2) = ((p.1-p.2)/2)^2 by
      rw [mul_comm,← sq_sub_sq,h.1,h.2]; ring,norm_pow,norm_div]
    norm_num
  rw [e] at l
  nlinarith [norm_nonneg (p.1-p.2)]
lemma limitPos (h : Path x) (l : HasAGM x L) (k : ℕ) (g : ∀ n ≥ k, S (x (n+1))) (z : ℂ)
    (a : 0 ≤ (z*(x k).1).re) (b : 0 < (z*(x k).2).re) : 0 < (z*L).re := by
  let m := min (z*(x (k+1)).1).re (z*(x (k+1)).2).re
  have hm : 0 < m := by
    apply lt_min
    · rw [(h.step k).avg]; linarith
    obtain ⟨c,e,d,t⟩ := (h.step k).proj (h.reg k) z
    have := norm_pos_iff.mpr (h.reg k).1
    apply pos_of_mul_pos_right _ (t.mp (g k le_rfl)).le
    rw [e]; positivity
  apply lt_of_lt_of_le hm
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (l.1.const_mul z))
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  suffices m ≤ (z*(x n).1).re ∧ m ≤ (z*(x n).2).re from this.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨min_le_left _ _,min_le_right _ _⟩
  | succ n hn ih =>
    constructor
    · rw [(h.step n).avg]; linarith [ih.1,ih.2]
    obtain ⟨c,e,d,t⟩ := (h.step n).proj (h.reg n) z
    apply le_of_mul_le_mul_left _ (t.mp (g n (by omega)))
    rw [e]
    have cc : c ≤ ‖(x n).1‖+‖(x n).2‖ := by
      apply (le_abs_self c).trans (d.trans _)
      nlinarith [(h.step n).norm,sq_nonneg (‖(x n).1‖-‖(x n).2‖),
        norm_nonneg (x n).1,norm_nonneg (x n).2]
    nlinarith [mul_le_mul_of_nonneg_right cc hm.le,
      mul_le_mul_of_nonneg_left ih.1 (norm_nonneg (x n).2),
      mul_le_mul_of_nonneg_left ih.2 (norm_nonneg (x n).1)]
lemma conv (h : Path x) (g : ∀ᶠ n in atTop, S (x n)) : ∃ L, L ≠ 0 ∧ HasAGM x L := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 g
  let a := fun n => (x (n+k)).1
  let b := fun n => (x (n+k)).2
  have t (n : ℕ) : Step (a n,b n) (a (n+1),b (n+1)) := by
    simpa [a,b,Nat.succ_add] using h.step (n+k)
  have bd (n : ℕ) : ‖a n-b n‖ ≤ ‖a 0-b 0‖*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have s : S (a (n+1),b (n+1)) := hk _ (Nat.le_add_left k (n+1))
      have u := (t n).shrink s
      dsimp at u
      rw [pow_succ]; linarith
  have ca : CauchySeq a := by
    apply cauchySeq_of_le_geometric (1/2) ‖a 0-b 0‖ (by norm_num)
    intro n
    rw [dist_eq_norm]
    have e : a (n+1) = (a n+b n)/2 := (t n).1
    rw [e]
    first | rw [show (a n+b n)/2-a n = -(a n-b n)/2 by ring,norm_div,norm_neg]
          | rw [show a n-(a n+b n)/2 = (a n-b n)/2 by ring,norm_div]
    norm_num
    linarith [bd n,norm_nonneg (a n-b n)]
  obtain ⟨L,hl⟩ := cauchySeq_tendsto_of_complete ca
  have d : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm _ _).le.trans (bd n)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul ‖a 0-b 0‖
  have l : HasAGM x L := ⟨(tendsto_add_atTop_iff_nat k).mp hl,
    (tendsto_add_atTop_iff_nat k).mp (show Tendsto b atTop (𝓝 L) from by
      simp only [dist_eq_norm] at d
      have u : Tendsto (fun n => a n-b n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr d
      simpa using hl.sub u)⟩
  refine ⟨L,?_,l⟩
  have f := limitPos h l k (fun n hn => hk _ (by omega)) (conj (x k).2)
  rw [mul_comm _ (x k).1, mul_comm _ (x k).2,mul_conj,ofReal_re,normSq_eq_norm_sq] at f
  have j := f (strict.mp (hk k le_rfl)).le (pow_pos (norm_pos_iff.mpr (h.reg k).2.1) _)
  intro e
  simp [e] at j

lemma limH (h : Path x) (l : HasAGM x L) (k : ℕ) (g : ∀ n ≥ k, S (x (n+1))) (z : ℂ)
    (a : H (z*(x k).1)) (b : H (z*(x k).2)) : H (z*L) := by
  have t := limitPos h l k g z
  have m : 0 ≤ (z*(x k).1).re := a.elim le_of_lt (fun e => e.1.ge)
  rcases b with b|⟨b,v⟩
  · exact Or.inl (t m b)
  rcases a with a|⟨a,u⟩
  · left
    apply limitPos h l (k+1) (fun n hn => g n (by omega)) z
    · rw [(h.step k).avg,b]; linarith
    obtain ⟨c,e,_,f⟩ := (h.step k).proj (h.reg k) z
    apply pos_of_mul_pos_right _ (f.mp (g k le_rfl)).le
    rw [e,b,mul_zero,add_zero]
    exact mul_pos (norm_pos_iff.mpr (h.reg k).2.1) a
  right
  constructor
  · apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp (l.1.const_mul z))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    suffices (z*(x n).1).re = 0 ∧ (z*(x n).2).re = 0 from this.1.symm
    induction n,hn using Nat.le_induction with
    | base => exact ⟨a,b⟩
    | succ n hn ih =>
      obtain ⟨c,e,_,f⟩ := (h.step n).proj (h.reg n) z
      rw [ih.1,ih.2,mul_zero,mul_zero,add_zero] at e
      exact ⟨by rw [(h.step n).avg,ih.1,ih.2]; norm_num,
        (mul_eq_zero.mp e).resolve_left (f.mp (g n hn)).ne'⟩
  have j := limitPos h l k g (-I*z)
  simp only [mul_assoc,neg_mul,neg_re,I_mul_re,neg_neg] at j
  exact j u.le v
lemma eventualS {k : ℕ} (g : ∀ n ≥ k, S (x (n+1))) : ∀ᶠ n in atTop, S (x n) := by
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  cases n with
  | zero => omega
  | succ n => exact g n (by omega)
lemma conflict {y : ℕ → P} (h : Path x) (j : Path y) (l : HasAGM x L) (m : HasAGM y L)
    (b : ∀ n, H (x n).2) (g : ∀ n, S (y (n+1))) (k : ℕ) (v : G (y k))
    (e : (x k).1 = (y k).1) (f : (x k).2 = -(y k).2) : False := by
  have u := b k
  rw [f] at u
  by_cases a : H (y k).1
  · have w (z : ℂ) (az : (z*(y k).1).re = 0) : ¬ 0 < (z*(y k).2).re := by
      intro bz
      have A := limitPos j m k (fun n _ => g n) z az.ge bz
      have B := limitPos h l k (onward h b k (e ▸ a)) (-z)
      simp only [e,f,neg_mul,neg_re,az,neg_zero,mul_neg,neg_neg] at B
      linarith [B le_rfl bz]
    let z := I*conj (y k).1
    have az : (z*(y k).1).re = 0 := by
      unfold z
      rw [mul_assoc,mul_comm (conj _),mul_conj,I_mul_re,ofReal_im,neg_zero]
    have W := w (-z) (by rw [neg_mul,neg_re,az,neg_zero])
    rw [neg_mul,neg_re] at W
    have Z := w z az
    have F : (conj (y k).1*(y k).2).im = 0 := by
      unfold z at W Z
      rw [mul_assoc,I_mul_re] at W Z
      linarith
    let c := (conj (y k).1*(y k).2).re
    have C : (c:ℂ) = conj (y k).1*(y k).2 := by apply Complex.ext <;> simp [c,F]
    have P : 0 < c := by
      have N : c ≠ 0 := by
        intro E
        rw [E,ofReal_zero] at C
        exact mul_ne_zero (by simpa using (j.reg k).1) (j.reg k).2.1 C.symm
      by_contra! T
      have U := (strict (a:=(y k).1) (b:= -(y k).2)).mpr (by
        rw [map_neg,mul_neg,neg_re]
        have T' := lt_of_le_of_ne T N
        unfold c at T'
        simp only [mul_re,conj_re,conj_im] at *
        nlinarith)
      simp only [S,sub_neg_eq_add,← sub_eq_add_neg] at U
      exact not_lt.mpr v U
    have A := (scale P).mpr a
    rw [C,show conj (y k).1*(y k).2*(y k).1 = ((y k).1*conj (y k).1)*(y k).2 by ring,
      mul_conj] at A
    exact opp ((scale (normSq_pos.mpr (j.reg k).1)).mp A) u
  obtain ⟨i,t⟩ := enter h b
  have A := limH h l i (onward h b i t) 1 (by simpa) (by simpa using b i)
  have B := limH j m k (fun n _ => g n) (-1) (by simpa using flip (j.reg k).1 a) (by simpa)
  simp only [one_mul,neg_mul] at A B
  exact opp A B

def rev (q : P) : P :=
  let d := principalSqrt (q.1^2-q.2^2)
  (q.1+d,q.1-d)
lemma back (r : R q) : Step (rev q) q ∧ R (rev q) := by
  let d := principalSqrt (q.1^2-q.2^2)
  have e : d^2 = q.1^2-q.2^2 := root _
  have f : d ≠ 0 := by
    intro m
    apply mul_ne_zero r.sum (sub_ne_zero.mpr r.2.2.1)
    rw [← sq_sub_sq,← e,m]; ring
  have t : Step (rev q) q := by
    change q.1 = (q.1+d+(q.1-d))/2 ∧ q.2^2 = (q.1+d)*(q.1-d)
    exact ⟨by ring,by linear_combination e⟩
  have n : (rev q).1*(rev q).2 ≠ 0 := t.2 ▸ pow_ne_zero 2 r.2.1
  refine ⟨t,left_ne_zero_of_mul n,right_ne_zero_of_mul n,?_,?_⟩
  · change q.1+d ≠ q.1-d
    intro a; apply f; linear_combination a/2
  intro a
  exact r.1 (by rw [t.1,a]; ring)
lemma optimal (h : Step p q) (s : S q) : agoStep p = q := by
  apply Prod.ext (h.1.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((os p).2.trans h.2.symm) with e|e
  · exact e
  have g := good p
  unfold G at g
  rw [e,(os p).1,← h.1,sub_neg_eq_add,← sub_eq_add_neg] at g
  exact False.elim (not_lt.mpr g s)
def base : P := (-I,-I)
lemma near : Tendsto rev (𝓝 base) (𝓝 base) := by
  have f : Tendsto (fun q : P => q.1^2-q.2^2) (𝓝 base) (𝓝 0) := by
    simpa [base] using! ((continuous_fst.pow 2).sub (continuous_snd.pow 2) :
      Continuous (fun q : P => q.1^2-q.2^2)).tendsto base
  have c : ContinuousAt principalSqrt 0 :=
    continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  have z : principalSqrt 0 = 0 := by
    by_contra v
    exact pow_ne_zero 2 v (root 0)
  have d := c.tendsto.comp f
  rw [z] at d
  have a := (continuous_fst : Continuous (fun p : P => p.1)).tendsto base
  simpa [base,rev,Function.comp_def] using! (a.add d).prodMk_nhds (a.sub d)
def Mix (p : P) := ¬ (H p.1 ↔ H p.2)
lemma mixed (h : Step p q) (r : R p) (s : S q) (m : Mix q) : Mix p := by
  intro e
  apply m
  by_cases a : H p.1
  · have u := both h r a (e.mp a)
    exact iff_of_true u.1 (u.2.mp s)
  have u := stay h r s (flip r.1 a) (flip r.2.1 (mt e.mpr a))
  exact iff_of_false (fun x => opp x u.1) (fun x => opp x u.2)
lemma chain (k : ℕ) : ∀ᶠ q in 𝓝 base, R q → S q → Mix q →
    ∃ p, R p ∧ S p ∧ agoStep^[k] p = q ∧ ∀ i < k, H (agoStep^[i] p).2 := by
  induction k with
  | zero => exact Eventually.of_forall fun q r s _ => ⟨q,r,s,rfl,by simp⟩
  | succ k ih =>
    have u : ∀ᶠ p in 𝓝 base, S p := by
      have w : S base := strict.mpr (by simp [I_mul_I])
      exact ((continuous_fst.sub continuous_snd).norm.tendsto base).eventually_lt
        ((continuous_fst.add continuous_snd).norm.tendsto base) w
    have v : Tendsto (fun q => (rev q).swap) (𝓝 base) (𝓝 base) :=
      continuous_swap.continuousAt.tendsto.comp near
    filter_upwards [near.eventually ih,v.eventually ih,near.eventually u] with q A B C r s m
    obtain ⟨h,t⟩ := back r
    have d := mixed h t s m
    have w : ∃ y, agoStep y = q ∧ H y.2 ∧ ∃ p, R p ∧ S p ∧ agoStep^[k] p = y ∧
        ∀ i < k, H (agoStep^[i] p).2 := by
      by_cases l : H (rev q).2
      · exact ⟨rev q,optimal h s,l,A t C d⟩
      have j : H (rev q).1 := by by_contra a; exact d (iff_of_false a l)
      refine ⟨(rev q).swap,optimal ⟨by rw [h.1,add_comm]; rfl,by rw [h.2,mul_comm]; rfl⟩ s,j,B ?_ ?_ ?_⟩
      · exact ⟨t.2.1,t.1,Ne.symm t.2.2.1,fun e => t.2.2.2 (by change (rev q).2 = -(rev q).1 at e; rw [e,neg_neg])⟩
      · change ‖(rev q).2-(rev q).1‖ < ‖(rev q).2+(rev q).1‖
        rw [norm_sub_rev,add_comm]; exact C
      · exact fun e => d e.symm
    obtain ⟨y,E,Y,p,Rp,Sp,F,U⟩ := w
    refine ⟨p,Rp,Sp,by rw [Function.iterate_succ_apply',F,E],fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|l
    · rwa [F]
    exact U i l

lemma witness (k : ℕ) : ∃ p, R p ∧ (∀ i < k, H (agoStep^[i+1] p).2) ∧
    ¬ H (agoStep^[k+1] p).2 ∧ 0 < (agoStep^[k+1] p).1.re ∧ (agoStep^[k+1] p).2.re = 0 := by
  let Q : ℝ → P := fun t => (↑t-I,-I)
  have f : Tendsto Q (𝓝[>] 0) (𝓝 base) := by
    have c : Continuous Q := by unfold Q; fun_prop
    simpa [Q,base] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,A,B⟩ := ((f.eventually (chain k)).and self_mem_nhdsWithin).exists
  change 0 < t at B
  have v : ¬ H (Q t).2 := by simp [Q,H,inPrincipalHalfPlane]
  have u : 0 < (Q t).1.re := by simpa [Q]
  have r : R (Q t) := by
    refine ⟨?_,by simp [Q],?_,?_⟩ <;> intro e <;> rw [e] at u <;> simp [Q] at u
  have s : S (Q t) := strict.mpr (by simp [Q,mul_re])
  obtain ⟨y,d,e,l,m⟩ := A r s (fun w => v (w.mp (Or.inl u)))
  obtain ⟨h,a⟩ := back d
  refine ⟨rev y,a,fun i hi => ?_,?_⟩
  · rw [Function.iterate_succ_apply,optimal h e]; exact m i hi
  rw [Function.iterate_succ_apply,optimal h e,l]
  exact ⟨v,u,by simp [Q]⟩

def tail (x : ℕ → P) (n : ℕ) := x (n+1)
lemma pathIt (f : P → P) (h : ∀ p, Step p (f p)) (r : R p) :
    Path (fun n => f^[n] p) := by
  have t n : Step (f^[n] p) (f^[n+1] p) := by rw [Function.iterate_succ_apply']; exact h _
  refine ⟨t,fun n => ?_⟩
  induction n with
  | zero => exact r
  | succ n ih => exact (t n).reg ih
lemma shift (h : Path x) : Path (tail x) := ⟨fun n => h.step _,fun n => h.reg _⟩
lemma unshift (l : HasAGM (tail x) L) : HasAGM x L :=
  ⟨(tendsto_add_atTop_iff_nat 1).mp l.1,(tendsto_add_atTop_iff_nat 1).mp l.2⟩
lemma optPath (r : R (a,b)) :
    Path (tail (agoSeq a b)) ∧ (∀ n, G (tail (agoSeq a b) n)) ∧
    ∀ n, S (tail (agoSeq a b) (n+1)) := by
  have j : Path (agoSeq a b) := pathIt agoStep os r
  have t n : agoSeq a b (n+1) = agoStep (agoSeq a b n) := Function.iterate_succ_apply' _ _ _
  have g n : G (tail (agoSeq a b) n) := by rw [tail,t]; exact good _
  exact ⟨shift j,g,fun n => by rw [tail,t]; exact nextS (j.reg _) (g n)⟩
lemma indices (h : Path (tail (agoSeq a b))) (g : ∀ n, S (tail (agoSeq a b) (n+1)))
    (u : H (agoSeq a b 1).2) (v : H (agoSeq a b (firstCrossing a b+1)).2) :
    ∀ n, H (tail (agoSeq a b) n).2 := by
  let T := {k : ℕ | 1 ≤ k ∧ ‖(agoSeq a b k).1‖ ≤ ‖(agoSeq a b k).2‖}
  by_cases e : T.Nonempty
  · have m : firstCrossing a b ∈ T := Nat.sInf_mem e
    obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero (show firstCrossing a b ≠ 0 from
      Nat.ne_of_gt m.1)
    rw [E] at v m
    apply test h g u j.succ v _ (Or.inr ⟨j,rfl,m.2⟩)
    intro n hn
    by_contra! l
    have d : firstCrossing a b ≤ n+1 := Nat.sInf_le (show n+1 ∈ T from ⟨by omega,l⟩)
    omega
  have l n : ‖(tail (agoSeq a b) n).2‖ < ‖(tail (agoSeq a b) n).1‖ := by
    by_contra! w
    exact e ⟨n+1,by omega,w⟩
  exact test h g u 0 u (fun n _ => l n) (Or.inl ⟨rfl,l⟩)
lemma agree {y : ℕ → P} {M : ℂ} (h : Path x) (j : Path y) (l : HasAGM (tail x) L)
    (m : HasAGM (tail y) M) (b : ∀ n, H (tail x n).2)
    (v : ∀ n, G (tail y n)) (g : ∀ n, S (tail y (n+1))) (e : x 0 = y 0) :
    L = M ↔ ∀ n, H (tail y n).2 := by
  have t (w : L = M ∨ ∀ n, H (tail y n).2) (n : ℕ) : x n = y n := by
    induction n with
    | zero => exact e
    | succ n ih =>
      have d := h.step n
      rw [ih] at d
      have a := d.1.trans (j.step n).1.symm
      refine Prod.ext a ?_
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (d.2.trans (j.step n).2.symm) with f|f
      · exact f
      exfalso
      rcases w with rfl|u
      · exact conflict (shift h) (shift j) l m b g n (v n) a f
      exact opp (u n) (by change H (-(y (n+1)).2); rw [← f]; exact b n)
  constructor
  · intro w n
    rw [tail,← t (Or.inl w)]
    exact b n
  intro w
  rw [funext (t (Or.inr w))] at l
  exact tendsto_nhds_unique l.1 m.1
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_386363.main := by
  constructor
  · intro a b A B C D
    have r : R (a,b) := ⟨A,B,C,D⟩
    have h : Path (agpSeq a b) := pathIt agpStep ps r
    have j : Path (agoSeq a b) := pathIt agoStep os r
    have u n : H (tail (agpSeq a b) n).2 := by
      rw [tail,agpSeq,Function.iterate_succ_apply']
      exact half (mul_ne_zero (h.reg n).1 (h.reg n).2.1)
    obtain ⟨k,w⟩ := enter (shift h) u
    obtain ⟨L,N,l⟩ := conv (shift h) (eventualS (onward (shift h) u k w))
    obtain ⟨p,v,g⟩ := optPath r
    obtain ⟨M,F,m⟩ := conv p (eventualS (k:=0) (fun n _ => g n))
    have z := agree h j l m u v g rfl
    refine ⟨L,M,N,F,unshift l,unshift m,?_,?_⟩
    · rw [z]
      exact ⟨fun t => ⟨t 0,t _⟩,fun t => indices p g t.1 t.2⟩
    rw [z]
    constructor
    · rintro t (_|n) hn
      · omega
      exact t n
    exact fun t n => t (n+1) (by omega)
  intro k
  obtain ⟨⟨a,b⟩,r,u,v,w,d⟩ := witness k
  obtain ⟨p,_,g⟩ := optPath r
  obtain ⟨M,F,m⟩ := conv p (eventualS (k:=0) (fun n _ => g n))
  refine ⟨a,b,r.1,r.2.1,r.2.2.1,r.2.2.2,?_,⟨M,unshift m,?_⟩,v⟩
  · rintro (_|n) hn l
    · omega
    exact u n (by omega)
  let x := tail (agoSeq a b)
  change 0 < (x k).1.re at w
  change (x k).2.re = 0 at d
  have y : 0 < (1*M).re := by
    apply limitPos p m (k+1) (fun n _ => g n) 1
    · rw [(p.step k).avg,one_mul,one_mul,d]; linarith
    obtain ⟨c,e,_,t⟩ := (p.step k).proj (p.reg k) 1
    apply pos_of_mul_pos_right _ (t.mp (g k)).le
    rw [e,one_mul,one_mul,d,mul_zero,add_zero]
    exact mul_pos (norm_pos_iff.mpr (p.reg k).2.1) w
  exact Or.inl (by simpa using y)

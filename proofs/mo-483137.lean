import OMAStatements.S_mo_483137
open OMA.S_mo_483137 Metric ComplexConjugate
open scoped ContDiff
noncomputable section
namespace OMA_Helpers
variable {n r : ℕ} (d : Fin r → ℤ) (z u v : Coord n r)
def B := ∑ i, conj (z.1 i) * u.1 i
def S := (B z z).re
lemma BS : B z z = (S z : ℂ) := by
  simp [S, B, Complex.mul_conj, mul_comm, Complex.re_sum, Complex.ofReal_sum]
lemma SS : S z = ∑ i, Complex.normSq (z.1 i) := by
  simp [S, B, Complex.mul_conj, mul_comm, Complex.re_sum]
lemma sp (h : z.1 ≠ 0) : 0 < S z := by
  rw [SS]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
def A := B z u / B z z
def R (i : Fin n) := u.1 i - A z u * z.1 i
def L (j : Fin r) := u.2 j + (d j : ℂ) * A z u * z.2 j
def H := (∑ i, conj (R z u i) * R z v i) / B z z
def G (t : ℝ) := (t : ℂ)^2 * H z u v + ∑ j, B z z ^ (d j).toNat *
  (conj (L d z u j) * L d z v j + (d j : ℂ) * conj (z.2 j) * z.2 j * H z u v)
lemma Aa (w : Coord n r) : A z (u+w) = A z u + A z w := by
  simp [A,B,mul_add,Finset.sum_add_distrib,add_div]
lemma Am (a : ℂ) : A z (a • u) = a * A z u := by
  simp [A,B,← mul_div_assoc,Finset.mul_sum,mul_left_comm]
lemma Ga (w : Coord n r) (t : ℝ) : G d z (u+w) v t = G d z u v t + G d z w v t := by
  simp only [G,H,L,R,Aa,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_sub,map_add,map_mul,
    add_mul,mul_add,Finset.sum_add_distrib,add_div,sub_mul,Finset.sum_sub_distrib,sub_div,mul_sub]
  ring
lemma Gm (a : ℂ) (t : ℝ) : G d z (a • u) v t = conj a * G d z u v t := by
  have hr (i) : R z (a • u) i = a * R z u i := by simp [R,Am,mul_sub,mul_assoc]
  have hl (j) : L d z (a • u) j = a * L d z u j := by simp [L,Am]; ring
  have hh : H z (a • u) v = conj a * H z u v := by
    simp [H,hr,map_mul,← mul_div_assoc,Finset.mul_sum,mul_assoc]
  simp only [G,hl,hh,map_mul,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intros; ring
lemma Gs (t : ℝ) : conj (G d z u v t) = G d z v u t := by
  have hh : conj (H z u v) = H z v u := by
    simp [H,BS,mul_comm]
  simp only [G,map_add,map_mul,map_pow,map_sum,hh,starRingEnd_self_apply,Complex.conj_ofReal,BS,map_intCast]
  congr 1
  apply Finset.sum_congr rfl; intros; ring
def g : Form (Coord n r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => (G d z x y 1).re
          map_add' := by
            intro a b
            rw [← Gs d z, Ga, map_add, Gs, Gs]
            rfl
          map_smul' := by
            intro a b
            rw [← Gs d z, ← Complex.coe_smul, Gm, map_mul, Gs]
            simp }
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext; intro y
        change (G d z (a+b) y 1).re = (G d z a y 1).re + (G d z b y 1).re
        rw [Ga]; rfl
      map_smul' := by
        intro a b
        apply ContinuousLinearMap.ext; intro y
        change (G d z (a • b) y 1).re = a * (G d z b y 1).re
        rw [← Complex.coe_smul, Gm]
        simp }
lemma geq : g d z u v = (G d z u v 1).re := rfl
lemma bn (hz : z.1 ≠ 0) : B z z ≠ 0 := by rw [BS]; exact_mod_cast (sp z hz).ne'
lemma cb : conj (B z u) = B u z := by simp [B,mul_comm]
lemma he (hz : z.1 ≠ 0) : H z u v = B u v / B z z - conj (A z u) * A z v := by
  have h := bn z hz
  have e : (∑ i, conj (R z u i) * R z v i) =
      B u v - A z v * B u z - conj (A z u) * B z v + conj (A z u) * A z v * B z z := by
    simp only [B,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [R,map_sub,map_mul]
    ring
  rw [H,e]
  simp only [A,map_div₀,cb]
  field_simp
  ring
def P := A z v + ∑ j, B z z ^ (d j).toNat * conj (z.2 j) * L d z v j
lemma cp (hz : z.1 ≠ 0) : ContDiffAt ℝ ∞ (fun x => P d x v) z := by
  have h := bn z hz
  simp only [P,L,A,B,div_eq_mul_inv,show (⇑(conj : ℂ →+* ℂ)) = ⇑Complex.conjCLE.toContinuousLinearMap from rfl] at *
  generalize Complex.conjCLE.toContinuousLinearMap = c at *
  have hB : ContDiffAt ℝ ∞ (fun y : Coord n r => ∑ i, c (y.1 i) * y.1 i) z := by
    apply ContDiffAt.sum
    intro i _
    fun_prop
  have hi := hB.inv h
  repeat' first | assumption | apply ContDiffAt.sum; intro i _ | apply ContDiffAt.add | apply ContDiffAt.pow | apply ContDiffAt.mul | apply c.contDiff.contDiffAt.comp | fun_prop
def path (t : ℝ) := z + t • u
lemma path0 : path z u 0 = z := by simp [path]
lemma db (w : Coord n r) : HasDerivAt (fun t => B (path z u t) (path v w t))
    (B u v + B z w) (0 : ℝ) := by
  simp only [B,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have f (a b : Coord n r) : HasDerivAt (fun t => (path a b t).1 i) (b.1 i) (0 : ℝ) := by
    simpa [path] using ((hasDerivAt_id' (0 : ℝ)).smul_const (b.1 i)).const_add (a.1 i)
  simpa only [path0, starRingEnd_apply, Function.comp_def] using! (f z u).star.mul (f v w)
lemma da (hz : z.1 ≠ 0) : HasDerivAt (fun t => A (path z u t) v)
    (H z u v - A z u * A z v) (0 : ℝ) := by
  have hb : HasDerivAt (fun t => B (path z u t) v) (B u v) (0 : ℝ) := by
    simpa [path,B] using db z u v 0
  have h := bn z hz
  have q := hb.div (db z u z u) (by simpa [path0] using h)
  simp only [path0] at q
  rw [he z u v hz]
  unfold A
  convert q using 1 <;> try rfl
  simp only [map_div₀,cb]
  field_simp
  ring

variable (hd : ∀ j, 0 < d j)
include hd in
lemma dpow (hz : z.1 ≠ 0) (j : Fin r) :
    HasDerivAt (fun t => B (path z u t) (path z u t) ^ (d j).toNat)
      (B z z ^ (d j).toNat * (d j : ℂ) * (conj (A z u) + A z u)) (0 : ℝ) := by
  have q := (db z u z u).pow (d j).toNat
  simp only [path0] at q
  convert q using 1 <;> try rfl
  have h := bn z hz
  have hn : ((d j).toNat : ℂ) = d j := by exact_mod_cast Int.toNat_of_nonneg (hd j).le
  have hp : (d j).toNat = (d j).toNat - 1 + 1 := by have := hd j; omega
  simp only [A,map_div₀,cb,hn]
  nth_rw 1 [hp]
  rw [pow_succ]
  field_simp

def D (j : Fin r) := B z z ^ (d j).toNat *
  (conj (L d z u j) * L d z v j + (d j : ℂ) * conj (z.2 j) * z.2 j * H z u v +
   (d j : ℂ) * conj (z.2 j) * (A z u * v.2 j + A z v * u.2 j +
    ((d j : ℂ)-1) * A z u * A z v * z.2 j))
include hd in
lemma dterm (hz : z.1 ≠ 0) (j : Fin r) :
    HasDerivAt (fun t => B (path z u t) (path z u t) ^ (d j).toNat *
      conj ((path z u t).2 j) * L d (path z u t) v j) (D d z u v j) (0 : ℝ) := by
  have f : HasDerivAt (fun t => (path z u t).2 j) (u.2 j) (0 : ℝ) := by
    simpa [path] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u.2 j)).const_add (z.2 j)
  have q := ((dpow d z u hd hz j).mul f.star).mul
    ((((da z u v hz).const_mul (d j : ℂ)).mul f).const_add (v.2 j))
  simp only [path0, Pi.mul_apply] at q
  convert q using 1 <;> try rfl
  simp only [D,L,map_add,map_mul,map_intCast,starRingEnd_apply]
  ring

def p := fun x : Coord n r => P d x v
include hd in
lemma dp (hz : z.1 ≠ 0) : fderiv ℝ (p d v) z u =
    H z u v - A z u * A z v + ∑ j, D d z u v j := by
  have q := (da z u v hz).add (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => dterm d z u v hd hz j))
  exact HasDerivAt.unique (((cp d z v hz).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt u) q

include hd in
lemma curl (hz : z.1 ≠ 0) : fderiv ℝ (p d v) z u - fderiv ℝ (p d u) z v =
    G d z u v 1 - G d z v u 1 := by
  rw [dp d z u v hd hz,dp d z v u hd hz]
  simp only [G,Complex.ofReal_one,one_pow,one_mul,add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro j _
  unfold D
  ring

lemma ev {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : E → F →L[ℝ] T} {x : E} (hf : DifferentiableAt ℝ f x) (y : F) (a : E) :
    fderiv ℝ (fun b => f b y) x a = fderiv ℝ f x a y := by
  exact ((ContinuousLinearMap.apply ℝ T y).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    |> fun h => DFunLike.congr_fun h a

lemma cG {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {Z U V : E → Coord n r} {T : E → ℝ}
    (hz : (Z x).1 ≠ 0) (hZ : ContDiffAt ℝ ∞ Z x) (hU : ContDiffAt ℝ ∞ U x)
    (hV : ContDiffAt ℝ ∞ V x) (hT : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun y => (G d (Z y) (U y) (V y) (T y)).re) x := by
  refine Complex.reCLM.contDiff.contDiffAt.comp (f := fun y => G d (Z y) (U y) (V y) (T y)) x ?_
  have h := bn (Z x) hz
  simp only [G,H,R,L,A,B,div_eq_mul_inv,show (⇑(conj : ℂ →+* ℂ)) = ⇑Complex.conjCLE.toContinuousLinearMap from rfl] at *
  generalize Complex.conjCLE.toContinuousLinearMap = c at *
  have hB : ContDiffAt ℝ ∞ (fun y => ∑ i, c ((Z y).1 i) * (Z y).1 i) x := by
    apply ContDiffAt.sum
    intro i _
    fun_prop
  have ht : ContDiffAt ℝ ∞ (fun y => (T y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hT
  have hi := hB.inv h
  repeat' first | assumption | apply ContDiffAt.sum; intro i _ | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.pow | apply ContDiffAt.mul | apply c.contDiff.contDiffAt.comp | fun_prop

lemma cg : ContDiffOn ℝ ∞ (g (n := n) d) {x | x.1 ≠ 0} := by
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro b x hx
  exact (cG d (Z := id) (U := fun _ => a) (V := fun _ => b) (T := fun _ => 1)
    hx contDiffAt_id contDiffAt_const contDiffAt_const contDiffAt_const).contDiffWithinAt

lemma opn : IsOpen {x : Coord n r | x.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const

include hd in
lemma symp (hz : z.1 ≠ 0) :
    g d z (Complex.I • u) v =
    (fderiv ℝ (p d v) z u - fderiv ℝ (p d u) z v).im / 2 := by
  rw [curl d z u v hd hz,← Gs d z u v,geq,Gm]
  simp

open Topology
include hd in
lemma dform (hz : z.1 ≠ 0) (w : Coord n r) :
    fderiv ℝ (g d) z u (Complex.I • v) w =
    (fderiv ℝ (fderiv ℝ (p d w)) z u v - fderiv ℝ (fderiv ℝ (p d v)) z u w).im / 2 := by
  have hg := ((cg d).contDiffAt (opn.mem_nhds hz)).differentiableAt (by simp)
  have heq : (fun x => g d x (Complex.I • v) w) =ᶠ[𝓝 z]
      fun x => (fderiv ℝ (p d w) x v - fderiv ℝ (p d v) x w).im / 2 :=
    Filter.eventually_of_mem (opn.mem_nhds hz) (fun x hx => symp d x v w hd hx)
  have h (a : Coord n r) : DifferentiableAt ℝ (fderiv ℝ (p d a)) z :=
    ((cp d z a hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [← ev hg, ← ev (hg.clm_apply (differentiableAt_const _)), heq.fderiv_eq]
  have ha := ((h w).clm_apply (differentiableAt_const v)).hasFDerivAt
  have hb := ((h v).clm_apply (differentiableAt_const w)).hasFDerivAt
  let l : ℂ →L[ℝ] ℝ := (2:ℝ)⁻¹ • Complex.imCLM
  have q := l.hasFDerivAt.comp z (ha.sub hb)
  simp only [div_eq_inv_mul]
  exact (DFunLike.congr_fun q.fderiv u).trans (by
    simp [l,ev (h w),ev (h v),mul_sub])

include hd in
lemma invg (_hz : z.1 ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    g d (scale d a z) (scale d a u) (scale d a v) = g d z u v := by
  have b (x : Coord n r) : B (scale d a z) (scale d a x) = conj a * a * B z x := by
    simp only [B,scale,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  have ca : conj a ≠ 0 := by simpa using ha
  have f (x : Coord n r) : A (scale d a z) (scale d a x) = A z x := by
    rw [A,b,b,mul_div_mul_left _ _ (mul_ne_zero ca ha),A]
  have e (x : Coord n r) (j) : L d (scale d a z) (scale d a x) j =
      (a ^ (d j).toNat)⁻¹ * L d z x j := by
    rw [L,f,L]
    simp only [scale,zpow_neg,← zpow_natCast,Int.toNat_of_nonneg (hd j).le]
    ring
  have h : H (scale d a z) (scale d a u) (scale d a v) = H z u v := by
    have rr (x : Coord n r) (i) : R (scale d a z) (scale d a x) i = a * R z x i := by
      rw [R,f,R]; simp [scale]; ring
    rw [H,b,H]
    nth_rw 2 [← mul_div_mul_left _ _ (mul_ne_zero ca ha)]
    simp only [rr,map_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intros; ring
  rw [geq,geq,G,G,h,b]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [e,e]
  have rj : (scale d a z).2 j = (a ^ (d j).toNat)⁻¹ * z.2 j := by
    simp [scale,zpow_neg,← zpow_natCast,Int.toNat_of_nonneg (hd j).le]
  simp only [rj,map_mul,map_inv₀,map_pow,mul_pow]
  field_simp

def hR := (∑ i, Complex.normSq (R z u i)) / S z
lemma hre : H z u u = ↑(hR z u) := by
  simp [H,BS,hR,Complex.mul_conj,mul_comm,Complex.ofReal_sum]
lemma gre (t : ℝ) : (G d z u u t).re = t^2 * hR z u +
    ∑ j, S z ^ (d j).toNat * (Complex.normSq (L d z u j) +
      (d j : ℝ) * Complex.normSq (z.2 j) * hR z u) := by
  have e (x : ℂ) : conj x * x = ↑(Complex.normSq x) := by rw [mul_comm,Complex.mul_conj]
  simp only [G,hre,BS,show ∀ a x : ℂ, a * conj x * x = a * ↑(Complex.normSq x) from fun a x => by rw [mul_assoc,e],e,← Complex.ofReal_intCast,
    ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_pow,← Complex.ofReal_sum,
    Complex.ofReal_re]
include hd in
lemma pos (hz : z.1 ≠ 0) (t : ℝ) (ht : t ≠ 0 ∨ z.2 ≠ 0) (hu : ¬ Vertical d z u) :
    0 < (G d z u u t).re := by
  rw [gre]
  have hs := sp z hz
  have hr : 0 ≤ hR z u := div_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hs.le
  have hn (j) : (0:ℝ) < d j := by exact_mod_cast hd j
  have hn' (j) := (hn j).le
  have hp (j) : 0 ≤ (d j : ℝ) * Complex.normSq (z.2 j) * hR z u :=
    mul_nonneg (mul_nonneg (hn' j) (Complex.normSq_nonneg _)) hr
  have hq (j) := mul_nonneg (pow_nonneg hs.le (d j).toNat)
    (add_nonneg (Complex.normSq_nonneg (L d z u j)) (hp j))
  by_contra! h
  have h1 := mul_nonneg (sq_nonneg t) hr
  have h2 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hq j)
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp
    (le_antisymm (by linarith) h2)
  have hj (j) := (mul_eq_zero.mp (he j (Finset.mem_univ _))).resolve_left
    (pow_ne_zero _ hs.ne')
  have hz' : hR z u = 0 := by
    rcases ht with ht|ht
    · exact (mul_eq_zero.mp (show t^2 * hR z u = 0 by linarith)).resolve_left (pow_ne_zero _ ht)
    obtain ⟨j,hj'⟩ := Function.ne_iff.mp ht
    have hh := Complex.normSq_pos.mpr hj'
    exact (mul_eq_zero.mp (show (d j : ℝ) * Complex.normSq (z.2 j) * hR z u = 0 by
      linarith [hj j,hp j,Complex.normSq_nonneg (L d z u j)])).resolve_left (mul_pos (hn j) hh).ne'
  apply hu
  refine ⟨A z u, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · have h0 := (div_eq_zero_iff.mp hz').resolve_right hs.ne'
    exact sub_eq_zero.mp (show R z u i = 0 from Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (R z u i))).mp h0 i
        (Finset.mem_univ _)))
  · have e := hj j
    rw [hz',mul_zero,add_zero,Complex.normSq_eq_zero] at e
    simp only [L] at e
    simp only [neg_mul]
    exact eq_neg_of_add_eq_zero_left e

include hd in
lemma kah : Kahler d (g (n := n) d) := by
  refine ⟨cg d, fun z hz => ⟨fun a ha u v => invg d z u v hd hz a ha, ?_, ?_,
    fun u hu => pos d z u hd hz 1 (Or.inl one_ne_zero) hu, ?_, ?_⟩⟩
  · intro u v
    rw [geq,geq,← Gs d z u v]; rfl
  · rintro _ ⟨a,rfl⟩ v
    have e : A z (a • z.1, fun j => -(d j : ℂ) * a * z.2 j) = a := by
      change A z (a • z) = a
      rw [Am,A,div_self (bn z hz),mul_one]
    simp only [geq,G,L,H,R,e,Pi.smul_apply,smul_eq_mul,sub_self]
    simp [neg_mul]
  · intro u v
    rw [geq,geq,Gm,← Gs d z (Complex.I • v) u,Gm,map_mul,Gs]
    simp [← mul_assoc]
  · intro u v w
    have h (a b c : Coord n r) := (show ContDiffAt ℝ ∞ (p d a) z from cp d z a hz).isSymmSndFDerivAt
      (by simp; change ((2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞); exact WithTop.coe_le_coe.mpr le_top) |>.eq b c
    rw [dform d z u v hd hz,dform d z v w hd hz,dform d z w u hd hz,
      h w u v,h v u w,h u v w]
    simp only [Complex.sub_im]
    ring

lemma slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F → ℝ) (x : E × F)
    (h : ContDiffAt ℝ ∞ (fun y : E × F => f y.1 y.2) x) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun y : E × F => iteratedFDeriv ℝ k (f y.1) y.2) x := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ F ℝ).symm.contDiff.contDiffAt.comp x h
  | succ k ih =>
    have hh := ContDiffAt.fderiv (f := fun y : E × F => iteratedFDeriv ℝ k (f y.1))
      (g := Prod.snd) (x₀ := x) (m := ∞) (n := ∞)
      (ih.comp (x,x.2) (show ContDiffAt ℝ ∞ (fun p : (E × F) × F => (p.1.1,p.2)) (x,x.2)
        by fun_prop)) contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => F) ℝ).symm.contDiff.contDiffAt.comp x hh

abbrev Par (n r : ℕ) := (ℝ × Coord (n+1) r) × Coord n r
abbrev Dom (n r : ℕ) := Par n r × Coord n r
variable (i : Fin (n+1))
def W : Coord n r →L[ℝ] Coord (n+1) r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (i.insertNth 0 v.1,v.2)
      map_add' := by
        intro a b
        refine Prod.ext (funext fun j => ?_) rfl
        cases j using Fin.succAboveCases i <;> simp
      map_smul' := by
        intro a b
        refine Prod.ext (funext fun j => ?_) rfl
        cases j using Fin.succAboveCases i <;> simp }
@[simp] lemma wi (v : Coord n r) : (W i v).1 i = 0 := by change i.insertNth (α := fun _ => ℂ) 0 v.1 i = 0; simp
@[simp] lemma wj (v : Coord n r) (j) : (W i v).1 (i.succAbove j) = v.1 j :=
  by change i.insertNth (α := fun _ => ℂ) 0 v.1 (i.succAbove j) = _; simp
@[simp] lemma ws (v : Coord n r) : (W i v).2 = v.2 := rfl
def K : Set (Dom n r) :=
  ((closedBall (0 : ℝ × Coord (n+1) r) 1 ∩
    {p | p.2.1 i = 1 ∧ max p.1 ‖p.2.2‖ = 1}) ×ˢ sphere 0 1) ×ˢ closedBall 0 1
lemma kc : IsCompact (K (r := r) i) := by
  apply IsCompact.prod _ (isCompact_closedBall _ _)
  apply IsCompact.prod _ (isCompact_sphere _ _)
  apply IsCompact.inter_right (isCompact_closedBall _ _)
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
def Z (p : Dom n r) := p.1.1.2 + p.1.1.1 • W i p.2
def Q (p : Par n r) (x : Coord n r) :=
  (G d (Z i (p,x)) (W i p.2) (W i p.2) p.1.1).re
lemma zi {p : Dom n r} (h : p ∈ K i) : (Z i p).1 i = 1 := by
  simp [Z,h.1.1.2.1]
lemma zn {p : Dom n r} (h : p ∈ K i) : (Z i p).1 ≠ 0 := by
  intro e
  have := zi i h
  simp [e] at this
lemma qcd {p : Dom n r} (h : p ∈ K i) :
    ContDiffAt ℝ ∞ (fun y : Dom n r => Q d i y.1 y.2) p := by
  exact cG d (Z := Z i) (U := fun y : Dom n r => W i y.1.2)
    (V := fun y : Dom n r => W i y.1.2) (T := fun y : Dom n r => y.1.1.1)
    (zn i h) (by unfold Z; fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
include hd in
lemma qp {p : Dom n r} (h : p ∈ K i) : 0 < Q d i p.1 p.2 := by
  apply pos d (Z i p) (W i p.1.2) hd (zn i h)
  · by_cases ht : p.1.1.1 = 0
    · right
      intro e
      have hh := h.1.1.2.2
      simp [Z,ht] at e
      simp [ht,e] at hh
    exact Or.inl ht
  · rintro ⟨a,ha⟩
    have e := congrArg (fun x : Coord (n+1) r => x.1 i) ha
    simp [zi i h] at e
    have hv : p.1.2 = 0 := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · rw [← wj i p.1.2 j,ha,← e]; simp
      · rw [← ws i p.1.2,ha,← e]; simp
    have hv' := h.1.2
    simp [hv] at hv'

lemma uniform {ι E : Type} [Finite ι] [TopologicalSpace E]
    (s : ι → Set E) (hs : ∀ i, IsCompact (s i))
    (f : ι → E → ℝ) (hf : ∀ i, ContinuousOn (f i) (s i)) :
    IsCompact (⋃ i, f i '' s i) := isCompact_iUnion fun i => (hs i).image_of_continuousOn (hf i)

include hd in
lemma bounds (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ → ℝ, ∀ i : Fin (n+1), ∀ p : Dom n r, p ∈ K i →
    c ≤ Q d i p.1 p.2 ∧ ∀ k, ‖iteratedFDeriv ℝ k (Q d i p.1) p.2‖ ≤ C k := by
  let f := fun (i : Fin (n+1)) (p : Dom n r) => Q d i p.1 p.2
  have hc := uniform K kc f (fun i p hp => (qcd d i hp).continuousAt.continuousWithinAt)
  have he : ∃ c : ℝ, 0 < c ∧ ∀ i p, p ∈ K i → c ≤ f i p := by
    by_cases h : (⋃ i, f i '' K i).Nonempty
    · obtain ⟨a,ha,hm⟩ := hc.exists_isMinOn h continuousOn_id
      refine ⟨a,?_,fun i p hp => hm (Set.mem_iUnion.mpr ⟨i,p,hp,rfl⟩)⟩
      obtain ⟨i,p,hp,rfl⟩ := Set.mem_iUnion.mp ha
      exact qp d hd i hp
    · exact ⟨1,one_pos,fun i p hp => (h ⟨_,Set.mem_iUnion.mpr ⟨i,p,hp,rfl⟩⟩).elim⟩
  obtain ⟨c,hc',hl⟩ := he
  let b := fun k (i : Fin (n+1)) (p : Dom n r) => ‖iteratedFDeriv ℝ k (Q d i p.1) p.2‖
  have hu (k : ℕ) := (uniform K kc (b k) (fun i p hp =>
    (slice (Q d i) p (qcd d i hp) k).continuousAt.norm.continuousWithinAt)).bddAbove
  choose C hC using hu
  exact ⟨c,hc',C,fun i p hp => ⟨hl i p hp,fun k => hC k (Set.mem_iUnion.mpr ⟨i,p,hp,rfl⟩)⟩⟩

def T (t : ℝ) : Coord n r →L[ℝ] Coord n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (t • x.1, x.2)
      map_add' := by intros; simp [smul_add]
      map_smul' := by intro a b; simp [smul_comm t a] }
def M (a : ℂ) : Coord n r →L[ℝ] Coord n r :=
  LinearMap.toContinuousLinearMap
    { toFun := scale d a
      map_add' := by intros; simp [scale,smul_add,mul_add]; rfl
      map_smul' := by
        intro c b
        refine Prod.ext (smul_comm _ _ _) (funext fun j => ?_)
        simp [scale,Complex.real_smul,mul_left_comm] }
lemma mix (t : ℝ) :
    (G d (z.1,t • z.2) u u t).re = g d z (T t u) (T t u) := by
  let y : Coord n r := (z.1,t • z.2)
  have e : A z (T t u) = (t : ℂ) * A y u := by
    change A z ((t : ℝ) • u) = (t : ℂ) * A z u
    rw [← Complex.coe_smul,Am]
  have er (j) : R z (T t u) j = (t : ℂ) * R y u j := by
    rw [R,e,R]
    change t • u.1 j - _ = _
    simp [y, Complex.real_smul,mul_sub,mul_assoc]
  have el (j) : L d z (T t u) j = L d y u j := by
    rw [L,e,L]
    change u.2 j + _ = _
    simp only [y,Pi.smul_apply,Complex.real_smul]
    ring
  have eh : H z (T t u) (T t u) = (t : ℂ)^2 * H y u u := by
    rw [H,H,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [er,map_mul,Complex.conj_ofReal]; ring
  change (G d y u u t).re = _
  rw [geq,G,G,eh,Complex.ofReal_one,one_pow,one_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [el,show B y y = B z z from rfl]
  simp only [y,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

def F (a : ℂ) (b : Coord (n+1) r) (t : ℝ) (x : Coord n r) :=
  M d a (b + T t (W i x))
lemma df (a : ℂ) (b : Coord (n+1) r) (t : ℝ) (x v : Coord n r) :
    fderiv ℝ (F d i a b t) x v = scale d a (T t (W i v)) := by
  have h := (M (n := n+1) d a).hasFDerivAt.comp x
    (((T t).comp (W (r := r) i)).hasFDerivAt.const_add b)
  exact DFunLike.congr_fun h.fderiv v

variable (a : ℂ) (b : Coord (n+1) r) (t : ℝ)
lemma piv (hb : b.1 i = 1) (x : Coord n r) : (b + T t (W i x)).1 i = 1 := by
  change b.1 i + t • (W i x).1 i = 1
  simp [hb]
lemma pivF (hb : b.1 i = 1) (x : Coord n r) : (F d i a b t x).1 i = a := by
  change a * (b + T t (W i x)).1 i = a
  rw [piv i b t hb,mul_one]
lemma inj (ha : a ≠ 0) (hb : b.1 i = 1) (ht : t ≠ 0)
    (x y : Coord n r) (c : ℂ) (h : F d i a b t x = scale d c (F d i a b t y)) : x = y := by
  have hc := congrArg (fun z : Coord (n+1) r => z.1 i) h
  change (F d i a b t x).1 i = c * (F d i a b t y).1 i at hc
  rw [pivF d i a b t hb,pivF d i a b t hb] at hc
  have hc' : c = 1 := mul_right_cancel₀ ha (by rw [← hc,one_mul])
  have e : F d i a b t x = F d i a b t y := by simpa [hc', scale] using h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have f := congrArg (fun z : Coord (n+1) r => z.1 (i.succAbove j)) e
    change a * (b.1 _ + t • (W i x).1 (i.succAbove j)) =
      a * (b.1 _ + t • (W i y).1 (i.succAbove j)) at f
    rw [wj,wj] at f
    exact smul_right_injective _ ht (add_left_cancel (mul_left_cancel₀ ha f))
  · have f := congrArg (fun z : Coord (n+1) r => z.2 j) e
    change a ^ (-d j) * (b.2 j + x.2 j) = a ^ (-d j) * (b.2 j + y.2 j) at f
    exact add_left_cancel (mul_left_cancel₀ (zpow_ne_zero _ ha) f)
include hd in
lemma qeq (ha : a ≠ 0) (hb : b.1 i = 1) (v x : Coord n r) :
    g d (F d i a b t x) (fderiv ℝ (F d i a b t) x v) (fderiv ℝ (F d i a b t) x v) =
    Q d i ((t,b.1,t • b.2),v) x := by
  have hn : (b + T t (W i x)).1 ≠ 0 := by
    intro e
    have := piv i b t hb x
    simp [e] at this
  rw [df]
  change g d (scale d a (b + T t (W i x))) _ _ = _
  rw [invg d _ _ _ hd hn a ha, ← mix]
  have ez : Z i (((t,b.1,t • b.2),v),x) =
      ((b + T t (W i x)).1,t • (b + T t (W i x)).2) := by
    refine Prod.ext rfl ?_
    change t • b.2 + t • (W i x).2 = t • (b.2 + (W i x).2)
    rw [smul_add]
  rw [Q,ez]

lemma normCenter (z : Coord (n+1) r) (hz : z.1 ≠ 0) :
    ∃ (i : Fin (n+1)) (a : ℂ) (b : Coord (n+1) r) (t : ℝ),
    a ≠ 0 ∧ b.1 i = 1 ∧ t ≠ 0 ∧ scale d a b = z ∧
    ‖(t,b.1,t • b.2)‖ ≤ 1 ∧ max t ‖t • b.2‖ = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z.1 j‖) Finset.univ_nonempty
  let a := z.1 i
  have ha : a ≠ 0 := by
    intro e
    apply hz
    ext1 j
    have hh := hi j (Finset.mem_univ _)
    change ‖z.1 j‖ ≤ ‖a‖ at hh
    simpa [e] using hh
  let b := scale d a⁻¹ z
  have hb : ‖b.1‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    change ‖a⁻¹ * z.1 j‖ ≤ 1
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ha),mul_one]
    exact hi j (Finset.mem_univ _)
  let m := max 1 ‖b.2‖
  have hm : 1 ≤ m := le_max_left _ _
  have hp : 0 < m := lt_of_lt_of_le one_pos hm
  let t := m⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have he : max t ‖t • b.2‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    calc
      _ = t * max 1 ‖b.2‖ := by rw [mul_max_of_nonneg _ _ ht.le,mul_one]
      _ = 1 := inv_mul_cancel₀ hp.ne'
  refine ⟨i,a,b,t,ha,inv_mul_cancel₀ ha,ht.ne',?_,?_,he⟩
  · refine Prod.ext ?_ (funext fun j => ?_)
    · change a • a⁻¹ • z.1 = z.1
      rw [smul_smul,mul_inv_cancel₀ ha,one_smul]
    · change a ^ (-d j) * ((a⁻¹) ^ (-d j) * z.2 j) = _
      rw [inv_zpow,← mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ ha),one_mul]
  · rw [Prod.norm_def,Prod.norm_def,Real.norm_of_nonneg ht.le]
    exact max_le ((le_max_left _ _).trans he.le) (max_le hb ((le_max_right _ _).trans he.le))

lemma rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → E → ℝ) (x : E) (c : ℝ) (C : ℕ → ℝ)
    (h : ∀ v, ‖v‖ = 1 → ContDiffAt ℝ ∞ (q v) x ∧ c ≤ q v x ∧
      ∀ k, ‖iteratedFDeriv ℝ k (q v) x‖ ≤ C k)
    (hs : ∀ (t : ℝ) v y, q (t • v) y = t ^ 2 * q v y) (v : E) :
    c * ‖v‖ ^ 2 ≤ q v x ∧ ∀ k, ‖iteratedFDeriv ℝ k (q v) x‖ ≤ C k * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · have hh : q 0 = fun _ => 0 := by
      funext y
      simpa using hs 0 0 y
    subst v
    simp [hh]
  let w := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  obtain ⟨hd,hl,hu⟩ := h w hw
  have he : q v = ‖v‖ ^ 2 • q w := by
    funext y
    have e := hs ‖v‖ w y
    rw [show ‖v‖ • w = v from smul_inv_smul₀ hn.ne' v] at e
    exact e
  rw [he]
  constructor
  · rw [Pi.smul_apply,smul_eq_mul,mul_comm c]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  · intro k
    rw [iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k (q w) x from hd.of_le (by change ((k : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞); exact WithTop.coe_le_coe.mpr le_top)),norm_smul,
      Real.norm_of_nonneg (sq_nonneg _),mul_comm (C k)]
    exact mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)

include hd in
lemma bg : BoundedGeometry d (g (n := n+1) d) := by
  obtain ⟨c,hc,C,hC⟩ := bounds d hd n
  refine ⟨c,hc,C,fun z hz => ?_⟩
  obtain ⟨i,a,b,t,ha,hb,ht,he,hn,hm⟩ := normCenter d z hz
  refine ⟨F d i a b t,?_,?_,?_,?_,?_⟩
  · simp only [F,map_zero,add_zero]
    exact he
  · unfold F
    fun_prop
  · intro x _ e
    have := pivF d i a b t hb x
    rw [e,Pi.zero_apply] at this
    exact ha this.symm
  · intro x _ y _ s _ e
    exact inj d i a b t ha hb ht x y s e
  intro v q x hx
  let f := F d i a b t
  let q' := fun (w y : Coord n r) => g d (f y) (fderiv ℝ f y w) (fderiv ℝ f y w)
  apply rescale q' x c C _ _ v
  · intro w hw
    let p : Par n r := ((t,b.1,t • b.2),w)
    have h : (p,x) ∈ K i :=
      ⟨⟨⟨mem_closedBall_zero_iff.mpr hn,hb,hm⟩,mem_sphere_zero_iff_norm.mpr hw⟩,
        ball_subset_closedBall hx⟩
    have eq : q' w = Q d i p := funext (qeq d hd i a b t ha hb w)
    rw [eq]
    refine ⟨?_,hC i (p,x) h⟩
    exact (qcd d i h).comp x (show ContDiffAt ℝ ∞ (fun y => (p,y)) x by fun_prop)
  · intro s w y
    simp only [q',map_smul,smul_apply,smul_eq_mul]
    ring

end OMA_Helpers
end

theorem OMA.solution : type_of% @OMA.S_mo_483137.main := by
  intro n r d hd _
  exact ⟨OMA_Helpers.g d, OMA_Helpers.kah d hd, OMA_Helpers.bg d hd⟩

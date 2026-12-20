import OMAReductions.R_arxiv_2609_06553_R1_H1_R1

-- The (1+3) corner, Proposition 3.2 of https://hexagonmath.org/pdf/2612.01468v1
-- We use the positive kernel vector to estimate a fixed pair of rows.
open Matrix OMA.S_arxiv_2609_06553
noncomputable section

private def f (x : ℝ) := (3*x-x^3)/2
private def form (a b c d e g h i : ℝ) :=
  4*(a*e+b*g+c*h+d*i)-(a+b+c+d)*(e+g+h+i)

private lemma small {a : ℝ} (l : 1 < a) (u : a ≤ 65/64) :
    0.999 ≤ f a ∧ 0 ≤ 1 - f a ∧ 1 - f a ≤ 0.025*(a-1) := by
  have H : 1 - f a = (a-1)^2*(a+2)/2 := by unfold f; ring
  have E : (a-1)*(a+2) ≤ 0.05 := by
    linarith only [mul_le_mul (show a-1 ≤ 1/64 by linarith) (show a+2 ≤ 3.1 by linarith)
      (by linarith) (by norm_num)]
  have P := mul_le_mul_of_nonneg_right E (sub_nonneg.mpr l.le)
  have Q := mul_nonneg (sq_nonneg (a-1)) (show 0 ≤ a+2 by linarith)
  exact ⟨by linarith only [P,H,u], by linarith only [H,Q], by linarith only [P,H]⟩

private lemma big {x : ℝ} (l : 127/64 ≤ x) (u : x < 2) :
    4*(2-x) ≤ f x + 1 := by
  unfold f
  have h : 8 ≤ (x+1)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr u.le)]

private lemma slope {b c : ℝ} (lb : 1 < b) (lc : 1 < c)
    (ub : b ≤ 65/64) (uc : c ≤ 65/64) :
    |f c - f b| ≤ 0.05 * |b-c| := by
  have h : f c - f b = (b^2+b*c+c^2-3)/2*(b-c) := by unfold f; ring
  rw [h, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith only [mul_le_mul ub uc (by linarith) (by norm_num),
      mul_le_mul ub ub (by linarith) (by norm_num), mul_le_mul uc uc (by linarith) (by norm_num)]

private lemma steep {x y : ℝ} (lx : 127/64 ≤ x) (ly : 127/64 ≤ y) :
    4 * |x-y| ≤ |f x - f y| := by
  have h : f x - f y = -((x^2+x*y+y^2-3)/2)*(x-y) := by unfold f; ring
  rw [h, abs_mul, abs_neg]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  nlinarith

private lemma rowBound {x s t : ℝ} (_ht : 0 < t) (hs : 0 < s) (h : s ≤ t)
    (hx : 4*(2-x) ≤ f x+1) (ux : x < 2) (e : 0.999*t ≤ -(f x)*s) :
    0.999*t ≤ s ∧ 1.999 ≤ x := by
  have H := mul_le_mul_of_nonneg_right hx hs.le
  constructor
  · linarith only [H,e,mul_nonneg (sub_nonneg.mpr ux.le) hs.le]
  · apply le_of_mul_le_mul_right _ hs
    linarith only [H,e,h,hs]

private lemma compareRows {x y a b c s t u v w : ℝ}
    (ht : 0 < t) (hs : 0.999*t ≤ s) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : t = u+v+w) (lp : 1 < a) (ha : 0 ≤ 1 - f a) (ua : 1 - f a ≤ 0.025*(a-1))
    (hbc : |f c - f b| ≤ 0.05 * |b-c|) (hxy : 4 * |x-y| ≤ |f x - f y|)
    (h : (f x-f y)*s = (1-f a)*(v-u) + (f c-f b)*w) :
    |x-y| ≤ 0.02*((a-1)+|b-c|) := by
  have hs' : 0 < s := by linarith
  have F : 4*|x-y| *s ≤ 0.025*(a-1)*t + 0.05*|b-c| *t := by
    calc
      _ ≤ |f x - f y| *s := mul_le_mul_of_nonneg_right hxy hs'.le
      _ = |(f x-f y)*s| := by rw [abs_mul, abs_of_pos hs']
      _ ≤ _ := by
        rw [h]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos hw]
        exact add_le_add (mul_le_mul ua (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_nonneg _) (ha.trans ua)) (mul_le_mul hbc (by linarith) hw.le (by positivity))
  apply le_of_mul_le_mul_right _ ht
  linarith only [F,mul_le_mul_of_nonneg_left hs (abs_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr lp.le) ht.le, mul_nonneg (abs_nonneg (b-c)) ht.le]

private lemma scaleBound {s t D U P R : ℝ}
    (ht : 0 < t) (hs : 0.999*t ≤ s) (hs' : s ≤ t) (hD : 0 < D) (hU : 0 < U)
    (p : s + 1.999*t ≤ P) (p' : P ≤ s+2*t)
    (r : 1.999*s+t ≤ R) (r' : R ≤ 2*s+65/64*t) (e : U*R = D*P) :
    0.993*D ≤ U ∧ U ≤ 1.002*D := by
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith only [e,mul_le_mul_of_nonneg_left (show 2.998*t ≤ P by linarith) hD.le,
      mul_le_mul_of_nonneg_left (show R ≤ 3.016*t by linarith) hU.le,mul_pos ht hD]
  · apply le_of_mul_le_mul_right _ ht
    linarith only [e,mul_le_mul_of_nonneg_left (show P ≤ 3*t by linarith) hD.le,
      mul_le_mul_of_nonneg_left (show 2.997*t ≤ R by linarith) hU.le,mul_pos ht hU]

private lemma coef {A B C E D U : ℝ} (h : 0 < D)
    (a : 3.998*D ≤ A ∧ A ≤ 4*D) (b : 1.986*D ≤ B ∧ B ≤ 2.037*D)
    (c : 1.986*D ≤ C ∧ C ≤ 2.037*D) (e : 1.986*D ≤ E ∧ E ≤ 2.037*D)
    (u : 0.993*D ≤ U ∧ U ≤ 1.002*D) :
    1.83*D^2 ≤ (A+C+E-3*B)*U ∧ (A+C+E-3*B)*U ≤ 2.13*D^2 := by
  constructor
  · have l : 1.859*D ≤ A+C+E-3*B := by linarith
    linarith only [mul_le_mul l u.1 (by positivity) (by linarith),sq_nonneg D]
  · have r : A+C+E-3*B ≤ 2.116*D := by linarith
    linarith only [mul_le_mul r u.2 (by linarith) (by positivity),sq_nonneg D]

private lemma opp {X Y Z D r p q : ℝ} (hd : 0 < D) (hp : 0 < p)
    (hx : |X| ≤ 6.1*D^2) (hy : |Y| ≤ 0.3*D^2) (hz : 1.83*D^2 ≤ Z)
    (hr : |r| ≤ 0.02*(p+|q|)) (he : Z*q = X*r+Y*p) : |q| ≤ 0.25*p := by
  have H : 1.83*D^2 * |q| ≤ 6.1*D^2*(0.02*(p+|q|)) + 0.3*D^2*p := by
    calc
      _ ≤ Z * |q| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ = |Z*q| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ Z by linarith [sq_nonneg D])]
      _ ≤ _ := by
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_pos hp]
        exact add_le_add (mul_le_mul hx hr (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hy hp.le)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith only [H,mul_pos hp (sq_pos_of_pos hd)]

private lemma narrow {b c U D : ℝ} (hd : 0 < D)
    (l : 2 ≤ b+c) (r : b+c ≤ 130/64) (u : 0.993*D ≤ U ∧ U ≤ 1.002*D) :
    1.986*D ≤ (b+c)*U ∧ (b+c)*U ≤ 2.037*D := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ U by linarith),u.1]
  · linarith only [mul_le_mul_of_nonneg_right r (show 0 ≤ U by linarith),u.2,hd]

set_option maxHeartbeats 1600000 in
private lemma diagonals {D U V W x y a b c : ℝ} (hd : 0 < D)
    (hu : 0.993*D ≤ U ∧ U ≤ 1.002*D)
    (hv : 0.993*D ≤ V ∧ V ≤ 1.002*D)
    (hw : 0.993*D ≤ W ∧ W ≤ 1.002*D)
    (lx : 1.999 ≤ x) (ly : 1.999 ≤ y) (ux : x < 2) (uy : y < 2)
    (la : 1 < a) (lb : 1 < b) (lc : 1 < c)
    (ua : a ≤ 65/64) (ub : b ≤ 65/64) (uc : c ≤ 65/64)
    (hr : |x-y| ≤ 0.02*((a-1)+|b-c|))
    (h1 : form (x*D) U (a*V) (b*W) (x*D) U (a*V) (b*W) = 1)
    (h2 : form (y*D) (a*U) V (c*W) (y*D) (a*U) V (c*W) = 1) :
    |b-c| ≤ 0.25*(a-1) := by
  let A := (x+y)*D
  let B := (1+a)*U
  let C := (1+a)*V
  let E := (b+c)*W
  have ha : 3.998*D ≤ A ∧ A ≤ 4*D :=
    ⟨mul_le_mul_of_nonneg_right (by linarith) hd.le,
      mul_le_mul_of_nonneg_right (by linarith) hd.le⟩
  have hb : 1.986*D ≤ B ∧ B ≤ 2.037*D :=
    narrow (b:=1) (c:=a) hd (by linarith) (by linarith) hu
  have hc : 1.986*D ≤ C ∧ C ≤ 2.037*D :=
    narrow (b:=1) (c:=a) hd (by linarith) (by linarith) hv
  have he : 1.986*D ≤ E ∧ E ≤ 2.037*D :=
    narrow (b:=b) (c:=c) hd (by linarith) (by linarith) hw
  have HX : |(3*A-B-C-E)*D| ≤ 6.1*D^2 := by
    rw [abs_mul, abs_of_pos hd, sq, ← mul_assoc (6.1 : ℝ) D D]
    apply mul_le_mul_of_nonneg_right _ hd.le
    rw [abs_le]
    constructor <;> linarith
  have HY : |(A+C+E-3*B)*U - (A+B+E-3*C)*V| ≤ 0.3*D^2 := by
    have hu' := coef hd ha hb hc he hu
    have hv' := coef hd ha hc hb he hv
    rw [abs_le]
    constructor <;> linarith only [hu'.1,hu'.2,hv'.1,hv'.2]
  apply opp hd (sub_pos.mpr la) HX HY (coef hd ha he hb hc hw).1 hr
  unfold A B C E
  unfold form at h1 h2
  linarith only [h1,h2]

private lemma lowerGap {D U x : ℝ} (hd : 0 < D) (hx : 1.999 ≤ x)
    (hu : 0.993*D ≤ U) : (0.98*D)^2 ≤ (x*U-D)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  linarith only [mul_le_mul hx hu (by positivity) (by linarith),hd]

private lemma upperSide {D U V W x y z : ℝ} (hd : 0 < D)
    (hx : 1.999 ≤ x) (hy : 1.999 ≤ y) (hz : 1.999 ≤ z)
    (hu : 0.993*D ≤ U) (hv : 0.993*D ≤ V) (hw : 0.993*D ≤ W)
    (h : form D (x*U) (y*V) (z*W) D (x*U) (y*V) (z*W) = 1) : D ≤ 0.595 := by
  unfold form at h
  have H : 3*(0.98*D)^2 ≤ 1 := by
    linarith only [h,lowerGap hd hx hu,lowerGap hd hy hv,lowerGap hd hz hw,
      sq_nonneg (x*U-y*V),sq_nonneg (x*U-z*W),sq_nonneg (y*V-z*W)]
  nlinarith only [H]

private lemma sqBound {p r U k : ℝ} (hu : 0 < U) (u : U ≤ 0.6)
    (hr : |r| ≤ k*p) : (r*U)^2 ≤ (k*p*0.6)^2 := by
  rw [← sq_abs (r*U), abs_mul, abs_of_pos hu]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul hr u hu.le ((abs_nonneg _).trans hr)) 2

set_option maxHeartbeats 1200000 in
private lemma edge {D U V W x y a b c : ℝ}
    (hD : 0 < D) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (d : D ≤ 0.595) (u : U ≤ 1.002*D) (v : V ≤ 1.002*D) (w : W ≤ 1.002*D)
    (ha : 1 < a) (hr : |x-y| ≤ 0.025*(a-1)) (hq : |b-c| ≤ 0.25*(a-1))
    (h1 : form (x*D) U (a*V) (b*W) (x*D) U (a*V) (b*W) = 1)
    (h2 : form (y*D) (a*U) V (c*W) (y*D) (a*U) V (c*W) = 1)
    (h12 : form (x*D) U (a*V) (b*W) (y*D) (a*U) V (c*W) = f a) : False := by
  have H : (a-1)^2*(a+2) ≤ 4*(((x-y)*D)^2+((a-1)*U)^2+((a-1)*V)^2+((b-c)*W)^2) := by
    unfold form at h1 h2 h12
    unfold f at h12
    linarith only [h1,h2,h12,sq_nonneg ((x-y)*D-(a-1)*U+(a-1)*V+(b-c)*W)]
  have hp : |a-1| ≤ 1*(a-1) := by rw [one_mul, abs_of_pos (sub_pos.mpr ha)]
  have M : (a-1)^2*(a+2) ≤ (a-1)^2*2.98 := by
    linarith only [H,sqBound hD (by linarith) hr,sqBound hU (by linarith) hp,
      sqBound hV (by linarith) hp,sqBound hW (by linarith) hq,sq_nonneg (a-1)]
  linarith only [le_of_mul_le_mul_left M (sq_pos_of_pos (sub_pos.mpr ha)),ha]

private lemma gram (K : FaceMatrix) (hs : Kᵀ = K) (d : Fin 4 → ℝ)
    (hreg : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K)
    (i j : Fin 4) :
    form (K i 0*d 0) (K i 1*d 1) (K i 2*d 2) (K i 3*d 3)
      (K j 0*d 0) (K j 1*d 1) (K j 2*d 2) (K j 3*d 3) = f (K i j) := by
  have hh : ∀ a b, K a b = K b a := fun a b => congrFun (congrFun hs b) a
  change _ = normalGram K i j
  rw [hreg]
  simp [form, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply, vecMulVec_apply]
  rw [hh 0 j,hh 1 j,hh 2 j,hh 3 j]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88fe09b4618b5793204f4d8b55f810ebc9317913/reductions/arxiv-2609.06553.R1.lean#L9-L51 (via LTS Wiki)
private theorem scale_eq_of_kernel (K : FaceMatrix) (hs : Kᵀ = K)
    (S d : Fin 4 → ℝ)
    (hzero : (K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K).mulVec S = 0) :
    ∀ i, d i * (K.mulVec S) i = d 0 * (K.mulVec S) 0 := by
  let v := K.mulVec S
  let M := (4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d
  have hz : K.mulVec (M.mulVec v) = 0 := by
    simpa only [v, M, mulVec_mulVec, Matrix.mul_assoc] using hzero
  have he : v ⬝ᵥ (M.mulVec v) = 0 := by
    calc
      v ⬝ᵥ (M.mulVec v) = (M.mulVec v) ⬝ᵥ (Kᵀ.mulVec S) := by
        rw [hs]
        exact dotProduct_comm _ _
      _ = S ⬝ᵥ (K.mulVec (M.mulVec v)) := dotProduct_transpose_mulVec _ _ _
      _ = 0 := by rw [hz, dotProduct_zero]
  have energy :
      4 * (∑ i, (d i * v i) ^ 2) - (∑ i, d i * v i) ^ 2 = 0 := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Fin.sum_univ_four] at he ⊢
    nlinarith
  simp only [Fin.sum_univ_four] at energy
  have s01 := sq_nonneg (d 0 * v 0 - d 1 * v 1)
  have s02 := sq_nonneg (d 0 * v 0 - d 2 * v 2)
  have s03 := sq_nonneg (d 0 * v 0 - d 3 * v 3)
  have s12 := sq_nonneg (d 1 * v 1 - d 2 * v 2)
  have s13 := sq_nonneg (d 1 * v 1 - d 3 * v 3)
  have s23 := sq_nonneg (d 2 * v 2 - d 3 * v 3)
  intro i
  change d i * v i = d 0 * v 0
  have hsq : (d i * v i - d 0 * v 0) ^ 2 = 0 := by
    fin_cases i
    · change (d 0 * v 0 - d 0 * v 0) ^ 2 = 0
      simp
    · change (d 1 * v 1 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 2 * v 2 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
    · change (d 3 * v 3 - d 0 * v 0) ^ 2 = 0
      nlinarith only [energy, s01, s02, s03, s12, s13, s23]
  by_contra h
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h)) hsq

set_option maxHeartbeats 2400000 in
private lemma excludeCorner {x y z a b c s u v w D U V W : ℝ}
    (lx : 127/64 ≤ x) (ly : 127/64 ≤ y) (lz : 127/64 ≤ z)
    (ux : x < 2) (uy : y < 2) (uz : z < 2)
    (la : 1 < a) (lb : 1 < b) (lc : 1 < c)
    (ua : a ≤ 65/64) (ub : b ≤ 65/64) (uc : c ≤ 65/64)
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hd : 0 < D) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (r0 : s + f x*u + f y*v + f z*w = 0)
    (r1 : f x*s + u + f a*v + f b*w = 0)
    (r2 : f y*s + f a*u + v + f c*w = 0)
    (r3 : f z*s + f b*u + f c*v + w = 0)
    (e1 : U*(x*s+u+a*v+b*w) = D*(s+x*u+y*v+z*w))
    (e2 : V*(y*s+a*u+v+c*w) = D*(s+x*u+y*v+z*w))
    (e3 : W*(z*s+b*u+c*v+w) = D*(s+x*u+y*v+z*w))
    (g0 : form D (x*U) (y*V) (z*W) D (x*U) (y*V) (z*W) = 1)
    (g1 : form (x*D) U (a*V) (b*W) (x*D) U (a*V) (b*W) = 1)
    (g2 : form (y*D) (a*U) V (c*W) (y*D) (a*U) V (c*W) = 1)
    (g12 : form (x*D) U (a*V) (b*W) (y*D) (a*U) V (c*W) = f a) : False := by
  let t := u+v+w
  have ht : 0 < t := by unfold t; positivity
  have ha := small la ua
  have hb := small lb ub
  have hc := small lc uc
  have hi : s ≤ t := by
    unfold t
    linarith only [r0,mul_le_mul_of_nonneg_right (big lx ux) hu.le,
      mul_le_mul_of_nonneg_right (big ly uy) hv.le,mul_le_mul_of_nonneg_right (big lz uz) hw.le,
      mul_pos (sub_pos.mpr ux) hu,mul_pos (sub_pos.mpr uy) hv,mul_pos (sub_pos.mpr uz) hw]
  have hx := rowBound ht hs hi (big lx ux) ux (by
    unfold t
    linarith only [r1,hu,mul_le_mul_of_nonneg_right ha.1 hv.le,
      mul_le_mul_of_nonneg_right hb.1 hw.le])
  have hy := rowBound ht hs hi (big ly uy) uy (by
    unfold t
    linarith only [r2,hv,mul_le_mul_of_nonneg_right ha.1 hu.le,
      mul_le_mul_of_nonneg_right hc.1 hw.le])
  have hz := rowBound ht hs hi (big lz uz) uz (by
    unfold t
    linarith only [r3,hw,mul_le_mul_of_nonneg_right hb.1 hu.le,
      mul_le_mul_of_nonneg_right hc.1 hv.le])
  have hr := compareRows ht hx.1 hu hv hw rfl la ha.2.1 ha.2.2 (slope lb lc ub uc)
    (steep lx ly) (by linarith only [r1,r2])
  have p : s+1.999*t ≤ s+x*u+y*v+z*w := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hx.2 hu.le,mul_le_mul_of_nonneg_right hy.2 hv.le,
      mul_le_mul_of_nonneg_right hz.2 hw.le]
  have p' : s+x*u+y*v+z*w ≤ s+2*t := by
    unfold t
    linarith only [mul_lt_mul_of_pos_right ux hu,mul_lt_mul_of_pos_right uy hv,
      mul_lt_mul_of_pos_right uz hw]
  have du := scaleBound ht hx.1 hi hd hU p p' (R := x*s+u+a*v+b*w)
    (by
      unfold t
      linarith only [mul_le_mul_of_nonneg_right hx.2 hs.le,mul_lt_mul_of_pos_right la hv,
        mul_lt_mul_of_pos_right lb hw])
    (by
      unfold t
      linarith only [mul_lt_mul_of_pos_right ux hs,hu,mul_le_mul_of_nonneg_right ua hv.le,
        mul_le_mul_of_nonneg_right ub hw.le]) e1
  have dv := scaleBound ht hx.1 hi hd hV p p' (R := y*s+a*u+v+c*w)
    (by
      unfold t
      linarith only [mul_le_mul_of_nonneg_right hy.2 hs.le,mul_lt_mul_of_pos_right la hu,
        mul_lt_mul_of_pos_right lc hw])
    (by
      unfold t
      linarith only [mul_lt_mul_of_pos_right uy hs,hv,mul_le_mul_of_nonneg_right ua hu.le,
        mul_le_mul_of_nonneg_right uc hw.le]) e2
  have dw := scaleBound ht hx.1 hi hd hW p p' (R := z*s+b*u+c*v+w)
    (by
      unfold t
      linarith only [mul_le_mul_of_nonneg_right hz.2 hs.le,mul_lt_mul_of_pos_right lb hu,
        mul_lt_mul_of_pos_right lc hv])
    (by
      unfold t
      linarith only [mul_lt_mul_of_pos_right uz hs,hw,mul_le_mul_of_nonneg_right ub hu.le,
        mul_le_mul_of_nonneg_right uc hv.le]) e3
  have d := upperSide hd hx.2 hy.2 hz.2 du.1 dv.1 dw.1 g0
  have hq := diagonals hd du dv dw hx.2 hy.2 ux uy la lb lc ua ub uc hr g1 g2
  exact edge hd hU hV hW d du.2 dv.2 dw.2 la (by linarith only [hr,hq]) hq g1 g2 g12

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_arxiv_2609_06553_R1_H1_R1.H1 := by
  intro K hs hd ho _ _ S d hp hz hq hreg h
  obtain ⟨lx,ly,lz,ua,ub,uc⟩ := h
  have hh : ∀ i j, K i j = K j i := fun i j => congrFun (congrFun hs j) i
  have sc := scale_eq_of_kernel K hs S d (by rw [← hreg]; exact hz)
  have f1 : f 1 = 1 := by norm_num [f]
  have row (i : Fin 4) :
      f (K i 0)*S 0 + f (K i 1)*S 1 + f (K i 2)*S 2 + f (K i 3)*S 3 = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, normalGram, Matrix.of_apply,
      Pi.zero_apply, f] using congrFun hz i
  apply excludeCorner lx ly lz (ho 0 1 (by decide)).2 (ho 0 2 (by decide)).2
    (ho 0 3 (by decide)).2 (ho 1 2 (by decide)).1 (ho 1 3 (by decide)).1
    (ho 2 3 (by decide)).1 ua ub uc (hp 0) (hp 1) (hp 2) (hp 3) (hq 0) (hq 1) (hq 2) (hq 3)
  · simpa only [hd, f1, one_mul] using row 0
  · simpa only [hd, f1, one_mul, hh 1 0] using row 1
  · simpa only [hd, f1, one_mul, hh 2 0, hh 2 1] using row 2
  · simpa only [hd, f1, one_mul, hh 3 0, hh 3 1, hh 3 2] using row 3
  · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd, one_mul, hh 1 0] using sc 1
  · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd, one_mul, hh 2 0, hh 2 1] using sc 2
  · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd, one_mul, hh 3 0, hh 3 1, hh 3 2] using sc 3
  · simpa only [hd, f1, one_mul] using gram K hs d hreg 0 0
  · simpa only [hd, f1, one_mul, hh 1 0] using gram K hs d hreg 1 1
  · simpa only [hd, f1, one_mul, hh 2 0, hh 2 1] using gram K hs d hreg 2 2
  · simpa only [hd, one_mul, hh 1 0, hh 2 0, hh 2 1] using gram K hs d hreg 1 2

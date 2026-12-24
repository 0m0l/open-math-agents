import OMAReductions.R_arxiv_2609_06553_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Local rigidity in the three prescribed boxes.

In each box consider the transposition (i j) fixing k and l. The diagonal
Gram identities and the identities in column k give two equations in
the scale difference and the discrepancies in columns k and l. Eliminate
the scale difference. Exact interval bounds show that a nonzero discrepancy
in column l would be strictly smaller in absolute value than that in column k.
The same argument with k and l exchanged forces both discrepancies to vanish.
-/

open Matrix
open OMA.S_arxiv_2609_06553
namespace LockedSwap

private abbrev I := Fin 4
private abbrev V := I → ℝ
private noncomputable def bil (x y : V) : ℝ :=
  4 * (x ⬝ᵥ y) - (∑ j, x j) * (∑ j, y j)
private noncomputable def row (K : FaceMatrix) (d : V) (i : I) : V := fun p => K i p * d p

private lemma entry (K : FaceMatrix) (d : V) (hs : Kᵀ = K)
    (hr : normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) -
      vecMulVec d d) * K) (i j : I) :
    bil (row K d i) (row K d j) = (3 * K i j - K i j ^ 3) / 2 := by
  change _ = normalGram K i j
  have sym (p : I) : K p j = K j p := congrFun (congrFun hs j) p
  have e : d ᵥ* K = K *ᵥ d := by rw [← mulVec_transpose, hs]
  rw [hr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, vecMulVec_mul, e, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, vecMulVec_apply]
  simp only [bil, row, mulVec, dotProduct, Matrix.mul_diagonal, smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  rw [sym p]
  ring

/- Keep centres and absolute errors separate until the final two
   comparisons. The centres and errors used below are all rational. -/
private def Near (x c e : ℝ) : Prop := |x-c| ≤ e

variable {x y c d e f : ℝ}
private lemma Near.add (hx : Near x c e) (hy : Near y d f) :
    Near (x+y) (c+d) (e+f) := by
  unfold Near at *
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private lemma Near.sub (hx : Near x c e) (hy : Near y d f) :
    Near (x-y) (c-d) (e+f) := by
  unfold Near at *
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

private lemma Near.mul (hx : Near x c e) (hy : Near y d f) :
    Near (x*y) (c*d) (e*(|d|+f)+|c| * f) := by
  unfold Near at *
  have my : |y| ≤ |d|+f := by
    simpa using (abs_add_le d (y-d)).trans (add_le_add le_rfl hy)
  rw [show x*y-c*d = (x-c)*y+c*(y-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx my (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

private lemma known (c : ℝ) : Near c c 0 := by simp [Near]

private lemma separate (hx : Near x c e) (hy : Near y d f)
    (p : 0 ≤ c-e) (q : c+e < d-f) : 0 ≤ x ∧ x < y := by
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  constructor <;> linarith

private def boxes (A B C U W : ℝ) : Prop :=
  (A = 15875251/8388608 ∧ B = 27661047/16777216 ∧ C = 7737937/4194304 ∧
   U = 11702751/16777216 ∧ W = 11330409/16777216) ∨
  (A = 7043619/4194304 ∧ B = 7043619/4194304 ∧ C = 31859589/16777216 ∧
   U = 11377825/16777216 ∧ W = 11377825/16777216) ∨
  (A = 30769189/16777216 ∧ B = 30769189/16777216 ∧ C = 30769189/16777216 ∧
   U = 11614491/16777216 ∧ W = 11614491/16777216)

/- The first row of the system comes from the difference of two diagonal
   equations. The next row uses the differences in a fixed column.
   Eliminating the difference of the scales gives these two coefficients. -/
private def dominance (a b x X y Y u v s r : ℝ) : Prop :=
  let t := a-1
  let D := (1+a)*(u+v)+(x+X)*s+(y+Y)*r
  let P := x*u+X*v+s+b*r
  let A := t*(4*(1+a)*(u+v)-D)
  let F := s*(4*(x+X)*s-D)
  let L := r*(4*(y+Y)*r-D)
  let G := t*(4*x*(u+v)-P)
  let H := (x*x+x*X+X*X-3)*(1/2)-(4*t*v*v+s*(P-4*s))
  let J := r*(4*b*r-P)
  0 ≤ A*H-G*F ∧ A*H-G*F < G*L-A*J

set_option maxHeartbeats 5000000 in
private lemma audit {A B C U W a b x X y Y u v s r : ℝ} (hc : boxes A B C U W)
    (ha : Near a A (1/4096)) (hb : Near b B (1/4096))
    (hx : Near x C (1/4096)) (hX : Near X C (1/4096))
    (hy : Near y C (1/4096)) (hY : Near Y C (1/4096))
    (hu : Near u U (1/8192)) (hv : Near v U (1/8192))
    (hs : Near s W (1/8192)) (hr : Near r W (1/8192)) :
    dominance a b x X y Y u v s r := by
  have k := known 4
  have t := ha.sub (known 1)
  have d0 := (known 1).add ha
  have D := (((d0.mul (hu.add hv)).add ((hx.add hX).mul hs))).add ((hy.add hY).mul hr)
  have P := (((hx.mul hu).add (hX.mul hv)).add hs).add (hb.mul hr)
  have mA := t.mul (((k.mul d0).mul (hu.add hv)).sub D)
  have F := hs.mul (((k.mul (hx.add hX)).mul hs).sub D)
  have L := hr.mul (((k.mul (hy.add hY)).mul hr).sub D)
  have G := t.mul (((k.mul hx).mul (hu.add hv)).sub P)
  have cubic := ((((hx.mul hx).add (hx.mul hX)).add (hX.mul hX)).sub (known 3)).mul (known (1/2))
  have H := cubic.sub ((((k.mul t).mul hv).mul hv).add (hs.mul (P.sub (k.mul hs))))
  have J := hr.mul (((k.mul hb).mul hr).sub P)
  refine separate ((mA.mul H).sub (G.mul F)) ((G.mul L).sub (mA.mul J)) ?_ ?_
  all_goals
    clear * - hc
    rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals norm_num

private noncomputable def form (a b c d e f g h : ℝ) : ℝ :=
  4*(a*e+b*f+c*g+d*h) - (a+b+c+d)*(e+f+g+h)

private lemma squeeze {A G F L H J z x y : ℝ}
    (one : A*z = F*x + L*y) (two : G*z = H*x + J*y)
    (pos : 0 ≤ A*H-G*F) (lt : A*H-G*F < G*L-A*J) :
    y = 0 ∨ |y| < |x| := by
  have e : (A*H-G*F)*x = (G*L-A*J)*y := by
    linear_combination G*one - A*two
  have a := congrArg abs e
  rw [abs_mul, abs_mul, abs_of_nonneg pos, abs_of_nonneg (pos.trans lt.le)] at a
  by_cases hy : y = 0
  · exact .inl hy
  refine .inr (lt_of_not_ge fun bad => ?_)
  have h := mul_le_mul_of_nonneg_left bad pos
  exact (mul_lt_mul_of_pos_right lt (abs_pos.mpr hy)).not_ge (a ▸ h : (G*L-A*J)* |y| ≤ _)

set_option maxHeartbeats 1000000 in
private lemma one_side {a b x X y Y u v s r : ℝ}
    (win : dominance a b x X y Y u v s r)
    (diag :
      form u (a*v) (x*s) (y*r) u (a*v) (x*s) (y*r) =
      form (a*u) v (X*s) (Y*r) (a*u) v (X*s) (Y*r))
    (col :
      form u (a*v) (x*s) (y*r) (x*u) (X*v) s (b*r) -
      form (a*u) v (X*s) (Y*r) (x*u) (X*v) s (b*r) =
      (3*x-x^3)/2 - (3*X-X^3)/2) :
    y = Y ∨ |y-Y| < |x-X| := by
  rw [← sub_eq_zero (a:=y) (b:=Y)]
  unfold dominance at win
  dsimp only at win
  unfold form at diag col
  apply squeeze (z:=u-v) _ _ win.1 win.2
  · linear_combination -diag
  · linear_combination -col

/- Orient a prospective transposition as (i j), and use column k first.
   The column l can be used first as well, which gives the opposite
   strict inequality unless both discrepancies vanish. -/
set_option maxHeartbeats 700000 in
private lemma column (K : FaceMatrix) (d : V) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (he : ∀ i j, bil (row K d i) (row K d j) = (3*K i j - K i j^3)/2)
    (i j k l : I)
    (order : ∀ f : I → ℝ, ∑ t, f t = f i + f j + f k + f l)
    (win : dominance (K i j) (K k l) (K i k) (K j k) (K i l) (K j l)
      (d i) (d j) (d k) (d l)) :
    K i l = K j l ∨ |K i l - K j l| < |K i k - K j k| := by
  have h (p q : I) :
      form (K p i*d i) (K p j*d j) (K p k*d k) (K p l*d l)
        (K q i*d i) (K q j*d j) (K q k*d k) (K q l*d l) =
        (3*K p q - K p q^3)/2 := by
    rw [← he]
    simp only [form,bil,dotProduct,row,order]
  have sym (p q : I) : K q p = K p q := congrFun (congrFun hs p) q
  have h1 := h i i
  have h2 := h j j
  have h3 := h i k
  have h4 := h j k
  rw [hd i, one_mul] at h1
  rw [hd j, one_mul, sym i j] at h2
  rw [hd i, hd k, one_mul, one_mul, sym i k, sym j k] at h3
  rw [hd j, hd k, one_mul, one_mul, sym i k, sym j k, sym i j] at h4
  exact one_side win (h1.trans h2.symm) (congrArg₂ (· - ·) h3 h4)

private lemma swap_invariant (K : FaceMatrix) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (i j : I) (hij : i ≠ j)
    (h : ∀ p, p ≠ i → p ≠ j → K i p = K j p) :
    ∃ τ : Equiv.Perm I, τ ≠ 1 ∧ ∀ p q, K (τ p) (τ q) = K p q := by
  have sym (p q : I) : K q p = K p q := congrFun (congrFun hs p) q
  refine ⟨Equiv.swap i j, ?_, ?_⟩
  · intro e
    have hne := DFunLike.congr_fun e i
    simp [hij.symm] at hne
  intro p q
  by_cases pi : p = i
  · subst p
    rw [Equiv.swap_apply_left]
    by_cases qi : q = i
    · rw [qi, Equiv.swap_apply_left, hd, hd]
    by_cases qj : q = j
    · rw [qj, Equiv.swap_apply_right, sym i j]
    rw [Equiv.swap_apply_of_ne_of_ne qi qj, h q qi qj]
  by_cases pj : p = j
  · subst p
    rw [Equiv.swap_apply_right]
    by_cases qi : q = i
    · rw [qi, Equiv.swap_apply_left, sym i j]
    by_cases qj : q = j
    · rw [qj, Equiv.swap_apply_right, hd, hd]
    rw [Equiv.swap_apply_of_ne_of_ne qi qj, h q qi qj]
  rw [Equiv.swap_apply_of_ne_of_ne pi pj]
  by_cases qi : q = i
  · rw [qi, Equiv.swap_apply_left, sym j p, sym i p, h p pi pj]
  by_cases qj : q = j
  · rw [qj, Equiv.swap_apply_right, sym i p, sym j p, h p pi pj]
  rw [Equiv.swap_apply_of_ne_of_ne qi qj]

private lemma locked (K : FaceMatrix) (d : V) (hs : Kᵀ = K) (hd : ∀ i, K i i = 1)
    (he : ∀ i j, bil (row K d i) (row K d j) = (3*K i j - K i j^3)/2)
    (i j k l : I) (hij : i ≠ j)
    (rest : ∀ p, p ≠ i → p ≠ j → p = k ∨ p = l)
    (order : ∀ f : I → ℝ, ∑ t, f t = f i + f j + f k + f l)
    {A B C U W : ℝ} (hc : boxes A B C U W)
    (ha : Near (K i j) A (1/4096)) (hb : Near (K k l) B (1/4096))
    (hx : Near (K i k) C (1/4096)) (hX : Near (K j k) C (1/4096))
    (hy : Near (K i l) C (1/4096)) (hY : Near (K j l) C (1/4096))
    (hu : Near (d i) U (1/8192)) (hv : Near (d j) U (1/8192))
    (hsk : Near (d k) W (1/8192)) (hr : Near (d l) W (1/8192)) :
    ∃ τ : Equiv.Perm I, τ ≠ 1 ∧ ∀ p q, K (τ p) (τ q) = K p q := by
  have yz := column K d hs hd he i j k l order (audit hc ha hb hx hX hy hY hu hv hsk hr)
  have b' : Near (K l k) B (1/4096) := by
    rw [show K l k = K k l from congrFun (congrFun hs k) l]
    exact hb
  have xz := column K d hs hd he i j l k (by intro f; rw [order f]; ring)
    (audit hc ha b' hy hY hx hX hu hv hr hsk)
  have both : K i k = K j k ∧ K i l = K j l := by
    rcases yz with y|y <;> rcases xz with x|x
    · exact ⟨x,y⟩
    · rw [y, sub_self, abs_zero] at x
      exact False.elim (x.not_ge (abs_nonneg _))
    · rw [x, sub_self, abs_zero] at y
      exact False.elim (y.not_ge (abs_nonneg _))
    · exact False.elim (x.not_ge y.le)
  apply swap_invariant K hs hd i j hij
  intro p pi pj
  rcases rest p pi pj with rfl|rfl
  · exact both.1
  · exact both.2
lemma in_boxes :
  ∀ (K : FaceMatrix), Kᵀ = K → (∀ i, K i i = 1) →
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
    (normalGram K).PosSemidef → (normalGram K).rank = 3 →
    ∀ (S d : Fin 4 → ℝ), (∀ i, 0 < S i) → (normalGram K).mulVec S = 0 →
      (∀ i, 0 < d i) →
      normalGram K = K * ((4 : ℝ) • diagonal (fun i => d i ^ 2) - vecMulVec d d) * K →
      (let rk : ℝ := 1 / 4096
       let rd : ℝ := 1 / 8192
       let c1 : ℝ := 7737937 / 4194304
       let a2 : ℝ := 31859589 / 16777216
       let b2 : ℝ := 7043619 / 4194304
       let d1a : ℝ := 11702751 / 16777216
       let d1b : ℝ := 11330409 / 16777216
       (|K 0 1 - 15875251 / 8388608| ≤ rk ∧ |K 0 2 - c1| ≤ rk ∧ |K 0 3 - c1| ≤ rk ∧
         |K 1 2 - c1| ≤ rk ∧ |K 1 3 - c1| ≤ rk ∧ |K 2 3 - 27661047 / 16777216| ≤ rk ∧
         |d 0 - d1a| ≤ rd ∧ |d 1 - d1a| ≤ rd ∧ |d 2 - d1b| ≤ rd ∧ |d 3 - d1b| ≤ rd) ∨
       (|K 0 1 - a2| ≤ rk ∧ |K 0 2 - a2| ≤ rk ∧ |K 0 3 - b2| ≤ rk ∧
         |K 1 2 - b2| ≤ rk ∧ |K 1 3 - a2| ≤ rk ∧ |K 2 3 - a2| ≤ rk ∧
         (∀ i, |d i - 11377825 / 16777216| ≤ rd)) ∨
       ((∀ i j, i ≠ j → |K i j - 30769189 / 16777216| ≤ rk) ∧
         (∀ i, |d i - 11614491 / 16777216| ≤ rd))) →
      ∃ τ : Equiv.Perm (Fin 4), τ ≠ 1 ∧ ∀ i j, K (τ i) (τ j) = K i j := by
  intro K hs hd _ _ _ _ d _ _ _ hr h
  have he := entry K d hs hr
  have sym (p q : I) : K q p = K p q := congrFun (congrFun hs p) q
  dsimp only at h
  rcases h with ⟨a,x,y,X,Y,b,u,v,s,r⟩ | ⟨x,y,a,b,X,Y,d0⟩ | ⟨t,d0⟩
  · exact locked K d hs hd he 0 1 2 3 (by decide) (by decide)
      (by intro f; rw [Fin.sum_univ_four])
      (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) a b x X y Y u v s r
  · rw [← sym 1 3] at X
    rw [← sym 2 3] at Y
    exact locked K d hs hd he 0 3 1 2 (by decide) (by decide)
      (by intro f; rw [Fin.sum_univ_four]; ring)
      (.inr (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)) a b x X y Y (d0 0) (d0 3) (d0 1) (d0 2)
  · exact locked K d hs hd he 0 1 2 3 (by decide) (by decide)
      (by intro f; rw [Fin.sum_univ_four])
      (.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)) (t 0 1 (by decide)) (t 2 3 (by decide))
      (t 0 2 (by decide)) (t 1 2 (by decide)) (t 0 3 (by decide)) (t 1 3 (by decide))
      (d0 0) (d0 1) (d0 2) (d0 3)

end LockedSwap

theorem OMA.solution : OMA.R_arxiv_2609_06553_R1_H1_R1.H2 :=
  LockedSwap.in_boxes

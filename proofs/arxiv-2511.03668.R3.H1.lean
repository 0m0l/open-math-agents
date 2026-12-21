import OMAReductions.R_arxiv_2511_03668_R3

/-!
Credit: @William7743 with Codex.
A local Gram determinant proof for the two-distance case of Borsuk in dimensions
two and three. For context see Swanepoel, arXiv:0705.0606, on general diameter
graphs. The argument below uses only small neighborhoods and exact polynomial
identities. No bound on the total number of points is needed.
-/

namespace BorsukLocal
open Finset Matrix

/-- Entries measure the deficit of the squared distance from the diameter. -/
lemma singular {d n : ℕ} (lt : d < n) {V : Type}
    (v : V → EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (s : V → V → ℝ) (hs : ∀ i j, s i j = 1 - dist (v i) (v j)^2 / b^2)
    (x : V) (y : Fin n → V) :
    (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)).det = 0 := by
  let A : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i j => (v (y i) - v x) j
  have sing : (A * Aᵀ).det = 0 := by
    by_contra hn
    have mul := Matrix.mul_nonsing_inv (A*Aᵀ) (isUnit_iff_ne_zero.mpr hn)
    have h := (Matrix.rank_mul_le_left (A*Aᵀ) (A*Aᵀ)⁻¹).trans
      ((Matrix.rank_mul_le_left A Aᵀ).trans (Matrix.rank_le_card_width A))
    rw [mul,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have eq : (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)) =
      (2 / b^2) • (A * Aᵀ) := by
    ext i j
    have ip : (A*Aᵀ) i j = inner ℝ (v (y i)-v x) (v (y j)-v x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [A, Matrix.mul_apply, dotProduct,mul_comm]
    rw [Matrix.of_apply,hs,hs,hs,Matrix.smul_apply,smul_eq_mul,ip,dist_comm (v x),
      dist_comm (v x),dist_eq_norm,dist_eq_norm,dist_eq_norm]
    rw [← sub_sub_sub_cancel_right (v (y i)) (v (y j)) (v x),norm_sub_sq_real (v (y i)-v x)]
    simp only [div_eq_mul_inv]
    ring
  rw [eq,Matrix.det_smul,sing,mul_zero]

end BorsukLocal

namespace BorsukLocal
open Finset Matrix

def minor3 (a b c d e f g h i : ℝ) : ℝ :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

def tri (a b c r : ℝ) : ℝ :=
  minor3 2 (1+a) (1-r+b) (1+a) 2 (1-r+c) (1-r+b) (1-r+c) (2-2*r)

def quad (a b c d e f r : ℝ) : ℝ :=
  let A := 1+a
  let B := 1+b
  let C := 1-r+c
  let D := 1+d
  let E := 1-r+e
  let F := 1-r+f
  let G := 2-2*r
  2 * minor3 2 D E D 2 F E F G -
    A * minor3 A D E B 2 F C F G +
    B * minor3 A 2 E B D F C E G -
    C * minor3 A 2 D B D 2 C E F

variable {V : Type} (s : V → V → ℝ) (diag : ∀ u, s u u = 1)
  (sym : ∀ u v, s u v = s v u)

include diag sym

lemma face (h : ∀ x (y : Fin 3 → V),
    (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)).det = 0)
    (x a b c : V) (ha : s x a = 0) (hb : s x b = 0) :
    tri (s a b) (s a c) (s b c) (s x c) = 0 := by
  have g := h x ![a,b,c]
  rw [Matrix.det_fin_three] at g
  norm_num [diag,ha,hb,sym b a] at g
  rw [show (![a,b,c] : Fin 3 → V) 2 = c from rfl,sym c a,sym c b] at g
  unfold tri minor3
  linear_combination g

set_option maxHeartbeats 1200000 in
lemma cell (h : ∀ x (y : Fin 4 → V),
    (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)).det = 0)
    (x a b c d : V) (ha : s x a = 0) (hb : s x b = 0) (hc : s x c = 0) :
    quad (s a b) (s a c) (s a d) (s b c) (s b d) (s c d) (s x d) = 0 := by
  have g := h x ![a,b,c,d]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four] at g
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply] at g
  have entry (i j : Fin 4) :
      1-s x (![a,b,c,d] i)-s x (![a,b,c,d] j)+s (![a,b,c,d] i) (![a,b,c,d] j) =
      !![2,1+s a b,1+s a c,1-s x d+s a d;
         1+s a b,2,1+s b c,1-s x d+s b d;
         1+s a c,1+s b c,2,1-s x d+s c d;
         1-s x d+s a d,1-s x d+s b d,1-s x d+s c d,2-2*s x d] i j := by
    fin_cases i <;> fin_cases j <;> norm_num [ha,hb,hc,diag,sym b a,sym c a,sym c b,
      sym d a,sym d b,sym d c]
    ring
  simp only [entry] at g
  change (-1:ℝ)^0 * 2 * minor3 2 (1+s b c) (1-s x d+s b d) (1+s b c) 2 (1-s x d+s c d)
      (1-s x d+s b d) (1-s x d+s c d) (2-2*s x d) +
    (-1:ℝ)^1 * (1+s a b) * minor3 (1+s a b) (1+s b c) (1-s x d+s b d) (1+s a c) 2
      (1-s x d+s c d) (1-s x d+s a d) (1-s x d+s c d) (2-2*s x d) +
    (-1:ℝ)^2 * (1+s a c) * minor3 (1+s a b) 2 (1-s x d+s b d) (1+s a c) (1+s b c)
      (1-s x d+s c d) (1-s x d+s a d) (1-s x d+s b d) (2-2*s x d) +
    (-1:ℝ)^3 * (1-s x d+s a d) * minor3 (1+s a b) 2 (1+s b c) (1+s a c) (1+s b c) 2
      (1-s x d+s a d) (1-s x d+s b d) (1-s x d+s c d) = 0 at g
  unfold quad
  dsimp only
  linear_combination g

end BorsukLocal

/- The following three lemmas use polynomial Bézout identities.
Each pair of simultaneous determinant equations would force a nonzero
constant times a power of t-1 to vanish. All coefficients are integers.
The small val lemmas are expansions of minors verified by ring. -/
namespace BorsukLocal
namespace outside2

lemma valt000 (t : ℝ) : tri t 0 0 0 = -2*t^2 - 2*t + 4 := by
  unfold tri minor3
  ring

lemma valt00t (t : ℝ) : tri t 0 0 t = 4*t^3 - 4*t^2 - 4*t + 4 := by
  unfold tri minor3
  ring

lemma valt0tt (t : ℝ) : tri t 0 t t = 2*t^3 - 2*t^2 - 6*t + 4 := by
  unfold tri minor3
  ring

lemma valt0t0 (t : ℝ) : tri t 0 t 0 = -2*t^2 - 4*t + 4 := by
  unfold tri minor3
  ring

lemma valtt00 (t : ℝ) : tri t t 0 0 = -2*t^2 - 4*t + 4 := by
  unfold tri minor3
  ring

lemma valttt0 (t : ℝ) : tri t t t 0 = 2*t^3 - 6*t + 4 := by
  unfold tri minor3
  ring

end outside2
set_option maxHeartbeats 10000000 in
lemma outside2 (t : ℝ) (ht : t < 1) {d e f : ℝ}
    (hd : d = 0 ∨ d = t)
    (he : e = 0 ∨ e = t)
    (hf : f = 0 ∨ f = t)
    (ha : tri t d e 0 = 0) (hb : tri t 0 f t = 0) : False := by
  rcases hd with hd|hd <;> rcases he with he|he <;> rcases hf with hf|hf <;> subst d e f
  · rw [outside2.valt000] at ha
    rw [outside2.valt00t] at hb
    apply (show (12:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (2*t - 4) * ha + (1) * hb
  · rw [outside2.valt000] at ha
    rw [outside2.valt0tt] at hb
    apply (show (8:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-t^2 - t + 5) * ha + (-t - 3) * hb
  · rw [outside2.valt0t0] at ha
    rw [outside2.valt00t] at hb
    apply (show (12:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (14*t^2 - 4*t - 16) * ha + (7*t + 19) * hb
  · rw [outside2.valt0t0] at ha
    rw [outside2.valt0tt] at hb
    apply (show (12:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-5*t^2 + t + 17) * ha + (-5*t - 14) * hb
  · rw [outside2.valtt00] at ha
    rw [outside2.valt00t] at hb
    apply (show (12:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (14*t^2 - 4*t - 16) * ha + (7*t + 19) * hb
  · rw [outside2.valtt00] at ha
    rw [outside2.valt0tt] at hb
    apply (show (12:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-5*t^2 + t + 17) * ha + (-5*t - 14) * hb
  · rw [outside2.valttt0] at ha
    rw [outside2.valt00t] at hb
    apply (show (4:ℝ) * (t-1)^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (2) * ha + (-1) * hb
  · rw [outside2.valttt0] at ha
    rw [outside2.valt0tt] at hb
    apply (show (8:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3*t^2 + t + 11) * ha + (3*t^2 + 2*t - 9) * hb

end BorsukLocal

namespace BorsukLocal
namespace outside3

lemma valtt00000 (t : ℝ) : quad t t 0 0 0 0 0 = -4*t^2 - 4*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0000t (t : ℝ) : quad t t 0 0 0 0 t = 8*t^3 - 7*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valtt000tt (t : ℝ) : quad t t 0 0 0 t t = t^4 + 8*t^3 - 6*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt00t0t (t : ℝ) : quad t t 0 0 t 0 t = t^4 + 8*t^3 - 6*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt00ttt (t : ℝ) : quad t t 0 0 t t t = 4*t^3 - 3*t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valtt000t0 (t : ℝ) : quad t t 0 0 0 t 0 = t^4 + 2*t^3 - 5*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valtt00t00 (t : ℝ) : quad t t 0 0 t 0 0 = t^4 + 2*t^3 - 5*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valtt00tt0 (t : ℝ) : quad t t 0 0 t t 0 = -4*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0t000 (t : ℝ) : quad t t 0 t 0 0 0 = 4*t^3 - 3*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0t00t (t : ℝ) : quad t t 0 t 0 0 t = -7*t^4 + 16*t^3 - 6*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0t0tt (t : ℝ) : quad t t 0 t 0 t t = -4*t^4 + 12*t^3 - 3*t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0tt0t (t : ℝ) : quad t t 0 t t 0 t = -4*t^4 + 12*t^3 - 3*t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0tttt (t : ℝ) : quad t t 0 t t t t = -3*t^4 + 8*t^3 + 2*t^2 - 12*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0t0t0 (t : ℝ) : quad t t 0 t 0 t 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0tt00 (t : ℝ) : quad t t 0 t t 0 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtt0ttt0 (t : ℝ) : quad t t 0 t t t 0 = 4*t^3 + t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valttt0000 (t : ℝ) : quad t t t 0 0 0 0 = -3*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valttt00t0 (t : ℝ) : quad t t t 0 0 t 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valttt0t00 (t : ℝ) : quad t t t 0 t 0 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valttt0tt0 (t : ℝ) : quad t t t 0 t t 0 = 4*t^3 + t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valtttt000 (t : ℝ) : quad t t t t 0 0 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma valtttt0t0 (t : ℝ) : quad t t t t 0 t 0 = 4*t^3 + t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valttttt00 (t : ℝ) : quad t t t t t 0 0 = 4*t^3 + t^2 - 10*t + 5 := by
  unfold quad minor3
  ring

lemma valtttttt0 (t : ℝ) : quad t t t t t t 0 = -3*t^4 + 4*t^3 + 6*t^2 - 12*t + 5 := by
  unfold quad minor3
  ring

end outside3
set_option maxHeartbeats 10000000 in
lemma outside3 (t : ℝ) (ht : t < 1) {c d e f m n : ℝ}
    (hc : c = 0 ∨ c = t)
    (hd : d = 0 ∨ d = t)
    (he : e = 0 ∨ e = t)
    (hf : f = 0 ∨ f = t)
    (hm : m = 0 ∨ m = t)
    (hn : n = 0 ∨ n = t)
    (ha : quad t t c d e f 0 = 0) (hb : quad t t 0 d m n t = 0) : False := by
  rcases hc with hc|hc <;> rcases hd with hd|hd <;> rcases he with he|he <;> rcases hf with hf|hf <;> rcases hm with hm|hm <;> rcases hn with hn|hn <;> subst c d e f m n
  · rw [outside3.valtt00000] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (608*t^2 - 92*t - 521) * ha + (304*t + 524) * hb
  · rw [outside3.valtt00000] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (1005:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-160*t^3 - 1404*t^2 - 108*t + 1337) * ha + (-640*t - 1136) * hb
  · rw [outside3.valtt00000] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (1005:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-160*t^3 - 1404*t^2 - 108*t + 1337) * ha + (-640*t - 1136) * hb
  · rw [outside3.valtt00000] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (265:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-32*t^2 - 36*t + 145) * ha + (-32*t - 92) * hb
  · rw [outside3.valtt000t0] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (9975:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (17584*t^2 - 5266*t - 15643) * ha + (-2198*t^3 - 5661*t^2 + 7660*t + 17638) * hb
  · rw [outside3.valtt000t0] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-58*t^3 - 501*t^2 + 30*t + 494) * ha + (58*t^3 + 153*t^2 - 194*t - 473) * hb
  · rw [outside3.valtt000t0] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-58*t^3 - 501*t^2 + 30*t + 494) * ha + (58*t^3 + 153*t^2 - 194*t - 473) * hb
  · rw [outside3.valtt000t0] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (35:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-24*t^2 - 26*t + 45) * ha + (6*t^3 + 23*t^2 + 4*t - 38) * hb
  · rw [outside3.valtt00t00] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (9975:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (17584*t^2 - 5266*t - 15643) * ha + (-2198*t^3 - 5661*t^2 + 7660*t + 17638) * hb
  · rw [outside3.valtt00t00] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-58*t^3 - 501*t^2 + 30*t + 494) * ha + (58*t^3 + 153*t^2 - 194*t - 473) * hb
  · rw [outside3.valtt00t00] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-58*t^3 - 501*t^2 + 30*t + 494) * ha + (58*t^3 + 153*t^2 - 194*t - 473) * hb
  · rw [outside3.valtt00t00] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (35:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-24*t^2 - 26*t + 45) * ha + (6*t^3 + 23*t^2 + 4*t - 38) * hb
  · rw [outside3.valtt00tt0] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (595:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (320*t^2 - 128*t - 277) * ha + (160*t + 396) * hb
  · rw [outside3.valtt00tt0] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (4725:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (704*t^3 + 5972*t^2 - 1304*t - 6047) * ha + (2816*t + 6992) * hb
  · rw [outside3.valtt00tt0] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (4725:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (704*t^3 + 5972*t^2 - 1304*t - 6047) * ha + (2816*t + 6992) * hb
  · rw [outside3.valtt00tt0] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (205:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-272*t^2 + 64*t + 725) * ha + (-272*t - 684) * hb
  · rw [outside3.valtt0t000] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (135:ℝ) * (t-1)^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (43 - 28*t) * ha + (-16) * hb
  · rw [outside3.valtt0t000] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (580:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (36*t^2 + 28*t - 225) * ha + (36*t + 109) * hb
  · rw [outside3.valtt0t000] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (580:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (36*t^2 + 28*t - 225) * ha + (36*t + 109) * hb
  · rw [outside3.valtt0t000] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (20:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (87*t^2 - 250*t + 107) * ha + (116*t - 111) * hb
  · rw [outside3.valtt0t0t0] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (1700:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-1253*t^2 + 806*t + 872) * ha + (-179*t^2 - 1010*t - 1212) * hb
  · rw [outside3.valtt0t0t0] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtt0t0t0] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtt0t0t0] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (12*t^2 - 5*t - 53) * ha + (4*t^2 + 25*t + 37) * hb
  · rw [outside3.valtt0tt00] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (1700:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-1253*t^2 + 806*t + 872) * ha + (-179*t^2 - 1010*t - 1212) * hb
  · rw [outside3.valtt0tt00] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtt0tt00] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtt0tt00] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (12*t^2 - 5*t - 53) * ha + (4*t^2 + 25*t + 37) * hb
  · rw [outside3.valtt0ttt0] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (5120:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3129*t^2 + 2098*t + 2311) * ha + (-1788*t - 3335) * hb
  · rw [outside3.valtt0ttt0] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valtt0ttt0] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valtt0ttt0] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (1180:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (369*t^2 - 330*t - 1231) * ha + (492*t + 995) * hb
  · rw [outside3.valttt0000] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (100:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (192*t^2 - 48*t - 169) * ha + (72*t + 189) * hb
  · rw [outside3.valttt0000] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (320:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-117*t^3 - 1011*t^2 + 57*t + 991) * ha + (-351*t - 927) * hb
  · rw [outside3.valttt0000] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (320:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-117*t^3 - 1011*t^2 + 57*t + 991) * ha + (-351*t - 927) * hb
  · rw [outside3.valttt0000] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (320:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-84*t^2 + 3*t + 235) * ha + (-63*t - 171) * hb
  · rw [outside3.valttt00t0] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (580:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (1544*t + 1193) * ha + (-193*t^2 - 1090*t - 1309) * hb
  · rw [outside3.valttt00t0] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (100:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3*t^2 - 32*t - 54) * ha + (3*t^2 + 20*t + 34) * hb
  · rw [outside3.valttt00t0] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (100:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3*t^2 - 32*t - 54) * ha + (3*t^2 + 20*t + 34) * hb
  · rw [outside3.valttt00t0] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (5360:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-1444*t^2 + 103*t + 4645) * ha + (361*t^3 + 1689*t^2 + 183*t - 3573) * hb
  · rw [outside3.valttt0t00] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (580:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (1544*t + 1193) * ha + (-193*t^2 - 1090*t - 1309) * hb
  · rw [outside3.valttt0t00] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (100:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3*t^2 - 32*t - 54) * ha + (3*t^2 + 20*t + 34) * hb
  · rw [outside3.valttt0t00] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (100:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3*t^2 - 32*t - 54) * ha + (3*t^2 + 20*t + 34) * hb
  · rw [outside3.valttt0t00] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (5360:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-1444*t^2 + 103*t + 4645) * ha + (361*t^3 + 1689*t^2 + 183*t - 3573) * hb
  · rw [outside3.valttt0tt0] at ha
    rw [outside3.valtt0000t] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (72*t + 49) * ha + (-36*t - 65) * hb
  · rw [outside3.valttt0tt0] at ha
    rw [outside3.valtt000tt] at hb
    apply (show (360:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-29*t^2 - 286*t - 317) * ha + (116*t + 245) * hb
  · rw [outside3.valttt0tt0] at ha
    rw [outside3.valtt00t0t] at hb
    apply (show (360:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-29*t^2 - 286*t - 317) * ha + (116*t + 245) * hb
  · rw [outside3.valttt0tt0] at ha
    rw [outside3.valtt00ttt] at hb
    apply (show (20:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-8*t^2 + 2*t + 23) * ha + (8*t^2 + 6*t - 19) * hb
  · rw [outside3.valtttt000] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (1700:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-1253*t^2 + 806*t + 872) * ha + (-179*t^2 - 1010*t - 1212) * hb
  · rw [outside3.valtttt000] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtttt000] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (13660:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3844*t^2 - 4308*t - 10185) * ha + (961*t^2 + 5650*t + 7453) * hb
  · rw [outside3.valtttt000] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (12*t^2 - 5*t - 53) * ha + (4*t^2 + 25*t + 37) * hb
  · rw [outside3.valtttt0t0] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (5120:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3129*t^2 + 2098*t + 2311) * ha + (-1788*t - 3335) * hb
  · rw [outside3.valtttt0t0] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valtttt0t0] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valtttt0t0] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (1180:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (369*t^2 - 330*t - 1231) * ha + (492*t + 995) * hb
  · rw [outside3.valttttt00] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (5120:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-3129*t^2 + 2098*t + 2311) * ha + (-1788*t - 3335) * hb
  · rw [outside3.valttttt00] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valttttt00] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (80:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (52*t^2 - 68*t - 117) * ha + (52*t + 101) * hb
  · rw [outside3.valttttt00] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (1180:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (369*t^2 - 330*t - 1231) * ha + (492*t + 995) * hb
  · rw [outside3.valtttttt0] at ha
    rw [outside3.valtt0t00t] at hb
    apply (show (20:ℝ) * (t-1)^3 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-7) * ha + (3) * hb
  · rw [outside3.valtttttt0] at ha
    rw [outside3.valtt0t0tt] at hb
    apply (show (11840:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3804*t^2 - 5068*t - 9135) * ha + (-2853*t^2 - 954*t + 6767) * hb
  · rw [outside3.valtttttt0] at ha
    rw [outside3.valtt0tt0t] at hb
    apply (show (11840:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (3804*t^2 - 5068*t - 9135) * ha + (-2853*t^2 - 954*t + 6767) * hb
  · rw [outside3.valtttttt0] at ha
    rw [outside3.valtt0tttt] at hb
    apply (show (100:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (21*t^2 - 20*t - 74) * ha + (-21*t^2 - 8*t + 54) * hb

end BorsukLocal

namespace BorsukLocal
namespace common3

lemma val000t000 (t : ℝ) : quad 0 0 0 t 0 0 0 = -3*t^2 - 2*t + 5 := by
  unfold quad minor3
  ring

lemma valt0000t0 (t : ℝ) : quad t 0 0 0 0 t 0 = t^4 + 4*t^3 - 6*t^2 - 4*t + 5 := by
  unfold quad minor3
  ring

lemma valt000tt0 (t : ℝ) : quad t 0 0 0 t t 0 = t^4 + 2*t^3 - 5*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valt00t0t0 (t : ℝ) : quad t 0 0 t 0 t 0 = t^4 + 2*t^3 - 5*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

lemma valt00ttt0 (t : ℝ) : quad t 0 0 t t t 0 = t^4 + 4*t^3 - 2*t^2 - 8*t + 5 := by
  unfold quad minor3
  ring

lemma val000t0t0 (t : ℝ) : quad 0 0 0 t 0 t 0 = -4*t^2 - 4*t + 5 := by
  unfold quad minor3
  ring

lemma val000tt00 (t : ℝ) : quad 0 0 0 t t 0 0 = -4*t^2 - 4*t + 5 := by
  unfold quad minor3
  ring

lemma val000ttt0 (t : ℝ) : quad 0 0 0 t t t 0 = 4*t^3 - 3*t^2 - 6*t + 5 := by
  unfold quad minor3
  ring

end common3
set_option maxHeartbeats 10000000 in
lemma common3 (t : ℝ) (ht : t < 1) {e f m n : ℝ}
    (he : e = 0 ∨ e = t)
    (hf : f = 0 ∨ f = t)
    (hm : m = 0 ∨ m = t)
    (hn : n = 0 ∨ n = t)
    (ha : quad 0 0 0 t e f 0 = 0) (hb : quad t 0 0 m n t 0 = 0) : False := by
  rcases he with he|he <;> rcases hf with hf|hf <;> rcases hm with hm|hm <;> rcases hn with hn|hn <;> subst e f m n
  · rw [common3.val000t000] at ha
    rw [common3.valt0000t0] at hb
    apply (show (160:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (9*t^2 + 30*t - 59) * ha + (27) * hb
  · rw [common3.val000t000] at ha
    rw [common3.valt000tt0] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (26*t^3 - 3*t^2 - 160*t + 134) * ha + (78*t - 113) * hb
  · rw [common3.val000t000] at ha
    rw [common3.valt00t0t0] at hb
    apply (show (105:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (26*t^3 - 3*t^2 - 160*t + 134) * ha + (78*t - 113) * hb
  · rw [common3.val000t000] at ha
    rw [common3.valt00ttt0] at hb
    apply (show (20:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-9*t^2 - 30*t + 23) * ha + (-27) * hb
  · rw [common3.val000t0t0] at ha
    rw [common3.valt0000t0] at hb
    apply (show (225:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (32*t^3 + 148*t^2 - 92*t - 163) * ha + (128*t + 208) * hb
  · rw [common3.val000t0t0] at ha
    rw [common3.valt000tt0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-4*t^2 - 4*t + 19) * ha + (-16) * hb
  · rw [common3.val000t0t0] at ha
    rw [common3.valt00t0t0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-4*t^2 - 4*t + 19) * ha + (-16) * hb
  · rw [common3.val000t0t0] at ha
    rw [common3.valt00ttt0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-32*t^3 - 148*t^2 - 36*t + 211) * ha + (-128*t - 208) * hb
  · rw [common3.val000tt00] at ha
    rw [common3.valt0000t0] at hb
    apply (show (225:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (32*t^3 + 148*t^2 - 92*t - 163) * ha + (128*t + 208) * hb
  · rw [common3.val000tt00] at ha
    rw [common3.valt000tt0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-4*t^2 - 4*t + 19) * ha + (-16) * hb
  · rw [common3.val000tt00] at ha
    rw [common3.valt00t0t0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-4*t^2 - 4*t + 19) * ha + (-16) * hb
  · rw [common3.val000tt00] at ha
    rw [common3.valt00ttt0] at hb
    apply (show (15:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-32*t^3 - 148*t^2 - 36*t + 211) * ha + (-128*t - 208) * hb
  · rw [common3.val000ttt0] at ha
    rw [common3.valt0000t0] at hb
    apply (show (15:ℝ) * (t-1)^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (4*t + 19) * ha + (-16) * hb
  · rw [common3.val000ttt0] at ha
    rw [common3.valt000tt0] at hb
    apply (show (2475:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-262*t^3 - 609*t^2 + 1040*t + 1922) * ha + (1048*t^2 - 446*t - 1427) * hb
  · rw [common3.val000ttt0] at ha
    rw [common3.valt00t0t0] at hb
    apply (show (2475:ℝ) * (t-1)^0 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-262*t^3 - 609*t^2 + 1040*t + 1922) * ha + (1048*t^2 - 446*t - 1427) * hb
  · rw [common3.val000ttt0] at ha
    rw [common3.valt00ttt0] at hb
    apply (show (740:ℝ) * (t-1)^1 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr ht.ne)))
    linear_combination (-49*t^2 - 230*t - 137) * ha + (196*t - 11) * hb

end BorsukLocal

namespace BorsukLocal
open Finset

lemma matching {t u v : ℝ} (pos : 0 < t) (lt : t < 1)
    (hu : u = 0 ∨ u = t) (hv : v = 0 ∨ v = t) :
    quad u 0 0 0 0 v 0 ≠ 0 := by
  have e : 1-t > 0 := by linarith
  have e1 : quad t 0 0 0 0 0 0 = (1-t)*(3*t+5) := by unfold quad minor3; ring
  have e2 : quad 0 0 0 0 0 t 0 = (1-t)*(3*t+5) := by unfold quad minor3; ring
  have e3 : quad t 0 0 0 0 t 0 = (1-t)^2*(t+1)*(t+5) := by unfold quad minor3; ring
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv]
  · norm_num [quad,minor3]
  · rw [e2]; positivity
  · rw [e1]; positivity
  · rw [e3]; positivity

lemma pair2 {t v : ℝ} (pos : 0 < t) (lt : t < 1) (hv : v = 0 ∨ v = t) :
    tri 0 0 v 0 ≠ 0 := by
  have e : 1-t > 0 := by linarith
  rcases hv with hv|hv <;> rw [hv]
  · norm_num [tri,minor3]
  · rw [show tri 0 0 t 0 = 2*(1-t)*(t+2) by unfold tri minor3; ring]
    positivity

variable {V : Type} {t : ℝ} {s : V → V → ℝ}

lemma pick4 {S : Finset V} (h : 3 < S.card) :
    ∃ a b c d, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp
    (show 2 < (S.erase d).card by rw [card_erase_of_mem hd]; omega)
  simp only [mem_erase] at ha hb hc
  exact ⟨a,b,c,d,ha.2,hb.2,hc.2,hd,ab,ac,ha.1,bc,hb.1,hc.1⟩

lemma fork3 (pos : 0 < t) (lt : t < 1) (sym : ∀ i j, s i j = s j i)
    (two : ∀ i j, i ≠ j → s i j = 0 ∨ s i j = t)
    {N : Finset V} (h : 3 < N.card)
    (zero : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ d ∈ N,
      quad (s a b) (s a c) (s a d) (s b c) (s b d) (s c d) 0 = 0) :
    ∃ a b c d, a ∈ N ∧ b ∈ N ∧ c ∈ N ∧ d ∈ N ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s a b = t ∧ s a c = t := by
  classical
  have somePair : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ s a b = t := by
    by_contra! none
    obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := pick4 h
    have e := zero a ha b hb c hc d hd
    rw [(two a c ac).resolve_right (none a ha c hc ac),
        (two a d ad).resolve_right (none a ha d hd ad),
        (two b c bc).resolve_right (none b hb c hc bc),
        (two b d bd).resolve_right (none b hb d hd bd)] at e
    exact matching pos lt (two a b ab) (two c d cd) e
  obtain ⟨a,ha,b,hb,ab,e⟩ := somePair
  have size : 1 < ((N.erase a).erase b).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩),card_erase_of_mem ha]; omega
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp size
  simp only [mem_erase] at hc hd
  have ca := hc.2.1
  have cb := hc.1
  have da := hd.2.1
  have db := hd.1
  have mc := hc.2.2
  have md := hd.2.2
  have f : s b a = t := (sym _ _).trans e
  rcases two a c ca.symm with u|u
  · rcases two a d da.symm with v|v
    · rcases two b c cb.symm with w|w
      · rcases two b d db.symm with z|z
        · have bad := zero a ha b hb c mc d md
          rw [u,v,w,z] at bad
          exact (matching pos lt (two a b ab) (two c d cd) bad).elim
        exact ⟨b,a,d,c,hb,ha,md,mc,ab.symm,db.symm,cb.symm,da.symm,ca.symm,cd.symm,f,z⟩
      exact ⟨b,a,c,d,hb,ha,mc,md,ab.symm,cb.symm,db.symm,ca.symm,da.symm,cd,f,w⟩
    exact ⟨a,b,d,c,ha,hb,md,mc,ab,da.symm,ca.symm,db.symm,cb.symm,cd.symm,e,v⟩
  exact ⟨a,b,c,d,ha,hb,mc,md,ab,ca.symm,da.symm,cb.symm,db.symm,cd,e,u⟩

end BorsukLocal

namespace BorsukLocal
open Finset Matrix

variable {V : Type} {t : ℝ} {s : V → V → ℝ}
  (pos : 0 < t) (lt : t < 1) (diag : ∀ u, s u u = 1)
  (sym : ∀ u v, s u v = s v u) (two : ∀ u v, u ≠ v → s u v = 0 ∨ s u v = t)

include pos lt diag sym two

/-- A diameter neighbor a that is close to two other diameter neighbors
can have no diameter neighbor outside the original star except its center. -/
lemma low3 (h : ∀ x (y : Fin 4 → V),
    (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)).det = 0)
    (S : Finset V) (ne : S.Nonempty) :
    ∃ a ∈ S, (S.filter fun y => s a y = 0).card ≤ 3 := by
  classical
  by_contra! big
  obtain ⟨x,hx⟩ := ne
  let N := S.filter fun y => s x y = 0
  have zero (a) (ha : a ∈ N) (b) (hb : b ∈ N) (c) (hc : c ∈ N) (d) (hd : d ∈ N) :
      quad (s a b) (s a c) (s a d) (s b c) (s b d) (s c d) 0 = 0 := by
    have g := cell s diag sym h x a b c d (mem_filter.mp ha).2
      (mem_filter.mp hb).2 (mem_filter.mp hc).2
    rwa [(mem_filter.mp hd).2] at g
  obtain ⟨a,b,c,d,ha,hb,hc,hd,_,_,ad,bc,bd,cd,ab,ac⟩ := fork3 pos lt sym two (big x hx) zero
  have xa := (mem_filter.mp ha).2
  have xb := (mem_filter.mp hb).2
  have xc := (mem_filter.mp hc).2
  have subset (y : V) (hy : y ∈ S) (ay : s a y = 0) (yx : y ≠ x) : y ∈ N := by
    refine mem_filter.mpr ⟨hy,?_⟩
    rcases two x y yx.symm with r|r
    · exact r
    have by' : b ≠ y := by intro e; rw [e,ay] at ab; exact pos.ne ab
    have cy : c ≠ y := by intro e; rw [e,ay] at ac; exact pos.ne ac
    have f := zero a ha b hb c hc d hd
    have g := cell s diag sym h x a b c y xa xb xc
    rw [ab,ac] at f
    rw [ab,ac,ay,r] at g
    exact (outside3 t lt (two _ _ ad) (two _ _ bc) (two _ _ bd) (two _ _ cd)
      (two _ _ by') (two _ _ cy) f g).elim
  let K := (S.filter fun y => s a y = 0).erase x
  have sz : 2 < K.card := by
    have hy := big a (mem_filter.mp ha).1
    unfold K
    rw [card_erase_of_mem (mem_filter.mpr ⟨hx,(sym a x).trans xa⟩)]
    omega
  have sub (u) (hu : u ∈ K) : u ∈ N ∧ s a u = 0 ∧ b ≠ u := by
    simp only [K,mem_erase,mem_filter] at hu
    refine ⟨subset u hu.2.1 hu.2.2 hu.1,hu.2.2,?_⟩
    intro e
    rw [e,hu.2.2] at ab
    exact pos.ne ab
  have edge (u v w : V) (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : s u v = 0 := by
    rcases two u v uv with r|r
    · exact r
    obtain ⟨nu,au,bu⟩ := sub u hu
    obtain ⟨nv,av,bv⟩ := sub v hv
    obtain ⟨nw,aw,_⟩ := sub w hw
    have f := zero a ha u nu v nv w nw
    have g := zero a ha b hb u nu v nv
    rw [au,av,aw,r] at f
    rw [ab,au,av,r] at g
    exact (common3 t lt (two _ _ uw) (two _ _ vw) (two _ _ bu) (two _ _ bv) f g).elim
  obtain ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩ := two_lt_card_iff.mp sz
  have f := zero a ha u (sub _ hu).1 v (sub _ hv).1 w (sub _ hw).1
  rw [(sub _ hu).2.1,(sub _ hv).2.1,(sub _ hw).2.1,
    edge u v w hu hv hw uv uw vw,edge u w v hu hw hv uw uv vw.symm,
    edge v w u hv hw hu vw uv.symm uw.symm] at f
  norm_num [quad,minor3] at f

end BorsukLocal

namespace BorsukLocal
open Finset Matrix

lemma low2 {V : Type} {t : ℝ} {s : V → V → ℝ}
    (pos : 0 < t) (lt : t < 1) (diag : ∀ u, s u u = 1)
    (sym : ∀ u v, s u v = s v u) (two : ∀ u v, u ≠ v → s u v = 0 ∨ s u v = t)
    (h : ∀ x (y : Fin 3 → V),
      (Matrix.of fun i j => 1 - s x (y i) - s x (y j) + s (y i) (y j)).det = 0)
    (S : Finset V) (ne : S.Nonempty) :
    ∃ a ∈ S, (S.filter fun y => s a y = 0).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨x,hx⟩ := ne
  let N := S.filter fun y => s x y = 0
  obtain ⟨a,ha,b,hb,c,hc,ac,bc,ab⟩ :
      ∃ a ∈ N, ∃ b ∈ N, ∃ c ∈ N, a ≠ c ∧ b ≠ c ∧ s a b = t := by
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (big x hx)
    rcases two a b ab with u|u
    · rcases two a c ac with v|v
      · have f := face s diag sym h x a b c (mem_filter.mp ha).2 (mem_filter.mp hb).2
        rw [u,v,(mem_filter.mp hc).2] at f
        exact (pair2 pos lt (two _ _ bc) f).elim
      exact ⟨a,ha,c,hc,b,hb,ab,bc.symm,v⟩
    exact ⟨a,ha,b,hb,c,hc,ac,bc,u⟩
  have xa := (mem_filter.mp ha).2
  have xb := (mem_filter.mp hb).2
  let K := (S.filter fun y => s a y = 0).erase x
  have sz : 1 < K.card := by
    have hy := big a (mem_filter.mp ha).1
    unfold K
    rw [card_erase_of_mem (mem_filter.mpr ⟨hx,(sym a x).trans xa⟩)]
    omega
  have sub (u) (hu : u ∈ K) : s x u = 0 ∧ s a u = 0 := by
    simp only [K,mem_erase,mem_filter] at hu
    refine ⟨?_,hu.2.2⟩
    rcases two x u hu.1.symm with r|r
    · exact r
    have bu : b ≠ u := by intro e; rw [e,hu.2.2] at ab; exact pos.ne ab
    have f := face s diag sym h x a b c xa xb
    have g := face s diag sym h x a b u xa xb
    rw [ab,(mem_filter.mp hc).2] at f
    rw [ab,hu.2.2,r] at g
    exact (outside2 t lt (two _ _ ac) (two _ _ bc) (two _ _ bu) f g).elim
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp sz
  have f := face s diag sym h x a u v xa (sub u hu).1
  rw [(sub u hu).2,(sub v hv).2,(sub v hv).1] at f
  exact pair2 pos lt (two u v uv) f

end BorsukLocal

namespace BorsukLocal
open Finset

-- The greedy extension follows the strategy of @zxcipo753, coloring_on_of_degen.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/reductions/opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1.lean
lemma greedy {V : Type} {d : ℕ} {s : V → V → ℝ}
    (diag : ∀ x, s x x = 1) (sym : ∀ x y, s x y = s y x)
    (low : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, (S.filter fun y => s x y = 0).card ≤ d)
    (S : Finset V) :
    ∃ c : V → Fin (d+1), ∀ x ∈ S, ∀ y ∈ S, s x y = 0 → c x ≠ c y := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨v,hv,deg⟩ := low S ne
    obtain ⟨c,hc⟩ := ih (S.erase v) (erase_ssubset hv)
    let used := (S.filter fun y => s v y = 0).image c
    have free : ∃ k, k ∉ used := by
      by_contra! all
      have bound : (univ : Finset (Fin (d+1))).card ≤ d :=
        (card_le_card (show univ ⊆ used from fun k _ => all k)).trans
          (card_image_le.trans deg)
      simp at bound
    obtain ⟨k,hk⟩ := free
    have avoid (a) (ha : a ∈ S) (e : s v a = 0) : c a ≠ k :=
      fun eq => hk (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩,eq⟩)
    refine ⟨Function.update c v k,?_⟩
    intro x hx y hy e
    by_cases xv : x = v
    · subst x
      have yv : y ≠ v := by intro eq; rw [eq,diag] at e; exact one_ne_zero e
      rw [Function.update_self,Function.update_of_ne yv]
      exact (avoid _ hy e).symm
    rw [Function.update_of_ne xv]
    by_cases yv : y = v
    · subst y
      rw [Function.update_self]
      exact avoid _ hx ((sym v x).trans e)
    rw [Function.update_of_ne yv]
    exact hc _ (mem_erase.mpr ⟨xv,hx⟩) _ (mem_erase.mpr ⟨yv,hy⟩) e

/-- No cardinality or nonemptiness restriction is required. -/
lemma paint (d : ℕ) (dim : d = 2 ∨ d = 3) (X : Finset (EuclideanSpace ℝ (Fin d)))
    (a b : ℝ) (ha : 0 < a) (ab : a < b)
    (distances : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ c : X → Fin (d+1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y := by
  let s : X → X → ℝ := fun x y => 1 - dist x.val y.val ^ 2 / b^2
  let t := 1 - a^2/b^2
  have hb := ha.trans ab
  have b2 : 0 < b^2 := by positivity
  have pos : 0 < t := sub_pos.mpr ((div_lt_one b2).mpr (by nlinarith))
  have lt : t < 1 := sub_lt_self _ (by positivity)
  have diag (x) : s x x = 1 := by simp [s]
  have sym (x y) : s x y = s y x := by unfold s; rw [dist_comm]
  have far (x y : X) (e : dist x.val y.val = b) : s x y = 0 := by
    unfold s
    rw [e,div_self b2.ne',sub_self]
  have two (x y : X) (xy : x ≠ y) : s x y = 0 ∨ s x y = t := by
    rcases distances x x.property y y.property (fun h => xy (Subtype.ext h)) with e|e
    · right
      unfold s t
      rw [e]
    exact Or.inl (far x y e)
  have low : ∀ S : Finset X, S.Nonempty → ∃ x ∈ S, (S.filter fun y => s x y = 0).card ≤ d := by
    rcases dim with rfl|rfl
    · exact low2 pos lt diag sym two (singular (by decide : 2 < 3) Subtype.val b s (fun _ _ => rfl))
    · exact low3 pos lt diag sym two (singular (by decide : 3 < 4) Subtype.val b s (fun _ _ => rfl))
  obtain ⟨c,hc⟩ := greedy diag sym low univ
  exact ⟨c,fun x y e => hc x (mem_univ _) y (mem_univ _) (far x y e)⟩

end BorsukLocal

theorem OMA.solution : OMA.R_arxiv_2511_03668_R3.H1 := by
  intro d dim X _ _ a b ha ab h
  exact BorsukLocal.paint d dim X a b ha ab h

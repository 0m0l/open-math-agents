import OMAReductions.R_oeis_a302334_R2

/-! The second centered binomial score transfers two finite differences to the averaging weights. Its squared mean gives a uniform curvature bound, including the exceptional small prime indices via a geometric envelope. Credit: @vubui. The shift factorization was previously recorded on the problem board by @perturbedmuffin. -/

noncomputable section

/-! Binomial averaging and the first two centered binomial score identities. -/


namespace SmoothingKernel
open Finset

def T (f : ℕ → ℝ) (k : ℕ) := (f k + f (k+1))/2
def U (f : ℕ → ℝ) (k : ℕ) := (f k - f (k+1))/2
def mean : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => mean m (T f)

lemma linear (m : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    mean m (fun k => a*f k + b*g k) = a*mean m f + b*mean m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [mean]
    convert ih (T f) (T g) using 2
    funext k
    simp only [T]
    ring

lemma plus (m : ℕ) (f g : ℕ → ℝ) :
    mean m (fun k => f k + g k) = mean m f + mean m g := by
  simpa using linear m 1 1 f g

lemma positive (m : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : 0 ≤ mean m f := by
  induction m generalizing f with
  | zero => exact hf 0
  | succ m ih => exact ih (T f) (fun k => by unfold T; positivity [hf k, hf (k+1)])

lemma constant (m : ℕ) (c : ℝ) : mean m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have same : T (fun _ => c) = fun _ => c := by funext k; unfold T; ring
    rw [mean, same, ih]

def first (m : ℕ) (f : ℕ → ℝ) (k : ℕ) := ((m:ℝ)-2*k)*f k
def second (m : ℕ) (f : ℕ → ℝ) (k : ℕ) := (((m:ℝ)-2*k)^2-m)*f k

lemma commutes (f : ℕ → ℝ) : U (T f) = T (U f) := by
  funext k
  simp only [T,U]
  ring

lemma first_step (m : ℕ) (f : ℕ → ℝ) :
    mean (m+1) (first (m+1) f) = mean m (first m (T f)) + mean m (U f) := by
  rw [← plus]
  apply congrArg (mean m)
  funext k
  simp only [T,U,first,Nat.cast_add,Nat.cast_one]
  ring

lemma first_identity (m : ℕ) (f : ℕ → ℝ) :
    mean (m+1) (first (m+1) f) = (m+1)*mean m (U f) := by
  induction m generalizing f with
  | zero => simp [mean, first, T, U]; ring
  | succ m ih =>
    rw [first_step, ih, commutes]
    simp only [mean, Nat.cast_add, Nat.cast_one]
    ring

lemma second_step (m : ℕ) (f : ℕ → ℝ) :
    mean (m+1) (second (m+1) f) =
    mean m (second m (T f)) + 2*mean m (first m (U f)) := by
  calc
    _ = mean m (fun k => 1*second m (T f) k + 2*first m (U f) k) := by
      apply congrArg (mean m)
      funext k
      simp only [second,first,T,U,Nat.cast_add,Nat.cast_one]
      ring
    _ = _ := by rw [linear]; ring

theorem second_identity (m : ℕ) (f : ℕ → ℝ) :
    mean (m+2) (second (m+2) f) = (m+2)*(m+1)*mean m (U (U f)) := by
  induction m generalizing f with
  | zero => simp [mean, second, T, U]; ring
  | succ m ih =>
    rw [show m+1+2 = (m+2)+1 by omega, second_step, ih, first_identity (m+1)]
    rw [commutes, commutes]
    simp only [mean, Nat.cast_add, Nat.cast_one]
    ring

lemma cauchy (m : ℕ) (f g : ℕ → ℝ) :
    (mean m (fun k => f k*g k))^2 ≤
      mean m (fun k => (f k)^2) * mean m (fun k => (g k)^2) := by
  have quad (x : ℝ) : 0 ≤ mean m (fun k => (f k)^2)*(x*x) +
      (2*mean m (fun k => f k*g k))*x + mean m (fun k => (g k)^2) := by
    have pos := positive m (fun k => (x*f k + g k)^2) (fun _ => sq_nonneg _)
    have eqf : (fun k => (x*f k + g k)^2) =
        (fun k => (x*x)*(f k)^2+(2*x)*(f k*g k)+(g k)^2) := by funext k; ring
    rw [eqf, plus, linear] at pos
    linarith
  have h := discrim_le_zero quad
  unfold discrim at h
  nlinarith

lemma second_moment (m : ℕ) :
    mean (m+2) (fun k => ((((m+2:ℕ):ℝ)-2*k)^2-(m+2))^2) = 2*(m+2)*(m+1) := by
  let z (k : ℕ) := (((m+2:ℕ):ℝ)-2*k)^2-(m+2)
  have eqf : second (m+2) z = fun k => (z k)^2 := by
    funext k
    simp [second,z,pow_two,Nat.cast_add]
  have diff : U (U z) = fun _ => 2 := by
    funext k
    simp only [U,z,Nat.cast_add,Nat.cast_one]
    ring
  have h := second_identity m z
  rw [eqf, diff, constant] at h
  change mean (m+2) (fun k => (z k)^2) = _
  linarith

lemma choose_step (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (n+2), ((n+1).choose k:ℝ)*f k) =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*(f k+f (k+1)) := by
  have shift := sum_range_succ' (fun k => (n.choose k:ℝ)*f k) (n+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n+1)] at shift
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at shift
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ,Nat.cast_add,
    add_mul,mul_add,sum_add_distrib]
  linarith

lemma mean_eq (m : ℕ) (f : ℕ → ℝ) :
    mean m f = (∑ k ∈ range (m+1), (m.choose k:ℝ)*f k) / 2^m := by
  induction m generalizing f with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean, ih, choose_step, pow_succ]
    simp only [T,← mul_div_assoc,← sum_div]
    ring

lemma on_range (m : ℕ) (f g : ℕ → ℝ) (h : ∀ k ≤ m, f k = g k) :
    mean m f = mean m g := by
  rw [mean_eq, mean_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range_succ_iff.mp hi)]

lemma monotone_mean (m : ℕ) (f g : ℕ → ℝ) (h : ∀ k ≤ m, f k ≤ g k) :
    mean m f ≤ mean m g := by
  rw [mean_eq, mean_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range_succ_iff.mp hi)) (by positivity)

lemma times (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean m (fun k => c*f k) = c*mean m f := by
  simpa using linear m c 0 f (fun _ => 0)

lemma abs_mean (m : ℕ) (f : ℕ → ℝ) : |mean m f| ≤ mean m (fun k => |f k|) := by
  rw [abs_le]
  constructor
  · have h := monotone_mean m (fun k => (-1)*|f k|) f (fun k _ => by simpa using neg_abs_le (f k))
    rw [times m (-1) (fun k => |f k|)] at h
    simpa only [neg_one_mul] using h
  · exact monotone_mean m f _ (fun k _ => le_abs_self _)

lemma reflect_mean (m : ℕ) (f : ℕ → ℝ) :
    mean m (fun k => f (m-k)) = mean m f := by
  rw [mean_eq,mean_eq]
  congr 1
  calc
    _ = ∑ i ∈ range (m+1), (m.choose (m-i):ℝ)*f (m-i) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.choose_symm (mem_range_succ_iff.mp hi)]
    _ = _ := by simpa using sum_range_reflect (fun i => (m.choose i:ℝ)*f i) (m+1)

lemma weighted_center (m : ℕ) (w : ℕ → ℝ) (hs : ∀ k ≤ m, w (m-k) = w k) :
    mean m (fun k => (k:ℝ)*w k) = (m:ℝ)/2*mean m w := by
  have h := reflect_mean m (fun k => (k:ℝ)*w k)
  have reflected := on_range m (fun k => ((m-k:ℕ):ℝ)*w (m-k))
    (fun k => (m:ℝ)*w k + (-1)*((k:ℝ)*w k)) (by
      intro k hk
      rw [Nat.cast_sub hk, hs k hk]
      ring)
  rw [linear] at reflected
  linarith

lemma geometric (m : ℕ) (v : ℝ) :
    mean m (fun k => v^k) = ((1+v)/2)^m := by
  induction m with
  | zero => simp [mean]
  | succ m ih =>
    have step : T (fun k : ℕ => v^k) = fun k => ((1+v)/2)*v^k := by
      funext k
      rw [T,pow_succ]
      ring
    rw [mean,step,times,ih,pow_succ]
    ring

lemma product_bound (m : ℕ) (f g : ℕ → ℝ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : mean m (fun k => (f k)^2) ≤ A^2)
    (hg : mean m (fun k => (g k)^2) ≤ B^2) :
    |mean m (fun k => f k*g k)| ≤ A*B := by
  have non := positive m (fun k => (g k)^2) (fun _ => sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp
  rw [sq_abs,mul_pow]
  exact (cauchy m f g).trans (mul_le_mul hf hg non (sq_nonneg _))

def score (M k : ℕ) : ℝ := ((M:ℝ)-2*k)^2-M

lemma energy (M : ℕ) (hM : 9 ≤ M) :
    mean M (fun k => |score M k|^2) ≤ (3*((M:ℝ)-1)/2)^2 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m+2 := ⟨M-2,by omega⟩
  simp only [sq_abs,score, Nat.cast_add, Nat.cast_ofNat]
  have h := second_moment m
  push_cast at h
  rw [h]
  have hm : (7:ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ (m:ℝ)+1 by positivity)]

lemma abs_score_mass (M : ℕ) (hM : 9 ≤ M) :
    mean M (fun k => |score M k|) ≤ 3*((M:ℝ)-1)/2 := by
  have hA : 0 ≤ 3*((M:ℝ)-1)/2 := by
    have : (9:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have b := product_bound M (fun k => |score M k|) (fun _ => 1)
    (3*((M:ℝ)-1)/2) 1 hA (by norm_num) (energy M hM) (by simp [constant])
  simpa using (le_abs_self _).trans b

lemma geometric_score_mass (n : ℕ) (hn : 5 ≤ n) :
    mean (2*n) (fun k => |score (2*n) k| * (1/2:ℝ)^k) ≤
      (3*((2*n:ℕ):ℝ)-3)/2*(5/8:ℝ)^n := by
  have hM : 9 ≤ 2*n := by omega
  have hA : 0 ≤ 3*(((2*n:ℕ):ℝ)-1)/2 := by
    have : (9:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast hM
    linarith
  have g2 : mean (2*n) (fun k : ℕ => ((1/2:ℝ)^k)^2) ≤ ((5/8:ℝ)^n)^2 := by
    have form : (fun k : ℕ => ((1/2:ℝ)^k)^2) = fun k => (1/4:ℝ)^k := by
      funext k
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [form,geometric,← pow_mul, Nat.mul_comm n 2]
    norm_num
  have b := product_bound (2*n) (fun k => |score (2*n) k|) (fun k => (1/2:ℝ)^k)
    (3*(((2*n:ℕ):ℝ)-1)/2) ((5/8:ℝ)^n) hA (by positivity) (energy _ hM) g2
  calc
    _ ≤ _ := (le_abs_self _).trans b
    _ = _ := by ring

end SmoothingKernel

/-! Effective curvature estimate for binomial averages with an affine and geometric error. -/

namespace SmoothingKernel

lemma score_reflection (M k : ℕ) (hk : k ≤ M) : score M (M-k) = score M k := by
  unfold score
  rw [Nat.cast_sub hk]
  ring

lemma residual_score (n s : ℕ) (hn : 5 ≤ n) (hs : s ≤ 2) (r : ℕ → ℝ)
    (bound : ∀ k, |r k| ≤ ((k:ℝ)+1)/4 + 120*2^19*(1/2:ℝ)^k) :
    |mean (2*n) (fun k => score (2*n) k * r (k+s))| ≤
    (3*((2*n:ℕ):ℝ)-3)/2*(((n:ℝ)+3)/4 + 120*2^19*(5/8:ℝ)^n) := by
  let M := 2*n
  let w (k : ℕ) := |score M k|
  let B : ℝ := 3*((M:ℝ)-1)/2
  let C : ℝ := 120*2^19
  have hM : 9 ≤ M := by dsimp [M]; omega
  have b0 : 0 ≤ B := by
    have : (9:ℝ) ≤ M := by exact_mod_cast hM
    dsimp [B]
    linarith
  have mass : mean M w ≤ B := abs_score_mass M hM
  have geom : mean M (fun k => w k * (1/2:ℝ)^k) ≤ B*(5/8:ℝ)^n := by
    calc
      _ ≤ (3*((M:ℕ):ℝ)-3)/2*(5/8:ℝ)^n := geometric_score_mass n hn
      _ = _ := by dsimp [B]; ring
  have mid : mean M (fun k => (k:ℝ)*w k) = (n:ℝ)*mean M w := by
    have mid := weighted_center M w (fun k hk => congrArg abs (score_reflection M k hk))
    dsimp [M] at mid ⊢
    push_cast at mid
    linarith
  have small (k : ℕ) : |r (k+s)| ≤ ((k:ℝ)+3)/4+C*(1/2:ℝ)^k := by
    have h := bound (k+s)
    push_cast at h
    have ps : (1/2:ℝ)^(k+s) ≤ (1/2:ℝ)^k := by
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have cs : (s:ℝ) ≤ 2 := by exact_mod_cast hs
    exact h.trans (add_le_add (by linarith) (mul_le_mul_of_nonneg_left ps (by positivity)))
  have avgbound : |mean M (fun k => score M k*r (k+s))| ≤
      mean M (fun k => w k*(((k:ℝ)+3)/4+C*(1/2:ℝ)^k)) := by
    apply (abs_mean M _).trans
    apply monotone_mean
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (small k) (abs_nonneg _)
  have avgeq : mean M (fun k => w k*(((k:ℝ)+3)/4+C*(1/2:ℝ)^k)) =
      ((n:ℝ)+3)/4*mean M w + C*mean M (fun k => w k*(1/2:ℝ)^k) := by
    calc
      _ = mean M (fun k => (1/4)*((k:ℝ)*w k)+(3/4)*w k+C*(w k*(1/2:ℝ)^k)) := by
        apply congrArg (mean M)
        funext k
        ring
      _ = _ := by rw [plus,linear,times,mid]; ring
  rw [avgeq] at avgbound
  calc
    _ ≤ ((n:ℝ)+3)/4*B + C*(B*(5/8:ℝ)^n) :=
      avgbound.trans (add_le_add (mul_le_mul_of_nonneg_left mass (by positivity))
        (mul_le_mul_of_nonneg_left geom (by dsimp [C]; positivity)))
    _ = _ := by dsimp [M,B,C]; ring

lemma transfer (m : ℕ) (f : ℕ → ℝ) :
    4*mean (m+2) (second (m+2) f) =
      ((m:ℝ)+2)*(m+1)*mean m (fun k => f (k+2)-2*f (k+1)+f k) := by
  have same : (fun k => f (k+2)-2*f (k+1)+f k) = fun k => 4*U (U f) k := by
    funext k
    simp only [U]
    ring
  rw [same,times,second_identity]
  ring

lemma geometric_cutoff (n : ℕ) (hn : 48 ≤ n) : (2:ℝ)^19 * (5/8:ℝ)^n ≤ 1/256 := by
  have low : (5/8:ℝ)^n ≤ (5/8:ℝ)^48 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc
    _ ≤ (2:ℝ)^19 * (5/8:ℝ)^48 := mul_le_mul_of_nonneg_left low (by positivity)
    _ ≤ 1/256 := by norm_num

lemma residual_curvature (n s : ℕ) (hn : 48 ≤ n) (hs : s ≤ 2) (r : ℕ → ℝ)
    (bound : ∀ k, |r k| ≤ ((k:ℝ)+1)/4+120*2^19*(1/2:ℝ)^k) :
    |mean (2*n-2) (fun k => r (k+s+2)-2*r (k+s+1)+r (k+s))| ≤ 9/10 := by
  let m := 2*n-2
  have hm : m+2 = 2*n := by dsimp [m]; omega
  have hm' : (m:ℝ)+2 = 2*(n:ℝ) := by exact_mod_cast hm
  have htr := transfer m (fun k => r (k+s))
  simp only [show ∀ k : ℕ, k+2+s = k+s+2 by omega, show ∀ k : ℕ, k+1+s = k+s+1 by omega] at htr
  rw [hm] at htr
  have absTr := congrArg abs htr
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ)),
      abs_of_nonneg (show 0 ≤ ((m:ℝ)+2)*(m+1) by positivity)] at absTr
  have raw := residual_score n s (by omega) hs r bound
  have geo := geometric_cutoff n hn
  have nr : (48:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 ≤ 3*((2*n:ℕ):ℝ)-3 := by push_cast; linarith
  have rhs : (((n:ℝ)+3)/4 + 120*2^19*(5/8:ℝ)^n) ≤ ((n:ℝ)+3)/4+120/256 := by linarith
  have upper := raw.trans (mul_le_mul_of_nonneg_left rhs (by positivity))
  change |mean (2*n) (second (2*n) (fun k => r (k+s)))| ≤ _ at upper
  push_cast at upper
  have fac : (m:ℝ)+1 = 2*(n:ℝ)-1 := by linarith
  rw [hm',fac] at absTr
  change |mean m (fun k => r (k+s+2) - 2*r (k+s+1) + r (k+s))| ≤ _
  have factor_pos : 0 < 2*(n:ℝ)*(2*n-1) := mul_pos (by linarith) (by linarith)
  apply (le_of_mul_le_mul_left _ factor_pos)
  rw [← absTr]
  calc
    _ ≤ 4*((3*(2*(n:ℝ))-3)/2*(((n:ℝ)+3)/4+120/256)) := by linarith
    _ ≤ _ := by
      have left : 0 ≤ 2*(n:ℝ)-1 := by linarith
      have right : 0 ≤ 2*(n:ℝ)*(9/10)-6*(((n:ℝ)+3)/4+120/256) := by linarith
      nlinarith only [mul_nonneg left right]

end SmoothingKernel

namespace SmoothingKernel

def delta (f : ℕ → ℝ) (s k : ℕ) := f (k+s+2)-2*f (k+s+1)+f (k+s)

lemma binomial_curvature (m : ℕ) (f : ℕ → ℝ) :
    16*(mean (m+4) f - 2*mean (m+2) f + mean m f) =
      9*mean m (delta f 0)+6*mean m (delta f 1)+mean m (delta f 2) := by
  let F := T (T (T (T f)))
  let G := T (T f)
  change 16*(mean m F-2*mean m G+mean m f) = _
  have h : (fun k => (16*F k+(-32)*G k)+16*f k) =
      fun k => (9*delta f 0 k+6*delta f 1 k)+delta f 2 k := by
    funext k
    simp only [F,G,T,delta,Nat.add_zero]
    ring
  have eqn := congrArg (mean m) h
  rw [plus,linear,times,plus,linear] at eqn
  linarith

theorem smooth_averages : OMA.R_oeis_a302334_R2.H2 := by
  intro f g hg hclose
  dsimp only
  intro n hn
  let m := 2*n-2
  let r (k : ℕ) := f k-g k
  have hs (s : ℕ) : |mean m (delta g s)| ≤ 1/10 := by
    calc
      _ ≤ mean m (fun k => |delta g s k|) := abs_mean _ _
      _ ≤ mean m (fun _ => 1/10) := monotone_mean _ _ _ (fun k _ => hg (k+s))
      _ = _ := constant _ _
  have total (s : ℕ) (hs' : s ≤ 2) : |mean m (delta f s)| ≤ 1 := by
    have er : |mean m (delta r s)| ≤ 9/10 := residual_curvature n s hn hs' r hclose
    have add : delta f s = fun k => delta g s k + delta r s k := by
      funext k
      simp only [delta,r]
      ring
    rw [add,plus]
    exact (abs_add_le ..).trans (by linarith [hs s])
  have b := binomial_curvature m f
  have b0 := (abs_le.mp (total 0 (by decide)))
  have b1 := (abs_le.mp (total 1 (by decide)))
  have b2 := (abs_le.mp (total 2 (by decide)))
  have result : |mean (m+4) f-2*mean (m+2) f+mean m f| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [b0.1,b0.2,b1.1,b1.2,b2.1,b2.2]
  have m4 : 2*(n+2)-2 = m+4 := by dsimp [m]; omega
  have m2 : 2*(n+1)-2 = m+2 := by dsimp [m]; omega
  simp only [mean_eq] at result
  simpa only [m4,m2] using result

end SmoothingKernel

theorem OMA.solution : OMA.R_oeis_a302334_R2.H2 := SmoothingKernel.smooth_averages

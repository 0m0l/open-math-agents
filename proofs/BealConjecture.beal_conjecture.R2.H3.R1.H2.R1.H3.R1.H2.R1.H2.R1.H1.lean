import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- KNOWN. The cubic Thue equation for the pure cubic field of discriminant -108.
namespace CubicUnit

structure T where
  a : ℤ
  b : ℤ
  c : ℤ

def I : T := ⟨1,0,0⟩
def E : T := ⟨-1,1,0⟩
def F : T := ⟨1,1,1⟩
def mul (x y : T) : T :=
  ⟨x.a*y.a + 2*(x.b*y.c+x.c*y.b), x.a*y.b+x.b*y.a+2*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a⟩
def N (x : T) := x.a^3 + 2*x.b^3 + 4*x.c^3 - 6*x.a*x.b*x.c
def V (t : ℝ) (x : T) := x.a + x.b*t + x.c*t^2

lemma assoc (x y z : T) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, T.mk.injEq]
  constructor <;> [ring; constructor <;> ring]

lemma leftI (x : T) : mul I x = x := by simp [mul,I]
lemma rightI (x : T) : mul x I = x := by simp [mul,I]

def pw (x : T) : ℕ → T
  | 0 => I
  | n+1 => mul x (pw x n)

lemma addpw (x : T) (n m : ℕ) : pw x (n+m) = mul (pw x n) (pw x m) := by
  induction n with
  | zero => simp [pw,leftI]
  | succ n ih => rw [Nat.succ_add,pw,ih,pw,assoc]

lemma valmul {t : ℝ} (ht : t^3 = 2) (x y : T) :
    V t (mul x y) = V t x * V t y := by
  unfold V mul
  push_cast
  linear_combination -(x.b*y.c+x.c*y.b+x.c*y.c*t)*ht

lemma normmul (x y : T) : N (mul x y) = N x * N y := by
  unfold N mul
  dsimp
  ring

noncomputable def Q (a b c : ℝ) := ((a-b)^2+(b-c)^2+(c-a)^2)/2

lemma normval {t : ℝ} (ht : t^3 = 2) (x : T) :
    V t x * Q x.a (x.b*t) (x.c*t^2) = N x := by
  unfold V Q N
  push_cast
  linear_combination ((x.b:ℝ)^3 + (x.c:ℝ)^3*(t^3+2)-3*x.a*x.b*x.c)*ht

lemma bound {a b c t : ℝ} {k : ℤ} (h : a = k*t) (ht : 1 ≤ t)
    (hl : 1 ≤ a+b+c) (hu : a+b+c < 4) (hq : Q a b c ≤ 1) :
    0 ≤ k ∧ k ≤ 1 := by
  unfold Q at hq
  have hs : (3*a-(a+b+c))^2 ≤ 4 := by nlinarith [sq_nonneg (b-c)]
  constructor
  · by_contra! hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : a ≤ -1 := by nlinarith
    nlinarith
  · by_contra! hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have : 2 ≤ a := by nlinarith
    nlinarith

lemma small {t : ℝ} (ht : t^3 = 2) (ht1 : 1 < t) (ht2 : t ≤ 13/10)
    (x : T) (hn : N x = 1) (hl : 1 ≤ V t x) (hu : V t x < V t F) : x = I := by
  obtain ⟨a,b,c⟩ := x
  have h := normval ht (T.mk a b c)
  rw [hn,Int.cast_one] at h
  have hq : Q a (b*t) (c*t^2) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < V t ⟨a,b,c⟩)
    rw [h,mul_one]
    exact hl
  simp [V,F] at hl hu
  have hu' : (a:ℝ)+b*t+c*t^2 < 4 := by nlinarith
  have ha := bound (k:=a) (t:=1) (by simp) le_rfl hl hu' hq
  have hb := bound (k:=b) (t:=t) (b:=c*t^2) (c:=a) rfl ht1.le
    (by linarith) (by linarith) (by unfold Q at *; linarith)
  have hc := bound (k:=c) (t:=t^2) (b:=a) (c:=b*t) rfl (by nlinarith)
    (by linarith) (by linarith) (by unfold Q at *; linarith)
  obtain ⟨ha1,ha2⟩ := ha
  obtain ⟨hb1,hb2⟩ := hb
  obtain ⟨hc1,hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    simp [N,I] at hn hu ⊢


lemma classify (x : T) (hn : N x = 1) : (∃ n, x = pw E n) ∨ (∃ n, x = pw F n) := by
  obtain ⟨t,⟨ht0,ht2⟩,ht⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 13/10 by norm_num)
    (f:=fun z => z^3) (by fun_prop) (show (2:ℝ) ∈ Set.Icc (1^3) ((13/10)^3) by norm_num)
  change t^3 = 2 at ht
  have ht1 : 1 < t := lt_of_le_of_ne ht0 (by intro h; rw [← h] at ht; norm_num at ht)
  have hf : 1 < V t F := by simp [V,F]; nlinarith
  have he : 0 < V t E := by simp [V,E]; linarith
  have hfe : V t F * V t E = 1 := by
    rw [← valmul ht, show mul F E = I from rfl]
    simp [V,I]
  have hp : 0 < V t x := by
    have h := normval ht x
    rw [hn,Int.cast_one] at h
    by_contra! h'
    have hq : 0 ≤ Q x.a (x.b*t) (x.c*t^2) := by unfold Q; positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hq]
  rcases le_or_gt 1 (V t x) with hx|hx
  · right
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (V t x) hf
    clear hp
    induction n generalizing x with
    | zero => simp at hn'; linarith
    | succ n ih =>
      by_cases h : V t x < V t F
      · exact ⟨0, small ht ht1 ht2 x hn hx h⟩
      obtain ⟨m,hm⟩ := ih (mul E x) (by rw [normmul,hn]; rfl)
        (by rw [valmul ht]; nlinarith)
        (by rw [valmul ht]; rw [pow_succ] at hn'
            calc
              _ < V t E * (V t F ^ n * V t F) := mul_lt_mul_of_pos_left hn' he
              _ = _ := by linear_combination V t F ^ n * hfe)
      exact ⟨m+1, by rw [pw,← hm,← assoc,show mul F E = I from rfl,leftI]⟩
  · left
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (V t x)⁻¹ hf
    have hh := (inv_lt_iff_one_lt_mul₀ hp).mp hn'
    clear hn' hp
    induction n generalizing x with
    | zero => simp at hh; linarith
    | succ n ih =>
      rw [pow_succ] at hh
      have hu : V t (mul F x) < V t F := by rw [valmul ht]; nlinarith
      have hN : N (mul F x) = 1 := by rw [normmul,hn]; rfl
      suffices ∃ m, mul F x = pw E m by
        obtain ⟨m,hm⟩ := this
        exact ⟨m+1, by rw [pw,← hm,← assoc,show mul E F = I from rfl,leftI]⟩
      rcases le_or_gt 1 (V t (mul F x)) with h|h
      · exact ⟨0, small ht ht1 ht2 _ hN h hu⟩
      exact ih _ hN h (by rw [valmul ht]; linarith)


-- The first nonconstant term survives after division by the exact power of three.
def shift (y : T) (d : ℤ) (x : T) : T :=
  ⟨y.a+d*x.a,y.b+d*x.b,y.c+d*x.c⟩

lemma expand (x y : T) (d : ℤ) (n : ℕ) :
    ∃ z, mul (pw (shift I (3*d) x) n) y =
      shift (shift y (n*(3*d)) (mul x y)) (9*d) z := by
  induction n with
  | zero =>
    refine ⟨⟨0,0,0⟩, ?_⟩
    rw [pw,leftI]; simp [shift]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    rw [pw,assoc,hz]
    refine ⟨shift z d (mul x (shift (shift ⟨0,0,0⟩ n (mul x y)) 3 z)), ?_⟩
    simp only [shift,mul,I,T.mk.injEq,Nat.cast_add,Nat.cast_one]
    constructor <;> [ring; constructor <;> ring]

lemma cube (x : T) (d : ℤ) :
    ∃ z, pw (shift I (3*d) x) 3 = shift I (3*(3*d)) (shift x 3 z) := by
  refine ⟨shift ⟨0,0,0⟩ d (mul x (shift x d (mul x x))), ?_⟩
  simp only [pw,shift,I,mul,T.mk.injEq]
  constructor <;> [ring; constructor <;> ring]

lemma triple (x : T) (n : ℕ) : pw x (3*n) = pw (pw x 3) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, addpw,ih]; rfl

lemma vanish (y : T) (hy : y.c = 0) (n : ℕ) (x : T) (d : ℤ) (hd : d ≠ 0)
    (hx : ¬ 3 ∣ (mul x y).c)
    (h : (mul (pw (shift I (3*d) x) n) y).c = 0) : n = 0 := by
  induction n using Nat.strong_induction_on generalizing x d with
  | h n ih =>
    by_contra hn
    obtain ⟨z,hz⟩ := expand x y d n
    rw [hz] at h
    simp only [shift,hy] at h
    have hv : (n:ℤ)*(mul x y).c + 3*z.c = 0 := by
      apply mul_left_cancel₀ (show 3*d ≠ 0 by exact mul_ne_zero (by decide) hd)
      linear_combination h
    have hn3 : 3 ∣ n := by
      have hh := (show Prime (3:ℤ) by norm_num).dvd_mul.mp
        (show (3:ℤ) ∣ n*(mul x y).c from ⟨-z.c, by linarith⟩)
      exact_mod_cast hh.resolve_right hx
    obtain ⟨m,hm⟩ := hn3
    obtain ⟨w,hw⟩ := cube x d
    have hnew : ¬ 3 ∣ (mul (shift x 3 w) y).c := by
      rw [show (mul (shift x 3 w) y).c = (mul x y).c + 3*(mul w y).c by
        simp only [mul,shift]; ring]
      exact fun hh => hx ((dvd_add_left (dvd_mul_right _ _)).mp hh)
    have h0 := ih m (by omega) (shift x 3 w) (3*d) (mul_ne_zero (by decide) hd) hnew
      (by rw [← hw, ← triple, ← hm]; rw [hz]; simp only [shift,hy]; exact h)
    omega


lemma residue (x y : T) (n : ℕ) (hy : ¬ 3 ∣ y.c)
    (h : (mul (pw (shift I (3*1) x) n) y).c = 0) : False := by
  obtain ⟨z,hz⟩ := expand x y 1 n
  rw [hz] at h
  simp only [shift] at h
  apply hy
  exact ⟨-(n:ℤ)*(mul x y).c - 3*z.c, by linarith⟩

lemma onlyE (n : ℕ) (h : (pw E n).c = 0) : pw E n = I ∨ pw E n = E := by
  have h3 : pw E 3 = shift I (3*1) ⟨0,1,-1⟩ := rfl
  obtain ⟨k,hk⟩ : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3,by omega⟩
  rcases hk with hk|hk|hk
  · rw [hk,triple,h3,← rightI (pw _ k)] at h
    have := vanish I rfl k ⟨0,1,-1⟩ 1 (by decide) (by decide) h
    left
    rw [hk,this]; rfl
  · rw [hk,addpw,triple,h3] at h
    have := vanish E rfl k ⟨0,1,-1⟩ 1 (by decide) (by decide) h
    right
    rw [hk,this]; rfl
  · rw [hk,addpw,triple,h3] at h
    exact (residue _ (pw E 2) k (by decide) h).elim

lemma onlyF (n : ℕ) (h : (pw F n).c = 0) : pw F n = I := by
  have h3 : pw F 3 = shift I (3*1) ⟨6,5,4⟩ := rfl
  obtain ⟨k,hk⟩ : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := ⟨n/3,by omega⟩
  rcases hk with hk|hk|hk
  · rw [hk,triple,h3,← rightI (pw _ k)] at h
    have := vanish I rfl k ⟨6,5,4⟩ 1 (by decide) (by decide) h
    rw [hk,this]; rfl
  · rw [hk,addpw,triple,h3] at h
    exact (residue _ (pw F 1) k (by decide) h).elim
  · have he : pw F n = mul (pw (pw F 3) (k+1)) E := by
      rw [← triple,show 3*(k+1) = n+1 by omega,addpw,assoc,
        show mul (pw F 1) E = I from rfl,rightI]
    rw [he,h3] at h
    have := vanish E rfl (k+1) ⟨6,5,4⟩ 1 (by decide) (by decide) h
    omega

lemma solve (u v : ℤ) (hv : v % 2 = 1) (he : u^3 + 2*v^3 = 1) :
    u.natAbs = 1 ∧ v.natAbs = 1 := by
  let x : T := ⟨u,v,0⟩
  have hn : N x = 1 := by simpa [N,x] using he
  have hc : x.c = 0 := rfl
  have h : x = I ∨ x = E := by
    rcases classify x hn with ⟨n,h⟩|⟨n,h⟩
    · rw [h] at hc ⊢
      exact onlyE n hc
    · rw [h] at hc ⊢
      exact Or.inl (onlyF n hc)
  simp [x,I,E] at h
  omega

end CubicUnit


theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro u v _ hv he
  exact CubicUnit.solve u v hv he

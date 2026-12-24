import OMAReductions.R_OeisA182510_conjecture1_R1

-- Reduction OeisA182510.conjecture1.R1.H1.R2 of step OeisA182510.conjecture1.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_OeisA182510_conjecture1_R1_H1_R2


open OeisA182510

/- Use the lifts of @marcusbuffett and the normalized pair observed by
@Heroic297. The two estimates on local increments remain open. -/
/-- Energy and an alternating cubic detect distance from all three walls.
The threshold must be nonnegative. -/
lemma gaps_iff (x y t : ℤ) (ht : 0 ≤ t) :
    (t < |x| ∧ t < |y| ∧ t < |x-y|) ↔
      3*t^2 < x^2 + y^2 - x*y ∧
      t*(x^2 + y^2 - x*y - t^2) < |x*y*(x-y)| := by
  let E := x^2+y^2-x*y
  let D := x*y*(x-y)
  change _ ↔ 3*t^2 < E ∧ t*(E-t^2) < |D|
  have ident : D^2 - (t*(E-t^2))^2 =
      (x^2-t^2)*(y^2-t^2)*((x-y)^2-t^2) := by unfold D E; ring
  have aux (u v : ℤ) (hv : 0 ≤ v) : v < |u| ↔ 0 < u^2-v^2 := by
    rw [← sq_abs u]
    constructor
    · intro h
      nlinarith
    intro h
    by_contra! h'
    nlinarith [abs_nonneg u]
  have two : 2*E = x^2+y^2+(x-y)^2 := by unfold E; ring
  constructor
  · rintro ⟨a,b,c⟩
    have big : 2*t < |x| ∨ 2*t < |y| ∨ 2*t < |x-y| := by
      simp only [lt_abs] at a b c ⊢
      omega
    have u := (aux x t ht).mp a
    have v := (aux y t ht).mp b
    have w := (aux (x-y) t ht).mp c
    have hE : 3*t^2 < E := by
      rcases big with h|h|h
      · linarith [(aux x (2*t) (by omega)).mp h]
      · linarith [(aux y (2*t) (by omega)).mp h]
      · linarith [(aux (x-y) (2*t) (by omega)).mp h]
    refine ⟨hE,(aux D _ (mul_nonneg ht (by linarith [sq_nonneg t]))).mpr ?_⟩
    rw [ident]
    exact mul_pos (mul_pos u v) w
  · rintro ⟨en,det⟩
    have pos := (aux D _ (mul_nonneg ht (by linarith [sq_nonneg t]))).mp det
    rw [ident] at pos
    have ab : t < |x| ∨ t < |y| := by
      by_contra! hn
      have := (aux (x-y) (2*t) (by omega)).not.mp (by
        rw [not_lt, abs_le]
        simp only [abs_le] at hn
        omega)
      linarith [(aux x t ht).not.mp (not_lt.mpr hn.1), (aux y t ht).not.mp (not_lt.mpr hn.2)]
    have ac : t < |x| ∨ t < |x-y| := by
      by_contra! hn
      have := (aux y (2*t) (by omega)).not.mp (by
        rw [not_lt, abs_le]
        simp only [abs_le] at hn
        omega)
      linarith [(aux x t ht).not.mp (not_lt.mpr hn.1), (aux (x-y) t ht).not.mp (not_lt.mpr hn.2)]
    have bc : t < |y| ∨ t < |x-y| := by
      by_contra! hn
      have := (aux x (2*t) (by omega)).not.mp (by
        rw [not_lt, abs_le]
        simp only [abs_le] at hn
        omega)
      linarith [(aux y t ht).not.mp (not_lt.mpr hn.1), (aux (x-y) t ht).not.mp (not_lt.mpr hn.2)]
    simp only [aux _ t ht] at ab ac bc ⊢
    rcases mul_pos_iff.mp pos with ⟨p,q⟩|⟨p,q⟩
    · rcases mul_pos_iff.mp p with h|h <;> omega
    · rcases mul_neg_iff.mp p with h|h <;> omega

lemma work_sum (u e : ℕ → ℤ) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (rec : ∀ n : ℕ, u (n+2) = u (n+1) - u n + e n) (N : ℕ) :
    let w := fun n : ℕ => e n * (u (n+1) - 2*u n + e n)
    (∑ n ∈ Finset.range N, w n) = (u N)^2 + (u (N+1))^2 - u N*u (N+1) ∧
    (∑ n ∈ Finset.range N, (-1:ℤ)^n*u (n+1)*w n) =
      (-1:ℤ)^N * (u N * u (N+1) * (u N - u (N+1))) := by
  dsimp only
  induction N with
  | zero => simp [h0,h1]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2,
      pow_succ, show N.succ+1=N+2 by rfl, rec N]
    constructor <;> ring

lemma slack (k : ℕ) (hk : 12 ≤ k) : (k:ℤ)*(k+1)+1 < (2:ℤ)^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ]
    push_cast
    have : (12:ℤ) ≤ k := by exact_mod_cast h
    nlinarith

lemma round_wall (m q r s c : ℤ) (hs : 1 ≤ s) (hm : s+1 < m)
    (hc : |c| ≤ 1) :
    (q*m+s < |m*r+c|) ↔ (q*m < |m*r|) := by
  have mp : 0 < m := by omega
  rw [abs_mul, abs_of_pos mp, mul_comm q m]
  have hc' := abs_le.mp hc
  constructor
  · rw [lt_abs]
    intro h
    have he : |m*r| = m*|r| := by rw [abs_mul,abs_of_pos mp]
    have := le_abs_self (m*r)
    have := neg_le_abs (m*r)
    omega
  intro h
  have hh : q+1 ≤ |r| := by
    have := (mul_lt_mul_iff_right₀ mp).mp h
    omega
  have hl := mul_le_mul_of_nonneg_left hh mp.le
  have he : |m*r| = m*|r| := by rw [abs_mul,abs_of_pos mp]
  rw [mul_add,mul_one,← he] at hl
  have := abs_add_le (m*r+c) (-c)
  rw [add_neg_cancel_right, abs_neg] at this
  omega

lemma wave :
    let b := fun j : ℕ => if j%6 = 1 ∨ j%6 = 2 then (1:ℤ)
      else if j%6 = 4 ∨ j%6 = 5 then -1 else 0
    ∀ n, b (n+2) = b (n+1) - b n := by
  intro b n
  dsimp [b]
  split_ifs <;> omega

/-- Total work of the XOR perturbations. -/
def H1 : Prop := ∀ k : ℕ, 12 ≤ k →
    let N := 3*2^k
    let t := (3:ℤ)*k*2^k
    let b := fun j : ℕ => if j%6 = 1 ∨ j%6 = 2 then (1:ℤ)
      else if j%6 = 4 ∨ j%6 = 5 then -1 else 0
    let u := fun n => a n - b n
    let e := fun n : ℕ => Int.xor (a (n+1)) (n+2 : ℤ) - a (n+1)
    let w := fun n => e n * (u (n+1) - 2*u n + e n)
    let E := ∑ n ∈ Finset.range N, w n
    3*t^2 < E

/-- Alternating first moment of the same work, weighted by the middle state. -/
def H2 : Prop := ∀ k : ℕ, 12 ≤ k →
    let N := 3*2^k
    let t := (3:ℤ)*k*2^k
    let b := fun j : ℕ => if j%6 = 1 ∨ j%6 = 2 then (1:ℤ)
      else if j%6 = 4 ∨ j%6 = 5 then -1 else 0
    let u := fun n => a n - b n
    let e := fun n : ℕ => Int.xor (a (n+1)) (n+2 : ℤ) - a (n+1)
    let w := fun n => e n * (u (n+1) - 2*u n + e n)
    let E := ∑ n ∈ Finset.range N, w n
    t*(E-t^2) < |∑ n ∈ Finset.range N, (-1:ℤ)^n*u (n+1)*w n|

lemma at_block (k : ℕ) (hk : 12 ≤ k) :
    let N := 3*2^k
    let t := (3:ℤ)*k*2^k
    let b := fun j : ℕ => if j%6 = 1 ∨ j%6 = 2 then (1:ℤ)
      else if j%6 = 4 ∨ j%6 = 5 then -1 else 0
    let u := fun n => a n - b n
    let e := fun n : ℕ => Int.xor (a (n+1)) (n+2 : ℤ) - a (n+1)
    let w := fun n => e n * (u (n+1) - 2*u n + e n)
    let E := ∑ n ∈ Finset.range N, w n
    let B := (k:ℤ)*((N:ℤ)+k+1)
    (B < |a N| ∧ B < |a (N+1)| ∧ B < |a N-a (N+1)|) ↔
      3*t^2 < E ∧ t*(E-t^2) < |∑ n ∈ Finset.range N, (-1:ℤ)^n*u (n+1)*w n| := by
  intro N t b u e w E B
  have advance (n : ℕ) : u (n+2) = u (n+1) - u n + e n := by
    have h : b (n+2) = b (n+1) - b n := wave n
    dsimp only [u,e]
    rw [h, a]
    ring
  obtain ⟨hw,hd⟩ := work_sum u e (by rfl) (by rfl) advance N
  change E = _ at hw
  change (∑ n ∈ Finset.range N, (-1:ℤ)^n*u (n+1)*w n) = _ at hd
  rw [hw,hd,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    ← gaps_iff (u N) (u (N+1)) t (by unfold t; positivity)]
  have six : N%6 = 0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    unfold N
    rw [hj, pow_succ]
    omega
  have b0 : b N = 0 := by simp [b,six]
  have b1 : b (N+1) = 1 := by simp [b,show (N+1)%6=1 by omega]
  let m := (2:ℤ)^k
  let q := (3:ℤ)*k
  let d := (k:ℤ)*(k+1)
  have eq : B = q*m+d := by unfold B N q m d; push_cast; ring
  obtain ⟨s,hs⟩ := OMA.R_OeisA182510_conjecture1_R1.lifts k
  have a0 : a N = m*s 0 := by simpa [N,m,a_0] using hs 0
  have a1 : a (N+1) = 1+m*s 1 := by
    simpa only [N,m,a_1,show 1+3*2^k=3*2^k+1 by omega] using hs 1
  have dd : 1 ≤ d := by
    have h : (12:ℤ) ≤ k := by exact_mod_cast hk
    unfold d
    nlinarith
  have rr := round_wall m q
  have rw0 := rr (s 0) d 0 dd (slack k hk) (by norm_num)
  have rw1 := rr (s 1) d 1 dd (slack k hk) (by norm_num)
  have rw2 := rr (s 0-s 1) d (-1) dd (slack k hk) (by norm_num)
  dsimp only [u]
  rw [eq,a0,a1,b0,b1,sub_zero,add_sub_cancel_left,
    add_comm 1, show m*s 0-(m*s 1+1) = m*(s 0-s 1)+(-1) by ring,
    ← mul_sub]
  simp only [add_zero] at rw0
  exact and_congr rw0 (and_congr rw1 rw2)

theorem criterion : OMA.R_OeisA182510_conjecture1_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun k hk => ((at_block k hk).mp (h k hk)).1,
           fun k hk => ((at_block k hk).mp (h k hk)).2⟩
  rintro ⟨h1,h2⟩ k hk
  exact (at_block k hk).mpr ⟨h1 k hk,h2 k hk⟩

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture1_R1.H1 :=
  fun h1 h2 => criterion.mpr ⟨h1,h2⟩

end OMA.R_OeisA182510_conjecture1_R1_H1_R2

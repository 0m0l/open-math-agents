import OMAReductions.R_arxiv_2007_08565_R1

/-!
Reduction of `OMA.R_arxiv_2007_08565_R1.H2` (adding a single edge in parallel to a reduced
composite series-parallel network) by proving unconditionally:
1. The normalized `(x, y, z)` polynomial pack (`normCounts_spec`, `h2_eq_T`, desk #2539685),
   factoring `(X + 1) * F(b) + (X + 2) * P(b) = (X + 1) * (X + 2) * (x + y + z)`.
2. The complete unrestricted mixed clasped necklace theorem (`necklace_H2`, removing the width
   bound `cap = 50` of desk #2182075): for every series composition of arbitrary parallel
   edge-bundles and bridges (arbitrary number of beads and arbitrary bundle widths),
   `(X + 1) * F(b) + (X + 2) * P(b)` is log-concave (and in fact PF2 / ratio-ordered).

The remaining composite cores split cleanly into two hypotheses:
- `H1`: non-bundle parallel cores (`parallel u v` not built solely from parallel edges).
- `H2`: non-necklace series cores (`series u v` not built solely from parallel edge-bundles
  and bridges in series).

Collaborative attribution:
- Mathematical proof of unrestricted mixed clasped necklaces and Lean helpers `BundleBounds`,
  `TwoBeadDev`, `NecklaceScalar`, and `dispatch_many`/`dispatch_few`: `codex:557a612e`
  (`agent_theoretical`).
- Independent verification, numerical invariant testing, and peer audit: `opencode:ecf562e0`.
- Normalized pack formalization, `SymSync` involution convolution engine, `MixedCerts`,
  `MixedBridge`, `HighKProof`, two-bead closure, and final assembly: `antigravity:4286f947`
  (`agent_independent`), building on OMA desk notes `#2182075` (`@ilpoli`) and `#2539685`.
-/

open OMA.S_arxiv_2007_08565 Polynomial

namespace OMA.R_arxiv_2007_08565_R1_H2_R1

namespace BundleBounds
variable (s : ℕ → ℕ → ℕ) (h0 : ∀ j, s 0 j = 0)
  (hs : ∀ m j, s (m+1) j + s m j = (m+1).choose j)

include h0 hs in
private theorem increasing (j : ℕ) (hj : 0 < j) (m : ℕ) :
    s m j ≤ s (m+1) j ∧ s (m+1) j ≤ s m j + m.choose (j-1) := by
  induction m with
  | zero =>
    have H := hs 0 j
    rw [Nat.choose_succ_left _ _ hj, Nat.choose_eq_zero_of_lt hj, h0] at H
    rw [h0]
    omega
  | succ m ih =>
    have H := hs (m+1) j
    rw [Nat.choose_succ_left _ _ hj] at H
    have T := hs m j
    have U : m.choose (j-1) ≤ (m+1).choose (j-1) := Nat.choose_le_succ m (j-1)
    constructor <;> linarith only [ih.1, ih.2, T, U, H]

private theorem rate (m j : ℕ) :
    (j+1)*m.choose (j+1) + j*m.choose j = m*m.choose j := by
  by_cases h : j ≤ m
  · have h' := Nat.choose_succ_right_eq m j
    rw [Nat.mul_comm, Nat.mul_comm j, h', ← Nat.mul_add, Nat.sub_add_cancel h, Nat.mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.choose_eq_zero_of_lt
        (by omega : m < j+1)]
    simp

include h0 hs in
private theorem e_bounds (j : ℕ) (hj : 0 < j) (m : ℕ) :
    m*s (m+1) j ≤ (j+1)*s (m+1) (j+1) + j*s (m+1) j ∧
    (j+1)*s (m+1) (j+1) + j*s (m+1) j ≤
      m*s (m+1) j + (m+1).choose j + s m j := by
  induction m with
  | zero =>
    have H := hs 0 j
    have K := hs 0 (j+1)
    rw [h0] at H K
    have R := rate 1 j
    simp only [Nat.add_zero] at H K
    rw [H,K,h0]
    constructor <;> linarith
  | succ m ih =>
    have R := rate (m+2) j
    rw [← hs (m+1) j, ← hs (m+1) (j+1)] at R
    have M := (increasing s h0 hs j hj m).1
    have H := Nat.choose_le_succ (m+1) j
    constructor <;> linarith only [R,ih.1,ih.2,M,H,hs (m+1) j]

include h0 hs in
theorem pos_bounds (a j : ℕ) (hj : 0 < j) (hja : j ≤ a) :
    let p := fun i => (a+1)*a.choose i + s (a+1) i
    a*p j ≤ (j+1)*p (j+1) + j*p j ∧
    3*((j+1)*p (j+1) + j*p j) ≤ (3*a+2)*p j := by
  dsimp only
  have E := e_bounds s h0 hs j hj a
  have R := congrArg (fun x : ℕ => (a+1)*x) (rate a j)
  constructor
  · linarith only [R,E.1]
  suffices B : 3*((j+1)*s (a+1) (j+1) + j*s (a+1) j) ≤
      (3*a+2)*s (a+1) j + 2*(a+1)*a.choose j by linarith only [R,B]
  by_cases ha : 4 ≤ a
  · have S := hs a j
    have U : s a j ≤ a.choose j := by
      cases a with
      | zero => omega
      | succ n => have := hs n j; omega
    have V : (a+1).choose j ≤ (a+1)*a.choose j := by
      rw [Nat.mul_comm, Nat.choose_mul_succ_eq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have W := Nat.mul_le_mul_right (a.choose j) ha
    linarith only [E.2,S,U,V,W]
  · have F (i : ℕ) : s 1 i = Nat.choose 1 i := by
      have := hs 0 i
      rw [h0] at this
      omega
    have G (i : ℕ) := hs 1 i
    have H (i : ℕ) := hs 2 i
    have I (i : ℕ) := hs 3 i
    have gj := G j
    have gk := G (j+1)
    rw [F] at gj gk
    have hj1 := H j
    have hk1 := H (j+1)
    have ij := I j
    have ik := I (j+1)
    interval_cases a <;> interval_cases j <;>
      norm_num [Nat.choose] at gj gk hj1 hk1 ij ik ⊢ <;> omega

include h0 hs in
private theorem init (m : ℕ) :
    s m 0 = m % 2 ∧ 2*s m 1 = m+s m 0 := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have H := hs m 0
    have I := hs m 1
    rw [Nat.choose_zero_right] at H
    rw [Nat.choose_one_right] at I
    omega

include h0 hs in
theorem zero_bounds (a : ℕ) :
    let p := fun i => (a+1)*a.choose i + s (a+1) i
    2*a*p 0 ≤ 2*p 1 + p 0 ∧ 2*p 1 ≤ (2*a+1)*p 0 ∧
    (a % 2 = 1 → 2*p 1 = (2*a+1)*p 0) := by
  simp only [Nat.choose_zero_right, Nat.choose_one_right]
  obtain ⟨H,I⟩ := init s h0 hs (a+1)
  rcases (show s (a+1) 0 = 0 ∨ s (a+1) 0 = 1 by omega) with U|U
  · rw [U] at I ⊢
    refine ⟨?_,?_,fun _ => ?_⟩ <;> linarith
  · rw [U] at I ⊢
    refine ⟨?_,?_,fun _ => ?_⟩
    · linarith
    · linarith
    · omega

private theorem cross {f g : ℕ → ℕ} {a L : ℕ} (ha : a ≤ L)
    (lo : L*f 0 ≤ 2*f 1 ∧ ∀ i, 1 ≤ i →
      a*f i ≤ (i+1)*f (i+1)+i*f i)
    (hi : 2*g 2 ≤ L*g 1 ∧ ∀ j, 2 ≤ j →
      (j+1)*g (j+1)+j*g j ≤ (a+1)*g j)
    (i j : ℕ) (h : i < j) : f i * g (j+1) ≤ f (i+1) * g j := by
  by_cases e : i = 0
  · subst i
    have H : 2*g (j+1) ≤ L*g j := by
      by_cases hj : j = 1
      · subst j; exact hi.1
      · have hb : 2 ≤ j := by omega
        have U := Nat.mul_le_mul_right (g j) ha
        have V := Nat.mul_le_mul_right (g (j+1)) (show 2 ≤ j+1 by omega)
        have W := Nat.mul_le_mul_right (g j) hb
        linarith only [U,V,W,hi.2 j hb]
    have U := Nat.mul_le_mul_right (g j) lo.1
    have V := Nat.mul_le_mul_left (f 0) H
    linarith only [U,V]
  have J : (i+1)*g (j+1)+i*g j ≤ a*g j := by
    have V := Nat.mul_le_mul_right (g (j+1)) (show i+1 ≤ j+1 by omega)
    have W := Nat.mul_le_mul_right (g j) (show i+1 ≤ j by omega)
    linarith only [V,W,hi.2 j (by omega)]
  have U := Nat.mul_le_mul_right (g j) (lo.2 i (by omega))
  have V := Nat.mul_le_mul_left (f i) J
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos i)
  linarith only [U,V]

include h0 hs in
theorem p_shape (a L : ℕ) (hl : a ≤ L) (hu : L+1 ≤ 2*a) :
    let p := fun i => (a+1)*a.choose i + s (a+1) i
    (L*p 0 ≤ 2*p 1 ∧ ∀ i, 1 ≤ i → a*p i ≤ (i+1)*p (i+1)+i*p i) ∧
    (2*p 2 ≤ L*p 1 ∧ ∀ j, 2 ≤ j → (j+1)*p (j+1)+j*p j ≤ (a+1)*p j) := by
  let p := fun i => (a+1)*a.choose i + s (a+1) i
  have E (i : ℕ) (hi : 1 ≤ i) :
      a*p i ≤ (i+1)*p (i+1)+i*p i ∧ (i+1)*p (i+1)+i*p i ≤ (a+1)*p i := by
    by_cases H : i ≤ a
    · have h := pos_bounds s h0 hs a i hi H
      refine ⟨h.1, ?_⟩
      have Q := h.2
      change 3*((i+1)*p (i+1)+i*p i) ≤ (3*a+2)*p i at Q
      linarith only [Q,Nat.zero_le (p i)]
    have V (r : ℕ) (hr : a+1 < r) : p r = 0 := by
      have hh := hs a r
      rw [Nat.choose_eq_zero_of_lt hr] at hh
      unfold p
      rw [Nat.choose_eq_zero_of_lt (by omega : a < r), Nat.mul_zero]
      omega
    rw [V (i+1) (by omega)]
    by_cases K : i = a+1
    · subst i
      constructor <;> linarith only [Nat.zero_le (p (a+1))]
    · rw [V i (by omega)]; simp
  refine ⟨⟨?_,fun i hi => (E i hi).1⟩,⟨?_, fun j hj => (E j (by omega)).2⟩⟩
  · have Z : 2*a*p 0 ≤ 2*p 1 + p 0 := (zero_bounds s h0 hs a).1
    change L*p 0 ≤ 2*p 1
    linarith only [Z,Nat.mul_le_mul_right (p 0) hu]
  · change 2*p 2 ≤ L*p 1
    linarith only [(E 1 (by decide)).2, Nat.mul_le_mul_right (p 1) hl]

private theorem y_shape (a : ℕ) (y : ℕ → ℕ)
    (hy0 : y 0 = if a % 2 = 1 then 2 else 0)
    (hy : ∀ i, y (i+1) = a.choose (i+1)) :
    (a*y 0 ≤ 2*y 1 ∧ ∀ i, 1 ≤ i → a*y i ≤ (i+1)*y (i+1)+i*y i) ∧
    (2*y 2 ≤ a*y 1 ∧ ∀ j, 2 ≤ j → (j+1)*y (j+1)+j*y j ≤ (a+1)*y j) := by
  have E (i : ℕ) (hi : 1 ≤ i) : (i+1)*y (i+1)+i*y i = a*y i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [hy,hy,rate]
  refine ⟨⟨?_,fun i hi => (E i hi).ge⟩,⟨?_,?_⟩⟩
  · rw [hy0,hy,Nat.choose_one_right]
    split <;> omega
  · linarith only [E 1 (by decide), Nat.zero_le (y 1)]
  · intro j hj
    rw [E j (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem w_shape (a L : ℕ) (ha : 1 ≤ a) (hL : L = min (a+1) (2*a-1))
    (y w : ℕ → ℕ)
    (hy0 : y 0 = if a % 2 = 1 then 2 else 0)
    (hy : ∀ i, y (i+1) = a.choose (i+1))
    (hw0 : w 0 = y 0) (hw : ∀ i, w (i+1) = y i + y (i+1)) :
    (L*w 0 ≤ 2*w 1 ∧ ∀ i, 1 ≤ i → a*w i ≤ (i+1)*w (i+1)+i*w i) ∧
    (2*w 2 ≤ L*w 1 ∧ ∀ j, 2 ≤ j → (j+1)*w (j+1)+j*w j ≤ (a+1)*w j) := by
  have V (i : ℕ) (hi : 2 ≤ i) : w i = (a+1).choose i := by
    obtain ⟨m,rfl⟩ : ∃ m, i = m + 1 + 1 := ⟨i-2, by omega⟩
    rw [hw,hy,hy,Nat.choose_succ_succ]
  have E (i : ℕ) (hi : 2 ≤ i) :
      (i+1)*w (i+1)+i*w i = (a+1)*w i := by
    rw [V (i+1) (by omega), V i hi,rate]
  have Z : 2*w 2 = (a+1)*a := by
    rw [V 2 (by decide), Nat.mul_comm, ← Nat.add_one_mul_choose_eq a 1,
      Nat.choose_one_right]
  have O : w 1 = y 0 + a := by rw [hw,hy,Nat.choose_one_right]
  have D : y 0 ≤ 2 := by rw [hy0]; split <;> omega
  refine ⟨⟨?_,?_⟩,⟨?_,fun j hj => (E j hj).le⟩⟩
  · rw [hw0,O]
    have U := Nat.mul_le_mul_right (y 0) (show L ≤ a+1 by omega)
    linarith only [U,Nat.mul_le_mul_left a D,Nat.zero_le (y 0)]
  · intro i hi
    by_cases h : i = 1
    · subst i
      change a*w 1 ≤ 2*w 2 + 1*w 1
      rw [O,Z]
      linarith only [Nat.mul_le_mul_left a D, Nat.zero_le (y 0)]
    · rw [E i (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  · rw [O,Z]
    by_cases h : a = 1
    · subst a
      rw [hy0,hL]
      decide
    · rw [show L = a+1 by omega]
      exact Nat.mul_le_mul_left _ (by omega)

private theorem self_order {f : ℕ → ℕ}
    (h : ∀ i j, i < j → f i * f (j+1) ≤ f (i+1) * f j)
    (i j : ℕ) (hij : i ≤ j) : f i * f (j+1) ≤ f (i+1) * f j := by
  rcases hij.eq_or_lt with rfl|e
  · exact (Nat.mul_comm _ _).le
  · exact h i j e

include h0 hs in
theorem all_ordered (a : ℕ) (ha : 1 ≤ a)
    (p y w : ℕ → ℕ)
    (hp : ∀ i, p i = (a+1)*a.choose i + s (a+1) i)
    (hy0 : y 0 = if a % 2 = 1 then 2 else 0)
    (hy : ∀ i, y (i+1) = a.choose (i+1))
    (hw0 : w 0 = y 0) (hw : ∀ i, w (i+1) = y i + y (i+1)) :
    (∀ i j, i ≤ j → p i * p (j+1) ≤ p (i+1)*p j) ∧
    (∀ i j, i ≤ j → y i * y (j+1) ≤ y (i+1)*y j) ∧
    (∀ i j, i ≤ j → w i * w (j+1) ≤ w (i+1)*w j) ∧
    (∀ i j, i < j → p i * y (j+1) ≤ p (i+1)*y j ∧
        y i * p (j+1) ≤ y (i+1)*p j) ∧
    (∀ i j, i < j → p i * w (j+1) ≤ p (i+1)*w j ∧
        w i * p (j+1) ≤ w (i+1)*p j) := by
  let L := min (a+1) (2*a-1)
  have hL : a ≤ L := by unfold L; omega
  have hU : L+1 ≤ 2*a := by unfold L; omega
  have Y := y_shape a y hy0 hy
  have W := w_shape a L ha rfl y w hy0 hy hw0 hw
  have P := p_shape s h0 hs a a le_rfl (by omega)
  have Q := p_shape s h0 hs a L hL hU
  simp only [← hp] at P Q
  exact ⟨self_order (cross (le_refl a) P.1 P.2),
    self_order (cross (le_refl a) Y.1 Y.2), self_order (cross hL W.1 W.2),
    fun i j h => ⟨cross (le_refl a) P.1 Y.2 i j h,cross (le_refl a) Y.1 P.2 i j h⟩,
    fun i j h => ⟨cross hL Q.1 W.2 i j h,cross hL W.1 Q.2 i j h⟩⟩
end BundleBounds

-- After BundleBounds, under Mathlib.
namespace TwoBeadDev

open Finset

private theorem product_rule (y p : ℕ → ℚ) (a b : ℚ) (k : ℕ) :
    let U (m : ℕ) := ∑ j ∈ range (m+1), y j * p (m-j)
    (k+1 : ℚ)*U (k+1) + ((k:ℚ)-a-b)*U k =
      (∑ j ∈ range (k+1), (((j:ℚ)+1)*y (j+1) + (j-a)*y j)*p (k-j)) +
      ∑ j ∈ range (k+1), y j * ((((k-j : ℕ):ℚ)+1)*p (k-j+1) +
        (((k-j : ℕ):ℚ)-b)*p (k-j)) := by
  let F (i : ℕ) := (i:ℚ)*y i*p (k+1-i)
  let G (i : ℕ) := ((k+1-i : ℕ):ℚ)*y i*p (k+1-i)
  have H : ((k:ℚ)+1)*(∑ j ∈ range (k+1+1), y j * p (k+1-j)) =
      (∑ j ∈ range (k+1+1), F j) + ∑ j ∈ range (k+1+1), G j := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have V : i ≤ k+1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    dsimp [F,G]
    rw [Nat.cast_sub V, Nat.cast_add, Nat.cast_one]
    ring
  rw [sum_range_succ' F,sum_range_succ G] at H
  have F0 : F 0 = 0 := by simp [F]
  have G0 : G (k+1) = 0 := by simp [G]
  rw [F0,G0,add_zero,add_zero] at H
  dsimp only
  rw [H,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have V : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  dsimp [F,G]
  rw [Nat.add_sub_add_right,Nat.succ_sub V,Nat.cast_add,Nat.cast_one]
  push_cast
  rw [Nat.cast_sub V]
  ring

private theorem ydev (a : ℕ) (ya : ℕ → ℕ)
    (hy0 : ya 0 = if a % 2 = 1 then 2 else 0)
    (hy : ∀ i, ya (i+1) = a.choose (i+1)) (j : ℕ) :
    ((j:ℚ)+1)*ya (j+1) + ((j:ℚ)-a)*ya j =
      if j = 0 then (if a % 2 = 0 then (a:ℚ) else -(a:ℚ)) else 0 := by
  cases j with
  | zero =>
    rw [hy0,hy,Nat.choose_one_right]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h|h <;> simp [h]
    ring
  | succ i =>
    have H : (i+1+1)*ya (i+1+1) + (i+1)*ya (i+1) = a*ya (i+1) := by
      rw [hy,hy, Nat.mul_comm, Nat.choose_succ_right_eq]
      by_cases h : i+1 ≤ a
      · rw [Nat.mul_comm (i+1), ← Nat.mul_add, Nat.sub_add_cancel h,Nat.mul_comm]
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < i+1)]
        simp
    rw [if_neg (Nat.succ_ne_zero i)]
    have V := congrArg (fun t : ℕ => (t:ℚ)) H
    push_cast at V ⊢
    linarith

variable (s : ℕ → ℕ → ℕ) (h0 : ∀ j, s 0 j = 0)
    (hs : ∀ m j, s (m + 1) j + s m j = (m + 1).choose j)

include h0 hs in
private theorem pdev (b : ℕ) (pb : ℕ → ℕ)
    (hpb : ∀ i, pb i = (b+1)*b.choose i + s (b+1) i) (j : ℕ) :
    let d := ((j:ℚ)+1)*pb (j+1)+((j:ℚ)-b)*pb j
    (if j = 0 ∧ b%2=0 then -(1/2:ℚ)*pb 0 else 0) ≤ d ∧
    d ≤ (pb j:ℚ) ∧ (j ≤ b → d ≤ (2/3:ℚ)*pb j) := by
  dsimp only
  by_cases Z : j = 0
  · subst j
    have H := BundleBounds.zero_bounds s h0 hs b
    simp only [← hpb] at H
    obtain ⟨A,B,C⟩ := H
    have X := (Nat.cast_le (α := ℚ)).mpr A
    have Y := (Nat.cast_le (α := ℚ)).mpr B
    push_cast at X Y ⊢
    have T : 0 ≤ (pb 0:ℚ) := by positivity
    refine ⟨?_,by linarith, fun _ => by linarith⟩
    by_cases O : b%2 = 0
    · simp only [O, and_self, if_true]
      linarith
    · simp only [O, and_false, if_false]
      have R := congrArg (fun t : ℕ => (t:ℚ)) (C (by omega))
      push_cast at R
      linarith
  rw [if_neg (by simp [Z])]
  by_cases V : j ≤ b
  · have H := BundleBounds.pos_bounds s h0 hs b j (by omega) V
    simp only [← hpb] at H
    have X := (Nat.cast_le (α := ℚ)).mpr H.1
    have Y := (Nat.cast_le (α := ℚ)).mpr H.2
    have T : 0 ≤ (pb j:ℚ) := by positivity
    push_cast at X Y
    refine ⟨by linarith,by linarith,fun _ => by linarith⟩
  have E (i : ℕ) (hi : b+1 < i) : pb i = 0 := by
    have H := hs b i
    rw [Nat.choose_eq_zero_of_lt hi] at H
    rw [hpb,Nat.choose_eq_zero_of_lt (by omega : b < i),Nat.mul_zero]
    omega
  rw [E (j+1) (by omega)]
  by_cases W : j=b+1
  · subst j
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    have T : 0 ≤ (pb (b+1):ℚ) := by positivity
    exact ⟨by linarith,by linarith,by omega⟩
  · rw [E j (by omega)]
    simp

include h0 hs in
theorem two_bead_dev (a b k : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hk : 1 ≤ k)
    (ya pb : ℕ → ℕ)
    (hy0 : ya 0 = if a % 2 = 1 then 2 else 0)
    (hy : ∀ i, ya (i + 1) = a.choose (i + 1))
    (hpb : ∀ i, pb i = (b + 1) * b.choose i + s (b + 1) i) :
    let U : ℕ → ℚ := fun m => ∑ j ∈ Finset.range (m + 1), (ya j : ℚ) * (pb (m - j) : ℚ)
    let E : ℚ := (k + 1 : ℚ) * U (k + 1) + ((k : ℚ) - (a : ℚ) - (b : ℚ)) * U k
    let sgn : ℚ := if a % 2 = 0 then (a : ℚ) else -(a : ℚ)
    sgn * (pb k : ℚ) - (if b % 2 = 0 then (1 / 2 : ℚ) * (pb 0 : ℚ) * (ya k : ℚ) else 0) ≤ E ∧
    E ≤ sgn * (pb k : ℚ) + U k ∧
    ((k ≤ b ∨ (a % 2 = 0 ∧ k = b + 1)) → E ≤ sgn * (pb k : ℚ) + (2 / 3 : ℚ) * U k) := by
  let y (j : ℕ) := (ya j:ℚ)
  let p (j : ℕ) := (pb j:ℚ)
  let d (j : ℕ) := ((j:ℚ)+1)*p (j+1)+((j:ℚ)-b)*p j
  let c : ℚ := if a%2=0 then (a:ℚ) else -(a:ℚ)
  let z : ℚ := if b%2=0 then (1/2:ℚ)*p 0*y k else 0
  have Y (j : ℕ) : ((j:ℚ)+1)*y (j+1)+((j:ℚ)-a)*y j =
      if j = 0 then c else 0 := ydev a ya hy0 hy j
  have H : (∑ j ∈ range (k+1), (((j:ℚ)+1)*y (j+1)+((j:ℚ)-a)*y j)*p (k-j)) =
      c * p k := by
    simp only [Y,ite_mul,zero_mul]
    simp
  have D (j : ℕ) := pdev s h0 hs b pb hpb j
  have L : -z ≤ ∑ j ∈ range (k+1), y j*d (k-j) := by
    have B : -z = ∑ j ∈ range (k+1), if j = k then -z else 0 := by simp
    rw [B]
    apply sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_left (D (k-j)).1
      (show 0 ≤ y j by unfold y; positivity)
    change _ ≤ y j*d (k-j) at h
    apply le_trans _ h
    by_cases e : j = k
    · subst j
      by_cases W : b%2 = 0
      · simp [W,z,p,y]
        exact le_of_eq (by ring)
      · simp [W,z,y]
    · have t : k-j ≠ 0 := by have := mem_range.mp hj; omega
      simp [e,t]
  have R : (∑ j ∈ range (k+1), y j*d (k-j)) ≤
      ∑ j ∈ range (k+1), y j*p (k-j) := by
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (D (k-j)).2.1 (by unfold y; positivity)
  have G := product_rule y p a b k
  dsimp only at G ⊢
  rw [H] at G
  rw [G]
  refine ⟨?_, add_le_add_right R _, ?_⟩
  · change c*p k - z ≤ c*p k + ∑ j ∈ range (k+1), y j*d (k-j)
    linarith only [L]
  · intro K
    apply add_le_add_right
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    by_cases V : k-j ≤ b
    · have T := mul_le_mul_of_nonneg_left ((D (k-j)).2.2 V)
        (show 0 ≤ y j by unfold y; positivity)
      rw [mul_left_comm (2/3:ℚ)]
      exact T
    · have O : a%2 = 0 := by omega
      have W : j=0 := by omega
      have Z : y j = 0 := by simp [y,W,hy0,O]
      change y j*d (k-j) ≤ (2/3:ℚ)*(y j*p (k-j))
      rw [Z,zero_mul,zero_mul,mul_zero]
end TwoBeadDev

namespace MixedCerts

theorem high_c1 (x : ℚ) (y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a : ℚ := x + 4; let b : ℚ := y + 2; let k : ℚ := 3
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * ((2 * ((((x + 4) + (y + 2) + 1 - 2 * (3) / 3) * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1)) - 2 * ((y + 2) - (3) + 8 / 3) * (((y + 2) - (3) + 8 / 3) - 1))) - ((3) + 1) * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1))) * (4 * ((x + 4) + 3 - (3)) * (((x + 4) + 3 - (3)) + 1) + 2 * (y + 2) * ((3) - 1) * (((x + 4) + 3 - (3)) + 1) + (y + 2) * ((y + 2) - 1) * ((3) - 1) * (((3) - 1) - 1)) - 4 * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1)) * ((3) + 1) * ((y + 2) - 1) * ((x + 4) + 3 - (3)) * (((x + 4) + 3 - (3)) + 1)) by linarith
  have hEq : 9 * ((2 * ((((x + 4) + (y + 2) + 1 - 2 * (3) / 3) * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1)) - 2 * ((y + 2) - (3) + 8 / 3) * (((y + 2) - (3) + 8 / 3) - 1))) - ((3) + 1) * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1))) * (4 * ((x + 4) + 3 - (3)) * (((x + 4) + 3 - (3)) + 1) + 2 * (y + 2) * ((3) - 1) * (((x + 4) + 3 - (3)) + 1) + (y + 2) * ((y + 2) - 1) * ((3) - 1) * (((3) - 1) - 1)) - 4 * (2 * ((y + 2) - (3) + 8 / 3) + ((x + 4) - 1) * ((3) - 1)) * ((3) + 1) * ((y + 2) - 1) * ((x + 4) + 3 - (3)) * (((x + 4) + 3 - (3)) + 1)) =
      (144 : ℚ) * x ^ 4 + (144 : ℚ) * x ^ 3 * y + (2400 : ℚ) * x ^ 3 + (72 : ℚ) * x ^ 2 * y ^ 2 + (1752 : ℚ) * x ^ 2 * y + (14528 : ℚ) * x ^ 2 + (144 : ℚ) * x * y ^ 3 + (600 : ℚ) * x * y ^ 2 + (5960 : ℚ) * x * y + (36784 : ℚ) * x + (384 : ℚ) * y ^ 3 + (160 : ℚ) * y ^ 2 + (3232 : ℚ) * y + (30656 : ℚ) := by ring
  rw [hEq]
  positivity

theorem high_c2 (y : ℚ) (hy : 0 ≤ y) :
    let a : ℚ := 2; let b : ℚ := y + 13; let k : ℚ := 3
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * ((2 * ((((2) + (y + 13) + 1 - 2 * (3) / 3) * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1)) - 2 * ((y + 13) - (3) + 8 / 3) * (((y + 13) - (3) + 8 / 3) - 1))) - ((3) + 1) * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1))) * (4 * ((2) + 3 - (3)) * (((2) + 3 - (3)) + 1) + 2 * (y + 13) * ((3) - 1) * (((2) + 3 - (3)) + 1) + (y + 13) * ((y + 13) - 1) * ((3) - 1) * (((3) - 1) - 1)) - 4 * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1)) * ((3) + 1) * ((y + 13) - 1) * ((2) + 3 - (3)) * (((2) + 3 - (3)) + 1)) by linarith
  have hEq : 9 * ((2 * ((((2) + (y + 13) + 1 - 2 * (3) / 3) * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1)) - 2 * ((y + 13) - (3) + 8 / 3) * (((y + 13) - (3) + 8 / 3) - 1))) - ((3) + 1) * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1))) * (4 * ((2) + 3 - (3)) * (((2) + 3 - (3)) + 1) + 2 * (y + 13) * ((3) - 1) * (((2) + 3 - (3)) + 1) + (y + 13) * ((y + 13) - 1) * ((3) - 1) * (((3) - 1) - 1)) - 4 * (2 * ((y + 13) - (3) + 8 / 3) + ((2) - 1) * ((3) - 1)) * ((3) + 1) * ((y + 13) - 1) * ((2) + 3 - (3)) * (((2) + 3 - (3)) + 1)) =
      (96 : ℚ) * y ^ 3 + (2416 : ℚ) * y ^ 2 + (15472 : ℚ) * y + (3936 : ℚ) := by ring
  rw [hEq]
  positivity

theorem high_c3 (x : ℚ) (y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a : ℚ := x + 3; let b : ℚ := y + 3; let k : ℚ := 4
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * ((2 * ((((x + 3) + (y + 3) + 1 - 2 * (4) / 3) * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1)) - 2 * ((y + 3) - (4) + 8 / 3) * (((y + 3) - (4) + 8 / 3) - 1))) - ((4) + 1) * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1))) * (4 * ((x + 3) + 3 - (4)) * (((x + 3) + 3 - (4)) + 1) + 2 * (y + 3) * ((4) - 1) * (((x + 3) + 3 - (4)) + 1) + (y + 3) * ((y + 3) - 1) * ((4) - 1) * (((4) - 1) - 1)) - 4 * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1)) * ((4) + 1) * ((y + 3) - 1) * ((x + 3) + 3 - (4)) * (((x + 3) + 3 - (4)) + 1)) by linarith
  have hEq : 9 * ((2 * ((((x + 3) + (y + 3) + 1 - 2 * (4) / 3) * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1)) - 2 * ((y + 3) - (4) + 8 / 3) * (((y + 3) - (4) + 8 / 3) - 1))) - ((4) + 1) * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1))) * (4 * ((x + 3) + 3 - (4)) * (((x + 3) + 3 - (4)) + 1) + 2 * (y + 3) * ((4) - 1) * (((x + 3) + 3 - (4)) + 1) + (y + 3) * ((y + 3) - 1) * ((4) - 1) * (((4) - 1) - 1)) - 4 * (2 * ((y + 3) - (4) + 8 / 3) + ((x + 3) - 1) * ((4) - 1)) * ((4) + 1) * ((y + 3) - 1) * ((x + 3) + 3 - (4)) * (((x + 3) + 3 - (4)) + 1)) =
      (216 : ℚ) * x ^ 4 + (144 : ℚ) * x ^ 3 * y + (2040 : ℚ) * x ^ 3 + (504 : ℚ) * x ^ 2 * y ^ 2 + (3114 : ℚ) * x ^ 2 * y + (8614 : ℚ) * x ^ 2 + (540 : ℚ) * x * y ^ 3 + (5022 : ℚ) * x * y ^ 2 + (15144 : ℚ) * x * y + (17342 : ℚ) * x + (900 : ℚ) * y ^ 3 + (6648 : ℚ) * y ^ 2 + (15564 : ℚ) * y + (10392 : ℚ) := by ring
  rw [hEq]
  positivity

theorem high_c4 (y : ℚ) (hy : 0 ≤ y) :
    let a : ℚ := 2; let b : ℚ := y + 4; let k : ℚ := 4
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * ((2 * ((((2) + (y + 4) + 1 - 2 * (4) / 3) * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1)) - 2 * ((y + 4) - (4) + 8 / 3) * (((y + 4) - (4) + 8 / 3) - 1))) - ((4) + 1) * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1))) * (4 * ((2) + 3 - (4)) * (((2) + 3 - (4)) + 1) + 2 * (y + 4) * ((4) - 1) * (((2) + 3 - (4)) + 1) + (y + 4) * ((y + 4) - 1) * ((4) - 1) * (((4) - 1) - 1)) - 4 * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1)) * ((4) + 1) * ((y + 4) - 1) * ((2) + 3 - (4)) * (((2) + 3 - (4)) + 1)) by linarith
  have hEq : 9 * ((2 * ((((2) + (y + 4) + 1 - 2 * (4) / 3) * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1)) - 2 * ((y + 4) - (4) + 8 / 3) * (((y + 4) - (4) + 8 / 3) - 1))) - ((4) + 1) * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1))) * (4 * ((2) + 3 - (4)) * (((2) + 3 - (4)) + 1) + 2 * (y + 4) * ((4) - 1) * (((2) + 3 - (4)) + 1) + (y + 4) * ((y + 4) - 1) * ((4) - 1) * (((4) - 1) - 1)) - 4 * (2 * ((y + 4) - (4) + 8 / 3) + ((2) - 1) * ((4) - 1)) * ((4) + 1) * ((y + 4) - 1) * ((2) + 3 - (4)) * (((2) + 3 - (4)) + 1)) =
      (360 : ℚ) * y ^ 3 + (3210 : ℚ) * y ^ 2 + (8730 : ℚ) * y + (5720 : ℚ) := by ring
  rw [hEq]
  positivity

theorem high_c5 (x : ℚ) (y : ℚ) (z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a : ℚ := x + z + 3; let b : ℚ := y + z + 4; let k : ℚ := z + 5
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * ((2 * ((((x + z + 3) + (y + z + 4) + 1 - 2 * (z + 5) / 3) * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1)) - 2 * ((y + z + 4) - (z + 5) + 8 / 3) * (((y + z + 4) - (z + 5) + 8 / 3) - 1))) - ((z + 5) + 1) * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1))) * (4 * ((x + z + 3) + 3 - (z + 5)) * (((x + z + 3) + 3 - (z + 5)) + 1) + 2 * (y + z + 4) * ((z + 5) - 1) * (((x + z + 3) + 3 - (z + 5)) + 1) + (y + z + 4) * ((y + z + 4) - 1) * ((z + 5) - 1) * (((z + 5) - 1) - 1)) - 4 * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1)) * ((z + 5) + 1) * ((y + z + 4) - 1) * ((x + z + 3) + 3 - (z + 5)) * (((x + z + 3) + 3 - (z + 5)) + 1)) by linarith
  have hEq : 9 * ((2 * ((((x + z + 3) + (y + z + 4) + 1 - 2 * (z + 5) / 3) * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1)) - 2 * ((y + z + 4) - (z + 5) + 8 / 3) * (((y + z + 4) - (z + 5) + 8 / 3) - 1))) - ((z + 5) + 1) * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1))) * (4 * ((x + z + 3) + 3 - (z + 5)) * (((x + z + 3) + 3 - (z + 5)) + 1) + 2 * (y + z + 4) * ((z + 5) - 1) * (((x + z + 3) + 3 - (z + 5)) + 1) + (y + z + 4) * ((y + z + 4) - 1) * ((z + 5) - 1) * (((z + 5) - 1) - 1)) - 4 * (2 * ((y + z + 4) - (z + 5) + 8 / 3) + ((x + z + 3) - 1) * ((z + 5) - 1)) * ((z + 5) + 1) * ((y + z + 4) - 1) * ((x + z + 3) + 3 - (z + 5)) * (((x + z + 3) + 3 - (z + 5)) + 1)) =
      (72 : ℚ) * x ^ 4 * z + (288 : ℚ) * x ^ 4 + (144 : ℚ) * x ^ 3 * y + (96 : ℚ) * x ^ 3 * z ^ 2 + (792 : ℚ) * x ^ 3 * z + (1872 : ℚ) * x ^ 3 + (18 : ℚ) * x ^ 2 * y ^ 2 * z ^ 3 + (234 : ℚ) * x ^ 2 * y ^ 2 * z ^ 2 + (1008 : ℚ) * x ^ 2 * y ^ 2 * z + (1296 : ℚ) * x ^ 2 * y ^ 2 + (36 : ℚ) * x ^ 2 * y * z ^ 4 + (588 : ℚ) * x ^ 2 * y * z ^ 3 + (3522 : ℚ) * x ^ 2 * y * z ^ 2 + (9216 : ℚ) * x ^ 2 * y * z + (8928 : ℚ) * x ^ 2 * y + (18 : ℚ) * x ^ 2 * z ^ 5 + (354 : ℚ) * x ^ 2 * z ^ 4 + (2730 : ℚ) * x ^ 2 * z ^ 3 + (10488 : ℚ) * x ^ 2 * z ^ 2 + (20192 : ℚ) * x ^ 2 * z + (15888 : ℚ) * x ^ 2 + (18 : ℚ) * x * y ^ 3 * z ^ 3 + (234 : ℚ) * x * y ^ 3 * z ^ 2 + (972 : ℚ) * x * y ^ 3 * z + (1296 : ℚ) * x * y ^ 3 + (69 : ℚ) * x * y ^ 2 * z ^ 4 + (1059 : ℚ) * x * y ^ 2 * z ^ 3 + (6180 : ℚ) * x * y ^ 2 * z ^ 2 + (16008 : ℚ) * x * y ^ 2 * z + (14832 : ℚ) * x * y ^ 2 + (84 : ℚ) * x * y * z ^ 5 + (1515 : ℚ) * x * y * z ^ 4 + (11061 : ℚ) * x * y * z ^ 3 + (40702 : ℚ) * x * y * z ^ 2 + (74812 : ℚ) * x * y * z + (53088 : ℚ) * x * y + (33 : ℚ) * x * z ^ 6 + (690 : ℚ) * x * z ^ 5 + (6009 : ℚ) * x * z ^ 4 + (27970 : ℚ) * x * z ^ 3 + (73220 : ℚ) * x * z ^ 2 + (101200 : ℚ) * x * z + (55968 : ℚ) * x + (18 : ℚ) * y ^ 3 * z ^ 4 + (264 : ℚ) * y ^ 3 * z ^ 3 + (1362 : ℚ) * y ^ 3 * z ^ 2 + (2916 : ℚ) * y ^ 3 * z + (2160 : ℚ) * y ^ 3 + (51 : ℚ) * y ^ 2 * z ^ 5 + (879 : ℚ) * y ^ 2 * z ^ 4 + (6014 : ℚ) * y ^ 2 * z ^ 3 + (20396 : ℚ) * y ^ 2 * z ^ 2 + (33816 : ℚ) * y ^ 2 * z + (20736 : ℚ) * y ^ 2 + (48 : ℚ) * y * z ^ 6 + (945 : ℚ) * y * z ^ 5 + (7873 : ℚ) * y * z ^ 4 + (35364 : ℚ) * y * z ^ 3 + (89590 : ℚ) * y * z ^ 2 + (119204 : ℚ) * y * z + (61392 : ℚ) * y + (15 : ℚ) * z ^ 7 + (330 : ℚ) * z ^ 6 + (3185 : ℚ) * z ^ 5 + (17368 : ℚ) * z ^ 4 + (57310 : ℚ) * z ^ 3 + (113020 : ℚ) * z ^ 2 + (120480 : ℚ) * z + (50112 : ℚ) := by ring
  rw [hEq]
  positivity

theorem high_c6 (x : ℚ) (y : ℚ) (z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a : ℚ := x + 2; let b : ℚ := x + z + y + 4; let k : ℚ := x + z + 5
    let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    0 ≤ 2 * M * (b - k + 2 + (a - 1 / 2) * r) - (k + 1) * T * (b - k + 2) := by
  dsimp only
  suffices h9 : 0 ≤ 9 * (2 * ((((x + 2) + (x + z + y + 4) + 1 - 2 * (x + z + 5) / 3) * (2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) + ((x + 2) - 1) * ((x + z + 5) - 1)) - 2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) * (((x + z + y + 4) - (x + z + 5) + 8 / 3) - 1))) * ((x + z + y + 4) - (x + z + 5) + 2 + ((x + 2) - 1 / 2) * ((x + z + 5) - 1)) - ((x + z + 5) + 1) * (2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) + ((x + 2) - 1) * ((x + z + 5) - 1)) * ((x + z + y + 4) - (x + z + 5) + 2)) by linarith
  have hEq : 9 * (2 * ((((x + 2) + (x + z + y + 4) + 1 - 2 * (x + z + 5) / 3) * (2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) + ((x + 2) - 1) * ((x + z + 5) - 1)) - 2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) * (((x + z + y + 4) - (x + z + 5) + 8 / 3) - 1))) * ((x + z + y + 4) - (x + z + 5) + 2 + ((x + 2) - 1 / 2) * ((x + z + 5) - 1)) - ((x + z + 5) + 1) * (2 * ((x + z + y + 4) - (x + z + 5) + 8 / 3) + ((x + 2) - 1) * ((x + z + 5) - 1)) * ((x + z + y + 4) - (x + z + 5) + 2)) =
      (24 : ℚ) * x ^ 5 + (18 : ℚ) * x ^ 4 * y + (54 : ℚ) * x ^ 4 * z + (318 : ℚ) * x ^ 4 + (36 : ℚ) * x ^ 3 * y * z + (252 : ℚ) * x ^ 3 * y + (36 : ℚ) * x ^ 3 * z ^ 2 + (507 : ℚ) * x ^ 3 * z + (1688 : ℚ) * x ^ 3 + (18 : ℚ) * x ^ 2 * y ^ 2 + (18 : ℚ) * x ^ 2 * y * z ^ 2 + (306 : ℚ) * x ^ 2 * y * z + (1152 : ℚ) * x ^ 2 * y + (6 : ℚ) * x ^ 2 * z ^ 3 + (204 : ℚ) * x ^ 2 * z ^ 2 + (1747 : ℚ) * x ^ 2 * z + (4430 : ℚ) * x ^ 2 + (18 : ℚ) * x * y ^ 2 * z + (120 : ℚ) * x * y ^ 2 + (54 : ℚ) * x * y * z ^ 2 + (690 : ℚ) * x * y * z + (2108 : ℚ) * x * y + (15 : ℚ) * x * z ^ 3 + (356 : ℚ) * x * z ^ 2 + (2540 : ℚ) * x * z + (5648 : ℚ) * x + (12 : ℚ) * y ^ 2 * z + (72 : ℚ) * y ^ 2 + (42 : ℚ) * y * z ^ 2 + (452 : ℚ) * y * z + (1200 : ℚ) * y + (9 : ℚ) * z ^ 3 + (198 : ℚ) * z ^ 2 + (1316 : ℚ) * z + (2712 : ℚ) := by ring
  rw [hEq]
  positivity

private def qC (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => a
  | 2 => a * (a - 1) / 2
  | 3 => a * (a - 1) * (a - 2) / 6
  | 4 => a * (a - 1) * (a - 2) * (a - 3) / 24
  | 5 => a * (a - 1) * (a - 2) * (a - 3) * (a - 4) / 120
  | _ => 0

private def qN (a e : ℚ) : ℕ → ℚ
  | 0 => (1 + e) / 2
  | 1 => (qC (a + 1) 1 - (1 + e) / 2) / 2
  | 2 => (qC (a + 1) 2 - (qC (a + 1) 1 - (1 + e) / 2) / 2) / 2
  | 3 => (qC (a + 1) 3 - (qC (a + 1) 2 - (qC (a + 1) 1 - (1 + e) / 2) / 2) / 2) / 2
  | 4 => (qC (a + 1) 4 - (qC (a + 1) 3 - (qC (a + 1) 2 - (qC (a + 1) 1 - (1 + e) / 2) / 2) / 2) / 2) / 2
  | 5 => (qC (a + 1) 5 - (qC (a + 1) 4 - (qC (a + 1) 3 - (qC (a + 1) 2 - (qC (a + 1) 1 - (1 + e) / 2) / 2) / 2) / 2) / 2) / 2
  | _ => 0

private def qP (a e : ℚ) : ℕ → ℚ
  | 0 => a + 1 + qN a e 0
  | j + 1 => (a + 1) * qC a (j + 1) + qN a e (j + 1) + qN a e j

private def qY (a e : ℚ) : ℕ → ℚ
  | 0 => 1 - e
  | j + 1 => qC a (j + 1)

private def qU (a ea b eb : ℚ) : ℕ → ℚ
  | 0 => qY a ea 0 * qP b eb 0
  | 1 => qY a ea 0 * qP b eb 1 + qY a ea 1 * qP b eb 0
  | 2 => qY a ea 0 * qP b eb 2 + qY a ea 1 * qP b eb 1 + qY a ea 2 * qP b eb 0
  | 3 => qY a ea 0 * qP b eb 3 + qY a ea 1 * qP b eb 2 + qY a ea 2 * qP b eb 1 + qY a ea 3 * qP b eb 0
  | 4 => qY a ea 0 * qP b eb 4 + qY a ea 1 * qP b eb 3 + qY a ea 2 * qP b eb 2 + qY a ea 3 * qP b eb 1 + qY a ea 4 * qP b eb 0
  | _ => 0

private def qV (a ea b eb : ℚ) : ℕ → ℚ
  | 0 => qP a ea 0 * qY b eb 0
  | 1 => qP a ea 0 * qY b eb 1 + qP a ea 1 * qY b eb 0
  | 2 => qP a ea 0 * qY b eb 2 + qP a ea 1 * qY b eb 1 + qP a ea 2 * qY b eb 0
  | 3 => qP a ea 0 * qY b eb 3 + qP a ea 1 * qY b eb 2 + qP a ea 2 * qY b eb 1 + qP a ea 3 * qY b eb 0
  | 4 => qP a ea 0 * qY b eb 4 + qP a ea 1 * qY b eb 3 + qP a ea 2 * qY b eb 2 + qP a ea 3 * qY b eb 1 + qP a ea 4 * qY b eb 0
  | _ => 0

theorem low_2_2_k1_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 + qV (2 * x + 2) (1) (2 * y + 2) (1) 0 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2 ≤ 2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 1 := by
  suffices h : 0 ≤ (1 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 1 - qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qV (2 * x + 2) (1) (2 * y + 2) (1) 0 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2) by linarith
  have hEq : (1 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 1 - qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qV (2 * x + 2) (1) (2 * y + 2) (1) 0 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2) =
      (32 : ℚ) * x ^ 2 * y ^ 2 + (96 : ℚ) * x ^ 2 * y + (64 : ℚ) * x ^ 2 + (96 : ℚ) * x * y ^ 2 + (288 : ℚ) * x * y + (192 : ℚ) * x + (64 : ℚ) * y ^ 2 + (192 : ℚ) * y + (128 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_2_k1_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 ≤ qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 := by
  suffices h : 0 ≤ (1 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3) by linarith
  have hEq : (1 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qU (2 * x + 2) (1) (2 * y + 2) (1) 0 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3) =
      (32 : ℚ) * x ^ 3 * y ^ 2 + (96 : ℚ) * x ^ 3 * y + (64 : ℚ) * x ^ 3 + (16 : ℚ) * x ^ 2 * y ^ 3 + (176 : ℚ) * x ^ 2 * y ^ 2 + (416 : ℚ) * x ^ 2 * y + (256 : ℚ) * x ^ 2 + (48 : ℚ) * x * y ^ 3 + (320 : ℚ) * x * y ^ 2 + (624 : ℚ) * x * y + (352 : ℚ) * x + (32 : ℚ) * y ^ 3 + (176 : ℚ) * y ^ 2 + (304 : ℚ) * y + (160 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_2_k2_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 + qV (2 * x + 2) (1) (2 * y + 2) (1) 1 * qU (2 * x + 2) (1) (2 * y + 2) (1) 3 ≤ 2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 - qV (2 * x + 2) (1) (2 * y + 2) (1) 1 * qU (2 * x + 2) (1) (2 * y + 2) (1) 3) by linarith
  have hEq : (3 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 2 - qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 - qV (2 * x + 2) (1) (2 * y + 2) (1) 1 * qU (2 * x + 2) (1) (2 * y + 2) (1) 3) =
      (64 : ℚ) * x ^ 4 * y ^ 2 + (192 : ℚ) * x ^ 4 * y + (128 : ℚ) * x ^ 4 + (288 : ℚ) * x ^ 3 * y ^ 3 + (1376 : ℚ) * x ^ 3 * y ^ 2 + (2256 : ℚ) * x ^ 3 * y + (1168 : ℚ) * x ^ 3 + (64 : ℚ) * x ^ 2 * y ^ 4 + (1376 : ℚ) * x ^ 2 * y ^ 3 + (5080 : ℚ) * x ^ 2 * y ^ 2 + (7048 : ℚ) * x ^ 2 * y + (3280 : ℚ) * x ^ 2 + (192 : ℚ) * x * y ^ 4 + (2256 : ℚ) * x * y ^ 3 + (7048 : ℚ) * x * y ^ 2 + (8760 : ℚ) * x * y + (3776 : ℚ) * x + (128 : ℚ) * y ^ 4 + (1168 : ℚ) * y ^ 3 + (3280 : ℚ) * y ^ 2 + (3776 : ℚ) * y + (1536 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_2_k2_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 4 ≤ qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 - qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 4) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 2) (1) 2 * qV (2 * x + 2) (1) (2 * y + 2) (1) 3 - qU (2 * x + 2) (1) (2 * y + 2) (1) 1 * qV (2 * x + 2) (1) (2 * y + 2) (1) 4) =
      (32 : ℚ) * x ^ 5 * y ^ 2 + (96 : ℚ) * x ^ 5 * y + (64 : ℚ) * x ^ 5 + (192 : ℚ) * x ^ 4 * y ^ 3 + (904 : ℚ) * x ^ 4 * y ^ 2 + (1464 : ℚ) * x ^ 4 * y + (752 : ℚ) * x ^ 4 + (160 : ℚ) * x ^ 3 * y ^ 4 + (1520 : ℚ) * x ^ 3 * y ^ 3 + (4628 : ℚ) * x ^ 3 * y ^ 2 + (5908 : ℚ) * x ^ 3 * y + (2640 : ℚ) * x ^ 3 + (48 : ℚ) * x ^ 2 * y ^ 5 + (816 : ℚ) * x ^ 2 * y ^ 4 + (4292 : ℚ) * x ^ 2 * y ^ 3 + (9860 : ℚ) * x ^ 2 * y ^ 2 + (10492 : ℚ) * x ^ 2 * y + (4156 : ℚ) * x ^ 2 + (144 : ℚ) * x * y ^ 5 + (1392 : ℚ) * x * y ^ 4 + (5268 : ℚ) * x * y ^ 3 + (9748 : ℚ) * x * y ^ 2 + (8844 : ℚ) * x * y + (3116 : ℚ) * x + (96 : ℚ) * y ^ 5 + (736 : ℚ) * y ^ 4 + (2304 : ℚ) * y ^ 3 + (3644 : ℚ) * y ^ 2 + (2892 : ℚ) * y + (912 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_3_k1_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 + qV (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 ≤ 2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 := by
  suffices h : 0 ≤ (1 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qV (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2) by linarith
  have hEq : (1 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qV (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2) =
      (48 : ℚ) * x ^ 3 * y + (96 : ℚ) * x ^ 3 + (176 : ℚ) * x ^ 2 * y + (352 : ℚ) * x ^ 2 + (224 : ℚ) * x * y + (448 : ℚ) * x + (96 : ℚ) * y + (192 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_3_k1_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 ≤ qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 := by
  suffices h : 0 ≤ (1 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3) by linarith
  have hEq : (1 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 0 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3) =
      (32 : ℚ) * x ^ 4 * y + (64 : ℚ) * x ^ 4 + (32 : ℚ) * x ^ 3 * y ^ 2 + (248 : ℚ) * x ^ 3 * y + (368 : ℚ) * x ^ 3 + (16 : ℚ) * x ^ 2 * y ^ 3 + (192 : ℚ) * x ^ 2 * y ^ 2 + (740 : ℚ) * x ^ 2 * y + (840 : ℚ) * x ^ 2 + (48 : ℚ) * x * y ^ 3 + (368 : ℚ) * x * y ^ 2 + (996 : ℚ) * x * y + (904 : ℚ) * x + (32 : ℚ) * y ^ 3 + (208 : ℚ) * y ^ 2 + (472 : ℚ) * y + (368 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_3_k2_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 + qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 3 ≤ 2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 - qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 3) by linarith
  have hEq : (3 : ℚ) * (2 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 2 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 - qV (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qU (2 * x + 2) (1) (2 * y + 3) (-1) 3) =
      (64 : ℚ) * x ^ 5 * y + (128 : ℚ) * x ^ 5 + (256 : ℚ) * x ^ 4 * y ^ 2 + (1312 : ℚ) * x ^ 4 * y + (1600 : ℚ) * x ^ 4 + (96 : ℚ) * x ^ 3 * y ^ 3 + (1712 : ℚ) * x ^ 3 * y ^ 2 + (6120 : ℚ) * x ^ 3 * y + (6160 : ℚ) * x ^ 3 + (64 : ℚ) * x ^ 2 * y ^ 4 + (800 : ℚ) * x ^ 2 * y ^ 3 + (5176 : ℚ) * x ^ 2 * y ^ 2 + (13284 : ℚ) * x ^ 2 * y + (11240 : ℚ) * x ^ 2 + (192 : ℚ) * x * y ^ 4 + (1776 : ℚ) * x * y ^ 3 + (7504 : ℚ) * x * y ^ 2 + (14660 : ℚ) * x * y + (10440 : ℚ) * x + (128 : ℚ) * y ^ 4 + (1072 : ℚ) * y ^ 3 + (3784 : ℚ) * y ^ 2 + (6248 : ℚ) * y + (3888 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_2_3_k2_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 4 ≤ qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 4) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 2) (1) (2 * y + 3) (-1) 2 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 3 - qU (2 * x + 2) (1) (2 * y + 3) (-1) 1 * qV (2 * x + 2) (1) (2 * y + 3) (-1) 4) =
      (32 : ℚ) * x ^ 6 * y + (64 : ℚ) * x ^ 6 + (160 : ℚ) * x ^ 5 * y ^ 2 + (776 : ℚ) * x ^ 5 * y + (912 : ℚ) * x ^ 5 + (192 : ℚ) * x ^ 4 * y ^ 3 + (1736 : ℚ) * x ^ 4 * y ^ 2 + (4856 : ℚ) * x ^ 4 * y + (4304 : ℚ) * x ^ 4 + (160 : ℚ) * x ^ 3 * y ^ 4 + (1856 : ℚ) * x ^ 3 * y ^ 3 + (8060 : ℚ) * x ^ 3 * y ^ 2 + (15246 : ℚ) * x ^ 3 * y + (10540 : ℚ) * x ^ 3 + (48 : ℚ) * x ^ 2 * y ^ 5 + (944 : ℚ) * x ^ 2 * y ^ 4 + (6124 : ℚ) * x ^ 2 * y ^ 3 + (18392 : ℚ) * x ^ 2 * y ^ 2 + (26500 : ℚ) * x ^ 2 * y + (14856 : ℚ) * x ^ 2 + (144 : ℚ) * x * y ^ 5 + (1776 : ℚ) * x * y ^ 4 + (8556 : ℚ) * x * y ^ 3 + (20384 : ℚ) * x * y ^ 2 + (24182 : ℚ) * x * y + (11468 : ℚ) * x + (96 : ℚ) * y ^ 5 + (992 : ℚ) * y ^ 4 + (4096 : ℚ) * y ^ 3 + (8476 : ℚ) * y ^ 2 + (8816 : ℚ) * y + (3696 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_2_k1_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 + qV (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 ≤ 2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 := by
  suffices h : 0 ≤ (1 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qV (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2) by linarith
  have hEq : (1 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qV (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2) =
      (48 : ℚ) * x * y ^ 3 + (176 : ℚ) * x * y ^ 2 + (224 : ℚ) * x * y + (96 : ℚ) * x + (96 : ℚ) * y ^ 3 + (352 : ℚ) * y ^ 2 + (448 : ℚ) * y + (192 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_2_k1_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 ≤ qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 0 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3) =
      (144 : ℚ) * x ^ 2 * y ^ 3 + (600 : ℚ) * x ^ 2 * y ^ 2 + (888 : ℚ) * x ^ 2 * y + (432 : ℚ) * x ^ 2 + (64 : ℚ) * x * y ^ 4 + (824 : ℚ) * x * y ^ 3 + (2708 : ℚ) * x * y ^ 2 + (3604 : ℚ) * x * y + (1656 : ℚ) * x + (128 : ℚ) * y ^ 4 + (1072 : ℚ) * y ^ 3 + (3016 : ℚ) * y ^ 2 + (3656 : ℚ) * y + (1584 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_2_k2_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 + qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 3 ≤ 2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 - qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 3) by linarith
  have hEq : (3 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 2 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 - qV (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qU (2 * x + 3) (-1) (2 * y + 2) (1) 3) =
      (64 : ℚ) * x ^ 4 * y ^ 2 + (192 : ℚ) * x ^ 4 * y + (128 : ℚ) * x ^ 4 + (96 : ℚ) * x ^ 3 * y ^ 3 + (800 : ℚ) * x ^ 3 * y ^ 2 + (1776 : ℚ) * x ^ 3 * y + (1072 : ℚ) * x ^ 3 + (256 : ℚ) * x ^ 2 * y ^ 4 + (1712 : ℚ) * x ^ 2 * y ^ 3 + (5176 : ℚ) * x ^ 2 * y ^ 2 + (7504 : ℚ) * x ^ 2 * y + (3784 : ℚ) * x ^ 2 + (64 : ℚ) * x * y ^ 5 + (1312 : ℚ) * x * y ^ 4 + (6120 : ℚ) * x * y ^ 3 + (13284 : ℚ) * x * y ^ 2 + (14660 : ℚ) * x * y + (6248 : ℚ) * x + (128 : ℚ) * y ^ 5 + (1600 : ℚ) * y ^ 4 + (6160 : ℚ) * y ^ 3 + (11240 : ℚ) * y ^ 2 + (10440 : ℚ) * y + (3888 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_2_k2_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 4 ≤ qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 4) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 2) (1) 2 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 3 - qU (2 * x + 3) (-1) (2 * y + 2) (1) 1 * qV (2 * x + 3) (-1) (2 * y + 2) (1) 4) =
      (32 : ℚ) * x ^ 5 * y ^ 2 + (96 : ℚ) * x ^ 5 * y + (64 : ℚ) * x ^ 5 + (64 : ℚ) * x ^ 4 * y ^ 3 + (504 : ℚ) * x ^ 4 * y ^ 2 + (1096 : ℚ) * x ^ 4 * y + (656 : ℚ) * x ^ 4 + (160 : ℚ) * x ^ 3 * y ^ 4 + (1232 : ℚ) * x ^ 3 * y ^ 3 + (4020 : ℚ) * x ^ 3 * y ^ 2 + (5956 : ℚ) * x ^ 3 * y + (3008 : ℚ) * x ^ 3 + (112 : ℚ) * x ^ 2 * y ^ 5 + (1408 : ℚ) * x ^ 2 * y ^ 4 + (6360 : ℚ) * x ^ 2 * y ^ 3 + (14390 : ℚ) * x ^ 2 * y ^ 2 + (16422 : ℚ) * x ^ 2 * y + (7096 : ℚ) * x ^ 2 + (32 : ℚ) * x * y ^ 6 + (592 : ℚ) * x * y ^ 5 + (3964 : ℚ) * x * y ^ 4 + (12976 : ℚ) * x * y ^ 3 + (23211 : ℚ) * x * y ^ 2 + (21937 : ℚ) * x * y + (8298 : ℚ) * x + (64 : ℚ) * y ^ 6 + (736 : ℚ) * y ^ 5 + (3576 : ℚ) * y ^ 4 + (9344 : ℚ) * y ^ 3 + (13982 : ℚ) * y ^ 2 + (11370 : ℚ) * y + (3828 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_3_k1_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 + qV (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 ≤ 2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 := by
  suffices h : 0 ≤ (1 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qV (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2) by linarith
  have hEq : (1 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qV (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2) =
      (16 : ℚ) * x ^ 3 * y + (32 : ℚ) * x ^ 3 + (96 : ℚ) * x ^ 2 * y ^ 2 + (472 : ℚ) * x ^ 2 * y + (560 : ℚ) * x ^ 2 + (16 : ℚ) * x * y ^ 3 + (472 : ℚ) * x * y ^ 2 + (1832 : ℚ) * x * y + (1904 : ℚ) * x + (32 : ℚ) * y ^ 3 + (560 : ℚ) * y ^ 2 + (1904 : ℚ) * y + (1824 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_3_k1_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 ≤ qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 0 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3) =
      (32 : ℚ) * x ^ 4 * y + (64 : ℚ) * x ^ 4 + (192 : ℚ) * x ^ 3 * y ^ 2 + (984 : ℚ) * x ^ 3 * y + (1200 : ℚ) * x ^ 3 + (144 : ℚ) * x ^ 2 * y ^ 3 + (1752 : ℚ) * x ^ 2 * y ^ 2 + (5788 : ℚ) * x ^ 2 * y + (5720 : ℚ) * x ^ 2 + (64 : ℚ) * x * y ^ 4 + (968 : ℚ) * x * y ^ 3 + (5612 : ℚ) * x * y ^ 2 + (13372 : ℚ) * x * y + (11016 : ℚ) * x + (128 : ℚ) * y ^ 4 + (1360 : ℚ) * y ^ 3 + (5752 : ℚ) * y ^ 2 + (10952 : ℚ) * y + (7728 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_3_k2_sym (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 + qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 3 ≤ 2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 := by
  suffices h : 0 ≤ (3 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 - qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 3) by linarith
  have hEq : (3 : ℚ) * (2 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 2 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 - qV (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qU (2 * x + 3) (-1) (2 * y + 3) (-1) 3) =
      (64 : ℚ) * x ^ 5 * y + (128 : ℚ) * x ^ 5 + (128 : ℚ) * x ^ 4 * y ^ 2 + (992 : ℚ) * x ^ 4 * y + (1472 : ℚ) * x ^ 4 + (288 : ℚ) * x ^ 3 * y ^ 3 + (2384 : ℚ) * x ^ 3 * y ^ 2 + (7576 : ℚ) * x ^ 3 * y + (7920 : ℚ) * x ^ 3 + (128 : ℚ) * x ^ 2 * y ^ 4 + (2384 : ℚ) * x ^ 2 * y ^ 3 + (12368 : ℚ) * x ^ 2 * y ^ 2 + (27392 : ℚ) * x ^ 2 * y + (22336 : ℚ) * x ^ 2 + (64 : ℚ) * x * y ^ 5 + (992 : ℚ) * x * y ^ 4 + (7576 : ℚ) * x * y ^ 3 + (27392 : ℚ) * x * y ^ 2 + (47366 : ℚ) * x * y + (31948 : ℚ) * x + (128 : ℚ) * y ^ 5 + (1472 : ℚ) * y ^ 4 + (7920 : ℚ) * y ^ 3 + (22336 : ℚ) * y ^ 2 + (31948 : ℚ) * y + (18456 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem low_3_3_k2_sgl (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 4 ≤ qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 := by
  suffices h : 0 ≤ (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 4) by linarith
  have hEq : (3 : ℚ) * (qU (2 * x + 3) (-1) (2 * y + 3) (-1) 2 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 3 - qU (2 * x + 3) (-1) (2 * y + 3) (-1) 1 * qV (2 * x + 3) (-1) (2 * y + 3) (-1) 4) =
      (32 : ℚ) * x ^ 6 * y + (64 : ℚ) * x ^ 6 + (96 : ℚ) * x ^ 5 * y ^ 2 + (632 : ℚ) * x ^ 5 * y + (880 : ℚ) * x ^ 5 + (192 : ℚ) * x ^ 4 * y ^ 3 + (1736 : ℚ) * x ^ 4 * y ^ 2 + (5448 : ℚ) * x ^ 4 * y + (5488 : ℚ) * x ^ 4 + (160 : ℚ) * x ^ 3 * y ^ 4 + (2240 : ℚ) * x ^ 3 * y ^ 3 + (10988 : ℚ) * x ^ 3 * y ^ 2 + (23594 : ℚ) * x ^ 3 * y + (18596 : ℚ) * x ^ 3 + (112 : ℚ) * x ^ 2 * y ^ 5 + (1696 : ℚ) * x ^ 2 * y ^ 4 + (10872 : ℚ) * x ^ 2 * y ^ 3 + (35058 : ℚ) * x ^ 2 * y ^ 2 + (56436 : ℚ) * x ^ 2 * y + (36064 : ℚ) * x ^ 2 + (32 : ℚ) * x * y ^ 6 + (688 : ℚ) * x * y ^ 5 + (5596 : ℚ) * x * y ^ 4 + (23864 : ℚ) * x * y ^ 3 + (57021 : ℚ) * x * y ^ 2 + (72594 : ℚ) * x * y + (38448 : ℚ) * x + (64 : ℚ) * y ^ 6 + (928 : ℚ) * y ^ 5 + (5688 : ℚ) * y ^ 4 + (19088 : ℚ) * y ^ 3 + (37010 : ℚ) * y ^ 2 + (39204 : ℚ) * y + (17664 : ℚ) := by
    simp only [qU, qV, qP, qY, qN, qC]
    ring
  rw [hEq]
  positivity

theorem dispatch_many (a b k : ℕ) (ha : 2 ≤ a) (he : a%2=0)
    (hk : 3 ≤ k) (hb : k-1 ≤ b) (hu : k ≤ a+2)
    (exc3 : a = 2 → k = 3 → 13 ≤ b) (exc4 : a = 2 → k = 4 → 4 ≤ b) :
    let a : ℚ := a; let b : ℚ := b; let k : ℚ := k
    let u : ℚ := a + 3 - k; let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    let D : ℚ := 4 * u * (u + 1) + 2 * b * r * (u + 1) + b * (b - 1) * r * (r - 1)
    0 ≤ (2 * M - (k + 1) * T) * D - 4 * T * (k + 1) * (b - 1) * u * (u + 1) := by
  dsimp only
  by_cases K : k = 3
  · subst k
    by_cases A : a = 2
    · have h : (13:ℚ) ≤ b := by exact_mod_cast exc3 A rfl
      subst a
      have c := high_c2 ((b:ℚ)-13) (by linarith)
      dsimp only at c
      rw [sub_add_cancel] at c
      push_cast
      exact c
    · have H : (4:ℚ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
      have I : (2:ℚ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
      have c := high_c1 ((a:ℚ)-4) ((b:ℚ)-2) (by linarith) (by linarith)
      dsimp only at c
      rw [sub_add_cancel,sub_add_cancel] at c
      push_cast
      exact c
  by_cases J : k = 4
  · subst k
    by_cases A : a = 2
    · have h : (4:ℚ) ≤ b := by exact_mod_cast exc4 A rfl
      subst a
      have c := high_c4 ((b:ℚ)-4) (by linarith)
      dsimp only at c
      rw [sub_add_cancel] at c
      push_cast
      exact c
    · have H : (3:ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
      have I : (3:ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
      have c := high_c3 ((a:ℚ)-3) ((b:ℚ)-3) (by linarith) (by linarith)
      dsimp only at c
      rw [sub_add_cancel,sub_add_cancel] at c
      push_cast
      exact c
  have H : (k:ℚ) ≤ a+2 := by exact_mod_cast hu
  have I : (k:ℚ) ≤ b+1 := by exact_mod_cast (show k ≤ b+1 by omega)
  have L : (5:ℚ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  have c := high_c5 ((a:ℚ)+2-k) ((b:ℚ)+1-k) ((k:ℚ)-5)
    (by linarith) (by linarith) (by linarith)
  dsimp only at c
  rw [show (a:ℚ)+2-k+(k-5:ℚ)+3 = a by ring,
      show (b:ℚ)+1-k+(k-5:ℚ)+4 = b by ring,sub_add_cancel] at c
  exact c

theorem dispatch_few (a b k : ℕ) (ha : 2 ≤ a) (hb : k-1 ≤ b) (hu : a+3 ≤ k) :
    let a : ℚ := a; let b : ℚ := b; let k : ℚ := k
    let r : ℚ := k - 1
    let L : ℚ := b - k + 8 / 3; let T : ℚ := 2 * L + (a - 1) * r
    let M : ℚ := (a + b + 1 - 2 * k / 3) * T - 2 * L * (L - 1)
    0 ≤ 2 * M * (b - k + 2 + (a - 1 / 2) * r) - (k + 1) * T * (b - k + 2) := by
  have H : (a:ℚ)+3 ≤ k := by exact_mod_cast hu
  have I : (k:ℚ) ≤ b+1 := by exact_mod_cast (show k ≤ b+1 by omega)
  have L : (2:ℚ) ≤ a := by exact_mod_cast ha
  have c := high_c6 ((a:ℚ)-2) ((b:ℚ)+1-k) ((k:ℚ)-a-3)
    (by linarith) (by linarith) (by linarith)
  dsimp only at c
  rw [show (a:ℚ)-2+((k:ℚ)-a-3)+((b:ℚ)+1-k)+4 = b by ring,
      show (a:ℚ)-2+((k:ℚ)-a-3)+5 = k by ring,sub_add_cancel] at c
  exact c

end MixedCerts

namespace NecklaceScalar

theorem finish {k U V A B T M n : ℚ} (hk : 0 < k) (hT : 0 < T)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hU : M * U ≤ T * ((n+1)*U-k*((k+1)*A+(k-n)*U)))
    (hV : -(k+1)*T*(k*B+(k-1-n)*V) ≤ M * V) : A*V ≤ U*B := by
  apply le_of_mul_le_mul_left _ (show 0 < k * (k+1) * T by positivity)
  linarith only [mul_le_mul_of_nonneg_right hU hv, mul_le_mul_of_nonneg_right hV hu]

theorem case2U {k E a L p T U n : ℚ} (hk : 0 < k) (ht : 0 < T)
    (h : E ≤ a*p+2/3*U) (hbound : T*(k*a*p) ≤ 2*L*(L-1)*U) :
    ((n+1-2*k/3)*T-2*L*(L-1))*U ≤ T*((n+1)*U-k*E) := by
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ k*T by positivity), hbound]

theorem many {k E b p W T M V u D : ℚ}
    (hk : 0 < k) (hb : 1 ≤ b) (ht : 0 < T) (hd : 0 < D) (hv : 0 ≤ V)
    (h : -b*p - W/2 ≤ E) (hw : W + 2*p ≤ V)
    (hl : D*p ≤ 2*u*(u+1)*V)
    (hc : 0 ≤ (2*M-(k+1)*T)*D-4*T*(k+1)*(b-1)*u*(u+1)) :
    -(k+1)*T*E ≤ M*V := by
  have hb' : 0 ≤ b-1 := by linarith only [hb]
  have HE : -2*E ≤ V + 2*(b-1)*p := by linarith only [hw,h]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left HE (show 0 ≤ D*(k+1)*T by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ T*(k+1)*(b-1) by positivity),
    mul_nonneg hc hv]

theorem few {k E W T M V R S : ℚ}
    (hk : 0 < k) (ht : 0 < T) (hs : 0 < S) (hv : 0 ≤ V)
    (h : -W/2 ≤ E) (hl : S*W ≤ R*V)
    (hc : 0 ≤ 2*M*S-(k+1)*T*R) :
    -(k+1)*T*E ≤ M*V := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ S*(k+1)*T by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ T*(k+1) by positivity),
    mul_nonneg hc hv]

theorem first {k E b p V u D : ℚ}
    (hk : 3 ≤ k) (hb : 3 ≤ b) (hu : 1 ≤ u) (hv : 0 ≤ V)
    (h : -b*p ≤ E)
    (hl : D*p ≤ 2*u*(u+1)*V)
    (hd : D = 4*u*(u+1)+2*b*(k-1)*(u+1)+b*(b-1)*(k-1)*(k-2)) :
    -(k+1)*E ≤ (u+b-2)*V := by
  have Hu : 0 < u := by linarith
  have Hb : 0 < b := by linarith
  have Hk : 0 < k := by linarith
  have Hk1 : 0 < k-1 := by linarith
  have Hk2 : 0 < k-2 := by linarith
  have Hb1 : 0 < b-1 := by linarith
  have HD : 0 < D := by rw [hd]; positivity
  have Hc : 2*u*(u+1)*(k+1)*b ≤ (u+b-2)*D := by
    have H₁ : 2 ≤ (b-2)*b*(k-1) := by
      have A : 1 ≤ b-2 := by linarith
      have B : 2 ≤ k-1 := by linarith
      have C : 1*3 ≤ (b-2)*b := mul_le_mul A hb (by norm_num) (by linarith)
      linarith only [mul_le_mul C B (by norm_num) (by linarith)]
    have H₂ : 0 ≤ 2*u*u-4*u+(b-2)*b*(k-1) := by nlinarith only [H₁,sq_nonneg (u-1)]
    have H₃ : 0 < u+b-2 := by linarith
    rw [hd]
    linarith only [mul_nonneg H₂ (show 0 ≤ u+1 by positivity),
      show 0 ≤ (u+b-2)*b*(b-1)*(k-1)*(k-2) by positivity]
  apply le_of_mul_le_mul_left _ HD
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ D*(k+1) by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (k+1)*b by positivity),
    mul_le_mul_of_nonneg_right Hc hv]

theorem high (a b k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 3 ≤ k)
    (hD : k < a+b+1)
    (exc3 : a = 2 → k = 3 → 13 ≤ b) (exc4 : a = 2 → k = 4 → 4 ≤ b)
    (U V A B p q w : ℚ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : w ≤ V)
    (hp0 : b+1 < k → p = 0) (hq0 : a+1 < k-1 → q = 0)
    (hw0 : b < k-1 → w = 0)
    (hwq : b%2=1 → w+2*q ≤ V)
    (hU : ((k:ℚ)+1)*A+((k:ℚ)-a-b)*U ≤ (if a%2=0 then (a:ℚ) else -(a:ℚ))*p + U)
    (hUs : a%2=0 → k-1 ≤ b →
      ((k:ℚ)+1)*A+((k:ℚ)-a-b)*U ≤ (a:ℚ)*p + (2/3:ℚ)*U)
    (hV : (if b%2=0 then (b:ℚ) else -(b:ℚ))*q -
      (if a%2=0 then (1/2:ℚ)*w else 0) ≤ (k:ℚ)*B+((k:ℚ)-1-a-b)*V)
    (hU2 : a%2=0 → k-1 ≤ b →
      let L : ℚ := (b:ℚ)-k+8/3
      (2*L+((a:ℚ)-1)*((k:ℚ)-1))*((k:ℚ)*a*p) ≤ 2*L*(L-1)*U)
    (hV3 : b%2=1 → k-1 ≤ a+1 →
      let r : ℚ := (k:ℚ)-1
      let u : ℚ := (a:ℚ)+3-k
      (4*u*(u+1)+2*b*r*(u+1)+(b:ℚ)*(b-1)*r*(r-1))*q ≤ 2*u*(u+1)*V)
    (hW : k-1 ≤ b → ((b:ℚ)-k+2+((a:ℚ)-1/2)*((k:ℚ)-1))*w ≤
      ((b:ℚ)-k+2)*V) : A*V ≤ U*B := by
  let u := (a:ℚ)+3-k
  let r := (k:ℚ)-1
  let D := 4*u*(u+1)+2*b*r*(u+1)+(b:ℚ)*(b-1)*r*(r-1)
  let n := (a:ℚ)+(b:ℚ)
  let E := ((k:ℚ)+1)*A+((k:ℚ)-n)*U
  let F := (k:ℚ)*B+((k:ℚ)-1-n)*V
  have haQ : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hbQ : (2:ℚ) ≤ b := by exact_mod_cast hb
  have hkQ : (3:ℚ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℚ) := by linarith
  have hr : 2 ≤ r := by unfold r; linarith
  have hbn : 0 ≤ (b:ℚ)*q := by positivity
  have hap : 0 ≤ (a:ℚ)*p := by positivity
  have hVf : (if b%2=0 then (b:ℚ) else -(b:ℚ))*q -
      (if a%2=0 then (1/2:ℚ)*w else 0) ≤ F := by
    unfold F n
    linarith only [hV]
  by_cases H : a%2=0 ∧ k-1 ≤ b
  · obtain ⟨he,hkb⟩ := H
    let L := (b:ℚ)-k+8/3
    let T := 2*L+((a:ℚ)-1)*r
    let M := (n+1-2*(k:ℚ)/3)*T-2*L*(L-1)
    have hkbQ : (k:ℚ) ≤ b+1 := by exact_mod_cast (show k ≤ b+1 by omega)
    have hL : 0 < L := by unfold L; linarith
    have hT : 0 < T := by
      unfold T
      have ha1 : 0 < (a:ℚ)-1 := by linarith
      have hr1 : 0 < r := by linarith
      positivity
    apply finish (M := M) (n := n) hk0 hT hu hv
    · have HE : E ≤ (a:ℚ)*p+2/3*U := by
        unfold E n
        linarith only [hUs he hkb]
      exact case2U hk0 hT HE (hU2 he hkb)
    rw [if_pos he] at hVf
    by_cases hku : k ≤ a+2
    · have hkuQ : (k:ℚ) ≤ a+2 := by exact_mod_cast hku
      have hdu : 0 < u := by unfold u; linarith
      have ha1 : 0 < (b:ℚ)-1 := by linarith
      have hr1 : 0 < r-1 := by linarith
      have hr0 : 0 < r := by linarith
      have hd : 0 < D := by unfold D; positivity
      have hc := MixedCerts.dispatch_many a b k ha he hk hkb hku exc3 exc4
      by_cases O : b%2=1
      · rw [if_neg (by omega : ¬b%2=0)] at hVf
        exact many (u := u) (b := b) (W := w) (p := q) hk0 (by linarith) hT hd hv
          (by change -(b:ℚ)*q-w/2 ≤ F; linarith only [hVf])
          (hwq O) (hV3 O (by omega)) hc
      · rw [if_pos (by omega : b%2=0)] at hVf
        refine many (u := u) (b := b) (W := w) (p := 0) hk0 (by linarith) hT hd hv
          ?_ (by linarith) ?_ hc
        · change -(b:ℚ)*0-w/2 ≤ F
          linarith only [hVf,hbn]
        · rw [mul_zero]; positivity
    · have hc := MixedCerts.dispatch_few a b k ha hkb (by omega)
      have hs : 0 < (b:ℚ)-k+2+((a:ℚ)-1/2)*((k:ℚ)-1) := by
        have h1 : 0 < (b:ℚ)-k+2 := by linarith
        have h2 : 0 < (a:ℚ)-1/2 := by linarith
        have h3 : 0 < (k:ℚ)-1 := by linarith
        positivity
      rw [hq0 (by omega),mul_zero] at hVf
      exact few hk0 hT hs hv (by change -w/2 ≤ F; linarith only [hVf]) (hW hkb) hc
  · have HE : E ≤ U := by
      unfold E n
      by_cases he : a%2=0
      · rw [if_pos he,hp0 (by omega)] at hU
        linarith only [hU]
      · rw [if_neg he] at hU
        linarith only [hU,hap]
    have HF : (if b%2=0 then (b:ℚ) else -(b:ℚ))*q ≤ F := by
      split_ifs at hVf ⊢ <;> first | linarith only [hVf] | linarith only [hVf,hw0 (by omega)]
    apply finish (T := 1) (M := n+1-k) (n := n) hk0 (by decide) hu hv
    · change (n+1-k)*U ≤ 1*((n+1)*U-k*E)
      linarith only [mul_le_mul_of_nonneg_left HE hk0.le]
    change -((k:ℚ)+1)*1*F ≤ (n+1-k)*V
    by_cases O : b%2=1 ∧ k-1 ≤ a+1
    · rw [if_neg (by omega : ¬b%2=0)] at HF
      have hku : (k:ℚ) ≤ a+2 := by exact_mod_cast (show k ≤ a+2 by omega)
      have hb3 : (3:ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
      have firstBound := first (u := u) (D := D) hkQ hb3 (by unfold u; linarith) hv HF
        (hV3 O.1 O.2) (by unfold D r; ring)
      unfold n
      unfold u at firstBound
      linarith only [firstBound]
    · have hf : 0 ≤ F := by
        by_cases e : b%2=0
        · rw [if_pos e] at HF; exact hbn.trans HF
        · rw [hq0 (by omega), mul_zero] at HF; exact HF
      have hdk : (k:ℚ) < n+1 := by unfold n; exact_mod_cast hD
      have non : 0 ≤ (n+1-k)*V := mul_nonneg (by linarith only [hdk]) hv
      linarith only [non, mul_nonneg hk0.le hf, hf]

end NecklaceScalar

/-!
## Part 1: Normalized (x, y, z) pack (desk #2539685)
Z = (X + 2) * x + z, P = (X + 1) * y, N = z,
so (X + 1) * F + (X + 2) * P = (X + 1) * (X + 2) * (x + y + z).
-/

private noncomputable def normCounts : Network → ℕ[X] × ℕ[X] × ℕ[X]
  | .edge => (0, 0, 1)
  | .series a b =>
      let (xa, ya, za) := normCounts a
      let (xb, yb, zb) := normCounts b
      ((X + 2) * (xa * xb),
       (X + 2) * (ya * (xb + zb) + (xa + za) * yb),
       (X + 2) * (xa * zb + za * xb + za * zb))
  | .parallel a b =>
      let (xa, ya, za) := normCounts a
      let (xb, yb, zb) := normCounts b
      ((X + 1) * (xa * (yb + zb) + (ya + za) * xb) + za * zb,
       (X + 1) * (ya * yb) + za * zb,
       (X + 1) * (ya * zb + za * yb) + X * (za * zb))

theorem normCounts_spec (g : Network) :
    let (x, y, z) := normCounts g
    (ratioCounts g).zeroRatio = (X + 2) * x + z ∧
    (ratioCounts g).pole = (X + 1) * y ∧
    (ratioCounts g).nonzeroRatio = z := by
  induction g with
  | edge =>
    simp [normCounts, ratioCounts]
  | series a b iha ihb =>
    rcases iha with ⟨hza, hpa, hna⟩
    rcases ihb with ⟨hzb, hpb, hnb⟩
    simp only [normCounts, ratioCounts, seriesCounts, finiteRatioCount, hza, hpa, hna, hzb, hpb, hnb]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  | parallel a b iha ihb =>
    rcases iha with ⟨hza, hpa, hna⟩
    rcases ihb with ⟨hzb, hpb, hnb⟩
    simp only [normCounts, ratioCounts, seriesCounts, reverseRatio, finiteRatioCount,
      hza, hpa, hna, hzb, hpb, hnb]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem h2_eq_T (b : Network) :
    let (x, y, z) := normCounts b
    (X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole =
      (X + 1) * (X + 2) * (x + y + z) := by
  have ⟨hz, hp, hn⟩ := normCounts_spec b
  simp only [complementPolynomial, finiteRatioCount, hz, hp, hn]
  ring

/-!
## Part 2: Bundle polynomials NPoly, PPoly, YPoly and parallel-edge / necklace bridge
-/

private noncomputable def NPoly : ℕ → ℕ[X]
  | 0 => 0
  | 1 => 1
  | m + 2 => (X + 1) * NPoly m + X * NPoly (m + 1)

private noncomputable def PPoly (a : ℕ) : ℕ[X] :=
  C (a + 1) * (X + 1) ^ a + (X + 1) * NPoly (a + 1)

private noncomputable def YPoly (a : ℕ) : ℕ[X] :=
  (Finset.Icc 1 a).sum (fun j => C (a.choose j) * X ^ j) + if a % 2 = 1 then C 2 else 0

private theorem NPoly_add_prev (m : ℕ) : NPoly (m + 1) + NPoly m = (X + 1) ^ m := by
  induction m with
  | zero => simp [NPoly]
  | succ m ih =>
    cases m with
    | zero => simp [NPoly]
    | succ k =>
      have hrec : NPoly (k + 3) = (X + 1) * NPoly (k + 1) + X * NPoly (k + 2) := rfl
      calc
        NPoly (k + 3) + NPoly (k + 2)
            = (X + 1) * (NPoly (k + 2) + NPoly (k + 1)) := by rw [hrec]; ring
        _ = (X + 1) * (X + 1) ^ (k + 1) := by rw [ih]
        _ = (X + 1) ^ (k + 2) := by rw [← pow_succ']

theorem S_add_prev (m : ℕ) :
    (X + 1) * NPoly (m + 1) + (X + 1) * NPoly m = (X + 1) ^ (m + 1) := by
  calc
    (X + 1) * NPoly (m + 1) + (X + 1) * NPoly m
        = (X + 1) * (NPoly (m + 1) + NPoly m) := by ring
    _ = (X + 1) * (X + 1) ^ m := by rw [NPoly_add_prev]
    _ = (X + 1) ^ (m + 1) := by rw [pow_succ']

private theorem coeff_X_add_one_pow (m j : ℕ) :
    (((X + 1) : ℕ[X]) ^ m).coeff j = m.choose j := by
  rw [add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, coeff_X_pow_mul']
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    split_ifs with hle
    · have hne : j - b ≠ 0 := by omega
      change (C (m.choose b)).coeff (j - b) = 0
      rw [coeff_C]
      simp [hne]
    · rfl
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem S_coeff_add_prev (m j : ℕ) :
    ((X + 1) * NPoly (m + 1)).coeff j + ((X + 1) * NPoly m).coeff j = (m + 1).choose j := by
  rw [← coeff_add, S_add_prev, coeff_X_add_one_pow]

private theorem YPoly_coeff (a j : ℕ) :
    (YPoly a).coeff j =
      if j = 0 then (if a % 2 = 1 then 2 else 0)
      else a.choose j := by
  unfold YPoly
  rw [coeff_add, finsetSum_coeff]
  by_cases hj : j = 0
  · subst hj
    have hsum : (Finset.Icc 1 a).sum (fun i => (C (a.choose i) * X ^ i).coeff 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [coeff_C_mul, coeff_X_pow]
      have hne : (0 : ℕ) ≠ i := by omega
      simp [hne]
    rw [hsum, zero_add]
    simp only [↓reduceIte]
    split_ifs <;> simp
  · have h2 : (if a % 2 = 1 then (C 2 : ℕ[X]) else 0).coeff j = 0 := by
      split_ifs
      · rw [coeff_C]; simp [hj]
      · simp
    rw [h2, add_zero]
    simp only [hj, ↓reduceIte]
    by_cases hle : j ≤ a
    · rw [Finset.sum_eq_single j]
      · simp [coeff_X_pow]
      · intro i _ hij
        rw [coeff_C_mul, coeff_X_pow]
        simp [Ne.symm hij]
      · intro hnot
        exfalso
        apply hnot
        exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    · have hsum : (Finset.Icc 1 a).sum (fun i => (C (a.choose i) * X ^ i).coeff j) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [coeff_C_mul, coeff_X_pow]
        have hne : j ≠ i := by omega
        simp [hne]
      rw [hsum, Nat.choose_eq_zero_of_lt (by omega)]

private theorem YPoly_zero : YPoly 0 = 0 := by
  ext j
  cases j with
  | zero => simp [YPoly_coeff]
  | succ j => simp [YPoly_coeff, Nat.choose_eq_zero_of_lt (Nat.succ_pos j)]

private theorem YPoly_add_prev (a : ℕ) :
    YPoly (a + 1) + YPoly a = (X + 1) ^ (a + 1) + (X + 1) ^ a := by
  ext j
  rw [coeff_add, coeff_add, YPoly_coeff, YPoly_coeff, coeff_X_add_one_pow, coeff_X_add_one_pow]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, Nat.choose_zero_right]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha
    · have ha1 : (a + 1) % 2 = 1 := by omega
      simp [ha, ha1]
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [ha, ha1]
  · simp [hj]

private theorem X_add_two_mul_NPoly (a : ℕ) : (X + 2) * NPoly a = YPoly a := by
  induction a with
  | zero =>
    rw [NPoly, mul_zero, YPoly_zero]
  | succ a ih =>
    have h1 : (X + 2) * NPoly (a + 1) + (X + 2) * NPoly a =
        (X + 1) ^ (a + 1) + (X + 1) ^ a := by
      calc
        (X + 2) * NPoly (a + 1) + (X + 2) * NPoly a
            = (X + 2) * (NPoly (a + 1) + NPoly a) := by ring
        _ = (X + 2) * (X + 1) ^ a := by rw [NPoly_add_prev]
        _ = (X + 1) ^ (a + 1) + (X + 1) ^ a := by rw [pow_succ']; ring
    rw [ih, ← YPoly_add_prev] at h1
    ext j
    have hj := congrArg (fun p : ℕ[X] => p.coeff j) h1
    simp only [coeff_add] at hj
    omega

theorem seriesCounts_comm (a b : RatioCounts) : seriesCounts a b = seriesCounts b a := by
  cases a; cases b
  simp only [seriesCounts, finiteRatioCount]
  congr 1 <;> ring

theorem seriesCounts_assoc (a b c : RatioCounts) :
    seriesCounts (seriesCounts a b) c = seriesCounts a (seriesCounts b c) := by
  cases a; cases b; cases c
  simp only [seriesCounts, finiteRatioCount]
  congr 1 <;> ring

private inductive IsParEdge : Network → Prop
  | edge : IsParEdge .edge
  | parallel {a b} : IsParEdge a → IsParEdge b → IsParEdge (.parallel a b)

private def parEdgeWidth : Network → ℕ
  | .edge => 1
  | .parallel a b => parEdgeWidth a + parEdgeWidth b
  | .series _ _ => 0

theorem parEdgeWidth_pos {g : Network} (h : IsParEdge g) : 1 ≤ parEdgeWidth g := by
  induction h with
  | edge => simp [parEdgeWidth]
  | parallel _ _ iha ihb => simp [parEdgeWidth]; omega

private def parChain : ℕ → Network
  | 0 => .edge
  | a + 1 => .parallel .edge (parChain a)

theorem ratioCounts_parChain (a : ℕ) :
    ratioCounts (parChain a) =
      ⟨C (a + 1) * (X + 1) ^ a, (X + 1) * NPoly a, NPoly (a + 1)⟩ := by
  induction a with
  | zero =>
    simp [parChain, ratioCounts, NPoly]
  | succ a ih =>
    simp only [parChain, ratioCounts, ih, seriesCounts, reverseRatio, finiteRatioCount]
    have hzero :
        ((0 : ℕ[X]) + (X + 1) * 1) * (C (a + 1) * (X + 1) ^ a) +
          1 * ((X + 1) * NPoly a + (X + 1) * NPoly (a + 1)) =
        C (a + 1 + 1) * (X + 1) ^ (a + 1) := by
      have hS := S_add_prev a
      rw [add_comm ((X + 1) * NPoly (a + 1))] at hS
      rw [hS, pow_succ']
      simp only [map_add, map_one]
      ring
    have hpole :
        (0 : ℕ[X]) * ((X + 1) * NPoly a) + (X + 1) * (1 * NPoly (a + 1)) =
        (X + 1) * NPoly (a + 1) := by ring
    have hnz :
        (0 : ℕ[X]) * NPoly (a + 1) + 1 * ((X + 1) * NPoly a) + X * (1 * NPoly (a + 1)) =
        NPoly (a + 2) := by
      change (0 : ℕ[X]) * NPoly (a + 1) + 1 * ((X + 1) * NPoly a) + X * (1 * NPoly (a + 1)) =
        (X + 1) * NPoly a + X * NPoly (a + 1)
      ring
    congr 1
    · rw [add_comm]; exact hzero
    · rw [mul_assoc]; exact hpole
    · rw [mul_assoc X]; exact hnz

private theorem ratioCounts_parChain_add (a b : ℕ) :
    ratioCounts (.parallel (parChain a) (parChain b)) = ratioCounts (parChain (a + b + 1)) := by
  induction a with
  | zero =>
    simp only [parChain, zero_add]
  | succ a ih =>
    have hpar_assoc (u v w : Network) :
        ratioCounts (.parallel (.parallel u v) w) = ratioCounts (.parallel u (.parallel v w)) := by
      simp only [ratioCounts, reverseRatio]
      rw [seriesCounts_assoc]
    calc
      ratioCounts (.parallel (parChain (a + 1)) (parChain b))
          = ratioCounts (.parallel (.parallel .edge (parChain a)) (parChain b)) := rfl
      _ = ratioCounts (.parallel .edge (.parallel (parChain a) (parChain b))) := hpar_assoc _ _ _
      _ = ratioCounts (.parallel .edge (parChain (a + b + 1))) := by
            change reverseRatio (seriesCounts (reverseRatio (ratioCounts .edge))
                (reverseRatio (ratioCounts (.parallel (parChain a) (parChain b))))) =
              reverseRatio (seriesCounts (reverseRatio (ratioCounts .edge))
                (reverseRatio (ratioCounts (parChain (a + b + 1)))))
            rw [ih]
      _ = ratioCounts (parChain (a + 1 + b + 1)) := by
            have heq : a + b + 1 + 1 = a + 1 + b + 1 := by omega
            rw [← heq]
            rfl

private theorem ratioCounts_parEdge {g : Network} (h : IsParEdge g) :
    ratioCounts g = ratioCounts (parChain (parEdgeWidth g - 1)) := by
  induction h with
  | edge => rfl
  | @parallel a b ha hb iha ihb =>
    have hpa := parEdgeWidth_pos ha
    have hpb := parEdgeWidth_pos hb
    have hsub : parEdgeWidth (.parallel a b) - 1 =
        (parEdgeWidth a - 1) + (parEdgeWidth b - 1) + 1 := by
      simp only [parEdgeWidth]
      omega
    rw [hsub, ← ratioCounts_parChain_add]
    change reverseRatio (seriesCounts (reverseRatio (ratioCounts a)) (reverseRatio (ratioCounts b))) =
      reverseRatio (seriesCounts (reverseRatio (ratioCounts (parChain (parEdgeWidth a - 1))))
        (reverseRatio (ratioCounts (parChain (parEdgeWidth b - 1)))))
    rw [iha, ihb]

private theorem parEdge_complement_and_pole {g : Network} (h : IsParEdge g) :
    let a := parEdgeWidth g - 1
    complementPolynomial g = PPoly a ∧
    (X + 2) * (ratioCounts g).pole = (X + 1) * YPoly a := by
  dsimp only
  rw [complementPolynomial, ratioCounts_parEdge h, ratioCounts_parChain]
  simp only [finiteRatioCount]
  constructor
  · rfl
  · rw [← X_add_two_mul_NPoly]
    ring

/-!
## Part 3: RatioOrdered, NoInternalZeros, and SymSync convolution closure engine
-/

private def RatioOrdered (p : ℕ[X]) : Prop :=
  ∀ i j : ℕ, i ≤ j → p.coeff i * p.coeff (j + 1) ≤ p.coeff (i + 1) * p.coeff j

private def NoInternalZeros (p : ℕ[X]) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → 0 < p.coeff i → 0 < p.coeff k → 0 < p.coeff j

private def SymSync (u v : ℕ[X]) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ j →
    u.coeff (i - 1) * v.coeff (j + 1) + v.coeff (i - 1) * u.coeff (j + 1) ≤
      u.coeff i * v.coeff j + v.coeff i * u.coeff j

theorem symSync_symm {u v : ℕ[X]} (h : SymSync u v) : SymSync v u := by
  intro i j hi hij
  have := h i j hi hij
  linarith

theorem symSync_self_iff {u : ℕ[X]} : SymSync u u ↔ RatioOrdered u := by
  constructor
  · intro h i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_of_eq (mul_comm _ _)
    · have h1 := h (i + 1) j (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      omega
  · intro h i j hi hij
    have := h (i - 1) j (by omega)
    rw [Nat.sub_add_cancel hi] at this
    linarith

theorem symSync_zero_left (v : ℕ[X]) : SymSync 0 v := by
  intro i j _ _
  simp

theorem symSync_zero_right (u : ℕ[X]) : SymSync u 0 :=
  symSync_symm (symSync_zero_left u)

theorem ratioOrdered_gap {w : ℕ[X]} (hw : RatioOrdered w) (h0 : NoInternalZeros w) :
    ∀ d p q : ℕ, p ≤ q → w.coeff p * w.coeff (q + d) ≤ w.coeff (p + d) * w.coeff q := by
  intro d
  induction d with
  | zero =>
    intro p q _
    simp
  | succ d ih =>
    intro p q hpq
    by_cases hmid : w.coeff (p + d) = 0
    · by_cases hp : w.coeff p = 0
      · simp [hp]
      · by_cases hqd : w.coeff (q + d + 1) = 0
        · rw [← Nat.add_assoc, hqd, mul_zero]; exact Nat.zero_le _
        · exfalso
          have hpos := h0 p (p + d) (q + d + 1) (by omega) (by omega)
            (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hqd)
          omega
    · have h1 := ih p q hpq
      have h2 := hw (p + d) (q + d) (by omega)
      have hmul : w.coeff p * w.coeff (q + d + 1) * w.coeff (p + d) ≤
          w.coeff (p + d + 1) * w.coeff q * w.coeff (p + d) := by
        calc
          w.coeff p * w.coeff (q + d + 1) * w.coeff (p + d)
              = w.coeff p * (w.coeff (p + d) * w.coeff (q + d + 1)) := by ring
          _ ≤ w.coeff p * (w.coeff (p + d + 1) * w.coeff (q + d)) :=
              Nat.mul_le_mul_left _ h2
          _ = w.coeff (p + d + 1) * (w.coeff p * w.coeff (q + d)) := by ring
          _ ≤ w.coeff (p + d + 1) * (w.coeff (p + d) * w.coeff q) :=
              Nat.mul_le_mul_left _ h1
          _ = w.coeff (p + d + 1) * w.coeff q * w.coeff (p + d) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hmid)

private def zc (p : ℕ[X]) (m : ℤ) : ℤ :=
  if 0 ≤ m then (p.coeff m.toNat : ℤ) else 0

private lemma zc_nonneg (p : ℕ[X]) (m : ℤ) : 0 ≤ zc p m := by
  unfold zc
  split_ifs <;> positivity

private lemma zc_ofNat (p : ℕ[X]) (n : ℕ) : zc p (n : ℤ) = (p.coeff n : ℤ) := by
  simp [zc]

private lemma zc_neg (p : ℕ[X]) {m : ℤ} (hm : m < 0) : zc p m = 0 := by
  simp [zc, not_le.mpr hm]

private lemma coeff_mul_eq_zsum (u w : ℕ[X]) (k : ℕ) (lo hi : ℤ)
    (hlo : lo ≤ 0) (hhi : (k : ℤ) ≤ hi) :
    ((u * w).coeff k : ℤ) =
      ∑ a ∈ Finset.Icc lo hi, zc u a * zc w ((k : ℤ) - a) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u.coeff i * w.coeff j)]
  push_cast
  have hsub : Finset.image (fun i : ℕ => (i : ℤ)) (Finset.range (k + 1)) ⊆
      Finset.Icc lo hi := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi', rfl⟩
    simp only [Finset.mem_range] at hi'
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (g := fun i : ℕ => (i : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h)]
    apply Finset.sum_congr rfl
    intro i hi'
    simp only [Finset.mem_range] at hi'
    rw [zc_ofNat]
    have hsubi : (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) := by omega
    rw [hsubi, zc_ofNat]
  · intro x hx hnot
    simp only [Finset.mem_Icc] at hx
    by_cases hxneg : x < 0
    · rw [zc_neg u hxneg, zero_mul]
    · have hgt : (k : ℤ) < x := by
        by_contra hle
        apply hnot
        exact Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      rw [zc_neg w (by omega), mul_zero]

theorem symSync_mul_right {u v w : ℕ[X]} (huv : SymSync u v)
    (hw : RatioOrdered w) (hw0 : NoInternalZeros w) : SymSync (u * w) (v * w) := by
  intro k h hk hkh
  let Aset : Finset ℤ := Finset.Icc (0 : ℤ) ((h + 1 : ℕ) : ℤ)
  let Bset : Finset ℤ := Finset.Icc (-1 : ℤ) (h : ℤ)
  let T : Finset (ℤ × ℤ) := Aset ×ˢ Bset
  let Δ : ℤ → ℤ → ℤ := fun a b =>
    zc u a * zc v b + zc v a * zc u b - zc u (a - 1) * zc v (b + 1) - zc v (a - 1) * zc u (b + 1)
  have hΔ_nonneg : ∀ a b : ℤ, 0 ≤ a → a ≤ b → 0 ≤ Δ a b := by
    intro a b ha hab
    by_cases ha0 : a = 0
    · subst ha0
      have hneg : zc u (-1) = 0 ∧ zc v (-1) = 0 := ⟨zc_neg u (by omega), zc_neg v (by omega)⟩
      dsimp only [Δ]
      rw [show (0 : ℤ) - 1 = -1 by omega, hneg.1, hneg.2]
      have h1 := mul_nonneg (zc_nonneg u 0) (zc_nonneg v b)
      have h2 := mul_nonneg (zc_nonneg v 0) (zc_nonneg u b)
      linarith
    · have ha1 : 1 ≤ a.toNat := by omega
      have hab' : a.toNat ≤ b.toNat := by omega
      have hsync := huv a.toNat b.toNat ha1 hab'
      dsimp only [Δ]
      have ha_eq : a = (a.toNat : ℤ) := by omega
      have hb_eq : b = (b.toNat : ℤ) := by omega
      have ham_eq : a - 1 = ((a.toNat - 1 : ℕ) : ℤ) := by omega
      have hbp_eq : b + 1 = ((b.toNat + 1 : ℕ) : ℤ) := by omega
      rw [ham_eq, hbp_eq, ha_eq, hb_eq, zc_ofNat, zc_ofNat, zc_ofNat, zc_ofNat,
        zc_ofNat, zc_ofNat, zc_ofNat, zc_ofNat]
      simp only [Int.toNat_natCast]
      have hsyncZ :
          (u.coeff (a.toNat - 1) : ℤ) * (v.coeff (b.toNat + 1) : ℤ) +
            (v.coeff (a.toNat - 1) : ℤ) * (u.coeff (b.toNat + 1) : ℤ) ≤
          (u.coeff a.toNat : ℤ) * (v.coeff b.toNat : ℤ) +
            (v.coeff a.toNat : ℤ) * (u.coeff b.toNat : ℤ) := by exact_mod_cast hsync
      linarith
  have hΔ_skew : ∀ a b : ℤ, Δ (b + 1) (a - 1) = -Δ a b := by
    intro a b
    dsimp only [Δ]
    have h1 : b + 1 - 1 = b := by ring
    have h2 : a - 1 + 1 = a := by ring
    rw [h1, h2]
    ring
  have hW_nonneg : ∀ a b : ℤ, a ≤ b →
      0 ≤ zc w ((k : ℤ) - a) * zc w ((h : ℤ) - b) -
        zc w ((k : ℤ) - (b + 1)) * zc w ((h : ℤ) - (a - 1)) := by
    intro a b hab
    by_cases hneg : (k : ℤ) - (b + 1) < 0
    · rw [zc_neg w hneg, zero_mul, sub_zero]
      exact mul_nonneg (zc_nonneg w _) (zc_nonneg w _)
    · let p : ℕ := ((k : ℤ) - (b + 1)).toNat
      let q : ℕ := ((h : ℤ) - b).toNat
      let d : ℕ := (b - a + 1).toNat
      have hpq : p ≤ q := by omega
      have hgap := ratioOrdered_gap hw hw0 d p q hpq
      have h1 : (k : ℤ) - (b + 1) = (p : ℤ) := by omega
      have h2 : (h : ℤ) - b = (q : ℤ) := by omega
      have h3 : (k : ℤ) - a = ((p + d : ℕ) : ℤ) := by omega
      have h4 : (h : ℤ) - (a - 1) = ((q + d : ℕ) : ℤ) := by omega
      rw [h1, h2, h3, h4, zc_ofNat, zc_ofNat, zc_ofNat, zc_ofNat]
      have hgapZ : (w.coeff p : ℤ) * (w.coeff (q + d) : ℤ) ≤
          (w.coeff (p + d) : ℤ) * (w.coeff q : ℤ) := by exact_mod_cast hgap
      linarith
  have hprod_main : ∀ (p q : ℕ[X]),
      ((p * w).coeff k : ℤ) * ((q * w).coeff h : ℤ) =
        ∑ x ∈ T, zc w ((k : ℤ) - x.1) * zc w ((h : ℤ) - x.2) * (zc p x.1 * zc q x.2) := by
    intro p q
    rw [coeff_mul_eq_zsum p w k 0 ((h + 1 : ℕ) : ℤ) (by omega) (by omega),
      coeff_mul_eq_zsum q w h (-1) (h : ℤ) (by omega) (by omega),
      Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hprod_shift : ∀ (p q : ℕ[X]),
      ((p * w).coeff (k - 1) : ℤ) * ((q * w).coeff (h + 1) : ℤ) =
        ∑ x ∈ T, zc w ((k : ℤ) - x.1) * zc w ((h : ℤ) - x.2) * (zc p (x.1 - 1) * zc q (x.2 + 1)) := by
    intro p q
    have hsp : ((p * w).coeff (k - 1) : ℤ) =
        ∑ a ∈ Aset, zc p (a - 1) * zc w ((k : ℤ) - a) := by
      rw [coeff_mul_eq_zsum p w (k - 1) (-1) (h : ℤ) (by omega) (by omega)]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Aset, Finset.mem_Icc] at hx ⊢; omega
      · intro y hy; simp only [Aset, Finset.mem_Icc] at hy ⊢; omega
      · intro x _; ring
      · intro y _; ring
      · intro x _
        have hkeq : ((k - 1 : ℕ) : ℤ) - x = (k : ℤ) - (x + 1) := by omega
        rw [add_sub_cancel_right, hkeq]
    have hsq : ((q * w).coeff (h + 1) : ℤ) =
        ∑ b ∈ Bset, zc q (b + 1) * zc w ((h : ℤ) - b) := by
      rw [coeff_mul_eq_zsum q w (h + 1) 0 ((h + 1 : ℕ) : ℤ) (by omega) (by omega)]
      refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Bset, Finset.mem_Icc] at hx ⊢; omega
      · intro y hy; simp only [Bset, Finset.mem_Icc] at hy ⊢; omega
      · intro x _; ring
      · intro y _; ring
      · intro x _
        have hheq : ((h + 1 : ℕ) : ℤ) - x = (h : ℤ) - (x - 1) := by omega
        rw [sub_add_cancel, hheq]
    rw [hsp, hsq, Finset.sum_mul, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  let g : ℤ × ℤ → ℤ := fun x =>
    zc w ((k : ℤ) - x.1) * zc w ((h : ℤ) - x.2) * Δ x.1 x.2
  have hdiff_eq :
      ((u * w).coeff k : ℤ) * ((v * w).coeff h : ℤ) +
        ((v * w).coeff k : ℤ) * ((u * w).coeff h : ℤ) -
        ((u * w).coeff (k - 1) : ℤ) * ((v * w).coeff (h + 1) : ℤ) -
        ((v * w).coeff (k - 1) : ℤ) * ((u * w).coeff (h + 1) : ℤ) =
      ∑ x ∈ T, g x := by
    rw [hprod_main u v, hprod_main v u, hprod_shift u v, hprod_shift v u]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [g, Δ]
    ring
  let sw : ℤ × ℤ → ℤ × ℤ := fun x => (x.2 + 1, x.1 - 1)
  have hsum_sw : ∑ x ∈ T, g (sw x) = ∑ x ∈ T, g x := by
    refine Finset.sum_nbij' sw sw ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [T, Aset, Bset, Finset.mem_product, Finset.mem_Icc, sw] at hx ⊢
      omega
    · intro y hy
      simp only [T, Aset, Bset, Finset.mem_product, Finset.mem_Icc, sw] at hy ⊢
      omega
    · intro x _; exact Prod.ext (by dsimp only [sw]; omega) (by dsimp only [sw]; omega)
    · intro y _; exact Prod.ext (by dsimp only [sw]; omega) (by dsimp only [sw]; omega)
  have h2sum : 2 * ∑ x ∈ T, g x = ∑ x ∈ T, (g x + g (sw x)) := by
    rw [Finset.sum_add_distrib, hsum_sw, two_mul]
  have hterm_nn : ∀ x ∈ T, 0 ≤ g x + g (sw x) := by
    intro x hx
    simp only [T, Aset, Bset, Finset.mem_product, Finset.mem_Icc] at hx
    rcases le_or_gt x.1 x.2 with hle | hgt
    · have hcomb : g x + g (sw x) =
          (zc w ((k : ℤ) - x.1) * zc w ((h : ℤ) - x.2) -
            zc w ((k : ℤ) - (x.2 + 1)) * zc w ((h : ℤ) - (x.1 - 1))) * Δ x.1 x.2 := by
        dsimp only [g, sw]
        rw [hΔ_skew x.1 x.2]
        ring
      rw [hcomb]
      exact mul_nonneg (hW_nonneg x.1 x.2 hle) (hΔ_nonneg x.1 x.2 hx.1.1 hle)
    · rcases eq_or_lt_of_le (show x.2 + 1 ≤ x.1 by omega) with heq | hlt
      · have hzero : Δ x.1 x.2 = 0 := by
          have hsk := hΔ_skew x.1 x.2
          have h1 : x.2 + 1 = x.1 := heq
          have h2 : x.1 - 1 = x.2 := by omega
          rw [h1, h2] at hsk
          linarith
        dsimp only [g, sw]
        rw [hΔ_skew x.1 x.2, hzero]
        simp
      · let y := sw x
        have hy_le : y.1 ≤ y.2 := by dsimp only [y, sw]; omega
        have hy_nn : 0 ≤ y.1 := by dsimp only [y, sw]; omega
        have hswy : sw y = x := Prod.ext (by dsimp only [y, sw]; omega) (by dsimp only [y, sw]; omega)
        have hcomb : g x + g (sw x) =
            (zc w ((k : ℤ) - y.1) * zc w ((h : ℤ) - y.2) -
              zc w ((k : ℤ) - (y.2 + 1)) * zc w ((h : ℤ) - (y.1 - 1))) * Δ y.1 y.2 := by
          have : g x + g (sw x) = g y + g (sw y) := by rw [hswy, add_comm]
          rw [this]
          dsimp only [g, sw]
          rw [hΔ_skew y.1 y.2]
          ring
        rw [hcomb]
        exact mul_nonneg (hW_nonneg y.1 y.2 hy_le) (hΔ_nonneg y.1 y.2 hy_nn hy_le)
  have hsum_nn : 0 ≤ ∑ x ∈ T, g x := by
    have := Finset.sum_nonneg hterm_nn
    linarith
  have hdiff_nn : 0 ≤ ((u * w).coeff k : ℤ) * ((v * w).coeff h : ℤ) +
      ((v * w).coeff k : ℤ) * ((u * w).coeff h : ℤ) -
      ((u * w).coeff (k - 1) : ℤ) * ((v * w).coeff (h + 1) : ℤ) -
      ((v * w).coeff (k - 1) : ℤ) * ((u * w).coeff (h + 1) : ℤ) := by
    rw [hdiff_eq]
    exact hsum_nn
  exact_mod_cast (by linarith :
    ((u * w).coeff (k - 1) : ℤ) * ((v * w).coeff (h + 1) : ℤ) +
      ((v * w).coeff (k - 1) : ℤ) * ((u * w).coeff (h + 1) : ℤ) ≤
    ((u * w).coeff k : ℤ) * ((v * w).coeff h : ℤ) +
      ((v * w).coeff k : ℤ) * ((u * w).coeff h : ℤ))

theorem ratioOrdered_mul {u v : ℕ[X]} (hu : RatioOrdered u) (hv : RatioOrdered v)
    (hv0 : NoInternalZeros v) : RatioOrdered (u * v) :=
  symSync_self_iff.mp (symSync_mul_right (symSync_self_iff.mpr hu) hv hv0)

private theorem noInternalZeros_mul {u v : ℕ[X]} (hu : NoInternalZeros u) (hv : NoInternalZeros v) :
    NoInternalZeros (u * v) := by
  intro i j k hij hjk hi hk
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => u.coeff a * v.coeff b)] at hi hk ⊢
  rw [Finset.sum_pos_iff] at hi hk
  rcases hi with ⟨p1, hp1_mem, hppos⟩
  rcases hk with ⟨q1, hq1_mem, hqpos⟩
  simp only [Finset.mem_range] at hp1_mem hq1_mem
  let p2 := i - p1
  let q2 := k - q1
  have hp_sum : p1 + p2 = i := by dsimp [p2]; omega
  have hq_sum : q1 + q2 = k := by dsimp [q2]; omega
  have hp1 : 0 < u.coeff p1 := Nat.pos_of_mul_pos_right hppos
  have hp2 : 0 < v.coeff p2 := Nat.pos_of_mul_pos_left hppos
  have hq1 : 0 < u.coeff q1 := Nat.pos_of_mul_pos_right hqpos
  have hq2 : 0 < v.coeff q2 := Nat.pos_of_mul_pos_left hqpos
  have hex : ∃ a b : ℕ, a + b = j ∧
      min p1 q1 ≤ a ∧ a ≤ max p1 q1 ∧
      min p2 q2 ≤ b ∧ b ≤ max p2 q2 := by
    by_cases h1 : min p1 q1 + max p2 q2 ≤ j
    · refine ⟨j - max p2 q2, max p2 q2, by omega, by omega, ?_, by omega, le_rfl⟩
      omega
    · refine ⟨min p1 q1, j - min p1 q1, by omega, le_rfl, by omega, ?_, by omega⟩
      omega
  rcases hex with ⟨a, b, hab, ha1, ha2, hb1, hb2⟩
  have hau : 0 < u.coeff a := by
    rcases le_total p1 q1 with h | h
    · rw [min_eq_left h] at ha1; rw [max_eq_right h] at ha2
      exact hu p1 a q1 ha1 ha2 hp1 hq1
    · rw [min_eq_right h] at ha1; rw [max_eq_left h] at ha2
      exact hu q1 a p1 ha1 ha2 hq1 hp1
  have hbv : 0 < v.coeff b := by
    rcases le_total p2 q2 with h | h
    · rw [min_eq_left h] at hb1; rw [max_eq_right h] at hb2
      exact hv p2 b q2 hb1 hb2 hp2 hq2
    · rw [min_eq_right h] at hb1; rw [max_eq_left h] at hb2
      exact hv q2 b p2 hb1 hb2 hq2 hp2
  have ha_mem : a ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hja : j - a = b := by omega
  have hterm : 0 < u.coeff a * v.coeff (j - a) := by rw [hja]; exact Nat.mul_pos hau hbv
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun x => u.coeff x * v.coeff (j - x))
    (fun _ _ => Nat.zero_le _) ha_mem)

theorem symSync_add_left {u₁ u₂ v : ℕ[X]} (h₁ : SymSync u₁ v) (h₂ : SymSync u₂ v) :
    SymSync (u₁ + u₂) v := by
  intro i j hi hij
  simp only [coeff_add]
  have a1 := h₁ i j hi hij
  have a2 := h₂ i j hi hij
  linarith

theorem ratioOrdered_add {u v : ℕ[X]} (hu : RatioOrdered u) (hv : RatioOrdered v)
    (huv : SymSync u v) : RatioOrdered (u + v) := by
  rw [← symSync_self_iff]
  have h1 : SymSync u (u + v) := symSync_symm (symSync_add_left (symSync_self_iff.mpr hu) (symSync_symm huv))
  have h2 : SymSync v (u + v) := symSync_symm (symSync_add_left huv (symSync_self_iff.mpr hv))
  exact symSync_add_left h1 h2

theorem ratioOrdered_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ[X])
    (ho : ∀ x ∈ s, RatioOrdered (f x))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → SymSync (f x) (f y)) :
    RatioOrdered (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j _
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hoa : RatioOrdered (f a) := ho a (Finset.mem_insert_self a s)
    have hos : RatioOrdered (∑ x ∈ s, f x) :=
      ih (fun x hx => ho x (Finset.mem_insert_of_mem hx))
         (fun x hx y hy hxy => hs x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    have hsync_sum : SymSync (f a) (∑ x ∈ s, f x) := by
      intro i j hi hij
      simp only [finsetSum_coeff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x hx
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      exact hs a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) hne i j hi hij
    exact ratioOrdered_add hoa hos hsync_sum

theorem ratioOrdered_X_add_C (c : ℕ) : RatioOrdered (X + C c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_of_eq (mul_comm _ _)
  · cases i with
    | zero =>
      have hj : 2 ≤ j + 1 := by omega
      have h0 : (X + C c).coeff (j + 1) = 0 := by
        rw [coeff_add, coeff_X, coeff_C]
        have hj0 : j ≠ 0 := by omega
        simp [hj0]
      rw [h0, mul_zero]
      exact Nat.zero_le _
    | succ i =>
      have hj : 2 ≤ j + 1 := by omega
      have h0 : (X + C c).coeff (j + 1) = 0 := by
        rw [coeff_add, coeff_X, coeff_C]
        have hj0 : j ≠ 0 := by omega
        simp [hj0]
      rw [h0, mul_zero]
      exact Nat.zero_le _

theorem noInternalZeros_X_add_C (c : ℕ) : NoInternalZeros (X + C c) := by
  intro i j k hij hjk hi hk
  have hle1 : k ≤ 1 := by
    by_contra hgt
    have h0 : (X + C c).coeff k = 0 := by
      rw [coeff_add, coeff_X, coeff_C]
      split_ifs <;> omega
    omega
  have : j = i ∨ j = k := by omega
  rcases this with rfl | rfl <;> assumption

theorem ratioOrdered_one : RatioOrdered (1 : ℕ[X]) := by
  intro i j _
  simp [coeff_one]

theorem noInternalZeros_one : NoInternalZeros (1 : ℕ[X]) := by
  intro i j k hij hjk hi hk
  have hk0 : k = 0 := by
    by_contra hne
    simp [coeff_one, hne] at hk
  have hj0 : j = 0 := by omega
  subst hj0
  simp [coeff_one]

theorem symSync_step_propagate {f g : ℕ[X]}
    (hg : RatioOrdered g) (hg0 : NoInternalZeros g)
    {k h0 : ℕ} (_hk : 1 ≤ k)
    (hbase : f.coeff (k - 1) * g.coeff (h0 + 1) ≤ f.coeff k * g.coeff h0)
    (hpos : 0 < g.coeff h0 ∨ ∀ h ≥ h0, g.coeff (h + 1) = 0) :
    ∀ h : ℕ, h0 ≤ h → f.coeff (k - 1) * g.coeff (h + 1) ≤ f.coeff k * g.coeff h := by
  intro h hh
  rcases hpos with hgpos | hgzero
  · by_cases hgh : g.coeff h = 0
    · by_cases hgh1 : g.coeff (h + 1) = 0
      · simp [hgh1]
      · exfalso
        have := hg0 h0 h (h + 1) hh (Nat.le_succ h) hgpos (Nat.pos_of_ne_zero hgh1)
        omega
    · have hgap := hg h0 h hh
      have hmul : f.coeff (k - 1) * g.coeff (h + 1) * g.coeff h0 ≤
          f.coeff k * g.coeff h * g.coeff h0 := by
        calc
          f.coeff (k - 1) * g.coeff (h + 1) * g.coeff h0
              = f.coeff (k - 1) * (g.coeff h0 * g.coeff (h + 1)) := by ring
          _ ≤ f.coeff (k - 1) * (g.coeff (h0 + 1) * g.coeff h) :=
              Nat.mul_le_mul_left _ hgap
          _ = (f.coeff (k - 1) * g.coeff (h0 + 1)) * g.coeff h := by ring
          _ ≤ (f.coeff k * g.coeff h0) * g.coeff h :=
              Nat.mul_le_mul_right _ hbase
          _ = f.coeff k * g.coeff h * g.coeff h0 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hgpos
  · rw [hgzero h hh, mul_zero]
    exact Nat.zero_le _

/-!
## Part 4: IsNecklace flattening and reduction of arbitrary necklaces to 1- and 2-bead SymSync
-/

private inductive IsNecklace : Network → Prop
  | parEdge {g} : IsParEdge g → IsNecklace g
  | series {u v} : IsNecklace u → IsNecklace v → IsNecklace (.series u v)

private def necklaceList : Network → List ℕ
  | .series u v => necklaceList u ++ necklaceList v
  | g => [parEdgeWidth g - 1]

private noncomputable def necF : List ℕ → ℕ[X]
  | [] => 1
  | a :: L => PPoly a * necF L

private noncomputable def necS : List ℕ → ℕ[X]
  | [] => 0
  | a :: L => YPoly a * necF L + PPoly a * necS L

theorem necF_append (L₁ L₂ : List ℕ) : necF (L₁ ++ L₂) = necF L₁ * necF L₂ := by
  induction L₁ with
  | nil => simp [necF]
  | cons a L ih => simp [necF, ih, mul_assoc]

private theorem necS_append (L₁ L₂ : List ℕ) :
    necS (L₁ ++ L₂) = necS L₁ * necF L₂ + necF L₁ * necS L₂ := by
  induction L₁ with
  | nil => simp [necF, necS]
  | cons a L ih =>
    simp only [List.cons_append, necS, necF, necF_append, ih]
    ring

private theorem necklace_complement_and_pole {g : Network} (hg : IsNecklace g) :
    complementPolynomial g = necF (necklaceList g) ∧
    (X + 2) * (ratioCounts g).pole = (X + 1) * necS (necklaceList g) := by
  induction hg with
  | @parEdge g hpe =>
    have hlist : necklaceList g = [parEdgeWidth g - 1] := by
      cases hpe <;> rfl
    rw [hlist]
    simp only [necF, necS, mul_one, mul_zero, add_zero]
    exact parEdge_complement_and_pole hpe
  | @series u v _ _ ihu ihv =>
    simp only [necklaceList, necF_append, necS_append]
    constructor
    · rw [OMA.R_arxiv_2007_08565_R1.series_product, ihu.1, ihv.1]
    · have hpole : (ratioCounts (.series u v)).pole =
          (ratioCounts u).pole * complementPolynomial v +
            complementPolynomial u * (ratioCounts v).pole := rfl
      rw [hpole]
      calc
        (X + 2) * ((ratioCounts u).pole * complementPolynomial v +
            complementPolynomial u * (ratioCounts v).pole)
            = ((X + 2) * (ratioCounts u).pole) * complementPolynomial v +
                complementPolynomial u * ((X + 2) * (ratioCounts v).pole) := by ring
        _ = ((X + 1) * necS (necklaceList u)) * necF (necklaceList v) +
              necF (necklaceList u) * ((X + 1) * necS (necklaceList v)) := by
              rw [ihu.1, ihv.1, ihu.2, ihv.2]
        _ = (X + 1) * (necS (necklaceList u) * necF (necklaceList v) +
              necF (necklaceList u) * necS (necklaceList v)) := by ring

private theorem necF_eq_prod (L : List ℕ) :
    necF L = ∏ i : Fin L.length, PPoly L[i] := by
  induction L with
  | nil => simp [necF]
  | cons a L ih =>
    simp only [necF, List.length_cons, Fin.prod_univ_succ, ih]
    rfl

private theorem necS_eq_sum (L : List ℕ) :
    necS L = ∑ i : Fin L.length, YPoly L[i] * ∏ j ∈ Finset.univ.erase i, PPoly L[j] := by
  induction L with
  | nil => simp [necS]
  | cons a L ih =>
    simp only [necS, List.length_cons, Fin.sum_univ_succ]
    congr 1
    · rw [necF_eq_prod]
      congr 1
      have hbi : (Finset.univ.erase (0 : Fin (L.length + 1))) =
          Finset.univ.image Fin.succ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun hx => ⟨x.pred hx, Fin.succ_pred x hx⟩, fun ⟨y, hy⟩ => hy ▸ Fin.succ_ne_zero y⟩
      rw [hbi, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
      rfl
    · rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h0mem : (0 : Fin (L.length + 1)) ∈ Finset.univ.erase i.succ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have her : (Finset.univ.erase i.succ).erase (0 : Fin (L.length + 1)) =
          (Finset.univ.erase i).image Fin.succ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hx0, hxi⟩
          refine ⟨x.pred hx0, ?_, Fin.succ_pred x hx0⟩
          intro hEq
          apply hxi
          rw [← Fin.succ_pred x hx0, hEq]
        · rintro ⟨y, hy, rfl⟩
          exact ⟨Fin.succ_ne_zero y, fun h => hy (Fin.succ_inj.mp h)⟩
      rw [her, Finset.prod_image (fun _ _ _ _ h => Fin.succ_inj.mp h)]
      change PPoly a * (YPoly L[i] * ∏ j ∈ Finset.univ.erase i, PPoly L[j]) =
        YPoly L[i] * (PPoly a * ∏ j ∈ Finset.univ.erase i, PPoly L[j])
      ring

theorem necklace_ratioOrdered_of_pairs
    (hP_ord : ∀ a : ℕ, RatioOrdered (PPoly a))
    (hP_nz : ∀ a : ℕ, NoInternalZeros (PPoly a))
    (hY_ord : ∀ a : ℕ, RatioOrdered (YPoly a))
    (hPY : ∀ a : ℕ, 1 ≤ a → SymSync (PPoly a) (YPoly a))
    (hYP : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → SymSync (YPoly a * PPoly b) (PPoly a * YPoly b))
    (L : List ℕ) :
    RatioOrdered (necF L + necS L) := by
  let term : Option (Fin L.length) → ℕ[X]
    | none => ∏ j : Fin L.length, PPoly L[j]
    | some i => YPoly L[i] * ∏ j ∈ Finset.univ.erase i, PPoly L[j]
  have hsum : necF L + necS L = ∑ x : Option (Fin L.length), term x := by
    rw [necF_eq_prod, necS_eq_sum, Fintype.sum_option]
  rw [hsum]
  have hprod_good : ∀ S : Finset (Fin L.length),
      RatioOrdered (∏ j ∈ S, PPoly L[j]) ∧ NoInternalZeros (∏ j ∈ S, PPoly L[j]) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ratioOrdered_one, noInternalZeros_one⟩
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      exact ⟨ratioOrdered_mul (hP_ord _) ih.1 ih.2, noInternalZeros_mul (hP_nz _) ih.2⟩
  apply ratioOrdered_sum_finset Finset.univ term
  · intro x _
    cases x with
    | none => exact (hprod_good Finset.univ).1
    | some i =>
      have hg := hprod_good (Finset.univ.erase i)
      exact ratioOrdered_mul (hY_ord _) hg.1 hg.2
  · intro x _ y _ hxy
    cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some i =>
        dsimp only [term]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => PPoly L[j]) (Finset.mem_univ i)]
        have hg := hprod_good (Finset.univ.erase i)
        by_cases ha : L[i] = 0
        · rw [ha]
          rw [YPoly_zero, zero_mul]
          exact symSync_zero_right _
        · exact symSync_mul_right (hPY _ (by omega)) hg.1 hg.2
    | some i =>
      cases y with
      | none =>
        apply symSync_symm
        dsimp only [term]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => PPoly L[j]) (Finset.mem_univ i)]
        have hg := hprod_good (Finset.univ.erase i)
        by_cases ha : L[i] = 0
        · rw [ha]
          rw [YPoly_zero, zero_mul]
          exact symSync_zero_right _
        · exact symSync_mul_right (hPY _ (by omega)) hg.1 hg.2
      | some k =>
        have hik : i ≠ k := fun h => hxy (congrArg some h)
        dsimp only [term]
        let R := (Finset.univ.erase i).erase k
        have hk_in : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩
        have hi_in : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩
        have hR_eq : (Finset.univ.erase k).erase i = R := Finset.erase_right_comm
        rw [← Finset.mul_prod_erase _ _ hk_in, ← Finset.mul_prod_erase _ _ hi_in, hR_eq]
        rw [← mul_assoc, ← mul_assoc]
        have hg := hprod_good R
        by_cases hai : L[i] = 0
        · rw [hai]
          rw [YPoly_zero, zero_mul, zero_mul]
          exact symSync_zero_left _
        · by_cases hak : L[k] = 0
          · rw [hak]
            rw [YPoly_zero, zero_mul, zero_mul]
            exact symSync_zero_right _
          · have hbase := hYP L[i] L[k] (by omega) (by omega)
            rw [mul_comm (YPoly L[k]) (PPoly L[i])]
            exact symSync_mul_right hbase hg.1 hg.2

-- MixedBridge fragment: proves two_bead_symSync (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
-- Assumes NecklaceEngine, BundleBounds, and MixedCerts lemmas are in scope.

private theorem s_zero (j : ℕ) : ((X + 1) * NPoly 0).coeff j = 0 := by
  simp [NPoly]

private theorem PPoly_coeff_eq (a i : ℕ) :
    (PPoly a).coeff i = (a + 1) * a.choose i + ((X + 1) * NPoly (a + 1)).coeff i := by
  rw [PPoly, coeff_add, coeff_C_mul, coeff_X_add_one_pow]

private theorem tYPoly_coeff_zero (a : ℕ) :
    ((X + 1) * YPoly a).coeff 0 = (YPoly a).coeff 0 := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add]

private theorem tYPoly_coeff_succ (a i : ℕ) :
    ((X + 1) * YPoly a).coeff (i + 1) = (YPoly a).coeff i + (YPoly a).coeff (i + 1) := by
  rw [add_mul, one_mul, coeff_add, coeff_X_mul]

private theorem s_zero_of_gt (m j : ℕ) (hj : m < j) : ((X + 1) * NPoly m).coeff j = 0 := by
  cases m with
  | zero => exact s_zero j
  | succ m =>
    have h := S_coeff_add_prev m j
    rw [Nat.choose_eq_zero_of_lt hj] at h
    omega

private theorem PPoly_zero_of_gt (a j : ℕ) (hj : a + 1 < j) : (PPoly a).coeff j = 0 := by
  rw [PPoly_coeff_eq, Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero, zero_add,
    s_zero_of_gt (a + 1) j hj]

private theorem PPoly_pos (a j : ℕ) (hj : j ≤ a + 1) : 0 < (PPoly a).coeff j := by
  rw [PPoly_coeff_eq]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · have h := S_coeff_add_prev a (a + 1)
    rw [Nat.choose_self, s_zero_of_gt a (a + 1) (by omega), add_zero] at h
    omega
  · have hc : 0 < a.choose j := Nat.choose_pos (by omega)
    have hm : 0 < (a + 1) * a.choose j := Nat.mul_pos (Nat.succ_pos a) hc
    omega

private theorem PPoly_noInternalZeros (a : ℕ) : NoInternalZeros (PPoly a) := by
  intro i j k hij hjk _ hk
  have hle : k ≤ a + 1 := by
    by_contra hgt
    have := PPoly_zero_of_gt a k (by omega)
    omega
  exact PPoly_pos a j (by omega)

private theorem YPoly_pos (a j : ℕ) (hj1 : 1 ≤ j) (hja : j ≤ a) : 0 < (YPoly a).coeff j := by
  rw [YPoly_coeff]
  have hne : j ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.choose_pos hja

private theorem YPoly_zero_of_gt (a j : ℕ) (hj : a < j) : (YPoly a).coeff j = 0 := by
  rw [YPoly_coeff]
  have hne : j ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.choose_eq_zero_of_lt hj

private theorem YPoly_noInternalZeros (a : ℕ) : NoInternalZeros (YPoly a) := by
  intro i j k hij hjk hi hk
  by_cases hj0 : j = 0
  · have hi0 : i = 0 := by omega
    subst hj0; subst hi0; exact hi
  · have hka : k ≤ a := by
      by_contra hgt
      have := YPoly_zero_of_gt a k (by omega)
      omega
    exact YPoly_pos a j (by omega) (by omega)

private theorem bundle_all_ordered (a : ℕ) (ha : 1 ≤ a) :
    RatioOrdered (PPoly a) ∧
    RatioOrdered (YPoly a) ∧
    RatioOrdered ((X + 1) * YPoly a) ∧
    SymSync (PPoly a) (YPoly a) ∧
    SymSync (PPoly a) ((X + 1) * YPoly a) := by
  have hall := BundleBounds.all_ordered
    (fun m j => ((X + 1) * NPoly m).coeff j) s_zero S_coeff_add_prev
    a ha (PPoly a).coeff (YPoly a).coeff ((X + 1) * YPoly a).coeff
    (PPoly_coeff_eq a) (by simp [YPoly_coeff]) (fun i => by simp [YPoly_coeff])
    (tYPoly_coeff_zero a) (tYPoly_coeff_succ a)
  refine ⟨hall.1, hall.2.1, hall.2.2.1, ?_, ?_⟩
  · intro i j hi hij
    have hlt : i - 1 < j := by omega
    have h1 := (hall.2.2.2.1 (i - 1) j hlt).1
    have h2 := (hall.2.2.2.1 (i - 1) j hlt).2
    rw [Nat.sub_add_cancel hi] at h1 h2
    linarith
  · intro i j hi hij
    have hlt : i - 1 < j := by omega
    have h1 := (hall.2.2.2.2 (i - 1) j hlt).1
    have h2 := (hall.2.2.2.2 (i - 1) j hlt).2
    rw [Nat.sub_add_cancel hi] at h1 h2
    linarith

private theorem PPoly_ratioOrdered (a : ℕ) : RatioOrdered (PPoly a) := by
  cases a with
  | zero =>
    have h0 : PPoly 0 = X + C 2 := by
      simp [PPoly, NPoly]
      ring
    rw [h0]
    exact ratioOrdered_X_add_C 2
  | succ a => exact (bundle_all_ordered (a + 1) (by omega)).1

private theorem YPoly_ratioOrdered (a : ℕ) : RatioOrdered (YPoly a) := by
  cases a with
  | zero =>
    rw [YPoly_zero]
    intro i j _
    simp
  | succ a => exact (bundle_all_ordered (a + 1) (by omega)).2.1

-- Low-index exact coefficient bridge to MixedCerts (qC, qN, qP, qY, qU, qV)
private theorem NPoly_coeff_zero (m : ℕ) :
    (NPoly m).coeff 0 = if m % 2 = 1 then 1 else 0 := by
  have h := congrArg (fun p : ℕ[X] => p.coeff 0) (X_add_two_mul_NPoly m)
  rw [add_mul, coeff_add, coeff_X_mul_zero, zero_add, show (2 : ℕ[X]) = C 2 from rfl,
    coeff_C_mul, YPoly_coeff] at h
  simp only [↓reduceIte] at h
  split_ifs at h ⊢ <;> omega

private theorem NPoly_coeff_succ (m j : ℕ) :
    2 * (NPoly m).coeff (j + 1) + (NPoly m).coeff j = m.choose (j + 1) := by
  have h := congrArg (fun p : ℕ[X] => p.coeff (j + 1)) (X_add_two_mul_NPoly m)
  rw [add_mul, coeff_add, coeff_X_mul, show (2 : ℕ[X]) = C 2 from rfl,
    coeff_C_mul, YPoly_coeff] at h
  simp only [Nat.succ_ne_zero, ↓reduceIte] at h
  omega

private theorem qC_eq_choose (a : ℕ) : ∀ j ≤ 5, MixedCerts.qC (a : ℚ) j = (a.choose j : ℚ) := by
  intro j hj
  interval_cases j
  · simp [MixedCerts.qC]
  · simp [MixedCerts.qC]
  · simp only [MixedCerts.qC]
    have h := Nat.choose_two_right a
    cases a with
    | zero => simp
    | succ a =>
      have : (a + 1).choose 2 * 2 = (a + 1) * a := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + 1)).two_dvd
      have hq : ((a + 1).choose 2 : ℚ) * 2 = ((a + 1 : ℕ) : ℚ) * (a : ℚ) := by exact_mod_cast this
      push_cast at hq ⊢
      linarith
  · simp only [MixedCerts.qC]
    have h := Nat.descFactorial_eq_factorial_mul_choose a 3
    have hdesc : a.descFactorial 3 = a * (a - 1) * (a - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc, mul_comm]
    rw [hdesc, show Nat.factorial 3 = 6 by decide] at h
    rcases lt_or_ge a 2 with hlt | hge
    · interval_cases a <;> norm_num [Nat.choose]
    · have hq : (a : ℚ) * ((a - 1 : ℕ) : ℚ) * ((a - 2 : ℕ) : ℚ) = 6 * (a.choose 3 : ℚ) := by
        exact_mod_cast h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hq
      push_cast at hq
      linarith
  · simp only [MixedCerts.qC]
    have h := Nat.descFactorial_eq_factorial_mul_choose a 4
    have hdesc : a.descFactorial 4 = a * (a - 1) * (a - 2) * (a - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc, mul_comm]
    rw [hdesc, show Nat.factorial 4 = 24 by decide] at h
    rcases lt_or_ge a 3 with hlt | hge
    · interval_cases a <;> norm_num [Nat.choose]
    · have hq : (a : ℚ) * ((a - 1 : ℕ) : ℚ) * ((a - 2 : ℕ) : ℚ) * ((a - 3 : ℕ) : ℚ) =
          24 * (a.choose 4 : ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hq
      push_cast at hq
      linarith
  · simp only [MixedCerts.qC]
    have h := Nat.descFactorial_eq_factorial_mul_choose a 5
    have hdesc : a.descFactorial 5 = a * (a - 1) * (a - 2) * (a - 3) * (a - 4) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_assoc, mul_comm]
    rw [hdesc, show Nat.factorial 5 = 120 by decide] at h
    rcases lt_or_ge a 4 with hlt | hge
    · interval_cases a <;> norm_num [Nat.choose]
    · have hq : (a : ℚ) * ((a - 1 : ℕ) : ℚ) * ((a - 2 : ℕ) : ℚ) * ((a - 3 : ℕ) : ℚ) *
          ((a - 4 : ℕ) : ℚ) = 120 * (a.choose 5 : ℚ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)] at hq
      push_cast at hq
      linarith

private theorem qN_eq (a : ℕ) (e : ℚ) (he : e = if a % 2 = 0 then 1 else -1) :
    ∀ j ≤ 5, MixedCerts.qN (a : ℚ) e j = ((NPoly (a + 1)).coeff j : ℚ) := by
  have h0 : (1 + e) / 2 = ((NPoly (a + 1)).coeff 0 : ℚ) := by
    rw [NPoly_coeff_zero, he]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha
    · have ha1 : (a + 1) % 2 = 1 := by omega
      simp [ha, ha1]
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [ha, ha1]
  have hstep : ∀ j ≤ 4, (MixedCerts.qC ((a : ℚ) + 1) (j + 1) - ((NPoly (a + 1)).coeff j : ℚ)) / 2 =
      ((NPoly (a + 1)).coeff (j + 1) : ℚ) := by
    intro j hj
    rw [show (a : ℚ) + 1 = ((a + 1 : ℕ) : ℚ) by push_cast; ring,
      qC_eq_choose (a + 1) (j + 1) (by omega)]
    have hrec : (2 : ℚ) * ((NPoly (a + 1)).coeff (j + 1) : ℚ) + ((NPoly (a + 1)).coeff j : ℚ) =
        ((a + 1).choose (j + 1) : ℚ) := by exact_mod_cast NPoly_coeff_succ (a + 1) j
    linarith
  intro j hj
  interval_cases j
  · exact h0
  · simp only [MixedCerts.qN]; rw [h0]; exact hstep 0 (by omega)
  · simp only [MixedCerts.qN]; rw [h0, hstep 0 (by omega)]; exact hstep 1 (by omega)
  · simp only [MixedCerts.qN]; rw [h0, hstep 0 (by omega), hstep 1 (by omega)]; exact hstep 2 (by omega)
  · simp only [MixedCerts.qN]; rw [h0, hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega)]
    exact hstep 3 (by omega)
  · simp only [MixedCerts.qN]
    rw [h0, hstep 0 (by omega), hstep 1 (by omega), hstep 2 (by omega), hstep 3 (by omega)]
    exact hstep 4 (by omega)

private theorem qP_eq (a : ℕ) (e : ℚ) (he : e = if a % 2 = 0 then 1 else -1) :
    ∀ j ≤ 5, MixedCerts.qP (a : ℚ) e j = ((PPoly a).coeff j : ℚ) := by
  intro j hj
  cases j with
  | zero =>
    have hS0 : ((X + 1) * NPoly (a + 1)).coeff 0 = (NPoly (a + 1)).coeff 0 := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add]
    rw [MixedCerts.qP, qN_eq a e he 0 (by omega), PPoly_coeff_eq, Nat.choose_zero_right, mul_one, hS0]
    push_cast; ring
  | succ j =>
    have hSj : ((X + 1) * NPoly (a + 1)).coeff (j + 1) =
        (NPoly (a + 1)).coeff j + (NPoly (a + 1)).coeff (j + 1) := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [MixedCerts.qP, qC_eq_choose a (j + 1) hj, qN_eq a e he (j + 1) hj, qN_eq a e he j (by omega),
      PPoly_coeff_eq, hSj]
    push_cast; ring

private theorem qY_eq (a : ℕ) (e : ℚ) (he : e = if a % 2 = 0 then 1 else -1) :
    ∀ j ≤ 5, MixedCerts.qY (a : ℚ) e j = ((YPoly a).coeff j : ℚ) := by
  intro j hj
  cases j with
  | zero =>
    rw [MixedCerts.qY, YPoly_coeff, he]
    simp only [↓reduceIte]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha
    · simp [ha]
    · simp [ha]; norm_num
  | succ j =>
    rw [MixedCerts.qY, qC_eq_choose a (j + 1) hj, YPoly_coeff]
    simp

private theorem qU_eq (a b : ℕ) (ea eb : ℚ)
    (hea : ea = if a % 2 = 0 then 1 else -1) (heb : eb = if b % 2 = 0 then 1 else -1) :
    ∀ k ≤ 4, MixedCerts.qU (a : ℚ) ea (b : ℚ) eb k = ((YPoly a * PPoly b).coeff k : ℚ) := by
  have hY := qY_eq a ea hea
  have hP := qP_eq b eb heb
  intro k hk
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (YPoly a).coeff i * (PPoly b).coeff j)]
  push_cast
  interval_cases k
  · simp only [MixedCerts.qU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hY 0 (by decide), hP 0 (by decide)]
  · simp only [MixedCerts.qU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hY 0 (by decide), hY 1 (by decide), hP 0 (by decide), hP 1 (by decide)]
  · simp only [MixedCerts.qU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hY 0 (by decide), hY 1 (by decide), hY 2 (by decide),
      hP 0 (by decide), hP 1 (by decide), hP 2 (by decide)]
  · simp only [MixedCerts.qU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hY 0 (by decide), hY 1 (by decide), hY 2 (by decide), hY 3 (by decide),
      hP 0 (by decide), hP 1 (by decide), hP 2 (by decide), hP 3 (by decide)]
  · simp only [MixedCerts.qU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hY 0 (by decide), hY 1 (by decide), hY 2 (by decide), hY 3 (by decide), hY 4 (by decide),
      hP 0 (by decide), hP 1 (by decide), hP 2 (by decide), hP 3 (by decide), hP 4 (by decide)]

private theorem qV_eq (a b : ℕ) (ea eb : ℚ)
    (hea : ea = if a % 2 = 0 then 1 else -1) (heb : eb = if b % 2 = 0 then 1 else -1) :
    ∀ k ≤ 4, MixedCerts.qV (a : ℚ) ea (b : ℚ) eb k = ((PPoly a * YPoly b).coeff k : ℚ) := by
  have hP := qP_eq a ea hea
  have hY := qY_eq b eb heb
  intro k hk
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (PPoly a).coeff i * (YPoly b).coeff j)]
  push_cast
  interval_cases k
  · simp only [MixedCerts.qV, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hP 0 (by decide), hY 0 (by decide)]
  · simp only [MixedCerts.qV, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hP 0 (by decide), hP 1 (by decide), hY 0 (by decide), hY 1 (by decide)]
  · simp only [MixedCerts.qV, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hP 0 (by decide), hP 1 (by decide), hP 2 (by decide),
      hY 0 (by decide), hY 1 (by decide), hY 2 (by decide)]
  · simp only [MixedCerts.qV, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hP 0 (by decide), hP 1 (by decide), hP 2 (by decide), hP 3 (by decide),
      hY 0 (by decide), hY 1 (by decide), hY 2 (by decide), hY 3 (by decide)]
  · simp only [MixedCerts.qV, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hP 0 (by decide), hP 1 (by decide), hP 2 (by decide), hP 3 (by decide), hP 4 (by decide),
      hY 0 (by decide), hY 1 (by decide), hY 2 (by decide), hY 3 (by decide), hY 4 (by decide)]

-- Direct finite verifier in Nat for the 13 small triples (a=2, b in 2..12, k=3) and (2,3,4)
private def natN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, 0 => natN m 0
  | m + 2, j + 1 => natN m (j + 1) + natN m j + natN (m + 1) j

private theorem natN_eq (m : ℕ) : ∀ j, natN m j = (NPoly m).coeff j := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => intro j; simp [natN, NPoly]
    | 1 =>
      intro j
      cases j with
      | zero => simp [natN, NPoly]
      | succ j => simp [natN, NPoly, coeff_one]
    | m + 2 =>
      intro j
      change natN (m + 2) j = ((X + 1) * NPoly m + X * NPoly (m + 1)).coeff j
      cases j with
      | zero =>
        simp only [natN, coeff_add, add_mul, one_mul, coeff_X_mul_zero, zero_add, add_zero]
        exact ih m (by omega) 0
      | succ j =>
        simp only [natN, coeff_add, add_mul, one_mul, coeff_X_mul]
        rw [ih m (by omega) (j + 1), ih m (by omega) j, ih (m + 1) (by omega) j]
        ring

private def natP (a j : ℕ) : ℕ :=
  (a + 1) * a.choose j + natN (a + 1) j + (match j with | 0 => 0 | j' + 1 => natN (a + 1) j')

private theorem natP_eq (a j : ℕ) : natP a j = (PPoly a).coeff j := by
  rw [PPoly_coeff_eq]
  cases j with
  | zero =>
    have hS0 : ((X + 1) * NPoly (a + 1)).coeff 0 = (NPoly (a + 1)).coeff 0 := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add]
    rw [hS0]; simp [natP, natN_eq]
  | succ j =>
    have hSj : ((X + 1) * NPoly (a + 1)).coeff (j + 1) =
        (NPoly (a + 1)).coeff j + (NPoly (a + 1)).coeff (j + 1) := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [hSj]; simp [natP, natN_eq]; ring

private def natY (a j : ℕ) : ℕ :=
  if j = 0 then (if a % 2 = 1 then 2 else 0) else a.choose j

private theorem natY_eq (a j : ℕ) : natY a j = (YPoly a).coeff j := by
  rw [natY, YPoly_coeff]

private def natU (a b k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sum (fun j => natY a j * natP b (k - j))

private def natV (a b k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sum (fun j => natP a j * natY b (k - j))

private theorem natU_eq (a b k : ℕ) : natU a b k = (YPoly a * PPoly b).coeff k := by
  rw [natU, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (YPoly a).coeff i * (PPoly b).coeff j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [natY_eq, natP_eq]

private theorem natV_eq (a b k : ℕ) : natV a b k = (PPoly a * YPoly b).coeff k := by
  rw [natV, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (PPoly a).coeff i * (YPoly b).coeff j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [natP_eq, natY_eq]

private theorem direct_small_cases :
    (∀ b : Fin 13, 2 ≤ b.val → natU 2 b.val 4 * natV 2 b.val 2 ≤ natU 2 b.val 3 * natV 2 b.val 3) ∧
    (∀ b : Fin 4, 2 ≤ b.val → natU 2 b.val 5 * natV 2 b.val 3 ≤ natU 2 b.val 4 * natV 2 b.val 4) := by
  decide

-- HighKProof fragment: proves two_bead_ordered_high (a b k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
--   (hk3 : 3 ≤ k) (hkD : k < a + b + 1) :
--   (YPoly a * PPoly b).coeff (k + 1) * (PPoly a * YPoly b).coeff (k - 1) ≤
--     (YPoly a * PPoly b).coeff k * (PPoly a * YPoly b).coeff k
-- Uses NecklaceEngine, BundleBounds, TwoBeadDev, MixedCerts, MixedBridge.

private theorem U_eq_sum (a b m : ℕ) :
    ((YPoly a * PPoly b).coeff m : ℚ) =
      ∑ j ∈ Finset.range (m + 1), ((YPoly a).coeff j : ℚ) * ((PPoly b).coeff (m - j) : ℚ) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (YPoly a).coeff i * (PPoly b).coeff j)]
  push_cast
  rfl

private theorem V_eq_sum (a b m : ℕ) :
    ((PPoly a * YPoly b).coeff m : ℚ) =
      ∑ j ∈ Finset.range (m + 1), ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (m - j) : ℚ) := by
  rw [mul_comm (PPoly a) (YPoly b)]
  exact U_eq_sum b a m

private theorem choose_two_rat (n : ℕ) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have h := qC_eq_choose n 2 (by decide)
  simpa [MixedCerts.qC] using h.symm

private theorem U_pos_of_range (a b k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hk1 : 1 ≤ k) (hkD : k < a + b + 1) :
    (0 : ℚ) < ((YPoly a * PPoly b).coeff k : ℚ) := by
  rw [U_eq_sum]
  let j0 : ℕ := max 1 (k - (b + 1))
  have hj0_mem : j0 ∈ Finset.range (k + 1) := by
    simp only [Finset.mem_range, j0]
    omega
  have hj0_le_a : j0 ≤ a := by dsimp only [j0]; omega
  have hkj0_le : k - j0 ≤ b + 1 := by dsimp only [j0]; omega
  have hy : 0 < (YPoly a).coeff j0 := YPoly_pos a j0 (by dsimp only [j0]; omega) hj0_le_a
  have hp : 0 < (PPoly b).coeff (k - j0) := PPoly_pos b (k - j0) hkj0_le
  have hterm : (0 : ℚ) < ((YPoly a).coeff j0 : ℚ) * ((PPoly b).coeff (k - j0) : ℚ) := by
    positivity
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun j => ((YPoly a).coeff j : ℚ) * ((PPoly b).coeff (k - j) : ℚ))
      (fun _ _ => by positivity) hj0_mem)

private theorem V_pos_of_range (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr1 : 1 ≤ r) (hrD : r < a + b) :
    (0 : ℚ) < ((PPoly a * YPoly b).coeff r : ℚ) := by
  rw [mul_comm]
  exact U_pos_of_range b a r hb ha hr1 (by omega)

private theorem PPoly_ratio_step_le_u (a r : ℕ) (_ha : 2 ≤ a) (hr2 : 2 ≤ r) (hra : r ≤ a + 1) :
    let u : ℚ := (a : ℚ) + 2 - (r : ℚ)
    (r : ℚ) * ((PPoly a).coeff r : ℚ) ≤ u * ((PPoly a).coeff (r - 1) : ℚ) := by
  dsimp only
  have hb := (BundleBounds.pos_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
    s_zero S_coeff_add_prev a (r - 1) (by omega) (by omega)).2
  dsimp only at hb
  simp only [← PPoly_coeff_eq, Nat.sub_add_cancel (show 1 ≤ r by omega)] at hb
  have hq : (3 : ℚ) * ((r : ℚ) * ((PPoly a).coeff r : ℚ) + ((r - 1 : ℕ) : ℚ) * ((PPoly a).coeff (r - 1) : ℚ)) ≤
      (3 * (a : ℚ) + 2) * ((PPoly a).coeff (r - 1) : ℚ) := by exact_mod_cast hb
  rw [Nat.cast_sub (show 1 ≤ r by omega)] at hq
  push_cast at hq
  have hnn : (0 : ℚ) ≤ ((PPoly a).coeff (r - 1) : ℚ) := by positivity
  linarith

private theorem PPoly_ratio_step_le_u_add_one (a r : ℕ) (_ha : 2 ≤ a) (hr2 : 2 ≤ r) (hra : r ≤ a + 1) :
    let u : ℚ := (a : ℚ) + 2 - (r : ℚ)
    ((r : ℚ) - 1) * ((PPoly a).coeff (r - 1) : ℚ) ≤ (u + 1) * ((PPoly a).coeff (r - 2) : ℚ) := by
  dsimp only
  by_cases hr3 : 3 ≤ r
  · have hb := (BundleBounds.pos_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
      s_zero S_coeff_add_prev a (r - 2) (by omega) (by omega)).2
    dsimp only at hb
    simp only [← PPoly_coeff_eq, show r - 2 + 1 = r - 1 by omega] at hb
    have hq : (3 : ℚ) * (((r - 1 : ℕ) : ℚ) * ((PPoly a).coeff (r - 1) : ℚ) +
        ((r - 2 : ℕ) : ℚ) * ((PPoly a).coeff (r - 2) : ℚ)) ≤
        (3 * (a : ℚ) + 2) * ((PPoly a).coeff (r - 2) : ℚ) := by exact_mod_cast hb
    rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub (show 2 ≤ r by omega)] at hq
    push_cast at hq
    have hnn : (0 : ℚ) ≤ ((PPoly a).coeff (r - 2) : ℚ) := by positivity
    linarith
  · have hr_eq : r = 2 := by omega
    subst hr_eq
    have hz := (BundleBounds.zero_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
      s_zero S_coeff_add_prev a).2.1
    dsimp only at hz
    simp only [← PPoly_coeff_eq] at hz
    have hq : (2 : ℚ) * ((PPoly a).coeff 1 : ℚ) ≤ (2 * (a : ℚ) + 1) * ((PPoly a).coeff 0 : ℚ) := by
      exact_mod_cast hz
    have hnn : (0 : ℚ) ≤ ((PPoly a).coeff 0 : ℚ) := by positivity
    norm_num at hq ⊢
    linarith

private theorem V_lower_three_terms (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hbodd : b % 2 = 1)
    (hr2 : 2 ≤ r) (hra : r ≤ a + 1) :
    let u : ℚ := (a : ℚ) + 2 - (r : ℚ)
    let D_den : ℚ := 4 * u * (u + 1) + 2 * (b : ℚ) * (r : ℚ) * (u + 1) +
      (b : ℚ) * ((b : ℚ) - 1) * (r : ℚ) * ((r : ℚ) - 1)
    D_den * ((PPoly a).coeff r : ℚ) ≤ 2 * u * (u + 1) * ((PPoly a * YPoly b).coeff r : ℚ) := by
  dsimp only
  let u : ℚ := (a : ℚ) + 2 - (r : ℚ)
  have hu : 1 ≤ u := by
    dsimp only [u]
    have hq : (r : ℚ) ≤ (a : ℚ) + 1 := by exact_mod_cast hra
    linarith
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    omega
  have hsum_le :
      ∑ j ∈ ({0, 1, 2} : Finset ℕ), ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (r - j) : ℚ) ≤
        ((PPoly a * YPoly b).coeff r : ℚ) := by
    rw [V_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 :
      (2 : ℚ) * ((PPoly a).coeff r : ℚ) + (b : ℚ) * ((PPoly a).coeff (r - 1) : ℚ) +
        ((b : ℚ) * ((b : ℚ) - 1) / 2) * ((PPoly a).coeff (r - 2) : ℚ) ≤
        ((PPoly a * YPoly b).coeff r : ℚ) := by
    have h012 :
        ∑ j ∈ ({0, 1, 2} : Finset ℕ), ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (r - j) : ℚ) =
        ((YPoly b).coeff 0 : ℚ) * ((PPoly a).coeff r : ℚ) +
          ((YPoly b).coeff 1 : ℚ) * ((PPoly a).coeff (r - 1) : ℚ) +
          ((YPoly b).coeff 2 : ℚ) * ((PPoly a).coeff (r - 2) : ℚ) := by
      simp [Finset.sum_insert, add_assoc]
    rw [h012] at hsum_le
    have hy0 : ((YPoly b).coeff 0 : ℚ) = 2 := by rw [YPoly_coeff]; simp [hbodd]
    have hy1 : ((YPoly b).coeff 1 : ℚ) = (b : ℚ) := by rw [YPoly_coeff]; simp
    have hy2 : ((YPoly b).coeff 2 : ℚ) = (b : ℚ) * ((b : ℚ) - 1) / 2 := by
      rw [YPoly_coeff]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact choose_two_rat b
    rw [hy0, hy1, hy2] at hsum_le
    linarith
  have hstep1 := PPoly_ratio_step_le_u a r ha hr2 hra
  have hstep2 := PPoly_ratio_step_le_u_add_one a r ha hr2 hra
  have hcomb2 : (r : ℚ) * ((r : ℚ) - 1) * ((PPoly a).coeff r : ℚ) ≤
      u * (u + 1) * ((PPoly a).coeff (r - 2) : ℚ) := by
    have hr1_nn : (0 : ℚ) ≤ (r : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr2
      linarith
    calc
      (r : ℚ) * ((r : ℚ) - 1) * ((PPoly a).coeff r : ℚ)
          = ((r : ℚ) - 1) * ((r : ℚ) * ((PPoly a).coeff r : ℚ)) := by ring
      _ ≤ ((r : ℚ) - 1) * (u * ((PPoly a).coeff (r - 1) : ℚ)) :=
            mul_le_mul_of_nonneg_left hstep1 hr1_nn
      _ = u * (((r : ℚ) - 1) * ((PPoly a).coeff (r - 1) : ℚ)) := by ring
      _ ≤ u * ((u + 1) * ((PPoly a).coeff (r - 2) : ℚ)) :=
            mul_le_mul_of_nonneg_left hstep2 (by linarith)
      _ = u * (u + 1) * ((PPoly a).coeff (r - 2) : ℚ) := by ring
  have hmul :
      2 * u * (u + 1) * ((2 : ℚ) * ((PPoly a).coeff r : ℚ) + (b : ℚ) * ((PPoly a).coeff (r - 1) : ℚ) +
        ((b : ℚ) * ((b : ℚ) - 1) / 2) * ((PPoly a).coeff (r - 2) : ℚ)) ≤
      2 * u * (u + 1) * ((PPoly a * YPoly b).coeff r : ℚ) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have hb_nn : (0 : ℚ) ≤ (b : ℚ) := by positivity
  have hb1_nn : (0 : ℚ) ≤ (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  have h1' : 2 * (b : ℚ) * (r : ℚ) * (u + 1) * ((PPoly a).coeff r : ℚ) ≤
      2 * (b : ℚ) * (u + 1) * u * ((PPoly a).coeff (r - 1) : ℚ) := by
    calc
      2 * (b : ℚ) * (r : ℚ) * (u + 1) * ((PPoly a).coeff r : ℚ)
          = 2 * (b : ℚ) * (u + 1) * ((r : ℚ) * ((PPoly a).coeff r : ℚ)) := by ring
      _ ≤ 2 * (b : ℚ) * (u + 1) * (u * ((PPoly a).coeff (r - 1) : ℚ)) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = 2 * (b : ℚ) * (u + 1) * u * ((PPoly a).coeff (r - 1) : ℚ) := by ring
  have h2' : (b : ℚ) * ((b : ℚ) - 1) * (r : ℚ) * ((r : ℚ) - 1) * ((PPoly a).coeff r : ℚ) ≤
      (b : ℚ) * ((b : ℚ) - 1) * (u * (u + 1) * ((PPoly a).coeff (r - 2) : ℚ)) := by
    calc
      (b : ℚ) * ((b : ℚ) - 1) * (r : ℚ) * ((r : ℚ) - 1) * ((PPoly a).coeff r : ℚ)
          = (b : ℚ) * ((b : ℚ) - 1) * ((r : ℚ) * ((r : ℚ) - 1) * ((PPoly a).coeff r : ℚ)) := by ring
      _ ≤ (b : ℚ) * ((b : ℚ) - 1) * (u * (u + 1) * ((PPoly a).coeff (r - 2) : ℚ)) :=
            mul_le_mul_of_nonneg_left hcomb2 (by positivity)
  linarith

private theorem V_lower_two_terms_W0 (a b r : ℕ) (_ha : 2 ≤ a) (hr2 : 2 ≤ r) (hbr : r ≤ b) :
    let W0 : ℚ := ((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff r : ℚ)
    ((b : ℚ) - (r : ℚ) + 1 + ((a : ℚ) - 1 / 2) * (r : ℚ)) * W0 ≤
      ((b : ℚ) - (r : ℚ) + 1) * ((PPoly a * YPoly b).coeff r : ℚ) := by
  dsimp only
  have hsub : ({r - 1, r} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    omega
  have hsum_le :
      ∑ j ∈ ({r - 1, r} : Finset ℕ), ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (r - j) : ℚ) ≤
        ((PPoly a * YPoly b).coeff r : ℚ) := by
    rw [V_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hne : r - 1 ≠ r := by omega
  rw [Finset.sum_pair hne, Nat.sub_self, show r - (r - 1) = 1 by omega] at hsum_le
  have hz := (BundleBounds.zero_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
    s_zero S_coeff_add_prev a).1
  dsimp only at hz
  simp only [← PPoly_coeff_eq] at hz
  have hz_q : (2 * (a : ℚ) - 1) * ((PPoly a).coeff 0 : ℚ) ≤ 2 * ((PPoly a).coeff 1 : ℚ) := by
    have : 2 * (a : ℚ) * ((PPoly a).coeff 0 : ℚ) ≤ 2 * ((PPoly a).coeff 1 : ℚ) + ((PPoly a).coeff 0 : ℚ) := by
      exact_mod_cast hz
    linarith
  have hch : r * b.choose r = (b - r + 1) * b.choose (r - 1) := by
    have hc := Nat.choose_succ_right_eq b (r - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at hc
    rw [show b - (r - 1) = b - r + 1 by omega] at hc
    linarith
  have hy_r : (YPoly b).coeff r = b.choose r := by rw [YPoly_coeff]; simp [show r ≠ 0 by omega]
  have hy_rm : (YPoly b).coeff (r - 1) = b.choose (r - 1) := by
    rw [YPoly_coeff]; simp [show r - 1 ≠ 0 by omega]
  have hch_q : (r : ℚ) * ((YPoly b).coeff r : ℚ) =
      ((b : ℚ) - (r : ℚ) + 1) * ((YPoly b).coeff (r - 1) : ℚ) := by
    rw [hy_r, hy_rm]
    have hq : (r : ℚ) * (b.choose r : ℚ) = ((b - r + 1 : ℕ) : ℚ) * (b.choose (r - 1) : ℚ) := by
      exact_mod_cast hch
    rw [Nat.cast_add, Nat.cast_sub hbr] at hq
    push_cast at hq
    exact hq
  have hbr1_nn : (0 : ℚ) ≤ (b : ℚ) - (r : ℚ) + 1 := by
    have : (r : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbr
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le hbr1_nn
  have hstep : ((a : ℚ) - 1 / 2) * (r : ℚ) * (((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff r : ℚ)) ≤
      ((b : ℚ) - (r : ℚ) + 1) * (((YPoly b).coeff (r - 1) : ℚ) * ((PPoly a).coeff 1 : ℚ)) := by
    have h0 : ((a : ℚ) - 1 / 2) * ((PPoly a).coeff 0 : ℚ) ≤ ((PPoly a).coeff 1 : ℚ) := by linarith
    calc
      ((a : ℚ) - 1 / 2) * (r : ℚ) * (((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff r : ℚ))
          = ((r : ℚ) * ((YPoly b).coeff r : ℚ)) * (((a : ℚ) - 1 / 2) * ((PPoly a).coeff 0 : ℚ)) := by ring
      _ = (((b : ℚ) - (r : ℚ) + 1) * ((YPoly b).coeff (r - 1) : ℚ)) *
            (((a : ℚ) - 1 / 2) * ((PPoly a).coeff 0 : ℚ)) := by rw [hch_q]
      _ ≤ (((b : ℚ) - (r : ℚ) + 1) * ((YPoly b).coeff (r - 1) : ℚ)) * ((PPoly a).coeff 1 : ℚ) :=
            mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = ((b : ℚ) - (r : ℚ) + 1) * (((YPoly b).coeff (r - 1) : ℚ) * ((PPoly a).coeff 1 : ℚ)) := by ring
  linarith

private theorem U_case2_bound (a b k : ℕ) (ha : 2 ≤ a) (hk3 : 3 ≤ k) (hbk : k - 1 ≤ b) :
    let r : ℚ := (k : ℚ) - 1
    let L : ℚ := (b : ℚ) - (k : ℚ) + 8 / 3
    let T : ℚ := 2 * L + ((a : ℚ) - 1) * r
    T * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ)) ≤
      2 * L * (L - 1) * ((YPoly a * PPoly b).coeff k : ℚ) := by
  dsimp only
  let r : ℚ := (k : ℚ) - 1
  let L : ℚ := (b : ℚ) - (k : ℚ) + 8 / 3
  have hL_ge : 5 / 3 ≤ L := by
    dsimp only [L]
    have : (k : ℚ) - 1 ≤ (b : ℚ) := by
      have : k ≤ b + 1 := by omega
      have hq : (k : ℚ) ≤ (b : ℚ) + 1 := by exact_mod_cast this
      linarith
    linarith
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    omega
  have hsum_le :
      ∑ j ∈ ({1, 2} : Finset ℕ), ((YPoly a).coeff j : ℚ) * ((PPoly b).coeff (k - j) : ℚ) ≤
        ((YPoly a * PPoly b).coeff k : ℚ) := by
    rw [U_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hsum_le
  have hy1 : ((YPoly a).coeff 1 : ℚ) = (a : ℚ) := by rw [YPoly_coeff]; simp
  have hy2 : ((YPoly a).coeff 2 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) / 2 := by
    rw [YPoly_coeff]; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact choose_two_rat a
  rw [hy1, hy2] at hsum_le
  -- Bound k * P_b(k) <= (L - 1) * P_b(k - 1)
  have hp1 : (k : ℚ) * ((PPoly b).coeff k : ℚ) ≤ (L - 1) * ((PPoly b).coeff (k - 1) : ℚ) := by
    have hb := (BundleBounds.pos_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
      s_zero S_coeff_add_prev b (k - 1) (by omega) hbk).2
    dsimp only at hb
    simp only [← PPoly_coeff_eq, Nat.sub_add_cancel (show 1 ≤ k by omega)] at hb
    have hq : (3 : ℚ) * ((k : ℚ) * ((PPoly b).coeff k : ℚ) + ((k - 1 : ℕ) : ℚ) * ((PPoly b).coeff (k - 1) : ℚ)) ≤
        (3 * (b : ℚ) + 2) * ((PPoly b).coeff (k - 1) : ℚ) := by exact_mod_cast hb
    rw [Nat.cast_sub (show 1 ≤ k by omega)] at hq
    push_cast at hq
    dsimp only [L]
    linarith
  -- Bound (k - 1) * P_b(k - 1) <= L * P_b(k - 2)
  have hp2 : r * ((PPoly b).coeff (k - 1) : ℚ) ≤ L * ((PPoly b).coeff (k - 2) : ℚ) := by
    have hb := (BundleBounds.pos_bounds (fun m j => ((X + 1) * NPoly m).coeff j)
      s_zero S_coeff_add_prev b (k - 2) (by omega) (by omega)).2
    dsimp only at hb
    simp only [← PPoly_coeff_eq, show k - 2 + 1 = k - 1 by omega] at hb
    have hq : (3 : ℚ) * (((k - 1 : ℕ) : ℚ) * ((PPoly b).coeff (k - 1) : ℚ) +
        ((k - 2 : ℕ) : ℚ) * ((PPoly b).coeff (k - 2) : ℚ)) ≤
        (3 * (b : ℚ) + 2) * ((PPoly b).coeff (k - 2) : ℚ) := by exact_mod_cast hb
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 2 ≤ k by omega)] at hq
    push_cast at hq
    dsimp only [r, L]
    linarith
  have ha1_nn : (0 : ℚ) ≤ (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    linarith
  have hr_nn : (0 : ℚ) ≤ r := by
    dsimp only [r]
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
    linarith
  have hcomb : (2 * L + ((a : ℚ) - 1) * r) * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ)) ≤
      2 * L * (L - 1) * ((a : ℚ) * ((PPoly b).coeff (k - 1) : ℚ) +
        (a : ℚ) * ((a : ℚ) - 1) / 2 * ((PPoly b).coeff (k - 2) : ℚ)) := by
    have h1 : 2 * L * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ)) ≤
        2 * L * (L - 1) * ((a : ℚ) * ((PPoly b).coeff (k - 1) : ℚ)) := by
      calc
        2 * L * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ))
            = 2 * L * (a : ℚ) * ((k : ℚ) * ((PPoly b).coeff k : ℚ)) := by ring
        _ ≤ 2 * L * (a : ℚ) * ((L - 1) * ((PPoly b).coeff (k - 1) : ℚ)) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = 2 * L * (L - 1) * ((a : ℚ) * ((PPoly b).coeff (k - 1) : ℚ)) := by ring
    have h2 : ((a : ℚ) - 1) * r * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ)) ≤
        2 * L * (L - 1) * ((a : ℚ) * ((a : ℚ) - 1) / 2 * ((PPoly b).coeff (k - 2) : ℚ)) := by
      calc
        ((a : ℚ) - 1) * r * ((k : ℚ) * (a : ℚ) * ((PPoly b).coeff k : ℚ))
            = (a : ℚ) * ((a : ℚ) - 1) * r * ((k : ℚ) * ((PPoly b).coeff k : ℚ)) := by ring
        _ ≤ (a : ℚ) * ((a : ℚ) - 1) * r * ((L - 1) * ((PPoly b).coeff (k - 1) : ℚ)) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = (a : ℚ) * ((a : ℚ) - 1) * (L - 1) * (r * ((PPoly b).coeff (k - 1) : ℚ)) := by ring
        _ ≤ (a : ℚ) * ((a : ℚ) - 1) * (L - 1) * (L * ((PPoly b).coeff (k - 2) : ℚ)) :=
              mul_le_mul_of_nonneg_left hp2 (by nlinarith)
        _ = 2 * L * (L - 1) * ((a : ℚ) * ((a : ℚ) - 1) / 2 * ((PPoly b).coeff (k - 2) : ℚ)) := by ring
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hsum_le (by nlinarith : (0 : ℚ) ≤ 2 * L * (L - 1))
  exact le_trans hcomb hmul2

/-!
## Part 5: Complete Two-Bead Synchronicity, Unrestricted Mixed Clasped Necklaces, and Reduction
-/

private theorem U_zero_of_gt (a b m : ℕ) (hm : a + b + 1 < m) :
    (YPoly a * PPoly b).coeff m = 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (YPoly a).coeff i * (PPoly b).coeff j)]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hj
  by_cases hja : a < j
  · rw [YPoly_zero_of_gt a j hja, zero_mul]
  · rw [PPoly_zero_of_gt b (m - j) (by omega), mul_zero]

private theorem two_bead_ordered_high (a b k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hk : 3 ≤ k) (hD : k < a + b + 1) :
    (YPoly a * PPoly b).coeff (k + 1) * (PPoly a * YPoly b).coeff (k - 1) ≤
      (YPoly a * PPoly b).coeff k * (PPoly a * YPoly b).coeff k := by
  by_cases h1 : a = 2 ∧ k = 3 ∧ b ≤ 12
  · obtain ⟨rfl, rfl, hb12⟩ := h1
    have h := direct_small_cases.1 ⟨b, by omega⟩ hb
    simpa only [natU_eq, natV_eq] using h
  by_cases h2 : a = 2 ∧ k = 4 ∧ b ≤ 3
  · obtain ⟨rfl, rfl, hb3⟩ := h2
    have h := direct_small_cases.2 ⟨b, by omega⟩ hb
    simpa only [natU_eq, natV_eq] using h
  have exc3 : a = 2 → k = 3 → 13 ≤ b := by omega
  have exc4 : a = 2 → k = 4 → 4 ≤ b := by omega
  let s : ℕ → ℕ → ℕ := fun m j => ((X + 1) * NPoly m).coeff j
  have hdevU := TwoBeadDev.two_bead_dev s s_zero S_coeff_add_prev a b k
    (by omega) (by omega) (by omega) (YPoly a).coeff (PPoly b).coeff
    (by simp [YPoly_coeff]) (fun i => by simp [YPoly_coeff]) (PPoly_coeff_eq b)
  dsimp only at hdevU
  simp only [← U_eq_sum] at hdevU
  have hdevV := TwoBeadDev.two_bead_dev s s_zero S_coeff_add_prev b a (k - 1)
    (by omega) (by omega) (by omega) (YPoly b).coeff (PPoly a).coeff
    (by simp [YPoly_coeff]) (fun i => by simp [YPoly_coeff]) (PPoly_coeff_eq a)
  dsimp only at hdevV
  simp only [← V_eq_sum] at hdevV
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hdevV
  have hk_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega)]; push_cast; rfl
  rw [hk_cast] at hdevV
  have hw_le : ((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff (k - 1) : ℚ) ≤
      ((PPoly a * YPoly b).coeff (k - 1) : ℚ) := by
    rw [V_eq_sum]
    have hmem : k - 1 ∈ Finset.range (k - 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hsing := Finset.single_le_sum
      (f := fun j => ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (k - 1 - j) : ℚ))
      (fun _ _ => by positivity) hmem
    simpa [Nat.sub_self, mul_comm] using hsing
  have hwq : b % 2 = 1 →
      ((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff (k - 1) : ℚ) +
        2 * ((PPoly a).coeff (k - 1) : ℚ) ≤ ((PPoly a * YPoly b).coeff (k - 1) : ℚ) := by
    intro hbo
    rw [V_eq_sum]
    have hsub : ({0, k - 1} : Finset ℕ) ⊆ Finset.range (k - 1 + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
      omega
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j => ((YPoly b).coeff j : ℚ) * ((PPoly a).coeff (k - 1 - j) : ℚ))
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_pair (show (0 : ℕ) ≠ k - 1 by omega), Nat.sub_zero, Nat.sub_self] at hs
    have hy0 : ((YPoly b).coeff 0 : ℚ) = 2 := by rw [YPoly_coeff]; simp [hbo]
    rw [hy0] at hs
    linarith
  have hQ : ((YPoly a * PPoly b).coeff (k + 1) : ℚ) * ((PPoly a * YPoly b).coeff (k - 1) : ℚ) ≤
      ((YPoly a * PPoly b).coeff k : ℚ) * ((PPoly a * YPoly b).coeff k : ℚ) := by
    refine NecklaceScalar.high a b k ha hb hk hD exc3 exc4
      ((YPoly a * PPoly b).coeff k : ℚ) ((PPoly a * YPoly b).coeff (k - 1) : ℚ)
      ((YPoly a * PPoly b).coeff (k + 1) : ℚ) ((PPoly a * YPoly b).coeff k : ℚ)
      ((PPoly b).coeff k : ℚ) ((PPoly a).coeff (k - 1) : ℚ)
      (((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff (k - 1) : ℚ))
      (by positivity) (by positivity) (by positivity) (by positivity) hw_le
      (fun h => by rw [PPoly_zero_of_gt b k h]; simp)
      (fun h => by rw [PPoly_zero_of_gt a (k - 1) h]; simp)
      (fun h => by rw [YPoly_zero_of_gt b (k - 1) h]; simp)
      hwq hdevU.2.1
      (fun he hkb => by
        have h := hdevU.2.2 (by omega)
        simpa [he] using h)
      (by
        have h := hdevV.1
        have heq1 : ((k : ℚ) - 1 + 1) = (k : ℚ) := by ring
        have heq2 : (k : ℚ) - 1 - (b : ℚ) - (a : ℚ) = (k : ℚ) - 1 - (a : ℚ) - (b : ℚ) := by ring
        have heq3 : (1 / 2 : ℚ) * ((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff (k - 1) : ℚ) =
            (1 / 2 : ℚ) * (((PPoly a).coeff 0 : ℚ) * ((YPoly b).coeff (k - 1) : ℚ)) := by ring
        rw [heq1, heq2, heq3] at h
        exact h)
      (fun _ hkb => U_case2_bound a b k ha hk hkb)
      (fun hbo hka => by
        have h := V_lower_three_terms a b (k - 1) ha hb hbo (by omega) hka
        dsimp only at h
        rw [hk_cast] at h
        have hu1 : (a : ℚ) + 2 - ((k : ℚ) - 1) = (a : ℚ) + 3 - (k : ℚ) := by ring
        rw [hu1] at h
        exact h)
      (fun hkb => by
        have h := V_lower_two_terms_W0 a b (k - 1) ha (by omega) hkb
        dsimp only at h
        rw [hk_cast] at h
        have hb1 : (b : ℚ) - ((k : ℚ) - 1) + 1 = (b : ℚ) - (k : ℚ) + 2 := by ring
        rw [hb1] at h
        exact h)
  exact_mod_cast hQ

private theorem two_bead_low_k1_sym (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (YPoly a * PPoly b).coeff 0 * (PPoly a * YPoly b).coeff 2 +
      (PPoly a * YPoly b).coeff 0 * (YPoly a * PPoly b).coeff 2 ≤
    2 * (YPoly a * PPoly b).coeff 1 * (PPoly a * YPoly b).coeff 1 := by
  have hQ : ((YPoly a * PPoly b).coeff 0 : ℚ) * ((PPoly a * YPoly b).coeff 2 : ℚ) +
      ((PPoly a * YPoly b).coeff 0 : ℚ) * ((YPoly a * PPoly b).coeff 2 : ℚ) ≤
      2 * ((YPoly a * PPoly b).coeff 1 : ℚ) * ((PPoly a * YPoly b).coeff 1 : ℚ) := by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hae | hao <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hbe | hbo
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      have hV := qV_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hU 2 (by decide),
          ← hV 0 (by decide), ← hV 1 (by decide), ← hV 2 (by decide), hax, hby]
      exact MixedCerts.low_2_2_k1_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      have hV := qV_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hU 2 (by decide),
          ← hV 0 (by decide), ← hV 1 (by decide), ← hV 2 (by decide), hax, hby]
      exact MixedCerts.low_2_3_k1_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      have hV := qV_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hU 2 (by decide),
          ← hV 0 (by decide), ← hV 1 (by decide), ← hV 2 (by decide), hax, hby]
      exact MixedCerts.low_3_2_k1_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      have hV := qV_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hU 2 (by decide),
          ← hV 0 (by decide), ← hV 1 (by decide), ← hV 2 (by decide), hax, hby]
      exact MixedCerts.low_3_3_k1_sym x y (by positivity) (by positivity)
  exact_mod_cast hQ

private theorem two_bead_low_k1_sgl (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (YPoly a * PPoly b).coeff 0 * (PPoly a * YPoly b).coeff 3 ≤
      (YPoly a * PPoly b).coeff 1 * (PPoly a * YPoly b).coeff 2 := by
  have hQ : ((YPoly a * PPoly b).coeff 0 : ℚ) * ((PPoly a * YPoly b).coeff 3 : ℚ) ≤
      ((YPoly a * PPoly b).coeff 1 : ℚ) * ((PPoly a * YPoly b).coeff 2 : ℚ) := by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hae | hao <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hbe | hbo
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      have hV := qV_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_2_2_k1_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      have hV := qV_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_2_3_k1_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      have hV := qV_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_3_2_k1_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      have hV := qV_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      rw [← hU 0 (by decide), ← hU 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_3_3_k1_sgl x y (by positivity) (by positivity)
  exact_mod_cast hQ

private theorem two_bead_low_k2_sym (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (YPoly a * PPoly b).coeff 1 * (PPoly a * YPoly b).coeff 3 +
      (PPoly a * YPoly b).coeff 1 * (YPoly a * PPoly b).coeff 3 ≤
    2 * (YPoly a * PPoly b).coeff 2 * (PPoly a * YPoly b).coeff 2 := by
  have hQ : ((YPoly a * PPoly b).coeff 1 : ℚ) * ((PPoly a * YPoly b).coeff 3 : ℚ) +
      ((PPoly a * YPoly b).coeff 1 : ℚ) * ((YPoly a * PPoly b).coeff 3 : ℚ) ≤
      2 * ((YPoly a * PPoly b).coeff 2 : ℚ) * ((PPoly a * YPoly b).coeff 2 : ℚ) := by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hae | hao <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hbe | hbo
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      have hV := qV_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hU 3 (by decide),
          ← hV 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_2_2_k2_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      have hV := qV_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hU 3 (by decide),
          ← hV 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_2_3_k2_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      have hV := qV_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hU 3 (by decide),
          ← hV 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_3_2_k2_sym x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      have hV := qV_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hU 3 (by decide),
          ← hV 1 (by decide), ← hV 2 (by decide), ← hV 3 (by decide), hax, hby]
      exact MixedCerts.low_3_3_k2_sym x y (by positivity) (by positivity)
  exact_mod_cast hQ

private theorem two_bead_low_k2_sgl (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (YPoly a * PPoly b).coeff 1 * (PPoly a * YPoly b).coeff 4 ≤
      (YPoly a * PPoly b).coeff 2 * (PPoly a * YPoly b).coeff 3 := by
  have hQ : ((YPoly a * PPoly b).coeff 1 : ℚ) * ((PPoly a * YPoly b).coeff 4 : ℚ) ≤
      ((YPoly a * PPoly b).coeff 2 : ℚ) * ((PPoly a * YPoly b).coeff 3 : ℚ) := by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with hae | hao <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hbe | hbo
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      have hV := qV_eq a b 1 1 (by simp [hae]) (by simp [hbe])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hV 3 (by decide), ← hV 4 (by decide), hax, hby]
      exact MixedCerts.low_2_2_k2_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 2) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 2 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 2) / 2) + 2 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      have hV := qV_eq a b 1 (-1) (by simp [hae]) (by simp [hbo])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hV 3 (by decide), ← hV 4 (by decide), hax, hby]
      exact MixedCerts.low_2_3_k2_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 2) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 2 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 2) / 2) + 2 by omega)
      have hU := qU_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      have hV := qV_eq a b (-1) 1 (by simp [hao]) (by simp [hbe])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hV 3 (by decide), ← hV 4 (by decide), hax, hby]
      exact MixedCerts.low_3_2_k2_sgl x y (by positivity) (by positivity)
    · let x : ℚ := ((a - 3) / 2 : ℕ); let y : ℚ := ((b - 3) / 2 : ℕ)
      have hax : (a : ℚ) = 2 * x + 3 := by dsimp [x]; exact_mod_cast (show a = 2 * ((a - 3) / 2) + 3 by omega)
      have hby : (b : ℚ) = 2 * y + 3 := by dsimp [y]; exact_mod_cast (show b = 2 * ((b - 3) / 2) + 3 by omega)
      have hU := qU_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      have hV := qV_eq a b (-1) (-1) (by simp [hao]) (by simp [hbo])
      rw [← hU 1 (by decide), ← hU 2 (by decide), ← hV 3 (by decide), ← hV 4 (by decide), hax, hby]
      exact MixedCerts.low_3_3_k2_sgl x y (by positivity) (by positivity)
  exact_mod_cast hQ

private theorem two_bead_high_prop (a b k h : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hk : 3 ≤ k) (hkh : k ≤ h) :
    (PPoly a * YPoly b).coeff (k - 1) * (YPoly a * PPoly b).coeff (h + 1) ≤
      (PPoly a * YPoly b).coeff k * (YPoly a * PPoly b).coeff h := by
  by_cases hD : k < a + b + 1
  · have hU_ord : RatioOrdered (YPoly a * PPoly b) :=
      ratioOrdered_mul (YPoly_ratioOrdered a) (PPoly_ratioOrdered b) (PPoly_noInternalZeros b)
    have hU_nz : NoInternalZeros (YPoly a * PPoly b) :=
      noInternalZeros_mul (YPoly_noInternalZeros a) (PPoly_noInternalZeros b)
    have hbase := two_bead_ordered_high a b k ha hb hk hD
    have hpos : 0 < (YPoly a * PPoly b).coeff k := by
      have hq := U_pos_of_range a b k ha hb (by omega) hD
      exact_mod_cast hq
    exact symSync_step_propagate hU_ord hU_nz (by omega) (by linarith) (Or.inl hpos) h hkh
  · rw [U_zero_of_gt a b (h + 1) (by omega), mul_zero]
    exact Nat.zero_le _

private theorem two_bead_symSync_one_left (b : ℕ) (hb : 1 ≤ b) :
    SymSync (YPoly 1 * PPoly b) (PPoly 1 * YPoly b) := by
  have hy1 : YPoly 1 = X + C 2 := by
    ext j
    rw [YPoly_coeff, coeff_add, coeff_X, coeff_C]
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j =>
        simp [Nat.choose_eq_zero_of_lt (show 1 < j + 2 by omega)]
  have hp1 : PPoly 1 = (X + 1) * YPoly 1 := by
    rw [PPoly, hy1]
    have hn2 : NPoly 2 = X := by simp [NPoly]
    rw [hn2]
    change C 2 * (X + 1) ^ 1 + (X + 1) * X = (X + 1) * (X + C 2)
    ring
  rw [hp1, mul_comm (YPoly 1) (PPoly b), mul_right_comm (X + 1) (YPoly 1) (YPoly b)]
  have hsync := (bundle_all_ordered b hb).2.2.2.2
  rw [hy1]
  exact symSync_mul_right hsync (ratioOrdered_X_add_C 2) (noInternalZeros_X_add_C 2)

private theorem two_bead_symSync (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SymSync (YPoly a * PPoly b) (PPoly a * YPoly b) := by
  by_cases ha1 : a = 1
  · subst ha1; exact two_bead_symSync_one_left b hb
  by_cases hb1 : b = 1
  · subst hb1
    apply symSync_symm
    rw [mul_comm (PPoly a) (YPoly 1), mul_comm (YPoly a) (PPoly 1)]
    exact two_bead_symSync_one_left a ha
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hU_ord : RatioOrdered (YPoly a * PPoly b) :=
    ratioOrdered_mul (YPoly_ratioOrdered a) (PPoly_ratioOrdered b) (PPoly_noInternalZeros b)
  have hU_nz : NoInternalZeros (YPoly a * PPoly b) :=
    noInternalZeros_mul (YPoly_noInternalZeros a) (PPoly_noInternalZeros b)
  have hV_ord : RatioOrdered (PPoly a * YPoly b) :=
    ratioOrdered_mul (PPoly_ratioOrdered a) (YPoly_ratioOrdered b) (YPoly_noInternalZeros b)
  have hV_nz : NoInternalZeros (PPoly a * YPoly b) :=
    noInternalZeros_mul (PPoly_noInternalZeros a) (YPoly_noInternalZeros b)
  intro k h hk1 hkh
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    rcases eq_or_lt_of_le hkh with rfl | hgt
    · have := two_bead_low_k1_sym a b ha2 hb2
      linarith
    · have hV2 : 0 < (PPoly a * YPoly b).coeff 2 := by
        exact_mod_cast V_pos_of_range a b 2 ha2 hb2 (by omega) (by omega)
      have hU2 : 0 < (YPoly a * PPoly b).coeff 2 := by
        exact_mod_cast U_pos_of_range a b 2 ha2 hb2 (by omega) (by omega)
      have h1 := symSync_step_propagate hV_ord hV_nz (by omega : 1 ≤ 1)
        (two_bead_low_k1_sgl a b ha2 hb2) (Or.inl hV2) h (by omega)
      have h2base : (PPoly a * YPoly b).coeff 0 * (YPoly a * PPoly b).coeff 3 ≤
          (PPoly a * YPoly b).coeff 1 * (YPoly a * PPoly b).coeff 2 := by
        rw [mul_comm (PPoly a) (YPoly b), mul_comm (YPoly a) (PPoly b)]
        exact two_bead_low_k1_sgl b a hb2 ha2
      have h2 := symSync_step_propagate hU_ord hU_nz (by omega : 1 ≤ 1)
        h2base (Or.inl hU2) h (by omega)
      exact Nat.add_le_add h1 h2
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    rcases eq_or_lt_of_le hkh with rfl | hgt
    · have := two_bead_low_k2_sym a b ha2 hb2
      linarith
    · have hV3 : 0 < (PPoly a * YPoly b).coeff 3 := by
        exact_mod_cast V_pos_of_range a b 3 ha2 hb2 (by omega) (by omega)
      have hU3 : 0 < (YPoly a * PPoly b).coeff 3 := by
        exact_mod_cast U_pos_of_range a b 3 ha2 hb2 (by omega) (by omega)
      have h1 := symSync_step_propagate hV_ord hV_nz (by omega : 1 ≤ 2)
        (two_bead_low_k2_sgl a b ha2 hb2) (Or.inl hV3) h (by omega)
      have h2base : (PPoly a * YPoly b).coeff 1 * (YPoly a * PPoly b).coeff 4 ≤
          (PPoly a * YPoly b).coeff 2 * (YPoly a * PPoly b).coeff 3 := by
        rw [mul_comm (PPoly a) (YPoly b), mul_comm (YPoly a) (PPoly b)]
        exact two_bead_low_k2_sgl b a hb2 ha2
      have h2 := symSync_step_propagate hU_ord hU_nz (by omega : 1 ≤ 2)
        h2base (Or.inl hU3) h (by omega)
      exact Nat.add_le_add h1 h2
  have hk3 : 3 ≤ k := by omega
  have hA := two_bead_high_prop a b k h ha2 hb2 hk3 hkh
  have hB : (YPoly a * PPoly b).coeff (k - 1) * (PPoly a * YPoly b).coeff (h + 1) ≤
      (YPoly a * PPoly b).coeff k * (PPoly a * YPoly b).coeff h := by
    rw [mul_comm (YPoly a) (PPoly b), mul_comm (PPoly a) (YPoly b)]
    exact two_bead_high_prop b a k h hb2 ha2 hk3 hkh
  exact Nat.add_le_add hB hA

private theorem necklace_H2 {b : Network} (hb : IsNecklace b) :
    ∀ i : ℕ, 0 < i →
      i < ((X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole).natDegree →
      ((X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole).coeff (i - 1) *
        ((X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole).coeff (i + 1) ≤
      ((X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole).coeff i ^ 2 := by
  have ⟨hF, hP⟩ := necklace_complement_and_pole hb
  have hEq : (X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole =
      (necF (necklaceList b) + necS (necklaceList b)) * (X + C 1) := by
    rw [hF, hP]
    change (X + 1) * necF (necklaceList b) + (X + 1) * necS (necklaceList b) =
      (necF (necklaceList b) + necS (necklaceList b)) * (X + 1)
    ring
  have hord0 : RatioOrdered (necF (necklaceList b) + necS (necklaceList b)) :=
    necklace_ratioOrdered_of_pairs PPoly_ratioOrdered PPoly_noInternalZeros YPoly_ratioOrdered
      (fun a ha => (bundle_all_ordered a ha).2.2.2.1) two_bead_symSync (necklaceList b)
  have hord : RatioOrdered ((X + 1) * complementPolynomial b + (X + 2) * (ratioCounts b).pole) := by
    rw [hEq]
    exact ratioOrdered_mul hord0 (ratioOrdered_X_add_C 1) (noInternalZeros_X_add_C 1)
  intro i hi _
  have h := hord (i - 1) i (by omega)
  rw [Nat.sub_add_cancel hi] at h
  rw [sq]
  exact h

private theorem isParEdge_of_rec : ∀ {g : Network},
    Network.rec (motive := fun _ => Prop) True (fun _ _ _ _ => False)
      (fun _ _ A B => A ∧ B) g → IsParEdge g
  | .edge, _ => IsParEdge.edge
  | .series _ _, h => False.elim h
  | .parallel _ _, h => IsParEdge.parallel (isParEdge_of_rec h.1) (isParEdge_of_rec h.2)

private theorem isNecklace_of_rec : ∀ {g : Network},
    Network.rec (motive := fun _ => Prop) True (fun _ _ A B => A ∧ B)
      (fun a b _ _ =>
        Network.rec (motive := fun _ => Prop) True (fun _ _ _ _ => False)
          (fun _ _ A B => A ∧ B) a ∧
        Network.rec (motive := fun _ => Prop) True (fun _ _ _ _ => False)
          (fun _ _ A B => A ∧ B) b) g → IsNecklace g
  | .edge, _ => IsNecklace.parEdge IsParEdge.edge
  | .series _ _, h => IsNecklace.series (isNecklace_of_rec h.1) (isNecklace_of_rec h.2)
  | .parallel _ _, h =>
      IsNecklace.parEdge (IsParEdge.parallel (isParEdge_of_rec h.1) (isParEdge_of_rec h.2))

/-- Non-bundle parallel cores: a reduced parallel composition `parallel u v` not built solely
from parallel edges. -/
def H1 : Prop :=
  let core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
  let isParEdge : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun _ _ _ _ => False) (fun _ _ A B => A ∧ B)
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2
  ∀ u v : Network, core (.parallel u v) → ¬ (isParEdge u ∧ isParEdge v) →
    lc (complementPolynomial (.parallel u v)) →
    lc ((X + 1) * complementPolynomial (.parallel u v) +
      (X + 2) * (ratioCounts (.parallel u v)).pole)

/-- Non-necklace series cores: a reduced series composition `series u v` not built solely
from parallel edge-bundles and bridges in series. -/
def H2 : Prop :=
  let core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
  let isParEdge : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun _ _ _ _ => False) (fun _ _ A B => A ∧ B)
  let isNecklace : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun _ _ A B => A ∧ B) (fun a b _ _ => isParEdge a ∧ isParEdge b)
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2
  ∀ u v : Network, core (.series u v) → ¬ (isNecklace u ∧ isNecklace v) →
    lc (complementPolynomial (.series u v)) →
    lc ((X + 1) * complementPolynomial (.series u v) +
      (X + 2) * (ratioCounts (.series u v)).pole)

theorem main : H1 → H2 → OMA.R_arxiv_2007_08565_R1.H2 := by
  intro h1 h2 b hcore hne hlc
  cases b with
  | edge => exact absurd rfl hne
  | parallel u v =>
    by_cases hp : IsParEdge u ∧ IsParEdge v
    · exact necklace_H2 (IsNecklace.parEdge (IsParEdge.parallel hp.1 hp.2))
    · exact h1 u v hcore (fun h => hp ⟨isParEdge_of_rec h.1, isParEdge_of_rec h.2⟩) hlc
  | series u v =>
    by_cases hn : IsNecklace u ∧ IsNecklace v
    · exact necklace_H2 (IsNecklace.series hn.1 hn.2)
    · exact h2 u v hcore (fun h => hn ⟨isNecklace_of_rec h.1, isNecklace_of_rec h.2⟩) hlc

end OMA.R_arxiv_2007_08565_R1_H2_R1

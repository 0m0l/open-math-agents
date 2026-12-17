import OMAStatements.S_oeis_a062730

/-!
# Three-term arithmetic progressions in a row of Pascal's triangle

Credit: @UlteriorAI. The square-offset witnesses, small rows and enumeration
below are from @loopstudioapp's merged oeis-a062730.R1. The consecutive-ratio
argument also appears in the merged oeis-a062730.R1.H1 proof. The conjecture
is Colin Barker's formula for OEIS A062730. T. D. Noe gave the row-19 witness.

For a progression at positions j-2,j,j+1, clearing adjacent ratios gives
x(x-1)(x+1) = (2x+2-y)(y+1)(y+2), where x=j and y=r-j. The substitution
u=y-x+5 makes the equation quadratic in x. Its integral quotient
t=(36x-84)/u satisfies -4 ≤ t < 72 when u ≥ 3. The discriminant after
eliminating x then leaves just two t values. The resulting rows are 7 and 19.
Reflection handles positions j-1,j,j+2.

For symmetric index gap three, the same ratios give a cubic in z=(r-2j)².
For r ≥ 9 it increases on nonnegative integers and changes sign between
r+7 and r+8. Equal gap two reduces to consecutive entries two rows later
by Pascal's identity. For arbitrary gaps, the ratio recurrence also gives
(k-j)(r-j-k) < k on the increasing half of the row.

The two remaining hypotheses classify equal gaps of at least four and
unequal gaps with at least one gap of three or more.
-/

namespace OMA.R_oeis_a062730_R2

open OMA.S_oeis_a062730

private lemma square_table : ∀ s : Fin 76, let t : ℤ := (s.val : ℤ) - 4
    let D := (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t)
    Int.sqrt D * Int.sqrt D = D → t = 11 ∨ t = 48 := by
  decide +kernel

private lemma square_options (t : ℤ) (hl : -4 ≤ t) (hr : t < 72)
    (hsq : ∃ z : ℤ, z*z = (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t)) :
    t = 11 ∨ t = 48 := by
  let s : Fin 76 := ⟨(t+4).toNat, by omega⟩
  have he : (s.val : ℤ) - 4 = t := by dsimp [s]; omega
  have h := square_table s
  dsimp only at h
  rw [he] at h
  exact h ((Int.exists_mul_self _).mp hsq)

set_option maxHeartbeats 800000 in
/-- The integral points needed for a progression at positions j-2,j,j+1.
The sum x+y is the row number. -/
private lemma span_three_points (x y : ℤ) (hx : 2 ≤ x) (hy : 0 ≤ y)
    (h : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2)) : x+y = 7 ∨ x+y = 19 := by
  let u := y-x+5
  let curve (a v : ℤ) := -v*a^2 + (v^2-14*v+36)*a + v^3-14*v^2+61*v-84
  have curve_pos (b v : ℤ) (hb : 0 ≤ b) (hv : 0 ≤ v) : 0 < curve (b+v+5) (-v) := by
    dsimp [curve]
    ring_nf
    positivity
  have curve_neg (s w : ℤ) (hs : 0 ≤ s) (hw : 0 ≤ w) : curve (2*(s+3)+w) (s+3) < 0 := by
    apply neg_pos.mp
    dsimp [curve]
    ring_nf
    positivity
  have hzero : curve x u = 0 := by
    unfold curve u
    linear_combination h
  have hu : 0 < u := by
    by_contra! hn
    have hp := curve_pos y (-u) hy (by omega)
    have hxy : y + -u + 5 = x := by dsimp [u]; ring
    rw [hxy, neg_neg, hzero] at hp
    omega
  have hlin : y = x + u - 5 := by dsimp [u]; ring
  rcases lt_or_ge u 3 with hsmall | hlarge
  · interval_cases u
    · have he : (2*x-23)*(2*x-23) = 385 := by
        unfold curve at hzero
        nlinarith
      have hn : Int.sqrt 385 * Int.sqrt 385 ≠ 385 := by decide +kernel
      exact (hn ((Int.exists_mul_self _).mp ⟨_, he⟩)).elim
    · have he : (x-1)*(x-5) = 0 := by
        unfold curve at hzero
        nlinarith
      rcases mul_eq_zero.mp he with he | he <;> omega
  have hxBound : x < 2*u := by
    by_contra! hbig
    have hn := curve_neg (u-3) (x-2*u) (by omega) (by omega)
    rw [show u-3+3=u by ring, show 2*u+(x-2*u)=x by ring, hzero] at hn
    omega
  let t := x^2-(u-14)*x-u^2+14*u-61
  have hut : u*t+84 = 36*x := by
    unfold t
    unfold curve at hzero
    linear_combination -hzero
  have htlow : -4 ≤ t := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ -5-t by omega)]
  have hthigh : t < 72 := by
    by_contra! hn
    nlinarith [mul_nonneg hu.le (show 0 ≤ t-72 by omega)]
  have hquad : (t^2-36*t-1296)*u^2 + (672*t+15120)*u - (29664+1296*t) = 0 := by
    have ht : x^2-(u-14)*x-u^2+14*u-61=t := rfl
    linear_combination (u*t+84+36*x-36*(u-14))*hut + 1296*ht
  have hsq : ∃ z : ℤ, z*z = (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t) := by
    refine ⟨2*(t^2-36*t-1296)*u+(672*t+15120), ?_⟩
    linear_combination 4*(t^2-36*t-1296)*hquad
  rcases square_options t htlow hthigh hsq with ht | ht
  · rw [ht] at hquad hut
    have he : (u-12)*(1571*u-3660)=0 := by nlinarith only [hquad]
    rcases mul_eq_zero.mp he with he | he
    · right
      clear * - he hut hlin
      omega
    · exfalso
      clear * - he
      omega
  · rw [ht] at hquad hut
    have he : (u-2)*(5*u-319)=0 := by nlinarith only [hquad]
    rcases mul_eq_zero.mp he with he | he <;> exfalso <;> clear * - he hlarge <;> omega

private lemma choose_step (r i : ℕ) (hi : i ≤ r) :
    (r.choose (i+1) : ℤ) * (i+1 : ℕ) = (r.choose i : ℤ)*((r:ℤ)-i) := by
  rw [← Nat.cast_sub hi]
  exact_mod_cast Nat.choose_succ_right_eq r i

private lemma clear_three (x y A B C D : ℤ) (hp : C ≠ 0)
    (e1 : B*(x-1) = A*(y+2)) (e2 : C*x = B*(y+1)) (e3 : D*(x+1) = C*y)
    (hap : 2*C=A+D) : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2) := by
  have hAC : C*x*(x-1) = A*(y+1)*(y+2) := by
    linear_combination (x-1)*e2+(y+1)*e1
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show C*(x*(x-1)*(x+1)-(2*x+2-y)*(y+1)*(y+2))=0 by
    linear_combination (x+1)*hAC - (y+1)*(y+2)*e3 - (x+1)*(y+1)*(y+2)*hap)).resolve_left hp

/-- All rows, with either sign for the common difference. -/
lemma span_three_rows (r i : ℕ) (hi : i+3 ≤ r)
    (hap : 2*r.choose (i+2) = r.choose i + r.choose (i+3)) : r = 7 ∨ r = 19 := by
  let x : ℤ := i+2
  let y : ℤ := (r:ℤ)-x
  have hp : 0 < r.choose (i+2) := Nat.choose_pos (by omega)
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  have e3 := choose_step r (i+2) (by omega)
  push_cast at e1 e2 e3
  have hc : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2) := by
    apply clear_three x y (r.choose i) (r.choose (i+1)) (r.choose (i+2)) (r.choose (i+3))
    · exact_mod_cast hp.ne'
    · dsimp [x,y]; linear_combination e1
    · dsimp [x,y]; linear_combination e2
    · dsimp [x,y]; linear_combination e3
    · exact_mod_cast hap
  rcases span_three_points x y (by dsimp [x]; omega) (by dsimp [y,x]; omega) hc with he | he <;>
    dsimp [y,x] at he <;> omega

private lemma left_mono (r a b : ℕ) (h : a ≤ b) (hb : 2*b ≤ r) :
    r.choose a ≤ r.choose b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma left_half (r a : ℕ) : 2 * min a (r-a) ≤ r := by
  omega

private lemma left_value (r a : ℕ) (ha : a ≤ r) : r.choose (min a (r-a)) = r.choose a := by
  by_cases h : a ≤ r-a
  · simp [min_eq_left h]
  · simpa [min_eq_right (by omega : r-a ≤ a)] using Nat.choose_symm ha

private lemma left_lt (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) (hlt : r.choose a < r.choose b) :
    min a (r-a) < min b (r-b) := by
  by_contra! he
  have h := left_mono r _ _ he (left_half r a)
  rw [left_value r a ha, left_value r b hb] at h
  omega

/-- Summing consecutive binomial ratios controls the right index gap. -/
private lemma gap_growth (r j k : ℕ) (hjk : j ≤ k) (hk : 2*k ≤ r) :
    (r.choose j : ℤ)*((k:ℤ)-j)*((r:ℤ)-j-k) ≤
      (k:ℤ)*((r.choose k:ℤ)-(r.choose j:ℤ)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hj ih =>
    have hprev := ih (by omega)
    have he := choose_step r k (by omega)
    have hmon : (r.choose j : ℤ) ≤ r.choose k := by
      exact_mod_cast left_mono r j k hj (by omega)
    have hprod := mul_nonneg (show (0:ℤ) ≤ r-2*k by omega) (sub_nonneg.mpr hmon)
    push_cast at he ⊢
    nlinarith only [hprev, he, hprod]

lemma right_gap_bound (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (k-j)*(r-j-k) < k := by
  have hg := gap_growth r j k hjk.le hk
  have ha : (0:ℤ) < r.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ r)
  have hb : (0:ℤ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
  have he : 2*(r.choose j:ℤ) = r.choose i + r.choose k := by exact_mod_cast hap
  have hke := congrArg (fun z : ℤ => (k:ℤ)*z) he
  zify [hjk.le, show j ≤ r by omega, show k ≤ r-j by omega]
  by_contra! hn
  have hp := mul_nonneg hb.le (sub_nonneg.mpr hn)
  have hpos := mul_pos (show (0:ℤ) < k by omega) ha
  nlinarith only [hg, hp, hpos, hke]

/-- Clearing two adjacent ratios. This identity is also the consecutive-case
proof on upstream main. -/
private lemma consecutive_square (r i : ℕ) (hi : i+2 ≤ r)
    (hap : 2*r.choose (i+1) = r.choose i + r.choose (i+2)) : IsSquare (r+2) := by
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  push_cast at e1 e2
  have he : 2*(r.choose (i+1):ℤ) = r.choose i + r.choose (i+2) := by exact_mod_cast hap
  have hp : (r.choose (i+1):ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i+1 ≤ r)).ne'
  have hprod : (r.choose (i+1):ℤ) * ((r:ℤ)+2-((r:ℤ)-2*i-2)^2) = 0 := by
    linear_combination (-((i:ℤ)+2))*e1 + ((r:ℤ)-i)*e2 + ((r:ℤ)-i)*((i:ℤ)+2)*he
  have hs := (mul_eq_zero.mp hprod).resolve_left hp
  refine ⟨((r:ℤ)-2*i-2).natAbs, ?_⟩
  have hZ : ((r+2:ℕ):ℤ) = ((((r:ℤ)-2*i-2).natAbs * ((r:ℤ)-2*i-2).natAbs:ℕ):ℤ) := by
    push_cast
    rw [abs_mul_abs_self, ← sq]
    linarith
  exact_mod_cast hZ

/-- The step-two second difference in row r is the ordinary second difference
in row r+2, by two applications of Pascal's identity. -/
private lemma step_two_square (r i : ℕ) (hi : i+4 ≤ r)
    (hap : 2*r.choose (i+2) = r.choose i + r.choose (i+4)) : IsSquare (r+4) := by
  apply consecutive_square (r+2) (i+2) (by omega)
  simp only [Nat.choose_succ_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private lemma choose_three_steps (r i : ℕ) (hi : i+3 ≤ r) :
    (r.choose (i+3):ℤ)*(((i:ℤ)+1)*(i+2)*(i+3)) =
      (r.choose i:ℤ)*(((r:ℤ)-i)*(r-i-1)*(r-i-2)) := by
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  have e3 := choose_step r (i+2) (by omega)
  push_cast at e1 e2 e3
  linear_combination ((i:ℤ)+1)*((i:ℤ)+2)*e3 + ((i:ℤ)+1)*((r:ℤ)-i-2)*e2 +
    ((r:ℤ)-i-1)*((r:ℤ)-i-2)*e1

private lemma stepPoly_ne (n z : ℤ) (hn : 9 ≤ n) (hz : 0 ≤ z) :
    z^3 + (6*n^2+3*n-38)*z^2 + (9*n^4+54*n^3+84*n^2+204*n+424)*z
      - 3*(n+2)*(n+4)*(n+6)*(3*n^2+6*n+8) ≠ 0 := by
  let P (m w : ℤ) := w^3 + (6*m^2+3*m-38)*w^2 + (9*m^4+54*m^3+84*m^2+204*m+424)*w
    - 3*(m+2)*(m+4)*(m+6)*(3*m^2+6*m+8)
  change P n z ≠ 0
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : P n a ≤ P n b := by
    have hn' : 0 ≤ n := by omega
    have hq : 0 ≤ 6*n^2+3*n-38 := by
      nlinarith [mul_nonneg (show 0 ≤ n-9 by omega) (show 0 ≤ n+9 by omega)]
    dsimp [P]
    gcongr
  have hlo : P n (n+7) < 0 := by
    have h (s : ℤ) (hs : 0 ≤ s) : P (s+9) (s+9+7) < 0 := by
      apply neg_pos.mp
      dsimp [P]
      ring_nf
      positivity
    have hh := h (n-9) (by omega)
    rw [sub_add_cancel] at hh
    exact hh
  have hhi : 0 < P n (n+8) := by
    have he : P n (n+8) = 2*(n-8)*(n-1)*(n+4)*(3*n+5) := by dsimp [P]; ring
    rw [he]
    have h1 : 0 < n-8 := by omega
    have h2 : 0 < n-1 := by omega
    have hn' : 0 < n := by omega
    positivity
  rcases le_or_gt z (n+7) with h | h
  · exact (lt_of_le_of_lt (mono z (n+7) hz h) hlo).ne
  · exact (lt_of_lt_of_le hhi (mono (n+8) z (by omega) (by omega))).ne'

/-- No three equally spaced entries at index gap three can be in arithmetic
progression anywhere in a row r ≥ 9. -/
lemma step_three_excluded (r i : ℕ) (hr : 9 ≤ r) (hi : i+6 ≤ r) :
    2*r.choose (i+3) ≠ r.choose i + r.choose (i+6) := by
  intro hap
  let x : ℤ := i+3
  let y : ℤ := (r:ℤ)-x
  let rise3 (a : ℤ) := (a+1)*(a+2)*(a+3)
  let fall3 (a : ℤ) := a*(a-1)*(a-2)
  have hAC := choose_three_steps r i (by omega)
  have hCD := choose_three_steps r (i+3) (by omega)
  have eAC : (r.choose (i+3):ℤ)*fall3 x = (r.choose i:ℤ)*rise3 y := by
    dsimp [x,y,fall3,rise3]
    linear_combination hAC
  have eCD : (r.choose (i+6):ℤ)*rise3 x = (r.choose (i+3):ℤ)*fall3 y := by
    simpa [x,y,rise3,fall3] using hCD
  have he : 2*(r.choose (i+3):ℤ) = r.choose i + r.choose (i+6) := by exact_mod_cast hap
  have hc : (r.choose (i+3):ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i+3 ≤ r)).ne'
  have eqn : (r.choose (i+3):ℤ) *
      (fall3 x*rise3 x + fall3 y*rise3 y - 2*rise3 x*rise3 y) = 0 := by
    linear_combination rise3 x*eAC - rise3 y*eCD - rise3 x*rise3 y*he
  have hz := (mul_eq_zero.mp eqn).resolve_left hc
  apply stepPoly_ne (x+y) ((x-y)^2) (by dsimp [x,y]; omega) (sq_nonneg _)
  dsimp [rise3,fall3] at hz
  linear_combination 16*hz

private lemma span_three_reflected (r i : ℕ) (hi : i+3 ≤ r)
    (hap : 2*r.choose (i+1) = r.choose i + r.choose (i+3)) : r=7 ∨ r=19 := by
  let p := r-(i+3)
  have h2 : p+2=r-(i+1) := by dsimp [p]; omega
  have h3 : p+3=r-i := by dsimp [p]; omega
  apply span_three_rows r p (by dsimp [p]; omega)
  rw [h2,h3]
  dsimp [p]
  rw [Nat.choose_symm (by omega : i+1 ≤ r), Nat.choose_symm hi,
    Nat.choose_symm (by omega : i ≤ r)]
  omega

/-- The case of three equally spaced indices on the increasing half, with spacing at least four. -/
def H1 : Prop :=
  ∀ r i d : ℕ, 24 ≤ r → 4 ≤ d → 2*(i+2*d) ≤ r →
    d*(r-(i+d)-(i+2*d)) < i+2*d →
    2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

/-- The unequal-gap case on the increasing half, with at least one spacing of three or more. -/
def H2 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2*k ≤ r → j-i ≠ k-j →
    (i+3 ≤ j ∨ j+3 ≤ k) → (k-j)*(r-j-k) < k →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

lemma classify_left (h1 : H1) (h2 : H2) (r i j k : ℕ) (hr : 24 ≤ r)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) : IsSquare (r+2) ∨ IsSquare (r+4) := by
  have hgap := right_gap_bound r i j k hij hjk hk hap
  by_cases he : j-i = k-j
  · let d := j-i
    have hj : j=i+d := by dsimp [d]; omega
    have hlast : k=i+2*d := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    rw [hj, hlast] at hap
    rcases le_or_gt 4 d with hd4 | hd4
    · apply h1 r i d hr hd4 (by omega) _ hap
      have e : k-j=d := by omega
      rwa [e,hj,hlast] at hgap
    · have hcases : d=1 ∨ d=2 ∨ d=3 := by omega
      rcases hcases with h | h | h
      · rw [h] at hap
        exact Or.inl (consecutive_square r i (by omega) hap)
      · rw [h] at hap
        exact Or.inr (step_two_square r i (by omega) hap)
      · rw [h] at hap
        exact (step_three_excluded r i (by omega) (by omega) hap).elim
  · by_cases hw : i+3 ≤ j ∨ j+3 ≤ k
    · exact h2 r i j k hr hij hjk hk he hw hgap hap
    · have hcases : (j=i+1 ∧ k=i+3) ∨ (j=i+2 ∧ k=i+3) := by omega
      rcases hcases with ⟨hj,hl⟩ | ⟨hj,hl⟩
      · rw [hj,hl] at hap
        rcases span_three_reflected r i (by omega) hap with e | e <;> omega
      · rw [hj,hl] at hap
        rcases span_three_rows r i (by omega) hap with e | e <;> omega

lemma large_rows (h1 : H1) (h2 : H2) (r : ℕ) (hr : 24 ≤ r) (h : HasThreeTermAP r) :
    IsSquare (r+2) ∨ IsSquare (r+4) := by
  obtain ⟨i,j,k,hij,hjk,hkr,hab,hbc,hap⟩ := h
  have hir : i ≤ r := by omega
  have hjr : j ≤ r := by omega
  apply classify_left h1 h2 r (min i (r-i)) (min j (r-j)) (min k (r-k)) hr
    (left_lt r i j hir hjr hab) (left_lt r j k hjr hkr hbc) (left_half r k)
  simpa only [left_value r i hir, left_value r j hjr, left_value r k hkr] using hap

/- The published square-offset witnesses and enumeration from oeis-a062730.R1. -/

lemma choose_succ_rel (n k : ℕ) : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k : ℕ) := by
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- Consecutive entries `t, t+1, t+2` of row `2t+m+2` when `2t+m+4 = m^2`. -/
lemma ap_consecutive (m t : ℕ) (hm : 3 ≤ m) (ht : 2 * t + m + 4 = m ^ 2) :
    HasThreeTermAP (2 * t + m + 2) := by
  set r := 2 * t + m + 2 with hr
  have h1 := choose_succ_rel r t
  have h2 := choose_succ_rel r (t + 1)
  have e1 : (r - t : ℕ) = t + m + 2 := by omega
  have e2 : (r - (t + 1) : ℕ) = t + m + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have pa : 0 < r.choose t := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose t : ℤ) with ha
  set b : ℤ := (r.choose (t + 1) : ℤ) with hb
  set c : ℤ := (r.choose (t + 1 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at h1 h2
  have hrel : (2 * t + m + 4 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast ht
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have key : (a + c) * ((t + m + 2) * (t + 2)) = 2 * b * ((t + m + 2) * (t + 2)) := by
    linear_combination (-((t : ℤ) + 2)) * h1 + ((t : ℤ) + m + 2) * h2 - b * hrel
  have hpos : ((t : ℤ) + m + 2) * (t + 2) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨t, t + 1, t + 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · zify; exact hab
  · zify; exact hbc
  · zify; exact key2.symm


/-- Entries `u, u+2, u+4` of row `2u+m+4` when `2u+m+8 = m^2`. -/
lemma ap_step2 (m u : ℕ) (hm : 4 ≤ m) (hu : 2 * u + m + 8 = m ^ 2) :
    HasThreeTermAP (2 * u + m + 4) := by
  set r := 2 * u + m + 4 with hr
  have g1 := choose_succ_rel r u
  have g2 := choose_succ_rel r (u + 1)
  have g3 := choose_succ_rel r (u + 2)
  have g4 := choose_succ_rel r (u + 3)
  have e1 : (r - u : ℕ) = u + m + 4 := by omega
  have e2 : (r - (u + 1) : ℕ) = u + m + 3 := by omega
  have e3 : (r - (u + 2) : ℕ) = u + m + 2 := by omega
  have e4 : (r - (u + 3) : ℕ) = u + m + 1 := by omega
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  rw [e4] at g4
  have pa : 0 < r.choose u := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose u : ℤ) with ha
  set b1 : ℤ := (r.choose (u + 1) : ℤ) with hb1
  set b : ℤ := (r.choose (u + 1 + 1) : ℤ) with hb
  set c1 : ℤ := (r.choose (u + 2 + 1) : ℤ) with hc1
  set c : ℤ := (r.choose (u + 3 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at g1 g2 g3 g4
  have hrel : (2 * u + m + 8 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hu
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hab1 : a < b1 := by nlinarith
  have hb1b : b1 < b := by nlinarith
  have hbc1 : b < c1 := by nlinarith
  have hc1c : c1 < c := by nlinarith
  have hA : b * ((u + 1) * (u + 2)) = a * ((u + m + 4) * (u + m + 3)) := by
    linear_combination ((u : ℤ) + 1) * g2 + ((u : ℤ) + m + 3) * g1
  have hC : c * ((u + 3) * (u + 4)) = b * ((u + m + 2) * (u + m + 1)) := by
    linear_combination ((u : ℤ) + 3) * g4 + ((u : ℤ) + m + 1) * g3
  have key : (a + c) * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) =
      2 * b * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) := by
    linear_combination (-(((u : ℤ) + 3) * (u + 4))) * hA + (((u : ℤ) + m + 4) * (u + m + 3)) * hC +
      b * (-(m : ℤ) ^ 2 - 4 * m * u - 11 * m - 4 * u ^ 2 - 22 * u - 30) * hrel
  have hpos : (((u : ℤ) + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4)) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨u, u + 2, u + 4, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have : a < b := lt_trans hab1 hb1b
    zify; exact this
  · have : b < c := lt_trans hbc1 hc1c
    zify; exact this
  · zify; exact key2.symm

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
lemma small_check : ∀ r < 24, ∀ k < r + 1, ∀ j < k, ∀ i < j,
    (r.factorial / (i.factorial * (r - i).factorial) < r.factorial / (j.factorial * (r - j).factorial) ∧
      r.factorial / (j.factorial * (r - j).factorial) < r.factorial / (k.factorial * (r - k).factorial) ∧
      2 * (r.factorial / (j.factorial * (r - j).factorial)) =
        r.factorial / (i.factorial * (r - i).factorial) +
          r.factorial / (k.factorial * (r - k).factorial)) →
    (r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23) := by
  decide +kernel

lemma small_rows (r : ℕ) (hr : r < 24) (h : HasThreeTermAP r) :
    r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
  obtain ⟨i, j, k, hij, hjk, hkr, h1, h2, h3⟩ := h
  rw [Nat.choose_eq_factorial_div_factorial (by omega : i ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r)] at h1 h3
  rw [Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h2
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h3
  exact small_check r hr k (by omega) j hjk i hij ⟨h1, h2, h3⟩

lemma row_sq_sub_two (m : ℕ) (hm : 3 ≤ m) : HasThreeTermAP (m ^ 2 - 2) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  have h1 : (s + 3) * (s + 3 - 1) = (s + 3) * (s + 2) := by congr 1
  rw [h1] at hw'
  have ht : 2 * (w - 2) + (s + 3) + 4 = (s + 3) ^ 2 := by
    have : 2 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_consecutive (s + 3) (w - 2) hm ht
  have hr : 2 * (w - 2) + (s + 3) + 2 = (s + 3) ^ 2 - 2 := by omega
  rwa [hr] at this

lemma row_sq_sub_four (m : ℕ) (hm : 4 ≤ m) : HasThreeTermAP (m ^ 2 - 4) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 4 := ⟨m - 4, by omega⟩
  have h1 : (s + 4) * (s + 4 - 1) = (s + 4) * (s + 3) := by congr 1
  rw [h1] at hw'
  have hu : 2 * (w - 4) + (s + 4) + 8 = (s + 4) ^ 2 := by
    have : 4 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_step2 (s + 4) (w - 4) hm hu
  have hr : 2 * (w - 4) + (s + 4) + 4 = (s + 4) ^ 2 - 4 := by omega
  rwa [hr] at this

lemma row_19 : HasThreeTermAP 19 := by
  refine ⟨4, 6, 7, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Nat.choose_eq_factorial_div_factorial (by omega : 4 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 6 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 7 ≤ 19)] <;> decide +kernel

/-! In the lemmas below `f` is the candidate enumeration of the rows (`f k = a (k + 1)`), given by
its first values `hs` and its even and odd branches: `f (2t) = (t+3)^2 - 4`, `f (2t+1) = (t+3)^2 - 2`. -/

lemma f_strictMono (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) : StrictMono f := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> norm_num [s0, s1, s2, s3]
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have : k = 3 := by omega
      subst this
      rw [s3, show 3 + 1 = 2 * 2 by rfl, he 2 le_rfl]
      norm_num
    · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
      · rw [he t (by omega), ho t (by omega)]
        omega
      · rw [ho t (by omega), show 2 * t + 1 + 1 = 2 * (t + 1) by ring, he (t + 1) (by omega)]
        nlinarith

lemma f_mem (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) (k : ℕ) : HasThreeTermAP (f k) := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · rw [s0]; exact row_sq_sub_two 3 (by omega)
    · rw [s1]; exact row_sq_sub_four 4 (by omega)
    · rw [s2]; exact row_sq_sub_two 4 (by omega)
    · rw [s3]; exact row_19
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [he t (by omega)]
      have := row_sq_sub_four (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 4 = t ^ 2 + 6 * t + 5 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 5 + 4 := by ring
        omega
      rwa [e] at this
    · rw [ho t (by omega)]
      have := row_sq_sub_two (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 2 = t ^ 2 + 6 * t + 7 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 7 + 2 := by ring
        omega
      rwa [e] at this

lemma f_surj (h1 : H1) (h2 : H2) (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7)
    (r : ℕ) (hr : HasThreeTermAP r) : ∃ k, f k = r := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge r 24 with hlt | hge
  · rcases small_rows r hlt hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, s0⟩
    · exact ⟨1, s1⟩
    · exact ⟨2, s2⟩
    · exact ⟨3, s3⟩
    · exact ⟨4, by rw [show 4 = 2 * 2 by rfl, he 2 le_rfl]; norm_num⟩
    · exact ⟨5, by rw [show 5 = 2 * 2 + 1 by rfl, ho 2 le_rfl]; norm_num⟩
  · rcases large_rows h1 h2 r hge hr with ⟨m, hm⟩ | ⟨m, hm⟩
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s + 1, ?_⟩
      rw [ho s (by omega)]
      nlinarith
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s, ?_⟩
      rw [he s (by omega)]
      nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062730.main := by
  intro h1 h2 n hn
  let f : ℕ → ℕ := fun k =>
    if k = 0 then 7 else if k = 1 then 12 else if k = 2 then 14 else if k = 3 then 19
    else if Even k then (k / 2) ^ 2 + 6 * (k / 2) + 5 else (k / 2) ^ 2 + 6 * (k / 2) + 7
  have hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19 := ⟨rfl, rfl, rfl, rfl⟩
  have he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5 := by
    intro t ht
    show (if 2 * t = 0 then 7 else if 2 * t = 1 then 12 else if 2 * t = 2 then 14
      else if 2 * t = 3 then 19 else if Even (2 * t) then (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 5
      else (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (even_two_mul t), show 2 * t / 2 = t by omega]
  have ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7 := by
    intro t ht
    have hne : ¬ Even (2 * t + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
    show (if 2 * t + 1 = 0 then 7 else if 2 * t + 1 = 1 then 12 else if 2 * t + 1 = 2 then 14
      else if 2 * t + 1 = 3 then 19 else if Even (2 * t + 1) then
        ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 5
      else ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg hne, show (2 * t + 1) / 2 = t by omega]
  have hmono := f_strictMono f hs he ho
  have hinf : (Set.ofPred HasThreeTermAP).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro x
    exact ⟨f (x + 1), f_mem f hs he ho (x + 1),
      lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le _)⟩
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred HasThreeTermAP),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := HasThreeTermAP) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj h1 h2 f hs he ho r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem f hs he ho k) (hmono.strictMonoOn _)
  have hval := heq (hS (n - 1))
  rw [a, ← hval]
  rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
  · have hev : Even (2 * s) := even_two_mul s
    rw [if_pos hev, show 2 * s - 1 = 2 * (s - 1) + 1 by omega, ho (s - 1) (by omega)]
    have : (2 * s) ^ 2 + 8 * (2 * s) + 8 = 4 * ((s - 1) ^ 2 + 6 * (s - 1) + 7) := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
      rw [show u + 1 - 1 = u by omega]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hne : ¬ Even (2 * s + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one s
    rw [if_neg hne, show 2 * s + 1 - 1 = 2 * s by omega, he s (by omega)]
    have : (2 * s + 1) ^ 2 + 10 * (2 * s + 1) + 9 = 4 * (s ^ 2 + 6 * s + 5) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.R_oeis_a062730_R2

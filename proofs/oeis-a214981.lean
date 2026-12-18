import OMAStatements.S_oeis_a214981

/-!
# A214981 · The exact limit for greedy Fibonacci and Lucas summand counts

Clark Kimberling asked for the limiting ratio of the total number of
Zeckendorf summands through n to the total obtained by using all Fibonacci
and Lucas numbers as greedy weights. The ratio tends to 3−φ, where
φ=(1+√5)/2. This gives a value strictly between 6/5 and 7/5.

Let Z(x),W(x) be the respective totals over 0≤m<x. The mixed basis
splits the interval from F(k+3) up to F(k+4) at L(k+2). The residual
blocks have lengths F(k+1) and F(k). A mixed expansion acquires one
summand on either block. A Zeckendorf expansion acquires one on the
first and two on the second. The proof identifies the registered greedy
maximum and verifies these shifts directly for every residual argument.

Set E(x)=Z(x)−(3−φ)W(x). At Fibonacci endpoints the two recurrences
have the same homogeneous part. Subtracting leaves a forcing term of
absolute value at most one, by the identity for the conjugate of φ.
Induction bounds |E(F(k))| by 10 F(k). The two-block decomposition
then gives |E(x)|≤14x for all x. A second induction bounds
k F(k) by 10 W(F(k))+4F(k). Monotonicity extends this growth
bound to intermediate x, showing that E(x)/W(x) tends to zero.

Source: Clark Kimberling, Lucas Representations of Positive Integers,
Journal of Integer Sequences 23 (2020), article 20.9.5, section 6.
https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.html
https://oeis.org/A214981
The LeftToSolve statement credits Sudharsan Rajendiran.
-/

namespace Conjectures.KimberlingRatio

open OMA.S_oeis_a214981
open Nat (fib)
def z (m : ℕ) := m.zeckendorf.length
def Z (x : ℕ) := ∑ i ∈ Finset.range x, z i
def W (x : ℕ) := ∑ i ∈ Finset.range x, a214973 i

theorem l_fib (k : ℕ) : lucas (k+2) = fib (k+3)+fib (k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ =>
    change lucas (k+2)+lucas (k+3) = _
    rw [h₀,h₁]
    change fib (k+3)+fib (k+1)+(fib (k+4)+fib (k+2)) = fib (k+5)+fib (k+3)
    have : fib (k+5) = fib (k+3)+fib (k+4) := Nat.fib_add_two
    have : fib (k+3) = fib (k+1)+fib (k+2) := Nat.fib_add_two
    omega

theorem next_fib (k : ℕ) : fib (k+4) = lucas (k+2)+fib k := by
  rw [l_fib]
  have : fib (k+4) = fib (k+2)+fib (k+3) := Nat.fib_add_two
  have : fib (k+2) = fib k + fib (k+1) := Nat.fib_add_two
  omega

theorem l_mono : Monotone (fun j => lucas (j+1)) := by
  apply monotone_nat_of_le_succ
  intro j
  change lucas (j+1) ≤ lucas j + lucas (j+1)
  omega

theorem lindex_le (j : ℕ) : j ≤ lucas j := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ k =>
      rw [l_fib]
      have h := Nat.le_fib_add_one (k+3)
      omega

theorem basis_iff (x : ℕ) : inBasis x = true ↔ 0 < x ∧ ∃ i, fib i = x ∨ lucas i = x := by
  simp only [inBasis,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨h,i,_,hp⟩; exact ⟨h,i,hp⟩
  · rintro ⟨h,i,hi⟩
    refine ⟨h,i,?_,hi⟩
    rcases hi with hf | hl
    · have := Nat.le_fib_add_one i; omega
    · have := lindex_le i; omega

private def pick (m : ℕ) := Nat.findGreatest (fun b => inBasis b = true) m
private theorem pick_pos {m} (h : 0 < m) : 0 < pick m :=
  Nat.le_findGreatest (m := 1) h (by decide)
private theorem mixed_fuel (m fuel : ℕ) (hf : m ≤ fuel) : greedyCount fuel m = a214973 m := by
  induction m using Nat.strong_induction_on generalizing fuel with
  | h m ih =>
    cases m with
    | zero => cases fuel <;> rfl
    | succ m =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
      have hp := pick_pos (m := m+1) (by omega)
      change 1 + greedyCount u (m+1-pick (m+1)) = 1 + greedyCount m (m+1-pick (m+1))
      rw [ih _ (by omega) u (by omega), ih _ (by omega) m (by omega)]

private theorem mixed_step {b r : ℕ} (hb : 0 < b) (hp : pick (b+r) = b) :
    a214973 (b+r) = a214973 r + 1 := by
  generalize hm : b+r = m at *
  cases m with
  | zero => omega
  | succ m =>
    change 1 + greedyCount m (m+1-pick (m+1)) = _
    rw [hp, show m+1-b = r by omega, mixed_fuel _ _ (by omega)]
    omega

private theorem earlier_l (k : ℕ) {j : ℕ} (hj : j ≤ k+1) : lucas j ≤ fib (k+3) := by
  cases j with
  | zero =>
    change 2 ≤ fib (k+3)
    exact Nat.fib_mono (a := 3) (by omega)
  | succ j =>
    cases k with
    | zero =>
      have : j=0 := by omega
      subst j; decide
    | succ k =>
      have h := l_mono (show j ≤ k+1 by omega)
      have e := next_fib k
      change lucas (j+1) ≤ lucas (k+2) at h
      change lucas (j+1) ≤ fib (k+4)
      omega

private theorem pick_f (k r : ℕ) (hr : r < fib (k+1)) :
    pick (fib (k+3)+r) = fib (k+3) := by
  have e := l_fib k
  have g := next_fib k
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by omega, fun h => (basis_iff _).mpr ⟨Nat.pos_of_ne_zero h,k+3,Or.inl rfl⟩,?_⟩
  intro x hgt hx hbx
  obtain ⟨_,j,hj | hj⟩ := (basis_iff x).mp hbx
  · by_cases hj' : j ≤ k+3
    · have := Nat.fib_mono hj'; omega
    · have := Nat.fib_mono (show k+4 ≤ j by omega); omega
  · by_cases hj' : j ≤ k+1
    · have := earlier_l k hj'; omega
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hl := l_mono (show k+1 ≤ t by omega)
      change lucas (k+2) ≤ lucas t.succ at hl
      omega

private theorem pick_l (k r : ℕ) (hr : r < fib k) :
    pick (lucas (k+2)+r) = lucas (k+2) := by
  have e := l_fib k
  have g := next_fib k
  have e' : lucas (k+3) = fib (k+4)+fib (k+2) := l_fib (k+1)
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by omega, fun h => (basis_iff _).mpr ⟨Nat.pos_of_ne_zero h,k+2,Or.inr rfl⟩,?_⟩
  intro x hgt hx hbx
  obtain ⟨_,j,hj | hj⟩ := (basis_iff x).mp hbx
  · by_cases hj' : j ≤ k+3
    · have := Nat.fib_mono hj'; omega
    · have := Nat.fib_mono (show k+4 ≤ j by omega); omega
  · cases j with
    | zero =>
      have := earlier_l k (j := 0) (by omega); omega
    | succ j =>
      by_cases hk : j ≤ k+1
      · have h := l_mono hk
        change lucas (j+1) ≤ lucas (k+2) at h; omega
      · have h := l_mono (show k+2 ≤ j by omega)
        change lucas (k+3) ≤ lucas (j+1) at h; omega

theorem z_fib_shift (k r : ℕ) (hr : r < fib k) :
    z (fib (k+1)+r) = 1 + z r := by
  have hp := Nat.fib_pos.mpr (show 0 < k+1 by omega)
  have h₁ : k+1 ≤ Nat.greatestFib (fib (k+1)+r) := Nat.le_greatestFib.mpr (by omega)
  have h₂ : Nat.greatestFib (fib (k+1)+r) < k+2 :=
    Nat.greatestFib_lt.mpr (by rw [Nat.fib_add_two]; omega)
  unfold z
  rw [Nat.zeckendorf_of_pos (by omega : 0 < fib (k+1)+r), show Nat.greatestFib (fib (k+1)+r) = k+1 by omega,
    Nat.add_sub_cancel_left, List.length_cons, Nat.add_comm 1]

theorem z_l_shift (k r : ℕ) (hr : r < fib k) : z (lucas (k+2)+r) = 2+z r := by
  rw [l_fib,Nat.add_assoc,z_fib_shift (k+2) _ (by have h : fib (k+2)=fib k+fib (k+1) := Nat.fib_add_two; omega),
      z_fib_shift _ _ hr]; omega

theorem sum_shift (d : ℕ → ℕ) (a r c : ℕ) (h : ∀ i < r, d (a+i) = c + d i) :
    (∑ i ∈ Finset.range (a+r), d i) = (∑ i ∈ Finset.range a, d i) + (∑ i ∈ Finset.range r, d i) + c*r := by
  rw [Finset.sum_range_add]
  have he := Finset.sum_congr (s₁ := Finset.range r) rfl (fun i hi => h i (Finset.mem_range.mp hi))
  rw [he, Finset.sum_add_distrib]
  simp [Nat.mul_comm, Nat.add_assoc, Nat.add_comm]

theorem first_z (k r : ℕ) (hr : r ≤ fib (k+2)) :
    Z (fib (k+3)+r) = Z (fib (k+3)) + Z r + r := by
  simpa [Z] using sum_shift z (fib (k+3)) r 1 (fun i hi => z_fib_shift (k+2) i (by omega))

theorem second_z (k r : ℕ) (hr : r ≤ fib k) :
    Z (lucas (k+2)+r) = Z (lucas (k+2)) + Z r + 2*r :=
  sum_shift z _ _ _ (fun i hi => z_l_shift _ _ (by omega))

theorem first_w (k r : ℕ) (hr : r ≤ fib (k+1)) :
    W (fib (k+3)+r) = W (fib (k+3)) + W r + r := by
  have hp := Nat.fib_pos.mpr (show 0 < k+3 by omega)
  simpa [W] using sum_shift a214973 (fib (k+3)) r 1 (fun i hi =>
    (mixed_step hp (pick_f k i (by omega))).trans (Nat.add_comm _ _))

theorem second_w (k r : ℕ) (hr : r ≤ fib k) :
    W (lucas (k+2)+r) = W (lucas (k+2)) + W r + r := by
  have hp := lindex_le (k+2)
  simpa [W] using sum_shift a214973 (lucas (k+2)) r 1 (fun i hi =>
    (mixed_step (by omega) (pick_l k i (by omega))).trans (Nat.add_comm _ _))

open OMA.S_oeis_a214981
open Nat (fib)
noncomputable section

def ratioValue : ℝ := 3 - Real.goldenRatio
def errorAt (x : ℕ) : ℝ := (Z x : ℝ) - ratioValue * (W x : ℝ)

theorem ratio_range : 6/5 < ratioValue ∧ ratioValue < 7/5 := by
  have h := Real.goldenRatio_sq
  have h₁ := Real.one_lt_goldenRatio
  constructor
  · unfold ratioValue
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ Real.goldenRatio-9/5 by linarith) (show 0 ≤ Real.goldenRatio+4/5 by linarith)]
  · unfold ratioValue
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 8/5-Real.goldenRatio by linarith) (show 0 ≤ Real.goldenRatio+3/5 by linarith)]

theorem w_four (k : ℕ) : W (fib (k+4)) = W (fib (k+3)) + W (fib (k+1)) + W (fib k) + fib (k+2) := by
  have hl := first_w k (fib (k+1)) le_rfl
  rw [← l_fib] at hl
  have hg := second_w k (fib k) le_rfl
  rw [← next_fib,hl] at hg
  have he : fib (k+2) = fib k + fib (k+1) := Nat.fib_add_two
  omega

theorem z_two (k : ℕ) : Z (fib (k+2)) = Z (fib (k+1)) + Z (fib k) + fib k := by
  have h := sum_shift z (fib (k+1)) (fib k) 1 (z_fib_shift k)
  simpa only [Z, Nat.one_mul, ← Nat.fib_add_two, Nat.add_comm (fib (k+1)) (fib k)] using h

theorem z_four (k : ℕ) : Z (fib (k+4)) =
    Z (fib (k+3)) + Z (fib (k+1)) + Z (fib k) + fib k + fib (k+2) := by
  change Z (fib ((k+2)+2)) = _
  rw [z_two (k+2), z_two k]
  ac_rfl

theorem forcing (k : ℕ) : |(fib k : ℝ) + (1-ratioValue) * fib (k+2)| ≤ 1 := by
  have h₁ : (fib (k+2) : ℝ) = fib k + fib (k+1) := by exact_mod_cast (Nat.fib_add_two (n:=k))
  have h₂ : Real.goldenConj * fib (k+2) + fib (k+1) = Real.goldenConj^(k+2) :=
    Real.goldenConj_mul_fib_succ_add_fib (k+1)
  have h₃ := Real.goldenRatio_add_goldenConj
  have he : (fib k : ℝ)+(1-ratioValue)*fib (k+2) = -(Real.goldenConj^(k+2)) := by
    unfold ratioValue
    nlinarith [congrArg (· * (fib (k+2) : ℝ)) h₃]
  rw [he, abs_neg, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [Real.goldenRatio_lt_two], by linarith [Real.goldenConj_neg]⟩)

theorem error_four (k : ℕ) : errorAt (fib (k+4)) =
    errorAt (fib (k+3)) + errorAt (fib (k+1)) + errorAt (fib k) +
      ((fib k : ℝ) + (1-ratioValue)*fib (k+2)) := by
  simp only [errorAt, z_four k, w_four k, Nat.cast_add]
  ring

theorem fib_four (k : ℕ) : fib (k+4) = fib (k+3)+fib (k+1)+fib k := by
  have h : fib (k+4) = fib (k+2)+fib (k+3) := Nat.fib_add_two
  have h' : fib (k+2) = fib k + fib (k+1) := Nat.fib_add_two
  omega

theorem error_fib_pos (j : ℕ) : |errorAt (fib (j+1))|+1 ≤ 10*(fib (j+1) : ℝ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 4
    · have hz : (Z 1 = 0 ∧ W 1 = 0) ∧ (Z 2 = 1 ∧ W 2 = 1) ∧ (Z 3 = 2 ∧ W 3 = 2) := by
        have z₀ : z 0 = 0 := by simp [z]
        have z₁ : z 1 = 1 := by simpa [z₀] using z_fib_shift 1 0 (by decide)
        have z₂ : z 2 = 1 := by simpa [z₀, Nat.fib_add_two] using z_fib_shift 2 0 (by decide)
        have w₀ : a214973 0 = 0 := rfl
        have w₁ : a214973 1 = 1 := by decide
        have w₂ : a214973 2 = 1 := by decide
        norm_num [Z,W,Finset.sum_range_succ,z₀,z₁,z₂,w₀,w₁,w₂]
      have hc := ratio_range
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
        norm_num [Nat.fib_add_two, errorAt, hz] <;> rw [abs_of_nonpos (by linarith)] <;> linarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ j)
      have h0 := ih k (by omega)
      have h1 := ih (k+1) (by omega)
      have h3 := ih (k+3) (by omega)
      have hs := forcing (k+1)
      have hrec := error_four (k+1)
      have hf : (fib ((k+1)+4) : ℝ) = fib ((k+1)+3)+fib ((k+1)+1)+fib (k+1) := by exact_mod_cast fib_four (k+1)
      have hm : |errorAt (fib ((k+1)+4))| ≤ |errorAt (fib ((k+1)+3))| + |errorAt (fib ((k+1)+1))| +
        |errorAt (fib (k+1))| + |(fib (k+1) : ℝ)+(1-ratioValue)*fib ((k+1)+2)| := by
        rw [hrec]
        grw [abs_add_le, abs_add_le, abs_add_le]
      have he : 4+k+1 = (k+1)+4 := by omega
      rw [he]
      change |errorAt (fib (k+4))| + 1 ≤ 10*(fib (k+4) : ℝ) at h3
      change |errorAt (fib (k+2))| + 1 ≤ 10*(fib (k+2) : ℝ) at h1
      linarith

theorem error_fib (k : ℕ) : |errorAt (fib k)| ≤ 10*(fib k : ℝ) := by
  cases k with
  | zero => simp [errorAt,Z,W]
  | succ k => linarith [error_fib_pos k]

theorem bound_step (s r : ℕ) (c : ℝ) (hz : (Z (s+r):ℝ)=Z s+Z r+c*r)
    (hw : W (s+r)=W s+W r+r) (hc : |c-ratioValue|≤2) :
    |errorAt (s+r)| ≤ |errorAt s| + |errorAt r| + 2*r := by
  have he : errorAt (s+r) = errorAt s + errorAt r + (c-ratioValue)*r := by
    simp only [errorAt,hz,hw,Nat.cast_add]; ring
  rw [he]
  calc
    _ ≤ |errorAt s| + |errorAt r| + |(c-ratioValue)*(r:ℝ)| := by grw [abs_add_le,abs_add_le]
    _ ≤ _ := by rw [abs_mul, show |(r:ℝ)|=(r:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]; gcongr

theorem first_bound (k r : ℕ) (hr : r ≤ fib (k+1)) :
    |errorAt (fib (k+3)+r)| ≤ |errorAt (fib (k+3))| + |errorAt r| + 2*r := by
  apply bound_step _ _ 1 _ (first_w _ _ hr) (by rw [abs_le]; constructor <;> linarith [ratio_range.1,ratio_range.2])
  have h := first_z k r (hr.trans (Nat.fib_mono (by omega)))
  simpa using congrArg (Nat.cast : ℕ → ℝ) h

theorem second_bound (k r : ℕ) (hr : r ≤ fib k) :
    |errorAt (lucas (k+2)+r)| ≤ |errorAt (lucas (k+2))| + |errorAt r| + 2*r := by
  apply bound_step _ _ 2 _ (second_w _ _ hr) (by rw [abs_le]; constructor <;> linarith [ratio_range.1,ratio_range.2])
  exact_mod_cast second_z k r hr

theorem error_lucas (k : ℕ) : |errorAt (lucas (k+2))| ≤ 12 * (lucas (k+2) : ℝ) := by
  rw [l_fib, Nat.cast_add]
  exact (first_bound k (fib (k+1)) le_rfl).trans (by linarith [error_fib (k+3), error_fib (k+1), Nat.cast_nonneg (α := ℝ) (fib (k+3))])

end

open OMA.S_oeis_a214981
open Nat (fib)
noncomputable section

theorem fib_cover (x : ℕ) (h : 2 ≤ x) :
    ∃ k, fib (k+3) ≤ x ∧ x < fib (k+4) := by
  have hi : 3 ≤ Nat.greatestFib x := Nat.le_greatestFib.mpr h
  let k := Nat.greatestFib x-3
  have he : k+3 = Nat.greatestFib x := by dsimp [k]; omega
  refine ⟨k, he ▸ ?_, ?_⟩
  · exact Nat.fib_greatestFib_le _
  · change x < fib ((k+3)+1)
    rw [he]
    exact Nat.lt_fib_greatestFib_add_one x

theorem error_linear (x : ℕ) : |errorAt x| ≤ 14*(x : ℝ) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 2
    · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · simpa only [Nat.fib_zero, Nat.cast_zero, mul_zero] using error_fib 0
      · have h : |errorAt 1| ≤ 10 := by simpa using error_fib 1
        norm_num; linarith
    · obtain ⟨k,hlo,hhi⟩ := fib_cover x (by omega)
      have hf := l_fib k
      have hg := next_fib k
      have hp := Nat.fib_pos.mpr (show 0 < k+3 by omega)
      by_cases hh : x < lucas (k+2)
      · let r := x-fib (k+3)
        have he : fib (k+3)+r = x := by dsimp [r]; omega
        have hle : r ≤ fib (k+1) := by omega
        have hsm : r ≤ fib (k+3) := hle.trans (Nat.fib_mono (by omega))
        have hl := first_bound k r hle
        have hrec := ih r (by omega)
        have hbase := error_fib (k+3)
        rw [← he, Nat.cast_add]
        exact hl.trans (by linarith [show (r:ℝ) ≤ fib (k+3) by exact_mod_cast hsm])
      · let r := x-lucas (k+2)
        have he : lucas (k+2)+r=x := by dsimp [r]; omega
        have hle : r ≤ fib k := by omega
        have hsm : r ≤ lucas (k+2) := by have h' := Nat.fib_mono (show k≤k+3 by omega); omega
        have hl := second_bound k r hle
        have hrec := ih r (by omega)
        have hbase := error_lucas k
        rw [← he, Nat.cast_add]
        exact hl.trans (by linarith [show (r:ℝ) ≤ lucas (k+2) by exact_mod_cast hsm])

theorem growth_fib (k : ℕ) : k*fib k ≤ 10*W (fib k)+4*fib k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 4
    · have h := Nat.mul_le_mul_right (fib k) (by omega : k ≤ 4)
      omega
    · let j := k-4
      have he : j+4 = k := by dsimp [j]; omega
      have h₀ := ih j (by omega)
      have h₁ := ih (j+1) (by omega)
      have h₃ := ih (j+3) (by omega)
      have hf := fib_four j
      have hfa := Nat.fib_mono (show j ≤ j+2 by omega)
      have hfb := Nat.fib_mono (show j+1 ≤ j+2 by omega)
      have hfc : fib (j+3) = fib (j+1)+fib (j+2) := Nat.fib_add_two
      rw [← he, w_four j, hf]
      nlinarith only [h₀,h₁,h₃,hfa,hfb,hfc, Nat.zero_le (fib (j+2))]

theorem W_mono : Monotone W := by
  apply monotone_nat_of_le_succ
  intro k
  simp [W, Finset.sum_range_succ]

theorem growth_between (x k : ℕ) (hl : fib (k+3) ≤ x) (hh : x < fib (k+4)) :
    (k+3)*x ≤ 20*W x + 8*x := by
  have h₁ := growth_fib (k+3)
  have h₂ := W_mono hl
  have H : fib (k+4) = fib (k+2)+fib (k+3) := Nat.fib_add_two
  have H' := Nat.fib_mono (show k+2≤k+3 by omega)
  have hx : x ≤ 2*fib (k+3) := by omega
  have h₃ := Nat.mul_le_mul_left (k+3) hx
  nlinarith only [h₁,h₂,h₃,hl]

end

open OMA.S_oeis_a214981
open Nat (fib)
open Filter
noncomputable section

private theorem drop_zero (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range (n+1), f k := by
  apply Finset.sum_subset_zero_on_sdiff
  · intro x hx
    have := (Finset.mem_Icc.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  · intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
    have := Finset.mem_range.mp ha
    have he : x=0 := by
      by_contra! hh; exact hb (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [he]
  · simp

/-- Kimberling's conjectured interval contains the exact limit 3 − φ. -/
theorem exact_limit :
    Filter.Tendsto (fun n : ℕ => (a179180 n : ℝ) / (a214981 n : ℝ)) Filter.atTop (nhds ratioValue) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (280/ε+8)
  refine ⟨fib (K+5)+2, ?_⟩
  intro n hn
  let x := n+1
  have hx : 2 ≤ x := by dsimp [x]; omega
  obtain ⟨k,hlo,hhi⟩ := fib_cover x hx
  have hlarge : K ≤ k+3 := by
    by_contra! hs
    have he := Nat.fib_mono (show k+4 ≤ K+5 by omega)
    dsimp [x] at hhi; omega
  have hK' : (280/ε+8 : ℝ) < ((k+3 : ℕ) : ℝ) :=
    hK.trans_le (by exact_mod_cast hlarge)
  have hg : ((k+3 : ℕ) : ℝ)*x ≤ 20*(W x : ℝ)+8*x := by exact_mod_cast growth_between x k hlo hhi
  have hx' : (0:ℝ)<x := by exact_mod_cast (by omega : 0 < x)
  have hprod := mul_lt_mul_of_pos_right hK' hx'
  have hquot : (280/ε)*(x:ℝ) < 20*(W x : ℝ) := by linarith
  have heps : 14*(x:ℝ) < ε*(W x : ℝ) := by
    have hh := mul_lt_mul_of_pos_left hquot hε
    have hid : ε*(280/ε)=280 := by field_simp
    rw [← mul_assoc, hid] at hh
    linarith
  have hw : 0 < (W x : ℝ) := by
    by_contra! he
    have := mul_nonpos_of_nonneg_of_nonpos hε.le he
    linarith
  have hzEq : a179180 n = Z x := drop_zero z (by simp [z]) n
  have hwEq : a214981 n = W x := drop_zero a214973 rfl n
  rw [hzEq,hwEq,Real.dist_eq,div_sub' (ne_of_gt hw),abs_div,abs_of_pos hw,div_lt_iff₀ hw]
  have hlin := error_linear x
  simpa only [errorAt, mul_comm (W x : ℝ) ratioValue] using hlin.trans_lt heps

theorem kimberling_limit : ∃ c : ℝ, 6/5 ≤ c ∧ c ≤ 7/5 ∧
    Filter.Tendsto (fun n : ℕ => (a179180 n : ℝ) / (a214981 n : ℝ)) Filter.atTop (nhds c) :=
  ⟨ratioValue,ratio_range.1.le,ratio_range.2.le,exact_limit⟩
end

end Conjectures.KimberlingRatio

theorem OMA.solution : type_of% @OMA.S_oeis_a214981.main := Conjectures.KimberlingRatio.kimberling_limit

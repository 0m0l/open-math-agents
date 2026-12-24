import OMAStatements.S_mo_258155
import Mathlib

-- Credit: @RoaringRagnar
-- Source: https://mathoverflow.net/questions/258155

namespace BeattyRatio
open OMA.S_mo_258155
private lemma floor_step {x r : ℝ} (h₁ : 1 ≤ r) (h₂ : r ≤ 2) :
    1 ≤ ⌊x+r⌋ - ⌊x⌋ ∧ ⌊x+r⌋ - ⌊x⌋ ≤ 2 := by
  have hlo : ⌊x⌋ + 1 ≤ ⌊x + r⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  have hhi : ⌊x+r⌋ < ⌊x⌋ + 3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one x]
  omega

private theorem floor_second_difference (x r : ℝ) (h₁ : 1 ≤ r) (h₂ : r ≤ 2) :
    |⌊x+r+r⌋ - 2*⌊x+r⌋ + ⌊x⌋| ≤ 1 := by
  obtain ⟨a,b⟩ := floor_step (x := x) h₁ h₂
  obtain ⟨c,d⟩ := floor_step (x := x+r) h₁ h₂
  apply abs_le.mpr
  omega

private theorem floor_goldenRatio_nat (n : ℕ) :
    ⌊(n : ℝ) * Real.goldenRatio⌋ = ((n + (5*n^2).sqrt)/2 : ℕ) := by
  let a := (5*n^2).sqrt
  let k := (n+a)/2
  have ha : a ^ 2 ≤ 5 * n ^ 2 := Nat.sqrt_le' _
  have hb : 5 * n ^ 2 < (a + 1)^2 := Nat.lt_succ_sqrt' _
  have ha' : (a : ℝ)^2 ≤ 5 * (n : ℝ)^2 := by exact_mod_cast ha
  have hb' : 5 * (n : ℝ)^2 < ((a : ℝ)+1)^2 := by exact_mod_cast hb
  have hsq : ((n : ℝ) * Real.sqrt 5)^2 = 5 * (n : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
    ring
  have h0 : 0 ≤ (n : ℝ) * Real.sqrt 5 := by positivity
  have hal : (a : ℝ) ≤ (n : ℝ) * Real.sqrt 5 := by nlinarith
  have har : (n : ℝ) * Real.sqrt 5 < (a : ℝ)+1 := by nlinarith
  have hkl : 2*k ≤ n+a := by dsimp [k]; omega
  have hkr : n+a ≤ 2*k+1 := by dsimp [k]; omega
  have hkl' : 2*(k : ℝ) ≤ (n : ℝ)+a := by exact_mod_cast hkl
  have hkr' : (n : ℝ)+a ≤ 2*(k : ℝ)+1 := by exact_mod_cast hkr
  change ⌊(n : ℝ) * Real.goldenRatio⌋ = (k : ℤ)
  rw [Int.floor_eq_iff]
  push_cast
  unfold Real.goldenRatio
  constructor <;> linarith

def val (n : ℕ) : ℤ := ((n+1 + (5*(n+1)^2).sqrt)/2 : ℕ)
theorem f_val (n : ℕ) : f n = val n := by
  simpa [f, val, Nat.cast_add] using floor_goldenRatio_nat (n+1)

noncomputable def b (n : ℕ) : ℤ := (-1)^n * c n
def g (n : ℕ) : ℤ := (-1)^n * val n
def shift (a : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | n+1 => a n
def d (n : ℕ) : ℤ := g n + 2*shift g n + shift (shift g) n
def conv (a b : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), a (n-i) * b i

theorem dbound (n : ℕ) : |d n| ≤ 1 := by
  rcases n with _ | (_ | n)
  · norm_num [d,g,val,shift]
  · norm_num [d,g,val,shift]
  · have h := floor_second_difference (((n:ℝ)+1)*Real.goldenRatio) Real.goldenRatio
      (by linarith [Real.one_lt_goldenRatio]) (by linarith [Real.goldenRatio_lt_two])
    have h' : |f (n+2) - 2*f (n+1) + f n| ≤ 1 := by
      convert! h using 2 <;> unfold f <;> push_cast <;> ring_nf
    simp only [f_val] at h'
    change |(-1:ℤ)^(n+2)*val (n+2) + 2*((-1)^ (n+1)*val (n+1)) + (-1)^n*val n| ≤ 1
    simp only [pow_succ]
    rw [show (-1:ℤ)^n * -1 * -1 * val (n+2) + 2*((-1)^n * -1 * val (n+1)) + (-1)^n * val n =
      (-1)^n * (val (n+2)-2*val (n+1)+val n) by ring, abs_mul, abs_neg_one_pow, one_mul]
    exact h'

theorem cb (n : ℕ) : conv g b n = if n=0 then 1 else 0 := by
  cases n with
  | zero => norm_num [conv,g,b,c,val]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false]
    unfold conv
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self]
    have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        g (n+1-i) * b i = (-1:ℤ)^(n+1) * (f (n+1-i) * c i) := by
      have hle : i ≤ n+1 := by have := Finset.mem_range.mp hi; omega
      unfold g b
      rw [f_val]
      have hh : (-1:ℤ)^(n+1-i) * (-1)^i = (-1:ℤ)^(n+1) := by rw [← pow_add, Nat.sub_add_cancel hle]
      linear_combination (val (n+1-i)*c i)*hh
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, b, c]
    have hg : g 0 = 1 := by norm_num [g,val]
    rw [hg, one_mul, Fin.sum_univ_eq_sum_range (fun i => f (n+1-i)*c i) (n+1)]
    ring

theorem conv_shift (a b : ℕ → ℤ) (n : ℕ) : conv (shift a) b (n+1) = conv a b n := by
  unfold conv
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, shift, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+1-i = (n-i)+1 by have := Finset.mem_range.mp hi; omega]

theorem cd (n : ℕ) : conv d b (n+3) = 0 := by
  have he : conv d b (n+3) = conv g b (n+3) + 2*conv (shift g) b (n+3) +
      conv (shift (shift g)) b (n+3) := by
    simp only [conv,d,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [he, conv_shift,conv_shift,conv_shift,cb,cb,cb]
  simp

end BeattyRatio

namespace BeattyRatio

theorem box (v : ℕ → ℤ) (e : ℤ)
    (lo : ∀ j < 12, 8*v (j+1) ≤ 5*v j) (hi : ∀ j < 12, 5*v j ≤ 9*v (j+1))
    (hl : -8*v 12 ≤ 3*e) (hu : 3*e ≤ 8*v 12) (hv : 0 ≤ v 0) :
    8*v 0 ≤ 5*((1)*v 0 + (1)*v 1 + (1)*v 2 + (0)*v 3 + (-1)*v 4 + (-1)*v 5 + (-1)*v 6 + (-1)*v 7 + (0)*v 8 + (1)*v 9 + (1)*v 10 + (0)*v 11 + e) ∧ 5*((1)*v 0 + (1)*v 1 + (1)*v 2 + (0)*v 3 + (-1)*v 4 + (-1)*v 5 + (-1)*v 6 + (-1)*v 7 + (0)*v 8 + (1)*v 9 + (1)*v 10 + (0)*v 11 + e) ≤ 9*v 0 := by
  constructor <;> linarith only [lo 0 (by decide), lo 1 (by decide), lo 2 (by decide), lo 3 (by decide),
    lo 4 (by decide), lo 5 (by decide), lo 6 (by decide), lo 7 (by decide), lo 8 (by decide),
    lo 9 (by decide), lo 10 (by decide), lo 11 (by decide), hi 0 (by decide), hi 1 (by decide),
    hi 2 (by decide), hi 3 (by decide), hi 4 (by decide), hi 5 (by decide), hi 6 (by decide),
    hi 7 (by decide), hi 8 (by decide), hi 9 (by decide), hi 10 (by decide), hi 11 (by decide),
    hl, hu, hv]

end BeattyRatio

namespace BeattyRatio
open OMA.S_mo_258155
def Good (n : ℕ) : Prop :=
  0 < b n ∧ 3*(∑ i ∈ Finset.range (n+1), b i) ≤ 8*b n ∧
  (0 < n → 8*b (n-1) ≤ 5*b n) ∧ (5 ≤ n → 5*b n ≤ 9*b (n-1))

theorem early (n : ℕ) (hn : n ≤ 16) : Good n := by
  have hb : ∀ n ≤ 16, b n = [1,3,5,9,17,30,52,90,154,262,446,758,1285,2176,3683,6230,10533].getD n 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases n with _ | n
      · simp [b, c]
      · have h := cb (n+1)
        have : n ≤ 15 := by omega
        interval_cases n <;> norm_num [conv, Finset.sum_range_succ, g, val, ih] at h ⊢ <;> omega
  interval_cases n <;> norm_num [Good, Finset.sum_range_succ, hb]
theorem tail_bound (m : ℕ) (h : ∀ i ≤ m, Good i) :
    let e := -(∑ i ∈ Finset.range (m+1), d (m+13-i)*b i);
    -8*b m ≤ 3*e ∧ 3*e ≤ 8*b m := by
  dsimp only
  have he : |∑ i ∈ Finset.range (m+1), d (m+13-i)*b i| ≤ ∑ i ∈ Finset.range (m+1), b i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hp := (h i (by omega)).1
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_left hp.le (dbound _)
  have hm := (h m le_rfl).2.1
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> omega
theorem twelve (m : ℕ) :
    b (m+13) = (1)*b (m+12) + (1)*b (m+11) + (1)*b (m+10) + (0)*b (m+9) + (-1)*b (m+8) + (-1)*b (m+7) + (-1)*b (m+6) + (-1)*b (m+5) + (0)*b (m+4) + (1)*b (m+3) + (1)*b (m+2) + (0)*b (m+1) - ∑ i ∈ Finset.range (m+1), d (m+13-i)*b i := by
  have h := cd (m+10)
  change ∑ i ∈ Finset.range ((m+1)+13), d (m+13-i)*b i = 0 at h
  rw [Finset.sum_range_add] at h
  have expand (F : ℕ → ℤ) : (∑ i ∈ Finset.range 13, F i) = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 + F 10 + F 11 + F 12 := by simp [Finset.sum_range_succ]
  rw [expand] at h
  set S := ∑ i ∈ Finset.range (m+1), d (m+13-i)*b i
  simp only [show ∀ k, m+13-(m+1+k) = 12-k by omega] at h
  norm_num [d, g, val, shift, Nat.add_assoc] at h
  linarith only [h]

set_option maxHeartbeats 900000 in
theorem all_good (n : ℕ) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 16
    · exact early n hs
    obtain ⟨m,rfl⟩ : ∃ m, n = m+13 := ⟨n-13, by omega⟩
    let v := fun j : ℕ => b (m+12-j)
    let e := -(∑ i ∈ Finset.range (m+1), d (m+13-i)*b i)
    have hlo (j : ℕ) (hj : j < 12) : 8*v (j+1) ≤ 5*v j := by
      dsimp [v]
      rw [show m+12-(j+1) = (m+12-j)-1 by omega]
      exact (ih (m+12-j) (by omega)).2.2.1 (by omega)
    have hhi (j : ℕ) (hj : j < 12) : 5*v j ≤ 9*v (j+1) := by
      dsimp [v]
      rw [show m+12-(j+1) = (m+12-j)-1 by omega]
      exact (ih (m+12-j) (by omega)).2.2.2 (by omega)
    obtain ⟨hle,hue⟩ := tail_bound m (fun i hi => ih i (by omega))
    have vt : v 12 = b m := by rfl
    rw [← vt] at hle hue
    have vp : 0 < v 0 := by simpa [v] using (ih (m+12) (by omega)).1
    obtain ⟨h1,h2⟩ := box v e hlo hhi hle hue vp.le
    dsimp [v,e] at h1 h2
    norm_num [Nat.add_sub_assoc] at h1 h2
    have hb := twelve m
    have lower : 8*b (m+12) ≤ 5*b (m+13) := by linarith only [hb,h1]
    have upper : 5*b (m+13) ≤ 9*b (m+12) := by linarith only [hb,h2]
    have prev := ih (m+12) (by omega)
    have pos := prev.1
    refine ⟨by omega, ?_, fun _ => lower, fun _ => upper⟩
    rw [Finset.sum_range_succ]
    have mass := prev.2.1
    linarith only [mass, lower]

theorem answer (n : ℕ) : 0 ≤ c n ↔ Even n := by
  have hb := (all_good n).1
  unfold b at hb
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul] at hb
    exact iff_of_true hb.le he
  · rw [ho.neg_one_pow, neg_one_mul] at hb
    exact iff_of_false (by omega) (Nat.not_even_iff_odd.mpr ho)

end BeattyRatio

theorem OMA.solution : type_of% @OMA.S_mo_258155.main := BeattyRatio.answer

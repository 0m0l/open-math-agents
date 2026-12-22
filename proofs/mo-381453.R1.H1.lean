import OMAReductions.R_mo_381453_R1

/-!
For m < p^i ≤ 6m there is a carry in either 3m+3m or m+2m
at modulus p^i. This bounds the ratio of the two consecutive
least common multiples by a multinomial coefficient.
-/

open Chebyshev Finset ArithmeticFunction

namespace Sixfold

private theorem carry {m d : ℕ} (a : m < d) (b : d ≤ 6*m) :
    d ≤ 3*m%d + 3*m%d ∨ d ≤ m%d + 2*m%d := by
  rw [Nat.mod_eq_of_lt a]
  by_cases h : 3*m < d
  · left
    rw [Nat.mod_eq_of_lt h]
    omega
  by_cases g : 2*m < d
  · right
    rw [Nat.mod_eq_of_lt g]
    omega
  by_cases f : 3*m < 2*d
  · left
    rw [Nat.mod_eq_sub_mod (show 3*m ≥ d by omega), Nat.mod_eq_of_lt (by omega : 3*m-d < d)]
    omega
  right
  rw [Nat.mod_eq_sub_mod (show 2*m ≥ d by omega), Nat.mod_eq_of_lt (by omega : 2*m-d < d)]
  omega

private theorem multiple (m : ℕ) (hm : 0 < m) :
    (Nat.lcmUpto (6*m)) ∣ m.lcmUpto * ((6*m).choose (3*m) * (3*m).choose m) := by
  have ca := Nat.choose_ne_zero (show 3*m ≤ 6*m by omega)
  have cb := Nat.choose_ne_zero (show m ≤ 3*m by omega)
  have cm := Nat.lcmUpto_ne_zero m
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (mul_ne_zero cm (mul_ne_zero ca cb))).mp
  intro p hp
  rw [Nat.factorization_mul cm (mul_ne_zero ca cb), Nat.factorization_mul ca cb]
  simp only [Finsupp.add_apply,Nat.factorization_lcmUpto _ hp]
  let b := Nat.log p (6*m)+1
  have hb : Nat.log p (6*m) < b := Nat.lt_succ_self _
  have hb' : Nat.log p (3*m) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  rw [Nat.factorization_choose hp (by omega) hb, Nat.factorization_choose hp (by omega) hb',
    show 6*m-3*m=3*m by omega,show 3*m-m=2*m by omega]
  let A := (Ico 1 b).filter (fun i => p^i ≤ 3*m%p^i + 3*m%p^i)
  let B := (Ico 1 b).filter (fun i => p^i ≤ m%p^i + 2*m%p^i)
  have sub : Ico (Nat.log p m+1) b ⊆ A ∪ B := by
    intro i hi
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    have mem : i ∈ Ico 1 b := mem_Ico.mpr ⟨by omega,iu⟩
    have l := (Nat.lt_pow_succ_log_self hp.one_lt m).trans_le (Nat.pow_le_pow_right hp.pos il)
    have u : p^i ≤ 6*m := (Nat.pow_le_pow_right hp.pos
      (show i ≤ Nat.log p (6*m) from Nat.le_of_lt_succ iu)).trans (Nat.pow_log_le_self p (by omega))
    rcases carry l u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h
  change Nat.log p (6*m) ≤ Nat.log p m + (#A + #B)
  unfold b at h
  omega

private theorem second (m : ℕ) : 2^(2*m) * (3*m).choose m ≤ 3^(3*m) := by
  have t := single_le_sum (s:=range (3*m+1))
    (f:=fun i => (1:ℕ)^i * 2^(3*m-i) * ↑((3*m).choose i))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show m < 3*m+1 by omega))
  have e := add_pow (1:ℕ) 2 (3*m)
  simp only [Nat.cast_id] at e
  rw [← e] at t
  simpa [show 3*m-m=2*m by omega] using t

private theorem step (m : ℕ) (hm : 0 < m) :
    ψ (↑(6*m : ℕ)) ≤ ψ (↑m) + (607:ℝ)/100*m := by
  let A := (6*m).choose (3*m)
  let B := (3*m).choose m
  have ha : 0 < (A:ℝ) := by exact_mod_cast Nat.choose_pos (show 3*m ≤ 6*m by omega)
  have hb : 0 < (B:ℝ) := by exact_mod_cast Nat.choose_pos (show m ≤ 3*m by omega)
  have h0 : 0 < (m.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  have c1 : Real.log A ≤ Real.log ((2:ℝ)^(6*m)) :=
    Real.log_le_log ha (by exact_mod_cast Nat.choose_le_two_pow (6*m) (3*m))
  have c2 : Real.log ((2:ℝ)^(2*m)*B) ≤ Real.log ((3:ℝ)^(3*m)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast second m)
  rw [Real.log_pow] at c1
  rw [Real.log_mul (by positivity) hb.ne', Real.log_pow, Real.log_pow] at c2
  push_cast at c1 c2
  have low : 0 < (((Nat.lcmUpto (6*m)):ℕ):ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  have h : ((Nat.lcmUpto (6*m)):ℝ) ≤ m.lcmUpto * ((A:ℝ)*B) := by
    have pos : 0 < m.lcmUpto * (A*B) := by exact_mod_cast (show 0 < (m.lcmUpto:ℝ)*(A*B) by positivity)
    exact_mod_cast Nat.le_of_dvd pos (multiple m hm)
  rw [psi_eq_log_lcmUpto,psi_eq_log_lcmUpto]
  refine (Real.log_le_log low h).trans ?_
  rw [Real.log_mul h0.ne' (by positivity),Real.log_mul ha.ne' hb.ne']
  linarith [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right Real.log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

private def lcms : ℕ → ℕ
  | 0 => 1
  | i+1 => Nat.lcm (lcms i) (i+1)

private theorem div_lcms (n : ℕ) (i : ℕ) (hi : 1 ≤ i) (h : i ≤ n) : i ∣ lcms n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lcms]
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · rw [eq]
      exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem lcms_pos (n : ℕ) : 0 < lcms n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [lcms]
    exact Nat.lcm_pos ih (by omega)

private def checkLC : ℕ → Bool
  | 0 => true
  | i+1 => checkLC i && decide (lcms (i+1)^9 ≤ 2^(14*(i+1)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem small_check : checkLC 400 = true := by decide +kernel

private theorem check_spec (b : ℕ) (hb : checkLC b = true) (n : ℕ) (hn : n ≤ b) :
    lcms n ^ 9 ≤ 2 ^ (14*n) := by
  induction b with
  | zero =>
    have : n = 0 := by omega
    subst n
    decide
  | succ b ih =>
    rw [checkLC,Bool.and_eq_true,decide_eq_true_eq] at hb
    rcases Nat.eq_or_lt_of_le hn with eq|lt
    · exact eq.symm ▸ hb.2
    exact ih hb.1 (by omega)

private theorem base (n : ℕ) (hn : n ≤ 400) : ψ n ≤ (27:ℝ)/25*n := by
  have div : n.lcmUpto ∣ lcms n := by
    apply Finset.lcm_dvd
    intro i hi
    exact div_lcms n i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have h : n.lcmUpto ^ 9 ≤ 2 ^ (14*n) :=
    (Nat.pow_le_pow_left (Nat.le_of_dvd (lcms_pos n) div) _).trans (check_spec _ small_check n hn)
  have g : 0 < (n.lcmUpto:ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have l : Real.log ((n.lcmUpto:ℝ)^9) ≤ Real.log ((2:ℝ)^(14*n)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  rw [psi_eq_log_lcmUpto]
  linarith [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n)]

private theorem general (n : ℕ) : ψ n ≤ (31:ℝ)/25*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 400
    · linarith [base n h, Nat.cast_nonneg (α:=ℝ) n]
    let m := (n+5)/6
    have le : n ≤ 6*m := by unfold m;omega
    have u : 6*m ≤ n+5 := by unfold m;omega
    have l := psi_mono (show (n:ℝ) ≤ ↑(6*m : ℕ) by exact_mod_cast le)
    have f : (6:ℝ)*m ≤ n+5 := by exact_mod_cast u
    have r : (400:ℝ) < n := by exact_mod_cast (show 400 < n by omega)
    linarith [step m (by omega), ih m (by omega)]

end Sixfold

open Sixfold

theorem OMA.solution : OMA.R_mo_381453_R1.H1 := by
  intro x
  have eq : Icc 0 x = insert 0 (Icc 1 x) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  have idn : (∑ i ∈ Icc 1 x, vonMangoldt i) = ψ x := by
    rw [psi_eq_sum_Icc,Nat.floor_natCast,eq,sum_insert (by simp)]
    simp
  rw [idn]
  split
  · exact base x (by assumption)
  · exact general x

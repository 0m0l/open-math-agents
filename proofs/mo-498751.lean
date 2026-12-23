import OMAStatements.S_mo_498751
import Mathlib

/-! For b ≥ 7 the numerator below and the numerator above 827b/991
are both admissible. Small denominators contribute the boundary correction.
On a fixed residue class modulo 991 all comparisons of neighboring errors
become affine inequalities in the quotient. -/

open OMA.S_mo_498751

private def residueGap (b : ℕ) : ℕ :=
  min (827*b%991) (991-827*b%991)

private def corrected (b : ℕ) : ℕ := max (residueGap b) (991-164*b)

private theorem gap_formula {b : ℕ} (hb : 2 ≤ b) : gap b = corrected b := by
  by_cases small : b ≤ 6
  · interval_cases b <;> decide
  have qpos : 1 ≤ 827*b/991 := by omega
  have qlt : 827*b/991+1 < b := by omega
  have hrem := Nat.mod_lt (827*b) (by decide : 0 < 991)
  have hdiv := Nat.mod_add_div (827*b) 991
  rw [gap, dif_pos (by omega), corrected, Nat.sub_eq_zero_of_le (by omega : 991 ≤ 164*b), max_eq_left (Nat.zero_le _)]
  apply Nat.le_antisymm
  · by_cases h : 827*b%991 ≤ 495
    · apply Finset.inf'_le_of_le (b := 827*b/991)
      · exact Finset.mem_Ico.mpr ⟨qpos,by omega⟩
      · unfold residueGap
        omega
    · apply Finset.inf'_le_of_le (b := 827*b/991+1)
      · exact Finset.mem_Ico.mpr ⟨by omega,qlt⟩
      · unfold residueGap
        omega
  · apply Finset.le_inf'
    intro a _
    unfold residueGap
    by_cases h : a ≤ 827*b/991 <;> omega

private theorem continuous_branch (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    fun_prop
  · exact continuousOn_id
  · intro x hx
    exact ne_of_gt hx

private theorem branch_formula {b : ℕ} (hb : 2 ≤ b) :
    err b = branch ⟨b%6,Nat.mod_lt _ (by decide)⟩ b := by
  have hbR : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have decomp : ((b%6:ℕ):ℝ)+6*((b/6:ℕ):ℝ) = (b:ℝ) := by
    exact_mod_cast Nat.mod_add_div b 6
  have phase : 5*((b%6:ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991) =
      ((827*b:ℕ):ℝ)/((991:ℕ):ℝ) - ((5*(b/6):ℕ):ℝ) := by
    push_cast
    linarith
  have circle : ‖((5*((b%6:ℕ):ℝ)/6 + 7*(b:ℝ)/(6*991):ℝ):UnitAddCircle)‖ =
      (residueGap b:ℝ)/991 := by
    rw [phase, UnitAddCircle.norm_eq, round_sub_natCast]
    rw [Int.cast_sub, Int.cast_natCast, sub_sub_sub_cancel_right]
    simpa [residueGap] using (abs_sub_round_div_natCast_eq (α:=ℝ) (m:=827*b) (n:=991))
  unfold err branch
  rw [gap_formula hb, circle]
  unfold corrected
  push_cast
  by_cases h : 164*b ≤ 991
  · rw [Nat.cast_sub h]
    push_cast
    rw [show (1-164*(b:ℝ)/991)=(991-164*(b:ℝ))/991 by ring, max_div_div_right (by norm_num : (0:ℝ) ≤ 991)]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left (by positivity)]
    rw [max_eq_left (by have hb' : (991:ℝ) ≤ 164*(b:ℝ) := by exact_mod_cast (show 991 ≤ 164*b by omega)
                        have hg : (0:ℝ) ≤ residueGap b := by positivity
                        linarith : 1-164*(b:ℝ)/991 ≤ (residueGap b:ℝ)/991)]
    ring

private def listed (r : ℕ) : Prop := r ∈ ([0,139,284,423,568,707,852] : List ℕ)
private instance (r : ℕ) : Decidable (listed r) := inferInstanceAs (Decidable (_ ∈ (_ : List ℕ)))

private theorem error_lt {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    err b < err d ↔ corrected b*d < corrected d*b := by
  unfold err
  rw [gap_formula hb, gap_formula hd, div_lt_div_iff₀ (by positivity) (by positivity)]
  have bc : (corrected b:ℝ)*(991*(d:ℝ)) = 991*((corrected b:ℝ)*d) := by ring
  have dc : (corrected d:ℝ)*(991*(b:ℝ)) = 991*((corrected d:ℝ)*b) := by ring
  rw [bc,dc,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<991)]
  exact_mod_cast Iff.rfl

private theorem raw_min {b : ℕ} (hb : 8 ≤ b) :
    localMinimum b ↔ corrected b*(b-6) < corrected (b-6)*b ∧
      corrected b*(b+6) < corrected (b+6)*b := by
  unfold localMinimum
  rw [error_lt (by omega) (by omega),error_lt (by omega) (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem initial_check : ∀ b : Fin 991, 8 ≤ b.val →
    (corrected b*(b.val-6) < corrected (b.val-6)*b.val ∧
     corrected b*(b.val+6) < corrected (b.val+6)*b.val ↔ listed b.val) := by decide +kernel

/- Each of the two cross-products increases linearly when b is increased
by 991. The certificate records its sign at the first denominator ≥ 991
and the direction of its slope. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tail_check : ∀ i : Fin 991,
    let r := i.val
    let g := residueGap r
    let l := residueGap (r+985)
    let h := residueGap (r+6)
    if listed r then
      (g*(r+985) < l*(r+991) ∧ g ≤ l) ∧
      (g*(r+997) < h*(r+991) ∧ g ≤ h)
    else
      (l*(r+991) ≤ g*(r+985) ∧ l ≤ g) ∨
      (h*(r+991) ≤ g*(r+997) ∧ h ≤ g) := by decide +kernel

private theorem period {a b : ℕ} (h : a%991 = b%991) : residueGap a = residueGap b := by
  unfold residueGap
  rw [Nat.mul_mod 827 a, Nat.mul_mod 827 b, h]

private theorem uncorrected {b : ℕ} (h : 7 ≤ b) : corrected b = residueGap b := by
  simp [corrected,Nat.sub_eq_zero_of_le (by omega : 991 ≤ 164*b)]

private theorem persist_lt {a b u v : ℕ} (h : a*u < b*v ∧ a ≤ b) (t : ℕ) :
    a*(u+t)<b*(v+t) := by
  simpa [Nat.mul_add] using Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right t h.2)

private theorem persist_le {a b u v : ℕ} (h : a*u ≤ b*v ∧ a ≤ b) (t : ℕ) :
    a*(u+t)≤b*(v+t) := by
  simpa [Nat.mul_add] using Nat.add_le_add h.1 (Nat.mul_le_mul_right t h.2)

private theorem minima_formula {b : ℕ} (hb : 8 ≤ b) : localMinimum b ↔ listed (b%991) := by
  rw [raw_min hb]
  by_cases small : b < 991
  · simpa only [Nat.mod_eq_of_lt small] using initial_check ⟨b,small⟩ hb
  let r := b%991
  let t := b-(r+991)
  have a : b = r+991+t := by dsimp [t,r]; omega
  have lo : b-6 = r+985+t := by omega
  have hi : b+6 = r+997+t := by omega
  have gl : residueGap (b-6) = residueGap (r+985) := by
    apply period
    dsimp [r]
    omega
  have gh : residueGap (b+6) = residueGap (r+6) := by
    apply period
    dsimp [r]
    omega
  have gm : residueGap b = residueGap r := period (by simp [r])
  rw [uncorrected (by omega : 7 ≤ b),uncorrected (by omega : 7 ≤ b-6),
    uncorrected (by omega : 7 ≤ b+6),gl,gh,gm,lo,hi]
  change (_ ∧ _) ↔ listed r
  conv_lhs => rw [a]
  have table := tail_check ⟨r,Nat.mod_lt b (by decide)⟩
  dsimp only at table
  by_cases h : listed r
  · rw [if_pos h] at table
    exact iff_of_true ⟨persist_lt table.1 t,persist_lt table.2 t⟩ h
  · rw [if_neg h] at table
    apply iff_of_false _ h
    rintro ⟨left,right⟩
    rcases table with l|u
    · exact (not_lt_of_ge (persist_le l t)) left
    · exact (not_lt_of_ge (persist_le u t)) right

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  exact ⟨continuous_branch, fun _ hb ↦ branch_formula hb, fun _ hb ↦ minima_formula hb⟩

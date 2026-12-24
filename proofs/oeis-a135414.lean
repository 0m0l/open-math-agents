import OMAStatements.S_oeis_a135414

/-! The floor formula in the OEIS entry A135414 is checked against the defining recurrence.
The five intervals below are the intervals of constancy of the relevant floor expressions. -/

open OMA.S_oeis_a135414

private lemma alpha_bounds : (618/1000 : ℝ) < phi ∧ phi < 619/1000 := by
  have lo : (2236/1000 : ℝ) < Real.sqrt 5 := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  have hi : Real.sqrt 5 < (2238/1000 : ℝ) := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  unfold phi
  constructor <;> linarith

private lemma alpha_sq : phi ^ 2 = 1 - phi := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold phi
  nlinarith

private lemma alpha_irr : Irrational phi := by
  convert Real.goldenConj_irrational.neg using 1
  unfold phi Real.goldenConj
  ring

private noncomputable def correction (t : ℝ) : ℤ :=
  2 + ⌊t⌋ + ⌊t+phi⌋ - ⌊t+3*phi⌋

private noncomputable def f (n : ℤ) : ℤ :=
  2 + ⌊(n:ℝ)*phi⌋ + ⌊((n:ℝ)+1)*phi⌋ - ⌊((n:ℝ)+3)*phi⌋

private lemma shifted (n k : ℤ) (t : ℝ) (h : (n:ℝ)*phi = (k:ℝ)+t) :
    f n = k + correction t := by
  have h1 : ((n:ℝ)+1)*phi = (k:ℝ)+(t+phi) := by linarith only [h]
  have h3 : ((n:ℝ)+3)*phi = (k:ℝ)+(t+3*phi) := by linarith only [h]
  simp only [f, correction, h, h1, h3, Int.floor_intCast_add]
  omega

private lemma correction_at (t : ℝ) (a b c : ℤ)
    (h0 : (a:ℝ) ≤ t) (h1 : t < (a:ℝ)+1)
    (h2 : (b:ℝ) ≤ t+phi) (h3 : t+phi < (b:ℝ)+1)
    (h4 : (c:ℝ) ≤ t+3*phi) (h5 : t+3*phi < (c:ℝ)+1) :
    correction t = 2+a+b-c := by
  rw [correction, Int.floor_eq_iff.mpr ⟨h0,h1⟩, Int.floor_eq_iff.mpr ⟨h2,h3⟩,
    Int.floor_eq_iff.mpr ⟨h4,h5⟩]

private lemma range_1 (t : ℝ) (l : 0 < t) (r : t < 2-3*phi) :
    correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
  obtain ⟨a, b⟩ := alpha_bounds
  have hp : 0 < 1+phi := by linarith
  have ml := mul_lt_mul_of_pos_left l hp
  have mr := mul_lt_mul_of_pos_left r hp
  have e : correction t = 1 := by
    apply correction_at _ 0 0 1 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have u : correction (t+2*phi) = 1 := by
    apply correction_at _ 1 1 3 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have v : correction ((1:ℝ)*phi-(1+phi)*t) = 1 := by
    apply correction_at _ 0 1 2 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  norm_num only [e, u, Int.cast_one, Int.cast_zero, v] <;> norm_num


private lemma range_2 (t : ℝ) (l : 2-3*phi < t) (r : t < 1-phi) :
    correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
  obtain ⟨a, b⟩ := alpha_bounds
  have hp : 0 < 1+phi := by linarith
  have ml := mul_lt_mul_of_pos_left l hp
  have mr := mul_lt_mul_of_pos_left r hp
  have e : correction t = 0 := by
    apply correction_at _ 0 0 2 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have u : correction (t+2*phi) = 2 := by
    apply correction_at _ 1 2 3 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have v : correction ((0:ℝ)*phi-(1+phi)*t) = 0 := by
    apply correction_at _ (-1) 0 1 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  norm_num only [e, u, Int.cast_one, Int.cast_zero, v] <;> norm_num


private lemma range_3 (t : ℝ) (l : 1-phi < t) (r : t < 2-2*phi) :
    correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
  obtain ⟨a, b⟩ := alpha_bounds
  have hp : 0 < 1+phi := by linarith
  have ml := mul_lt_mul_of_pos_left l hp
  have mr := mul_lt_mul_of_pos_left r hp
  have e : correction t = 1 := by
    apply correction_at _ 0 1 2 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have u : correction (t+2*phi) = 2 := by
    apply correction_at _ 1 2 3 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have v : correction ((1:ℝ)*phi-(1+phi)*t) = 0 := by
    apply correction_at _ (-1) 0 1 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  norm_num only [e, u, Int.cast_one, Int.cast_zero, v] <;> norm_num


private lemma range_4 (t : ℝ) (l : 2-2*phi < t) (r : t < 4-5*phi) :
    correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
  obtain ⟨a, b⟩ := alpha_bounds
  have hp : 0 < 1+phi := by linarith
  have ml := mul_lt_mul_of_pos_left l hp
  have mr := mul_lt_mul_of_pos_left r hp
  have e : correction t = 1 := by
    apply correction_at _ 0 1 2 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have u : correction (t+2*phi) = 3 := by
    apply correction_at _ 2 2 3 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have v : correction ((1:ℝ)*phi-(1+phi)*t) = -1 := by
    apply correction_at _ (-1) (-1) 1 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  norm_num only [e, u, Int.cast_one, Int.cast_zero, v] <;> norm_num


private lemma range_5 (t : ℝ) (l : 4-5*phi < t) (r : t < 1) :
    correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
  obtain ⟨a, b⟩ := alpha_bounds
  have hp : 0 < 1+phi := by linarith
  have ml := mul_lt_mul_of_pos_left l hp
  have mr := mul_lt_mul_of_pos_left r hp
  have e : correction t = 1 := by
    apply correction_at _ 0 1 2 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have u : correction (t+2*phi) = 2 := by
    apply correction_at _ 2 2 4 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  have v : correction ((1:ℝ)*phi-(1+phi)*t) = 0 := by
    apply correction_at _ (-1) (-1) 0 <;> norm_num <;> nlinarith only [l,r,a,b,ml,mr,alpha_sq]
  norm_num only [e, u, Int.cast_one, Int.cast_zero, v] <;> norm_num

private lemma composition (n : ℤ) (hn : 0 < n) : f (n+2) + f (f n) = n+2 := by
  let k : ℤ := ⌊(n:ℝ)*phi⌋
  let t : ℝ := (n:ℝ)*phi-k
  have decomp : (n:ℝ)*phi = (k:ℝ)+t := by dsimp [t]; ring
  have nonneg : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have upper : t < 1 := by
    have h := Int.lt_floor_add_one ((n:ℝ)*phi)
    change (n:ℝ)*phi < (k:ℝ)+1 at h
    linarith
  have avoid (i j : ℤ) (hj : 0 ≤ j) : t ≠ i-(j:ℝ)*phi := by
    intro h
    apply (alpha_irr.intCast_mul (show n+j ≠ 0 by omega)).ne_int (k+i)
    push_cast
    linarith only [decomp, h]
  have positive : 0 < t := by
    have z := avoid 0 0 (by decide)
    norm_num at z
    exact lt_of_le_of_ne nonneg (Ne.symm z)
  have hcases : correction (t+2*phi) + correction ((correction t:ℝ)*phi-(1+phi)*t) = 2 := by
    have h1 := avoid 2 3 (by decide)
    have h2 := avoid 1 1 (by decide)
    have h3 := avoid 2 2 (by decide)
    have h4 := avoid 4 5 (by decide)
    norm_num at h1 h2 h3 h4
    rcases lt_or_gt_of_ne h1 with l | l
    · exact range_1 t positive l
    rcases lt_or_gt_of_ne h2 with r | r
    · exact range_2 t l r
    rcases lt_or_gt_of_ne h3 with u | u
    · exact range_3 t r u
    rcases lt_or_gt_of_ne h4 with v | v
    · exact range_4 t u v
    exact range_5 t v upper
  have h0 := shifted n k t decomp
  have hn2 := shifted (n+2) k (t+2*phi) (by push_cast; linarith only [decomp])
  have hcomp := shifted (f n) (n-k) ((correction t:ℝ)*phi-(1+phi)*t) (by
    rw [h0]
    push_cast
    linear_combination -(1+phi)*decomp + (n:ℝ)*alpha_sq)
  omega

private lemma first_terms : f 1 = 1 ∧ f 2 = 1 := by
  obtain ⟨l,r⟩ := alpha_bounds
  have eval_one (n : ℤ) (a b c : ℤ) (h : correction ((n:ℝ)*phi) = 2+a+b-c) : f n = 2+a+b-c := by
    have eqn := shifted n 0 ((n:ℝ)*phi) (by simp)
    omega
  constructor
  · apply eval_one 1 0 1 2
    apply correction_at _ 0 1 2 <;> norm_num <;> linarith
  · apply eval_one 2 1 1 3
    apply correction_at _ 1 1 3 <;> norm_num <;> linarith

private lemma ale (n : ℕ) : a n ≤ n := (aAux n).property

private lemma abase (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2) : a n = 1 := by
  unfold a
  rw [aAux, Nat.strongRec_eq]
  simp [show n ≠ 0 by omega, h2]

private lemma arule (n : ℕ) (hn : 3 ≤ n) : a n = n - a (a (n-2)) := by
  change (aAux n).val = _
  conv_lhs => rw [aAux, Nat.strongRec_eq]
  simp only [dif_neg (show n ≠ 0 by omega),dif_neg (show ¬ n ≤ 2 by omega)]
  rfl

private lemma apos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases h : n ≤ 2
  · simp [abase n hn h]
  · rw [arule n (by omega)]
    have := ale (a (n-2))
    have := ale (n-2)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a135414.main := by
  intro n
  change 1 ≤ n → (a n : ℤ) = f n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n ≤ 2
    · rw [abase n hn small]
      interval_cases n <;> norm_num [first_terms.1, first_terms.2]
    have hm : 0 < n-2 := by omega
    have b := ale (n-2)
    have c := ale (a (n-2))
    have sub := ih (n-2) (by omega) hm
    have nest := ih (a (n-2)) (by omega) (apos _ hm)
    have z := composition (n-2 : ℕ) (by exact_mod_cast hm)
    have index : ((n-2 : ℕ):ℤ)+2 = n := by omega
    rw [index, ← sub, ← nest] at z
    rw [arule n (by omega), Nat.cast_sub (by omega)]
    omega

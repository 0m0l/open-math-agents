import OMAReductions.R_oeis_a382055_R1_H3_R1

-- Credit: @mrcoven94

namespace A382055Digits

/-- Interleave a descending and an ascending arithmetic progression, both of step eight. -/
private def pairs : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | r + 1, a, c => (8*r+a) :: c :: pairs r a (c+8)

/-- The four consecutive blocks of the product, starting at the units digit. -/
private def digits (r : ℕ) : List ℕ :=
  (2 :: pairs r 8 9) ++ ((pairs r 11 6 ++ [3]) ++
    ((pairs r 12 5 ++ [4]) ++ (1 :: pairs r 7 10)))

private theorem pairLength (r a c : ℕ) : (pairs r a c).length = 2*r := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih => simp [pairs, ih]; omega

private theorem pairCount (r a c d : ℕ) :
    (pairs r a c).count d = (List.range' a r 8).count d + (List.range' c r 8).count d := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih =>
    rw [List.range'_concat (s := a), List.range'_succ (s := c)]
    simp only [pairs, List.count_cons, List.count_append, List.count_nil, zero_add, ih]
    rw [Nat.add_comm (8*r) a]
    omega

private theorem digitPerm (r : ℕ) : (digits r).Perm (List.range' 1 (8*r+4)) := by
  rw [List.perm_iff_count]
  intro d
  induction r with
  | zero =>
    simp [digits, pairs, List.range', List.count_cons]; omega
  | succ r ih =>
    have len : 8*(r+1)+4 = (8*r+4)+8 := by omega
    rw [len, ← List.range'_append (s := 1) (m := 8*r+4) (n := 8) (step := 1)]
    simp only [digits, List.count_append, List.count_cons, List.count_nil, zero_add,
      pairCount] at ih ⊢
    simp only [List.range'_concat (n := r), List.count_append, List.count_cons,
      List.count_nil, zero_add]
    have last8 : List.range' (1+1*(8*r+4)) 8 =
        [5+8*r,6+8*r,7+8*r,8+8*r,9+8*r,10+8*r,11+8*r,12+8*r] := by
      simp only [List.range'_succ, List.range'_zero, List.cons.injEq, and_true]
      omega
    rw [last8]
    simp only [List.count_cons, List.count_nil, zero_add]
    omega

/-- Evaluate an interleaved block after clearing the geometric-sum denominator. -/
private theorem pairValue (r b a c : ℕ) :
    let B : ℤ := b
    let T := B^2
    let z := B^(2*r)
    (T-1)^2*((Nat.ofDigits b (pairs r a c) : ℕ) : ℤ) =
      (8*((r:ℤ)-1)+a+B*c)*(T-1)*(z-1)
        + 8*(B-1)*(((r:ℤ)-1)*T*z-r*z+T) := by
  dsimp only
  induction r generalizing c with
  | zero => simp [pairs]
  | succ r ih =>
    simp only [pairs, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_succ, show 2*(r+1) = 2*r+2 by omega, pow_add]
    have h := ih (c+8)
    simp only [Nat.cast_add, Nat.cast_ofNat] at h
    linear_combination (b:ℤ)^2 * h

private theorem listValue (r b : ℕ) : let z := b^(2*r); let q := b^(2*r+1)
    Nat.ofDigits b (digits r) =
      (2 + b * Nat.ofDigits b (pairs r 8 9)) +
      q * (Nat.ofDigits b (pairs r 11 6) + z*3 +
      q * (Nat.ofDigits b (pairs r 12 5) + z*4 +
      q * (1 + b * Nat.ofDigits b (pairs r 7 10)))) := by
  simp only [digits, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero,
    List.length_append, List.length_cons, List.length_nil, pairLength]

private theorem witnessEquation (b q : ℕ) (hb : 6 ≤ b) (hq : b ≤ q)
    (div : b+1 ∣ q+1) :
    let m : ℕ := (b-1)*(q^2-1)/(b+1)-q
    ((b:ℤ)+1)*m = ((b:ℤ)-1)*((q:ℤ)^2-1)-((b:ℤ)+1)*q := by
  have hb1 : 1 ≤ b := by omega
  have hq1 : 1 ≤ q := by omega
  have hs : 1 ≤ q^2 := Nat.one_le_pow _ _ (by omega)
  have fac : q^2-1 = (q+1)*(q-1) := by
    have := Nat.sub_add_cancel hq1
    have := Nat.sub_add_cancel hs
    nlinarith
  have dv : b+1 ∣ (b-1)*(q^2-1) := by
    rw [fac]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div _) _
  let y := (b-1)*(q^2-1)/(b+1)
  have ey : (b+1)*y = (b-1)*(q^2-1) := Nat.mul_div_cancel' dv
  have lower : q ≤ (b-1)*(q-1) := by
    calc q ≤ 2*(q-1) := by omega
         _ ≤ (b-1)*(q-1) := Nat.mul_le_mul_right _ (by omega)
  have le : q ≤ y := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr
    calc q*(b+1) ≤ ((b-1)*(q-1))*(q+1) := Nat.mul_le_mul lower (by omega)
         _ = (b-1)*(q^2-1) := by rw [fac]; ring
  have zey := congrArg (fun t : ℕ => (t : ℤ)) ey
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hb1, Nat.cast_sub hs,
    Nat.cast_pow, Nat.cast_one] at zey
  change ((b:ℤ)+1)*((y-q:ℕ):ℤ) = _
  rw [Nat.cast_sub le, mul_sub, zey]

private def pairFormula (r b z a c : ℤ) : ℤ :=
  (8*(r-1)+a+b*c)*(b^2-1)*(z-1) +
    8*(b-1)*((r-1)*b^2*z-r*z+b^2)

private theorem combine (r b z x₀ x₁ x₂ x₃ m : ℤ) (hb : b = 8*r+6)
    (hm : (b+1)*m = (b-1)*((b*z)^2-1)-(b+1)*(b*z))
    (h₀ : (b^2-1)^2*x₀ = pairFormula r b z 8 9)
    (h₁ : (b^2-1)^2*x₁ = pairFormula r b z 11 6)
    (h₂ : (b^2-1)^2*x₂ = pairFormula r b z 12 5)
    (h₃ : (b^2-1)^2*x₃ = pairFormula r b z 7 10) :
    (b^2-1)^2*(2+b*x₀ + (b*z)*(x₁+z*3 + (b*z)*(x₂+z*4 + (b*z)*(1+b*x₃)))) =
    (b^2-1)^2*(m*(m+1)) := by
  have prod : (b^2-1)^2*(m*(m+1)) = (b-1)^2*((b+1)*m)*((b+1)*m+(b+1)) := by ring
  rw [prod, hm]
  subst b
  unfold pairFormula at *
  linear_combination (8*r+6)*h₀ + ((8*r+6)*z)*h₁ + ((8*r+6)*z)^2*h₂ +
    (8*r+6)*((8*r+6)*z)^3*h₃

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/reductions/oeis-a382055.R1.H1.R1.lean#L25-L37 (via LTS Wiki)
private theorem good_of_value {n m : ℕ} {digits : List ℕ}
    (hn : 4 ≤ n) (hperm : digits.Perm (List.range' 1 (n - 2)))
    (hvalue : Nat.ofDigits n digits = m * (m + 1)) :
    OMA.S_oeis_a382055.Good n m := by
  have bounds (d : ℕ) (hd : d ∈ digits) : 0 < d ∧ d < n := by
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hperm.mem_iff.mp hd)
    omega
  have hdigits := Nat.digits_ofDigits n (by omega) digits
    (fun d hd => (bounds d hd).2)
    (fun h => (bounds _ (List.getLast_mem h)).1.ne')
  unfold OMA.S_oeis_a382055.Good
  rw [← hvalue, hdigits]
  exact hperm

private theorem patternedBase (r : ℕ) :
    let b := 8*r+6
    let q := b^(2*r+1)
    OMA.S_oeis_a382055.Good b ((b-1)*(q^2-1)/(b+1)-q) := by
  let b := 8*r+6
  let z := b^(2*r)
  let q := b^(2*r+1)
  let m := (b-1)*(q^2-1)/(b+1)-q
  change OMA.S_oeis_a382055.Good b m
  have hb : 6 ≤ b := by dsimp [b]; omega
  have hq : b ≤ q := Nat.le_self_pow (by omega : 2*r+1 ≠ 0) b
  have hz : q = b*z := by dsimp [q,z]; rw [pow_succ, Nat.mul_comm]
  have hd : b+1 ∣ q+1 := by
    have odd : Odd (2*r+1) := ⟨r,rfl⟩
    simpa only [one_pow, q] using odd.nat_add_dvd_pow_add_pow b 1
  have hM := witnessEquation b q hb hq hd
  change ((b:ℤ)+1)*(m:ℤ) = ((b:ℤ)-1)*((q:ℤ)^2-1)-((b:ℤ)+1)*q at hM
  rw [hz, Nat.cast_mul] at hM
  have hbZ : (b:ℤ) = 8*(r:ℤ)+6 := by dsimp [b]
  have eval (a c : ℕ) :
      ((b:ℤ)^2-1)^2*((Nat.ofDigits b (pairs r a c) : ℕ):ℤ) =
        pairFormula r b z a c := by
    unfold pairFormula
    simpa only [z, Nat.cast_pow] using pairValue r b a c
  have eq := combine (r:ℤ) b z _ _ _ _ m hbZ hM (eval 8 9) (eval 11 6) (eval 12 5) (eval 7 10)
  have positive : 0 < ((b:ℤ)^2-1)^2 := by
    have : (6:ℤ) ≤ b := by exact_mod_cast hb
    exact sq_pos_of_pos (by nlinarith [sq_nonneg ((b:ℤ)-6)])
  have value := mul_left_cancel₀ positive.ne' eq
  apply good_of_value (digits := digits r) (by omega)
  · simpa only [show b-2 = 8*r+4 by dsimp [b]; omega] using digitPerm r
  · rw [listValue]
    change 2 + b * _ + q * (_ + z*3 + q * (_ + z*4 + q * (1 + b * _))) = m*(m+1)
    rw [hz]
    exact_mod_cast value

end A382055Digits

theorem OMA.solution : OMA.R_oeis_a382055_R1_H3_R1.H1 := A382055Digits.patternedBase

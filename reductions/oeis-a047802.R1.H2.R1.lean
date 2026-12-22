import OMAReductions.R_oeis_a047802_R1

/-! Separate the finite cases from the two explicit analytic inputs.
The cutoffs follow Dusart 1002.0442, Proposition 6.8 and Theorem 6.12,
with the algebraic margins chosen independently. The 2 percent prime interval
needs a small prime ladder below the published threshold. -/

namespace OMA.R_oeis_a047802_R1_H2_R1

private theorem widened {m n : ℕ} (h : 50*n ≤ 51*m) :
    (n:ℚ) ≤ (51/50:ℚ)*(m:ℚ) := by
  have h' : (50:ℚ)*(n:ℚ) ≤ 51*(m:ℚ) := by exact_mod_cast h
  linarith

set_option maxHeartbeats 1500000 in
private theorem tail {y : ℕ} (hy : 3000 ≤ y)
    (products : ∀ y : ℕ, 3000 ≤ y →
  let x0 := 85 * (y*y) / 100
  let x1 := (116 * (y*y) + 99) / 100
  (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ))))
    (gaps : ∀ x : ℕ, 3570 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x) :
    let T : ℚ := 1 + 1 / ((y : ℚ) + (y : ℚ) ^ 2 + (y : ℚ) ^ 3)
    let U : ℕ → ℚ := fun q => 1 + 1 / ((q : ℚ) + (q : ℚ) ^ 2)
    ∃ x0 x1 Q Q1 R : ℕ, Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
      y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
      (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
      2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ))) ∧
      x1 < R ∧ T * U Q < 1 + 1 / (R : ℚ) ∧ R < y * Q ∧
      T * (1 + 1 / ((x0 + 1 : ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1) := by
  let a := 119*y/100
  let x0 := 85 * (y*y) / 100
  let x1 := (116 * (y*y) + 99) / 100
  let Y : ℚ := y
  let S := Y^2
  have hY : (3000:ℚ) ≤ Y := by dsimp [Y]; exact_mod_cast hy
  have y0 : 0 < Y := by linarith
  have s0 : 0 < S := by dsimp [S]; positivity
  have sy : 3000*Y ≤ S := by
    dsimp [S]
    nlinarith only [mul_nonneg y0.le (sub_nonneg.mpr hY)]
  have bigS : 9000000 ≤ S := by linarith only [sy,hY]
  have ha : 3570 ≤ a := by dsimp [a]; omega
  obtain ⟨Q,hQ,hQa,hQb⟩ := gaps a ha
  obtain ⟨Q1,hQ1,hQQ,hQ1b⟩ := gaps Q (by omega)
  have hx1N : 116*(y*y) ≤ 100*x1 ∧ 100*x1 ≤ 116*(y*y)+99 := by
    dsimp [x1]
    omega
  have hx1lo : (116/100:ℚ)*S ≤ (x1:ℚ) := by
    have e : (116:ℚ)*Y*Y ≤ 100*(x1:ℚ) := by
      simpa only [mul_assoc] using (show (116:ℚ)*((y:ℚ)*(y:ℚ)) ≤ 100*(x1:ℚ) by exact_mod_cast hx1N.1)
    simpa [S,pow_two] using (show (116/100:ℚ)*(Y*Y) ≤ (x1:ℚ) by linarith only [e])
  have hx1hi : (x1:ℚ) ≤ (116/100:ℚ)*S+1 := by
    have e : (100:ℚ)*(x1:ℚ) ≤ 116*(Y*Y)+99 := by dsimp [Y]; exact_mod_cast hx1N.2
    simpa [S,pow_two] using (show (x1:ℚ) ≤ (116/100:ℚ)*(Y*Y)+1 by linarith only [e])
  have x1Min : 3570 ≤ x1 := by
    exact_mod_cast (show (3570:ℚ) ≤ (x1:ℚ) by linarith only [hx1lo,bigS])
  obtain ⟨R,hR,hRx,hRb⟩ := gaps x1 x1Min
  let q : ℚ := Q
  let q1 : ℚ := Q1
  let r : ℚ := R
  let z : ℚ := (x0 + 1 : ℕ)
  have qA : (119/100:ℚ)*Y < q := by
    have e : 119*y < 100*Q := by dsimp [a] at hQa; omega
    have e' : (119:ℚ)*Y < 100*q := by dsimp [Y,q]; exact_mod_cast e
    linarith only [e']
  have aB : (a:ℚ) ≤ (119/100:ℚ)*Y := by
    have e : 100*a ≤ 119*y := by dsimp [a]; omega
    have e' : (100:ℚ)*(a:ℚ) ≤ 119*Y := by dsimp [Y]; exact_mod_cast e
    linarith only [e']
  have q1B : q1 ≤ (1239/1000:ℚ)*Y := by
    linarith only [widened hQ1b,widened hQb,aB,hY]
  have rB : r < (119/100:ℚ)*S := by
    linarith only [widened hRb,hx1hi,bigS]
  have zA : (85/100:ℚ)*S < z := by
    have e : 85*(y*y) < 100*(x0+1) := by dsimp [x0]; omega
    have e' : (85:ℚ)*(Y*Y) < 100*z := by dsimp [Y,z]; exact_mod_cast e
    simpa [S,pow_two] using (show (85/100:ℚ)*(Y*Y) < z by linarith only [e'])
  have qQ : q ≤ q1 := by dsimp [q,q1]; exact_mod_cast hQQ.le
  have qpos : 0 < q := by linarith only [qA,hY]
  have q1pos : 0 < q1 := qpos.trans_le qQ
  have rpos : 0 < r := by
    dsimp [r]
    exact_mod_cast (show 0 < R by omega)
  have zpos : 0 < z := by linarith only [zA,s0]
  have qS : (14161/10000:ℚ)*S ≤ q^2 := by
    have e := mul_self_le_mul_self (by positivity : 0 ≤ (119/100:ℚ)*Y) qA.le
    dsimp [S]
    nlinarith only [e]
  have q1S : q1^2 ≤ (1535121/1000000:ℚ)*S := by
    have e := mul_self_le_mul_self q1pos.le q1B
    dsimp [S]
    nlinarith only [e]
  have q1Small : q1+q1^2 < (154/100:ℚ)*S := by
    linarith only [q1B,q1S,sy,s0]
  have mixed : q*q1 < (154/100:ℚ)*S := by
    have e := mul_le_mul_of_nonneg_right qQ q1pos.le
    linarith only [show q*q1 ≤ q1^2 by simpa [pow_two] using e,q1Small,q1pos]
  have rLt : r < Y*q := by
    have e := mul_lt_mul_of_pos_left qA y0
    have e' : (119/100:ℚ)*S < Y*q := by simpa [S,pow_two,mul_left_comm,mul_comm,mul_assoc] using e
    exact rB.trans e'
  have qz : q1 < z := by linarith only [q1B,zA,sy,hY]
  have mixedLt : q*q1 < Y*z := by
    have e := mul_lt_mul_of_pos_left zA y0
    have f := mul_le_mul_of_nonneg_right hY s0.le
    nlinarith only [mixed,e,f,s0]
  have hyQ : y < Q := by
    have H : Y < q := by linarith only [qA,hY]
    dsimp [Y,q] at H
    exact_mod_cast H
  have hzQ : Q1 < x0+1 := by dsimp [q1,z] at qz; exact_mod_cast qz
  have hRQ : R < y*Q := by dsimp [r,Y,q] at rLt; exact_mod_cast rLt
  have hQQz : Q*Q1 < y*(x0+1) := by dsimp [q,q1,Y,z] at mixedLt; exact_mod_cast mixedLt
  obtain ⟨leftProd,rightProd⟩ := products y hy
  refine ⟨x0,x1,Q,Q1,R,hQ,hQ1,hR,hyQ,hQQ,hzQ,leftProd,rightProd,hRx,?_,hRQ,?_,hQQz⟩
  · change (1+1/(Y+Y^2+Y^3))*(1+1/(q+q^2)) < 1+1/r
    have htden : (3000:ℚ)*S ≤ Y+Y^2+Y^3 := by
      have e := mul_le_mul_of_nonneg_right hY s0.le
      dsimp [S] at e
      nlinarith only [e,y0,sq_nonneg Y]
    have ht := one_div_le_one_div_of_le (by positivity : 0 < (3000:ℚ)*S) htden
    have uqden : (100/71:ℚ)*S ≤ q+q^2 := by linarith only [qS,qpos,s0]
    have hu := one_div_le_one_div_of_le (by positivity : 0 < (100/71:ℚ)*S) uqden
    have A : (1+1/(Y+Y^2+Y^3))*(1+1/(q+q^2)) ≤
        (1+1/(3000*S))*(1+1/((100/71:ℚ)*S)) :=
      mul_le_mul (add_le_add le_rfl ht) (add_le_add le_rfl hu) (by positivity) (by positivity)
    have B : (1+1/(3000*S))*(1+1/((100/71:ℚ)*S)) < 1+1/((119/100:ℚ)*S) := by
      field_simp [s0.ne']
      nlinarith only [bigS,s0,mul_nonneg (sub_nonneg.mpr bigS) s0.le]
    exact A.trans_lt (B.trans_le (add_le_add le_rfl (one_div_le_one_div_of_le rpos rB.le)))
  · change (1+1/(Y+Y^2+Y^3))*(1+1/z) < (1+1/(q+q^2))*(1+1/(q1+q1^2))
    have htden : (3000:ℚ)*S ≤ Y+Y^2+Y^3 := by
      have e := mul_le_mul_of_nonneg_right hY s0.le
      dsimp [S] at e
      nlinarith only [e,y0,sq_nonneg Y]
    have ht := one_div_le_one_div_of_le (by positivity : 0 < (3000:ℚ)*S) htden
    have U := one_div_le_one_div_of_le (by positivity : 0 < (85/100:ℚ)*S) zA.le
    have A : (1+1/(Y+Y^2+Y^3))*(1+1/z) ≤
        (1+1/(3000*S))*(1+1/((85/100:ℚ)*S)) :=
      mul_le_mul (add_le_add le_rfl ht) (add_le_add le_rfl U) (by positivity) (by positivity)
    have B : (1+1/(3000*S))*(1+1/((85/100:ℚ)*S)) < (1+1/((154/100:ℚ)*S))^2 := by
      field_simp [s0.ne']
      nlinarith only [bigS,s0,mul_nonneg (sub_nonneg.mpr bigS) s0.le]
    have qSmall : q+q^2 ≤ (154/100:ℚ)*S := by
      have e := mul_self_le_mul_self qpos.le qQ
      nlinarith only [qQ,e,q1Small]
    have L := one_div_le_one_div_of_le (by positivity : 0 < q+q^2) qSmall
    have L1 := one_div_le_one_div_of_le (by positivity : 0 < q1+q1^2) q1Small.le
    have C : (1+1/((154/100:ℚ)*S))^2 ≤ (1+1/(q+q^2))*(1+1/(q1+q1^2)) := by
      rw [pow_two]
      exact mul_le_mul (add_le_add le_rfl L) (add_le_add le_rfl L1) (by positivity) (by positivity)
    exact A.trans_lt (B.trans_le C)

/-- The finite bridge below the explicit analytic cutoff. -/
def H1 : Prop := ∀ y : ℕ, y.Prime → 29 ≤ y → y < 3000 →
  let T : ℚ := 1 + 1 / ((y : ℚ) + (y : ℚ) ^ 2 + (y : ℚ) ^ 3)
  let U : ℕ → ℚ := fun q => 1 + 1 / ((q : ℚ) + (q : ℚ) ^ 2)
  ∃ x0 x1 Q Q1 R : ℕ, Q.Prime ∧ Q1.Prime ∧ R.Prime ∧
    y < Q ∧ Q < Q1 ∧ Q1 < x0 + 1 ∧
    (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ))) ∧
    x1 < R ∧ T * U Q < 1 + 1 / (R : ℚ) ∧ R < y * Q ∧
    T * (1 + 1 / ((x0 + 1 : ℕ) : ℚ)) < U Q * U Q1 ∧ Q * Q1 < y * (x0 + 1)

/-- The two Euler-product comparisons at explicit square cutoffs. -/
def H2 : Prop := ∀ y : ℕ, 3000 ≤ y →
  let x0 := 85 * (y*y) / 100
  let x1 := (116 * (y*y) + 99) / 100
  (∏ p ∈ (Finset.Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
    2 < (∏ p ∈ (Finset.Icc y x1).filter Nat.Prime, (1 + 1 / (p : ℚ)))

/-- A two-percent prime interval, including the bridge to the published bound. -/
def H3 : Prop := ∀ x : ℕ, 3570 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 50*p ≤ 51*x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a047802_R1.H2 := by
  intro finite products gaps y hp hy
  by_cases h : y < 3000
  · exact finite y hp hy h
  · exact tail (by omega) products gaps

end OMA.R_oeis_a047802_R1_H2_R1

import OMAReductions.R_Bugeaud01_waldschmidt_R1

-- Reduction Bugeaud01.waldschmidt.R1.H1.R3 of step Bugeaud01.waldschmidt.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Bugeaud01_waldschmidt_R1_H1_R3

open Filter Finset

/-- Control the whole omitted tail by comparing each term to
the corresponding term for exp(2n). -/
lemma approx (n : ℕ) :
    let D := (4*n).factorial
    let A := ∑ i ∈ range (4*n), n^i * (D / i.factorial)
    0 ≤ Real.exp n - (A:ℝ)/D ∧ Real.exp n - (A:ℝ)/D ≤ (9/16:ℝ)^n := by
  intro D A
  have fd : 0 < (D:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have eq : (A:ℝ)/D = ∑ i ∈ range (4*n), (n:ℝ)^i / i.factorial := by
    unfold A
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have dv : i.factorial ∣ D := Nat.factorial_dvd_factorial (mem_range.mp hi).le
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_div_charZero dv]
    field_simp
  rw [eq]
  refine ⟨sub_nonneg.mpr (Real.sum_le_exp_of_nonneg (by positivity) _),?_⟩
  have series (x : ℝ) : HasSum (fun j : ℕ => x^j / j.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have a := (hasSum_nat_add_iff' (4*n)).mpr (series n)
  have b := (hasSum_nat_add_iff' (4*n)).mpr (series (2*n))
  have cmp := hasSum_le (fun j => show (2:ℝ)^(4*n)*((n:ℝ)^(j+4*n)/(j+4*n).factorial)
      ≤ (2*(n:ℝ))^(j+4*n)/(j+4*n).factorial by
        rw [← mul_div_assoc,mul_pow]
        gcongr
        · norm_num
        · omega) (a.mul_left ((2:ℝ)^(4*n))) b
  have e2 : Real.exp (2*(n:ℝ)) ≤ (9:ℝ)^n := by
    rw [mul_comm,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have sn : 0 ≤ ∑ i ∈ range (4*n), (2*(n:ℝ))^i / i.factorial :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm,show (16:ℝ)^n = 2^(4*n) by rw [pow_mul];norm_num]
  exact cmp.trans ((sub_le_self _ sn).trans e2)


/-- The two residues give the distances to the adjacent integers.
This statement includes exact integers. -/
lemma residue_dist (A D : ℕ) (h : 0 < D) :
    |(A:ℝ)/D - (round ((A:ℝ)/D) : ℝ)| =
      (↑(min (A%D) (D-A%D)) : ℝ)/D := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast h
  have rd := Nat.mod_lt A h
  let x : ℝ := (A:ℝ)/D
  let z : ℤ := ↑(A/D)
  have eq : (D:ℝ)*(z:ℝ) + ↑(A%D) = A := by
    unfold z
    rw [Int.cast_natCast,←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]
  have lo : x - z = (↑(A%D):ℝ)/D := by
    unfold x
    field_simp
    nlinarith
  have hi : ↑(z+1 : ℤ) - x = (↑(D-A%D):ℝ)/D := by
    rw [Nat.cast_sub rd.le]
    push_cast
    field_simp at lo ⊢
    linarith
  rw [Nat.cast_min, ← min_div_div_right dp.le, ← lo, ← hi]
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (round_le x z).trans (le_of_eq (abs_of_nonneg (by rw [lo]; positivity)))
    · refine (round_le x (z+1)).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by rw [hi]; positivity)]
  · rcases le_or_gt (round x) z with left|right
    · apply le_trans (min_le_left _ _)
      exact le_trans (sub_le_sub_left (Int.cast_mono left) x) (le_abs_self _)
    · have ge : (↑(z+1 : ℤ) : ℝ) ≤ (round x : ℝ) :=
        Int.cast_mono (Int.add_one_le_iff.mpr right)
      apply le_trans (min_le_right _ _)
      change _ ≤ |x - (round x : ℝ)|
      exact le_trans (by linarith : (↑(z+1 : ℤ) : ℝ) - x ≤ -(x-(round x:ℝ))) (neg_le_abs _)

lemma dist_lipschitz (x y : ℝ) :
    |(|x-(round x:ℝ)| - |y-(round y:ℝ)|)| ≤ |x-y| := by
  rw [abs_le]
  have a := (round_le x (round y)).trans (abs_sub_le x y (round y : ℝ))
  have b := (round_le y (round x)).trans (abs_sub_le y x (round x : ℝ))
  rw [abs_sub_comm y x] at b
  constructor <;> linarith

lemma transfer {f g : ℕ → ℝ} (h : ∀ n : ℕ, |f n - g n| ≤ (9/16:ℝ)^n)
    (a : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ)^k * f n) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ)^k * g n := by
  obtain ⟨k,hk⟩ := a
  have sm := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num)
  refine ⟨k+1, ?_⟩
  filter_upwards [hk, sm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (2:ℕ)] with n big tiny hn
  have sub := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h n))
    (by positivity : 0 ≤ (n:ℝ)^k)
  change (n:ℝ)^k * (9/16:ℝ)^n < 1/2 at tiny
  have mid : 1/2 < (n:ℝ)^k * g n := by linarith
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_succ',mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_right nn (show 0 ≤ (n:ℝ)^k*g n by linarith)]


lemma bridge (n : ℕ) :
    let D := (4*n).factorial
    let A := ∑ i ∈ range (4*n), n^i * (D / i.factorial)
    |(|Real.exp n - (round (Real.exp n):ℝ)| -
      (↑(min (A%D) (D-A%D)) : ℝ)/D)| ≤ (9/16:ℝ)^n := by
  intro D A
  rw [← residue_dist A D (Nat.factorial_pos _)]
  refine (dist_lipschitz _ _).trans ?_
  rw [abs_of_nonneg (approx n).1]
  exact (approx n).2

lemma clear_den (n k r D : ℕ) (dp : 0 < D) :
    1 < (n:ℝ)^k * ((r:ℝ)/D) ↔ D < n^k*r := by
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < (D:ℝ)),one_mul]
  exact_mod_cast Iff.rfl

lemma exponents (f : ℕ → ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-c) < f n) ↔
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ)^k * f n := by
  constructor
  · rintro ⟨c,_,hc⟩
    obtain ⟨k,hk⟩ := exists_nat_gt c
    refine ⟨k,?_⟩
    filter_upwards [hc,eventually_ge_atTop (1:ℕ)] with n hf hn
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have le := (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hk.le)).trans_lt hf
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_lt_iff_one_lt_mul₀
      (by positivity)] at le
    simpa only [mul_comm] using le
  · rintro ⟨k,hk⟩
    refine ⟨(k:ℝ)+1,by positivity,?_⟩
    filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with n hf hn
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h
      (neg_le_neg (show (k:ℝ) ≤ k+1 by linarith)))
    rw [Real.rpow_neg (by linarith),Real.rpow_natCast,inv_lt_iff_one_lt_mul₀ (by positivity)]
    simpa only [mul_comm] using hf


/-- Lower endpoint of the residue interval. -/
def H1 : Prop := ∃ k N : ℕ, ∀ n : ℕ, N ≤ n →
    let D := (4*n).factorial
    let A := ∑ i ∈ range (4*n), n^i * (D / i.factorial)
    D < n^k * (A%D)

/-- Upper endpoint of the residue interval. -/
def H2 : Prop := ∃ k N : ℕ, ∀ n : ℕ, N ≤ n →
    let D := (4*n).factorial
    let A := ∑ i ∈ range (4*n), n^i * (D / i.factorial)
    D < n^k * (D-A%D)

/-- The two purely integral conditions together are necessary and sufficient. -/
theorem criterion :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-c) <
      |Real.exp n - (round (Real.exp n):ℝ)|) ↔ H1 ∧ H2 := by
  let D (n : ℕ) := (4*n).factorial
  let A (n : ℕ) := ∑ i ∈ range (4*n), n^i * (D n / i.factorial)
  let r (n : ℕ) := A n % D n
  let f (n : ℕ) := |Real.exp n - (round (Real.exp n):ℝ)|
  let g (n : ℕ) := (↑(min (r n) (D n-r n)) : ℝ)/D n
  have h (n : ℕ) : |f n-g n| ≤ (9/16:ℝ)^n := bridge n
  have dpos (n : ℕ) : 0 < D n := Nat.factorial_pos _
  have each (n k : ℕ) :
      1 < (n:ℝ)^k * g n ↔ D n < n^k * r n ∧ D n < n^k * (D n-r n) := by
    unfold g
    rw [clear_den _ _ _ _ (dpos n)]
    constructor
    · intro ht
      exact ⟨ht.trans_le (Nat.mul_le_mul_left _ (min_le_left _ _)),
        ht.trans_le (Nat.mul_le_mul_left _ (min_le_right _ _))⟩
    · rintro ⟨hl,hr⟩
      rcases le_total (r n) (D n-r n) with le|le
      · rwa [min_eq_left le]
      · rwa [min_eq_right le]
  rw [exponents f]
  constructor
  · intro given
    obtain ⟨k,hk⟩ := transfer h given
    obtain ⟨N,hN⟩ := eventually_atTop.mp hk
    exact ⟨⟨k,N,fun n hn => ((each n k).mp (hN n hn)).1⟩,
      ⟨k,N,fun n hn => ((each n k).mp (hN n hn)).2⟩⟩
  · rintro ⟨⟨k,N,hN⟩,⟨l,M,hM⟩⟩
    apply transfer (f := g) (g := f) (fun n => (abs_sub_comm _ _).le.trans (h n))
    refine ⟨max k l, ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M,
      eventually_ge_atTop (1:ℕ)] with n hn hm hp
    apply (each n _).mpr
    exact ⟨lt_of_lt_of_le (hN n hn) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hp (le_max_left k l))),
      lt_of_lt_of_le (hM n hm) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hp (le_max_right k l)))⟩

theorem main : H1 → H2 → OMA.R_Bugeaud01_waldschmidt_R1.H1 := by
  intro lower upper
  exact criterion.mpr ⟨lower,upper⟩

end OMA.R_Bugeaud01_waldschmidt_R1_H1_R3

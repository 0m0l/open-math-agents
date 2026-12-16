import OMAStatements.S_mo_147243
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2B
open OMA.S_mo_147243 Polynomial

def toM (A : Mat3Z) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(A.a11 : ℚ), A.a12, A.a13; A.a21, A.a22, A.a23; A.a31, A.a32, A.a33]

theorem toM_mul (A B : Mat3Z) : toM (Mat3Z.mul A B) = toM A * toM B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toM, Mat3Z.mul, Matrix.mul_apply, Fin.sum_univ_three]

theorem toM_one : toM Mat3Z.one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, Mat3Z.one]

theorem toM_inj (A B : Mat3Z) (h : toM A = toM B) : A = B := by
  have e : ∀ i j, toM A i j = toM B j i → True := fun _ _ _ => trivial
  clear e
  have h11 := congrFun (congrFun h 0) 0
  have h12 := congrFun (congrFun h 0) 1
  have h13 := congrFun (congrFun h 0) 2
  have h21 := congrFun (congrFun h 1) 0
  have h22 := congrFun (congrFun h 1) 1
  have h23 := congrFun (congrFun h 1) 2
  have h31 := congrFun (congrFun h 2) 0
  have h32 := congrFun (congrFun h 2) 1
  have h33 := congrFun (congrFun h 2) 2
  simp [toM] at h11 h12 h13 h21 h22 h23 h31 h32 h33
  cases A; cases B; simp_all

theorem toM_pow (A : Mat3Z) (n : ℕ) : toM (Mat3Z.pow A n) = toM A ^ n := by
  induction n with
  | zero => simp [Mat3Z.pow, toM_one]
  | succ n ih => rw [Mat3Z.pow, toM_mul, ih, pow_succ]

theorem mat_pow5 (A : Matrix (Fin 3) (Fin 3) ℚ) (h : A ^ 5 = 1) : A = 1 := by
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hnd : ¬ cyclotomic 5 ℚ ∣ A.charpoly := by
    intro hd
    have h1 := natDegree_le_of_dvd hd (Matrix.charpoly_monic A).ne_zero
    rw [natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim] at h1
    simp at h1
    have : Nat.totient 5 = 4 := by decide
    omega
  have hcop : IsCoprime (cyclotomic 5 ℚ) A.charpoly := (hirr.coprime_iff_not_dvd).2 hnd
  obtain ⟨a, b, hab⟩ := hcop
  have hX : (X - 1 : ℚ[X]) * (a * cyclotomic 5 ℚ + b * A.charpoly) =
      a * (X ^ 5 - 1) + (X - 1) * b * A.charpoly := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [← cyclotomic_prime_mul_X_sub_one ℚ 5]; ring
  rw [hab, mul_one] at hX
  have := congrArg (aeval A) hX
  simp only [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, map_sub,
    map_pow, aeval_X, map_one, h, sub_self] at this
  exact sub_eq_zero.mp this

theorem part1 (A : Mat3Z) (h : Mat3Z.pow A 5 = Mat3Z.one) : A = Mat3Z.one := by
  apply toM_inj
  rw [toM_one]
  apply mat_pow5
  rw [← toM_pow, h, toM_one]

theorem part2 (G : Type) (e : G) (gmul : G → G → G) (ρ : G → Mat3Z)
    (he : ρ e = Mat3Z.one) (hm : ∀ x y : G, ρ (gmul x y) = Mat3Z.mul (ρ x) (ρ y))
    (hi : ∀ x y : G, ρ x = ρ y → x = y) (g : G)
    (hg : gmul (gmul (gmul (gmul g g) g) g) g = e) : g = e := by
  apply hi
  rw [he]
  apply part1
  apply toM_inj
  have := congrArg toM (congrArg ρ hg)
  rw [hm, hm, hm, hm, he] at this
  simp only [toM_mul] at this
  rw [toM_pow, ← this]
  simp only [pow_succ, pow_zero, one_mul]

def R0 : Mat3Phi :=
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
   ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩,
   ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩

theorem part3 : ∃ R : Mat3Phi,
      Mat3Phi.pow R 5 = Mat3Phi.one ∧ R ≠ Mat3Phi.one ∧ Mat3Phi.tr R = ⟨0, 1⟩ := by
  refine ⟨R0, ?_, ?_, ?_⟩
  · rfl
  · intro h
    have := congrArg (fun M => M.a22.re) h
    simp [R0, Mat3Phi.one, ZPhi.one] at this
  · rfl


theorem polyEval_eq (p : ℕ → ℤ) (n : ℕ) (x : ℤ) :
    polyEval p n x = ∑ k ∈ Finset.range (n + 1), p k * x ^ k := by
  induction n with
  | zero => simp [polyEval]
  | succ n ih => rw [polyEval, ih, Finset.sum_range_succ _ (n + 1)]

theorem dim_formula (ds : List ℕ) (h : ∀ d, d ∈ ds → 1 ≤ d) :
    poincareDim ds = ds.length + 2 * reflectionCount ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := h d (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [poincareDim, reflectionCount, List.length_cons]
    omega

theorem facts (ds : List ℕ) (h : ∀ d, d ∈ ds → 1 ≤ d) :
    poincarePoly ds 0 = 1 ∧
      poincarePoly ds (poincareDim ds) = 1 ∧
      (∀ k : Nat, poincareDim ds < k → poincarePoly ds k = 0) ∧
      (∀ k : Nat, k ≤ poincareDim ds →
        poincarePoly ds k = poincarePoly ds (poincareDim ds - k)) ∧
      (∀ x : ℤ, ∑ k ∈ Finset.range (poincareDim ds + 1), poincarePoly ds k * x ^ k =
        ((ds.map (fun d => 1 + x ^ (2 * d - 1))).prod)) := by
  induction ds with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro k hk; simp [poincareDim] at hk; simp [poincarePoly]; omega
    · intro k hk; simp [poincareDim] at hk; subst hk; rfl
    · intro x; simp [poincareDim, poincarePoly]
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨i0, iD, ivan, isym, ieval⟩ := ih (fun x hx => h x (by simp [hx]))
    set D := poincareDim ds
    set p := poincarePoly ds
    have hm : 1 ≤ 2 * d - 1 := by omega
    set m := 2 * d - 1 with hmdef
    have hdim : poincareDim (d :: ds) = m + D := rfl
    have hP : ∀ k, poincarePoly (d :: ds) k = p k + if m ≤ k then p (k - m) else 0 := fun k => rfl
    clear_value D p m
    -- extended symmetric form
    have ext : ∀ k, p k = if k ≤ D then p (D - k) else 0 := by
      intro k; split_ifs with hk
      · exact isym k hk
      · exact ivan k (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hP, if_neg (by omega), add_zero, i0]
    · rw [hdim, hP, if_pos (by omega), ivan _ (by omega), Nat.add_sub_cancel_left, iD, zero_add]
    · intro k hk; rw [hdim] at hk
      rw [hP, ivan k (by omega), if_pos (by omega), ivan _ (by omega), add_zero]
    · intro k hk; rw [hdim] at hk ⊢
      rw [hP, hP, ext k, ext (m + D - k)]
      split_ifs <;> first | omega | (simp only [add_zero, zero_add]; congr 1; omega) |
        (congr 1 <;> congr 1 <;> omega) | (rw [add_comm]; congr 1 <;> congr 1 <;> omega)
    · intro x
      rw [hdim]
      simp only [hP, add_mul, Finset.sum_add_distrib]
      have s1 : ∑ k ∈ Finset.range (m + D + 1), p k * x ^ k =
          ∑ k ∈ Finset.range (D + 1), p k * x ^ k := by
        have : m + D + 1 = (D + 1) + m := by omega
        rw [this, Finset.sum_range_add]
        rw [Finset.sum_eq_zero (s := Finset.range m)]
        · ring
        · intro j _; rw [ivan _ (by omega), zero_mul]
      have s2 : ∑ k ∈ Finset.range (m + D + 1), (if m ≤ k then p (k - m) else 0) * x ^ k =
          x ^ m * ∑ k ∈ Finset.range (D + 1), p k * x ^ k := by
        have : m + D + 1 = m + (D + 1) := by omega
        rw [this, Finset.sum_range_add, Finset.mul_sum]
        rw [Finset.sum_eq_zero (s := Finset.range m)]
        · rw [zero_add]; apply Finset.sum_congr rfl
          intro j _; rw [if_pos (by omega), Nat.add_sub_cancel_left, pow_add]; ring
        · intro j hj; simp at hj; rw [if_neg (by omega), zero_mul]
      rw [s1, s2, ieval x, List.map_cons, List.prod_cons, hmdef]
      ring

theorem part4 (ds : List ℕ) (h : ∀ d, d ∈ ds → 1 ≤ d) :
      poincareDim ds = ds.length + 2 * reflectionCount ds ∧
      poincarePoly ds 0 = 1 ∧
      poincarePoly ds (poincareDim ds) = 1 ∧
      (∀ k : Nat, poincareDim ds < k → poincarePoly ds k = 0) ∧
      (∀ k : Nat, k ≤ poincareDim ds →
        poincarePoly ds k = poincarePoly ds (poincareDim ds - k)) ∧
      polyEval (poincarePoly ds) (poincareDim ds) 1 = (2 : Int) ^ ds.length ∧
      (ds ≠ [] → polyEval (poincarePoly ds) (poincareDim ds) (-1) = 0) := by
  obtain ⟨a, b, c, d', e⟩ := facts ds h
  refine ⟨dim_formula ds h, a, b, c, d', ?_, ?_⟩
  · rw [polyEval_eq, e 1]
    simp only [one_pow]
    clear a b c d' e h
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [pow_succ]; ring
  · intro hne
    rw [polyEval_eq, e (-1)]
    obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hd := h d (by simp)
    have hodd : Odd (2 * d - 1) := ⟨d - 1, by omega⟩
    simp [hodd.neg_one_pow]

theorem part5 : poincareDim [2, 6, 10] = 33 ∧
      groupOrder [2, 6, 10] = 120 ∧
      reflectionCount [2, 6, 10] = 15 ∧
      ∀ k : Nat, poincarePoly [2, 6, 10] k =
        if k = 0 ∨ k = 3 ∨ k = 11 ∨ k = 14 ∨ k = 19 ∨ k = 22 ∨ k = 30 ∨ k = 33
        then 1 else 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro k
  by_cases hk : 33 < k
  · rw [(facts [2, 6, 10] (by simp)).2.2.1 k hk, if_neg (by omega)]
  · push Not at hk
    interval_cases k <;> rfl

end OMA.X210w2B

theorem OMA.solution : type_of% @OMA.S_mo_147243.main :=
  ⟨OMA.X210w2B.part1, OMA.X210w2B.part2, OMA.X210w2B.part3, OMA.X210w2B.part4,
    OMA.X210w2B.part5⟩

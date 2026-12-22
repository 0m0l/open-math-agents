import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

-- Agent: codex
-- Model: gpt-6.2-astra

private lemma choose_growth (p d : ℕ) :
    (p+1+d).choose (p+1) ≤ 1 + d * (p+1+d).choose p := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.choose_le_succ (p+1+d) p
    have h' := Nat.mul_le_mul_left d h
    rw [show p+1+(d+1) = (p+1+d)+1 by omega, Nat.choose_succ_succ']
    nlinarith

private lemma choose_secant (p d e : ℕ) :
    (d+e) * ((p+1+d).choose (p+1) - 1) ≤
      d * ((p+1+d+e).choose (p+1) - 1) := by
  have h := choose_growth p d
  induction e with
  | zero => simp
  | succ e ih =>
    have hc := Nat.choose_le_choose p (show p+1+d ≤ p+1+d+e by omega)
    have hc' := Nat.mul_le_mul_left d hc
    have ha : 0 < (p+1+d+e).choose (p+1) := Nat.choose_pos (by omega)
    have hb : 0 < (p+1+d).choose (p+1) := Nat.choose_pos (by omega)
    rw [show p+1+d+(e+1) = (p+1+d+e)+1 by omega, Nat.choose_succ_succ']
    have hh : (p+1+d).choose (p+1) - 1 ≤ d * (p+1+d+e).choose p := by omega
    rw [show (p+1+d+e).choose p + (p+1+d+e).choose (p+1) - 1 =
      (p+1+d+e).choose (p+1) - 1 + (p+1+d+e).choose p by omega]
    nlinarith

private lemma log_ratio (x D r k : ℝ) (hx : 1 < x) (hr : 0 < r) (hk : 0 < k)
    (h : (r+k)*x ≤ r*D) :
    0 < r * Real.log x + k * Real.log ((D-x)/(D-1)) := by
  have hDx : x < D := by nlinarith
  have hD : 1 < D := hx.trans hDx
  have hx0 : 0 < x := by linarith
  have hy : 0 < (D-x)/(D-1) := div_pos (by linarith) (by linarith)
  have hlx : 1 - x⁻¹ < Real.log x := by
    have hh := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0)
      (show x⁻¹ ≠ 1 by exact ne_of_lt (inv_lt_one_of_one_lt₀ hx))
    rw [Real.log_inv] at hh
    linarith
  have hly := Real.one_sub_inv_le_log_of_pos hy
  have heq : r * (1-x⁻¹) + k * (1-((D-x)/(D-1))⁻¹) =
      (x-1) * (r*D - (r+k)*x) / (x*(D-x)) := by
    have hx' : 1-x⁻¹ = (x-1)/x := by field_simp <;> ring
    have hy' : 1-((D-x)/(D-1))⁻¹ = (1-x)/(D-x) := by
      rw [inv_div]
      field_simp [ne_of_gt (show 0 < D-x by linarith)]
      <;> ring
    rw [hx', hy']
    field_simp [hx0.ne', ne_of_gt (show 0 < D-x by linarith)]
    <;> ring
  have hnon : 0 ≤ r * (1-x⁻¹) + k * (1-((D-x)/(D-1))⁻¹) := by
    rw [heq]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hlx hr, mul_le_mul_of_nonneg_left hly hk.le]

private lemma ratio_pow (x D : ℝ) (r k : ℕ) (hx : 1 < x) (hr : 0 < r) (hk : 0 < k)
    (h : ((r+k : ℕ) : ℝ)*x ≤ (r : ℝ)*D) :
    1 < x^r * ((D-x)/(D-1))^k := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h' : ((r : ℝ)+(k : ℝ))*x ≤ (r : ℝ)*D := by exact_mod_cast h
  have hDx : x < D := by nlinarith
  have hD : 1 < D := hx.trans hDx
  have h0 : 0 < x := by linarith
  have h1 : 0 < (D-x)/(D-1) := div_pos (by linarith) (by linarith)
  have hlog := log_ratio x D r k hx hr' hk' h'
  have hp : 0 < x^r * ((D-x)/(D-1))^k := mul_pos (pow_pos h0 _) (pow_pos h1 _)
  apply (Real.log_pos_iff hp.le).mp
  rw [Real.log_mul (pow_ne_zero _ h0.ne') (pow_ne_zero _ h1.ne'), Real.log_pow, Real.log_pow]
  exact hlog

private lemma choose_bounds (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l+1 < n) :
    let A : ℝ := n.choose m
    let B : ℝ := l.choose m
    let D : ℝ := n.choose l
    1 < B ∧ 1 < A ∧ 1 < D ∧ A > B ∧ A-1 < D*(B-1) ∧
      ((n-m : ℕ) : ℝ)*(B-1) ≤ ((l-m : ℕ) : ℝ)*(A-1) := by
  dsimp only
  have hb : 1 < l.choose m := by
    have h := Nat.choose_pos (show m ≤ l by omega)
    have hn : l.choose m ≠ 1 := by rw [Ne, Nat.choose_eq_one_iff]; omega
    omega
  have ha : 1 < n.choose m := by
    have h := Nat.choose_pos (show m ≤ n by omega)
    have hn : n.choose m ≠ 1 := by rw [Ne, Nat.choose_eq_one_iff]; omega
    omega
  have hd : 1 < n.choose l := by
    have h := Nat.choose_pos (show l ≤ n by omega)
    have hn : n.choose l ≠ 1 := by rw [Ne, Nat.choose_eq_one_iff]; omega
    omega
  have hC : 1 < (n-m).choose (l-m) := by
    have h := Nat.choose_pos (show l-m ≤ n-m by omega)
    have hn : (n-m).choose (l-m) ≠ 1 := by rw [Ne, Nat.choose_eq_one_iff]; omega
    omega
  have hsec : (n-m) * (l.choose m - 1) ≤ (l-m) * (n.choose m - 1) := by
    have h := choose_secant (m-1) (l-m) (n-l)
    have h1 : m-1+1 = m := by omega
    have h2 : m+(l-m) = l := by omega
    have h3 : l+(n-l) = n := by omega
    have h4 : l-m+(n-l) = n-m := by omega
    simpa only [h1, h2, h3, h4] using h
  have hsec' : ((n-m : ℕ) : ℝ)*((l.choose m : ℝ)-1) ≤
      ((l-m : ℕ) : ℝ)*((n.choose m : ℝ)-1) := by
    have hs : (((n-m)*(l.choose m-1) : ℕ) : ℝ) ≤ (((l-m)*(n.choose m-1) : ℕ) : ℝ) := by
      exact_mod_cast hsec
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ l.choose m by omega),
      Nat.cast_sub (show 1 ≤ n.choose m by omega), Nat.cast_one] using hs
  have hmul : (n.choose l : ℝ) * (l.choose m : ℝ) =
      (n.choose m : ℝ) * ((n-m).choose (l-m) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (show m ≤ l by omega))
  have hb' : 1 < (l.choose m : ℝ) := by exact_mod_cast hb
  have ha' : 1 < (n.choose m : ℝ) := by exact_mod_cast ha
  have hd' : 1 < (n.choose l : ℝ) := by exact_mod_cast hd
  have hb2 : (2 : ℝ) ≤ l.choose m := by exact_mod_cast (show 2 ≤ l.choose m by omega)
  have hc' : 2 ≤ ((n-m).choose (l-m) : ℝ) := by exact_mod_cast hC
  have hnm : ((n-m : ℕ) : ℝ) > ((l-m : ℕ) : ℝ) := by exact_mod_cast (show l-m < n-m by omega)
  have hr : 0 ≤ ((l-m : ℕ) : ℝ) := by positivity
  have hAB : (l.choose m : ℝ) < n.choose m := by
    nlinarith [mul_pos (sub_pos.mpr hnm) (sub_pos.mpr hb')]
  have hD : (n.choose m : ℝ)-1 < (n.choose l : ℝ)*((l.choose m : ℝ)-1) := by
    have h1 := mul_nonneg (show 0 ≤ (n.choose l : ℝ) by positivity)
      (show 0 ≤ (l.choose m : ℝ)-2 by linarith)
    have h2 := mul_nonneg (show 0 ≤ (n.choose m : ℝ) by positivity)
      (show 0 ≤ ((n-m).choose (l-m) : ℝ)-2 by linarith)
    by_cases h : (n.choose m : ℝ) ≤ n.choose l
    · nlinarith only [h, h1]
    · nlinarith only [h, h2, hmul]
  exact ⟨hb', ha', hd', hAB, hD, hsec'⟩

private lemma clear_ratio (A B D : ℝ) (r k : ℕ) (hB : 1 < B) (hAB : B < A)
    (hD : 1 < D) (hDB : A-1 < D*(B-1)) (hr : 0 < r) (hk : 0 < k)
    (hs : ((r+k : ℕ) : ℝ)*(B-1) ≤ (r : ℝ)*(A-1)) :
    (A-1)^(r+k)*((D-1)*(B-1))^k < (D*(B-1))^(r+k)*(A-B)^k := by
  have hA : 0 < A-1 := by linarith
  have hDm : 0 < D-1 := by linarith
  let x := D*(B-1)/(A-1)
  have hx : 1 < x := (lt_div_iff₀ hA).2 (by simpa using hDB)
  have h : ((r+k : ℕ) : ℝ)*x ≤ (r : ℝ)*D := by
    dsimp [x]
    rw [← mul_div_assoc, div_le_iff₀ hA]
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ D by linarith)
    nlinarith only [hh]
  have hh := ratio_pow x D r k hx hr hk h
  have hy : (D-x)/(D-1) = (D*(A-B))/((A-1)*(D-1)) := by
    dsimp [x]
    field_simp [hA.ne', hDm.ne']
    <;> ring
  have he : x^r * ((D-x)/(D-1))^k =
      ((D*(B-1))^r * (D*(A-B))^k) / ((A-1)^(r+k)*(D-1)^k) := by
    rw [hy]
    dsimp [x]
    simp only [div_pow, div_mul_div_comm, pow_add, mul_pow]
    ring
  rw [he, lt_div_iff₀ (by positivity : 0 < (A-1)^(r+k)*(D-1)^k), one_mul] at hh
  have hh' := mul_lt_mul_of_pos_right hh (pow_pos (sub_pos.mpr hB) k)
  calc
    (A-1)^(r+k)*((D-1)*(B-1))^k =
        ((A-1)^(r+k)*(D-1)^k)*(B-1)^k := by rw [mul_pow]; ring
    _ < ((D*(B-1))^r*(D*(A-B))^k)*(B-1)^k := hh'
    _ = (D*(B-1))^(r+k)*(A-B)^k := by rw [pow_add]; simp only [mul_pow]; ring

private lemma casas_inequality (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l+1 < n) :
    let A : ℤ := n.choose m
    let B : ℤ := l.choose m
    let D : ℤ := n.choose l
    (D * (B-1))^(n-m) * (A-B)^(n-l) ≠
      (A-1)^(n-m) * ((D-1)*(B-1))^(n-l) := by
  dsimp only
  obtain ⟨hb, ha, hd, hab, hdb, hs⟩ := choose_bounds m l n hm hml hln
  have he : l-m+(n-l) = n-m := by omega
  have hh := clear_ratio (n.choose m) (l.choose m) (n.choose l) (l-m) (n-l)
    hb hab hd hdb (by omega) (by omega) (by simpa only [he] using hs)
  rw [he] at hh
  have hh' : ( (n.choose m : ℤ)-1)^(n-m)*
      (((n.choose l : ℤ)-1)*((l.choose m : ℤ)-1))^(n-l) <
      (((n.choose l : ℤ)*((l.choose m : ℤ)-1))^(n-m))*
        (((n.choose m : ℤ)-(l.choose m : ℤ))^(n-l)) := by
    exact_mod_cast hh
  exact ne_of_gt hh'


theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2.H1 := by
  intro m l n hm hml hln
  exact casas_inequality m l n hm hml hln

import OMAStatements.S_arxiv_1803_10716
import Mathlib

namespace OMA_H_S
open Polynomial Finset
open OMA.S_arxiv_1803_10716

lemma rem (H x : ℝ) (hH : 0 ≤ H) (hx : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    0 ≤ (H+x)^(m+2) - H^(m+2) - (m+2)*H^(m+1)*x ∧
    (H+x)^(m+2) - H^(m+2) - (m+2)*H^(m+1)*x ≤ ((m:ℝ)+2)^2 * x^2 * (1+H)^m := by
  induction m with
  | zero =>
    have : (H+x)^(0+2) - H^(0+2) - ((0:ℕ)+2)*H^(0+1)*x = x^2 := by push_cast; ring
    rw [this]
    constructor
    · positivity
    · simp; nlinarith [sq_nonneg x]
  | succ m ih =>
    have e : (H+x)^(m+1+2) - H^(m+1+2) - (((m+1:ℕ):ℝ)+2)*H^(m+1+1)*x
        = (H+x) * ((H+x)^(m+2) - H^(m+2) - (m+2)*H^(m+1)*x) + (m+2)*H^(m+1)*x^2 := by
      push_cast; ring
    rw [e]
    obtain ⟨h0, h1⟩ := ih
    constructor
    · have := mul_nonneg (add_nonneg hH hx) h0
      positivity
    · have a : (H+x) * ((H+x)^(m+2) - H^(m+2) - (m+2)*H^(m+1)*x)
          ≤ (1+H) * (((m:ℝ)+2)^2 * x^2 * (1+H)^m) :=
        mul_le_mul (by linarith) h1 h0 (by linarith)
      have b : ((m:ℝ)+2)*H^(m+1)*x^2 ≤ (m+2)*(1+H)^(m+1)*x^2 := by
        gcongr; linarith
      have c : (0:ℝ) ≤ x^2 * (1+H)^(m+1) := by positivity
      have d : (0:ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      rw [pow_succ (1+H) m] at b c ⊢
      nlinarith [mul_nonneg c d]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10716.main := by
  intro A _ _ n hn i S v h0 hv0 hS
  classical
  let H : ℕ → ℝ := fun k => ∑ p ∈ Finset.Icc 1 k, (p:ℝ)⁻¹
  let c : ℕ → ℕ → A := fun j k => (∏ p ∈ Finset.Icc 1 k, OMA.S_arxiv_1803_10716.segreTerm (S p) n p).coeff j
  let a : ℕ → ℕ → A := fun j k => (H k ^ j / (j.factorial:ℝ)) • (v 1)^j
  have H0 : ∀ k, 0 ≤ H k := fun k => Finset.sum_nonneg (fun p _ => by positivity)
  have Hs : ∀ k, H (k+1) = H k + ((k+1:ℕ):ℝ)⁻¹ := fun k => by
    simp only [H]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have rec_ : ∀ j ≤ n, ∀ k, c j (k+1) = ∑ q ∈ Finset.range (j+1),
      ((((k+1:ℕ):ℝ)⁻¹)^q • S (k+1) q) * c (j-q) k := by
    intro j hj k
    simp only [c]
    rw [Finset.prod_Icc_succ_top (by omega), mul_comm, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' : q ∈ Finset.range (n+1) := by
      simp only [Finset.mem_range] at hq ⊢; omega
    congr 1
    simp only [OMA.S_arxiv_1803_10716.segreTerm, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos hq']
  have c0 : ∀ k, c 0 k = 1 := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [rec_ 0 (by omega) k]
      simp [h0, ih]
  have main : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, i ≤ k → ‖c j k - a j k‖ ≤ C * (1 + H k)^(j-1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j IH =>
      intro hj
      match j, IH, hj with
      | 0, _, _ =>
        refine ⟨0, le_rfl, fun k _ => ?_⟩
        simp [c0, a]
      | 1, _, hj =>
        refine ⟨‖c 1 i - a 1 i‖, norm_nonneg _, fun k hk => ?_⟩
        have : ∀ k, i ≤ k → c 1 k - a 1 k = c 1 i - a 1 i := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => rfl
          | succ k hk ih =>
            rw [← ih, rec_ 1 hj k, hS (k+1) (by omega)]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_smul, hv0, one_mul,
              pow_one, Nat.sub_zero, Nat.sub_self, c0, mul_one, a, Nat.factorial_one, Nat.cast_one, div_one, Hs, add_smul]
            abel
        rw [this k hk]; simp
      | m+2, IH, hj =>
        have hb : ∀ q ∈ Finset.range (m+1), ∃ B : ℝ, 0 ≤ B ∧ ∀ k, i ≤ k →
            ‖c (m-q) k‖ ≤ B * (1 + H k)^m := by
          intro q _
          obtain ⟨C, hC, h⟩ := IH (m-q) (by omega) (by omega)
          refine ⟨C + ‖(v 1)^(m-q)‖, by positivity, fun k hk => ?_⟩
          have h1 : (1:ℝ) ≤ 1 + H k := by linarith [H0 k]
          have e1 : ‖c (m-q) k - a (m-q) k‖ ≤ C * (1+H k)^m :=
            (h k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC)
          have e2 : ‖a (m-q) k‖ ≤ ‖(v 1)^(m-q)‖ * (1+H k)^m := by
            simp only [a]
            rw [norm_smul, Real.norm_of_nonneg (by have := H0 k; positivity), mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (div_le_self (pow_nonneg (H0 k) _) (by exact_mod_cast Nat.factorial_pos _)).trans ?_
            exact (pow_le_pow_left₀ (H0 k) (by linarith) _).trans (pow_le_pow_right₀ h1 (by omega))
          have := norm_le_norm_add_norm_sub' (c (m-q) k) (a (m-q) k)
          nlinarith
        choose! B hB0 hB using hb
        obtain ⟨C, hC, h⟩ := IH (m+1) (by omega) (by omega)
        let M := ∑ q ∈ Finset.range (m+1), ‖S 0 0‖ * 0 + ∑ q ∈ Finset.range (m+1), ‖v (q+2)‖ * B q
        have hM : 0 ≤ M := by
          simp only [M, mul_zero, Finset.sum_const_zero, zero_add]
          exact Finset.sum_nonneg (fun q hq => mul_nonneg (norm_nonneg _) (hB0 q hq))
        let D := ‖v 1‖ * C + M + ((m:ℝ)+2)^2 * ‖(v 1)^(m+2)‖
        have hD : 0 ≤ D := by positivity
        refine ⟨‖c (m+2) i - a (m+2) i‖ + D, by positivity, fun k hk => ?_⟩
        have step : ∀ k, i ≤ k → ‖c (m+2) k - a (m+2) k‖ ≤ ‖c (m+2) i - a (m+2) i‖ + D * (1+H k)^(m+1) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            have : 0 ≤ D * (1+H i)^(m+1) := by have := H0 i; positivity
            linarith
          | succ k hk ih =>
            set x : ℝ := ((k+1:ℕ):ℝ)⁻¹ with hx
            have x0 : 0 ≤ x := by positivity
            have x1 : x ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
            have hH := H0 k
            have r := OMA_H_S.rem (H k) x hH x0 x1 m
            set R := (H k+x)^(m+2) - H k^(m+2) - (m+2)*H k^(m+1)*x with hR
            have rc : c (m+2) (k+1) = c (m+2) k + x • (v 1 * c (m+1) k)
                + ∑ q ∈ Finset.range (m+1), (x^(q+2) • v (q+2)) * c (m-q) k := by
              rw [rec_ (m+2) hj k, hS (k+1) (by omega), Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [← hx, pow_zero, one_smul, hv0, one_mul, Nat.sub_zero, zero_add, pow_one, smul_mul_assoc,
                show m+2-1 = m+1 by omega, show ∀ q, m+2-(q+1+1) = m-q by intro q; omega]
              abel
            have ac : a (m+2) (k+1) = a (m+2) k + x • (v 1 * a (m+1) k) + (R / ((m+2).factorial:ℝ)) • (v 1)^(m+2) := by
              simp only [a]
              rw [Hs, ← hx, mul_smul_comm, ← pow_succ', smul_smul, ← add_smul, ← add_smul]
              congr 1
              rw [hR, Nat.factorial_succ (m+1)]
              have f : ((m+1).factorial:ℝ) ≠ 0 := by positivity
              have g : (m:ℝ)+1+1 ≠ 0 := by positivity
              push_cast
              field_simp
              ring
            have eq : c (m+2) (k+1) - a (m+2) (k+1) = (c (m+2) k - a (m+2) k)
                + x • (v 1 * (c (m+1) k - a (m+1) k))
                + ∑ q ∈ Finset.range (m+1), (x^(q+2) • v (q+2)) * c (m-q) k
                - (R / ((m+2).factorial:ℝ)) • (v 1)^(m+2) := by
              rw [rc, ac, mul_sub, smul_sub]; abel
            have t1 : ‖x • (v 1 * (c (m+1) k - a (m+1) k))‖ ≤ x * (‖v 1‖ * C * (1+H k)^m) := by
              rw [norm_smul, Real.norm_of_nonneg x0]
              refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) x0
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (by simpa using h k hk) (norm_nonneg _)
            have t2 : ‖∑ q ∈ Finset.range (m+1), (x^(q+2) • v (q+2)) * c (m-q) k‖ ≤ x * (M * (1+H k)^m) := by
              refine (norm_sum_le _ _).trans ?_
              simp only [M, mul_zero, Finset.sum_const_zero, zero_add]
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_le_sum (fun q hq => ?_)
              rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (pow_nonneg x0 _)]
              refine mul_le_mul (pow_le_of_le_one x0 x1 (by omega)) ?_ (norm_nonneg _) x0
              rw [mul_assoc]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB q hq k hk) (norm_nonneg _))
            have t3 : ‖(R / ((m+2).factorial:ℝ)) • (v 1)^(m+2)‖ ≤ x * (((m:ℝ)+2)^2 * ‖(v 1)^(m+2)‖ * (1+H k)^m) := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg r.1 (by positivity))]
              have : R / ((m+2).factorial:ℝ) ≤ x * (((m:ℝ)+2)^2 * (1+H k)^m) := by
                refine (div_le_self r.1 (by exact_mod_cast Nat.factorial_pos _)).trans (r.2.trans ?_)
                have : x^2 ≤ x := by nlinarith
                have e : 0 ≤ ((m:ℝ)+2)^2 * (1+H k)^m := by positivity
                nlinarith [mul_le_mul_of_nonneg_right this e]
              refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans_eq ?_
              ring
            have tel : x * (1+H k)^m ≤ (1+H (k+1))^(m+1) - (1+H k)^(m+1) := by
              rw [Hs, ← hx, ← add_assoc]
              have p : (1+H k)^m ≤ (1+H k + x)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
              have q : (1+H k)^m * (1+H k) ≤ (1+H k+x)^m * (1+H k) :=
                mul_le_mul_of_nonneg_right p (by linarith)
              rw [pow_succ, pow_succ]
              nlinarith [mul_le_mul_of_nonneg_left p x0]
            have tel' := mul_le_mul_of_nonneg_left tel hD
            rw [eq]
            refine (norm_sub_le _ _).trans ?_
            refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ih t1)) t2)) t3).trans ?_
            have e : x * (‖v 1‖ * C * (1+H k)^m) + x * (M * (1+H k)^m) + x * (((m:ℝ)+2)^2 * ‖(v 1)^(m+2)‖ * (1+H k)^m)
                = D * (x * (1+H k)^m) := by simp only [D]; ring
            linarith
        have h1 : (1:ℝ) ≤ (1+H k)^(m+1) := one_le_pow₀ (by linarith [H0 k])
        have := step k hk
        have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (c (m+2) i - a (m+2) i))
        show _ ≤ _ * (1+H k)^(m+1)
        linarith
  obtain ⟨C, hC, h⟩ := main n le_rfl
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 2 / Real.log 2 + 1
  have hK : 0 ≤ K := by positivity
  refine ⟨(C + n * ‖(v 1)^n‖) * K^(n-1), by positivity, fun k hk => ?_⟩
  have hik : i ≤ k := le_trans (le_max_left _ _) hk
  have h2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  set L := Real.log (k:ℝ) with hL
  have hLl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have L0 : 0 ≤ L := le_trans l2.le hLl
  have Hh : H k = (harmonic k : ℝ) := by
    simp only [H, harmonic_eq_sum_Icc]; push_cast; rfl
  have lo : L ≤ H k := by
    rw [Hh]
    refine le_trans ?_ (log_add_one_le_harmonic k)
    exact Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
  have hi : H k ≤ 1 + L := by rw [Hh]; exact harmonic_le_one_add_log k
  have hKL : 2 + L ≤ K * L := by
    have : 2 ≤ 2 / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ l2]; linarith
    simp only [K]; linarith
  have pw : (2+L)^(n-1) ≤ K^(n-1) * L^(n-1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hKL _
  have diff : H k ^ n - L ^ n ≤ n * (2+L)^(n-1) := by
    have g := geom_sum₂_mul (H k) L n
    rw [← g]
    have s : ∑ j ∈ Finset.range n, H k ^ j * L ^ (n - 1 - j) ≤ n * (2+L)^(n-1) := by
      have : ∀ j ∈ Finset.range n, H k ^ j * L ^ (n - 1 - j) ≤ (2+L)^(n-1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have e : (2+L)^(n-1) = (2+L)^j * (2+L)^(n-1-j) := by rw [← pow_add]; congr 1; omega
        rw [e]
        exact mul_le_mul (pow_le_pow_left₀ (H0 k) (by linarith) _) (pow_le_pow_left₀ L0 (by linarith) _)
          (pow_nonneg L0 _) (pow_nonneg (by linarith) _)
      simpa using Finset.sum_le_sum this
    have s0 : 0 ≤ ∑ j ∈ Finset.range n, H k ^ j * L ^ (n - 1 - j) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (H0 k) _) (pow_nonneg L0 _))
    exact (mul_le_of_le_one_right s0 (by linarith)).trans s
  have eq : OMA.S_arxiv_1803_10716.chiK S n k - (L ^ n / (n.factorial:ℝ)) • (-v 1) ^ n
      = (-1:A)^n * ((c n k - a n k) + ((H k^n - L^n) / (n.factorial:ℝ)) • (v 1)^n) := by
    have : c n k - a n k + ((H k^n - L^n) / (n.factorial:ℝ)) • (v 1)^n = c n k - (L^n / (n.factorial:ℝ)) • (v 1)^n := by
      simp only [a, sub_div, sub_smul]; abel
    rw [this, mul_sub, mul_smul_comm, ← mul_pow, neg_one_mul]
    rfl
  rw [eq]
  have sg : ∀ y : A, ‖(-1:A)^n * y‖ = ‖y‖ := fun y => by
    rcases neg_one_pow_eq_or A n with e | e <;> simp [e]
  rw [sg]
  have d0 : 0 ≤ H k^n - L^n := sub_nonneg.2 (pow_le_pow_left₀ L0 lo _)
  have t1 : ‖c n k - a n k‖ ≤ C * (2+L)^(n-1) :=
    (h k hik).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [H0 k]) (by linarith) _) hC)
  have t2 : ‖((H k^n - L^n) / (n.factorial:ℝ)) • (v 1)^n‖ ≤ n * (2+L)^(n-1) * ‖(v 1)^n‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg d0 (by positivity))]
    exact mul_le_mul_of_nonneg_right ((div_le_self d0 (by exact_mod_cast Nat.factorial_pos _)).trans diff) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have := mul_le_mul_of_nonneg_left pw (show 0 ≤ C + n * ‖(v 1)^n‖ by positivity)
  nlinarith

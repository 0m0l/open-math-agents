import OMAStatements.S_arxiv_2509_02319
import Mathlib

namespace W284B

theorem exp_pos {d : ℕ} (weight : Fin (d + 1) → ℕ) (hw : ∀ i, 0 < weight i) (i : Fin (d + 1)) :
    0 < OMA.S_arxiv_2509_02319.exponent weight i := by
  unfold OMA.S_arxiv_2509_02319.exponent
  have hd : weight i ∣ Finset.univ.lcm weight := Finset.dvd_lcm (Finset.mem_univ i)
  have hL : Finset.univ.lcm weight ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, not_exists]
    exact fun k => (hw k).ne'
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd) (hw i)

end W284B

open W284B in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02319.main := by
  classical
  intro d weight hw
  set e := OMA.S_arxiv_2509_02319.exponent weight with he_def
  have hepos : ∀ i, 0 < e i := exp_pos weight hw
  constructor
  · intro H i j hij
    by_contra hg
    let y : Fin (d + 1) → ℚ := fun k => if k = i then 1 else if k = j then 2 else 0
    obtain ⟨c, x, hc, hx⟩ := H y ⟨i, by simp [y]⟩
    have hxi := hx i
    have hxj := hx j
    simp only [y, if_true, if_neg (Ne.symm hij), mul_one] at hxi hxj
    have hxi0 : x i ≠ 0 := by
      intro h0
      rw [h0, zero_pow (hepos i).ne'] at hxi
      exact hc hxi.symm
    have hxj0 : x j ≠ 0 := by
      intro h0
      rw [h0, zero_pow (hepos j).ne'] at hxj
      exact (mul_ne_zero hc two_ne_zero) hxj.symm
    have vi := congrArg (padicValRat 2) hxi
    have vj := congrArg (padicValRat 2) hxj
    rw [padicValRat.pow (x i)] at vi
    rw [padicValRat.pow (x j), padicValRat.mul hc two_ne_zero] at vj
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by
      have := padicValRat.self (p := 2) (by norm_num)
      simpa using this
    rw [h2] at vj
    have key : (e j : ℤ) * padicValRat 2 (x j) - (e i : ℤ) * padicValRat 2 (x i) = 1 := by
      rw [vj, vi]; ring
    have g1 : ((Nat.gcd (e i) (e j) : ℕ) : ℤ) ∣ 1 := by
      rw [← key]
      apply dvd_sub
      · exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _
      · exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    have : Nat.gcd (e i) (e j) = 1 := by
      have := Int.eq_one_of_dvd_one (by positivity) g1
      exact_mod_cast this
    exact hg this
  · intro hcop y _
    let f : Fin (d + 1) → ℕ := fun j => ∏ k ∈ Finset.univ.erase j, e k
    have hfcop : ∀ j, Nat.Coprime (f j) (e j) := by
      intro j
      apply Nat.Coprime.prod_left
      intro k hk
      exact hcop (Finset.ne_of_mem_erase hk)
    have hbez : ∀ j, (1 : ℤ) = (f j : ℤ) * Nat.gcdA (f j) (e j) + (e j : ℤ) * Nat.gcdB (f j) (e j) := by
      intro j
      have := Nat.gcd_eq_gcd_ab (f j) (e j)
      rw [hfcop j] at this
      simpa using this
    let m : Fin (d + 1) → ℤ := fun j => -((f j : ℤ) * Nat.gcdA (f j) (e j))
    have hdiv : ∀ i j, (e i : ℤ) ∣ m j + (if j = i then 1 else 0) := by
      intro i j
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        refine ⟨Nat.gcdB (f j) (e j), ?_⟩
        have := hbez j
        simp only [m]
        linarith
      · rw [if_neg hji, add_zero]
        apply Dvd.dvd.neg_right
        apply Dvd.dvd.mul_right
        apply Int.natCast_dvd_natCast.mpr
        exact Finset.dvd_prod_of_mem e (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ _⟩)
    let y' : Fin (d + 1) → ℚ := fun j => if y j = 0 then 1 else y j
    have hy' : ∀ j, y' j ≠ 0 := by
      intro j
      simp only [y']
      split_ifs with h
      · exact one_ne_zero
      · exact h
    refine ⟨∏ j, y' j ^ m j,
      fun i => if y i = 0 then 0 else
        ∏ j, y' j ^ ((m j + (if j = i then 1 else 0)) / (e i : ℤ)), ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hy' j))
    · intro i
      by_cases hyi : y i = 0
      · simp [hyi, zero_pow (hepos i).ne']
      · simp only [hyi, if_false]
        rw [← Finset.prod_pow]
        have hyi' : y i = y' i := by simp [y', hyi]
        have step : ∀ j, (y' j ^ ((m j + (if j = i then 1 else 0)) / (e i : ℤ))) ^ (e i)
            = y' j ^ m j * (if j = i then y' j else 1) := by
          intro j
          rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (hdiv i j), zpow_add₀ (hy' j)]
          split_ifs <;> simp
        simp_rw [step]
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _),
          hyi']

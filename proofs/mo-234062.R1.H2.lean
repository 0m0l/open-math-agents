import OMAReductions.R_mo_234062_R1

/-!
MathOverflow 234062, https://mathoverflow.net/questions/234062.
The reciprocal pair comes from Brean0 (note 790792) and the reduction of
survexman, who suggested reflecting to one circle and using Vandermonde.
Here we instead peak a nonnegative Fejér kernel at each reflected point.
Each atom weighs at most the mean, so all weights agree. We use survexman's
coefficient positivity and Mathlib's complex norm and finite sum lemmas.
-/
-- uses note #790792

open OMA.S_mo_234062 OMA.R_mo_234062_R1 Finset
open scoped ComplexConjugate
noncomputable section

private def cf (N k : ℕ) (s : ℝ) : ℝ :=
  ∑ q ∈ range (N-k), ((N-1).choose q : ℝ) * ((N-1).choose (k+q) : ℝ) * s^(N-1-k-q)

private lemma reflectCf {N k : ℕ} (hk : k < N) {s : ℝ} (hs : 0 < s) :
    cf N k s⁻¹ * s^(N-1) = cf N k s * s^k := by
  unfold cf
  rw [sum_mul, sum_mul, ← sum_range_reflect (fun q =>
    ((N-1).choose q : ℝ) * ((N-1).choose (k+q) : ℝ) * s^(N-1-k-q) * s^k) (N-k)]
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  rw [show N-k-1-q = N-1-(k+q) by omega,
    show k+(N-1-(k+q)) = N-1-q by omega, Nat.choose_symm (by omega : k+q ≤ N-1),
    Nat.choose_symm (by omega : q ≤ N-1), show N-1-k-(N-1-(k+q)) = q by omega]
  have he : s^(N-1) = s^(N-1-k-q) * s^q * s^k := by
    rw [← pow_add, ← pow_add, show N-1-k-q+q+k = N-1 by omega]
  rw [he, inv_pow]
  field_simp

private lemma ortho {N : ℕ} (w : Fin N → ℝ) (u : Fin N → ℂ)
    (hu : ∀ j, Complex.normSq (u j) = 1)
    (hm : ∀ k : ℕ, 1 ≤ k → k < N → ∑ j, (w j : ℂ) * u j ^ k = 0)
    (p q : ℕ) (hp : p < N) (hq : q < N) :
    ∑ j, (w j : ℂ) * (u j ^ p * conj (u j ^ q)) =
      if p = q then ∑ j, (w j : ℂ) else 0 := by
  have diag (j : Fin N) (m : ℕ) : u j ^ m * conj (u j ^ m) = 1 := by
    rw [Complex.mul_conj, map_pow, hu, one_pow, Complex.ofReal_one]
  split_ifs with e
  · subst q
    simp only [diag, mul_one]
  rcases lt_or_gt_of_ne e with h | h
  · have hh := congrArg (starRingEnd ℂ) (hm (q-p) (by omega) (by omega))
    simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at hh
    rw [← hh]
    apply sum_congr rfl
    intro j _
    conv_lhs => arg 2; arg 2; arg 2; rw [← Nat.add_sub_of_le h.le, pow_add]
    rw [map_mul, ← mul_assoc (u j ^ p), diag, one_mul]
  · rw [← hm (p-q) (by omega) (by omega)]
    apply sum_congr rfl
    intro j _
    conv_lhs => arg 2; arg 1; rw [← Nat.sub_add_cancel h.le, pow_add]
    rw [mul_assoc (u j ^ (p-q)), diag, mul_one]

private lemma energy {N : ℕ} (w : Fin N → ℝ) (u : Fin N → ℂ)
    (hu : ∀ j, Complex.normSq (u j) = 1)
    (hm : ∀ k : ℕ, 1 ≤ k → k < N → ∑ j, (w j : ℂ) * u j ^ k = 0) :
    ∑ j, w j * Complex.normSq (∑ p ∈ range N, u j ^ p) = (N : ℝ) * ∑ j, w j := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ range N, ∑ q ∈ range N,
        if p = q then ∑ j, (w j : ℂ) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      simpa only [eq_comm (a := q) (b := p)] using ortho w u hu hm q p (mem_range.mp hq) (mem_range.mp hp)
    _ = _ := by
      rw [← mul_sum]
      have e : ∀ p ∈ range N, (∑ q ∈ range N, if p = q then ∑ j, (w j : ℂ) else 0) =
          ∑ j, (w j : ℂ) := by
        intro p hp
        simp [mem_range.mp hp]
      rw [sum_congr rfl e]
      simp

private lemma uniform {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (z : Fin N → ℂ)
    (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) (hz : ∀ j, Complex.normSq (z j) = s)
    (hm : ∀ k : ℕ, 1 ≤ k → k < N → ∑ j, (w j : ℂ) * z j ^ k = 0) :
    ∀ i j, w i = w j := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have bound (i : Fin N) : w i * (N : ℝ) ≤ ∑ j, w j := by
    let u := fun j => z j / z i
    have hzi : z i ≠ 0 := by
      intro h
      have := hz i
      rw [h, map_zero] at this
      exact hs.ne this
    have hu (j) : Complex.normSq (u j) = 1 := by
      rw [show u j = z j / z i from rfl, Complex.normSq_div, hz, hz, div_self hs.ne']
    have hv (k : ℕ) (hk : 1 ≤ k) (hk' : k < N) : ∑ j, (w j : ℂ) * u j ^ k = 0 := by
      simp only [u, div_pow, ← mul_div_assoc, ← sum_div, hm k hk hk', zero_div]
    have h := single_le_sum (f := fun j => w j * Complex.normSq (∑ p ∈ range N, u j ^ p))
      (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _)) (mem_univ i)
    rw [energy w u hu hv] at h
    have hi : u i = 1 := div_self hzi
    simp [hi, Complex.normSq_natCast] at h
    apply le_of_mul_le_mul_right _ hn
    nlinarith
  have eq (i : Fin N) : w i * (N : ℝ) = ∑ j, w j := by
    by_contra hne
    have ht := sum_lt_sum (s := univ) (fun j _ => bound j)
      ⟨i, mem_univ i, lt_of_le_of_ne (bound i) hne⟩
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    linarith
  exact fun i j => mul_right_cancel₀ hn.ne' ((eq i).trans (eq j).symm)

theorem OMA.solution : OMA.R_mo_234062_R1.H2 := by
  intro N hN a s hs hm hr
  let z (j : Fin N) := if Complex.normSq (a j) = s then a j else (s : ℂ) * a j
  let w (j : Fin N) : ℝ := if Complex.normSq (a j) = s then s^(N-1) else 1
  have hw (j) : 0 < w j := by unfold w; split <;> positivity
  have hz (j) : Complex.normSq (z j) = s := by
    unfold z
    split
    · assumption
    · next h =>
        rw [map_mul, (hr j).resolve_left h, Complex.normSq_ofReal]
        field_simp
  have hp (k : ℕ) (hk : 1 ≤ k) (hl : k < N) : ∑ j, (w j : ℂ) * z j ^ k = 0 := by
    have hc : 0 < cf N k s := coeff_pos hl s hs.le
    have hn : (cf N k s : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    apply mul_left_cancel₀ hn
    rw [mul_zero, ← mul_zero ((s : ℂ) ^ (N-1)), ← hm k hk hl, moment, mul_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    have e : (∑ q ∈ range (N-k), ((N-1).choose q : ℂ) * ((N-1).choose (k+q) : ℂ) *
        (Complex.normSq (a j) : ℂ)^(N-1-k-q) * a j ^ k) =
        (cf N k (Complex.normSq (a j)) : ℂ) * a j ^ k := by
      unfold cf
      push_cast
      rw [sum_mul]
    rw [e]
    by_cases hj : Complex.normSq (a j) = s
    · simp only [z, w, if_pos hj, hj, Complex.ofReal_pow]
      ring
    · simp only [z, w, if_neg hj, (hr j).resolve_left hj, Complex.ofReal_one, one_mul, mul_pow]
      have he := congrArg Complex.ofReal (reflectCf hl hs)
      push_cast at he
      linear_combination -(a j ^ k) * he
  have he := uniform (by omega) w z hw hs hz hp
  by_cases h : s = 1
  · simp [h] at hr
    exact fun i j => (hr i).trans (hr j).symm
  have hne : s^(N-1) ≠ 1 := by
    intro heq
    exact h ((pow_left_inj₀ hs.le zero_le_one (by omega : N-1 ≠ 0)).mp (by simpa using heq))
  intro i j
  have hij := he i j
  unfold w at hij
  split_ifs at hij with hi hj hj
  · exact hi.trans hj.symm
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · exact ((hr i).resolve_left hi).trans ((hr j).resolve_left hj).symm

end


import OMAStatements.S_oeis_a268759

open OMA.S_oeis_a268759

namespace OMA.P_oeis_a268759

lemma Jzero (n : ℕ) (i j : Fin (n+1))
    (h₁ : j.val ≠ i.val + 1) (h₂ : i.val ≠ j.val + 1) :
    Jone n i j = 0 := by
  simp [Jone, h₁, h₂]

lemma band (n p : ℕ) (i j : Fin (n+1)) (h : i.val + p < j.val) :
    (Jone n ^ p) i j = 0 := by
  induction p generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro e
    subst j
    omega
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m hm
    by_cases h' : i.val + p < m.val
    · rw [ih m h', zero_mul]
    · rw [Jzero n m j (by omega) (by omega), mul_zero]

lemma step (n k p : ℕ) (h : k+p+1 ≤ n) :
    (Jone n ^ (p+1)) ⟨k, by omega⟩ ⟨k+p+1, by omega⟩ =
      (Jone n ^ p) ⟨k, by omega⟩ ⟨k+p, by omega⟩ * upwardWeight n (k+p) := by
  rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single (⟨k+p, by omega⟩ : Fin (n+1))]
  · simp [Jone]
  · intro m hm
    by_cases h' : k+p < m.val
    · rw [band n p _ m (by simpa using h'), zero_mul]
    · have hm' : m.val ≠ k+p := by
        intro e
        apply hm
        exact Fin.ext e
      rw [Jzero n m _ (by change k+p+1 ≠ m.val+1; omega)
        (by change m.val ≠ k+p+1+1; omega), mul_zero]

lemma rad (a b c d u v w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : c*a = u*w) (h₂ : b*d = v*w) :
    Real.sqrt (a*b) * Real.sqrt (c*d) = w * Real.sqrt (u*v) := by
  calc
    _ = Real.sqrt ((a*b)*(c*d)) := (Real.sqrt_mul (mul_nonneg ha hb) _).symm
    _ = Real.sqrt ((c*a)*(b*d)) := by congr 1 <;> ring
    _ = Real.sqrt ((w*w)*(u*v)) := by rw [h₁, h₂]; congr 1 <;> ring
    _ = w * Real.sqrt (u*v) := by
      rw [Real.sqrt_mul (mul_nonneg hw hw), Real.sqrt_mul_self hw]

lemma arithmetic (n k p : ℕ) (h : k+p+1 ≤ n) :
    (p.factorial : ℝ) / 2 ^ p *
        Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) *
        upwardWeight n (k+p) =
    ((p+1).factorial : ℝ) / 2 ^ (p+1) *
        Real.sqrt (((k + (p+1)).choose (p+1) : ℝ) * ((n - k).choose (p+1) : ℝ)) := by
  have h₁ := Nat.add_one_mul_choose_eq (k+p) p
  have h₁r : ((↑(k+p) : ℝ)+1) * (↑((k+p).choose p) : ℝ) =
      (↑((k+(p+1)).choose (p+1)) : ℝ) * ((p : ℝ)+1) := by
    have e : k+p+1 = k+(p+1) := by omega
    rw [e] at h₁
    exact_mod_cast h₁
  have h₂ := (Nat.choose_succ_right_eq (n-k) p).symm
  have h₂r : (↑((n-k).choose p) : ℝ) * ((n : ℝ) - ↑(k+p)) =
      (↑((n-k).choose (p+1)) : ℝ) * ((p : ℝ)+1) := by
    have e : n-k-p = n-(k+p) := by omega
    rw [e] at h₂
    have h₂c : (↑((n-k).choose p) : ℝ) * (↑(n-(k+p)) : ℝ) =
        (↑((n-k).choose (p+1)) : ℝ) * ((p : ℝ)+1) := by exact_mod_cast h₂
    rwa [Nat.cast_sub (by omega : k+p ≤ n)] at h₂c
  have hrad := rad _ _ _ _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) h₁r h₂r
  unfold upwardWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  calc
    _ = (p.factorial : ℝ) / 2 ^ p / 2 *
        (Real.sqrt (((k+p).choose p : ℝ) * ((n-k).choose p : ℝ)) *
         Real.sqrt (((↑(k+p) : ℝ)+1) * ((n : ℝ) - ↑(k+p)))) := by ring
    _ = _ := by rw [hrad]; ring

lemma inside (n k p : ℕ) (h : k+p ≤ n) :
    (Jone n ^ p) ⟨k, by omega⟩ ⟨k+p, by omega⟩ =
      (p.factorial : ℝ) / 2 ^ p *
        Real.sqrt (((k+p).choose p : ℝ) * ((n-k).choose p : ℝ)) := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    have e : (⟨k+(p+1), by omega⟩ : Fin (n+1)) = ⟨k+p+1, by omega⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    rw [e, step n k p (by omega), ih (by omega)]
    exact arithmetic n k p (by omega)

end OMA.P_oeis_a268759

theorem OMA.solution : type_of% @OMA.S_oeis_a268759.main := by
  intro n k p hk
  by_cases h : k+p ≤ n
  · simpa [outerEntry, h] using OMA.P_oeis_a268759.inside n k p h
  · have e : (n-k).choose p = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [outerEntry, h, e]

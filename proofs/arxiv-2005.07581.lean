import OMAStatements.S_arxiv_2005_07581

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581.main := by
  intro a b C L R ha hb
  have step : ∀ (S T : ℂ) (x y c d : ℝ), ‖T‖ ≤ c → ‖S‖ ≤ C → 0 ≤ x - y →
      ‖T + ((x : ℂ) - (y : ℂ)) * S‖ ≤ c + (x - y) * C := by
    intro S T x y c d hT hS hxy
    have e : ((x : ℂ) - (y : ℂ)) = ((x - y : ℝ) : ℂ) := by push_cast; ring
    calc ‖T + ((x : ℂ) - (y : ℂ)) * S‖ ≤ ‖T‖ + ‖((x : ℂ) - (y : ℂ)) * S‖ := norm_add_le _ _
      _ = ‖T‖ + (x - y) * ‖S‖ := by
          rw [norm_mul, e, Complex.norm_real, Real.norm_of_nonneg hxy]
      _ ≤ c + (x - y) * C := by gcongr
  have fin : ∀ (S T : ℂ) (x c : ℝ), ‖T - (x : ℂ) * S‖ ≤ c → ‖S‖ ≤ C → 0 ≤ x →
      ‖T‖ ≤ c + x * C := by
    intro S T x c hT hS hx
    calc ‖T‖ = ‖(T - (x : ℂ) * S) + (x : ℂ) * S‖ := by ring_nf
      _ ≤ ‖T - (x : ℂ) * S‖ + ‖(x : ℂ) * S‖ := norm_add_le _ _
      _ = ‖T - (x : ℂ) * S‖ + x * ‖S‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
      _ ≤ c + x * C := by gcongr
  constructor
  · intro hdec K1 K2 hL h12 hR
    have key : ∀ j : ℕ, K1 + j ≤ R →
        ‖(∑ k ∈ Finset.Icc K1 (K1 + j), (a k : ℂ) * b k) -
          (a (K1 + j) : ℂ) * ∑ k ∈ Finset.Icc K1 (K1 + j), b k‖ ≤ C * (a K1 - a (K1 + j)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have ih' := ih (by push_cast at hj ⊢; omega)
        have hS := hb K1 (K1 + j) hL (by omega) (by push_cast at hj ⊢; omega)
        have hm := hdec (K1 + j) (by omega) (by push_cast at hj ⊢; omega)
        have e : K1 + ((j + 1 : ℕ) : ℤ) = K1 + j + 1 := by push_cast; ring
        rw [e, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h := step (∑ k ∈ Finset.Icc K1 (K1 + j), b k)
          ((∑ k ∈ Finset.Icc K1 (K1 + j), (a k : ℂ) * b k) -
            (a (K1 + j) : ℂ) * ∑ k ∈ Finset.Icc K1 (K1 + j), b k)
          (a (K1 + j)) (a (K1 + j + 1)) (C * (a K1 - a (K1 + j))) 0 ih' hS (by linarith)
        calc _ = ‖((∑ k ∈ Finset.Icc K1 (K1 + j), (a k : ℂ) * b k) -
              (a (K1 + j) : ℂ) * ∑ k ∈ Finset.Icc K1 (K1 + j), b k) +
              ((a (K1 + j) : ℂ) - (a (K1 + j + 1) : ℂ)) *
                ∑ k ∈ Finset.Icc K1 (K1 + j), b k‖ := by ring_nf
          _ ≤ _ := h
          _ = _ := by ring
    have hj := key (K2 - K1).toNat (by omega)
    rw [show K1 + ((K2 - K1).toNat : ℤ) = K2 by omega] at hj
    have := fin _ _ (a K2) _ hj (hb K1 K2 hL h12 hR) (ha K2 (by omega) hR)
    linarith
  · intro hinc K1 K2 hL h12 hR
    have key : ∀ j : ℕ, L ≤ K2 - j →
        ‖(∑ k ∈ Finset.Icc (K2 - j) K2, (a k : ℂ) * b k) -
          (a (K2 - j) : ℂ) * ∑ k ∈ Finset.Icc (K2 - j) K2, b k‖ ≤ C * (a K2 - a (K2 - j)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have ih' := ih (by push_cast at hj ⊢; omega)
        have hS := hb (K2 - j) K2 (by push_cast at hj ⊢; omega) (by omega) hR
        have hm := hinc (K2 - (j + 1 : ℕ)) (by omega) (by push_cast at hj ⊢; omega)
        have e1 : K2 - ((j + 1 : ℕ) : ℤ) + 1 = K2 - j := by push_cast; ring
        rw [e1] at hm
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (show K2 - ((j + 1 : ℕ) : ℤ) ≤ K2 by omega),
          e1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have h := step (∑ k ∈ Finset.Icc (K2 - j) K2, b k)
          ((∑ k ∈ Finset.Icc (K2 - j) K2, (a k : ℂ) * b k) -
            (a (K2 - j) : ℂ) * ∑ k ∈ Finset.Icc (K2 - j) K2, b k)
          (a (K2 - j)) (a (K2 - ((j + 1 : ℕ) : ℤ))) (C * (a K2 - a (K2 - j))) 0 ih' hS
          (by linarith)
        calc _ = ‖((∑ k ∈ Finset.Icc (K2 - j) K2, (a k : ℂ) * b k) -
              (a (K2 - j) : ℂ) * ∑ k ∈ Finset.Icc (K2 - j) K2, b k) +
              ((a (K2 - j) : ℂ) - (a (K2 - ((j + 1 : ℕ) : ℤ)) : ℂ)) *
                ∑ k ∈ Finset.Icc (K2 - j) K2, b k‖ := by ring_nf
          _ ≤ _ := h
          _ = _ := by ring
    have hj := key (K2 - K1).toNat (by omega)
    rw [show K2 - ((K2 - K1).toNat : ℤ) = K1 by omega] at hj
    have := fin _ _ (a K1) _ hj (hb K1 K2 hL h12 hR) (ha K1 hL (by omega))
    linarith

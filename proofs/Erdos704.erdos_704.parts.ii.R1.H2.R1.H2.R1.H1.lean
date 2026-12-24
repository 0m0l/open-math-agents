import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1

-- Step Erdos704.erdos_704.parts.ii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos704.erdos_704.parts.ii.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- H1 := let colors := fun k : ℕ => ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)   (∀ k : ℕ, 1 ≤ colors k) ∧ Monotone colors

namespace OMA.P704


/-- Grid coloring: cubes of side `1/(n+1)`, coordinates of the cube index taken mod `n+3`. -/
theorem grid (n : ℕ) : (Erdos704.unitDistanceGraph n).Colorable
    (Fintype.card (Fin n → ZMod (n + 3))) := by
  set s : ℝ := (n : ℝ) + 1 with hs
  have hs0 : 0 < s := by positivity
  refine SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk
    (fun x i => ((⌊s * x i⌋ : ℤ) : ZMod (n + 3))) ?_)
  intro x y hxy hc
  have hd : dist x y = 1 := hxy
  have hsum : ∑ i, (x i - y i) ^ 2 = 1 := by
    have := EuclideanSpace.dist_sq_eq x y
    rw [hd] at this
    simpa [Real.dist_eq, sq_abs] using this.symm
  have hlo : ∀ i, (⌊s * x i⌋ : ℝ) - ⌊s * y i⌋ - 1 < s * (x i - y i) := by
    intro i
    have h1 := Int.floor_le (s * x i)
    have h2 := Int.lt_floor_add_one (s * y i)
    nlinarith
  have hhi : ∀ i, s * (x i - y i) < (⌊s * x i⌋ : ℝ) - ⌊s * y i⌋ + 1 := by
    intro i
    have h1 := Int.lt_floor_add_one (s * x i)
    have h2 := Int.floor_le (s * y i)
    nlinarith
  by_cases hall : ∀ i, ⌊s * x i⌋ = ⌊s * y i⌋
  · have hle : ∀ i ∈ Finset.univ, (s * (x i - y i)) ^ 2 ≤ 1 := by
      intro i _
      have a := hlo i
      have b := hhi i
      rw [hall i] at a b
      have : |s * (x i - y i)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (s * (x i - y i)), sq_abs (s * (x i - y i))]
    have h := Finset.sum_le_sum hle
    simp only [mul_pow, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    nlinarith
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hci := congrFun hc i
    have hdvd : ((n + 3 : ℕ) : ℤ) ∣ ⌊s * x i⌋ - ⌊s * y i⌋ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hci.symm
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      rintro rfl
      apply hi
      omega
    have hbig : 1 < (x i - y i) ^ 2 := by
      rcases lt_or_gt_of_ne hq0 with h | h
      · have : ⌊s * x i⌋ - ⌊s * y i⌋ ≤ -((n : ℤ) + 3) := by push_cast at hq; nlinarith
        have : ((⌊s * x i⌋ : ℤ) : ℝ) - ⌊s * y i⌋ ≤ -((n : ℝ) + 3) := by exact_mod_cast this
        have := hhi i
        have : x i - y i < -1 := by nlinarith
        nlinarith
      · have : (n : ℤ) + 3 ≤ ⌊s * x i⌋ - ⌊s * y i⌋ := by push_cast at hq; nlinarith
        have : (n : ℝ) + 3 ≤ ((⌊s * x i⌋ : ℤ) : ℝ) - ⌊s * y i⌋ := by exact_mod_cast this
        have := hlo i
        have : 1 < x i - y i := by nlinarith
        nlinarith
    have := Finset.single_le_sum (f := fun j => (x j - y j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simp only at this
    linarith

theorem ne_top (n : ℕ) : (Erdos704.unitDistanceGraph n).chromaticNumber ≠ ⊤ :=
  ((grid n).chromaticNumber_le.trans_lt (ENat.natCast_lt_top _)).ne

/-- Zero padding is a graph homomorphism. -/
def pad (a c : ℕ) : Erdos704.unitDistanceGraph a →g Erdos704.unitDistanceGraph (a + c) where
  toFun x := WithLp.toLp 2 (Fin.append (fun i => x i) (0 : Fin c → ℝ))
  map_rel' := by
    intro x y h
    have hd : dist x y = 1 := h
    show dist _ _ = 1
    have h2 := EuclideanSpace.dist_sq_eq x y
    rw [hd] at h2
    have h3 := EuclideanSpace.dist_sq_eq
      (WithLp.toLp 2 (Fin.append (fun i => x i) (0 : Fin c → ℝ)) : EuclideanSpace ℝ (Fin (a + c)))
      (WithLp.toLp 2 (Fin.append (fun i => y i) (0 : Fin c → ℝ)))
    rw [Fin.sum_univ_add] at h3
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, dist_self] at h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero] at h3
    rw [← h2] at h3
    have := dist_nonneg (x := (WithLp.toLp 2 (Fin.append (fun i => x i) (0 : Fin c → ℝ)) :
      EuclideanSpace ℝ (Fin (a + c)))) (y := WithLp.toLp 2 (Fin.append (fun i => y i) 0))
    nlinarith [sq_nonneg (dist (WithLp.toLp 2 (Fin.append (fun i => x i) (0 : Fin c → ℝ)) :
      EuclideanSpace ℝ (Fin (a + c))) (WithLp.toLp 2 (Fin.append (fun i => y i) 0)) - 1)]

theorem mono (a b : ℕ) (h : a ≤ b) :
    (Erdos704.unitDistanceGraph a).chromaticNumber.toNat ≤
      (Erdos704.unitDistanceGraph b).chromaticNumber.toNat := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_mono_of_hom (pad a c)) (ne_top _)

theorem pos (n : ℕ) : 1 ≤ (Erdos704.unitDistanceGraph n).chromaticNumber.toNat := by
  have hp := (grid n).chromaticNumber_pos
  have hne := ne_top n
  lift (Erdos704.unitDistanceGraph n).chromaticNumber to ℕ using hne with k hk
  simp only [ENat.toNat_natCast]
  exact_mod_cast hp

end OMA.P704

theorem OMA.solution : OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1.H1
  intro colors
  refine ⟨fun k => ?_, fun a b hab => ?_⟩
  · show (1 : ℝ) ≤ ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)
    exact_mod_cast OMA.P704.pos (k ^ 2)
  · show ((Erdos704.unitDistanceGraph (a ^ 2)).chromaticNumber.toNat : ℝ) ≤
      ((Erdos704.unitDistanceGraph (b ^ 2)).chromaticNumber.toNat : ℝ)
    exact_mod_cast OMA.P704.mono (a ^ 2) (b ^ 2) (Nat.pow_le_pow_left hab 2)

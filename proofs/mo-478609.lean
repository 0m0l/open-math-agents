import OMAStatements.S_mo_478609

-- Credit: @idontlikefruit
open OMA.S_mo_478609

private lemma grid_eq (N i j : ℕ) : gridDist N i j = (Nat.dist i j : ℝ) / N := by
  unfold gridDist
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma mesh_cover {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 1/2 < a) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i : ℕ, i ≤ N ∧ dist x ((i : ℝ) / N) < a / N := by
  intro x hx
  let z := round (x * N)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have mono : Monotone (round : ℝ → ℤ) := fun x y h => by
    simpa only [round_eq] using Int.floor_mono (add_le_add_left h (1 / 2))
  have hz0 : (0 : ℤ) ≤ z := by simpa [z] using mono (mul_nonneg hx.1 hn.le)
  have hzN : z ≤ (N : ℤ) := by
    simpa [z] using mono (mul_le_mul_of_nonneg_right hx.2 hn.le)
  refine ⟨z.toNat, by omega, ?_⟩
  have hcast : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz0
  rw [Real.dist_eq, hcast, sub_div' hn.ne', abs_div, abs_of_pos hn]
  exact (div_lt_div_iff_of_pos_right hn).mpr ((abs_sub_round _).trans_lt ha)

theorem OMA.solution : type_of% @OMA.S_mo_478609.main := by
  intro k hk
  let t : ℝ := 1 / (k+1 : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 1 < k + 1 by omega)
  let a := 1 / (2-t)
  have hs : 0 < 2-t := by linarith
  have ha : 1/2 < a := by dsimp [a]; apply (div_lt_div_iff₀ (by norm_num) hs).mpr; linarith
  have ha1 : a < 1 := by dsimp [a]; rw [div_lt_one hs]; linarith
  have ha0 : 0 < a := by linarith
  refine ⟨2*a, by linarith, ?_⟩
  intro N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let δ := a / N
  have hd : 0 < δ := div_pos ha0 hn
  have hscale : δ * N = a := div_mul_cancel₀ _ hn.ne'
  have hround (i j : ℕ) (hij : i ≠ j) (close : gridDist N i j ≤ k*δ) :
      (⌈gridDist N i j / δ⌉₊ : ℝ) = 2 * Nat.dist i j := by
    let m := Nat.dist i j
    have hm : 0 < m := Nat.dist_pos_of_ne hij
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmk : (m : ℝ) ≤ k := by
      rw [grid_eq, div_le_iff₀ hn] at close
      change (m : ℝ) ≤ _ at close
      have : (k : ℝ) * a ≤ k := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr ha1.le)]
      rw [mul_assoc, hscale] at close
      exact close.trans this
    have hmt : (m : ℝ)*t < 1 := by
      dsimp only [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have ratio : gridDist N i j / δ = m*(2-t) := by
      rw [grid_eq]; change (m:ℝ)/N / (a/N) = _
      dsimp [a]; field_simp
    rw [ratio]
    have hc : ⌈(m : ℝ)*(2-t)⌉₊ = 2*m := by
      apply (Nat.ceil_eq_iff (by omega)).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      constructor <;> nlinarith [mul_nonneg hm'.le ht.le]
    exact_mod_cast hc
  have sep (i j : ℕ) (hne : i ≠ j) : δ < gridDist N i j := by
    rw [grid_eq]; apply (div_lt_div_iff_of_pos_right hn).mpr
    have hm : 1 ≤ Nat.dist i j := Nat.dist_pos_of_ne hne
    exact ha1.trans_le (by exact_mod_cast hm)
  refine ⟨δ, hd, (div_le_div_iff_of_pos_right hn).mpr ha1.le,
    fun i j _ _ h => sep i j h, mesh_cover hN ha, ?_, ?_⟩
  · have adj : ∀ i : ℕ, i ≤ N → Walk k N δ i N ((N-i : ℝ)*2*δ) := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => simpa using (Walk.nil (k:=k) (δ:=δ) N (le_refl N))
      | of_succ i hi ih =>
        have hm : Nat.dist i (i+1) = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
        have hc : gridDist N i (i+1) ≤ k*δ := by
          rw [grid_eq, hm, Nat.cast_one, div_le_iff₀ hn, mul_assoc, hscale]
          have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [mul_nonneg (sub_nonneg.mpr hk') ha0.le]
        have hwalk := Walk.step (by omega : i ≤ N) (by omega : i+1 ≤ N) (by omega : i ≠ i+1) hc ih
        rw [hround _ _ (by omega) hc, hm, Nat.cast_one] at hwalk
        convert hwalk using 1
        push_cast
        ring
    have h := adj 0 (Nat.zero_le N)
    convert h using 1
    push_cast
    nlinarith [hscale]
  · intro w hw
    have lower {i j : ℕ} {w : ℝ} (h : Walk k N δ i j w) : (Nat.dist i j : ℝ)*2*δ ≤ w := by
      induction h with
      | nil i _ => simp
      | @step i j l w _ _ hne hc _ ih =>
        rw [hround i j hne hc]
        have tri : (Nat.dist i l : ℝ) ≤ Nat.dist i j + Nat.dist j l := by
          exact_mod_cast Nat.dist.triangle_inequality i j l
        nlinarith [mul_nonneg (sub_nonneg.mpr tri) hd.le]
    have h := lower hw
    rw [Nat.dist_zero_left] at h
    nlinarith [hscale]

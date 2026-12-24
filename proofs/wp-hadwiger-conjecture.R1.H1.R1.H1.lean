import OMAReductions.R_wp_hadwiger_conjecture_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `wp-hadwiger-conjecture.R1.H1.R1.H1`

We prove that every planar parallelogram `K = f '' [0, 1]²` (`f : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)`)
is covered by `4` smaller positive homothets and cannot be covered by `3`:
1. **Affine invariance**: for any `f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)`, `CoveredBy K m` implies
   `CoveredBy (f '' K) m` (pushing `s • x + v` to `s • f x + (f.linear v + (1 - s) • f 0)`).
2. **4-covering of the unit square**: the four `3 / 4`-scaled copies shifted by `(0, 0)`,
   `(1 / 4, 0)`, `(0, 1 / 4)`, `(1 / 4, 1 / 4)` cover `[0, 1]²`.
3. **Obstruction to 3-covering of the unit square**: by pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`),
   any 3 homothets covering the 4 corners of `[0, 1]²` must place two distinct corners in the
   same homothet `s • [0, 1]² + v` (`0 < s < 1`). On a coordinate where those two corners differ
   (`0` vs `1`), `|c₁ j - c₂ j| = 1` contradicts `s * |x₁ j - x₂ j| ≤ s < 1`.
-/

private lemma coveredBy_affineEquiv {n m : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) (h : OMA.S_wp_hadwiger_conjecture.CoveredBy K m) :
    OMA.S_wp_hadwiger_conjecture.CoveredBy (f '' K) m := by
  rcases h with ⟨s, v, hs, hsub⟩
  have hlin : ∀ y : Fin n → ℝ, f y = f.linear y + f 0 := by
    intro y
    have hm := f.map_vadd (0 : Fin n → ℝ) y
    simp only [vadd_eq_add, add_zero] at hm
    exact hm
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rcases Set.mem_iUnion.mp (hsub hx) with ⟨i, z, hz, hxz⟩
  refine Set.mem_iUnion.mpr ⟨i, f z, ⟨z, hz, rfl⟩, ?_⟩
  rw [← hxz, hlin (s i • z + v i), hlin z, map_add, map_smul]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coveredBy_unitSquare_four :
    OMA.S_wp_hadwiger_conjecture.CoveredBy {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} 4 := by
  let v : Fin 4 → Fin 2 → ℝ := fun k =>
    match k with
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun j => if j = 0 then 1 / 4 else 0
    | ⟨2, _⟩ => fun j => if j = 0 then 0 else 1 / 4
    | _ => fun _ => 1 / 4
  refine ⟨fun _ => 3 / 4, v, fun _ => by norm_num, ?_⟩
  intro y hy
  rcases hy 0 with ⟨hy0_lo, hy0_hi⟩
  rcases hy 1 with ⟨hy1_lo, hy1_hi⟩
  by_cases h0 : y 0 ≤ 1 / 2
  · by_cases h1 : y 1 ≤ 1 / 2
    · refine Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, fun j => (4 / 3 : ℝ) * y j, ?_, ?_⟩
      · intro j
        fin_cases j
        · change 0 ≤ (4 / 3 : ℝ) * y 0 ∧ (4 / 3 : ℝ) * y 0 ≤ 1
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (4 / 3 : ℝ) * y 1 ∧ (4 / 3 : ℝ) * y 1 ≤ 1
          exact ⟨by linarith, by linarith⟩
      · ext j
        fin_cases j
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * y 0) + 0 = y 0
          ring
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * y 1) + 0 = y 1
          ring
    · refine Set.mem_iUnion.mpr
        ⟨⟨2, by decide⟩, fun j => if j = 0 then (4 / 3 : ℝ) * y 0 else (4 / 3 : ℝ) * (y 1 - 1 / 4),
          ?_, ?_⟩
      · intro j
        fin_cases j
        · change 0 ≤ (4 / 3 : ℝ) * y 0 ∧ (4 / 3 : ℝ) * y 0 ≤ 1
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (4 / 3 : ℝ) * (y 1 - 1 / 4) ∧ (4 / 3 : ℝ) * (y 1 - 1 / 4) ≤ 1
          exact ⟨by linarith, by linarith⟩
      · ext j
        fin_cases j
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * y 0) + 0 = y 0
          ring
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (y 1 - 1 / 4)) + 1 / 4 = y 1
          ring
  · by_cases h1 : y 1 ≤ 1 / 2
    · refine Set.mem_iUnion.mpr
        ⟨⟨1, by decide⟩, fun j => if j = 0 then (4 / 3 : ℝ) * (y 0 - 1 / 4) else (4 / 3 : ℝ) * y 1,
          ?_, ?_⟩
      · intro j
        fin_cases j
        · change 0 ≤ (4 / 3 : ℝ) * (y 0 - 1 / 4) ∧ (4 / 3 : ℝ) * (y 0 - 1 / 4) ≤ 1
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (4 / 3 : ℝ) * y 1 ∧ (4 / 3 : ℝ) * y 1 ≤ 1
          exact ⟨by linarith, by linarith⟩
      · ext j
        fin_cases j
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (y 0 - 1 / 4)) + 1 / 4 = y 0
          ring
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * y 1) + 0 = y 1
          ring
    · refine Set.mem_iUnion.mpr
        ⟨⟨3, by decide⟩, fun j => (4 / 3 : ℝ) * (y j - 1 / 4), ?_, ?_⟩
      · intro j
        fin_cases j
        · change 0 ≤ (4 / 3 : ℝ) * (y 0 - 1 / 4) ∧ (4 / 3 : ℝ) * (y 0 - 1 / 4) ≤ 1
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (4 / 3 : ℝ) * (y 1 - 1 / 4) ∧ (4 / 3 : ℝ) * (y 1 - 1 / 4) ≤ 1
          exact ⟨by linarith, by linarith⟩
      · ext j
        fin_cases j
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (y 0 - 1 / 4)) + 1 / 4 = y 0
          ring
        · change (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (y 1 - 1 / 4)) + 1 / 4 = y 1
          ring

private lemma not_coveredBy_unitSquare_three :
    ¬ OMA.S_wp_hadwiger_conjecture.CoveredBy {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} 3 := by
  classical
  rintro ⟨s, v, hs, hsub⟩
  let Q : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let corner : Fin 4 → Fin 2 → ℝ := fun k j =>
    if j = 0 then (if k.1 % 2 = 0 then 0 else 1)
    else (if k.1 < 2 then 0 else 1)
  have hcorner : ∀ k : Fin 4, corner k ∈ Q := by
    intro k j
    dsimp only [corner]
    split_ifs <;> norm_num
  have hcov : ∀ k : Fin 4, ∃ i : Fin 3, corner k ∈ (fun x => s i • x + v i) '' Q :=
    fun k => Set.mem_iUnion.mp (hsub (hcorner k))
  choose idx hidx using hcov
  obtain ⟨k₁, k₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt idx (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
  rcases hidx k₁ with ⟨x₁, hx₁, hfx₁⟩
  rcases hidx k₂ with ⟨x₂, hx₂, hfx₂⟩
  rw [heq] at hfx₁
  let i : Fin 3 := idx k₂
  have hsi : 0 < s i ∧ s i < 1 := hs i
  have hdiff : ∃ j : Fin 2,
      (corner k₁ j = 0 ∧ corner k₂ j = 1) ∨ (corner k₁ j = 1 ∧ corner k₂ j = 0) := by
    by_cases hm : k₁.1 % 2 = k₂.1 % 2
    · refine ⟨1, ?_⟩
      have hne_val : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      have hk1 : k₁.1 < 4 := k₁.2
      have hk2 : k₂.1 < 4 := k₂.2
      by_cases h1lt : k₁.1 < 2
      · left
        have h2ge : ¬ k₂.1 < 2 := by omega
        dsimp only [corner]
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos h1lt, if_neg h2ge]
        exact ⟨rfl, rfl⟩
      · right
        have h2lt : k₂.1 < 2 := by omega
        dsimp only [corner]
        rw [if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg h1lt, if_pos h2lt]
        exact ⟨rfl, rfl⟩
    · refine ⟨0, ?_⟩
      by_cases h1m : k₁.1 % 2 = 0
      · left
        have h2m : k₂.1 % 2 ≠ 0 := by omega
        dsimp only [corner]
        rw [if_pos rfl, if_pos h1m, if_neg h2m]
        exact ⟨rfl, rfl⟩
      · right
        have h2m : k₂.1 % 2 = 0 := by omega
        dsimp only [corner]
        rw [if_pos rfl, if_neg h1m, if_pos h2m]
        exact ⟨rfl, rfl⟩
  obtain ⟨j, hj⟩ := hdiff
  have e1 := congrFun hfx₁ j
  have e2 := congrFun hfx₂ j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  have hx1j : 0 ≤ x₁ j ∧ x₁ j ≤ 1 := hx₁ j
  have hx2j : 0 ≤ x₂ j ∧ x₂ j ≤ 1 := hx₂ j
  rcases hj with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> nlinarith

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H1_R1.H1 := by
  rintro K ⟨f, rfl⟩
  constructor
  · exact coveredBy_affineEquiv f _ coveredBy_unitSquare_four
  · intro h3
    apply not_coveredBy_unitSquare_three
    have hback := coveredBy_affineEquiv f.symm _ h3
    have himg : f.symm '' (f '' {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) =
        {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
      rw [← Set.image_comp]
      have hcomp_id : (⇑f.symm ∘ ⇑f) = id := funext (fun x => f.symm_apply_apply x)
      rw [hcomp_id, Set.image_id]
    rwa [himg] at hback

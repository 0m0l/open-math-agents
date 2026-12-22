import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path

namespace TriBilliard

/-- The canonical triangle `(0, 0)`, `(1, 0)`, `(x, y)` (the reduction's normal form). -/
noncomputable def canon (x y : ℝ) : Fin 3 → Plane :=
  ![WithLp.toLp 2 (![0, 0] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ),
    WithLp.toLp 2 (![x, y] : Fin 2 → ℝ)]

namespace CodexW14859

noncomputable def pt (a b : ℝ) : Plane := WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem inner_coords (u w : Plane) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    mul_comm]

theorem cycle (v p : Fin 3 → Plane)
    (hm : ∀ j, p j ∈ openSegment ℝ (sideEnds v j).1 (sideEnds v j).2)
    (hr : ∀ j : Fin 3, ∃ t : ℝ, 0 < t ∧
      p (j + 2) - p (j + 1) = t • reflectDir
        ((sideEnds v (j + 1)).2 - (sideEnds v (j + 1)).1)
        (p (j + 1) - p j)) : HasPeriodicBilliardPath v := by
  let s : ℕ → Fin 3 := fun i => ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  have hs1 : ∀ i, s (i + 1) = s i + 1 := by
    intro i
    apply Fin.ext
    change (i + 1) % 3 = (i % 3 + 1) % 3
    omega
  have hs2 : ∀ i, s (i + 2) = s i + 2 := by
    intro i
    apply Fin.ext
    change (i + 2) % 3 = (i % 3 + 2) % 3
    omega
  have hs3 : ∀ i, s (i + 3) = s i := by
    intro i
    apply Fin.ext
    simp [s]
  refine ⟨3, (fun i => p (s i)), s, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [hs3, and_self]
  · intro i
    exact hm _
  · intro i
    have hn : ∀ j : Fin 3, j + 1 ≠ j := by decide
    rw [hs1]
    exact hn _
  · intro i
    simpa only [hs2 i, hs1 i] using hr (s i)

end CodexW14859

/-- Fagnano: an acute canonical triangle has the orthic triangle as a period-3 billiard path. -/
theorem fagnano_canon (x y : ℝ) (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hacute : x < x ^ 2 + y ^ 2) : HasPeriodicBilliardPath (canon x y) := by
  let E : ℝ := x ^ 2 + y ^ 2
  let D : ℝ := (1 - x) ^ 2 + y ^ 2
  let H : ℝ := x ^ 2 + y ^ 2 - x
  have hE : 0 < E := by dsimp [E]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 < H := sub_pos.mpr hacute
  have hX : 0 < 1 - x := sub_pos.mpr hx1
  have hEn : E ≠ 0 := ne_of_gt hE
  have hDn : D ≠ 0 := ne_of_gt hD
  have hDn' : (x - 1) ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hHn : H ≠ 0 := ne_of_gt hH
  have hXn : 1 - x ≠ 0 := ne_of_gt hX
  have hxn : x ≠ 0 := ne_of_gt hx
  let A := CodexW14859.pt (y ^ 2 / D) ((1 - x) * y / D)
  let B := CodexW14859.pt (x ^ 2 / E) (x * y / E)
  let C := CodexW14859.pt x 0
  let p : Fin 3 → Plane := ![A, B, C]
  apply CodexW14859.cycle (canon x y) p
  · intro j
    fin_cases j
    · change A ∈ openSegment ℝ (CodexW14859.pt 1 0) (CodexW14859.pt x y)
      have ht : (1 - x) / D < 1 := by
        apply (div_lt_one hD).2
        dsimp [D]
        nlinarith
      refine ⟨1 - (1 - x) / D, (1 - x) / D, sub_pos.mpr ht,
        div_pos hX hD, by ring, ?_⟩
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp
        dsimp [D]
        ring
      · ring
    · change B ∈ openSegment ℝ (CodexW14859.pt x y) (CodexW14859.pt 0 0)
      have ht : x / E < 1 := (div_lt_one hE).2 hacute
      refine ⟨x / E, 1 - x / E, div_pos hx hE, sub_pos.mpr ht, by ring, ?_⟩
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [B, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    · change C ∈ openSegment ℝ (CodexW14859.pt 0 0) (CodexW14859.pt 1 0)
      refine ⟨1 - x, x, hX, hx, by ring, ?_⟩
      apply PiLp.ext
      intro k
      fin_cases k <;> simp [C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · intro j
    fin_cases j
    · refine ⟨x * D / H, div_pos (mul_pos hx hD) hH, ?_⟩
      change C - B = (x * D / H) • reflectDir
        (CodexW14859.pt 0 0 - CodexW14859.pt x y) (B - A)
      apply PiLp.ext
      intro k
      fin_cases k <;>
        simp only [reflectDir, CodexW14859.inner_coords, A, B, C,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          CodexW14859.pt_zero, CodexW14859.pt_one]
      all_goals
        simp only [sub_zero, zero_sub, mul_zero, zero_mul, one_mul, mul_one,
          add_zero, zero_add, neg_mul_neg, ← pow_two]
      all_goals
        dsimp [E, D, H] at *
        field_simp <;> ring
    · refine ⟨(1 - x) * E / (x * D),
        div_pos (mul_pos hX hE) (mul_pos hx hD), ?_⟩
      change A - C = ((1 - x) * E / (x * D)) • reflectDir
        (CodexW14859.pt 1 0 - CodexW14859.pt 0 0) (C - B)
      apply PiLp.ext
      intro k
      fin_cases k <;>
        simp only [reflectDir, CodexW14859.inner_coords, A, B, C,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          CodexW14859.pt_zero, CodexW14859.pt_one]
      all_goals
        simp only [sub_zero, zero_sub, mul_zero, zero_mul, one_mul, mul_one,
          add_zero, zero_add, neg_mul_neg, ← pow_two]
      all_goals
        dsimp [E, D, H] at *
        field_simp <;> ring
    · refine ⟨H / ((1 - x) * E), div_pos hH (mul_pos hX hE), ?_⟩
      change B - A = (H / ((1 - x) * E)) • reflectDir
        (CodexW14859.pt x y - CodexW14859.pt 1 0) (A - C)
      apply PiLp.ext
      intro k
      fin_cases k <;>
        simp only [reflectDir, CodexW14859.inner_coords, A, B, C,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          CodexW14859.pt_zero, CodexW14859.pt_one]
      all_goals
        simp only [sub_zero, zero_sub, mul_zero, zero_mul, one_mul, mul_one,
          add_zero, zero_add, neg_mul_neg, ← pow_two]
      all_goals
        dsimp [E, D, H] at *
        field_simp <;> ring


namespace CodexW86956

theorem side_indices (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (σ (j + 1) = σ j + 1 ∧ σ (j + 2) = σ j + 2) ∨
    (σ (j + 1) = σ j + 2 ∧ σ (j + 2) = σ j + 1) := by
  have hd : ∀ j : Fin 3, j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by
    decide
  have hc : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
    decide
  exact hc (σ j) (σ (j + 1)) (σ (j + 2))
    (fun h => (hd j).1 (σ.injective h))
    (fun h => (hd j).2.1 (σ.injective h))
    (fun h => (hd j).2.2 (σ.injective h))

theorem reflect_neg (u w : Plane) : reflectDir (-u) w = reflectDir u w := by
  simp [reflectDir, inner_neg_left, inner_neg_right, mul_neg, neg_div]

end CodexW86956

/-- Relabelling the vertices does not change the existence of a periodic billiard path. -/
theorem perm_invariant (v : Fin 3 → Plane) (σ : Equiv.Perm (Fin 3))
    (h : HasPeriodicBilliardPath (v ∘ σ)) : HasPeriodicBilliardPath v := by
  have hs (j : Fin 3) :
      openSegment ℝ (sideEnds (v ∘ σ) j).1 (sideEnds (v ∘ σ) j).2 =
        openSegment ℝ (sideEnds v (σ j)).1 (sideEnds v (σ j)).2 := by
    rcases CodexW86956.side_indices σ j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [sideEnds, Function.comp_apply, h₁, h₂]
    · simpa [sideEnds, Function.comp_apply, h₁, h₂] using
        (openSegment_symm ℝ (v (σ j + 2)) (v (σ j + 1)))
  have hr (j : Fin 3) (w : Plane) :
      reflectDir ((sideEnds (v ∘ σ) j).2 - (sideEnds (v ∘ σ) j).1) w =
        reflectDir ((sideEnds v (σ j)).2 - (sideEnds v (σ j)).1) w := by
    rcases CodexW86956.side_indices σ j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [sideEnds, Function.comp_apply, h₁, h₂]
    · simpa [sideEnds, Function.comp_apply, h₁, h₂, neg_sub] using
        (CodexW86956.reflect_neg (v (σ j + 2) - v (σ j + 1)) w)
  rcases h with ⟨k, q, s, hk, hp, hq, hn, hb⟩
  refine ⟨k, q, fun i => σ (s i), hk, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hp i).1, congrArg σ (hp i).2⟩
  · intro i
    rw [← hs (s i)]
    exact hq i
  · intro i he
    exact hn i (σ.injective he)
  · intro i
    rcases hb i with ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    rw [hr] at he
    exact he

/-- A similarity `p ↦ M p + p₀` (`M` linear, scaling inner products by `c² > 0`) maps periodic
billiard paths to periodic billiard paths. -/
theorem similarity_map (w : Fin 3 → Plane) (M : Plane →ₗ[ℝ] Plane) (c : ℝ) (hc : 0 < c)
    (hM : ∀ u u' : Plane, inner ℝ (M u) (M u') = c ^ 2 * inner ℝ u u') (p₀ : Plane)
    (h : HasPeriodicBilliardPath w) : HasPeriodicBilliardPath (fun j => M (w j) + p₀) := by
  have hscale : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hreflect (u z : Plane) : reflectDir (M u) (M z) = M (reflectDir u z) := by
    unfold reflectDir
    rw [hM, hM, map_sub, map_smul]
    congr 1
    congr 1
    rw [mul_left_comm 2 (c ^ 2), mul_div_mul_left _ _ hscale]
  have hdiff (a b : Plane) : (M a + p₀) - (M b + p₀) = M (a - b) := by
    rw [map_sub]
    abel
  rcases h with ⟨k, q, s, hk, hperiod, hside, hnext, hlaw⟩
  refine ⟨k, (fun i => M (q i) + p₀), s, hk, ?_, ?_, hnext, ?_⟩
  · intro i
    exact ⟨congrArg (fun z => M z + p₀) (hperiod i).1, (hperiod i).2⟩
  · intro i
    rcases hside i with ⟨a, b, ha, hb, hab, hq⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    change a • (M (w (s i + 1)) + p₀) + b • (M (w (s i + 2)) + p₀) =
      M (q i) + p₀
    change a • w (s i + 1) + b • w (s i + 2) = q i at hq
    rw [← hq, map_add, map_smul, map_smul, smul_add, smul_add]
    calc
      a • M (w (s i + 1)) + a • p₀ + (b • M (w (s i + 2)) + b • p₀) =
          (a • M (w (s i + 1)) + b • M (w (s i + 2))) + (a + b) • p₀ := by
            rw [add_smul]
            abel
      _ = _ := by rw [hab, one_smul]
  · intro i
    rcases hlaw i with ⟨t, ht, heq⟩
    refine ⟨t, ht, ?_⟩
    change (M (q (i + 2)) + p₀) - (M (q (i + 1)) + p₀) =
      t • reflectDir
        ((M (w (s (i + 1) + 2)) + p₀) - (M (w (s (i + 1) + 1)) + p₀))
        ((M (q (i + 1)) + p₀) - (M (q i) + p₀))
    rw [hdiff, hdiff, hdiff, hreflect, ← map_smul]
    exact congrArg M heq

namespace CodexW8877

def sqLen (p q : Plane) : ℝ := (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2

theorem sqLen_comm (p q : Plane) : sqLen p q = sqLen q p := by
  unfold sqLen
  ring

theorem inner_coord (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  <;> ring

theorem cross_ne (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) :
    (v 1 0 - v 0 0) * (v 2 1 - v 0 1) -
      (v 1 1 - v 0 1) * (v 2 0 - v 0 0) ≠ 0 := by
  intro h
  have hc (r : Fin 2) : ∀ j : Fin 3,
      (![v 1 r - v 2 r, v 2 r - v 0 r, v 0 r - v 1 r] : Fin 3 → ℝ) j = 0 := by
    intro j
    refine (affineIndependent_iff.mp hv) Finset.univ _ ?_ ?_ j (Finset.mem_univ j)
    · simp [Fin.sum_univ_three]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      apply PiLp.ext
      intro i
      fin_cases r <;> fin_cases i <;>
        simp [PiLp.add_apply, PiLp.smul_apply] <;> nlinarith [h]
  have h01 : v 0 = v 1 := by
    apply PiLp.ext
    intro i
    have hi := hc i 2
    simpa using sub_eq_zero.mp hi
  have he := hv.injective h01
  exact (by decide : (0 : Fin 3) ≠ 1) he

theorem ordered (v : Fin 3 → Plane) :
    ∃ σ : Equiv.Perm (Fin 3),
      sqLen (v (σ 0)) (v (σ 2)) ≤ sqLen (v (σ 1)) (v (σ 2)) ∧
      sqLen (v (σ 1)) (v (σ 2)) ≤ sqLen (v (σ 0)) (v (σ 1)) := by
  let a := sqLen (v 0) (v 1)
  let b := sqLen (v 0) (v 2)
  let c := sqLen (v 1) (v 2)
  have hab := le_total a b
  have hac := le_total a c
  have hbc := le_total b c
  rcases hab with hab | hab <;> rcases hac with hac | hac <;>
    rcases hbc with hbc | hbc
  · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_⟩
    simp [Equiv.trans_apply, Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.swap 1 2, ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.swap 1 2, ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.swap 0 2, ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.swap 0 2, ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.refl _, ?_⟩
    simp [sqLen, a, b, c] at *
    constructor <;> nlinarith
  · refine ⟨Equiv.swap 0 1, ?_⟩
    simp [Equiv.swap_apply_def, sqLen, a, b, c] at *
    constructor <;> nlinarith

noncomputable def frame (a b t : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun u := WithLp.toLp 2 ![a * u 0 - t * b * u 1, b * u 0 + t * a * u 1]
  map_add' u w := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring

theorem frame_inner (a b t : ℝ) (ht : t ^ 2 = 1) (u w : Plane) :
    inner ℝ (frame a b t u) (frame a b t w) =
      (a ^ 2 + b ^ 2) * inner ℝ u w := by
  simp [inner_coord, frame]
  ring_nf
  simp [ht]

theorem build (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v)
    (hshort : sqLen (v 0) (v 2) ≤ sqLen (v 1) (v 2))
    (hlong : sqLen (v 1) (v 2) ≤ sqLen (v 0) (v 1)) :
    ∃ (M : Plane →ₗ[ℝ] Plane) (c : ℝ) (p₀ : Plane) (x y : ℝ),
      0 < c ∧ (∀ u u' : Plane, inner ℝ (M u) (M u') = c ^ 2 * inner ℝ u u') ∧
      0 < x ∧ x ≤ 1 / 2 ∧ 0 < y ∧ ∀ j, v j = M (canon x y j) + p₀ := by
  let a := v 1 0 - v 0 0
  let b := v 1 1 - v 0 1
  let d := v 2 0 - v 0 0
  let e := v 2 1 - v 0 1
  let S := a ^ 2 + b ^ 2
  let D := a * e - b * d
  have hD : D ≠ 0 := cross_ne v hv
  have hS : 0 < S := by
    dsimp [S]
    by_contra h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact hD (by simp [D, ha, hb])
  have hde : 0 < d ^ 2 + e ^ 2 := by
    by_contra h
    have hd : d = 0 := by nlinarith [sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg d]
    exact hD (by simp [D, hd, he])
  have hshort' : d ^ 2 + e ^ 2 ≤ (d - a) ^ 2 + (e - b) ^ 2 := by
    dsimp [a, b, d, e]
    simpa [sqLen, sub_sub_sub_cancel_right] using hshort
  have hlong' : (d - a) ^ 2 + (e - b) ^ 2 ≤ S := by
    dsimp [a, b, d, e, S]
    simpa [sqLen, sub_sub_sub_cancel_right] using hlong
  obtain ⟨t, ht, htD⟩ : ∃ t : ℝ, t ^ 2 = 1 ∧ 0 < t * D := by
    rcases lt_or_gt_of_ne hD with hn | hp
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by simpa using hp⟩
  refine ⟨frame a b t, Real.sqrt S, v 0, (a * d + b * e) / S, t * D / S,
    Real.sqrt_pos.2 hS, ?_, ?_, ?_, div_pos htD hS, ?_⟩
  · intro u w
    rw [Real.sq_sqrt (le_of_lt hS)]
    exact frame_inner a b t ht u w
  · apply div_pos _ hS
    dsimp [S] at hlong'
    nlinarith
  · apply (div_le_iff₀ hS).2
    dsimp [S]
    nlinarith
  · intro j
    fin_cases j
    · simp [canon, frame]
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [canon, frame, a, b]
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [canon, frame]
      · dsimp [S, D, a, b, d, e] at *
        field_simp
        rw [ht]
        ring
      · dsimp [S, D, a, b, d, e] at *
        field_simp
        rw [ht]
        ring

end CodexW8877

/-- Every nondegenerate triangle is, after relabelling, a similar image of a canonical triangle
with `0 < x ≤ 1/2` and `0 < y` (longest side as the base). -/
theorem normalize (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) :
    ∃ (σ : Equiv.Perm (Fin 3)) (M : Plane →ₗ[ℝ] Plane) (c : ℝ) (p₀ : Plane) (x y : ℝ),
      0 < c ∧ (∀ u u' : Plane, inner ℝ (M u) (M u') = c ^ 2 * inner ℝ u u') ∧
      0 < x ∧ x ≤ 1 / 2 ∧ 0 < y ∧ ∀ j, v (σ j) = M (canon x y j) + p₀ := by
  obtain ⟨σ, hshort, hlong⟩ := CodexW8877.ordered v
  have hw : AffineIndependent ℝ (v ∘ σ) := (affineIndependent_equiv σ).2 hv
  obtain ⟨M, c, p₀, x, y, hc, hM, hx, hxhalf, hy, heq⟩ :=
    CodexW8877.build (v ∘ σ) hw hshort hlong
  exact ⟨σ, M, c, p₀, x, y, hc, hM, hx, hxhalf, hy, heq⟩

end TriBilliard

open TriBilliard in
theorem OMA.solution : OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1.H1 := by
  intro h v hv
  obtain ⟨σ, M, c, p₀, x, y, hc, hM, hx, hx2, hy, hvσ⟩ := normalize v hv
  have key : HasPeriodicBilliardPath (canon x y) := by
    by_cases hxy : x ^ 2 + y ^ 2 ≤ x
    · exact h x y hx hx2 hy hxy
    · exact fagnano_canon x y hx (by linarith) hy (lt_of_not_ge hxy)
  have hpath := similarity_map (canon x y) M c hc hM p₀ key
  have heq : (fun j => M (canon x y j) + p₀) = v ∘ σ := by
    funext j
    exact (hvσ j).symm
  rw [heq] at hpath
  exact perm_invariant v σ hpath

import FormalConjectures.ErdosProblems.«91»
open Finset EuclideanGeometry Erdos91

private lemma dsq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma sl (A : Finset ℝ²) (hA : A.card = 7) : 3 ≤ distinctDistances A := by
  classical
  by_contra! hle
  rw [distinctDistances] at hle
  have hp {t} (ht : t ∈ distanceSet A) : 0 < t := by
    obtain ⟨⟨_, _⟩, h, rfl⟩ := mem_image.1 ht; exact dist_pos.2 (mem_offDiag.1 h).2.2
  obtain ⟨r, hr, u, hu, hru⟩ : ∃ r > 0, ∃ u > 0, ∀ t ∈ distanceSet A, t = r ∨ t = u := by
    match h : (distanceSet A).card with
    | 0 => exact ⟨1, one_pos, 1, one_pos, by simp [card_eq_zero.1 h]⟩
    | 1 => obtain ⟨r, e⟩ := card_eq_one.1 h; exact ⟨r, hp (by simp [e]), r, hp (by simp [e]), by simp [e]⟩
    | 2 => obtain ⟨r, u, _, e⟩ := card_eq_two.1 h; exact ⟨r, hp (by simp [e]), u, hp (by simp [e]), by simp [e]⟩
    | _ + 3 => omega
  let q (p : ℝ²) := p 0 ^ 2 + p 1 ^ 2
  let s := r ^ 2 + u ^ 2
  let v (p : ℝ²) : Fin 6 → ℝ := ![1, p 0, p 1, p 0 ^ 2, p 0 * p 1, p 1 ^ 2]
  let w (p : ℝ²) : Fin 6 → ℝ :=
    ![q p ^ 2 - s * q p + r ^ 2 * u ^ 2 / 2, (s - 4 * q p) * p 0, (s - 4 * q p) * p 1,
      q p + 2 * p 0 ^ 2, 4 * p 0 * p 1, q p + 2 * p 1 ^ 2]
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1
    fun hl : LinearIndependent ℝ (fun i : A => v i.1) => by
      have := hl.fintype_card_le_finrank; simp [hA] at this
  have hv k : ∑ i : A, c i * v i.1 k = 0 := by simpa [Finset.sum_apply] using congrFun hc k
  let K (i j : A) := (dist i.1 j.1 ^ 2 - r ^ 2) * (dist i.1 j.1 ^ 2 - u ^ 2)
  have hK (i j : A) : K i j = (∑ k, w i.1 k * v j.1 k) + ∑ k, w j.1 k * v i.1 k := by
    simp [K, dsq, q, s, w, v, Fin.sum_univ_succ]; ring
  have hS (i : A) : ∑ j : A, c j * ∑ k, w i.1 k * v j.1 k = 0 := by
    simp_rw [mul_sum]; rw [sum_comm]; simp_rw [mul_left_comm (c _), ← mul_sum, hv]; simp
  have h0 : ∑ i : A, ∑ j : A, c i * c j * ∑ k, w i.1 k * v j.1 k = 0 := by
    simp_rw [mul_assoc, ← mul_sum, hS]; simp
  have hz : ∑ i : A, ∑ j : A, c i * c j * K i j = 0 := by
    simp_rw [hK, mul_add, sum_add_distrib]
    rw [h0, zero_add, sum_comm, ← h0]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hd (i j : A) : K i j = if i = j then r ^ 2 * u ^ 2 else 0 := by
    split_ifs with e
    · subst e; simp [K]
    · rcases hru _ (mem_image.2 ⟨(i.1, j.1), mem_offDiag.2 ⟨i.2, j.2, mt Subtype.ext e⟩, rfl⟩) with h | h <;>
        simp [K, h]
  have hpos : 0 < ∑ i : A, c i ^ 2 * (r ^ 2 * u ^ 2) :=
    sum_pos' (fun _ _ => by positivity) ⟨i₀, mem_univ _, by positivity⟩
  have heq : ∑ i : A, ∑ j : A, c i * c j * K i j = ∑ i : A, c i ^ 2 * (r ^ 2 * u ^ 2) := by
    simp [hd, mul_ite, sq, mul_assoc]
  linarith

private def xy : Fin 7 → ℤ × ℤ
  | 0 => (2, 1) | 1 => (4, 1) | 2 => (3, 2) | 3 => (1, 2) | 4 => (0, 1) | 5 => (1, 0) | 6 => (3, 0)

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.wheelSeven_optimal := by
  let sq4 (i j : Fin 7) : ℤ := ((xy i).1 - (xy j).1) ^ 2 + 3 * ((xy i).2 - (xy j).2) ^ 2
  have hu : (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hcases : ∀ i j : Fin 7, i ≠ j → sq4 i j ∈ ({4, 12, 16} : Finset ℤ) := by decide
  classical
  let pt (i : Fin 7) : ℝ² := !₂[(xy i).1 / (2 : ℝ), ((xy i).2 : ℝ) * Real.sqrt 3 / 2]
  have sqd (i j : Fin 7) : (sq4 i j : ℝ) / 4 = dist (pt i) (pt j) ^ 2 := by
    simp [dsq, pt, sq4]; ring_nf; norm_num; ring
  have we : wheelSeven = univ.image pt := by
    rw [hu]; simp only [image_insert, image_singleton]; norm_num [wheelSeven, pt, xy, mul_comm (2 : ℝ)]
  have hc : wheelSeven.card = 7 := by
    rw [we, card_image_of_injective _ fun i j e => by_contra fun h => by
      have h0 := sqd i j; norm_num [e] at h0; exact absurd (h0 ▸ hcases i j h) (by simp)]
    simp
  refine ⟨hc, le_antisymm ?_ (Nat.sInf_le ⟨_, hc, rfl⟩)⟩
  refine (card_le_card (t := ({4, 12, 16} : Finset ℤ).image fun n : ℤ => Real.sqrt (n / 4)) fun t ht => by
    simp only [distanceSet, we, mem_image, mem_offDiag] at ht ⊢
    obtain ⟨⟨_, _⟩, ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hne⟩, rfl⟩ := ht
    exact ⟨sq4 i j, hcases i j (mt (congrArg pt) hne), by rw [sqd, Real.sqrt_sq dist_nonneg]⟩).trans
    ((card_image_le.trans card_le_three).trans (le_csInf ⟨_, _, hc, rfl⟩ ?_))
  rintro _ ⟨A, hA, rfl⟩
  exact sl A hA

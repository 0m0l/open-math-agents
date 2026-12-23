import OMAStatements.S_arxiv_2312_08666
import Mathlib

/-!
The statement is false. The predicted dimension is 2: the first factor is 1 and the Gram matrix
has full rank 3 in characteristic 3. But no simple representation has dimension 2: in each case
(a = 0, 1, 2) one exhibits a proper nonzero coordinate subspace stable under all the operators.
For a = 1 a nonzero central eigenvalue would force 2 * P = 0 with P a product of nonzero entries.
-/

open OMA.S_arxiv_2312_08666 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_08666.main) := by
  intro h
  have h2 : (2 : K) ≠ 0 := by
    intro h0
    have h' : algebraMap (ZMod 3) K 2 = algebraMap (ZMod 3) K 0 := by
      rw [map_ofNat, map_zero, h0]
    exact absurd ((algebraMap (ZMod 3) K).injective h') (by decide)
  have g00 : gram 0 0 = 2 := by simp [gram]
  have g11 : gram 1 1 = -2 := by simp [gram]
  have g22 : gram 2 2 = -2 := by simp [gram]
  have g01 : gram 0 1 = 0 := by simp [gram]
  have g02 : gram 0 2 = 0 := by simp [gram]
  have g12 : gram 1 2 = 0 := by simp [gram]
  have hrank : gram.rank = 3 := by
    rw [Matrix.rank_of_isUnit gram ?_, Fintype.card_fin]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, gram, Matrix.det_diagonal,
      Fin.prod_univ_three]
    simp [h2]
  have hA : predictedDimension = 2 := by
    unfold predictedDimension
    refine IsGreatest.csSup_eq ⟨⟨1, ?_⟩, ?_⟩
    · show 3 ^ ((0 : Mat 1).rank / 2) * 2 ^ (((1 : K) • gram).rank / 2) = 2
      rw [one_smul, hrank, Matrix.rank_zero]
      norm_num
    · rintro _ ⟨c, rfl⟩
      show 3 ^ ((0 : Mat 1).rank / 2) * 2 ^ ((c • gram).rank / 2) ≤ 2
      have hr := Matrix.rank_le_width (c • gram)
      rw [Matrix.rank_zero, Nat.zero_div, pow_zero, one_mul]
      calc 2 ^ ((c • gram).rank / 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
  have h1 := h.1
  rw [hA] at h1
  obtain ⟨a, b, V, hV, hab'⟩ := h1
  have hab : a + b = 2 := hab'.symm
  unfold Rep.Simple at hV
  obtain ⟨i0, i1, hi0, hi1, hsum⟩ : ∃ i0 i1 : Fin (a + b), i0.val = 0 ∧ i1.val = 1 ∧
      ∀ f : Fin (a + b) → K, ∑ k, f k = f i0 + f i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl, rfl, fun f => by
      rw [← Equiv.sum_comp (finCongr hab.symm) f, Fin.sum_univ_two]; rfl⟩
  have hne : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; omega
  have hfin : ∀ j k : Fin (a + b), j ≠ k →
      (∀ v : Fin (a + b) → K, v j = 0 → V.central.mulVec v j = 0) →
      (∀ l (v : Fin (a + b) → K), v j = 0 → (V.odd l).mulVec v j = 0) → False := by
    intro j k hjk hc ho
    obtain ⟨S, hmem⟩ : ∃ S : Submodule K (Fin (a + b) → K), ∀ v, v ∈ S ↔ v j = 0 :=
      ⟨LinearMap.ker (LinearMap.proj j), fun v => by rw [LinearMap.mem_ker, LinearMap.proj_apply]⟩
    have hk : ∀ v : Fin (a + b) → K, v j = 0 → keepEven a v j = 0 := by
      intro v hv
      exact if hj : (j : ℕ) < a then by rw [keepEven, if_pos hj]; exact hv
        else by rw [keepEven, if_neg hj]
    rcases hV.2 S (fun v hv => (hmem _).2 (hk v ((hmem v).1 hv)))
      (fun v hv => (hmem _).2 (hc v ((hmem v).1 hv)))
      (fun l v hv => (hmem _).2 (ho l v ((hmem v).1 hv))) with hS | hS
    · have hm : Pi.single k (1 : K) ∈ S := (hmem _).2 (by simp [hjk])
      rw [hS, Submodule.mem_bot] at hm
      have := congrFun hm k
      simp at this
    · have hm : Pi.single j (1 : K) ∈ S := hS ▸ Submodule.mem_top
      rw [hmem] at hm
      simp at hm
  rcases (by omega : a = 1 ∨ a = 0 ∨ a = 2) with ha | ha
  · -- a = 1
    have hc01 : V.central i0 i1 = 0 := V.central_cross i0 i1 (by rw [hi0, hi1, ha]; decide)
    have hc10 : V.central i1 i0 = 0 := V.central_cross i1 i0 (by rw [hi0, hi1, ha]; decide)
    have hx : ∀ l, V.odd l i0 i0 = 0 := fun l => V.odd_flip l i0 i0 Iff.rfl
    have hy : ∀ l, V.odd l i1 i1 = 0 := fun l => V.odd_flip l i1 i1 Iff.rfl
    have hE : ∀ l r, V.odd l i0 i1 * V.odd r i1 i0 + V.odd r i0 i1 * V.odd l i1 i0 =
        gram l r * V.central i0 i0 := by
      intro l r
      have := congrFun (congrFun (V.odd_bracket l r) i0) i0
      simp only [Matrix.add_apply, Matrix.mul_apply, hsum, Matrix.smul_apply, smul_eq_mul,
        hx] at this
      linear_combination this
    by_cases hc0 : V.central i0 i0 = 0
    · have hE' : ∀ l r, V.odd l i0 i1 * V.odd r i1 i0 + V.odd r i0 i1 * V.odd l i1 i0 = 0 := by
        intro l r; rw [hE, hc0, mul_zero]
      have hd : ∀ l, V.odd l i0 i1 * V.odd l i1 i0 = 0 := fun l => by
        have := hE' l l
        rw [← two_mul] at this
        exact (mul_eq_zero.1 this).resolve_left h2
      by_cases hyz : ∀ l, V.odd l i1 i0 = 0
      · refine hfin i1 i0 hne ?_ ?_
        · intro v hv
          simp only [Matrix.mulVec, dotProduct]
          rw [hsum, hc10, hv]
          ring
        · intro l v hv
          simp only [Matrix.mulVec, dotProduct]
          rw [hsum, hyz, hv]
          ring
      · obtain ⟨m, hm⟩ := not_forall.1 hyz
        have hxm : V.odd m i0 i1 = 0 := (mul_eq_zero.1 (hd m)).resolve_right hm
        have hxz : ∀ r, V.odd r i0 i1 = 0 := fun r => by
          have := hE' r m
          rw [hxm, zero_mul, add_zero] at this
          exact (mul_eq_zero.1 this).resolve_right hm
        refine hfin i0 i1 hne.symm ?_ ?_
        · intro v hv
          simp only [Matrix.mulVec, dotProduct]
          rw [hsum, hc01, hv]
          ring
        · intro l v hv
          simp only [Matrix.mulVec, dotProduct]
          rw [hsum, hxz, hv]
          ring
    · exfalso
      have e00 := hE 0 0
      have e11 := hE 1 1
      have e22 := hE 2 2
      have e01 := hE 0 1
      have e02 := hE 0 2
      have e12 := hE 1 2
      rw [g00] at e00
      rw [g11] at e11
      rw [g22] at e22
      rw [g01, zero_mul] at e01
      rw [g02, zero_mul] at e02
      rw [g12, zero_mul] at e12
      have p0 : V.odd 0 i0 i1 * V.odd 0 i1 i0 = V.central i0 i0 :=
        mul_left_cancel₀ h2 (by linear_combination e00)
      have p1 : V.odd 1 i0 i1 * V.odd 1 i1 i0 = -V.central i0 i0 :=
        mul_left_cancel₀ h2 (by linear_combination e11)
      have p2 : V.odd 2 i0 i1 * V.odd 2 i1 i0 = -V.central i0 i0 :=
        mul_left_cancel₀ h2 (by linear_combination e22)
      have hP : 2 * (V.odd 0 i0 i1 * V.odd 0 i1 i0) * (V.odd 1 i0 i1 * V.odd 1 i1 i0) *
          (V.odd 2 i0 i1 * V.odd 2 i1 i0) = 0 := by
        linear_combination (V.odd 1 i0 i1 * V.odd 2 i1 i0 * (V.odd 2 i0 i1 * V.odd 0 i1 i0)) * e01
          - (V.odd 1 i0 i1 * V.odd 0 i1 i0 * (V.odd 2 i0 i1 * V.odd 0 i1 i0)) * e12
          + (V.odd 1 i0 i1 * V.odd 0 i1 i0 * (V.odd 2 i0 i1 * V.odd 1 i1 i0)) * e02
      rw [p0, p1, p2] at hP
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hc0) (neg_ne_zero.2 hc0))
        (neg_ne_zero.2 hc0) hP
  · -- a = 0 or a = 2
    have hoz : ∀ l, V.odd l = 0 := fun l => by
      ext i j
      exact V.odd_flip l i j (by
        have := i.isLt
        have := j.isLt
        constructor <;> intro <;> omega)
    have hcz : V.central = 0 := by
      have e := V.odd_bracket 0 0
      rw [hoz, mul_zero, add_zero, g00] at e
      exact (smul_eq_zero.1 e.symm).resolve_left h2
    refine hfin i1 i0 hne ?_ ?_
    · intro v _
      rw [hcz, Matrix.zero_mulVec]
      rfl
    · intro l v _
      rw [hoz l, Matrix.zero_mulVec]
      rfl

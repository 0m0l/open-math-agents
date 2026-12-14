import OMAStatements.S_mo_532

open scoped BigOperators

namespace OMA.P_mo_532

open OMA.S_mo_532

variable {N M A I : Type*}
  [Ring N] [StarRing N] [Algebra ℝ N]
  [Ring M] [StarRing M] [Algebra ℝ M]
  [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [Fintype I]
  (T : JonesTower N M A) (B : RightBasis T I)

private theorem gram_formula (i j k l : I) :
    gram T B (i, j) (k, l) =
      T.expect (star (B.b j) * T.incl (T.expect (star (B.b i) * B.b k)) * B.b l) := by
  let m := star (B.b i) * B.b k
  have hmerge :
      star (T.up (B.b i) * T.e * T.up (B.b j)) *
          (T.up (B.b k) * T.e * T.up (B.b l)) =
        T.up (star (B.b j) * T.incl (T.expect m)) * T.e * T.up (B.b l) := by
    simp only [star_mul, T.e_selfAdjoint, ← map_star]
    calc
      _ = T.up (star (B.b j)) *
          (T.e * (T.up (star (B.b i)) * T.up (B.b k)) * T.e) *
          T.up (B.b l) := by simp only [mul_assoc]
      _ = _ := by rw [← map_mul, T.compress]; simp only [m, map_mul, mul_assoc]
  unfold gram induced
  dsimp only
  rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, hmerge,
    map_smul, T.markov, smul_smul, mul_inv_cancel₀ (mul_ne_zero T.d_pos.ne' T.d_pos.ne'),
    one_smul]

private theorem diagonal_block (i j l : I) :
    gram T B (i, j) (i, l) =
      T.expect (star (B.b j) * (T.incl (support T B i) * B.b l)) := by
  rw [gram_formula, mul_assoc]
  rfl

private theorem off_block (i j k l : I) (h : i ≠ k) :
    gram T B (i, j) (k, l) = 0 := by
  rw [gram_formula, B.orthogonal i k h, map_zero, mul_zero, zero_mul, map_zero]

private theorem coordinate_identity (h : InducedOrthogonal T B) (i j : I) :
    T.incl (support T B i) * B.b j = B.b j * T.incl (gram T B (i, j) (i, j)) := by
  classical
  let x := T.incl (support T B i) * B.b j
  rw [diagonal_block]
  change x = _
  calc
    x = ∑ k, B.b k * T.incl (T.expect (star (B.b k) * x)) := B.reconstruct x
    _ = _ := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        have hpair : (i, k) ≠ (i, j) := fun he => hkj (congrArg Prod.snd he)
        have hz := h _ _ hpair
        rw [diagonal_block] at hz
        change T.expect (star (B.b k) * x) = 0 at hz
        rw [hz, map_zero, mul_zero]
      · simp

private theorem invariant_of_orthogonal
    (h : InducedOrthogonal T B) : PreservesSummands T B :=
  fun i j => ⟨_, coordinate_identity T B h i j⟩

private theorem orthogonal_of_invariant
    (h : PreservesSummands T B) : InducedOrthogonal T B := by
  rintro ⟨i, j⟩ ⟨k, l⟩ hab
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun he => hab (by rw [he])
    obtain ⟨n, hn⟩ := h i l
    rw [diagonal_block, hn, ← mul_assoc, T.expect_right, B.orthogonal j l hjl, zero_mul]
  · exact off_block T B i j k l hik

private theorem diagonal_projection (h : InducedOrthogonal T B) (i j : I) :
    IsProjection (gram T B (i, j) (i, j)) := by
  let p := support T B i
  let q := gram T B (i, j) (i, j)
  have hp : IsProjection p := B.projections i
  have hq : q = T.expect (star (B.b j) * (T.incl p * B.b j)) :=
    diagonal_block T B i j j
  have hcoord : T.incl p * B.b j = B.b j * T.incl q := coordinate_identity T B h i j
  change star q = q ∧ q * q = q
  constructor
  · rw [hq, ← T.expect_star]
    simp only [star_mul, star_star, ← map_star, hp.1, mul_assoc]
  · calc
      q * q = T.expect (star (B.b j) * (T.incl p * B.b j) * T.incl q) := by
        rw [T.expect_right, ← hq]
      _ = T.expect (star (B.b j) * (T.incl p * (T.incl p * B.b j))) := by
        rw [mul_assoc, mul_assoc, ← hcoord]
      _ = q := by rw [← mul_assoc (T.incl p), ← map_mul, hp.2, ← hq]

private theorem diagonal_ne_zero (h : InducedOrthogonal T B) (i j : I) :
    gram T B (i, j) (i, j) ≠ 0 ↔ T.incl (support T B i) * B.b j ≠ 0 := by
  constructor
  · intro hq hx
    apply hq
    rw [diagonal_block, hx, mul_zero, map_zero]
  · intro hx hq
    apply hx
    rw [coordinate_identity T B h, hq, map_zero, mul_zero]

private theorem unit_iff :
    InducedUnitOrthonormal T B ↔ ∀ i, support T B i = 1 := by
  constructor
  · rintro ⟨ho, hu⟩ i
    have hself := coordinate_identity T B ho i i
    rw [hu (i, i), map_one, mul_one] at hself
    have hdiag := hu (i, i)
    rw [diagonal_block, hself] at hdiag
    exact hdiag
  · intro hp
    have hinv : PreservesSummands T B := by
      intro i j
      exact ⟨1, by simp [hp]⟩
    refine ⟨orthogonal_of_invariant T B hinv, ?_⟩
    rintro ⟨i, j⟩
    rw [diagonal_block, hp i, map_one, one_mul]
    exact hp j

theorem mainProof : Claim := by
  intro N M A I _ _ _ _ _ _ _ _ _ _ _ T B
  refine ⟨gram_formula T B, ⟨invariant_of_orthogonal T B, orthogonal_of_invariant T B⟩,
    ?_, diagonal_ne_zero T B, unit_iff T B⟩
  exact ⟨fun h => invariant_of_orthogonal T B h.1, fun h =>
    ⟨orthogonal_of_invariant T B h, fun a =>
      diagonal_projection T B (orthogonal_of_invariant T B h) a.1 a.2⟩⟩

end OMA.P_mo_532

theorem OMA.solution : type_of% @OMA.S_mo_532.main := OMA.P_mo_532.mainProof

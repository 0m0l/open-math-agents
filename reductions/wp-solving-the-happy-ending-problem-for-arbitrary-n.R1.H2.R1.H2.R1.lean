import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1

/-!
# A finite orientation problem for the convex hexagon

Record only strict positivity of oriented areas. The four-label clause
comes from adding three areas. The five-label clause is a sign consequence
of the three-term identity for two-row minors. Both allow repeated labels.

At each chosen point the finite certificate supplies two incident supporting
lines. Neither line alone gives strict separation from all other points.
Adding their inward affine functionals gives strict separation, which
certifies the convex hull condition directly.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

/-- Coordinate nondegeneracy for three distinct points in general position. -/
def H1 : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), GeneralPosition S →
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → c ≠ a →
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0

/-- A finite search on alternating orientations, with no coordinates or hulls.
The auxiliary predicate says that two anchored triples have the same nonzero sign. -/
def H2 : Prop :=
  ∀ χ : Fin 17 → Fin 17 → Fin 17 → Prop,
    let agree := fun a b c d e =>
      (χ a b c ∧ χ a d e) ∨ (χ a c b ∧ χ a e d)
    (∀ a b c, χ a b c ↔ χ b c a) →
    (∀ a b c, χ a b c → ¬ χ a c b) →
    (∀ a b c, a ≠ b → b ≠ c → c ≠ a → χ a b c ∨ χ a c b) →
    (∀ a b c d, χ a b c → χ a b d ∨ χ b c d ∨ χ c a d) →
    (∀ a b c d e, agree a b c d e → agree a b d c e ∨ agree a b e d c) →
    ∃ U : Finset (Fin 17), U.card = 6 ∧
      ∀ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧
        ∀ l ∈ U, l ≠ i → (l = j ∨ χ i j l) ∧ (l = k ∨ χ i l k)

lemma signs {A : Fin 17 → Fin 17 → Fin 17 → ℝ}
    (hs : ∀ a b c, A a c b = -A a b c) (a b c d e : Fin 17) :
    ((0 < A a b c ∧ 0 < A a d e) ∨ (0 < A a c b ∧ 0 < A a e d)) ↔
      0 < A a b c * A a d e := by
  rw [hs a b c, hs a d e, neg_pos, neg_pos, mul_pos_iff]

lemma open_side (a b c : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) |
      0 < (b 0 - c 0) * (x 1 - a 1) - (b 1 - c 1) * (x 0 - a 0)} := by
  let f := fun x : EuclideanSpace ℝ (Fin 2) =>
    (b 0 - c 0) * (x 1 - a 1) - (b 1 - c 1) * (x 0 - a 0)
  intro x hx y hy u v hu hv huv
  change 0 < f x at hx
  change 0 < f y at hy
  change 0 < f (u • x + v • y)
  have h : f (u • x + v • y) = u * f x + v * f y := by
    dsimp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((b 0 - c 0) * a 1 - (b 1 - c 1) * a 0) * huv
  rw [h]
  rcases hu.eq_or_lt with h0 | h0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos (by linarith) hy)
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 hx) (mul_nonneg hv hy.le)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1.H2 := by
  intro hgp hfinite S hS hG
  let p : Fin 17 → EuclideanSpace ℝ (Fin 2) :=
    fun i => ((Finset.equivFinOfCardEq hS).symm i).val
  have hp (i : Fin 17) : p i ∈ S := ((Finset.equivFinOfCardEq hS).symm i).property
  have hinj : Function.Injective p :=
    Subtype.val_injective.comp (Finset.equivFinOfCardEq hS).symm.injective
  let A := fun i j k : Fin 17 =>
    (p j 0 - p i 0) * (p k 1 - p i 1) - (p j 1 - p i 1) * (p k 0 - p i 0)
  have hs (a b c : Fin 17) : A a c b = -A a b c := by dsimp [A]; ring
  have hc (a b c : Fin 17) : 0 < A a b c ↔ 0 < A b c a := by
    rw [show A a b c = A b c a by dsimp [A]; ring]
  have hn (a b c : Fin 17) (h : 0 < A a b c) : ¬ 0 < A a c b := by
    rw [hs a b c]; linarith
  have ht (a b c : Fin 17) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
      0 < A a b c ∨ 0 < A a c b := by
    have h : A a b c ≠ 0 :=
      hgp S hG _ (hp a) _ (hp b) _ (hp c) (hinj.ne hab) (hinj.ne hbc) (hinj.ne hca)
    rw [hs a b c, neg_pos]
    exact h.symm.lt_or_gt
  have h4 (a b c d : Fin 17) (h : 0 < A a b c) :
      0 < A a b d ∨ 0 < A b c d ∨ 0 < A c a d := by
    have eq : A a b c = A a b d + A b c d + A c a d := by dsimp [A]; ring
    by_contra! hneg
    linarith [hneg.1, hneg.2.1, hneg.2.2]
  have h5 (a b c d e : Fin 17) :
      A a b c * A a d e = A a b d * A a c e + A a b e * A a d c := by
    dsimp only [A]
    ring
  obtain ⟨U, hU, hex⟩ := hfinite (fun i j k => 0 < A i j k) hc hn ht h4 (by
    intro a b c d e h
    have hpos := (signs hs a b c d e).mp h
    rw [h5] at hpos
    rcases lt_or_ge 0 (A a b d * A a c e) with hl | hl
    · exact Or.inl ((signs hs a b d c e).mpr hl)
    · exact Or.inr ((signs hs a b e d c).mpr (by linarith)))
  refine ⟨U.image p, ?_, (Finset.card_image_of_injective U hinj).trans hU, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  intro x hx hmem
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, k, _, hjk, _, _, hside⟩ := hex i hi
  have hsub : (↑((U.image p).erase (p i)) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x | 0 < (p j 0 - p k 0) * (x 1 - p i 1) - (p j 1 - p k 1) * (x 0 - p i 0)} := by
    intro y hy
    obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hym
    obtain ⟨hlj, hlk⟩ := hside l hl (fun h => hne (congrArg p h))
    have hpos : 0 < A i j l + A i l k := by
      rcases hlj with rfl | hj
      · have hk := hlk.resolve_left hjk
        rw [show A i l l = 0 by dsimp [A]; ring, zero_add]; exact hk
      · rcases hlk with rfl | hk
        · rw [show A i l l = 0 by dsimp [A]; ring, add_zero]; exact hj
        · exact add_pos hj hk
    simp only [Set.mem_ofPred_eq]
    convert hpos using 1
    dsimp [A]
    ring
  have hbad := convexHull_min hsub (open_side (p i) (p j) (p k)) hmem
  simp at hbad

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1

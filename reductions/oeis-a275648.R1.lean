import OMAStatements.S_oeis_a275648

-- Credit: @perturbedmuffin

/-!
The map (x,y,z,w) ↦ (2x,y,z,2w) preserves witnesses on multiplication
of the target by four. Finite certificates handle all exceptional towers.

At multiplier one, the representations are precisely sorted ternary-square
representations of n−1. H1 is the lower-bound side of the three-square
theorem and Berkovich–Patane's Theorem 3.1 (arXiv:1404.2693).
For the remaining cores, H2 and H3 concern only sorted representations
at multiplier two, equivalently a sector of the sphere of radius √(n−4).
Every sum of two distinct positive squares already has two witnesses,
obtained by interchanging the two roots.
-/

namespace OMA.R_oeis_a275648_R1

open OMA.S_oeis_a275648

lemma reps_finite (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | 0 < t.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1^2 * (1 + t.2.1^2 + t.2.2.1^2) + t.2.2.2^2 = n}.Finite := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ ⟨hx,hy,hz,he⟩
  change x^2 * (1+y^2+z^2) + w^2 = n at he
  change y ≤ z at hy
  change z ≤ w at hz
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have hterm : x^2 ≤ x^2 * (1+y^2+z^2) := Nat.le_mul_of_pos_right _ (by omega)
  have hxx : x ≤ x^2 := Nat.le_self_pow (by decide) x
  have hww : w ≤ w^2 := Nat.le_self_pow (by decide) w
  omega

lemma pos_iff_rep (n : ℕ) : 0 < a n ↔ ∃ x y z w, 0 < x ∧ y ≤ z ∧ z ≤ w ∧ x^2 * (1 + y^2 + z^2) + w^2 = n := by
  change 0 < ({t : ℕ × ℕ × ℕ × ℕ | 0 < t.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1^2 * (1 + t.2.1^2 + t.2.2.1^2) + t.2.2.2^2 = n} : Set _).ncard ↔ _
  rw [Set.ncard_pos (reps_finite n)]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,h⟩
    exact ⟨x,y,z,w,h⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨(x,y,z,w),h⟩

lemma two_le_of_reps {n x y z w X Y Z W : ℕ}
    (h₁ : 0 < x ∧ y ≤ z ∧ z ≤ w ∧ x^2 * (1 + y^2 + z^2) + w^2 = n) (h₂ : 0 < X ∧ Y ≤ Z ∧ Z ≤ W ∧ X^2 * (1 + Y^2 + Z^2) + W^2 = n) (hne : (x,y,z,w) ≠ (X,Y,Z,W)) :
    2 ≤ a n :=
  (Set.one_lt_ncard (reps_finite n)).mpr ⟨(x,y,z,w), h₁, (X,Y,Z,W), h₂, hne⟩

lemma count_le_scale_four (n : ℕ) : a n ≤ a (4 * n) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun t : ℕ × ℕ × ℕ × ℕ => (2 * t.1, t.2.1, t.2.2.1, 2 * t.2.2.2))
    ?_ ?_ (reps_finite _)
  · rintro ⟨x, y, z, w⟩ ⟨hx, hy, hz, heq⟩
    change 0 < x at hx
    change z ≤ w at hz
    change x ^ 2 * (1 + y ^ 2 + z ^ 2) + w ^ 2 = n at heq
    change 0 < 2 * x ∧ y ≤ z ∧ z ≤ 2 * w ∧
      (2 * x) ^ 2 * (1 + y ^ 2 + z ^ 2) + (2 * w) ^ 2 = 4 * n
    refine ⟨by omega, hy, by omega, ?_⟩
    rw [← heq]
    ring
  · rintro ⟨x, y, z, w⟩ _ ⟨x', y', z', w'⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    omega

lemma main_of_four_free
    (primitive : ∀ n : ℕ, 1 ≤ n → ¬ 4 ∣ n → 0 < a n ∧
      (a n = 1 → n ∈ ({1, 2, 3, 6, 7, 11, 14, 15, 23, 38, 47, 71, 77, 143, 191} : Finset ℕ)))
    (exits : ∀ m ∈ ({1, 3, 6, 7, 11, 14, 15, 23, 47, 71, 77, 143, 191} : Finset ℕ),
      2 ≤ a (4 * m))
    (exit608 : 2 ≤ a (4 * 608)) : type_of% @OMA.S_oeis_a275648.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdiv : 4 ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      obtain ⟨hpos, huniq⟩ := ih m (by omega) (by omega)
      have hscale := count_le_scale_four m
      refine ⟨by omega, fun hsingle => ?_⟩
      rcases huniq (by omega) with hold | ⟨k, hk⟩
      · by_cases hstop : m ∈ ({1, 3, 6, 7, 11, 14, 15, 23, 47, 71, 77, 143, 191} : Finset ℕ)
        · have := exits m hstop
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hold hstop
          have hspecial : m = 38 ∨ m = 152 ∨ m = 608 := by omega
          rcases hspecial with rfl | rfl | rfl
          · left; decide
          · left; decide
          · omega
      · right
        refine ⟨k + 1, ?_⟩
        rw [hk, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
    · obtain ⟨hpos, huniq⟩ := primitive n hn hdiv
      refine ⟨hpos, fun hs => ?_⟩
      have hone := huniq hs
      by_cases htwo : n = 2
      · exact Or.inr ⟨0, by simp [htwo]⟩
      · left
        simp only [Finset.mem_insert, Finset.mem_singleton] at hone ⊢
        omega

lemma scaled_ternary_rep {d : ℕ} (j : ℕ) (u : ℕ × ℕ × ℕ)
    (hu : u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = d) :
    0 < (1 : ℕ) ∧ 2^j*u.1 ≤ 2^j*u.2.1 ∧ 2^j*u.2.1 ≤ 2^j*u.2.2 ∧
    1^2 * (1 + (2^j*u.1)^2 + (2^j*u.2.1)^2) + (2^j*u.2.2)^2 = 1+4^j*d := by
  obtain ⟨h₁, h₂, hd⟩ := hu
  refine ⟨by decide, Nat.mul_le_mul_left _ h₁, Nat.mul_le_mul_left _ h₂, ?_⟩
  have hpow : ((2 : ℕ)^j)^2 = 4^j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    rfl
  rw [← hd]
  simp only [mul_pow, hpow, one_pow, one_mul]
  ring

lemma pos_of_ternary {d : ℕ} (j : ℕ) (u : ℕ × ℕ × ℕ)
    (hu : u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = d) :
    0 < a (1+4^j*d) :=
  (pos_iff_rep _).mpr ⟨_, _, _, _, scaled_ternary_rep j u hu⟩

lemma two_le_of_ternary_pair {d : ℕ} (j : ℕ) (u v : ℕ × ℕ × ℕ)
    (hu : u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = d)
    (hv : v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧ v.1^2 + v.2.1^2 + v.2.2^2 = d)
    (hne : u ≠ v) : 2 ≤ a (1+4^j*d) := by
  apply two_le_of_reps (scaled_ternary_rep j u hu) (scaled_ternary_rep j v hv)
  intro he
  apply hne
  have hs : 0 < (2:ℕ)^j := by positivity
  rcases u with ⟨x,y,z⟩
  rcases v with ⟨X,Y,Z⟩
  simp only [Prod.mk.injEq, true_and] at he ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_left hs he.1, Nat.eq_of_mul_eq_mul_left hs he.2.1,
    Nat.eq_of_mul_eq_mul_left hs he.2.2⟩

lemma two_le_of_ternary_nonunit {d : ℕ} (j : ℕ) (u : ℕ × ℕ × ℕ) (t : ℕ × ℕ × ℕ × ℕ)
    (hu : u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = d)
    (ht : 1 < t.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1^2 * (1 + t.2.1^2 + t.2.2.1^2) + t.2.2.2^2 = 1+4^j*d) :
    2 ≤ a (1+4^j*d) := by
  apply two_le_of_reps (scaled_ternary_rep j u hu)
    (show 0 < t.1 ∧ _ from ⟨Nat.zero_lt_of_lt ht.1, ht.2⟩)
  intro he
  exact ht.1.ne' (congrArg Prod.fst he).symm

/-- The 33 primitive entries in Berkovich–Patane, Theorem 3.1, each have a sorted
three-square representation. -/
lemma ternary_seeds (d : ℕ)
    (hd : d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42,
      43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ)) :
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ y ^ 2 + z ^ 2 + w ^ 2 = d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨1, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide⟩
  · exact ⟨1, 1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 1, 3, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 4, by decide, by decide, by decide⟩
  · exact ⟨2, 3, 3, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 5, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 5, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 6, by decide, by decide, by decide⟩
  · exact ⟨1, 4, 5, by decide, by decide, by decide⟩
  · exact ⟨3, 3, 5, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 6, by decide, by decide, by decide⟩
  · exact ⟨0, 3, 7, by decide, by decide, by decide⟩
  · exact ⟨3, 3, 7, by decide, by decide, by decide⟩
  · exact ⟨3, 5, 6, by decide, by decide, by decide⟩
  · exact ⟨2, 5, 7, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 9, by decide, by decide, by decide⟩
  · exact ⟨2, 5, 8, by decide, by decide, by decide⟩
  · exact ⟨3, 5, 9, by decide, by decide, by decide⟩
  · exact ⟨4, 6, 9, by decide, by decide, by decide⟩
  · exact ⟨5, 6, 9, by decide, by decide, by decide⟩
  · exact ⟨1, 9, 9, by decide, by decide, by decide⟩
  · exact ⟨3, 9, 10, by decide, by decide, by decide⟩
  · exact ⟨1, 3, 15, by decide, by decide, by decide⟩
  · exact ⟨3, 10, 12, by decide, by decide, by decide⟩
  · exact ⟨3, 13, 15, by decide, by decide, by decide⟩
  · exact ⟨9, 11, 15, by decide, by decide, by decide⟩

lemma primitive_list_pos (n : ℕ) (h : n ∈ ({1, 2, 3, 6, 7, 11, 14, 15, 23, 38, 47, 71, 77, 143, 191} : Finset ℕ)) : 0 < a n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pos_iff_rep _).2 ⟨1, 0, 0, 0, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 0, 1, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 1, 1, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 1, 2, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 1, 1, 2, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 1, 3, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 2, 3, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 1, 2, 3, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 2, 3, 3, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 0, 1, 6, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 1, 3, 6, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 3, 5, 6, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 2, 6, 6, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 5, 6, 9, by decide⟩
  · exact (pos_iff_rep _).2 ⟨1, 3, 9, 10, by decide⟩

lemma tower_exits (m : ℕ) (h : m ∈ ({1, 3, 6, 7, 11, 14, 15, 23, 47, 71, 77, 143, 191} : Finset ℕ)) : 2 ≤ a (4 * m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_le_of_reps (x := 1) (y := 1) (z := 1) (w := 1) (X := 2) (Y := 0) (Z := 0) (W := 0) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 1) (z := 1) (w := 3) (X := 2) (Y := 0) (Z := 1) (W := 2) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 2) (y := 0) (z := 2) (w := 2) (X := 2) (Y := 0) (Z := 1) (W := 4) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 3) (z := 3) (w := 3) (X := 1) (Y := 1) (Z := 1) (W := 5) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 3) (z := 3) (w := 5) (X := 2) (Y := 0) (Z := 1) (W := 6) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 2) (y := 0) (z := 3) (w := 4) (X := 2) (Y := 0) (Z := 2) (W := 6) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 3) (z := 5) (w := 5) (X := 1) (Y := 1) (Z := 3) (W := 7) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 1) (z := 3) (w := 9) (X := 2) (Y := 3) (Z := 3) (W := 4) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 5) (z := 9) (w := 9) (X := 1) (Y := 3) (Z := 3) (W := 13) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 9) (z := 9) (w := 11) (X := 1) (Y := 3) (Z := 7) (W := 15) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 1) (z := 9) (w := 15) (X := 1) (Y := 3) (Z := 3) (W := 17) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 11) (z := 15) (w := 15) (X := 1) (Y := 3) (Z := 11) (W := 21) (by decide) (by decide) (by decide)
  · exact two_le_of_reps (x := 1) (y := 3) (z := 15) (w := 23) (X := 1) (Y := 3) (Z := 5) (W := 27) (by decide) (by decide) (by decide)

lemma tower_exit_608 : 2 ≤ a (4 * 608) := by
  exact two_le_of_reps (x := 8) (y := 0) (z := 6) (w := 8) (X := 8) (Y := 0) (Z := 1) (W := 48) (by decide) (by decide) (by decide)

lemma unscaled_core (d : ℕ) (h : d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ))
    (hfree : ¬ 4 ∣ 1+d) (hexc : 1+d ∉ ({1, 2, 3, 6, 7, 11, 14, 15, 23, 38, 47, 71, 77, 143, 191} : Finset ℕ)) : 2 ≤ a (1+d) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hexc (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hfree (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 1) (z := 2) (w := 4) (X := 3) (Y := 0) (Z := 1) (W := 2) (by decide) (by decide) (by decide)
  · exact (hexc (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 1) (z := 2) (w := 5) (X := 3) (Y := 1) (Z := 1) (W := 2) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 1) (z := 4) (w := 5) (X := 3) (Y := 1) (Z := 1) (W := 4) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 0) (z := 3) (w := 7) (X := 5) (Y := 0) (Z := 1) (W := 3) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 2) (z := 5) (w := 7) (X := 3) (Y := 1) (Z := 2) (W := 5) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 2) (z := 5) (w := 8) (X := 3) (Y := 0) (Z := 2) (W := 7) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 4) (z := 6) (w := 9) (X := 5) (Y := 0) (Z := 2) (W := 3) (by decide) (by decide) (by decide)
  · exact (hexc (by decide)).elim
  · exact (hfree (by decide)).elim
  · exact (hexc (by decide)).elim
  · exact (hfree (by decide)).elim
  · exact two_le_of_reps (x := 1) (y := 3) (z := 10) (w := 12) (X := 7) (Y := 0) (Z := 2) (W := 3) (by decide) (by decide) (by decide)
  · exact (hfree (by decide)).elim
  · exact (hfree (by decide)).elim


lemma square_residues_eight (x : ℕ) :
    (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  rw [Nat.pow_mod x 2 8]
  have := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases h : x % 8 <;> norm_num <;> omega

lemma even_of_four_squares_mod_eight {a b c d : ℕ}
    (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  have ha := square_residues_eight a
  have hb := square_residues_eight b
  have hc := square_residues_eight c
  have hd := square_residues_eight d
  omega

lemma dyadic_four_squares (k a b c d : ℕ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * 4 ^ k) :
    (a = 0 ∨ a = 2 ^ k) ∧ (b = 0 ∨ b = 2 ^ k) ∧
    (c = 0 ∨ c = 2 ^ k) ∧ (d = 0 ∨ d = 2 ^ k) := by
  induction k generalizing a b c d with
  | zero =>
    simp only [pow_zero, mul_one] at h ⊢
    have small (u : ℕ) (hu : u ^ 2 ≤ 2) : u = 0 ∨ u = 1 := by
      by_contra! h'
      have htwo : 2 ≤ u := by omega
      nlinarith [Nat.mul_le_mul htwo htwo]
    exact ⟨small a (by omega), small b (by omega), small c (by omega), small d (by omega)⟩
  | succ k ih =>
    rw [pow_succ 4 k] at h
    have h8 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 0 := by omega
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := even_of_four_squares_mod_eight h8
    have hsmall : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * 4 ^ k := by nlinarith
    have hparts := ih a b c d hsmall
    rw [pow_succ 2 k]
    omega

theorem count_odd_power_two (k : ℕ) : a (2 ^ (2 * k + 1)) = 1 := by
  have hnum : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    norm_num
    omega
  have hsq : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  rw [hnum]
  unfold a
  apply Set.ncard_eq_one.mpr
  refine ⟨(2 ^ k, 0, 0, 2 ^ k), Set.Subset.antisymm ?_ ?_⟩
  · rintro ⟨x, y, z, w⟩ ⟨hx, hyz, hzw, heq⟩
    change 0 < x at hx
    change y ≤ z at hyz
    change z ≤ w at hzw
    change x ^ 2 * (1 + y ^ 2 + z ^ 2) + w ^ 2 = 2 * 4 ^ k at heq
    have hfour : x ^ 2 + (x * y) ^ 2 + (x * z) ^ 2 + w ^ 2 = 2 * 4 ^ k := by
      rw [← heq]
      ring
    obtain ⟨hx', _, _, hw'⟩ := dyadic_four_squares k x (x * y) (x * z) w hfour
    have hxeq := hx'.resolve_left hx.ne'
    have hpos : 0 < 4 ^ k := by positivity
    have hweq : w = 2 ^ k := hw'.resolve_left (by
      intro hw
      have hz : z = 0 := by omega
      have hy : y = 0 := by omega
      simp [hxeq, hw, hy, hz, hsq] at heq)
    rw [hxeq, hweq, hsq] at heq
    have hprod : 4 ^ k * (1 + y ^ 2 + z ^ 2) = 4 ^ k * 1 := by omega
    have hone := Nat.eq_of_mul_eq_mul_left hpos hprod
    have hz : z = 0 := by nlinarith
    have hy : y = 0 := by omega
    exact Set.mem_singleton_iff.mpr (by simp [hxeq, hweq, hy, hz])
  · rintro t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    change 0 < 2 ^ k ∧ 0 ≤ 0 ∧ 0 ≤ 2 ^ k ∧
      (2 ^ k) ^ 2 * (1 + 0 ^ 2 + 0 ^ 2) + (2 ^ k) ^ 2 = 2 * 4 ^ k
    refine ⟨by positivity, le_rfl, Nat.zero_le _, ?_⟩
    simp [hsq, two_mul]

/-- Outside the classical obstruction and the 33 essentially uniquely represented
cores, at least two sorted three-square representations exist. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → ¬ 4 ∣ d → d % 8 ≠ 7 → d ∉ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ) →
  let S := fun u : ℕ × ℕ × ℕ =>
    u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.1^2 + u.2.1^2 + u.2.2^2 = d
  ∃ u v, S u ∧ S v ∧ u ≠ v

/-- Two multiplier-two witnesses suffice when the multiplier-one sphere is empty. -/
def H2 : Prop := ∀ j k : ℕ, 0 < j →
  let n := 1 + 4^j * (8*k+7)
  (¬ ∃ r s : ℕ, 0 < r ∧ r < s ∧ r^2+s^2=n) →
  let S := fun u : ℕ × ℕ × ℕ =>
    u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ 4*(1+u.1^2+u.2.1^2) + u.2.2^2 = n
  ∃ u v, S u ∧ S v ∧ u ≠ v

/-- One multiplier-two witness suffices for a core with a unique ternary form. -/
def H3 : Prop := ∀ j d : ℕ, 0 < j → d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ) →
  let n := 1 + 4^j*d
  n ≠ 77 → (¬ ∃ r s : ℕ, 0 < r ∧ r < s ∧ r^2+s^2=n) →
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(1+y^2+z^2)+w^2 = n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275648.main := by
  intro many empty single
  apply main_of_four_free _ tower_exits tower_exit_608
  intro n hn hfree
  by_cases hexc : n ∈ ({1, 2, 3, 6, 7, 11, 14, 15, 23, 38, 47, 71, 77, 143, 191} : Finset ℕ)
  · exact ⟨primitive_list_pos n hexc, fun _ => hexc⟩
  suffices htwo : 2 ≤ a n by exact ⟨by omega, by omega⟩
  by_cases hsquares : ∃ r s : ℕ, 0 < r ∧ r < s ∧ r^2+s^2=n
  · obtain ⟨r,s,hr,hrs,he⟩ := hsquares
    apply two_le_of_reps (x := r) (X := s) (y := 0) (z := 0) (w := s)
      (Y := 0) (Z := 0) (W := r)
    · exact ⟨hr, by decide, Nat.zero_le _, by simpa using he⟩
    · exact ⟨by omega, by decide, Nat.zero_le _, by simpa [Nat.add_comm] using he⟩
    · exact fun h => hrs.ne (congrArg Prod.fst h)
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hexc (by decide)
  obtain ⟨j,d,hd,hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n-1 ≠ 0) 4 (by decide)
  have heq : n = 1+4^j*d := by omega
  have hdpos : 0 < d := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hfac
    omega
  by_cases hbad : d % 8 = 7
  · let k := d / 8
    have hdval : d = 8*k+7 := by dsimp [k]; omega
    have hj : 0 < j := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      simp [this, hdval] at heq
      omega
    have hnval : n = 1+4^j*(8*k+7) := by rwa [← hdval]
    obtain ⟨u,v,hu,hv,huv⟩ := empty j k hj (hnval ▸ hsquares)
    rcases u with ⟨y,z,w⟩
    rcases v with ⟨Y,Z,W⟩
    rcases hu with ⟨hy,hz,he⟩
    rcases hv with ⟨hY,hZ,hE⟩
    rw [hnval]
    exact two_le_of_reps (x := 2) (X := 2) (y := y) (z := z) (w := w)
      (Y := Y) (Z := Z) (W := W) ⟨by decide,hy,hz,he⟩ ⟨by decide,hY,hZ,hE⟩
      (fun h => huv (congrArg Prod.snd h))
  by_cases hlist : d ∈ ({1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253, 403, 427} : Finset ℕ)
  · cases j with
    | zero =>
      have he : n = 1+d := by simpa using heq
      rw [he] at hfree hexc ⊢
      exact unscaled_core d hlist hfree hexc
    | succ j =>
      have hx : n ≠ 77 := by
        rintro rfl
        exact hexc (by decide)
      obtain ⟨y,z,w,hy,hz,he⟩ := single (j+1) d (by omega) hlist (heq ▸ hx) (heq ▸ hsquares)
      obtain ⟨u,v,s,hu,hv,ht⟩ := ternary_seeds d hlist
      rw [heq]
      exact two_le_of_ternary_nonunit (j+1) (u,v,s) (2,y,z,w)
        ⟨hu,hv,ht⟩ ⟨(by decide : 1 < (2 : ℕ)),hy,hz,he⟩
  obtain ⟨u,v,hu,hv,huv⟩ := many d hdpos hd hbad hlist
  rw [heq]
  exact two_le_of_ternary_pair j u v hu hv huv

end OMA.R_oeis_a275648_R1

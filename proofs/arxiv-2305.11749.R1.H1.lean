import OMAReductions.R_arxiv_2305_11749_R1

-- Credit: @dynamicwebpaige

namespace Reduced3GraphTransfer

open OMA.S_arxiv_2305_11749

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using h.symm

private lemma choose_three_le_cube_div_six (n : ℕ) : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  have h1 : 6 * n.choose 3 ≤ n ^ 3 := by
    rw [six_mul_choose_three]
    have hle1 : n - 1 ≤ n := Nat.sub_le n 1
    have hle2 : n - 2 ≤ n := Nat.sub_le n 2
    calc
      n * (n - 1) * (n - 2) ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n hle1) hle2
      _ = n ^ 3 := by ring
  have h2 : (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h1
  linarith

private lemma cube_sub_two_div_six_le_choose_three {K : ℕ} (hK : 3 ≤ K) :
    ((K : ℝ) - 2) ^ 3 / 6 ≤ (K.choose 3 : ℝ) := by
  have h1 : (K - 2) ^ 3 ≤ 6 * K.choose 3 := by
    rw [six_mul_choose_three]
    have hle1 : K - 2 ≤ K := by omega
    have hle2 : K - 2 ≤ K - 1 := by omega
    calc
      (K - 2) ^ 3 = (K - 2) * (K - 2) * (K - 2) := by ring
      _ ≤ K * (K - 1) * (K - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hle1 hle2) le_rfl
  have h2 : ((K - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * (K.choose 3 : ℝ) := by exact_mod_cast h1
  have hcast : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ K)]
    norm_num
  rw [hcast] at h2
  linarith

/-!
### Section 1.0: Core Definitions and Elementary Inequalities
-/

private def pairInd {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t) (x y : Fin n) : ℝ :=
  if χ x y = a then 1 else 0

private noncomputable def pairDens {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t)
    (X Y : Finset (Fin n)) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y) / ((X.card : ℝ) * (Y.card : ℝ))

private def c4Sum {α β : Type*} (X : Finset α) (Y : Finset β) (h : α → β → ℝ) : ℝ :=
  ∑ x1 ∈ X, ∑ x2 ∈ X, ∑ y1 ∈ Y, ∑ y2 ∈ Y, h x1 y1 * h x1 y2 * h x2 y1 * h x2 y2

private def IsC4Regular {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t)
    (X Y : Finset (Fin n)) (η : ℝ) : Prop :=
  c4Sum X Y (fun x y => pairInd χ a x y - pairDens χ a X Y) ≤
    η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2

private noncomputable def hInd {n : ℕ} (H : Edges n) (x y z : Fin n) : ℝ :=
  by classical exact if ({x, y, z} : Finset (Fin n)) ∈ H then 1 else 0

private def triadInd {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (x y z : Fin n) : ℝ :=
  pairInd χ a x y * pairInd χ b y z * pairInd χ c x z

private def triadCount {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (X Y Z : Finset (Fin n)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, triadInd χ a b c x y z

private noncomputable def triadEdges {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, hInd H x y z * triadInd χ a b c x y z

private noncomputable def triadDens {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) : ℝ :=
  triadEdges H χ a b c X Y Z / triadCount χ a b c X Y Z

private def octSum {α β γ : Type*} (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (f : α → β → γ → ℝ) : ℝ :=
  ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ y0 ∈ Y, ∑ y1 ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
    f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
    f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1

private def IsOctRegular {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (δ : ℝ) : Prop :=
  let α := triadDens H χ a b c X Y Z
  let D := pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z
  octSum X Y Z (fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z) ≤
    δ ^ 8 * D ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2

private noncomputable def energy2 {n M t : ℕ} (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin M,
    if i ≠ j then ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) / (M : ℝ) ^ 2

private noncomputable def energy3 {n M t : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (q : ℕ) (χ : Fin n → Fin n → Fin t) : ℝ :=
  (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
    else 0) / ((M : ℝ) * (q : ℝ)) ^ 3

private noncomputable def irregPairCount {n M t : ℕ} (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) (η : ℝ) : ℕ :=
  by classical
     exact ((Finset.univ : Finset (Fin M × Fin M)).filter fun p =>
       p.1 ≠ p.2 ∧ ∃ a : Fin t, ¬ IsC4Regular χ a (V p.1) (V p.2) η).card

private lemma pairInd_nonneg {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t) (x y : Fin n) :
    0 ≤ pairInd χ a x y := by unfold pairInd; split_ifs <;> norm_num

private lemma pairInd_le_one {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t) (x y : Fin n) :
    pairInd χ a x y ≤ 1 := by unfold pairInd; split_ifs <;> norm_num

private lemma sum_pairInd_eq_one {n t : ℕ} (χ : Fin n → Fin n → Fin t) (x y : Fin n) :
    ∑ a : Fin t, pairInd χ a x y = 1 := by
  simp [pairInd]

private lemma pairDens_nonneg {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t)
    (X Y : Finset (Fin n)) : 0 ≤ pairDens χ a X Y := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pairInd_nonneg χ a x y

private lemma pairDens_le_one {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a : Fin t)
    (X Y : Finset (Fin n)) : pairDens χ a X Y ≤ 1 := by
  unfold pairDens
  by_cases h0 : (X.card : ℝ) * (Y.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    calc ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y
        ≤ ∑ _x ∈ X, ∑ _y ∈ Y, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pairInd_le_one χ a x y
      _ = (X.card : ℝ) * (Y.card : ℝ) := by simp

private lemma sum_pairDens_eq_one {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∑ a : Fin t, pairDens χ a X Y = 1 := by
  unfold pairDens
  rw [← Finset.sum_div]
  have hden : (X.card : ℝ) * (Y.card : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have h2 : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
    positivity
  rw [div_eq_one_iff_eq hden]
  calc ∑ a : Fin t, ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y
      = ∑ x ∈ X, ∑ a : Fin t, ∑ y ∈ Y, pairInd χ a x y := Finset.sum_comm
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ a : Fin t, pairInd χ a x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ _x ∈ X, ∑ _y ∈ Y, (1 : ℝ) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sum_pairInd_eq_one χ x y
    _ = (X.card : ℝ) * (Y.card : ℝ) := by simp

private lemma energy2_nonneg {n M t : ℕ} (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) : 0 ≤ energy2 V χ := by
  apply div_nonneg _ (by positivity)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun a _ => sq_nonneg _
  · exact le_rfl

private lemma energy2_le_one {n M t : ℕ} (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) : energy2 V χ ≤ 1 := by
  unfold energy2
  by_cases hM : M = 0
  · subst hM; simp
  · have hMpos : (0 : ℝ) < (M : ℝ) ^ 2 := by
      have : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      positivity
    rw [div_le_one hMpos]
    have hcell : ∀ i j : Fin M,
        (if i ≠ j then ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) ≤ 1 := by
      intro i j
      split_ifs
      · by_cases hne : (V i).Nonempty ∧ (V j).Nonempty
        · calc ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2
              ≤ ∑ a : Fin t, pairDens χ a (V i) (V j) :=
                Finset.sum_le_sum fun a _ => by
                  nlinarith [pairDens_nonneg χ a (V i) (V j), pairDens_le_one χ a (V i) (V j)]
            _ = 1 := sum_pairDens_eq_one χ hne.1 hne.2
        · have h0 : ∀ a : Fin t, pairDens χ a (V i) (V j) = 0 := by
            intro a; unfold pairDens
            rcases not_and_or.mp hne with h1 | h2
            · simp [Finset.not_nonempty_iff_eq_empty.mp h1]
            · simp [Finset.not_nonempty_iff_eq_empty.mp h2]
          simp [h0]
      · norm_num
    calc ∑ i : Fin M, ∑ j : Fin M,
          (if i ≠ j then ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0)
        ≤ ∑ _i : Fin M, ∑ _j : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell i j
      _ = (M : ℝ) ^ 2 := by simp [sq]

private lemma triadInd_nonneg {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (x y z : Fin n) : 0 ≤ triadInd χ a b c x y z :=
  mul_nonneg (mul_nonneg (pairInd_nonneg χ a x y) (pairInd_nonneg χ b y z)) (pairInd_nonneg χ c x z)

private lemma triadInd_le_one {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (x y z : Fin n) : triadInd χ a b c x y z ≤ 1 := by
  have h1 := pairInd_nonneg χ a x y; have h2 := pairInd_le_one χ a x y
  have h3 := pairInd_nonneg χ b y z; have h4 := pairInd_le_one χ b y z
  have h5 := pairInd_nonneg χ c x z; have h6 := pairInd_le_one χ c x z
  have h12 : pairInd χ a x y * pairInd χ b y z ≤ 1 := by nlinarith
  have h12' : 0 ≤ pairInd χ a x y * pairInd χ b y z := mul_nonneg h1 h3
  unfold triadInd; nlinarith

private lemma hInd_nonneg {n : ℕ} (H : Edges n) (x y z : Fin n) : 0 ≤ hInd H x y z := by
  classical unfold hInd; split_ifs <;> norm_num

private lemma hInd_le_one {n : ℕ} (H : Edges n) (x y z : Fin n) : hInd H x y z ≤ 1 := by
  classical unfold hInd; split_ifs <;> norm_num

private lemma triadCount_nonneg {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (X Y Z : Finset (Fin n)) : 0 ≤ triadCount χ a b c X Y Z :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    triadInd_nonneg χ a b c x y z

private lemma triadEdges_nonneg {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) : 0 ≤ triadEdges H χ a b c X Y Z :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (hInd_nonneg H x y z) (triadInd_nonneg χ a b c x y z)

private lemma triadEdges_le_triadCount {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) :
    triadEdges H χ a b c X Y Z ≤ triadCount χ a b c X Y Z :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => by
    nlinarith [hInd_le_one H x y z, triadInd_nonneg χ a b c x y z]

private lemma triadDens_nonneg {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) : 0 ≤ triadDens H χ a b c X Y Z :=
  div_nonneg (triadEdges_nonneg H χ a b c X Y Z) (triadCount_nonneg χ a b c X Y Z)

private lemma triadDens_le_one {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) : triadDens H χ a b c X Y Z ≤ 1 := by
  unfold triadDens
  by_cases h0 : triadCount χ a b c X Y Z = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < triadCount χ a b c X Y Z :=
      lt_of_le_of_ne (triadCount_nonneg χ a b c X Y Z) (Ne.symm h0)
    rw [div_le_one hpos]
    exact triadEdges_le_triadCount H χ a b c X Y Z

private lemma triadCount_mul_triadDens_sq {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) :
    triadCount χ a b c X Y Z * (triadDens H χ a b c X Y Z) ^ 2 =
      (triadEdges H χ a b c X Y Z) ^ 2 / triadCount χ a b c X Y Z := by
  unfold triadDens
  by_cases h0 : triadCount χ a b c X Y Z = 0
  · simp [h0]
  · rw [div_pow, sq (triadCount χ a b c X Y Z), mul_div_assoc', mul_div_mul_left _ _ h0]

private lemma sum_triadCount_eq {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    (X Y Z : Finset (Fin n)) :
    ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, triadCount χ a b c X Y Z =
      (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by
  unfold triadCount triadInd
  have hpt : ∀ x y z : Fin n,
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        pairInd χ a x y * pairInd χ b y z * pairInd χ c x z = 1 := by
    intro x y z
    have h1 : ∀ a b : Fin t, (∑ c : Fin t, pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
        pairInd χ a x y * pairInd χ b y z := fun a b => by
      rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
    simp_rw [h1]
    have h2 : ∀ a : Fin t, (∑ b : Fin t, pairInd χ a x y * pairInd χ b y z) = pairInd χ a x y :=
      fun a => by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
    simp_rw [h2]
    exact sum_pairInd_eq_one χ x y
  let F : (Fin t × Fin t × Fin t) → (Fin n × Fin n × Fin n) → ℝ :=
    fun p u => pairInd χ p.1 u.1 u.2.1 * pairInd χ p.2.1 u.2.1 u.2.2 * pairInd χ p.2.2 u.1 u.2.2
  have hL : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
      pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
      ∑ p : Fin t × Fin t × Fin t, ∑ u ∈ X ×ˢ (Y ×ˢ Z), F p u := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_product]
  have hR : (∑ u ∈ X ×ˢ (Y ×ˢ Z), ∑ p : Fin t × Fin t × Fin t, F p u) =
      (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by
    have h1 : ∀ u : Fin n × Fin n × Fin n, (∑ p : Fin t × Fin t × Fin t, F p u) = 1 := by
      intro ⟨x, y, z⟩
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact hpt x y z
    simp_rw [h1]
    simp [mul_assoc]
  rw [hL, Finset.sum_comm, hR]

private lemma energy3_nonneg {n M t : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (q : ℕ) (χ : Fin n → Fin n → Fin t) : 0 ≤ energy3 H V q χ := by
  apply div_nonneg _ (by positivity)
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (triadCount_nonneg χ a b c (V i) (V j) (V k)) (sq_nonneg _)
  · exact le_rfl

private lemma energy3_le_one {n M t q : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (hcard : ∀ i, (V i).card = q) (χ : Fin n → Fin n → Fin t) : energy3 H V q χ ≤ 1 := by
  unfold energy3
  by_cases h0 : ((M : ℝ) * (q : ℝ)) ^ 3 = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < ((M : ℝ) * (q : ℝ)) ^ 3 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    have hcell : ∀ i j k : Fin M,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
        else 0) ≤ (q : ℝ) ^ 3 := by
      intro i j k
      split_ifs
      · calc ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
            ≤ ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, triadCount χ a b c (V i) (V j) (V k) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
                have htc := triadCount_nonneg χ a b c (V i) (V j) (V k)
                have hd0 := triadDens_nonneg H χ a b c (V i) (V j) (V k)
                have hd1 := triadDens_le_one H χ a b c (V i) (V j) (V k)
                have hsq : (triadDens H χ a b c (V i) (V j) (V k)) ^ 2 ≤ 1 := by nlinarith
                exact mul_le_of_le_one_right htc hsq
          _ = ((V i).card : ℝ) * ((V j).card : ℝ) * ((V k).card : ℝ) :=
              sum_triadCount_eq χ (V i) (V j) (V k)
          _ = (q : ℝ) ^ 3 := by simp [hcard]; ring
      · positivity
    calc ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
          else 0)
        ≤ ∑ _i : Fin M, ∑ _j : Fin M, ∑ _k : Fin M, (q : ℝ) ^ 3 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hcell i j k
      _ = ((M : ℝ) * (q : ℝ)) ^ 3 := by simp; ring

private lemma sq_div_sum_le_sum_sq_div {ι : Type*} (s : Finset ι) (e m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (he : ∀ i ∈ s, m i = 0 → e i = 0) :
    (∑ i ∈ s, e i) ^ 2 / (∑ i ∈ s, m i) ≤ ∑ i ∈ s, (e i) ^ 2 / m i := by
  have hm_sum_nonneg : 0 ≤ ∑ i ∈ s, m i := Finset.sum_nonneg hm
  by_cases h0 : ∑ i ∈ s, m i = 0
  · rw [h0, div_zero]
    exact Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hm i hi)
  · have hpos : 0 < ∑ i ∈ s, m i := lt_of_le_of_ne hm_sum_nonneg (Ne.symm h0)
    rw [div_le_iff₀ hpos, mul_comm]
    have hfac : ∀ i ∈ s, e i = Real.sqrt (m i) * (e i / Real.sqrt (m i)) := by
      intro i hi
      by_cases hmi : m i = 0
      · simp [hmi, he i hi hmi]
      · have hsq : Real.sqrt (m i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hm i hi) (Ne.symm hmi)))
        exact (mul_div_cancel₀ _ hsq).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (m i))
      (fun i => e i / Real.sqrt (m i))
    rw [Finset.sum_congr rfl hfac]
    refine hcs.trans (le_of_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hm i hi)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [div_pow, Real.sq_sqrt (hm i hi)]

private lemma sq_div_sub_bound {e e' m m' : ℝ}
    (he' : 0 ≤ e') (hee' : e' ≤ e) (hem : e ≤ m) (he'm' : e' ≤ m')
    (hm' : 0 ≤ m') (hmm' : m' ≤ m) :
    e ^ 2 / m - 2 * (e - e') ≤ e' ^ 2 / m' := by
  by_cases hm0 : m = 0
  · have he0 : e = 0 := by linarith
    have he'0 : e' = 0 := by linarith
    have hm'0 : m' = 0 := by linarith
    simp [hm0, he0, he'0, hm'0]
  · have hm_pos : 0 < m := lt_of_le_of_ne (by linarith) (Ne.symm hm0)
    by_cases hm'0 : m' = 0
    · have he'0 : e' = 0 := by linarith
      rw [hm'0, he'0, div_zero, sub_zero]
      have h1 : e ^ 2 / m ≤ e := by rw [div_le_iff₀ hm_pos]; nlinarith
      linarith
    · have hm'_pos : 0 < m' := lt_of_le_of_ne hm' (Ne.symm hm'0)
      have hmono : e' ^ 2 / m ≤ e' ^ 2 / m' := by
        rw [div_le_div_iff₀ hm_pos hm'_pos]
        exact mul_le_mul_of_nonneg_left hmm' (sq_nonneg e')
      have hgap : (e ^ 2 - e' ^ 2) / m ≤ 2 * (e - e') := by
        rw [div_le_iff₀ hm_pos]
        have hfac : e ^ 2 - e' ^ 2 = (e + e') * (e - e') := by ring
        rw [hfac]
        have hsum : e + e' ≤ 2 * m := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hsum (show 0 ≤ e - e' by linarith)]
      have hsub : e ^ 2 / m - e' ^ 2 / m = (e ^ 2 - e' ^ 2) / m := (sub_div _ _ _).symm
      linarith

private lemma disjoint_chunks_of_card {α : Type*} [DecidableEq α] (q : ℕ) :
    ∀ (m : ℕ) (S : Finset α), m * q ≤ S.card →
      ∃ C : Fin m → Finset α,
        (∀ i, C i ⊆ S) ∧ (∀ i, (C i).card = q) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  intro m
  induction m with
  | zero =>
    intro S _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hS
    have hq_le : q ≤ S.card := by
      have : 1 * q ≤ (m + 1) * q := Nat.mul_le_mul_right q (Nat.succ_pos m)
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hq_le
    have hrem : m * q ≤ (S \ A).card := by
      rw [Finset.card_sdiff_of_subset hAsub, hAcard]
      have : (m + 1) * q = m * q + q := by ring
      omega
    obtain ⟨C, hCsub, hCcard, hCdisj⟩ := ih (S \ A) hrem
    refine ⟨Fin.cons A C, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hAsub (fun j => (hCsub j).trans Finset.sdiff_subset) i
    · intro i
      refine Fin.cases hAcard hCcard i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
        exact Disjoint.mono_right (hCsub j') disjoint_sdiff_self_right
      · refine Fin.cases (fun _ => ?_) (fun j' h => ?_) j
        · exact Disjoint.mono_left (hCsub i') disjoint_sdiff_self_left
        · exact hCdisj i' j' (fun heq => h (congrArg Fin.succ heq))

/-!
### Section 1.1: General 2-Graph C4-Norm Counting Lemma
-/

private lemma bipartite_c4_bound {α β : Type*} (X : Finset α) (Y : Finset β)
    (h : α → β → ℝ) (A : α → ℝ) (B : β → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hA : ∀ a ∈ X, |A a| ≤ 1) (hB : ∀ b ∈ Y, |B b| ≤ 1)
    (hc4 : c4Sum X Y h ≤ η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2) :
    |∑ a ∈ X, ∑ b ∈ Y, h a b * A a * B b| ≤ η * (X.card : ℝ) * (Y.card : ℝ) := by
  let S : ℝ := ∑ a ∈ X, ∑ b ∈ Y, h a b * A a * B b
  have hS_rew : S = ∑ a ∈ X, A a * (∑ b ∈ Y, h a b * B b) := by
    simp only [S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hA2 : ∑ a ∈ X, (A a) ^ 2 ≤ (X.card : ℝ) := by
    calc ∑ a ∈ X, (A a) ^ 2
        ≤ ∑ _a ∈ X, (1 : ℝ) := Finset.sum_le_sum fun a ha => by
          have := sq_le_sq.mpr (show |A a| ≤ |(1 : ℝ)| by simpa using hA a ha)
          linarith
      _ = (X.card : ℝ) := by simp
  have hstep1 : S ^ 2 ≤ (X.card : ℝ) * ∑ b1 ∈ Y, ∑ b2 ∈ Y,
      (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2) := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq X A (fun a => ∑ b ∈ Y, h a b * B b)
    have hsq_nonneg : 0 ≤ ∑ a ∈ X, (∑ b ∈ Y, h a b * B b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ X, (∑ b ∈ Y, h a b * B b) ^ 2 =
        ∑ b1 ∈ Y, ∑ b2 ∈ Y, (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2) := by
      calc ∑ a ∈ X, (∑ b ∈ Y, h a b * B b) ^ 2
          = ∑ a ∈ X, ∑ b1 ∈ Y, ∑ b2 ∈ Y, (h a b1 * B b1) * (h a b2 * B b2) :=
            Finset.sum_congr rfl fun a _ => by rw [sq, Finset.sum_mul_sum]
        _ = ∑ b1 ∈ Y, ∑ a ∈ X, ∑ b2 ∈ Y, (h a b1 * B b1) * (h a b2 * B b2) := Finset.sum_comm
        _ = ∑ b1 ∈ Y, ∑ b2 ∈ Y, ∑ a ∈ X, (h a b1 * B b1) * (h a b2 * B b2) :=
            Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
        _ = ∑ b1 ∈ Y, ∑ b2 ∈ Y, (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2) :=
            Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring
    rw [hS_rew, ← hexp]
    exact hcs1.trans (mul_le_mul_of_nonneg_right hA2 hsq_nonneg)
  have hB2 : ∑ p ∈ Y ×ˢ Y, (B p.1 * B p.2) ^ 2 ≤ (Y.card : ℝ) ^ 2 := by
    calc ∑ p ∈ Y ×ˢ Y, (B p.1 * B p.2) ^ 2
        ≤ ∑ _p ∈ Y ×ˢ Y, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have h1 := hB p.1 hp1; have h2 := hB p.2 hp2
          have h12 : |B p.1 * B p.2| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
          have := sq_le_sq.mpr (show |B p.1 * B p.2| ≤ |(1 : ℝ)| by simpa using h12)
          linarith
      _ = (Y.card : ℝ) ^ 2 := by simp [sq]
  have hstep2 : (∑ b1 ∈ Y, ∑ b2 ∈ Y, (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2)) ^ 2 ≤
      (Y.card : ℝ) ^ 2 * c4Sum X Y h := by
    rw [← Finset.sum_product']
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Y ×ˢ Y)
      (fun p => B p.1 * B p.2) (fun p => ∑ a ∈ X, h a p.1 * h a p.2)
    have hsq_nonneg : 0 ≤ ∑ p ∈ Y ×ˢ Y, (∑ a ∈ X, h a p.1 * h a p.2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp2 : ∑ p ∈ Y ×ˢ Y, (∑ a ∈ X, h a p.1 * h a p.2) ^ 2 = c4Sum X Y h := by
      rw [Finset.sum_product]
      unfold c4Sum
      calc ∑ y1 ∈ Y, ∑ y2 ∈ Y, (∑ x ∈ X, h x y1 * h x y2) ^ 2
          = ∑ y1 ∈ Y, ∑ y2 ∈ Y, ∑ x1 ∈ X, ∑ x2 ∈ X, (h x1 y1 * h x1 y2) * (h x2 y1 * h x2 y2) :=
            Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => by
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ y1 ∈ Y, ∑ x1 ∈ X, ∑ y2 ∈ Y, ∑ x2 ∈ X, h x1 y1 * h x1 y2 * h x2 y1 * h x2 y2 :=
            Finset.sum_congr rfl fun y1 _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x1 _ =>
                Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x2 _ => by ring
        _ = ∑ x1 ∈ X, ∑ y1 ∈ Y, ∑ x2 ∈ X, ∑ y2 ∈ Y, h x1 y1 * h x1 y2 * h x2 y1 * h x2 y2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x1 _ =>
              Finset.sum_congr rfl fun y1 _ => Finset.sum_comm
        _ = ∑ x1 ∈ X, ∑ x2 ∈ X, ∑ y1 ∈ Y, ∑ y2 ∈ Y, h x1 y1 * h x1 y2 * h x2 y1 * h x2 y2 :=
            Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
    rw [← hexp2]
    exact hcs2.trans (mul_le_mul_of_nonneg_right hB2 hsq_nonneg)
  have hS4 : |S| ^ 4 ≤ (η * (X.card : ℝ) * (Y.card : ℝ)) ^ 4 := by
    have h1 : (S ^ 2) ^ 2 ≤ ((X.card : ℝ) * ∑ b1 ∈ Y, ∑ b2 ∈ Y,
        (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S) hstep1 2
    have h2 : |S| ^ 4 = (S ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [h2]
    calc (S ^ 2) ^ 2
        ≤ (X.card : ℝ) ^ 2 * (∑ b1 ∈ Y, ∑ b2 ∈ Y,
            (B b1 * B b2) * (∑ a ∈ X, h a b1 * h a b2)) ^ 2 := by
          rw [← mul_pow]; exact h1
      _ ≤ (X.card : ℝ) ^ 2 * ((Y.card : ℝ) ^ 2 * c4Sum X Y h) :=
          mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
      _ ≤ (X.card : ℝ) ^ 2 * ((Y.card : ℝ) ^ 2 * (η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc4 (sq_nonneg _)) (sq_nonneg _)
      _ = (η * (X.card : ℝ) * (Y.card : ℝ)) ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hS4

private lemma sum_piFinset_split2 {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (X : ι → Finset α) {u v : ι} (huv : u ≠ v) (F : (ι → α) → ℝ) :
    ∑ x ∈ Fintype.piFinset X, F x =
      ∑ r ∈ Fintype.piFinset (fun w : {w : ι // w ≠ u ∧ w ≠ v} => X w.1),
        ∑ a ∈ X u, ∑ b ∈ X v,
          F (fun w => if h1 : w = u then a else if h2 : w = v then b else r ⟨w, h1, h2⟩) := by
  let S := Fintype.piFinset (fun w : {w : ι // w ≠ u ∧ w ≠ v} => X w.1)
  have hprod : (∑ r ∈ S, ∑ a ∈ X u, ∑ b ∈ X v,
      F (fun w => if h1 : w = u then a else if h2 : w = v then b else r ⟨w, h1, h2⟩)) =
      ∑ p ∈ S ×ˢ (X u ×ˢ X v),
        F (fun w => if h1 : w = u then p.2.1 else if h2 : w = v then p.2.2 else p.1 ⟨w, h1, h2⟩) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_product]
  rw [hprod]
  symm
  refine Finset.sum_bij
    (fun p _ w => if h1 : w = u then p.2.1 else if h2 : w = v then p.2.2 else p.1 ⟨w, h1, h2⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro w
    by_cases h1 : w = u
    · subst h1; simp [hp.2.1]
    · by_cases h2 : w = v
      · subst h2; simp [h1, hp.2.2]
      · simp [h1, h2, hp.1 ⟨w, h1, h2⟩]
  · intro p1 _ p2 _ heq
    have hu := congrFun heq u
    have hv := congrFun heq v
    simp only [↓reduceDIte, huv.symm] at hu hv
    refine Prod.ext (funext fun ⟨w, hw1, hw2⟩ => ?_) (Prod.ext hu hv)
    have hw := congrFun heq w
    simp only [hw1, hw2, ↓reduceDIte] at hw
    exact hw
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    refine ⟨(fun w => x w.1, x u, x v), ?_, ?_⟩
    · simp only [S, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun w => hx w.1, hx u, hx v⟩
    · funext w
      by_cases h1 : w = u
      · subst h1; simp
      · by_cases h2 : w = v
        · subst h2; simp [h1]
        · simp [h1, h2]
  · intro _ _; rfl

private lemma list_prod_abs_le_one {β : Type*} (L : List β) (f : β → ℝ)
    (hf : ∀ x ∈ L, |f x| ≤ 1) : |(L.map f).prod| ≤ 1 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    have h1 : |f a| ≤ 1 := hf a (by simp)
    have h2 : |(t.map f).prod| ≤ 1 := ih fun x hx => hf x (by simp [hx])
    exact mul_le_one₀ h1 (abs_nonneg _) h2

private lemma list_prod_filter_split {β : Type*} (L : List β) (p : β → Bool) (f : β → ℝ) :
    (L.map f).prod = ((L.filter p).map f).prod * ((L.filter (fun x => !p x)).map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a <;> simp [hpa, ih] <;> ring

private lemma c4_counting_single_step {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (X : ι → Finset α) {u v : ι} (huv : u ≠ v)
    (h : α → α → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hc4 : c4Sum (X u) (X v) h ≤ η ^ 4 * ((X u).card : ℝ) ^ 2 * ((X v).card : ℝ) ^ 2)
    (E : List (ι × ι))
    (hdisj : ∀ e ∈ E, ¬ (e.1 = u ∧ e.2 = v) ∧ ¬ (e.1 = v ∧ e.2 = u))
    (f : ι × ι → α → α → ℝ)
    (hf : ∀ e ∈ E, ∀ x ∈ X e.1, ∀ y ∈ X e.2, |f e x y| ≤ 1) :
    |∑ x ∈ Fintype.piFinset X, h (x u) (x v) * (E.map fun e => f e (x e.1) (x e.2)).prod| ≤
      η * ∏ i : ι, ((X i).card : ℝ) := by
  let S := Fintype.piFinset (fun w : {w : ι // w ≠ u ∧ w ≠ v} => X w.1)
  let mkX : ({w : ι // w ≠ u ∧ w ≠ v} → α) → α → α → (ι → α) :=
    fun r a b w => if h1 : w = u then a else if h2 : w = v then b else r ⟨w, h1, h2⟩
  let EA := E.filter (fun e => decide (e.1 ≠ v ∧ e.2 ≠ v))
  let EB := E.filter (fun e => !decide (e.1 ≠ v ∧ e.2 ≠ v))
  have hmk_u : ∀ r a b, mkX r a b u = a := fun _ _ _ => by simp [mkX]
  have hmk_v : ∀ r a b, mkX r a b v = b := fun _ _ _ => by simp [mkX, huv.symm]
  have hmk_ne_v : ∀ r a b1 b2 w, w ≠ v → mkX r a b1 w = mkX r a b2 w := by
    intro r a b1 b2 w hw; simp only [mkX]; split_ifs <;> rfl
  have hmk_ne_u : ∀ r a1 a2 b w, w ≠ u → mkX r a1 b w = mkX r a2 b w := by
    intro r a1 a2 b w hw; simp only [mkX, hw, ↓reduceDIte]
  have hcard_eq : (S.card : ℝ) * ((X u).card : ℝ) * ((X v).card : ℝ) = ∏ i : ι, ((X i).card : ℝ) := by
    have h1 := sum_piFinset_split2 X huv (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [Fintype.card_piFinset, Nat.cast_prod] at h1
    linarith
  rw [sum_piFinset_split2 X huv]
  calc |∑ r ∈ S, ∑ a ∈ X u, ∑ b ∈ X v,
        h (mkX r a b u) (mkX r a b v) * (E.map fun e => f e (mkX r a b e.1) (mkX r a b e.2)).prod|
      ≤ ∑ r ∈ S, |∑ a ∈ X u, ∑ b ∈ X v,
        h (mkX r a b u) (mkX r a b v) * (E.map fun e => f e (mkX r a b e.1) (mkX r a b e.2)).prod| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (η * ((X u).card : ℝ) * ((X v).card : ℝ)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        simp only [S, Fintype.mem_piFinset] at hr
        by_cases hXu : (X u).Nonempty
        · by_cases hXv : (X v).Nonempty
          · obtain ⟨a0, ha0⟩ := hXu
            obtain ⟨b0, hb0⟩ := hXv
            let A : α → ℝ := fun a => (EA.map fun e => f e (mkX r a b0 e.1) (mkX r a b0 e.2)).prod
            let B : α → ℝ := fun b => (EB.map fun e => f e (mkX r a0 b e.1) (mkX r a0 b e.2)).prod
            have hmk_mem : ∀ a ∈ X u, ∀ b ∈ X v, ∀ w : ι, mkX r a b w ∈ X w := by
              intro a ha b hb w
              by_cases h1 : w = u
              · subst h1; simpa [mkX] using ha
              · by_cases h2 : w = v
                · subst h2; simpa [mkX, h1] using hb
                · simpa [mkX, h1, h2] using hr ⟨w, h1, h2⟩
            have hrew : ∑ a ∈ X u, ∑ b ∈ X v,
                h (mkX r a b u) (mkX r a b v) * (E.map fun e => f e (mkX r a b e.1) (mkX r a b e.2)).prod =
                ∑ a ∈ X u, ∑ b ∈ X v, h a b * A a * B b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hmk_u, hmk_v, list_prod_filter_split E (fun e => decide (e.1 ≠ v ∧ e.2 ≠ v))]
              have hEA_eq : (EA.map fun e => f e (mkX r a b e.1) (mkX r a b e.2)) =
                  (EA.map fun e => f e (mkX r a b0 e.1) (mkX r a b0 e.2)) := by
                refine List.map_congr_left fun e he => ?_
                have hnev : e.1 ≠ v ∧ e.2 ≠ v := by simpa [EA] using (List.mem_filter.mp he).2
                rw [hmk_ne_v r a b b0 e.1 hnev.1, hmk_ne_v r a b b0 e.2 hnev.2]
              have hEB_eq : (EB.map fun e => f e (mkX r a b e.1) (mkX r a b e.2)) =
                  (EB.map fun e => f e (mkX r a0 b e.1) (mkX r a0 b e.2)) := by
                refine List.map_congr_left fun e he => ?_
                have hmemE : e ∈ E := (List.mem_filter.mp he).1
                have hev : e.1 = v ∨ e.2 = v := by
                  have := (List.mem_filter.mp he).2
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and_or, not_not] at this
                  exact this
                have hneu : e.1 ≠ u ∧ e.2 ≠ u := by
                  have hd := hdisj e hmemE
                  rcases hev with h1 | h2
                  · exact ⟨h1 ▸ huv.symm, fun h2 => hd.2 ⟨h1, h2⟩⟩
                  · exact ⟨fun h1 => hd.1 ⟨h1, h2⟩, h2 ▸ huv.symm⟩
                rw [hmk_ne_u r a a0 b e.1 hneu.1, hmk_ne_u r a a0 b e.2 hneu.2]
              rw [hEA_eq, hEB_eq, mul_assoc]
            rw [hrew]
            refine bipartite_c4_bound (X u) (X v) h A B η hη ?_ ?_ hc4
            · intro a ha
              refine list_prod_abs_le_one EA _ fun e he => ?_
              exact hf e (List.mem_filter.mp he).1 _ (hmk_mem a ha b0 hb0 e.1) _ (hmk_mem a ha b0 hb0 e.2)
            · intro b hb
              refine list_prod_abs_le_one EB _ fun e he => ?_
              exact hf e (List.mem_filter.mp he).1 _ (hmk_mem a0 ha0 b hb e.1) _ (hmk_mem a0 ha0 b hb e.2)
          · have hXv0 : X v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXv
            simp [hXv0]
        · have hXu0 : X u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXu
          simp [hXu0]
    _ = η * ∏ i : ι, ((X i).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← hcard_eq]; ring

private lemma c4_counting_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (X : ι → Finset α)
    (E : List (ι × ι))
    (hSimple : ∀ e ∈ E, e.1 ≠ e.2)
    (hNodup : E.Pairwise (fun e1 e2 => ¬ (e1.1 = e2.1 ∧ e1.2 = e2.2) ∧ ¬ (e1.1 = e2.2 ∧ e1.2 = e2.1)))
    (g : ι × ι → α → α → ℝ) (p : ι × ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hg : ∀ e ∈ E, ∀ x ∈ X e.1, ∀ y ∈ X e.2, |g e x y| ≤ 1)
    (hp : ∀ e ∈ E, |p e| ≤ 1)
    (hc4 : ∀ e ∈ E, c4Sum (X e.1) (X e.2) (fun x y => g e x y - p e) ≤
      η ^ 4 * ((X e.1).card : ℝ) ^ 2 * ((X e.2).card : ℝ) ^ 2) :
    |∑ x ∈ Fintype.piFinset X, (E.map fun e => g e (x e.1) (x e.2)).prod
     - (E.map p).prod * ∏ i : ι, ((X i).card : ℝ)|
    ≤ (E.length : ℝ) * η * ∏ i : ι, ((X i).card : ℝ) := by
  induction E with
  | nil =>
    simp [Fintype.card_piFinset]
  | cons e E' ih =>
    have he_ne : e.1 ≠ e.2 := hSimple e (by simp)
    have hE'_simple : ∀ e' ∈ E', e'.1 ≠ e'.2 := fun e' he' => hSimple e' (by simp [he'])
    have hE'_pair := List.pairwise_cons.mp hNodup
    have hdisj : ∀ e' ∈ E', ¬ (e'.1 = e.1 ∧ e'.2 = e.2) ∧ ¬ (e'.1 = e.2 ∧ e'.2 = e.1) := by
      intro e' he'
      have h := hE'_pair.1 e' he'
      exact ⟨fun ⟨h1, h2⟩ => h.1 ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => h.2 ⟨h2.symm, h1.symm⟩⟩
    have hih := ih hE'_simple hE'_pair.2
      (fun e' he' => hg e' (by simp [he']))
      (fun e' he' => hp e' (by simp [he']))
      (fun e' he' => hc4 e' (by simp [he']))
    have hstep := c4_counting_single_step X he_ne (fun x y => g e x y - p e) η hη
      (hc4 e (by simp)) E' hdisj g (fun e' he' => hg e' (by simp [he']))
    have hsplit : (∑ x ∈ Fintype.piFinset X, ((e :: E').map fun e' => g e' (x e'.1) (x e'.2)).prod) -
        ((e :: E').map p).prod * ∏ i : ι, ((X i).card : ℝ) =
        (∑ x ∈ Fintype.piFinset X, (g e (x e.1) (x e.2) - p e) *
          (E'.map fun e' => g e' (x e'.1) (x e'.2)).prod) +
        p e * ((∑ x ∈ Fintype.piFinset X, (E'.map fun e' => g e' (x e'.1) (x e'.2)).prod) -
          (E'.map p).prod * ∏ i : ι, ((X i).card : ℝ)) := by
      simp only [List.map_cons, List.prod_cons, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit]
    have htri := abs_add_le
      (∑ x ∈ Fintype.piFinset X, (g e (x e.1) (x e.2) - p e) *
        (E'.map fun e' => g e' (x e'.1) (x e'.2)).prod)
      (p e * ((∑ x ∈ Fintype.piFinset X, (E'.map fun e' => g e' (x e'.1) (x e'.2)).prod) -
        (E'.map p).prod * ∏ i : ι, ((X i).card : ℝ)))
    have hpe : |p e| ≤ 1 := hp e (by simp)
    have h2 : |p e * ((∑ x ∈ Fintype.piFinset X, (E'.map fun e' => g e' (x e'.1) (x e'.2)).prod) -
        (E'.map p).prod * ∏ i : ι, ((X i).card : ℝ))| ≤
        (E'.length : ℝ) * η * ∏ i : ι, ((X i).card : ℝ) := by
      rw [abs_mul]
      calc |p e| * |_ - _|
          ≤ 1 * ((E'.length : ℝ) * η * ∏ i : ι, ((X i).card : ℝ)) :=
            mul_le_mul hpe hih (abs_nonneg _) (by norm_num)
        _ = (E'.length : ℝ) * η * ∏ i : ι, ((X i).card : ℝ) := one_mul _
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma c4_count_triangle {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (η : ℝ) (hη : 0 ≤ η)
    (h12 : IsC4Regular χ a X Y η) (h23 : IsC4Regular χ b Y Z η) (h13 : IsC4Regular χ c X Z η) :
    |triadCount χ a b c X Y Z -
      pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z *
        ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ))| ≤
      3 * η * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)) := by
  let dom : Fin 3 → Finset (Fin n) := ![X, Y, Z]
  let E : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (0, 2)]
  let g : Fin 3 × Fin 3 → Fin n → Fin n → ℝ := fun e x y =>
    if e = (0, 1) then pairInd χ a x y else if e = (1, 2) then pairInd χ b x y else pairInd χ c x y
  let p : Fin 3 × Fin 3 → ℝ := fun e =>
    if e = (0, 1) then pairDens χ a X Y else if e = (1, 2) then pairDens χ b Y Z else pairDens χ c X Z
  have hcnt := c4_counting_sum dom E (by decide) (by decide) g p η hη
    (fun e he x _ y _ => by
      simp only [g]; split_ifs <;>
        · rw [abs_of_nonneg (pairInd_nonneg _ _ _ _)]; exact pairInd_le_one _ _ _ _)
    (fun e he => by
      simp only [p]; split_ifs <;>
        · rw [abs_of_nonneg (pairDens_nonneg _ _ _ _)]; exact pairDens_le_one _ _ _ _)
    (fun e he => by
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simpa [IsC4Regular, dom, g, p] using h12
      · simpa [IsC4Regular, dom, g, p] using h23
      · simpa [IsC4Regular, dom, g, p] using h13)
  have hprod_card : (∏ i : Fin 3, ((dom i).card : ℝ)) = (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by
    simp [Fin.prod_univ_three, dom, mul_assoc]
  have hsum_eq : ∑ x ∈ Fintype.piFinset dom, (E.map fun e => g e (x e.1) (x e.2)).prod =
      triadCount χ a b c X Y Z := by
    unfold triadCount triadInd
    have hbij : ∑ x ∈ Fintype.piFinset dom, (E.map fun e => g e (x e.1) (x e.2)).prod =
        ∑ q ∈ X ×ˢ (Y ×ˢ Z), pairInd χ a q.1 q.2.1 * pairInd χ b q.2.1 q.2.2 * pairInd χ c q.1 q.2.2 := by
      refine Finset.sum_bij (fun x _ => (x 0, x 1, x 2)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Fintype.mem_piFinset, dom] at hx
        exact Finset.mem_product.mpr ⟨hx 0, Finset.mem_product.mpr ⟨hx 1, hx 2⟩⟩
      · intro x1 _ x2 _ heq; funext i; fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg (fun p => p.2.1) heq
        · exact congrArg (fun p => p.2.2) heq
      · intro ⟨x, y, z⟩ hxyz
        simp only [Finset.mem_product] at hxyz
        refine ⟨![x, y, z], ?_, rfl⟩
        simp only [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [dom, hxyz]
      · intro x _; simp [E, g, mul_assoc]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_product _ _ _
  have hmap_p : (E.map p).prod = pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z := by
    simp [E, p, mul_assoc]
  rw [hsum_eq, hmap_p, hprod_card] at hcnt
  simpa [E] using hcnt

private def octEdgeProd {n t : ℕ} (χ : Fin n → Fin n → Fin t) (a b c : Fin t)
    (s u : Fin n × Fin n × Fin n) : ℝ :=
  pairInd χ a s.1 s.2.1 * pairInd χ a s.1 u.2.1 * pairInd χ a u.1 s.2.1 * pairInd χ a u.1 u.2.1 *
  pairInd χ b s.2.1 s.2.2 * pairInd χ b s.2.1 u.2.2 * pairInd χ b u.2.1 s.2.2 * pairInd χ b u.2.1 u.2.2 *
  pairInd χ c s.1 s.2.2 * pairInd χ c s.1 u.2.2 * pairInd χ c u.1 s.2.2 * pairInd χ c u.1 u.2.2

private lemma c4_count_octahedron {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (η : ℝ) (hη : 0 ≤ η)
    (h12 : IsC4Regular χ a X Y η) (h23 : IsC4Regular χ b Y Z η) (h13 : IsC4Regular χ c X Z η) :
    let D := pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z
    ∑ s ∈ X ×ˢ (Y ×ˢ Z), ∑ u ∈ X ×ˢ (Y ×ˢ Z), octEdgeProd χ a b c s u ≤
      (D ^ 4 + 12 * η) * ((X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2) := by
  intro D
  let dom : Fin 6 → Finset (Fin n) := ![X, X, Y, Y, Z, Z]
  let E : List (Fin 6 × Fin 6) :=
    [(0, 2), (0, 3), (1, 2), (1, 3),
     (2, 4), (2, 5), (3, 4), (3, 5),
     (0, 4), (0, 5), (1, 4), (1, 5)]
  let g : Fin 6 × Fin 6 → Fin n → Fin n → ℝ := fun e x y =>
    if e.2.val < 4 then pairInd χ a x y else if e.1.val ≥ 2 then pairInd χ b x y else pairInd χ c x y
  let p : Fin 6 × Fin 6 → ℝ := fun e =>
    if e.2.val < 4 then pairDens χ a X Y else if e.1.val ≥ 2 then pairDens χ b Y Z else pairDens χ c X Z
  have hcnt := c4_counting_sum dom E (by decide) (by decide) g p η hη
    (fun e _ x _ y _ => by
      simp only [g]; split_ifs <;>
        · rw [abs_of_nonneg (pairInd_nonneg _ _ _ _)]; exact pairInd_le_one _ _ _ _)
    (fun e _ => by
      simp only [p]; split_ifs <;>
        · rw [abs_of_nonneg (pairDens_nonneg _ _ _ _)]; exact pairDens_le_one _ _ _ _)
    (fun e he => by
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | simpa [IsC4Regular, dom, g, p] using h12
        | simpa [IsC4Regular, dom, g, p] using h23
        | simpa [IsC4Regular, dom, g, p] using h13)
  have hprod_card : (∏ i : Fin 6, ((dom i).card : ℝ)) =
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2 := by
    simp [Fin.prod_univ_six, dom]; ring
  have hmap_p : (E.map p).prod = D ^ 4 := by
    simp only [E, p, D, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue]; norm_num; ring
  have hsum_eq : ∑ x ∈ Fintype.piFinset dom, (E.map fun e => g e (x e.1) (x e.2)).prod =
      ∑ s ∈ X ×ˢ (Y ×ˢ Z), ∑ u ∈ X ×ˢ (Y ×ˢ Z), octEdgeProd χ a b c s u := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => ((x 0, x 2, x 4), (x 1, x 3, x 5))) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Fintype.mem_piFinset, dom] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx 0, Finset.mem_product.mpr ⟨hx 2, hx 4⟩⟩,
        Finset.mem_product.mpr ⟨hx 1, Finset.mem_product.mpr ⟨hx 3, hx 5⟩⟩⟩
    · intro x1 _ x2 _ heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      funext i; fin_cases i
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h2
      · exact congrArg (fun q => q.2.1) h1
      · exact congrArg (fun q => q.2.1) h2
      · exact congrArg (fun q => q.2.2) h1
      · exact congrArg (fun q => q.2.2) h2
    · intro ⟨⟨x0, y0, z0⟩, ⟨x1, y1, z1⟩⟩ hmem
      simp only [Finset.mem_product] at hmem
      refine ⟨![x0, x1, y0, y1, z0, z1], ?_, rfl⟩
      simp only [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [dom, hmem]
    · intro x _
      simp only [E, g, octEdgeProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      norm_num; ring
  rw [hsum_eq, hmap_p, hprod_card] at hcnt
  have hlen : (E.length : ℝ) = 12 := by norm_num [E]
  rw [hlen] at hcnt
  linarith [(abs_le.mp hcnt).2]

private lemma c4_count_double_oct {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (η : ℝ) (hη : 0 ≤ η)
    (h12 : IsC4Regular χ a X Y η) (h23 : IsC4Regular χ b Y Z η) (h13 : IsC4Regular χ c X Z η) :
    let D := pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z
    ∑ s ∈ X ×ˢ (Y ×ˢ Z), ∑ s' ∈ X ×ˢ (Y ×ˢ Z), ∑ u ∈ X ×ˢ (Y ×ˢ Z),
        octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u ≤
      (D ^ 7 + 21 * η) * ((X.card : ℝ) ^ 3 * (Y.card : ℝ) ^ 3 * (Z.card : ℝ) ^ 3) := by
  intro D
  let dom : Fin 9 → Finset (Fin n) := ![X, X, X, Y, Y, Y, Z, Z, Z]
  let E : List (Fin 9 × Fin 9) :=
    [(0, 3), (0, 5), (2, 3), (2, 5), (1, 4), (1, 5), (2, 4),
     (3, 6), (3, 8), (5, 6), (5, 8), (4, 7), (4, 8), (5, 7),
     (0, 6), (0, 8), (2, 6), (2, 8), (1, 7), (1, 8), (2, 7)]
  let g : Fin 9 × Fin 9 → Fin n → Fin n → ℝ := fun e x y =>
    if e.2.val < 6 then pairInd χ a x y else if e.1.val ≥ 3 then pairInd χ b x y else pairInd χ c x y
  let p : Fin 9 × Fin 9 → ℝ := fun e =>
    if e.2.val < 6 then pairDens χ a X Y else if e.1.val ≥ 3 then pairDens χ b Y Z else pairDens χ c X Z
  have hcnt := c4_counting_sum dom E (by decide) (by decide) g p η hη
    (fun e _ x _ y _ => by
      simp only [g]; split_ifs <;>
        · rw [abs_of_nonneg (pairInd_nonneg _ _ _ _)]; exact pairInd_le_one _ _ _ _)
    (fun e _ => by
      simp only [p]; split_ifs <;>
        · rw [abs_of_nonneg (pairDens_nonneg _ _ _ _)]; exact pairDens_le_one _ _ _ _)
    (fun e he => by
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | simpa [IsC4Regular, dom, g, p] using h12
        | simpa [IsC4Regular, dom, g, p] using h23
        | simpa [IsC4Regular, dom, g, p] using h13)
  have hprod_card : (∏ i : Fin 9, ((dom i).card : ℝ)) =
      (X.card : ℝ) ^ 3 * (Y.card : ℝ) ^ 3 * (Z.card : ℝ) ^ 3 := by
    simp [Fin.prod_univ_succ, dom]; ring
  have hmap_p : (E.map p).prod = D ^ 7 := by
    simp only [E, p, D, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num; ring
  have hsq : ∀ (c0 : Fin t) (x y : Fin n), pairInd χ c0 x y * pairInd χ c0 x y = pairInd χ c0 x y := by
    intro c0 x y; unfold pairInd; split_ifs <;> norm_num
  have hsum_eq : ∑ x ∈ Fintype.piFinset dom, (E.map fun e => g e (x e.1) (x e.2)).prod =
      ∑ s ∈ X ×ˢ (Y ×ˢ Z), ∑ s' ∈ X ×ˢ (Y ×ˢ Z), ∑ u ∈ X ×ˢ (Y ×ˢ Z),
        octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u := by
    let T := X ×ˢ (Y ×ˢ Z)
    have hprod3 : (∑ s ∈ T, ∑ s' ∈ T, ∑ u ∈ T,
        octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u) =
        ∑ q ∈ T ×ˢ (T ×ˢ T),
          octEdgeProd χ a b c q.1 q.2.2 * octEdgeProd χ a b c q.2.1 q.2.2 := by
      symm
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_product _ _ _
    change _ = ∑ s ∈ T, ∑ s' ∈ T, ∑ u ∈ T, octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u
    rw [hprod3]
    refine Finset.sum_bij (fun x _ => ((x 0, x 3, x 6), ((x 1, x 4, x 7), (x 2, x 5, x 8)))) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Fintype.mem_piFinset, dom] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx 0, Finset.mem_product.mpr ⟨hx 3, hx 6⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx 1, Finset.mem_product.mpr ⟨hx 4, hx 7⟩⟩,
          Finset.mem_product.mpr ⟨hx 2, Finset.mem_product.mpr ⟨hx 5, hx 8⟩⟩⟩⟩
    · intro x1 _ x2 _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun q => q.2.1) heq
      have h3 := congrArg (fun q => q.2.2) heq
      funext i; fin_cases i
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.fst h3
      · exact congrArg (fun q => q.2.1) h1
      · exact congrArg (fun q => q.2.1) h2
      · exact congrArg (fun q => q.2.1) h3
      · exact congrArg (fun q => q.2.2) h1
      · exact congrArg (fun q => q.2.2) h2
      · exact congrArg (fun q => q.2.2) h3
    · intro ⟨⟨x0, y0, z0⟩, ⟨⟨x0', y0', z0'⟩, ⟨x1, y1, z1⟩⟩⟩ hmem
      simp only [T, Finset.mem_product] at hmem
      refine ⟨![x0, x0', x1, y0, y0', y1, z0, z0', z1], ?_, rfl⟩
      simp only [Fintype.mem_piFinset]; intro i; fin_cases i <;> simp [dom, hmem]
    · intro x _
      have hg_eval : ∀ (i j : Fin 9),
          g (i, j) (x i) (x j) =
            if j.val < 6 then pairInd χ a (x i) (x j)
            else if i.val ≥ 3 then pairInd χ b (x i) (x j)
            else pairInd χ c (x i) (x j) := fun _ _ => rfl
      simp only [E, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hg_eval]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 9).val = 3 from rfl, show (4 : Fin 9).val = 4 from rfl,
        show (5 : Fin 9).val = 5 from rfl, show (6 : Fin 9).val = 6 from rfl,
        show (7 : Fin 9).val = 7 from rfl, show (8 : Fin 9).val = 8 from rfl]
      norm_num
      unfold octEdgeProd
      have h25 := hsq a (x 2) (x 5)
      have h58 := hsq b (x 5) (x 8)
      have h28 := hsq c (x 2) (x 8)
      calc _ = (pairInd χ a (x 0) (x 3) * pairInd χ a (x 0) (x 5) * pairInd χ a (x 2) (x 3) *
                pairInd χ a (x 1) (x 4) * pairInd χ a (x 1) (x 5) * pairInd χ a (x 2) (x 4) *
                pairInd χ b (x 3) (x 6) * pairInd χ b (x 3) (x 8) * pairInd χ b (x 5) (x 6) *
                pairInd χ b (x 4) (x 7) * pairInd χ b (x 4) (x 8) * pairInd χ b (x 5) (x 7) *
                pairInd χ c (x 0) (x 6) * pairInd χ c (x 0) (x 8) * pairInd χ c (x 2) (x 6) *
                pairInd χ c (x 1) (x 7) * pairInd χ c (x 1) (x 8) * pairInd χ c (x 2) (x 7)) *
                (pairInd χ a (x 2) (x 5) * pairInd χ b (x 5) (x 8) * pairInd χ c (x 2) (x 8)) := by ring
        _ = (pairInd χ a (x 0) (x 3) * pairInd χ a (x 0) (x 5) * pairInd χ a (x 2) (x 3) *
             pairInd χ a (x 1) (x 4) * pairInd χ a (x 1) (x 5) * pairInd χ a (x 2) (x 4) *
             pairInd χ b (x 3) (x 6) * pairInd χ b (x 3) (x 8) * pairInd χ b (x 5) (x 6) *
             pairInd χ b (x 4) (x 7) * pairInd χ b (x 4) (x 8) * pairInd χ b (x 5) (x 7) *
             pairInd χ c (x 0) (x 6) * pairInd χ c (x 0) (x 8) * pairInd χ c (x 2) (x 6) *
             pairInd χ c (x 1) (x 7) * pairInd χ c (x 1) (x 8) * pairInd χ c (x 2) (x 7)) *
             ((pairInd χ a (x 2) (x 5) * pairInd χ a (x 2) (x 5)) *
              (pairInd χ b (x 5) (x 8) * pairInd χ b (x 5) (x 8)) *
              (pairInd χ c (x 2) (x 8) * pairInd χ c (x 2) (x 8))) := by rw [h25, h58, h28]
        _ = _ := by ring
  rw [hsum_eq, hmap_p, hprod_card] at hcnt
  have hlen : (E.length : ℝ) = 21 := by norm_num [E]
  rw [hlen] at hcnt
  linarith [(abs_le.mp hcnt).2]

/-!
### Section 1.2: 2-Graph Simultaneous C4-Regularity Lemma
-/

private lemma c4_energy_increment_pair {n t : ℕ} (χ : Fin n → Fin n → Fin t)
    (a : Fin t) (X Y : Finset (Fin n)) (η : ℝ) (hη : 0 < η)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hirreg : ¬ IsC4Regular χ a X Y η) :
    ∃ x1 ∈ X, ∃ y1 ∈ Y,
      let Xpart : Bool → Finset (Fin n) := fun b => X.filter (fun x => decide (χ x y1 = a) = b)
      let Ypart : Bool → Finset (Fin n) := fun b => Y.filter (fun y => decide (χ x1 y = a) = b)
      ((X.card : ℝ) * (Y.card : ℝ)) * ((pairDens χ a X Y) ^ 2 + η ^ 8) ≤
        ∑ r : Bool, ∑ s : Bool,
          ((Xpart r).card : ℝ) * ((Ypart s).card : ℝ) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2 := by
  let d : ℝ := pairDens χ a X Y
  let f : Fin n → Fin n → ℝ := fun x y => pairInd χ a x y - d
  have hf_abs : ∀ x y, |f x y| ≤ 1 := by
    intro x y
    have h1 := pairInd_nonneg χ a x y; have h2 := pairInd_le_one χ a x y
    have h3 := pairDens_nonneg χ a X Y; have h4 := pairDens_le_one χ a X Y
    rw [abs_le]; constructor <;> linarith
  have hgt : η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 < c4Sum X Y f := lt_of_not_ge hirreg
  have hrew : c4Sum X Y f = ∑ x1 ∈ X, ∑ y1 ∈ Y,
      f x1 y1 * (∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)) := by
    unfold c4Sum
    calc ∑ x1 ∈ X, ∑ x2 ∈ X, ∑ y1 ∈ Y, ∑ y2 ∈ Y, f x1 y1 * f x1 y2 * f x2 y1 * f x2 y2
        = ∑ x1 ∈ X, ∑ y1 ∈ Y, ∑ x2 ∈ X, ∑ y2 ∈ Y, f x1 y1 * (f x2 y2 * (f x2 y1 * f x1 y2)) :=
          Finset.sum_congr rfl fun x1 _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun x2 _ =>
              Finset.sum_congr rfl fun y2 _ => by ring
      _ = ∑ x1 ∈ X, ∑ y1 ∈ Y, f x1 y1 * (∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)) :=
          Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x2 _ => (Finset.mul_sum _ _ _).symm
  have hex : ∃ x1 ∈ X, ∃ y1 ∈ Y,
      η ^ 4 * (X.card : ℝ) * (Y.card : ℝ) ≤ |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)| := by
    by_contra hall
    push Not at hall
    have hle : c4Sum X Y f ≤ ∑ x1 ∈ X, ∑ y1 ∈ Y, |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)| := by
      rw [hrew]
      refine Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun y1 _ => ?_
      have h1 : f x1 y1 * (∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)) ≤
          |f x1 y1 * (∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2))| := le_abs_self _
      rw [abs_mul] at h1
      calc _ ≤ |f x1 y1| * |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)| := h1
        _ ≤ 1 * |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)| :=
          mul_le_mul_of_nonneg_right (hf_abs x1 y1) (abs_nonneg _)
        _ = _ := one_mul _
    have hlt : ∑ x1 ∈ X, ∑ y1 ∈ Y, |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)| <
        η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 := by
      calc ∑ x1 ∈ X, ∑ y1 ∈ Y, |∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)|
          < ∑ _x1 ∈ X, ∑ _y1 ∈ Y, (η ^ 4 * (X.card : ℝ) * (Y.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hX fun x1 hx1 =>
              Finset.sum_lt_sum_of_nonempty hY fun y1 hy1 => hall x1 hx1 y1 hy1
        _ = η ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 := by simp; ring
    linarith
  obtain ⟨x1, hx1, y1, hy1, hcorr⟩ := hex
  refine ⟨x1, hx1, y1, hy1, ?_⟩
  intro Xpart Ypart
  let cX : Bool → ℝ := fun r => (if r then 1 else 0) - d
  let cY : Bool → ℝ := fun s => (if s then 1 else 0) - d
  have hc_abs : ∀ r s : Bool, |cX r * cY s| ≤ 1 := by
    intro r s
    have hd0 := pairDens_nonneg χ a X Y; have hd1 := pairDens_le_one χ a X Y
    have h1 : |cX r| ≤ 1 := by cases r <;> (simp only [cX, ↓reduceIte, Bool.false_eq_true]; rw [abs_le]; constructor <;> linarith)
    have h2 : |cY s| ≤ 1 := by cases s <;> (simp only [cY, ↓reduceIte, Bool.false_eq_true]; rw [abs_le]; constructor <;> linarith)
    rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
  have hXpart_sum : ∀ g : Fin n → ℝ, ∑ x ∈ X, g x = ∑ r : Bool, ∑ x ∈ Xpart r, g x := by
    intro g
    have hpart : X = Xpart true ∪ Xpart false := by
      ext x; simp only [Xpart, Finset.mem_union, Finset.mem_filter]; cases decide (χ x y1 = a) <;> simp
    have hdisj : Disjoint (Xpart true) (Xpart false) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Xpart, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    rw [Fintype.sum_bool, ← Finset.sum_union hdisj, ← hpart]
  have hYpart_sum : ∀ g : Fin n → ℝ, ∑ y ∈ Y, g y = ∑ s : Bool, ∑ y ∈ Ypart s, g y := by
    intro g
    have hpart : Y = Ypart true ∪ Ypart false := by
      ext y; simp only [Ypart, Finset.mem_union, Finset.mem_filter]; cases decide (χ x1 y = a) <;> simp
    have hdisj : Disjoint (Ypart true) (Ypart false) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Ypart, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    rw [Fintype.sum_bool, ← Finset.sum_union hdisj, ← hpart]
  have hcell_sum : ∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2) =
      ∑ p : Bool × Bool, (((Xpart p.1).card : ℝ) * ((Ypart p.2).card : ℝ)) *
        (cX p.1 * cY p.2) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d) := by
    rw [hXpart_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ∑ x2 ∈ Xpart r, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2) =
        ∑ s : Bool, ∑ x2 ∈ Xpart r, ∑ y2 ∈ Ypart s, f x2 y2 * (f x2 y1 * f x1 y2) := by
      rw [Finset.sum_congr rfl fun x2 _ => hYpart_sum (fun y2 => f x2 y2 * (f x2 y1 * f x1 y2)),
        Finset.sum_comm]
    rw [h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∑ x2 ∈ Xpart r, ∑ y2 ∈ Ypart s, f x2 y2 * (f x2 y1 * f x1 y2) =
        (cX r * cY s) * ∑ x2 ∈ Xpart r, ∑ y2 ∈ Ypart s, f x2 y2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x2 hx2 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y2 hy2 => ?_
      have hx2' : decide (χ x2 y1 = a) = r := (Finset.mem_filter.mp hx2).2
      have hy2' : decide (χ x1 y2 = a) = s := (Finset.mem_filter.mp hy2).2
      have hfx : f x2 y1 = cX r := by
        simp only [f, pairInd, cX, ← hx2']; by_cases h : χ x2 y1 = a <;> simp [h]
      have hfy : f x1 y2 = cY s := by
        simp only [f, pairInd, cY, ← hy2']; by_cases h : χ x1 y2 = a <;> simp [h]
      rw [hfx, hfy]; ring
    rw [hconst]
    have hdiff : ∑ x2 ∈ Xpart r, ∑ y2 ∈ Ypart s, f x2 y2 =
        ((Xpart r).card : ℝ) * ((Ypart s).card : ℝ) * (pairDens χ a (Xpart r) (Ypart s) - d) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : ((Xpart r).card : ℝ) * ((Ypart s).card : ℝ) = 0
      · rcases mul_eq_zero.mp h0 with h1 | h2
        · have hX0 : Xpart r = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h1)
          simp [hX0]
        · have hY0 : Ypart s = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
          simp [hY0]
      · unfold pairDens
        rw [mul_sub, mul_div_cancel₀ _ h0]; ring
    rw [hdiff]; ring
  let w : Bool × Bool → ℝ := fun p => ((Xpart p.1).card : ℝ) * ((Ypart p.2).card : ℝ)
  have hw_nonneg : ∀ p, 0 ≤ w p := fun _ => by positivity
  have hw_sum : ∑ p : Bool × Bool, w p = (X.card : ℝ) * (Y.card : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hXc : ∑ r : Bool, ((Xpart r).card : ℝ) = (X.card : ℝ) := by
      have h := hXpart_sum (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact h.symm
    have hYc : ∑ s : Bool, ((Ypart s).card : ℝ) = (Y.card : ℝ) := by
      have h := hYpart_sum (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact h.symm
    calc ∑ r : Bool, ∑ s : Bool, ((Xpart r).card : ℝ) * ((Ypart s).card : ℝ)
        = (∑ r : Bool, ((Xpart r).card : ℝ)) * (∑ s : Bool, ((Ypart s).card : ℝ)) :=
          (Finset.sum_mul_sum _ _ _ _).symm
      _ = (X.card : ℝ) * (Y.card : ℝ) := by rw [hXc, hYc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool × Bool))
    (fun p => Real.sqrt (w p) * (cX p.1 * cY p.2))
    (fun p => Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d))
  have hlhs_eq : (∑ p : Bool × Bool, (Real.sqrt (w p) * (cX p.1 * cY p.2)) *
      (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d))) =
      ∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2) := by
    rw [hcell_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsq := Real.mul_self_sqrt (hw_nonneg p)
    calc (Real.sqrt (w p) * (cX p.1 * cY p.2)) * (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d))
        = (Real.sqrt (w p) * Real.sqrt (w p)) * (cX p.1 * cY p.2) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d) := by ring
      _ = w p * (cX p.1 * cY p.2) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d) := by rw [hsq]
  have hfac1 : ∑ p : Bool × Bool, (Real.sqrt (w p) * (cX p.1 * cY p.2)) ^ 2 ≤ (X.card : ℝ) * (Y.card : ℝ) := by
    rw [← hw_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]
    have hsq1 : (cX p.1 * cY p.2) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |cX p.1 * cY p.2| ≤ |(1 : ℝ)| by simpa using hc_abs p.1 p.2)
      linarith
    nlinarith [hw_nonneg p]
  have hfac2 : ∑ p : Bool × Bool, (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d)) ^ 2 =
      (∑ r : Bool, ∑ s : Bool, w (r, s) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2) -
        (X.card : ℝ) * (Y.card : ℝ) * d ^ 2 := by
    have hsum_e : ∑ p : Bool × Bool, w p * pairDens χ a (Xpart p.1) (Ypart p.2) =
        (X.card : ℝ) * (Y.card : ℝ) * d := by
      have hcell_e : ∀ p : Bool × Bool, w p * pairDens χ a (Xpart p.1) (Ypart p.2) =
          ∑ x ∈ Xpart p.1, ∑ y ∈ Ypart p.2, pairInd χ a x y := by
        intro p
        by_cases h0 : w p = 0
        · rcases mul_eq_zero.mp h0 with h1 | h2
          · have hX0 : Xpart p.1 = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h1)
            simp [w, hX0]
          · have hY0 : Ypart p.2 = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
            simp [w, hY0]
        · exact mul_div_cancel₀ _ h0
      simp_rw [hcell_e]
      rw [Fintype.sum_prod_type]
      have htot : ∑ r : Bool, ∑ s : Bool, ∑ x ∈ Xpart r, ∑ y ∈ Ypart s, pairInd χ a x y =
          ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y := by
        rw [hXpart_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (hYpart_sum _).symm
      rw [htot]
      have hXYne : (X.card : ℝ) * (Y.card : ℝ) ≠ 0 := by
        have h1 : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
        have h2 : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
        positivity
      exact (mul_div_cancel₀ _ hXYne).symm
    have hexp : ∑ p : Bool × Bool, (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d)) ^ 2 =
        (∑ p : Bool × Bool, w p * (pairDens χ a (Xpart p.1) (Ypart p.2)) ^ 2) -
        2 * d * (∑ p : Bool × Bool, w p * pairDens χ a (Xpart p.1) (Ypart p.2)) +
        d ^ 2 * (∑ p : Bool × Bool, w p) := by
      have hterm : ∀ p : Bool × Bool,
          (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d)) ^ 2 =
          w p * (pairDens χ a (Xpart p.1) (Ypart p.2)) ^ 2 -
          2 * d * (w p * pairDens χ a (Xpart p.1) (Ypart p.2)) +
          d ^ 2 * w p := by
        intro p; rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum_e, hw_sum, Fintype.sum_prod_type]
    ring
  have hXY_pos : 0 < (X.card : ℝ) * (Y.card : ℝ) := by
    have h1 : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
    have h2 : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos
    positivity
  have hsq_corr : (η ^ 4 * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤
      (∑ x2 ∈ X, ∑ y2 ∈ Y, f x2 y2 * (f x2 y1 * f x1 y2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcorr 2
    simpa [sq_abs] using h1
  have hfac2_nonneg : 0 ≤ ∑ p : Bool × Bool, (Real.sqrt (w p) * (pairDens χ a (Xpart p.1) (Ypart p.2) - d)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hlhs_eq] at hcs
  have hmul : (η ^ 4 * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 ≤
      ((X.card : ℝ) * (Y.card : ℝ)) *
        ((∑ r : Bool, ∑ s : Bool, w (r, s) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2) -
          (X.card : ℝ) * (Y.card : ℝ) * d ^ 2) := by
    rw [← hfac2]
    exact hsq_corr.trans (hcs.trans (mul_le_mul_of_nonneg_right hfac1 hfac2_nonneg))
  have hdiv : ((X.card : ℝ) * (Y.card : ℝ)) * (η ^ 8) ≤
      ((X.card : ℝ) * (Y.card : ℝ)) *
        ((∑ r : Bool, ∑ s : Bool, w (r, s) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2) /
          ((X.card : ℝ) * (Y.card : ℝ)) - d ^ 2) := by
    have h1 : ((X.card : ℝ) * (Y.card : ℝ)) * ((X.card : ℝ) * (Y.card : ℝ) * η ^ 8) ≤
        ((X.card : ℝ) * (Y.card : ℝ)) *
          ((∑ r : Bool, ∑ s : Bool, w (r, s) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2) -
            (X.card : ℝ) * (Y.card : ℝ) * d ^ 2) := by
      have : (η ^ 4 * (X.card : ℝ) * (Y.card : ℝ)) ^ 2 =
          ((X.card : ℝ) * (Y.card : ℝ)) * ((X.card : ℝ) * (Y.card : ℝ) * η ^ 8) := by ring
      linarith
    have h2 := le_of_mul_le_mul_left h1 hXY_pos
    rw [mul_sub, mul_div_cancel₀ _ hXY_pos.ne']
    linarith
  have h3 := le_of_mul_le_mul_left hdiv hXY_pos
  have h4 := mul_le_mul_of_nonneg_left h3 hXY_pos.le
  rw [mul_sub, mul_div_cancel₀ _ hXY_pos.ne'] at h4
  have : ((X.card : ℝ) * (Y.card : ℝ)) * (d ^ 2 + η ^ 8) ≤
      ∑ r : Bool, ∑ s : Bool, w (r, s) * (pairDens χ a (Xpart r) (Ypart s)) ^ 2 := by linarith
  exact this

private lemma chunk_atoms_single {n B q K : ℕ} (hB : 0 < B) (hK : 4 ≤ K) (hq : B * K ^ 2 ≤ q)
    (S : Finset (Fin n)) (hScard : S.card = q)
    (atom : Fin B → Finset (Fin n))
    (hatom_disj : ∀ r1 r2 : Fin B, r1 ≠ r2 → Disjoint (atom r1) (atom r2))
    (hatom_union : Finset.univ.biUnion atom = S) :
    let Q := B * (K - 1)
    let q' := q / (B * K)
    0 < Q ∧ 0 < q' ∧ Q * q' ≤ q ∧ (K - 2) * q ≤ K * (Q * q') ∧
    ∃ (C : Fin Q → Finset (Fin n)) (owner : Fin Q → Fin B),
      (∀ u, C u ⊆ atom (owner u)) ∧ (∀ u, (C u).card = q') ∧
      (∀ u v, u ≠ v → Disjoint (C u) (C v)) := by
  intro Q q'
  have hBK_pos : 0 < B * K := Nat.mul_pos hB (by omega)
  have hQ_pos : 0 < Q := Nat.mul_pos hB (by omega)
  have hq'_pos : 0 < q' := by
    apply Nat.div_pos _ hBK_pos
    have h1 : B * K * 1 ≤ B * K * K := Nat.mul_le_mul_left (B * K) (by omega)
    have h2 : B * K * K = B * K ^ 2 := by ring
    omega
  have hBKq'_le : B * K * q' ≤ q := Nat.mul_div_le q (B * K)
  have hQq'_le : Q * q' ≤ q := by
    have h1 : Q ≤ B * K := Nat.mul_le_mul_left B (by omega)
    exact (Nat.mul_le_mul_right q' h1).trans hBKq'_le
  have hKbound : (K - 2) * q ≤ K * (Q * q') := by
    have hmod : q = B * K * q' + q % (B * K) := (Nat.div_add_mod q (B * K)).symm
    have hrem : q % (B * K) < B * K := Nat.mod_lt q hBK_pos
    have hq_le : q ≤ B * K * q' + B * K := by omega
    have h1 : (K - 1) * q ≤ (K - 1) * (B * K * q') + (K - 1) * (B * K) := by
      have := Nat.mul_le_mul_left (K - 1) hq_le
      rwa [Nat.mul_add] at this
    have h2 : (K - 1) * (B * K * q') = K * (Q * q') := by
      dsimp only [Q]; ring
    have h3 : (K - 1) * (B * K) ≤ q := by
      have : (K - 1) * (B * K) ≤ K * (B * K) := Nat.mul_le_mul_right (B * K) (by omega)
      have : K * (B * K) = B * K ^ 2 := by ring
      omega
    have h4 : (K - 2) * q + q = (K - 1) * q := by
      have : K - 2 + 1 = K - 1 := by omega
      calc (K - 2) * q + q = (K - 2 + 1) * q := by ring
        _ = (K - 1) * q := by rw [this]
    omega
  -- Carve disjoint chunks from each atom
  have hcarve : ∀ r : Fin B, ∃ C : Fin ((atom r).card / q') → Finset (Fin n),
      (∀ j, C j ⊆ atom r) ∧ (∀ j, (C j).card = q') ∧ (∀ j1 j2, j1 ≠ j2 → Disjoint (C j1) (C j2)) :=
    fun r => disjoint_chunks_of_card q' ((atom r).card / q') (atom r) (Nat.div_mul_le_self _ _)
  choose Cr hCr_sub hCr_card hCr_disj using hcarve
  let L : List (Fin B × Finset (Fin n)) :=
    (List.finRange B).flatMap fun r => (List.finRange ((atom r).card / q')).map fun j => (r, Cr r j)
  have hL_len : L.length = ∑ r : Fin B, ((atom r).card / q') := by
    simp only [L, List.length_flatMap, List.length_map, List.length_finRange]
    rw [← Fin.sum_univ_def]
  have hQ_le_L : Q ≤ L.length := by
    rw [hL_len]
    have hsum_card : ∑ r : Fin B, (atom r).card = q := by
      rw [← Finset.card_biUnion (fun r1 _ r2 _ h => hatom_disj r1 r2 h), hatom_union, hScard]
    have hbound : ∑ r : Fin B, (atom r).card < (∑ r : Fin B, ((atom r).card / q') + B) * q' := by
      have hpt : ∀ r : Fin B, (atom r).card + 1 ≤ ((atom r).card / q' + 1) * q' := by
        intro r
        have h1 : (atom r).card = q' * ((atom r).card / q') + (atom r).card % q' :=
          (Nat.div_add_mod _ _).symm
        have h2 : (atom r).card % q' < q' := Nat.mod_lt _ hq'_pos
        have h3 : ((atom r).card / q' + 1) * q' = q' * ((atom r).card / q') + q' := by ring
        omega
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun r _ => hpt r
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.sum_mul] at hsum
      have h1 : (∑ r : Fin B, (atom r).card / q' + B) * q' =
          (∑ r : Fin B, (atom r).card / q' + B) * q' := rfl
      omega
    rw [hsum_card] at hbound
    have hmul : B * K * q' < (∑ r : Fin B, ((atom r).card / q') + B) * q' :=
      lt_of_le_of_lt hBKq'_le hbound
    have hlt : B * K < ∑ r : Fin B, ((atom r).card / q') + B := Nat.lt_of_mul_lt_mul_right hmul
    have hQeq : Q + B = B * K := by
      dsimp only [Q]
      have : K - 1 + 1 = K := by omega
      calc B * (K - 1) + B = B * (K - 1 + 1) := by ring
        _ = B * K := by rw [this]
    omega
  have hL_pw : L.Pairwise (fun p1 p2 => Disjoint p1.2 p2.2) := by
    rw [List.pairwise_flatMap]
    constructor
    · intro r _
      rw [List.pairwise_map]
      have hnodup : (List.finRange ((atom r).card / q')).Nodup := List.nodup_finRange _
      exact hnodup.imp fun {j1 j2} hne => hCr_disj r j1 j2 hne
    · have hnodupB : (List.finRange B).Nodup := List.nodup_finRange B
      refine hnodupB.imp fun {r1 r2} hne p1 hp1 p2 hp2 => ?_
      simp only [List.mem_map, List.mem_finRange, true_and] at hp1 hp2
      rcases hp1 with ⟨j1, rfl⟩
      rcases hp2 with ⟨j2, rfl⟩
      exact Disjoint.mono (hCr_sub r1 j1) (hCr_sub r2 j2) (hatom_disj r1 r2 hne)
  have hL_prop : ∀ p ∈ L, p.2 ⊆ atom p.1 ∧ p.2.card = q' := by
    intro p hp
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp
    rcases hp with ⟨r, j, rfl⟩
    exact ⟨hCr_sub r j, hCr_card r j⟩
  refine ⟨hQ_pos, hq'_pos, hQq'_le, hKbound,
    fun u => (L.get ⟨u.val, lt_of_lt_of_le u.isLt hQ_le_L⟩).2,
    fun u => (L.get ⟨u.val, lt_of_lt_of_le u.isLt hQ_le_L⟩).1,
    fun u => (hL_prop _ (List.get_mem _ _)).1,
    fun u => (hL_prop _ (List.get_mem _ _)).2, ?_⟩
  intro u v huv
  have hpw := List.pairwise_iff_get.mp hL_pw
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpw ⟨u.val, lt_of_lt_of_le u.isLt hQ_le_L⟩ ⟨v.val, lt_of_lt_of_le v.isLt hQ_le_L⟩ hlt
  · exact (hpw ⟨v.val, lt_of_lt_of_le v.isLt hQ_le_L⟩ ⟨u.val, lt_of_lt_of_le u.isLt hQ_le_L⟩ hgt).symm

private lemma pair_jensen_biUnion {n t : ℕ} {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (χ : Fin n → Fin n → Fin t) (a : Fin t)
    (I : Finset ι₁) (J : Finset ι₂)
    (P : ι₁ → Finset (Fin n)) (Q : ι₂ → Finset (Fin n))
    (hP : ∀ u1 ∈ I, ∀ u2 ∈ I, u1 ≠ u2 → Disjoint (P u1) (P u2))
    (hQ : ∀ v1 ∈ J, ∀ v2 ∈ J, v1 ≠ v2 → Disjoint (Q v1) (Q v2)) :
    ((I.biUnion P).card : ℝ) * ((J.biUnion Q).card : ℝ) *
      (pairDens χ a (I.biUnion P) (J.biUnion Q)) ^ 2 ≤
    ∑ u ∈ I, ∑ v ∈ J, ((P u).card : ℝ) * ((Q v).card : ℝ) * (pairDens χ a (P u) (Q v)) ^ 2 := by
  have hcell : ∀ (X Y : Finset (Fin n)),
      (X.card : ℝ) * (Y.card : ℝ) * (pairDens χ a X Y) ^ 2 =
      (∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)) := by
    intro X Y; unfold pairDens
    by_cases h0 : (X.card : ℝ) * (Y.card : ℝ) = 0
    · simp [h0]
    · rw [div_pow, sq ((X.card : ℝ) * (Y.card : ℝ)), mul_div_assoc', mul_div_mul_left _ _ h0]
  rw [hcell]
  have hsum_e : ∑ x ∈ I.biUnion P, ∑ y ∈ J.biUnion Q, pairInd χ a x y =
      ∑ p ∈ I ×ˢ J, ∑ x ∈ P p.1, ∑ y ∈ Q p.2, pairInd χ a x y := by
    rw [Finset.sum_product, Finset.sum_biUnion hP]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ x ∈ P u, ∑ y ∈ J.biUnion Q, pairInd χ a x y = ∑ v ∈ J, ∑ y ∈ Q v, pairInd χ a x y :=
      fun x _ => Finset.sum_biUnion hQ
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hsum_m : ((I.biUnion P).card : ℝ) * ((J.biUnion Q).card : ℝ) =
      ∑ p ∈ I ×ˢ J, ((P p.1).card : ℝ) * ((Q p.2).card : ℝ) := by
    rw [Finset.sum_product, Finset.card_biUnion hP, Finset.card_biUnion hQ,
      Nat.cast_sum, Nat.cast_sum, Finset.sum_mul_sum]
  rw [hsum_e, hsum_m]
  have hjens := sq_div_sum_le_sum_sq_div (I ×ˢ J)
    (fun p => ∑ x ∈ P p.1, ∑ y ∈ Q p.2, pairInd χ a x y)
    (fun p => ((P p.1).card : ℝ) * ((Q p.2).card : ℝ))
    (fun _ _ => by positivity)
    (fun p _ hm0 => by
      rcases mul_eq_zero.mp hm0 with h1 | h2
      · have h0 : P p.1 = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h1); simp [h0]
      · have h0 : Q p.2 = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h2); simp [h0])
  refine hjens.trans (le_of_eq ?_)
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hcell (P u) (Q v)).symm

private lemma pair_refinement_energy2_lb {n t B Q q q' K : ℕ}
    (χ : Fin n → Fin n → Fin t)
    (Vi Vj : Finset (Fin n)) (hVi : Vi.card = q) (hVj : Vj.card = q)
    (atomi atomj : Fin B → Finset (Fin n))
    (hi_disj : ∀ r1 r2, r1 ≠ r2 → Disjoint (atomi r1) (atomi r2))
    (hi_un : Finset.univ.biUnion atomi = Vi)
    (hj_disj : ∀ s1 s2, s1 ≠ s2 → Disjoint (atomj s1) (atomj s2))
    (hj_un : Finset.univ.biUnion atomj = Vj)
    (Ci Cj : Fin Q → Finset (Fin n)) (owneri ownerj : Fin Q → Fin B)
    (hCi_sub : ∀ u, Ci u ⊆ atomi (owneri u)) (hCi_card : ∀ u, (Ci u).card = q')
    (hCi_disj : ∀ u1 u2, u1 ≠ u2 → Disjoint (Ci u1) (Ci u2))
    (hCj_sub : ∀ v, Cj v ⊆ atomj (ownerj v)) (hCj_card : ∀ v, (Cj v).card = q')
    (hCj_disj : ∀ v1 v2, v1 ≠ v2 → Disjoint (Cj v1) (Cj v2))
    (hK : 4 ≤ K) (hQq'_le : Q * q' ≤ q) (hKbound : (K - 2) * q ≤ K * (Q * q')) :
    (∑ r : Fin B, ∑ s : Fin B, ((atomi r).card : ℝ) * ((atomj s).card : ℝ) *
      ∑ a : Fin t, (pairDens χ a (atomi r) (atomj s)) ^ 2) - (8 / (K : ℝ)) * (q : ℝ) ^ 2 ≤
    ∑ u : Fin Q, ∑ v : Fin Q, ((Ci u).card : ℝ) * ((Cj v).card : ℝ) *
      ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
  let atomi' : Fin B → Finset (Fin n) := fun r =>
    (Finset.univ.filter fun u : Fin Q => owneri u = r).biUnion Ci
  let atomj' : Fin B → Finset (Fin n) := fun s =>
    (Finset.univ.filter fun v : Fin Q => ownerj v = s).biUnion Cj
  have hi'_sub : ∀ r, atomi' r ⊆ atomi r := by
    intro r x hx; simp only [atomi', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨u, rfl, hxu⟩; exact hCi_sub u hxu
  have hj'_sub : ∀ s, atomj' s ⊆ atomj s := by
    intro s y hy; simp only [atomj', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨v, rfl, hyv⟩; exact hCj_sub v hyv
  have hcell_eq : ∀ (a : Fin t) (X Y : Finset (Fin n)),
      (X.card : ℝ) * (Y.card : ℝ) * (pairDens χ a X Y) ^ 2 =
      (∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)) := by
    intro a X Y; unfold pairDens
    by_cases h0 : (X.card : ℝ) * (Y.card : ℝ) = 0
    · simp [h0]
    · rw [div_pow, sq ((X.card : ℝ) * (Y.card : ℝ)), mul_div_assoc', mul_div_mul_left _ _ h0]
  have hstep1 : ∀ (a : Fin t) (r s : Fin B),
      (∑ x ∈ atomi' r, ∑ y ∈ atomj' s, pairInd χ a x y) ^ 2 / (((atomi' r).card : ℝ) * ((atomj' s).card : ℝ)) ≤
      ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
        ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
          ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
    intro a r s
    rw [← hcell_eq a (atomi' r) (atomj' s)]
    exact pair_jensen_biUnion χ a _ _ Ci Cj (fun u1 _ u2 _ h => hCi_disj u1 u2 h)
      (fun v1 _ v2 _ h => hCj_disj v1 v2 h)
  have hstep2 : ∀ (r s : Fin B),
      ((atomi r).card : ℝ) * ((atomj s).card : ℝ) * (∑ a : Fin t, (pairDens χ a (atomi r) (atomj s)) ^ 2) -
        2 * (((atomi r).card : ℝ) * ((atomj s).card : ℝ) - ((atomi' r).card : ℝ) * ((atomj' s).card : ℝ)) ≤
      ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
        ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
          ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
    intro r s
    have hpt : ∀ a : Fin t,
        ((atomi r).card : ℝ) * ((atomj s).card : ℝ) * (pairDens χ a (atomi r) (atomj s)) ^ 2 -
          2 * ((∑ x ∈ atomi r, ∑ y ∈ atomj s, pairInd χ a x y) -
               (∑ x ∈ atomi' r, ∑ y ∈ atomj' s, pairInd χ a x y)) ≤
        ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
          ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
            ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
      intro a
      rw [hcell_eq]
      have he' : 0 ≤ ∑ x ∈ atomi' r, ∑ y ∈ atomj' s, pairInd χ a x y :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => pairInd_nonneg χ a x y
      have hee' : (∑ x ∈ atomi' r, ∑ y ∈ atomj' s, pairInd χ a x y) ≤
          ∑ x ∈ atomi r, ∑ y ∈ atomj s, pairInd χ a x y := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (hi'_sub r) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => pairInd_nonneg χ a _ _).trans ?_
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (hj'_sub s)
          fun _ _ _ => pairInd_nonneg χ a _ _
      have hem : (∑ x ∈ atomi r, ∑ y ∈ atomj s, pairInd χ a x y) ≤
          ((atomi r).card : ℝ) * ((atomj s).card : ℝ) := by
        calc _ ≤ ∑ _x ∈ atomi r, ∑ _y ∈ atomj s, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pairInd_le_one χ a x y
          _ = _ := by simp
      have he'm' : (∑ x ∈ atomi' r, ∑ y ∈ atomj' s, pairInd χ a x y) ≤
          ((atomi' r).card : ℝ) * ((atomj' s).card : ℝ) := by
        calc _ ≤ ∑ _x ∈ atomi' r, ∑ _y ∈ atomj' s, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pairInd_le_one χ a x y
          _ = _ := by simp
      have hmm' : ((atomi' r).card : ℝ) * ((atomj' s).card : ℝ) ≤
          ((atomi r).card : ℝ) * ((atomj s).card : ℝ) :=
        mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card (hi'_sub r)))
          (Nat.cast_le.mpr (Finset.card_le_card (hj'_sub s))) (by positivity) (by positivity)
      exact (sq_div_sub_bound he' hee' hem he'm' (by positivity) hmm').trans (hstep1 a r s)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ => hpt a
    have hsum_ind : ∀ (X Y : Finset (Fin n)),
        ∑ a : Fin t, ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y = (X.card : ℝ) * (Y.card : ℝ) := by
      intro X Y
      rw [Finset.sum_comm]
      have h1 : ∑ x ∈ X, ∑ a : Fin t, ∑ y ∈ Y, pairInd χ a x y =
          ∑ x ∈ X, ∑ y ∈ Y, ∑ a : Fin t, pairInd χ a x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [h1]
      simp [sum_pairInd_eq_one]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind] at hsum
    have hrhs : (∑ a : Fin t, ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
          ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
            ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * (pairDens χ a (Ci u) (Cj v)) ^ 2) =
        ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
          ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
            ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    rw [hrhs] at hsum
    exact hsum
  -- Sum hstep2 over all (r, s) : Fin B × Fin B
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun r _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun s _ => hstep2 r s
  have hrhs_fib : (∑ r : Fin B, ∑ s : Fin B,
      ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
        ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
          ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2) =
      ∑ u : Fin Q, ∑ v : Fin Q,
        ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
    have h1 : ∀ r : Fin B, (∑ s : Fin B, ∑ u ∈ Finset.univ.filter (fun u => owneri u = r),
        ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s),
          ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2) =
        ∑ u ∈ Finset.univ.filter (fun u => owneri u = r), ∑ v : Fin Q,
          ((Ci u).card : ℝ) * ((Cj v).card : ℝ) * ∑ a : Fin t, (pairDens χ a (Ci u) (Cj v)) ^ 2 := by
      intro r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hsum_atomi : ∑ r : Fin B, ((atomi r).card : ℝ) = (q : ℝ) := by
    have h1 : ∑ r : Fin B, (atomi r).card = q := by
      rw [← Finset.card_biUnion (fun r1 _ r2 _ h => hi_disj r1 r2 h), hi_un, hVi]
    exact_mod_cast h1
  have hsum_atomj : ∑ s : Fin B, ((atomj s).card : ℝ) = (q : ℝ) := by
    have h1 : ∑ s : Fin B, (atomj s).card = q := by
      rw [← Finset.card_biUnion (fun s1 _ s2 _ h => hj_disj s1 s2 h), hj_un, hVj]
    exact_mod_cast h1
  have hsum_atomi' : ∑ r : Fin B, ((atomi' r).card : ℝ) = (Q : ℝ) * (q' : ℝ) := by
    have h1 : ∑ r : Fin B, (atomi' r).card = ∑ u : Fin Q, (Ci u).card := by
      have hcard : ∀ r : Fin B, (atomi' r).card =
          ∑ u ∈ Finset.univ.filter (fun u => owneri u = r), (Ci u).card :=
        fun r => Finset.card_biUnion (fun u1 _ u2 _ h => hCi_disj u1 u2 h)
      simp_rw [hcard]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have h2 : ∑ u : Fin Q, (Ci u).card = Q * q' := by
      simp [hCi_card]
    rw [h2] at h1
    exact_mod_cast h1
  have hsum_atomj' : ∑ s : Fin B, ((atomj' s).card : ℝ) = (Q : ℝ) * (q' : ℝ) := by
    have h1 : ∑ s : Fin B, (atomj' s).card = ∑ v : Fin Q, (Cj v).card := by
      have hcard : ∀ s : Fin B, (atomj' s).card =
          ∑ v ∈ Finset.univ.filter (fun v => ownerj v = s), (Cj v).card :=
        fun s => Finset.card_biUnion (fun v1 _ v2 _ h => hCj_disj v1 v2 h)
      simp_rw [hcard]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have h2 : ∑ v : Fin Q, (Cj v).card = Q * q' := by
      simp [hCj_card]
    rw [h2] at h1
    exact_mod_cast h1
  have hdiff_sum : ∑ r : Fin B, ∑ s : Fin B,
      (((atomi r).card : ℝ) * ((atomj s).card : ℝ) - ((atomi' r).card : ℝ) * ((atomj' s).card : ℝ)) =
      (q : ℝ) ^ 2 - ((Q : ℝ) * (q' : ℝ)) ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul_sum, hsum_atomi, hsum_atomj,
      hsum_atomi', hsum_atomj', sq]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hloss : (q : ℝ) ^ 2 - ((Q : ℝ) * (q' : ℝ)) ^ 2 ≤ (4 / (K : ℝ)) * (q : ℝ) ^ 2 := by
    have h1 : ((K : ℝ) - 2) * (q : ℝ) ≤ (K : ℝ) * ((Q : ℝ) * (q' : ℝ)) := by
      have hcast : (((K - 2) * q : ℕ) : ℝ) ≤ ((K * (Q * q') : ℕ) : ℝ) := Nat.cast_le.mpr hKbound
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_mul, Nat.cast_mul] at hcast
      norm_num at hcast; exact hcast
    have h2 : (Q : ℝ) * (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQq'_le
    have h3 : (q : ℝ) - (Q : ℝ) * (q' : ℝ) ≤ (2 / (K : ℝ)) * (q : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]; linarith
    have h4 : (q : ℝ) + (Q : ℝ) * (q' : ℝ) ≤ 2 * (q : ℝ) := by linarith
    have h5 : 0 ≤ (q : ℝ) - (Q : ℝ) * (q' : ℝ) := by linarith
    have h6 : 0 ≤ (q : ℝ) + (Q : ℝ) * (q' : ℝ) := by positivity
    calc (q : ℝ) ^ 2 - ((Q : ℝ) * (q' : ℝ)) ^ 2
        = ((q : ℝ) - (Q : ℝ) * (q' : ℝ)) * ((q : ℝ) + (Q : ℝ) * (q' : ℝ)) := by ring
      _ ≤ ((2 / (K : ℝ)) * (q : ℝ)) * (2 * (q : ℝ)) := mul_le_mul h3 h4 h6 (by positivity)
      _ = (4 / (K : ℝ)) * (q : ℝ) ^ 2 := by ring
  simp only [Finset.sum_sub_distrib] at htot
  simp_rw [← Finset.mul_sum] at htot
  rw [hrhs_fib, hdiff_sum] at htot
  have h84 : 2 * ((4 / (K : ℝ)) * (q : ℝ) ^ 2) = (8 / (K : ℝ)) * (q : ℝ) ^ 2 := by ring
  linarith

private lemma triple_refinement_energy3_lb {n t Q q q' K : ℕ}
    (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (Vi Vj Vk : Finset (Fin n)) (hVi : Vi.card = q) (hVj : Vj.card = q) (hVk : Vk.card = q)
    (Ci Cj Ck : Fin Q → Finset (Fin n))
    (hCi_sub : ∀ u, Ci u ⊆ Vi) (hCi_card : ∀ u, (Ci u).card = q')
    (hCi_disj : ∀ u1 u2, u1 ≠ u2 → Disjoint (Ci u1) (Ci u2))
    (hCj_sub : ∀ v, Cj v ⊆ Vj) (hCj_card : ∀ v, (Cj v).card = q')
    (hCj_disj : ∀ v1 v2, v1 ≠ v2 → Disjoint (Cj v1) (Cj v2))
    (hCk_sub : ∀ w, Ck w ⊆ Vk) (hCk_card : ∀ w, (Ck w).card = q')
    (hCk_disj : ∀ w1 w2, w1 ≠ w2 → Disjoint (Ck w1) (Ck w2))
    (hK : 4 ≤ K) (hQq'_le : Q * q' ≤ q) (hKbound : (K - 2) * q ≤ K * (Q * q')) :
    (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
      triadCount χ a b c Vi Vj Vk * (triadDens H χ a b c Vi Vj Vk) ^ 2) -
      (12 / (K : ℝ)) * (q : ℝ) ^ 3 ≤
    ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        triadCount χ a b c (Ci u) (Cj v) (Ck w) * (triadDens H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2 := by
  let Vi' : Finset (Fin n) := Finset.univ.biUnion Ci
  let Vj' : Finset (Fin n) := Finset.univ.biUnion Cj
  let Vk' : Finset (Fin n) := Finset.univ.biUnion Ck
  have hi'_sub : Vi' ⊆ Vi := Finset.biUnion_subset.mpr fun u _ => hCi_sub u
  have hj'_sub : Vj' ⊆ Vj := Finset.biUnion_subset.mpr fun v _ => hCj_sub v
  have hk'_sub : Vk' ⊆ Vk := Finset.biUnion_subset.mpr fun w _ => hCk_sub w
  have hi'_card : Vi'.card = Q * q' := by
    rw [Finset.card_biUnion (fun u1 _ u2 _ h => hCi_disj u1 u2 h)]; simp [hCi_card]
  have hj'_card : Vj'.card = Q * q' := by
    rw [Finset.card_biUnion (fun v1 _ v2 _ h => hCj_disj v1 v2 h)]; simp [hCj_card]
  have hk'_card : Vk'.card = Q * q' := by
    rw [Finset.card_biUnion (fun w1 _ w2 _ h => hCk_disj w1 w2 h)]; simp [hCk_card]
  have hsum3_biUnion : ∀ f : Fin n → Fin n → Fin n → ℝ,
      ∑ x ∈ Vi', ∑ y ∈ Vj', ∑ z ∈ Vk', f x y z =
      ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q, ∑ x ∈ Ci u, ∑ y ∈ Cj v, ∑ z ∈ Ck w, f x y z := by
    intro f
    rw [Finset.sum_biUnion (fun u1 _ u2 _ h => hCi_disj u1 u2 h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ x ∈ Ci u, ∑ y ∈ Vj', ∑ z ∈ Vk', f x y z =
        ∑ v : Fin Q, ∑ w : Fin Q, ∑ y ∈ Cj v, ∑ z ∈ Ck w, f x y z := by
      intro x _
      rw [Finset.sum_biUnion (fun v1 _ v2 _ h => hCj_disj v1 v2 h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∀ y ∈ Cj v, ∑ z ∈ Vk', f x y z = ∑ w : Fin Q, ∑ z ∈ Ck w, f x y z :=
        fun y _ => Finset.sum_biUnion (fun w1 _ w2 _ h => hCk_disj w1 w2 h)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have hpt : ∀ a b c : Fin t,
      triadCount χ a b c Vi Vj Vk * (triadDens H χ a b c Vi Vj Vk) ^ 2 -
        2 * (triadCount χ a b c Vi Vj Vk - triadCount χ a b c Vi' Vj' Vk') ≤
      ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
        triadCount χ a b c (Ci u) (Cj v) (Ck w) * (triadDens H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2 := by
    intro a b c
    rw [triadCount_mul_triadDens_sq]
    have hstep_sub : (triadEdges H χ a b c Vi Vj Vk) ^ 2 / triadCount χ a b c Vi Vj Vk -
        2 * (triadCount χ a b c Vi Vj Vk - triadCount χ a b c Vi' Vj' Vk') ≤
        (triadEdges H χ a b c Vi' Vj' Vk') ^ 2 / triadCount χ a b c Vi' Vj' Vk' := by
      have he_diff : triadEdges H χ a b c Vi Vj Vk - triadEdges H χ a b c Vi' Vj' Vk' ≤
          triadCount χ a b c Vi Vj Vk - triadCount χ a b c Vi' Vj' Vk' := by
        have hrew : ∀ (X Y Z : Finset (Fin n)),
            triadCount χ a b c X Y Z - triadEdges H χ a b c X Y Z =
            ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, (1 - hInd H x y z) * triadInd χ a b c x y z := by
          intro X Y Z; unfold triadCount triadEdges
          simp only [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
        have hnonneg : ∀ x y z, 0 ≤ (1 - hInd H x y z) * triadInd χ a b c x y z :=
          fun x y z => mul_nonneg (by linarith [hInd_le_one H x y z]) (triadInd_nonneg χ a b c x y z)
        have hmono : ∑ x ∈ Vi', ∑ y ∈ Vj', ∑ z ∈ Vk', (1 - hInd H x y z) * triadInd χ a b c x y z ≤
            ∑ x ∈ Vi, ∑ y ∈ Vj, ∑ z ∈ Vk, (1 - hInd H x y z) * triadInd χ a b c x y z := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hi'_sub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _ _).trans ?_
          refine Finset.sum_le_sum fun x _ => (Finset.sum_le_sum_of_subset_of_nonneg hj'_sub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => hnonneg _ _ _).trans ?_
          exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hk'_sub fun _ _ _ =>
            hnonneg _ _ _
        rw [← hrew, ← hrew] at hmono; linarith
      have hee' : triadEdges H χ a b c Vi' Vj' Vk' ≤ triadEdges H χ a b c Vi Vj Vk := by
        unfold triadEdges
        have hn : ∀ x y z, 0 ≤ hInd H x y z * triadInd χ a b c x y z :=
          fun x y z => mul_nonneg (hInd_nonneg H x y z) (triadInd_nonneg χ a b c x y z)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hi'_sub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _).trans ?_
        refine Finset.sum_le_sum fun x _ => (Finset.sum_le_sum_of_subset_of_nonneg hj'_sub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => hn _ _ _).trans ?_
        exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hk'_sub fun _ _ _ =>
          hn _ _ _
      have hmm' : triadCount χ a b c Vi' Vj' Vk' ≤ triadCount χ a b c Vi Vj Vk := by
        unfold triadCount
        refine (Finset.sum_le_sum_of_subset_of_nonneg hi'_sub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => triadInd_nonneg χ a b c _ _ _).trans ?_
        refine Finset.sum_le_sum fun x _ => (Finset.sum_le_sum_of_subset_of_nonneg hj'_sub fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => triadInd_nonneg χ a b c _ _ _).trans ?_
        exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg hk'_sub fun _ _ _ =>
          triadInd_nonneg χ a b c _ _ _
      have hsq := sq_div_sub_bound (triadEdges_nonneg H χ a b c Vi' Vj' Vk') hee'
        (triadEdges_le_triadCount H χ a b c Vi Vj Vk) (triadEdges_le_triadCount H χ a b c Vi' Vj' Vk')
        (triadCount_nonneg χ a b c Vi' Vj' Vk') hmm'
      linarith
    have hstep_jens : (triadEdges H χ a b c Vi' Vj' Vk') ^ 2 / triadCount χ a b c Vi' Vj' Vk' ≤
        ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
          triadCount χ a b c (Ci u) (Cj v) (Ck w) * (triadDens H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2 := by
      have he_eq : triadEdges H χ a b c Vi' Vj' Vk' =
          ∑ p : Fin Q × Fin Q × Fin Q, triadEdges H χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        exact hsum3_biUnion (fun x y z => hInd H x y z * triadInd χ a b c x y z)
      have hm_eq : triadCount χ a b c Vi' Vj' Vk' =
          ∑ p : Fin Q × Fin Q × Fin Q, triadCount χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        exact hsum3_biUnion (fun x y z => triadInd χ a b c x y z)
      rw [he_eq, hm_eq]
      have hjens := sq_div_sum_le_sum_sq_div (Finset.univ : Finset (Fin Q × Fin Q × Fin Q))
        (fun p => triadEdges H χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
        (fun p => triadCount χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
        (fun p _ => triadCount_nonneg χ a b c (Ci p.1) (Cj p.2.1) (Ck p.2.2))
        (fun p _ h0 => le_antisymm (h0 ▸ triadEdges_le_triadCount H χ a b c _ _ _)
          (triadEdges_nonneg H χ a b c _ _ _))
      refine hjens.trans (le_of_eq ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
        (triadCount_mul_triadDens_sq H χ a b c (Ci u) (Cj v) (Ck w)).symm
    exact hstep_sub.trans hstep_jens
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hpt a b c
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_triadCount_eq,
    hVi, hVj, hVk, hi'_card, hj'_card, hk'_card] at hsum
  have hswap : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
      triadCount χ a b c (Ci u) (Cj v) (Ck w) * (triadDens H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2) =
      ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        triadCount χ a b c (Ci u) (Cj v) (Ck w) * (triadDens H χ a b c (Ci u) (Cj v) (Ck w)) ^ 2 := by
    let F := fun (p : Fin t × Fin t × Fin t) (r : Fin Q × Fin Q × Fin Q) =>
      triadCount χ p.1 p.2.1 p.2.2 (Ci r.1) (Cj r.2.1) (Ck r.2.2) *
      (triadDens H χ p.1 p.2.1 p.2.2 (Ci r.1) (Cj r.2.1) (Ck r.2.2)) ^ 2
    have h1 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
        F (a, b, c) (u, v, w)) = ∑ p : Fin t × Fin t × Fin t, ∑ r : Fin Q × Fin Q × Fin Q, F p r := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type]
    have h2 : (∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        F (a, b, c) (u, v, w)) = ∑ r : Fin Q × Fin Q × Fin Q, ∑ p : Fin t × Fin t × Fin t, F p r := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
    exact h1.trans (Finset.sum_comm.trans h2.symm)
  rw [hswap] at hsum
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hloss3 : (q : ℝ) * (q : ℝ) * (q : ℝ) -
      ((Q * q' : ℕ) : ℝ) * ((Q * q' : ℕ) : ℝ) * ((Q * q' : ℕ) : ℝ) ≤ (6 / (K : ℝ)) * (q : ℝ) ^ 3 := by
    have h1 : ((K : ℝ) - 2) * (q : ℝ) ≤ (K : ℝ) * ((Q * q' : ℕ) : ℝ) := by
      have hcast : (((K - 2) * q : ℕ) : ℝ) ≤ ((K * (Q * q') : ℕ) : ℝ) := Nat.cast_le.mpr hKbound
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_mul] at hcast
      norm_num at hcast
      simpa [Nat.cast_mul] using hcast
    have h2 : ((Q * q' : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hQq'_le
    have h3 : (q : ℝ) - ((Q * q' : ℕ) : ℝ) ≤ (2 / (K : ℝ)) * (q : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]; linarith
    have h4 : (q : ℝ) ^ 2 + (q : ℝ) * ((Q * q' : ℕ) : ℝ) + ((Q * q' : ℕ) : ℝ) ^ 2 ≤ 3 * (q : ℝ) ^ 2 := by
      nlinarith
    have h5 : 0 ≤ (q : ℝ) ^ 2 + (q : ℝ) * ((Q * q' : ℕ) : ℝ) + ((Q * q' : ℕ) : ℝ) ^ 2 := by positivity
    calc (q : ℝ) * (q : ℝ) * (q : ℝ) - ((Q * q' : ℕ) : ℝ) * ((Q * q' : ℕ) : ℝ) * ((Q * q' : ℕ) : ℝ)
        = ((q : ℝ) - ((Q * q' : ℕ) : ℝ)) *
          ((q : ℝ) ^ 2 + (q : ℝ) * ((Q * q' : ℕ) : ℝ) + ((Q * q' : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((2 / (K : ℝ)) * (q : ℝ)) * (3 * (q : ℝ) ^ 2) := mul_le_mul h3 h4 h5 (by positivity)
      _ = (6 / (K : ℝ)) * (q : ℝ) ^ 3 := by ring
  have h126 : 2 * ((6 / (K : ℝ)) * (q : ℝ) ^ 3) = (12 / (K : ℝ)) * (q : ℝ) ^ 3 := by ring
  linarith

private lemma chunk_cluster_refinement {n M B q K t : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hK : 4 ≤ K) (hq : B * K ^ 2 ≤ q)
    (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (hVdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (atom : Fin M → Fin B → Finset (Fin n))
    (hatom_disj : ∀ i r1 r2, r1 ≠ r2 → Disjoint (atom i r1) (atom i r2))
    (hatom_un : ∀ i, Finset.univ.biUnion (atom i) = V i) :
    let Q := B * (K - 1)
    let q' := q / (B * K)
    let M' := M * Q
    0 < M' ∧ 0 < q' ∧
    ∃ V' : Fin M' → Finset (Fin n),
      (∀ idx, (V' idx).card = q') ∧
      (∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (V' idx1) (V' idx2)) ∧
      (1 - 2 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
      ((∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 2) - 8 / (K : ℝ) ≤ energy2 V' χ ∧
      energy3 H V q χ - 12 / (K : ℝ) ≤ energy3 H V' q' χ := by
  intro Q q' M'
  have hchunks := fun i : Fin M => chunk_atoms_single hB hK hq (V i) (hVcard i) (atom i)
    (hatom_disj i) (hatom_un i)
  have hQ_pos : 0 < Q := (hchunks ⟨0, hM⟩).1
  have hq'_pos : 0 < q' := (hchunks ⟨0, hM⟩).2.1
  have hQq'_le : Q * q' ≤ q := (hchunks ⟨0, hM⟩).2.2.1
  have hKbound : (K - 2) * q ≤ K * (Q * q') := (hchunks ⟨0, hM⟩).2.2.2.1
  choose C owner hC_sub hC_card hC_disj using fun i => (hchunks i).2.2.2.2
  let eqv : Fin M' ≃ Fin M × Fin Q :=
    { toFun := fun idx => (⟨idx.val / Q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.isLt)⟩,
        ⟨idx.val % Q, Nat.mod_lt _ hQ_pos⟩)
      invFun := fun p => ⟨p.1.val * Q + p.2.val, by
        have h1 : p.1.val + 1 ≤ M := p.1.isLt
        have h2 : (p.1.val + 1) * Q ≤ M * Q := Nat.mul_le_mul_right Q h1
        have h3 : p.1.val * Q + p.2.val < (p.1.val + 1) * Q := by
          rw [add_mul, one_mul]; exact Nat.add_lt_add_left p.2.isLt _
        exact lt_of_lt_of_le h3 h2⟩
      left_inv := fun idx => Fin.ext (by
        change (idx.val / Q) * Q + idx.val % Q = idx.val
        rw [mul_comm]; exact Nat.div_add_mod idx.val Q)
      right_inv := fun ⟨i, u⟩ => by
        ext
        · change (i.val * Q + u.val) / Q = i.val
          rw [mul_comm i.val Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt u.isLt, add_zero]
        · change (i.val * Q + u.val) % Q = u.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt] }
  let V' : Fin M' → Finset (Fin n) := fun idx => C (eqv idx).1 (eqv idx).2
  have hC_subV : ∀ i u, C i u ⊆ V i := fun i u =>
    (hC_sub i u).trans (by rw [← hatom_un i]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
  have hV'_card : ∀ idx, (V' idx).card = q' := fun idx => hC_card (eqv idx).1 (eqv idx).2
  have hV'_disj : ∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (V' idx1) (V' idx2) := by
    intro idx1 idx2 hne
    by_cases hp : (eqv idx1).1 = (eqv idx2).1
    · have hu : (eqv idx1).2 ≠ (eqv idx2).2 := fun h =>
        hne (eqv.injective (Prod.ext hp h))
      dsimp only [V']; rw [hp]; exact hC_disj (eqv idx2).1 (eqv idx1).2 (eqv idx2).2 hu
    · exact Disjoint.mono (hC_subV _ _) (hC_subV _ _) (hVdisj _ _ hp)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < q := lt_of_lt_of_le (Nat.mul_pos hB (by positivity)) hq
    exact Nat.cast_pos.mpr this
  have hMq'_le : (M' : ℝ) * (q' : ℝ) ≤ (M : ℝ) * (q : ℝ) := by
    have hnat : M' * q' ≤ M * q := by
      dsimp only [M']; rw [mul_assoc]; exact Nat.mul_le_mul_left M hQq'_le
    exact_mod_cast hnat
  have hMq'_pos : 0 < (M' : ℝ) * (q' : ℝ) := by
    have : 0 < M' * q' := Nat.mul_pos (Nat.mul_pos hM hQ_pos) hq'_pos
    exact_mod_cast this
  have hvert : (1 - 2 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) := by
    have h1 : ((K : ℝ) - 2) * (q : ℝ) ≤ (K : ℝ) * ((Q : ℝ) * (q' : ℝ)) := by
      have hcast : (((K - 2) * q : ℕ) : ℝ) ≤ ((K * (Q * q') : ℕ) : ℝ) := Nat.cast_le.mpr hKbound
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_mul, Nat.cast_mul] at hcast
      norm_num at hcast; exact hcast
    have h2 : (1 - 2 / (K : ℝ)) * (q : ℝ) ≤ (Q : ℝ) * (q' : ℝ) := by
      have hsub : (1 - 2 / (K : ℝ)) * (K : ℝ) = (K : ℝ) - 2 := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hKpos.ne']
      have hmul : ((1 - 2 / (K : ℝ)) * (q : ℝ)) * (K : ℝ) ≤ ((Q : ℝ) * (q' : ℝ)) * (K : ℝ) := by
        calc ((1 - 2 / (K : ℝ)) * (q : ℝ)) * (K : ℝ)
            = ((1 - 2 / (K : ℝ)) * (K : ℝ)) * (q : ℝ) := by ring
          _ = ((K : ℝ) - 2) * (q : ℝ) := by rw [hsub]
          _ ≤ (K : ℝ) * ((Q : ℝ) * (q' : ℝ)) := h1
          _ = ((Q : ℝ) * (q' : ℝ)) * (K : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hKpos
    have h3 : (M' : ℝ) * (q' : ℝ) = (M : ℝ) * ((Q : ℝ) * (q' : ℝ)) := by
      simp only [M', Nat.cast_mul]; ring
    rw [h3]
    calc (1 - 2 / (K : ℝ)) * ((M : ℝ) * (q : ℝ))
        = (M : ℝ) * ((1 - 2 / (K : ℝ)) * (q : ℝ)) := by ring
      _ ≤ (M : ℝ) * ((Q : ℝ) * (q' : ℝ)) := mul_le_mul_of_nonneg_left h2 hMpos.le
  -- Energy 2 bound
  have he2 : ((∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 2) - 8 / (K : ℝ) ≤ energy2 V' χ := by
    have hnum_e2 : energy2 V' χ =
        (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) / ((M' : ℝ) * (q' : ℝ)) ^ 2 := by
      unfold energy2
      have hq'ne : (q' : ℝ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'_pos; positivity
      have hmul : (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) = (q' : ℝ) ^ 2 * ∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx2 _ => ?_
        split_ifs
        · rw [hV'_card idx1, hV'_card idx2]; ring
        · ring
      rw [hmul, mul_pow, mul_comm ((q' : ℝ) ^ 2), mul_div_mul_right _ _ hq'ne]
    rw [hnum_e2]
    have hrew_sum : (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) =
        ∑ i : Fin M, ∑ j : Fin M, ∑ u : Fin Q, ∑ v : Fin Q,
          if (i, u) ≠ (j, v) then ((C i u).card : ℝ) * ((C j v).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (C i u) (C j v)) ^ 2
          else 0 := by
      rw [← Equiv.sum_comp eqv.symm]
      simp_rw [← Equiv.sum_comp eqv.symm]
      simp only [V', Equiv.apply_symm_apply, eqv.symm.injective.ne_iff]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ∀ u : Fin Q, (∑ x : Fin M × Fin Q,
          if (i, u) ≠ x then ((C i u).card : ℝ) * ((C x.1 x.2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (C i u) (C x.1 x.2)) ^ 2 else 0) =
          ∑ j : Fin M, ∑ v : Fin Q,
            if (i, u) ≠ (j, v) then ((C i u).card : ℝ) * ((C j v).card : ℝ) *
              ∑ a : Fin t, (pairDens χ a (C i u) (C j v)) ^ 2 else 0 :=
        fun u => Fintype.sum_prod_type _
      simp_rw [h1]
      exact Finset.sum_comm
    have hdrop : (∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ u : Fin Q, ∑ v : Fin Q, ((C i u).card : ℝ) * ((C j v).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (C i u) (C j v)) ^ 2
        else 0) ≤
        ∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0 := by
      rw [hrew_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [if_pos hij]
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        have hne : (i, u) ≠ (j, v) := fun h => hij (congrArg Prod.fst h)
        rw [if_pos hne]
      · rw [if_neg hij]
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · exact le_rfl
    have hstep_pairs : (∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0) - (8 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ^ 2 ≤
        ∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ u : Fin Q, ∑ v : Fin Q, ((C i u).card : ℝ) * ((C j v).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (C i u) (C j v)) ^ 2
        else 0 := by
      have hterm : ∀ i j : Fin M,
          (if i ≠ j then ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
              ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2 else 0) -
            (8 / (K : ℝ)) * (q : ℝ) ^ 2 ≤
          if i ≠ j then ∑ u : Fin Q, ∑ v : Fin Q, ((C i u).card : ℝ) * ((C j v).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (C i u) (C j v)) ^ 2 else 0 := by
        intro i j
        by_cases hij : i ≠ j
        · rw [if_pos hij, if_pos hij]
          exact pair_refinement_energy2_lb χ (V i) (V j) (hVcard i) (hVcard j)
            (atom i) (atom j) (hatom_disj i) (hatom_un i) (hatom_disj j) (hatom_un j)
            (C i) (C j) (owner i) (owner j) (hC_sub i) (hC_card i) (hC_disj i)
            (hC_sub j) (hC_card j) (hC_disj j) hK hQq'_le hKbound
        · rw [if_neg hij, if_neg hij]; have : 0 ≤ (8 / (K : ℝ)) * (q : ℝ) ^ 2 := (by positivity); linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ => hterm i j
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have heq : (M : ℝ) * ((M : ℝ) * ((8 / (K : ℝ)) * (q : ℝ) ^ 2)) =
          (8 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ^ 2 := by ring
      linarith
    have hnum_le := hstep_pairs.trans hdrop
    have hdiv1 : ((∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 2) - 8 / (K : ℝ) ≤
        (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) / ((M : ℝ) * (q : ℝ)) ^ 2 := by
      have hden_pos : 0 < ((M : ℝ) * (q : ℝ)) ^ 2 := by positivity
      rw [← mul_div_cancel_right₀ (8 / (K : ℝ)) hden_pos.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hnum_le hden_pos.le
    have hdiv2 : (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) / ((M : ℝ) * (q : ℝ)) ^ 2 ≤
        (∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0) / ((M' : ℝ) * (q' : ℝ)) ^ 2 := by
      have hnum_nn : 0 ≤ ∑ idx1 : Fin M', ∑ idx2 : Fin M',
          if idx1 ≠ idx2 then ((V' idx1).card : ℝ) * ((V' idx2).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (V' idx1) (V' idx2)) ^ 2
          else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · exact le_rfl
      have hsq_le : ((M' : ℝ) * (q' : ℝ)) ^ 2 ≤ ((M : ℝ) * (q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hMq'_pos.le hMq'_le 2
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) hsq_le
    exact hdiv1.trans hdiv2
  -- Energy 3 bound
  have he3 : energy3 H V q χ - 12 / (K : ℝ) ≤ energy3 H V' q' χ := by
    unfold energy3
    have hrew3 : (∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
        if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
              (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
        else 0) =
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
        if (i, u) ≠ (j, v) ∧ (j, v) ≠ (k, w) ∧ (i, u) ≠ (k, w) then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (C i u) (C j v) (C k w) *
              (triadDens H χ a b c (C i u) (C j v) (C k w)) ^ 2
        else 0 := by
      let F := fun (p1 p2 p3 : Fin M × Fin Q) =>
        if p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (C p1.1 p1.2) (C p2.1 p2.2) (C p3.1 p3.2) *
              (triadDens H χ a b c (C p1.1 p1.2) (C p2.1 p2.2) (C p3.1 p3.2)) ^ 2
        else 0
      have h1 : (∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
          if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
                (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
          else 0) = ∑ p1 : Fin M × Fin Q, ∑ p2 : Fin M × Fin Q, ∑ p3 : Fin M × Fin Q, F p1 p2 p3 := by
        rw [← Equiv.sum_comp eqv.symm]
        refine Finset.sum_congr rfl fun p1 _ => ?_
        rw [← Equiv.sum_comp eqv.symm]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [← Equiv.sum_comp eqv.symm]
        refine Finset.sum_congr rfl fun p3 _ => ?_
        simp only [F, V', Equiv.apply_symm_apply, eqv.symm.injective.ne_iff]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ∀ u : Fin Q, (∑ p2 : Fin M × Fin Q, ∑ p3 : Fin M × Fin Q, F (i, u) p2 p3) =
          ∑ j : Fin M, ∑ k : Fin M, ∑ v : Fin Q, ∑ w : Fin Q, F (i, u) (j, v) (k, w) := by
        intro u
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h3 : ∀ v : Fin Q, (∑ p3 : Fin M × Fin Q, F (i, u) (j, v) p3) =
            ∑ k : Fin M, ∑ w : Fin Q, F (i, u) (j, v) (k, w) := fun v => Fintype.sum_prod_type _
        simp_rw [h3]
        exact Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hdrop3 : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (C i u) (C j v) (C k w) *
                (triadDens H χ a b c (C i u) (C j v) (C k w)) ^ 2
        else 0) ≤
      ∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
        if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
              (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
        else 0 := by
      rw [hrew3]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      by_cases hijk : i ≠ j ∧ j ≠ k ∧ i ≠ k
      · rw [if_pos hijk]
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
        have hne : (i, u) ≠ (j, v) ∧ (j, v) ≠ (k, w) ∧ (i, u) ≠ (k, w) :=
          ⟨fun h => hijk.1 (congrArg Prod.fst h), fun h => hijk.2.1 (congrArg Prod.fst h),
           fun h => hijk.2.2 (congrArg Prod.fst h)⟩
        rw [if_pos hne]
      · rw [if_neg hijk]
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (triadCount_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
        · exact le_rfl
    have hstep3 : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
        else 0) - (12 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ^ 3 ≤
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (C i u) (C j v) (C k w) *
                (triadDens H χ a b c (C i u) (C j v) (C k w)) ^ 2
        else 0 := by
      have hterm : ∀ i j k : Fin M,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
          else 0) - (12 / (K : ℝ)) * (q : ℝ) ^ 3 ≤
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ∑ u : Fin Q, ∑ v : Fin Q, ∑ w : Fin Q,
              ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
                triadCount χ a b c (C i u) (C j v) (C k w) *
                  (triadDens H χ a b c (C i u) (C j v) (C k w)) ^ 2
          else 0 := by
        intro i j k
        by_cases hijk : i ≠ j ∧ j ≠ k ∧ i ≠ k
        · rw [if_pos hijk, if_pos hijk]
          exact triple_refinement_energy3_lb H χ (V i) (V j) (V k) (hVcard i) (hVcard j) (hVcard k)
            (C i) (C j) (C k) (hC_subV i) (hC_card i) (hC_disj i)
            (hC_subV j) (hC_card j) (hC_disj j) (hC_subV k) (hC_card k) (hC_disj k)
            hK hQq'_le hKbound
        · rw [if_neg hijk, if_neg hijk]; have : 0 ≤ (12 / (K : ℝ)) * (q : ℝ) ^ 3 := (by positivity); linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun k _ => hterm i j k
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have heq : (M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((12 / (K : ℝ)) * (q : ℝ) ^ 3))) =
          (12 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ^ 3 := by ring
      linarith
    have hnum3 := hstep3.trans hdrop3
    have hden3_pos : 0 < ((M : ℝ) * (q : ℝ)) ^ 3 := by positivity
    have hdiv1 : ((∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 3) - 12 / (K : ℝ) ≤
      (∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
        if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
              (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 3 := by
      rw [← mul_div_cancel_right₀ (12 / (K : ℝ)) hden3_pos.ne', ← sub_div]
      exact div_le_div_of_nonneg_right hnum3 hden3_pos.le
    have hdiv2 : (∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
        if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
              (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 3 ≤
      (∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
        if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
              (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
        else 0) / ((M' : ℝ) * (q' : ℝ)) ^ 3 := by
      have hnn : 0 ≤ ∑ idx1 : Fin M', ∑ idx2 : Fin M', ∑ idx3 : Fin M',
          if idx1 ≠ idx2 ∧ idx2 ≠ idx3 ∧ idx1 ≠ idx3 then
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              triadCount χ a b c (V' idx1) (V' idx2) (V' idx3) *
                (triadDens H χ a b c (V' idx1) (V' idx2) (V' idx3)) ^ 2
          else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (triadCount_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
        · exact le_rfl
      have hcube : ((M' : ℝ) * (q' : ℝ)) ^ 3 ≤ ((M : ℝ) * (q : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hMq'_pos.le hMq'_le 3
      exact div_le_div_of_nonneg_left hnn (by positivity) hcube
    exact hdiv1.trans hdiv2
  exact ⟨Nat.mul_pos hM hQ_pos, hq'_pos, V', hV'_card, hV'_disj, hvert, he2, he3⟩

private lemma c4_reg_step {n M q K t : ℕ}
    (hM : 0 < M) (hK : 4 ≤ K) (hq : 4 ^ M * K ^ 2 ≤ q)
    (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (hVdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (γ η : ℝ) (hη : 0 < η)
    (hirreg : γ * (M : ℝ) ^ 2 ≤ (irregPairCount V χ η : ℝ)) :
    let B := 4 ^ M
    let Q := B * (K - 1)
    let q' := q / (B * K)
    let M' := M * Q
    0 < M' ∧ 0 < q' ∧
    ∃ V' : Fin M' → Finset (Fin n),
      (∀ idx, (V' idx).card = q') ∧
      (∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (V' idx1) (V' idx2)) ∧
      (1 - 2 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
      energy2 V χ + γ * η ^ 8 - 8 / (K : ℝ) ≤ energy2 V' χ ∧
      energy3 H V q χ - 12 / (K : ℝ) ≤ energy3 H V' q' χ := by
  classical
  intro B Q q' M'
  have hB_pos : 0 < B := by positivity
  have hq_pos : 0 < q := lt_of_lt_of_le (Nat.mul_pos hB_pos (by positivity)) hq
  have hVne : ∀ i : Fin M, (V i).Nonempty := fun i => Finset.card_pos.mp (by rw [hVcard i]; exact hq_pos)
  -- For each ordered pair (i, j) that is irregular, choose bad color and witness (x1, y1)
  let IsBadPair : Fin M → Fin M → Prop := fun i j => i ≠ j ∧ ∃ a : Fin t, ¬ IsC4Regular χ a (V i) (V j) η
  have hpick : ∀ i j : Fin M, IsBadPair i j →
      ∃ (a : Fin t) (x1 y1 : Fin n), x1 ∈ V i ∧ y1 ∈ V j ∧
        ((V i).card : ℝ) * ((V j).card : ℝ) * ((pairDens χ a (V i) (V j)) ^ 2 + η ^ 8) ≤
          ∑ r : Bool, ∑ s : Bool,
            (((V i).filter fun x => decide (χ x y1 = a) = r).card : ℝ) *
            (((V j).filter fun y => decide (χ x1 y = a) = s).card : ℝ) *
            (pairDens χ a ((V i).filter fun x => decide (χ x y1 = a) = r)
                          ((V j).filter fun y => decide (χ x1 y = a) = s)) ^ 2 := by
    intro i j ⟨_, a, ha⟩
    obtain ⟨x1, hx1, y1, hy1, hinc⟩ := c4_energy_increment_pair χ a (V i) (V j) η hη (hVne i) (hVne j) ha
    exact ⟨a, x1, y1, hx1, hy1, hinc⟩
  -- Build Fin (2 * M) boolean code for each vertex x ∈ V i
  let pred : Fin M → Fin (2 * M) → Fin n → Bool := fun i k x =>
    if hk : k.val < M then
      let j : Fin M := ⟨k.val, hk⟩
      if h : IsBadPair i j then
        let a := Classical.choose (hpick i j h)
        let y1 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hpick i j h)))
        decide (χ x y1 = a)
      else false
    else
      let j : Fin M := ⟨k.val - M, by omega⟩
      if h : IsBadPair j i then
        let a := Classical.choose (hpick j i h)
        let x1 := Classical.choose (Classical.choose_spec (hpick j i h))
        decide (χ x1 x = a)
      else false
  have hcard_code : Fintype.card (Fin (2 * M) → Bool) = B := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    dsimp only [B]; rw [pow_mul]; norm_num
  let codeEquiv : (Fin (2 * M) → Bool) ≃ Fin B := (Fintype.equivFin _).trans (finCongr hcard_code)
  let codeOf : Fin M → Fin n → Fin B := fun i x => codeEquiv (fun k => pred i k x)
  let atom : Fin M → Fin B → Finset (Fin n) := fun i r => (V i).filter fun x => codeOf i x = r
  have hatom_disj : ∀ i r1 r2, r1 ≠ r2 → Disjoint (atom i r1) (atom i r2) := by
    intro i r1 r2 hne
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [atom, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hatom_un : ∀ i, Finset.univ.biUnion (atom i) = V i := by
    intro i; ext x; simp [atom]
  -- Helper: refining any coarse partition by atom only increases pair energy!
  have hrefine_pair : ∀ (i j : Fin M) (a : Fin t) (pX : Fin n → Bool) (pY : Fin n → Bool),
      (∃ kX : Fin (2 * M), ∀ x ∈ V i, pred i kX x = pX x) →
      (∃ kY : Fin (2 * M), ∀ y ∈ V j, pred j kY y = pY y) →
      ∑ r0 : Bool, ∑ s0 : Bool,
        (((V i).filter fun x => pX x = r0).card : ℝ) *
        (((V j).filter fun y => pY y = s0).card : ℝ) *
        (pairDens χ a ((V i).filter fun x => pX x = r0) ((V j).filter fun y => pY y = s0)) ^ 2 ≤
      ∑ r : Fin B, ∑ s : Fin B,
        ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 := by
    intro i j a pX pY ⟨kX, hkX⟩ ⟨kY, hkY⟩
    let mapX : Fin B → Bool := fun r => (codeEquiv.symm r) kX
    let mapY : Fin B → Bool := fun s => (codeEquiv.symm s) kY
    have hX_un : ∀ r0 : Bool, (V i).filter (fun x => pX x = r0) =
        (Finset.univ.filter fun r : Fin B => mapX r = r0).biUnion (atom i) := by
      intro r0; ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, atom, mapX]
      constructor
      · rintro ⟨hx, hpx⟩
        refine ⟨codeOf i x, ?_, hx, rfl⟩
        simp only [codeOf, Equiv.symm_apply_apply]; rw [hkX x hx, hpx]
      · rintro ⟨r, hr, hx, hcx⟩
        refine ⟨hx, ?_⟩
        rw [← hkX x hx]; have := congrArg (fun u => (codeEquiv.symm u) kX) hcx
        simpa only [codeOf, Equiv.symm_apply_apply] using this.trans hr
    have hY_un : ∀ s0 : Bool, (V j).filter (fun y => pY y = s0) =
        (Finset.univ.filter fun s : Fin B => mapY s = s0).biUnion (atom j) := by
      intro s0; ext y
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, atom, mapY]
      constructor
      · rintro ⟨hy, hpy⟩
        refine ⟨codeOf j y, ?_, hy, rfl⟩
        simp only [codeOf, Equiv.symm_apply_apply]; rw [hkY y hy, hpy]
      · rintro ⟨s, hs, hy, hcy⟩
        refine ⟨hy, ?_⟩
        rw [← hkY y hy]; have := congrArg (fun u => (codeEquiv.symm u) kY) hcy
        simpa only [codeOf, Equiv.symm_apply_apply] using this.trans hs
    have hblock : ∀ r0 s0 : Bool,
        (((V i).filter fun x => pX x = r0).card : ℝ) *
        (((V j).filter fun y => pY y = s0).card : ℝ) *
        (pairDens χ a ((V i).filter fun x => pX x = r0) ((V j).filter fun y => pY y = s0)) ^ 2 ≤
        ∑ r ∈ Finset.univ.filter (fun r => mapX r = r0),
          ∑ s ∈ Finset.univ.filter (fun s => mapY s = s0),
            ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 := by
      intro r0 s0
      rw [hX_un r0, hY_un s0]
      exact pair_jensen_biUnion χ a _ _ (atom i) (atom j)
        (fun r1 _ r2 _ h => hatom_disj i r1 r2 h) (fun s1 _ s2 _ h => hatom_disj j s1 s2 h)
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun r0 _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) fun s0 _ => hblock r0 s0
    refine htot.trans (le_of_eq ?_)
    have h1 : ∀ r0 : Bool, (∑ s0 : Bool, ∑ r ∈ Finset.univ.filter (fun r => mapX r = r0),
        ∑ s ∈ Finset.univ.filter (fun s => mapY s = s0),
          ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2) =
        ∑ r ∈ Finset.univ.filter (fun r => mapX r = r0), ∑ s : Fin B,
          ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 := by
      intro r0; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hbase_pair : ∀ (i j : Fin M) (a : Fin t),
      ((V i).card : ℝ) * ((V j).card : ℝ) * (pairDens χ a (V i) (V j)) ^ 2 ≤
      ∑ r : Fin B, ∑ s : Fin B,
        ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 := by
    intro i j a
    rw [← hatom_un i, ← hatom_un j]
    exact pair_jensen_biUnion χ a Finset.univ Finset.univ (atom i) (atom j)
      (fun r1 _ r2 _ h => hatom_disj i r1 r2 h) (fun s1 _ s2 _ h => hatom_disj j s1 s2 h)
  -- Total atom energy gain >= γ * η^8
  have hatom_gain : energy2 V χ + γ * η ^ 8 ≤
      (∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 2 := by
    have hpair_gain : ∀ i j : Fin M,
        (if i ≠ j then (q : ℝ) ^ 2 * ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) +
        (if IsBadPair i j then (q : ℝ) ^ 2 * η ^ 8 else 0) ≤
        if i ≠ j then ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
          ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2 else 0 := by
      intro i j
      by_cases hij : i ≠ j
      · rw [if_pos hij, if_pos hij]
        have hswap_a : (∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2) =
            ∑ a : Fin t, ∑ r : Fin B, ∑ s : Fin B,
              ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 := by
          simp_rw [Finset.mul_sum]
          have h1 : ∀ r : Fin B, (∑ s : Fin B, ∑ a : Fin t,
              ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2) =
              ∑ a : Fin t, ∑ s : Fin B,
                ((atom i r).card : ℝ) * ((atom j s).card : ℝ) * (pairDens χ a (atom i r) (atom j s)) ^ 2 :=
            fun r => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
        rw [hswap_a]
        by_cases hbad : IsBadPair i j
        · rw [if_pos hbad]
          let a0 := Classical.choose (hpick i j hbad)
          let x1 := Classical.choose (Classical.choose_spec (hpick i j hbad))
          let y1 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hpick i j hbad)))
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpick i j hbad)))
          have hinc_a0 : (q : ℝ) ^ 2 * ((pairDens χ a0 (V i) (V j)) ^ 2 + η ^ 8) ≤
              ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
                (pairDens χ a0 (atom i r) (atom j s)) ^ 2 := by
            have h1 : (q : ℝ) ^ 2 * ((pairDens χ a0 (V i) (V j)) ^ 2 + η ^ 8) ≤
                ∑ r : Bool, ∑ s : Bool,
                  (((V i).filter fun x => decide (χ x y1 = a0) = r).card : ℝ) *
                  (((V j).filter fun y => decide (χ x1 y = a0) = s).card : ℝ) *
                  (pairDens χ a0 ((V i).filter fun x => decide (χ x y1 = a0) = r)
                                ((V j).filter fun y => decide (χ x1 y = a0) = s)) ^ 2 := by
              simpa only [a0, x1, y1, hVcard i, hVcard j, ← sq] using hspec.2.2
            refine h1.trans (hrefine_pair i j a0 (fun x => decide (χ x y1 = a0))
              (fun y => decide (χ x1 y = a0)) ?_ ?_)
            · refine ⟨⟨j.val, by omega⟩, fun x _ => ?_⟩
              have hjlt : j.val < M := j.isLt
              simp only [pred, hjlt, ↓reduceDIte, Fin.eta, hbad, a0, y1]
            · refine ⟨⟨M + i.val, by omega⟩, fun y _ => ?_⟩
              have hnot : ¬ M + i.val < M := by omega
              have hsub : M + i.val - M = i.val := by omega
              simp only [pred, hnot, ↓reduceDIte]
              have heq : (⟨M + i.val - M, by omega⟩ : Fin M) = i := Fin.ext hsub
              simp only [heq, hbad, ↓reduceDIte, a0, x1]
          have hsum_split : (q : ℝ) ^ 2 * (∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2) + (q : ℝ) ^ 2 * η ^ 8 =
              ∑ a : Fin t, ((q : ℝ) ^ 2 * (pairDens χ a (V i) (V j)) ^ 2 +
                if a = a0 then (q : ℝ) ^ 2 * η ^ 8 else 0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ a0)]
          rw [hsum_split]
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a = a0
          · subst ha; rw [if_pos rfl]; linarith
          · rw [if_neg ha, add_zero]
            have hb := hbase_pair i j a
            rw [hVcard i, hVcard j, ← sq] at hb; exact hb
        · rw [if_neg hbad, add_zero, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          have hb := hbase_pair i j a
          rw [hVcard i, hVcard j, ← sq] at hb; exact hb
      · have hnb : ¬ IsBadPair i j := fun h => hij h.1
        rw [if_neg hij, if_neg hnb, if_neg hij, add_zero]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ => hpair_gain i j
    simp only [Finset.sum_add_distrib] at hsum
    have hbad_sum : (∑ i : Fin M, ∑ j : Fin M, if IsBadPair i j then (q : ℝ) ^ 2 * η ^ 8 else 0) =
        (irregPairCount V χ η : ℝ) * ((q : ℝ) ^ 2 * η ^ 8) := by
      unfold irregPairCount
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [IsBadPair]; split_ifs <;> simp
    have hbase_sum : (∑ i : Fin M, ∑ j : Fin M,
        if i ≠ j then (q : ℝ) ^ 2 * ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) =
        (q : ℝ) ^ 2 * (∑ i : Fin M, ∑ j : Fin M,
          if i ≠ j then ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hbase_sum, hbad_sum] at hsum
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hden_pos : 0 < ((M : ℝ) * (q : ℝ)) ^ 2 := by positivity
    have hq2ne : (q : ℝ) ^ 2 ≠ 0 := by positivity
    have hge : (energy2 V χ + γ * η ^ 8) * ((M : ℝ) * (q : ℝ)) ^ 2 ≤
        ∑ i : Fin M, ∑ j : Fin M, if i ≠ j then
          ∑ r : Fin B, ∑ s : Fin B, ((atom i r).card : ℝ) * ((atom j s).card : ℝ) *
            ∑ a : Fin t, (pairDens χ a (atom i r) (atom j s)) ^ 2
        else 0 := by
      have h1 : energy2 V χ * ((M : ℝ) * (q : ℝ)) ^ 2 =
          (q : ℝ) ^ 2 * (∑ i : Fin M, ∑ j : Fin M,
            if i ≠ j then ∑ a : Fin t, (pairDens χ a (V i) (V j)) ^ 2 else 0) := by
        unfold energy2
        have hM2ne : (M : ℝ) ^ 2 ≠ 0 := by positivity
        rw [mul_pow, div_mul_eq_mul_div, mul_comm ((M : ℝ) ^ 2), ← mul_assoc,
          mul_div_cancel_right₀ _ hM2ne]
        ring
      have h2 : (γ * η ^ 8) * ((M : ℝ) * (q : ℝ)) ^ 2 ≤
          (irregPairCount V χ η : ℝ) * ((q : ℝ) ^ 2 * η ^ 8) := by
        calc (γ * η ^ 8) * ((M : ℝ) * (q : ℝ)) ^ 2
            = (γ * (M : ℝ) ^ 2) * ((q : ℝ) ^ 2 * η ^ 8) := by ring
          _ ≤ (irregPairCount V χ η : ℝ) * ((q : ℝ) ^ 2 * η ^ 8) :=
            mul_le_mul_of_nonneg_right hirreg (by positivity)
      rw [add_mul, h1]; linarith
    exact (le_div_iff₀ hden_pos).mpr hge
  obtain ⟨hM', hq', V', hV'c, hV'd, hvert, he2_chunk, he3_chunk⟩ :=
    chunk_cluster_refinement hM hB_pos hK hq H χ V hVcard hVdisj atom hatom_disj hatom_un
  exact ⟨hM', hq', V', hV'c, hV'd, hvert, by linarith, he3_chunk⟩

private lemma c4_reg_iter (γ η ρ_e3 ρ_v : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hρe : 0 < ρ_e3) (hρv : 0 < ρ_v) :
    ∀ (steps : ℕ) (M : ℕ), 0 < M →
      ∃ (M_max q_min : ℕ), 0 < q_min ∧
        ∀ {n q t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t),
          q_min ≤ q →
          ∀ V : Fin M → Finset (Fin n),
            (∀ i, (V i).card = q) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
            1 - (steps : ℝ) * (γ * η ^ 8 / 2) ≤ energy2 V χ →
            ∃ (M' q' : ℕ) (V' : Fin M' → Finset (Fin n)),
              M ≤ M' ∧ M' ≤ M_max ∧ 0 < q' ∧
              (∀ i, (V' i).card = q') ∧ (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
              (1 - (steps : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
              energy3 H V q χ - (steps : ℝ) * ρ_e3 ≤ energy3 H V' q' χ ∧
              (irregPairCount V' χ η : ℝ) < γ * (M' : ℝ) ^ 2 := by
  have hK_ex : ∃ K : ℕ, 4 ≤ K ∧ 8 / (K : ℝ) ≤ γ * η ^ 8 / 2 ∧ 12 / (K : ℝ) ≤ ρ_e3 ∧ 2 / (K : ℝ) ≤ ρ_v := by
    let K0 : ℕ := max 4 (max (Nat.ceil (16 / (γ * η ^ 8)) + 1)
      (max (Nat.ceil (12 / ρ_e3) + 1) (Nat.ceil (2 / ρ_v) + 1)))
    have hK4 : 4 ≤ K0 := le_max_left _ _
    have hKpos : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (show 0 < K0 by omega)
    refine ⟨K0, hK4, ?_, ?_, ?_⟩
    · have h1 : 16 / (γ * η ^ 8) ≤ (K0 : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
      have h2 : 16 ≤ (K0 : ℝ) * (γ * η ^ 8) := (div_le_iff₀ (by positivity)).mp h1
      rw [div_le_iff₀ hKpos]; linarith
    · have h1 : 12 / ρ_e3 ≤ (K0 : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      have h2 : 12 ≤ (K0 : ℝ) * ρ_e3 := (div_le_iff₀ hρe).mp h1
      rw [div_le_iff₀ hKpos]; linarith
    · have h1 : 2 / ρ_v ≤ (K0 : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      have h2 : 2 ≤ (K0 : ℝ) * ρ_v := (div_le_iff₀ hρv).mp h1
      rw [div_le_iff₀ hKpos]; linarith
  obtain ⟨K, hK4, h8K, h12K, h2K⟩ := hK_ex
  intro steps
  induction steps with
  | zero =>
    intro M hM
    refine ⟨M, max 1 (4 ^ M * K ^ 2), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
    intro n q t H χ hq V hVcard hVdisj he2
    have hq_pos : 0 < q := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hq
    have hirr : (irregPairCount V χ η : ℝ) < γ * (M : ℝ) ^ 2 := by
      by_contra hge
      push Not at hge
      obtain ⟨_, _, V', _, _, _, he2', _⟩ :=
        c4_reg_step hM hK4 (le_trans (le_max_right _ _) hq) H χ V hVcard hVdisj γ η hη hge
      have hle1 := energy2_le_one V' χ
      simp only [Nat.cast_zero, zero_mul, sub_zero] at he2
      have : 0 < γ * η ^ 8 / 2 := by positivity
      linarith
    refine ⟨M, q, V, le_rfl, le_rfl, hq_pos, hVcard, hVdisj, by simp, by simp, hirr⟩
  | succ s ih =>
    intro M hM
    let B := 4 ^ M
    let Q := B * (K - 1)
    let M1 := M * Q
    have hB_pos : 0 < B := by positivity
    have hQ_pos : 0 < Q := Nat.mul_pos hB_pos (by omega)
    have hM1_pos : 0 < M1 := Nat.mul_pos hM hQ_pos
    obtain ⟨M_max_ih, q_min_ih, hqmin_ih_pos, hih⟩ := ih M1 hM1_pos
    let q_min := max (B * K ^ 2) (B * K * q_min_ih)
    have hq_min_pos : 0 < q_min := lt_of_lt_of_le (Nat.mul_pos hB_pos (by positivity)) (le_max_left _ _)
    refine ⟨max M M_max_ih, q_min, hq_min_pos, ?_⟩
    intro n q t H χ hq V hVcard hVdisj he2
    have hq_pos : 0 < q := lt_of_lt_of_le hq_min_pos hq
    by_cases hgood : (irregPairCount V χ η : ℝ) < γ * (M : ℝ) ^ 2
    · refine ⟨M, q, V, le_rfl, le_max_left _ _, hq_pos, hVcard, hVdisj, ?_, ?_, hgood⟩
      · have h1 : 1 - ((s + 1 : ℕ) : ℝ) * ρ_v ≤ 1 := by
          have : 0 ≤ ((s + 1 : ℕ) : ℝ) * ρ_v := by positivity
          linarith
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) * (q : ℝ) by positivity]
      · have : 0 ≤ ((s + 1 : ℕ) : ℝ) * ρ_e3 := by positivity
        linarith
    · push Not at hgood
      have hqBK2 : B * K ^ 2 ≤ q := (le_max_left _ _).trans hq
      obtain ⟨_, hq1_pos, V1, hV1card, hV1disj, hvert1, he2_1, he3_1⟩ :=
        c4_reg_step hM hK4 hqBK2 H χ V hVcard hVdisj γ η hη hgood
      have hq1_ge : q_min_ih ≤ q / (B * K) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hB_pos (by omega))]
        rw [mul_comm]; exact (le_max_right _ _).trans hq
      have he2_ih : 1 - (s : ℝ) * (γ * η ^ 8 / 2) ≤ energy2 V1 χ := by
        simp only [Nat.cast_add, Nat.cast_one] at he2; linarith
      obtain ⟨M', q', V', hM1_le, hM'_le, hq'_pos, hV'card, hV'disj, hvert_ih, he3_ih, hirr'⟩ :=
        hih H χ hq1_ge V1 hV1card hV1disj he2_ih
      have hM_le_M1 : M ≤ M1 := Nat.le_mul_of_pos_right M hQ_pos
      have hvert_comb : (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) := by
        have h1 : (1 - ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M1 : ℝ) * ((q / (B * K) : ℕ) : ℝ) := by
          have : (1 - ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (1 - 2 / (K : ℝ)) * ((M : ℝ) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact this.trans hvert1
        have hMq_nn : 0 ≤ (M : ℝ) * (q : ℝ) := by positivity
        by_cases hneg : 1 - (s : ℝ) * ρ_v ≤ 0
        · have hneg1 : 1 - ((s + 1 : ℕ) : ℝ) * ρ_v ≤ 0 := by
            simp only [Nat.cast_add, Nat.cast_one]; linarith
          have h0 : (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg1 hMq_nn
          exact h0.trans (by positivity)
        · push Not at hneg
          have hprod : (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) ≤ (1 - (s : ℝ) * ρ_v) * (1 - ρ_v) := by
            simp only [Nat.cast_add, Nat.cast_one]
            have : 0 ≤ (s : ℝ) * ρ_v * ρ_v := by positivity
            linarith
          calc (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ))
              ≤ ((1 - (s : ℝ) * ρ_v) * (1 - ρ_v)) * ((M : ℝ) * (q : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod hMq_nn
            _ = (1 - (s : ℝ) * ρ_v) * ((1 - ρ_v) * ((M : ℝ) * (q : ℝ))) := by ring
            _ ≤ (1 - (s : ℝ) * ρ_v) * ((M1 : ℝ) * ((q / (B * K) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 hneg.le
            _ ≤ (M' : ℝ) * (q' : ℝ) := hvert_ih
      have he3_comb : energy3 H V q χ - ((s + 1 : ℕ) : ℝ) * ρ_e3 ≤ energy3 H V' q' χ := by
        simp only [Nat.cast_add, Nat.cast_one]; linarith
      exact ⟨M', q', V', hM_le_M1.trans hM1_le, hM'_le.trans (le_max_right _ _), hq'_pos,
        hV'card, hV'disj, hvert_comb, he3_comb, hirr'⟩

private lemma c4_regularity_lemma (M : ℕ) (hM : 0 < M)
    (γ η ρ_e3 ρ_v : ℝ) (hγ : 0 < γ) (hη : 0 < η) (hρe : 0 < ρ_e3) (hρv : 0 < ρ_v) :
    ∃ (M_max q_min : ℕ), 0 < q_min ∧
      ∀ {n q t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t),
        q_min ≤ q →
        ∀ V : Fin M → Finset (Fin n),
          (∀ i, (V i).card = q) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
          ∃ (M' q' : ℕ) (V' : Fin M' → Finset (Fin n)),
            M ≤ M' ∧ M' ≤ M_max ∧ 0 < q' ∧
            (∀ i, (V' i).card = q') ∧ (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
            (1 - ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
            energy3 H V q χ - ρ_e3 ≤ energy3 H V' q' χ ∧
            (irregPairCount V' χ η : ℝ) < γ * (M' : ℝ) ^ 2 := by
  let R : ℕ := Nat.ceil (2 / (γ * η ^ 8)) + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨M_max, q_min, hq_pos, hiter⟩ :=
    c4_reg_iter γ η (ρ_e3 / (R : ℝ)) (ρ_v / (R : ℝ)) hγ hη (by positivity) (by positivity) R M hM
  refine ⟨M_max, q_min, hq_pos, fun H χ hq V hVcard hVdisj => ?_⟩
  have hbase : 1 - (R : ℝ) * (γ * η ^ 8 / 2) ≤ energy2 V χ := by
    have h1 : 2 / (γ * η ^ 8) ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have h2 : 2 ≤ (R : ℝ) * (γ * η ^ 8) := (div_le_iff₀ (by positivity)).mp h1
    linarith [energy2_nonneg V χ]
  obtain ⟨M', q', V', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hiter H χ hq V hVcard hVdisj hbase
  rw [mul_div_cancel₀ _ hR_pos.ne'] at h6 h7
  exact ⟨M', q', V', h1, h2, h3, h4, h5, h6, h7, h8⟩


/-!
### Section 1.3: 3-Graph Octahedral Regularity Lemma
-/

private lemma sum_piFinset_const_coord {α : Type*} [DecidableEq α] {r : ℕ}
    (T : Finset α) (i : Fin r) (h : α → ℝ) :
    ∑ samp ∈ Fintype.piFinset (fun _ : Fin r => T), h (samp i) =
      (T.card : ℝ) ^ (r - 1) * ∑ s ∈ T, h s := by
  let S := Fintype.piFinset (fun _ : {w : Fin r // w ≠ i} => T)
  have hbij : ∑ samp ∈ Fintype.piFinset (fun _ : Fin r => T), h (samp i) =
      ∑ p ∈ S ×ˢ T, h p.2 := by
    symm
    refine Finset.sum_bij (fun p _ w => if hw : w = i then p.2 else p.1 ⟨w, hw⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [S, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro w; by_cases hw : w = i <;> simp [hw, hp.1, hp.2]
    · intro p1 _ p2 _ heq
      have hi := congrFun heq i; simp only [↓reduceDIte] at hi
      refine Prod.ext (funext fun ⟨w, hw⟩ => ?_) hi
      have := congrFun heq w; simpa [hw] using this
    · intro samp hs
      simp only [Fintype.mem_piFinset] at hs
      refine ⟨(fun w => samp w.1, samp i), ?_, ?_⟩
      · simp only [S, Finset.mem_product, Fintype.mem_piFinset]; exact ⟨fun w => hs w.1, hs i⟩
      · funext w; by_cases hw : w = i <;> simp [hw]
    · intro p _; simp
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : S.card = T.card ^ (r - 1) := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card {w : Fin r // w ≠ i} = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {w : Fin r // w = i} = 1 := Fintype.card_unique
      omega
    rw [hc]
  exact_mod_cast hcard

private lemma sum_piFinset_const_two_coords {α : Type*} [DecidableEq α] {r : ℕ}
    (T : Finset α) {i j : Fin r} (hij : i ≠ j) (h : α → α → ℝ) :
    ∑ samp ∈ Fintype.piFinset (fun _ : Fin r => T), h (samp i) (samp j) =
      (T.card : ℝ) ^ (r - 2) * ∑ s ∈ T, ∑ s' ∈ T, h s s' := by
  rw [sum_piFinset_split2 (fun _ : Fin r => T) hij]
  simp only [↓reduceDIte, hij.symm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Fintype.piFinset (fun _ : {w : Fin r // w ≠ i ∧ w ≠ j} => T)).card = T.card ^ (r - 2) := by
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card {w : Fin r // w ≠ i ∧ w ≠ j} = r - 2 := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter fun w : Fin r => w ≠ i ∧ w ≠ j) = (Finset.univ.erase i).erase j := by
        ext w; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc]
  exact_mod_cast hcard

private noncomputable def octFactorG {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (s u : Fin n × Fin n × Fin n) : ℝ :=
  let α := triadDens H χ a b c X Y Z
  let f : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z
  f s.1 s.2.1 s.2.2 *
  (f u.1 s.2.1 s.2.2 * f u.1 u.2.1 s.2.2) *
  (f s.1 u.2.1 s.2.2 * f s.1 u.2.1 u.2.2) *
  (f s.1 s.2.1 u.2.2 * f u.1 s.2.1 u.2.2)

private lemma octFactorG_sq_le {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (s u : Fin n × Fin n × Fin n) :
    triadInd χ a b c u.1 u.2.1 u.2.2 * (octFactorG H χ a b c X Y Z s u) ^ 2 ≤
      octEdgeProd χ a b c s u := by
  let α := triadDens H χ a b c X Y Z
  let f : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z
  have hf_abs : ∀ x y z, |f x y z| ≤ triadInd χ a b c x y z := by
    intro x y z
    have h1 := hInd_nonneg H x y z; have h2 := hInd_le_one H x y z
    have h3 := triadDens_nonneg H χ a b c X Y Z; have h4 := triadDens_le_one H χ a b c X Y Z
    have habs : |hInd H x y z - α| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [show f x y z = (hInd H x y z - α) * triadInd χ a b c x y z from rfl, abs_mul,
      abs_of_nonneg (triadInd_nonneg χ a b c x y z)]
    exact mul_le_of_le_one_left (triadInd_nonneg χ a b c x y z) habs
  have hpi_sq : ∀ (c0 : Fin t) (x y : Fin n), pairInd χ c0 x y * pairInd χ c0 x y = pairInd χ c0 x y := by
    intro c0 x y; unfold pairInd; split_ifs <;> norm_num
  have hti_sq : ∀ x y z, triadInd χ a b c x y z * triadInd χ a b c x y z = triadInd χ a b c x y z := by
    intro x y z; unfold triadInd
    calc _ = (pairInd χ a x y * pairInd χ a x y) * (pairInd χ b y z * pairInd χ b y z) *
             (pairInd χ c x z * pairInd χ c x z) := by ring
      _ = _ := by rw [hpi_sq, hpi_sq, hpi_sq]
  have hf_sq : ∀ x y z, (f x y z) ^ 2 ≤ triadInd χ a b c x y z := by
    intro x y z
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf_abs x y z) 2
    rw [sq_abs, sq (triadInd χ a b c x y z), hti_sq] at h1; exact h1
  have hprod_ti :
      triadInd χ a b c u.1 u.2.1 u.2.2 *
      (triadInd χ a b c s.1 s.2.1 s.2.2 *
       (triadInd χ a b c u.1 s.2.1 s.2.2 * triadInd χ a b c u.1 u.2.1 s.2.2) *
       (triadInd χ a b c s.1 u.2.1 s.2.2 * triadInd χ a b c s.1 u.2.1 u.2.2) *
       (triadInd χ a b c s.1 s.2.1 u.2.2 * triadInd χ a b c u.1 s.2.1 u.2.2)) =
      octEdgeProd χ a b c s u := by
    unfold triadInd octEdgeProd
    have h4 : ∀ (c0 : Fin t) (x y : Fin n), pairInd χ c0 x y * pairInd χ c0 x y = pairInd χ c0 x y := hpi_sq
    calc _ = (pairInd χ a s.1 s.2.1 * pairInd χ a s.1 s.2.1) *
             (pairInd χ a s.1 u.2.1 * pairInd χ a s.1 u.2.1) *
             (pairInd χ a u.1 s.2.1 * pairInd χ a u.1 s.2.1) *
             (pairInd χ a u.1 u.2.1 * pairInd χ a u.1 u.2.1) *
             (pairInd χ b s.2.1 s.2.2 * pairInd χ b s.2.1 s.2.2) *
             (pairInd χ b s.2.1 u.2.2 * pairInd χ b s.2.1 u.2.2) *
             (pairInd χ b u.2.1 s.2.2 * pairInd χ b u.2.1 s.2.2) *
             (pairInd χ b u.2.1 u.2.2 * pairInd χ b u.2.1 u.2.2) *
             (pairInd χ c s.1 s.2.2 * pairInd χ c s.1 s.2.2) *
             (pairInd χ c s.1 u.2.2 * pairInd χ c s.1 u.2.2) *
             (pairInd χ c u.1 s.2.2 * pairInd χ c u.1 s.2.2) *
             (pairInd χ c u.1 u.2.2 * pairInd χ c u.1 u.2.2) := by ring
      _ = _ := by simp only [h4]
  rw [← hprod_ti]
  have hle_mul : ∀ {x1 x2 y1 y2 : ℝ}, 0 ≤ x1 → x1 ≤ y1 → 0 ≤ x2 → x2 ≤ y2 → x1 * x2 ≤ y1 * y2 :=
    fun h1 h2 h3 h4 => mul_le_mul h2 h4 h3 (h1.trans h2)
  have h0 : 0 ≤ triadInd χ a b c u.1 u.2.1 u.2.2 := triadInd_nonneg χ a b c _ _ _
  apply mul_le_mul_of_nonneg_left _ h0
  change (f s.1 s.2.1 s.2.2 *
    (f u.1 s.2.1 s.2.2 * f u.1 u.2.1 s.2.2) *
    (f s.1 u.2.1 s.2.2 * f s.1 u.2.1 u.2.2) *
    (f s.1 s.2.1 u.2.2 * f u.1 s.2.1 u.2.2)) ^ 2 ≤ _
  simp only [mul_pow]
  have hm2 : ∀ {a1 a2 b1 b2 : ℝ}, 0 ≤ a1 → a1 ≤ b1 → 0 ≤ a2 → a2 ≤ b2 →
      0 ≤ a1 * a2 ∧ a1 * a2 ≤ b1 * b2 :=
    fun h1 h2 h3 h4 => ⟨mul_nonneg h1 h3, hle_mul h1 h2 h3 h4⟩
  have hp1 := hm2 (sq_nonneg _) (hf_sq u.1 s.2.1 s.2.2) (sq_nonneg _) (hf_sq u.1 u.2.1 s.2.2)
  have hp2 := hm2 (sq_nonneg _) (hf_sq s.1 u.2.1 s.2.2) (sq_nonneg _) (hf_sq s.1 u.2.1 u.2.2)
  have hp3 := hm2 (sq_nonneg _) (hf_sq s.1 s.2.1 u.2.2) (sq_nonneg _) (hf_sq u.1 s.2.1 u.2.2)
  have hq1 := hm2 (sq_nonneg _) (hf_sq s.1 s.2.1 s.2.2) hp1.1 hp1.2
  have hq2 := hm2 hq1.1 hq1.2 hp2.1 hp2.2
  exact hle_mul hq2.1 hq2.2 hp3.1 hp3.2

private lemma octFactorG_prod_le {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (s s' u : Fin n × Fin n × Fin n) :
    triadInd χ a b c u.1 u.2.1 u.2.2 *
      (octFactorG H χ a b c X Y Z s u * octFactorG H χ a b c X Y Z s' u) ≤
      octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u := by
  have h1 := octFactorG_sq_le H χ a b c X Y Z s u
  have h2 := octFactorG_sq_le H χ a b c X Y Z s' u
  have hti_nn : 0 ≤ triadInd χ a b c u.1 u.2.1 u.2.2 := triadInd_nonneg χ a b c _ _ _
  have hnn : 0 ≤ octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u :=
    mul_nonneg ((mul_nonneg hti_nn (sq_nonneg _)).trans h1) ((mul_nonneg hti_nn (sq_nonneg _)).trans h2)
  have hsq : (triadInd χ a b c u.1 u.2.1 u.2.2 *
      (octFactorG H χ a b c X Y Z s u * octFactorG H χ a b c X Y Z s' u)) ^ 2 ≤
      (octEdgeProd χ a b c s u * octEdgeProd χ a b c s' u) ^ 2 := by
    have hlhs : (triadInd χ a b c u.1 u.2.1 u.2.2 *
        (octFactorG H χ a b c X Y Z s u * octFactorG H χ a b c X Y Z s' u)) ^ 2 =
        (triadInd χ a b c u.1 u.2.1 u.2.2 * (octFactorG H χ a b c X Y Z s u) ^ 2) *
        (triadInd χ a b c u.1 u.2.1 u.2.2 * (octFactorG H χ a b c X Y Z s' u) ^ 2) := by ring
    have hoe_sq : ∀ v, (octEdgeProd χ a b c v u) ^ 2 = octEdgeProd χ a b c v u := by
      intro v; unfold octEdgeProd
      have hpi : ∀ (c0 : Fin t) (x y : Fin n), pairInd χ c0 x y ^ 2 = pairInd χ c0 x y := by
        intro c0 x y; unfold pairInd; split_ifs <;> norm_num
      simp only [mul_pow, hpi]
    rw [hlhs, mul_pow, hoe_sq s, hoe_sq s']
    exact mul_le_mul h1 h2 (mul_nonneg hti_nn (sq_nonneg _)) ((mul_nonneg hti_nn (sq_nonneg _)).trans h1)
  exact le_of_sq_le_sq hsq hnn

private lemma oct_exists_sample_witness {n t r : ℕ}
    (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h12 : IsC4Regular χ a X Y η) (h23 : IsC4Regular χ b Y Z η) (h13 : IsC4Regular χ c X Z η)
    (hirreg : ¬ IsOctRegular H χ a b c X Y Z δ)
    (hDpos : 0 < pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z)
    (hη_small : η ≤ (pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z) ^ 7 / 100)
    (hr_pos : 0 < r)
    (hr_lo : 1 ≤ (r : ℝ) * (pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z) ^ 3)
    (hr_hi : (r : ℝ) * (pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z) ^ 3 ≤ 2) :
    let D := pairDens χ a X Y * pairDens χ b Y Z * pairDens χ c X Z
    let α := triadDens H χ a b c X Y Z
    let f : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z
    ∃ samp : Fin r → Fin n × Fin n × Fin n,
      (∀ i, samp i ∈ X ×ˢ (Y ×ˢ Z)) ∧
      (δ ^ 8 / 2) * D * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)) ≤
        (∑ u ∈ X ×ˢ (Y ×ˢ Z), f u.1 u.2.1 u.2.2 * ∑ i : Fin r, octFactorG H χ a b c X Y Z (samp i) u) -
        (δ ^ 8 / 8) * ∑ u ∈ X ×ˢ (Y ×ˢ Z), triadInd χ a b c u.1 u.2.1 u.2.2 *
          (∑ i : Fin r, octFactorG H χ a b c X Y Z (samp i) u) ^ 2 := by
  intro D α f
  let T := X ×ˢ (Y ×ˢ Z)
  let P := Fintype.piFinset (fun _ : Fin r => T)
  have hTne : T.Nonempty := hX.product (hY.product hZ)
  have hPne : P.Nonempty := Fintype.piFinset_nonempty.mpr fun _ => hTne
  have hmT_eq : (T.card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ) := by
    simp [T, mul_assoc]
  have hmT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hPcard : (P.card : ℝ) = (T.card : ℝ) ^ r := by
    simp [P, Fintype.card_piFinset]
  let g := octFactorG H χ a b c X Y Z
  have hoct_eq : ∑ s ∈ T, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g s u = octSum X Y Z f := by
    unfold octSum
    have hL : ∑ s ∈ T, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g s u =
        ∑ x0 ∈ X, ∑ y0 ∈ Y, ∑ z0 ∈ Z, ∑ x1 ∈ X, ∑ y1 ∈ Y, ∑ z1 ∈ Z,
          f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
          f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1 := by
      simp only [T, Finset.sum_product]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun x1 _ =>
          Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun z1 _ => ?_
      dsimp only [g, octFactorG, f, α]; ring
    rw [hL]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    have h1 : ∀ y0 ∈ Y, ∑ z0 ∈ Z, ∑ x1 ∈ X, ∑ y1 ∈ Y, ∑ z1 ∈ Z,
        f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
        f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1 =
        ∑ x1 ∈ X, ∑ y1 ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
        f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
        f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1 := by
      intro y0 _; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x1 _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hoct_gt : δ ^ 8 * D ^ 4 * (T.card : ℝ) ^ 2 < octSum X Y Z f := by
    have h := lt_of_not_ge hirreg
    rw [hmT_eq]
    have heq : δ ^ 8 * D ^ 4 * ((X.card : ℝ) * (Y.card : ℝ) * (Z.card : ℝ)) ^ 2 =
        δ ^ 8 * D ^ 4 * (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2 := by ring
    rw [heq]; exact h
  -- Linear expectation
  have hlin : (T.card : ℝ) ^ r * ((r : ℝ) * δ ^ 8 * D ^ 4 * (T.card : ℝ)) <
      ∑ samp ∈ P, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * ∑ i : Fin r, g (samp i) u := by
    have hrew : (∑ samp ∈ P, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * ∑ i : Fin r, g (samp i) u) =
        ∑ i : Fin r, ∑ samp ∈ P, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g (samp i) u := by
      have h1 : ∀ samp : Fin r → Fin n × Fin n × Fin n,
          (∑ u ∈ T, f u.1 u.2.1 u.2.2 * ∑ i : Fin r, g (samp i) u) =
          ∑ i : Fin r, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g (samp i) u := by
        intro samp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hrew]
    have hcoord : ∀ i : Fin r,
        (∑ samp ∈ P, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g (samp i) u) =
        (T.card : ℝ) ^ (r - 1) * octSum X Y Z f := by
      intro i
      rw [sum_piFinset_const_coord T i (fun s => ∑ u ∈ T, f u.1 u.2.1 u.2.2 * g s u), hoct_eq]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (T.card : ℝ) ^ (r - 1) * (T.card : ℝ) = (T.card : ℝ) ^ r := by
      rw [← pow_succ, Nat.sub_add_cancel hr_pos]
    have hmul : (r : ℝ) * ((T.card : ℝ) ^ (r - 1) * (δ ^ 8 * D ^ 4 * (T.card : ℝ) ^ 2)) <
        (r : ℝ) * ((T.card : ℝ) ^ (r - 1) * octSum X Y Z f) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hoct_gt (by positivity)) (Nat.cast_pos.mpr hr_pos)
    have hlhs_eq : (r : ℝ) * ((T.card : ℝ) ^ (r - 1) * (δ ^ 8 * D ^ 4 * (T.card : ℝ) ^ 2)) =
        (T.card : ℝ) ^ r * ((r : ℝ) * δ ^ 8 * D ^ 4 * (T.card : ℝ)) := by
      calc _ = ((T.card : ℝ) ^ (r - 1) * (T.card : ℝ)) * ((r : ℝ) * δ ^ 8 * D ^ 4 * (T.card : ℝ)) := by ring
        _ = _ := by rw [hpow]
    linarith
  -- Quadratic expectation
  have hquad : (∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2) ≤
      (T.card : ℝ) ^ r * (4 * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by
    have hexp : (∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2) =
        (∑ i : Fin r, ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2) +
        (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
          ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0) := by
      have hpt : ∀ samp : Fin r → Fin n × Fin n × Fin n,
          (∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2) =
          (∑ i : Fin r, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2) +
          (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
            ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0) := by
        intro samp
        have h1 : ∀ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2 =
            (∑ i : Fin r, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2) +
            (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
              triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0) := by
          intro u _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          have hsplit : ∀ i : Fin r, (∑ j : Fin r, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u)) =
              triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2 +
              ∑ j : Fin r, if i ≠ j then triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0 := by
            intro i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
            congr 1
            rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, Ne.symm]
          simp_rw [Finset.mul_sum, hsplit, Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hexp]
    have hdiag_i : ∀ i : Fin r,
        (∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2) ≤
        (T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ)) := by
      intro i
      rw [sum_piFinset_const_coord T i (fun s => ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g s u) ^ 2)]
      have h1 : (∑ s ∈ T, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g s u) ^ 2) ≤
          (D ^ 4 + 12 * η) * (T.card : ℝ) ^ 2 := by
        have hle := Finset.sum_le_sum (s := T) fun s _ =>
          Finset.sum_le_sum (s := T) fun u _ => octFactorG_sq_le H χ a b c X Y Z s u
        have hcnt := c4_count_octahedron χ a b c X Y Z η hη h12 h23 h13
        have hT2 : (T.card : ℝ) ^ 2 = (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 * (Z.card : ℝ) ^ 2 := by
          rw [hmT_eq]; ring
        rw [hT2]; exact hle.trans hcnt
      have hpow : (T.card : ℝ) ^ (r - 1) * (T.card : ℝ) = (T.card : ℝ) ^ r := by
        rw [← pow_succ, Nat.sub_add_cancel hr_pos]
      calc (T.card : ℝ) ^ (r - 1) * _ ≤ (T.card : ℝ) ^ (r - 1) * ((D ^ 4 + 12 * η) * (T.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((T.card : ℝ) ^ (r - 1) * (T.card : ℝ)) * ((D ^ 4 + 12 * η) * (T.card : ℝ)) := by ring
        _ = (T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ)) := by rw [hpow]
    have hoff_ij : ∀ i j : Fin r, i ≠ j →
        (∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u)) ≤
        (T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ)) := by
      intro i j hij
      have hr2 : 2 ≤ r := by
        have hi := i.isLt; have hj := j.isLt; have : i.val ≠ j.val := Fin.val_ne_of_ne hij; omega
      rw [sum_piFinset_const_two_coords T hij (fun s s' =>
        ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g s u * g s' u))]
      have h1 : (∑ s ∈ T, ∑ s' ∈ T, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g s u * g s' u)) ≤
          (D ^ 7 + 21 * η) * (T.card : ℝ) ^ 3 := by
        have hle := Finset.sum_le_sum (s := T) fun s _ =>
          Finset.sum_le_sum (s := T) fun s' _ =>
            Finset.sum_le_sum (s := T) fun u _ => octFactorG_prod_le H χ a b c X Y Z s s' u
        have hcnt := c4_count_double_oct χ a b c X Y Z η hη h12 h23 h13
        have hT3 : (T.card : ℝ) ^ 3 = (X.card : ℝ) ^ 3 * (Y.card : ℝ) ^ 3 * (Z.card : ℝ) ^ 3 := by
          rw [hmT_eq]; ring
        rw [hT3]; exact hle.trans hcnt
      have hpow : (T.card : ℝ) ^ (r - 2) * (T.card : ℝ) ^ 2 = (T.card : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr2]
      calc (T.card : ℝ) ^ (r - 2) * _ ≤ (T.card : ℝ) ^ (r - 2) * ((D ^ 7 + 21 * η) * (T.card : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((T.card : ℝ) ^ (r - 2) * (T.card : ℝ) ^ 2) * ((D ^ 7 + 21 * η) * (T.card : ℝ)) := by ring
        _ = (T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ)) := by rw [hpow]
    have hsum_d : (∑ i : Fin r, ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u) ^ 2) ≤
        (r : ℝ) * ((T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ))) := by
      calc _ ≤ ∑ _i : Fin r, ((T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ))) :=
            Finset.sum_le_sum fun i _ => hdiag_i i
        _ = _ := by simp
    have hsum_o : (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then
          ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0) ≤
        (r : ℝ) ^ 2 * ((T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ))) := by
      have hpt : ∀ i j : Fin r,
          (if i ≠ j then ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (g (samp i) u * g (samp j) u) else 0) ≤
          (T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ)) := by
        intro i j; by_cases hij : i ≠ j
        · rw [if_pos hij]; exact hoff_ij i j hij
        · rw [if_neg hij]; positivity
      calc _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, ((T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = _ := by simp [sq, mul_assoc]
    have halg : (r : ℝ) * (D ^ 4 + 12 * η) + (r : ℝ) ^ 2 * (D ^ 7 + 21 * η) ≤ 4 * (r : ℝ) * D ^ 4 := by
      have hrD3 : (r : ℝ) ^ 2 * D ^ 7 = ((r : ℝ) * D ^ 3) * ((r : ℝ) * D ^ 4) := by ring
      have h1 : (r : ℝ) ^ 2 * D ^ 7 ≤ 2 * ((r : ℝ) * D ^ 4) := by
        rw [hrD3]; exact mul_le_mul_of_nonneg_right hr_hi (by positivity)
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos
      have h2 : 12 * (r : ℝ) * η + 21 * (r : ℝ) ^ 2 * η ≤ (r : ℝ) * D ^ 4 := by
        have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        have h12 : 12 * (r : ℝ) * η ≤ 12 * (r : ℝ) ^ 2 * η := by
          have := mul_le_mul_of_nonneg_right hr_sq hη; linarith
        have h33 : 12 * (r : ℝ) * η + 21 * (r : ℝ) ^ 2 * η ≤ 33 * (r : ℝ) ^ 2 * η := by linarith
        have h3 : 33 * (r : ℝ) ^ 2 * η ≤ 33 * (r : ℝ) ^ 2 * (D ^ 7 / 100) :=
          mul_le_mul_of_nonneg_left hη_small (by positivity)
        have h4 : 33 * (r : ℝ) ^ 2 * (D ^ 7 / 100) = (33 / 100 : ℝ) * ((r : ℝ) ^ 2 * D ^ 7) := by ring
        have h5 : 0 ≤ (r : ℝ) * D ^ 4 := by positivity
        linarith
      linarith
    have hcomb : (r : ℝ) * ((T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ))) +
        (r : ℝ) ^ 2 * ((T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ))) ≤
        (T.card : ℝ) ^ r * (4 * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by
      have hfactor : (r : ℝ) * ((T.card : ℝ) ^ r * ((D ^ 4 + 12 * η) * (T.card : ℝ))) +
          (r : ℝ) ^ 2 * ((T.card : ℝ) ^ r * ((D ^ 7 + 21 * η) * (T.card : ℝ))) =
          ((T.card : ℝ) ^ r * (T.card : ℝ)) * ((r : ℝ) * (D ^ 4 + 12 * η) + (r : ℝ) ^ 2 * (D ^ 7 + 21 * η)) := by ring
      have hrhs_f : (T.card : ℝ) ^ r * (4 * (r : ℝ) * D ^ 4 * (T.card : ℝ)) =
          ((T.card : ℝ) ^ r * (T.card : ℝ)) * (4 * (r : ℝ) * D ^ 4) := by ring
      rw [hfactor, hrhs_f]
      exact mul_le_mul_of_nonneg_left halg (by positivity)
    linarith
  -- Average over P
  let Ψ : (Fin r → Fin n × Fin n × Fin n) → ℝ := fun samp =>
    (∑ u ∈ T, f u.1 u.2.1 u.2.2 * ∑ i : Fin r, g (samp i) u) -
    (δ ^ 8 / 8) * ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2
  have hsum_Ψ : (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * D * (T.card : ℝ)) < ∑ samp ∈ P, Ψ samp := by
    have hsub : ∑ samp ∈ P, Ψ samp =
        (∑ samp ∈ P, ∑ u ∈ T, f u.1 u.2.1 u.2.2 * ∑ i : Fin r, g (samp i) u) -
        (δ ^ 8 / 8) * ∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2 := by
      simp only [Ψ, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub]
    have hq_mul : (δ ^ 8 / 8) * (∑ samp ∈ P, ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (∑ i : Fin r, g (samp i) u) ^ 2) ≤
        (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by
      calc _ ≤ (δ ^ 8 / 8) * ((T.card : ℝ) ^ r * (4 * (r : ℝ) * D ^ 4 * (T.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by ring
    have hrD : (δ ^ 8 / 2) * D ≤ (δ ^ 8 / 2) * (r : ℝ) * D ^ 4 := by
      have : (δ ^ 8 / 2) * (r : ℝ) * D ^ 4 = ((δ ^ 8 / 2) * D) * ((r : ℝ) * D ^ 3) := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) hr_lo
    have h1 : (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * D * (T.card : ℝ)) ≤
        (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by
      have : (δ ^ 8 / 2) * D * (T.card : ℝ) ≤ (δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right hrD hmT_pos.le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : (T.card : ℝ) ^ r * ((r : ℝ) * δ ^ 8 * D ^ 4 * (T.card : ℝ)) -
        (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ)) =
        (T.card : ℝ) ^ r * ((δ ^ 8 / 2) * (r : ℝ) * D ^ 4 * (T.card : ℝ)) := by ring
    linarith
  by_contra hnone
  push Not at hnone
  have hlt_all : ∑ samp ∈ P, Ψ samp < (P.card : ℝ) * ((δ ^ 8 / 2) * D * (T.card : ℝ)) := by
    calc ∑ samp ∈ P, Ψ samp
        < ∑ _samp ∈ P, ((δ ^ 8 / 2) * D * (T.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hPne fun samp hsamp => by
            have := hnone samp (Fintype.mem_piFinset.mp hsamp)
            rw [← hmT_eq] at this; exact this
      _ = (P.card : ℝ) * ((δ ^ 8 / 2) * D * (T.card : ℝ)) := by simp
  rw [hPcard] at hlt_all
  linarith

private lemma triad_refine_jensen {n t t' : ℕ}
    (H : Edges n) (χ : Fin n → Fin n → Fin t) (χ' : Fin n → Fin n → Fin t')
    (proj : Fin t' → Fin t) (hproj : ∀ x y, proj (χ' x y) = χ x y)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) :
    triadCount χ a b c X Y Z * (triadDens H χ a b c X Y Z) ^ 2 ≤
      ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => proj u = a),
        ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => proj v = b),
          ∑ c' ∈ Finset.univ.filter (fun w : Fin t' => proj w = c),
            triadCount χ' a' b' c' X Y Z * (triadDens H χ' a' b' c' X Y Z) ^ 2 := by
  let Ia := Finset.univ.filter (fun u : Fin t' => proj u = a)
  let Ib := Finset.univ.filter (fun v : Fin t' => proj v = b)
  let Ic := Finset.univ.filter (fun w : Fin t' => proj w = c)
  have hfib_pi : ∀ (c0 : Fin t) (x y : Fin n),
      ∑ u ∈ Finset.univ.filter (fun u : Fin t' => proj u = c0), pairInd χ' u x y = pairInd χ c0 x y := by
    intro c0 x y
    unfold pairInd
    by_cases h : χ x y = c0
    · rw [if_pos h]
      have hmem : χ' x y ∈ Finset.univ.filter (fun u : Fin t' => proj u = c0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj x y).trans h⟩
      rw [Finset.sum_ite_eq, if_pos hmem]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun u hu => if_neg fun heq => h ?_
      rw [← hproj x y, heq]; exact (Finset.mem_filter.mp hu).2
  have hfib_ti : ∀ x y z : Fin n,
      ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), triadInd χ' p.1 p.2.1 p.2.2 x y z = triadInd χ a b c x y z := by
    intro x y z
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    unfold triadInd
    have h1 : ∀ u v, (∑ w ∈ Ic, pairInd χ' u x y * pairInd χ' v y z * pairInd χ' w x z) =
        pairInd χ' u x y * pairInd χ' v y z * pairInd χ c x z := fun u v => by
      rw [← Finset.mul_sum, hfib_pi]
    simp_rw [h1]
    have h2 : ∀ u, (∑ v ∈ Ib, pairInd χ' u x y * pairInd χ' v y z * pairInd χ c x z) =
        pairInd χ' u x y * pairInd χ b y z * pairInd χ c x z := fun u => by
      calc _ = ∑ v ∈ Ib, (pairInd χ' u x y * pairInd χ c x z) * pairInd χ' v y z :=
            Finset.sum_congr rfl fun v _ => by ring
        _ = (pairInd χ' u x y * pairInd χ c x z) * ∑ v ∈ Ib, pairInd χ' v y z := (Finset.mul_sum _ _ _).symm
        _ = pairInd χ' u x y * pairInd χ b y z * pairInd χ c x z := by rw [hfib_pi]; ring
    simp_rw [h2]
    calc _ = (∑ u ∈ Ia, pairInd χ' u x y) * (pairInd χ b y z * pairInd χ c x z) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = _ := by rw [hfib_pi]; ring
  have hm_eq : triadCount χ a b c X Y Z = ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), triadCount χ' p.1 p.2.1 p.2.2 X Y Z := by
    unfold triadCount
    simp_rw [← hfib_ti]
    have h1 : ∀ x ∈ X, ∀ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), triadInd χ' p.1 p.2.1 p.2.2 x y z =
        ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), ∑ z ∈ Z, triadInd χ' p.1 p.2.1 p.2.2 x y z := fun _ _ _ _ => Finset.sum_comm
    have h2 : ∀ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), triadInd χ' p.1 p.2.1 p.2.2 x y z =
        ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), ∑ y ∈ Y, ∑ z ∈ Z, triadInd χ' p.1 p.2.1 p.2.2 x y z := fun x hx => by
      rw [Finset.sum_congr rfl (h1 x hx)]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl h2]; exact Finset.sum_comm
  have he_eq : triadEdges H χ a b c X Y Z = ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z := by
    unfold triadEdges
    have hpt : ∀ x y z, hInd H x y z * triadInd χ a b c x y z =
        ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), hInd H x y z * triadInd χ' p.1 p.2.1 p.2.2 x y z :=
      fun x y z => by rw [← hfib_ti, Finset.mul_sum]
    simp_rw [hpt]
    have h1 : ∀ x ∈ X, ∀ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), hInd H x y z * triadInd χ' p.1 p.2.1 p.2.2 x y z =
        ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), ∑ z ∈ Z, hInd H x y z * triadInd χ' p.1 p.2.1 p.2.2 x y z :=
      fun _ _ _ _ => Finset.sum_comm
    have h2 : ∀ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), hInd H x y z * triadInd χ' p.1 p.2.1 p.2.2 x y z =
        ∑ p ∈ Ia ×ˢ (Ib ×ˢ Ic), ∑ y ∈ Y, ∑ z ∈ Z, hInd H x y z * triadInd χ' p.1 p.2.1 p.2.2 x y z := fun x hx => by
      rw [Finset.sum_congr rfl (h1 x hx)]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl h2]; exact Finset.sum_comm
  rw [triadCount_mul_triadDens_sq, hm_eq, he_eq]
  have hjens := sq_div_sum_le_sum_sq_div (Ia ×ˢ (Ib ×ˢ Ic))
    (fun p => triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z)
    (fun p => triadCount χ' p.1 p.2.1 p.2.2 X Y Z)
    (fun p _ => triadCount_nonneg _ _ _ _ _ _ _)
    (fun p _ h0 => le_antisymm (h0 ▸ triadEdges_le_triadCount _ _ _ _ _ _ _ _)
      (triadEdges_nonneg _ _ _ _ _ _ _ _))
  refine hjens.trans (le_of_eq ?_)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ =>
    (triadCount_mul_triadDens_sq H χ' a' b' c' X Y Z).symm

private lemma triad_complete_square {n t t' : ℕ}
    (H : Edges n) (χ : Fin n → Fin n → Fin t) (χ' : Fin n → Fin n → Fin t')
    (proj : Fin t' → Fin t) (hproj : ∀ x y, proj (χ' x y) = χ x y)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (δ : ℝ)
    (G : Fin n × Fin n × Fin n → ℝ)
    (hG_const : ∀ u1 u2 : Fin n × Fin n × Fin n, u1 ∈ X ×ˢ (Y ×ˢ Z) → u2 ∈ X ×ˢ (Y ×ˢ Z) →
      χ u1.1 u1.2.1 = a → χ u1.2.1 u1.2.2 = b → χ u1.1 u1.2.2 = c →
      χ' u1.1 u1.2.1 = χ' u2.1 u2.2.1 → χ' u1.2.1 u1.2.2 = χ' u2.2.1 u2.2.2 →
      χ' u1.1 u1.2.2 = χ' u2.1 u2.2.2 → G u1 = G u2) :
    let α := triadDens H χ a b c X Y Z
    let f : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z
    triadCount χ a b c X Y Z * α ^ 2 +
      (δ ^ 8 / 2) * ((∑ u ∈ X ×ˢ (Y ×ˢ Z), f u.1 u.2.1 u.2.2 * G u) -
        (δ ^ 8 / 8) * ∑ u ∈ X ×ˢ (Y ×ˢ Z), triadInd χ a b c u.1 u.2.1 u.2.2 * (G u) ^ 2) ≤
    ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => proj u = a),
      ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => proj v = b),
        ∑ c' ∈ Finset.univ.filter (fun w : Fin t' => proj w = c),
          triadCount χ' a' b' c' X Y Z * (triadDens H χ' a' b' c' X Y Z) ^ 2 := by
  intro α f
  let T := X ×ˢ (Y ×ˢ Z)
  let Ia := Finset.univ.filter (fun u : Fin t' => proj u = a)
  let Ib := Finset.univ.filter (fun v : Fin t' => proj v = b)
  let Ic := Finset.univ.filter (fun w : Fin t' => proj w = c)
  let P := Ia ×ˢ (Ib ×ˢ Ic)
  let c0 : ℝ := δ ^ 8 / 4
  -- Partition of triadInd χ into sum over P of triadInd χ'
  have hfib_pi : ∀ (c1 : Fin t) (x y : Fin n),
      ∑ u ∈ Finset.univ.filter (fun u : Fin t' => proj u = c1), pairInd χ' u x y = pairInd χ c1 x y := by
    intro c1 x y; unfold pairInd
    by_cases h : χ x y = c1
    · have hmem : χ' x y ∈ Finset.univ.filter (fun u : Fin t' => proj u = c1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj x y).trans h⟩
      rw [if_pos h, Finset.sum_ite_eq, if_pos hmem]
    · rw [if_neg h]; exact Finset.sum_eq_zero fun u hu => if_neg fun heq =>
        h (by rw [← hproj x y, heq]; exact (Finset.mem_filter.mp hu).2)
  have hfib_ti : ∀ x y z : Fin n, ∑ p ∈ P, triadInd χ' p.1 p.2.1 p.2.2 x y z = triadInd χ a b c x y z := by
    intro x y z; simp only [P, Finset.sum_product]; unfold triadInd
    have h1 : ∀ u v, (∑ w ∈ Ic, pairInd χ' u x y * pairInd χ' v y z * pairInd χ' w x z) =
        pairInd χ' u x y * pairInd χ' v y z * pairInd χ c x z := fun u v => by rw [← Finset.mul_sum, hfib_pi]
    simp_rw [h1]
    have h2 : ∀ u, (∑ v ∈ Ib, pairInd χ' u x y * pairInd χ' v y z * pairInd χ c x z) =
        pairInd χ' u x y * pairInd χ b y z * pairInd χ c x z := fun u => by
      calc _ = ∑ v ∈ Ib, (pairInd χ' u x y * pairInd χ c x z) * pairInd χ' v y z :=
            Finset.sum_congr rfl fun v _ => by ring
        _ = (pairInd χ' u x y * pairInd χ c x z) * ∑ v ∈ Ib, pairInd χ' v y z := (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hfib_pi]; ring
    simp_rw [h2]
    calc _ = (∑ u ∈ Ia, pairInd χ' u x y) * (pairInd χ b y z * pairInd χ c x z) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = _ := by rw [hfib_pi]; ring
  -- Nonnegative completing-the-square sum over p ∈ P and u ∈ T
  have hsq_nn : 0 ≤ ∑ p ∈ P, ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
      (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0 * G u) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (triadInd_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
  -- Compute the 3 terms of the expansion!
  have hsum_T_ti : ∀ p : Fin t' × Fin t' × Fin t',
      ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 = triadCount χ' p.1 p.2.1 p.2.2 X Y Z := by
    intro p; simp only [T, Finset.sum_product]; rfl
  have hsum_T_he : ∀ p : Fin t' × Fin t' × Fin t',
      ∑ u ∈ T, hInd H u.1 u.2.1 u.2.2 * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 =
      triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z := by
    intro p; simp only [T, Finset.sum_product]; rfl
  have hcell_val : ∀ p : Fin t' × Fin t' × Fin t',
      triadCount χ' p.1 p.2.1 p.2.2 X Y Z * triadDens H χ' p.1 p.2.1 p.2.2 X Y Z =
      triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z := by
    intro p; unfold triadDens
    by_cases h0 : triadCount χ' p.1 p.2.1 p.2.2 X Y Z = 0
    · rw [h0, zero_mul]
      exact (le_antisymm (h0 ▸ triadEdges_le_triadCount _ _ _ _ _ _ _ _) (triadEdges_nonneg _ _ _ _ _ _ _ _)).symm
    · exact mul_div_cancel₀ _ h0
  have hcross : ∀ p ∈ P,
      ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
        (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) * G u =
      ∑ u ∈ T, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u := by
    intro p hp
    simp only [P, Ia, Ib, Ic, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hex : ∃ u0 ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u0.1 u0.2.1 u0.2.2 ≠ 0
    · obtain ⟨u0, hu0, hne0⟩ := hex
      have hGeq : ∀ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 ≠ 0 → G u = G u0 := by
        intro u hu hne
        have hcol : ∀ v : Fin n × Fin n × Fin n, triadInd χ' p.1 p.2.1 p.2.2 v.1 v.2.1 v.2.2 ≠ 0 →
            χ' v.1 v.2.1 = p.1 ∧ χ' v.2.1 v.2.2 = p.2.1 ∧ χ' v.1 v.2.2 = p.2.2 := by
          intro v hv; unfold triadInd pairInd at hv
          refine ⟨?_, ?_, ?_⟩
          · by_contra h1; exact hv (by simp [h1])
          · by_contra h2; exact hv (by simp [h2])
          · by_contra h3; exact hv (by simp [h3])
        have hc1 := hcol u hne; have hc0 := hcol u0 hne0
        have ha : χ u.1 u.2.1 = a := by rw [← hproj, hc1.1, hp.1]
        have hb : χ u.2.1 u.2.2 = b := by rw [← hproj, hc1.2.1, hp.2.1]
        have hc : χ u.1 u.2.2 = c := by rw [← hproj, hc1.2.2, hp.2.2]
        exact hG_const u u0 hu hu0 ha hb hc (hc1.1.trans hc0.1.symm) (hc1.2.1.trans hc0.2.1.symm) (hc1.2.2.trans hc0.2.2.symm)
      have hL : (∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
          (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) * G u) =
          G u0 * ((triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) * triadCount χ' p.1 p.2.1 p.2.2 X Y Z) := by
        have h1 : ∀ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
            (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) * G u =
            (G u0 * (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α)) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 := by
          intro u hu
          by_cases h0 : triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 = 0
          · simp [h0]
          · rw [hGeq u hu h0]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum_T_ti]; ring
      have hR : (∑ u ∈ T, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u) =
          G u0 * (triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z - α * triadCount χ' p.1 p.2.1 p.2.2 X Y Z) := by
        have h1 : ∀ u ∈ T, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u =
            G u0 * (hInd H u.1 u.2.1 u.2.2 * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 -
              α * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2) := by
          intro u hu
          by_cases h0 : triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 = 0
          · simp [h0]
          · rw [hGeq u hu h0]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_T_he, hsum_T_ti]
      rw [hL, hR, sub_mul, mul_comm (triadDens _ _ _ _ _ _ _ _), hcell_val]
    · push Not at hex
      rw [Finset.sum_eq_zero (fun u hu => by simp [hex u hu]),
          Finset.sum_eq_zero (fun u hu => by simp [hex u hu])]
  have hexpand : (∑ p ∈ P, ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
        (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0 * G u) ^ 2) =
      ((∑ p ∈ P, triadCount χ' p.1 p.2.1 p.2.2 X Y Z * (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2) -
        triadCount χ a b c X Y Z * α ^ 2) -
      2 * c0 * (∑ u ∈ T, f u.1 u.2.1 u.2.2 * G u) +
      c0 ^ 2 * (∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (G u) ^ 2) := by
    have hpt : ∀ p ∈ P, ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
        (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0 * G u) ^ 2 =
        (triadCount χ' p.1 p.2.1 p.2.2 X Y Z * (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2 -
          2 * α * triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z + α ^ 2 * triadCount χ' p.1 p.2.1 p.2.2 X Y Z) -
        2 * c0 * (∑ u ∈ T, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u) +
        c0 ^ 2 * (∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * (G u) ^ 2) := by
      intro p hp
      have halg : ∀ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 *
          (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α - c0 * G u) ^ 2 =
          ((triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) ^ 2 * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2) -
          (2 * c0) * (triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z - α) * G u) +
          c0 ^ 2 * (triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * (G u) ^ 2) := fun u _ => by ring
      rw [Finset.sum_congr rfl halg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_T_ti, hcross p hp]
      congr 1; congr 1
      have hcv := hcell_val p
      linear_combination -2 * α * hcv
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_m : ∑ p ∈ P, triadCount χ' p.1 p.2.1 p.2.2 X Y Z = triadCount χ a b c X Y Z := by
      simp_rw [← hsum_T_ti]; rw [Finset.sum_comm]; simp_rw [hfib_ti]
      simp only [T, Finset.sum_product]; rfl
    have hsum_e : ∑ p ∈ P, triadEdges H χ' p.1 p.2.1 p.2.2 X Y Z = triadEdges H χ a b c X Y Z := by
      simp_rw [← hsum_T_he]; rw [Finset.sum_comm]
      have h1 : ∀ u ∈ T, ∑ p ∈ P, hInd H u.1 u.2.1 u.2.2 * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 =
          hInd H u.1 u.2.1 u.2.2 * triadInd χ a b c u.1 u.2.1 u.2.2 :=
        fun u _ => by rw [← Finset.mul_sum, hfib_ti]
      rw [Finset.sum_congr rfl h1]; simp only [T, Finset.sum_product]; rfl
    have hsum_fG : (∑ p ∈ P, ∑ u ∈ T, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u) =
        ∑ u ∈ T, f u.1 u.2.1 u.2.2 * G u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ p ∈ P, (hInd H u.1 u.2.1 u.2.2 - α) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * G u =
          ((hInd H u.1 u.2.1 u.2.2 - α) * G u) * triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hfib_ti]; dsimp only [f]; ring
    have hsum_G2 : (∑ p ∈ P, ∑ u ∈ T, triadInd χ' p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2 * (G u) ^ 2) =
        ∑ u ∈ T, triadInd χ a b c u.1 u.2.1 u.2.2 * (G u) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hfib_ti]
    have hbase : triadCount χ a b c X Y Z * α = triadEdges H χ a b c X Y Z := by
      unfold α triadDens
      by_cases h0 : triadCount χ a b c X Y Z = 0
      · rw [h0, zero_mul]
        exact (le_antisymm (h0 ▸ triadEdges_le_triadCount _ _ _ _ _ _ _ _) (triadEdges_nonneg _ _ _ _ _ _ _ _)).symm
      · exact mul_div_cancel₀ _ h0
    rw [hsum_m, hsum_e, hsum_fG, hsum_G2]
    linear_combination 2 * α * hbase
  rw [hexpand] at hsq_nn
  have hrhs_eq : (∑ p ∈ P, triadCount χ' p.1 p.2.1 p.2.2 X Y Z * (triadDens H χ' p.1 p.2.1 p.2.2 X Y Z) ^ 2) =
      ∑ a' ∈ Ia, ∑ b' ∈ Ib, ∑ c' ∈ Ic, triadCount χ' a' b' c' X Y Z * (triadDens H χ' a' b' c' X Y Z) ^ 2 := by
    simp only [P, Finset.sum_product]
  rw [← hrhs_eq]
  have hc0_eq : 2 * c0 = δ ^ 8 / 2 ∧ c0 ^ 2 = (δ ^ 8 / 2) * (δ ^ 8 / 8) := by
    dsimp only [c0]; constructor <;> ring
  rw [hc0_eq.1, hc0_eq.2] at hsq_nn
  linarith

private noncomputable def badTriadWeight {n M t : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) (δ η : ℝ) : ℝ :=
  by classical
     exact ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
       if i ≠ j ∧ j ≠ k ∧ i ≠ k then
         ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
           if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
                 IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
           then triadCount χ a b c (V i) (V j) (V k) else 0
       else 0

private noncomputable def refBadTriadWeight {n M t : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) (δ γ3 η : ℝ) : ℝ :=
  by classical
     exact ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
       if i ≠ j ∧ j ≠ k ∧ i ≠ k then
         ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
           if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
              IsC4Regular χ c (V i) (V k) η ∧
              γ3 / (20 * (t : ℝ)) ≤ pairDens χ a (V i) (V j) ∧
              γ3 / (20 * (t : ℝ)) ≤ pairDens χ b (V j) (V k) ∧
              γ3 / (20 * (t : ℝ)) ≤ pairDens χ c (V i) (V k) ∧
              ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
           then triadCount χ a b c (V i) (V j) (V k) else 0
       else 0

private lemma badTriad_refinable_weight_lb {n M q t : ℕ}
    (ht : 0 < t) (H : Edges n) (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (χ : Fin n → Fin n → Fin t) (δ γ3 η : ℝ) (hγ3 : 0 < γ3)
    (hirr2 : (irregPairCount V χ η : ℝ) < (γ3 / 20) * (M : ℝ) ^ 2)
    (hbad3 : γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 ≤ badTriadWeight H V χ δ η) :
    (7 / 10 : ℝ) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 ≤ refBadTriadWeight H V χ δ γ3 η := by
  classical
  let d_cut := γ3 / (20 * (t : ℝ))
  -- Split badTriadWeight into: C4-irregular pairs + light pairs + refinable-bad triads
  let BadPair : Fin M → Fin M → Prop := fun i j => i ≠ j ∧ ∃ a : Fin t, ¬ IsC4Regular χ a (V i) (V j) η
  have hbadPair_sum : (∑ i : Fin M, ∑ j : Fin M, if BadPair i j then (1 : ℝ) else 0) = (irregPairCount V χ η : ℝ) := by
    unfold irregPairCount; rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [BadPair]; split_ifs <;> simp
  -- Bucket A: some pair among (i,j), (j,k), (i,k) is C4-irregular -> weight <= 3 * (γ3 / 20) * (M*q)^3
  have hA : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        if BadPair i j ∨ BadPair j k ∨ BadPair i k then (q : ℝ) ^ 3 else 0
      else 0) ≤ (3 / 20 : ℝ) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by
    have hpt : ∀ i j k : Fin M,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then if BadPair i j ∨ BadPair j k ∨ BadPair i k then (q : ℝ) ^ 3 else 0 else 0) ≤
        ((if BadPair i j then (1 : ℝ) else 0) + (if BadPair j k then 1 else 0) +
         (if BadPair i k then 1 else 0)) * (q : ℝ) ^ 3 := by
      intro i j k; have hq3 : 0 ≤ (q : ℝ) ^ 3 := by positivity
      by_cases h1 : i ≠ j ∧ j ≠ k ∧ i ≠ k
      · rw [if_pos h1]
        by_cases h2 : BadPair i j
        · rw [if_pos (Or.inl h2), if_pos h2]
          have : 0 ≤ (if BadPair j k then (1 : ℝ) else 0) + (if BadPair i k then 1 else 0) := by split_ifs <;> norm_num
          nlinarith
        · by_cases h3 : BadPair j k
          · rw [if_pos (Or.inr (Or.inl h3)), if_neg h2, if_pos h3]
            have : 0 ≤ (if BadPair i k then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            nlinarith
          · by_cases h4 : BadPair i k
            · rw [if_pos (Or.inr (Or.inr h4)), if_neg h2, if_neg h3, if_pos h4]; linarith
            · rw [if_neg (by tauto), if_neg h2, if_neg h3, if_neg h4]; norm_num
      · rw [if_neg h1]
        have : 0 ≤ (if BadPair i j then (1 : ℝ) else 0) + (if BadPair j k then 1 else 0) + (if BadPair i k then 1 else 0) := by
          split_ifs <;> norm_num
        nlinarith
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun k _ => hpt i j k
    have hs1 : (∑ i : Fin M, ∑ j : Fin M, ∑ _k : Fin M, if BadPair i j then (1 : ℝ) else 0) =
        (M : ℝ) * (irregPairCount V χ η : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hbadPair_sum]
    have hs2 : (∑ _i : Fin M, ∑ j : Fin M, ∑ k : Fin M, if BadPair j k then (1 : ℝ) else 0) =
        (M : ℝ) * (irregPairCount V χ η : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbadPair_sum]
    have hs3 : (∑ i : Fin M, ∑ _j : Fin M, ∑ k : Fin M, if BadPair i k then (1 : ℝ) else 0) =
        (M : ℝ) * (irregPairCount V χ η : ℝ) := by
      have hswap : (∑ i : Fin M, ∑ _j : Fin M, ∑ k : Fin M, if BadPair i k then (1 : ℝ) else 0) =
          ∑ _j : Fin M, ∑ i : Fin M, ∑ k : Fin M, if BadPair i k then (1 : ℝ) else 0 := Finset.sum_comm
      rw [hswap]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbadPair_sum]
    have hrhs_eq : (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        ((if BadPair i j then (1 : ℝ) else 0) + (if BadPair j k then 1 else 0) +
         (if BadPair i k then 1 else 0)) * (q : ℝ) ^ 3) =
        3 * (M : ℝ) * (irregPairCount V χ η : ℝ) * (q : ℝ) ^ 3 := by
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]; rw [hs1, hs2, hs3]; ring
    rw [hrhs_eq] at h1
    have hmul : 3 * (M : ℝ) * (irregPairCount V χ η : ℝ) * (q : ℝ) ^ 3 ≤
        3 * (M : ℝ) * ((γ3 / 20) * (M : ℝ) ^ 2) * (q : ℝ) ^ 3 := by
      have hnn : 0 ≤ 3 * (M : ℝ) * (q : ℝ) ^ 3 := by positivity
      calc _ = (3 * (M : ℝ) * (q : ℝ) ^ 3) * (irregPairCount V χ η : ℝ) := by ring
        _ ≤ (3 * (M : ℝ) * (q : ℝ) ^ 3) * ((γ3 / 20) * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hirr2.le hnn
        _ = _ := by ring
    have heq : 3 * (M : ℝ) * ((γ3 / 20) * (M : ℝ) ^ 2) * (q : ℝ) ^ 3 =
        (3 / 20 : ℝ) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by ring
    linarith
  -- Bucket B: light pair weight on any single (i, j, k) is <= (3/20) * γ3 * q^3
  have hlight_cell : ∀ i j k : Fin M,
      (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if pairDens χ a (V i) (V j) < d_cut ∨ pairDens χ b (V j) (V k) < d_cut ∨
           pairDens χ c (V i) (V k) < d_cut
        then triadCount χ a b c (V i) (V j) (V k) else 0) ≤ (3 / 20 : ℝ) * γ3 * (q : ℝ) ^ 3 := by
    intro i j k
    have hpt : ∀ a b c : Fin t,
        (if pairDens χ a (V i) (V j) < d_cut ∨ pairDens χ b (V j) (V k) < d_cut ∨
            pairDens χ c (V i) (V k) < d_cut
         then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
        (if pairDens χ a (V i) (V j) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) +
        (if pairDens χ b (V j) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) +
        (if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) := by
      intro a b c; have hn := triadCount_nonneg χ a b c (V i) (V j) (V k); split_ifs <;> first | tauto | linarith
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hpt a b c
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hpair_bd : ∀ (X Y Z : Finset (Fin n)), X.card = q → Y.card = q → Z.card = q →
        (∑ a : Fin t, if pairDens χ a X Y < d_cut then
          ∑ x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, pairInd χ a x y else 0) ≤ (γ3 / 20) * (q : ℝ) ^ 3 := by
      intro X Y Z hX hY hZ
      have hterm : ∀ a : Fin t, (if pairDens χ a X Y < d_cut then
          ∑ x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, pairInd χ a x y else 0) ≤ d_cut * (q : ℝ) ^ 3 := by
        intro a; split_ifs with hlt
        · simp only [Finset.sum_const, nsmul_eq_mul, hZ]
          have heq : (∑ x ∈ X, ∑ y ∈ Y, (q : ℝ) * pairInd χ a x y) =
              (q : ℝ) * ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          rw [heq]
          by_cases hq0 : q = 0
          · subst hq0; simp
          · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
            have hle : ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y ≤ d_cut * ((q : ℝ) * (q : ℝ)) := by
              unfold pairDens at hlt; rw [hX, hY] at hlt
              exact ((div_lt_iff₀ (by positivity)).mp hlt).le
            nlinarith
        · positivity
      calc _ ≤ ∑ _a : Fin t, (d_cut * (q : ℝ) ^ 3) := Finset.sum_le_sum fun a _ => hterm a
        _ = (t : ℝ) * (γ3 / (20 * (t : ℝ)) * (q : ℝ) ^ 3) := by simp [d_cut]
        _ = (γ3 / 20) * (q : ℝ) ^ 3 := by
            have : (t : ℝ) * (γ3 / (20 * (t : ℝ))) = γ3 / 20 := by
              rw [mul_div_assoc', mul_comm (t : ℝ), mul_div_mul_right _ _ ht_pos.ne']
            rw [← mul_assoc, this]
    have hL1 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if pairDens χ a (V i) (V j) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
        (γ3 / 20) * (q : ℝ) ^ 3 := by
      have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ a (V i) (V j) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) =
          ∑ a : Fin t, if pairDens χ a (V i) (V j) < d_cut then
            ∑ x ∈ V i, ∑ y ∈ V j, ∑ _z ∈ V k, pairInd χ a x y else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs
        · unfold triadCount triadInd
          have h1 : ∀ b : Fin t, (∑ c : Fin t, ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k,
              pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
              ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k, pairInd χ a x y * pairInd χ b y z := by
            intro b; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          simp_rw [h1]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
        · simp
      rw [heq]; exact hpair_bd (V i) (V j) (V k) (hVcard i) (hVcard j) (hVcard k)
    have hL2 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if pairDens χ b (V j) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
        (γ3 / 20) * (q : ℝ) ^ 3 := by
      have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ b (V j) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) =
          ∑ b : Fin t, if pairDens χ b (V j) (V k) < d_cut then
            ∑ y ∈ V j, ∑ z ∈ V k, ∑ _x ∈ V i, pairInd χ b y z else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · unfold triadCount triadInd
          have h1 : ∀ a : Fin t, (∑ c : Fin t, ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k,
              pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
              ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k, pairInd χ a x y * pairInd χ b y z := by
            intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∀ x ∈ V i, (∑ a : Fin t, ∑ y ∈ V j, ∑ z ∈ V k, pairInd χ a x y * pairInd χ b y z) =
              ∑ y ∈ V j, ∑ z ∈ V k, pairInd χ b y z := by
            intro x _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_mul, sum_pairInd_eq_one, one_mul]
          rw [Finset.sum_congr rfl h2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · simp
      rw [heq]; exact hpair_bd (V j) (V k) (V i) (hVcard j) (hVcard k) (hVcard i)
    have hL3 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
        (γ3 / 20) * (q : ℝ) ^ 3 := by
      have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) =
          ∑ c : Fin t, if pairDens χ c (V i) (V k) < d_cut then
            ∑ x ∈ V i, ∑ z ∈ V k, ∑ _y ∈ V j, pairInd χ c x z else 0 := by
        have hsw : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) =
            ∑ c : Fin t, ∑ a : Fin t, ∑ b : Fin t,
              if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0 := by
          have h1 : ∀ a : Fin t, (∑ b : Fin t, ∑ c : Fin t,
              if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0) =
              ∑ c : Fin t, ∑ b : Fin t,
                if pairDens χ c (V i) (V k) < d_cut then triadCount χ a b c (V i) (V j) (V k) else 0 :=
            fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm
        rw [hsw]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · unfold triadCount triadInd
          have h1 : ∀ a : Fin t, (∑ b : Fin t, ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k,
              pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
              ∑ x ∈ V i, ∑ y ∈ V j, ∑ z ∈ V k, pairInd χ a x y * pairInd χ c x z := by
            intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            have hrw : ∀ b : Fin t, pairInd χ a x y * pairInd χ b y z * pairInd χ c x z =
                (pairInd χ a x y * pairInd χ c x z) * pairInd χ b y z := fun _ => by ring
            simp_rw [hrw, ← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          simp_rw [h1]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          have h2 : ∀ y ∈ V j, (∑ a : Fin t, ∑ z ∈ V k, pairInd χ a x y * pairInd χ c x z) =
              ∑ z ∈ V k, pairInd χ c x z := by
            intro y _; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_mul, sum_pairInd_eq_one, one_mul]
          rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        · simp
      rw [heq]; exact hpair_bd (V i) (V k) (V j) (hVcard i) (hVcard k) (hVcard j)
    simp only [Finset.sum_add_distrib] at h1
    linarith
  -- Combine Bucket A + Bucket B + Bucket C >= badTriadWeight
  have hcell_split : ∀ i j k : Fin M, i ≠ j ∧ j ≠ k ∧ i ≠ k →
      (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
              IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
        then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
      (if BadPair i j ∨ BadPair j k ∨ BadPair i k then (q : ℝ) ^ 3 else 0) +
      (3 / 20 : ℝ) * γ3 * (q : ℝ) ^ 3 +
      (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
           IsC4Regular χ c (V i) (V k) η ∧
           d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧
           d_cut ≤ pairDens χ c (V i) (V k) ∧ ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
        then triadCount χ a b c (V i) (V j) (V k) else 0) := by
    intro i j k hijk
    by_cases hbp : BadPair i j ∨ BadPair j k ∨ BadPair i k
    · rw [if_pos hbp]
      have htot : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
                IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
          then triadCount χ a b c (V i) (V j) (V k) else 0) ≤ (q : ℝ) ^ 3 := by
        calc _ ≤ ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, triadCount χ a b c (V i) (V j) (V k) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
                split_ifs <;> first | exact le_rfl | exact triadCount_nonneg _ _ _ _ _ _ _
          _ = (q : ℝ) ^ 3 := by rw [sum_triadCount_eq, hVcard i, hVcard j, hVcard k]; ring
      have hnn1 : 0 ≤ (3 / 20 : ℝ) * γ3 * (q : ℝ) ^ 3 := by positivity
      have hnn2 : 0 ≤ ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
             IsC4Regular χ c (V i) (V k) η ∧
             d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧
             d_cut ≤ pairDens χ c (V i) (V k) ∧ ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
          then triadCount χ a b c (V i) (V j) (V k) else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs; exact triadCount_nonneg _ _ _ _ _ _ _; exact le_rfl
      linarith
    · rw [if_neg hbp, zero_add]
      have hreg_all : ∀ a b c : Fin t, IsC4Regular χ a (V i) (V j) η ∧
          IsC4Regular χ b (V j) (V k) η ∧ IsC4Regular χ c (V i) (V k) η := by
        intro a b c; push Not at hbp
        refine ⟨?_, ?_, ?_⟩
        · by_contra h; exact hbp.1 ⟨hijk.1, a, h⟩
        · by_contra h; exact hbp.2.1 ⟨hijk.2.1, b, h⟩
        · by_contra h; exact hbp.2.2 ⟨hijk.2.2, c, h⟩
      have hpt : ∀ a b c : Fin t,
          (if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
                 IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
           then triadCount χ a b c (V i) (V j) (V k) else 0) ≤
          (if pairDens χ a (V i) (V j) < d_cut ∨ pairDens χ b (V j) (V k) < d_cut ∨
              pairDens χ c (V i) (V k) < d_cut
           then triadCount χ a b c (V i) (V j) (V k) else 0) +
          (if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
              IsC4Regular χ c (V i) (V k) η ∧
              d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧
              d_cut ≤ pairDens χ c (V i) (V k) ∧ ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
           then triadCount χ a b c (V i) (V j) (V k) else 0) := by
        intro a b c
        have hr := hreg_all a b c
        have hn := triadCount_nonneg χ a b c (V i) (V j) (V k)
        by_cases h1 : d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧
            d_cut ≤ pairDens χ c (V i) (V k)
        · by_cases hoct : IsOctRegular H χ a b c (V i) (V j) (V k) δ
          · simp [hr, hoct]; split_ifs <;> linarith
          · have hnl : ¬ (pairDens χ a (V i) (V j) < d_cut ∨ pairDens χ b (V j) (V k) < d_cut ∨
                pairDens χ c (V i) (V k) < d_cut) := by push Not; exact h1
            simp [hr, h1, hoct, hnl]
        · have hl : pairDens χ a (V i) (V j) < d_cut ∨ pairDens χ b (V j) (V k) < d_cut ∨
              pairDens χ c (V i) (V k) < d_cut := by
            by_contra hnl; push Not at hnl; exact h1 hnl
          split_ifs <;> linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hpt a b c
      simp only [Finset.sum_add_distrib] at hsum
      linarith [hlight_cell i j k]
  have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun k _ =>
        show (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
                  IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
            then triadCount χ a b c (V i) (V j) (V k) else 0 else 0) ≤
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then if BadPair i j ∨ BadPair j k ∨ BadPair i k then (q : ℝ) ^ 3 else 0 else 0) +
          (3 / 20 : ℝ) * γ3 * (q : ℝ) ^ 3 +
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
                 IsC4Regular χ c (V i) (V k) η ∧
                 d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧
                 d_cut ≤ pairDens χ c (V i) (V k) ∧ ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
              then triadCount χ a b c (V i) (V j) (V k) else 0 else 0) by
          by_cases hijk : i ≠ j ∧ j ≠ k ∧ i ≠ k
          · rw [if_pos hijk, if_pos hijk, if_pos hijk]; exact hcell_split i j k hijk
          · rw [if_neg hijk, if_neg hijk, if_neg hijk]; positivity
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hB : (M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((3 / 20 : ℝ) * γ3 * (q : ℝ) ^ 3))) =
      (3 / 20 : ℝ) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by ring
  unfold badTriadWeight at hbad3
  unfold refBadTriadWeight
  linarith

private noncomputable def octSampleBound (t : ℕ) (γ3 : ℝ) : ℕ :=
  Nat.ceil (((γ3 / (20 * (t : ℝ))) ^ 3)⁻¹ ^ 3) + 1

private noncomputable def nextColorCount (M t : ℕ) (γ3 : ℝ) : ℕ :=
  Fintype.card (Fin t × (Fin 6 × Fin M × Fin t × Fin t × Fin (octSampleBound t γ3) → (Bool × Bool) × (Bool × Bool)))

private lemma nextColorCount_pos {M t : ℕ} (ht : 0 < t) (γ3 : ℝ) : 0 < nextColorCount M t γ3 := by
  unfold nextColorCount
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact Fintype.card_pos

private noncomputable def octFaceCode {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (x y z : Fin n) : Bool × Bool :=
  by classical
     exact (decide (triadInd χ a b c x y z = 1), decide (hInd H x y z = 1))

private lemma octFaceCode_det {n t : ℕ} (H : Edges n) (χ : Fin n → Fin n → Fin t)
    (a b c : Fin t) (X Y Z : Finset (Fin n)) (x1 y1 z1 x2 y2 z2 : Fin n)
    (heq : octFaceCode H χ a b c x1 y1 z1 = octFaceCode H χ a b c x2 y2 z2) :
    (hInd H x1 y1 z1 - triadDens H χ a b c X Y Z) * triadInd χ a b c x1 y1 z1 =
    (hInd H x2 y2 z2 - triadDens H χ a b c X Y Z) * triadInd χ a b c x2 y2 z2 := by
  classical
  have hti01 : ∀ x y z, triadInd χ a b c x y z = 0 ∨ triadInd χ a b c x y z = 1 := by
    intro x y z; unfold triadInd pairInd; split_ifs <;> norm_num
  have hhi01 : ∀ x y z, hInd H x y z = 0 ∨ hInd H x y z = 1 := by
    intro x y z; unfold hInd; split_ifs <;> norm_num
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  simp only [octFaceCode, decide_eq_decide] at h1 h2
  have hti : triadInd χ a b c x1 y1 z1 = triadInd χ a b c x2 y2 z2 := by
    rcases hti01 x1 y1 z1 with h | h <;> rcases hti01 x2 y2 z2 with h' | h'
    · rw [h, h']
    · exfalso; have := h1.mpr h'; linarith
    · exfalso; have := h1.mp h; linarith
    · rw [h, h']
  have hhi : hInd H x1 y1 z1 = hInd H x2 y2 z2 := by
    rcases hhi01 x1 y1 z1 with h | h <;> rcases hhi01 x2 y2 z2 with h' | h'
    · rw [h, h']
    · exfalso; have := h2.mpr h'; linarith
    · exfalso; have := h2.mp h; linarith
    · rw [h, h']
  rw [hti, hhi]

private lemma oct_pair_refinement_step {n M q t : ℕ}
    (hM : 0 < M) (hq : 0 < q) (ht : 0 < t)
    (H : Edges n) (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (hVdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (χ : Fin n → Fin n → Fin t) (hχ_symm : ∀ x y, χ x y = χ y x)
    (δ γ3 η : ℝ) (hδ : 0 < δ) (hγ3 : 0 < γ3) (hγ3_1 : γ3 ≤ 1) (hη : 0 ≤ η)
    (hη_small : η ≤ (γ3 / (20 * (t : ℝ))) ^ 21 / 100)
    (hirr2 : (irregPairCount V χ η : ℝ) < (γ3 / 20) * (M : ℝ) ^ 2)
    (hbad3 : γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 ≤ badTriadWeight H V χ δ η) :
    ∃ χ' : Fin n → Fin n → Fin (nextColorCount M t γ3),
      (∀ x y, χ' x y = χ' y x) ∧
      energy3 H V q χ + (δ ^ 16 / 10) * γ3 ≤ energy3 H V q χ' := by
  classical
  let d_cut : ℝ := γ3 / (20 * (t : ℝ))
  let r_max : ℕ := octSampleBound t γ3
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hd_cut_pos : 0 < d_cut := by positivity
  have hd_cut_le1 : d_cut ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    rw [show d_cut = γ3 / (20 * (t : ℝ)) from rfl, div_le_one (by positivity)]; linarith
  have hVne : ∀ i : Fin M, (V i).Nonempty := fun i => Finset.card_pos.mp (by rw [hVcard i]; exact hq)
  let IsRefBad : Fin M → Fin M → Fin M → Fin t → Fin t → Fin t → Prop := fun i j k a b c =>
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧ IsC4Regular χ c (V i) (V k) η ∧
    d_cut ≤ pairDens χ a (V i) (V j) ∧ d_cut ≤ pairDens χ b (V j) (V k) ∧ d_cut ≤ pairDens χ c (V i) (V k) ∧
    ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
  -- For each RefBad triad, pick sample witness of length r <= r_max
  have hpick : ∀ i j k a b c, IsRefBad i j k a b c →
      ∃ (r : ℕ) (samp : Fin r → Fin n × Fin n × Fin n),
        r ≤ r_max ∧ (∀ u, samp u ∈ V i ×ˢ (V j ×ˢ V k)) ∧
        let D := pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) * pairDens χ c (V i) (V k)
        let α := triadDens H χ a b c (V i) (V j) (V k)
        let f : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α) * triadInd χ a b c x y z
        (δ ^ 8 / 2) * D * (q : ℝ) ^ 3 ≤
          (∑ u ∈ V i ×ˢ (V j ×ˢ V k), f u.1 u.2.1 u.2.2 * ∑ s : Fin r, octFactorG H χ a b c (V i) (V j) (V k) (samp s) u) -
          (δ ^ 8 / 8) * ∑ u ∈ V i ×ˢ (V j ×ˢ V k), triadInd χ a b c u.1 u.2.1 u.2.2 *
            (∑ s : Fin r, octFactorG H χ a b c (V i) (V j) (V k) (samp s) u) ^ 2 := by
    intro i j k a b c hrb
    rcases hrb with ⟨_, _, _, hr1, hr2, hr3, hd1, hd2, hd3, hnoct⟩
    let D := pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) * pairDens χ c (V i) (V k)
    have hD_ge : d_cut ^ 3 ≤ D := by
      have h12 : d_cut * d_cut ≤ pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) :=
        mul_le_mul hd1 hd2 hd_cut_pos.le (pairDens_nonneg _ _ _ _)
      have h123 := mul_le_mul h12 hd3 hd_cut_pos.le
        (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _))
      simpa [D, pow_succ, mul_assoc] using h123
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
    have hD_le1 : D ≤ 1 := by
      have h1 := pairDens_le_one χ a (V i) (V j); have h2 := pairDens_le_one χ b (V j) (V k)
      have h3 := pairDens_le_one χ c (V i) (V k)
      have h12 : pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) ≤ 1 :=
        mul_le_one₀ h1 (pairDens_nonneg _ _ _ _) h2
      exact mul_le_one₀ h12 (pairDens_nonneg _ _ _ _) h3
    have hηD : η ≤ D ^ 7 / 100 := by
      have hpow : d_cut ^ 21 ≤ D ^ 7 := by
        calc d_cut ^ 21 = (d_cut ^ 3) ^ 7 := by ring
          _ ≤ D ^ 7 := pow_le_pow_left₀ (by positivity) hD_ge 7
      linarith
    let r : ℕ := Nat.ceil (D⁻¹ ^ 3)
    have hDinv3_ge1 : 1 ≤ D⁻¹ ^ 3 := by
      have : 1 ≤ D⁻¹ := one_le_inv₀ hD_pos |>.mpr hD_le1
      exact one_le_pow₀ this
    have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
    have hr_le : r ≤ r_max := by
      have hinv : D⁻¹ ≤ (d_cut ^ 3)⁻¹ := (inv_le_inv₀ hD_pos (by positivity)).mpr hD_ge
      have hinv3 : D⁻¹ ^ 3 ≤ (d_cut ^ 3)⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      exact (Nat.ceil_mono hinv3).trans (Nat.le_succ _)
    have hr_lo : 1 ≤ (r : ℝ) * D ^ 3 := by
      have h1 : D⁻¹ ^ 3 ≤ (r : ℝ) := Nat.le_ceil _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ D ^ 3)
      rw [inv_pow, inv_mul_cancel₀ (by positivity)] at h2; exact h2
    have hr_hi : (r : ℝ) * D ^ 3 ≤ 2 := by
      have h1 : (r : ℝ) < D⁻¹ ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (r : ℝ) ≤ 2 * D⁻¹ ^ 3 := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ D ^ 3)
      rw [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one] at h3; exact h3
    obtain ⟨samp, hsamp, hbound⟩ := oct_exists_sample_witness H χ a b c (V i) (V j) (V k)
      (hVne i) (hVne j) (hVne k) δ η hδ hη hr1 hr2 hr3 hnoct hD_pos hηD hr_pos hr_lo hr_hi
    refine ⟨r, samp, hr_le, hsamp, ?_⟩
    have hq3 : ((V i).card : ℝ) * ((V j).card : ℝ) * ((V k).card : ℝ) = (q : ℝ) ^ 3 := by
      rw [hVcard i, hVcard j, hVcard k]; ring
    rw [hq3] at hbound; exact hbound
  -- Encode cluster membership and face codes
  let clustOf : Fin n → Option (Fin M) := fun x =>
    if h : ∃ i : Fin M, x ∈ V i then some (Classical.choose h) else none
  have hclustOf : ∀ (i : Fin M) (x : Fin n), x ∈ V i → clustOf x = some i := by
    intro i x hx
    have hex : ∃ j : Fin M, x ∈ V j := ⟨i, hx⟩
    simp only [clustOf, hex, ↓reduceDIte]
    congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hVdisj _ _ hne) (Classical.choose_spec hex) hx
  let faceCode := octFaceCode H χ
  have hface_det := octFaceCode_det H χ
  -- Define pair-code for u < v and x ∈ V u, y ∈ V v
  let Role := Fin 6 × Fin M × Fin t × Fin t × Fin r_max
  let roleCode : Fin M → Fin M → Fin n → Fin n → Role → (Bool × Bool) × (Bool × Bool) :=
    fun u v x y ⟨pos, w, b1, b2, sidx⟩ =>
      let a_uv := χ x y
      if pos = 0 then
        if h : IsRefBad u v w a_uv b1 b2 then
          let r := Classical.choose (hpick u v w a_uv b1 b2 h)
          let samp := Classical.choose (Classical.choose_spec (hpick u v w a_uv b1 b2 h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode a_uv b1 b2 x s.2.1 s.2.2, faceCode a_uv b1 b2 x y s.2.2)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
      else if pos = 1 then
        if h : IsRefBad v u w a_uv b1 b2 then
          let r := Classical.choose (hpick v u w a_uv b1 b2 h)
          let samp := Classical.choose (Classical.choose_spec (hpick v u w a_uv b1 b2 h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode a_uv b1 b2 y s.2.1 s.2.2, faceCode a_uv b1 b2 y x s.2.2)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
      else if pos = 2 then
        if h : IsRefBad w u v b1 a_uv b2 then
          let r := Classical.choose (hpick w u v b1 a_uv b2 h)
          let samp := Classical.choose (Classical.choose_spec (hpick w u v b1 a_uv b2 h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode b1 a_uv b2 s.1 x s.2.2, faceCode b1 a_uv b2 s.1 x y)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
      else if pos = 3 then
        if h : IsRefBad w v u b1 a_uv b2 then
          let r := Classical.choose (hpick w v u b1 a_uv b2 h)
          let samp := Classical.choose (Classical.choose_spec (hpick w v u b1 a_uv b2 h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode b1 a_uv b2 s.1 y s.2.2, faceCode b1 a_uv b2 s.1 y x)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
      else if pos = 4 then
        if h : IsRefBad u w v b1 b2 a_uv then
          let r := Classical.choose (hpick u w v b1 b2 a_uv h)
          let samp := Classical.choose (Classical.choose_spec (hpick u w v b1 b2 a_uv h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode b1 b2 a_uv s.1 s.2.1 y, faceCode b1 b2 a_uv x s.2.1 y)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
      else
        if h : IsRefBad v w u b1 b2 a_uv then
          let r := Classical.choose (hpick v w u b1 b2 a_uv h)
          let samp := Classical.choose (Classical.choose_spec (hpick v w u b1 b2 a_uv h))
          if hs : sidx.val < r then
            let s := samp ⟨sidx.val, hs⟩
            (faceCode b1 b2 a_uv s.1 s.2.1 x, faceCode b1 b2 a_uv y s.2.1 x)
          else ((false, false), (false, false))
        else ((false, false), (false, false))
  let CodeType := Fin t × (Role → (Bool × Bool) × (Bool × Bool))
  let eqvC : CodeType ≃ Fin (nextColorCount M t γ3) := Fintype.equivFin CodeType
  let rawCode : Fin n → Fin n → CodeType := fun x y =>
    match clustOf x, clustOf y with
    | some u, some v =>
      if u < v then (χ x y, roleCode u v x y)
      else if v < u then (χ y x, roleCode v u y x)
      else (χ x y, fun _ => ((false, false), (false, false)))
    | _, _ => (χ x y, fun _ => ((false, false), (false, false)))
  let χ' : Fin n → Fin n → Fin (nextColorCount M t γ3) := fun x y => eqvC (rawCode x y)
  let proj : Fin (nextColorCount M t γ3) → Fin t := fun c' => (eqvC.symm c').1
  have hχ'_symm : ∀ x y, χ' x y = χ' y x := by
    intro x y; apply congrArg eqvC; dsimp only [rawCode]
    cases clustOf x <;> cases clustOf y
    · simp [hχ_symm x y]
    · simp [hχ_symm x y]
    · simp [hχ_symm x y]
    · rename_i u v
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · have hn : ¬ v < u := not_lt.mpr hlt.le
        simp [hlt, hn]
      · simp [hχ_symm x y]
      · have hn : ¬ u < v := not_lt.mpr hgt.le
        simp [hgt, hn]
  have hproj : ∀ x y, proj (χ' x y) = χ x y := by
    intro x y; simp only [proj, χ', Equiv.symm_apply_apply, rawCode]
    cases clustOf x <;> cases clustOf y <;> try rfl
    rename_i u v; dsimp only; split_ifs <;> simp [hχ_symm]
  -- Verify energy3 increment on every ordered triple (i, j, k)
  have htriad_inc : ∀ i j k : Fin M, i ≠ j ∧ j ≠ k ∧ i ≠ k → ∀ a b c : Fin t,
      triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2 +
        (if IsRefBad i j k a b c then (δ ^ 16 / 6) * triadCount χ a b c (V i) (V j) (V k) else 0) ≤
      ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
        ∑ b' ∈ Finset.univ.filter (fun v => proj v = b),
          ∑ c' ∈ Finset.univ.filter (fun w => proj w = c),
            triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2 := by
    intro i j k hijk a b c
    by_cases hrb : IsRefBad i j k a b c
    · rw [if_pos hrb]
      let r := Classical.choose (hpick i j k a b c hrb)
      let samp := Classical.choose (Classical.choose_spec (hpick i j k a b c hrb))
      have hsp := Classical.choose_spec (Classical.choose_spec (hpick i j k a b c hrb))
      let G : Fin n × Fin n × Fin n → ℝ := fun u => ∑ s : Fin r, octFactorG H χ a b c (V i) (V j) (V k) (samp s) u
      have hG_const : ∀ u1 u2 : Fin n × Fin n × Fin n,
          u1 ∈ V i ×ˢ (V j ×ˢ V k) → u2 ∈ V i ×ˢ (V j ×ˢ V k) →
          χ u1.1 u1.2.1 = a → χ u1.2.1 u1.2.2 = b → χ u1.1 u1.2.2 = c →
          χ' u1.1 u1.2.1 = χ' u2.1 u2.2.1 → χ' u1.2.1 u1.2.2 = χ' u2.2.1 u2.2.2 →
          χ' u1.1 u1.2.2 = χ' u2.1 u2.2.2 → G u1 = G u2 := by
        intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ hu1 hu2 ha1 hb1 hc1 h12 h23 h13
        simp only [Finset.mem_product] at hu1 hu2
        have ha2 : χ x2 y2 = a := by
          have := congrArg proj h12; rw [hproj, hproj] at this; exact this.symm.trans ha1
        have hb2 : χ y2 z2 = b := by
          have := congrArg proj h23; rw [hproj, hproj] at this; exact this.symm.trans hb1
        have hc2 : χ x2 z2 = c := by
          have := congrArg proj h13; rw [hproj, hproj] at this; exact this.symm.trans hc1
        have hrc12 : ∀ r0, (rawCode x1 y1).2 r0 = (rawCode x2 y2).2 r0 :=
          fun r0 => congrFun (congrArg Prod.snd (eqvC.injective h12)) r0
        have hrc23 : ∀ r0, (rawCode y1 z1).2 r0 = (rawCode y2 z2).2 r0 :=
          fun r0 => congrFun (congrArg Prod.snd (eqvC.injective h23)) r0
        have hrc13 : ∀ r0, (rawCode x1 z1).2 r0 = (rawCode x2 z2).2 r0 :=
          fun r0 => congrFun (congrArg Prod.snd (eqvC.injective h13)) r0
        dsimp only [G]
        refine Finset.sum_congr rfl fun s _ => ?_
        let sidx : Fin r_max := ⟨s.val, lt_of_lt_of_le s.isLt hsp.1⟩
        have hs_lt : sidx.val < r := s.isLt
        have hp12 : (faceCode a b c x1 (samp s).2.1 (samp s).2.2, faceCode a b c x1 y1 (samp s).2.2) =
            (faceCode a b c x2 (samp s).2.1 (samp s).2.2, faceCode a b c x2 y2 (samp s).2.2) := by
          rcases lt_or_gt_of_ne hijk.1 with hij | hji
          · have heval : ∀ x y, x ∈ V i → y ∈ V j → χ x y = a →
                (rawCode x y).2 (0, k, b, c, sidx) =
                  (faceCode a b c x (samp s).2.1 (samp s).2.2, faceCode a b c x y (samp s).2.2) := by
              intro x y hx hy hxy
              have h1 : (rawCode x y).2 (0, k, b, c, sidx) = roleCode i j x y (0, k, b, c, sidx) := by
                dsimp only [rawCode]; rw [hclustOf i x hx, hclustOf j y hy]; dsimp only; rw [if_pos hij]
              rw [h1]; dsimp only [roleCode]; rw [if_pos rfl]
              have hrb' : IsRefBad i j k (χ x y) b c := hxy.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hxy]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval x1 y1 hu1.1 hu1.2.1 ha1, ← heval x2 y2 hu2.1 hu2.2.1 ha2]
            exact hrc12 (0, k, b, c, sidx)
          · have hni : ¬ i < j := not_lt.mpr hji.le
            have h10 : (1 : Fin 6) ≠ 0 := by decide
            have heval : ∀ x y, x ∈ V i → y ∈ V j → χ y x = a →
                (rawCode x y).2 (1, k, b, c, sidx) =
                  (faceCode a b c x (samp s).2.1 (samp s).2.2, faceCode a b c x y (samp s).2.2) := by
              intro x y hx hy hxy
              have h1 : (rawCode x y).2 (1, k, b, c, sidx) = roleCode j i y x (1, k, b, c, sidx) := by
                dsimp only [rawCode]; rw [hclustOf i x hx, hclustOf j y hy]; dsimp only; rw [if_neg hni, if_pos hji]
              rw [h1]; dsimp only [roleCode]; rw [if_neg h10, if_pos rfl]
              have hrb' : IsRefBad i j k (χ y x) b c := hxy.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hxy]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval x1 y1 hu1.1 hu1.2.1 ((hχ_symm y1 x1).trans ha1),
                ← heval x2 y2 hu2.1 hu2.2.1 ((hχ_symm y2 x2).trans ha2)]
            exact hrc12 (1, k, b, c, sidx)
        have hp23 : (faceCode a b c (samp s).1 y1 (samp s).2.2, faceCode a b c (samp s).1 y1 z1) =
            (faceCode a b c (samp s).1 y2 (samp s).2.2, faceCode a b c (samp s).1 y2 z2) := by
          rcases lt_or_gt_of_ne hijk.2.1 with hjk | hkj
          · have h20 : (2 : Fin 6) ≠ 0 := by decide
            have h21 : (2 : Fin 6) ≠ 1 := by decide
            have heval : ∀ y z, y ∈ V j → z ∈ V k → χ y z = b →
                (rawCode y z).2 (2, i, a, c, sidx) =
                  (faceCode a b c (samp s).1 y (samp s).2.2, faceCode a b c (samp s).1 y z) := by
              intro y z hy hz hyz
              have h1 : (rawCode y z).2 (2, i, a, c, sidx) = roleCode j k y z (2, i, a, c, sidx) := by
                dsimp only [rawCode]; rw [hclustOf j y hy, hclustOf k z hz]; dsimp only; rw [if_pos hjk]
              rw [h1]; dsimp only [roleCode]; rw [if_neg h20, if_neg h21, if_pos rfl]
              have hrb' : IsRefBad i j k a (χ y z) c := hyz.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hyz]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval y1 z1 hu1.2.1 hu1.2.2 hb1, ← heval y2 z2 hu2.2.1 hu2.2.2 hb2]
            exact hrc23 (2, i, a, c, sidx)
          · have hnj : ¬ j < k := not_lt.mpr hkj.le
            have h30 : (3 : Fin 6) ≠ 0 := by decide
            have h31 : (3 : Fin 6) ≠ 1 := by decide
            have h32 : (3 : Fin 6) ≠ 2 := by decide
            have heval : ∀ y z, y ∈ V j → z ∈ V k → χ z y = b →
                (rawCode y z).2 (3, i, a, c, sidx) =
                  (faceCode a b c (samp s).1 y (samp s).2.2, faceCode a b c (samp s).1 y z) := by
              intro y z hy hz hyz
              have h1 : (rawCode y z).2 (3, i, a, c, sidx) = roleCode k j z y (3, i, a, c, sidx) := by
                dsimp only [rawCode]; rw [hclustOf j y hy, hclustOf k z hz]; dsimp only; rw [if_neg hnj, if_pos hkj]
              rw [h1]; dsimp only [roleCode]; rw [if_neg h30, if_neg h31, if_neg h32, if_pos rfl]
              have hrb' : IsRefBad i j k a (χ z y) c := hyz.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hyz]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval y1 z1 hu1.2.1 hu1.2.2 ((hχ_symm z1 y1).trans hb1),
                ← heval y2 z2 hu2.2.1 hu2.2.2 ((hχ_symm z2 y2).trans hb2)]
            exact hrc23 (3, i, a, c, sidx)
        have hp13 : (faceCode a b c (samp s).1 (samp s).2.1 z1, faceCode a b c x1 (samp s).2.1 z1) =
            (faceCode a b c (samp s).1 (samp s).2.1 z2, faceCode a b c x2 (samp s).2.1 z2) := by
          rcases lt_or_gt_of_ne hijk.2.2 with hik | hki
          · have h40 : (4 : Fin 6) ≠ 0 := by decide
            have h41 : (4 : Fin 6) ≠ 1 := by decide
            have h42 : (4 : Fin 6) ≠ 2 := by decide
            have h43 : (4 : Fin 6) ≠ 3 := by decide
            have heval : ∀ x z, x ∈ V i → z ∈ V k → χ x z = c →
                (rawCode x z).2 (4, j, a, b, sidx) =
                  (faceCode a b c (samp s).1 (samp s).2.1 z, faceCode a b c x (samp s).2.1 z) := by
              intro x z hx hz hxz
              have h1 : (rawCode x z).2 (4, j, a, b, sidx) = roleCode i k x z (4, j, a, b, sidx) := by
                dsimp only [rawCode]; rw [hclustOf i x hx, hclustOf k z hz]; dsimp only; rw [if_pos hik]
              rw [h1]; dsimp only [roleCode]; rw [if_neg h40, if_neg h41, if_neg h42, if_neg h43, if_pos rfl]
              have hrb' : IsRefBad i j k a b (χ x z) := hxz.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hxz]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval x1 z1 hu1.1 hu1.2.2 hc1, ← heval x2 z2 hu2.1 hu2.2.2 hc2]
            exact hrc13 (4, j, a, b, sidx)
          · have hni : ¬ i < k := not_lt.mpr hki.le
            have h50 : (5 : Fin 6) ≠ 0 := by decide
            have h51 : (5 : Fin 6) ≠ 1 := by decide
            have h52 : (5 : Fin 6) ≠ 2 := by decide
            have h53 : (5 : Fin 6) ≠ 3 := by decide
            have h54 : (5 : Fin 6) ≠ 4 := by decide
            have heval : ∀ x z, x ∈ V i → z ∈ V k → χ z x = c →
                (rawCode x z).2 (5, j, a, b, sidx) =
                  (faceCode a b c (samp s).1 (samp s).2.1 z, faceCode a b c x (samp s).2.1 z) := by
              intro x z hx hz hxz
              have h1 : (rawCode x z).2 (5, j, a, b, sidx) = roleCode k i z x (5, j, a, b, sidx) := by
                dsimp only [rawCode]; rw [hclustOf i x hx, hclustOf k z hz]; dsimp only; rw [if_neg hni, if_pos hki]
              rw [h1]; dsimp only [roleCode]; rw [if_neg h50, if_neg h51, if_neg h52, if_neg h53, if_neg h54]
              have hrb' : IsRefBad i j k a b (χ z x) := hxz.symm ▸ hrb
              rw [dif_pos hrb']; revert hrb'; rw [hxz]; intro hrb'
              rw [dif_pos hs_lt]
            rw [← heval x1 z1 hu1.1 hu1.2.2 ((hχ_symm z1 x1).trans hc1),
                ← heval x2 z2 hu2.1 hu2.2.2 ((hχ_symm z2 x2).trans hc2)]
            exact hrc13 (5, j, a, b, sidx)
        dsimp only [octFactorG]
        rw [hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hp12),
            hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hp12),
            hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hp23),
            hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hp23),
            hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.fst hp13),
            hface_det a b c (V i) (V j) (V k) _ _ _ _ _ _ (congrArg Prod.snd hp13)]
      have hcs := triad_complete_square H χ χ' proj hproj a b c (V i) (V j) (V k) δ G hG_const
      -- Bound (δ^8/2) * (δ^8/2) * D * q^3 >= (δ^16 / 6) * triadCount using c4_count_triangle
      let D := pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) * pairDens χ c (V i) (V k)
      have hD_ge : d_cut ^ 3 ≤ D := by
        have h12 : d_cut * d_cut ≤ pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) :=
          mul_le_mul hrb.2.2.2.2.2.2.1 hrb.2.2.2.2.2.2.2.1 hd_cut_pos.le (pairDens_nonneg _ _ _ _)
        have h123 := mul_le_mul h12 hrb.2.2.2.2.2.2.2.2.1 hd_cut_pos.le
          (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _))
        simpa [D, pow_succ, mul_assoc] using h123
      have hD_le1 : D ≤ 1 := by
        have h12 : pairDens χ a (V i) (V j) * pairDens χ b (V j) (V k) ≤ 1 :=
          mul_le_one₀ (pairDens_le_one _ _ _ _) (pairDens_nonneg _ _ _ _) (pairDens_le_one _ _ _ _)
        exact mul_le_one₀ h12 (pairDens_nonneg _ _ _ _) (pairDens_le_one _ _ _ _)
      have hη_le_D : η ≤ D / 100 := by
        have h1 : d_cut ^ 21 ≤ D ^ 7 := by
          calc d_cut ^ 21 = (d_cut ^ 3) ^ 7 := by ring
            _ ≤ D ^ 7 := pow_le_pow_left₀ (by positivity) hD_ge 7
        have h2 : D ^ 7 ≤ D := by
          have hnn : 0 ≤ D := le_trans (by positivity) hD_ge
          calc D ^ 7 = D * D ^ 6 := by ring
            _ ≤ D * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hnn hD_le1) hnn
            _ = D := mul_one D
        linarith
      have htri := c4_count_triangle χ a b c (V i) (V j) (V k) η hη
        hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1
      have htc_le : triadCount χ a b c (V i) (V j) (V k) ≤ (3 / 2 : ℝ) * D * (q : ℝ) ^ 3 := by
        have hq3 : ((V i).card : ℝ) * ((V j).card : ℝ) * ((V k).card : ℝ) = (q : ℝ) ^ 3 := by
          rw [hVcard i, hVcard j, hVcard k]; ring
        rw [hq3] at htri
        have hup := (abs_le.mp htri).2
        have h3η : 3 * η * (q : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * D * (q : ℝ) ^ 3 := by
          have hq3_nn : 0 ≤ (q : ℝ) ^ 3 := by positivity
          have : 3 * η ≤ (1 / 2 : ℝ) * D := by linarith
          nlinarith
        dsimp only [D] at h3η ⊢; linarith
      have hinc1 : (δ ^ 16 / 4) * (D * (q : ℝ) ^ 3) ≤
          (δ ^ 8 / 2) * ((∑ u ∈ V i ×ˢ (V j ×ˢ V k),
            ((hInd H u.1 u.2.1 u.2.2 - triadDens H χ a b c (V i) (V j) (V k)) *
              triadInd χ a b c u.1 u.2.1 u.2.2) * G u) -
            (δ ^ 8 / 8) * ∑ u ∈ V i ×ˢ (V j ×ˢ V k), triadInd χ a b c u.1 u.2.1 u.2.2 * (G u) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsp.2.2 (by positivity : 0 ≤ δ ^ 8 / 2)
        have hring : (δ ^ 8 / 2) * ((δ ^ 8 / 2) * D * (q : ℝ) ^ 3) = (δ ^ 16 / 4) * (D * (q : ℝ) ^ 3) := by ring
        rw [← hring]; exact hmul
      have hinc2 : (δ ^ 16 / 6) * triadCount χ a b c (V i) (V j) (V k) ≤ (δ ^ 16 / 4) * (D * (q : ℝ) ^ 3) := by
        have h1 : (δ ^ 16 / 6) * triadCount χ a b c (V i) (V j) (V k) ≤
            (δ ^ 16 / 6) * ((3 / 2 : ℝ) * D * (q : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left htc_le (by positivity)
        have h2 : (δ ^ 16 / 6) * ((3 / 2 : ℝ) * D * (q : ℝ) ^ 3) = (δ ^ 16 / 4) * (D * (q : ℝ) ^ 3) := by ring
        linarith
      linarith
    · rw [if_neg hrb, add_zero]
      exact triad_refine_jensen H χ χ' proj hproj a b c (V i) (V j) (V k)
  -- Sum htriad_inc over all i, j, k, a, b, c and divide by (M * q)^3
  refine ⟨χ', hχ'_symm, ?_⟩
  have hfib_sum : ∀ i j k : Fin M,
      (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ b' ∈ Finset.univ.filter (fun v => proj v = b),
            ∑ c' ∈ Finset.univ.filter (fun w => proj w = c),
              triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2) =
      ∑ a' : Fin (nextColorCount M t γ3), ∑ b' : Fin (nextColorCount M t γ3),
        ∑ c' : Fin (nextColorCount M t γ3),
          triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2 := by
    intro i j k
    have hstep : ∀ (f : Fin (nextColorCount M t γ3) → ℝ),
        (∑ c : Fin t, ∑ c' ∈ Finset.univ.filter (fun w => proj w = c), f c') = ∑ c', f c' := by
      intro f
      rw [← Finset.sum_biUnion]
      · congr 1; ext w; simp
      · intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [Finset.mem_filter] at hw1 hw2; exact hne (hw1.2.symm.trans hw2.2)
    have h1 : ∀ a b : Fin t,
        (∑ c : Fin t, ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ b' ∈ Finset.univ.filter (fun v => proj v = b),
            ∑ c' ∈ Finset.univ.filter (fun w => proj w = c),
              triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2) =
        ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ b' ∈ Finset.univ.filter (fun v => proj v = b),
            ∑ c' : Fin (nextColorCount M t γ3),
              triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2 := by
      intro a b
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
      exact hstep _
    simp_rw [h1]
    have h2 : ∀ a : Fin t,
        (∑ b : Fin t, ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ b' ∈ Finset.univ.filter (fun v => proj v = b),
            ∑ c' : Fin (nextColorCount M t γ3),
              triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2) =
        ∑ a' ∈ Finset.univ.filter (fun u => proj u = a),
          ∑ b' : Fin (nextColorCount M t γ3), ∑ c' : Fin (nextColorCount M t γ3),
            triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2 := by
      intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => hstep _
    simp_rw [h2]
    exact hstep _
  have hcell_sum : ∀ i j k : Fin M,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2 else 0) +
      (δ ^ 16 / 6) * (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
             IsC4Regular χ c (V i) (V k) η ∧
             γ3 / (20 * (t : ℝ)) ≤ pairDens χ a (V i) (V j) ∧
             γ3 / (20 * (t : ℝ)) ≤ pairDens χ b (V j) (V k) ∧
             γ3 / (20 * (t : ℝ)) ≤ pairDens χ c (V i) (V k) ∧
             ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
          then triadCount χ a b c (V i) (V j) (V k) else 0 else 0) ≤
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ∑ a' : Fin (nextColorCount M t γ3), ∑ b' : Fin (nextColorCount M t γ3),
          ∑ c' : Fin (nextColorCount M t γ3),
            triadCount χ' a' b' c' (V i) (V j) (V k) * (triadDens H χ' a' b' c' (V i) (V j) (V k)) ^ 2
      else 0 := by
    intro i j k
    by_cases hijk : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · rw [if_pos hijk, if_pos hijk, if_pos hijk, ← hfib_sum i j k]
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => htriad_inc i j k hijk a b c
      simp only [Finset.sum_add_distrib] at h1
      have h2 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if IsRefBad i j k a b c then (δ ^ 16 / 6) * triadCount χ a b c (V i) (V j) (V k) else 0) =
          (δ ^ 16 / 6) * ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
               IsC4Regular χ c (V i) (V k) η ∧
               γ3 / (20 * (t : ℝ)) ≤ pairDens χ a (V i) (V j) ∧
               γ3 / (20 * (t : ℝ)) ≤ pairDens χ b (V j) (V k) ∧
               γ3 / (20 * (t : ℝ)) ≤ pairDens χ c (V i) (V k) ∧
               ¬ IsOctRegular H χ a b c (V i) (V j) (V k) δ
            then triadCount χ a b c (V i) (V j) (V k) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_ite, mul_zero]
        refine if_congr ?_ rfl rfl
        exact ⟨fun h => h.2.2.2, fun h => ⟨hijk.1, hijk.2.1, hijk.2.2, h⟩⟩
      rw [← h2]; exact h1
    · rw [if_neg hijk, if_neg hijk, if_neg hijk]; simp
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun j _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun k _ => hcell_sum i j k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hall
  have href := badTriad_refinable_weight_lb ht H V hVcard χ δ γ3 η hγ3 hirr2 hbad3
  unfold refBadTriadWeight at href
  have hden_pos : (0 : ℝ) < ((M : ℝ) * (q : ℝ)) ^ 3 := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    positivity
  unfold energy3
  rw [show (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
        else 0) / ((M : ℝ) * (q : ℝ)) ^ 3 + (δ ^ 16 / 10) * γ3 =
      ((∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            triadCount χ a b c (V i) (V j) (V k) * (triadDens H χ a b c (V i) (V j) (V k)) ^ 2
        else 0) + (δ ^ 16 / 10) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3) / ((M : ℝ) * (q : ℝ)) ^ 3 by
    rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne']]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  have hgain : (δ ^ 16 / 10) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 ≤
      (δ ^ 16 / 6) * ((7 / 10 : ℝ) * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3) := by
    have hnn : 0 ≤ δ ^ 16 * γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by positivity
    linarith
  have hgain2 := mul_le_mul_of_nonneg_left href (by positivity : 0 ≤ δ ^ 16 / 6)
  linarith

private lemma isC4Regular_mono {n t : ℕ} {χ : Fin n → Fin n → Fin t} {a : Fin t}
    {X Y : Finset (Fin n)} {η1 η2 : ℝ} (h1 : 0 ≤ η1) (hle : η1 ≤ η2)
    (hreg : IsC4Regular χ a X Y η1) : IsC4Regular χ a X Y η2 := by
  unfold IsC4Regular at hreg ⊢
  have hpow : η1 ^ 4 ≤ η2 ^ 4 := pow_le_pow_left₀ h1 hle 4
  exact hreg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (sq_nonneg _))

private lemma irregPairCount_mono {n M t : ℕ} (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) {η1 η2 : ℝ} (h1 : 0 ≤ η1) (hle : η1 ≤ η2) :
    irregPairCount V χ η2 ≤ irregPairCount V χ η1 := by
  classical
  unfold irregPairCount
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact ⟨hp.1, let ⟨a, ha⟩ := hp.2; ⟨a, fun h => ha (isC4Regular_mono h1 hle h)⟩⟩

private lemma badTriadWeight_mono {n M t : ℕ} (H : Edges n) (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) (δ : ℝ) {η1 η2 : ℝ} (h1 : 0 ≤ η1) (hle : η1 ≤ η2) :
    badTriadWeight H V χ δ η2 ≤ badTriadWeight H V χ δ η1 := by
  classical
  unfold badTriadWeight
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    by_cases hA : IsC4Regular χ a (V i) (V j) η2 ∧ IsC4Regular χ b (V j) (V k) η2 ∧
        IsC4Regular χ c (V i) (V k) η2 ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ
    · rw [if_neg (not_not.mpr hA)]; split_ifs; exact le_rfl; exact triadCount_nonneg _ _ _ _ _ _ _
    · rw [if_pos hA]
      have hB : ¬ (IsC4Regular χ a (V i) (V j) η1 ∧ IsC4Regular χ b (V j) (V k) η1 ∧
          IsC4Regular χ c (V i) (V k) η1 ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ) := fun h =>
        hA ⟨isC4Regular_mono h1 hle h.1, isC4Regular_mono h1 hle h.2.1,
          isC4Regular_mono h1 hle h.2.2.1, h.2.2.2⟩
      rw [if_pos hB]
  · exact le_rfl

private lemma oct_reg_iter (δ γ3 : ℝ) (hδ : 0 < δ) (hγ3 : 0 < γ3) (hγ3_1 : γ3 ≤ 1)
    (η_fn : ℕ → ℝ) (hη_pos : ∀ t, 0 < t → 0 < η_fn t)
    (γ2_fn : ℕ → ℝ) (hγ2_pos : ∀ t, 0 < t → 0 < γ2_fn t)
    (ρ_v : ℝ) (hρv : 0 < ρ_v) (hρv1 : ρ_v ≤ 1 / 2) (steps : ℕ) :
    ∀ (M t : ℕ), 0 < M → 0 < t →
      ∃ (M_max t_max q_min : ℕ), 0 < q_min ∧
        ∀ {n q : ℕ} (H : Edges n), q_min ≤ q →
          ∀ (V : Fin M → Finset (Fin n)) (χ : Fin n → Fin n → Fin t),
            (∀ i, (V i).card = q) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
            (∀ x y, χ x y = χ y x) →
            (irregPairCount V χ (min (η_fn t) ((γ3 / (20 * (t : ℝ))) ^ 21 / 100)) : ℝ) <
              min (γ2_fn t) (γ3 / 20) * (M : ℝ) ^ 2 →
            1 - (steps : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ energy3 H V q χ →
            ∃ (M' q' t' : ℕ) (V' : Fin M' → Finset (Fin n)) (χ' : Fin n → Fin n → Fin t'),
              M ≤ M' ∧ M' ≤ M_max ∧ 0 < q' ∧ 0 < t' ∧ t' ≤ t_max ∧
              (∀ i, (V' i).card = q') ∧ (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
              (∀ x y, χ' x y = χ' y x) ∧
              (1 - (steps : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
              (irregPairCount V' χ' (η_fn t') : ℝ) < γ2_fn t' * (M' : ℝ) ^ 2 ∧
              badTriadWeight H V' χ' δ (η_fn t') < γ3 * ((M' : ℝ) * (q' : ℝ)) ^ 3 := by
  induction steps with
  | zero =>
    intro M t hM ht
    refine ⟨M, t, 1, Nat.zero_lt_one, fun {n q} H hq V χ hVcard hVdisj hχ_symm hirr he3 => ?_⟩
    let η_eff := min (η_fn t) ((γ3 / (20 * (t : ℝ))) ^ 21 / 100)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hη_eff_pos : 0 < η_eff := lt_min (hη_pos t ht) (by positivity)
    have hirr_γ3 : (irregPairCount V χ η_eff : ℝ) < (γ3 / 20) * (M : ℝ) ^ 2 :=
      lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    have hbad_lt : badTriadWeight H V χ δ η_eff < γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by
      by_contra hge; push Not at hge
      obtain ⟨χ', _, he3'⟩ := oct_pair_refinement_step hM hq ht H V hVcard hVdisj χ hχ_symm
        δ γ3 η_eff hδ hγ3 hγ3_1 hη_eff_pos.le (min_le_right _ _) hirr_γ3 hge
      have hle1 := energy3_le_one H V hVcard χ'
      simp only [Nat.cast_zero, zero_mul, sub_zero] at he3
      have : 0 < (δ ^ 16 / 10) * γ3 := by positivity
      linarith
    have hirr_out : (irregPairCount V χ (η_fn t) : ℝ) < γ2_fn t * (M : ℝ) ^ 2 := by
      have hm : (irregPairCount V χ (η_fn t) : ℝ) ≤ (irregPairCount V χ η_eff : ℝ) :=
        Nat.cast_le.mpr (irregPairCount_mono V χ hη_eff_pos.le (min_le_left _ _))
      exact lt_of_le_of_lt hm (lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    have hbad_out : badTriadWeight H V χ δ (η_fn t) < γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 :=
      lt_of_le_of_lt (badTriadWeight_mono H V χ δ hη_eff_pos.le (min_le_left _ _)) hbad_lt
    exact ⟨M, q, t, V, χ, le_rfl, le_rfl, hq, ht, le_rfl, hVcard, hVdisj, hχ_symm, by simp, hirr_out, hbad_out⟩
  | succ s ih =>
    intro M t hM ht
    let t1 := nextColorCount M t γ3
    have ht1 : 0 < t1 := nextColorCount_pos ht γ3
    have ht1_pos : (0 : ℝ) < (t1 : ℝ) := Nat.cast_pos.mpr ht1
    let η1 := min (η_fn t1) ((γ3 / (20 * (t1 : ℝ))) ^ 21 / 100)
    let γ2_1 := min (γ2_fn t1) (γ3 / 20)
    have hη1_pos : 0 < η1 := lt_min (hη_pos t1 ht1) (by positivity)
    have hγ2_1_pos : 0 < γ2_1 := lt_min (hγ2_pos t1 ht1) (by positivity)
    obtain ⟨M_mid_max, q_c4_min, _, hc4⟩ :=
      c4_regularity_lemma M hM γ2_1 η1 ((δ ^ 16 / 20) * γ3) ρ_v hγ2_1_pos hη1_pos (by positivity) hρv
    let M_cap := max M M_mid_max
    have hih_fam : ∀ k : Fin M_cap, ∃ (M_k t_k q_k : ℕ), 0 < q_k ∧
        ∀ {n q : ℕ} (H : Edges n), q_k ≤ q →
          ∀ (V : Fin (k.val + 1) → Finset (Fin n)) (χ : Fin n → Fin n → Fin t1),
            (∀ i, (V i).card = q) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
            (∀ x y, χ x y = χ y x) →
            (irregPairCount V χ η1 : ℝ) < γ2_1 * ((k.val + 1 : ℕ) : ℝ) ^ 2 →
            1 - (s : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ energy3 H V q χ →
            ∃ (M' q' t' : ℕ) (V' : Fin M' → Finset (Fin n)) (χ' : Fin n → Fin n → Fin t'),
              k.val + 1 ≤ M' ∧ M' ≤ M_k ∧ 0 < q' ∧ 0 < t' ∧ t' ≤ t_k ∧
              (∀ i, (V' i).card = q') ∧ (∀ i j, i ≠ j → Disjoint (V' i) (V' j)) ∧
              (∀ x y, χ' x y = χ' y x) ∧
              (1 - (s : ℝ) * ρ_v) * (((k.val + 1 : ℕ) : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) ∧
              (irregPairCount V' χ' (η_fn t') : ℝ) < γ2_fn t' * (M' : ℝ) ^ 2 ∧
              badTriadWeight H V' χ' δ (η_fn t') < γ3 * ((M' : ℝ) * (q' : ℝ)) ^ 3 :=
      fun k => ih (k.val + 1) t1 (Nat.succ_pos _) ht1
    let M_k_fn : Fin M_cap → ℕ := fun k => Classical.choose (hih_fam k)
    let t_k_fn : Fin M_cap → ℕ := fun k => Classical.choose (Classical.choose_spec (hih_fam k))
    let q_k_fn : Fin M_cap → ℕ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hih_fam k)))
    have hih_spec := fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hih_fam k)))
    let M_ih_max := Finset.univ.sup M_k_fn
    let t_ih_max := Finset.univ.sup t_k_fn
    let Q_ih := Finset.univ.sup q_k_fn
    let q_min := max q_c4_min (2 * M_cap * Q_ih + 1)
    have hq_min_pos : 0 < q_min := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
    refine ⟨max M M_ih_max, max t t_ih_max, q_min, hq_min_pos, fun {n q} H hq V χ hVcard hVdisj hχ_symm hirr he3 => ?_⟩
    have hq_pos : 0 < q := lt_of_lt_of_le hq_min_pos hq
    let η_eff := min (η_fn t) ((γ3 / (20 * (t : ℝ))) ^ 21 / 100)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hη_eff_pos : 0 < η_eff := lt_min (hη_pos t ht) (by positivity)
    by_cases hgood : badTriadWeight H V χ δ η_eff < γ3 * ((M : ℝ) * (q : ℝ)) ^ 3
    · have hirr_out : (irregPairCount V χ (η_fn t) : ℝ) < γ2_fn t * (M : ℝ) ^ 2 := by
        have hm : (irregPairCount V χ (η_fn t) : ℝ) ≤ (irregPairCount V χ η_eff : ℝ) :=
          Nat.cast_le.mpr (irregPairCount_mono V χ hη_eff_pos.le (min_le_left _ _))
        exact lt_of_le_of_lt hm (lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
      have hbad_out : badTriadWeight H V χ δ (η_fn t) < γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 :=
        lt_of_le_of_lt (badTriadWeight_mono H V χ δ hη_eff_pos.le (min_le_left _ _)) hgood
      have hvert : (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M : ℝ) * (q : ℝ) := by
        have : 0 ≤ ((s + 1 : ℕ) : ℝ) * ρ_v := by positivity
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) * (q : ℝ) by positivity]
      exact ⟨M, q, t, V, χ, le_rfl, le_max_left _ _, hq_pos, ht, le_max_left _ _,
        hVcard, hVdisj, hχ_symm, hvert, hirr_out, hbad_out⟩
    · push Not at hgood
      have hirr_γ3 : (irregPairCount V χ η_eff : ℝ) < (γ3 / 20) * (M : ℝ) ^ 2 :=
        lt_of_lt_of_le hirr (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      obtain ⟨χ1, hχ1_symm, he3_1⟩ := oct_pair_refinement_step hM hq_pos ht H V hVcard hVdisj χ hχ_symm
        δ γ3 η_eff hδ hγ3 hγ3_1 hη_eff_pos.le (min_le_right _ _) hirr_γ3 hgood
      obtain ⟨M1, q1, V1, hM_le_M1, hM1_le_mid, hq1_pos, hV1card, hV1disj, hvert1, he3_c4, hirr1⟩ :=
        hc4 H χ1 ((le_max_left _ _).trans hq) V hVcard hVdisj
      have hM1_pos : 0 < M1 := lt_of_lt_of_le hM hM_le_M1
      have hM1_le_cap : M1 ≤ M_cap := hM1_le_mid.trans (le_max_right _ _)
      let k : Fin M_cap := ⟨M1 - 1, by omega⟩
      have hk_eq : k.val + 1 = M1 := by dsimp only [k]; omega
      have hQ_le_q1 : Q_ih ≤ q1 := by
        have hq_ge : (2 : ℝ) * (M_cap : ℝ) * (Q_ih : ℝ) ≤ (q : ℝ) := by
          have : 2 * M_cap * Q_ih ≤ q := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hq)
          exact_mod_cast this
        have hM1_pos_r : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr hM1_pos
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
        have hM1_le_r : (M1 : ℝ) ≤ (M_cap : ℝ) := Nat.cast_le.mpr hM1_le_cap
        have hstep : (M1 : ℝ) * (Q_ih : ℝ) ≤ (M1 : ℝ) * (q1 : ℝ) := by
          calc (M1 : ℝ) * (Q_ih : ℝ) ≤ (M_cap : ℝ) * (Q_ih : ℝ) := mul_le_mul_of_nonneg_right hM1_le_r (Nat.cast_nonneg _)
            _ = (1 / 2 : ℝ) * (1 * (2 * (M_cap : ℝ) * (Q_ih : ℝ))) := by ring
            _ ≤ (1 - ρ_v) * ((M : ℝ) * (q : ℝ)) := by
                have h1 : (1 : ℝ) * (2 * (M_cap : ℝ) * (Q_ih : ℝ)) ≤ (M : ℝ) * (q : ℝ) :=
                  mul_le_mul hM_ge1 hq_ge (by positivity) (by positivity)
                exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
            _ ≤ (M1 : ℝ) * (q1 : ℝ) := hvert1
        exact Nat.cast_le.mp (le_of_mul_le_mul_left hstep hM1_pos_r)
      have hq1_ge : q_k_fn k ≤ q1 := (Finset.le_sup (f := q_k_fn) (Finset.mem_univ k)).trans hQ_le_q1
      have he3_ih : 1 - (s : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ energy3 H V1 q1 χ1 := by
        simp only [Nat.cast_add, Nat.cast_one] at he3; linarith
      let V1' : Fin (k.val + 1) → Finset (Fin n) := fun i => V1 (Fin.cast hk_eq i)
      have hV1'card : ∀ i, (V1' i).card = q1 := fun i => hV1card _
      have hV1'disj : ∀ i j, i ≠ j → Disjoint (V1' i) (V1' j) := fun i j hij =>
        hV1disj _ _ (fun h => hij (Fin.cast_injective hk_eq h))
      have hirr1' : (irregPairCount V1' χ1 η1 : ℝ) < γ2_1 * ((k.val + 1 : ℕ) : ℝ) ^ 2 := by
        have hcast : irregPairCount V1' χ1 η1 = irregPairCount V1 χ1 η1 := by
          classical
          unfold irregPairCount
          refine Finset.card_bij (fun p _ => (Fin.cast hk_eq p.1, Fin.cast hk_eq p.2)) ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, V1'] at hp ⊢
            exact ⟨fun h => hp.1 (Fin.cast_injective hk_eq h), hp.2⟩
          · intro p1 _ p2 _ h; exact Prod.ext (Fin.cast_injective hk_eq (congrArg Prod.fst h))
              (Fin.cast_injective hk_eq (congrArg Prod.snd h))
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨(Fin.cast hk_eq.symm p.1, Fin.cast hk_eq.symm p.2), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, V1', Fin.cast_cast, Fin.cast_eq_self]
            exact ⟨fun h => hp.1 (by have := congrArg (Fin.cast hk_eq) h; simpa using this), hp.2⟩
        rw [hcast, hk_eq]; exact hirr1
      have he3_ih' : 1 - (s : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ energy3 H V1' q1 χ1 := by
        have hEq : energy3 H V1' q1 χ1 = energy3 H V1 q1 χ1 := by
          unfold energy3
          have hden : (((k.val + 1 : ℕ) : ℝ) * (q1 : ℝ)) ^ 3 = ((M1 : ℝ) * (q1 : ℝ)) ^ 3 := by rw [hk_eq]
          rw [hden]; congr 1
          refine Finset.sum_bij (fun i _ => Fin.cast hk_eq i) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.cast_injective hk_eq h)
            (fun i _ => ⟨Fin.cast hk_eq.symm i, Finset.mem_univ _, by simp⟩) fun i _ => ?_
          refine Finset.sum_bij (fun j _ => Fin.cast hk_eq j) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.cast_injective hk_eq h)
            (fun j _ => ⟨Fin.cast hk_eq.symm j, Finset.mem_univ _, by simp⟩) fun j _ => ?_
          refine Finset.sum_bij (fun l _ => Fin.cast hk_eq l) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.cast_injective hk_eq h)
            (fun l _ => ⟨Fin.cast hk_eq.symm l, Finset.mem_univ _, by simp⟩) fun l _ => ?_
          have hne : (i ≠ j ∧ j ≠ l ∧ i ≠ l) ↔
              (Fin.cast hk_eq i ≠ Fin.cast hk_eq j ∧ Fin.cast hk_eq j ≠ Fin.cast hk_eq l ∧
               Fin.cast hk_eq i ≠ Fin.cast hk_eq l) := by
            simp only [ne_eq, (Fin.cast_injective hk_eq).eq_iff]
          simp only [V1', hne]
        rw [hEq]; exact he3_ih
      obtain ⟨M', q', t', V', χ', hk_le_M', hM'_le_k, hq'_pos, ht'_pos, ht'_le_k,
        hV'card, hV'disj, hχ'_symm, hvert_ih, hirr', hbad'⟩ :=
        (hih_spec k).2 H hq1_ge V1' χ1 hV1'card hV1'disj hχ1_symm hirr1' he3_ih'
      rw [hk_eq] at hk_le_M' hvert_ih
      have hvert_comb : (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ)) ≤ (M' : ℝ) * (q' : ℝ) := by
        have hMq_nn : 0 ≤ (M : ℝ) * (q : ℝ) := by positivity
        by_cases hneg : 1 - (s : ℝ) * ρ_v ≤ 0
        · have hneg1 : 1 - ((s + 1 : ℕ) : ℝ) * ρ_v ≤ 0 := by simp only [Nat.cast_add, Nat.cast_one]; linarith
          exact (mul_nonpos_of_nonpos_of_nonneg hneg1 hMq_nn).trans (by positivity)
        · push Not at hneg
          have hprod : 1 - ((s + 1 : ℕ) : ℝ) * ρ_v ≤ (1 - (s : ℝ) * ρ_v) * (1 - ρ_v) := by
            simp only [Nat.cast_add, Nat.cast_one]
            have : 0 ≤ (s : ℝ) * ρ_v * ρ_v := by positivity
            linarith
          calc (1 - ((s + 1 : ℕ) : ℝ) * ρ_v) * ((M : ℝ) * (q : ℝ))
              ≤ ((1 - (s : ℝ) * ρ_v) * (1 - ρ_v)) * ((M : ℝ) * (q : ℝ)) := mul_le_mul_of_nonneg_right hprod hMq_nn
            _ = (1 - (s : ℝ) * ρ_v) * ((1 - ρ_v) * ((M : ℝ) * (q : ℝ))) := by ring
            _ ≤ (1 - (s : ℝ) * ρ_v) * ((M1 : ℝ) * (q1 : ℝ)) := mul_le_mul_of_nonneg_left hvert1 hneg.le
            _ ≤ (M' : ℝ) * (q' : ℝ) := hvert_ih
      exact ⟨M', q', t', V', χ', hM_le_M1.trans hk_le_M',
        (hM'_le_k.trans (Finset.le_sup (f := M_k_fn) (Finset.mem_univ k))).trans (le_max_right _ _),
        hq'_pos, ht'_pos,
        (ht'_le_k.trans (Finset.le_sup (f := t_k_fn) (Finset.mem_univ k))).trans (le_max_right _ _),
        hV'card, hV'disj, hχ'_symm, hvert_comb, hirr', hbad'⟩

private lemma oct_regularity_lemma (M0 : ℕ) (hM0 : 0 < M0)
    (δ γ3 : ℝ) (hδ : 0 < δ) (hγ3 : 0 < γ3) (hγ3_1 : γ3 ≤ 1)
    (η_fn : ℕ → ℝ) (hη_pos : ∀ t, 0 < t → 0 < η_fn t)
    (γ2_fn : ℕ → ℝ) (hγ2_pos : ∀ t, 0 < t → 0 < γ2_fn t) :
    ∃ (M_max t_max n_min : ℕ), 0 < n_min ∧
      ∀ {n : ℕ} (H : Edges n), n_min ≤ n →
        ∃ (M q t : ℕ) (V : Fin M → Finset (Fin n)) (χ : Fin n → Fin n → Fin t),
          M0 ≤ M ∧ M ≤ M_max ∧ 0 < q ∧ 0 < t ∧ t ≤ t_max ∧
          (∀ i, (V i).card = q) ∧ (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
          (∀ x y, χ x y = χ y x) ∧
          (n : ℝ) / 2 ≤ (M : ℝ) * (q : ℝ) ∧
          (irregPairCount V χ (η_fn t) : ℝ) < γ2_fn t * (M : ℝ) ^ 2 ∧
          badTriadWeight H V χ δ (η_fn t) < γ3 * ((M : ℝ) * (q : ℝ)) ^ 3 := by
  let R3 : ℕ := Nat.ceil (20 / (δ ^ 16 * γ3)) + 1
  have hR3_pos : (0 : ℝ) < (R3 : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let ρ_v : ℝ := min (1 / 2) (1 / (4 * (R3 : ℝ)))
  have hρv_pos : 0 < ρ_v := lt_min (by norm_num) (by positivity)
  have hρv1 : ρ_v ≤ 1 / 2 := min_le_left _ _
  obtain ⟨M_max, t_max, q_min, hqmin_pos, hiter⟩ :=
    oct_reg_iter δ γ3 hδ hγ3 hγ3_1 η_fn hη_pos γ2_fn hγ2_pos ρ_v hρv_pos hρv1 R3 M0 1 hM0 Nat.zero_lt_one
  let n_min := max (4 * M0) (M0 * q_min)
  have hn_min_pos : 0 < n_min := lt_of_lt_of_le (Nat.mul_pos (by norm_num) hM0) (le_max_left _ _)
  refine ⟨M_max, t_max, n_min, hn_min_pos, fun {n} H hn => ?_⟩
  let q0 := n / M0
  have hq0_ge : q_min ≤ q0 := by
    rw [Nat.le_div_iff_mul_le hM0, mul_comm]; exact (le_max_right _ _).trans hn
  have hq0_pos : 0 < q0 := lt_of_lt_of_le hqmin_pos hq0_ge
  have hM0q0_le : M0 * q0 ≤ n := Nat.mul_div_le n M0
  have hM0q0_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (M0 : ℝ) * (q0 : ℝ) := by
    have hmod : n < M0 * q0 + M0 := by
      have h1 := Nat.div_add_mod n M0
      have h2 := Nat.mod_lt n hM0
      dsimp only [q0]; omega
    have h4 : 4 * M0 ≤ n := (le_max_left _ _).trans hn
    have hmod_r : (n : ℝ) ≤ (M0 : ℝ) * (q0 : ℝ) + (M0 : ℝ) := by exact_mod_cast hmod.le
    have h4_r : 4 * (M0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
    linarith
  let V0 : Fin M0 → Finset (Fin n) := fun i =>
    (Finset.univ : Finset (Fin q0)).map
      ⟨fun j => ⟨i.val * q0 + j.val, by
          have h1 : i.val * q0 + j.val < (i.val + 1) * q0 := by rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h1 ((Nat.mul_le_mul_right q0 i.isLt).trans hM0q0_le)⟩,
       fun j1 j2 h => Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hV0card : ∀ i, (V0 i).card = q0 := fun i => by simp [V0]
  have hV0disj : ∀ i1 i2, i1 ≠ i2 → Disjoint (V0 i1) (V0 i2) := by
    intro i1 i2 hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [V0, Finset.mem_map, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨j1, hj1⟩ := hx1; obtain ⟨j2, hj2⟩ := hx2
    have heq : i1.val * q0 + j1.val = i2.val * q0 + j2.val := congrArg Fin.val (hj1.trans hj2.symm)
    have hdiv : (q0 * i1.val + j1.val) / q0 = (q0 * i2.val + j2.val) / q0 := by
      rw [mul_comm q0, mul_comm q0]; exact congrArg (· / q0) heq
    rw [Nat.mul_add_div hq0_pos, Nat.mul_add_div hq0_pos,
      Nat.div_eq_of_lt j1.isLt, Nat.div_eq_of_lt j2.isLt, add_zero, add_zero] at hdiv
    exact hne (Fin.ext hdiv)
  let χ0 : Fin n → Fin n → Fin 1 := fun _ _ => 0
  have hirr0 : (irregPairCount V0 χ0 (min (η_fn 1) ((γ3 / (20 * ((1 : ℕ) : ℝ))) ^ 21 / 100)) : ℝ) <
      min (γ2_fn 1) (γ3 / 20) * (M0 : ℝ) ^ 2 := by
    have hzero : irregPairCount V0 χ0 (min (η_fn 1) ((γ3 / (20 * ((1 : ℕ) : ℝ))) ^ 21 / 100)) = 0 := by
      classical
      unfold irregPairCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨_, a, ha⟩
      apply ha; unfold IsC4Regular
      have ha0 : a = 0 := Fin.eq_zero a
      have hpi : ∀ x y, pairInd χ0 a x y = 1 := fun x y => by simp [pairInd, χ0, ha0]
      have hpd : pairDens χ0 a (V0 p.1) (V0 p.2) = 1 := by
        unfold pairDens; simp only [hpi, Finset.sum_const, nsmul_eq_mul, mul_one, hV0card]
        have hq0_r : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr hq0_pos
        exact div_self (by positivity)
      have hc4 : c4Sum (V0 p.1) (V0 p.2) (fun x y => pairInd χ0 a x y - pairDens χ0 a (V0 p.1) (V0 p.2)) = 0 := by
        unfold c4Sum; simp [hpi, hpd]
      rw [hc4]; positivity
    rw [hzero, Nat.cast_zero]
    have hγ2_pos1 : 0 < min (γ2_fn 1) (γ3 / 20) := lt_min (hγ2_pos 1 Nat.zero_lt_one) (by positivity)
    have hM0_r : (0 : ℝ) < (M0 : ℝ) := Nat.cast_pos.mpr hM0
    positivity
  have he3_0 : 1 - (R3 : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ energy3 H V0 q0 χ0 := by
    have h1 : 20 / (δ ^ 16 * γ3) ≤ (R3 : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have h2 : 20 ≤ (R3 : ℝ) * (δ ^ 16 * γ3) := (div_le_iff₀ (by positivity)).mp h1
    have h3 : 1 - (R3 : ℝ) * ((δ ^ 16 / 20) * γ3) ≤ 0 := by linarith
    exact h3.trans (energy3_nonneg H V0 q0 χ0)
  obtain ⟨M, q, t, V, χ, hM0_le, hM_le, hq_pos, ht_pos, ht_le, hVcard, hVdisj, hχ_symm, hvert, hirr, hbad⟩ :=
    hiter H hq0_ge V0 χ0 hV0card hV0disj (fun _ _ => rfl) hirr0 he3_0
  have hret : (n : ℝ) / 2 ≤ (M : ℝ) * (q : ℝ) := by
    have hRρ : (R3 : ℝ) * ρ_v ≤ 1 / 4 := by
      have h1 : ρ_v ≤ 1 / (4 * (R3 : ℝ)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hR3_pos.le
      rw [show (R3 : ℝ) * (1 / (4 * (R3 : ℝ))) = 1 / 4 by field_simp] at h2
      exact h2
    calc (n : ℝ) / 2 ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) * (n : ℝ)) := by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      _ ≤ (1 - (R3 : ℝ) * ρ_v) * ((M0 : ℝ) * (q0 : ℝ)) :=
          mul_le_mul (by linarith) hM0q0_ge (by positivity) (by linarith)
      _ ≤ (M : ℝ) * (q : ℝ) := hvert
  exact ⟨M, q, t, V, χ, hM0_le, hM_le, hq_pos, ht_pos, ht_le, hVcard, hVdisj, hχ_symm, hret, hirr, hbad⟩

/-!
### Section 1.4: 3-Graph Counting Lemma for Arbitrary Triple Systems
-/

private lemma sum_piFinset_sum {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : α → Finset γ) (B : β → Finset γ) (F : (α ⊕ β → γ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (Sum.elim A B), F x =
      ∑ a ∈ Fintype.piFinset A, ∑ b ∈ Fintype.piFinset B, F (Sum.elim a b) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Sum.elim p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro u; cases u with
    | inl a => exact hp.1 a
    | inr b => exact hp.2 b
  · intro p1 _ p2 _ heq
    exact Prod.ext (funext fun a => congrFun heq (Sum.inl a))
      (funext fun b => congrFun heq (Sum.inr b))
  · intro x hx; simp only [Fintype.mem_piFinset] at hx
    refine ⟨(fun a => x (Sum.inl a), fun b => x (Sum.inr b)), ?_, ?_⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun a => hx (Sum.inl a), fun b => hx (Sum.inr b)⟩
    · funext u; cases u <;> rfl

private lemma list_len_filter_add {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp] <;> omega

private lemma list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_map_pmap_eq {α β γ : Type*} {p : α → Prop} {l : List α}
    (hp : ∀ a ∈ l, p a) (f : ∀ a, p a → β) (g : β → γ) (k : α → γ)
    (h : ∀ a (ha : a ∈ l), g (f a (hp a ha)) = k a) :
    (l.pmap f hp).map g = l.map k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.pmap, List.map_cons, List.cons.injEq]
    exact ⟨h a (List.mem_cons_self ..), ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
      (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

private lemma list_prod_filter_mul_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    (l.map f).prod = ((l.filter p).map f).prod * ((l.filter fun a => !p a).map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih => cases hp : p a <;> simp [hp, ih] <;> ring

private lemma list_filter_beq_eq_singleton {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∈ l) : l.filter (fun a => decide (a = x)) = [x] := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp only [List.filter_cons, decide_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro y hy; simp only [decide_eq_true_eq]; intro h; subst h; exact hnd.1 hy
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hxt)
      simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hxt

private lemma list_prod_nonneg {α : Type*} {l : List α} {f : α → ℝ}
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hf a (List.mem_cons_self ..)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private lemma list_prod_le_one {α : Type*} {l : List α} {f : α → ℝ}
    (h0 : ∀ a ∈ l, 0 ≤ f a) (h1 : ∀ a ∈ l, f a ≤ 1) : (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_one₀ (h1 a (List.mem_cons_self ..))
      (list_prod_nonneg fun b hb => h0 b (List.mem_cons_of_mem _ hb))
      (ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb)) (fun b hb => h1 b (List.mem_cons_of_mem _ hb)))

private lemma list_prod_idem {α : Type*} {l : List α} {f : α → ℝ}
    (hf : ∀ a ∈ l, f a * f a = f a) : (l.map f).prod * (l.map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    calc (f a * (t.map f).prod) * (f a * (t.map f).prod)
        = (f a * f a) * ((t.map f).prod * (t.map f).prod) := by ring
      _ = f a * (t.map f).prod := by
          rw [hf a (List.mem_cons_self ..), ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]

private lemma fin_triple_eq_of_mem {m : ℕ} {a b c x y z : Fin m}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) :
    a = x ∧ b = y ∧ c = z := by
  have hav : a.val < b.val := hab; have hbv : b.val < c.val := hbc
  have hxv : x.val < y.val := hxy; have hyv : y.val < z.val := hyz
  have h1 : x.val ≤ a.val := by rcases ha with rfl | rfl | rfl <;> omega
  have h2 : c.val ≤ z.val := by rcases hc with rfl | rfl | rfl <;> omega
  have ha' : a = x := by
    rcases ha with rfl | rfl | rfl
    · rfl
    · exfalso; rcases hb with rfl | rfl | rfl <;> omega
    · exfalso; omega
  have hc' : c = z := by
    rcases hc with rfl | rfl | rfl
    · exfalso; omega
    · exfalso; rcases hb with rfl | rfl | rfl <;> omega
    · rfl
  have hb' : b = y := by rcases hb with rfl | rfl | rfl <;> first | rfl | (exfalso; subst ha'; subst hc'; omega)
  exact ⟨ha', hb', hc'⟩

private lemma c4_count_lift {m n t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (η : ℝ) (hη : 0 ≤ η)
    (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (π : ι → Fin m) (E : List (ι × ι))
    (hE_lt : ∀ e ∈ E, π e.1 < π e.2) (hE_nd : E.Nodup)
    (hE_mem : ∀ e ∈ E, (π e.1, π e.2) ∈ S2) :
    |∑ x ∈ Fintype.piFinset (fun u : ι => V (π u)),
        (E.map fun e => pairInd χ (col (π e.1) (π e.2)) (x e.1) (x e.2)).prod -
      (E.map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod *
        ∏ u : ι, ((V (π u)).card : ℝ)| ≤
      (E.length : ℝ) * η * ∏ u : ι, ((V (π u)).card : ℝ) := by
  have hne : ∀ e ∈ E, e.1 ≠ e.2 := fun e he h => ne_of_lt (hE_lt e he) (congrArg π h)
  have hpw : E.Pairwise (fun e1 e2 => ¬(e1.1 = e2.1 ∧ e1.2 = e2.2) ∧ ¬(e1.1 = e2.2 ∧ e1.2 = e2.1)) := by
    refine (List.nodup_iff_pairwise_ne.mp hE_nd).imp_of_mem fun {e1 e2} h1 h2 hne12 =>
      ⟨fun h => hne12 (Prod.ext h.1 h.2), fun h => ?_⟩
    have hlt1 := hE_lt e1 h1; have hlt2 := hE_lt e2 h2
    rw [h.1, h.2] at hlt1; exact lt_asymm hlt1 hlt2
  exact c4_counting_sum (fun u : ι => V (π u)) E hne hpw
    (fun e x y => pairInd χ (col (π e.1) (π e.2)) x y)
    (fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))) η hη
    (fun e _ x _ y _ => by
      rw [abs_of_nonneg (pairInd_nonneg _ _ _ _)]; exact pairInd_le_one _ _ _ _)
    (fun e _ => by
      rw [abs_of_nonneg (pairDens_nonneg _ _ _ _)]; exact pairDens_le_one _ _ _ _)
    (fun e he => hS2_reg (π e.1, π e.2) (hE_mem e he))

private lemma oct_three_cs {ω α β γ : Type*}
    [DecidableEq ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (WW : Finset ω) (X : Finset α) (Y : Finset β) (Z : Finset γ)
    (gW : ω → ℝ) (gA : ω → α → ℝ) (gB : ω → β → ℝ) (gC : ω → γ → ℝ)
    (pA : α → β → ℝ) (pB : β → γ → ℝ) (pC : α → γ → ℝ)
    (u : ω → α → β → ℝ) (v : ω → β → γ → ℝ) (r : ω → α → γ → ℝ) (f : α → β → γ → ℝ)
    (hgW0 : ∀ w, 0 ≤ gW w) (hgW2 : ∀ w, gW w * gW w = gW w)
    (hgA0 : ∀ w x, 0 ≤ gA w x) (hgA2 : ∀ w x, gA w x * gA w x = gA w x)
    (hgB0 : ∀ w y, 0 ≤ gB w y) (hgB2 : ∀ w y, gB w y * gB w y = gB w y)
    (hgC0 : ∀ w z, 0 ≤ gC w z) (hgC2 : ∀ w z, gC w z * gC w z = gC w z)
    (hpA0 : ∀ x y, 0 ≤ pA x y) (hpA2 : ∀ x y, pA x y * pA x y = pA x y)
    (hpB0 : ∀ y z, 0 ≤ pB y z) (hpB2 : ∀ y z, pB y z * pB y z = pB y z)
    (hpC0 : ∀ x z, 0 ≤ pC x z) (hpC2 : ∀ x z, pC x z * pC x z = pC x z)
    (hu : ∀ w x y, |u w x y| ≤ 1) (hv : ∀ w y z, |v w y z| ≤ 1) (hr : ∀ w x z, |r w x z| ≤ 1)
    (hfA : ∀ x y z, pA x y * f x y z = f x y z)
    (hfB : ∀ x y z, pB y z * f x y z = f x y z)
    (hfC : ∀ x y z, pC x z * f x y z = f x y z) :
    (∑ w ∈ WW, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
        gW w * gA w x * gB w y * gC w z * u w x y * v w y z * r w x z * f x y z) ^ 8 ≤
      (∑ w ∈ WW, ∑ x ∈ X, ∑ y ∈ Y, gW w * gA w x * gB w y * pA x y) ^ 4 *
      (∑ w ∈ WW, ∑ y ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
        gW w * gB w y * gC w z0 * gC w z1 * pB y z0 * pB y z1) ^ 2 *
      (∑ w ∈ WW, ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
        gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pC x0 z0 * pC x0 z1 * pC x1 z0 * pC x1 z1) *
      (∑ x0 ∈ X, ∑ x1 ∈ X, ∑ y0 ∈ Y, ∑ y1 ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
        (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
        (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
         f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1)) := by
  let Δ := ∑ w ∈ WW, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z,
    gW w * gA w x * gB w y * gC w z * u w x y * v w y z * r w x z * f x y z
  let E1 := ∑ w ∈ WW, ∑ x ∈ X, ∑ y ∈ Y, gW w * gA w x * gB w y * pA x y
  let S1 := ∑ w ∈ WW, ∑ x ∈ X, ∑ y ∈ Y, gW w * gA w x * gB w y *
    (∑ z ∈ Z, gC w z * v w y z * r w x z * f x y z) ^ 2
  let E2 := ∑ w ∈ WW, ∑ y ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
    gW w * gB w y * gC w z0 * gC w z1 * pB y z0 * pB y z1
  let S2c := ∑ w ∈ WW, ∑ y ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z, gW w * gB w y * gC w z0 * gC w z1 *
    (∑ x ∈ X, gA w x * r w x z0 * r w x z1 * f x y z0 * f x y z1) ^ 2
  let E3c := ∑ w ∈ WW, ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
    gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pC x0 z0 * pC x0 z1 * pC x1 z0 * pC x1 z1
  let I3 := ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ y0 ∈ Y, ∑ y1 ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
    (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
    (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
     f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1)
  have hsq_le1 : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 ≤ 1 := fun t ht => by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2; simpa [sq_abs] using this
  have hstep1 : Δ ^ 2 ≤ E1 * S1 := by
    let T1 := WW ×ˢ (X ×ˢ Y)
    let a1 : ω × α × β → ℝ := fun q => gW q.1 * gA q.1 q.2.1 * gB q.1 q.2.2 * pA q.2.1 q.2.2 * u q.1 q.2.1 q.2.2
    let b1 : ω × α × β → ℝ := fun q => gW q.1 * gA q.1 q.2.1 * gB q.1 q.2.2 *
      ∑ z ∈ Z, gC q.1 z * v q.1 q.2.2 z * r q.1 q.2.1 z * f q.2.1 q.2.2 z
    have hΔ_eq : Δ = ∑ q ∈ T1, a1 q * b1 q := by
      simp only [T1, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [a1, b1]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      calc gW w * gA w x * gB w y * gC w z * u w x y * v w y z * r w x z * f x y z
          = (gW w * gW w) * (gA w x * gA w x) * (gB w y * gB w y) * gC w z *
            u w x y * v w y z * r w x z * (pA x y * f x y z) := by rw [hgW2, hgA2, hgB2, hfA]
        _ = _ := by ring
    have ha1_le : ∑ q ∈ T1, (a1 q) ^ 2 ≤ E1 := by
      simp only [T1, E1, Finset.sum_product]
      refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h1 : (a1 (w, x, y)) ^ 2 = (gW w * gA w x * gB w y * pA x y) * (u w x y) ^ 2 := by
        dsimp only [a1]
        calc _ = (gW w * gW w) * (gA w x * gA w x) * (gB w y * gB w y) * (pA x y * pA x y) * (u w x y) ^ 2 := by ring
          _ = _ := by rw [hgW2, hgA2, hgB2, hpA2]
      rw [h1]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgA0 w x)) (hgB0 w y)) (hpA0 x y))
        (hsq_le1 _ (hu w x y))
    have hb1_eq : ∑ q ∈ T1, (b1 q) ^ 2 = S1 := by
      simp only [T1, S1, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [b1]
      calc _ = (gW w * gW w) * (gA w x * gA w x) * (gB w y * gB w y) *
            (∑ z ∈ Z, gC w z * v w y z * r w x z * f x y z) ^ 2 := by ring
        _ = _ := by rw [hgW2, hgA2, hgB2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T1 a1 b1
    rw [← hΔ_eq, hb1_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right ha1_le (by rw [← hb1_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hstep2 : S1 ^ 2 ≤ E2 * S2c := by
    let T2 := WW ×ˢ (Y ×ˢ (Z ×ˢ Z))
    let a2 : ω × β × γ × γ → ℝ := fun q =>
      gW q.1 * gB q.1 q.2.1 * gC q.1 q.2.2.1 * gC q.1 q.2.2.2 *
      pB q.2.1 q.2.2.1 * pB q.2.1 q.2.2.2 * v q.1 q.2.1 q.2.2.1 * v q.1 q.2.1 q.2.2.2
    let b2 : ω × β × γ × γ → ℝ := fun q =>
      gW q.1 * gB q.1 q.2.1 * gC q.1 q.2.2.1 * gC q.1 q.2.2.2 *
      ∑ x ∈ X, gA q.1 x * r q.1 x q.2.2.1 * r q.1 x q.2.2.2 * f x q.2.1 q.2.2.1 * f x q.2.1 q.2.2.2
    have hS1_eq : S1 = ∑ q ∈ T2, a2 q * b2 q := by
      simp only [T2, Finset.sum_product]; dsimp only [S1]
      refine Finset.sum_congr rfl fun w _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hexp : ∀ x ∈ X, gW w * gA w x * gB w y * (∑ z ∈ Z, gC w z * v w y z * r w x z * f x y z) ^ 2 =
          ∑ z0 ∈ Z, ∑ z1 ∈ Z, a2 (w, y, z0, z1) *
            (gW w * gB w y * gC w z0 * gC w z1 * (gA w x * r w x z0 * r w x z1 * f x y z0 * f x y z1)) := by
        intro x _; rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z0 _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z1 _ => ?_; dsimp only [a2]
        calc gW w * gA w x * gB w y * (gC w z0 * v w y z0 * r w x z0 * f x y z0 *
              (gC w z1 * v w y z1 * r w x z1 * f x y z1))
            = (gW w * gW w) * (gB w y * gB w y) * (gC w z0 * gC w z0) * (gC w z1 * gC w z1) *
              gA w x * v w y z0 * v w y z1 * r w x z0 * r w x z1 *
              (pB y z0 * f x y z0) * (pB y z1 * f x y z1) := by rw [hgW2, hgB2, hgC2, hgC2, hfB, hfB]; ring
          _ = _ := by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z1 _ => ?_; dsimp only [b2]; rw [← Finset.mul_sum, ← Finset.mul_sum]
    have ha2_le : ∑ q ∈ T2, (a2 q) ^ 2 ≤ E2 := by
      simp only [T2, E2, Finset.sum_product]
      refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum fun z0 _ => Finset.sum_le_sum fun z1 _ => ?_
      have h1 : (a2 (w, y, z0, z1)) ^ 2 =
          (gW w * gB w y * gC w z0 * gC w z1 * pB y z0 * pB y z1) * ((v w y z0) ^ 2 * (v w y z1) ^ 2) := by
        dsimp only [a2]
        calc _ = (gW w * gW w) * (gB w y * gB w y) * (gC w z0 * gC w z0) * (gC w z1 * gC w z1) *
              (pB y z0 * pB y z0) * (pB y z1 * pB y z1) * ((v w y z0) ^ 2 * (v w y z1) ^ 2) := by ring
          _ = _ := by rw [hgW2, hgB2, hgC2, hgC2, hpB2, hpB2]
      rw [h1]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgB0 w y))
          (hgC0 w z0)) (hgC0 w z1)) (hpB0 y z0)) (hpB0 y z1))
        (mul_le_one₀ (hsq_le1 _ (hv w y z0)) (sq_nonneg _) (hsq_le1 _ (hv w y z1)))
    have hb2_eq : ∑ q ∈ T2, (b2 q) ^ 2 = S2c := by
      simp only [T2, S2c, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
      dsimp only [b2]
      calc _ = (gW w * gW w) * (gB w y * gB w y) * (gC w z0 * gC w z0) * (gC w z1 * gC w z1) *
            (∑ x ∈ X, gA w x * r w x z0 * r w x z1 * f x y z0 * f x y z1) ^ 2 := by ring
        _ = _ := by rw [hgW2, hgB2, hgC2, hgC2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T2 a2 b2
    rw [← hS1_eq, hb2_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right ha2_le (by rw [← hb2_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hstep3 : S2c ^ 2 ≤ E3c * I3 := by
    let T3 := WW ×ˢ (X ×ˢ (X ×ˢ (Z ×ˢ Z)))
    let a3 : ω × α × α × γ × γ → ℝ := fun q =>
      gW q.1 * gA q.1 q.2.1 * gA q.1 q.2.2.1 * gC q.1 q.2.2.2.1 * gC q.1 q.2.2.2.2 *
      pC q.2.1 q.2.2.2.1 * pC q.2.1 q.2.2.2.2 * pC q.2.2.1 q.2.2.2.1 * pC q.2.2.1 q.2.2.2.2 *
      (r q.1 q.2.1 q.2.2.2.1 * r q.1 q.2.1 q.2.2.2.2 * r q.1 q.2.2.1 q.2.2.2.1 * r q.1 q.2.2.1 q.2.2.2.2)
    let b3 : ω × α × α × γ × γ → ℝ := fun q =>
      gW q.1 * gA q.1 q.2.1 * gA q.1 q.2.2.1 * gC q.1 q.2.2.2.1 * gC q.1 q.2.2.2.2 *
      ∑ y ∈ Y, gB q.1 y * f q.2.1 y q.2.2.2.1 * f q.2.1 y q.2.2.2.2 *
        f q.2.2.1 y q.2.2.2.1 * f q.2.2.1 y q.2.2.2.2
    have hS2c_eq : S2c = ∑ q ∈ T3, a3 q * b3 q := by
      simp only [T3, Finset.sum_product]; dsimp only [S2c]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hexp : ∀ y ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z, gW w * gB w y * gC w z0 * gC w z1 *
            (∑ x ∈ X, gA w x * r w x z0 * r w x z1 * f x y z0 * f x y z1) ^ 2 =
          ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ z0 ∈ Z, ∑ z1 ∈ Z, a3 (w, x0, x1, z0, z1) *
            (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
              (gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1)) := by
        intro y _
        have h1 : ∀ z0 ∈ Z, ∀ z1 ∈ Z,
            gW w * gB w y * gC w z0 * gC w z1 * (∑ x ∈ X, gA w x * r w x z0 * r w x z1 * f x y z0 * f x y z1) ^ 2 =
            ∑ x0 ∈ X, ∑ x1 ∈ X, a3 (w, x0, x1, z0, z1) *
              (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
                (gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1)) := by
          intro z0 _ z1 _; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x0 _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x1 _ => ?_; dsimp only [a3]
          calc gW w * gB w y * gC w z0 * gC w z1 *
                (gA w x0 * r w x0 z0 * r w x0 z1 * f x0 y z0 * f x0 y z1 *
                  (gA w x1 * r w x1 z0 * r w x1 z1 * f x1 y z0 * f x1 y z1))
              = (gW w * gW w) * (gA w x0 * gA w x0) * (gA w x1 * gA w x1) *
                (gC w z0 * gC w z0) * (gC w z1 * gC w z1) * gB w y *
                (r w x0 z0 * r w x0 z1 * r w x1 z0 * r w x1 z1) *
                (pC x0 z0 * f x0 y z0) * (pC x0 z1 * f x0 y z1) *
                (pC x1 z0 * f x1 y z0) * (pC x1 z1 * f x1 y z1) := by
                  rw [hgW2, hgA2, hgA2, hgC2, hgC2, hfC, hfC, hfC, hfC]; ring
            _ = _ := by ring
        have h2 : ∀ z0 ∈ Z, ∑ z1 ∈ Z, ∑ x0 ∈ X, ∑ x1 ∈ X, a3 (w, x0, x1, z0, z1) *
              (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
                (gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1)) =
            ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ z1 ∈ Z, a3 (w, x0, x1, z0, z1) *
              (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
                (gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1)) := by
          intro z0 _; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl fun z0 hz0 => Finset.sum_congr rfl fun z1 hz1 => h1 z0 hz0 z1 hz1,
            Finset.sum_congr rfl h2, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z1 _ => ?_; dsimp only [b3]; rw [← Finset.mul_sum, ← Finset.mul_sum]
    have ha3_le : ∑ q ∈ T3, (a3 q) ^ 2 ≤ E3c := by
      simp only [T3, E3c, Finset.sum_product]
      refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
        Finset.sum_le_sum fun z0 _ => Finset.sum_le_sum fun z1 _ => ?_
      have h1 : (a3 (w, x0, x1, z0, z1)) ^ 2 =
          (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pC x0 z0 * pC x0 z1 * pC x1 z0 * pC x1 z1) *
          (((r w x0 z0) ^ 2 * (r w x0 z1) ^ 2) * ((r w x1 z0) ^ 2 * (r w x1 z1) ^ 2)) := by
        dsimp only [a3]
        calc _ = (gW w * gW w) * (gA w x0 * gA w x0) * (gA w x1 * gA w x1) *
              (gC w z0 * gC w z0) * (gC w z1 * gC w z1) *
              (pC x0 z0 * pC x0 z0) * (pC x0 z1 * pC x0 z1) *
              (pC x1 z0 * pC x1 z0) * (pC x1 z1 * pC x1 z1) *
              (((r w x0 z0) ^ 2 * (r w x0 z1) ^ 2) * ((r w x1 z0) ^ 2 * (r w x1 z1) ^ 2)) := by ring
          _ = _ := by rw [hgW2, hgA2, hgA2, hgC2, hgC2, hpC2, hpC2, hpC2, hpC2]
      rw [h1]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hgW0 w) (hgA0 w x0)) (hgA0 w x1)) (hgC0 w z0)) (hgC0 w z1))
          (hpC0 x0 z0)) (hpC0 x0 z1)) (hpC0 x1 z0)) (hpC0 x1 z1))
        (mul_le_one₀ (mul_le_one₀ (hsq_le1 _ (hr w x0 z0)) (sq_nonneg _) (hsq_le1 _ (hr w x0 z1)))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_le_one₀ (hsq_le1 _ (hr w x1 z0)) (sq_nonneg _) (hsq_le1 _ (hr w x1 z1))))
    have hb3_eq : ∑ q ∈ T3, (b3 q) ^ 2 = I3 := by
      simp only [T3, Finset.sum_product]
      have hterm : ∀ w ∈ WW, ∀ x0 ∈ X, ∀ x1 ∈ X, ∀ z0 ∈ Z, ∀ z1 ∈ Z,
          (b3 (w, x0, x1, z0, z1)) ^ 2 =
          ∑ y0 ∈ Y, ∑ y1 ∈ Y,
            (gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
            (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
             f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) := by
        intro w _ x0 _ x1 _ z0 _ z1 _; dsimp only [b3]
        have hsq' : (gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
              ∑ y ∈ Y, gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1) ^ 2 =
            gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
              (∑ y ∈ Y, gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1) ^ 2 := by
          calc _ = (gW w * gW w) * (gA w x0 * gA w x0) * (gA w x1 * gA w x1) *
                (gC w z0 * gC w z0) * (gC w z1 * gC w z1) *
                (∑ y ∈ Y, gB w y * f x0 y z0 * f x0 y z1 * f x1 y z0 * f x1 y z1) ^ 2 := by ring
            _ = _ := by rw [hgW2, hgA2, hgA2, hgC2, hgC2]
        rw [hsq', sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y0 _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y1 _ => by ring
      have hL : (∑ w ∈ WW, ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ z0 ∈ Z, ∑ z1 ∈ Z, (b3 (w, x0, x1, z0, z1)) ^ 2) =
          ∑ w ∈ WW, ∑ x0 ∈ X, ∑ x1 ∈ X, ∑ y0 ∈ Y, ∑ y1 ∈ Y, ∑ z0 ∈ Z, ∑ z1 ∈ Z,
            (gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
            (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
             f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) := by
        refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun x0 hx0 => Finset.sum_congr rfl fun x1 hx1 => ?_
        have h1 : ∀ z0 ∈ Z, ∑ z1 ∈ Z, (b3 (w, x0, x1, z0, z1)) ^ 2 =
            ∑ y0 ∈ Y, ∑ y1 ∈ Y, ∑ z1 ∈ Z,
              (gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
              (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
               f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) := by
          intro z0 hz0
          rw [Finset.sum_congr rfl fun z1 hz1 => hterm w hw x0 hx0 x1 hx1 z0 hz0 z1 hz1, Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y1 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z1 _ => ?_; rw [← Finset.sum_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T3 a3 b3
    rw [← hS2c_eq, hb3_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right ha3_le (by rw [← hb3_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgA0 w x)) (hgB0 w y)) (hpA0 x y)
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun z0 _ => Finset.sum_nonneg fun z1 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgW0 w) (hgB0 w y))
        (hgC0 w z0)) (hgC0 w z1)) (hpB0 y z0)) (hpB0 y z1)
  have h1 : Δ ^ 8 ≤ (E1 * S1) ^ 4 := by
    rw [show Δ ^ 8 = (Δ ^ 2) ^ 4 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) hstep1 4
  have h2 : (E1 * S1) ^ 4 ≤ E1 ^ 4 * (E2 * S2c) ^ 2 := by
    rw [mul_pow, show S1 ^ 4 = (S1 ^ 2) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hstep2 2) (pow_nonneg hE1_nn 4)
  have h3 : E1 ^ 4 * (E2 * S2c) ^ 2 ≤ E1 ^ 4 * E2 ^ 2 * E3c * I3 := by
    rw [mul_pow, show E1 ^ 4 * E2 ^ 2 * E3c * I3 = E1 ^ 4 * (E2 ^ 2 * (E3c * I3)) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep3 (pow_nonneg hE2_nn 2)) (pow_nonneg hE1_nn 4)
  exact h1.trans (h2.trans h3)

private noncomputable def blowGW {m n t : ℕ} (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (i0 j0 k0 : Fin m) (SW : List (Fin m × Fin m)) (w : {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0} → Fin n) : ℝ :=
  (SW.map fun e => if h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 then
    if h2 : e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0 then pairInd χ (col e.1 e.2) (w ⟨e.1, h1⟩) (w ⟨e.2, h2⟩) else 0 else 0).prod

private noncomputable def blowGArm {m n t : ℕ} (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (i0 j0 k0 : Fin m) (L : List (Fin m × Fin m)) (w : {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0} → Fin n) (val : Fin n) : ℝ :=
  (L.map fun e => if h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 then pairInd χ (col e.1 e.2) (w ⟨e.1, h1⟩) val
    else if h2 : e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0 then pairInd χ (col e.1 e.2) val (w ⟨e.2, h2⟩) else 0).prod

/-- Unified 2-graph blowup counter on `W ⊕ Fin r` (and its doubled `(W ⊕ W) ⊕ Fin r` version),
    replacing all 5 separate `c4_counting_sum` calls in `oct_counting_single_step`. -/
private lemma c4_count_W_blowup {m n t r : ℕ}
    (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (hS2_lt : ∀ e ∈ S2, e.1 < e.2)
    (η : ℝ) (hη : 0 ≤ η) (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (i0 j0 k0 : Fin m)
    (SW : List (Fin m × Fin m)) (hSW_nd : SW.Nodup)
    (hSW : ∀ e ∈ SW, e ∈ S2 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0)
    (tgt : Fin r → Fin m) (htgt : ∀ u, tgt u = i0 ∨ tgt u = j0 ∨ tgt u = k0)
    (S_arm : Fin r → List (Fin m × Fin m)) (hSarm_nd : ∀ u, (S_arm u).Nodup)
    (hSarm : ∀ u, ∀ e ∈ S_arm u, e ∈ S2 ∧
      ((e.1 = tgt u ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨
       (e.2 = tgt u ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (extra : List (Fin r × Fin r)) (hex_nd : extra.Nodup)
    (hex_mem : ∀ p ∈ extra, (tgt p.1, tgt p.2) ∈ S2) :
    let W := {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0}
    let WW := Fintype.piFinset (fun w : W => V w.1)
    let BR := Fintype.piFinset (fun u : Fin r => V (tgt u))
    let gW := blowGW χ col i0 j0 k0 SW
    let gArm : (u : Fin r) → (W → Fin n) → Fin n → ℝ := fun u => blowGArm χ col i0 j0 k0 (S_arm u)
    let DW := (SW.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Darm := ∏ u : Fin r, ((S_arm u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Dex := (extra.map fun p => pairDens χ (col (tgt p.1) (tgt p.2)) (V (tgt p.1)) (V (tgt p.2))).prod
    let VW := ∏ u : W, ((V u.1).card : ℝ)
    let VR := ∏ u : Fin r, ((V (tgt u)).card : ℝ)
    let Ltot : ℕ := SW.length + (∑ u : Fin r, (S_arm u).length) + extra.length
    (|∑ b ∈ BR, (∑ w ∈ WW, gW w * ∏ u : Fin r, gArm u w (b u)) *
        (extra.map fun p => pairInd χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod -
      DW * Darm * Dex * (VW * VR)| ≤ (Ltot : ℝ) * η * (VW * VR)) ∧
    (extra = [] →
      ∑ b ∈ BR, (∑ w ∈ WW, gW w * ∏ u : Fin r, gArm u w (b u)) ^ 2 ≤
        ((DW * Darm) ^ 2 + 2 * (Ltot : ℝ) * η) * (VW ^ 2 * VR)) := by
  classical
  intro W WW BR gW gArm DW Darm Dex VW VR Ltot
  let π : W ⊕ Fin r → Fin m := Sum.elim Subtype.val tgt
  let mkW : Fin m → Option W := fun v => if h : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0 then some ⟨v, h⟩ else none
  let E_W : List ((W ⊕ Fin r) × (W ⊕ Fin r)) :=
    SW.pmap (fun e he => (Sum.inl ⟨e.1, (hSW e he).2.1, (hSW e he).2.2.1, (hSW e he).2.2.2.1⟩,
      Sum.inl ⟨e.2, (hSW e he).2.2.2.2.1, (hSW e he).2.2.2.2.2.1, (hSW e he).2.2.2.2.2.2⟩)) (fun _ h => h)
  let E_arm : Fin r → List ((W ⊕ Fin r) × (W ⊕ Fin r)) := fun u =>
    (S_arm u).pmap (fun e he =>
      if h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 then (Sum.inl ⟨e.1, h1⟩, Sum.inr u)
      else (Sum.inr u, Sum.inl ⟨e.2, by
        rcases (hSarm u e he).2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h h1⟩)) (fun _ h => h)
  let E_ex : List ((W ⊕ Fin r) × (W ⊕ Fin r)) := extra.map fun p => (Sum.inr p.1, Sum.inr p.2)
  let E_arms : List ((W ⊕ Fin r) × (W ⊕ Fin r)) := (List.finRange r).flatMap E_arm
  let E_all : List ((W ⊕ Fin r) × (W ⊕ Fin r)) := E_W ++ E_arms ++ E_ex
  have hEW_proj : ∀ p ∈ E_W, (π p.1, π p.2) ∈ S2 ∧ (∃ w, p.1 = Sum.inl w) ∧ (∃ w, p.2 = Sum.inl w) := by
    intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp hp
    exact ⟨(hSW e he).1, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hEarm_proj : ∀ u, ∀ p ∈ E_arm u, (π p.1, π p.2) ∈ S2 ∧
      ((p.1 = Sum.inr u ∧ ∃ w, p.2 = Sum.inl w) ∨ (p.2 = Sum.inr u ∧ ∃ w, p.1 = Sum.inl w)) := by
    intro u p hp; obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp hp
    have htu := htgt u
    split_ifs with h1
    · have h2 : e.2 = tgt u := by rcases (hSarm u e he).2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h1 (by rw [h]; tauto); exact h
      exact ⟨by simpa [π, ← h2] using (hSarm u e he).1, Or.inr ⟨rfl, _, rfl⟩⟩
    · have h2 : e.1 = tgt u := by rcases (hSarm u e he).2 with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h1 (by tauto)
      exact ⟨by simpa [π, ← h2] using (hSarm u e he).1, Or.inl ⟨rfl, _, rfl⟩⟩
  have hEex_proj : ∀ p ∈ E_ex, (π p.1, π p.2) ∈ S2 ∧ (∃ u, p.1 = Sum.inr u) ∧ (∃ u, p.2 = Sum.inr u) := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨hex_mem q hq, ⟨q.1, rfl⟩, ⟨q.2, rfl⟩⟩
  have hEall_mem : ∀ p ∈ E_all, (π p.1, π p.2) ∈ S2 := by
    intro p hp; simp only [E_all, E_arms, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hp
    rcases hp with (h | ⟨u, h⟩) | h
    · exact (hEW_proj p h).1
    · exact (hEarm_proj u p h).1
    · exact (hEex_proj p h).1
  have hEW_nd : E_W.Nodup := by
    refine List.Nodup.pmap (fun e1 h1 e2 h2 heq => ?_) hSW_nd
    exact Prod.ext (congrArg (fun p : (W ⊕ Fin r) × (W ⊕ Fin r) => π p.1) heq)
      (congrArg (fun p : (W ⊕ Fin r) × (W ⊕ Fin r) => π p.2) heq)
  have hEarm_nd : ∀ u, (E_arm u).Nodup := fun u => by
    have htu := htgt u
    refine List.Nodup.pmap (fun e1 h1 e2 h2 heq => ?_) (hSarm_nd u)
    have hπ1 : ∀ (e : Fin m × Fin m) (he : e ∈ S_arm u),
        π (if h : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 then (Sum.inl (⟨e.1, h⟩ : W), Sum.inr u)
          else (Sum.inr u, Sum.inl (⟨e.2, by rcases (hSarm u e he).2 with ⟨_, h'⟩ | ⟨_, h'⟩; exact h'; exact absurd h' h⟩ : W))).1 = e.1 ∧
        π (if h : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 then (Sum.inl (⟨e.1, h⟩ : W), Sum.inr u)
          else (Sum.inr u, Sum.inl (⟨e.2, by rcases (hSarm u e he).2 with ⟨_, h'⟩ | ⟨_, h'⟩; exact h'; exact absurd h' h⟩ : W))).2 = e.2 := by
      intro e he; split_ifs with h
      · rcases (hSarm u e he).2 with ⟨he1, _⟩ | ⟨he2, _⟩
        · exact absurd h (by rw [he1]; tauto)
        · exact ⟨rfl, he2.symm⟩
      · rcases (hSarm u e he).2 with ⟨he1, _⟩ | ⟨_, h'⟩
        · exact ⟨he1.symm, rfl⟩
        · exact absurd h' h
    have hf := congrArg (fun p : (W ⊕ Fin r) × (W ⊕ Fin r) => π p.1) heq
    have hs := congrArg (fun p : (W ⊕ Fin r) × (W ⊕ Fin r) => π p.2) heq
    rw [(hπ1 e1 h1).1, (hπ1 e2 h2).1] at hf; rw [(hπ1 e1 h1).2, (hπ1 e2 h2).2] at hs
    exact Prod.ext hf hs
  have hEarms_nd : E_arms.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => hEarm_nd u, (List.nodup_finRange r).imp fun {u1 u2} hne p hp1 hp2 => ?_⟩
    rcases (hEarm_proj u1 p hp1).2 with ⟨h1, _, hw1⟩ | ⟨h1, _, hw1⟩ <;>
      rcases (hEarm_proj u2 p hp2).2 with ⟨h2, _, hw2⟩ | ⟨h2, _, hw2⟩
    · exact hne (Sum.inr.inj (h1.symm.trans h2))
    · exact nomatch (h1.symm.trans hw2)
    · exact nomatch (h2.symm.trans hw1)
    · exact hne (Sum.inr.inj (h1.symm.trans h2))
  have hEex_nd : E_ex.Nodup := hex_nd.map fun p1 p2 h =>
    Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
  have hEall_nd : E_all.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hEW_nd, hEarms_nd, ?_⟩, hEex_nd, ?_⟩
    · intro p hp1 q hp2 hpq; subst hpq
      obtain ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hEW_proj p hp1
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hp2
      rcases (hEarm_proj u p hu).2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact nomatch (h1.symm.trans h)
      · exact nomatch (h2.symm.trans h)
    · intro p hp1 q hp2 hpq; subst hpq
      obtain ⟨_, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hEex_proj p hp2
      rcases List.mem_append.mp hp1 with h | h
      · obtain ⟨_, ⟨_, hw⟩, _⟩ := hEW_proj p h; exact nomatch (hw.symm.trans h1)
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
        rcases (hEarm_proj u p hu).2 with ⟨_, _, hw⟩ | ⟨_, _, hw⟩
        · exact nomatch (hw.symm.trans h2)
        · exact nomatch (hw.symm.trans h1)
  have hEall_len : E_all.length = Ltot := by
    simp only [E_all, E_W, E_arms, E_arm, E_ex, Ltot, List.length_append, List.length_pmap,
      List.length_map, List.length_flatMap]
    congr 2
  have hEall_dens : (E_all.map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod =
      DW * Darm * Dex := by
    simp only [E_all, List.map_append, List.prod_append]
    have hW : (E_W.map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod = DW := by
      dsimp only [E_W, DW]; congr 1
      exact list_map_pmap_eq _ _ _ _ fun _ _ => rfl
    have hA : (E_arms.map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod = Darm := by
      dsimp only [E_arms, Darm]
      rw [List.map_flatMap, list_prod_flatMap]
      have h1 : ∀ u : Fin r, ((E_arm u).map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod =
          ((S_arm u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod := fun u => by
        have htu := htgt u
        dsimp only [E_arm]; congr 1
        refine list_map_pmap_eq _ _ _ _ fun e he => ?_
        split_ifs with h1
        · rcases (hSarm u e he).2 with ⟨he1, _⟩ | ⟨he2, _⟩; exact absurd h1 (by rw [he1]; tauto); simp [π, ← he2]
        · rcases (hSarm u e he).2 with ⟨he1, _⟩ | ⟨_, h'⟩; simp [π, ← he1]; exact absurd h' h1
      simp only [h1]
      exact (Fin.prod_univ_def _).symm
    have hX : (E_ex.map fun e => pairDens χ (col (π e.1) (π e.2)) (V (π e.1)) (V (π e.2))).prod = Dex := by
      simp [E_ex, Dex, π, Function.comp_def]
    rw [hW, hA, hX]
  have hEall_eval : ∀ (w : W → Fin n) (b : Fin r → Fin n),
      (E_all.map fun e => pairInd χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod =
      gW w * (∏ u : Fin r, gArm u w (b u)) *
        (extra.map fun p => pairInd χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod := by
    intro w b
    simp only [E_all, List.map_append, List.prod_append]
    have hW : (E_W.map fun e => pairInd χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod = gW w := by
      dsimp only [E_W, gW, blowGW]; congr 1
      refine list_map_pmap_eq _ _ _ _ fun e he => ?_
      have m := hSW e he
      have h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 := ⟨m.2.1, m.2.2.1, m.2.2.2.1⟩
      have h2 : e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0 := ⟨m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩
      simp [π, h1, h2]
    have hA : (E_arms.map fun e => pairInd χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod =
        ∏ u : Fin r, gArm u w (b u) := by
      dsimp only [E_arms]
      rw [List.map_flatMap, list_prod_flatMap]
      have h1 : ∀ u : Fin r, ((E_arm u).map fun e => pairInd χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod =
          gArm u w (b u) := fun u => by
        have htu := htgt u
        dsimp only [E_arm, gArm, blowGArm]; congr 1
        refine list_map_pmap_eq _ _ _ _ fun e he => ?_
        by_cases h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0
        · rw [dif_pos h1, dif_pos h1]
          rcases (hSarm u e he).2 with ⟨he1, _⟩ | ⟨he2, _⟩
          · exact absurd h1 (by rw [he1]; tauto)
          · simp [π, ← he2]
        · rcases (hSarm u e he).2 with ⟨he1, h2⟩ | ⟨_, h'⟩
          · rw [dif_neg h1, dif_neg h1, dif_pos h2]; simp [π, ← he1]
          · exact absurd h' h1
      simp only [h1]
      exact (Fin.prod_univ_def _).symm
    have hX : (E_ex.map fun e => pairInd χ (col (π e.1) (π e.2)) (Sum.elim w b e.1) (Sum.elim w b e.2)).prod =
        (extra.map fun p => pairInd χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod := by
      simp [E_ex, π, Function.comp_def]
    rw [hW, hA, hX]
  constructor
  · have hcnt := c4_count_lift V χ col S2 η hη hS2_reg π E_all
      (fun e he => hS2_lt _ (hEall_mem e he)) hEall_nd hEall_mem
    have hcard : (∏ u : W ⊕ Fin r, ((V (π u)).card : ℝ)) = VW * VR := by
      rw [Fintype.prod_sum_type]; rfl
    have hdom : (fun u : W ⊕ Fin r => V (π u)) = Sum.elim (fun w : W => V w.1) (fun u : Fin r => V (tgt u)) := by
      funext u; cases u <;> rfl
    have hsum : (∑ x ∈ Fintype.piFinset (fun u : W ⊕ Fin r => V (π u)),
          (E_all.map fun e => pairInd χ (col (π e.1) (π e.2)) (x e.1) (x e.2)).prod) =
        ∑ b ∈ BR, (∑ w ∈ WW, gW w * ∏ u : Fin r, gArm u w (b u)) *
          (extra.map fun p => pairInd χ (col (tgt p.1) (tgt p.2)) (b p.1) (b p.2)).prod := by
      rw [hdom, sum_piFinset_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => hEall_eval w b
    rwa [hsum, hEall_dens, hcard, hEall_len] at hcnt
  · intro hex_nil
    let π2 : (W ⊕ W) ⊕ Fin r → Fin m := Sum.elim (Sum.elim Subtype.val Subtype.val) tgt
    let embL : W ⊕ Fin r → (W ⊕ W) ⊕ Fin r := Sum.map Sum.inl id
    let embR : W ⊕ Fin r → (W ⊕ W) ⊕ Fin r := Sum.map Sum.inr id
    have hπL : ∀ u, π2 (embL u) = π u := fun u => by cases u <;> rfl
    have hπR : ∀ u, π2 (embR u) = π u := fun u => by cases u <;> rfl
    let E2 := (E_all.map fun e => (embL e.1, embL e.2)) ++ (E_all.map fun e => (embR e.1, embR e.2))
    have hEall_hasW : ∀ p ∈ E_all, (∃ w, p.1 = Sum.inl w) ∨ (∃ w, p.2 = Sum.inl w) := by
      intro p hp; simp only [E_all, E_ex, hex_nil, List.map_nil, List.append_nil, List.mem_append, E_arms,
        List.mem_flatMap, List.mem_finRange, true_and] at hp
      rcases hp with h | ⟨u, h⟩
      · exact Or.inl (hEW_proj p h).2.1
      · rcases (hEarm_proj u p h).2 with ⟨_, w⟩ | ⟨_, w⟩; exact Or.inr w; exact Or.inl w
    have hE2_nd : E2.Nodup := by
      have hinjL : Function.Injective (fun e : (W ⊕ Fin r) × (W ⊕ Fin r) => (embL e.1, embL e.2)) := fun e1 e2 h =>
        Prod.ext (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩ (congrArg Prod.fst h))
          (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩ (congrArg Prod.snd h))
      have hinjR : Function.Injective (fun e : (W ⊕ Fin r) × (W ⊕ Fin r) => (embR e.1, embR e.2)) := fun e1 e2 h =>
        Prod.ext (Sum.map_injective.mpr ⟨Sum.inr_injective, Function.injective_id⟩ (congrArg Prod.fst h))
          (Sum.map_injective.mpr ⟨Sum.inr_injective, Function.injective_id⟩ (congrArg Prod.snd h))
      refine List.nodup_append.mpr ⟨hEall_nd.map hinjL, hEall_nd.map hinjR, fun p hp1 q hp2 hpq => ?_⟩
      subst hpq
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨e2, _, heq⟩ := List.mem_map.mp hp2
      rcases hEall_hasW e1 he1 with ⟨w, hw⟩ | ⟨w, hw⟩
      · have h1 := congrArg Prod.fst heq; rw [hw] at h1
        cases h2 : e2.1 with
        | inl _ => rw [h2] at h1; exact nomatch (Sum.inl.inj h1)
        | inr _ => rw [h2] at h1; exact nomatch h1
      · have h1 := congrArg Prod.snd heq; rw [hw] at h1
        cases h2 : e2.2 with
        | inl _ => rw [h2] at h1; exact nomatch (Sum.inl.inj h1)
        | inr _ => rw [h2] at h1; exact nomatch h1
    have hE2_mem : ∀ e ∈ E2, (π2 e.1, π2 e.2) ∈ S2 := by
      intro e he; rcases List.mem_append.mp he with h | h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h; rw [hπL, hπL]; exact hEall_mem e' he'
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h; rw [hπR, hπR]; exact hEall_mem e' he'
    have hcnt := c4_count_lift V χ col S2 η hη hS2_reg π2 E2
      (fun e he => hS2_lt _ (hE2_mem e he)) hE2_nd hE2_mem
    have hcard : (∏ u : (W ⊕ W) ⊕ Fin r, ((V (π2 u)).card : ℝ)) = VW ^ 2 * VR := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; dsimp only [π2, VW, VR]; simp [sq]
    have hdens : (E2.map fun e => pairDens χ (col (π2 e.1) (π2 e.2)) (V (π2 e.1)) (V (π2 e.2))).prod =
        (DW * Darm) ^ 2 := by
      simp only [E2, List.map_append, List.map_map, List.prod_append, Function.comp_def, hπL, hπR]
      rw [hEall_dens]; simp [Dex, hex_nil, sq]
    have hsum : (∑ x ∈ Fintype.piFinset (fun u : (W ⊕ W) ⊕ Fin r => V (π2 u)),
          (E2.map fun e => pairInd χ (col (π2 e.1) (π2 e.2)) (x e.1) (x e.2)).prod) =
        ∑ b ∈ BR, (∑ w ∈ WW, gW w * ∏ u : Fin r, gArm u w (b u)) ^ 2 := by
      have hdom : (fun u : (W ⊕ W) ⊕ Fin r => V (π2 u)) =
          Sum.elim (Sum.elim (fun w : W => V w.1) (fun w : W => V w.1)) (fun u : Fin r => V (tgt u)) := by
        funext u; cases u with | inl u' => cases u' <;> rfl | inr _ => rfl
      rw [hdom, sum_piFinset_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_piFinset_sum]
      have hpt : ∀ w1 ∈ WW, ∀ w2 ∈ WW,
          (E2.map fun e => pairInd χ (col (π2 e.1) (π2 e.2))
            (Sum.elim (Sum.elim w1 w2) b e.1) (Sum.elim (Sum.elim w1 w2) b e.2)).prod =
          (gW w1 * ∏ u : Fin r, gArm u w1 (b u)) * (gW w2 * ∏ u : Fin r, gArm u w2 (b u)) := by
        intro w1 _ w2 _
        simp only [E2, List.map_append, List.map_map, List.prod_append, Function.comp_def, hπL, hπR]
        have hL1 : ∀ u, Sum.elim (Sum.elim w1 w2) b (embL u) = Sum.elim w1 b u := fun u => by cases u <;> rfl
        have hR1 : ∀ u, Sum.elim (Sum.elim w1 w2) b (embR u) = Sum.elim w2 b u := fun u => by cases u <;> rfl
        simp only [hL1, hR1, hEall_eval, hex_nil, List.map_nil, List.prod_nil, mul_one]
      rw [Finset.sum_congr rfl fun w1 hw1 => Finset.sum_congr rfl fun w2 hw2 => hpt w1 hw1 w2 hw2]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hlen : (E2.length : ℝ) = 2 * (Ltot : ℝ) := by
      have : E2.length = 2 * Ltot := by simp [E2, hEall_len]; omega
      exact_mod_cast this
    rw [hsum, hdens, hcard, hlen] at hcnt
    linarith [(abs_le.mp hcnt).2]

private lemma oct_step_E_bounds {m n t : ℕ}
    (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (hS2_lt : ∀ e ∈ S2, e.1 < e.2)
    (η : ℝ) (hη : 0 ≤ η) (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (i0 j0 k0 : Fin m)
    (SW Sa Sb Sc : List (Fin m × Fin m))
    (hnd_SW : SW.Nodup) (hnd_Sa : Sa.Nodup) (hnd_Sb : Sb.Nodup) (hnd_Sc : Sc.Nodup)
    (hSW_ok : ∀ e ∈ SW, e ∈ S2 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0)
    (hSa_ok : ∀ e ∈ Sa, e ∈ S2 ∧ ((e.1 = i0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = i0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hSb_ok : ∀ e ∈ Sb, e ∈ S2 ∧ ((e.1 = j0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = j0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hSc_ok : ∀ e ∈ Sc, e ∈ S2 ∧ ((e.1 = k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = k0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hlen_sum : SW.length + Sa.length + Sb.length + Sc.length ≤ S2.length)
    (hij_S2 : (i0, j0) ∈ S2) (hjk_S2 : (j0, k0) ∈ S2) (hik_S2 : (i0, k0) ∈ S2) :
    let W := {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0}
    let WW := Fintype.piFinset (fun w : W => V w.1)
    let gW := blowGW χ col i0 j0 k0 SW
    let gA := blowGArm χ col i0 j0 k0 Sa; let gB := blowGArm χ col i0 j0 k0 Sb; let gC := blowGArm χ col i0 j0 k0 Sc
    let DW := (SW.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Da := (Sa.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Db := (Sb.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Dc := (Sc.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let dab := pairDens χ (col i0 j0) (V i0) (V j0)
    let dbc := pairDens χ (col j0 k0) (V j0) (V k0)
    let dac := pairDens χ (col i0 k0) (V i0) (V k0)
    let VW : ℝ := ∏ u : W, ((V u.1).card : ℝ)
    let Xc : ℝ := ((V i0).card : ℝ); let Yc : ℝ := ((V j0).card : ℝ); let Zc : ℝ := ((V k0).card : ℝ)
    ((∑ w ∈ WW, ∑ x ∈ V i0, ∑ y ∈ V j0, gW w * gA w x * gB w y * pairInd χ (col i0 j0) x y) ≤
      (DW * Da * Db * dab + ((S2.length : ℝ) + 1) * η) * (VW * Xc * Yc)) ∧
    ((∑ w ∈ WW, ∑ y ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
        gW w * gB w y * gC w z0 * gC w z1 * pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1) ≤
      (DW * Db * Dc ^ 2 * dbc ^ 2 + 2 * ((S2.length : ℝ) + 1) * η) * (VW * Yc * Zc ^ 2)) ∧
    ((∑ w ∈ WW, ∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
        gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
        pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1) ≤
      (DW * Da ^ 2 * Dc ^ 2 * dac ^ 4 + 4 * ((S2.length : ℝ) + 1) * η) * (VW * Xc ^ 2 * Zc ^ 2)) := by
  classical
  intro W WW gW gA gB gC DW Da Db Dc dab dbc dac VW Xc Yc Zc
  have hVW0 : 0 ≤ VW := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hXc0 : 0 ≤ Xc := Nat.cast_nonneg _; have hYc0 : 0 ≤ Yc := Nat.cast_nonneg _; have hZc0 : 0 ≤ Zc := Nat.cast_nonneg _
  have hfold : Fintype.piFinset (fun w : W => V w.1) = WW := rfl
  have hgW_f : blowGW χ col i0 j0 k0 SW = gW := rfl
  have hDW_f : (SW.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod = DW := rfl
  have hVW_f : (∏ u : W, ((V u.1).card : ℝ)) = VW := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hbl := (c4_count_W_blowup V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
      ![i0, j0] (fun u => by fin_cases u; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      ![Sa, Sb] (fun u => by fin_cases u; exact hnd_Sa; exact hnd_Sb)
      (fun u => by fin_cases u; exact hSa_ok; exact hSb_ok)
      [(0, 1)] (by simp) (by simp; exact hij_S2)).1
    have hsum : (∑ b2 ∈ Fintype.piFinset (fun u : Fin 2 => V (![i0, j0] u)),
          (∑ w ∈ WW, gW w * ∏ u : Fin 2, blowGArm χ col i0 j0 k0 (![Sa, Sb] u) w (b2 u)) *
            ([(0, 1)].map fun p : Fin 2 × Fin 2 => pairInd χ (col (![i0, j0] p.1) (![i0, j0] p.2)) (b2 p.1) (b2 p.2)).prod) =
        ∑ w ∈ WW, ∑ x ∈ V i0, ∑ y ∈ V j0, gW w * gA w x * gB w y * pairInd χ (col i0 j0) x y := by
      have hbij : (∑ b2 ∈ Fintype.piFinset (fun u : Fin 2 => V (![i0, j0] u)),
            (∑ w ∈ WW, gW w * ∏ u : Fin 2, blowGArm χ col i0 j0 k0 (![Sa, Sb] u) w (b2 u)) *
              ([(0, 1)].map fun p : Fin 2 × Fin 2 => pairInd χ (col (![i0, j0] p.1) (![i0, j0] p.2)) (b2 p.1) (b2 p.2)).prod) =
          ∑ p ∈ V i0 ×ˢ V j0, (∑ w ∈ WW, gW w * gA w p.1 * gB w p.2) * pairInd χ (col i0 j0) p.1 p.2 := by
        refine Finset.sum_bij (fun b2 _ => (b2 0, b2 1))
          (fun b2 hb2 => by simp only [Fintype.mem_piFinset, Finset.mem_product] at hb2 ⊢; exact ⟨hb2 0, hb2 1⟩)
          (fun _ _ _ _ h => funext fun u => by fin_cases u; exact congrArg Prod.fst h; exact congrArg Prod.snd h)
          (fun ⟨x, y⟩ hp => ⟨![x, y], by simp only [Finset.mem_product] at hp; simp only [Fintype.mem_piFinset]; intro u; fin_cases u <;> simp [hp], rfl⟩)
          (fun b2 _ => by simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one]; congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [gA, gB]; ring)
      rw [hbij, Finset.sum_product]; simp_rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    have hVR : (∏ u : Fin 2, ((V (![i0, j0] u)).card : ℝ)) = Xc * Yc := by simp [Fin.prod_univ_two, Xc, Yc]
    have hDa' : (∏ u : Fin 2, ((![Sa, Sb] u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) = Da * Db := by
      simp [Fin.prod_univ_two, Da, Db]
    have hDex : ([(0, 1)].map fun p : Fin 2 × Fin 2 => pairDens χ (col (![i0, j0] p.1) (![i0, j0] p.2)) (V (![i0, j0] p.1)) (V (![i0, j0] p.2))).prod = dab := by
      simp [dab]
    have hL : ((SW.length + ∑ u : Fin 2, (![Sa, Sb] u).length + ([(0, 1)] : List (Fin 2 × Fin 2)).length : ℕ) : ℝ) ≤ (S2.length : ℝ) + 1 := by
      have : SW.length + (∑ u : Fin 2, (![Sa, Sb] u).length) + 1 ≤ S2.length + 1 := by simp [Fin.sum_univ_two]; omega
      exact_mod_cast this
    dsimp only at hbl; rw [hfold, hgW_f, hDW_f, hVW_f, hsum, hVR, hDa', hDex] at hbl
    have hup := (abs_le.mp hbl).2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg hVW0 (mul_nonneg hXc0 hYc0))
    have h1 : (DW * Da * Db * dab + ((S2.length : ℝ) + 1) * η) * (VW * Xc * Yc) =
        DW * (Da * Db) * dab * (VW * (Xc * Yc)) + ((S2.length : ℝ) + 1) * η * (VW * (Xc * Yc)) := by ring
    linarith
  · have hbl := (c4_count_W_blowup V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
      ![j0, k0, k0] (fun u => by fin_cases u; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inr (Or.inr rfl))
      ![Sb, Sc, Sc] (fun u => by fin_cases u; exact hnd_Sb; exact hnd_Sc; exact hnd_Sc)
      (fun u => by fin_cases u; exact hSb_ok; exact hSc_ok; exact hSc_ok)
      [(0, 1), (0, 2)] (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> exact hjk_S2)).1
    have hsum : (∑ b3 ∈ Fintype.piFinset (fun u : Fin 3 => V (![j0, k0, k0] u)),
          (∑ w ∈ WW, gW w * ∏ u : Fin 3, blowGArm χ col i0 j0 k0 (![Sb, Sc, Sc] u) w (b3 u)) *
            ([(0, 1), (0, 2)].map fun p : Fin 3 × Fin 3 => pairInd χ (col (![j0, k0, k0] p.1) (![j0, k0, k0] p.2)) (b3 p.1) (b3 p.2)).prod) =
        ∑ w ∈ WW, ∑ y ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
          gW w * gB w y * gC w z0 * gC w z1 * pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1 := by
      have hbij : (∑ b3 ∈ Fintype.piFinset (fun u : Fin 3 => V (![j0, k0, k0] u)),
            (∑ w ∈ WW, gW w * ∏ u : Fin 3, blowGArm χ col i0 j0 k0 (![Sb, Sc, Sc] u) w (b3 u)) *
              ([(0, 1), (0, 2)].map fun p : Fin 3 × Fin 3 => pairInd χ (col (![j0, k0, k0] p.1) (![j0, k0, k0] p.2)) (b3 p.1) (b3 p.2)).prod) =
          ∑ p ∈ V j0 ×ˢ (V k0 ×ˢ V k0),
          (∑ w ∈ WW, gW w * gB w p.1 * gC w p.2.1 * gC w p.2.2) * (pairInd χ (col j0 k0) p.1 p.2.1 * pairInd χ (col j0 k0) p.1 p.2.2) := by
        refine Finset.sum_bij (fun b3 _ => (b3 0, b3 1, b3 2))
          (fun b3 hb3 => by simp only [Fintype.mem_piFinset, Finset.mem_product] at hb3 ⊢; exact ⟨hb3 0, hb3 1, hb3 2⟩)
          (fun _ _ _ _ h => funext fun u => by fin_cases u; exact congrArg Prod.fst h; exact congrArg (fun q => q.2.1) h; exact congrArg (fun q => q.2.2) h)
          (fun ⟨y, z0, z1⟩ hp => ⟨![y, z0, z1], by simp only [Finset.mem_product] at hp; simp only [Fintype.mem_piFinset]; intro u; fin_cases u <;> simp [hp], rfl⟩)
          (fun b3 _ => by
            simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [gB, gC]; ring)
      rw [hbij]; simp only [Finset.sum_product]
      have h1 : ∀ y ∈ V j0, ∀ z0 ∈ V k0, ∀ z1 ∈ V k0,
          (∑ w ∈ WW, gW w * gB w y * gC w z0 * gC w z1) * (pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1) =
          ∑ w ∈ WW, gW w * gB w y * gC w z0 * gC w z1 * pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1 :=
        fun _ _ _ _ _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z0 hz0 => Finset.sum_congr rfl fun z1 hz1 => h1 y hy z0 hz0 z1 hz1]
      have h2 : ∀ y ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0, ∑ w ∈ WW, gW w * gB w y * gC w z0 * gC w z1 * pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1 =
          ∑ w ∈ WW, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0, gW w * gB w y * gC w z0 * gC w z1 * pairInd χ (col j0 k0) y z0 * pairInd χ (col j0 k0) y z1 :=
        fun _ _ => by rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    have hVR : (∏ u : Fin 3, ((V (![j0, k0, k0] u)).card : ℝ)) = Yc * Zc ^ 2 := by simp [Fin.prod_univ_three, Yc, Zc]; ring
    have hDa' : (∏ u : Fin 3, ((![Sb, Sc, Sc] u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) = Db * Dc ^ 2 := by
      simp [Fin.prod_univ_three, Db, Dc]; ring
    have hDex : ([(0, 1), (0, 2)].map fun p : Fin 3 × Fin 3 => pairDens χ (col (![j0, k0, k0] p.1) (![j0, k0, k0] p.2)) (V (![j0, k0, k0] p.1)) (V (![j0, k0, k0] p.2))).prod = dbc ^ 2 := by
      simp [dbc, sq]
    have hL : ((SW.length + ∑ u : Fin 3, (![Sb, Sc, Sc] u).length + ([(0, 1), (0, 2)] : List (Fin 3 × Fin 3)).length : ℕ) : ℝ) ≤ 2 * ((S2.length : ℝ) + 1) := by
      have : SW.length + (∑ u : Fin 3, (![Sb, Sc, Sc] u).length) + 2 ≤ 2 * (S2.length + 1) := by simp [Fin.sum_univ_three]; omega
      exact_mod_cast this
    dsimp only at hbl; rw [hfold, hgW_f, hDW_f, hVW_f, hsum, hVR, hDa', hDex] at hbl
    have hup := (abs_le.mp hbl).2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg hVW0 (mul_nonneg hYc0 (sq_nonneg Zc)))
    have h1 : (DW * Db * Dc ^ 2 * dbc ^ 2 + 2 * ((S2.length : ℝ) + 1) * η) * (VW * Yc * Zc ^ 2) =
        DW * (Db * Dc ^ 2) * dbc ^ 2 * (VW * (Yc * Zc ^ 2)) + 2 * ((S2.length : ℝ) + 1) * η * (VW * (Yc * Zc ^ 2)) := by ring
    linarith
  · have hbl := (c4_count_W_blowup V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
      ![i0, i0, k0, k0] (fun u => by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr (Or.inr rfl))
      ![Sa, Sa, Sc, Sc]
      (fun u => by fin_cases u <;> first | exact hnd_Sa | exact hnd_Sc)
      (fun u => by fin_cases u <;> first | exact hSa_ok | exact hSc_ok)
      [(0, 2), (0, 3), (1, 2), (1, 3)] (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact hik_S2)).1
    have hsum : (∑ b4 ∈ Fintype.piFinset (fun u : Fin 4 => V (![i0, i0, k0, k0] u)),
          (∑ w ∈ WW, gW w * ∏ u : Fin 4, blowGArm χ col i0 j0 k0 (![Sa, Sa, Sc, Sc] u) w (b4 u)) *
            ([(0, 2), (0, 3), (1, 2), (1, 3)].map fun p : Fin 4 × Fin 4 =>
              pairInd χ (col (![i0, i0, k0, k0] p.1) (![i0, i0, k0, k0] p.2)) (b4 p.1) (b4 p.2)).prod) =
        ∑ w ∈ WW, ∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
          gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
          pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 := by
      have hbij : (∑ b4 ∈ Fintype.piFinset (fun u : Fin 4 => V (![i0, i0, k0, k0] u)),
            (∑ w ∈ WW, gW w * ∏ u : Fin 4, blowGArm χ col i0 j0 k0 (![Sa, Sa, Sc, Sc] u) w (b4 u)) *
              ([(0, 2), (0, 3), (1, 2), (1, 3)].map fun p : Fin 4 × Fin 4 =>
                pairInd χ (col (![i0, i0, k0, k0] p.1) (![i0, i0, k0, k0] p.2)) (b4 p.1) (b4 p.2)).prod) =
          ∑ p ∈ V i0 ×ˢ (V i0 ×ˢ (V k0 ×ˢ V k0)),
          (∑ w ∈ WW, gW w * gA w p.1 * gA w p.2.1 * gC w p.2.2.1 * gC w p.2.2.2) *
          (pairInd χ (col i0 k0) p.1 p.2.2.1 * pairInd χ (col i0 k0) p.1 p.2.2.2 * pairInd χ (col i0 k0) p.2.1 p.2.2.1 * pairInd χ (col i0 k0) p.2.1 p.2.2.2) := by
        refine Finset.sum_bij (fun b4 _ => (b4 0, b4 1, b4 2, b4 3))
          (fun b4 hb4 => by simp only [Fintype.mem_piFinset, Finset.mem_product] at hb4 ⊢; exact ⟨hb4 0, hb4 1, hb4 2, hb4 3⟩)
          (fun _ _ _ _ h => funext fun u => by
            fin_cases u; exact congrArg Prod.fst h; exact congrArg (fun q => q.2.1) h
            exact congrArg (fun q => q.2.2.1) h; exact congrArg (fun q => q.2.2.2) h)
          (fun ⟨x0, x1, z0, z1⟩ hp => ⟨![x0, x1, z0, z1], by simp only [Finset.mem_product] at hp; simp only [Fintype.mem_piFinset]; intro u; fin_cases u <;> simp [hp], rfl⟩)
          (fun b4 _ => by
            simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons,
              show (![Sa, Sa, Sc, Sc] : Fin 4 → List (Fin m × Fin m)) 3 = Sc from rfl,
              show (![i0, i0, k0, k0] : Fin 4 → Fin m) 3 = k0 from rfl,
              List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            have hr : (∑ w ∈ WW, gW w * (gA w (b4 0) * gA w (b4 1) * gC w (b4 2) * gC w (b4 3))) =
                ∑ w ∈ WW, gW w * gA w (b4 0) * gA w (b4 1) * gC w (b4 2) * gC w (b4 3) :=
              Finset.sum_congr rfl fun _ _ => by ring
            dsimp only [gA, gC] at hr ⊢; rw [hr]; ring)
      rw [hbij]; simp only [Finset.sum_product]
      have h1 : ∀ x0 ∈ V i0, ∀ x1 ∈ V i0, ∀ z0 ∈ V k0, ∀ z1 ∈ V k0,
          (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1) *
            (pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1) =
          ∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 *
            pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 :=
        fun _ _ _ _ _ _ _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl fun x0 hx0 => Finset.sum_congr rfl fun x1 hx1 =>
        Finset.sum_congr rfl fun z0 hz0 => Finset.sum_congr rfl fun z1 hz1 => h1 x0 hx0 x1 hx1 z0 hz0 z1 hz1]
      have h2 : ∀ x0 ∈ V i0, ∀ x1 ∈ V i0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0, ∑ w ∈ WW,
            gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 =
          ∑ w ∈ WW, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
            gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 :=
        fun _ _ _ _ => by rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      have h3 : ∀ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ w ∈ WW, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
            gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 =
          ∑ w ∈ WW, ∑ x1 ∈ V i0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
            gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pairInd χ (col i0 k0) x0 z0 * pairInd χ (col i0 k0) x0 z1 * pairInd χ (col i0 k0) x1 z0 * pairInd χ (col i0 k0) x1 z1 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun x0 hx0 => Finset.sum_congr rfl fun x1 hx1 => h2 x0 hx0 x1 hx1,
          Finset.sum_congr rfl h3, Finset.sum_comm]
    have hVR : (∏ u : Fin 4, ((V (![i0, i0, k0, k0] u)).card : ℝ)) = Xc ^ 2 * Zc ^ 2 := by simp [Fin.prod_univ_four, Xc, Zc]; ring
    have hDa' : (∏ u : Fin 4, ((![Sa, Sa, Sc, Sc] u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) = Da ^ 2 * Dc ^ 2 := by
      simp [Fin.prod_univ_four, Da, Dc]; ring
    have hDex : ([(0, 2), (0, 3), (1, 2), (1, 3)].map fun p : Fin 4 × Fin 4 =>
        pairDens χ (col (![i0, i0, k0, k0] p.1) (![i0, i0, k0, k0] p.2)) (V (![i0, i0, k0, k0] p.1)) (V (![i0, i0, k0, k0] p.2))).prod = dac ^ 4 := by
      simp [dac]; ring
    have hL : ((SW.length + ∑ u : Fin 4, (![Sa, Sa, Sc, Sc] u).length + ([(0, 2), (0, 3), (1, 2), (1, 3)] : List (Fin 4 × Fin 4)).length : ℕ) : ℝ) ≤ 4 * ((S2.length : ℝ) + 1) := by
      have : SW.length + (∑ u : Fin 4, (![Sa, Sa, Sc, Sc] u).length) + 4 ≤ 4 * (S2.length + 1) := by simp [Fin.sum_univ_four]; omega
      exact_mod_cast this
    dsimp only at hbl; rw [hfold, hgW_f, hDW_f, hVW_f, hsum, hVR, hDa', hDex] at hbl
    have hup := (abs_le.mp hbl).2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hη) (mul_nonneg hVW0 (mul_nonneg (sq_nonneg Xc) (sq_nonneg Zc)))
    have h1 : (DW * Da ^ 2 * Dc ^ 2 * dac ^ 4 + 4 * ((S2.length : ℝ) + 1) * η) * (VW * Xc ^ 2 * Zc ^ 2) =
        DW * (Da ^ 2 * Dc ^ 2) * dac ^ 4 * (VW * (Xc ^ 2 * Zc ^ 2)) + 4 * ((S2.length : ℝ) + 1) * η * (VW * (Xc ^ 2 * Zc ^ 2)) := by ring
    linarith

private lemma oct_step_I3_bound {m n t : ℕ}
    (H : Edges n) (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (hS2_lt : ∀ e ∈ S2, e.1 < e.2)
    (η : ℝ) (hη : 0 ≤ η) (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (i0 j0 k0 : Fin m)
    (SW Sa Sb Sc : List (Fin m × Fin m))
    (hnd_SW : SW.Nodup) (hnd_Sa : Sa.Nodup) (hnd_Sb : Sb.Nodup) (hnd_Sc : Sc.Nodup)
    (hSW_ok : ∀ e ∈ SW, e ∈ S2 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0)
    (hSa_ok : ∀ e ∈ Sa, e ∈ S2 ∧ ((e.1 = i0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = i0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hSb_ok : ∀ e ∈ Sb, e ∈ S2 ∧ ((e.1 = j0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = j0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hSc_ok : ∀ e ∈ Sc, e ∈ S2 ∧ ((e.1 = k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = k0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)))
    (hlen_sum : SW.length + Sa.length + Sb.length + Sc.length ≤ S2.length)
    (δ : ℝ) (he0_oct : IsOctRegular H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0) δ) :
    let W := {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0}
    let WW := Fintype.piFinset (fun w : W => V w.1)
    let gW := blowGW χ col i0 j0 k0 SW
    let gA := blowGArm χ col i0 j0 k0 Sa; let gB := blowGArm χ col i0 j0 k0 Sb; let gC := blowGArm χ col i0 j0 k0 Sc
    let DW := (SW.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Da := (Sa.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Db := (Sb.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let Dc := (Sc.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
    let dab := pairDens χ (col i0 j0) (V i0) (V j0)
    let dbc := pairDens χ (col j0 k0) (V j0) (V k0)
    let dac := pairDens χ (col i0 k0) (V i0) (V k0)
    let VW : ℝ := ∏ u : W, ((V u.1).card : ℝ)
    let Xc : ℝ := ((V i0).card : ℝ); let Yc : ℝ := ((V j0).card : ℝ); let Zc : ℝ := ((V k0).card : ℝ)
    let α0 := triadDens H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
    let f0 : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α0) * triadInd χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
    (∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ y0 ∈ V j0, ∑ y1 ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
      (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
      (f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 *
       f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1)) ≤
    (DW * Da ^ 2 * Db ^ 2 * Dc ^ 2 * (δ ^ 8 * (dab * dbc * dac) ^ 4) +
      Real.sqrt (8 * ((S2.length : ℝ) + 1) * η)) * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) := by
  classical
  intro W WW gW gA gB gC DW Da Db Dc dab dbc dac VW Xc Yc Zc α0 f0
  have hVW0 : 0 ≤ VW := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hDW0 : 0 ≤ DW := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDW1 : DW ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDa0 : 0 ≤ Da := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDa1 : Da ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDb0 : 0 ≤ Db := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDb1 : Db ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDc0 : 0 ≤ Dc := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDc1 : Dc ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  let tgt6 : Fin 6 → Fin m := ![i0, i0, j0, j0, k0, k0]
  let arms6 : Fin 6 → List (Fin m × Fin m) := ![Sa, Sa, Sb, Sb, Sc, Sc]
  have hbl6 := c4_count_W_blowup V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0 SW hnd_SW hSW_ok
    tgt6 (fun u => by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    arms6 (fun u => by fin_cases u <;> first | exact hnd_Sa | exact hnd_Sb | exact hnd_Sc)
    (fun u => by fin_cases u <;> first | exact hSa_ok | exact hSb_ok | exact hSc_ok)
    [] List.nodup_nil (fun _ h => nomatch h)
  let BR6 := Fintype.piFinset (fun u : Fin 6 => V (tgt6 u))
  let ψ6 : (Fin 6 → Fin n) → ℝ := fun b6 => ∑ w ∈ WW, gW w * ∏ u : Fin 6, blowGArm χ col i0 j0 k0 (arms6 u) w (b6 u)
  let μ_ψ : ℝ := DW * Da ^ 2 * Db ^ 2 * Dc ^ 2 * VW
  have hVR6 : (∏ u : Fin 6, ((V (tgt6 u)).card : ℝ)) = Xc ^ 2 * Yc ^ 2 * Zc ^ 2 := by simp [Fin.prod_univ_six, tgt6, Xc, Yc, Zc]; ring
  have hBR6_card : (BR6.card : ℝ) = Xc ^ 2 * Yc ^ 2 * Zc ^ 2 := by rw [← hVR6]; simp [BR6, Fintype.card_piFinset]
  have hBR6_nn : 0 ≤ (BR6.card : ℝ) := Nat.cast_nonneg _
  have hDa6 : (∏ u : Fin 6, ((arms6 u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) =
      Da ^ 2 * Db ^ 2 * Dc ^ 2 := by simp [Fin.prod_univ_six, arms6, Da, Db, Dc]; ring
  have hL6 : ((SW.length + ∑ u : Fin 6, (arms6 u).length + ([] : List (Fin 6 × Fin 6)).length : ℕ) : ℝ) ≤ 2 * (S2.length : ℝ) := by
    have : SW.length + (∑ u : Fin 6, (arms6 u).length) + 0 ≤ 2 * S2.length := by simp [Fin.sum_univ_six, arms6]; omega
    exact_mod_cast this
  have hψ_lo : μ_ψ * (BR6.card : ℝ) - 2 * (S2.length : ℝ) * η * (VW * (BR6.card : ℝ)) ≤ ∑ b6 ∈ BR6, ψ6 b6 := by
    have h1 := hbl6.1; dsimp only at h1; simp only [List.map_nil, List.prod_nil, mul_one] at h1
    change |∑ b6 ∈ BR6, ψ6 b6 - DW * (∏ u : Fin 6, ((arms6 u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) *
      (VW * ∏ u : Fin 6, ((V (tgt6 u)).card : ℝ))| ≤ _ * η * (VW * ∏ u : Fin 6, ((V (tgt6 u)).card : ℝ)) at h1
    rw [hVR6, ← hBR6_card, hDa6] at h1
    have hlo := (abs_le.mp h1).1
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL6 hη) (mul_nonneg hVW0 hBR6_nn)
    have hμeq : DW * (Da ^ 2 * Db ^ 2 * Dc ^ 2) * (VW * (BR6.card : ℝ)) = μ_ψ * (BR6.card : ℝ) := by dsimp only [μ_ψ]; ring
    linarith
  have hψ2_hi : ∑ b6 ∈ BR6, (ψ6 b6) ^ 2 ≤ μ_ψ ^ 2 * (BR6.card : ℝ) + 4 * (S2.length : ℝ) * η * (VW ^ 2 * (BR6.card : ℝ)) := by
    have h2 := hbl6.2 rfl; dsimp only at h2
    change ∑ b6 ∈ BR6, (ψ6 b6) ^ 2 ≤ ((DW * ∏ u : Fin 6, ((arms6 u).map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod) ^ 2 +
      2 * _ * η) * (VW ^ 2 * ∏ u : Fin 6, ((V (tgt6 u)).card : ℝ)) at h2
    rw [hVR6, ← hBR6_card, hDa6] at h2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 2 * ((SW.length + ∑ u : Fin 6, (arms6 u).length + ([] : List (Fin 6 × Fin 6)).length : ℕ) : ℝ) ≤ 4 * (S2.length : ℝ) by linarith) hη)
      (mul_nonneg (sq_nonneg VW) hBR6_nn)
    have hμ2 : (DW * (Da ^ 2 * Db ^ 2 * Dc ^ 2)) ^ 2 * (VW ^ 2 * (BR6.card : ℝ)) = μ_ψ ^ 2 * (BR6.card : ℝ) := by dsimp only [μ_ψ]; ring
    linarith
  have hμ_nn : 0 ≤ μ_ψ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDW0 (sq_nonneg Da)) (sq_nonneg Db)) (sq_nonneg Dc)) hVW0
  have hvar : ∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) ^ 2 ≤ 8 * ((S2.length : ℝ) + 1) * η * (VW ^ 2 * (BR6.card : ℝ)) := by
    have hexp : ∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) ^ 2 =
        (∑ b6 ∈ BR6, (ψ6 b6) ^ 2) - 2 * μ_ψ * (∑ b6 ∈ BR6, ψ6 b6) + μ_ψ ^ 2 * (BR6.card : ℝ) := by
      rw [Finset.sum_congr rfl fun _ _ => show (ψ6 _ - μ_ψ) ^ 2 = (ψ6 _) ^ 2 - 2 * μ_ψ * ψ6 _ + μ_ψ ^ 2 by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hexp]
    have hμ_le : μ_ψ ≤ VW := by
      dsimp only [μ_ψ]
      exact mul_le_of_le_one_left hVW0
        (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hDW1 (sq_nonneg _) (by nlinarith)) (sq_nonneg _) (by nlinarith)) (sq_nonneg _) (by nlinarith))
    have h2μ := mul_le_mul_of_nonneg_left hψ_lo (by linarith : 0 ≤ 2 * μ_ψ)
    have h4μ : 4 * μ_ψ * (S2.length : ℝ) * η * (VW * (BR6.card : ℝ)) ≤ 4 * (S2.length : ℝ) * η * (VW ^ 2 * (BR6.card : ℝ)) := by
      have h1 : μ_ψ * VW ≤ VW ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hμ_le hVW0
      calc _ = (4 * (S2.length : ℝ) * η * (BR6.card : ℝ)) * (μ_ψ * VW) := by ring
        _ ≤ (4 * (S2.length : ℝ) * η * (BR6.card : ℝ)) * VW ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hstep : 8 * (S2.length : ℝ) * η * (VW ^ 2 * (BR6.card : ℝ)) ≤ 8 * ((S2.length : ℝ) + 1) * η * (VW ^ 2 * (BR6.card : ℝ)) := by
      have : 0 ≤ 8 * η * (VW ^ 2 * (BR6.card : ℝ)) := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg VW) hBR6_nn)
      linarith
    linarith
  let F6 : (Fin 6 → Fin n) → ℝ := fun b6 =>
    f0 (b6 0) (b6 2) (b6 4) * f0 (b6 0) (b6 2) (b6 5) * f0 (b6 0) (b6 3) (b6 4) * f0 (b6 0) (b6 3) (b6 5) *
    f0 (b6 1) (b6 2) (b6 4) * f0 (b6 1) (b6 2) (b6 5) * f0 (b6 1) (b6 3) (b6 4) * f0 (b6 1) (b6 3) (b6 5)
  have hbij6 : ∀ H6 : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ,
      ∑ b6 ∈ BR6, H6 (b6 0) (b6 1) (b6 2) (b6 3) (b6 4) (b6 5) =
      ∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ y0 ∈ V j0, ∑ y1 ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0, H6 x0 x1 y0 y1 z0 z1 := by
    intro H6
    have h1 : (∑ b6 ∈ BR6, H6 (b6 0) (b6 1) (b6 2) (b6 3) (b6 4) (b6 5)) =
        ∑ q ∈ V i0 ×ˢ (V i0 ×ˢ (V j0 ×ˢ (V j0 ×ˢ (V k0 ×ˢ V k0)))), H6 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 :=
      Finset.sum_bij (fun b6 _ => (b6 0, b6 1, b6 2, b6 3, b6 4, b6 5))
        (fun b6 hb6 => by simp only [BR6, Fintype.mem_piFinset, Finset.mem_product] at hb6 ⊢; exact ⟨hb6 0, hb6 1, hb6 2, hb6 3, hb6 4, hb6 5⟩)
        (fun _ _ _ _ h => funext fun u => by
          fin_cases u; exact congrArg Prod.fst h; exact congrArg (fun q => q.2.1) h
          exact congrArg (fun q => q.2.2.1) h; exact congrArg (fun q => q.2.2.2.1) h
          exact congrArg (fun q => q.2.2.2.2.1) h; exact congrArg (fun q => q.2.2.2.2.2) h)
        (fun ⟨x0, x1, y0, y1, z0, z1⟩ hp => ⟨![x0, x1, y0, y1, z0, z1],
          by simp only [Finset.mem_product] at hp; simp only [BR6, Fintype.mem_piFinset]; intro u; fin_cases u <;> simp [tgt6, hp], rfl⟩)
        (fun _ _ => rfl)
    rw [h1]; simp only [Finset.sum_product]
  have hI3_rew : (∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ y0 ∈ V j0, ∑ y1 ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
        (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
        (f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 *
         f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1)) =
      μ_ψ * octSum (V i0) (V j0) (V k0) f0 + ∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) * F6 b6 := by
    have hψeq : ∀ b6, ψ6 b6 = ∑ w ∈ WW, gW w * gA w (b6 0) * gA w (b6 1) * gB w (b6 2) * gB w (b6 3) * gC w (b6 4) * gC w (b6 5) :=
      fun b6 => Finset.sum_congr rfl fun _ _ => by simp [Fin.prod_univ_six, arms6, gA, gB, gC]; ring
    have hL : (∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ y0 ∈ V j0, ∑ y1 ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
          (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
          (f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 *
           f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1)) = ∑ b6 ∈ BR6, ψ6 b6 * F6 b6 := by
      rw [← hbij6 (fun x0 x1 y0 y1 z0 z1 => (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
        (f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 * f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1))]
      exact Finset.sum_congr rfl fun b6 _ => by rw [hψeq b6]
    have hO : ∑ b6 ∈ BR6, F6 b6 = octSum (V i0) (V j0) (V k0) f0 :=
      hbij6 (fun x0 x1 y0 y1 z0 z1 => f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 *
        f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1)
    rw [hL, ← hO, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have herr : ∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) * F6 b6 ≤ Real.sqrt (8 * ((S2.length : ℝ) + 1) * η) * (VW * (BR6.card : ℝ)) := by
    have hf0_sq : ∀ x y z, (f0 x y z) ^ 2 ≤ 1 := fun x y z => by
      dsimp only [f0]
      have h1 := hInd_nonneg H x y z; have h2 := hInd_le_one H x y z
      have h3 := triadDens_nonneg H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
      have h4 := triadDens_le_one H χ (col i0 j0) (col j0 k0) (col i0 k0) (V i0) (V j0) (V k0)
      have h5 := triadInd_nonneg χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
      have h6 := triadInd_le_one χ (col i0 j0) (col j0 k0) (col i0 k0) x y z
      have habs : |(hInd H x y z - α0) * triadInd χ (col i0 j0) (col j0 k0) (col i0 k0) x y z| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg h5]; exact mul_le_one₀ (abs_le.mpr ⟨by linarith, by linarith⟩) h5 h6
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2; simpa [sq_abs] using this
    have hF6_sq : ∀ b6, (F6 b6) ^ 2 ≤ 1 := fun b6 => by
      dsimp only [F6]; simp only [mul_pow]
      have m : ∀ {x y : ℝ}, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun hx hy0 hy => mul_le_one₀ hx hy0 hy
      exact m (m (m (m (m (m (m (hf0_sq _ _ _) (sq_nonneg _) (hf0_sq _ _ _)) (sq_nonneg _) (hf0_sq _ _ _))
        (sq_nonneg _) (hf0_sq _ _ _)) (sq_nonneg _) (hf0_sq _ _ _)) (sq_nonneg _) (hf0_sq _ _ _))
        (sq_nonneg _) (hf0_sq _ _ _)) (sq_nonneg _) (hf0_sq _ _ _)
    have hFsum : ∑ b6 ∈ BR6, (F6 b6) ^ 2 ≤ (BR6.card : ℝ) :=
      (Finset.sum_le_sum fun b6 _ => hF6_sq b6).trans (by simp)
    have hsq_bd : (∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) * F6 b6) ^ 2 ≤
        (Real.sqrt (8 * ((S2.length : ℝ) + 1) * η) * (VW * (BR6.card : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc _ ≤ (∑ b6 ∈ BR6, (ψ6 b6 - μ_ψ) ^ 2) * (∑ b6 ∈ BR6, (F6 b6) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq BR6 (fun b6 => ψ6 b6 - μ_ψ) F6
        _ ≤ (8 * ((S2.length : ℝ) + 1) * η * (VW ^ 2 * (BR6.card : ℝ))) * (BR6.card : ℝ) :=
            mul_le_mul hvar hFsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg VW) hBR6_nn))
        _ = _ := by ring
    exact le_of_sq_le_sq hsq_bd (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hVW0 hBR6_nn))
  rw [hI3_rew]
  have hmain : μ_ψ * octSum (V i0) (V j0) (V k0) f0 ≤
      DW * Da ^ 2 * Db ^ 2 * Dc ^ 2 * (δ ^ 8 * (dab * dbc * dac) ^ 4) * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left he0_oct hμ_nn
    have heq : μ_ψ * (δ ^ 8 * (dab * dbc * dac) ^ 4 * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) =
        DW * Da ^ 2 * Db ^ 2 * Dc ^ 2 * (δ ^ 8 * (dab * dbc * dac) ^ 4) * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) := by
      dsimp only [μ_ψ, Xc, Yc, Zc, dab, dbc, dac]; ring
    rw [← heq]; exact h1
  rw [hBR6_card] at herr
  have hrew : Real.sqrt (8 * ((S2.length : ℝ) + 1) * η) * (VW * (Xc ^ 2 * Yc ^ 2 * Zc ^ 2)) =
      Real.sqrt (8 * ((S2.length : ℝ) + 1) * η) * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) := by ring
  linarith

private lemma oct_counting_single_step {m n t : ℕ}
    (H : Edges n) (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t)
    (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (hS2_lt : ∀ e ∈ S2, e.1 < e.2) (hS2_nd : S2.Nodup)
    (e0 : Fin m × Fin m × Fin m) (E3' : List (Fin m × Fin m × Fin m))
    (he0_lt : e0.1 < e0.2.1 ∧ e0.2.1 < e0.2.2) (he0_not : e0 ∉ E3')
    (hE3'_lt : ∀ e ∈ E3', e.1 < e.2.1 ∧ e.2.1 < e.2.2)
    (he0_S2 : (e0.1, e0.2.1) ∈ S2 ∧ (e0.2.1, e0.2.2) ∈ S2 ∧ (e0.1, e0.2.2) ∈ S2)
    (δ η D_lb : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hD_pos : 0 < D_lb)
    (hD_le : D_lb ≤ (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod)
    (hη_small : η ≤ δ ^ 16 * D_lb ^ 8 / (16 * ((S2.length : ℝ) + 1)))
    (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (he0_oct : IsOctRegular H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2)
      (V e0.1) (V e0.2.1) (V e0.2.2) δ) :
    let α0 := triadDens H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2)
      (V e0.1) (V e0.2.1) (V e0.2.2)
    |∑ x ∈ Fintype.piFinset V,
        (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
        (hInd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0) *
        (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod| ≤
      2 * δ * (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod *
        ∏ i : Fin m, ((V i).card : ℝ) := by
  classical
  intro α0
  let i0 := e0.1; let j0 := e0.2.1; let k0 := e0.2.2
  have hij : i0 < j0 := he0_lt.1; have hjk : j0 < k0 := he0_lt.2; have hik : i0 < k0 := hij.trans hjk
  let a := col i0 j0; let b := col j0 k0; let c := col i0 k0
  let D_S2 := (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  have hD_lb_le1 : D_lb ≤ 1 := hD_le.trans
    (list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _))
  let S2_1 := S2.filter fun e => !decide (e = (i0, j0))
  let S2_2 := S2_1.filter fun e => !decide (e = (j0, k0))
  let S2' := S2_2.filter fun e => !decide (e = (i0, k0))
  let Sa := S2'.filter fun e => decide (e.1 = i0 ∨ e.2 = i0)
  let S2_a := S2'.filter fun e => !decide (e.1 = i0 ∨ e.2 = i0)
  let Sb := S2_a.filter fun e => decide (e.1 = j0 ∨ e.2 = j0)
  let S2_b := S2_a.filter fun e => !decide (e.1 = j0 ∨ e.2 = j0)
  let Sc := S2_b.filter fun e => decide (e.1 = k0 ∨ e.2 = k0)
  let SW := S2_b.filter fun e => !decide (e.1 = k0 ∨ e.2 = k0)
  have hS2_prod : ∀ h : Fin m × Fin m → ℝ,
      (S2.map h).prod = h (i0, j0) * h (j0, k0) * h (i0, k0) *
        ((SW.map h).prod * (Sa.map h).prod * (Sb.map h).prod * (Sc.map h).prod) := by
    intro h
    have h1 := list_prod_filter_mul_not S2 (fun e => decide (e = (i0, j0))) h
    rw [list_filter_beq_eq_singleton hS2_nd he0_S2.1] at h1
    have hnd1 : S2_1.Nodup := hS2_nd.filter _
    have h2 := list_prod_filter_mul_not S2_1 (fun e => decide (e = (j0, k0))) h
    have hm2 : (j0, k0) ∈ S2_1 := List.mem_filter.mpr ⟨he0_S2.2.1,
      by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro h; exact hij.ne' (congrArg Prod.fst h)⟩
    rw [list_filter_beq_eq_singleton hnd1 hm2] at h2
    have hnd2 : S2_2.Nodup := hnd1.filter _
    have h3 := list_prod_filter_mul_not S2_2 (fun e => decide (e = (i0, k0))) h
    have hm3 : (i0, k0) ∈ S2_2 := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he0_S2.2.2,
      by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro h; exact hjk.ne' (congrArg Prod.snd h)⟩,
      by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro h; exact hij.ne (congrArg Prod.fst h)⟩
    rw [list_filter_beq_eq_singleton hnd2 hm3] at h3
    have ha := list_prod_filter_mul_not S2' (fun e => decide (e.1 = i0 ∨ e.2 = i0)) h
    have hb := list_prod_filter_mul_not S2_a (fun e => decide (e.1 = j0 ∨ e.2 = j0)) h
    have hc := list_prod_filter_mul_not S2_b (fun e => decide (e.1 = k0 ∨ e.2 = k0)) h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1 h2 h3
    rw [h1, h2, h3, ha, hb, hc]; ring
  have hsub_S2' : ∀ e ∈ S2', e ∈ S2 ∧ e ≠ (i0, j0) ∧ e ≠ (j0, k0) ∧ e ≠ (i0, k0) := by
    intro e he; simp only [S2', S2_2, S2_1, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    exact ⟨he.1.1.1, he.1.1.2, he.1.2, he.2⟩
  have hnd_S2' : S2'.Nodup := ((hS2_nd.filter _).filter _).filter _
  have hnd_Sa : Sa.Nodup := hnd_S2'.filter _
  have hnd_Sb : Sb.Nodup := (hnd_S2'.filter _).filter _
  have hnd_Sc : Sc.Nodup := ((hnd_S2'.filter _).filter _).filter _
  have hnd_SW : SW.Nodup := ((hnd_S2'.filter _).filter _).filter _
  have hSW_ok : ∀ e ∈ SW, e ∈ S2 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0 := by
    intro e he; simp only [SW, S2_b, S2_a, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at he
    exact ⟨(hsub_S2' e he.1.1.1).1, he.1.1.2.1, he.1.2.1, he.2.1, he.1.1.2.2, he.1.2.2, he.2.2⟩
  have hSa_ok : ∀ e ∈ Sa, e ∈ S2 ∧ ((e.1 = i0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = i0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)) := by
    intro e he; simp only [Sa, List.mem_filter, decide_eq_true_eq] at he
    have hs := hsub_S2' e he.1; have hlt := hS2_lt e hs.1
    refine ⟨hs.1, ?_⟩
    rcases he.2 with h1 | h2
    · exact Or.inl ⟨h1, fun h => hlt.ne (h1.trans h.symm), fun h => hs.2.1 (Prod.ext h1 h), fun h => hs.2.2.2 (Prod.ext h1 h)⟩
    · exact Or.inr ⟨h2, fun h => hlt.ne (h.trans h2.symm), fun h => lt_asymm hlt (h ▸ h2 ▸ hij), fun h => lt_asymm hlt (h ▸ h2 ▸ hik)⟩
  have hSb_ok : ∀ e ∈ Sb, e ∈ S2 ∧ ((e.1 = j0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = j0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)) := by
    intro e he; simp only [Sb, S2_a, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_or] at he
    have hs := hsub_S2' e he.1.1; have hlt := hS2_lt e hs.1
    refine ⟨hs.1, ?_⟩
    rcases he.2 with h1 | h2
    · exact Or.inl ⟨h1, he.1.2.2, fun h => hlt.ne (h1.trans h.symm), fun h => hs.2.2.1 (Prod.ext h1 h)⟩
    · exact Or.inr ⟨h2, he.1.2.1, fun h => hlt.ne (h.trans h2.symm), fun h => lt_asymm hlt (h ▸ h2 ▸ hjk)⟩
  have hSc_ok : ∀ e ∈ Sc, e ∈ S2 ∧ ((e.1 = k0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = k0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)) := by
    intro e he; simp only [Sc, S2_b, S2_a, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_or] at he
    have hs := hsub_S2' e he.1.1.1; have hlt := hS2_lt e hs.1
    refine ⟨hs.1, ?_⟩
    rcases he.2 with h1 | h2
    · exact Or.inl ⟨h1, he.1.1.2.2, he.1.2.2, fun h => hlt.ne (h1.trans h.symm)⟩
    · exact Or.inr ⟨h2, he.1.1.2.1, he.1.2.1, fun h => hlt.ne (h.trans h2.symm)⟩
  have hlen_sum : SW.length + Sa.length + Sb.length + Sc.length ≤ S2.length := by
    have h1 : Sa.length + S2_a.length = S2'.length := list_len_filter_add S2' _
    have h2 : Sb.length + S2_b.length = S2_a.length := list_len_filter_add S2_a _
    have h3 : Sc.length + SW.length = S2_b.length := list_len_filter_add S2_b _
    have h4 : S2'.length ≤ S2.length := (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (List.length_filter_le _ _))
    omega
  -- Split E3' into E_no_k, E_no_i, E_no_j
  let E_no_k := E3'.filter fun e => decide (e.1 ≠ k0 ∧ e.2.1 ≠ k0 ∧ e.2.2 ≠ k0)
  let E_has_k := E3'.filter fun e => !decide (e.1 ≠ k0 ∧ e.2.1 ≠ k0 ∧ e.2.2 ≠ k0)
  let E_no_i := E_has_k.filter fun e => decide (e.1 ≠ i0 ∧ e.2.1 ≠ i0 ∧ e.2.2 ≠ i0)
  let E_no_j := E_has_k.filter fun e => !decide (e.1 ≠ i0 ∧ e.2.1 ≠ i0 ∧ e.2.2 ≠ i0)
  have hE_no_j_avoids : ∀ e ∈ E_no_j, e.1 ≠ j0 ∧ e.2.1 ≠ j0 ∧ e.2.2 ≠ j0 := by
    intro e he
    simp only [E_no_j, E_has_k, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    have hlt := hE3'_lt e he.1.1
    have hk_in : i0 = e.1 ∨ i0 = e.2.1 ∨ i0 = e.2.2 := by by_contra h; push Not at h; exact he.2 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    have hi_in : k0 = e.1 ∨ k0 = e.2.1 ∨ k0 = e.2.2 := by by_contra h; push Not at h; exact he.1.2 ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    by_contra hj
    have hj_in : j0 = e.1 ∨ j0 = e.2.1 ∨ j0 = e.2.2 := by by_contra h; push Not at h; exact hj ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    obtain ⟨h1, h2, h3⟩ := fin_triple_eq_of_mem hij hjk hlt.1 hlt.2 hk_in hj_in hi_in
    exact he0_not ((Prod.ext h1 (Prod.ext h2 h3) : e0 = e) ▸ he.1.1)
  -- Define W, gW, gA, gB, gC matching c4_count_W_blowup!
  let W := {w : Fin m // w ≠ i0 ∧ w ≠ j0 ∧ w ≠ k0}
  let WW := Fintype.piFinset (fun w : W => V w.1)
  let mkX : (W → Fin n) → Fin n → Fin n → Fin n → (Fin m → Fin n) := fun w x y z v =>
    if hv : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0 then w ⟨v, hv⟩
    else if v = i0 then x else if v = j0 then y else z
  let d0 : Fin n := ⟨0, by
    by_cases hn0 : 0 < n
    · exact hn0
    · exfalso; have hn : n = 0 := Nat.eq_zero_of_not_pos hn0; subst hn
      have h0 : V i0 = ∅ := Finset.eq_empty_of_isEmpty _
      have hpd0 : pairDens χ (col i0 j0) (V i0) (V j0) = 0 := by simp [pairDens, h0]
      have hprod0 : D_S2 = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨(i0, j0), he0_S2.1, hpd0⟩)
      linarith⟩
  let gW := blowGW χ col i0 j0 k0 SW
  let gArmOf : List (Fin m × Fin m) → (W → Fin n) → Fin n → ℝ := blowGArm χ col i0 j0 k0
  let gA := gArmOf Sa; let gB := gArmOf Sb; let gC := gArmOf Sc
  let uFn : (W → Fin n) → Fin n → Fin n → ℝ := fun w x y =>
    (E_no_k.map fun e => hInd H (mkX w x y d0 e.1) (mkX w x y d0 e.2.1) (mkX w x y d0 e.2.2)).prod
  let vFn : (W → Fin n) → Fin n → Fin n → ℝ := fun w y z =>
    (E_no_i.map fun e => hInd H (mkX w d0 y z e.1) (mkX w d0 y z e.2.1) (mkX w d0 y z e.2.2)).prod
  let rFn : (W → Fin n) → Fin n → Fin n → ℝ := fun w x z =>
    (E_no_j.map fun e => hInd H (mkX w x d0 z e.1) (mkX w x d0 z e.2.1) (mkX w x d0 z e.2.2)).prod
  let f0 : Fin n → Fin n → Fin n → ℝ := fun x y z => (hInd H x y z - α0) * triadInd χ a b c x y z
  -- Rewrite LHS sum as 4-fold sum
  have hsum_rew :
      (∑ x ∈ Fintype.piFinset V,
          (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
          (hInd H (x i0) (x j0) (x k0) - α0) *
          (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) =
      ∑ w ∈ WW, ∑ x ∈ V i0, ∑ y ∈ V j0, ∑ z ∈ V k0,
        gW w * gA w x * gB w y * gC w z * uFn w x y * vFn w y z * rFn w x z * f0 x y z := by
    have hmk_i : ∀ w x y z, mkX w x y z i0 = x := fun _ _ _ _ => by simp [mkX]
    have hmk_j : ∀ w x y z, mkX w x y z j0 = y := fun _ _ _ _ => by simp [mkX, hij.ne']
    have hmk_k : ∀ w x y z, mkX w x y z k0 = z := fun _ _ _ _ => by simp [mkX, hik.ne', hjk.ne']
    have hmk_w : ∀ w x y z (u : W), mkX w x y z u.1 = w u := fun _ _ _ _ u => by simp [mkX, u.2]
    have hind_x : ∀ w x1 x2 y z v, v ≠ i0 → mkX w x1 y z v = mkX w x2 y z v := fun _ _ _ _ _ v hv => by
      dsimp only [mkX]
      by_cases h1 : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
      · rw [dif_pos h1, dif_pos h1]
      · rw [dif_neg h1, dif_neg h1, if_neg hv, if_neg hv]
    have hind_y : ∀ w x y1 y2 z v, v ≠ j0 → mkX w x y1 z v = mkX w x y2 z v := fun _ _ _ _ _ v hv => by
      dsimp only [mkX]
      by_cases h1 : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
      · rw [dif_pos h1, dif_pos h1]
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : v = i0
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2, if_neg hv, if_neg hv]
    have hind_z : ∀ w x y z1 z2 v, v ≠ k0 → mkX w x y z1 v = mkX w x y z2 v := fun _ _ _ _ _ v hv => by
      dsimp only [mkX]
      by_cases h1 : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
      · rw [dif_pos h1, dif_pos h1]
      · rw [dif_neg h1, dif_neg h1]
        by_cases h2 : v = i0
        · rw [if_pos h2, if_pos h2]
        · by_cases h3 : v = j0
          · rw [if_neg h2, if_neg h2, if_pos h3, if_pos h3]
          · exfalso; exact h1 ⟨h2, h3, hv⟩
    have hbij : (∑ x ∈ Fintype.piFinset V,
          (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
          (hInd H (x i0) (x j0) (x k0) - α0) *
          (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) =
        ∑ q ∈ WW ×ˢ (V i0 ×ˢ (V j0 ×ˢ V k0)),
          gW q.1 * gA q.1 q.2.1 * gB q.1 q.2.2.1 * gC q.1 q.2.2.2 *
          uFn q.1 q.2.1 q.2.2.1 * vFn q.1 q.2.2.1 q.2.2.2 * rFn q.1 q.2.1 q.2.2.2 *
          f0 q.2.1 q.2.2.1 q.2.2.2 := by
      symm
      refine Finset.sum_bij (fun q _ => mkX q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ ?_ ?_ ?_
      · intro q hq; simp only [WW, Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
        intro v; dsimp only [mkX]
        by_cases hv1 : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
        · rw [dif_pos hv1]; exact hq.1 ⟨v, hv1⟩
        · rw [dif_neg hv1]
          by_cases hv2 : v = i0
          · rw [if_pos hv2, hv2]; exact hq.2.1
          · rw [if_neg hv2]
            by_cases hv3 : v = j0
            · rw [if_pos hv3, hv3]; exact hq.2.2.1
            · rw [if_neg hv3]
              have hv4 : v = k0 := by by_contra h; exact hv1 ⟨hv2, hv3, h⟩
              rw [hv4]; exact hq.2.2.2
      · intro ⟨w1, x1, y1, z1⟩ _ ⟨w2, x2, y2, z2⟩ _ heq
        have hi : x1 = x2 := (hmk_i w1 x1 y1 z1).symm.trans ((congrFun heq i0).trans (hmk_i w2 x2 y2 z2))
        have hj : y1 = y2 := (hmk_j w1 x1 y1 z1).symm.trans ((congrFun heq j0).trans (hmk_j w2 x2 y2 z2))
        have hk : z1 = z2 := (hmk_k w1 x1 y1 z1).symm.trans ((congrFun heq k0).trans (hmk_k w2 x2 y2 z2))
        have hw : w1 = w2 := funext fun u => (hmk_w w1 x1 y1 z1 u).symm.trans ((congrFun heq u.1).trans (hmk_w w2 x2 y2 z2 u))
        exact Prod.ext hw (Prod.ext hi (Prod.ext hj hk))
      · intro xv hxv; simp only [Fintype.mem_piFinset] at hxv
        refine ⟨(fun u => xv u.1, xv i0, xv j0, xv k0), ?_, funext fun v => ?_⟩
        · simp only [WW, Finset.mem_product, Fintype.mem_piFinset]; exact ⟨fun u => hxv u.1, hxv i0, hxv j0, hxv k0⟩
        · dsimp only [mkX]
          by_cases hv1 : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
          · rw [dif_pos hv1]
          · rw [dif_neg hv1]
            by_cases hv2 : v = i0
            · rw [if_pos hv2, hv2]
            · rw [if_neg hv2]
              by_cases hv3 : v = j0
              · rw [if_pos hv3, hv3]
              · rw [if_neg hv3]
                have hv4 : v = k0 := by by_contra h; exact hv1 ⟨hv2, hv3, h⟩
                rw [hv4]
      · intro ⟨w, x, y, z⟩ _
        rw [hS2_prod, hmk_i, hmk_j, hmk_k]
        have hSW' : (SW.map fun e => pairInd χ (col e.1 e.2) (mkX w x y z e.1) (mkX w x y z e.2)).prod = gW w := by
          dsimp only [gW, blowGW]; congr 1; refine List.map_congr_left fun e he => ?_
          have m := hSW_ok e he
          have h1 : e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0 := ⟨m.2.1, m.2.2.1, m.2.2.2.1⟩
          have h2 : e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0 := ⟨m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2⟩
          simp [mkX, h1, h2]
        have hArm_eq' : ∀ (L : List (Fin m × Fin m)) (v0 : Fin m) (val : Fin n),
            (v0 = i0 ∨ v0 = j0 ∨ v0 = k0) → mkX w x y z v0 = val →
            (∀ e ∈ L, (e.1 = v0 ∧ e.2 ≠ i0 ∧ e.2 ≠ j0 ∧ e.2 ≠ k0) ∨ (e.2 = v0 ∧ e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0)) →
            (L.map fun e => pairInd χ (col e.1 e.2) (mkX w x y z e.1) (mkX w x y z e.2)).prod = gArmOf L w val := by
          intro L v0 val hv0 hval hL; dsimp only [gArmOf, blowGArm]; congr 1; refine List.map_congr_left fun e he => ?_
          rcases hL e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hnot : ¬ (e.1 ≠ i0 ∧ e.1 ≠ j0 ∧ e.1 ≠ k0) := by
              rw [h1]; rintro ⟨x1, x2, x3⟩; rcases hv0 with rfl | rfl | rfl; exact x1 rfl; exact x2 rfl; exact x3 rfl
            rw [dif_neg hnot, dif_pos h2, h1, hval, hmk_w w x y z ⟨e.2, h2⟩]
          · rw [dif_pos h2, h1, hval, hmk_w w x y z ⟨e.1, h2⟩]
        have hE3_split : (E3'.map fun e => hInd H (mkX w x y z e.1) (mkX w x y z e.2.1) (mkX w x y z e.2.2)).prod =
            uFn w x y * vFn w y z * rFn w x z := by
          rw [list_prod_filter_mul_not E3' (fun e => decide (e.1 ≠ k0 ∧ e.2.1 ≠ k0 ∧ e.2.2 ≠ k0)),
              list_prod_filter_mul_not E_has_k (fun e => decide (e.1 ≠ i0 ∧ e.2.1 ≠ i0 ∧ e.2.2 ≠ i0)),
              ← mul_assoc]
          congr 1; congr 1
          · congr 1; refine List.map_congr_left fun e he => ?_
            simp only [List.mem_filter, decide_eq_true_eq] at he
            rw [hind_z w x y z d0 e.1 he.2.1, hind_z w x y z d0 e.2.1 he.2.2.1, hind_z w x y z d0 e.2.2 he.2.2.2]
          · congr 1; refine List.map_congr_left fun e he => ?_
            simp only [List.mem_filter, decide_eq_true_eq] at he
            rw [hind_x w x d0 y z e.1 he.2.1, hind_x w x d0 y z e.2.1 he.2.2.1, hind_x w x d0 y z e.2.2 he.2.2.2]
          · congr 1; refine List.map_congr_left fun e he => ?_
            have hnj := hE_no_j_avoids e he
            rw [hind_y w x y d0 z e.1 hnj.1, hind_y w x y d0 z e.2.1 hnj.2.1, hind_y w x y d0 z e.2.2 hnj.2.2]
        rw [hSW', hArm_eq' Sa i0 x (Or.inl rfl) (hmk_i ..) (fun e h => (hSa_ok e h).2),
            hArm_eq' Sb j0 y (Or.inr (Or.inl rfl)) (hmk_j ..) (fun e h => (hSb_ok e h).2),
            hArm_eq' Sc k0 z (Or.inr (Or.inr rfl)) (hmk_k ..) (fun e h => (hSc_ok e h).2), hE3_split]
        dsimp only [gA, gB, gC, f0, triadInd, a, b, c]; ring
    rw [hbij]; simp only [Finset.sum_product]
  -- Apply oct_three_cs
  have hpi_sq : ∀ (c0 : Fin t) (x y : Fin n), pairInd χ c0 x y * pairInd χ c0 x y = pairInd χ c0 x y := by
    intro c0 x y; unfold pairInd; split_ifs <;> norm_num
  have hgW_0 : ∀ w, 0 ≤ gW w := fun w => by
    dsimp only [gW, blowGW]; exact list_prod_nonneg fun e _ => by split_ifs; exact pairInd_nonneg _ _ _ _; exact le_rfl; exact le_rfl
  have hgW_2 : ∀ w, gW w * gW w = gW w := fun w => by
    dsimp only [gW, blowGW]; exact list_prod_idem fun e _ => by split_ifs; exact hpi_sq _ _ _; norm_num; norm_num
  have hgArm_0 : ∀ L w val, 0 ≤ gArmOf L w val := fun L w val => by
    dsimp only [gArmOf, blowGArm]; exact list_prod_nonneg fun e _ => by split_ifs; exact pairInd_nonneg _ _ _ _; exact pairInd_nonneg _ _ _ _; exact le_rfl
  have hgArm_2 : ∀ L w val, gArmOf L w val * gArmOf L w val = gArmOf L w val := fun L w val => by
    dsimp only [gArmOf, blowGArm]; exact list_prod_idem fun e _ => by split_ifs; exact hpi_sq _ _ _; exact hpi_sq _ _ _; norm_num
  have hcs8 := oct_three_cs WW (V i0) (V j0) (V k0) gW gA gB gC
    (pairInd χ a) (pairInd χ b) (pairInd χ c) uFn vFn rFn f0
    hgW_0 hgW_2 (hgArm_0 Sa) (hgArm_2 Sa) (hgArm_0 Sb) (hgArm_2 Sb) (hgArm_0 Sc) (hgArm_2 Sc)
    (pairInd_nonneg χ a) (hpi_sq a) (pairInd_nonneg χ b) (hpi_sq b) (pairInd_nonneg χ c) (hpi_sq c)
    (fun w x y => by rw [abs_of_nonneg (list_prod_nonneg fun _ _ => hInd_nonneg _ _ _ _)]
                     exact list_prod_le_one (fun _ _ => hInd_nonneg _ _ _ _) (fun _ _ => hInd_le_one _ _ _ _))
    (fun w y z => by rw [abs_of_nonneg (list_prod_nonneg fun _ _ => hInd_nonneg _ _ _ _)]
                     exact list_prod_le_one (fun _ _ => hInd_nonneg _ _ _ _) (fun _ _ => hInd_le_one _ _ _ _))
    (fun w x z => by rw [abs_of_nonneg (list_prod_nonneg fun _ _ => hInd_nonneg _ _ _ _)]
                     exact list_prod_le_one (fun _ _ => hInd_nonneg _ _ _ _) (fun _ _ => hInd_le_one _ _ _ _))
    (fun x y z => by dsimp only [f0, triadInd]; calc _ = (hInd H x y z - α0) * ((pairInd χ a x y * pairInd χ a x y) * pairInd χ b y z * pairInd χ c x z) := by ring
      _ = _ := by rw [hpi_sq])
    (fun x y z => by dsimp only [f0, triadInd]; calc _ = (hInd H x y z - α0) * (pairInd χ a x y * (pairInd χ b y z * pairInd χ b y z) * pairInd χ c x z) := by ring
      _ = _ := by rw [hpi_sq])
    (fun x y z => by dsimp only [f0, triadInd]; calc _ = (hInd H x y z - α0) * (pairInd χ a x y * pairInd χ b y z * (pairInd χ c x z * pairInd χ c x z)) := by ring
      _ = _ := by rw [hpi_sq])
  -- Density & cardinality abbreviations
  let DW := (SW.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Da := (Sa.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Db := (Sb.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Dc := (Sc.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let dab := pairDens χ a (V i0) (V j0); let dbc := pairDens χ b (V j0) (V k0); let dac := pairDens χ c (V i0) (V k0)
  have hD_fac : D_S2 = dab * dbc * dac * (DW * Da * Db * Dc) := hS2_prod _
  have hDW0 : 0 ≤ DW := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDW1 : DW ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDa0 : 0 ≤ Da := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDa1 : Da ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDb0 : 0 ≤ Db := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDb1 : Db ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hDc0 : 0 ≤ Dc := list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _
  have hDc1 : Dc ≤ 1 := list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _)
  have hdab0 : 0 ≤ dab := pairDens_nonneg _ _ _ _; have hdab1 : dab ≤ 1 := pairDens_le_one _ _ _ _
  have hdbc0 : 0 ≤ dbc := pairDens_nonneg _ _ _ _; have hdbc1 : dbc ≤ 1 := pairDens_le_one _ _ _ _
  have hdac0 : 0 ≤ dac := pairDens_nonneg _ _ _ _; have hdac1 : dac ≤ 1 := pairDens_le_one _ _ _ _
  let VW : ℝ := ∏ u : W, ((V u.1).card : ℝ)
  let Xc : ℝ := ((V i0).card : ℝ); let Yc : ℝ := ((V j0).card : ℝ); let Zc : ℝ := ((V k0).card : ℝ)
  have hVprod : (∏ i : Fin m, ((V i).card : ℝ)) = VW * Xc * Yc * Zc := by
    have hbij : (∏ i : Fin m, ((V i).card : ℝ)) =
        ∏ u : W ⊕ Fin 3, ((V (Sum.elim Subtype.val ![i0, j0, k0] u)).card : ℝ) := by
      symm
      refine Finset.prod_bij (fun u _ => Sum.elim Subtype.val ![i0, j0, k0] u)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro u1 _ u2 _ heq; cases u1 with
        | inl w1 => cases u2 with
          | inl w2 => exact congrArg Sum.inl (Subtype.ext heq)
          | inr r2 => fin_cases r2
                      · exact absurd heq w1.2.1
                      · exact absurd heq w1.2.2.1
                      · exact absurd heq w1.2.2.2
        | inr r1 => cases u2 with
          | inl w2 => fin_cases r1
                      · exact absurd heq.symm w2.2.1
                      · exact absurd heq.symm w2.2.2.1
                      · exact absurd heq.symm w2.2.2.2
          | inr r2 => fin_cases r1 <;> fin_cases r2 <;>
                      first | rfl | exact absurd heq hij.ne | exact absurd heq hij.ne' |
                              exact absurd heq hjk.ne | exact absurd heq hjk.ne' |
                              exact absurd heq hik.ne | exact absurd heq hik.ne'
      · intro v _
        by_cases hv : v ≠ i0 ∧ v ≠ j0 ∧ v ≠ k0
        · exact ⟨Sum.inl ⟨v, hv⟩, Finset.mem_univ _, rfl⟩
        · by_cases hi : v = i0
          · exact ⟨Sum.inr 0, Finset.mem_univ _, hi.symm⟩
          · by_cases hj : v = j0
            · exact ⟨Sum.inr 1, Finset.mem_univ _, hj.symm⟩
            · exact ⟨Sum.inr 2, Finset.mem_univ _, (show v = k0 by by_contra h; exact hv ⟨hi, hj, h⟩).symm⟩
    rw [hbij, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    dsimp only [VW, Xc, Yc, Zc]; ring
  -- (1)-(4) Blowup bounds via oct_step_E_bounds & oct_step_I3_bound
  have hVW0 : 0 ≤ VW := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hXc0 : 0 ≤ Xc := Nat.cast_nonneg _; have hYc0 : 0 ≤ Yc := Nat.cast_nonneg _; have hZc0 : 0 ≤ Zc := Nat.cast_nonneg _
  obtain ⟨hE1_bd, hE2_bd, hE3c_bd⟩ := oct_step_E_bounds V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0
    SW Sa Sb Sc hnd_SW hnd_Sa hnd_Sb hnd_Sc hSW_ok hSa_ok hSb_ok hSc_ok hlen_sum he0_S2.1 he0_S2.2.1 he0_S2.2.2
  have hI3_bd := oct_step_I3_bound H V χ col S2 hS2_lt η hη hS2_reg i0 j0 k0
    SW Sa Sb Sc hnd_SW hnd_Sa hnd_Sb hnd_Sc hSW_ok hSa_ok hSb_ok hSc_ok hlen_sum δ he0_oct
  -- Final assembly
  let M1 := DW * Da * Db * dab; let M2 := DW * Db * Dc ^ 2 * dbc ^ 2
  let M3 := DW * Da ^ 2 * Dc ^ 2 * dac ^ 4; let M4 := DW * Da ^ 2 * Db ^ 2 * Dc ^ 2 * (δ ^ 8 * (dab * dbc * dac) ^ 4)
  have hM1_0 : 0 ≤ M1 := mul_nonneg (mul_nonneg (mul_nonneg hDW0 hDa0) hDb0) hdab0
  have hM2_0 : 0 ≤ M2 := mul_nonneg (mul_nonneg (mul_nonneg hDW0 hDb0) (sq_nonneg Dc)) (sq_nonneg dbc)
  have hM3_0 : 0 ≤ M3 := mul_nonneg (mul_nonneg (mul_nonneg hDW0 (sq_nonneg Da)) (sq_nonneg Dc)) (pow_nonneg hdac0 4)
  have hM4_0 : 0 ≤ M4 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDW0 (sq_nonneg Da)) (sq_nonneg Db)) (sq_nonneg Dc))
    (mul_nonneg (pow_nonneg hδ.le 8) (pow_nonneg (mul_nonneg (mul_nonneg hdab0 hdbc0) hdac0) 4))
  change D_lb ≤ D_S2 at hD_le
  have hD_le_M1 : D_lb ≤ M1 := hD_le.trans (by
    rw [hD_fac]; have h1 : dbc * dac * Dc ≤ 1 := mul_le_one₀ (mul_le_one₀ hdbc1 hdac0 hdac1) hDc0 hDc1
    calc dab * dbc * dac * (DW * Da * Db * Dc) = M1 * (dbc * dac * Dc) := by dsimp only [M1]; ring
      _ ≤ M1 * 1 := mul_le_mul_of_nonneg_left h1 hM1_0
      _ = M1 := mul_one _)
  have hD2_le_M2 : D_lb ^ 2 ≤ M2 := (pow_le_pow_left₀ hD_pos.le hD_le 2).trans (by
    rw [hD_fac]; have h1 : DW * (Da ^ 2 * Db * dab ^ 2 * dac ^ 2) ≤ 1 :=
      mul_le_one₀ hDW1 (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Da) hDb0) (sq_nonneg dab)) (sq_nonneg dac))
        (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hDa0 hDa1) hDb0 hDb1) (sq_nonneg dab) (pow_le_one₀ hdab0 hdab1)) (sq_nonneg dac) (pow_le_one₀ hdac0 hdac1))
    calc (dab * dbc * dac * (DW * Da * Db * Dc)) ^ 2 = M2 * (DW * (Da ^ 2 * Db * dab ^ 2 * dac ^ 2)) := by dsimp only [M2]; ring
      _ ≤ M2 * 1 := mul_le_mul_of_nonneg_left h1 hM2_0
      _ = M2 := mul_one _)
  have hD4_le_M3 : D_lb ^ 4 ≤ M3 := (pow_le_pow_left₀ hD_pos.le hD_le 4).trans (by
    rw [hD_fac]
    have h1 : DW ^ 3 * Da ^ 2 * Db ^ 4 * Dc ^ 2 * dab ^ 4 * dbc ^ 4 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hDW0 hDW1)
        (pow_nonneg hDa0 2) (pow_le_one₀ hDa0 hDa1)) (pow_nonneg hDb0 4) (pow_le_one₀ hDb0 hDb1))
        (pow_nonneg hDc0 2) (pow_le_one₀ hDc0 hDc1)) (pow_nonneg hdab0 4) (pow_le_one₀ hdab0 hdab1))
        (pow_nonneg hdbc0 4) (pow_le_one₀ hdbc0 hdbc1)
    calc (dab * dbc * dac * (DW * Da * Db * Dc)) ^ 4 = M3 * (DW ^ 3 * Da ^ 2 * Db ^ 4 * Dc ^ 2 * dab ^ 4 * dbc ^ 4) := by dsimp only [M3]; ring
      _ ≤ M3 * 1 := mul_le_mul_of_nonneg_left h1 hM3_0
      _ = M3 := mul_one _)
  have hD4_le_M4 : δ ^ 8 * D_lb ^ 4 ≤ M4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_le 4) (pow_nonneg hδ.le 8)).trans (by
      rw [hD_fac]
      have h1 : DW ^ 3 * Da ^ 2 * Db ^ 2 * Dc ^ 2 ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hDW0 hDW1)
          (pow_nonneg hDa0 2) (pow_le_one₀ hDa0 hDa1)) (pow_nonneg hDb0 2) (pow_le_one₀ hDb0 hDb1))
          (pow_nonneg hDc0 2) (pow_le_one₀ hDc0 hDc1)
      calc δ ^ 8 * (dab * dbc * dac * (DW * Da * Db * Dc)) ^ 4 = M4 * (DW ^ 3 * Da ^ 2 * Db ^ 2 * Dc ^ 2) := by dsimp only [M4]; ring
        _ ≤ M4 * 1 := mul_le_mul_of_nonneg_left h1 hM4_0
        _ = M4 := mul_one _)
  have hLη : ((S2.length : ℝ) + 1) * η ≤ δ ^ 16 * D_lb ^ 8 / 16 := by
    have hpos : (0 : ℝ) < (S2.length : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hη_small hpos.le
    rwa [show ((S2.length : ℝ) + 1) * (δ ^ 16 * D_lb ^ 8 / (16 * ((S2.length : ℝ) + 1))) = δ ^ 16 * D_lb ^ 8 / 16 by field_simp] at h1
  have hpow_le : δ ^ 16 * D_lb ^ 8 ≤ D_lb ^ 4 := by
    calc δ ^ 16 * D_lb ^ 8 = (δ ^ 16 * D_lb ^ 4) * D_lb ^ 4 := by ring
      _ ≤ 1 * D_lb ^ 4 := mul_le_mul_of_nonneg_right (mul_le_one₀ (pow_le_one₀ hδ.le hδ1) (by positivity) (pow_le_one₀ hD_pos.le hD_lb_le1)) (by positivity)
      _ = D_lb ^ 4 := one_mul _
  have hD4_le_D2 : D_lb ^ 4 ≤ D_lb ^ 2 := by
    calc D_lb ^ 4 = D_lb ^ 2 * D_lb ^ 2 := by ring
      _ ≤ 1 * D_lb ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ hD_pos.le hD_lb_le1) (by positivity)
      _ = D_lb ^ 2 := one_mul _
  have hD2_le_D1 : D_lb ^ 2 ≤ D_lb := by
    calc D_lb ^ 2 = D_lb * D_lb := by ring
      _ ≤ 1 * D_lb := mul_le_mul_of_nonneg_right hD_lb_le1 hD_pos.le
      _ = D_lb := one_mul _
  let E1 := ∑ w ∈ WW, ∑ x ∈ V i0, ∑ y ∈ V j0, gW w * gA w x * gB w y * pairInd χ a x y
  let E2 := ∑ w ∈ WW, ∑ y ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0, gW w * gB w y * gC w z0 * gC w z1 * pairInd χ b y z0 * pairInd χ b y z1
  let E3c := ∑ w ∈ WW, ∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
    gW w * gA w x0 * gA w x1 * gC w z0 * gC w z1 * pairInd χ c x0 z0 * pairInd χ c x0 z1 * pairInd χ c x1 z0 * pairInd χ c x1 z1
  let I3 := ∑ x0 ∈ V i0, ∑ x1 ∈ V i0, ∑ y0 ∈ V j0, ∑ y1 ∈ V j0, ∑ z0 ∈ V k0, ∑ z1 ∈ V k0,
    (∑ w ∈ WW, gW w * gA w x0 * gA w x1 * gB w y0 * gB w y1 * gC w z0 * gC w z1) *
    (f0 x0 y0 z0 * f0 x0 y0 z1 * f0 x0 y1 z0 * f0 x0 y1 z1 * f0 x1 y0 z0 * f0 x1 y0 z1 * f0 x1 y1 z0 * f0 x1 y1 z1)
  have hF1 : E1 ≤ 2 * M1 * (VW * Xc * Yc) := by
    change E1 ≤ (M1 + ((S2.length : ℝ) + 1) * η) * (VW * Xc * Yc) at hE1_bd
    exact hE1_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hVW0 hXc0) hYc0))
  have hF2 : E2 ≤ 2 * M2 * (VW * Yc * Zc ^ 2) := by
    change E2 ≤ (M2 + 2 * ((S2.length : ℝ) + 1) * η) * (VW * Yc * Zc ^ 2) at hE2_bd
    exact hE2_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hVW0 hYc0) (sq_nonneg Zc)))
  have hF3 : E3c ≤ 2 * M3 * (VW * Xc ^ 2 * Zc ^ 2) := by
    change E3c ≤ (M3 + 4 * ((S2.length : ℝ) + 1) * η) * (VW * Xc ^ 2 * Zc ^ 2) at hE3c_bd
    exact hE3c_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hVW0 (sq_nonneg Xc)) (sq_nonneg Zc)))
  have hF4 : I3 ≤ 2 * M4 * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) := by
    change I3 ≤ (M4 + Real.sqrt (8 * ((S2.length : ℝ) + 1) * η)) * (VW * Xc ^ 2 * Yc ^ 2 * Zc ^ 2) at hI3_bd
    have hsq_in : 8 * ((S2.length : ℝ) + 1) * η ≤ (δ ^ 8 * D_lb ^ 4) ^ 2 := by
      calc 8 * ((S2.length : ℝ) + 1) * η = 8 * (((S2.length : ℝ) + 1) * η) := by ring
        _ ≤ 8 * (δ ^ 16 * D_lb ^ 8 / 16) := by linarith
        _ ≤ δ ^ 16 * D_lb ^ 8 := by have : 0 ≤ δ ^ 16 * D_lb ^ 8 := mul_nonneg (pow_nonneg hδ.le 16) (pow_nonneg hD_pos.le 8); linarith
        _ = (δ ^ 8 * D_lb ^ 4) ^ 2 := by ring
    have hsq : Real.sqrt (8 * ((S2.length : ℝ) + 1) * η) ≤ M4 :=
      (Real.sqrt_le_sqrt hsq_in).trans
        ((Real.sqrt_sq (mul_nonneg (pow_nonneg hδ.le 8) (pow_nonneg hD_pos.le 4))).le.trans hD4_le_M4)
    exact hI3_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg hVW0 (sq_nonneg Xc)) (sq_nonneg Yc)) (sq_nonneg Zc)))
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hgW_0 w) (hgArm_0 Sa w x)) (hgArm_0 Sb w y)) (pairInd_nonneg _ _ _ _)
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z0 _ => Finset.sum_nonneg fun z1 _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgW_0 w) (hgArm_0 Sb w y))
      (hgArm_0 Sc w z0)) (hgArm_0 Sc w z1)) (pairInd_nonneg _ _ _ _)) (pairInd_nonneg _ _ _ _)
  have hE3_nn : 0 ≤ E3c := Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ =>
    Finset.sum_nonneg fun z0 _ => Finset.sum_nonneg fun z1 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hgW_0 w) (hgArm_0 Sa w x0)) (hgArm_0 Sa w x1)) (hgArm_0 Sc w z0)) (hgArm_0 Sc w z1))
        (pairInd_nonneg _ _ _ _)) (pairInd_nonneg _ _ _ _)) (pairInd_nonneg _ _ _ _)) (pairInd_nonneg _ _ _ _)
  have hcomb : (∑ x ∈ Fintype.piFinset V,
        (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
        (hInd H (x i0) (x j0) (x k0) - α0) *
        (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) ^ 8 ≤
      (2 * δ * D_S2 * ∏ i : Fin m, ((V i).card : ℝ)) ^ 8 := by
    rw [hsum_rew]
    by_cases hI3_nn : 0 ≤ I3
    · have h12 := mul_le_mul (pow_le_pow_left₀ hE1_nn hF1 4) (pow_le_pow_left₀ hE2_nn hF2 2)
        (pow_nonneg hE2_nn 2) (pow_nonneg (hE1_nn.trans hF1) 4)
      have h123 := mul_le_mul h12 hF3 hE3_nn (mul_nonneg (pow_nonneg (hE1_nn.trans hF1) 4) (pow_nonneg (hE2_nn.trans hF2) 2))
      have h1234 := mul_le_mul h123 hF4 hI3_nn (mul_nonneg (mul_nonneg (pow_nonneg (hE1_nn.trans hF1) 4) (pow_nonneg (hE2_nn.trans hF2) 2)) (hE3_nn.trans hF3))
      refine hcs8.trans (h1234.trans (le_of_eq ?_))
      rw [hVprod, hD_fac]; dsimp only [M1, M2, M3, M4]; ring
    · push Not at hI3_nn
      have hprod_nn : 0 ≤ E1 ^ 4 * E2 ^ 2 * E3c := mul_nonneg (mul_nonneg (pow_nonneg hE1_nn 4) (pow_nonneg hE2_nn 2)) hE3_nn
      exact hcs8.trans ((mul_nonpos_of_nonneg_of_nonpos hprod_nn hI3_nn.le).trans (Even.pow_nonneg (by decide) _))
  have habs8 : |∑ x ∈ Fintype.piFinset V,
        (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
        (hInd H (x i0) (x j0) (x k0) - α0) *
        (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod| ^ 8 ≤
      (2 * δ * D_S2 * ∏ i : Fin m, ((V i).card : ℝ)) ^ 8 := by
    have hpe : ∀ r : ℝ, |r| ^ 8 = r ^ 8 := fun r => by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [hpe]; exact hcomb
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _))
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) (by norm_num : 8 ≠ 0)).mp habs8

private lemma oct_counting_list {m n t : ℕ}
    (H : Edges n) (V : Fin m → Finset (Fin n)) (χ : Fin n → Fin n → Fin t)
    (col : Fin m → Fin m → Fin t)
    (S2 : List (Fin m × Fin m)) (hS2_lt : ∀ e ∈ S2, e.1 < e.2) (hS2_nd : S2.Nodup)
    (δ η D_lb : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hD_pos : 0 < D_lb)
    (hD_le : D_lb ≤ (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod)
    (hη_small : η ≤ δ ^ 16 * D_lb ^ 8 / (16 * ((S2.length : ℝ) + 1)))
    (hS2_reg : ∀ e ∈ S2, IsC4Regular χ (col e.1 e.2) (V e.1) (V e.2) η)
    (E3 : List (Fin m × Fin m × Fin m))
    (hE3_nd : E3.Nodup)
    (hE3_lt : ∀ e ∈ E3, e.1 < e.2.1 ∧ e.2.1 < e.2.2)
    (hE3_S2 : ∀ e ∈ E3, (e.1, e.2.1) ∈ S2 ∧ (e.2.1, e.2.2) ∈ S2 ∧ (e.1, e.2.2) ∈ S2)
    (hE3_oct : ∀ e ∈ E3, IsOctRegular H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
      (V e.1) (V e.2.1) (V e.2.2) δ) :
    |∑ x ∈ Fintype.piFinset V,
        (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
        (E3.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod -
      (E3.map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
        (V e.1) (V e.2.1) (V e.2.2)).prod *
      (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod *
      ∏ i : Fin m, ((V i).card : ℝ)| ≤
      (2 * (E3.length : ℝ) + 1) * δ *
        (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod *
        ∏ i : Fin m, ((V i).card : ℝ) := by
  let D_S2 := (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod
  let Vp := ∏ i : Fin m, ((V i).card : ℝ)
  induction E3 with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, one_mul, List.length_nil, Nat.cast_zero, mul_zero, zero_add]
    have hcnt := c4_count_lift V χ col S2 η hη hS2_reg id S2 hS2_lt hS2_nd (fun e he => he)
    have hD_le1 : D_lb ≤ 1 := hD_le.trans (list_prod_le_one (fun _ _ => pairDens_nonneg _ _ _ _) (fun _ _ => pairDens_le_one _ _ _ _))
    have hLη : (S2.length : ℝ) * η ≤ δ * D_S2 := by
      have hpos : (0 : ℝ) < (S2.length : ℝ) + 1 := by positivity
      have h1 : ((S2.length : ℝ) + 1) * η ≤ δ ^ 16 * D_lb ^ 8 / 16 := by
        have h := mul_le_mul_of_nonneg_left hη_small hpos.le
        rwa [show ((S2.length : ℝ) + 1) * (δ ^ 16 * D_lb ^ 8 / (16 * ((S2.length : ℝ) + 1))) = δ ^ 16 * D_lb ^ 8 / 16 by field_simp] at h
      have h2 : δ ^ 16 * D_lb ^ 8 ≤ δ * D_lb := by
        calc δ ^ 16 * D_lb ^ 8 = (δ * D_lb) * (δ ^ 15 * D_lb ^ 7) := by ring
          _ ≤ (δ * D_lb) * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ (pow_le_one₀ hδ.le hδ1) (by positivity) (pow_le_one₀ hD_pos.le hD_le1)) (by positivity)
          _ = δ * D_lb := mul_one _
      have h3 : δ * D_lb ≤ δ * D_S2 := mul_le_mul_of_nonneg_left hD_le hδ.le
      have h4 : (S2.length : ℝ) * η ≤ ((S2.length : ℝ) + 1) * η := by nlinarith
      have h5 : 0 ≤ δ ^ 16 * D_lb ^ 8 := by positivity
      linarith
    exact hcnt.trans (mul_le_mul_of_nonneg_right hLη (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
  | cons e0 E3' ih =>
    rw [List.nodup_cons] at hE3_nd
    have hih := ih hE3_nd.2 (fun e he => hE3_lt e (List.mem_cons_of_mem _ he))
      (fun e he => hE3_S2 e (List.mem_cons_of_mem _ he))
      (fun e he => hE3_oct e (List.mem_cons_of_mem _ he))
    have hstep := oct_counting_single_step H V χ col S2 hS2_lt hS2_nd e0 E3'
      (hE3_lt e0 (List.mem_cons_self ..)) hE3_nd.1 (fun e he => hE3_lt e (List.mem_cons_of_mem _ he))
      (hE3_S2 e0 (List.mem_cons_self ..)) δ η D_lb hδ hδ1 hη hD_pos hD_le hη_small hS2_reg
      (hE3_oct e0 (List.mem_cons_self ..))
    let α0 := triadDens H χ (col e0.1 e0.2.1) (col e0.2.1 e0.2.2) (col e0.1 e0.2.2) (V e0.1) (V e0.2.1) (V e0.2.2)
    have hα0_0 : 0 ≤ α0 := triadDens_nonneg _ _ _ _ _ _ _ _
    have hα0_1 : α0 ≤ 1 := triadDens_le_one _ _ _ _ _ _ _ _
    let A := ∑ x ∈ Fintype.piFinset V,
      (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
      (hInd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0) *
      (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod
    let B := (∑ x ∈ Fintype.piFinset V,
      (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
      (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) -
      (E3'.map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
        (V e.1) (V e.2.1) (V e.2.2)).prod * D_S2 * Vp
    have hsplit : (∑ x ∈ Fintype.piFinset V,
          (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
          ((e0 :: E3').map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) -
        ((e0 :: E3').map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
          (V e.1) (V e.2.1) (V e.2.2)).prod * D_S2 * Vp = A + α0 * B := by
      dsimp only [A, B]; simp only [List.map_cons, List.prod_cons]
      have h1 : ∀ x ∈ Fintype.piFinset V,
          (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
            (hInd H (x e0.1) (x e0.2.1) (x e0.2.2) * (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) =
          (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
            (hInd H (x e0.1) (x e0.2.1) (x e0.2.2) - α0) * (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod +
          α0 * ((S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
            (E3'.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod) := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hB_bd : |α0 * B| ≤ (2 * (E3'.length : ℝ) + 1) * δ * D_S2 * Vp := by
      rw [abs_mul, abs_of_nonneg hα0_0]
      exact (mul_le_mul_of_nonneg_left hih hα0_0).trans
        (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity)
          (list_prod_nonneg fun _ _ => pairDens_nonneg _ _ _ _)) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) hα0_1)
    rw [show (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod = D_S2 from rfl,
        show (∏ i : Fin m, ((V i).card : ℝ)) = Vp from rfl, hsplit]
    have htri := (abs_add_le A (α0 * B)).trans (add_le_add hstep hB_bd)
    refine htri.trans (le_of_eq ?_)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma oct_counting_lemma {m n t : ℕ}
    (F : Edges m) (hF : ∀ s ∈ F, s.card = 3)
    (H : Edges n) (V : Fin m → Finset (Fin n)) (hVne : ∀ i, (V i).Nonempty)
    (hVdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (χ : Fin n → Fin n → Fin t) (col : Fin m → Fin m → Fin t)
    (α0 dmin δ η : ℝ) (hα0 : 0 < α0) (hα0_1 : α0 ≤ 1) (hdmin : 0 < dmin) (hdmin_1 : dmin ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η)
    (hδ_small : δ ≤ α0 ^ (m ^ 3) / (4 * (m : ℝ) ^ 3 + 2))
    (hη_small : η ≤ δ ^ 16 * dmin ^ (8 * m ^ 2) / (16 * ((m : ℝ) ^ 2 + 1)))
    (hpair_reg : ∀ i j : Fin m, i < j → IsC4Regular χ (col i j) (V i) (V j) η)
    (hpair_dens : ∀ i j : Fin m, i < j → dmin ≤ pairDens χ (col i j) (V i) (V j))
    (htriad_reg : ∀ i j k : Fin m, i < j → j < k → ({i, j, k} : Finset (Fin m)) ∈ F →
      IsOctRegular H χ (col i j) (col j k) (col i k) (V i) (V j) (V k) δ)
    (htriad_dens : ∀ i j k : Fin m, i < j → j < k → ({i, j, k} : Finset (Fin m)) ∈ F →
      α0 ≤ triadDens H χ (col i j) (col j k) (col i k) (V i) (V j) (V k)) :
    ∃ emb : Fin m ↪ Fin n, ∀ s ∈ F, s.map emb ∈ H := by
  classical
  let S2fin : Finset (Fin m × Fin m) := Finset.univ.filter fun e => e.1 < e.2
  let S2 : List (Fin m × Fin m) := S2fin.toList
  have hS2_nd : S2.Nodup := Finset.nodup_toList _
  have hS2_mem_iff : ∀ e : Fin m × Fin m, e ∈ S2 ↔ e.1 < e.2 := fun e => by simp [S2, S2fin]
  have hS2_len : S2.length ≤ m ^ 2 := by
    rw [Finset.length_toList]; exact (Finset.card_filter_le _ _).trans (by simp [sq])
  let E3fin : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun e => e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧ ({e.1, e.2.1, e.2.2} : Finset (Fin m)) ∈ F
  let E3 : List (Fin m × Fin m × Fin m) := E3fin.toList
  have hE3_nd : E3.Nodup := Finset.nodup_toList _
  have hE3_mem_iff : ∀ e : Fin m × Fin m × Fin m,
      e ∈ E3 ↔ e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧ ({e.1, e.2.1, e.2.2} : Finset (Fin m)) ∈ F := fun e => by
    simp [E3, E3fin]
  have hE3_len : E3.length ≤ m ^ 3 := by
    rw [Finset.length_toList]; exact (Finset.card_filter_le _ _).trans (by simp [pow_succ, mul_assoc])
  let D_lb := dmin ^ (m ^ 2)
  have hD_pos : 0 < D_lb := pow_pos hdmin _
  have hD_le : D_lb ≤ (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod := by
    have hgen : ∀ (L : List (Fin m × Fin m)), (∀ e ∈ L, dmin ≤ pairDens χ (col e.1 e.2) (V e.1) (V e.2)) →
        dmin ^ L.length ≤ (L.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod := by
      intro L; induction L with
      | nil => intro _; simp
      | cons e t ih =>
        intro hL; simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
        exact mul_le_mul (hL e (List.mem_cons_self ..)) (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))
          (pow_nonneg hdmin.le _) (pairDens_nonneg _ _ _ _)
    exact (pow_le_pow_of_le_one hdmin.le hdmin_1 hS2_len).trans
      (hgen S2 fun e he => hpair_dens e.1 e.2 ((hS2_mem_iff e).mp he))
  have hη' : η ≤ δ ^ 16 * D_lb ^ 8 / (16 * ((S2.length : ℝ) + 1)) := by
    have hpow : D_lb ^ 8 = dmin ^ (8 * m ^ 2) := by dsimp only [D_lb]; rw [← pow_mul, mul_comm]
    rw [hpow]
    have hden : (S2.length : ℝ) + 1 ≤ (m : ℝ) ^ 2 + 1 := by
      have : (S2.length : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hS2_len
      linarith
    exact hη_small.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hcnt := oct_counting_list H V χ col S2 (fun e he => (hS2_mem_iff e).mp he) hS2_nd
    δ η D_lb hδ hδ1 hη hD_pos hD_le hη'
    (fun e he => hpair_reg e.1 e.2 ((hS2_mem_iff e).mp he)) E3 hE3_nd
    (fun e he => ⟨((hE3_mem_iff e).mp he).1, ((hE3_mem_iff e).mp he).2.1⟩)
    (fun e he => let h := (hE3_mem_iff e).mp he; ⟨(hS2_mem_iff _).mpr h.1, (hS2_mem_iff _).mpr h.2.1, (hS2_mem_iff _).mpr (h.1.trans h.2.1)⟩)
    (fun e he => let h := (hE3_mem_iff e).mp he; htriad_reg e.1 e.2.1 e.2.2 h.1 h.2.1 h.2.2)
  have hα_ge : α0 ^ (m ^ 3) ≤
      (E3.map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
        (V e.1) (V e.2.1) (V e.2.2)).prod := by
    have hgen : ∀ (L : List (Fin m × Fin m × Fin m)),
        (∀ e ∈ L, α0 ≤ triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2)) →
        α0 ^ L.length ≤ (L.map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2) (V e.1) (V e.2.1) (V e.2.2)).prod := by
      intro L; induction L with
      | nil => intro _; simp
      | cons e t ih =>
        intro hL; simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
        exact mul_le_mul (hL e (List.mem_cons_self ..)) (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))
          (pow_nonneg hα0.le _) (triadDens_nonneg _ _ _ _ _ _ _ _)
    exact (pow_le_pow_of_le_one hα0.le hα0_1 hE3_len).trans
      (hgen E3 fun e he => let h := (hE3_mem_iff e).mp he; htriad_dens e.1 e.2.1 e.2.2 h.1 h.2.1 h.2.2)
  have herr_lt : (2 * (E3.length : ℝ) + 1) * δ < α0 ^ (m ^ 3) := by
    have hlen : (E3.length : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hE3_len
    have h1 := mul_le_mul (show 2 * (E3.length : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 3 + 1 by linarith) hδ_small hδ.le (by positivity)
    have h2 : (2 * (m : ℝ) ^ 3 + 1) * (α0 ^ (m ^ 3) / (4 * (m : ℝ) ^ 3 + 2)) = α0 ^ (m ^ 3) / 2 := by
      have hne : (2 * (m : ℝ) ^ 3 + 1) ≠ 0 := by positivity
      rw [show 4 * (m : ℝ) ^ 3 + 2 = 2 * (2 * (m : ℝ) ^ 3 + 1) by ring]; field_simp
    have h3 : 0 < α0 ^ (m ^ 3) := pow_pos hα0 _
    linarith
  have hVp_pos : 0 < ∏ i : Fin m, ((V i).card : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hVne i).card_pos
  have hDS2_pos : 0 < (S2.map fun e => pairDens χ (col e.1 e.2) (V e.1) (V e.2)).prod := lt_of_lt_of_le hD_pos hD_le
  have hsum_pos : 0 < ∑ x ∈ Fintype.piFinset V,
      (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
      (E3.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod := by
    have hlo := (abs_le.mp hcnt).1
    have hdiff := mul_pos (show 0 < (E3.map fun e => triadDens H χ (col e.1 e.2.1) (col e.2.1 e.2.2) (col e.1 e.2.2)
        (V e.1) (V e.2.1) (V e.2.2)).prod - (2 * (E3.length : ℝ) + 1) * δ by linarith) (mul_pos hDS2_pos hVp_pos)
    linarith
  have hex : ∃ x ∈ Fintype.piFinset V,
      0 < (S2.map fun e => pairInd χ (col e.1 e.2) (x e.1) (x e.2)).prod *
        (E3.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
  obtain ⟨x, hx_mem, hx_pos⟩ := hex
  simp only [Fintype.mem_piFinset] at hx_mem
  have hx_inj : Function.Injective x := fun i j hij => by
    by_contra hne; exact Finset.disjoint_left.mp (hVdisj i j hne) (hx_mem i) (hij ▸ hx_mem j)
  refine ⟨⟨x, hx_inj⟩, fun s hs => ?_⟩
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp (hF s hs)
  have hsort : ∃ a' b' c' : Fin m, a' < b' ∧ b' < c' ∧ ({a', b', c'} : Finset (Fin m)) = {u, v, w} := by
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huw with h2 | h2 <;>
      rcases lt_or_gt_of_ne hvw with h3 | h3
    · exact ⟨u, v, w, h1, h3, rfl⟩
    · exact ⟨u, w, v, h2, h3, by ext z; simp; tauto⟩
    · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
    · exact ⟨w, u, v, h2, h1, by ext z; simp; tauto⟩
    · exact ⟨v, u, w, h1, h2, by ext z; simp; tauto⟩
    · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
    · exact ⟨v, w, u, h3, h2, by ext z; simp; tauto⟩
    · exact ⟨w, v, u, h3, h1, by ext z; simp; tauto⟩
  obtain ⟨a', b', c', hab, hbc, hset⟩ := hsort
  have hmemE3 : (a', b', c') ∈ E3 := (hE3_mem_iff _).mpr ⟨hab, hbc, hset.symm ▸ hs⟩
  have hh_ne0 : hInd H (x a') (x b') (x c') ≠ 0 := by
    intro h0
    have hE3_0 : (E3.map fun e => hInd H (x e.1) (x e.2.1) (x e.2.2)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨(a', b', c'), hmemE3, h0⟩)
    rw [hE3_0, mul_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  have hHin : ({x a', x b', x c'} : Finset (Fin n)) ∈ H := by
    unfold hInd at hh_ne0; by_contra hnot; exact hh_ne0 (by simp [hnot])
  rw [← hset]; simpa [Finset.map_insert, Finset.map_singleton] using hHin

private lemma ramsey_hypergraph_vec : ∀ (k c : ℕ), 0 < c → ∀ ms : Fin c → ℕ,
    ∃ N : ℕ, ∀ χ : Finset (Fin N) → Fin c,
      ∃ (col : Fin c) (U : Finset (Fin N)),
        U.card = ms col ∧ ∀ e ⊆ U, e.card = k → χ e = col := by
  intro k
  induction k with
  | zero =>
    intro c hc ms
    let N : ℕ := ∑ i : Fin c, ms i
    refine ⟨N, fun χ => ?_⟩
    let col := χ ∅
    have hle : ms col ≤ (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ col)
    obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨col, U, hUcard, fun e _ he0 => ?_⟩
    rw [Finset.card_eq_zero.mp he0]
  | succ k ihk =>
    intro c hc ms
    -- Strong induction on ∑ i, ms i
    suffices ∀ S : ℕ, ∀ ms : Fin c → ℕ, (∑ i : Fin c, ms i) = S →
        ∃ N : ℕ, ∀ χ : Finset (Fin N) → Fin c,
          ∃ (col : Fin c) (U : Finset (Fin N)),
            U.card = ms col ∧ ∀ e ⊆ U, e.card = k + 1 → χ e = col from
      this (∑ i, ms i) ms rfl
    intro S
    induction S using Nat.strong_induction_on with
    | h S ihS =>
      intro ms hsum
      by_cases hsmall : ∃ col : Fin c, ms col ≤ k
      · rcases hsmall with ⟨col, hcol⟩
        refine ⟨ms col, fun _ => ⟨col, Finset.univ, by simp, fun e _ he => ?_⟩⟩
        have hle : e.card ≤ ms col := by
          calc e.card ≤ (Finset.univ : Finset (Fin (ms col))).card := Finset.card_le_card (Finset.subset_univ e)
            _ = ms col := by simp
        omega
      · push Not at hsmall
        have hsub_ex : ∀ col : Fin c, ∃ Ncol : ℕ,
            ∀ χ : Finset (Fin Ncol) → Fin c,
              ∃ (col' : Fin c) (U : Finset (Fin Ncol)),
                U.card = Function.update ms col (ms col - 1) col' ∧
                ∀ e ⊆ U, e.card = k + 1 → χ e = col' := by
          intro col
          have hlt : ∑ i : Fin c, Function.update ms col (ms col - 1) i < S := by
            rw [← hsum]
            have h1 := Finset.add_sum_erase Finset.univ ms (Finset.mem_univ col)
            have h2 := Finset.add_sum_erase Finset.univ (Function.update ms col (ms col - 1)) (Finset.mem_univ col)
            have heq : ∑ i ∈ Finset.univ.erase col, Function.update ms col (ms col - 1) i =
                ∑ i ∈ Finset.univ.erase col, ms i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ ms
            have hpos : 0 < ms col := by have := hsmall col; omega
            simp only [Function.update_self] at h2
            omega
          exact ihS _ hlt _ rfl
        choose Ncol hNcol using hsub_ex
        let M : ℕ := Finset.univ.sup Ncol
        obtain ⟨R, hR⟩ := ihk c hc (fun _ => M)
        refine ⟨R + 1, fun χ => ?_⟩
        let v0 : Fin (R + 1) := ⟨R, Nat.lt_succ_self R⟩
        let emb : Fin R ↪ Fin (R + 1) := Fin.castSuccEmb
        have hv0_not_mem : ∀ f : Finset (Fin R), v0 ∉ f.map emb := by
          intro f hf
          simp only [Finset.mem_map, emb, Fin.castSuccEmb_apply] at hf
          rcases hf with ⟨x, _, hx⟩
          have := congrArg Fin.val hx
          simp [v0] at this
          omega
        let χ' : Finset (Fin R) → Fin c := fun f => χ (insert v0 (f.map emb))
        obtain ⟨col, W, hWcard, hWmono⟩ := hR χ'
        have hleM : Ncol col ≤ W.card := by
          rw [hWcard]
          exact Finset.le_sup (f := Ncol) (Finset.mem_univ col)
        obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hleM
        let iso : Fin (Ncol col) ≃o W' := W'.orderIsoOfFin hW'card
        let g : Fin (Ncol col) ↪ Fin R := ⟨fun i => (iso i).1, fun a b hab => iso.injective (Subtype.ext hab)⟩
        let g' : Fin (Ncol col) ↪ Fin (R + 1) := g.trans emb
        let χW : Finset (Fin (Ncol col)) → Fin c := fun e => χ (e.map g')
        obtain ⟨col', U', hU'card, hU'mono⟩ := hNcol col χW
        by_cases hcc : col' = col
        · subst hcc
          simp only [Function.update_self] at hU'card
          refine ⟨col', insert v0 (U'.map g'), ?_, ?_⟩
          · have hnot : v0 ∉ U'.map g' := by
              have hsub : U'.map g' = (U'.map g).map emb := by
                ext x; simp [g', Finset.mem_map]
              rw [hsub]; exact hv0_not_mem _
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hU'card]
            have := hsmall col'; omega
          · intro e hesub hecard
            by_cases hv0 : v0 ∈ e
            · have herase : e.erase v0 ⊆ U'.map g' := by
                intro x hx
                have hx1 := Finset.mem_erase.mp hx
                have hx2 := hesub hx1.2
                simp only [Finset.mem_insert] at hx2
                rcases hx2 with rfl | hmem
                · exact absurd rfl hx1.1
                · exact hmem
              have hmap_sub : U'.map g' = (U'.map g).map emb := by
                ext x; simp [g', Finset.mem_map]
              -- Pull e.erase v0 back along emb into Fin R
              let f : Finset (Fin R) := (U'.map g).filter (fun y => emb y ∈ e.erase v0)
              have hf_map : f.map emb = e.erase v0 := by
                ext x
                simp only [Finset.mem_map, f, Finset.mem_filter]
                constructor
                · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
                · intro hx
                  have hx' := hmap_sub ▸ herase hx
                  simp only [Finset.mem_map] at hx'
                  rcases hx' with ⟨y, hyU, rfl⟩
                  exact ⟨y, ⟨hyU, hx⟩, rfl⟩
              have hf_sub : f ⊆ W := by
                intro y hy
                have hyU : y ∈ U'.map g := (Finset.mem_filter.mp hy).1
                simp only [Finset.mem_map] at hyU
                rcases hyU with ⟨z, _, rfl⟩
                exact hW'sub (iso z).2
              have hf_card : f.card = k := by
                have h1 : (f.map emb).card = k := by
                  rw [hf_map, Finset.card_erase_of_mem hv0, hecard]; omega
                rwa [Finset.card_map] at h1
              have he_eq : e = insert v0 (f.map emb) := by
                rw [hf_map, Finset.insert_erase hv0]
              rw [he_eq]
              exact hWmono f hf_sub hf_card
            · have hesub' : e ⊆ U'.map g' := by
                intro x hx
                have hx2 := hesub hx
                simp only [Finset.mem_insert] at hx2
                rcases hx2 with rfl | hmem
                · exact absurd hx hv0
                · exact hmem
              let f' : Finset (Fin (Ncol col')) := U'.filter (fun z => g' z ∈ e)
              have hf'_map : f'.map g' = e := by
                ext x
                simp only [Finset.mem_map, f', Finset.mem_filter]
                constructor
                · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
                · intro hx
                  have hx' := hesub' hx
                  simp only [Finset.mem_map] at hx'
                  rcases hx' with ⟨z, hz, rfl⟩
                  exact ⟨z, ⟨hz, hx⟩, rfl⟩
              have hf'_card : f'.card = k + 1 := by
                rw [← Finset.card_map g', hf'_map, hecard]
              rw [← hf'_map]
              exact hU'mono f' (Finset.filter_subset _ _) hf'_card
        · rw [Function.update_of_ne hcc] at hU'card
          refine ⟨col', U'.map g', by rw [Finset.card_map, hU'card], ?_⟩
          intro e hesub hecard
          let f' : Finset (Fin (Ncol col)) := U'.filter (fun z => g' z ∈ e)
          have hf'_map : f'.map g' = e := by
            ext x
            simp only [Finset.mem_map, f', Finset.mem_filter]
            constructor
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
            · intro hx
              have hx' := hesub hx
              simp only [Finset.mem_map] at hx'
              rcases hx' with ⟨z, hz, rfl⟩
              exact ⟨z, ⟨hz, hx⟩, rfl⟩
          have hf'_card : f'.card = k + 1 := by
            rw [← Finset.card_map g', hf'_map, hecard]
          rw [← hf'_map]
          exact hU'mono f' (Finset.filter_subset _ _) hf'_card

lemma ramsey_hypergraph_fintype (k m : ℕ) (α : Type*) [Fintype α] [Nonempty α] :
    ∃ N : ℕ, ∀ χ : Finset (Fin N) → α,
      ∃ (col : α) (U : Finset (Fin N)),
        U.card = m ∧ ∀ e ⊆ U, e.card = k → χ e = col := by
  have hc : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨N, hN⟩ := ramsey_hypergraph_vec k (Fintype.card α) hc (fun _ => m)
  let eqv := Fintype.equivFin α
  refine ⟨N, fun χ => ?_⟩
  obtain ⟨col, U, hUcard, hUmono⟩ := hN (fun e => eqv (χ e))
  refine ⟨eqv.symm col, U, hUcard, fun e hesub hecard => ?_⟩
  have h := hUmono e hesub hecard
  exact eqv.injective (by simpa using h)


/-!
### Section 1.5: Uniformly Dense to Reduced 3-Graph Transfer
-/

private lemma sum_piFinset_const_three_coords {α : Type*} [DecidableEq α] {r : ℕ}
    (T : Finset α) {i j k : Fin r} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : α → α → α → ℝ) :
    ∑ samp ∈ Fintype.piFinset (fun _ : Fin r => T), h (samp i) (samp j) (samp k) =
      (T.card : ℝ) ^ (r - 3) * ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, h a b c := by
  let W := {w : Fin r // w ≠ i ∧ w ≠ j ∧ w ≠ k}
  let SW := Fintype.piFinset (fun _ : W => T)
  have hbij : ∑ samp ∈ Fintype.piFinset (fun _ : Fin r => T), h (samp i) (samp j) (samp k) =
      ∑ p ∈ SW ×ˢ (T ×ˢ (T ×ˢ T)), h p.2.1 p.2.2.1 p.2.2.2 := by
    symm
    refine Finset.sum_bij
      (fun p _ w => if hw : w ≠ i ∧ w ≠ j ∧ w ≠ k then p.1 ⟨w, hw⟩
        else if w = i then p.2.1 else if w = j then p.2.2.1 else p.2.2.2) ?_ ?_ ?_ ?_
    · intro p hp; simp only [SW, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro w; split_ifs with h1 h2 h3
      · exact hp.1 ⟨w, h1⟩
      · exact hp.2.1
      · exact hp.2.2.1
      · exact hp.2.2.2
    · intro p1 _ p2 _ heq
      have hi := congrFun heq i; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte, ↓reduceIte] at hi
      have hj := congrFun heq j; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceDIte, hij.symm, ↓reduceIte] at hj
      have hk := congrFun heq k; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte, hik.symm, hjk.symm, ↓reduceIte] at hk
      refine Prod.ext (funext fun ⟨w, hw⟩ => ?_) (Prod.ext hi (Prod.ext hj hk))
      have := congrFun heq w; simpa [hw] using this
    · intro samp hs; simp only [Fintype.mem_piFinset] at hs
      refine ⟨(fun w => samp w.1, samp i, samp j, samp k), by simp [SW, hs], funext fun w => ?_⟩
      split_ifs with h1 h2 h3
      · rfl
      · subst h2; rfl
      · subst h3; rfl
      · have h4 : w = k := by tauto
        subst h4; rfl
    · intro p _; simp [hij.symm, hik.symm, hjk.symm]
  rw [hbij, Finset.sum_product]
  have hr : ∀ x ∈ SW, ∑ y ∈ T ×ˢ (T ×ˢ T), h (x, y).2.1 (x, y).2.2.1 (x, y).2.2.2 =
      ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, h a b c := fun _ _ => by simp only [Finset.sum_product]
  rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : SW.card = T.card ^ (r - 3) := by
    simp only [SW, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    have hc : Fintype.card W = r - 3 := by
      rw [Fintype.card_subtype]
      have heq : (Finset.univ.filter fun w : Fin r => w ≠ i ∧ w ≠ j ∧ w ≠ k) = ((Finset.univ.erase i).erase j).erase k := by
        ext w; simp; tauto
      rw [heq, Finset.card_erase_of_mem (by simp [hik.symm, hjk.symm]),
          Finset.card_erase_of_mem (by simp [hij.symm]),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hc]
  exact_mod_cast hcard

private lemma clean_subset_first_moment {n R M q t : ℕ}
    (hR : 3 ≤ R) (hM : 4 * R ^ 2 ≤ M) (hq : 0 < q)
    (H : Edges n) (V : Fin M → Finset (Fin n))
    (χ : Fin n → Fin n → Fin t) (δ η γ_tr : ℝ) (hγ : 0 < γ_tr)
    (hirr2 : (irregPairCount V χ η : ℝ) < (1 / (4 * (R : ℝ) ^ 2)) * (M : ℝ) ^ 2)
    (hbad3 : badTriadWeight H V χ δ η < (γ_tr / (4 * (R : ℝ) ^ 3)) * ((M : ℝ) * (q : ℝ)) ^ 3) :
    ∃ f : Fin R → Fin M, StrictMono f ∧
      (∀ u v : Fin R, u ≠ v → ∀ a : Fin t, IsC4Regular χ a (V (f u)) (V (f v)) η) ∧
      (∀ u v w : Fin R, u ≠ v → v ≠ w → u ≠ w →
        (by classical
          exact ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if ¬ (IsC4Regular χ a (V (f u)) (V (f v)) η ∧ IsC4Regular χ b (V (f v)) (V (f w)) η ∧
                  IsC4Regular χ c (V (f u)) (V (f w)) η ∧ IsOctRegular H χ a b c (V (f u)) (V (f v)) (V (f w)) δ)
            then triadCount χ a b c (V (f u)) (V (f v)) (V (f w)) else 0) ≤ γ_tr * (q : ℝ) ^ 3) := by
  classical
  have hM_pos : 0 < M := by nlinarith
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hR_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let Ω : Finset (Fin R → Fin M) := Fintype.piFinset (fun _ : Fin R => (Finset.univ : Finset (Fin M)))
  have hΩ_card : (Ω.card : ℝ) = (M : ℝ) ^ R := by simp [Ω]
  let badCell : Fin M → Fin M → Fin M → ℝ := fun i j k =>
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if ¬ (IsC4Regular χ a (V i) (V j) η ∧ IsC4Regular χ b (V j) (V k) η ∧
              IsC4Regular χ c (V i) (V k) η ∧ IsOctRegular H χ a b c (V i) (V j) (V k) δ)
        then triadCount χ a b c (V i) (V j) (V k) else 0
    else 0
  let badP : Fin M → Fin M → ℝ := fun i j =>
    if i ≠ j ∧ ∃ a : Fin t, ¬ IsC4Regular χ a (V i) (V j) η then 1 else 0
  let cost : (Fin R → Fin M) → ℝ := fun g =>
    (∑ u : Fin R, ∑ v : Fin R, if u ≠ v then (if g u = g v then (1 : ℝ) else 0) else 0) +
    (∑ u : Fin R, ∑ v : Fin R, if u ≠ v then badP (g u) (g v) else 0) +
    (∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R, if u ≠ v ∧ v ≠ w ∧ u ≠ w then badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) else 0)
  have hsum1 : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then (if g u = g v then (1 : ℝ) else 0) else 0) ≤
      (1 / 4 : ℝ) * (M : ℝ) ^ R := by
    have hsw : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then (if g u = g v then (1 : ℝ) else 0) else 0) =
        ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then ∑ g ∈ Ω, (if g u = g v then (1 : ℝ) else 0) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u ≠ v <;> simp [huv]
    rw [hsw]
    have hterm : ∀ u v : Fin R, (if u ≠ v then ∑ g ∈ Ω, (if g u = g v then (1 : ℝ) else 0) else 0) ≤ (M : ℝ) ^ (R - 1) := by
      intro u v; by_cases huv : u ≠ v
      · rw [if_pos huv, sum_piFinset_const_two_coords Finset.univ huv (fun a b => if a = b then (1 : ℝ) else 0)]
        have hdiag : (∑ a : Fin M, ∑ b : Fin M, if a = b then (1 : ℝ) else 0) = (M : ℝ) := by simp
        rw [hdiag, Finset.card_univ, Fintype.card_fin, ← pow_succ, show R - 2 + 1 = R - 1 by omega]
      · rw [if_neg huv]; positivity
    calc _ ≤ ∑ _u : Fin R, ∑ _v : Fin R, (M : ℝ) ^ (R - 1) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
      _ = (R : ℝ) ^ 2 * (M : ℝ) ^ (R - 1) := by simp [sq, mul_assoc]
      _ ≤ ((1 / 4 : ℝ) * (M : ℝ)) * (M : ℝ) ^ (R - 1) := by
          have h4 : 4 * (R : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 4 : ℝ) * (M : ℝ) ^ R := by
          rw [mul_assoc, ← pow_succ', show R - 1 + 1 = R by omega]
  have hsum2 : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then badP (g u) (g v) else 0) <
      (1 / 4 : ℝ) * (M : ℝ) ^ R := by
    have hsw : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then badP (g u) (g v) else 0) =
        ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then ∑ g ∈ Ω, badP (g u) (g v) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u ≠ v <;> simp [huv]
    rw [hsw]
    have hbadP_sum : ∑ i : Fin M, ∑ j : Fin M, badP i j = (irregPairCount V χ η : ℝ) := by
      unfold irregPairCount; rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [badP]; split_ifs <;> simp
    have hterm : ∀ u v : Fin R, (if u ≠ v then ∑ g ∈ Ω, badP (g u) (g v) else 0) ≤
        (M : ℝ) ^ (R - 2) * (irregPairCount V χ η : ℝ) := by
      intro u v; by_cases huv : u ≠ v
      · rw [if_pos huv, sum_piFinset_const_two_coords Finset.univ huv badP, hbadP_sum, Finset.card_univ, Fintype.card_fin]
      · rw [if_neg huv]; positivity
    have hle : (∑ u : Fin R, ∑ v : Fin R, if u ≠ v then ∑ g ∈ Ω, badP (g u) (g v) else 0) ≤
        (R : ℝ) ^ 2 * ((M : ℝ) ^ (R - 2) * (irregPairCount V χ η : ℝ)) := by
      calc _ ≤ ∑ _u : Fin R, ∑ _v : Fin R, ((M : ℝ) ^ (R - 2) * (irregPairCount V χ η : ℝ)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
        _ = _ := by simp [sq, mul_assoc]
    have hlt : (R : ℝ) ^ 2 * ((M : ℝ) ^ (R - 2) * (irregPairCount V χ η : ℝ)) <
        (R : ℝ) ^ 2 * ((M : ℝ) ^ (R - 2) * ((1 / (4 * (R : ℝ) ^ 2)) * (M : ℝ) ^ 2)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hirr2 (by positivity)) (by positivity)
    have heq : (R : ℝ) ^ 2 * ((M : ℝ) ^ (R - 2) * ((1 / (4 * (R : ℝ) ^ 2)) * (M : ℝ) ^ 2)) = (1 / 4 : ℝ) * (M : ℝ) ^ R := by
      have hpow : (M : ℝ) ^ (R - 2) * (M : ℝ) ^ 2 = (M : ℝ) ^ R := by rw [← pow_add, show R - 2 + 2 = R by omega]
      calc _ = ((R : ℝ) ^ 2 * (1 / (4 * (R : ℝ) ^ 2))) * ((M : ℝ) ^ (R - 2) * (M : ℝ) ^ 2) := by ring
        _ = (1 / 4 : ℝ) * (M : ℝ) ^ R := by rw [hpow]; field_simp
    linarith
  have hsum3 : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R,
        if u ≠ v ∧ v ≠ w ∧ u ≠ w then badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) else 0) <
      (1 / 4 : ℝ) * (M : ℝ) ^ R := by
    have hsw : (∑ g ∈ Ω, ∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R,
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) else 0) =
        ∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R,
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then (∑ g ∈ Ω, badCell (g u) (g v) (g w)) / (γ_tr * (q : ℝ) ^ 3) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : u ≠ v ∧ v ≠ w ∧ u ≠ w
      · simp only [if_pos h, Finset.sum_div]
      · simp [h]
    rw [hsw]
    have hbad3_eq : ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, badCell i j k = badTriadWeight H V χ δ η := rfl
    have hterm : ∀ u v w : Fin R,
        (if u ≠ v ∧ v ≠ w ∧ u ≠ w then (∑ g ∈ Ω, badCell (g u) (g v) (g w)) / (γ_tr * (q : ℝ) ^ 3) else 0) ≤
        ((M : ℝ) ^ (R - 3) * badTriadWeight H V χ δ η) / (γ_tr * (q : ℝ) ^ 3) := by
      intro u v w; by_cases h : u ≠ v ∧ v ≠ w ∧ u ≠ w
      · rw [if_pos h, sum_piFinset_const_three_coords Finset.univ h.1 h.2.1 h.2.2 badCell, hbad3_eq, Finset.card_univ, Fintype.card_fin]
      · rw [if_neg h]
        refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
        unfold badTriadWeight
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact triadCount_nonneg _ _ _ _ _ _ _
          exact le_rfl
    have hle : (∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R,
          if u ≠ v ∧ v ≠ w ∧ u ≠ w then (∑ g ∈ Ω, badCell (g u) (g v) (g w)) / (γ_tr * (q : ℝ) ^ 3) else 0) ≤
        (R : ℝ) ^ 3 * (((M : ℝ) ^ (R - 3) * badTriadWeight H V χ δ η) / (γ_tr * (q : ℝ) ^ 3)) := by
      calc _ ≤ ∑ _u : Fin R, ∑ _v : Fin R, ∑ _w : Fin R,
              (((M : ℝ) ^ (R - 3) * badTriadWeight H V χ δ η) / (γ_tr * (q : ℝ) ^ 3)) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hterm u v w
        _ = _ := by simp [pow_succ, mul_assoc]
    have hlt : (R : ℝ) ^ 3 * (((M : ℝ) ^ (R - 3) * badTriadWeight H V χ δ η) / (γ_tr * (q : ℝ) ^ 3)) <
        (R : ℝ) ^ 3 * (((M : ℝ) ^ (R - 3) * ((γ_tr / (4 * (R : ℝ) ^ 3)) * ((M : ℝ) * (q : ℝ)) ^ 3)) / (γ_tr * (q : ℝ) ^ 3)) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hbad3 (by positivity)) (by positivity)) (by positivity)
    have heq : (R : ℝ) ^ 3 * (((M : ℝ) ^ (R - 3) * ((γ_tr / (4 * (R : ℝ) ^ 3)) * ((M : ℝ) * (q : ℝ)) ^ 3)) / (γ_tr * (q : ℝ) ^ 3)) =
        (1 / 4 : ℝ) * (M : ℝ) ^ R := by
      have hpow : (M : ℝ) ^ (R - 3) * (M : ℝ) ^ 3 = (M : ℝ) ^ R := by rw [← pow_add, show R - 3 + 3 = R by omega]
      have hq3 : (q : ℝ) ^ 3 ≠ 0 := by positivity
      have hR3 : (R : ℝ) ^ 3 ≠ 0 := by positivity
      calc _ = ((R : ℝ) ^ 3 * (γ_tr / (4 * (R : ℝ) ^ 3)) * (q : ℝ) ^ 3 / (γ_tr * (q : ℝ) ^ 3)) * ((M : ℝ) ^ (R - 3) * (M : ℝ) ^ 3) := by ring
        _ = (1 / 4 : ℝ) * (M : ℝ) ^ R := by rw [hpow]; field_simp [hγ.ne', hq3, hR3]
    linarith
  have htot : ∑ g ∈ Ω, cost g < (M : ℝ) ^ R := by
    simp only [cost, Finset.sum_add_distrib]
    have : 0 < (M : ℝ) ^ R := by positivity
    linarith
  have hex : ∃ g ∈ Ω, cost g < 1 := by
    by_contra hall; push Not at hall
    have hge : (M : ℝ) ^ R ≤ ∑ g ∈ Ω, cost g := by
      calc (M : ℝ) ^ R = ∑ _g ∈ Ω, (1 : ℝ) := by simp [hΩ_card]
        _ ≤ ∑ g ∈ Ω, cost g := Finset.sum_le_sum hall
    linarith
  obtain ⟨g, _, hcost⟩ := hex
  have hnn1 : 0 ≤ ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then (if g u = g v then (1 : ℝ) else 0) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : 0 ≤ ∑ u : Fin R, ∑ v : Fin R, if u ≠ v then badP (g u) (g v) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [badP]; split_ifs <;> norm_num
  have hnn3 : 0 ≤ ∑ u : Fin R, ∑ v : Fin R, ∑ w : Fin R,
      if u ≠ v ∧ v ≠ w ∧ u ≠ w then badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · refine div_nonneg ?_ (by positivity)
        dsimp only [badCell]; split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs; exact le_rfl; exact triadCount_nonneg _ _ _ _ _ _ _
        · exact le_rfl
      · exact le_rfl
  have hginj : Function.Injective g := by
    intro u v heq; by_contra huv
    have h1 : (1 : ℝ) ≤ ∑ u' : Fin R, ∑ v' : Fin R, if u' ≠ v' then (if g u' = g v' then (1 : ℝ) else 0) else 0 := by
      have hle1 := Finset.single_le_sum (f := fun v' : Fin R => if u ≠ v' then (if g u = g v' then (1 : ℝ) else 0) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ v)
      have hle2 := Finset.single_le_sum (f := fun u' : Fin R => ∑ v' : Fin R, if u' ≠ v' then (if g u' = g v' then (1 : ℝ) else 0) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
      simpa [huv, heq] using hle1.trans hle2
    linarith
  have hgreg : ∀ u v : Fin R, u ≠ v → ∀ a : Fin t, IsC4Regular χ a (V (g u)) (V (g v)) η := by
    intro u v huv a; by_contra hnot
    have h1 : (1 : ℝ) ≤ ∑ u' : Fin R, ∑ v' : Fin R, if u' ≠ v' then badP (g u') (g v') else 0 := by
      have hbp : badP (g u) (g v) = 1 := by dsimp only [badP]; rw [if_pos ⟨hginj.ne huv, ⟨a, hnot⟩⟩]
      have hle1 := Finset.single_le_sum (f := fun v' : Fin R => if u ≠ v' then badP (g u) (g v') else 0)
        (fun _ _ => by dsimp only [badP]; split_ifs <;> norm_num) (Finset.mem_univ v)
      have hle2 := Finset.single_le_sum (f := fun u' : Fin R => ∑ v' : Fin R, if u' ≠ v' then badP (g u') (g v') else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [badP]; split_ifs <;> norm_num) (Finset.mem_univ u)
      simpa [huv, hbp] using hle1.trans hle2
    linarith
  have hgbad : ∀ u v w : Fin R, u ≠ v → v ≠ w → u ≠ w → badCell (g u) (g v) (g w) ≤ γ_tr * (q : ℝ) ^ 3 := by
    intro u v w huv hvw huw
    have hterm_nn : ∀ u' v' w' : Fin R,
        0 ≤ (if u' ≠ v' ∧ v' ≠ w' ∧ u' ≠ w' then badCell (g u') (g v') (g w') / (γ_tr * (q : ℝ) ^ 3) else 0) :=
      fun _ _ _ => by
        split_ifs
        · refine div_nonneg ?_ (by positivity)
          dsimp only [badCell]; split_ifs
          · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs; exact le_rfl; exact triadCount_nonneg _ _ _ _ _ _ _
          · exact le_rfl
        · exact le_rfl
    have hle1 := Finset.single_le_sum (f := fun w' => if u ≠ v ∧ v ≠ w' ∧ u ≠ w' then badCell (g u) (g v) (g w') / (γ_tr * (q : ℝ) ^ 3) else 0)
      (fun w' _ => hterm_nn u v w') (Finset.mem_univ w)
    have hle2 := Finset.single_le_sum (f := fun v' => ∑ w', if u ≠ v' ∧ v' ≠ w' ∧ u ≠ w' then badCell (g u) (g v') (g w') / (γ_tr * (q : ℝ) ^ 3) else 0)
      (fun v' _ => Finset.sum_nonneg fun w' _ => hterm_nn u v' w') (Finset.mem_univ v)
    have hle3 := Finset.single_le_sum (f := fun u' => ∑ v', ∑ w', if u' ≠ v' ∧ v' ≠ w' ∧ u' ≠ w' then badCell (g u') (g v') (g w') / (γ_tr * (q : ℝ) ^ 3) else 0)
      (fun u' _ => Finset.sum_nonneg fun v' _ => Finset.sum_nonneg fun w' _ => hterm_nn u' v' w') (Finset.mem_univ u)
    have hdiv_lt : badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) < 1 := by
      have h0 : badCell (g u) (g v) (g w) / (γ_tr * (q : ℝ) ^ 3) ≤
          ∑ u' : Fin R, ∑ v' : Fin R, ∑ w' : Fin R,
            if u' ≠ v' ∧ v' ≠ w' ∧ u' ≠ w' then badCell (g u') (g v') (g w') / (γ_tr * (q : ℝ) ^ 3) else 0 := by
        simpa [huv, hvw, huw] using (hle1.trans hle2).trans hle3
      linarith
    exact ((div_lt_one (by positivity)).mp hdiv_lt).le
  -- Sort image of g to get StrictMono f
  let S := (Finset.univ : Finset (Fin R)).image g
  have hScard : S.card = R := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  let f : Fin R → Fin M := fun u => (S.orderIsoOfFin hScard u : Fin M)
  have hf_mono : StrictMono f := fun u v huv => (S.orderIsoOfFin hScard).lt_iff_lt.mpr huv
  have hf_mem : ∀ u : Fin R, ∃ u' : Fin R, f u = g u' := fun u => by
    have := (S.orderIsoOfFin hScard u).2; simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at this
    obtain ⟨u', hu'⟩ := this; exact ⟨u', hu'.symm⟩
  refine ⟨f, hf_mono, fun u v huv a => ?_, fun u v w huv hvw huw => ?_⟩
  · obtain ⟨u', hu'⟩ := hf_mem u; obtain ⟨v', hv'⟩ := hf_mem v
    have hne : u' ≠ v' := fun h => hf_mono.injective.ne huv (hu'.trans ((congrArg g h).trans hv'.symm))
    rw [hu', hv']; exact hgreg u' v' hne a
  · obtain ⟨u', hu'⟩ := hf_mem u; obtain ⟨v', hv'⟩ := hf_mem v; obtain ⟨w', hw'⟩ := hf_mem w
    have h1 : u' ≠ v' := fun h => hf_mono.injective.ne huv (hu'.trans ((congrArg g h).trans hv'.symm))
    have h2 : v' ≠ w' := fun h => hf_mono.injective.ne hvw (hv'.trans ((congrArg g h).trans hw'.symm))
    have h3 : u' ≠ w' := fun h => hf_mono.injective.ne huw (hu'.trans ((congrArg g h).trans hw'.symm))
    have hbd := hgbad u' v' w' h1 h2 h3
    dsimp only [badCell] at hbd
    rw [if_pos ⟨hginj.ne h1, hginj.ne h2, hginj.ne h3⟩] at hbd
    simpa [hu', hv', hw'] using hbd

private lemma sparse_clique_contradicts_ud {n M q K : ℕ}
    (hK4 : 4 ≤ K) (hq : 0 < q) (hM : 0 < M)
    (H : Edges n) (hH3 : ∀ s ∈ H, s.card = 3)
    (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (hVdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (h : Fin K → Fin M) (hh : StrictMono h)
    (d ε μ : ℝ) (hd : 0 ≤ d) (hε : 0 < ε) (hdε : d + ε ≤ 1)
    (hret : (n : ℝ) / 2 ≤ (M : ℝ) * (q : ℝ))
    (hK : 96 / ε ≤ (K : ℝ))
    (hμ : μ ≤ (ε / 96) * ((K : ℝ) / (2 * (M : ℝ))) ^ 3)
    (hud : ∀ U : Finset (Fin n),
      (d + ε) * (U.card.choose 3 : ℝ) - μ * (n : ℝ) ^ 3 ≤ ((H.filter fun s => s ⊆ U).card : ℝ))
    (hsparse : ∀ a b c : Fin K, a < b → b < c →
      (∑ x ∈ V (h a), ∑ y ∈ V (h b), ∑ z ∈ V (h c), hInd H x y z) < (d + 3 * ε / 4) * (q : ℝ) ^ 3) :
    False := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion fun a : Fin K => V (h a)
  have hU_card : U.card = K * q := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hVdisj (h a) (h b) (hh.injective.ne hab))]
    simp [hVcard]
  let HU := H.filter fun s => s ⊆ U
  let Hcross := HU.filter fun s => ∀ a : Fin K, (s ∩ V (h a)).card ≤ 1
  let Hnon := HU.filter fun s => ¬ ∀ a : Fin K, (s ∩ V (h a)).card ≤ 1
  have hHU_split : HU.card = Hcross.card + Hnon.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  -- Upper bound Hnon.card ≤ K^2 * q^3
  have hHnon_le : Hnon.card ≤ K ^ 2 * q ^ 3 := by
    let NonCover := (Finset.univ : Finset (Fin K)).biUnion fun a =>
      ((V (h a) ×ˢ V (h a)) ×ˢ U).image fun p => ({p.1.1, p.1.2, p.2} : Finset (Fin n))
    have hsub : Hnon ⊆ NonCover := by
      intro s hs; simp only [Hnon, HU, Finset.mem_filter] at hs
      push Not at hs
      obtain ⟨⟨hsH, hsU⟩, a, ha⟩ := hs
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp ha
      simp only [Finset.mem_inter] at hx hy
      have h3 := hH3 s hsH
      have hne_rem : (s \ {x, y}).Nonempty := Finset.card_pos.mp (by
        have hsub2 : ({x, y} : Finset (Fin n)) ⊆ s := by intro u hu; simp at hu; rcases hu with rfl | rfl; exact hx.1; exact hy.1
        rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hxy, h3]; omega)
      obtain ⟨z, hz⟩ := hne_rem
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have hseq' : ({x, y, z} : Finset (Fin n)) = s := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl; exact hx.1; exact hy.1; exact hz.1
        · rw [h3, Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hz.2.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hz.2.2]), Finset.card_singleton]
      simp only [NonCover, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      exact ⟨a, ((x, y), z), ⟨⟨hx.2, hy.2⟩, hsU hz.1⟩, hseq'⟩
    calc Hnon.card ≤ NonCover.card := Finset.card_le_card hsub
      _ ≤ ∑ a : Fin K, (((V (h a) ×ˢ V (h a)) ×ˢ U).image fun p => ({p.1.1, p.1.2, p.2} : Finset (Fin n))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a : Fin K, ((V (h a) ×ˢ V (h a)) ×ˢ U).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = K ^ 2 * q ^ 3 := by simp [hVcard, hU_card]; ring
  -- Upper bound Hcross.card ≤ K.choose 3 * (d + 3ε/4) * q^3
  have hHcross_le : (Hcross.card : ℝ) ≤ (K.choose 3 : ℝ) * ((d + 3 * ε / 4) * (q : ℝ) ^ 3) := by
    let T3 := (Finset.univ : Finset (Fin K × Fin K × Fin K)).filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2
    let Sp : Fin K × Fin K × Fin K → Finset (Finset (Fin n)) := fun p =>
      ((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∈ H).image
        fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))
    have hsub : Hcross ⊆ T3.biUnion Sp := by
      intro s hs; simp only [Hcross, HU, Finset.mem_filter] at hs
      obtain ⟨⟨hsH, hsU⟩, hle1⟩ := hs
      obtain ⟨x1, x2, x3, hx12, hx13, hx23, rfl⟩ := Finset.card_eq_three.mp (hH3 s hsH)
      have hcl : ∀ x ∈ ({x1, x2, x3} : Finset (Fin n)), ∃ a : Fin K, x ∈ V (h a) := fun x hx => by
        have := hsU hx; simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and] at this; exact this
      obtain ⟨a1, ha1⟩ := hcl x1 (by simp); obtain ⟨a2, ha2⟩ := hcl x2 (by simp); obtain ⟨a3, ha3⟩ := hcl x3 (by simp)
      have hne12 : a1 ≠ a2 := fun heq => by
        have h2 : 2 ≤ (({x1, x2, x3} : Finset (Fin n)) ∩ V (h a1)).card := by
          rw [← Finset.card_pair hx12]
          exact Finset.card_le_card fun u hu => by
            simp at hu ⊢; rcases hu with rfl | rfl; exact ⟨Or.inl rfl, ha1⟩; exact ⟨Or.inr (Or.inl rfl), heq ▸ ha2⟩
        have := hle1 a1; omega
      have hne13 : a1 ≠ a3 := fun heq => by
        have h2 : 2 ≤ (({x1, x2, x3} : Finset (Fin n)) ∩ V (h a1)).card := by
          rw [← Finset.card_pair hx13]
          exact Finset.card_le_card fun u hu => by
            simp at hu ⊢; rcases hu with rfl | rfl; exact ⟨Or.inl rfl, ha1⟩; exact ⟨Or.inr (Or.inr rfl), heq ▸ ha3⟩
        have := hle1 a1; omega
      have hne23 : a2 ≠ a3 := fun heq => by
        have h2 : 2 ≤ (({x1, x2, x3} : Finset (Fin n)) ∩ V (h a2)).card := by
          rw [← Finset.card_pair hx23]
          exact Finset.card_le_card fun u hu => by
            simp at hu ⊢; rcases hu with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), ha2⟩; exact ⟨Or.inr (Or.inr rfl), heq ▸ ha3⟩
        have := hle1 a2; omega
      have hsort : ∃ (b1 b2 b3 : Fin K) (y1 y2 y3 : Fin n), b1 < b2 ∧ b2 < b3 ∧
          y1 ∈ V (h b1) ∧ y2 ∈ V (h b2) ∧ y3 ∈ V (h b3) ∧ ({y1, y2, y3} : Finset (Fin n)) = {x1, x2, x3} := by
        rcases lt_or_gt_of_ne hne12 with h1 | h1 <;> rcases lt_or_gt_of_ne hne13 with h2 | h2 <;>
          rcases lt_or_gt_of_ne hne23 with h3 | h3
        · exact ⟨a1, a2, a3, x1, x2, x3, h1, h3, ha1, ha2, ha3, rfl⟩
        · exact ⟨a1, a3, a2, x1, x3, x2, h2, h3, ha1, ha3, ha2, by ext u; simp; tauto⟩
        · exact absurd (h1.trans h3) (not_lt.mpr h2.le)
        · exact ⟨a3, a1, a2, x3, x1, x2, h2, h1, ha3, ha1, ha2, by ext u; simp; tauto⟩
        · exact ⟨a2, a1, a3, x2, x1, x3, h1, h2, ha2, ha1, ha3, by ext u; simp; tauto⟩
        · exact absurd (h3.trans h1) (not_lt.mpr h2.le)
        · exact ⟨a2, a3, a1, x2, x3, x1, h3, h2, ha2, ha3, ha1, by ext u; simp; tauto⟩
        · exact ⟨a3, a2, a1, x3, x2, x1, h3, h1, ha3, ha2, ha1, by ext u; simp; tauto⟩
      obtain ⟨b1, b2, b3, y1, y2, y3, hb12, hb23, hy1, hy2, hy3, hset⟩ := hsort
      simp only [Finset.mem_biUnion, T3, Sp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      exact ⟨(b1, b2, b3), ⟨hb12, hb23⟩, (y1, y2, y3), ⟨⟨hy1, hy2, hy3⟩, hset.symm ▸ hsH⟩, hset⟩
    have hSp_le : ∀ p ∈ T3, ((Sp p).card : ℝ) ≤ (d + 3 * ε / 4) * (q : ℝ) ^ 3 := by
      intro p hp; simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1 : (Sp p).card ≤ ((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∈ H).card :=
        Finset.card_image_le
      have h2 : (((V (h p.1) ×ˢ (V (h p.2.1) ×ˢ V (h p.2.2))).filter fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) ∈ H).card : ℝ) =
          ∑ x ∈ V (h p.1), ∑ y ∈ V (h p.2.1), ∑ z ∈ V (h p.2.2), hInd H x y z := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by unfold hInd; split_ifs <;> simp
      exact (Nat.cast_le.mpr h1).trans (h2 ▸ (hsparse p.1 p.2.1 p.2.2 hp.1 hp.2).le)
    have hT3_card : T3.card = K.choose 3 := by
      have hpow : (Finset.powersetCard 3 (Finset.univ : Finset (Fin K))).card = K.choose 3 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpow]
      refine Finset.card_bij (fun p _ => ({p.1, p.2.1, p.2.2} : Finset (Fin K))) ?_ ?_ ?_
      · intro p hp; simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [hp.1.ne, (hp.1.trans hp.2).ne]),
            Finset.card_insert_of_notMem (by simp [hp.2.ne]), Finset.card_singleton]
      · intro p1 hp1 p2 hp2 heq; simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hmem : ∀ z, z ∈ ({p1.1, p1.2.1, p1.2.2} : Finset (Fin K)) → z ∈ ({p2.1, p2.2.1, p2.2.2} : Finset (Fin K)) :=
          fun z hz => heq ▸ hz
        have h1 : p1.1 = p2.1 ∨ p1.1 = p2.2.1 ∨ p1.1 = p2.2.2 := by simpa using hmem p1.1 (by simp)
        have h2 : p1.2.1 = p2.1 ∨ p1.2.1 = p2.2.1 ∨ p1.2.1 = p2.2.2 := by simpa using hmem p1.2.1 (by simp)
        have h3 : p1.2.2 = p2.1 ∨ p1.2.2 = p2.2.1 ∨ p1.2.2 = p2.2.2 := by simpa using hmem p1.2.2 (by simp)
        obtain ⟨e1, e2, e3⟩ := fin_triple_eq_of_mem hp1.1 hp1.2 hp2.1 hp2.2 h1 h2 h3
        exact Prod.ext e1 (Prod.ext e2 e3)
      · intro s hs; rw [Finset.mem_powersetCard] at hs
        let iso := s.orderIsoOfFin hs.2
        refine ⟨(iso 0, iso 1, iso 2), ?_, ?_⟩
        · simp only [T3, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨iso.lt_iff_lt.mpr (by decide), iso.lt_iff_lt.mpr (by decide)⟩
        · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl) <;> exact (iso _).2
          · intro hu
            obtain ⟨idx, hidx⟩ : ∃ idx : Fin 3, iso idx = ⟨u, hu⟩ := ⟨iso.symm ⟨u, hu⟩, iso.apply_symm_apply _⟩
            have hval : (iso idx : Fin K) = u := congrArg Subtype.val hidx
            fin_cases idx
            · exact Or.inl hval.symm
            · exact Or.inr (Or.inl hval.symm)
            · exact Or.inr (Or.inr hval.symm)
    calc (Hcross.card : ℝ) ≤ ((T3.biUnion Sp).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ∑ p ∈ T3, ((Sp p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ T3, ((d + 3 * ε / 4) * (q : ℝ) ^ 3) := Finset.sum_le_sum hSp_le
      _ = (K.choose 3 : ℝ) * ((d + 3 * ε / 4) * (q : ℝ) ^ 3) := by simp [hT3_card]
  -- Combine upper bound and UniformlyDense lower bound for contradiction
  have hKq_pos : (0 : ℝ) < (K : ℝ) * (q : ℝ) := by
    have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    positivity
  have hK_r_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnon_bd : (Hnon.card : ℝ) ≤ (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := by
    have h1 : (Hnon.card : ℝ) ≤ (K : ℝ) ^ 2 * (q : ℝ) ^ 3 := by exact_mod_cast hHnon_le
    have h2 : 1 / (K : ℝ) ≤ ε / 96 := by
      have : 96 ≤ ε * (K : ℝ) := by have := (div_le_iff₀ hε).mp hK; linarith
      rw [div_le_div_iff₀ hK_r_pos (by norm_num)]; linarith
    calc (Hnon.card : ℝ) ≤ (1 / (K : ℝ)) * ((K : ℝ) * (q : ℝ)) ^ 3 := by
          have : (1 / (K : ℝ)) * ((K : ℝ) * (q : ℝ)) ^ 3 = (K : ℝ) ^ 2 * (q : ℝ) ^ 3 := by field_simp
          linarith
      _ ≤ (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcross_bd : (Hcross.card : ℝ) ≤ (d + 3 * ε / 4) * ((K : ℝ) * (q : ℝ)) ^ 3 / 6 := by
    have hch := choose_three_le_cube_div_six K
    calc (Hcross.card : ℝ) ≤ ((K : ℝ) ^ 3 / 6) * ((d + 3 * ε / 4) * (q : ℝ) ^ 3) :=
          hHcross_le.trans (mul_le_mul_of_nonneg_right hch (by positivity))
      _ = (d + 3 * ε / 4) * ((K : ℝ) * (q : ℝ)) ^ 3 / 6 := by ring
  have hμn3 : μ * (n : ℝ) ^ 3 ≤ (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := by
    have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) * (q : ℝ) := by linarith
    have hn3 : (n : ℝ) ^ 3 ≤ (2 * (M : ℝ) * (q : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 3
    calc μ * (n : ℝ) ^ 3 ≤ ((ε / 96) * ((K : ℝ) / (2 * (M : ℝ))) ^ 3) * (2 * (M : ℝ) * (q : ℝ)) ^ 3 :=
          mul_le_mul hμ hn3 (by positivity) (by positivity)
      _ = (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := by field_simp [hM_r_pos.ne']
  have hch_lo : ((K : ℝ) * (q : ℝ)) ^ 3 / 6 - (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 ≤ (U.card.choose 3 : ℝ) := by
    have hKq3 : 3 ≤ K * q := by nlinarith
    have hlo := cube_sub_two_div_six_le_choose_three hKq3
    rw [hU_card]
    have h1 : (((K * q : ℕ) : ℝ) - 2) ^ 3 / 6 ≥ ((K : ℝ) * (q : ℝ)) ^ 3 / 6 - ((K : ℝ) * (q : ℝ)) ^ 2 := by
      push_cast
      have hKq1 : (1 : ℝ) ≤ (K : ℝ) * (q : ℝ) := by
        have : 1 ≤ K * q := by nlinarith
        exact_mod_cast this
      nlinarith
    have h2 : ((K : ℝ) * (q : ℝ)) ^ 2 ≤ (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
      have h96 : 96 ≤ ε * (K : ℝ) := by have := (div_le_iff₀ hε).mp hK; linarith
      have h96' : 96 ≤ ε * ((K : ℝ) * (q : ℝ)) := by nlinarith
      nlinarith [sq_nonneg ((K : ℝ) * (q : ℝ))]
    linarith
  have hud_U := hud U
  have hHU_cast : ((H.filter fun s => s ⊆ U).card : ℝ) = (Hcross.card : ℝ) + (Hnon.card : ℝ) := by
    exact_mod_cast hHU_split
  have hlo_dε : (d + ε) * (((K : ℝ) * (q : ℝ)) ^ 3 / 6) - (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 ≤
      (d + ε) * (U.card.choose 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hch_lo (by linarith : 0 ≤ d + ε)
    have h2 : (d + ε) * ((ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3) ≤ (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 :=
      mul_le_of_le_one_left (by positivity) hdε
    linarith
  have hpos_gap : 0 < (ε / 96) * ((K : ℝ) * (q : ℝ)) ^ 3 := by positivity
  linarith

private lemma duplication_reduced_3graph {n N M q t : ℕ}
    (hq : 0 < q) (ht : 0 < t)
    (H : Edges n) (V : Fin M → Finset (Fin n)) (hVcard : ∀ i, (V i).card = q)
    (χ : Fin n → Fin n → Fin t) (g : Fin N → Fin M)
    (d ε δ η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (hη_small : η ≤ ε / (192 * (t : ℝ) ^ 3))
    (hpair_reg : ∀ i j : Fin N, i < j → ∀ a : Fin t, IsC4Regular χ a (V (g i)) (V (g j)) η)
    (hdense : ∀ i j k : Fin N, i < j → j < k →
      (d + 3 * ε / 4) * (q : ℝ) ^ 3 ≤ ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k), hInd H x y z)
    (hbad_tr : ∀ i j k : Fin N, i < j → j < k →
      (by classical
        exact ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if ¬ (IsC4Regular χ a (V (g i)) (V (g j)) η ∧ IsC4Regular χ b (V (g j)) (V (g k)) η ∧
                IsC4Regular χ c (V (g i)) (V (g k)) η ∧ IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
          then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) ≤ (ε / 64) * (q : ℝ) ^ 3) :
    ∃ (T : ℕ) (colOf : Fin N → Fin N → Fin T → Option (Fin t))
      (A : Fin N → Fin N → Fin N → Finset (Fin T × Fin T × Fin T)),
      0 < T ∧
      (∀ i j k : Fin N, i < j → j < k → (d + ε / 2) * (T : ℝ) ^ 3 ≤ ((A i j k).card : ℝ)) ∧
      (∀ i j k : Fin N, i < j → j < k → ∀ r1 r2 r3 : Fin T, (r1, r2, r3) ∈ A i j k →
        ∃ a b c : Fin t, colOf i j r1 = some a ∧ colOf j k r2 = some b ∧ colOf i k r3 = some c ∧
          ε / (64 * (t : ℝ)) ≤ pairDens χ a (V (g i)) (V (g j)) ∧
          ε / (64 * (t : ℝ)) ≤ pairDens χ b (V (g j)) (V (g k)) ∧
          ε / (64 * (t : ℝ)) ≤ pairDens χ c (V (g i)) (V (g k)) ∧
          IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ ∧
          ε / 16 ≤ triadDens H χ a b c (V (g i)) (V (g j)) (V (g k))) := by
  classical
  let dmin : ℝ := ε / (64 * (t : ℝ))
  let α0 : ℝ := ε / 16
  let T : ℕ := max 1 (Nat.ceil (64 * (t : ℝ) / ε) + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hT_r_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hVne : ∀ i : Fin M, (V i).Nonempty := fun i => Finset.card_pos.mp (by rw [hVcard i]; exact hq)
  let cnt : Fin N → Fin N → Fin t → ℕ := fun i j a => Nat.floor ((T : ℝ) * pairDens χ a (V (g i)) (V (g j)))
  let pref : Fin N → Fin N → Fin t → ℕ := fun i j a => ∑ a' ∈ Finset.Iio a, cnt i j a'
  have hcnt_sum : ∀ i j : Fin N, ∑ a : Fin t, cnt i j a ≤ T := by
    intro i j
    have h1 : ((∑ a : Fin t, cnt i j a : ℕ) : ℝ) ≤ (T : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ a : Fin t, (cnt i j a : ℝ)
          ≤ ∑ a : Fin t, (T : ℝ) * pairDens χ a (V (g i)) (V (g j)) :=
            Finset.sum_le_sum fun a _ => Nat.floor_le (mul_nonneg hT_r_pos.le (pairDens_nonneg _ _ _ _))
        _ = (T : ℝ) * ∑ a : Fin t, pairDens χ a (V (g i)) (V (g j)) := (Finset.mul_sum ..).symm
        _ = (T : ℝ) := by rw [sum_pairDens_eq_one χ (hVne _) (hVne _), mul_one]
    exact Nat.cast_le.mp h1
  let colOf : Fin N → Fin N → Fin T → Option (Fin t) := fun i j r =>
    if h : ∃ a : Fin t, pref i j a ≤ r.val ∧ r.val < pref i j a + cnt i j a then some (Classical.choose h) else none
  have hcol_disj : ∀ i j a1 a2 (r : Fin T),
      pref i j a1 ≤ r.val → r.val < pref i j a1 + cnt i j a1 →
      pref i j a2 ≤ r.val → r.val < pref i j a2 + cnt i j a2 → a1 = a2 := by
    intro i j a1 a2 r h1 h2 h3 h4
    have hlt_imp : ∀ x y : Fin t, x < y → pref i j x + cnt i j x ≤ pref i j y := fun x y hxy => by
      dsimp only [pref]
      have hsub : insert x (Finset.Iio x) ⊆ Finset.Iio y := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_Iio] at hz ⊢
        rcases hz with rfl | hz; exact hxy; exact hz.trans hxy
      have h1 := Finset.sum_le_sum_of_subset hsub (f := cnt i j)
      rw [Finset.sum_insert (by simp)] at h1; omega
    rcases lt_trichotomy a1 a2 with hlt | heq | hgt
    · have := hlt_imp a1 a2 hlt; omega
    · exact heq
    · have := hlt_imp a2 a1 hgt; omega
  have hcol_card : ∀ i j a, ((Finset.univ : Finset (Fin T)).filter fun r => colOf i j r = some a).card = cnt i j a := by
    intro i j a
    have hpref_le : pref i j a + cnt i j a ≤ T := by
      have hsub : insert a (Finset.Iio a) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset hsub (f := cnt i j)
      rw [Finset.sum_insert (by simp)] at h1
      exact (show pref i j a + cnt i j a = cnt i j a + ∑ x ∈ Finset.Iio a, cnt i j x by dsimp only [pref]; omega) ▸
        h1.trans (hcnt_sum i j)
    have hmem_iff : ∀ r : Fin T, colOf i j r = some a ↔ pref i j a ≤ r.val ∧ r.val < pref i j a + cnt i j a := by
      intro r; dsimp only [colOf]; constructor
      · intro h
        by_cases hex : ∃ a', pref i j a' ≤ r.val ∧ r.val < pref i j a' + cnt i j a'
        · rw [dif_pos hex] at h; have heq := Option.some.inj h; subst heq; exact Classical.choose_spec hex
        · rw [dif_neg hex] at h; exact nomatch h
      · intro hr; have hex : ∃ a', pref i j a' ≤ r.val ∧ r.val < pref i j a' + cnt i j a' := ⟨a, hr⟩
        rw [dif_pos hex]; congr 1
        have hsp := Classical.choose_spec hex
        exact hcol_disj i j _ a r hsp.1 hsp.2 hr.1 hr.2
    rw [← Fintype.card_fin (cnt i j a)]
    symm
    refine Finset.card_bij (fun (u : Fin (cnt i j a)) _ => (⟨pref i j a + u.val, by omega⟩ : Fin T)) ?_ ?_ ?_
    · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]; omega
    · intro u1 _ u2 _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff] at hr
      refine ⟨⟨r.val - pref i j a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  let Good : Fin N → Fin N → Fin N → Fin t → Fin t → Fin t → Prop := fun i j k a b c =>
    dmin ≤ pairDens χ a (V (g i)) (V (g j)) ∧ dmin ≤ pairDens χ b (V (g j)) (V (g k)) ∧
    dmin ≤ pairDens χ c (V (g i)) (V (g k)) ∧
    IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ ∧
    α0 ≤ triadDens H χ a b c (V (g i)) (V (g j)) (V (g k))
  let A : Fin N → Fin N → Fin N → Finset (Fin T × Fin T × Fin T) := fun i j k =>
    Finset.univ.filter fun r => ∃ a b c : Fin t,
      colOf i j r.1 = some a ∧ colOf j k r.2.1 = some b ∧ colOf i k r.2.2 = some c ∧ Good i j k a b c
  refine ⟨T, colOf, A, hT_pos, ?_, ?_⟩
  · intro i j k hij hjk
    have hik : i < k := hij.trans hjk
    -- Step 1: ∑_{Good a b c} p_a * p_b * p_c ≥ d + 39ε/64
    have hgood_dens : d + 39 * ε / 64 ≤ ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if Good i j k a b c then pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) *
          pairDens χ c (V (g i)) (V (g k)) else 0 := by
      have hsum_edges : ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          triadEdges H χ a b c (V (g i)) (V (g j)) (V (g k)) =
          ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k), hInd H x y z := by
        unfold triadEdges triadInd
        have hpt : ∀ x y z, ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            hInd H x y z * (pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) = hInd H x y z := by
          intro x y z
          have h1 : ∀ a b, (∑ c : Fin t, hInd H x y z * (pairInd χ a x y * pairInd χ b y z * pairInd χ c x z)) =
              hInd H x y z * (pairInd χ a x y * pairInd χ b y z) := fun a b => by
            calc _ = ∑ c : Fin t, (hInd H x y z * (pairInd χ a x y * pairInd χ b y z)) * pairInd χ c x z :=
                  Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          simp_rw [h1]
          have h2 : ∀ a, (∑ b : Fin t, hInd H x y z * (pairInd χ a x y * pairInd χ b y z)) =
              hInd H x y z * pairInd χ a x y := fun a => by
            calc _ = ∑ b : Fin t, (hInd H x y z * pairInd χ a x y) * pairInd χ b y z :=
                  Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          simp_rw [h2]; rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
        let F := fun (p : Fin t × Fin t × Fin t) (u : Fin n × Fin n × Fin n) =>
          hInd H u.1 u.2.1 u.2.2 * (pairInd χ p.1 u.1 u.2.1 * pairInd χ p.2.1 u.2.1 u.2.2 * pairInd χ p.2.2 u.1 u.2.2)
        have hL : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k),
            hInd H x y z * (pairInd χ a x y * pairInd χ b y z * pairInd χ c x z)) =
            ∑ p : Fin t × Fin t × Fin t, ∑ u ∈ V (g i) ×ˢ (V (g j) ×ˢ V (g k)), F p u := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          simp only [Finset.sum_product]; rfl
        rw [hL, Finset.sum_comm]
        have hR : ∀ u ∈ V (g i) ×ˢ (V (g j) ×ˢ V (g k)), ∑ p : Fin t × Fin t × Fin t, F p u = hInd H u.1 u.2.1 u.2.2 := by
          intro ⟨x, y, z⟩ _; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; exact hpt x y z
        rw [Finset.sum_congr rfl hR]; simp only [Finset.sum_product]
      have hq3_eq : ((V (g i)).card : ℝ) * ((V (g j)).card : ℝ) * ((V (g k)).card : ℝ) = (q : ℝ) ^ 3 := by
        rw [hVcard, hVcard, hVcard]; ring
      have hpt_bd : ∀ a b c : Fin t,
          triadEdges H χ a b c (V (g i)) (V (g j)) (V (g k)) ≤
          (if Good i j k a b c then
            (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) + 3 * η) * (q : ℝ) ^ 3
           else 0) +
          (if ¬ (IsC4Regular χ a (V (g i)) (V (g j)) η ∧ IsC4Regular χ b (V (g j)) (V (g k)) η ∧
                 IsC4Regular χ c (V (g i)) (V (g k)) η ∧ IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
           then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
          (if pairDens χ a (V (g i)) (V (g j)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
          (if pairDens χ b (V (g j)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
          (if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) +
          α0 * triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) := by
        intro a b c
        have hte_le := triadEdges_le_triadCount H χ a b c (V (g i)) (V (g j)) (V (g k))
        have htc_nn := triadCount_nonneg χ a b c (V (g i)) (V (g j)) (V (g k))
        have hnn_g : 0 ≤ if Good i j k a b c then (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) *
            pairDens χ c (V (g i)) (V (g k)) + 3 * η) * (q : ℝ) ^ 3 else 0 := by
          split_ifs; exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _)) (pairDens_nonneg _ _ _ _)) (by linarith)) (by positivity); exact le_rfl
        have hnn_o : 0 ≤ if ¬ (IsC4Regular χ a (V (g i)) (V (g j)) η ∧ IsC4Regular χ b (V (g j)) (V (g k)) η ∧
            IsC4Regular χ c (V (g i)) (V (g k)) η ∧ IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ)
            then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 := by split_ifs; exact le_rfl; exact htc_nn
        have hnn_a : 0 ≤ if pairDens χ a (V (g i)) (V (g j)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 := by split_ifs; exact htc_nn; exact le_rfl
        have hnn_b : 0 ≤ if pairDens χ b (V (g j)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 := by split_ifs; exact htc_nn; exact le_rfl
        have hnn_c : 0 ≤ if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 := by split_ifs; exact htc_nn; exact le_rfl
        have hnn_α : 0 ≤ α0 * triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) := mul_nonneg (by dsimp only [α0]; positivity) htc_nn
        by_cases hG : Good i j k a b c
        · have htri := c4_count_triangle χ a b c (V (g i)) (V (g j)) (V (g k)) η hη
            (hpair_reg i j hij a) (hpair_reg j k hjk b) (hpair_reg i k hik c)
          rw [hq3_eq] at htri
          have hup := (abs_le.mp htri).2
          rw [if_pos hG]; linarith
        · by_cases hda : pairDens χ a (V (g i)) (V (g j)) < dmin
          · rw [if_pos hda]; linarith
          · by_cases hdb : pairDens χ b (V (g j)) (V (g k)) < dmin
            · rw [if_pos hdb]; linarith
            · by_cases hdc : pairDens χ c (V (g i)) (V (g k)) < dmin
              · rw [if_pos hdc]; linarith
              · by_cases hoct : IsOctRegular H χ a b c (V (g i)) (V (g j)) (V (g k)) δ
                · have hα_lt : triadDens H χ a b c (V (g i)) (V (g j)) (V (g k)) < α0 := by
                    by_contra hge; push Not at hda hdb hdc hge
                    exact hG ⟨hda, hdb, hdc, hoct, hge⟩
                  have hte_eq : triadEdges H χ a b c (V (g i)) (V (g j)) (V (g k)) ≤
                      α0 * triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) := by
                    by_cases h0 : triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) = 0
                    · rw [h0, mul_zero]; exact h0 ▸ hte_le
                    · have hpos : 0 < triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) := lt_of_le_of_ne htc_nn (Ne.symm h0)
                      unfold triadDens at hα_lt; exact ((div_lt_iff₀ hpos).mp hα_lt).le
                  linarith
                · rw [if_pos (fun h => hoct h.2.2.2)]; linarith
      have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hpt_bd a b c
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
      have hlight_p : ∀ (X Y Z : Finset (Fin n)), X.card = q → Y.card = q → Z.card = q →
          (∑ a : Fin t, if pairDens χ a X Y < dmin then ∑ x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, pairInd χ a x y else 0) ≤
          (ε / 64) * (q : ℝ) ^ 3 := by
        intro X Y Z hX hY hZ
        have h1 : ∀ a : Fin t, (if pairDens χ a X Y < dmin then ∑ x ∈ X, ∑ y ∈ Y, ∑ _z ∈ Z, pairInd χ a x y else 0) ≤
            dmin * (q : ℝ) ^ 3 := by
          intro a; split_ifs with hlt
          · simp only [Finset.sum_const, nsmul_eq_mul, hZ]
            have heq : (∑ x ∈ X, ∑ y ∈ Y, (q : ℝ) * pairInd χ a x y) = (q : ℝ) * ∑ x ∈ X, ∑ y ∈ Y, pairInd χ a x y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
            rw [heq]; unfold pairDens at hlt; rw [hX, hY] at hlt
            have hle := ((div_lt_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * (q : ℝ))).mp hlt).le
            nlinarith
          · dsimp only [dmin]; positivity
        calc _ ≤ ∑ _a : Fin t, (dmin * (q : ℝ) ^ 3) := Finset.sum_le_sum fun a _ => h1 a
          _ = (t : ℝ) * (ε / (64 * (t : ℝ))) * (q : ℝ) ^ 3 := by simp [dmin, mul_assoc]
          _ = (ε / 64) * (q : ℝ) ^ 3 := by field_simp [ht_pos.ne']
      have hL1 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ a (V (g i)) (V (g j)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) ≤
          (ε / 64) * (q : ℝ) ^ 3 := by
        have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              if pairDens χ a (V (g i)) (V (g j)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) =
            ∑ a : Fin t, if pairDens χ a (V (g i)) (V (g j)) < dmin then
              ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ _z ∈ V (g k), pairInd χ a x y else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_; split_ifs
          · unfold triadCount triadInd
            have h1 : ∀ b : Fin t, (∑ c : Fin t, ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k),
                pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
                ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k), pairInd χ a x y * pairInd χ b y z := by
              intro b; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
            simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
          · simp
        rw [heq]; exact hlight_p _ _ _ (hVcard _) (hVcard _) (hVcard _)
      have hL2 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ b (V (g j)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) ≤
          (ε / 64) * (q : ℝ) ^ 3 := by
        have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              if pairDens χ b (V (g j)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) =
            ∑ b : Fin t, if pairDens χ b (V (g j)) (V (g k)) < dmin then
              ∑ y ∈ V (g j), ∑ z ∈ V (g k), ∑ _x ∈ V (g i), pairInd χ b y z else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs
          · unfold triadCount triadInd
            have h1 : ∀ a : Fin t, (∑ c : Fin t, ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k),
                pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
                ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k), pairInd χ a x y * pairInd χ b y z := by
              intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
            simp_rw [h1]; rw [Finset.sum_comm]
            have h2 : ∀ x ∈ V (g i), (∑ a : Fin t, ∑ y ∈ V (g j), ∑ z ∈ V (g k), pairInd χ a x y * pairInd χ b y z) =
                ∑ y ∈ V (g j), ∑ z ∈ V (g k), pairInd χ b y z := fun x _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul, sum_pairInd_eq_one, one_mul]
            rw [Finset.sum_congr rfl h2, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · simp
        rw [heq]; exact hlight_p _ _ _ (hVcard _) (hVcard _) (hVcard _)
      have hL3 : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) ≤
          (ε / 64) * (q : ℝ) ^ 3 := by
        have heq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) =
            ∑ c : Fin t, if pairDens χ c (V (g i)) (V (g k)) < dmin then
              ∑ x ∈ V (g i), ∑ z ∈ V (g k), ∑ _y ∈ V (g j), pairInd χ c x z else 0 := by
          have hsw : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) =
              ∑ c : Fin t, ∑ a : Fin t, ∑ b : Fin t,
                if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 := by
            have h1 : ∀ a : Fin t, (∑ b : Fin t, ∑ c : Fin t,
                if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0) =
                ∑ c : Fin t, ∑ b : Fin t,
                  if pairDens χ c (V (g i)) (V (g k)) < dmin then triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) else 0 :=
              fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
          rw [hsw]; refine Finset.sum_congr rfl fun c _ => ?_; split_ifs
          · unfold triadCount triadInd
            have h1 : ∀ a : Fin t, (∑ b : Fin t, ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k),
                pairInd χ a x y * pairInd χ b y z * pairInd χ c x z) =
                ∑ x ∈ V (g i), ∑ y ∈ V (g j), ∑ z ∈ V (g k), pairInd χ a x y * pairInd χ c x z := by
              intro a; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by
                have hrw : ∀ b : Fin t, pairInd χ a x y * pairInd χ b y z * pairInd χ c x z =
                    (pairInd χ a x y * pairInd χ c x z) * pairInd χ b y z := fun _ => by ring
                simp_rw [hrw, ← Finset.mul_sum, sum_pairInd_eq_one, mul_one]
            simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            have h2 : ∀ y ∈ V (g j), (∑ a : Fin t, ∑ z ∈ V (g k), pairInd χ a x y * pairInd χ c x z) =
                ∑ z ∈ V (g k), pairInd χ c x z := fun y _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul, sum_pairInd_eq_one, one_mul]
            rw [Finset.sum_congr rfl h2, Finset.sum_comm]
          · simp
        rw [heq]; exact hlight_p _ _ _ (hVcard _) (hVcard _) (hVcard _)
      have hG_split : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if Good i j k a b c then
            (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) + 3 * η) * (q : ℝ) ^ 3
          else 0) ≤
          (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if Good i j k a b c then
              pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))
            else 0) * (q : ℝ) ^ 3 + (ε / 64) * (q : ℝ) ^ 3 := by
        have hpt : ∀ a b c : Fin t,
            (if Good i j k a b c then
              (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) + 3 * η) * (q : ℝ) ^ 3
             else 0) ≤
            (if Good i j k a b c then
              pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))
             else 0) * (q : ℝ) ^ 3 + 3 * η * (q : ℝ) ^ 3 := fun a b c => by
          split_ifs
          · linarith
          · simp; positivity
        have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
            Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hpt a b c
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hη3 : (t : ℝ) * ((t : ℝ) * ((t : ℝ) * (3 * η * (q : ℝ) ^ 3))) ≤ (ε / 64) * (q : ℝ) ^ 3 := by
          have h2 : 3 * (t : ℝ) ^ 3 * η ≤ ε / 64 := by
            have h3 := mul_le_mul_of_nonneg_left hη_small (show 0 ≤ 3 * (t : ℝ) ^ 3 by positivity)
            rwa [show 3 * (t : ℝ) ^ 3 * (ε / (192 * (t : ℝ) ^ 3)) = ε / 64 by field_simp [ht_pos.ne']; ring] at h3
          have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (q : ℝ) ^ 3 by positivity)
          have h5 : (t : ℝ) * ((t : ℝ) * ((t : ℝ) * (3 * η * (q : ℝ) ^ 3))) = 3 * (t : ℝ) ^ 3 * η * (q : ℝ) ^ 3 := by ring
          linarith
        linarith
      have hα_tot : α0 * ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t, triadCount χ a b c (V (g i)) (V (g j)) (V (g k)) =
          (4 * ε / 64) * (q : ℝ) ^ 3 := by
        rw [sum_triadCount_eq, hq3_eq]; dsimp only [α0]; ring
      have hbad_i := hbad_tr i j k hij hjk
      have hden_i := hdense i j k hij hjk
      rw [hsum_edges] at hsum_all
      have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
      have hmul : (d + 39 * ε / 64) * (q : ℝ) ^ 3 ≤
          (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
            if Good i j k a b c then
              pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))
            else 0) * (q : ℝ) ^ 3 := by linarith
      exact le_of_mul_le_mul_right hmul hq3_pos
    -- Step 2: (A i j k).card = ∑_{Good a b c} cnt i j a * cnt j k b * cnt i k c
    have hA_card : ((A i j k).card : ℝ) = ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if Good i j k a b c then (cnt i j a : ℝ) * (cnt j k b : ℝ) * (cnt i k c : ℝ) else 0 := by
      let S_a : Fin t × Fin t × Fin t → Finset (Fin T × Fin T × Fin T) := fun p =>
        if Good i j k p.1 p.2.1 p.2.2 then
          (Finset.univ.filter fun r => colOf i j r = some p.1) ×ˢ
          ((Finset.univ.filter fun r => colOf j k r = some p.2.1) ×ˢ
           (Finset.univ.filter fun r => colOf i k r = some p.2.2))
        else ∅
      have hA_eq : A i j k = Finset.univ.biUnion S_a := by
        ext ⟨r1, r2, r3⟩
        simp only [A, S_a, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨a, b, c, h1, h2, h3, hG⟩
          refine ⟨(a, b, c), ?_⟩; rw [if_pos hG]; simp [h1, h2, h3]
        · rintro ⟨⟨a, b, c⟩, hm⟩
          by_cases hG : Good i j k a b c
          · rw [if_pos hG] at hm; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact ⟨a, b, c, hm.1, hm.2.1, hm.2.2, hG⟩
          · rw [if_neg hG] at hm; simp at hm
      have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t × Fin t × Fin t)) S_a := by
        intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨r1, r2, r3⟩ h1 h2; dsimp only [S_a] at h1 h2
        by_cases hG1 : Good i j k p1.1 p1.2.1 p1.2.2
        swap; · rw [if_neg hG1] at h1; exact nomatch (Finset.notMem_empty _ h1)
        by_cases hG2 : Good i j k p2.1 p2.2.1 p2.2.2
        swap; · rw [if_neg hG2] at h2; exact nomatch (Finset.notMem_empty _ h2)
        rw [if_pos hG1] at h1; rw [if_pos hG2] at h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Prod.ext (Option.some.inj (h1.1.symm.trans h2.1))
          (Prod.ext (Option.some.inj (h1.2.1.symm.trans h2.2.1)) (Option.some.inj (h1.2.2.symm.trans h2.2.2))))
      rw [hA_eq, Finset.card_biUnion hS_disj, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      dsimp only [S_a]; split_ifs
      · simp only [Finset.card_product, hcol_card, Nat.cast_mul]; ring
      · simp
    -- Step 3: Compare (cnt i j a) * (cnt j k b) * (cnt i k c) with T^3 * p_a * p_b * p_c
    have hdiff : ∀ a b c : Fin t,
        (if Good i j k a b c then
          (T : ℝ) ^ 3 * (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))) -
            (cnt i j a : ℝ) * (cnt j k b : ℝ) * (cnt i k c : ℝ) else 0) ≤
        (T : ℝ) ^ 2 * (pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) +
          pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k)) +
          pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k))) := by
      intro a b c
      let x := (T : ℝ) * pairDens χ a (V (g i)) (V (g j)); let u := (cnt i j a : ℝ)
      let y := (T : ℝ) * pairDens χ b (V (g j)) (V (g k)); let v := (cnt j k b : ℝ)
      let z := (T : ℝ) * pairDens χ c (V (g i)) (V (g k)); let w := (cnt i k c : ℝ)
      have hx0 : 0 ≤ x := mul_nonneg hT_r_pos.le (pairDens_nonneg _ _ _ _)
      have hy0 : 0 ≤ y := mul_nonneg hT_r_pos.le (pairDens_nonneg _ _ _ _)
      have hz0 : 0 ≤ z := mul_nonneg hT_r_pos.le (pairDens_nonneg _ _ _ _)
      have hu0 : 0 ≤ u := Nat.cast_nonneg _; have hv0 : 0 ≤ v := Nat.cast_nonneg _
      have hu_le : u ≤ x := Nat.floor_le hx0; have hv_le : v ≤ y := Nat.floor_le hy0
      have hxu : x - u ≤ 1 := by linarith [Nat.lt_floor_add_one x]
      have hyv : y - v ≤ 1 := by linarith [Nat.lt_floor_add_one y]
      have hzw : z - w ≤ 1 := by linarith [Nat.lt_floor_add_one z]
      split_ifs
      · have hid : x * y * z - u * v * w = (x - u) * (y * z) + (y - v) * (u * z) + (z - w) * (u * v) := by ring
        have h1 : (x - u) * (y * z) ≤ y * z := mul_le_of_le_one_left (mul_nonneg hy0 hz0) hxu
        have h2 : (y - v) * (u * z) ≤ x * z := (mul_le_of_le_one_left (mul_nonneg hu0 hz0) hyv).trans (mul_le_mul_of_nonneg_right hu_le hz0)
        have h3 : (z - w) * (u * v) ≤ x * y := (mul_le_of_le_one_left (mul_nonneg hu0 hv0) hzw).trans (mul_le_mul hu_le hv_le hv0 hx0)
        have hxyz : x * y * z = (T : ℝ) ^ 3 * (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))) := by
          dsimp only [x, y, z]; ring
        have hrhs : y * z + x * z + x * y = (T : ℝ) ^ 2 * (pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) +
            pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k)) +
            pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k))) := by dsimp only [x, y, z]; ring
        linarith
      · exact mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _))
          (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _))) (mul_nonneg (pairDens_nonneg _ _ _ _) (pairDens_nonneg _ _ _ _)))
    have hdiff_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun a _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun b _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) fun c _ => hdiff a b c
    have hloss : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        (T : ℝ) ^ 2 * (pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) +
          pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k)) +
          pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)))) =
        3 * (t : ℝ) * (T : ℝ) ^ 2 := by
      have hp1 : ∑ a : Fin t, pairDens χ a (V (g i)) (V (g j)) = 1 := sum_pairDens_eq_one χ (hVne _) (hVne _)
      have hp2 : ∑ b : Fin t, pairDens χ b (V (g j)) (V (g k)) = 1 := sum_pairDens_eq_one χ (hVne _) (hVne _)
      have hp3 : ∑ c : Fin t, pairDens χ c (V (g i)) (V (g k)) = 1 := sum_pairDens_eq_one χ (hVne _) (hVne _)
      have hs1 : (∑ _a : Fin t, ∑ b : Fin t, ∑ c : Fin t, pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))) = (t : ℝ) := by
        simp only [← Finset.mul_sum, hp3, mul_one, hp2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs2 : (∑ a : Fin t, ∑ _b : Fin t, ∑ c : Fin t, pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k))) = (t : ℝ) := by
        simp only [← Finset.mul_sum, hp3, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hp1, mul_one]
      have hs3 : (∑ a : Fin t, ∑ b : Fin t, ∑ _c : Fin t, pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k))) = (t : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc _ = (t : ℝ) * ∑ a : Fin t, pairDens χ a (V (g i)) (V (g j)) * ∑ b : Fin t, pairDens χ b (V (g j)) (V (g k)) := by
              simp only [Finset.mul_sum]
          _ = (t : ℝ) := by rw [hp2]; simp [hp1]
      calc _ = (T : ℝ) ^ 2 * ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
              (pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) +
               pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k)) +
               pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k))) := by
            simp only [← Finset.mul_sum]
        _ = (T : ℝ) ^ 2 * ((∑ _a : Fin t, ∑ b : Fin t, ∑ c : Fin t, pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))) +
            (∑ a : Fin t, ∑ _b : Fin t, ∑ c : Fin t, pairDens χ a (V (g i)) (V (g j)) * pairDens χ c (V (g i)) (V (g k))) +
            (∑ a : Fin t, ∑ b : Fin t, ∑ _c : Fin t, pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)))) := by
            congr 1; simp only [Finset.sum_add_distrib]
        _ = 3 * (t : ℝ) * (T : ℝ) ^ 2 := by rw [hs1, hs2, hs3]; ring
    have hlhs_eq : (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        if Good i j k a b c then
          (T : ℝ) ^ 3 * (pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k))) -
            (cnt i j a : ℝ) * (cnt j k b : ℝ) * (cnt i k c : ℝ) else 0) =
        (T : ℝ) ^ 3 * (∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
          if Good i j k a b c then pairDens χ a (V (g i)) (V (g j)) * pairDens χ b (V (g j)) (V (g k)) * pairDens χ c (V (g i)) (V (g k)) else 0) -
        ((A i j k).card : ℝ) := by
      rw [hA_card, Finset.mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [hlhs_eq, hloss] at hdiff_sum
    have hT_ge : 64 * (t : ℝ) / ε ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
    have hloss_bd : 3 * (t : ℝ) * (T : ℝ) ^ 2 ≤ (3 * ε / 64) * (T : ℝ) ^ 3 := by
      have h1 : 64 * (t : ℝ) ≤ ε * (T : ℝ) := by have := (div_le_iff₀ hε).mp hT_ge; linarith
      nlinarith [sq_nonneg (T : ℝ)]
    have hmain := mul_le_mul_of_nonneg_left hgood_dens (show 0 ≤ (T : ℝ) ^ 3 by positivity)
    have hεT3 : 0 ≤ ε * (T : ℝ) ^ 3 := by positivity
    linarith
  · intro i j k _ _ r1 r2 r3 hmem
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨a, b, c, h1, h2, h3, hG⟩ := hmem
    exact ⟨a, b, c, h1, h2, h3, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2⟩

/-- General Reduced 3-Graph Transfer Theorem (Reiher–Rödl–Schacht):
    if every sufficiently large unweighted reduced 3-graph of density at least `d + ε / 2`
    embeds `F`, then every sufficiently large uniformly `(d + ε)`-dense triple system contains `F`. -/
theorem reduced_3graph_transfer
    (m : ℕ) (F : Edges m) (hF : ∀ s ∈ F, s.card = 3)
    (d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hred : ∃ N : ℕ, ∀ (t : ℕ), 0 < t →
      ∀ A : Fin N → Fin N → Fin N → Finset (Fin t × Fin t × Fin t),
        (∀ i j k : Fin N, i < j → j < k →
          (d + ε / 2) * (t : ℝ) ^ 3 ≤ ((A i j k).card : ℝ)) →
        ∃ (e : Fin m ≃ Fin m) (φ : Fin m → Fin N) (c : Fin m → Fin m → Fin t),
          StrictMono φ ∧
          ∀ i j k : Fin m, i < j → j < k →
            ({e i, e j, e k} : Finset (Fin m)) ∈ F →
            (c i j, c j k, c i k) ∈ A (φ i) (φ j) (φ k)) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ H : Edges n,
      (∀ s ∈ H, s.card = 3) →
      (∀ U : Finset (Fin n),
        (d + ε) * (U.card.choose 3 : ℝ) - μ * (n : ℝ) ^ 3 ≤ ((H.filter fun s => s ⊆ U).card : ℝ)) →
      ∃ emb : Fin m ↪ Fin n, ∀ s ∈ F, s.map emb ∈ H := by
  classical
  -- Edge case: d + ε > 1 is impossible for large uniformly (d + ε)-dense 3-graphs
  by_cases hdε : 1 < d + ε
  · refine ⟨(d + ε - 1) / 96, by linarith, 6, fun n hn H hH3 hUD => ?_⟩
    exfalso
    have hU := hUD Finset.univ
    have hH_le : H.card ≤ n.choose 3 := by
      have hsub : H ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)) := fun s hs =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hH3 s hs⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
    have hfilt : (H.filter fun s => s ⊆ Finset.univ).card = H.card := by simp
    have hch_lo : (n : ℝ) ^ 3 / 48 ≤ (n.choose 3 : ℝ) := by
      have h1 := cube_sub_two_div_six_le_choose_three (show 3 ≤ n by omega)
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : ((n : ℝ) / 2) ^ 3 ≤ ((n : ℝ) - 2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have hch_le : (H.card : ℝ) ≤ (n.choose 3 : ℝ) := by exact_mod_cast hH_le
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hU
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    nlinarith
  push Not at hdε
  -- Main case: d + ε ≤ 1
  obtain ⟨N, hN_red⟩ := hred
  let K : ℕ := max 4 (Nat.ceil (96 / ε) + 1)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_ge : 96 / ε ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
  obtain ⟨R_ram, hRam⟩ := ramsey_hypergraph_fintype 3 (max N K) Bool
  have hR_ge3 : 3 ≤ R_ram := by
    obtain ⟨_, U, hUcard, _⟩ := hRam (fun _ => true)
    have hle : U.card ≤ R_ram := (Finset.card_le_univ U).trans (by simp)
    have : 4 ≤ max N K := le_trans hK4 (le_max_right _ _)
    omega
  let M0 : ℕ := 4 * R_ram ^ 2
  have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
  have hε1 : ε ≤ 1 := by linarith
  let α0 : ℝ := ε / 16
  have hα0_pos : 0 < α0 := by dsimp only [α0]; positivity
  have hα0_1 : α0 ≤ 1 := by dsimp only [α0]; linarith
  let δ : ℝ := min 1 (α0 ^ (m ^ 3) / (4 * (m : ℝ) ^ 3 + 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_1 : δ ≤ 1 := min_le_left _ _
  let γ3 : ℝ := (ε / 64) / (4 * (R_ram : ℝ) ^ 3)
  have hR_r_pos : (0 : ℝ) < (R_ram : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ3_pos : 0 < γ3 := by dsimp only [γ3]; positivity
  have hγ3_1 : γ3 ≤ 1 := by
    dsimp only [γ3]; rw [div_le_one (by positivity)]
    have hR1 : (1 : ℝ) ≤ (R_ram : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hR3 : (1 : ℝ) ≤ (R_ram : ℝ) ^ 3 := one_le_pow₀ hR1
    linarith
  let γ2_fn : ℕ → ℝ := fun _ => 1 / (4 * (R_ram : ℝ) ^ 2)
  let η_fn : ℕ → ℝ := fun t =>
    min (ε / (192 * (t : ℝ) ^ 3))
      (δ ^ 16 * (ε / (64 * (t : ℝ))) ^ (8 * m ^ 2) / (16 * ((m : ℝ) ^ 2 + 1)))
  have hη_pos : ∀ t, 0 < t → 0 < η_fn t := fun t ht => by
    have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    exact lt_min (by positivity) (by positivity)
  obtain ⟨M_max, _, n_min, _, hreg⟩ := oct_regularity_lemma M0 hM0_pos δ γ3 hδ_pos hγ3_pos hγ3_1
    η_fn hη_pos γ2_fn (fun _ _ => by dsimp only [γ2_fn]; positivity)
  have hMmax_pos : 0 < M_max := by
    obtain ⟨M, _, _, _, _, hM0_le, hM_le, _⟩ := hreg (∅ : Edges n_min) le_rfl
    omega
  let μ : ℝ := (ε / 96) * ((K : ℝ) / (2 * (M_max : ℝ))) ^ 3
  have hμ_pos : 0 < μ := by
    have : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < M_max := Nat.cast_pos.mpr hMmax_pos
    dsimp only [μ]; positivity
  refine ⟨μ, hμ_pos, n_min, fun n hn H hH3 hUD => ?_⟩
  obtain ⟨M, q, t, V, χ, hM0_le, hM_le, hq_pos, ht_pos, _, hVcard, hVdisj, _, hret, hirr2, hbad3⟩ :=
    hreg H hn
  have hM_pos : 0 < M := lt_of_lt_of_le hM0_pos hM0_le
  -- Clean R_ram-subset via first moment
  obtain ⟨f, hf_mono, hf_reg, hf_bad⟩ := clean_subset_first_moment hR_ge3 hM0_le hq_pos H V χ δ (η_fn t) (ε / 64)
    (by positivity) hirr2 hbad3
  -- Color triples of Fin R_ram by edge density ≥ (d + 3ε/4) * q^3
  let χ_tri : Finset (Fin R_ram) → Bool := fun s =>
    if hs : s.card = 3 then
      let iso := s.orderIsoOfFin hs
      decide ((d + 3 * ε / 4) * (q : ℝ) ^ 3 ≤
        ∑ x ∈ V (f (iso 0)), ∑ y ∈ V (f (iso 1)), ∑ z ∈ V (f (iso 2)), hInd H x y z)
    else false
  obtain ⟨colB, U, hUcard, hUmono⟩ := hRam χ_tri
  have htri_val : ∀ (a b c : Fin R_ram), a < b → b < c → a ∈ U → b ∈ U → c ∈ U →
      χ_tri ({a, b, c} : Finset (Fin R_ram)) = colB ∧
      (χ_tri ({a, b, c} : Finset (Fin R_ram)) = true ↔
        (d + 3 * ε / 4) * (q : ℝ) ^ 3 ≤ ∑ x ∈ V (f a), ∑ y ∈ V (f b), ∑ z ∈ V (f c), hInd H x y z) := by
    intro a b c hab hbc ha hb hc
    have hcard3 : ({a, b, c} : Finset (Fin R_ram)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
          Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
    have hsub : ({a, b, c} : Finset (Fin R_ram)) ⊆ U := by
      intro u hu; simp at hu; rcases hu with rfl | rfl | rfl; exact ha; exact hb; exact hc
    refine ⟨hUmono _ hsub hcard3, ?_⟩
    dsimp only [χ_tri]; rw [dif_pos hcard3]
    let iso := ({a, b, c} : Finset (Fin R_ram)).orderIsoOfFin hcard3
    have h01 : (iso 0 : Fin R_ram) < iso 1 := iso.lt_iff_lt.mpr (by decide)
    have h12 : (iso 1 : Fin R_ram) < iso 2 := iso.lt_iff_lt.mpr (by decide)
    have hm0 : (iso 0 : Fin R_ram) = a ∨ (iso 0 : Fin R_ram) = b ∨ (iso 0 : Fin R_ram) = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (iso 0).2
    have hm1 : (iso 1 : Fin R_ram) = a ∨ (iso 1 : Fin R_ram) = b ∨ (iso 1 : Fin R_ram) = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (iso 1).2
    have hm2 : (iso 2 : Fin R_ram) = a ∨ (iso 2 : Fin R_ram) = b ∨ (iso 2 : Fin R_ram) = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (iso 2).2
    obtain ⟨e0, e1, e2⟩ := fin_triple_eq_of_mem h01 h12 hab hbc hm0 hm1 hm2
    simp [iso, e0, e1, e2]
  -- Eliminate colB = false via sparse_clique_contradicts_ud
  have hcolB_true : colB = true := by
    by_contra hne
    have hfalse : colB = false := by cases colB; rfl; exact absurd rfl hne
    let isoU := U.orderIsoOfFin hUcard
    let hK_map : Fin K → Fin M := fun i => f (isoU ⟨i.val, lt_of_lt_of_le i.isLt (le_max_right N K)⟩)
    have hh_mono : StrictMono hK_map := fun i j hij => hf_mono (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hij))
    have hμ_le : μ ≤ (ε / 96) * ((K : ℝ) / (2 * (M : ℝ))) ^ 3 := by
      dsimp only [μ]
      have hM_le_r : (M : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr hM_le
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hdiv : (K : ℝ) / (2 * (M_max : ℝ)) ≤ (K : ℝ) / (2 * (M : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 3) (by positivity)
    exact sparse_clique_contradicts_ud hK4 hq_pos hM_pos H hH3 V hVcard hVdisj hK_map hh_mono
      d ε μ hd hε hdε hret hK_ge hμ_le hUD fun a b c hab hbc => by
        let a' := (isoU ⟨a.val, lt_of_lt_of_le a.isLt (le_max_right N K)⟩ : Fin R_ram)
        let b' := (isoU ⟨b.val, lt_of_lt_of_le b.isLt (le_max_right N K)⟩ : Fin R_ram)
        let c' := (isoU ⟨c.val, lt_of_lt_of_le c.isLt (le_max_right N K)⟩ : Fin R_ram)
        have htv := htri_val a' b' c' (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hab))
          (isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hbc)) (isoU _).2 (isoU _).2 (isoU _).2
        by_contra hge; push Not at hge
        have ht1 := htv.2.mpr hge
        rw [htv.1, hfalse] at ht1; exact Bool.noConfusion ht1
  -- Extract N-clique g : Fin N → Fin M with dense triples
  let isoU := U.orderIsoOfFin hUcard
  have hiso_lt : ∀ {u v : Fin N}, u < v →
      (isoU ⟨u.val, lt_of_lt_of_le u.isLt (le_max_left N K)⟩ : Fin R_ram) <
      (isoU ⟨v.val, lt_of_lt_of_le v.isLt (le_max_left N K)⟩ : Fin R_ram) :=
    fun huv => isoU.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr huv)
  let g : Fin N → Fin M := fun i => f (isoU ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left N K)⟩)
  have hg_mono : StrictMono g := fun _ _ hij => hf_mono (hiso_lt hij)
  have hη_le1 : η_fn t ≤ ε / (192 * (t : ℝ) ^ 3) := min_le_left _ _
  have hη_le2 : η_fn t ≤ δ ^ 16 * (ε / (64 * (t : ℝ))) ^ (8 * m ^ 2) / (16 * ((m : ℝ) ^ 2 + 1)) := min_le_right _ _
  obtain ⟨T, colOf, A, hT_pos, hAdens, hAmem⟩ := duplication_reduced_3graph hq_pos ht_pos H V hVcard χ g
    d ε δ (η_fn t) hε (hη_pos t ht_pos).le hη_le1
    (fun _ _ hij a => hf_reg _ _ (hiso_lt hij).ne a)
    (fun _ _ _ hij hjk => by
      have htv := htri_val _ _ _ (hiso_lt hij) (hiso_lt hjk) (isoU _).2 (isoU _).2 (isoU _).2
      exact htv.2.mp (htv.1.trans hcolB_true))
    (fun _ _ _ hij hjk => hf_bad _ _ _ (hiso_lt hij).ne (hiso_lt hjk).ne (hiso_lt (hij.trans hjk)).ne)
  -- Embed F via hN_red into A, then apply oct_counting_lemma!
  obtain ⟨e, φ, c, hφ_mono, hφ_emb⟩ := hN_red T hT_pos A hAdens
  let dmin : ℝ := ε / (64 * (t : ℝ))
  have hdmin_pos : 0 < dmin := by have : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos; dsimp only [dmin]; positivity
  have hdmin_1 : dmin ≤ 1 := by
    have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_pos
    dsimp only [dmin]; rw [div_le_one (by positivity)]; linarith
  have hVne : ∀ i : Fin M, (V i).Nonempty := fun i => Finset.card_pos.mp (by rw [hVcard i]; exact hq_pos)
  have hex_dense_col : ∀ u v : Fin m, ∃ a : Fin t, dmin ≤ pairDens χ a (V (g (φ u))) (V (g (φ v))) := by
    intro u v; by_contra hall; push Not at hall
    have hlt : ∑ a : Fin t, pairDens χ a (V (g (φ u))) (V (g (φ v))) < ∑ _a : Fin t, dmin :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht_pos⟩⟩) (fun a _ => hall a)
    rw [sum_pairDens_eq_one χ (hVne _) (hVne _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have heq : (t : ℝ) * dmin = ε / 64 := by
      have ht_r : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
      dsimp only [dmin]; field_simp [ht_r.ne']
    linarith
  let col_eff : Fin m → Fin m → Fin t := fun u v =>
    match colOf (φ u) (φ v) (c u v) with
    | some a => if dmin ≤ pairDens χ a (V (g (φ u))) (V (g (φ v))) then a else Classical.choose (hex_dense_col u v)
    | none => Classical.choose (hex_dense_col u v)
  have hcol_dens : ∀ u v : Fin m, dmin ≤ pairDens χ (col_eff u v) (V (g (φ u))) (V (g (φ v))) := by
    intro u v; dsimp only [col_eff]; cases colOf (φ u) (φ v) (c u v)
    · exact Classical.choose_spec (hex_dense_col u v)
    · rename_i a; dsimp only; split_ifs with h; exact h; exact Classical.choose_spec (hex_dense_col u v)
  let F' : Edges m := F.image (Finset.map e.symm.toEmbedding)
  have hF'3 : ∀ s ∈ F', s.card = 3 := by
    intro s hs; simp only [F', Finset.mem_image] at hs; obtain ⟨s0, hs0, rfl⟩ := hs
    rw [Finset.card_map]; exact hF s0 hs0
  have hF'_mem : ∀ i j k : Fin m, ({i, j, k} : Finset (Fin m)) ∈ F' ↔ ({e i, e j, e k} : Finset (Fin m)) ∈ F := by
    intro i j k; simp only [F', Finset.mem_image]; constructor
    · rintro ⟨s0, hs0, heq⟩
      have hmap : ({e i, e j, e k} : Finset (Fin m)) = s0 := by
        have := congrArg (Finset.map e.toEmbedding) heq
        have hcomp : (s0.map e.symm.toEmbedding).map e.toEmbedding = s0 := by
          ext x; simp
        rw [hcomp] at this; simpa [Finset.map_insert, Finset.map_singleton] using this.symm
      exact hmap ▸ hs0
    · intro h; refine ⟨{e i, e j, e k}, h, ?_⟩
      simp [Finset.map_insert, Finset.map_singleton]
  have htri_ok : ∀ i j k : Fin m, i < j → j < k → ({i, j, k} : Finset (Fin m)) ∈ F' →
      IsOctRegular H χ (col_eff i j) (col_eff j k) (col_eff i k) (V (g (φ i))) (V (g (φ j))) (V (g (φ k))) δ ∧
      α0 ≤ triadDens H χ (col_eff i j) (col_eff j k) (col_eff i k) (V (g (φ i))) (V (g (φ j))) (V (g (φ k))) := by
    intro i j k hij hjk hmem
    have hA := hφ_emb i j k hij hjk ((hF'_mem i j k).mp hmem)
    obtain ⟨a, b, c0, ha, hb, hc0, hda, hdb, hdc, hoct, hdens⟩ :=
      hAmem (φ i) (φ j) (φ k) (hφ_mono hij) (hφ_mono hjk) (c i j) (c j k) (c i k) hA
    have hce1 : col_eff i j = a := by dsimp only [col_eff, dmin]; rw [ha]; dsimp only; rw [if_pos hda]
    have hce2 : col_eff j k = b := by dsimp only [col_eff, dmin]; rw [hb]; dsimp only; rw [if_pos hdb]
    have hce3 : col_eff i k = c0 := by dsimp only [col_eff, dmin]; rw [hc0]; dsimp only; rw [if_pos hdc]
    rw [hce1, hce2, hce3]; exact ⟨hoct, hdens⟩
  obtain ⟨emb', hemb'⟩ := oct_counting_lemma F' hF'3 H (fun i => V (g (φ i))) (fun i => hVne _)
    (fun i j hij => hVdisj _ _ (hg_mono.injective.ne (hφ_mono.injective.ne hij)))
    χ col_eff α0 dmin δ (η_fn t) hα0_pos hα0_1 hdmin_pos hdmin_1 hδ_pos hδ_1 (hη_pos t ht_pos).le
    (min_le_right _ _) hη_le2
    (fun i j hij => hf_reg _ _ (hiso_lt (hφ_mono hij)).ne (col_eff i j))
    (fun i j _ => hcol_dens i j)
    (fun i j k hij hjk hm => (htri_ok i j k hij hjk hm).1)
    (fun i j k hij hjk hm => (htri_ok i j k hij hjk hm).2)
  refine ⟨e.symm.toEmbedding.trans emb', fun s hs => ?_⟩
  have h1 := hemb' (s.map e.symm.toEmbedding) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  rwa [Finset.map_map] at h1

end Reduced3GraphTransfer

theorem OMA.solution : OMA.R_arxiv_2305_11749_R1.H1 := by
  intro m F hF d ε hd hε hred
  obtain ⟨μ, hμ, n₀, hn₀⟩ := Reduced3GraphTransfer.reduced_3graph_transfer m F hF d ε hd hε hred
  refine ⟨μ, hμ, n₀, fun n hn H hH hUD => hn₀ n hn H hH fun U => ?_⟩
  convert hUD U using 3

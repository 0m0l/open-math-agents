import OMAStatements.S_mo_347468

section

open OMA.S_mo_347468

private lemma negDefQ_apply (m : ℕ) (v : Fin m → ℝ) :
    negDefQ m v = -∑ i : Fin m, v i * v i := by
  simp [negDefQ, QuadraticMap.weightedSumSquares_apply]

private lemma negDefQ_single (m : ℕ) (i : Fin m) :
    negDefQ m (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) = -1 := by
  rw [negDefQ_apply]
  have : ∑ j : Fin m, Pi.single (M := fun _ => ℝ) i (1 : ℝ) j *
      Pi.single (M := fun _ => ℝ) i (1 : ℝ) j = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [this]

private lemma negDefQ_polar_single_ne (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    QuadraticMap.polar (negDefQ m)
      (Pi.single (M := fun _ => ℝ) i (1 : ℝ))
      (Pi.single (M := fun _ => ℝ) j (1 : ℝ)) = 0 := by
  simp only [QuadraticMap.polar, negDefQ_apply]
  have hsum : ∀ k : Fin m,
      (Pi.single (M := fun _ => ℝ) i (1 : ℝ) k + Pi.single (M := fun _ => ℝ) j (1 : ℝ) k) *
        (Pi.single (M := fun _ => ℝ) i (1 : ℝ) k + Pi.single (M := fun _ => ℝ) j (1 : ℝ) k) =
      Pi.single (M := fun _ => ℝ) i (1 : ℝ) k * Pi.single (M := fun _ => ℝ) i (1 : ℝ) k +
        Pi.single (M := fun _ => ℝ) j (1 : ℝ) k * Pi.single (M := fun _ => ℝ) j (1 : ℝ) k := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne hij.symm]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  simp only [Pi.add_apply, hsum, Finset.sum_add_distrib]
  ring

private noncomputable def gen (m : ℕ) (i : Fin m) : CliffordAlgebra (negDefQ m) :=
  CliffordAlgebra.ι (negDefQ m) (Pi.single i 1)

private lemma gen_sq (m : ℕ) (i : Fin m) : gen m i * gen m i = -1 := by
  unfold gen
  rw [CliffordAlgebra.ι_sq_scalar, negDefQ_single, map_neg, map_one]

private lemma gen_anticomm (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    gen m i * gen m j = -(gen m j * gen m i) := by
  unfold gen
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := negDefQ m)
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  rw [negDefQ_polar_single_ne m hij, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private def vol8 {A : Type*} [Ring A] (g : Fin 8 → A) : A :=
  g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7

private lemma vol8_comm_of_anticomm {A : Type*} [Ring A] (g : Fin 8 → A) {x : A}
    (hx : ∀ i : Fin 8, x * g i = -(g i * x)) :
    x * vol8 g = vol8 g * x := by
  unfold vol8
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have h4 := hx 4; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
  calc x * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)
      = (x * g 0) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by simp [mul_assoc]
    _ = -(g 0 * (x * g 1) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [h0]; simp [mul_assoc]
    _ = g 0 * g 1 * (x * g 2) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [h1]; simp [mul_assoc]
    _ = -(g 0 * g 1 * g 2 * (x * g 3) * g 4 * g 5 * g 6 * g 7) := by rw [h2]; simp [mul_assoc]
    _ = g 0 * g 1 * g 2 * g 3 * (x * g 4) * g 5 * g 6 * g 7 := by rw [h3]; simp [mul_assoc]
    _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * (x * g 5) * g 6 * g 7) := by rw [h4]; simp [mul_assoc]
    _ = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (x * g 6) * g 7 := by rw [h5]; simp [mul_assoc]
    _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (x * g 7)) := by rw [h6]; simp [mul_assoc]
    _ = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * x := by rw [h7]; simp [mul_assoc]

private lemma vol8_anticomm {A : Type*} [Ring A] (g : Fin 8 → A)
    (hanti : ∀ i j : Fin 8, i ≠ j → g i * g j = -(g j * g i)) (i : Fin 8) :
    vol8 g * g i = -(g i * vol8 g) := by
  unfold vol8
  fin_cases i
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 0
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 0) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 0) * g 7) := by rw [hanti 7 0 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 0) * g 6 * g 7 := by rw [hanti 6 0 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * (g 4 * g 0) * g 5 * g 6 * g 7) := by rw [hanti 5 0 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * (g 3 * g 0) * g 4 * g 5 * g 6 * g 7 := by rw [hanti 4 0 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * (g 2 * g 0) * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 3 0 (by decide)]; simp [mul_assoc]
      _ = g 0 * (g 1 * g 0) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 2 0 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 1 0 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 1
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 1) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 1) * g 7) := by rw [hanti 7 1 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 1) * g 6 * g 7 := by rw [hanti 6 1 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * (g 4 * g 1) * g 5 * g 6 * g 7) := by rw [hanti 5 1 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * (g 3 * g 1) * g 4 * g 5 * g 6 * g 7 := by rw [hanti 4 1 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * (g 2 * g 1) * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 3 1 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 1) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 2 1 (by decide)]; simp [mul_assoc]
      _ = -(g 1 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by
            conv_lhs => rw [hanti 0 1 (by decide)]
            simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 2
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 2) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 2) * g 7) := by rw [hanti 7 2 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 2) * g 6 * g 7 := by rw [hanti 6 2 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * (g 4 * g 2) * g 5 * g 6 * g 7) := by rw [hanti 5 2 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * (g 3 * g 2) * g 4 * g 5 * g 6 * g 7 := by rw [hanti 4 2 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 2) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 3 2 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 2) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 2 (by decide)]; simp [mul_assoc]
      _ = -(g 2 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 2 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 3
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 3) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 3) * g 7) := by rw [hanti 7 3 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 3) * g 6 * g 7 := by rw [hanti 6 3 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * (g 4 * g 3) * g 5 * g 6 * g 7) := by rw [hanti 5 3 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * (g 2 * g 3) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 4 3 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 3) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 2 3 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 3) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 3 (by decide)]; simp [mul_assoc]
      _ = -(g 3 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 3 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 4
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 4) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 4) * g 7) := by rw [hanti 7 4 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 4) * g 6 * g 7 := by rw [hanti 6 4 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * (g 3 * g 4) * g 4 * g 5 * g 6 * g 7) := by rw [hanti 5 4 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * (g 2 * g 4) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 3 4 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 4) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 2 4 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 4) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 4 (by decide)]; simp [mul_assoc]
      _ = -(g 4 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 4 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 5
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 5) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 5) * g 7) := by rw [hanti 7 5 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * (g 4 * g 5) * g 5 * g 6 * g 7 := by rw [hanti 6 5 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * (g 3 * g 5) * g 4 * g 5 * g 6 * g 7) := by rw [hanti 4 5 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * (g 2 * g 5) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 3 5 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 5) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 2 5 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 5) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 5 (by decide)]; simp [mul_assoc]
      _ = -(g 5 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 5 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 6
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * (g 7 * g 6) := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 6) * g 6 * g 7) := by rw [hanti 7 6 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * (g 4 * g 6) * g 5 * g 6 * g 7 := by rw [hanti 5 6 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * (g 3 * g 6) * g 4 * g 5 * g 6 * g 7) := by rw [hanti 4 6 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * (g 2 * g 6) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 3 6 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 6) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 2 6 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 6) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 6 (by decide)]; simp [mul_assoc]
      _ = -(g 6 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 6 (by decide)]; simp [mul_assoc]
  · calc g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 7
        = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * (g 6 * g 7) * g 7 := by simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * g 3 * g 4 * (g 5 * g 7) * g 6 * g 7) := by rw [hanti 6 7 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * g 2 * g 3 * (g 4 * g 7) * g 5 * g 6 * g 7 := by rw [hanti 5 7 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * g 1 * g 2 * (g 3 * g 7) * g 4 * g 5 * g 6 * g 7) := by rw [hanti 4 7 (by decide)]; simp [mul_assoc]
      _ = g 0 * g 1 * (g 2 * g 7) * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 3 7 (by decide)]; simp [mul_assoc]
      _ = -(g 0 * (g 1 * g 7) * g 2 * g 3 * g 4 * g 5 * g 6 * g 7) := by rw [hanti 2 7 (by decide)]; simp [mul_assoc]
      _ = (g 0 * g 7) * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 := by rw [hanti 1 7 (by decide)]; simp [mul_assoc]
      _ = -(g 7 * (g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7)) := by rw [hanti 0 7 (by decide)]; simp [mul_assoc]

private lemma vol8_sq {A : Type*} [Ring A] (g : Fin 8 → A)
    (hsq : ∀ i : Fin 8, g i * g i = -1)
    (hanti : ∀ i j : Fin 8, i ≠ j → g i * g j = -(g j * g i)) :
    vol8 g * vol8 g = 1 := by
  have ha := vol8_anticomm g hanti
  -- Move g 0, g 1, ..., g 7 one by one from the right vol8 across the left vol8
  -- Wait: vol8 g * (g 0 * ... * g 7) = -(g 0 * vol8 g) * (g 1 * ... * g 7) = ...
  -- Actually simpler: just move each g_i from the right factor to cancel its partner on the left!
  have h1 : ∀ a b : A, a * b = -(b * a) → a * a = -1 → b * b = -1 → (a * b) * (a * b) = -1 := by
    intro a b hab ha2 hb2
    calc (a * b) * (a * b) = a * (b * a) * b := by simp [mul_assoc]
      _ = a * (-(a * b)) * b := by rw [hab]; simp
      _ = -((a * a) * (b * b)) := by simp [mul_assoc]
      _ = -((-1) * (-1)) := by rw [ha2, hb2]
      _ = -1 := by simp
  have hpair : ∀ (i j : Fin 8), i ≠ j → (g i * g j) * (g i * g j) = -1 :=
    fun i j hij => h1 (g i) (g j) (hanti i j hij) (hsq i) (hsq j)
  have hcomm_pair : ∀ (i j k l : Fin 8), i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (g i * g j) * (g k * g l) = (g k * g l) * (g i * g j) := by
    intro i j k l hik hil hjk hjl
    calc (g i * g j) * (g k * g l)
        = g i * (g j * g k) * g l := by simp [mul_assoc]
      _ = -(g i * g k * (g j * g l)) := by rw [hanti j k hjk]; simp [mul_assoc]
      _ = (g i * g k) * g l * g j := by rw [hanti j l hjl]; simp [mul_assoc]
      _ = -(g k * (g i * g l) * g j) := by rw [hanti i k hik]; simp [mul_assoc]
      _ = (g k * g l) * (g i * g j) := by rw [hanti i l hil]; simp [mul_assoc]
  set p0 := g 0 * g 1
  set p1 := g 2 * g 3
  set p2 := g 4 * g 5
  set p3 := g 6 * g 7
  have hp0 : p0 * p0 = -1 := hpair 0 1 (by decide)
  have hp1 : p1 * p1 = -1 := hpair 2 3 (by decide)
  have hp2 : p2 * p2 = -1 := hpair 4 5 (by decide)
  have hp3 : p3 * p3 = -1 := hpair 6 7 (by decide)
  have c01 : p0 * p1 = p1 * p0 := hcomm_pair 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have c02 : p0 * p2 = p2 * p0 := hcomm_pair 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have c03 : p0 * p3 = p3 * p0 := hcomm_pair 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have c12 : p1 * p2 = p2 * p1 := hcomm_pair 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have c13 : p1 * p3 = p3 * p1 := hcomm_pair 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
  have c23 : p2 * p3 = p3 * p2 := hcomm_pair 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have hvol : vol8 g = p0 * p1 * p2 * p3 := by simp [vol8, p0, p1, p2, p3, mul_assoc]
  rw [hvol]
  calc (p0 * p1 * p2 * p3) * (p0 * p1 * p2 * p3)
      = (p0 * p0) * (p1 * p1) * (p2 * p2) * (p3 * p3) := by
        calc (p0 * p1 * p2 * p3) * (p0 * p1 * p2 * p3)
            = p0 * p1 * p2 * (p3 * p0) * p1 * p2 * p3 := by simp [mul_assoc]
          _ = p0 * p1 * (p2 * p0) * p3 * p1 * p2 * p3 := by rw [← c03]; simp [mul_assoc]
          _ = p0 * (p1 * p0) * p2 * p3 * p1 * p2 * p3 := by rw [← c02]; simp [mul_assoc]
          _ = (p0 * p0) * p1 * p2 * (p3 * p1) * p2 * p3 := by rw [← c01]; simp [mul_assoc]
          _ = (p0 * p0) * p1 * (p2 * p1) * p3 * p2 * p3 := by rw [← c13]; simp [mul_assoc]
          _ = (p0 * p0) * (p1 * p1) * p2 * (p3 * p2) * p3 := by rw [← c12]; simp [mul_assoc]
          _ = (p0 * p0) * (p1 * p1) * (p2 * p2) * (p3 * p3) := by rw [← c23]; simp [mul_assoc]
    _ = (-1) * (-1) * (-1) * (-1) := by rw [hp0, hp1, hp2, hp3]
    _ = 1 := by simp

private lemma ι_eq_sum_gen (m : ℕ) (v : Fin m → ℝ) :
    CliffordAlgebra.ι (negDefQ m) v = ∑ i : Fin m, v i • gen m i := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, gen]

private noncomputable def proj8 (n : ℕ) : (Fin (n + 8) → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v i := v ⟨i.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def projn (n : ℕ) : (Fin (n + 8) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v j := v ⟨j.1 + 8, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def emb8 (n : ℕ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin (n + 8) → ℝ) where
  toFun v k := if h : k.1 < 8 then v ⟨k.1, h⟩ else 0
  map_add' x y := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private noncomputable def embn (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 8) → ℝ) where
  toFun v k := if h : 8 ≤ k.1 then v ⟨k.1 - 8, by omega⟩ else 0
  map_add' x y := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private lemma sum_fin_add_eight (n : ℕ) (f : Fin (n + 8) → ℝ) :
    ∑ k : Fin (n + 8), f k =
      (∑ i : Fin 8, f ⟨i.1, by omega⟩) + (∑ j : Fin n, f ⟨j.1 + 8, by omega⟩) := by
  have hsplit : (Finset.univ : Finset (Fin (n + 8))) =
      (Finset.univ.image (fun i : Fin 8 => (⟨i.1, by omega⟩ : Fin (n + 8)))) ∪
      (Finset.univ.image (fun j : Fin n => (⟨j.1 + 8, by omega⟩ : Fin (n + 8)))) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    by_cases hk : k.1 < 8
    · left; exact ⟨⟨k.1, hk⟩, rfl⟩
    · right; exact ⟨⟨k.1 - 8, by omega⟩, by ext; simp; omega⟩
  rw [hsplit, Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image]
    · intro a _ b _ hab; have h := congrArg Fin.val hab; dsimp at h; exact Fin.ext (by omega)
    · intro a _ b _ hab; have h := congrArg Fin.val hab; dsimp at h; exact Fin.ext h
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    have := congrArg Fin.val hj
    dsimp at this
    omega

private lemma negDefQ_split (n : ℕ) (v : Fin (n + 8) → ℝ) :
    negDefQ (n + 8) v = negDefQ 8 (proj8 n v) + negDefQ n (projn n v) := by
  simp only [negDefQ_apply, proj8, projn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin_add_eight n (fun k => v k * v k)]
  ring

private lemma negDefQ_emb8 (n : ℕ) (v : Fin 8 → ℝ) :
    negDefQ (n + 8) (emb8 n v) = negDefQ 8 v := by
  simp only [negDefQ_apply, emb8, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin_add_eight]
  congr 1
  have h1 : ∑ i : Fin 8,
      (if h : i.1 < 8 then v ⟨i.1, h⟩ else 0) * (if h : i.1 < 8 then v ⟨i.1, h⟩ else 0) =
      ∑ i : Fin 8, v i * v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  have h2 : ∑ j : Fin n,
      (if h : j.1 + 8 < 8 then v ⟨j.1 + 8, h⟩ else 0) *
      (if h : j.1 + 8 < 8 then v ⟨j.1 + 8, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ¬ (j.1 + 8 < 8) := by omega
    simp [hj]
  rw [h1, h2, add_zero]

private lemma negDefQ_embn (n : ℕ) (v : Fin n → ℝ) :
    negDefQ (n + 8) (embn n v) = negDefQ n v := by
  simp only [negDefQ_apply, embn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fin_add_eight]
  congr 1
  have h1 : ∑ i : Fin 8,
      (if h : 8 ≤ i.1 then v ⟨i.1 - 8, by omega⟩ else 0) *
      (if h : 8 ≤ i.1 then v ⟨i.1 - 8, by omega⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : ¬ (8 ≤ i.1) := by omega
    simp [hi]
  have h2 : ∑ j : Fin n,
      (if h : 8 ≤ j.1 + 8 then v ⟨j.1 + 8 - 8, by omega⟩ else 0) *
      (if h : 8 ≤ j.1 + 8 then v ⟨j.1 + 8 - 8, by omega⟩ else 0) =
      ∑ j : Fin n, v j * v j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : 8 ≤ j.1 + 8 := by omega
    simp [hj]
  rw [h1, h2, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_347468.main := by
  intro n
  let ω8 : CliffordAlgebra (negDefQ 8) := vol8 (gen 8)
  have hω8_sq : ω8 * ω8 = 1 :=
    vol8_sq (gen 8) (gen_sq 8) (fun i j hij => gen_anticomm 8 hij)
  have hω8_anti : ∀ i : Fin 8, ω8 * gen 8 i = -(gen 8 i * ω8) :=
    vol8_anticomm (gen 8) (fun i j hij => gen_anticomm 8 hij)
  have hω8_anti_ι : ∀ v : Fin 8 → ℝ,
      CliffordAlgebra.ι (negDefQ 8) v * ω8 + ω8 * CliffordAlgebra.ι (negDefQ 8) v = 0 := by
    intro v
    rw [ι_eq_sum_gen, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hω8_anti i, smul_neg, add_neg_cancel]
  -- Forward map Φ : Cl_{n+8} →ₐ[ℝ] Cl_n ⊗[ℝ] Cl_8
  let f : (Fin (n + 8) → ℝ) →ₗ[ℝ]
      TensorProduct ℝ (CliffordAlgebra (negDefQ n)) (CliffordAlgebra (negDefQ 8)) :=
    { toFun := fun v =>
        TensorProduct.tmul ℝ 1 (CliffordAlgebra.ι (negDefQ 8) (proj8 n v)) +
        TensorProduct.tmul ℝ (CliffordAlgebra.ι (negDefQ n) (projn n v)) ω8
      map_add' := fun x y => by
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun c x => by
        simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_add,
          RingHom.id_apply] }
  let Φ : CliffordAlgebra (negDefQ (n + 8)) →ₐ[ℝ]
      TensorProduct ℝ (CliffordAlgebra (negDefQ n)) (CliffordAlgebra (negDefQ 8)) :=
    CliffordAlgebra.lift (negDefQ (n + 8)) ⟨f, fun v => by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      set u := CliffordAlgebra.ι (negDefQ 8) (proj8 n v)
      set w := CliffordAlgebra.ι (negDefQ n) (projn n v)
      have h1 : TensorProduct.tmul ℝ (1 : CliffordAlgebra (negDefQ n)) u *
          TensorProduct.tmul ℝ (1 : CliffordAlgebra (negDefQ n)) u =
          algebraMap ℝ _ (negDefQ 8 (proj8 n v)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, CliffordAlgebra.ι_sq_scalar]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        rw [TensorProduct.tmul_smul, Algebra.TensorProduct.one_def]
      have h2 : TensorProduct.tmul ℝ w ω8 * TensorProduct.tmul ℝ w ω8 =
          algebraMap ℝ _ (negDefQ n (projn n v)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hω8_sq, CliffordAlgebra.ι_sq_scalar]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        rw [← TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
      have hcross : TensorProduct.tmul ℝ (1 : CliffordAlgebra (negDefQ n)) u *
            TensorProduct.tmul ℝ w ω8 +
          TensorProduct.tmul ℝ w ω8 *
            TensorProduct.tmul ℝ (1 : CliffordAlgebra (negDefQ n)) u = 0 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, ← TensorProduct.tmul_add, hω8_anti_ι, TensorProduct.tmul_zero]
      calc (TensorProduct.tmul ℝ 1 u + TensorProduct.tmul ℝ w ω8) *
            (TensorProduct.tmul ℝ 1 u + TensorProduct.tmul ℝ w ω8)
          = (TensorProduct.tmul ℝ 1 u * TensorProduct.tmul ℝ 1 u) +
            (TensorProduct.tmul ℝ 1 u * TensorProduct.tmul ℝ w ω8 +
              TensorProduct.tmul ℝ w ω8 * TensorProduct.tmul ℝ 1 u) +
            (TensorProduct.tmul ℝ w ω8 * TensorProduct.tmul ℝ w ω8) := by
              noncomm_ring
        _ = algebraMap ℝ _ (negDefQ 8 (proj8 n v)) + 0 +
            algebraMap ℝ _ (negDefQ n (projn n v)) := by rw [h1, hcross, h2]
        _ = algebraMap ℝ _ (negDefQ (n + 8) v) := by
              rw [add_zero, ← map_add, ← negDefQ_split]⟩
  -- Backward map Ψ : Cl_n ⊗[ℝ] Cl_8 →ₐ[ℝ] Cl_{n+8}
  let g8 : Fin 8 → CliffordAlgebra (negDefQ (n + 8)) := fun i => gen (n + 8) ⟨i.1, by omega⟩
  let ωn8 : CliffordAlgebra (negDefQ (n + 8)) := vol8 g8
  have hωn8_sq : ωn8 * ωn8 = 1 :=
    vol8_sq g8 (fun i => gen_sq (n + 8) _)
      (fun i j hij => gen_anticomm (n + 8) (by intro h; apply hij; exact Fin.ext (Fin.mk.inj h)))
  have hωn8_anti : ∀ i : Fin 8, ωn8 * g8 i = -(g8 i * ωn8) :=
    vol8_anticomm g8
      (fun i j hij => gen_anticomm (n + 8) (by intro h; apply hij; exact Fin.ext (Fin.mk.inj h)))
  have hωn8_comm_high : ∀ j : Fin n,
      gen (n + 8) ⟨j.1 + 8, by omega⟩ * ωn8 = ωn8 * gen (n + 8) ⟨j.1 + 8, by omega⟩ := by
    intro j
    exact vol8_comm_of_anticomm g8 fun i =>
      gen_anticomm (n + 8) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hωn8_comm_embn : ∀ v : Fin n → ℝ,
      CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) * ωn8 =
        ωn8 * CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) := by
    intro v
    rw [ι_eq_sum_gen, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 8 ≤ k.1
    · have hk' : k = ⟨(k.1 - 8) + 8, by omega⟩ := by ext; simp; omega
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      conv_lhs => rw [hk']
      conv_rhs => rw [hk']
      exact hωn8_comm_high ⟨k.1 - 8, by omega⟩
    · simp [embn, hk]
  let ψ8 : CliffordAlgebra (negDefQ 8) →ₐ[ℝ] CliffordAlgebra (negDefQ (n + 8)) :=
    CliffordAlgebra.lift (negDefQ 8)
      ⟨(CliffordAlgebra.ι (negDefQ (n + 8))).comp (emb8 n), fun v => by
        simp [CliffordAlgebra.ι_sq_scalar, negDefQ_emb8]⟩
  let fn : (Fin n → ℝ) →ₗ[ℝ] CliffordAlgebra (negDefQ (n + 8)) :=
    { toFun := fun v => CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) * ωn8
      map_add' := fun x y => by simp [map_add, add_mul]
      map_smul' := fun c x => by simp [map_smul, smul_mul_assoc] }
  let ψn : CliffordAlgebra (negDefQ n) →ₐ[ℝ] CliffordAlgebra (negDefQ (n + 8)) :=
    CliffordAlgebra.lift (negDefQ n) ⟨fn, fun v => by
      dsimp only [fn, LinearMap.coe_mk, AddHom.coe_mk]
      calc (CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) * ωn8) *
            (CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) * ωn8)
          = CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) *
            (ωn8 * CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v)) * ωn8 := by simp [mul_assoc]
        _ = (CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v) *
              CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v)) * (ωn8 * ωn8) := by
              rw [← hωn8_comm_embn]; noncomm_ring
        _ = algebraMap ℝ _ (negDefQ n v) := by
              rw [CliffordAlgebra.ι_sq_scalar, negDefQ_embn, hωn8_sq, mul_one]⟩
  have hcomm_ψ : ∀ a b, Commute (ψn a) (ψ8 b) := by
    intro a b
    induction a using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r (ψ8 b)
    | ι v =>
      induction b using CliffordAlgebra.induction with
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact (Algebra.commutes r _).symm
      | ι u =>
        show ψn (CliffordAlgebra.ι (negDefQ n) v) * ψ8 (CliffordAlgebra.ι (negDefQ 8) u) =
          ψ8 (CliffordAlgebra.ι (negDefQ 8) u) * ψn (CliffordAlgebra.ι (negDefQ n) v)
        simp only [ψn, ψ8, CliffordAlgebra.lift_ι_apply, fn, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.comp_apply]
        rw [ι_eq_sum_gen (n + 8) (embn n v), ι_eq_sum_gen (n + 8) (emb8 n u)]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hk : 8 ≤ k.1
        · by_cases hl : l.1 < 8
          · simp only [smul_mul_assoc, mul_smul_comm]
            rw [smul_comm]
            congr 2
            have hkl : k ≠ ⟨l.1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hl' : gen (n + 8) l = g8 ⟨l.1, hl⟩ := rfl
            rw [hl']
            calc gen (n + 8) k * ωn8 * g8 ⟨l.1, hl⟩
                = gen (n + 8) k * (ωn8 * g8 ⟨l.1, hl⟩) := by rw [mul_assoc]
              _ = -(gen (n + 8) k * g8 ⟨l.1, hl⟩ * ωn8) := by rw [hωn8_anti]; simp [mul_assoc]
              _ = g8 ⟨l.1, hl⟩ * gen (n + 8) k * ωn8 := by
                    change -(gen (n + 8) k * gen (n + 8) ⟨l.1, by omega⟩ * ωn8) = _
                    rw [gen_anticomm (n + 8) hkl]
                    simp [g8, mul_assoc]
              _ = g8 ⟨l.1, hl⟩ * (gen (n + 8) k * ωn8) := by rw [mul_assoc]
          · simp [emb8, hl]
        · simp [embn, hk]
      | add x y hx hy =>
        rw [map_add]
        exact hx.add_right hy
      | mul x y hx hy =>
        rw [map_mul]
        exact hx.mul_right hy
    | add x y hx hy =>
      rw [map_add]
      exact hx.add_left hy
    | mul x y hx hy =>
      rw [map_mul]
      exact hx.mul_left hy
  let Ψ : TensorProduct ℝ (CliffordAlgebra (negDefQ n)) (CliffordAlgebra (negDefQ 8)) →ₐ[ℝ]
      CliffordAlgebra (negDefQ (n + 8)) :=
    Algebra.TensorProduct.lift ψn ψ8 hcomm_ψ
  -- Verify Φ and Ψ are inverses
  have hψ8_gen : ∀ i : Fin 8, ψ8 (gen 8 i) = g8 i := by
    intro i
    simp only [ψ8, gen, g8, CliffordAlgebra.lift_ι_apply, LinearMap.comp_apply]
    congr 1
    ext k
    simp only [emb8, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases hk : k.1 < 8
    · simp [hk, Fin.ext_iff]
    · have hne : k ≠ ⟨i.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hk, hne]
  have hψ8_ω8 : ψ8 ω8 = ωn8 := by
    simp only [ω8, ωn8, vol8, map_mul, hψ8_gen]
  have hΨΦ : Ψ.comp Φ = AlgHom.id ℝ _ := by
    apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Φ, CliffordAlgebra.lift_ι_apply, f, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      Ψ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hψ8_ω8,
      ψ8, ψn, fn]
    rw [mul_assoc, hωn8_sq, mul_one, ← map_add]
    congr 1
    ext k
    simp only [Pi.add_apply, emb8, embn, proj8, projn, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hk : k.1 < 8
    · have hk2 : ¬ (8 ≤ k.1) := by omega
      simp [hk, hk2]
    · have hk2 : 8 ≤ k.1 := by omega
      simp [hk, hk2]
  have hΦΨ : Φ.comp Ψ = AlgHom.id ℝ _ := by
    apply Algebra.TensorProduct.ext
    · apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun v => ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeLeft_apply, Ψ, Algebra.TensorProduct.lift_tmul, map_one,
        mul_one, ψn, CliffordAlgebra.lift_ι_apply, fn, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      have hΦ_embn : Φ (CliffordAlgebra.ι (negDefQ (n + 8)) (embn n v)) =
          TensorProduct.tmul ℝ (CliffordAlgebra.ι (negDefQ n) v) ω8 := by
        simp only [Φ, CliffordAlgebra.lift_ι_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : proj8 n (embn n v) = 0 := by
          ext i; simp [proj8, embn, show ¬ (8 ≤ i.1) by omega]
        have h2 : projn n (embn n v) = v := by
          ext j; simp [projn, embn]
        rw [h1, h2, map_zero, TensorProduct.tmul_zero, zero_add]
      have hΦ_g8 : ∀ i : Fin 8, Φ (g8 i) = TensorProduct.tmul ℝ 1 (gen 8 i) := by
        intro i
        simp only [g8, gen, Φ, CliffordAlgebra.lift_ι_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : proj8 n (Pi.single (⟨i.1, by omega⟩ : Fin (n + 8)) (1 : ℝ)) =
            Pi.single i (1 : ℝ) := by
          ext k
          simp only [proj8, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.mk.injEq]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; ext; exact h1
          · exfalso; apply h1; exact congrArg Fin.val h2
          · rfl
        have h2 : projn n (Pi.single (⟨i.1, by omega⟩ : Fin (n + 8)) (1 : ℝ)) = 0 := by
          ext j
          simp only [projn, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Pi.single_apply,
            Fin.mk.injEq]
          have : j.1 + 8 ≠ i.1 := by omega
          simp [this]
        rw [h1, h2, map_zero, TensorProduct.zero_tmul, add_zero]
      have hΦ_ωn8 : Φ ωn8 = TensorProduct.tmul ℝ 1 ω8 := by
        simp only [ωn8, ω8, vol8, map_mul, hΦ_g8, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hΦ_embn, hΦ_ωn8, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hω8_sq]
    · apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun u => ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply, Ψ, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul, ψ8, CliffordAlgebra.lift_ι_apply, Φ, f, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : proj8 n (emb8 n u) = u := by
        ext i; simp [proj8, emb8, i.2]
      have h2 : projn n (emb8 n u) = 0 := by
        ext j; simp [projn, emb8, show ¬ (j.1 + 8 < 8) by omega]
      rw [h1, h2, map_zero, TensorProduct.zero_tmul, add_zero]
  exact ⟨AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ⟩

end

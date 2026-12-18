import FormalConjectures.ErdosProblems.«91»
open Finset EuclideanGeometry Real
open scoped Real

theorem OMA.solution : type_of% @Erdos91.erdos_91.test.circleSeven_optimal := by
  let R := 1 / (2 * sin (π / 7))
  let V (k : ℕ) : ℝ² := !₂[R * cos (2 * π * k / 7) + R * cos (π / 7),
    R * sin (2 * π * k / 7) + R * sin (4 * π / 7)]
  let C (k : ℕ) := 2 * R * sin (π * k / 7)
  have hcs : Erdos91.circleSeven = (range 7).image V := rfl
  have hsin {k : ℕ} (h1 : 0 < k) (h2 : k < 7) : 0 < sin (π * k / 7) :=
    sin_pos_of_pos_of_lt_pi (by positivity) <| by
      have : (k : ℝ) < 7 := by exact_mod_cast h2
      nlinarith [pi_pos]
  have hcpos {k : ℕ} (h1 : 0 < k) (h2 : k < 7) : 0 < C k := by
    have := hsin h1 h2; have h17 := hsin one_pos (by decide); simp at h17; dsimp [C, R]; positivity
  have hdist {i j : ℕ} (hij : i < j) (hj : j < 7) : dist (V i) (V j) = C (j - i) := by
    apply (sq_eq_sq₀ dist_nonneg (hcpos (by omega) (by omega)).le).1
    have hcos := cos_sub (2 * π * j / 7) (2 * π * i / 7)
    rw [show 2 * π * j / 7 - 2 * π * i / 7 = 2 * (π * ↑(j - i) / 7) by
      rw [Nat.cast_sub hij.le]; ring, cos_two_mul_eq_one_sub] at hcos
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [V, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, C]
    linear_combination (norm := ring_nf) R ^ 2 * sin_sq_add_cos_sq (2 * π * i / 7) +
      R ^ 2 * sin_sq_add_cos_sq (2 * π * j / 7) + 2 * R ^ 2 * hcos
  have hcard : Erdos91.circleSeven.card = 7 := by
    rw [hcs, card_image_of_injOn, card_range]
    intro i hi j hj he; by_contra hn
    wlog h : i < j generalizing i j
    · exact this hj hi he.symm (Ne.symm hn) (by omega)
    have hj := mem_range.1 hj
    have := hcpos (k := j - i) (by omega) (by omega)
    rw [← hdist h hj, he, dist_self] at this; linarith
  classical
  have hup : distinctDistances Erdos91.circleSeven ≤ 3 := by
    refine (card_le_card (s := distanceSet Erdos91.circleSeven) (t := {C 1, C 2, C 3}) ?_).trans card_le_three
    have hmem {i j : ℕ} (hij : i < j) (hj : j < 7) : dist (V i) (V j) ∈ ({C 1, C 2, C 3} : Finset ℝ) := by
      rw [hdist hij hj]
      have hs (n m : ℝ) (h : n + m = 7) : sin (π * n / 7) = sin (π * m / 7) := by
        rw [show π * n / 7 = π - π * m / 7 by linear_combination π / 7 * h, sin_pi_sub]
      set k := j - i
      have : 0 < k := by omega
      have : k < 7 := by omega
      interval_cases k <;> simp [C, hs 4 3 (by norm_num), hs 5 2 (by norm_num), hs 6 1 (by norm_num)]
    intro t ht
    simp only [distanceSet, hcs, mem_image, mem_offDiag, mem_range, Prod.exists] at ht
    rcases ht with ⟨_, _, ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · exact hmem h hj
    · exact (hne rfl).elim
    · rw [dist_comm]; exact hmem h hi
  refine ⟨hcard, le_antisymm (hup.trans (le_csInf ⟨_, _, hcard, rfl⟩ ?_)) (Nat.sInf_le ⟨_, hcard, rfl⟩)⟩
  rintro _ ⟨A, hA, rfl⟩
  by_contra! hsmall
  let s := distanceSet A
  have hp : ∀ t ∈ s, 0 < t := by
    rintro _ ht; obtain ⟨⟨_, _⟩, h, rfl⟩ := mem_image.1 ht; exact dist_pos.2 (mem_offDiag.1 h).2.2
  obtain ⟨r, u, hr, hu, hru⟩ : ∃ r u, 0 < r ∧ 0 < u ∧ ∀ t ∈ s, t = r ∨ t = u := by
    have : s.card < 3 := hsmall
    interval_cases e : s.card
    · exact ⟨1, 1, one_pos, one_pos, by simp [card_eq_zero.1 e]⟩
    · obtain ⟨r, e⟩ := card_eq_one.1 e; exact ⟨r, r, hp _ (by simp [e]), hp _ (by simp [e]), by simp [e]⟩
    · obtain ⟨r, u, _, e⟩ := card_eq_two.1 e; exact ⟨r, u, hp _ (by simp [e]), hp _ (by simp [e]), by simp [e]⟩
  let x (i : A) := i.1 0
  let y (i : A) := i.1 1
  let q (i : A) := x i ^ 2 + y i ^ 2
  let a := r ^ 2
  let b := u ^ 2
  let v (i : A) : Fin 6 → ℝ := ![1, x i, y i, x i ^ 2, x i * y i, y i ^ 2]
  let w (i : A) : Fin 6 → ℝ := ![q i ^ 2 - (a + b) * q i + a * b / 2, (a + b - 4 * q i) * x i,
    (a + b - 4 * q i) * y i, q i + 2 * x i ^ 2, 4 * x i * y i, q i + 2 * y i ^ 2]
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent ℝ v => by
    have := hl.fintype_card_le_finrank; simp [hA] at this
  have hv (k : Fin 6) : ∑ i, c i * v i k = 0 := by simpa [Finset.sum_apply] using congrFun hc k
  let K (i j : A) := (dist i.1 j.1 ^ 2 - a) * (dist i.1 j.1 ^ 2 - b)
  have hdiag (i j : A) : K i j = if i = j then a * b else 0 := by
    split_ifs with e
    · subst e; simp [K]
    · have hd : dist i.1 j.1 ∈ s := mem_image.2 ⟨(i.1, j.1), mem_offDiag.2 ⟨i.2, j.2, fun h => e (Subtype.ext h)⟩, rfl⟩
      rcases hru _ hd with h | h <;> simp [K, a, b, h]
  have hpos : 0 < ∑ i, ∑ j, c i * c j * K i j := by
    have : ∑ i, ∑ j, c i * c j * K i j = ∑ i, c i ^ 2 * (a * b) := by
      simp [hdiag, mul_ite, sq, mul_assoc]
    rw [this]; dsimp [a, b]
    exact sum_pos' (fun _ _ => by positivity) ⟨i₀, mem_univ _, by positivity⟩
  have hzero : ∑ i, ∑ j, c i * c j * K i j = 0 := by
    have hK (i j : A) : K i j = ∑ k, (w i k * v j k + w j k * v i k) := by
      simp [K, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Fin.sum_univ_six, w, v, q, x, y]
      ring
    have he (i j : A) : c i * c j * K i j = ∑ k, (c i * w i k * (c j * v j k) + c i * v i k * (c j * w j k)) := by
      rw [hK, mul_sum]; refine sum_congr rfl fun k _ => by ring
    simp_rw [he, sum_comm (s := (univ : Finset A)) (t := (univ : Finset (Fin 6))),
      sum_add_distrib, ← mul_sum, ← sum_mul, hv, mul_zero, zero_mul, sum_const_zero, add_zero]
  linarith

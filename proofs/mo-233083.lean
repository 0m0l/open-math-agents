import OMAStatements.S_mo_233083
import Mathlib.Tactic

-- Problem: mo-233083
-- Upstream: https://mathoverflow.net/questions/233083
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_233083

private lemma skew {M : Fin 5 → Fin 5 → ℚ} (h : IsSkew5 M) :
    M 1 0 = -M 0 1 ∧ M 2 0 = -M 0 2 ∧ M 3 0 = -M 0 3 ∧ M 4 0 = -M 0 4 ∧
    M 2 1 = -M 1 2 ∧ M 3 1 = -M 1 3 ∧ M 4 1 = -M 1 4 ∧
    M 3 2 = -M 2 3 ∧ M 4 2 = -M 2 4 ∧ M 4 3 = -M 3 4 :=
  ⟨h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _, h.2 _ _⟩

private lemma sum5_add (f g : Fin 5 → ℚ) : sum5 (fun k => f k + g k) = sum5 f + sum5 g := by
  simp [sum5]; ring

private lemma sum5_l (a : Fin 5) (c : ℚ) (f : Fin 5 → ℚ) :
    sum5 (fun k => (if a = k then c else 0) * f k) = c * f a := by
  fin_cases a <;> simp [sum5]

private lemma sum5_r (a : Fin 5) (c : ℚ) (f : Fin 5 → ℚ) :
    sum5 (fun k => f k * if a = k then c else 0) = f a * c := by
  fin_cases a <;> simp [sum5]

private lemma conj_shear (a b : Fin 5) (t : ℚ) {M : Fin 5 → Fin 5 → ℚ} (h : IsSkew5 M) (i j : Fin 5) :
    conj5 (shear5 a b t) M i j =
      M i j + (if i = a then t * M b j else 0) + (if j = a then t * M i b else 0) := by
  have e1 : ∀ k, sum5 (fun p => shear5 a b t i p * M p k) =
      M i k + if i = a then t * M b k else 0 := fun k => by
    simp only [shear5, add_mul, sum5_add, sum5_l, one_mul]
    by_cases hi : i = a
    · simp only [hi, true_and, if_true, eq_comm (b := b), sum5_l]
    · simp [hi, sum5]
  have e2 : ∀ p k, sum5 (fun q => M p q * shear5 a b t k q) =
      M p k + if k = a then t * M p b else 0 := fun p k => by
    simp only [shear5, mul_add, sum5_add, sum5_r, mul_one]
    by_cases hk : k = a
    · simp only [hk, true_and, if_true, eq_comm (b := b), sum5_r]; ring
    · simp [hk, sum5]
  have c : conj5 (shear5 a b t) M i j =
      sum5 (fun q => (sum5 (fun p => shear5 a b t i p * M p q)) * shear5 a b t j q) := by
    simp [conj5, sum5]; ring
  rw [c]; simp only [e1, add_mul, sum5_add, e2]
  by_cases hi : i = a
  · have hm : sum5 (fun q => t * M b q * shear5 a b t j q) =
        t * sum5 (fun q => M b q * shear5 a b t j q) := by simp [sum5]; ring
    simp only [hi, if_true]
    rw [hm, e2]
    by_cases hj : j = a <;> (simp [hj, h.1]; try ring)
  · simp [hi, sum5]

private lemma shear (a b : Fin 5) (hab : a ≠ b) (t : ℚ) : IsPfaffEquiv5 (shear5 a b t) 1 := by
  intro M h j
  have sh : ∀ v : Fin 5 → ℚ, sum5 (fun k => shear5 a b t k j * v k) =
      v j + if j = b then t * v a else 0 := fun v => by
    simp only [shear5, add_mul, sum5_add, eq_comm (b := j), sum5_l, one_mul]
    by_cases hj : j = b
    · simp only [hj, and_true, if_true, eq_comm (b := a), sum5_l]
    · simp [hj, sum5]
  rw [sh]
  fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases j <;>
    simp [pfaff5, conj_shear _ _ _ h, h.1, skew h] <;> ring

private lemma km (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x = fun i j =>
    ![![0, x 3, lam * x 1, -(lam * x 4), -x 2],
      ![-x 3, 0, x 4, lam * x 2, -(lam * x 0)],
      ![-(lam * x 1), -x 4, 0, x 0, lam * x 3],
      ![lam * x 4, -(lam * x 2), -x 0, 0, x 1],
      ![x 2, lam * x 0, -(lam * x 3), -x 1, 0]] i j := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma kf (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5) :
    pfaff5 (kleinMat lam x) i =
      x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i := by
  rw [km]; fin_cases i <;> simp [pfaff5] <;> ring

private lemma s2 {n : ℕ} (hn : 3 ≤ n) : dimSym2 n = 2 * n + dimIdealQuadrics n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold dimSym2 dimIdealQuadrics
  rw [Nat.add_sub_cancel, show (m + 3) * (m + 3 + 1) = 2 * (2 * (m + 3)) + (m + 3) * m by ring,
    Nat.mul_add_div (by decide)]

theorem OMA.solution : type_of% @OMA.S_mo_233083.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ => s2
  · decide
  · exact fun n h => by have := Nat.one_le_pow 2 n h; omega
  · intro n hn
    have hd : 2 ∣ n * (n - 3) := by
      rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
      · exact ⟨r * (2 * r - 3), by ring⟩
      · exact ⟨(2 * r + 1) * (r - 1), by rw [show 2 * r + 1 - 3 = 2 * (r - 1) by omega]; ring⟩
    have eq : dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) := by
      rw [s2 (by omega), dimGrassmannian, Nat.add_sub_cancel, dimIdealQuadrics]
      calc n * (n - 3) / 2 * (2 * n) = n * (n * (n - 3) / 2 * 2) := by ring
        _ = n ^ 2 * (n - 3) := by rw [Nat.div_mul_cancel hd]; ring
    rw [eq]
    refine ⟨rfl, ⟨fun h => ?_, fun h => by subst h; norm_num⟩, fun h => by
      have : 2 ≤ n - 3 := by omega
      nlinarith⟩
    have : n ^ 2 * (n - 3) = n ^ 2 * 1 := by simpa using h
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    omega
  · exact fun μ c0 c1 h =>
      ⟨by simpa [jacobiQ0, jacobiQ1] using h (fun i => if i = 0 then 1 else 0),
       by simpa [jacobiQ0, jacobiQ1] using h (fun i => if i = 1 then 1 else 0)⟩
  · intro μ x; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jacobiQ0, jacobiQ1, shift4, modSign4] <;> ring
  · intro μ u v
    have jp : jacobiPencilMat μ u v = fun i j =>
        ![![u, 0, μ * v, 0], ![0, v, 0, μ * u], ![μ * v, 0, u, 0], ![0, μ * u, 0, v]] i j := by
      funext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [jp]; simp [det4]; ring
  · intro μ
    refine ⟨fun ⟨a, b, c⟩ => ⟨by grind, fun h => ?_, fun h => by nlinarith [sq_nonneg μ]⟩,
      fun ⟨a, b, _⟩ => ?_⟩
    · rcases mul_eq_zero.mp (show (μ - 1) * (μ + 1) = 0 by linear_combination h) with h | h <;>
        [exact b (by linarith); exact c (by linarith)]
    · exact ⟨fun h => a (by linarith), fun h => b (by nlinarith), fun h => b (by nlinarith)⟩
  · exact fun M h i => by fin_cases i <;> simp [sum5, pfaff5, h.1, skew h] <;> ring
  · exact fun d M h j => by fin_cases j <;> simp [sum5, conj5, diag5, pfaff5, h.1, skew h] <;> ring
  · exact shear
  · intro g1 g2 δ1 δ2 h1 h2 M h j
    have cs : IsSkew5 (conj5 g2 M) :=
      ⟨fun _ => by simp [conj5, sum5, h.1, skew h]; ring,
       fun _ _ => by simp [conj5, sum5, h.1, skew h]; ring⟩
    have cm : conj5 (mul5 g1 g2) M = conj5 g1 (conj5 g2 M) := by
      funext _ _; simp [conj5, mul5, sum5]; ring
    rw [cm]
    have e1 := h1 _ cs
    have e2 := h2 M h j
    calc sum5 (fun k => mul5 g1 g2 k j * pfaff5 (conj5 g1 (conj5 g2 M)) k)
        = sum5 (fun l => g2 l j * sum5 (fun k => g1 k l * pfaff5 (conj5 g1 (conj5 g2 M)) k)) := by
            simp [sum5, mul5]; ring
      _ = δ1 * sum5 (fun l => g2 l j * pfaff5 (conj5 g2 M) l) := by simp only [e1]; simp [sum5]; ring
      _ = δ1 * δ2 * pfaff5 M j := by rw [e2]; ring
  · intro g gInv M δ hM hinv hg hδ
    have h := hg M hM
    refine ⟨fun h0 k => ?_, fun h0 j => by
      have := h j; simp [h0, sum5, hδ] at this; exact this⟩
    have hz : ∀ l, sum5 (fun i => g i l * pfaff5 (conj5 g M) i) = 0 := fun l => by
      rw [h l, h0 l, mul_zero]
    have hid : ∀ i, sum5 (fun l => g i l * gInv l k) = id5 i k := fun i =>
      congrFun (congrFun hinv i) k
    calc pfaff5 (conj5 g M) k = sum5 (fun i => id5 i k * pfaff5 (conj5 g M) i) := by
          fin_cases k <;> simp [sum5, id5]
      _ = sum5 (fun i => sum5 (fun l => g i l * gInv l k) * pfaff5 (conj5 g M) i) := by
          simp only [hid]
      _ = sum5 (fun l => gInv l k * sum5 (fun i => g i l * pfaff5 (conj5 g M) i)) := by
          simp [sum5]; ring
      _ = 0 := by simp only [hz]; simp [sum5]
  · intro lam x
    rw [km]
    exact ⟨fun i => by fin_cases i <;> rfl, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  · exact kf
  · exact fun lam x i => by simp only [kf]; fin_cases i <;> simp [shift5]
  · intro lam hlam c h i
    have := h (fun j => if j = i then 1 else 0)
    fin_cases i <;> simpa [sum5, kf, hlam] using this
  · intro x
    refine ⟨fun h => ?_, fun ⟨k, a, b, c⟩ i => by
      rw [kf]; fin_cases k <;> fin_cases i <;> simp_all⟩
    have h0 : ∀ i, x (i + 1) = 0 ∨ x (i + 4) = 0 := fun i => by simpa [kf] using h i
    by_cases ex : ∃ k : Fin 5, x k ≠ 0
    · obtain ⟨k, hk⟩ := ex
      have h2 : x (k + 2) = 0 := by
        simpa [add_assoc] using (h0 (k + 1)).resolve_right (by simpa [add_assoc] using hk)
      have h3 : x (k + 3) = 0 := by
        simpa [add_assoc] using (h0 (k + 4)).resolve_left (by simpa [add_assoc] using hk)
      rcases h0 k with h1 | h4
      · exact ⟨k + 4, by simpa [onNeronLine5, add_assoc] using ⟨h1, h2, h3⟩⟩
      · exact ⟨k, h2, h3, h4⟩
    · push Not at ex
      exact ⟨0, ex _, ex _, ex _⟩

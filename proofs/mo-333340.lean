import OMAStatements.S_mo_333340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333340.main := by
  let w2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![-1, 0]]
  let A0 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![0, 1]]
  let A1 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![-1, 1]]
  let h2 : Matrix (Fin 2) (Fin 2) ℤ := A0 * A1
  let h2v : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![-1, 1]]
  let A10 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![-1, 0]]
  let h2sq : Matrix (Fin 2) (Fin 2) ℤ := ![![-1, 1], ![-1, 0]]
  let h2p4 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, -1]]
  let w3 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]]
  let B0 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  let B1 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-1, 1, 1], ![0, 0, 1]]
  let B2 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, -1, 1]]
  let h3 : Matrix (Fin 3) (Fin 3) ℤ := B0 * B1 * B2
  let B01 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 1], ![-1, 1, 1], ![0, 0, 1]]
  let B10 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 1, 0], ![-1, 0, 1], ![0, 0, 1]]
  let B12 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-1, 0, 1], ![0, -1, 1]]
  let B21 : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![-1, 1, 1], ![1, -1, 0]]
  let h3v : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![-1, 0, 1], ![0, -1, 1]]
  let h3sq : Matrix (Fin 3) (Fin 3) ℤ := ![![0, -1, 1], ![0, -1, 0], ![1, -1, 0]]
  let h3L : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, -1], ![0, 1, 0], ![-1, 0, 1]]
  change
    (∀ u v : Fin 2 → ℤ,
      Matrix.mulVec A0 u = u - (dotProduct u (w2.mulVec ![1, 0])) • ![1, 0] ∧
      Matrix.mulVec A1 u = u - (dotProduct u (w2.mulVec ![0, 1])) • ![0, 1] ∧
      dotProduct (Matrix.mulVec h2 u) (w2.mulVec (Matrix.mulVec h2 v)) =
        dotProduct u (w2.mulVec v)) ∧
    w2 0 1 = 1 ∧
    A0 * A1 * A0 = A1 * A0 * A1 ∧
    h2 ^ 6 = 1 ∧
    (∀ k : ℕ, 0 < k → k < 6 → h2 ^ k ≠ 1) ∧
    h2 ^ 3 = -1 ∧
    (∀ u : Fin 3 → ℤ,
      Matrix.mulVec B0 u = u - (dotProduct u (w3.mulVec ![1, 0, 0])) • ![1, 0, 0] ∧
      Matrix.mulVec B1 u = u - (dotProduct u (w3.mulVec ![0, 1, 0])) • ![0, 1, 0] ∧
      Matrix.mulVec B2 u = u - (dotProduct u (w3.mulVec ![0, 0, 1])) • ![0, 0, 1]) ∧
    w3 0 1 = 1 ∧ w3 1 2 = 1 ∧ w3 0 2 = 0 ∧
    (∀ i j : Fin 2, B0 i.castSucc j.castSucc = A0 i j ∧ B1 i.castSucc j.castSucc = A1 i j) ∧
    B0.mulVec ![0, 0, 1] = ![0, 0, 1] ∧
    B1.mulVec ![0, 0, 1] = ![0, 1, 1] ∧
    B0 * B1 * B0 = B1 * B0 * B1 ∧
    B1 * B2 * B1 = B2 * B1 * B2 ∧
    B0 * B2 = B2 * B0 ∧
    h3.transpose * w3 * h3 = w3 ∧
    h3.det = 1 ∧
    h3 ^ 4 = 1 ∧
    (∀ k : ℕ, 0 < k → k < 4 → h3 ^ k ≠ 1) ∧
    h3.mulVec ![1, 0, 1] = ![1, 0, 1] ∧
    w3.mulVec ![1, 0, 1] = 0 ∧
    (∀ {M : Type} [Monoid M] (s1 s2 s3 : M),
      s1 * s2 * s1 = s2 * s1 * s2 →
      s2 * s3 * s2 = s3 * s2 * s3 →
      s1 * s3 = s3 * s1 →
      let d3 := s1 * s2 * s1
      let d4 := s1 * s2 * s3 * s1 * s2 * s1
      (s1 * s2) ^ 3 = d3 * d3 ∧
      Commute ((s1 * s2) ^ 3) s1 ∧
      Commute ((s1 * s2) ^ 3) s2 ∧
      (s1 * s2 * s3) ^ 4 = d4 * d4 ∧
      Commute ((s1 * s2 * s3) ^ 4) s1 ∧
      Commute ((s1 * s2 * s3) ^ 4) s2 ∧
      Commute ((s1 * s2 * s3) ^ 4) s3)
  have hmul2 : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2),
      (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := fun X Y i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hmul3 : ∀ (X Y : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3),
      (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j := fun X Y i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  have htr3 : ∀ (X : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3),
      X.transpose i j = X j i := fun _ _ _ => rfl
  have hh2 : h2 = h2v := Matrix.ext fun i j => by
    rw [show h2 = A0 * A1 from rfl, hmul2]; fin_cases i <;> fin_cases j <;> simp [A0, A1, h2v]
  have hB01 : B0 * B1 = B01 := Matrix.ext fun i j => by
    rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [B0, B1, B01]
  have hh3 : h3 = h3v := Matrix.ext fun i j => by
    rw [show h3 = (B0 * B1) * B2 from rfl, hB01, hmul3]; fin_cases i <;> fin_cases j <;> simp [B01, B2, h3v]
  have h2_braid : A0 * A1 * A0 = A1 * A0 * A1 := by
    have h10 : A1 * A0 = A10 := Matrix.ext fun i j => by
      rw [hmul2]; fin_cases i <;> fin_cases j <;> simp [A0, A1, A10]
    exact Matrix.ext fun i j => by
      rw [show A0 * A1 = h2v from hh2, h10, hmul2, hmul2]
      fin_cases i <;> fin_cases j <;> simp [A0, A1, h2v, A10]
  have hh2_sq : h2v * h2v = h2sq := Matrix.ext fun i j => by
    rw [hmul2]; fin_cases i <;> fin_cases j <;> simp [h2v, h2sq]
  have hh2_p3 : h2sq * h2v = -1 := Matrix.ext fun i j => by
    rw [hmul2]; fin_cases i <;> fin_cases j <;> simp [h2sq, h2v]
  have hh2_p4 : h2sq * h2sq = h2p4 := Matrix.ext fun i j => by
    rw [hmul2]; fin_cases i <;> fin_cases j <;> simp [h2sq, h2p4]
  have h2_cube : h2 ^ 3 = -1 := by
    rw [hh2, pow_succ, pow_two, hh2_sq, hh2_p3]
  have h2_sixth : h2 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h2_cube]; norm_num
  have h2_order : ∀ k : ℕ, 0 < k → k < 6 → h2 ^ k ≠ 1 := by
    intro k hk0 hk6 h
    rw [hh2] at h
    interval_cases k
    · rw [pow_one] at h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      simp [h2v] at this
    · rw [pow_two, hh2_sq] at h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      simp [h2sq] at this
    · rw [pow_succ, pow_two, hh2_sq, hh2_p3] at h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      simp at this
    · rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two, hh2_sq, hh2_p4] at h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      simp [h2p4] at this
    · rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, show (4 : ℕ) = 2 + 2 by norm_num,
          pow_add, pow_two, hh2_sq, hh2_p4, pow_one] at h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
      rw [hmul2] at this
      simp [h2p4, h2v] at this
  have h3_braid01 : B0 * B1 * B0 = B1 * B0 * B1 := by
    have h10 : B1 * B0 = B10 := Matrix.ext fun i j => by
      rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [B0, B1, B10]
    exact Matrix.ext fun i j => by
      rw [hB01, h10, hmul3, hmul3]
      fin_cases i <;> fin_cases j <;> simp [B0, B1, B01, B10]
  have h3_braid12 : B1 * B2 * B1 = B2 * B1 * B2 := by
    have h12 : B1 * B2 = B12 := Matrix.ext fun i j => by
      rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [B1, B2, B12]
    have h21 : B2 * B1 = B21 := Matrix.ext fun i j => by
      rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [B1, B2, B21]
    exact Matrix.ext fun i j => by
      rw [h12, h21, hmul3, hmul3]
      fin_cases i <;> fin_cases j <;> simp [B1, B2, B12, B21]
  have h3_comm02 : B0 * B2 = B2 * B0 := Matrix.ext fun i j => by
    rw [hmul3, hmul3]; fin_cases i <;> fin_cases j <;> simp [B0, B2]
  have hsym3 : h3.transpose * w3 * h3 = w3 := by
    rw [hh3]
    have hL : h3v.transpose * w3 = h3L := Matrix.ext fun i j => by
      rw [hmul3, htr3, htr3, htr3]; fin_cases i <;> fin_cases j <;> simp [h3v, w3, h3L]
    exact Matrix.ext fun i j => by
      rw [hL, hmul3]; fin_cases i <;> fin_cases j <;> simp [h3L, h3v, w3]
  have hdet3 : h3.det = 1 := by
    rw [hh3, Matrix.det_fin_three]; simp [h3v]
  have hh3_sq : h3v * h3v = h3sq := Matrix.ext fun i j => by
    rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [h3v, h3sq]
  have h3_pow4 : h3 ^ 4 = 1 := by
    rw [hh3, show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two, hh3_sq]
    exact Matrix.ext fun i j => by
      rw [hmul3]; fin_cases i <;> fin_cases j <;> simp [h3sq]
  have h3_order : ∀ k : ℕ, 0 < k → k < 4 → h3 ^ k ≠ 1 := by
    intro k hk0 hk4 h
    rw [hh3] at h
    interval_cases k
    · rw [pow_one] at h
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
      simp [h3v] at this
    · rw [pow_two, hh3_sq] at h
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
      simp [h3sq] at this
    · have hp3 : h3v ^ 3 = h3sq * h3v := by rw [pow_succ, pow_two, hh3_sq]
      rw [hp3] at h
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 1) h
      rw [hmul3] at this
      simp [h3sq, h3v] at this
  have hB0_e2 : B0.mulVec ![0, 0, 1] = ![0, 0, 1] := by
    funext i; fin_cases i <;> simp [B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hB1_e2 : B1.mulVec ![0, 0, 1] = ![0, 1, 1] := by
    funext i; fin_cases i <;> simp [B1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hh3_fix : h3.mulVec ![1, 0, 1] = ![1, 0, 1] := by
    rw [hh3]; funext i; fin_cases i <;> simp [h3v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw3_rad : w3.mulVec ![1, 0, 1] = 0 := by
    funext i; fin_cases i <;> simp [w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hext : ∀ i j : Fin 2, B0 i.castSucc j.castSucc = A0 i j ∧ B1 i.castSucc j.castSucc = A1 i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A0, A1, B0, B1]
  refine ⟨?_, rfl, h2_braid, h2_sixth, h2_order, h2_cube,
          ?_, rfl, rfl, rfl,
          hext, hB0_e2, hB1_e2,
          h3_braid01, h3_braid12, h3_comm02,
          hsym3, hdet3, h3_pow4, h3_order,
          hh3_fix, hw3_rad, ?_⟩
  · intro u v
    refine ⟨?_, ?_, ?_⟩
    · funext i; fin_cases i <;>
        simp [A0, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · funext i; fin_cases i <;>
        simp [A1, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · rw [hh2]
      simp [h2v, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · intro u
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [B0, B1, B2, w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · intro M _ s1 s2 s3 h12 h23 h13
    have hd3_1 : s1 * s2 * s1 * s1 = s2 * (s1 * s2 * s1) := by
      calc s1 * s2 * s1 * s1 = (s2 * s1 * s2) * s1 := by rw [h12]
        _ = s2 * (s1 * s2 * s1) := by simp only [mul_assoc]
    have hd3_2 : s1 * s2 * s1 * s2 = s1 * (s1 * s2 * s1) := by
      calc s1 * s2 * s1 * s2 = s1 * (s2 * s1 * s2) := by simp only [mul_assoc]
        _ = s1 * (s1 * s2 * s1) := by rw [← h12]
    have hpow3 : (s1 * s2) ^ 3 = (s1 * s2 * s1) * (s1 * s2 * s1) := by
      calc (s1 * s2) ^ 3
          = (s1 * s2 * s1) * (s2 * s1 * s2) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = (s1 * s2 * s1) * (s1 * s2 * s1) := by rw [← h12]
    have hcomm_d3_1 : Commute ((s1 * s2) ^ 3) s1 := by
      rw [hpow3, Commute, SemiconjBy]
      calc (s1 * s2 * s1) * (s1 * s2 * s1) * s1
          = (s1 * s2 * s1) * ((s1 * s2 * s1) * s1) := by simp only [mul_assoc]
        _ = (s1 * s2 * s1) * (s2 * (s1 * s2 * s1)) := by rw [hd3_1]
        _ = ((s1 * s2 * s1) * s2) * (s1 * s2 * s1) := by simp only [mul_assoc]
        _ = (s1 * (s1 * s2 * s1)) * (s1 * s2 * s1) := by rw [hd3_2]
        _ = s1 * ((s1 * s2 * s1) * (s1 * s2 * s1)) := by simp only [mul_assoc]
    have hcomm_d3_2 : Commute ((s1 * s2) ^ 3) s2 := by
      rw [hpow3, Commute, SemiconjBy]
      calc (s1 * s2 * s1) * (s1 * s2 * s1) * s2
          = (s1 * s2 * s1) * ((s1 * s2 * s1) * s2) := by simp only [mul_assoc]
        _ = (s1 * s2 * s1) * (s1 * (s1 * s2 * s1)) := by rw [hd3_2]
        _ = ((s1 * s2 * s1) * s1) * (s1 * s2 * s1) := by simp only [mul_assoc]
        _ = (s2 * (s1 * s2 * s1)) * (s1 * s2 * s1) := by rw [hd3_1]
        _ = s2 * ((s1 * s2 * s1) * (s1 * s2 * s1)) := by simp only [mul_assoc]
    have hd4_1 : (s1 * s2 * s3 * s1 * s2 * s1) * s1 = s3 * (s1 * s2 * s3 * s1 * s2 * s1) := by
      calc s1 * s2 * s3 * s1 * s2 * s1 * s1
          = s1 * s2 * s3 * (s1 * s2 * s1) * s1 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * (s2 * s1 * s2) * s1 := by rw [h12]
        _ = s1 * (s2 * s3 * s2) * s1 * s2 * s1 := by simp only [mul_assoc]
        _ = s1 * (s3 * s2 * s3) * s1 * s2 * s1 := by rw [h23]
        _ = (s1 * s3) * s2 * s3 * s1 * s2 * s1 := by simp only [mul_assoc]
        _ = (s3 * s1) * s2 * s3 * s1 * s2 * s1 := by rw [h13]
        _ = s3 * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
    have hd4_2 : (s1 * s2 * s3 * s1 * s2 * s1) * s2 = s2 * (s1 * s2 * s3 * s1 * s2 * s1) := by
      calc s1 * s2 * s3 * s1 * s2 * s1 * s2
          = s1 * s2 * (s3 * s1) * s2 * s1 * s2 := by simp only [mul_assoc]
        _ = s1 * s2 * (s1 * s3) * s2 * s1 * s2 := by rw [← h13]
        _ = (s1 * s2 * s1) * s3 * s2 * s1 * s2 := by simp only [mul_assoc]
        _ = (s2 * s1 * s2) * s3 * s2 * s1 * s2 := by rw [h12]
        _ = s2 * s1 * s2 * s3 * (s2 * s1 * s2) := by simp only [mul_assoc]
        _ = s2 * s1 * s2 * s3 * (s1 * s2 * s1) := by rw [← h12]
        _ = s2 * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
    have hd4_3 : (s1 * s2 * s3 * s1 * s2 * s1) * s3 = s1 * (s1 * s2 * s3 * s1 * s2 * s1) := by
      calc s1 * s2 * s3 * s1 * s2 * s1 * s3
          = s1 * s2 * (s3 * s1) * s2 * s1 * s3 := by simp only [mul_assoc]
        _ = s1 * s2 * (s1 * s3) * s2 * s1 * s3 := by rw [← h13]
        _ = s1 * s2 * s1 * s3 * s2 * (s1 * s3) := by simp only [mul_assoc]
        _ = s1 * s2 * s1 * s3 * s2 * (s3 * s1) := by rw [h13]
        _ = s1 * s2 * s1 * (s3 * s2 * s3) * s1 := by simp only [mul_assoc]
        _ = s1 * s2 * s1 * (s2 * s3 * s2) * s1 := by rw [← h23]
        _ = s1 * (s2 * s1 * s2) * s3 * s2 * s1 := by simp only [mul_assoc]
        _ = s1 * (s1 * s2 * s1) * s3 * s2 * s1 := by rw [← h12]
        _ = s1 * s1 * s2 * (s1 * s3) * s2 * s1 := by simp only [mul_assoc]
        _ = s1 * s1 * s2 * (s3 * s1) * s2 * s1 := by rw [h13]
        _ = s1 * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
    have hpow4' : (s1 * s2 * s3) ^ 4 =
        (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) := by
      calc (s1 * s2 * s3) ^ 4
          = s1 * s2 * s3 * s1 * s2 * (s3 * s1) * s2 * s3 * s1 * s2 * s3 := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * (s1 * s3) * s2 * s3 * s1 * s2 * s3 := by rw [← h13]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * s2 * (s3 * s1) * s2 * s3 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * s2 * (s1 * s3) * s2 * s3 := by rw [← h13]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * s2 * s1 * (s3 * s2 * s3) := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * s2 * s1 * (s2 * s3 * s2) := by rw [← h23]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * (s2 * s1 * s2) * s3 * s2 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s3 * (s1 * s2 * s1) * s3 * s2 := by rw [← h12]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * (s3 * s1) * s2 * s1 * s3 * s2 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * (s1 * s3) * s2 * s1 * s3 * s2 := by rw [← h13]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * s3 * s2 * (s1 * s3) * s2 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * s3 * s2 * (s3 * s1) * s2 := by rw [h13]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * (s3 * s2 * s3) * s1 * s2 := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * (s2 * s3 * s2) * s1 * s2 := by rw [← h23]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * s2 * s3 * (s2 * s1 * s2) := by simp only [mul_assoc]
        _ = s1 * s2 * s3 * s1 * s2 * s1 * s1 * s2 * s3 * (s1 * s2 * s1) := by rw [← h12]
        _ = (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
    have hcomm_d4_1 : Commute ((s1 * s2 * s3) ^ 4) s1 := by
      rw [hpow4', Commute, SemiconjBy]
      calc (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) * s1
          = (s1 * s2 * s3 * s1 * s2 * s1) * ((s1 * s2 * s3 * s1 * s2 * s1) * s1) := by simp only [mul_assoc]
        _ = (s1 * s2 * s3 * s1 * s2 * s1) * (s3 * (s1 * s2 * s3 * s1 * s2 * s1)) := by rw [hd4_1]
        _ = ((s1 * s2 * s3 * s1 * s2 * s1) * s3) * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
        _ = (s1 * (s1 * s2 * s3 * s1 * s2 * s1)) * (s1 * s2 * s3 * s1 * s2 * s1) := by rw [hd4_3]
        _ = s1 * ((s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1)) := by simp only [mul_assoc]
    have hcomm_d4_2 : Commute ((s1 * s2 * s3) ^ 4) s2 := by
      rw [hpow4', Commute, SemiconjBy]
      calc (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) * s2
          = (s1 * s2 * s3 * s1 * s2 * s1) * ((s1 * s2 * s3 * s1 * s2 * s1) * s2) := by simp only [mul_assoc]
        _ = (s1 * s2 * s3 * s1 * s2 * s1) * (s2 * (s1 * s2 * s3 * s1 * s2 * s1)) := by rw [hd4_2]
        _ = ((s1 * s2 * s3 * s1 * s2 * s1) * s2) * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
        _ = (s2 * (s1 * s2 * s3 * s1 * s2 * s1)) * (s1 * s2 * s3 * s1 * s2 * s1) := by rw [hd4_2]
        _ = s2 * ((s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1)) := by simp only [mul_assoc]
    have hcomm_d4_3 : Commute ((s1 * s2 * s3) ^ 4) s3 := by
      rw [hpow4', Commute, SemiconjBy]
      calc (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1) * s3
          = (s1 * s2 * s3 * s1 * s2 * s1) * ((s1 * s2 * s3 * s1 * s2 * s1) * s3) := by simp only [mul_assoc]
        _ = (s1 * s2 * s3 * s1 * s2 * s1) * (s1 * (s1 * s2 * s3 * s1 * s2 * s1)) := by rw [hd4_3]
        _ = ((s1 * s2 * s3 * s1 * s2 * s1) * s1) * (s1 * s2 * s3 * s1 * s2 * s1) := by simp only [mul_assoc]
        _ = (s3 * (s1 * s2 * s3 * s1 * s2 * s1)) * (s1 * s2 * s3 * s1 * s2 * s1) := by rw [hd4_1]
        _ = s3 * ((s1 * s2 * s3 * s1 * s2 * s1) * (s1 * s2 * s3 * s1 * s2 * s1)) := by simp only [mul_assoc]
    exact ⟨hpow3, hcomm_d3_1, hcomm_d3_2, hpow4', hcomm_d4_1, hcomm_d4_2, hcomm_d4_3⟩

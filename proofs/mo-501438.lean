import OMAStatements.S_mo_501438

open OMA.S_mo_501438

theorem OMA.solution : type_of% @OMA.S_mo_501438.main := by
  intro U O _ Flat deg hdeg_flat r F L
  have hd : detLine (twist F L) = detLine F * L ^ r := by
    funext i j
    apply Units.ext
    simp [detLine, twist, mul_comm]
  refine ⟨hd, ?_, ?_⟩
  · intro hF
    have hf : IsFlatLine Flat (detLine F) := by
      intro i j
      let A : Matrix (Fin r) (Fin r) (Flat i j) :=
        Matrix.of fun a b => ⟨F.g i j a b, hF i j a b⟩
      change (F.g i j).det ∈ Flat i j
      have h := A.det.property
      change (Flat i j).subtype A.det ∈ Flat i j at h
      rw [RingHom.map_det] at h
      exact h
    refine ⟨hf, ?_⟩
    rw [hd, ofMul_mul, ofMul_pow, map_add, hdeg_flat _ hf,
      zero_add, map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right _ _
  · intro M hM
    constructor
    · intro hF i j a b
      exact (Flat i j).mul_mem (hM i j) (hF i j a b)
    · cases F
      unfold twist
      congr 1
      funext i j
      simp [smul_smul]

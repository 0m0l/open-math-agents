import OMAStatements.S_mo_334719
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_334719 in
theorem OMA.S_mo_334719_sub {n : ℕ} (A : Mat n ℝ) (V : Mat n ℤ) :
    lattice (A * (Int.castRingHom ℝ).mapMatrix V) ⊆ lattice A := by
  rintro _ ⟨z, rfl⟩
  refine ⟨V.mulVec z, ?_⟩
  simp only
  rw [← Matrix.mulVec_mulVec]
  congr 1
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℝ) V z i
  exact this

open OMA.S_mo_334719 in
theorem OMA.S_mo_334719_cols {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ V : Mat n ℤ, B = A * (Int.castRingHom ℝ).mapMatrix V := by
  have hc : ∀ j, ∃ z : Fin n → ℤ, A.mulVec (fun i => (z i : ℝ)) = fun i => B i j := by
    intro j
    have hm : (fun i => B i j) ∈ lattice B := by
      refine ⟨Pi.single j 1, ?_⟩
      funext i
      simp only
      have : (fun k => ((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℝ)) = Pi.single j 1 := by
        funext k; by_cases hk : k = j
        · subst hk; simp
        · simp [hk]
      rw [this, Matrix.mulVec_single_one]
      rfl
    exact h hm
  choose z hz using hc
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have := congrFun (hz j) i
  rw [← this]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

open OMA.S_mo_334719 in
theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  constructor
  · intro h
    obtain ⟨V, hV⟩ := OMA.S_mo_334719_cols A.val B.val (h ▸ subset_rfl)
    obtain ⟨W, hW⟩ := OMA.S_mo_334719_cols B.val A.val (h ▸ subset_rfl)
    have hVW : (Int.castRingHom ℝ).mapMatrix (V * W) = 1 := by
      have e : A.val * (Int.castRingHom ℝ).mapMatrix (V * W) = A.val * 1 := by
        rw [map_mul, ← mul_assoc, ← hV, ← hW, mul_one]
      have := congrArg (fun M => (A⁻¹).val * M) e
      simpa [← mul_assoc] using this
    have hinj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : Mat n ℤ → Mat n ℝ) := by
      intro P Q hPQ
      ext i j
      have := congrFun (congrFun hPQ i) j
      simpa using this
    have h1 : V * W = 1 := hinj (by rw [hVW, map_one])
    have h2 : W * V = 1 := mul_eq_one_comm.1 h1
    exact ⟨⟨V, W, h1, h2⟩, hV⟩
  · rintro ⟨U, hU⟩
    apply Set.Subset.antisymm
    · have : A.val = B.val * (Int.castRingHom ℝ).mapMatrix (U⁻¹).val := by
        rw [hU, mul_assoc, ← map_mul, U.mul_inv, map_one, mul_one]
      conv_lhs => rw [this]
      exact OMA.S_mo_334719_sub _ _
    · rw [hU]; exact OMA.S_mo_334719_sub _ _

import OMAStatements.S_mo_495692

/-! Geometric mean of two complex positive semidefinite matrices.

For positive definite `A`, write `S = A^{1/2}` and `G = S (S⁻¹ B S⁻¹)^{1/2} S`. Then
`G A⁻¹ G = B`, `G` is the only positive definite solution of this Riccati equation, and by the
Schur complement and operator monotonicity of the square root, `G` is the greatest Hermitian `X`
with `[[A, X], [X, B]] ≥ 0` (Ando).

For positive semidefinite `A, B` put `G ε = (A + εI) # (B + εI)`. Ando's sets grow with `ε`, so
`G ε` is monotone, and `0 ≤ G ε ≤ G 1` for `ε ≤ 1`. This interval is compact. Every cluster point
of `G ε` as `ε → 0⁺` lies in Ando's set of `(A, B)` and dominates it, so it is its greatest
element; hence the cluster point is unique and `G ε` converges to it.
-/

open Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace GM495692

variable {m : ℕ}

noncomputable def gm (A B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

lemma sqrt_facts {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    0 ≤ CFC.sqrt A ∧ CFC.sqrt A * CFC.sqrt A = A ∧ IsUnit (CFC.sqrt A) := by
  have h0 : 0 ≤ A := hA.posSemidef.nonneg
  refine ⟨CFC.sqrt_nonneg A, CFC.sqrt_mul_sqrt_self A h0, ?_⟩
  exact (CFC.isUnit_sqrt_iff A h0).mpr hA.isUnit

lemma sa_inv {S : Matrix (Fin m) (Fin m) ℂ} (hS : 0 ≤ S) : IsSelfAdjoint S⁻¹ := by
  have h1 : star S = S := (IsSelfAdjoint.of_nonneg hS).star_eq
  show star S⁻¹ = S⁻¹
  rw [star_eq_conjTranspose, conjTranspose_nonsing_inv, ← star_eq_conjTranspose, h1]

lemma gm_riccati {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (hB : 0 ≤ B) :
    gm A B * A⁻¹ * gm A B = B := by
  unfold gm
  obtain ⟨hS0, hSS, hSu⟩ := sqrt_facts hA
  set S := CFC.sqrt A
  let _ := hSu.invertible
  have hC : 0 ≤ S⁻¹ * B * S⁻¹ := (sa_inv hS0).conjugate_nonneg hB
  have hR := CFC.sqrt_mul_sqrt_self _ hC
  set R := CFC.sqrt (S⁻¹ * B * S⁻¹)
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  rw [hAinv]
  calc S * R * S * (S⁻¹ * S⁻¹) * (S * R * S) = S * (R * R) * S := by
        simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
          Matrix.inv_mul_cancel_left_of_invertible]
    _ = B := by
        rw [hR]
        simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
          Matrix.inv_mul_of_invertible, mul_one]

lemma gm_nonneg {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    0 ≤ gm A B := by
  obtain ⟨hS0, -, -⟩ := sqrt_facts hA
  exact (IsSelfAdjoint.of_nonneg hS0).conjugate_nonneg (CFC.sqrt_nonneg _)

lemma gm_posDef {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (gm A B).PosDef := by
  have h0 := gm_nonneg (B := B) hA
  rw [h0.posSemidef.posDef_iff_isUnit]
  obtain ⟨hS0, -, hSu⟩ := sqrt_facts hA
  have hSiu : IsUnit (CFC.sqrt A)⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hSu
  have hCu : IsUnit ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := (hSiu.mul hB.isUnit).mul hSiu
  have hC : 0 ≤ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ :=
    (sa_inv hS0).conjugate_nonneg hB.posSemidef.nonneg
  have hRu := (CFC.isUnit_sqrt_iff _ hC).mpr hCu
  exact (hSu.mul hRu).mul hSu

lemma gm_max {A B X : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef)
    (hX : X.IsHermitian) (h : (fromBlocks A X X B).PosSemidef) : X ≤ gm A B := by
  unfold gm
  obtain ⟨hS0, hSS, hSu⟩ := sqrt_facts hA
  set S := CFC.sqrt A
  let _ := hSu.invertible
  let _ : Invertible A := hA.isUnit.invertible
  have hsch := (Matrix.PosDef.fromBlocks₁₁ X B hA).mp (by rwa [hX.eq])
  rw [hX.eq] at hsch
  have hle : X * A⁻¹ * X ≤ B := by rw [le_iff]; exact hsch
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have hSsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS0
  have hc := (sa_inv hS0).conjugate_le_conjugate hle
  set Y := S⁻¹ * X * S⁻¹ with hYdef
  have hYsa : IsSelfAdjoint Y := by
    have hXsa : IsSelfAdjoint X := hX
    simpa only [(sa_inv hS0).star_eq] using hXsa.conjugate (S⁻¹)
  have hYY : S⁻¹ * (X * A⁻¹ * X) * S⁻¹ = star Y * Y := by
    rw [hYsa.star_eq, hYdef, hAinv]; simp only [mul_assoc]
  rw [hYY] at hc
  have h1 : CFC.abs Y ≤ CFC.sqrt (S⁻¹ * B * S⁻¹) := CFC.sqrt_le_sqrt _ _ hc
  have h2 : Y ≤ CFC.abs Y := by
    rw [← sub_nonneg, CFC.abs_sub_self Y hYsa]
    exact smul_nonneg (by norm_num) (CFC.negPart_nonneg Y)
  have h3 := hSsa.conjugate_le_conjugate (h2.trans h1)
  have hSY : S * Y * S = X := by
    rw [hYdef]; simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
      Matrix.inv_mul_of_invertible, mul_one]
  rw [hSY] at h3
  exact h3

lemma gm_unique {A B X : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef)
    (hX : X.PosDef) (h : X * A⁻¹ * X = B) : X = gm A B := by
  unfold gm
  obtain ⟨hS0, hSS, hSu⟩ := sqrt_facts hA
  set S := CFC.sqrt A
  let _ := hSu.invertible
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have hY0 : 0 ≤ S⁻¹ * X * S⁻¹ := (sa_inv hS0).conjugate_nonneg hX.posSemidef.nonneg
  have hYY : S⁻¹ * B * S⁻¹ = (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) := by
    rw [← h, hAinv]; simp only [mul_assoc]
  rw [hYY, CFC.sqrt_mul_self _ hY0]
  simp only [mul_assoc, Matrix.mul_inv_cancel_left_of_invertible,
      Matrix.inv_mul_of_invertible, mul_one]

lemma gm_mem {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (hB : 0 ≤ B) :
    (fromBlocks A (gm A B) (gm A B) B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  have hH : (gm A B)ᴴ = gm A B := (nonneg_iff_posSemidef.mp (gm_nonneg (B := B) hA)).isHermitian.eq
  have := (Matrix.PosDef.fromBlocks₁₁ (gm A B) B hA).mpr (by
    rw [hH, gm_riccati hA hB, sub_self]; exact PosSemidef.zero)
  rwa [hH] at this

lemma blk_eq (A B X : Matrix (Fin m) (Fin m) ℂ) (a : ℂ) :
    fromBlocks (A + a • 1) X X (B + a • 1) =
      fromBlocks A X X B + a • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) := by
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]; simp

lemma smul_one_psd {k : Type*} [Fintype k] [DecidableEq k] {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : Matrix k k ℂ)).PosSemidef :=
  PosSemidef.one.smul (Complex.zero_le_real.mpr hr)

lemma shift_psd {k : Type*} [Fintype k] [DecidableEq k] {Z : Matrix k k ℂ} {d e : ℝ}
    (hde : d ≤ e) (h : (Z + (d : ℂ) • 1).PosSemidef) : (Z + (e : ℂ) • 1).PosSemidef := by
  have hsplit : Z + (e : ℂ) • (1 : Matrix k k ℂ) =
      (Z + (d : ℂ) • 1) + (((e - d : ℝ)) : ℂ) • 1 := by
    rw [add_assoc, ← add_smul]; push_cast; ring_nf
  rw [hsplit]
  exact h.add (smul_one_psd (sub_nonneg.mpr hde))

lemma cluster_mem {g : ℝ → Matrix (Fin m) (Fin m) ℂ} {N : Matrix (Fin m) (Fin m) ℂ}
    {s : Set (Matrix (Fin m) (Fin m) ℂ)} (hs : IsClosed s) (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ s)
    (hN : MapClusterPt N (𝓝[>] (0 : ℝ)) g) : N ∈ s := by
  rw [← hs.closure_eq, mem_closure_iff_clusterPt]
  exact ClusterPt.mono (f := map g (𝓝[>] (0 : ℝ))) hN (tendsto_principal.mpr hev)

theorem main_thm (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    ∃ G : Matrix (Fin m) (Fin m) ℂ,
      G ∈ OMA.S_mo_495692.AndoSet A B ∧
      (∀ X ∈ OMA.S_mo_495692.AndoSet A B, OMA.S_mo_495692.LoewnerLE X G) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X,
        OMA.S_mo_495692.IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) X) ∧
      ∀ g : ℝ → Matrix (Fin m) (Fin m) ℂ,
        (∀ ε : ℝ, 0 < ε →
          OMA.S_mo_495692.IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) (g ε)) →
        Tendsto g (𝓝[>] 0) (𝓝 G) := by
  have hpd : ∀ (C : Matrix (Fin m) (Fin m) ℂ), C.PosSemidef → ∀ ε : ℝ, 0 < ε →
      (C + (ε : ℂ) • 1).PosDef := fun C hC ε hε =>
    Matrix.PosDef.posSemidef_add hC (PosDef.one.smul (Complex.zero_lt_real.mpr hε))
  set g0 : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun ε => gm (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) with hg0
  -- the regularized means lie in the shifted Ando sets
  have F1 : ∀ ε : ℝ, 0 < ε → (fromBlocks A (g0 ε) (g0 ε) B + (ε : ℂ) • 1).PosSemidef := by
    intro ε hε
    rw [← blk_eq]
    exact gm_mem (hpd A hA ε hε) (hpd B hB ε hε).posSemidef.nonneg
  have Fherm : ∀ ε : ℝ, 0 < ε → (g0 ε).IsHermitian := fun ε hε =>
    (nonneg_iff_posSemidef.mp (gm_nonneg (hpd A hA ε hε))).isHermitian
  -- maximality in the shifted Ando sets
  have Fmax : ∀ ε : ℝ, 0 < ε → ∀ X : Matrix (Fin m) (Fin m) ℂ, X.IsHermitian →
      (fromBlocks A X X B + (ε : ℂ) • 1).PosSemidef → X ≤ g0 ε := by
    intro ε hε X hX h
    exact gm_max (hpd A hA ε hε) hX (by rw [blk_eq]; exact h)
  have Fmono : ∀ δ ε : ℝ, 0 < δ → δ ≤ ε → g0 δ ≤ g0 ε := fun δ ε hδ hδε =>
    Fmax ε (hδ.trans_le hδε) (g0 δ) (Fherm δ hδ) (shift_psd hδε (F1 δ hδ))
  -- compactness
  have : ProperSpace (Matrix (Fin m) (Fin m) ℂ) := FiniteDimensional.proper_rclike ℂ _
  set K : Set (Matrix (Fin m) (Fin m) ℂ) := Set.Icc 0 (g0 1) with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc ?_
    refine (Metric.isBounded_closedBall (x := 0) (r := ‖g0 1‖)).subset ?_
    intro M hM
    rw [mem_closedBall_zero_iff]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le hM.1 hM.2
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g0 ε ∈ K := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨gm_nonneg (hpd A hA ε hε.1), Fmono ε 1 hε.1 hε.2⟩
  -- cluster points lie in Ando's set and dominate it
  have hcl : ∀ N, MapClusterPt N (𝓝[>] (0 : ℝ)) g0 →
      N ∈ OMA.S_mo_495692.AndoSet A B ∧ ∀ X ∈ OMA.S_mo_495692.AndoSet A B, X ≤ N := by
    intro N hN
    have hNK : N ∈ K := cluster_mem isClosed_Icc hmem hN
    have hNh : N.IsHermitian := (nonneg_iff_posSemidef.mp hNK.1).isHermitian
    have hcont : ∀ d : ℝ, Continuous (fun Z : Matrix (Fin m) (Fin m) ℂ =>
        fromBlocks A Z Z B + (d : ℂ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) :=
      fun d => (Continuous.matrix_fromBlocks continuous_const continuous_id continuous_id
        continuous_const).add continuous_const
    have hshift : ∀ d : ℝ, 0 < d →
        (fromBlocks A N N B + (d : ℂ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) ∈
          Set.Ici 0 := by
      intro d hd
      refine cluster_mem (s := (fun Z : Matrix (Fin m) (Fin m) ℂ =>
        fromBlocks A Z Z B + (d : ℂ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) ⁻¹'
          Set.Ici 0) (isClosed_Ici.preimage (hcont d)) ?_ hN
      filter_upwards [Ioc_mem_nhdsGT hd] with ε hε
      exact (shift_psd hε.2 (F1 ε hε.1)).nonneg
    have hblk : (fromBlocks A N N B).PosSemidef := by
      have hT : Tendsto (fun d : ℝ => fromBlocks A N N B +
          (d : ℂ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) (𝓝[>] 0)
          (𝓝 (fromBlocks A N N B + ((0 : ℝ) : ℂ) • 1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        exact ((continuous_const.add
          (Complex.continuous_ofReal.smul continuous_const)).tendsto 0)
      have hmemT := isClosed_Ici.mem_of_tendsto hT
        (eventually_nhdsWithin_of_forall fun d hd => hshift d hd)
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at hmemT
      exact nonneg_iff_posSemidef.mp hmemT
    refine ⟨⟨hNh, hblk⟩, fun X hX => ?_⟩
    refine cluster_mem (s := Set.Ici X) isClosed_Ici ?_ hN
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Fmax ε hε X hX.1 (hX.2.add (smul_one_psd (le_of_lt hε)))
  obtain ⟨G, -, hG⟩ := hKc.exists_mapClusterPt (tendsto_principal.mpr hmem)
  have hT0 : Tendsto g0 (𝓝[>] 0) (𝓝 G) :=
    hKc.tendsto_nhds_of_unique_mapClusterPt hmem fun N _ hN =>
      le_antisymm ((hcl G hG).2 N (hcl N hN).1) ((hcl N hN).2 G (hcl G hG).1)
  refine ⟨G, (hcl G hG).1, fun X hX => (hcl G hG).2 X hX, fun ε hε =>
    ⟨g0 ε, gm_posDef (hpd A hA ε hε) (hpd B hB ε hε),
      gm_riccati (hpd A hA ε hε) (hpd B hB ε hε).posSemidef.nonneg⟩, fun g hg => ?_⟩
  have heq : g0 =ᶠ[𝓝[>] (0 : ℝ)] g := eventually_nhdsWithin_of_forall fun ε hε =>
    (gm_unique (hpd A hA ε hε) (hg ε hε).1 (hg ε hε).2).symm
  exact hT0.congr' heq

end GM495692

theorem OMA.solution : type_of% @OMA.S_mo_495692.main := GM495692.main_thm

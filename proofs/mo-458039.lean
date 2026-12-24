import OMAStatements.S_mo_458039

open Matrix Filter Topology

namespace OMA.P_mo_458039

/-- Simultaneous Dirichlet approximation, by the pigeonhole principle. -/
lemma dirichlet_simul {n : ℕ} (s : Fin n → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ ∃ a : Fin n → ℤ, ∀ i, |(q : ℝ) * s i - a i| < 1 / Q := by
  classical
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let box : ℕ → (Fin n → ℤ) := fun q i => ⌊(Q : ℝ) * Int.fract ((q : ℝ) * s i)⌋
  have hmaps : ∀ q ∈ Finset.range (Q ^ n + 1),
      box q ∈ Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) Q) := by
    intro q _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
    · apply Int.floor_lt.mpr
      have := Int.fract_lt_one ((q : ℝ) * s i)
      push_cast
      nlinarith
  have hcard : (Fintype.piFinset (fun _ : Fin n => Finset.Ico (0 : ℤ) Q)).card <
      (Finset.range (Q ^ n + 1)).card := by
    rw [Fintype.card_piFinset, Finset.card_range]
    simp
  obtain ⟨q1, _, q2, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ q1 q2 : ℕ, q1 < q2 → box q1 = box q2 →
      ∃ q : ℕ, 0 < q ∧ ∃ a : Fin n → ℤ, ∀ i, |(q : ℝ) * s i - a i| < 1 / Q := by
    intro q1 q2 hlt hb
    refine ⟨q2 - q1, Nat.sub_pos_of_lt hlt, fun i => ⌊(q2 : ℝ) * s i⌋ - ⌊(q1 : ℝ) * s i⌋,
      fun i => ?_⟩
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hb i)
    have e : ((q2 - q1 : ℕ) : ℝ) * s i - ((⌊(q2 : ℝ) * s i⌋ - ⌊(q1 : ℝ) * s i⌋ : ℤ) : ℝ) =
        Int.fract ((q2 : ℝ) * s i) - Int.fract ((q1 : ℝ) * s i) := by
      rw [Nat.cast_sub hlt.le]
      push_cast
      rw [Int.fract, Int.fract]
      ring
    rw [e, lt_div_iff₀ hQ']
    have e2 : |(Q : ℝ) * Int.fract ((q1 : ℝ) * s i) - Q * Int.fract ((q2 : ℝ) * s i)| =
        |Int.fract ((q2 : ℝ) * s i) - Int.fract ((q1 : ℝ) * s i)| * Q := by
      rw [show (Q : ℝ) * Int.fract ((q1 : ℝ) * s i) - Q * Int.fract ((q2 : ℝ) * s i) =
          -((Int.fract ((q2 : ℝ) * s i) - Int.fract ((q1 : ℝ) * s i)) * Q) by ring,
        abs_neg, abs_mul, abs_of_pos hQ']
    rw [← e2]
    exact h1
  rcases lt_or_gt_of_ne hne with h | h
  · exact key q1 q2 h heq
  · exact key q2 q1 h heq.symm

/-- If no nonzero integer vector lies in the closed cone `{⟨b, χ_j⟩ ≤ 0, j ∈ S}`, then no nonzero
real vector does. -/
lemma cone_real {n : ℕ} {ι : Type*} (S : Finset ι) (χ : ι → Fin n → ℤ)
    (h : ∀ b : Fin n → ℤ, b ≠ 0 → ∃ j ∈ S, 0 < ∑ i, b i * χ j i) :
    ∀ s : Fin n → ℝ, s ≠ 0 → ∃ j ∈ S, 0 < ∑ i, s i * (χ j i : ℝ) := by
  intro s hs
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ : ∃ i0, s i0 ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hs (funext h')
  have hsi0 : 0 < |s i0| := abs_pos.mpr hi0
  set C : ℝ := ∑ j ∈ S, ∑ i, |(χ j i : ℝ)| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨Q, hQ⟩ := exists_nat_gt (C + 1 / |s i0| + 1)
  have hQ1 : (1 : ℝ) < Q := by
    have : 0 ≤ 1 / |s i0| := by positivity
    linarith
  have hQpos : 0 < Q := by exact_mod_cast (zero_lt_one.trans hQ1)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQpos
  obtain ⟨q, hq, a, ha⟩ := dirichlet_simul s Q hQpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : a ≠ 0 := by
    intro ha0
    have h1 := ha i0
    rw [ha0, Pi.zero_apply, Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      at h1
    have h2 : |s i0| < 1 / Q := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hq1) h1
    have h3 : 1 / (Q : ℝ) < |s i0| := by
      rw [div_lt_iff₀ hQ']
      have : 1 / |s i0| < Q := by linarith
      rw [div_lt_iff₀ hsi0] at this
      linarith
    linarith
  obtain ⟨j, hjS, hj⟩ := h a ha0
  have hbound : ∑ i, |(χ j i : ℝ)| ≤ C :=
    Finset.single_le_sum (f := fun j => ∑ i, |(χ j i : ℝ)|)
      (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hjS
  have hreal : ((∑ i, a i * χ j i : ℤ) : ℝ) < 1 := by
    push_cast
    have hsplit : ∑ i, (a i : ℝ) * (χ j i : ℝ) =
        (q : ℝ) * ∑ i, s i * (χ j i : ℝ) + ∑ i, ((a i : ℝ) - q * s i) * (χ j i : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      ext i
      ring
    have hA : (q : ℝ) * ∑ i, s i * (χ j i : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hcon j hjS)
    have hB : ∑ i, ((a i : ℝ) - q * s i) * (χ j i : ℝ) ≤ ∑ i, (1 / Q) * |(χ j i : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      calc ((a i : ℝ) - q * s i) * (χ j i : ℝ) ≤ |((a i : ℝ) - q * s i) * (χ j i : ℝ)| :=
            le_abs_self _
        _ = |(q : ℝ) * s i - a i| * |(χ j i : ℝ)| := by rw [abs_mul, abs_sub_comm]
        _ ≤ (1 / Q) * |(χ j i : ℝ)| :=
            mul_le_mul_of_nonneg_right (ha i).le (abs_nonneg _)
    have hB2 : ∑ i, (1 / (Q : ℝ)) * |(χ j i : ℝ)| < 1 := by
      rw [← Finset.mul_sum, div_mul_eq_mul_div, one_mul, div_lt_one hQ']
      have : 0 ≤ 1 / |s i0| := by positivity
      linarith
    rw [hsplit]
    linarith
  have hint : ∑ i, a i * χ j i < 1 := by exact_mod_cast hreal
  omega

/-- A uniform version: a linear lower bound for the largest pairing. -/
lemma cone_uniform {n : ℕ} {ι : Type*} (S : Finset ι) (χ : ι → Fin n → ℤ)
    (h : ∀ s : Fin n → ℝ, s ≠ 0 → ∃ j ∈ S, 0 < ∑ i, s i * (χ j i : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Fin n → ℝ, ∀ L : ℝ, 0 ≤ L →
      (∀ j ∈ S, ∑ i, s i * (χ j i : ℝ) ≤ L) → c * ‖s‖ ≤ L := by
  by_cases hS : S.Nonempty
  · let F : (Fin n → ℝ) → ℝ := fun s => S.sup' hS (fun j => ∑ i, s i * (χ j i : ℝ))
    have hF : Continuous F := by
      apply Continuous.finset_sup'_apply hS
      intro j _
      fun_prop
    by_cases hsph : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty
    · obtain ⟨s0, hs0, hmin⟩ :=
        (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsph hF.continuousOn
      have hs0ne : s0 ≠ 0 := by
        intro h0
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hs0
        exact zero_ne_one hs0
      refine ⟨F s0, ?_, ?_⟩
      · obtain ⟨j, hj, hpos⟩ := h s0 hs0ne
        exact lt_of_lt_of_le hpos (Finset.le_sup' (fun j => ∑ i, s0 i * (χ j i : ℝ)) hj)
      · intro s L hL hsL
        by_cases hs : s = 0
        · rw [hs, norm_zero, mul_zero]
          exact hL
        have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs
        set u : Fin n → ℝ := ‖s‖⁻¹ • s with hu
        have hu1 : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hns.ne']
        have hle : F s0 ≤ F u := hmin hu1
        obtain ⟨j, hj, hFu⟩ := Finset.exists_mem_eq_sup' hS (fun j => ∑ i, u i * (χ j i : ℝ))
        have hFu' : F u = ‖s‖⁻¹ * ∑ i, s i * (χ j i : ℝ) := by
          change S.sup' hS (fun j => ∑ i, u i * (χ j i : ℝ)) = _
          rw [hFu, Finset.mul_sum]
          congr 1
          ext i
          rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc]
        have h1 : F s0 ≤ ‖s‖⁻¹ * L := by
          calc F s0 ≤ F u := hle
            _ = ‖s‖⁻¹ * ∑ i, s i * (χ j i : ℝ) := hFu'
            _ ≤ ‖s‖⁻¹ * L := mul_le_mul_of_nonneg_left (hsL j hj) (inv_nonneg.mpr hns.le)
        have h2 := mul_le_mul_of_nonneg_right h1 hns.le
        rw [mul_comm (‖s‖⁻¹) L, mul_assoc, inv_mul_cancel₀ hns.ne', mul_one] at h2
        exact h2
    · refine ⟨1, one_pos, fun s L hL _ => ?_⟩
      have hs : s = 0 := by
        by_contra hs
        apply hsph
        refine ⟨‖s‖⁻¹ • s, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_pos_iff.mpr hs).ne']
      rw [hs, norm_zero, mul_zero]
      exact hL
  · refine ⟨1, one_pos, fun s L hL _ => ?_⟩
    have hs : s = 0 := by
      by_contra hs
      obtain ⟨j, hj, _⟩ := h s hs
      exact hS ⟨j, hj⟩
    rw [hs, norm_zero, mul_zero]
    exact hL


/-- The real exponential diagonal matrix `diag(e^{s₁}, …, e^{sₙ})` as a complex matrix. -/
noncomputable def expDiag {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => ((Real.exp (s i) : ℝ) : ℂ))

lemma expDiag_mul_neg {n : ℕ} (s : Fin n → ℝ) : expDiag s * expDiag (-s) = 1 := by
  rw [expDiag, expDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [Pi.neg_apply, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one]

lemma expDiag_neg_mul {n : ℕ} (s : Fin n → ℝ) : expDiag (-s) * expDiag s = 1 := by
  have h := expDiag_mul_neg (-s)
  rwa [neg_neg] at h

lemma star_expDiag {n : ℕ} (s : Fin n → ℝ) : star (expDiag s) = expDiag s := by
  rw [star_eq_conjTranspose, expDiag, diagonal_conjTranspose]
  congr 1
  ext i
  rw [Pi.star_apply]
  exact Complex.conj_ofReal _

/-- Cartan (`KAK`) decomposition of `GL_n(ℂ)`. -/
lemma kak {n : ℕ} (g : GL (Fin n) ℂ) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ W ∈ unitaryGroup (Fin n) ℂ, ∃ s : Fin n → ℝ,
      (g : Matrix (Fin n) (Fin n) ℂ) = U * expDiag s * W := by
  classical
  set G : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hG
  have hA : (Gᴴ * G).IsHermitian := isHermitian_conjTranspose_mul_self G
  set E : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    with hEdef
  have hE : E ∈ unitaryGroup (Fin n) ℂ := hA.eigenvectorUnitary.2
  have hEE : star E * E = 1 := mem_unitaryGroup_iff'.mp hE
  have hEE' : E * star E = 1 := mem_unitaryGroup_iff.mp hE
  set lam := hA.eigenvalues with hlamdef
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i => eigenvalues_conjTranspose_mul_self_nonneg G i
  have hdetG : G.det ≠ 0 := by
    have := g.isUnit.map (detMonoidHom (n := Fin n) (R := ℂ))
    exact this.ne_zero
  have hdet : (Gᴴ * G).det ≠ 0 := by
    rw [det_mul, det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr hdetG) hdetG
  have hlam_ne : ∀ i, lam i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hlamdef, hi]; simp)
  have hlam_pos : ∀ i, 0 < lam i := fun i => lt_of_le_of_ne (hlam_nonneg i) (hlam_ne i).symm
  let s : Fin n → ℝ := fun i => Real.log (lam i) / 2
  have hexp : ∀ i, Real.exp (-s i) * lam i * Real.exp (-s i) = 1 := by
    intro i
    have h2 : Real.exp (s i) * Real.exp (s i) = lam i := by
      rw [← Real.exp_add, show s i + s i = Real.log (lam i) by simp only [s]; ring,
        Real.exp_log (hlam_pos i)]
    rw [← h2, Real.exp_neg]
    field_simp
  have hdiag : star E * (Gᴴ * G) * E = diagonal (RCLike.ofReal ∘ lam) := by
    rw [hspec]
    have : star E * (E * diagonal (RCLike.ofReal ∘ lam) * star E) * E =
        (star E * E) * diagonal (RCLike.ofReal ∘ lam) * (star E * E) := by
      simp only [Matrix.mul_assoc]
    rw [this, hEE, Matrix.one_mul, Matrix.mul_one]
  refine ⟨G * E * expDiag (-s), ?_, star E, Unitary.star_mem hE, s, ?_⟩
  · rw [mem_unitaryGroup_iff']
    have hstar : star (G * E * expDiag (-s)) = expDiag (-s) * star E * Gᴴ := by
      rw [star_mul, star_mul, star_expDiag, star_eq_conjTranspose G, Matrix.mul_assoc]
    rw [hstar]
    have : expDiag (-s) * star E * Gᴴ * (G * E * expDiag (-s)) =
        expDiag (-s) * (star E * (Gᴴ * G) * E) * expDiag (-s) := by
      simp only [Matrix.mul_assoc]
    rw [this, hdiag]
    unfold expDiag
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    simp only [Function.comp_apply, Pi.neg_apply]
    change ((Real.exp (-s i) : ℂ) * (lam i : ℂ) * (Real.exp (-s i) : ℂ)) = 1
    exact_mod_cast hexp i
  · have : G * E * expDiag (-s) * expDiag s * star E = G * (E * star E) := by
      rw [Matrix.mul_assoc G E (expDiag (-s)), Matrix.mul_assoc G, Matrix.mul_assoc G]
      congr 1
      rw [Matrix.mul_assoc E, expDiag_neg_mul, Matrix.mul_one]
    rw [this, hEE', Matrix.mul_one]

lemma isCompact_unitary (n : ℕ) :
    IsCompact (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hclosed : IsClosed (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have : (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        (fun A : Matrix (Fin n) (Fin n) ℂ => Aᴴ * A) ⁻¹' {1} := by
      ext A
      simp only [SetLike.mem_coe, mem_unitaryGroup_iff', star_eq_conjTranspose,
        Set.mem_preimage, Set.mem_singleton_iff]
    rw [this]
    exact isClosed_singleton.preimage (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
  have hK : IsCompact {A : Matrix (Fin n) (Fin n) ℂ | ∀ i j, ‖A i j‖ ≤ 1} := by
    have h := isCompact_univ_pi (fun _ : Fin n =>
      isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0 : ℂ) 1))
    have e : (Set.pi Set.univ (fun _ : Fin n =>
        Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1))) =
        {A : Fin n → Fin n → ℂ | ∀ i j, ‖A i j‖ ≤ 1} := by
      ext A
      simp [Set.mem_pi]
    rw [e] at h
    exact h
  refine IsCompact.of_isClosed_subset hK hclosed ?_
  intro U hU i j
  exact entry_norm_bound_of_unitary hU i j

/-- A unitary matrix as an element of `GL_n(ℂ)`. -/
def uGL {n : ℕ} (U : unitaryGroup (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ), star (U : Matrix (Fin n) (Fin n) ℂ),
    mem_unitaryGroup_iff.mp U.2, mem_unitaryGroup_iff'.mp U.2⟩

/-- `diag(e^{s})` as an element of `GL_n(ℂ)`. -/
noncomputable def dGL {n : ℕ} (s : Fin n → ℝ) : GL (Fin n) ℂ :=
  ⟨expDiag s, expDiag (-s), expDiag_mul_neg s, expDiag_neg_mul s⟩

lemma continuous_uGL (n : ℕ) : Continuous (fun U : unitaryGroup (Fin n) ℂ => uGL U) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_subtype_val
  · exact continuous_subtype_val.matrix_conjTranspose

lemma continuous_expDiag (n : ℕ) : Continuous (fun s : Fin n → ℝ => expDiag s) := by
  unfold expDiag
  apply Continuous.matrix_diagonal
  fun_prop

lemma continuous_dGL (n : ℕ) : Continuous (fun s : Fin n → ℝ => dGL s) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact continuous_expDiag n
  · exact (continuous_expDiag n).comp continuous_neg


lemma norm_weight {n : ℕ} (s : Fin n → ℝ) (c : Fin n → ℤ) :
    ‖∏ i, ((Real.exp (s i) : ℝ) : ℂ) ^ c i‖ = Real.exp (∑ i, s i * (c i : ℝ)) := by
  rw [norm_prod, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_mul,
    Real.rpow_intCast]

lemma main_proof (n N : ℕ) (ρ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (hρ : Continuous (fun g : GL (Fin n) ℂ => ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)))
    (P : GL (Fin N) ℂ) (χ : Fin N → Fin n → ℤ)
    (hdiag : ∀ (g : GL (Fin n) ℂ) (t : Fin n → ℂ), (g : Matrix (Fin n) (Fin n) ℂ) = diagonal t →
      ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (P : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun j => ∏ i, t i ^ χ j i) *
          ((P⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))
    (v : Fin N → ℂ)
    (hstab : ∀ (g : GL (Fin n) ℂ) (a : Fin n → ℤ), a ≠ 0 → ∃ j : Fin N,
      (((P⁻¹ * ρ g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) j ≠ 0 ∧
        ∑ i, a i * χ j i < 0) :
    IsClosed (Set.range (fun g : GL (Fin n) ℂ =>
      ((ρ g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v)) := by
  classical
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  set Pm : Matrix (Fin N) (Fin N) ℂ := (P : Matrix (Fin N) (Fin N) ℂ) with hPm
  set Pinv : Matrix (Fin N) (Fin N) ℂ := ((P⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
    with hPinv
  have hPP : Pinv * Pm = 1 := by
    rw [hPinv, hPm, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- the weight formula for the diagonal torus
  have hw : ∀ (s : Fin n → ℝ) (x : Fin N → ℂ) (j : Fin N),
      (Pinv *ᵥ (((ρ (dGL s) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)) j =
        (∏ i, ((Real.exp (s i) : ℝ) : ℂ) ^ χ j i) * (Pinv *ᵥ x) j := by
    intro s x j
    rw [hdiag (dGL s) (fun i => ((Real.exp (s i) : ℝ) : ℂ)) rfl, mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP, Matrix.one_mul, ← mulVec_mulVec,
      mulVec_diagonal]
  -- sequential closedness
  apply IsSeqClosed.isClosed
  intro y w hy hyw
  choose g hg using hy
  choose U hU W hW s hs using fun k => kak (g k)
  have hKK : IsCompact ((unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ×ˢ
      (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) :=
    (isCompact_unitary n).prod (isCompact_unitary n)
  obtain ⟨⟨U0, W0⟩, hUW0, φ, hφ, hlim⟩ :=
    hKK.tendsto_subseq (x := fun k => (U k, W k)) (fun k => ⟨hU k, hW k⟩)
  have hU0 : U0 ∈ unitaryGroup (Fin n) ℂ := hUW0.1
  have hW0 : W0 ∈ unitaryGroup (Fin n) ℂ := hUW0.2
  let uk : ℕ → unitaryGroup (Fin n) ℂ := fun k => ⟨U (φ k), hU (φ k)⟩
  let wk : ℕ → unitaryGroup (Fin n) ℂ := fun k => ⟨W (φ k), hW (φ k)⟩
  let u0 : unitaryGroup (Fin n) ℂ := ⟨U0, hU0⟩
  let w0 : unitaryGroup (Fin n) ℂ := ⟨W0, hW0⟩
  have huk : Tendsto uk atTop (𝓝 u0) := by
    rw [tendsto_subtype_rng]
    exact (continuous_fst.tendsto _).comp hlim
  have hwk : Tendsto wk atTop (𝓝 w0) := by
    rw [tendsto_subtype_rng]
    exact (continuous_snd.tendsto _).comp hlim
  -- decomposition in `GL`
  have hdec : ∀ k, g (φ k) = uGL (uk k) * dGL (s (φ k)) * uGL (wk k) := by
    intro k
    ext : 1
    rw [Units.val_mul, Units.val_mul]
    exact hs (φ k)
  -- the vectors `x_k = ρ(W_k) v` and their weight coordinates
  have hFx : Continuous (fun u : unitaryGroup (Fin n) ℂ =>
      ((ρ (uGL u) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) :=
    (hρ.comp (continuous_uGL n)).matrix_mulVec continuous_const
  set x : ℕ → Fin N → ℂ := fun k => ((ρ (uGL (wk k)) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v
    with hxdef
  set x0 : Fin N → ℂ := ((ρ (uGL w0) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v with hx0def
  have hx : Tendsto x atTop (𝓝 x0) := (hFx.tendsto w0).comp hwk
  set z : ℕ → Fin N → ℂ := fun k => Pinv *ᵥ x k with hzdef
  set z0 : Fin N → ℂ := Pinv *ᵥ x0 with hz0def
  have hz : Tendsto z atTop (𝓝 z0) :=
    ((continuous_const.matrix_mulVec continuous_id).tendsto x0).comp hx
  -- the vectors `ρ(U_k)⁻¹ ρ(g_k) v = ρ(D_k) x_k`
  have hFy : Continuous (fun u : unitaryGroup (Fin n) ℂ =>
      ((ρ (uGL u)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) :=
    hρ.comp (continuous_uGL n).inv
  set Y : ℕ → Fin N → ℂ := fun k =>
    Pinv *ᵥ (((ρ (uGL (uk k))⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ y (φ k))
    with hYdef
  have hY : Tendsto Y atTop
      (𝓝 (Pinv *ᵥ (((ρ (uGL u0)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ w))) := by
    have h1 : Tendsto (fun k => (((ρ (uGL (uk k))⁻¹ : GL (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ), y (φ k))) atTop
        (𝓝 (((ρ (uGL u0)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ), w)) :=
      ((hFy.tendsto u0).comp huk).prodMk_nhds (hyw.comp hφ.tendsto_atTop)
    have h2 := ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp h1
    exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp h2
  have hYx : ∀ k, Y k = Pinv *ᵥ (((ρ (dGL (s (φ k))) : GL (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) *ᵥ x k) := by
    intro k
    have hgk : ρ (uGL (uk k))⁻¹ * ρ (g (φ k)) = ρ (dGL (s (φ k))) * ρ (uGL (wk k)) := by
      rw [← map_mul, ← map_mul, hdec k, mul_assoc, inv_mul_cancel_left]
    have hin : ((ρ (uGL (uk k))⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ y (φ k) =
        ((ρ (dGL (s (φ k))) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ x k := by
      rw [← hg (φ k)]
      simp only [hxdef]
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hgk]
    simp only [hYdef]
    rw [hin]
  -- a bound on `Y`
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto Y hY)
  have hYj : ∀ k j, ‖Y k j‖ ≤ M := fun k j =>
    (norm_le_pi_norm (Y k) j).trans (hM _ ⟨k, rfl⟩)
  -- stability at the limit point
  set S : Finset (Fin N) := Finset.univ.filter (fun j => z0 j ≠ 0) with hSdef
  have hint : ∀ b : Fin n → ℤ, b ≠ 0 → ∃ j ∈ S, 0 < ∑ i, b i * χ j i := by
    intro b hb
    obtain ⟨j, hj1, hj2⟩ := hstab (uGL w0)⁻¹ (-b) (neg_ne_zero.mpr hb)
    refine ⟨j, ?_, ?_⟩
    · rw [hSdef, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [inv_inv, Units.val_mul, ← mulVec_mulVec] at hj1
      exact hj1
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hj2
      linarith
  obtain ⟨c, hc, hcS⟩ := cone_uniform S χ (cone_real S χ hint)
  -- eventually the coordinates of `z_k` on `S` are bounded below
  have hev : ∀ᶠ k in atTop, ∀ j ∈ S, ‖z0 j‖ / 2 < ‖z k j‖ := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj0 : z0 j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hzj : Tendsto (fun k => ‖z k j‖) atTop (𝓝 ‖z0 j‖) :=
      (tendsto_pi_nhds.mp hz j).norm
    exact hzj.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hj0))
  set L : ℝ := ∑ j ∈ S, |Real.log (2 * M / ‖z0 j‖)| with hLdef
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsb : ∀ᶠ k in atTop, s (φ k) ∈ Metric.closedBall (0 : Fin n → ℝ) (L / c) := by
    filter_upwards [hev] with k hk
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc, mul_comm]
    apply hcS (s (φ k)) L hL0
    intro j hj
    have hz0pos : 0 < ‖z0 j‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
    have hzkpos : 0 < ‖z k j‖ := lt_trans (half_pos hz0pos) (hk j hj)
    have hYkj : ‖Y k j‖ = Real.exp (∑ i, s (φ k) i * (χ j i : ℝ)) * ‖z k j‖ := by
      rw [hYx k, hw, norm_mul, norm_weight]
    have hle : Real.exp (∑ i, s (φ k) i * (χ j i : ℝ)) * ‖z k j‖ ≤ M := hYkj ▸ hYj k j
    have hMpos : 0 < M := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hzkpos) hle
    have hle2 : Real.exp (∑ i, s (φ k) i * (χ j i : ℝ)) ≤ 2 * M / ‖z0 j‖ := by
      rw [le_div_iff₀ hz0pos]
      have h3 : ‖z0 j‖ < 2 * ‖z k j‖ := by linarith [hk j hj]
      have h4 : Real.exp (∑ i, s (φ k) i * (χ j i : ℝ)) * ‖z0 j‖ ≤
          Real.exp (∑ i, s (φ k) i * (χ j i : ℝ)) * (2 * ‖z k j‖) :=
        mul_le_mul_of_nonneg_left h3.le (Real.exp_pos _).le
      linarith
    have hlog : ∑ i, s (φ k) i * (χ j i : ℝ) ≤ Real.log (2 * M / ‖z0 j‖) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr hle2
    calc ∑ i, s (φ k) i * (χ j i : ℝ) ≤ Real.log (2 * M / ‖z0 j‖) := hlog
      _ ≤ |Real.log (2 * M / ‖z0 j‖)| := le_abs_self _
      _ ≤ L := Finset.single_le_sum (f := fun j => |Real.log (2 * M / ‖z0 j‖)|)
          (fun j _ => abs_nonneg _) hj
  obtain ⟨s0, _, ψ, hψ, hslim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_closedBall) hsb.frequently
  -- convergence of the group elements and conclusion
  have hglim : Tendsto (fun k => g (φ (ψ k))) atTop (𝓝 (uGL u0 * dGL s0 * uGL w0)) := by
    have e : (fun k => g (φ (ψ k))) =
        fun k => uGL (uk (ψ k)) * dGL (s (φ (ψ k))) * uGL (wk (ψ k)) := by
      funext k
      exact hdec (ψ k)
    rw [e]
    have h1 := ((continuous_uGL n).tendsto u0).comp (huk.comp hψ.tendsto_atTop)
    have h2 := ((continuous_dGL n).tendsto s0).comp hslim
    have h3 := ((continuous_uGL n).tendsto w0).comp (hwk.comp hψ.tendsto_atTop)
    exact (h1.mul h2).mul h3
  have hflim : Tendsto (fun k => ((ρ (g (φ (ψ k))) : GL (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ) *ᵥ v) atTop
      (𝓝 (((ρ (uGL u0 * dGL s0 * uGL w0) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v)) :=
    ((hρ.matrix_mulVec continuous_const).tendsto _).comp hglim
  have hylim : Tendsto (fun k => y (φ (ψ k))) atTop (𝓝 w) :=
    hyw.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have heq : (fun k => ((ρ (g (φ (ψ k))) : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v) =
      fun k => y (φ (ψ k)) := by
    funext k
    exact hg _
  rw [heq] at hflim
  exact ⟨uGL u0 * dGL s0 * uGL w0, tendsto_nhds_unique hflim hylim⟩

end OMA.P_mo_458039

theorem OMA.solution : type_of% @OMA.S_mo_458039.main := by
  intro n N ρ hρ P χ hdiag v hstab
  exact OMA.P_mo_458039.main_proof n N ρ hρ P χ hdiag v hstab

import OMAStatements.S_mo_30976

namespace OMA.P_mo_30976

open Matrix OMA.S_mo_30976

theorem herm_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) : Sᵀ = S := by
  have h := hS.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem sym_dot {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, herm_transpose hS, dotProduct_comm]

theorem dot_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  exact lt_of_le_of_ne h0 (Ne.symm (fun h => hv (dotProduct_self_eq_zero.mp h)))

theorem quad_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa using hS.dotProduct_mulVec_nonneg x

theorem quad_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {x : Fin n → ℝ}
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (S *ᵥ x) := by
  simpa using hS.dotProduct_mulVec_pos hx

theorem quad_cs {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a x : Fin n → ℝ) :
    (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (a ⬝ᵥ (S *ᵥ a)) * (x ⬝ᵥ (S *ᵥ x)) := by
  have hsym := sym_dot hS.isHermitian x a
  have key : ∀ t : ℝ, 0 ≤ (a ⬝ᵥ (S *ᵥ a)) * (t * t) + (2 * (a ⬝ᵥ (S *ᵥ x))) * t +
      (x ⬝ᵥ (S *ᵥ x)) := by
    intro t
    have h := quad_nonneg hS (t • a + x)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h
    rw [hsym] at h
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  linarith

theorem eig_exists {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ S) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ S *ᵥ v = μ • v := by
  rw [hS.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact ⟨_, (WithLp.ofLp_eq_zero 2).ne.2 <| hS.eigenvectorBasis.orthonormal.ne_zero i,
    hS.mulVec_eigenvectorBasis i⟩

theorem mem_spec_of_eig {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : v ≠ 0)
    {μ : ℝ} (h : S *ᵥ v = μ • v) : μ ∈ spectrum ℝ S := by
  rw [spectrum.mem_iff]
  intro hU
  apply hv
  apply mulVec_injective_iff_isUnit.mpr hU
  rw [mulVec_zero, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h,
    sub_self]

theorem spec_ge {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {m : ℝ}
    (hm : ∀ x : Fin n → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x)) : ∀ μ ∈ spectrum ℝ S, m ≤ μ := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := eig_exists hS hμ
  have h := hm v
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h (dot_self_pos hv0)

theorem spec_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {M : ℝ}
    (hM : ∀ x : Fin n → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x)) : ∀ μ ∈ spectrum ℝ S, μ ≤ M := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := eig_exists hS hμ
  have h := hM v
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h (dot_self_pos hv0)

theorem quad_le_of_spec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {M : ℝ}
    (hM : ∀ μ ∈ spectrum ℝ S, μ ≤ M) (x : Fin n → ℝ) : x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  have hpsd : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) M - S).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · rw [algebraMap_eq_diagonal]
      exact (isHermitian_diagonal _).sub hS
    · rw [← spectrum.singleton_sub_eq]
      rintro _ ⟨r, hr, μ, hμ, rfl⟩
      rw [Set.mem_singleton_iff] at hr
      subst hr
      have := hM μ hμ
      simp only [Set.mem_ofPred_eq]
      linarith
  have h := hpsd.dotProduct_mulVec_nonneg x
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, star_trivial,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

theorem quad_ge_of_spec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {m : ℝ}
    (hm : ∀ μ ∈ spectrum ℝ S, m ≤ μ) (x : Fin n → ℝ) : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  have hpsd : (S - algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) m).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · rw [algebraMap_eq_diagonal]
      exact hS.sub (isHermitian_diagonal _)
    · rw [← spectrum.sub_singleton_eq]
      rintro _ ⟨μ, hμ, r, hr, rfl⟩
      rw [Set.mem_singleton_iff] at hr
      subst hr
      have := hm μ hμ
      simp only [Set.mem_ofPred_eq]
      linarith
  have h := hpsd.dotProduct_mulVec_nonneg x
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, star_trivial,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

theorem spec_nonempty {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    (spectrum ℝ S).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hS.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

theorem cut_mulVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    cutUpdate S a *ᵥ x = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
      (S *ᵥ x - (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) * (a ⬝ᵥ (S *ᵥ x))) • (S *ᵥ a)) := by
  have h1 : (S * vecMulVec a a * S) *ᵥ x = (a ⬝ᵥ (S *ᵥ x)) • (S *ᵥ a) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul]
  unfold cutUpdate
  rw [smul_mulVec, sub_mulVec, smul_mulVec, h1, smul_smul]

theorem cut_quad {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a x : Fin n → ℝ) :
    x ⬝ᵥ (cutUpdate S a *ᵥ x) = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
      (x ⬝ᵥ (S *ᵥ x) - 2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
  rw [cut_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, sym_dot hS x a, smul_eq_mul,
    smul_eq_mul]
  ring

theorem cut_herm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a : Fin n → ℝ) :
    (cutUpdate S a).IsHermitian := by
  have hT := herm_transpose hS
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  unfold cutUpdate
  rw [transpose_smul, transpose_sub, transpose_smul, transpose_mul, transpose_mul,
    transpose_vecMulVec, hT, Matrix.mul_assoc]

theorem step {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) :
    (cutUpdate S a).PosDef ∧
      condNum (cutUpdate S a) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum S := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  set c : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) with hc_def
  have hc : 0 < c := by
    apply div_pos <;> nlinarith
  set d : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1) with hd_def
  have hd : 0 < d := by
    apply div_pos <;> linarith
  have hA : 0 < a ⬝ᵥ (S *ᵥ a) := quad_pos hS ha
  have hHerm : (cutUpdate S a).IsHermitian := cut_herm hS.isHermitian a
  have hup : ∀ x, x ⬝ᵥ (cutUpdate S a *ᵥ x) ≤ c * (x ⬝ᵥ (S *ᵥ x)) := by
    intro x
    rw [cut_quad hS.isHermitian]
    have h0 : 0 ≤ 2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (sub_le_self (x ⬝ᵥ (S *ᵥ x)) h0) hc.le
    exact this
  have hlo : ∀ x, c * d * (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (cutUpdate S a *ᵥ x) := by
    intro x
    rw [cut_quad hS.isHermitian]
    have hcs := quad_cs hS.posSemidef a x
    have h2 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
    have hβ : 2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤
        2 / ((n : ℝ) + 1) * (x ⬝ᵥ (S *ᵥ x)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA]
      nlinarith [mul_le_mul_of_nonneg_left hcs h2]
    have hd' : d = 1 - 2 / ((n : ℝ) + 1) := by
      rw [hd_def]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left hβ (x ⬝ᵥ (S *ᵥ x))) hc.le
    calc c * d * (x ⬝ᵥ (S *ᵥ x))
        = c * (x ⬝ᵥ (S *ᵥ x) - 2 / ((n : ℝ) + 1) * (x ⬝ᵥ (S *ᵥ x))) := by rw [hd']; ring
      _ ≤ _ := this
  have hPD : (cutUpdate S a).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hHerm (fun x hx => ?_)
    rw [star_trivial]
    have h1 := hlo x
    have hq := quad_pos hS hx
    have h3 : 0 < c * d * (x ⬝ᵥ (S *ᵥ x)) := by positivity
    linarith
  refine ⟨hPD, ?_⟩
  have hne := spec_nonempty hn0 hS.isHermitian
  have hne' := spec_nonempty hn0 hHerm
  have hfin : (spectrum ℝ S).Finite := finite_real_spectrum
  have hfin' : (spectrum ℝ (cutUpdate S a)).Finite := finite_real_spectrum
  set Λ := sSup (spectrum ℝ S) with hΛ_def
  set m := sInf (spectrum ℝ S) with hm_def
  have hm_pos : 0 < m := by
    have hmem : m ∈ spectrum ℝ S := hne.csInf_mem hfin
    obtain ⟨v, hv0, hv⟩ := eig_exists hS.isHermitian hmem
    have h := quad_pos hS hv0
    rw [hv, dotProduct_smul, smul_eq_mul] at h
    have hvv := dot_self_pos hv0
    by_contra hcon
    have hle : m ≤ 0 := le_of_not_gt hcon
    nlinarith
  have hΛpos : 0 < Λ := lt_of_lt_of_le hm_pos (csInf_le_csSup hne hfin.bddBelow hfin.bddAbove)
  have hΛ' : sSup (spectrum ℝ (cutUpdate S a)) ≤ c * Λ := by
    apply csSup_le hne'
    apply spec_le hHerm
    intro x
    have h1 := hup x
    have h2 := quad_le_of_spec hS.isHermitian (fun μ hμ => le_csSup hfin.bddAbove hμ) x
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    linarith
  have hm' : c * d * m ≤ sInf (spectrum ℝ (cutUpdate S a)) := by
    apply le_csInf hne'
    apply spec_ge hHerm
    intro x
    have h1 := hlo x
    have h2 := quad_ge_of_spec hS.isHermitian (fun μ hμ => csInf_le hfin.bddBelow hμ) x
    have hcd : 0 ≤ c * d := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 hcd
    linarith
  have hm'pos : 0 < c * d * m := by positivity
  have hpos' : 0 < sInf (spectrum ℝ (cutUpdate S a)) := lt_of_lt_of_le hm'pos hm'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold condNum
  rw [div_le_iff₀ hpos']
  calc sSup (spectrum ℝ (cutUpdate S a)) ≤ c * Λ := hΛ'
    _ = ((n : ℝ) + 1) / ((n : ℝ) - 1) * (Λ / m) * (c * d * m) := by
        rw [hd_def]
        field_simp
    _ ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) * (Λ / m) * sInf (spectrum ℝ (cutUpdate S a)) := by
        apply mul_le_mul_of_nonneg_left hm'
        apply mul_nonneg
        · apply div_nonneg <;> linarith
        · exact div_nonneg hΛpos.le hm_pos.le

theorem part1 {n : ℕ} (hn : 2 ≤ n) (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS₀ : S₀.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) :
    ∀ k : ℕ, (shape S₀ a k).PosDef ∧
      condNum (shape S₀ a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    apply div_nonneg <;> linarith
  intro k
  induction k with
  | zero =>
    simp only [shape, pow_zero, one_mul]
    exact ⟨hS₀, le_refl _⟩
  | succ k ih =>
    obtain ⟨hPD, hk⟩ := ih
    obtain ⟨hPD', hk'⟩ := step hn hPD (ha k)
    simp only [shape]
    refine ⟨hPD', ?_⟩
    calc condNum (cutUpdate (shape S₀ a k) (a k))
        ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) * condNum (shape S₀ a k) := hk'
      _ ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) *
          ((((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀) :=
          mul_le_mul_of_nonneg_left hk hr
      _ = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (k + 1) * condNum S₀ := by ring

theorem exists_orth {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ a ⬝ᵥ w = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  by_cases h : a i0 = 0
  · refine ⟨Pi.single i0 1, ?_, ?_⟩
    · intro h'
      have := congrFun h' i0
      simp at this
    · rw [dotProduct_single, h, zero_mul]
  · refine ⟨Pi.single i0 (a i1) - Pi.single i1 (a i0), ?_, ?_⟩
    · intro h'
      have := congrFun h' i1
      simp [hne.symm] at this
      exact h this
    · rw [dotProduct_sub, dotProduct_single, dotProduct_single]
      ring

theorem cut_rank1 {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0)
    {S : Matrix (Fin n) (Fin n) ℝ} {p q : ℝ}
    (hS : ∀ x, S *ᵥ x = p • x + ((q - p) * (a ⬝ᵥ x) / (a ⬝ᵥ a)) • a) (x : Fin n → ℝ) :
    cutUpdate S a *ᵥ x =
      (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * p) • x +
      ((((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) * q -
        ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * p) * (a ⬝ᵥ x) / (a ⬝ᵥ a)) • a := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA := dot_self_pos ha
  have hSa : S *ᵥ a = q • a := by
    rw [hS a]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have haSa : a ⬝ᵥ (S *ᵥ a) = q * (a ⬝ᵥ a) := by
    rw [hSa, dotProduct_smul, smul_eq_mul]
  have haSx : a ⬝ᵥ (S *ᵥ x) = q * (a ⬝ᵥ x) := by
    rw [hS x, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hn2 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [cut_mulVec, haSa, haSx, hSa, hS x]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem part2 {n : ℕ} (hn : 2 ≤ n) (a₀ : Fin n → ℝ) (ha₀ : a₀ ≠ 0) (k : ℕ) :
    condNum (shape 1 (fun _ => a₀) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  set c : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) with hc_def
  have hc : 0 < c := by
    apply div_pos <;> nlinarith
  set d : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1) with hd_def
  have hd : 0 < d := by
    apply div_pos <;> linarith
  have hd1 : d ≤ 1 := by
    rw [hd_def, div_le_one (by linarith)]
    linarith
  have hform : ∀ j : ℕ, ∀ x : Fin n → ℝ, shape 1 (fun _ => a₀) j *ᵥ x =
      c ^ j • x + (((c * d) ^ j - c ^ j) * (a₀ ⬝ᵥ x) / (a₀ ⬝ᵥ a₀)) • a₀ := by
    intro j
    induction j with
    | zero =>
      intro x
      simp only [shape, one_mulVec, pow_zero, sub_self, zero_mul, zero_div, zero_smul, one_smul,
        add_zero]
    | succ j ih =>
      intro x
      simp only [shape]
      rw [cut_rank1 hn ha₀ ih x, pow_succ, pow_succ]
      congr 2
      · ring
      · ring
  have hPD : (shape 1 (fun _ => a₀) k).PosDef :=
    (part1 hn 1 PosDef.one (fun _ => a₀) (fun _ => ha₀) k).1
  have hA := dot_self_pos ha₀
  set p := c ^ k with hp_def
  set q := (c * d) ^ k with hq_def
  have hp : 0 < p := pow_pos hc k
  have hq : 0 < q := pow_pos (mul_pos hc hd) k
  have hqp : q ≤ p := by
    rw [hq_def, hp_def, mul_pow]
    have : d ^ k ≤ 1 := pow_le_one₀ hd.le hd1
    nlinarith [pow_pos hc k]
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (shape 1 (fun _ => a₀) k *ᵥ x) =
      p * (x ⬝ᵥ x) + (q - p) * (a₀ ⬝ᵥ x) ^ 2 / (a₀ ⬝ᵥ a₀) := by
    intro x
    rw [hform k x, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x a₀]
    ring
  have hcs : ∀ x : Fin n → ℝ, (a₀ ⬝ᵥ x) ^ 2 ≤ (a₀ ⬝ᵥ a₀) * (x ⬝ᵥ x) := by
    intro x
    have h := quad_cs PosSemidef.one a₀ x
    simpa only [one_mulVec] using h
  have hHerm := hPD.isHermitian
  have hupper : ∀ μ ∈ spectrum ℝ (shape 1 (fun _ => a₀) k), μ ≤ p := by
    apply spec_le hHerm
    intro x
    rw [hquad x]
    have h1 : (q - p) * (a₀ ⬝ᵥ x) ^ 2 / (a₀ ⬝ᵥ a₀) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      · exact hA.le
    linarith
  have hlower : ∀ μ ∈ spectrum ℝ (shape 1 (fun _ => a₀) k), q ≤ μ := by
    apply spec_ge hHerm
    intro x
    rw [hquad x]
    have h1 : (q - p) * (x ⬝ᵥ x) ≤ (q - p) * (a₀ ⬝ᵥ x) ^ 2 / (a₀ ⬝ᵥ a₀) := by
      rw [le_div_iff₀ hA]
      have := hcs x
      nlinarith
    linarith
  have hmemq : q ∈ spectrum ℝ (shape 1 (fun _ => a₀) k) := by
    apply mem_spec_of_eig ha₀
    rw [hform k a₀]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hmemp : p ∈ spectrum ℝ (shape 1 (fun _ => a₀) k) := by
    obtain ⟨w, hw0, hw⟩ := exists_orth hn a₀
    apply mem_spec_of_eig hw0
    rw [hform k w, hw, mul_zero, zero_div, zero_smul, add_zero]
  have hsup : sSup (spectrum ℝ (shape 1 (fun _ => a₀) k)) = p :=
    IsGreatest.csSup_eq ⟨hmemp, hupper⟩
  have hinf : sInf (spectrum ℝ (shape 1 (fun _ => a₀) k)) = q :=
    IsLeast.csInf_eq ⟨hmemq, hlower⟩
  unfold condNum
  rw [hsup, hinf]
  have hck : 0 < c ^ k := pow_pos hc k
  have hrd : ((n : ℝ) + 1) / ((n : ℝ) - 1) = d⁻¹ := by rw [hd_def, inv_div]
  rw [hrd, inv_pow, hp_def, hq_def, mul_pow, div_mul_eq_div_div, div_self hck.ne', one_div]

theorem main_proof : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact ⟨fun S₀ hS₀ a ha k => (part1 hn S₀ hS₀ a ha k).2, fun a₀ ha₀ k => part2 hn a₀ ha₀ k⟩

end OMA.P_mo_30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main :=
  OMA.P_mo_30976.main_proof

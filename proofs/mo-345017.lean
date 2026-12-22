import OMAStatements.S_mo_345017

open Function Set TopologicalSpace Filter
open scoped Distributions ContDiff Topology
open OMA.S_mo_345017

namespace OMA.MO345017

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Test (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℝ)

private noncomputable def includeTest {K : Compacts E} : 𝓓_{K}(E, ℝ) →L[ℝ] Test E :=
  TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens E)) (K := K) (subset_univ _)

private noncomputable def onCompact {K : Compacts E} (φ : Test E) (h : tsupport φ ⊆ K) :
    𝓓_{K}(E, ℝ) :=
  ⟨φ, φ.contDiff, fun _ hx ↦ notMem_support.mp (fun hmem ↦ hx (h (subset_tsupport _ hmem)))⟩

private noncomputable def mulTest (q : E → ℝ) (hq : ContDiff ℝ ∞ q) (φ : Test E) : Test E :=
  ⟨fun x ↦ q x * φ x, hq.mul φ.contDiff,
    φ.hasCompactSupport.mono (fun x hx ↦ mem_support.mpr fun h ↦ hx (by simp [h])),
    subset_univ _⟩

private theorem mulTest_apply {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (φ : Test E) (x : E) :
    mulTest q hq φ x = q x * φ x := rfl

private theorem mulTest_support {q : E → ℝ} (hq : ContDiff ℝ ∞ q) (φ : Test E) :
    tsupport (mulTest q hq φ) ⊆ tsupport φ := by
  apply closure_mono
  intro x hx
  exact mem_support.mpr fun h ↦ hx (by rw [mulTest_apply, h, mul_zero])

private theorem evaluation_smooth {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ ∞ (evaluate p) := by
  change ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) p)
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (contDiff_const (c := a) : ContDiff ℝ ∞ fun _ : Fin d → ℝ ↦ a)
  | add a b ha hb => simpa only [MvPolynomial.eval_add] using ha.add hb
  | mul_X a i ha =>
    have hi : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ (x i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using ha.mul hi

private theorem defining_smooth {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ ∞ (definingFunction p) := by
  have hr := Complex.reCLM.contDiff.comp (evaluation_smooth p)
  have hi := Complex.imCLM.contDiff.comp (evaluation_smooth p)
  exact (hr.pow 2).add (hi.pow 2)

private theorem defining_ne_zero {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    definingFunction p x ≠ 0 ↔ evaluate p x ≠ 0 := by
  rw [show definingFunction p x = Complex.normSq (evaluate p x) by simp [definingFunction, Complex.normSq_apply, pow_two]]
  exact not_congr Complex.normSq_eq_zero

private theorem uniform_bound {s : Set E} {m : ℕ} (f : E → ℝ)
    (h : ∀ i : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  classical
  choose B hB using h
  let C := 1 + ∑ i ∈ Finset.range (m + 1), max (B i) 0
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (m + 1), max (B i) 0 := by positivity
  refine ⟨C, by dsimp [C]; linarith, fun i hi x hx ↦ (hB i x hx).trans ?_⟩
  have hsum := Finset.single_le_sum (f := fun j ↦ max (B j) 0)
    (fun j _ ↦ le_max_right _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (le_max_left _ _).trans (hsum.trans (by dsimp [C]; linarith))

private theorem compact_deriv_bound {K : Set E} (hK : IsCompact K) {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i q x‖ ≤ C := by
  apply uniform_bound
  intro i
  have hc : Continuous (fun x ↦ ‖iteratedFDeriv ℝ i q x‖) :=
    (hq.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := (hK.image hc).bddAbove
  exact ⟨C, fun x hx ↦ hC ⟨x, hx, rfl⟩⟩

private noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private theorem scale_bound {m : ℕ} {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    {C a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hC : ∀ i ≤ m, ∀ t, ‖iteratedFDeriv ℝ i b t‖ ≤ C) :
    ∀ i ≤ m, ∀ t, ‖iteratedFDeriv ℝ i (fun y ↦ a ^ (m + 1) • b (a⁻¹ • y)) t‖ ≤ a * C := by
  intro i hi t
  have hcomp : ContDiff ℝ ∞ (fun y : ℝ ↦ b (a⁻¹ • y)) := hb.comp (contDiff_id.const_smul _)
  rw [iteratedFDeriv_const_smul_apply' (hcomp.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_comp_const_smul _ (hb.of_le (by exact_mod_cast le_top)), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ha _), abs_of_pos (pow_pos (inv_pos.mpr ha) _)]
  have hpower : a ^ (m + 1) * (a⁻¹) ^ i = a ^ (m + 1 - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show i ≤ m + 1 by omega)]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, mul_one]
  rw [← mul_assoc, hpower]
  have hsmall : a ^ (m + 1 - i) ≤ a := by
    obtain ⟨j, hj⟩ : ∃ j, m + 1 - i = j + 1 := ⟨m - i, by omega⟩
    rw [hj, pow_succ]
    exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le ha₁)
  exact mul_le_mul hsmall (hC i hi _) (norm_nonneg _) ha.le

private theorem zero_outside_of_vanishing {T : 𝓓'((⊤ : Opens E), ℂ)} {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hT : Distribution.IsVanishingOn T {x | q x ≠ 0})
    {K : Compacts E} :
    ∃ N : ℕ, 0 < N ∧ ∀ φ : Test E, tsupport φ ⊆ K →
      T (mulTest (fun x ↦ q x ^ N) (hq.pow N) φ) = 0 := by
  classical
  let L : 𝓓_{K}(E, ℝ) →L[ℝ] ℂ := (T : Test E →L[ℝ] ℂ).comp includeTest
  let seminorms := ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K
  obtain ⟨s, C, _, hL⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
    ((normSeminorm ℝ ℂ).comp L.toLinearMap) (continuous_norm.comp L.continuous)
  let m := s.sup id
  have hs : ∀ i ∈ s, i ≤ m := fun i hi ↦ Finset.le_sup (f := id) hi
  refine ⟨m + 1, by omega, ?_⟩
  intro φ hφ
  -- Rescaling this fixed bump gives a factor of at least one power of the radius
  -- in every derivative of order at most m.
  let b : ℝ → ℝ := fun y ↦ y ^ (m + 1) * bump y
  have hb : ContDiff ℝ ∞ b := (contDiff_id.pow _).mul bump.contDiff
  have hbSupp : HasCompactSupport b := bump.hasCompactSupport.mono (by
    intro y hy
    exact mem_support.mpr fun hz ↦ hy (by simp [b, hz]))
  obtain ⟨B, hB, hbd⟩ := uniform_bound (s := (univ : Set ℝ)) (m := m) b (fun i ↦ by
    have hc : Continuous (fun x ↦ ‖iteratedFDeriv ℝ i b x‖) :=
      (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hcomp : HasCompactSupport (fun x ↦ ‖iteratedFDeriv ℝ i b x‖) := by
      apply (hbSupp.iteratedFDeriv (𝕜 := ℝ) i).mono
      intro x hx
      exact mem_support.mpr fun h ↦ hx (by simp [h])
    obtain ⟨c, hc⟩ := hc.bounded_above_of_compact_support hcomp
    exact ⟨c, fun x _ ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hc x⟩)
  obtain ⟨D, hD, hqd⟩ := compact_deriv_bound K.isCompact hq m
  obtain ⟨P, hP, hφd⟩ := compact_deriv_bound K.isCompact φ.contDiff m
  let M : ℝ := 1 + ∑ j ∈ Finset.range (m + 1),
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) * P
  have hM : 0 < M := by dsimp [M]; positivity
  apply norm_eq_zero.mp
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    let a : ℝ := min 1 (δ / ((C : ℝ) * M + 1))
    have ha : 0 < a := lt_min zero_lt_one (div_pos hδ (by positivity))
    have ha₁ : a ≤ 1 := min_le_left _ _
    let g : ℝ → ℝ := fun y ↦ a ^ (m + 1) • b (a⁻¹ • y)
    have hg : ContDiff ℝ ∞ g := (hb.comp (contDiff_id.const_smul _)).const_smul _
    let ψ := mulTest (g ∘ q) (hg.comp hq) φ
    let χ := mulTest (fun x ↦ q x ^ (m + 1)) (hq.pow _) φ
    have hψK := (mulTest_support (hg.comp hq) φ).trans hφ
    have hg_eq (y : ℝ) : g y = y ^ (m + 1) * bump (a⁻¹ * y) := by
      change a ^ (m + 1) * ((a⁻¹ * y) ^ (m + 1) * bump (a⁻¹ * y)) = _
      rw [← mul_assoc, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    -- The discarded part vanishes on the open neighborhood where |q| is below a.
    have hcut : tsupport (χ - ψ) ⊆ {x | q x ≠ 0} := by
      intro x hx hz
      have hclosed : IsClosed {x | a ≤ |q x|} := isClosed_le continuous_const hq.continuous.abs
      have hsub : support (χ - ψ) ⊆ {x | a ≤ |q x|} := by
        intro y hy
        by_contra! hy'
        change ¬ a ≤ |q y| at hy'
        have hone : bump (a⁻¹ * q y) = 1 := by
          apply bump.one_of_mem_closedBall
          change dist (a⁻¹ * q y) 0 ≤ 1
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
          exact (div_le_one ha).mpr (le_of_lt (lt_of_not_ge hy'))
        exact hy (by simp [χ, ψ, mulTest_apply, hg_eq, hone, sub_apply])
      have := (closure_minimal hsub hclosed) hx
      change a ≤ |q x| at this
      rw [hz, abs_zero] at this
      exact ha.not_ge this
    have hsame : T χ = T ψ := by
      simpa [map_sub, sub_eq_zero] using hT (χ - ψ) hcut
    have hψbound : ∀ j ∈ s, N[ℝ]_{K, j} (onCompact ψ hψK) ≤ a * M := by
      intro j hj
      apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity) j _).2
      intro x hx
      have hjm := hs j hj
      change ‖iteratedFDeriv ℝ j (fun y ↦ ψ y) x‖ ≤ a * M
      simp only [ψ, mulTest_apply]
      calc
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (g ∘ q) x‖ * ‖iteratedFDeriv ℝ (j - i) φ x‖ :=
          norm_iteratedFDeriv_mul_le (hg.comp hq) φ.contDiff x (by exact_mod_cast le_top)
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ((i.factorial : ℝ) * (a * B) * D ^ i) * P := by
          apply Finset.sum_le_sum
          intro i hi
          have him : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hjm
          have hcomp := norm_iteratedFDeriv_comp_le hg hq (show i ≤ (∞ : ℕ∞ω) by exact_mod_cast le_top) x
            (fun k hk ↦ scale_bound hb ha ha₁ (fun l hl y ↦ hbd l hl y (mem_univ _)) k (hk.trans him) _)
            (fun k hk hki ↦ (hqd k (hki.trans him) x hx).trans
              (le_self_pow₀ hD (by omega : k ≠ 0)))
          gcongr
          exact hφd _ (Nat.sub_le .. |>.trans hjm) x hx
        _ ≤ a * M := by
          have hsingle := Finset.single_le_sum
            (f := fun k ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) * P)
            (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
          simp_rw [show ∀ i : ℕ, (j.choose i : ℝ) * ((i.factorial : ℝ) * (a * B) * D ^ i) * P =
            a * ((j.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) * P) by intro i; ring, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsingle.trans (by dsimp [M]; linarith)) ha.le
    have hsup : s.sup seminorms (onCompact ψ hψK) ≤ a * M := by
      exact Seminorm.finset_sup_apply_le (by positivity) hψbound
    have hnorm : ‖T ψ‖ ≤ (C : ℝ) * (a * M) := by
      have hbound := hL (onCompact ψ hψK)
      change ‖T ψ‖ ≤ (C : ℝ) * s.sup seminorms (onCompact ψ hψK) at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
    change ‖T χ‖ ≤ 0 + δ
    rw [hsame, zero_add]
    refine hnorm.trans ?_
    have hle := min_le_right (1 : ℝ) (δ / ((C : ℝ) * M + 1))
    calc
      (C : ℝ) * (a * M) ≤ a * ((C : ℝ) * M + 1) := by nlinarith [C.coe_nonneg]
      _ ≤ δ := (le_div_iff₀ (by positivity)).mp hle
  · exact norm_nonneg _

private theorem vanishes_of_power {T : 𝓓'((⊤ : Opens E), ℂ)} {q : E → ℝ}
    (hq : ContDiff ℝ ∞ q)
    (hT : ∀ K : Compacts E, ∃ N : ℕ, 0 < N ∧ ∀ φ ψ : Test E,
      tsupport φ ⊆ K → (∀ x, ψ x = q x ^ N * φ x) → T ψ = 0) :
    Distribution.IsVanishingOn T {x | q x ≠ 0} := by
  intro ψ hψ
  let K : Compacts E := ⟨tsupport ψ, ψ.hasCompactSupport⟩
  obtain ⟨N, _, hN⟩ := hT K
  let f : E → ℝ := fun x ↦ ψ x / q x ^ N
  have hfSupp : support f ⊆ support ψ := by
    intro x hx
    exact mem_support.mpr fun h ↦ hx (by simp [f, h])
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact ψ.contDiff.contDiffAt.div (hq.contDiffAt.pow _) (pow_ne_zero _ (hψ hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hopen : IsOpen (tsupport ψ)ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hz : ψ y = 0 := notMem_support.mp fun hmem ↦ hy (subset_tsupport _ hmem)
      simp [f, hz]
  let φ : Test E := ⟨f, hf, ψ.hasCompactSupport.mono hfSupp, subset_univ _⟩
  apply hN φ ψ (closure_mono hfSupp)
  intro x
  by_cases hx : x ∈ tsupport ψ
  · change ψ x = q x ^ N * (ψ x / q x ^ N)
    field_simp [pow_ne_zero N (hψ hx)]
  · have hz : ψ x = 0 := notMem_support.mp fun hmem ↦ hx (subset_tsupport _ hmem)
    simp [φ, f, hz]

end OMA.MO345017

open OMA.MO345017

theorem OMA.solution : type_of% @OMA.S_mo_345017.main := by
  intro d p T
  let q := definingFunction p
  have hq := defining_smooth p
  have hset : {x | evaluate p x ≠ 0} = {x | q x ≠ 0} :=
    Set.ext fun x ↦ (defining_ne_zero p x).symm
  rw [hset]
  constructor
  · intro hT K
    obtain ⟨N, hN, hkill⟩ := zero_outside_of_vanishing hq hT (K := K)
    refine ⟨N, hN, ?_⟩
    intro φ ψ hφ hψ
    have heq : ψ = mulTest (fun x ↦ q x ^ N) (hq.pow N) φ :=
      TestFunction.ext fun x ↦ (hψ x).trans (mulTest_apply (hq.pow N) φ x).symm
    rw [heq]
    exact hkill φ hφ
  · exact vanishes_of_power hq

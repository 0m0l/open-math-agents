import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of R1.H1.R1.H2.R1.H1: Blecher–Kania Theorem (2014) for Unital C*-Algebras

Credit: @faddat

Proves that every unital complex C*-algebra `A` in which every maximal left ideal is algebraically
finitely generated is finite-dimensional over `ℂ`.

## Proof Outline (Self-Contained, Elementary via Real CFC & Open Mapping)
1. **Closedness & positive generator:** Let `M = Ideal.span S` be a maximal (hence closed) left
   ideal of `A`, and set `h := ∑ s ∈ S, star s * s ≥ 0`. Using the rational approximate identity
   `f_k(t) = (k t) / (k t + 1)` and the C*-identity `‖s (1 - f_k(h))‖^2 ≤ ‖(1 - f_k(h)) h (1 - f_k(h))‖ ≤ 1/(4k)`,
   we obtain `s * f_k(h) → s` for every `s ∈ S`.
2. **Spectral gap at `0` via Open Mapping + C*-Cauchy–Schwarz:** By the Banach Open Mapping Theorem
   on `Φ : (Fin n → A) →L[ℂ] M`, every `y ∈ M` decomposes as `y = ∑ a_i * x_i` with `‖a_i‖ ≤ C ‖y‖`.
   For any `t₀ ∈ spectrum ℝ h` with `t₀ > 0`, testing on the tent element `y = cfc f h ∈ A * h ⊆ M`
   (with `f(t₀) = 1`, `0 ≤ f ≤ 1`, `f = 0` on `(-∞, t₀/2]`) yields
   `y^2 = star y * y ≤ n C^2 h`, hence `1 = f(t₀)^2 ≤ n C^2 t₀`, so `t₀ ≥ (n C^2)⁻¹`.
3. **Support projection & minimal left ideal:** Using the spectral gap `δ = (n C^2)⁻¹ > 0`, the
   continuous functional calculus yields a projection `p = cfc χ h ∈ M` with `h * p = h`. Taking
   `k → ∞` in `(s * f_k(h)) * p = s * f_k(h)` gives `s * p = s` for all `s ∈ S`, hence `M = A * p`.
   Setting `q := 1 - p ≠ 0`, we have `M = {a | a * q = 0}` and `A * q` is a minimal left ideal
   (`IsAtom (Ideal.span {q})`).
4. **Socle = `⊤` & finite-dimensionality:** If the socle `Soc := sSup {L : Ideal A | IsAtom L}`
   were proper, it would lie in a maximal left ideal `M = A * (1 - q)`, forcing `q ∈ A * q ≤ Soc ≤ M`,
   contradicting `q * q = q ≠ 0`. Thus `1 ∈ Soc`, so `A` is a finite direct sum of minimal left
   ideals `L_i = A * e_i` with orthogonal idempotents `e_i`. By Gelfand–Mazur on each corner Banach
   division algebra `e_i A e_i`, `e_i A e_i = ℂ • e_i`, hence `dim_ℂ(e_i A e_j) ≤ 1` for all `i, j`,
   and therefore `Module.Finite ℂ A`.
-/

namespace OMA.P_dales_zelazko_blecher_kania

open scoped CStarAlgebra

private lemma isSelfAdjoint_algebraMap_real {A : Type} [CStarAlgebra A] (r : ℝ) :
    IsSelfAdjoint (algebraMap ℝ A r) := by
  rw [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one, show (r • (1 : A)) = ((r : ℂ) • (1 : A)) by
    exact (Complex.coe_smul r (1 : A)).symm, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

/-- Order monotonicity for real scalar multiples in a `StarOrderedRing` over `ℝ`. -/
private lemma algebraMap_le_algebraMap_of_le {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {r s : ℝ} (hrs : r ≤ s) :
    algebraMap ℝ A r ≤ algebraMap ℝ A s := by
  have hnn : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hsq : algebraMap ℝ A (s - r) =
      star (algebraMap ℝ A (Real.sqrt (s - r))) * algebraMap ℝ A (Real.sqrt (s - r)) := by
    rw [(isSelfAdjoint_algebraMap_real (A := A) (Real.sqrt (s - r))).star_eq,
      ← map_mul, Real.mul_self_sqrt hnn]
  have hdiff : 0 ≤ algebraMap ℝ A s - algebraMap ℝ A r := by
    rw [← map_sub, hsq]
    exact star_mul_self_nonneg _
  exact sub_nonneg.mp hdiff

/-- Nonnegative real scalar multiplication preserves `0 ≤ a` in a C*-algebra. -/
private lemma real_smul_nonneg {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : 0 ≤ a) :
    0 ≤ r • a := by
  have h1 : r • a = algebraMap ℝ A (Real.sqrt r) * a * algebraMap ℝ A (Real.sqrt r) := by
    calc
      r • a = algebraMap ℝ A r * a := Algebra.smul_def r a
      _ = (algebraMap ℝ A (Real.sqrt r) * algebraMap ℝ A (Real.sqrt r)) * a := by
        rw [← map_mul, Real.mul_self_sqrt hr]
      _ = algebraMap ℝ A (Real.sqrt r) * (algebraMap ℝ A (Real.sqrt r) * a) := mul_assoc _ _ _
      _ = algebraMap ℝ A (Real.sqrt r) * (a * algebraMap ℝ A (Real.sqrt r)) := by
        congr 1
        exact Algebra.commutes (Real.sqrt r) a
      _ = algebraMap ℝ A (Real.sqrt r) * a * algebraMap ℝ A (Real.sqrt r) := (mul_assoc _ _ _).symm
  rw [h1]
  exact (isSelfAdjoint_algebraMap_real (A := A) (Real.sqrt r)).conjugate_nonneg ha

/-- Algebraic C*-Cauchy–Schwarz inequality: `(∑ u_i)^* (∑ u_i) ≤ n • ∑ u_i^* u_i`. -/
private lemma star_sum_mul_sum_le {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} (u : Fin n → A) :
    (∑ i : Fin n, star (u i)) * (∑ j : Fin n, u j) ≤
      (n : ℝ) • ∑ i : Fin n, star (u i) * u i := by
  have hD_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (u i - u j) * (u i - u j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  have hD_eq : ∑ i : Fin n, ∑ j : Fin n, star (u i - u j) * (u i - u j) =
      (2 : ℝ) • ((n : ℝ) • ∑ i : Fin n, star (u i) * u i -
        (∑ i : Fin n, star (u i)) * (∑ j : Fin n, u j)) := by
    have hexp : ∀ i j : Fin n,
        star (u i - u j) * (u i - u j) =
        star (u i) * u i - star (u i) * u j - star (u j) * u i + star (u j) * u j := by
      intro i j
      rw [star_sub, sub_mul, mul_sub, mul_sub]
      abel
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ n, two_smul]
    abel
  have hhalf : 0 ≤ (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, star (u i - u j) * (u i - u j)) :=
    real_smul_nonneg (by norm_num) hD_nonneg
  rw [hD_eq, smul_smul] at hhalf
  norm_num at hhalf
  exact hhalf

/-- Norm-square operator bound: if `‖a‖ ≤ C`, then `star (a * x) * (a * x) ≤ C^2 • (star x * x)`. -/
private lemma star_mul_le_sq_smul {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a x : A} {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C) :
    star (a * x) * (a * x) ≤ (C ^ 2 : ℝ) • (star x * x) := by
  have hle1 : star a * a ≤ algebraMap ℝ A ‖star a * a‖ :=
    (IsSelfAdjoint.star_mul_self a).le_algebraMap_norm_self
  have hnorm : ‖star a * a‖ ≤ C ^ 2 := by
    rw [CStarRing.norm_star_mul_self, sq]
    exact mul_le_mul ha ha (norm_nonneg a) hC
  have hle2 : star a * a ≤ algebraMap ℝ A (C ^ 2) :=
    hle1.trans (algebraMap_le_algebraMap_of_le hnorm)
  have hconj := star_left_conjugate_le_conjugate hle2 x
  have hlhs : star x * (star a * a) * x = star (a * x) * (a * x) := by
    rw [star_mul]; simp only [mul_assoc]
  have hrhs : star x * algebraMap ℝ A (C ^ 2) * x = (C ^ 2 : ℝ) • (star x * x) := by
    rw [← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
  rwa [hlhs, hrhs] at hconj

/-- **Blecher–Kania Core Lemma**: Every finitely generated maximal left ideal `M` of a unital
C*-algebra `A` is generated by a projection `p ∈ M` (`M = A * p`), so `q = 1 - p` is a nonzero
projection with `M = {a | a * q = 0}` and `Ideal.span {q}` a minimal left ideal (`IsAtom`). -/
private lemma exists_atom_complement_of_maximal_fg {A : Type} [CStarAlgebra A]
    (M : Ideal A) (hM : M.IsMaximal) (hfg : M.FG) :
    ∃ q : A, q ≠ 0 ∧ q * q = q ∧ (∀ m ∈ M, m * q = 0) ∧ IsAtom (Ideal.span ({q} : Set A)) := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hM_closed : IsClosed (M : Set A) := hM.isClosed
  let Msub : Submodule ℂ A := M.restrictScalars ℂ
  have : CompleteSpace Msub := hM_closed.completeSpace_coe
  obtain ⟨S, hS⟩ := hfg
  have hS' : Ideal.span (S : Set A) = M := hS
  -- Handle empty S (M = ⊥, so q = 1)
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hMbot : M = ⊥ := by rw [← hS', hSempty, Finset.coe_empty, Ideal.span_empty]
    refine ⟨1, ?_, mul_one 1, fun m hm => by
      rw [hMbot] at hm
      rw [(Submodule.mem_bot A).mp hm, zero_mul], ?_⟩
    · intro h10
      apply hM.ne_top
      rw [Ideal.eq_top_iff_one, h10]
      exact M.zero_mem
    · refine ⟨?_, fun K hK => ?_⟩
      · intro htop_bot
        have h1 : (1 : A) ∈ (⊥ : Ideal A) := htop_bot ▸ Ideal.subset_span (Set.mem_singleton 1)
        apply hM.ne_top
        rw [Ideal.eq_top_iff_one, (Submodule.mem_bot A).mp h1]
        exact M.zero_mem
      · by_contra hKne
        have hKgt : M < K := by
          rw [hMbot]
          exact bot_lt_iff_ne_bot.mpr hKne
        have hKtop : K = ⊤ := hM.out.2 K hKgt
        exact hK.ne (by rw [hKtop, Ideal.span_singleton_one])
  -- Now S is nonempty: index S by Fin n
  let n : ℕ := S.card
  have hn : 0 < n := hSne.card_pos
  let x : Fin n → A := fun i => (S.equivFin.symm i : A)
  have hxM : ∀ i : Fin n, x i ∈ M := fun i => by
    rw [← hS']; exact Ideal.subset_span (S.equivFin.symm i).2
  -- Positive generator h := ∑ i, star (x i) * x i ∈ M
  let h : A := ∑ i : Fin n, star (x i) * x i
  have hhM : h ∈ M := Submodule.sum_mem M fun i _ => M.mul_mem_left _ (hxM i)
  have hh_nonneg : 0 ≤ h := Finset.sum_nonneg fun i _ => star_mul_self_nonneg (x i)
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh_nonneg
  have hspec_nn : ∀ t ∈ spectrum ℝ h, 0 ≤ t := fun t ht => spectrum_nonneg_of_nonneg hh_nonneg ht
  -- Open Mapping Theorem on Φ : (Fin n → A) →L[ℂ] Msub, a ↦ ∑ i, a i * x i
  let Φlin : (Fin n → A) →ₗ[ℂ] Msub :=
    { toFun := fun a => ⟨∑ i : Fin n, a i * x i, Submodule.sum_mem M fun i _ => M.mul_mem_left _ (hxM i)⟩
      map_add' := fun a b => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by ext; simp [Finset.smul_sum] }
  have hΦ_cont : Continuous Φlin := by
    apply Continuous.subtype_mk
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  let Φ : (Fin n → A) →L[ℂ] Msub := ⟨Φlin, hΦ_cont⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hy : (y : A) ∈ Ideal.span (S : Set A) := by rw [hS']; exact y.2
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, _, hfy⟩ := hy
    refine ⟨fun i => f (x i), ?_⟩
    ext
    change ∑ i : Fin n, f (x i) * x i = (y : A)
    rw [← hfy]
    simp only [smul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun s => f s * s)]
    exact Equiv.sum_comp S.equivFin.symm (fun s : S => f (s : A) * (s : A))
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
  -- Spectral gap: every positive t₀ ∈ spectrum ℝ h satisfies t₀ ≥ ((n : ℝ) * C ^ 2)⁻¹
  let δ : ℝ := ((n : ℝ) * C ^ 2)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  have hgap : ∀ t₀ ∈ spectrum ℝ h, t₀ = 0 ∨ δ ≤ t₀ := by
    intro t₀ ht₀
    have ht₀_nn : 0 ≤ t₀ := hspec_nn t₀ ht₀
    rcases ht₀_nn.eq_or_lt with rfl | ht₀_pos
    · exact Or.inl rfl
    · right
      -- Tent function f(t) = max 0 (1 - 2 * |t - t₀| / t₀), vanishes on (-∞, t₀ / 2], f(t₀) = 1
      let f : ℝ → ℝ := fun t => max 0 (1 - 2 * |t - t₀| / t₀)
      let g : ℝ → ℝ := fun t => f t / max t (t₀ / 2)
      have hf_cont : Continuous f := by fun_prop
      have hden_pos : ∀ t : ℝ, 0 < max t (t₀ / 2) := fun t => lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hg_cont : Continuous g := hf_cont.div (continuous_id.max continuous_const) fun t => (hden_pos t).ne'
      have hf_zero_le : ∀ t : ℝ, t ≤ t₀ / 2 → f t = 0 := by
        intro t ht
        dsimp only [f]
        rw [max_eq_left_iff]
        have habs : t₀ / 2 ≤ |t - t₀| := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hdiv : 1 ≤ 2 * |t - t₀| / t₀ := by
          rw [le_div_iff₀ ht₀_pos]
          linarith
        linarith
      have hgf : ∀ t : ℝ, g t * t = f t := by
        intro t
        by_cases hle : t ≤ t₀ / 2
        · simp [g, hf_zero_le t hle]
        · push_neg at hle
          have hmax : max t (t₀ / 2) = t := max_eq_left hle.le
          have htne : t ≠ 0 := by linarith
          dsimp only [g]
          rw [hmax, div_mul_cancel₀ _ htne]
      let y : A := cfc f h
      have hyM : y ∈ M := by
        have hy_eq : y = cfc g h * h := by
          dsimp only [y]
          have : cfc f h = cfc (fun t => g t * id t) h := cfc_congr fun t _ => (hgf t).symm
          rw [this, cfc_mul g id h hg_cont.continuousOn continuousOn_id, cfc_id ℝ h hh_sa]
        rw [hy_eq]
        exact M.mul_mem_left _ hhM
      have hy_norm : ‖y‖ ≤ 1 := by
        refine norm_cfc_le (by norm_num) fun t _ => ?_
        have h0 : 0 ≤ f t := le_max_left _ _
        have h1 : f t ≤ 1 := max_le (by norm_num) (by
          have : 0 ≤ 2 * |t - t₀| / t₀ := by positivity
          linarith)
        rw [Real.norm_of_nonneg h0]
        exact h1
      obtain ⟨a, ha_eq, ha_norm⟩ := hC ⟨y, hyM⟩
      have hy_sum : y = ∑ i : Fin n, a i * x i := (congrArg Subtype.val ha_eq).symm
      have ha_le : ∀ i : Fin n, ‖a i‖ ≤ C := fun i =>
        (norm_le_pi_norm a i).trans (ha_norm.trans (by
          calc C * ‖(⟨y, hyM⟩ : Msub)‖ = C * ‖y‖ := rfl
            _ ≤ C * 1 := mul_le_mul_of_nonneg_left hy_norm hCpos.le
            _ = C := mul_one C))
      -- C*-Cauchy–Schwarz: y * y = star y * y ≤ ((n : ℝ) * C ^ 2) • h
      have hy_sq_le : y * y ≤ ((n : ℝ) * C ^ 2) • h := by
        have hy_sa : star y = y := (IsSelfAdjoint.cfc (f := f) (a := h)).star_eq
        calc
          y * y = star y * y := by rw [hy_sa]
          _ = (∑ i : Fin n, star (a i * x i)) * (∑ j : Fin n, a j * x j) := by
            rw [hy_sum, star_sum]
          _ ≤ (n : ℝ) • ∑ i : Fin n, star (a i * x i) * (a i * x i) :=
            star_sum_mul_sum_le (fun i => a i * x i)
          _ ≤ (n : ℝ) • ∑ i : Fin n, (C ^ 2 : ℝ) • (star (x i) * x i) := by
            have hsum_le : ∑ i : Fin n, star (a i * x i) * (a i * x i) ≤
                ∑ i : Fin n, (C ^ 2 : ℝ) • (star (x i) * x i) :=
              Finset.sum_le_sum fun i _ => star_mul_le_sq_smul hCpos.le (ha_le i)
            have hdiff := real_smul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hsum_le)
            rw [smul_sub] at hdiff
            exact sub_nonneg.mp hdiff
          _ = ((n : ℝ) * C ^ 2) • h := by
            rw [← Finset.smul_sum, smul_smul]
      -- Translate operator inequality to spectrum ℝ h via cfc_le_iff
      have hcfc_le : cfc (fun t => f t * f t) h ≤ cfc (fun t => ((n : ℝ) * C ^ 2) * id t) h := by
        rw [cfc_mul f f h hf_cont.continuousOn hf_cont.continuousOn]
        rw [cfc_const_mul ((n : ℝ) * C ^ 2) id h continuousOn_id, cfc_id ℝ h hh_sa]
        exact hy_sq_le
      have hspec_le := (cfc_le_iff (fun t => f t * f t) (fun t => ((n : ℝ) * C ^ 2) * id t) h
        (hf_cont.mul hf_cont).continuousOn (continuous_const.mul continuous_id).continuousOn hh_sa).mp hcfc_le
      have hval := hspec_le t₀ ht₀
      have hft0 : f t₀ = 1 := by simp [f]
      rw [hft0, one_mul] at hval
      dsimp only [δ]
      exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr hval
  -- Support projection p = cfc χ h ∈ M with p * p = p, star p = p, h * p = h
  let χ : ℝ → ℝ := fun t => min 1 (max 0 (t / δ))
  let ψ : ℝ → ℝ := fun t => 1 / max t δ
  have hχ_cont : Continuous χ := by fun_prop
  have hψ_cont : Continuous ψ := continuous_const.div (continuous_id.max continuous_const) fun t =>
    (lt_of_lt_of_le hδpos (le_max_right t δ)).ne'
  have hχ_zero : χ 0 = 0 := by simp [χ]
  have hχ_ge : ∀ t : ℝ, δ ≤ t → χ t = 1 := by
    intro t ht
    dsimp only [χ]
    have h1 : 1 ≤ t / δ := (one_le_div hδpos).mpr ht
    rw [max_eq_right (by linarith), min_eq_left h1]
  let p : A := cfc χ h
  have hp_idem : p * p = p := by
    dsimp only [p]
    rw [← cfc_mul χ χ h hχ_cont.continuousOn hχ_cont.continuousOn]
    refine cfc_congr fun t ht => ?_
    rcases hgap t ht with rfl | hge
    · simp [hχ_zero]
    · simp [hχ_ge t hge]
  have hpM : p ∈ M := by
    have hp_eq : p = cfc ψ h * h := by
      calc
        p = cfc χ h := rfl
        _ = cfc (fun t => ψ t * id t) h := by
          refine cfc_congr fun t ht => ?_
          rcases hgap t ht with rfl | hge
          · simp [hχ_zero]
          · have hmax : max t δ = t := max_eq_left hge
            have htne : t ≠ 0 := by linarith
            simp [ψ, hmax, hχ_ge t hge, htne]
        _ = cfc ψ h * cfc id h := cfc_mul ψ id h hψ_cont.continuousOn continuousOn_id
        _ = cfc ψ h * h := by rw [cfc_id ℝ h hh_sa]
    rw [hp_eq]
    exact M.mul_mem_left _ hhM
  have hhp : h * p = h := by
    calc
      h * p = cfc id h * cfc χ h := by rw [cfc_id ℝ h hh_sa]
      _ = cfc (fun t => id t * χ t) h := (cfc_mul id χ h continuousOn_id hχ_cont.continuousOn).symm
      _ = cfc id h := by
        refine cfc_congr fun t ht => ?_
        rcases hgap t ht with rfl | hge
        · simp
        · simp [hχ_ge t hge]
      _ = h := cfc_id ℝ h hh_sa
  -- Show x i * p = x i for every generator x i using the rational approximate identity f_k(t) = k*t/(k*t+1)
  have hxp : ∀ i : Fin n, x i * p = x i := by
    intro i
    have htend : Filter.Tendsto (fun k : ℕ => x i * cfc (fun t : ℝ => ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) * t + 1)) h)
        Filter.atTop (nhds (x i)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (4 * ε ^ 2))
      refine ⟨K, fun k hk => ?_⟩
      let r : ℝ := (k : ℝ) + 1
      have hrpos : 0 < r := by positivity
      let fk : ℝ → ℝ := fun t => (r * t) / (r * t + 1)
      let uk : ℝ → ℝ := fun t => 1 / (r * t + 1)
      have hden_ne : ∀ t ∈ spectrum ℝ h, r * t + 1 ≠ 0 := fun t ht => by
        have := hspec_nn t ht; positivity
      have hfk_cont : ContinuousOn fk (spectrum ℝ h) :=
        (continuousOn_const.mul continuousOn_id).div
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hden_ne
      have huk_cont : ContinuousOn uk (spectrum ℝ h) :=
        continuousOn_const.div
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hden_ne
      have h1sub : (1 : A) - cfc fk h = cfc uk h := by
        rw [← cfc_one ℝ h hh_sa, ← cfc_sub (1 : ℝ → ℝ) fk h continuousOn_const hfk_cont]
        refine cfc_congr fun t ht => ?_
        have hd := hden_ne t ht
        dsimp only [Pi.one_apply, fk, uk]
        field_simp [hd]
        ring
      have hnorm_sq : ‖x i * cfc fk h - x i‖ ^ 2 ≤ 1 / (4 * r) := by
        have hsub_eq : x i * cfc fk h - x i = -(x i * cfc uk h) := by
          rw [← h1sub, mul_sub, mul_one]; abel
        rw [hsub_eq, norm_neg, sq, ← CStarRing.norm_star_mul_self]
        have hprod : star (x i * cfc uk h) * (x i * cfc uk h) =
            cfc uk h * (star (x i) * x i) * cfc uk h := by
          rw [star_mul, (IsSelfAdjoint.cfc (f := uk) (a := h)).star_eq]
          simp only [mul_assoc]
        rw [hprod]
        have hxi_le_h : star (x i) * x i ≤ h := by
          have := Finset.single_le_sum (f := fun j => star (x j) * x j)
            (fun j _ => star_mul_self_nonneg (x j)) (Finset.mem_univ i)
          exact this
        have hle_uhu : cfc uk h * (star (x i) * x i) * cfc uk h ≤ cfc uk h * h * cfc uk h :=
          (IsSelfAdjoint.cfc (f := uk) (a := h)).conjugate_le_conjugate hxi_le_h
        have hnn_lhs : 0 ≤ cfc uk h * (star (x i) * x i) * cfc uk h :=
          (IsSelfAdjoint.cfc (f := uk) (a := h)).conjugate_nonneg (star_mul_self_nonneg (x i))
        have hnorm_le := CStarAlgebra.norm_le_norm_of_nonneg_of_le hnn_lhs hle_uhu
        refine hnorm_le.trans ?_
        have huhu_eq : cfc uk h * h * cfc uk h = cfc (fun t => uk t * t * uk t) h := by
          calc
            cfc uk h * h * cfc uk h = (cfc uk h * cfc id h) * cfc uk h := by rw [cfc_id ℝ h hh_sa]
            _ = cfc (fun t => uk t * id t) h * cfc uk h := by
              rw [← cfc_mul uk id h huk_cont continuousOn_id]
            _ = cfc (fun t => uk t * t * uk t) h :=
              (cfc_mul (fun t => uk t * t) uk h (huk_cont.mul continuousOn_id) huk_cont).symm
        rw [huhu_eq]
        refine norm_cfc_le (by positivity) fun t ht => ?_
        have htnn : 0 ≤ t := hspec_nn t ht
        have hden : 0 < r * t + 1 := by positivity
        have hval_nn : 0 ≤ uk t * t * uk t := by dsimp only [uk]; positivity
        rw [Real.norm_of_nonneg hval_nn]
        dsimp only [uk]
        have hquad : 4 * r * t ≤ (r * t + 1) ^ 2 := by nlinarith [sq_nonneg (r * t - 1)]
        calc
          1 / (r * t + 1) * t * (1 / (r * t + 1)) = t / (r * t + 1) ^ 2 := by
            field_simp [hden.ne']
          _ ≤ 1 / (4 * r) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
      rw [dist_eq_norm]
      have hr_gt : 1 / (4 * ε ^ 2) < r := by
        have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        dsimp only [r]
        linarith
      have hsq_lt : ‖x i * cfc fk h - x i‖ ^ 2 < ε ^ 2 := by
        refine hnorm_sq.trans_lt ?_
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε ^ 2)).mp hr_gt
        linarith
      nlinarith [norm_nonneg (x i * cfc fk h - x i)]
    -- Every term x i * cfc fk h lies in A * h, hence is fixed by right multiplication by p!
    have hfix : ∀ k : ℕ,
        (x i * cfc (fun t : ℝ => ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) * t + 1)) h) * p =
        x i * cfc (fun t : ℝ => ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) * t + 1)) h := by
      intro k
      let r : ℝ := (k : ℝ) + 1
      have hden_ne : ∀ t ∈ spectrum ℝ h, r * t + 1 ≠ 0 := fun t ht => by
        have := hspec_nn t ht; positivity
      let gk : ℝ → ℝ := fun t => r / (r * t + 1)
      have hgk_cont : ContinuousOn gk (spectrum ℝ h) :=
        continuousOn_const.div
          ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hden_ne
      have hfac : cfc (fun t : ℝ => (r * t) / (r * t + 1)) h = cfc gk h * h := by
        calc
          cfc (fun t : ℝ => (r * t) / (r * t + 1)) h
              = cfc (fun t : ℝ => gk t * id t) h := cfc_congr fun t _ => by dsimp only [gk, id]; ring
          _ = cfc gk h * cfc id h := cfc_mul gk id h hgk_cont continuousOn_id
          _ = cfc gk h * h := by rw [cfc_id ℝ h hh_sa]
      change (x i * cfc (fun t : ℝ => (r * t) / (r * t + 1)) h) * p =
        x i * cfc (fun t : ℝ => (r * t) / (r * t + 1)) h
      rw [hfac, mul_assoc, mul_assoc, hhp]
    have htend_p : Filter.Tendsto (fun k : ℕ =>
        (x i * cfc (fun t : ℝ => ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) * t + 1)) h) * p)
        Filter.atTop (nhds (x i * p)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp htend
    have htend_same : Filter.Tendsto (fun k : ℕ =>
        (x i * cfc (fun t : ℝ => ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) * t + 1)) h) * p)
        Filter.atTop (nhds (x i)) := by
      simpa only [hfix] using htend
    exact tendsto_nhds_unique htend_p htend_same
  -- Therefore m * p = m for every m ∈ M!
  have hmp : ∀ m ∈ M, m * p = m := by
    intro m hm
    have hm' : m ∈ Ideal.span (S : Set A) := by rw [hS']; exact hm
    let Q : Ideal A :=
      { carrier := {a : A | a * p = a}
        add_mem' := fun {a b} ha hb => by change (a + b) * p = a + b; rw [add_mul, ha, hb]
        zero_mem' := zero_mul p
        smul_mem' := fun c {a} ha => by change (c * a) * p = c * a; rw [mul_assoc, ha] }
    have hSQ : Ideal.span (S : Set A) ≤ Q := by
      rw [Ideal.span_le]
      intro s hs
      have hsx : s = x (S.equivFin ⟨s, hs⟩) := by simp [x]
      change s * p = s
      rw [hsx]
      exact hxp _
    exact hSQ hm'
  -- Set q := 1 - p
  let q : A := 1 - p
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hp1 : p = 1 := (sub_eq_zero.mp hq0).symm
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one, ← hp1]
    exact hpM
  have hq_idem : q * q = q := by
    dsimp only [q]
    rw [sub_mul, one_mul, mul_sub, mul_one, hp_idem]
    abel
  have hmq : ∀ m ∈ M, m * q = 0 := fun m hm => by
    dsimp only [q]
    rw [mul_sub, mul_one, hmp m hm, sub_self]
  -- Prove Ideal.span {q} is an atom
  have hq_atom : IsAtom (Ideal.span ({q} : Set A)) := by
    refine ⟨?_, fun K hK => ?_⟩
    · intro hbot
      have hq0 : q ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span (Set.mem_singleton q)
      exact hq_ne ((Submodule.mem_bot A).mp hq0)
    · by_contra hKne
      have hK_ne_bot : ∃ z ∈ K, z ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hKne
        exact eq_bot_iff.mpr fun z hz => (Submodule.mem_bot A).mpr (hall z hz)
      obtain ⟨z, hzK, hz_ne⟩ := hK_ne_bot
      have hz_span : z ∈ Ideal.span ({q} : Set A) := hK.le hzK
      rw [Submodule.mem_span_singleton] at hz_span
      obtain ⟨c, rfl⟩ := hz_span
      have hzq : (c • q) * q = c • q := by
        change (c * q) * q = c * q
        rw [mul_assoc, hq_idem]
      have hz_notM : c • q ∉ M := by
        intro hmem
        have := hmq (c • q) hmem
        rw [hzq] at this
        exact hz_ne this
      have hMsup : M < M ⊔ Ideal.span ({c • q} : Set A) :=
        lt_of_le_of_ne le_sup_left fun heq =>
          hz_notM (heq.symm ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have htop' : M ⊔ Ideal.span ({c • q} : Set A) = ⊤ := hM.out.2 _ hMsup
      have h1 : (1 : A) ∈ M ⊔ Ideal.span ({c • q} : Set A) := htop' ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨m, hmM, v, hv, hmv⟩ := h1
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨b, rfl⟩ := hv
      have hq_eq : q = b * (c • q) := by
        have hmul := congrArg (· * q) hmv
        rw [one_mul, add_mul, hmq m hmM, zero_add] at hmul
        change (b * (c • q)) * q = q at hmul
        rw [mul_assoc, hzq] at hmul
        exact hmul.symm
      have hqK : q ∈ K := by
        rw [hq_eq]
        exact K.mul_mem_left b hzK
      exact hK.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hqK))
  exact ⟨q, hq_ne, hq_idem, hmq, hq_atom⟩

/-- Corner algebra `e A e` for a nonzero idempotent `e` in a unital complex Banach algebra. -/
private structure Corner {A : Type} [Mul A] (e : A) where
  val : A
  left_eq : e * val = val
  right_eq : val * e = val

private lemma Corner.ext {A : Type} [Mul A] {e : A} {a b : Corner e} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private lemma corner_gelfand_mazur {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {e : A} (he_ne : e ≠ 0) (he_idem : e * e = e)
    (hdiv : ∀ x : A, e * x = x → x * e = x → x ≠ 0 → ∃ y : A, e * y = y ∧ y * e = y ∧ y * x = e)
    (x : A) (hl : e * x = x) (hr : x * e = x) :
    ∃ z : ℂ, x = z • e := by
  letI : Ring (Corner e) :=
    { add := fun a b => ⟨a.val + b.val, by rw [mul_add, a.left_eq, b.left_eq],
        by rw [add_mul, a.right_eq, b.right_eq]⟩
      zero := ⟨0, mul_zero e, zero_mul e⟩
      neg := fun a => ⟨-a.val, by rw [mul_neg, a.left_eq], by rw [neg_mul, a.right_eq]⟩
      mul := fun a b => ⟨a.val * b.val, by rw [← mul_assoc, a.left_eq], by rw [mul_assoc, b.right_eq]⟩
      one := ⟨e, he_idem, he_idem⟩
      add_assoc := fun a b c => Corner.ext (add_assoc a.val b.val c.val)
      zero_add := fun a => Corner.ext (zero_add a.val)
      add_zero := fun a => Corner.ext (add_zero a.val)
      nsmul := fun n a => ⟨n • a.val, by rw [mul_smul_comm, a.left_eq], by rw [smul_mul_assoc, a.right_eq]⟩
      nsmul_zero := fun a => Corner.ext (zero_nsmul a.val)
      nsmul_succ := fun n a => Corner.ext (succ_nsmul a.val n)
      zsmul := fun z a => ⟨z • a.val, by rw [mul_smul_comm, a.left_eq], by rw [smul_mul_assoc, a.right_eq]⟩
      zsmul_zero' := fun a => Corner.ext (zero_zsmul a.val)
      zsmul_succ' := fun n a => Corner.ext (by
        change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
        push_cast; rw [add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Corner.ext (by
        change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
        rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl)
      neg_add_cancel := fun a => Corner.ext (neg_add_cancel a.val)
      add_comm := fun a b => Corner.ext (add_comm a.val b.val)
      mul_assoc := fun a b c => Corner.ext (mul_assoc a.val b.val c.val)
      one_mul := fun a => Corner.ext a.left_eq
      mul_one := fun a => Corner.ext a.right_eq
      left_distrib := fun a b c => Corner.ext (mul_add a.val b.val c.val)
      right_distrib := fun a b c => Corner.ext (add_mul a.val b.val c.val)
      zero_mul := fun a => Corner.ext (zero_mul a.val)
      mul_zero := fun a => Corner.ext (mul_zero a.val) }
  letI : NormedRing (Corner e) :=
    { (inferInstance : Ring (Corner e)) with
      norm := fun a => ‖a.val‖
      dist := fun a b => ‖a.val - b.val‖
      dist_self := fun a => by simp
      dist_comm := fun a b => norm_sub_rev a.val b.val
      dist_triangle := fun a b c => norm_sub_le_norm_sub_add_norm_sub a.val b.val c.val
      eq_of_dist_eq_zero := fun {a b} h => Corner.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
      dist_eq := fun a b => by
        change ‖a.val - b.val‖ = ‖-a.val + b.val‖
        rw [← neg_sub, norm_neg, neg_add_eq_sub]
      norm_mul_le := fun a b => norm_mul_le a.val b.val }
  letI : Algebra ℂ (Corner e) :=
    { algebraMap :=
        { toFun := fun z => ⟨z • e, by rw [mul_smul_comm, he_idem], by rw [smul_mul_assoc, he_idem]⟩
          map_one' := Corner.ext (one_smul ℂ e)
          map_mul' := fun z w => Corner.ext (by
            change (z * w) • e = (z • e) * (w • e)
            rw [smul_mul_smul_comm, he_idem])
          map_zero' := Corner.ext (zero_smul ℂ e)
          map_add' := fun z w => Corner.ext (add_smul z w e) }
      smul := fun z a => ⟨z • a.val, by rw [mul_smul_comm, a.left_eq], by rw [smul_mul_assoc, a.right_eq]⟩
      commutes' := fun z a => Corner.ext (by
        change (z • e) * a.val = a.val * (z • e)
        rw [smul_mul_assoc, mul_smul_comm, a.left_eq, a.right_eq])
      smul_def' := fun z a => Corner.ext (by
        change z • a.val = (z • e) * a.val
        rw [smul_mul_assoc, a.left_eq]) }
  letI : NormedAlgebra ℂ (Corner e) :=
    { (inferInstance : Algebra ℂ (Corner e)) with
      norm_smul_le := fun z a => norm_smul_le z a.val }
  haveI : Nontrivial (Corner e) := ⟨⟨1, 0, fun h => he_ne (congrArg Corner.val h)⟩⟩
  have : CompleteSpace (Corner e) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    have huA : CauchySeq (fun n => (u n).val) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by
        have h := hN m hm n hn
        change ‖(u m).val - (u n).val‖ < ε at h
        rwa [dist_eq_norm]⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete huA
    have hL_left : e * L = L := by
      have h1 : Filter.Tendsto (fun n => e * (u n).val) Filter.atTop (nhds (e * L)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp hL
      have h2 : Filter.Tendsto (fun n => e * (u n).val) Filter.atTop (nhds L) :=
        hL.congr fun n => ((u n).left_eq).symm
      exact tendsto_nhds_unique h1 h2
    have hL_right : L * e = L := by
      have h1 : Filter.Tendsto (fun n => (u n).val * e) Filter.atTop (nhds (L * e)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.comp hL
      have h2 : Filter.Tendsto (fun n => (u n).val * e) Filter.atTop (nhds L) :=
        hL.congr fun n => ((u n).right_eq).symm
      exact tendsto_nhds_unique h1 h2
    refine ⟨⟨L, hL_left, hL_right⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hL ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    exact ⟨N, fun n hn => by
      have h := hN n hn
      rw [dist_eq_norm] at h
      exact h⟩
  -- Every nonzero element of Corner e is a two-sided unit!
  have hunit_of_ne_zero : ∀ a : Corner e, a ≠ 0 → IsUnit a := by
    intro a ha
    have ha_val : a.val ≠ 0 := fun h0 => ha (Corner.ext h0)
    obtain ⟨y, hyl, hyr, hyx⟩ := hdiv a.val a.left_eq a.right_eq ha_val
    let b : Corner e := ⟨y, hyl, hyr⟩
    have hba : b * a = 1 := Corner.ext hyx
    have hb_ne : b.val ≠ 0 := fun h0 => he_ne (by
      rw [← hyx]
      change b.val * a.val = 0
      rw [h0, zero_mul])
    obtain ⟨w, hwl, hwr, hwb⟩ := hdiv b.val b.left_eq b.right_eq hb_ne
    let c : Corner e := ⟨w, hwl, hwr⟩
    have hcb : c * b = 1 := Corner.ext hwb
    have hca : c = a := by
      calc c = c * 1 := (mul_one c).symm
        _ = c * (b * a) := by rw [hba]
        _ = (c * b) * a := (mul_assoc c b a).symm
        _ = 1 * a := by rw [hcb]
        _ = a := one_mul a
    have hab : a * b = 1 := by rwa [hca] at hcb
    exact ⟨⟨a, b, hab, hba⟩, rfl⟩
  -- Apply spectrum.nonempty to x' : Corner e!
  let x' : Corner e := ⟨x, hl, hr⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty x'
  have hnotu : ¬ IsUnit (algebraMap ℂ (Corner e) z - x') := spectrum.mem_iff.mp hz
  have hzero : algebraMap ℂ (Corner e) z - x' = 0 := by
    by_contra hne
    exact hnotu (hunit_of_ne_zero _ hne)
  have heq : x' = algebraMap ℂ (Corner e) z := (sub_eq_zero.mp hzero).symm
  exact ⟨z, congrArg Corner.val heq⟩

end OMA.P_dales_zelazko_blecher_kania

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1.H1 := by
  classical
  intro A _ hDZ
  -- Step 1: The socle `Soc := sSup {L : Ideal A | IsAtom L}` equals `⊤`!
  let Atoms : Set (Ideal A) := {L : Ideal A | IsAtom L}
  let Soc : Ideal A := sSup Atoms
  have hSoc_top : Soc = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hSocM⟩ := Ideal.exists_le_maximal Soc hne
    obtain ⟨q, hq_ne, hq_idem, hmq, hq_atom⟩ :=
      OMA.P_dales_zelazko_blecher_kania.exists_atom_complement_of_maximal_fg M hM (hDZ M hM)
    have hq_in_Soc : Ideal.span ({q} : Set A) ≤ Soc := le_sSup hq_atom
    have hqM : q ∈ M := hSocM (hq_in_Soc (Ideal.subset_span (Set.mem_singleton q)))
    have := hmq q hqM
    rw [hq_idem] at this
    exact hq_ne this
  -- Step 2: Since `1 ∈ Soc`, finitely many atoms span `⊤`!
  have h1_mem : (1 : A) ∈ sSup Atoms := by
    change (1 : A) ∈ Soc
    rw [hSoc_top]
    exact Submodule.mem_top
  -- Extract a finite finset of atoms whose sup contains `1`
  have hex_fin : ∃ F : Finset (Ideal A), (∀ L ∈ F, IsAtom L) ∧ ⨆ L ∈ F, L = ⊤ := by
    have hspan_eq : sSup Atoms = ⨆ L : Atoms, (L : Ideal A) := by
      rw [sSup_eq_iSup']
    rw [hspan_eq, Submodule.mem_iSup_iff_exists_finset] at h1_mem
    obtain ⟨s, hs1⟩ := h1_mem
    refine ⟨s.image Subtype.val, ?_, ?_⟩
    · intro L hL
      rw [Finset.mem_image] at hL
      obtain ⟨⟨L', hL'⟩, _, rfl⟩ := hL
      exact hL'
    · rw [Ideal.eq_top_iff_one]
      have hle : (⨆ L ∈ s, (L : Ideal A)) ≤ ⨆ L ∈ s.image Subtype.val, L := by
        refine iSup₂_le fun L hLs => ?_
        exact le_iSup₂_of_le (L : Ideal A) (Finset.mem_image_of_mem Subtype.val hLs) le_rfl
      exact hle hs1
  -- Step 3: Minimize `F.card` among finsets of atoms with `⨆ L ∈ F, L = ⊤`!
  let P : ℕ → Prop := fun k => ∃ F : Finset (Ideal A), F.card = k ∧ (∀ L ∈ F, IsAtom L) ∧ ⨆ L ∈ F, L = ⊤
  have hP_ex : ∃ k, P k := by
    obtain ⟨F, hFat, hFtop⟩ := hex_fin
    exact ⟨F.card, F, rfl, hFat, hFtop⟩
  let k₀ := Nat.find hP_ex
  obtain ⟨F, hFcard, hFatoms, hFtop⟩ := Nat.find_spec hP_ex
  have hF_min : ∀ L ∈ F, ⨆ K ∈ F.erase L, K ≠ ⊤ := by
    intro L hLF htop'
    have hlt : (F.erase L).card < k₀ := by
      dsimp only [k₀]
      rw [← hFcard]
      exact Finset.card_erase_lt_of_mem hLF
    exact Nat.find_min hP_ex hlt ⟨F.erase L, rfl, fun K hK => hFatoms K (Finset.mem_of_mem_erase hK), htop'⟩
  -- For each L ∈ F, L ⊓ (⨆ K ∈ F.erase L, K) = ⊥!
  have hF_disj : ∀ L ∈ F, L ⊓ (⨆ K ∈ F.erase L, K) = ⊥ := by
    intro L hLF
    have hL_atom := hFatoms L hLF
    rcases hL_atom.le_iff.mp inf_le_left with hbot | heq
    · exact hbot
    · exfalso
      have hLle : L ≤ ⨆ K ∈ F.erase L, K := le_trans heq.symm.le inf_le_right
      apply hF_min L hLF
      rw [eq_top_iff, ← hFtop]
      refine iSup₂_le fun K hKF => ?_
      by_cases hKL : K = L
      · exact hKL ▸ hLle
      · exact le_iSup₂_of_le K (Finset.mem_erase.mpr ⟨hKL, hKF⟩) le_rfl
  -- Step 4: Decompose `1 = ∑ L ∈ F, e L` with `e L ∈ L`, obtaining orthogonal minimal idempotents!
  have h1F : (1 : A) ∈ ⨆ L : F, (L : Ideal A) := by
    have : (⨆ L : F, (L : Ideal A)) = ⨆ L ∈ F, L := by
      rw [iSup_subtype]
    rw [this, hFtop]
    exact Submodule.mem_top
  rw [Submodule.mem_iSup_iff_exists_dfinsupp] at h1F
  obtain ⟨g, hg⟩ := h1F
  let e : F → A := fun i => (g i : A)
  have he_mem : ∀ i : F, e i ∈ (i : Ideal A) := fun i => (g i).2
  have he_sum : ∑ i : F, e i = 1 := by
    rw [← hg, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp [e, DFinsupp.notMem_support_iff.mp hi]).symm
  have he_orth : ∀ i j : F, i ≠ j → e i * e j = 0 := by
    intro i j hij
    -- Multiply `∑ k, e k = 1` on the left by `e i`
    have hmul : ∑ k : F, e i * e k = e i := by
      rw [← Finset.mul_sum, he_sum, mul_one]
    have hmem_j : e i * e j ∈ (j : Ideal A) := (j : Ideal A).mul_mem_left (e i) (he_mem j)
    have hmem_rest : e i * e j ∈ ⨆ K ∈ F.erase (j : Ideal A), K := by
      have heq : e i * e j = e i - ∑ k ∈ Finset.univ.erase j, e i * e k := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k : F => e i * e k) (Finset.mem_univ j)
        rw [hmul] at hsplit
        exact eq_sub_of_add_eq hsplit
      rw [heq]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun k hk => ?_)
      · have hle : (i : Ideal A) ≤ ⨆ K ∈ F.erase (j : Ideal A), K :=
          le_iSup₂_of_le (i : Ideal A) (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hij, i.2⟩) le_rfl
        exact hle (he_mem i)
      · have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hle : (k : Ideal A) ≤ ⨆ K ∈ F.erase (j : Ideal A), K :=
          le_iSup₂_of_le (k : Ideal A) (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hkj, k.2⟩) le_rfl
        exact hle ((k : Ideal A).mul_mem_left (e i) (he_mem k))
    have hinf : e i * e j ∈ (j : Ideal A) ⊓ (⨆ K ∈ F.erase (j : Ideal A), K) := ⟨hmem_j, hmem_rest⟩
    rw [hF_disj (j : Ideal A) j.2] at hinf
    exact (Submodule.mem_bot A).mp hinf
  have he_idem : ∀ i : F, e i * e i = e i := by
    intro i
    have hmul : ∑ k : F, e i * e k = e i := by
      rw [← Finset.mul_sum, he_sum, mul_one]
    calc
      e i * e i = ∑ k : F, e i * e k :=
        (Finset.sum_eq_single i (fun k _ hki => he_orth i k hki.symm)
          (fun h => absurd (Finset.mem_univ i) h)).symm
      _ = e i := hmul
  have he_ne : ∀ i : F, e i ≠ 0 := by
    intro i h0
    apply hF_min (i : Ideal A) i.2
    rw [Ideal.eq_top_iff_one, ← he_sum]
    have : ∑ k : F, e k = ∑ k ∈ Finset.univ.erase i, e k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, zero_add]
    rw [this]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hle : (k : Ideal A) ≤ ⨆ K ∈ F.erase (i : Ideal A), K :=
      le_iSup₂_of_le (k : Ideal A) (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hki, k.2⟩) le_rfl
    exact hle (he_mem k)
  -- Each atom L = Ideal.span {e i}
  have hL_span : ∀ i : F, Ideal.span ({e i} : Set A) = (i : Ideal A) := by
    intro i
    have hle : Ideal.span ({e i} : Set A) ≤ (i : Ideal A) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (he_mem i))
    rcases (hFatoms (i : Ideal A) i.2).le_iff.mp hle with hbot | heq
    · exfalso
      exact he_ne i ((Submodule.mem_bot A).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton (e i))))
    · exact heq
  -- Step 5: Every corner e i A e i is 1-dimensional over ℂ via Gelfand–Mazur!
  have hcorner_1d : ∀ i : F, ∀ x : A, e i * x = x → x * e i = x → ∃ z : ℂ, x = z • e i := by
    intro i x hl hr
    refine OMA.P_dales_zelazko_blecher_kania.corner_gelfand_mazur (he_ne i) (he_idem i) ?_ x hl hr
    intro y hyl hyr hy_ne
    have hy_in : y ∈ (i : Ideal A) := by
      rw [← hL_span i, Submodule.mem_span_singleton]
      exact ⟨y, hyr⟩
    have hspan_le : Ideal.span ({y} : Set A) ≤ (i : Ideal A) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy_in)
    have hspan_eq : Ideal.span ({y} : Set A) = (i : Ideal A) := by
      rcases (hFatoms (i : Ideal A) i.2).le_iff.mp hspan_le with hbot | heq
      · exfalso; exact hy_ne ((Submodule.mem_bot A).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton y)))
      · exact heq
    have hei_in : e i ∈ Ideal.span ({y} : Set A) := hspan_eq ▸ he_mem i
    rw [Submodule.mem_span_singleton] at hei_in
    obtain ⟨b, hb⟩ := hei_in
    refine ⟨e i * b * e i, ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, he_idem]
    · rw [mul_assoc, he_idem]
    · calc
        (e i * b * e i) * y = e i * b * (e i * y) := by rw [mul_assoc]
        _ = e i * (b * y) := by rw [hyl, mul_assoc]
        _ = e i * e i := by rw [show b * y = e i from hb]
        _ = e i := he_idem i
  -- Step 6: Every Pierce piece e i A e j is at most 1-dimensional over ℂ!
  have hpierce_1d : ∀ i j : F, ∃ u : A, ∀ a : A, ∃ z : ℂ, e i * a * e j = z • u := by
    intro i j
    by_cases hzero : ∀ a : A, e i * a * e j = 0
    · exact ⟨0, fun a => ⟨0, by simp [hzero a]⟩⟩
    · push_neg at hzero
      obtain ⟨a₀, ha₀_ne⟩ := hzero
      let u : A := e i * a₀ * e j
      have hu_in : u ∈ (j : Ideal A) := by
        rw [← hL_span j, Submodule.mem_span_singleton]
        exact ⟨e i * a₀, rfl⟩
      have hspan_eq : Ideal.span ({u} : Set A) = (j : Ideal A) := by
        rcases (hFatoms (j : Ideal A) j.2).le_iff.mp
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_in)) with hbot | heq
        · exfalso; exact ha₀_ne ((Submodule.mem_bot A).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton u)))
        · exact heq
      have hej_in : e j ∈ Ideal.span ({u} : Set A) := hspan_eq ▸ he_mem j
      rw [Submodule.mem_span_singleton] at hej_in
      obtain ⟨b, hb⟩ := hej_in
      let v : A := e j * b * e i
      have hvu : v * u = e j := by
        have hiu : e i * u = u := by dsimp only [u]; rw [← mul_assoc, ← mul_assoc, he_idem]
        calc
          v * u = e j * b * (e i * u) := by dsimp only [v]; rw [mul_assoc]
          _ = e j * (b * u) := by rw [hiu, mul_assoc]
          _ = e j * e j := by rw [show b * u = e j from hb]
          _ = e j := he_idem j
      refine ⟨u, fun a => ?_⟩
      let w : A := e i * a * e j
      have hwv_l : e i * (w * v) = w * v := by
        dsimp only [w]; simp only [← mul_assoc, he_idem]
      have hwv_r : (w * v) * e i = w * v := by
        dsimp only [v]; simp only [mul_assoc, he_idem]
      obtain ⟨z, hz⟩ := hcorner_1d i (w * v) hwv_l hwv_r
      refine ⟨z, ?_⟩
      have hiu : e i * u = u := by dsimp only [u]; rw [← mul_assoc, ← mul_assoc, he_idem]
      calc
        e i * a * e j = w := rfl
        _ = w * e j := by simp only [w, mul_assoc, he_idem]
        _ = w * (v * u) := by rw [hvu]
        _ = (w * v) * u := (mul_assoc w v u).symm
        _ = (z • e i) * u := by rw [hz]
        _ = z • (e i * u) := smul_mul_assoc z (e i) u
        _ = z • u := by rw [hiu]
  choose u hu using hpierce_1d
  -- Step 7: Show `A` is spanned over `ℂ` by the finite set `{u i j | i, j ∈ F}`!
  rw [Module.finite_def]
  let genSet : Finset A := (Finset.univ : Finset (F × F)).image (fun p => u p.1 p.2)
  refine ⟨genSet, ?_⟩
  rw [eq_top_iff]
  intro a _
  have ha_decomp : a = ∑ i : F, ∑ j : F, e i * a * e j := by
    calc
      a = 1 * a * 1 := by rw [one_mul, mul_one]
      _ = (∑ i : F, e i) * a * (∑ j : F, e j) := by rw [he_sum]
      _ = ∑ i : F, ∑ j : F, e i * a * e j := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
  rw [ha_decomp]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨z, hz⟩ := hu i j a
  rw [hz]
  refine Submodule.smul_mem _ z (Submodule.subset_span ?_)
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

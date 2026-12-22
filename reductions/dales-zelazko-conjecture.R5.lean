import OMAStatements.S_dales_zelazko_conjecture
import Mathlib
namespace P_dzc
open Topology Metric
lemma isClosed_of_closure_fg {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (I : Ideal A) (hfg : (Submodule.topologicalClosure I).FG) :
    IsClosed (I : Set A) := by
  classical
  let K : Ideal A := Submodule.topologicalClosure I
  have hK_closed : IsClosed (K : Set A) := isClosed_closure
  let Ksub : Submodule ℂ A := K.restrictScalars ℂ
  haveI : CompleteSpace Ksub := hK_closed.completeSpace_coe
  obtain ⟨S, hS⟩ := hfg
  have hS' : Ideal.span (S : Set A) = K := hS
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    have hKbot : K = ⊥ := by rw [← hS', hSempty, Finset.coe_empty, Ideal.span_empty]
    have hIbot : I = ⊥ := le_bot_iff.mp ((Submodule.le_topologicalClosure I).trans hKbot.le)
    rw [hIbot]
    exact isClosed_singleton
  let n : ℕ := S.card
  have hn : 0 < n := hSne.card_pos
  let a : Fin n → A := fun i => (S.equivFin.symm i : A)
  have haK : ∀ i : Fin n, a i ∈ K := fun i => by
    rw [← hS']; exact Ideal.subset_span (S.equivFin.symm i).2
  let Φlin : (Fin n → A) →ₗ[ℂ] Ksub :=
    { toFun := fun x => ⟨∑ i : Fin n, x i * a i, Submodule.sum_mem K fun i _ => K.mul_mem_left _ (haK i)⟩
      map_add' := fun x y => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext; simp [Finset.smul_sum] }
  have hΦ_cont : Continuous Φlin := by
    apply Continuous.subtype_mk
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).mul continuous_const
  let Φ : (Fin n → A) →L[ℂ] Ksub := ⟨Φlin, hΦ_cont⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hy : (y : A) ∈ Ideal.span (S : Set A) := by
      rw [hS']; exact y.2
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, _, hfy⟩ := hy
    refine ⟨fun i => f (a i), ?_⟩
    ext
    change ∑ i : Fin n, f (a i) * a i = (y : A)
    rw [← hfy]
    simp only [smul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun s => f s * s)]
    exact (Equiv.sum_comp S.equivFin.symm (fun s : S => f (s : A) * (s : A)))
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
  let δ : ℝ := (2 * (n : ℝ) * C)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by positivity)
  have happrox : ∀ i : Fin n, ∃ b : A, b ∈ I ∧ ‖a i - b‖ < δ := by
    intro i
    have hi : a i ∈ closure (I : Set A) := haK i
    obtain ⟨b, hbI, hdist⟩ := Metric.mem_closure_iff.mp hi δ hδpos
    exact ⟨b, hbI, by simpa [dist_eq_norm] using hdist⟩
  choose b hbI hbnorm using happrox
  have hrow : ∀ i : Fin n, ∃ r : Fin n → A,
      a i - b i = ∑ j : Fin n, r j * a j ∧ ∀ j : Fin n, ‖r j‖ < (2 * (n : ℝ))⁻¹ := by
    intro i
    have hmem : a i - b i ∈ K := K.sub_mem (haK i) (Submodule.le_topologicalClosure I (hbI i))
    obtain ⟨r, hr, hrnorm⟩ := hC ⟨a i - b i, hmem⟩
    refine ⟨r, (congrArg Subtype.val hr).symm, fun j => ?_⟩
    calc
      ‖r j‖ ≤ ‖r‖ := norm_le_pi_norm r j
      _ ≤ C * ‖a i - b i‖ := hrnorm
      _ < C * δ := mul_lt_mul_of_pos_left (hbnorm i) hCpos
      _ = (2 * (n : ℝ))⁻¹ := by
        dsimp only [δ]
        field_simp [hCpos.ne', (Nat.cast_pos.mpr hn).ne']
  choose X hXeq hXnorm using hrow
  let Xm : Matrix (Fin n) (Fin n) A := Matrix.of X
  have hX_pow_entry : ∀ (k : ℕ) (i j : Fin n),
      ‖(Xm ^ (k + 1)) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    letI : NormedRing (Matrix (Fin n) (Fin n) A) := Matrix.linftyOpNormedRing
    have hX_norm_le : ‖Xm‖ ≤ (1 / 2 : ℝ) := by
      rw [Matrix.linfty_opNorm_def]
      rw [show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      have hsum : ∑ j : Fin n, ‖X i j‖ ≤ (1 / 2 : ℝ) := by
        calc
          ∑ j : Fin n, ‖X i j‖ ≤ ∑ _j : Fin n, (2 * (n : ℝ))⁻¹ :=
            Finset.sum_le_sum fun j _ => (hXnorm i j).le
          _ = (n : ℝ) * (2 * (n : ℝ))⁻¹ := by simp [n]
          _ = 1 / 2 := by field_simp [(Nat.cast_pos.mpr hn).ne']
      rw [← NNReal.coe_le_coe]
      simpa [Xm, NNReal.coe_sum] using hsum
    intro k i j
    have hrow_sum : ∀ m : ℕ, ‖Xm ^ (m + 1)‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simpa using hX_norm_le
      | succ m ih =>
        calc
          ‖Xm ^ (m + 2)‖ = ‖Xm ^ (m + 1) * Xm‖ := by rw [pow_succ]
          _ ≤ ‖Xm ^ (m + 1)‖ * ‖Xm‖ := norm_mul_le _ _
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) :=
            mul_le_mul ih hX_norm_le (norm_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m + 2) := by ring
    have hentry : ‖(Xm ^ (k + 1)) i j‖ ≤ ‖Xm ^ (k + 1)‖ := by
      refine (Finset.single_le_sum (f := fun c => ‖(Xm ^ (k + 1)) i c‖)
        (fun c _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_
      rw [Matrix.linfty_opNorm_def]
      have hsup : ((∑ c, ‖(Xm ^ (k + 1)) i c‖₊ : NNReal) : ℝ) ≤
          ((Finset.univ.sup fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup
          (f := fun r => ∑ c, ‖(Xm ^ (k + 1)) r c‖₊) (Finset.mem_univ i)
      simpa [NNReal.coe_sum] using hsup
    exact hentry.trans (hrow_sum k)
  have hsumm : ∀ i j : Fin n, Summable (fun k : ℕ => (Xm ^ k) i j) := by
    intro i j
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded (summable_geometric_two.comp_injective (add_left_injective 1))
      fun k => hX_pow_entry k i j
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ∑' k : ℕ, (Xm ^ k) i j
  have hY_inv : Y * (1 - Xm) = 1 := by
    rw [mul_sub, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hhas : ∀ r c : Fin n, HasSum (fun k : ℕ => (Xm ^ k) r c) (Y r c) :=
      fun r c => (hsumm r c).hasSum
    have hsum1 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (∑ l : Fin n, Y i l * Xm l j) := by
      have hterm := hasSum_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) =>
        (hhas i l).mul_right (Xm l j)
      refine hterm.congr_fun fun k => ?_
      rw [pow_succ, Matrix.mul_apply]
    have hsum2 : HasSum (fun k : ℕ => (Xm ^ (k + 1)) i j)
        (Y i j - (1 : Matrix (Fin n) (Fin n) A) i j) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr (hhas i j)
      simpa [Finset.sum_range_one, pow_zero] using hshift
    have heq : ∑ l : Fin n, Y i l * Xm l j = Y i j - (1 : Matrix (Fin n) (Fin n) A) i j :=
      hsum1.unique hsum2
    rw [heq]
    abel
  have hab : Matrix.mulVec (1 - Xm) a = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have hi : a i - b i = ∑ j : Fin n, Xm i j * a j := hXeq i
    rw [← hi]; abel
  have haI : ∀ i : Fin n, a i ∈ I := by
    intro i
    have hmul : Matrix.mulVec Y b = a := by
      rw [← hab, Matrix.mulVec_mulVec, hY_inv, Matrix.one_mulVec]
    rw [← congrFun hmul i]
    change ∑ j : Fin n, Y i j * b j ∈ I
    exact Submodule.sum_mem I fun j _ => I.mul_mem_left _ (hbI j)
  have hKI : K ≤ I := by
    change Submodule.topologicalClosure I ≤ I
    rw [← hS, Ideal.span_le]
    intro s hs
    have : s = a (S.equivFin ⟨s, hs⟩) := by simp [a]
    rw [this]
    exact haI _
  have hIK : I = K := le_antisymm (Submodule.le_topologicalClosure I) hKI
  rw [hIK]
  exact hK_closed
private lemma exists_algebraMap_eq_of_noetherian_domain {B : Type}
    [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [IsDomain B] [IsNoetherianRing B] (x : B) :
    ∃ z : ℂ, x = algebraMap ℂ B z := by
  have hne : (spectrum ℂ x).Nonempty := spectrum.nonempty x
  have hcomp : IsCompact (spectrum ℂ x) := spectrum.isCompact x
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨z₀, ?_⟩
  by_contra hne_x
  have hsub_ne : x - algebraMap ℂ B z₀ ≠ 0 := sub_ne_zero.mpr hne_x
  let y : B := x - algebraMap ℂ B z₀
  let J : Ideal B := Ideal.span {y}
  have hJ_closed : IsClosed (J : Set B) :=
    isClosed_of_closure_fg J (IsNoetherian.noetherian _)
  let Jsub : Submodule ℂ B := J.restrictScalars ℂ
  haveI : CompleteSpace Jsub := hJ_closed.completeSpace_coe
  let Mlin : B →ₗ[ℂ] Jsub :=
    { toFun := fun a => ⟨a * y, Ideal.mul_mem_left J a (Ideal.subset_span (Set.mem_singleton y))⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun c a => by ext; simp [smul_mul_assoc] }
  have hM_cont : Continuous Mlin := (continuous_id.mul continuous_const).subtype_mk _
  let M : B →L[ℂ] Jsub := ⟨Mlin, hM_cont⟩
  have hM_surj : Function.Surjective M := by
    rintro ⟨w, hw⟩
    change w ∈ Ideal.span {y} at hw
    rw [Ideal.mem_span_singleton] at hw
    obtain ⟨a, rfl⟩ := hw
    exact ⟨a, by ext; exact mul_comm _ _⟩
  obtain ⟨C, hCpos, hC⟩ := ContinuousLinearMap.exists_preimage_norm_le M hM_surj
  have hbound : ∀ a : B, ‖a‖ ≤ C * ‖a * y‖ := by
    intro a
    obtain ⟨a', ha', ha'norm⟩ := hC (M a)
    have heq : a' * y = a * y := congrArg Subtype.val ha'
    have hsame : a' = a := mul_right_cancel₀ hsub_ne heq
    rw [hsame] at ha'norm
    exact ha'norm
  let d : ℂ := if z₀ = 0 then 1 else z₀ / (‖z₀‖ : ℂ)
  have hd_norm : ‖d‖ = 1 := by
    by_cases hz0 : z₀ = 0
    · simp [d, hz0]
    · simp [d, hz0, Complex.norm_real]
  have hnorm_add : ∀ t : ℝ, 0 < t → ‖z₀ + (t : ℂ) * d‖ = ‖z₀‖ + t := by
    intro t ht
    by_cases hz0 : z₀ = 0
    · simp [d, hz0, ht.le]
    · have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
      have heq : z₀ + (t : ℂ) * d = (((‖z₀‖ + t : ℝ) : ℂ)) * d := by
        dsimp only [d]
        rw [if_neg hz0]
        have hnz : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        field_simp [hnz]
        push_cast
        ring
      rw [heq, norm_mul, hd_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1pos : 0 < ‖(1 : B)‖ := norm_pos_iff.mpr one_ne_zero
  let t : ℝ := (2 * C * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖))⁻¹
  have htpos : 0 < t := inv_pos.mpr (by positivity)
  let z₁ : ℂ := z₀ + (t : ℂ) * d
  have hz₁_not_mem : z₁ ∉ spectrum ℂ x := by
    intro hmem
    have hle : ‖z₁‖ ≤ ‖z₀‖ := hz₀_max hmem
    rw [hnorm_add t htpos] at hle
    linarith
  have hunit : IsUnit (algebraMap ℂ B z₁ - x) := by
    rwa [spectrum.mem_iff, not_not] at hz₁_not_mem
  obtain ⟨v, hv⟩ := hunit
  have hdiff : (v : B) - (algebraMap ℂ B z₀ - x) = (t : ℂ) • (d • (1 : B)) := by
    rw [hv, sub_sub_sub_cancel_right, ← map_sub]
    have : z₁ - z₀ = (t : ℂ) * d := by dsimp only [z₁]; ring
    rw [this, Algebra.algebraMap_eq_smul_one, mul_smul]
  have hnotunit : ¬ IsUnit (algebraMap ℂ B z₀ - x) := spectrum.mem_iff.mp hz₀_mem
  have hv_inv_lb : ‖(↑v⁻¹ : B)‖⁻¹ ≤ t * ‖(1 : B)‖ := by
    by_contra hlt
    push_neg at hlt
    have hdist : ‖(algebraMap ℂ B z₀ - x) - (v : B)‖ < ‖(↑v⁻¹ : B)‖⁻¹ := by
      rw [norm_sub_rev, hdiff, norm_smul, norm_smul, hd_norm, one_mul,
        Complex.norm_real, Real.norm_of_nonneg htpos.le]
      exact hlt
    exact hnotunit (v.ofNearby (algebraMap ℂ B z₀ - x) hdist).isUnit
  have hvinv_pos : 0 < ‖(↑v⁻¹ : B)‖ := Units.norm_pos v⁻¹
  have hvy : (↑v⁻¹ : B) * y = -(1 : B) + ((t : ℂ) * d) • (↑v⁻¹ : B) := by
    have hy_eq : y = -(v : B) + ((t : ℂ) * d) • (1 : B) := by
      have h1 : (v : B) - (algebraMap ℂ B z₀ - x) = ((t : ℂ) * d) • (1 : B) := by
        simpa [mul_smul] using hdiff
      dsimp only [y]
      rw [← h1]
      abel
    rw [hy_eq, mul_add, mul_neg, Units.inv_mul, mul_smul_comm, mul_one]
  have hvy_norm : ‖(↑v⁻¹ : B) * y‖ ≤ ‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖ := by
    rw [hvy]
    calc
      ‖-(1 : B) + ((t : ℂ) * d) • (↑v⁻¹ : B)‖
          ≤ ‖-(1 : B)‖ + ‖((t : ℂ) * d) • (↑v⁻¹ : B)‖ := norm_add_le _ _
      _ = ‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖ := by
        rw [norm_neg, norm_smul, norm_mul, hd_norm, mul_one,
          Complex.norm_real, Real.norm_of_nonneg htpos.le]
  have hmain := hbound (↑v⁻¹ : B)
  have h1le : 1 ≤ C * (t * ‖(1 : B)‖ ^ 2 + t) := by
    have hmul : ‖(↑v⁻¹ : B)‖ ≤ C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) :=
      hmain.trans (mul_le_mul_of_nonneg_left hvy_norm hCpos.le)
    have hdiv : ‖(↑v⁻¹ : B)‖ / ‖(↑v⁻¹ : B)‖ ≤ C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) / ‖(↑v⁻¹ : B)‖ :=
      div_le_div_of_nonneg_right hmul hvinv_pos.le
    have hrewrite : C * (‖(1 : B)‖ + t * ‖(↑v⁻¹ : B)‖) / ‖(↑v⁻¹ : B)‖ =
        C * (‖(1 : B)‖ * ‖(↑v⁻¹ : B)‖⁻¹ + t) := by
      field_simp [hvinv_pos.ne']
    rw [div_self hvinv_pos.ne', hrewrite] at hdiv
    calc
      (1 : ℝ) ≤ C * (‖(1 : B)‖ * ‖(↑v⁻¹ : B)‖⁻¹ + t) := hdiv
      _ ≤ C * (‖(1 : B)‖ * (t * ‖(1 : B)‖) + t) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv_inv_lb h1pos.le) le_rfl) hCpos.le
      _ = C * (t * ‖(1 : B)‖ ^ 2 + t) := by ring
  have h1ge : 1 ≤ ‖(1 : B)‖ := by
    have hsq : ‖(1 : B)‖ ≤ ‖(1 : B)‖ * ‖(1 : B)‖ := by simpa using norm_mul_le (1 : B) (1 : B)
    nlinarith
  have hcontra : C * (t * ‖(1 : B)‖ ^ 2 + t) ≤ 1 / 2 := by
    have hle1 : t * ‖(1 : B)‖ ^ 2 + t ≤ t * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖) := by nlinarith
    calc
      C * (t * ‖(1 : B)‖ ^ 2 + t) ≤ C * (t * (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖)) :=
        mul_le_mul_of_nonneg_left hle1 hCpos.le
      _ = 1 / 2 := by
        dsimp only [t]
        have hden : (‖(1 : B)‖ ^ 2 + ‖(1 : B)‖) ≠ 0 := by positivity
        field_simp [hCpos.ne', hden]
  linarith
private lemma isPrime_of_maximal_not_fg {A : Type} [CommRing A] {I : Ideal A}
    (hI : ¬ I.FG) (hmax : ∀ J : Ideal A, I < J → J.FG) : I.IsPrime := by
  classical
  refine ⟨fun htop => hI (htop ▸ ⟨{1}, by simp⟩), ?_⟩
  intro a b hab
  by_contra hneither
  push_neg at hneither
  rcases hneither with ⟨ha, hb⟩
  have hIa_gt : I < I ⊔ Ideal.span {a} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    exact ha (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨T, hT⟩ := hmax _ hIa_gt
  have hdecomp : ∀ t : T, ∃ r : A, ∃ u ∈ I, (t : A) = u + r * a := by
    intro t
    have ht : (t : A) ∈ I ⊔ Ideal.span {a} := hT ▸ Ideal.subset_span t.2
    rw [Submodule.mem_sup] at ht
    obtain ⟨u, hu, v, hv, hvu⟩ := ht
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨r, rfl⟩ := hv
    exact ⟨r, u, hu, by rw [← hvu, mul_comm]⟩
  choose r u huI htu using hdecomp
  let U : Finset A := T.attach.image u
  let J : Ideal A := Ideal.span (U : Set A)
  have hJI : J ≤ I := by
    rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact huI t
  have hIa_eq : I ⊔ Ideal.span {a} = J ⊔ Ideal.span {a} := by
    apply le_antisymm
    · rw [← hT, Ideal.span_le]
      intro t ht
      have h1 : u ⟨t, ht⟩ ∈ J :=
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
      have h2 : r ⟨t, ht⟩ * a ∈ Ideal.span {a} :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton a))
      change t ∈ J ⊔ Ideal.span {a}
      have ht_eq : t = u ⟨t, ht⟩ + r ⟨t, ht⟩ * a := htu ⟨t, ht⟩
      rw [ht_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
    · exact sup_le_sup_right hJI _
  let K : Ideal A :=
    { carrier := {c : A | c * a ∈ I}
      add_mem' := fun ha' hb' => by simpa [add_mul] using I.add_mem ha' hb'
      zero_mem' := by simpa [zero_mul] using I.zero_mem
      smul_mem' := fun s y hy => by simpa [smul_eq_mul, mul_assoc] using I.mul_mem_left s hy }
  have hIK : I ≤ K := fun x hx => by
    change x * a ∈ I
    exact I.mul_mem_right a hx
  have hbK : b ∈ K := by
    change b * a ∈ I
    rwa [mul_comm]
  have hK_gt : I < K := lt_of_le_of_ne hIK (fun heq => hb (heq ▸ hbK))
  obtain ⟨W, hW⟩ := hmax K hK_gt
  apply hI
  refine ⟨U ∪ W.image (· * a), ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hJI (Ideal.subset_span hx)
    · rw [Finset.mem_image] at hx
      obtain ⟨w, hwW, rfl⟩ := hx
      have hwK : w ∈ K := hW ▸ Ideal.subset_span hwW
      exact hwK
  · intro x hxI
    have hxsup : x ∈ J ⊔ Ideal.span {a} := hIa_eq ▸ Submodule.mem_sup_left hxI
    rw [Submodule.mem_sup] at hxsup
    obtain ⟨j, hjJ, v, hv, rfl⟩ := hxsup
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have hcaI : a * c ∈ I := by
      have : j + a * c - j ∈ I := I.sub_mem hxI (hJI hjJ)
      simpa using this
    have hcK : c ∈ K := by
      change c * a ∈ I
      rwa [mul_comm]
    have hcW : c ∈ Ideal.span (W : Set A) := hW.symm ▸ hcK
    have hj_in : j ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A) :=
      Ideal.span_mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hy)) hjJ
    have hac_in : a * c ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A) := by
      rw [mul_comm]
      rw [Ideal.mem_span] at hcW
      let Q : Ideal A :=
        { carrier := {y : A | y * a ∈ Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)}
          add_mem' := fun ha' hb' => by
            simpa [add_mul] using Submodule.add_mem (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)) ha' hb'
          zero_mem' := by
            simpa [zero_mul] using (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)).zero_mem
          smul_mem' := fun s y hy => by
            simpa [smul_eq_mul, mul_assoc] using
              Ideal.mul_mem_left (Ideal.span ((U ∪ W.image (· * a) : Finset A) : Set A)) s hy }
      exact hcW Q fun w hwW =>
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwW)))
    exact Submodule.add_mem _ hj_in hac_in
end P_dzc
theorem _l48 :
    ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      Ring.jacobson A = ⊥ →
      (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A := by
  classical
  intro A _ _ _ hss hDZ
  have hNoeth : IsNoetherianRing A := by
    rw [isNoetherianRing_iff_ideal_fg]
    by_contra hnot
    push_neg at hnot
    obtain ⟨I₀, hI₀⟩ := hnot
    let S : Set (Ideal A) := {I : Ideal A | ¬ I.FG}
    have hzorn : ∃ I, I₀ ≤ I ∧ Maximal (· ∈ S) I := by
      apply zorn_le_nonempty₀ S _ I₀ hI₀
      intro c hcS hchain y hyc
      have hcne : c.Nonempty := ⟨y, hyc⟩
      refine ⟨sSup c, ?_, fun J hJc => le_sSup hJc⟩
      intro hfg
      obtain ⟨F, hF⟩ := hfg
      have hFin : ∀ T : Finset A, (T : Set A) ⊆ ((sSup c : Ideal A) : Set A) → ∃ J ∈ c, (T : Set A) ⊆ (J : Set A) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨J, hJc⟩ := hcne
          exact ⟨J, hJc, by simp⟩
        | @insert x T hxT ih =>
          intro hsub
          have hx : x ∈ sSup c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x T))
          have hTsub : (T : Set A) ⊆ ((sSup c : Ideal A) : Set A) :=
            Set.Subset.trans (by simp) hsub
          obtain ⟨J₁, hJ₁c, hTJ₁⟩ := ih hTsub
          rw [Submodule.mem_sSup_of_directed hcne hchain.directedOn] at hx
          obtain ⟨J₂, hJ₂c, hxJ₂⟩ := hx
          rcases hchain.total hJ₁c hJ₂c with hle | hle
          · refine ⟨J₂, hJ₂c, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hxJ₂, hTJ₁.trans hle⟩
          · refine ⟨J₁, hJ₁c, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hle hxJ₂, hTJ₁⟩
      obtain ⟨J, hJc, hFJ⟩ := hFin F (hF ▸ Ideal.subset_span)
      have hJeq : Ideal.span (F : Set A) = J :=
        le_antisymm (Ideal.span_le.mpr hFJ) (hF.symm ▸ le_sSup hJc)
      exact hcS hJc ⟨F, hJeq⟩
    obtain ⟨I, _, hI_max⟩ := hzorn
    have hI_notfg : ¬ I.FG := hI_max.prop
    have hgt_fg : ∀ J : Ideal A, I < J → J.FG := by
      intro J hIJ
      by_contra hJnot
      exact hIJ.not_ge (hI_max.le_of_ge hJnot hIJ.le)
    haveI hI_prime : I.IsPrime :=
      P_dzc.isPrime_of_maximal_not_fg hI_notfg hgt_fg
    haveI hI_closed : IsClosed (I : Set A) := by
      by_cases heq : I = Submodule.topologicalClosure I
      · rw [heq]; exact isClosed_closure
      · have hlt : I < Submodule.topologicalClosure I :=
          lt_of_le_of_ne (Submodule.le_topologicalClosure I) heq
        exact P_dzc.isClosed_of_closure_fg I (hgt_fg _ hlt)
    have hNoethQ : IsNoetherianRing (A ⧸ I) := by
      rw [isNoetherianRing_iff_ideal_fg]
      intro K
      by_cases hKbot : K = ⊥
      · rw [hKbot]; exact ⟨∅, by simp⟩
      · let K' : Ideal A := K.comap (Ideal.Quotient.mk I)
        have hIK' : I < K' := by
          refine lt_of_le_of_ne (fun x hx => by
            change Ideal.Quotient.mk I x ∈ K
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact K.zero_mem) ?_
          intro heq
          apply hKbot
          rw [eq_bot_iff]
          intro y hy
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have hxI : x ∈ I := heq ▸ hy
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr hxI) ▸ Submodule.zero_mem ⊥
        have hK'fg : K'.FG := hgt_fg K' hIK'
        have hmap : K'.map (Ideal.Quotient.mk I) = K :=
          Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective K
        rw [← hmap]
        exact hK'fg.map (Ideal.Quotient.mk I)
    have hI_max_ideal : I.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      refine { exists_pair_ne := exists_pair_ne (A ⧸ I), mul_comm := mul_comm, mul_inv_cancel := ?_ }
      intro x hx
      obtain ⟨z, rfl⟩ := P_dzc.exists_algebraMap_eq_of_noetherian_domain x
      have hz : z ≠ 0 := fun h0 => hx (by simp [h0])
      refine ⟨algebraMap ℂ (A ⧸ I) z⁻¹, ?_⟩
      rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    exact hI_notfg (hDZ I hI_max_ideal)
  have hPrime_scalar : ∀ (P : Ideal A), P.IsPrime → ∀ x : A ⧸ P, ∃ z : ℂ, x = algebraMap ℂ (A ⧸ P) z := by
    intro P hP
    haveI : IsClosed (P : Set A) :=
      P_dzc.isClosed_of_closure_fg P (IsNoetherian.noetherian _)
    haveI : IsNoetherianRing (A ⧸ P) := Ideal.Quotient.isNoetherianRing P
    exact P_dzc.exists_algebraMap_eq_of_noetherian_domain
  have hPrime_max : ∀ (P : Ideal A), P.IsPrime → P.IsMaximal := by
    intro P hP
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine { exists_pair_ne := exists_pair_ne (A ⧸ P), mul_comm := mul_comm, mul_inv_cancel := ?_ }
    intro x hx
    obtain ⟨z, rfl⟩ := hPrime_scalar P hP x
    have hz : z ≠ 0 := fun h0 => hx (by simp [h0])
    refine ⟨algebraMap ℂ (A ⧸ P) z⁻¹, ?_⟩
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  haveI : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.mpr hPrime_max
  let Spec := {P : Ideal A // P.IsPrime}
  haveI : Finite Spec :=
    (minimalPrimes.finite_of_isNoetherianRing A).subset Ideal.mem_minimalPrimes_of_krullDimLE_zero
  have h_inf_bot : (⨅ P : Spec, P.1) = ⊥ := by
    rw [← hss]
    apply le_antisymm
    · refine le_sInf fun M hM => ?_
      have hMmax : M.IsMaximal := ⟨hM⟩
      exact iInf_le (fun P : Spec => P.1) ⟨M, hMmax.isPrime⟩
    · refine le_iInf fun P => ?_
      exact sInf_le (hPrime_max P.1 P.2).out
  haveI : ∀ P : Spec, Module.Finite ℂ (A ⧸ P.1) := by
    intro P
    refine Module.Finite.of_surjective (Algebra.linearMap ℂ (A ⧸ P.1)) fun x => ?_
    obtain ⟨z, rfl⟩ := hPrime_scalar P.1 P.2 x
    exact ⟨z, rfl⟩
  let Φ : A →ₗ[ℂ] Π P : Spec, A ⧸ P.1 :=
    LinearMap.pi fun P => (Ideal.Quotient.mkₐ ℂ P.1).toLinearMap
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxP : ∀ P : Spec, x ∈ P.1 := by
      intro P
      have h0 : Φ x P = 0 := congrFun (LinearMap.mem_ker.mp hx) P
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hxinf : x ∈ ⨅ P : Spec, P.1 := (Submodule.mem_iInf _).mpr hxP
    rwa [h_inf_bot] at hxinf
  exact Module.Finite.of_injective Φ hΦ_inj
namespace DZFC
open scoped BigOperators Topology
section Helpers
private lemma _l7 {A : Type}
    [NormedRing A] [CompleteSpace A] {x : A} (hx : ‖1 - x‖ < 1) :
    ∃ s : A, x * s = 1 ∧ s * x = 1 := by
  have hsum : Summable (fun n : ℕ => (1 - x) ^ n) :=
    summable_geometric_of_norm_lt_one hx
  let s := ∑' n : ℕ, (1 - x) ^ n
  have hleft : (1 - (1 - x)) * s = 1 := by
    have hs1 : (1 - x) * s = ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      rw [← hsum.tsum_mul_left]
      congr 1; funext n; rw [pow_succ']
    have hsplit : s = 1 + ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      simpa [pow_zero] using hsum.tsum_eq_zero_add
    calc (1 - (1 - x)) * s = s - (1 - x) * s := by rw [sub_mul, one_mul]
      _ = (1 + ∑' n : ℕ, (1 - x) ^ (n + 1)) - ∑' n : ℕ, (1 - x) ^ (n + 1) := by
          rw [hs1, ← hsplit]
      _ = 1 := add_sub_cancel_right 1 _
  have hright : s * (1 - (1 - x)) = 1 := by
    have hs1 : s * (1 - x) = ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      rw [← hsum.tsum_mul_right]
      congr 1; funext n; rw [pow_succ]
    have hsplit : s = 1 + ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      simpa [pow_zero] using hsum.tsum_eq_zero_add
    calc s * (1 - (1 - x)) = s - s * (1 - x) := by rw [mul_sub, mul_one]
      _ = (1 + ∑' n : ℕ, (1 - x) ^ (n + 1)) - ∑' n : ℕ, (1 - x) ^ (n + 1) := by
          rw [hs1, ← hsplit]
      _ = 1 := add_sub_cancel_right 1 _
  rw [sub_sub_cancel] at hleft hright
  exact ⟨s, hleft, hright⟩
private lemma _l5 {A : Type} [Ring A] [Algebra ℂ A]
    (I K : Ideal A) (hfin : Module.Finite ℂ (A ⧸ I)) (hIK : I < K) :
    Module.Finite ℂ (A ⧸ K) ∧ Module.finrank ℂ (A ⧸ K) < Module.finrank ℂ (A ⧸ I) := by
  let Iℂ : Submodule ℂ A := I.restrictScalars ℂ
  let Kℂ : Submodule ℂ A := K.restrictScalars ℂ
  have hle : Iℂ ≤ Kℂ := hIK.le
  let q : (A ⧸ I) →ₗ[ℂ] (A ⧸ K) := Submodule.factor hle
  have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
  have hK_fin : Module.Finite ℂ (A ⧸ K) := Module.Finite.of_surjective q hq_surj
  have hker_ne : LinearMap.ker q ≠ ⊥ := by
    obtain ⟨x, hxK, hxI⟩ := SetLike.exists_of_lt hIK
    intro hbot
    have h0 : q (Submodule.Quotient.mk (p := I) x) = 0 := by
      change Submodule.Quotient.mk (p := K) x = 0
      exact (Submodule.Quotient.mk_eq_zero K).mpr hxK
    have hmem : Submodule.Quotient.mk (p := I) x ∈ LinearMap.ker q := h0
    rw [hbot, Submodule.mem_bot] at hmem
    exact hxI ((Submodule.Quotient.mk_eq_zero I).mp hmem)
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker q) := by
    have : Nontrivial (LinearMap.ker q) := Submodule.nontrivial_iff_ne_bot.mpr hker_ne
    exact Module.finrank_pos
  have hrk := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top] at hrk
  exact ⟨hK_fin, by omega⟩
end Helpers
theorem fg_of_finite_codim_of_DZ {A : Type} [Ring A] [Algebra ℂ A]
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (I : Ideal A) (hfin : Module.Finite ℂ (A ⧸ I)) :
    I.FG := by
  classical
  have haux : ∀ (n : ℕ) (I : Ideal A), Module.Finite ℂ (A ⧸ I) →
      Module.finrank ℂ (A ⧸ I) = n → I.FG := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro I hI_fin hI_dim
      by_cases hn0 : n = 0
      · subst hn0
        have hI_top : I = ⊤ := by
          by_contra hne
          have : Nontrivial (A ⧸ I) := by
            refine ⟨⟨Submodule.Quotient.mk (p := I) 1, 0, fun h0 => ?_⟩⟩
            exact hne ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp h0))
          have hpos : 0 < Module.finrank ℂ (A ⧸ I) := Module.finrank_pos
          omega
        subst hI_top
        exact Ideal.fg_top A
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hI_ne_top : I ≠ ⊤ := by
          intro htop
          subst htop
          have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
          have h0 : Module.finrank ℂ (A ⧸ (⊤ : Ideal A)) = 0 := Module.finrank_zero_of_subsingleton
          omega
        let P : ℕ → Prop := fun d => ∃ K : Ideal A, I < K ∧ n - Module.finrank ℂ (A ⧸ K) = d
        have hP_ex : ∃ d, P d := by
          refine ⟨n, ⊤, lt_top_iff_ne_top.mpr hI_ne_top, ?_⟩
          have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
          have h0 : Module.finrank ℂ (A ⧸ (⊤ : Ideal A)) = 0 := Module.finrank_zero_of_subsingleton
          simp [h0]
        let d₀ := Nat.find hP_ex
        obtain ⟨K, hIK, hd₀⟩ := Nat.find_spec hP_ex
        obtain ⟨hK_fin, hK_lt⟩ := _l5 I K hI_fin hIK
        rw [hI_dim] at hK_lt
        have hK_fg : K.FG := ih (Module.finrank ℂ (A ⧸ K)) hK_lt K hK_fin rfl
        have hK_min : ∀ L : Ideal A, I < L → L ≤ K → L = K := by
          intro L hIL hLK
          by_contra hne
          have hLK_lt : L < K := lt_of_le_of_ne hLK hne
          obtain ⟨hL_fin, hL_lt⟩ := _l5 I L hI_fin hIL
          obtain ⟨_, hKL_lt⟩ := _l5 L K hL_fin hLK_lt
          rw [hI_dim] at hL_lt
          have hlt_d0 : n - Module.finrank ℂ (A ⧸ L) < d₀ := by omega
          exact Nat.find_min hP_ex hlt_d0 ⟨L, hIL, rfl⟩
        obtain ⟨G, hG⟩ := hK_fg
        have hg₀_ex : ∃ g₀ ∈ G, g₀ ∉ I := by
          by_contra hzero
          push Not at hzero
          have hKI : K ≤ I := by
            rw [← hG, Ideal.span_le]
            exact hzero
          exact hIK.not_ge hKI
        obtain ⟨g₀, hg₀G, hg₀I⟩ := hg₀_ex
        have hg₀K : g₀ ∈ K := hG ▸ Ideal.subset_span hg₀G
        have hspan_eq_K : ∀ z ∈ K, z ∉ I → I ⊔ Ideal.span ({z} : Set A) = K := by
          intro z hzK hzI
          refine hK_min (I ⊔ Ideal.span ({z} : Set A)) ?_ ?_
          · refine lt_of_le_of_ne le_sup_left fun heq => ?_
            have hz_sup : z ∈ I ⊔ Ideal.span ({z} : Set A) :=
              (le_sup_right : Ideal.span ({z} : Set A) ≤ I ⊔ Ideal.span ({z} : Set A))
                (Ideal.subset_span (Set.mem_singleton z))
            rw [← heq] at hz_sup
            exact hzI hz_sup
          · exact sup_le hIK.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzK))
        let L : Ideal A :=
          { carrier := { a : A | a * g₀ ∈ I }
            add_mem' := fun {a b} ha hb => by
              change (a + b) * g₀ ∈ I
              rw [add_mul]
              exact I.add_mem ha hb
            zero_mem' := by
              change 0 * g₀ ∈ I
              rw [zero_mul]
              exact I.zero_mem
            smul_mem' := fun r {a} ha => by
              change (r * a) * g₀ ∈ I
              rw [mul_assoc]
              exact I.mul_mem_left r ha }
        have hL_ne_top : L ≠ ⊤ := fun htop =>
          hg₀I (by simpa [L] using (htop ▸ Submodule.mem_top : (1 : A) ∈ L))
        have hL_max : L.IsMaximal := by
          refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hL_ne_top ((Ideal.eq_top_iff_one L).mpr h1),
            fun L' a hLL' haL haL' => ?_⟩
          have hag₀_notI : a * g₀ ∉ I := haL
          have hag₀_K : a * g₀ ∈ K := K.mul_mem_left a hg₀K
          have hsup_eq := hspan_eq_K (a * g₀) hag₀_K hag₀_notI
          have hg₀_sup : g₀ ∈ I ⊔ Ideal.span ({a * g₀} : Set A) := hsup_eq.symm ▸ hg₀K
          obtain ⟨x, hxI, s, hs, hxs⟩ := Submodule.mem_sup.mp hg₀_sup
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hs
          rw [smul_eq_mul] at hxs
          have h1ra_L : 1 - r * a ∈ L := by
            change (1 - r * a) * g₀ ∈ I
            have heq : (1 - r * a) * g₀ = x := by
              calc (1 - r * a) * g₀ = g₀ - r * (a * g₀) := by rw [sub_mul, one_mul, mul_assoc]
                _ = (x + r * (a * g₀)) - r * (a * g₀) := by conv_lhs => lhs; rw [← hxs]
                _ = x := add_sub_cancel_right x _
            rw [heq]; exact hxI
          simpa using L'.add_mem (hLL' h1ra_L) (L'.mul_mem_left r haL')
        obtain ⟨B, hB⟩ := hDZ L hL_max
        have hK_eq_g0 : I ⊔ Ideal.span ({g₀} : Set A) = K := hspan_eq_K g₀ hg₀K hg₀I
        have hc_ex : ∀ g : A, g ∈ G → ∃ c : A, g - c * g₀ ∈ I := by
          intro g hgG
          have hgK : g ∈ I ⊔ Ideal.span ({g₀} : Set A) := hK_eq_g0.symm ▸ (hG ▸ Ideal.subset_span hgG)
          obtain ⟨x, hxI, s, hs, hxs⟩ := Submodule.mem_sup.mp hgK
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
          rw [smul_eq_mul] at hxs
          refine ⟨c, ?_⟩
          have heq : g - c * g₀ = x := by rw [← hxs]; abel
          rw [heq]; exact hxI
        let c : A → A := fun g => if hg : g ∈ G then Classical.choose (hc_ex g hg) else 0
        have hc_spec : ∀ g ∈ G, g - c g * g₀ ∈ I := fun g hg => by
          simpa [c, hg] using Classical.choose_spec (hc_ex g hg)
        let S : Finset A := B.image (· * g₀) ∪ G.image (fun g => g - c g * g₀)
        refine ⟨S, le_antisymm ?_ ?_⟩
        · rw [Ideal.span_le]
          intro y hy
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyB | hyG
          · rcases Finset.mem_image.mp hyB with ⟨b, hbB, rfl⟩
            have hbL : b ∈ L := hB ▸ Ideal.subset_span hbB
            exact hbL
          · rcases Finset.mem_image.mp hyG with ⟨g, hgG, rfl⟩
            exact hc_spec g hgG
        · intro x hxI
          have hxK : x ∈ Ideal.span (G : Set A) := hG.symm ▸ hIK.le hxI
          obtain ⟨a, _, hax⟩ := Submodule.mem_span_finset.mp hxK
          let s : A := ∑ g ∈ G, a g * c g
          have hdecomp : x = s * g₀ + ∑ g ∈ G, a g * (g - c g * g₀) := by
            calc x = ∑ g ∈ G, a g * g := by simpa [smul_eq_mul] using hax.symm
              _ = ∑ g ∈ G, (a g * (c g * g₀) + a g * (g - c g * g₀)) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← mul_add, add_sub_cancel]
              _ = (∑ g ∈ G, (a g * c g) * g₀) + ∑ g ∈ G, a g * (g - c g * g₀) := by
                  rw [Finset.sum_add_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun g _ => by rw [mul_assoc]
              _ = s * g₀ + ∑ g ∈ G, a g * (g - c g * g₀) := by
                  rw [← Finset.sum_mul]
          have htailI : ∑ g ∈ G, a g * (g - c g * g₀) ∈ I :=
            I.sum_mem fun g hg => I.mul_mem_left (a g) (hc_spec g hg)
          have hsg0I : s * g₀ ∈ I := by
            have heq : s * g₀ = x - ∑ g ∈ G, a g * (g - c g * g₀) := by
              rw [hdecomp]; abel
            rw [heq]; exact I.sub_mem hxI htailI
          have hsL : s ∈ Ideal.span (B : Set A) := by rw [hB]; exact hsg0I
          obtain ⟨d, _, hds⟩ := Submodule.mem_span_finset.mp hsL
          have hsg0_span : s * g₀ ∈ Ideal.span (S : Set A) := by
            have heq : s * g₀ = ∑ b ∈ B, d b * (b * g₀) := by
              calc s * g₀ = (∑ b ∈ B, d b * b) * g₀ := by simpa [smul_eq_mul] using congrArg (· * g₀) hds.symm
                _ = ∑ b ∈ B, (d b * b) * g₀ := Finset.sum_mul B _ g₀
                _ = ∑ b ∈ B, d b * (b * g₀) := Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
            rw [heq]
            refine Ideal.sum_mem _ fun b hb => Ideal.mul_mem_left _ (d b) (Ideal.subset_span ?_)
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
          have htail_span : ∑ g ∈ G, a g * (g - c g * g₀) ∈ Ideal.span (S : Set A) := by
            refine Ideal.sum_mem _ fun g hg => Ideal.mul_mem_left _ (a g) (Ideal.subset_span ?_)
            exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
          rw [hdecomp]
          exact Ideal.add_mem _ hsg0_span htail_span
  exact haux (Module.finrank ℂ (A ⧸ I)) I hfin rfl
end DZFC
namespace R2R
open scoped BigOperators
open Matrix
lemma finRange_split {n : ℕ} (j : Fin n) :
    List.finRange n = (List.finRange n).take j.1 ++ j :: (List.finRange n).drop (j.1 + 1) := by
  have hlen : (List.finRange n).length = n := List.length_finRange
  have h1 := List.take_append_drop j.1 (List.finRange n)
  have h2 : (List.finRange n).drop j.1 = j :: (List.finRange n).drop (j.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by rw [hlen]; exact j.2)]
    simp [List.getElem_finRange]
  rw [← h2, h1]
lemma mem_take_finRange {n k : ℕ} {t : Fin n} (ht : t ∈ (List.finRange n).take k) : t.1 < k := by
  rw [List.mem_iff_getElem] at ht
  rcases ht with ⟨i, hi, rfl⟩
  rw [List.getElem_take, List.getElem_finRange]
  simp only [List.length_take, List.length_finRange] at hi
  exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
lemma mem_drop_finRange {n k : ℕ} {t : Fin n} (ht : t ∈ (List.finRange n).drop k) : k ≤ t.1 := by
  rw [List.mem_iff_getElem] at ht
  rcases ht with ⟨i, hi, rfl⟩
  rw [List.getElem_drop, List.getElem_finRange]
  simp
lemma list_prod_update_at {α A : Type*} [Ring A] [DecidableEq α] (l : List α) (f : α → A) (k : α)
    (hl : l.Nodup) (hk : k ∈ l) :
    ∃ (p q : A), ∀ w : A, (l.map (Function.update f k w)).prod = p * w * q := by
  induction l with
  | nil => simp at hk
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hk with hka | hkt
    · subst hka
      refine ⟨1, (t.map f).prod, fun w => ?_⟩
      have ht : t.map (Function.update f k w) = t.map f :=
        List.map_congr_left fun x hx => Function.update_of_ne (fun h => hl.1 (by rwa [← h])) _ _
      simp [ht]
    · obtain ⟨p, q, hpq⟩ := ih hl.2 hkt
      have hne : a ≠ k := fun h => hl.1 (h ▸ hkt)
      refine ⟨f a * p, q, fun w => ?_⟩
      simp [Function.update_of_ne hne, hpq w, mul_assoc]
lemma _l9 {V W : Type*} {n : ℕ}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis (Fin n) ℂ V) (H : AlternatingMap ℂ V W (Fin n)) (X : Fin n → V) :
    H X = (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, b.repr (X i) (σ i)) • H b := by
  classical
  have hX : X = fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), b.repr (X i) j • b j := by
    ext i; exact (b.sum_repr (X i)).symm
  change H.toMultilinearMap X = _
  conv_lhs => rw [hX]
  rw [H.toMultilinearMap.map_sum_finset]
  have hterm : ∀ f : Fin n → Fin n,
      H.toMultilinearMap (fun i => b.repr (X i) (f i) • b (f i)) =
        (∏ i : Fin n, b.repr (X i) (f i)) • H (b ∘ f) := fun f =>
    H.toMultilinearMap.map_smul_univ (fun i => b.repr (X i) (f i)) (fun i => b (f i))
  simp_rw [hterm]
  rw [Finset.sum_smul]
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)))
      (by intro f _; exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _)]
  · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [H.map_perm, Units.smul_def, smul_comm, smul_assoc]
  · intro f _ hf
    have hninj : ¬ Function.Injective f := by
      intro hinj
      apply hf
      rw [Finset.mem_image]
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩
    simp only [Function.Injective, not_forall] at hninj
    rcases hninj with ⟨p, q, hpq, hne⟩
    have h0 : H (b ∘ f) = 0 := H.map_eq_zero_of_eq (b ∘ f) (by simp [Function.comp, hpq]) hne
    simp [h0]
lemma _l54 {V W : Type*} {m n : ℕ}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis (Fin m) ℂ V) (hmn : m < n)
    (H : AlternatingMap ℂ V W (Fin n)) (X : Fin n → V) :
    H X = 0 := by
  classical
  have hX : X = fun i => ∑ j ∈ (Finset.univ : Finset (Fin m)), b.repr (X i) j • b j := by
    ext i; exact (b.sum_repr (X i)).symm
  change H.toMultilinearMap X = 0
  rw [hX, H.toMultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [H.toMultilinearMap.map_smul_univ (fun i => b.repr (X i) (f i)) (fun i => b (f i))]
  have hninj : ¬ Function.Injective f := fun hinj => by
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hninj
  rcases hninj with ⟨p, q, hpq, hne⟩
  have h0 : H (fun i => b (f i)) = 0 := H.map_eq_zero_of_eq (b ∘ f) (by simp [Function.comp, hpq]) hne
  change (∏ i, b.repr (X i) (f i)) • H (fun i => b (f i)) = 0
  rw [h0, smul_zero]
lemma _l4 {V W : Type*} {n : ℕ}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis (Fin n) ℂ V) (F : AlternatingMap ℂ V W (Fin n)) (T : V →ₗ[ℂ] V)
    (X : Fin n → V) :
    ∑ i : Fin n, F (Function.update X i (T (X i))) = LinearMap.trace ℂ V T • F X := by
  let G : AlternatingMap ℂ V W (Fin n) :=
    { toFun := fun X => ∑ i : Fin n, F (Function.update X i (T (X i)))
      map_update_add' := fun X j v₁ v₂ => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          have heq0 : @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
              (Function.update X i (v₁ + v₂)) i (T (Function.update X i (v₁ + v₂) i)) =
              Function.update X i (T v₁ + T v₂) := by
            ext k; by_cases hk : k = i <;> simp [Function.update, hk, map_add]
          have heq1 : @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
              (Function.update X i v₁) i (T (Function.update X i v₁ i)) =
              Function.update X i (T v₁) := by
            ext k; by_cases hk : k = i <;> simp [Function.update, hk]
          have heq2 : @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
              (Function.update X i v₂) i (T (Function.update X i v₂ i)) =
              Function.update X i (T v₂) := by
            ext k; by_cases hk : k = i <;> simp [Function.update, hk]
          rw [heq0, heq1, heq2, F.map_update_add]
        · have hcomm : ∀ w : V,
              @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
                (Function.update X j w) i (T (Function.update X j w i)) =
              Function.update (@Function.update (Fin n) (fun _ => V) (instDecidableEqFin n) X i (T (X i))) j w :=
            fun w => by
              ext k
              by_cases hki : k = i
              · subst hki; simp [Function.update, hij]
              · by_cases hkj : k = j
                · subst hkj; simp [Function.update, hki]
                · simp [Function.update, hki, hkj]
          rw [hcomm, hcomm, hcomm, F.map_update_add]
      map_update_smul' := fun X j c v => by
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          have heq0 : @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
              (Function.update X i (c • v)) i (T (Function.update X i (c • v) i)) =
              Function.update X i (c • T v) := by
            ext k; by_cases hk : k = i <;> simp [Function.update, hk, map_smul]
          have heq1 : @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
              (Function.update X i v) i (T (Function.update X i v i)) =
              Function.update X i (T v) := by
            ext k; by_cases hk : k = i <;> simp [Function.update, hk]
          rw [heq0, heq1, F.map_update_smul]
        · have hcomm : ∀ w : V,
              @Function.update (Fin n) (fun _ => V) (instDecidableEqFin n)
                (Function.update X j w) i (T (Function.update X j w i)) =
              Function.update (@Function.update (Fin n) (fun _ => V) (instDecidableEqFin n) X i (T (X i))) j w :=
            fun w => by
              ext k
              by_cases hki : k = i
              · subst hki; simp [Function.update, hij]
              · by_cases hkj : k = j
                · subst hkj; simp [Function.update, hki]
                · simp [Function.update, hki, hkj]
          rw [hcomm, hcomm, F.map_update_smul]
      map_eq_zero_of_eq' := fun X p q hpq hne => by
        have hother : ∀ i : Fin n, i ≠ p → i ≠ q → F (Function.update X i (T (X i))) = 0 := by
          intro i hip hiq
          apply F.map_eq_zero_of_eq _ (i := p) (j := q) _ hne
          simp [Function.update_of_ne (Ne.symm hip), Function.update_of_ne (Ne.symm hiq), hpq]
        rw [Finset.sum_eq_add p q hne (fun i _ h => hother i h.1 h.2)
            (fun hp => absurd (Finset.mem_univ p) hp) (fun hq => absurd (Finset.mem_univ q) hq)]
        have hswap : Function.update X q (T (X q)) =
            (Function.update X p (T (X p))) ∘ Equiv.swap p q := by
          ext k
          by_cases hkp : k = p
          · subst hkp
            simp [Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne), hpq]
          · by_cases hkq : k = q
            · subst hkq; simp [hpq]
            · simp [Function.update_of_ne hkp, Function.update_of_ne hkq,
                    Equiv.swap_apply_of_ne_of_ne hkp hkq]
        rw [hswap, F.map_perm, Equiv.Perm.sign_swap hne]
        simp }
  change G X = LinearMap.trace ℂ V T • F X
  rw [_l9 b G X, _l9 b F X, smul_comm]
  congr 1
  change ∑ i : Fin n, F (Function.update b i (T (b i))) = LinearMap.trace ℂ V T • F b
  rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTb : T (b i) = ∑ j ∈ (Finset.univ : Finset (Fin n)), b.repr (T (b i)) j • b j :=
    (b.sum_repr (T (b i))).symm
  rw [hTb, F.map_update_sum]
  rw [Finset.sum_eq_single i]
  · rw [F.map_update_smul, Function.update_eq_self]
    simp [LinearMap.toMatrix_apply]
  · intro j _ hji
    rw [F.map_update_smul]
    have h0 : F (Function.update b i (b j)) = 0 :=
      F.map_eq_zero_of_eq _ (i := i) (j := j)
        (by simp [Function.update_of_ne hji]) (Ne.symm hji)
    simp [h0]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma _l14 {V W : Type*} {n : ℕ}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (H : AlternatingMap ℂ V W (Fin n)) (X : Fin n → V) (hX : H X ≠ 0) :
    LinearIndependent ℂ X := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : H (Function.update X j (∑ i : Fin n, c i • X i)) = 0 := by
    rw [hc, H.map_update_zero]
  rw [H.map_update_sum] at h0
  have hsum : ∑ i : Fin n, H (Function.update X j (c i • X i)) = c j • H X := by
    rw [Finset.sum_eq_single j]
    · rw [H.map_update_smul, Function.update_eq_self]
    · intro i _ hij
      rw [H.map_update_smul]
      have hdup : H (Function.update X j (X i)) = 0 :=
        H.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [Function.update_of_ne hij]) hij.symm
      rw [hdup, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum] at h0
  exact (smul_eq_zero.mp h0).resolve_right hX
theorem razmyslov_package :
    ∃ (C : ∀ (d : ℕ) {A : Type} [Ring A], (Fin (d * d) → A) → (Fin (d * d) → A) → A → A)
      (T : ∀ (d : ℕ) {A : Type} [Ring A], (Fin (d * d) → A) → (Fin (d * d) → A) → A → A → A),
      (∀ {A B : Type} [Ring A] [Ring B] (f : A →+* B) (d : ℕ)
          (X Y : Fin (d * d) → A) (W : A),
        f (C d X Y W) = C d (f ∘ X) (f ∘ Y) (f W)) ∧
      (∀ {k d : ℕ}, k < d →
        ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ),
          C d X Y W = 0) ∧
      (∀ {d k : ℕ}, 0 < d → d ≤ k →
        ∃ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ),
          C d X Y W ≠ 0) ∧
      (∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ),
        ∃ μ : ℂ, C d X Y W = μ • (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
      (∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ)
          (X Y : Fin (d * d) → A) (W : A),
        C d X Y W ≠ 0 → LinearIndependent ℂ X) ∧
      (∀ {A : Type} [Ring A] (d : ℕ) (X Y : Fin (d * d) → A) (W a : A),
        T d X Y W a = ∑ j : Fin (d * d), C d (Function.update X j (a * X j)) Y W) ∧
      (∀ {A B : Type} [Ring A] [Ring B] (f : A →+* B) (d : ℕ)
          (X Y : Fin (d * d) → A) (W a : A),
        f (T d X Y W a) = T d (f ∘ X) (f ∘ Y) (f W) (f a)) ∧
      (∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W : A),
        T d X Y W 1 = ((d * d : ℕ) : ℂ) • C d X Y W) ∧
      (∀ {A : Type} [Ring A] (d : ℕ) (X Y : Fin (d * d) → A) (W a z : A),
        (∀ x : A, z * x = x * z) → T d X Y W (z * a) = z * T d X Y W a) ∧
      (∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W a b : A),
        T d X Y W (a + b) = T d X Y W a + T d X Y W b) ∧
      (∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W : A) (μ : ℂ) (a : A),
        T d X Y W (μ • a) = μ • T d X Y W a) ∧
      (∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ),
        T d X Y W a = ((d : ℂ) * Matrix.trace a) • C d X Y W) := by
  let prodList : ∀ {A : Type} [Ring A] {n : ℕ},
      (Fin n → A) → (Fin n → A) → Equiv.Perm (Fin n) → List A :=
    fun {A} _ {n} X Y σ => (List.finRange n).map (fun k : Fin n => X (σ k) * Y k)
  let capelli : ∀ (d : ℕ) {A : Type} [Ring A],
      (Fin (d * d) → A) → (Fin (d * d) → A) → A :=
    fun d {A} _ X Y =>
      ∑ σ : Equiv.Perm (Fin (d * d)),
        (Equiv.Perm.sign σ : ℤ) • (prodList X Y σ).prod
  let razmyslovC : ∀ (d : ℕ) {A : Type} [Ring A],
      (Fin (d * d) → A) → (Fin (d * d) → A) → A → A :=
    fun d {A} _ X Y W =>
      ∑ σ : Equiv.Perm (Fin (d * d)),
        (Equiv.Perm.sign σ : ℤ) •
          ∑ j : Fin (d * d),
            ((prodList X Y σ).drop j.1).prod * W * ((prodList X Y σ).take j.1).prod
  have prodList_map : ∀ {A B : Type} [Ring A] [Ring B] {n : ℕ}
      (f : A →+* B) (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)),
      (prodList X Y σ).map f = prodList (f ∘ X) (f ∘ Y) σ := by
    intro A B _ _ n f X Y σ
    simp only [prodList, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp [Function.comp]
  have razmyslovC_map : ∀ {A B : Type} [Ring A] [Ring B]
      (f : A →+* B) (d : ℕ) (X Y : Fin (d * d) → A) (W : A),
      f (razmyslovC d X Y W) = razmyslovC d (f ∘ X) (f ∘ Y) (f W) := by
    intro A B _ _ f d X Y W
    simp only [razmyslovC, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_list_prod f, map_list_prod f, List.map_drop, List.map_take, prodList_map]
  have prodList_take_eq : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (k : ℕ),
      (prodList X Y σ).take k = ((List.finRange n).take k).map (fun t => X (σ t) * Y t) := by
    intro A _ n X Y σ k
    simp [prodList, List.map_take]
  have prodList_drop_eq : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (k : ℕ),
      (prodList X Y σ).drop k = ((List.finRange n).drop k).map (fun t => X (σ t) * Y t) := by
    intro A _ n X Y σ k
    simp [prodList, List.map_drop]
  have prodList_update_eq : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (j : Fin n) (v : A),
      (prodList (Function.update X (σ j) v) Y σ).prod =
        ((prodList X Y σ).take j.1).prod * (v * Y j) * ((prodList X Y σ).drop (j.1 + 1)).prod := by
    intro A _ n X Y σ j v
    dsimp only [prodList]
    conv_lhs => rw [finRange_split j]
    rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Function.update_self]
    have h1 : ((List.finRange n).take j.1).map (fun t => Function.update X (σ j) v (σ t) * Y t) =
        ((List.finRange n).take j.1).map (fun t => X (σ t) * Y t) := by
      refine List.map_congr_left fun t ht => ?_
      have hlt := mem_take_finRange ht
      have hne : σ t ≠ σ j := fun h => by have := congrArg Fin.val (σ.injective h); omega
      simp [Function.update_of_ne hne]
    have h2 : ((List.finRange n).drop (j.1 + 1)).map (fun t => Function.update X (σ j) v (σ t) * Y t) =
        ((List.finRange n).drop (j.1 + 1)).map (fun t => X (σ t) * Y t) := by
      refine List.map_congr_left fun t ht => ?_
      have hge := mem_drop_finRange ht
      have hne : σ t ≠ σ j := fun h => by have := congrArg Fin.val (σ.injective h); omega
      simp [Function.update_of_ne hne]
    rw [h1, h2, List.map_take, List.map_drop, ← mul_assoc]
  have prodList_update_mul_left : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (j : Fin n) (Z : A),
      (prodList (Function.update X (σ j) (Z * X (σ j))) Y σ).prod =
        ((prodList X Y σ).take j.1).prod * Z * ((prodList X Y σ).drop j.1).prod := by
    intro A _ n X Y σ j Z
    rw [prodList_update_eq]
    have hdrop : (prodList X Y σ).drop j.1 =
        (X (σ j) * Y j) :: (prodList X Y σ).drop (j.1 + 1) := by
      rw [prodList_drop_eq, prodList_drop_eq]
      have h2 : (List.finRange n).drop j.1 = j :: (List.finRange n).drop (j.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]
        simp [List.getElem_finRange]
      rw [h2, List.map_cons]
    rw [hdrop, List.prod_cons]
    simp [mul_assoc]
  have prodList_take_update_of_not_mem : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (j k : Fin n) (hkj : ¬ k.1 < j.1) (v : A),
      (prodList (Function.update X (σ k) v) Y σ).take j.1 = (prodList X Y σ).take j.1 := by
    intro A _ n X Y σ j k hkj v
    rw [prodList_take_eq, prodList_take_eq]
    refine List.map_congr_left fun t ht => ?_
    have hlt := mem_take_finRange ht
    have hne : σ t ≠ σ k := fun h => by have := congrArg Fin.val (σ.injective h); omega
    simp [Function.update_of_ne hne]
  have prodList_drop_update_of_lt : ∀ {A : Type} [Ring A] {n : ℕ}
      (X Y : Fin n → A) (σ : Equiv.Perm (Fin n)) (j k : Fin n) (hkj : k.1 < j.1) (v : A),
      (prodList (Function.update X (σ k) v) Y σ).drop j.1 = (prodList X Y σ).drop j.1 := by
    intro A _ n X Y σ j k hkj v
    rw [prodList_drop_eq, prodList_drop_eq]
    refine List.map_congr_left fun t ht => ?_
    have hge := mem_drop_finRange ht
    have hne : σ t ≠ σ k := fun h => by have := congrArg Fin.val (σ.injective h); omega
    simp [Function.update_of_ne hne]
  have razmyslovC_term_linear : ∀ {A : Type} [Ring A] {d : ℕ}
      (X Y : Fin (d * d) → A) (W : A) (σ : Equiv.Perm (Fin (d * d))) (i j : Fin (d * d)),
      ∃ (p q : A), ∀ v : A,
        ((prodList (Function.update X i v) Y σ).drop j.1).prod * W *
        ((prodList (Function.update X i v) Y σ).take j.1).prod = p * v * q := by
    intro A _ d X Y W σ i j
    set k := σ.symm i
    have hσk : σ k = i := σ.apply_symm_apply i
    rw [← hσk]
    by_cases hkj : k.1 < j.1
    · have hmem : k ∈ (List.finRange (d * d)).take j.1 := by
        rw [List.mem_iff_getElem]
        exact ⟨k.1, by simp; omega, by simp [List.getElem_finRange]⟩
      have hnd : ((List.finRange (d * d)).take j.1).Nodup :=
        (List.nodup_finRange _).take
      obtain ⟨p, q, hpq⟩ := list_prod_update_at _ (fun t => X (σ t) * Y t) k hnd hmem
      refine ⟨((prodList X Y σ).drop j.1).prod * W * p, Y k * q, fun v => ?_⟩
      rw [prodList_drop_update_of_lt X Y σ j k hkj v, prodList_take_eq]
      have hmap : ((List.finRange (d * d)).take j.1).map
          (fun t => Function.update X (σ k) v (σ t) * Y t) =
          ((List.finRange (d * d)).take j.1).map
          (Function.update (fun t => X (σ t) * Y t) k (v * Y k)) := by
        refine List.map_congr_left fun t _ => ?_
        by_cases htk : t = k
        · subst htk; simp
        · have hne : σ t ≠ σ k := fun h => htk (σ.injective h)
          simp [htk, hne]
      rw [hmap, hpq (v * Y k)]
      simp [mul_assoc]
    · have hmem : k ∈ (List.finRange (d * d)).drop j.1 := by
        rw [List.mem_iff_getElem]
        exact ⟨k.1 - j.1, by simp; omega, by
          rw [List.getElem_drop, List.getElem_finRange]
          exact Fin.ext (by dsimp; omega)⟩
      have hnd : ((List.finRange (d * d)).drop j.1).Nodup :=
        (List.nodup_finRange _).drop
      obtain ⟨p, q, hpq⟩ := list_prod_update_at _ (fun t => X (σ t) * Y t) k hnd hmem
      refine ⟨p, Y k * q * W * ((prodList X Y σ).take j.1).prod, fun v => ?_⟩
      rw [prodList_take_update_of_not_mem X Y σ j k hkj v, prodList_drop_eq]
      have hmap : ((List.finRange (d * d)).drop j.1).map
          (fun t => Function.update X (σ k) v (σ t) * Y t) =
          ((List.finRange (d * d)).drop j.1).map
          (Function.update (fun t => X (σ t) * Y t) k (v * Y k)) := by
        refine List.map_congr_left fun t _ => ?_
        by_cases htk : t = k
        · subst htk; simp
        · have hne : σ t ≠ σ k := fun h => htk (σ.injective h)
          simp [htk, hne]
      rw [hmap, hpq (v * Y k)]
      simp [mul_assoc]
  let capelliAlt : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (Y : Fin (d * d) → A),
      AlternatingMap ℂ A A (Fin (d * d)) := fun {A} _ _ d Y =>
    { toFun := fun X => capelli d X Y
      map_update_add' := fun X i x₁ x₂ => by
        simp only [capelli, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← smul_add]
        congr 1
        set j := σ.symm i
        have hσj : σ j = i := σ.apply_symm_apply i
        have hupd : ∀ v : A, Function.update X i v =
            @Function.update (Fin (d * d)) (fun _ => A) (instDecidableEqFin _) X (σ j) v := fun v => by
          ext k; by_cases hk : k = i <;> simp [Function.update, hk, hσj]
        rw [hupd, hupd, hupd, prodList_update_eq, prodList_update_eq, prodList_update_eq]
        simp [add_mul, mul_add]
      map_update_smul' := fun X i c x => by
        simp only [capelli, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [smul_comm]
        congr 1
        set j := σ.symm i
        have hσj : σ j = i := σ.apply_symm_apply i
        have hupd : ∀ v : A, Function.update X i v =
            @Function.update (Fin (d * d)) (fun _ => A) (instDecidableEqFin _) X (σ j) v := fun v => by
          ext k; by_cases hk : k = i <;> simp [Function.update, hk, hσj]
        rw [hupd, hupd, prodList_update_eq, prodList_update_eq]
        simp
      map_eq_zero_of_eq' := fun X i j hij hne => by
        let τ : Equiv.Perm (Fin (d * d)) := Equiv.swap i j
        have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
        have hcomp : ∀ σ : Equiv.Perm (Fin (d * d)), prodList X Y (τ * σ) = prodList X Y σ := by
          intro σ
          simp only [prodList]
          refine List.map_congr_left fun k _ => ?_
          simp only [Equiv.Perm.mul_apply, τ]
          by_cases h1 : σ k = i
          · simp [h1, hij]
          · by_cases h2 : σ k = j
            · simp [h2, hij]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hsum : capelli d X Y = - capelli d X Y := by
          conv_lhs =>
            dsimp only [capelli]
            rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
          change ∑ σ : Equiv.Perm (Fin (d * d)), (Equiv.Perm.sign (τ * σ) : ℤ) • (prodList X Y (τ * σ)).prod = _
          simp only [capelli, map_mul, hτ, neg_one_mul, Units.val_neg, neg_smul,
            Finset.sum_neg_distrib, hcomp]
        have h2 : (2 : ℂ) • capelli d X Y = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsum
        have h2' := congrArg ((2 : ℂ)⁻¹ • ·) h2
        simpa [smul_smul] using h2' }
  let razmyslovCAlt : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (Y : Fin (d * d) → A) (W : A),
      AlternatingMap ℂ A A (Fin (d * d)) := fun {A} _ _ d Y W =>
    { toFun := fun X => razmyslovC d X Y W
      map_update_add' := fun X i x₁ x₂ => by
        simp only [razmyslovC, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← smul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hupd : ∀ v : A, Function.update X i v =
            @Function.update (Fin (d * d)) (fun _ => A) (instDecidableEqFin _) X i v := fun v => by
          ext k; by_cases hk : k = i <;> simp [Function.update, hk]
        rw [hupd, hupd, hupd]
        obtain ⟨p, q, hpq⟩ := razmyslovC_term_linear X Y W σ i j
        rw [hpq (x₁ + x₂), hpq x₁, hpq x₂]
        simp [mul_add, add_mul]
      map_update_smul' := fun X i c x => by
        simp only [razmyslovC, Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]
        congr 1
        have hupd : ∀ v : A, Function.update X i v =
            @Function.update (Fin (d * d)) (fun _ => A) (instDecidableEqFin _) X i v := fun v => by
          ext k; by_cases hk : k = i <;> simp [Function.update, hk]
        rw [hupd, hupd]
        obtain ⟨p, q, hpq⟩ := razmyslovC_term_linear X Y W σ i j
        rw [hpq (c • x), hpq x]
        simp
      map_eq_zero_of_eq' := fun X i j hij hne => by
        let τ : Equiv.Perm (Fin (d * d)) := Equiv.swap i j
        have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
        have hcomp : ∀ σ : Equiv.Perm (Fin (d * d)), prodList X Y (τ * σ) = prodList X Y σ := by
          intro σ
          simp only [prodList]
          refine List.map_congr_left fun k _ => ?_
          simp only [Equiv.Perm.mul_apply, τ]
          by_cases h1 : σ k = i
          · simp [h1, hij]
          · by_cases h2 : σ k = j
            · simp [h2, hij]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hsum : razmyslovC d X Y W = - razmyslovC d X Y W := by
          conv_lhs =>
            dsimp only [razmyslovC]
            rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
          change ∑ σ : Equiv.Perm (Fin (d * d)), (Equiv.Perm.sign (τ * σ) : ℤ) •
            ∑ k : Fin (d * d), ((prodList X Y (τ * σ)).drop k.1).prod * W *
              ((prodList X Y (τ * σ)).take k.1).prod = _
          simp only [razmyslovC, map_mul, hτ, neg_one_mul, Units.val_neg, neg_smul,
            Finset.sum_neg_distrib, hcomp]
        have h2 : (2 : ℂ) • razmyslovC d X Y W = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hsum
        have h2' := congrArg ((2 : ℂ)⁻¹ • ·) h2
        simpa [smul_smul] using h2' }
  let stdMat : ∀ {d : ℕ}, Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun {d} p q =>
    Matrix.of fun i j => if i = p ∧ j = q then 1 else 0
  have stdMat_mul : ∀ {d : ℕ} (a b c e : Fin d),
      stdMat a b * stdMat c e = if b = c then stdMat a e else 0 := by
    intro d a b c e
    ext i j
    simp only [Matrix.mul_apply, stdMat, Matrix.of_apply]
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte, Matrix.of_apply]
      rw [Finset.sum_eq_single b]
      · by_cases hi : i = a <;> by_cases hj : j = e <;> simp [hi, hj]
      · intro k _ hkb; simp [hkb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkb : k = b
      · subst hkb; simp [hbc]
      · simp [hkb]
  have stdMat_trace : ∀ {d : ℕ} (p q : Fin d),
      Matrix.trace (stdMat p q) = if q = p then 1 else 0 := by
    intro d p q
    simp only [Matrix.trace, Matrix.diag_apply, stdMat, Matrix.of_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq; simp [hiq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hqp, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬ (i = p ∧ i = q) := fun ⟨h1, h2⟩ => hqp (h2.symm.trans h1)
      simp [this]
  let matBasis : ∀ d : ℕ, Module.Basis (Fin (d * d)) ℂ (Matrix (Fin d) (Fin d) ℂ) := fun d =>
    (Matrix.stdBasis ℂ (Fin d) (Fin d)).reindex finProdFinEquiv
  have trace_mulLeft_matrix : ∀ (d : ℕ) (W : Matrix (Fin d) (Fin d) ℂ),
      LinearMap.trace ℂ (Matrix (Fin d) (Fin d) ℂ) (LinearMap.mulLeft ℂ W) =
        (d : ℂ) * Matrix.trace W := by
    intro d W
    let b := Matrix.stdBasis ℂ (Fin d) (Fin d)
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    have hdiag : ∀ x : Fin d × Fin d,
        LinearMap.toMatrix b b (LinearMap.mulLeft ℂ W) x x = W x.1 x.1 := by
      intro x
      rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
      change b.repr (W * b x) x = W x.1 x.1
      have hrepr : ∀ M : Matrix (Fin d) (Fin d) ℂ, b.repr M x = M x.1 x.2 := fun M => by
        simp [b, Matrix.stdBasis]
      have hb_apply : ∀ k : Fin d, b x k x.2 = if k = x.1 then 1 else 0 := fun k => by
        by_cases hkx : k = x.1 <;> simp [b, Matrix.stdBasis, hkx]
      rw [hrepr, Matrix.mul_apply]
      simp_rw [hb_apply]
      rw [Finset.sum_eq_single x.1]
      · simp
      · intro k _ hkx; simp [hkx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [Matrix.diag_apply, hdiag]
    rw [Fintype.sum_prod_type_right]
    simp [Matrix.trace, Matrix.diag_apply, Finset.sum_const, nsmul_eq_mul]
  have razmyslovC_eq_zero_of_lt : ∀ {k d : ℕ}, k < d →
      ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ),
        razmyslovC d X Y W = 0 := by
    intro k d hkd X Y W
    change (razmyslovCAlt d Y W) X = 0
    exact _l54 (matBasis k) (Nat.mul_lt_mul_of_lt_of_lt hkd hkd)
      (razmyslovCAlt d Y W) X
  have razmyslovC_matrix_eq_scalar : ∀ (d : ℕ)
      (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ),
      razmyslovC d X Y W =
        ((d : ℂ) * Matrix.trace (W * capelli d X Y)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro d X Y W
    ext q p
    have hcap_trace : ∀ Z : Matrix (Fin d) (Fin d) ℂ,
        ∑ σ : Equiv.Perm (Fin (d * d)), (Equiv.Perm.sign σ : ℤ) •
          ∑ j : Fin (d * d),
            ((prodList X Y σ).take j.1).prod * Z * ((prodList X Y σ).drop j.1).prod =
          ((d : ℂ) * Matrix.trace Z) • capelli d X Y := by
      intro Z
      have h1 := _l4 (matBasis d) (capelliAlt d Y)
        (LinearMap.mulLeft ℂ Z) X
      rw [trace_mulLeft_matrix] at h1
      change ∑ i : Fin (d * d), capelli d (Function.update X i (Z * X i)) Y =
          ((d : ℂ) * Matrix.trace Z) • capelli d X Y at h1
      rw [← h1]
      simp only [capelli]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.smul_sum]
      congr 1
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (prodList_update_mul_left X Y σ j Z).symm
    have hentry : ∀ (A_m B_m : Matrix (Fin d) (Fin d) ℂ),
        (B_m * W * A_m) q p =
          ∑ l : Fin d, ∑ i : Fin d, W l i * (A_m * stdMat p q * B_m) i l := by
      intro A_m B_m
      simp only [Matrix.mul_apply, stdMat, Matrix.of_apply]
      have hinner : ∀ i l : Fin d,
          (∑ x : Fin d, (∑ y : Fin d, A_m i y * if y = p ∧ x = q then (1 : ℂ) else 0) * B_m x l) =
            A_m i p * B_m q l := by
        intro i l
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro y _ hyp; simp [hyp]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hxq
          have : ∀ y : Fin d, (if y = p ∧ x = q then (1 : ℂ) else 0) = 0 := fun y => by simp [hxq]
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      calc
        ∑ i : Fin d, (∑ l : Fin d, B_m q l * W l i) * A_m i p
            = ∑ i : Fin d, ∑ l : Fin d, B_m q l * W l i * A_m i p := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
        _ = ∑ l : Fin d, ∑ i : Fin d, W l i * (A_m i p * B_m q l) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    have hLHS : (razmyslovC d X Y W) q p =
        ∑ l : Fin d, ∑ i : Fin d, W l i *
          (∑ σ : Equiv.Perm (Fin (d * d)), (Equiv.Perm.sign σ : ℤ) •
            ∑ j : Fin (d * d),
              ((prodList X Y σ).take j.1).prod * stdMat p q *
              ((prodList X Y σ).drop j.1).prod) i l := by
      have hsm : ∀ (z : ℤ) (M : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d), (z • M) a b = (z : ℂ) * M a b :=
        fun z M a b => by simp [zsmul_eq_mul]
      simp only [razmyslovC, Matrix.sum_apply, hsm]
      simp_rw [hentry, Finset.mul_sum]
      calc
        ∑ σ : Equiv.Perm (Fin (d * d)), ∑ j : Fin (d * d), ∑ l : Fin d, ∑ i : Fin d,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * (W l i * (((prodList X Y σ).take j.1).prod * stdMat p q *
              ((prodList X Y σ).drop j.1).prod) i l)
            = ∑ l : Fin d, ∑ i : Fin d, ∑ σ : Equiv.Perm (Fin (d * d)), ∑ j : Fin (d * d),
                W l i * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (((prodList X Y σ).take j.1).prod * stdMat p q *
                  ((prodList X Y σ).drop j.1).prod) i l) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
              rfl
    rw [hLHS, hcap_trace (stdMat p q), stdMat_trace]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hqp]
  have razmyslovC_matrix_ne_zero : ∀ (d : ℕ), 0 < d →
      ∃ (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ),
        razmyslovC d X Y W = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro d hd
    let idx : Fin (d * d) → Fin d × Fin d := finProdFinEquiv.symm
    let r : Fin (d * d) → Fin d := fun k => (idx k).1
    let s : Fin (d * d) → Fin d := fun k => (idx k).2
    let X : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ := fun k => stdMat (r k) (s k)
    let nextR : Fin (d * d) → Fin d := fun k =>
      if h : k.1 + 1 < d * d then r ⟨k.1 + 1, h⟩ else ⟨0, hd⟩
    let Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ := fun k => stdMat (s k) (nextR k)
    let W : Matrix (Fin d) (Fin d) ℂ := stdMat ⟨0, hd⟩ ⟨0, hd⟩
    refine ⟨X, Y, W, ?_⟩
    rw [razmyslovC_matrix_eq_scalar]
    have hd2 : 0 < d * d := Nat.mul_pos hd hd
    have hr0 : r ⟨0, hd2⟩ = ⟨0, hd⟩ := by
      have : finProdFinEquiv (⟨0, hd⟩, ⟨0, hd⟩) = ⟨0, hd2⟩ := by
        ext; simp [finProdFinEquiv]
      have hinv : idx ⟨0, hd2⟩ = (⟨0, hd⟩, ⟨0, hd⟩) := by
        dsimp [idx]; rw [← this, Equiv.symm_apply_apply]
      simp [r, hinv]
    have hprod_id : (prodList X Y 1).prod = stdMat ⟨0, hd⟩ ⟨0, hd⟩ := by
      have htake_prod : ∀ m (hm : m ≤ d * d) (hm0 : 0 < m),
          ((prodList X Y 1).take m).prod = stdMat ⟨0, hd⟩ (nextR ⟨m - 1, by omega⟩) := by
        intro m
        induction m with
        | zero => intro _ hm0; omega
        | succ m ih =>
          intro hm _
          cases m with
          | zero =>
            have h1 : (List.finRange (d * d)).take 1 = [⟨0, hd2⟩] := by
              refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
              have hi0 : i = 0 := by
                simp only [List.length_take, List.length_finRange] at hi
                omega
              subst hi0; simp [List.getElem_finRange]
            rw [prodList_take_eq, h1, List.map_singleton, List.prod_singleton]
            simp [X, Y, stdMat_mul, hr0]
          | succ m' =>
            have hstep : (List.finRange (d * d)).take (m' + 2) =
                (List.finRange (d * d)).take (m' + 1) ++ [⟨m' + 1, by omega⟩] := by
              refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
              by_cases him : i < m' + 1
              · rw [List.getElem_append_left (by simp; omega)]
                simp [List.getElem_finRange]
              · have hieq : i = m' + 1 := by simp at hi; omega
                subst hieq
                rw [List.getElem_append_right (by simp)]
                simp [List.getElem_finRange]
            rw [prodList_take_eq, hstep, List.map_append, List.map_singleton,
                List.prod_append, List.prod_singleton, ← prodList_take_eq, ih (by omega) (by omega)]
            have hxy : X ((1 : Equiv.Perm (Fin (d * d))) ⟨m' + 1, by omega⟩) * Y ⟨m' + 1, by omega⟩ =
                stdMat (r ⟨m' + 1, by omega⟩) (nextR ⟨m' + 1, by omega⟩) := by
              simp [X, Y, stdMat_mul]
            rw [hxy, stdMat_mul]
            have hnext : nextR ⟨m', by omega⟩ = r ⟨m' + 1, by omega⟩ := by
              simp [nextR, show m' + 1 < d * d by omega]
            simp [hnext]
      have hfull := htake_prod (d * d) le_rfl hd2
      rw [List.take_of_length_le (by simp [prodList])] at hfull
      rw [hfull]
      have hlast : nextR ⟨d * d - 1, by omega⟩ = ⟨0, hd⟩ := by
        simp [nextR, show ¬ (d * d - 1 + 1 < d * d) by omega]
      rw [hlast]
    have hprod_ne : ∀ σ : Equiv.Perm (Fin (d * d)), σ ≠ 1 → (prodList X Y σ).prod = 0 := by
      intro σ hσne
      by_contra hnz
      have hfactor : ∀ k : Fin (d * d), s (σ k) = s k := by
        intro k
        by_contra hsk
        have h0 : X (σ k) * Y k = 0 := by simp [X, Y, stdMat_mul, hsk]
        have hmem : (0 : Matrix (Fin d) (Fin d) ℂ) ∈ prodList X Y σ := by
          rw [← h0]; exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
        exact hnz (List.prod_eq_zero hmem)
      have hadj : ∀ (k : ℕ) (hk : k + 1 < d * d),
          r (σ ⟨k + 1, hk⟩) = r ⟨k + 1, hk⟩ := by
        intro k hk
        by_contra hrk
        have hpair : (X (σ ⟨k, by omega⟩) * Y ⟨k, by omega⟩) *
            (X (σ ⟨k + 1, hk⟩) * Y ⟨k + 1, hk⟩) = 0 := by
          simp only [X, Y, stdMat_mul, hfactor, ↓reduceIte]
          have hnext : nextR ⟨k, by omega⟩ = r ⟨k + 1, hk⟩ := by simp [nextR, hk]
          rw [hnext]
          simp [Ne.symm hrk]
        have hsplit : List.finRange (d * d) =
            (List.finRange (d * d)).take k ++
            ⟨k, by omega⟩ :: ⟨k + 1, hk⟩ :: (List.finRange (d * d)).drop (k + 2) := by
          have h1 := finRange_split (⟨k, by omega⟩ : Fin (d * d))
          have h2 : (List.finRange (d * d)).drop (k + 1) =
              ⟨k + 1, hk⟩ :: (List.finRange (d * d)).drop (k + 2) := by
            rw [List.drop_eq_getElem_cons (by simp; exact hk)]
            simp [List.getElem_finRange]
          simpa [h2] using h1
        have hzero : (prodList X Y σ).prod = 0 := by
          dsimp only [prodList]
          rw [hsplit, List.map_append, List.map_cons, List.map_cons,
              List.prod_append, List.prod_cons, List.prod_cons]
          have hassoc : ∀ (u a b v : Matrix (Fin d) (Fin d) ℂ),
              u * (a * (b * v)) = u * ((a * b) * v) := fun u a b v => by simp [mul_assoc]
          rw [hassoc, hpair, zero_mul, mul_zero]
        exact hnz hzero
      have hfix_pos : ∀ (k : Fin (d * d)), 0 < k.1 → σ k = k := by
        intro k hk
        apply finProdFinEquiv.symm.injective
        apply Prod.ext
        · have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (d * d)) = k := Fin.ext (by dsimp; omega)
          have := hadj (k.1 - 1) (by omega)
          simpa [hkeq, r, idx] using this
        · exact hfactor k
      have hσ1 : σ = 1 := by
        ext k
        by_cases hk0 : 0 < k.1
        · exact congrArg Fin.val (hfix_pos k hk0)
        · have hkeq : k = ⟨0, hd2⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          by_contra h0ne
          have hpos : 0 < (σ ⟨0, hd2⟩).1 := Nat.pos_of_ne_zero (by simpa using h0ne)
          have := hfix_pos (σ ⟨0, hd2⟩) hpos
          have := σ.injective this
          exact h0ne (congrArg Fin.val this)
      exact hσne hσ1
    have hcap : capelli d X Y = stdMat ⟨0, hd⟩ ⟨0, hd⟩ := by
      dsimp only [capelli]
      rw [Finset.sum_eq_single 1]
      · simp [hprod_id]
      · intro σ _ hσ1; simp [hprod_ne σ hσ1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcap]
    have hWcap : W * stdMat ⟨0, hd⟩ ⟨0, hd⟩ = stdMat ⟨0, hd⟩ ⟨0, hd⟩ := by
      simp [W, stdMat_mul]
    rw [hWcap, stdMat_trace]
    simp
  have razmyslovC_ne_zero_of_ge : ∀ {d k : ℕ}, 0 < d → d ≤ k →
      ∃ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ),
        razmyslovC d X Y W ≠ 0 := by
    intro d k hd hdk
    obtain ⟨X₀, Y₀, W₀, hW₀⟩ := razmyslovC_matrix_ne_zero d hd
    let emb : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin k) (Fin k) ℂ :=
      fun M => Matrix.of fun i j =>
        if hi : i.1 < d then if hj : j.1 < d then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    have hemb_add : ∀ A B, emb (A + B) = emb A + emb B := fun A B => by
      ext i j; dsimp [emb]; by_cases hi : i.1 < d <;> by_cases hj : j.1 < d <;> simp [hi, hj]
    have hemb_zsmul : ∀ (z : ℤ) A, emb (z • A) = z • emb A := fun z A => by
      ext i j; dsimp [emb]; by_cases hi : i.1 < d <;> by_cases hj : j.1 < d <;> simp [hi, hj]
    have hemb_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ),
        emb (∑ x ∈ s, f x) = ∑ x ∈ s, emb (f x) := fun s f => by
      classical
      induction s using Finset.induction_on with
      | empty => ext i j; simp [emb]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hemb_add, ih]
    have hemb_mul : ∀ A B, emb (A * B) = emb A * emb B := fun A B => by
      ext i j
      by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
      · simp only [emb, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
        let f : Fin d → Fin k := fun x => ⟨x.1, lt_of_lt_of_le x.2 hdk⟩
        have hf_inj : Function.Injective f := fun a b h =>
          Fin.ext (show (f a).1 = (f b).1 from congrArg Fin.val h)
        have hsub : (Finset.univ : Finset (Fin k)) ⊇ Finset.univ.image f := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · conv_rhs => rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [f, x.2]
        · intro x _ hx
          by_cases hxd : x.1 < d
          · exfalso; apply hx; rw [Finset.mem_image]
            exact ⟨⟨x.1, hxd⟩, Finset.mem_univ _, rfl⟩
          · simp [hxd]
      · simp only [emb, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
        exact (Finset.sum_eq_zero fun x _ => by simp).symm
      · simp only [emb, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
        exact (Finset.sum_eq_zero fun x _ => by simp).symm
      · simp only [emb, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
        exact (Finset.sum_eq_zero fun x _ => by simp).symm
    have hemb_list : ∀ l : List (Matrix (Fin d) (Fin d) ℂ),
        l ≠ [] → (l.map emb).prod = emb l.prod := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _
        cases t with
        | nil => simp
        | cons b t' =>
          rw [List.map_cons, List.prod_cons, List.prod_cons, ih (List.cons_ne_nil _ _), ← hemb_mul]
    have hemb_C : razmyslovC d (emb ∘ X₀) (emb ∘ Y₀) (emb W₀) =
        emb (razmyslovC d X₀ Y₀ W₀) := by
      have hprod_map : ∀ σ : Equiv.Perm (Fin (d * d)),
          prodList (emb ∘ X₀) (emb ∘ Y₀) σ = (prodList X₀ Y₀ σ).map emb := fun σ => by
        simp only [prodList, List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [Function.comp, hemb_mul]
      simp only [razmyslovC]
      rw [hemb_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hemb_zsmul]
      congr 1
      rw [hemb_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprod_map σ, ← List.map_drop, ← List.map_take]
      have hdrop_ne : (prodList X₀ Y₀ σ).drop j.1 ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [prodList, List.length_drop, List.length_map, List.length_finRange,
          List.length_nil] at hlen
        omega
      rw [hemb_list _ hdrop_ne]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, List.take_zero, List.map_nil, List.prod_nil, mul_one]
        rw [← hemb_mul]
      · have htake_ne : (prodList X₀ Y₀ σ).take j.1 ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [prodList, List.length_take, List.length_map, List.length_finRange,
            List.length_nil] at hlen
          omega
        rw [hemb_list _ htake_ne, ← hemb_mul, ← hemb_mul]
    refine ⟨emb ∘ X₀, emb ∘ Y₀, emb W₀, ?_⟩
    rw [hemb_C, hW₀]
    intro h0
    have h10 : (d : ℂ) = 0 := by
      have := congrFun (congrFun h0 ⟨0, lt_of_lt_of_le hd hdk⟩) ⟨0, lt_of_lt_of_le hd hdk⟩
      simpa [emb, hd] using this
    exact Nat.cast_ne_zero.mpr hd.ne' h10
  let univTrace : ∀ (d : ℕ) {A : Type} [Ring A],
      (Fin (d * d) → A) → (Fin (d * d) → A) → A → A → A :=
    fun d {A} _ X Y W a =>
      ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W
  have razmyslovC_matrix_is_scalar :
      ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ),
        ∃ μ : ℂ, razmyslovC d X Y W = μ • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    fun d X Y W => ⟨_, razmyslovC_matrix_eq_scalar d X Y W⟩
  have razmyslovC_linearIndependent : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ)
      (X Y : Fin (d * d) → A) (W : A), razmyslovC d X Y W ≠ 0 → LinearIndependent ℂ X :=
    fun {A} _ _ d X Y W hne => _l14 (razmyslovCAlt d Y W) X hne
  have univTrace_def : ∀ {A : Type} [Ring A] (d : ℕ) (X Y : Fin (d * d) → A) (W a : A),
      univTrace d X Y W a = ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W :=
    fun _ _ _ _ _ => rfl
  have univTrace_map : ∀ {A B : Type} [Ring A] [Ring B] (f : A →+* B) (d : ℕ)
      (X Y : Fin (d * d) → A) (W a : A),
      f (univTrace d X Y W a) = univTrace d (f ∘ X) (f ∘ Y) (f W) (f a) := by
    intro A B _ _ f d X Y W a
    simp only [univTrace, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [razmyslovC_map]
    have hcomp : f ∘ Function.update X j (a * X j) =
        Function.update (f ∘ X) j (f a * (f ∘ X) j) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [Function.comp]
      · simp [hk, Function.comp]
    rw [hcomp]
  have univTrace_one : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W : A),
      univTrace d X Y W 1 = ((d * d : ℕ) : ℂ) • razmyslovC d X Y W := by
    intro A _ _ d X Y W
    dsimp only [univTrace]
    simp only [one_mul, Function.update_eq_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have razmyslovC_update_central_mul : ∀ {A : Type} [Ring A] {d : ℕ} (X Y : Fin (d * d) → A) (W : A)
      (i : Fin (d * d)) (z : A), (∀ x : A, z * x = x * z) →
      razmyslovC d (Function.update X i (z * X i)) Y W = z * razmyslovC d X Y W := by
    intro A _ d X Y W i z hz
    simp only [razmyslovC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_smul_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨p, q, hpq⟩ := razmyslovC_term_linear X Y W σ i j
    have h1 := hpq (z * X i)
    have h2 := hpq (X i)
    rw [Function.update_eq_self] at h2
    rw [h1, h2]
    rw [← mul_assoc p z, ← hz p]
    simp only [mul_assoc]
  have univTrace_mul_central : ∀ {A : Type} [Ring A] (d : ℕ) (X Y : Fin (d * d) → A) (W a z : A),
      (∀ x : A, z * x = x * z) → univTrace d X Y W (z * a) = z * univTrace d X Y W a := by
    intro A _ d X Y W a z hz
    dsimp only [univTrace]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : Function.update X j (z * a * X j) =
        Function.update (Function.update X j (a * X j)) j (z * (Function.update X j (a * X j) j)) := by
      simp [mul_assoc]
    rw [h1, razmyslovC_update_central_mul _ _ _ _ _ hz]
  have univTrace_add : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W a b : A),
      univTrace d X Y W (a + b) = univTrace d X Y W a + univTrace d X Y W b := by
    intro A _ _ d X Y W a b
    dsimp only [univTrace]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hupd : Function.update X j ((a + b) * X j) =
        Function.update X j (a * X j + b * X j) := by
      ext k; by_cases hk : k = j <;> simp [hk, add_mul]
    rw [hupd]
    exact (razmyslovCAlt d Y W).map_update_add X j (a * X j) (b * X j)
  have univTrace_smul : ∀ {A : Type} [Ring A] [Algebra ℂ A] (d : ℕ) (X Y : Fin (d * d) → A) (W : A) (μ : ℂ) (a : A),
      univTrace d X Y W (μ • a) = μ • univTrace d X Y W a := by
    intro A _ _ d X Y W μ a
    dsimp only [univTrace]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hupd : Function.update X j ((μ • a) * X j) =
        Function.update X j (μ • (a * X j)) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [hupd]
    exact (razmyslovCAlt d Y W).map_update_smul X j μ (a * X j)
  have univTrace_matrix_eq : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ),
      univTrace d X Y W a = ((d : ℂ) * Matrix.trace a) • razmyslovC d X Y W := by
    intro d X Y W a
    have h := _l4 (matBasis d) (razmyslovCAlt d Y W)
      (LinearMap.mulLeft ℂ a) X
    rw [trace_mulLeft_matrix] at h
    simpa [univTrace, razmyslovCAlt] using h
  exact ⟨razmyslovC, univTrace, razmyslovC_map, razmyslovC_eq_zero_of_lt, razmyslovC_ne_zero_of_ge,
    razmyslovC_matrix_is_scalar, razmyslovC_linearIndependent, univTrace_def, univTrace_map,
    univTrace_one, univTrace_mul_central, univTrace_add, univTrace_smul, univTrace_matrix_eq⟩
end R2R
namespace R2Bridge
open Topology Metric
section P1QB
lemma norm_mul_le_quotient {A : Type*} [NormedRing A]
    (J : Ideal A) [J.IsTwoSided] (x y : A ⧸ J) :
    @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm (x * y) ≤
      @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm x *
        @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm y := by
  letI : SeminormedAddCommGroup (A ⧸ J) := Submodule.Quotient.seminormedAddCommGroup J
  refine le_of_forall_pos_le_add fun ε hε => by
    have hcont := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
      (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
    rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
    simp only [dist, abs_sub_lt_iff] at h
    specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J a]⟩
      ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J b]⟩
    calc
      ‖Submodule.Quotient.mk (p := J) a * Submodule.Quotient.mk (p := J) b‖
          = ‖Submodule.Quotient.mk (p := J) (a * b)‖ := rfl
      _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le J (a * b)
      _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
      _ ≤ ‖Submodule.Quotient.mk (p := J) a‖ * ‖Submodule.Quotient.mk (p := J) b‖ + ε :=
          (sub_lt_iff_lt_add'.mp h.1).le
lemma quotient_fg_of_maximal {A : Type*} [Ring A] (J : Ideal A) [J.IsTwoSided]
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (M : Ideal (A ⧸ J)) (hM : M.IsMaximal) : M.FG := by
  classical
  let q : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  let M' : Ideal A := M.comap q
  have hM' : M'.IsMaximal := by
    rw [Ideal.isMaximal_def]
    refine ⟨fun htop => hM.ne_top ?_, fun K hK => ?_⟩
    · rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) ∈ M' := htop ▸ Submodule.mem_top
      simpa [M', q] using h1
    · have hle : M ≤ Ideal.map q K := by
        intro y hy
        obtain ⟨x, rfl⟩ := hsurj y
        exact Ideal.mem_map_of_mem q (hK.le hy)
      have hlt : M < Ideal.map q K := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        obtain ⟨x, hxK, hxM'⟩ := SetLike.exists_of_lt hK
        have hqx : q x ∈ M := heq ▸ Ideal.mem_map_of_mem q hxK
        exact hxM' hqx
      have htop : Ideal.map q K = ⊤ := hM.out.2 _ hlt
      rw [Ideal.eq_top_iff_one] at htop ⊢
      have hJle : J ≤ K := by
        intro z hz
        apply hK.le
        change q z ∈ M
        have : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
        rw [this]
        exact M.zero_mem
      have h1map : (1 : A ⧸ J) ∈ Ideal.map q K := htop
      rw [Ideal.map_eq_submodule_map] at h1map
      obtain ⟨x, hxK, hqx⟩ := Submodule.mem_map.mp h1map
      have hqx' : Ideal.Quotient.mk J x = 1 := hqx
      have hsub : 1 - x ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hqx', sub_self]
      have hsubK : 1 - x ∈ K := hJle hsub
      simpa using K.add_mem hsubK hxK
  obtain ⟨S, hS⟩ := hDZ M' hM'
  refine ⟨S.image q, ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨x, hxS, rfl⟩ := hy
    have hxM' : x ∈ M' := by rw [← hS]; exact Ideal.subset_span hxS
    exact hxM'
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    have hxM' : x ∈ Ideal.span (S : Set A) := hS.symm ▸ hy
    rw [Ideal.mem_span] at hxM' ⊢
    intro P hP
    have hcomap : (S : Set A) ⊆ (P.comap q : Set A) := fun s hs =>
      hP (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hs))
    exact hxM' (P.comap q) hcomap
end P1QB
section P2PM
theorem _l2 {A : Type*} [Ring A] [Algebra ℂ A]
    (M Q : Ideal A) (hM : M.IsMaximal) [Q.IsTwoSided]
    (hQ : ∀ a : A, a ∈ Q ↔ ∀ x : A, a * x ∈ M)
    (hfin : Module.Finite ℂ (A ⧸ Q)) :
    ∃ k : ℕ, 0 < k ∧ Nonempty ((A ⧸ Q) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) := by
  have leftIdealCore_le_M : Q ≤ M := fun a ha => by simpa using (hQ a).mp ha 1
  have le_leftIdealCore_M : ∀ {I : Ideal A} [I.IsTwoSided], I ≤ M → I ≤ Q :=
    fun {_} _ hIM _ ha => (hQ _).mpr fun x => hIM (Ideal.mul_mem_right x _ ha)
  let leftActionOnQuot : A →ₐ[ℂ] Module.End ℂ (A ⧸ M) :=
    { toFun := fun a =>
        { toFun := fun v => a • v
          map_add' := fun u v => smul_add a u v
          map_smul' := fun c v => by
            induction v using Submodule.Quotient.induction_on with
            | H x =>
              change a • (c • (Submodule.Quotient.mk x : A ⧸ M)) =
                c • (a • (Submodule.Quotient.mk x : A ⧸ M))
              rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
                  ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
                  smul_eq_mul, smul_eq_mul, Algebra.mul_smul_comm] }
      map_one' := LinearMap.ext fun v => one_smul A v
      map_mul' := fun a b => LinearMap.ext fun v => mul_smul a b v
      map_zero' := LinearMap.ext fun v => zero_smul A v
      map_add' := fun a b => LinearMap.ext fun v => add_smul a b v
      commutes' := fun c => LinearMap.ext fun v => by
        change (algebraMap ℂ A c) • v = c • v
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul] }
  let B := A ⧸ Q
  let q : A →ₐ[ℂ] B :=
    { Ideal.Quotient.mk Q with
      commutes' := fun _ => rfl }
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  let M' : Ideal B := M.map q.toRingHom
  have hM'_comap : M'.comap q.toRingHom = M := by
    apply le_antisymm
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q.toRingHom hq_surj] at ha
      obtain ⟨b, hbM, hba⟩ := ha
      have hdiff : a - b ∈ Q := by
        rw [← Ideal.Quotient.eq]
        exact hba.symm
      simpa using M.add_mem (leftIdealCore_le_M hdiff) hbM
    · intro a ha
      exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q.toRingHom ha)
  have hM'_max : M'.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun L x hML hxM hxL => ?_⟩
    · intro h1M'
      have h1M : (1 : A) ∈ M := by
        rw [← hM'_comap, Ideal.mem_comap, map_one]
        exact h1M'
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
    · obtain ⟨a, rfl⟩ := hq_surj x
      have haM : a ∉ M := fun haM => hxM (Ideal.mem_map_of_mem q.toRingHom haM)
      have hM_le : M ≤ L.comap q.toRingHom := fun b hb => hML (Ideal.mem_map_of_mem q.toRingHom hb)
      have h1_comap : (1 : A) ∈ L.comap q.toRingHom :=
        (Ideal.isMaximal_iff.mp hM).2 (L.comap q.toRingHom) a hM_le haM hxL
      simpa using h1_comap
  have hcore_M' : ∀ b : B, (∀ y : B, b * y ∈ M') → b = 0 := by
    intro b hb
    obtain ⟨a, rfl⟩ := hq_surj b
    change Ideal.Quotient.mk Q a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hQ]
    intro y
    have hy : q (a * y) ∈ M' := by
      rw [map_mul]
      exact hb (q y)
    rwa [← hM'_comap, Ideal.mem_comap]
  have hjacB : Ring.jacobson B = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    rw [Submodule.mem_bot]
    exact hcore_M' b fun y =>
      Ring.jacobson_le_of_isMaximal M' (Ideal.mul_mem_right y (Ring.jacobson B) hb)
  let V := A ⧸ M
  have hV_nt : Nontrivial V := ⟨⟨M.mkQ 1, 0, fun h => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h)⟩⟩
  let ρA := leftActionOnQuot
  have hρ_ker : Q ≤ RingHom.ker ρA.toRingHom := by
    intro a ha
    rw [RingHom.mem_ker]
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.mkQ M (a * x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (hQ a).mp ha x
  let ρ : B →ₐ[ℂ] Module.End ℂ V :=
    { Ideal.Quotient.lift Q ρA.toRingHom hρ_ker with
      commutes' := fun c => ρA.commutes c }
  have hρ_inj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨a, rfl⟩ := hq_surj b
    change Ideal.Quotient.mk Q a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hQ]
    intro x
    have hv : ρ (q a) (M.mkQ x) = 0 := by rw [hb]; rfl
    change M.mkQ (a * x) = 0 at hv
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
  have : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  have hssB : IsSemisimpleRing B := by
    have : IsSemisimpleRing (B ⧸ Ring.jacobson B) := inferInstance
    let eBot : (B ⧸ Ring.jacobson B) ≃+* B :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift (Ring.jacobson B) (RingHom.id B) (fun _ h => by
          rwa [hjacB, Submodule.mem_bot] at h))
        ⟨fun x y hxy => by
          obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
          change x' = y' at hxy
          rw [hxy],
         fun b => ⟨Ideal.Quotient.mk _ b, rfl⟩⟩
    exact eBot.isSemisimpleRing
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ B
  let e_idem : Fin n → B := fun i => e.symm (Pi.single i 1)
  have he_central : ∀ i (b : B), e_idem i * b = b * e_idem i := fun i b => by
    apply e.injective
    funext j
    simp only [e_idem, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have he_idem : ∀ i, e_idem i * e_idem i = e_idem i := fun i => by
    apply e.injective
    funext j
    simp only [e_idem, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have he_orth : ∀ i j, i ≠ j → e_idem i * e_idem j = 0 := fun i j hij => by
    apply e.injective
    funext k
    simp only [e_idem, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, map_zero, Pi.zero_apply]
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hki]
  have he_sum : ∑ i : Fin n, e_idem i = 1 := by
    apply e.injective
    rw [map_sum, map_one]
    funext i
    simp [e_idem, Finset.sum_apply]
  have : IsSimpleModule A V := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
  have he_action : ∀ i : Fin n, ρ (e_idem i) = 0 ∨ ρ (e_idem i) = 1 := by
    intro i
    let K_i : Submodule A V :=
      { carrier := { v : V | ρ (e_idem i) v = 0 }
        zero_mem' := map_zero _
        add_mem' := fun {u v} hu hv => by
          change ρ (e_idem i) (u + v) = 0
          rw [map_add]
          rw [hu, hv, add_zero]
        smul_mem' := fun a {v} hv => by
          have ha : a • v = ρ (q a) v := rfl
          change ρ (e_idem i) (a • v) = 0
          rw [ha, ← Module.End.mul_apply, ← map_mul, he_central i (q a), map_mul,
            Module.End.mul_apply, hv, map_zero] }
    rcases eq_bot_or_eq_top K_i with hbot | htop
    · right
      refine LinearMap.ext fun v => ?_
      have hv_mem : ρ (1 - e_idem i) v ∈ K_i := by
        change ρ (e_idem i) (ρ (1 - e_idem i) v) = 0
        rw [← Module.End.mul_apply, ← map_mul, mul_sub, mul_one, he_idem i, sub_self, map_zero]
        rfl
      rw [hbot, Submodule.mem_bot, map_sub, map_one] at hv_mem
      exact (sub_eq_zero.mp hv_mem).symm
    · left
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ K_i := htop ▸ Submodule.mem_top
      exact hv
  have hex_i0 : ∃ i₀ : Fin n, ρ (e_idem i₀) = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin n, ρ (e_idem i) = 0 := fun i =>
      (he_action i).resolve_right (hnone i)
    have h1 : (1 : Module.End ℂ V) = 0 := by
      calc (1 : Module.End ℂ V) = ρ 1 := (map_one ρ).symm
        _ = ρ (∑ i : Fin n, e_idem i) := by rw [he_sum]
        _ = ∑ i : Fin n, ρ (e_idem i) := map_sum ρ _ _
        _ = 0 := Finset.sum_eq_zero (fun i _ => hzero i)
    obtain ⟨v₁, v₂, hv⟩ := hV_nt
    apply hv
    calc v₁ = (1 : Module.End ℂ V) v₁ := rfl
      _ = (0 : Module.End ℂ V) v₁ := by rw [h1]
      _ = (0 : Module.End ℂ V) v₂ := rfl
      _ = (1 : Module.End ℂ V) v₂ := by rw [h1]
      _ = v₂ := rfl
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have huniq : ∀ j : Fin n, j = i₀ := by
    intro j
    by_contra hne
    have h0 : ρ (e_idem j) = 0 := by
      calc ρ (e_idem j) = ρ (e_idem j) * 1 := (mul_one _).symm
        _ = ρ (e_idem j) * ρ (e_idem i₀) := by rw [hi₀]
        _ = ρ (e_idem j * e_idem i₀) := (map_mul ρ _ _).symm
        _ = ρ 0 := by rw [he_orth j i₀ hne]
        _ = 0 := map_zero ρ
    have hej0 : e_idem j = 0 := hρ_inj (h0.trans (map_zero ρ).symm)
    have hpi : (Pi.single j (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) :
        ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) = 0 := by
      have := congrArg e hej0
      simp [e_idem] at this
    have h0j : (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) = 0 := by
      simpa using congrFun hpi j
    have hpos : 0 < d j := Nat.pos_of_ne_zero (hd j).ne
    have h10 : (1 : ℂ) = 0 := by
      have := congrFun (congrFun h0j ⟨0, hpos⟩) ⟨0, hpos⟩
      simp at this
    exact one_ne_zero h10
  let e_proj : (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₐ[ℂ]
      Matrix (Fin (d i₀)) (Fin (d i₀)) ℂ :=
    { toFun := fun f => f i₀
      invFun := fun M j => (huniq j).symm ▸ M
      left_inv := fun f => by
        ext j r s
        cases huniq j
        rfl
      right_inv := fun M => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨d i₀, Nat.pos_of_ne_zero (hd i₀).ne, ⟨e.trans e_proj⟩⟩
end P2PM
section P4CS
lemma isClosed_of_isMaximal {A : Type*} [NormedRing A] [CompleteSpace A]
    (M : Ideal A) (hM : M.IsMaximal) : IsClosed (M : Set A) := by
  let Mcl : Ideal A := M.topologicalClosure
  have hMle : M ≤ Mcl := M.le_topologicalClosure
  have h1 : (1 : A) ∉ Mcl := by
    intro h1cl
    change (1 : A) ∈ closure (M : Set A) at h1cl
    rw [Metric.mem_closure_iff] at h1cl
    obtain ⟨u, huM, hdist⟩ := h1cl 1 one_pos
    have hnorm : ‖1 - u‖ < 1 := by simpa [dist_eq_norm] using hdist
    have hu : IsUnit u := by
      have : u = 1 - (1 - u) := by abel
      rw [this]
      exact isUnit_one_sub_of_norm_lt_one hnorm
    obtain ⟨s, hs⟩ := hu
    have h1M : (1 : A) ∈ M := by
      rw [← s.inv_mul, hs]
      exact M.mul_mem_left _ huM
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  have hEq' : Mcl = M := by
    rcases eq_or_lt_of_le hMle with h | hlt
    · exact h.symm
    · have htop : Mcl = ⊤ := (Ideal.isMaximal_def.mp hM).2 Mcl hlt
      exact False.elim (h1 (htop ▸ trivial))
  rw [← hEq']
  exact M.isClosed_topologicalClosure
lemma isClosed_of_core_eq {A : Type*} [NormedRing A] [CompleteSpace A]
    (M Q : Ideal A) (hM : M.IsMaximal) (hQ : ∀ a : A, a ∈ Q ↔ ∀ x : A, a * x ∈ M) :
    IsClosed (Q : Set A) := by
  have heq : (Q : Set A) = ⋂ x : A, (fun a : A => a * x) ⁻¹' (M : Set A) := by
    ext a
    simp [hQ a, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun x => (isClosed_of_isMaximal M hM).preimage (continuous_mul_const x)
private lemma _l46 {k : ℕ} :
    ∀ K : Ideal (Matrix (Fin k) (Fin k) ℂ), K.IsTwoSided → K ≠ ⊥ → K = ⊤ := by
  intro K hK hne
  let stdMat : Fin k → Fin k → Matrix (Fin k) (Fin k) ℂ := fun p q =>
    Matrix.of fun i j => if i = p ∧ j = q then 1 else 0
  have hne' : ¬ K ≤ ⊥ := fun h => hne (le_bot_iff.mp h)
  rw [SetLike.not_le_iff_exists] at hne'
  obtain ⟨A, hAK, hA0⟩ := hne'
  have hex : ∃ i₀ j₀ : Fin k, A i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA0
    ext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij0⟩ := hex
  have hterm : ∀ r : Fin k,
      (A i₀ j₀)⁻¹ • (stdMat r i₀ * A * stdMat j₀ r) =
        stdMat r r := by
    intro r
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, stdMat,
      Matrix.of_apply]
    have hinner : ∀ x : Fin k,
        (∑ x₁ : Fin k, (if a = r ∧ x₁ = i₀ then (1 : ℂ) else 0) * A x₁ x) =
          if a = r then A i₀ x else 0 := by
      intro x
      by_cases har : a = r
      · rw [if_pos har, Finset.sum_eq_single i₀]
        · simp [har]
        · intro x₁ _ hx₁; simp [hx₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg har]
        exact Finset.sum_eq_zero fun x₁ _ => by simp [har]
    simp_rw [hinner]
    by_cases hbr : b = r
    · rw [Finset.sum_eq_single j₀]
      · by_cases har : a = r
        · simp [har, hbr, hij0]
        · simp [har, hbr]
      · intro x _ hxj; simp [hxj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : (∑ x : Fin k, (if a = r then A i₀ x else 0) *
          (if x = j₀ ∧ b = r then (1 : ℂ) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hbr]
      rw [hzero, mul_zero]
      simp [hbr]
  have h1sum : (1 : Matrix (Fin k) (Fin k) ℂ) = ∑ r : Fin k, stdMat r r := by
    ext a b
    simp only [Matrix.one_apply, Matrix.sum_apply, stdMat, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro r _ hra; simp [hra.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1K : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ K := by
    rw [h1sum]
    refine K.sum_mem fun r _ => ?_
    rw [← hterm r]
    have hmem : stdMat r i₀ * A * stdMat j₀ r ∈ K :=
      Ideal.mul_mem_right _ K (K.mul_mem_left _ hAK)
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ hmem
  exact (Ideal.eq_top_iff_one K).mpr h1K
private lemma _l74 {D : Type*} [Ring D] (P Q : Ideal D)
    [P.IsTwoSided] [Q.IsTwoSided] : (P ⊔ Q).IsTwoSided where
  mul_mem_of_left b h := by
    rw [Submodule.mem_sup] at h ⊢
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    refine ⟨p * b, Ideal.mul_mem_right b P hp, q * b, Ideal.mul_mem_right b Q hq, ?_⟩
    rw [add_mul]
private lemma _l47 {D : Type*} [Ring D] [Algebra ℂ D]
    [Module.Finite ℂ D] :
    { Q : Ideal D | Q.IsTwoSided ∧ Q ≠ ⊤ ∧ ∀ K : Ideal D, K.IsTwoSided → Q < K → K = ⊤ }.Finite := by
  let Ω : Set (Ideal D) :=
    { Q : Ideal D | Q.IsTwoSided ∧ Q ≠ ⊤ ∧ ∀ K : Ideal D, K.IsTwoSided → Q < K → K = ⊤ }
  change Ω.Finite
  have h_sup_top : ∀ {P Q : Ideal D}, P ∈ Ω → Q ∈ Ω → P ≠ Q → P ⊔ Q = ⊤ := by
    intro P Q hP hQ hne
    have : P.IsTwoSided := hP.1
    have : Q.IsTwoSided := hQ.1
    have : (P ⊔ Q).IsTwoSided := _l74 P Q
    have hlt : P < P ⊔ Q := lt_of_le_of_ne le_sup_left fun h => hne (by
      have hQP : Q ≤ P := h ▸ le_sup_right
      exact (eq_of_le_of_not_lt hQP fun hlt' => hP.2.1 (hQ.2.2 P hP.1 hlt')).symm)
    exact hP.2.2 (P ⊔ Q) inferInstance hlt
  have h_iInf_sup : ∀ (s : Finset (Ideal D)) (Q : Ideal D),
      (∀ P ∈ s, P ∈ Ω) → Q ∈ Ω → Q ∉ s → (⨅ P ∈ s, P) ⊔ Q = ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro Q _ _ _
      simp
    | insert P s hPs ih =>
      intro Q hs hQ hQs
      have hP : P ∈ Ω := hs P (Finset.mem_insert_self P s)
      have hs' : ∀ R ∈ s, R ∈ Ω := fun R hR => hs R (Finset.mem_insert_of_mem hR)
      have hQs' : Q ∉ s := fun h => hQs (Finset.mem_insert_of_mem h)
      have hPQ_ne : P ≠ Q := fun h => hQs (h ▸ Finset.mem_insert_self P s)
      have h1PQ : (1 : D) ∈ P ⊔ Q := (h_sup_top hP hQ hPQ_ne) ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1PQ
      obtain ⟨x, hxP, y, hyQ, hxy⟩ := h1PQ
      have h1sQ : (1 : D) ∈ (⨅ R ∈ s, R) ⊔ Q :=
        (ih Q hs' hQ hQs') ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1sQ
      obtain ⟨u, hus, v, hvQ, huv⟩ := h1sQ
      have : P.IsTwoSided := hP.1
      have hxu_inf : x * u ∈ ⨅ R ∈ insert P s, R := by
        rw [Finset.iInf_insert, Ideal.mem_inf]
        exact ⟨Ideal.mul_mem_right u P hxP, Ideal.mul_mem_left _ x hus⟩
      have hyv_Q : y + x * v ∈ Q :=
        Q.add_mem hyQ (Q.mul_mem_left x hvQ)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
      refine ⟨x * u, hxu_inf, y + x * v, hyv_Q, ?_⟩
      calc
        x * u + (y + x * v) = x * (u + v) + y := by noncomm_ring
        _ = x * 1 + y := by rw [huv]
        _ = 1 := by rw [mul_one, hxy]
  have h_finrank_step : ∀ (n : ℕ) (f : Fin n → Ideal D),
      Function.Injective f → (∀ i, f i ∈ Ω) →
      Module.finrank ℂ ↥(⨅ i : Fin n, ((f i).restrictScalars ℂ : Submodule ℂ D)) + n ≤
        Module.finrank ℂ D := by
    intro n
    induction n with
    | zero =>
      intro f _ _
      rw [iInf_of_empty, finrank_top]
      omega
    | succ n ih =>
      intro f hf hfΩ
      let f' : Fin n → Ideal D := fun i => f i.castSucc
      have hf' : Function.Injective f' := fun a b h => Fin.castSucc_injective n (hf h)
      have hf'Ω : ∀ i, f' i ∈ Ω := fun i => hfΩ i.castSucc
      have hih := ih f' hf' hf'Ω
      let I_prev : Ideal D := ⨅ i : Fin n, f' i
      let I_prevℂ : Submodule ℂ D := ⨅ i : Fin n, ((f' i).restrictScalars ℂ : Submodule ℂ D)
      let I_nextℂ : Submodule ℂ D := ⨅ i : Fin (n + 1), ((f i).restrictScalars ℂ : Submodule ℂ D)
      have hI_prev_coe : (I_prevℂ : Set D) = (I_prev : Set D) := by
        ext x; simp [I_prev, I_prevℂ]
      have hI_next_eq : I_nextℂ = I_prevℂ ⊓ (f (Fin.last n)).restrictScalars ℂ := by
        ext x
        simp only [I_nextℂ, I_prevℂ, Submodule.mem_iInf, Submodule.mem_inf,
          Submodule.restrictScalars_mem, Fin.forall_fin_succ']
        rfl
      let s : Finset (Ideal D) := Finset.univ.image f'
      have hsΩ : ∀ P ∈ s, P ∈ Ω := fun P hP => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
        exact hf'Ω i
      have hlast_not_mem : f (Fin.last n) ∉ s := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have := hf hi
        exact (Fin.castSucc_lt_last i).ne this
      have h_inf_s : I_prev = ⨅ P ∈ s, P := by
        ext x
        simp only [I_prev, Ideal.mem_iInf, s, Finset.mem_image, Finset.mem_univ, true_and,
          forall_exists_index, forall_apply_eq_imp_iff]
      have hsup : I_prev ⊔ f (Fin.last n) = ⊤ := by
        rw [h_inf_s]
        exact h_iInf_sup s (f (Fin.last n)) hsΩ (hfΩ (Fin.last n)) hlast_not_mem
      have hnot_le : ¬ I_prevℂ ≤ (f (Fin.last n)).restrictScalars ℂ := by
        intro hle
        have hle' : I_prev ≤ f (Fin.last n) := fun x hx => by
          have hx' : x ∈ I_prevℂ := by change x ∈ (I_prevℂ : Set D); rw [hI_prev_coe]; exact hx
          exact hle hx'
        have htop : f (Fin.last n) = ⊤ := le_antisymm le_top (hsup ▸ sup_le hle' le_rfl)
        exact (hfΩ (Fin.last n)).2.1 htop
      have hlt : I_nextℂ < I_prevℂ := by
        rw [hI_next_eq]
        exact lt_of_le_of_ne inf_le_left fun heq => hnot_le (heq ▸ inf_le_right)
      have hrank_lt : Module.finrank ℂ I_nextℂ < Module.finrank ℂ I_prevℂ :=
        Submodule.finrank_lt_finrank_of_lt hlt
      dsimp only [I_nextℂ, I_prevℂ] at hrank_lt
      omega
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (Module.finrank ℂ D + 1)
  let e : Fin (Module.finrank ℂ D + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let f : Fin (Module.finrank ℂ D + 1) → Ideal D := fun i => (e i).1
  have hf_inj : Function.Injective f := fun a b h => e.injective (Subtype.ext h)
  have hfΩ : ∀ i, f i ∈ Ω := fun i => hS_sub (e i).2
  have hle := h_finrank_step (Module.finrank ℂ D + 1) f hf_inj hfΩ
  omega
private lemma _l50 {D : Type*} [Ring D] [Algebra ℂ D]
    [Module.Finite ℂ D] (x : D) : (spectrum ℂ x).Finite := by
  by_cases hnt : Nontrivial D
  · have hint : IsIntegral ℂ x := Algebra.IsIntegral.isIntegral x
    let P := minpoly ℂ x
    have hP_ne0 : P ≠ 0 := (minpoly.monic hint).ne_zero
    refine (P.roots.toFinset.finite_toSet).subset fun lam hlam => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
    by_contra heval
    apply hlam
    let q := P /ₘ (Polynomial.X - Polynomial.C lam)
    have hdiv : P = (Polynomial.X - Polynomial.C lam) * q + Polynomial.C (P.eval lam) := by
      have hm := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C lam)
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at hm
      exact hm.symm
    have haev := congrArg (Polynomial.aeval x) hdiv
    rw [minpoly.aeval, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at haev
    let y := Polynomial.aeval x q
    have hcomm : (x - lam • (1 : D)) * y = y * (x - lam • (1 : D)) := by
      have hc : (Polynomial.X - Polynomial.C lam) * q = q * (Polynomial.X - Polynomial.C lam) :=
        mul_comm _ _
      have := congrArg (Polynomial.aeval x) hc
      simpa [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, y] using this
    have h1 : (algebraMap ℂ D lam - x) * y = (P.eval lam) • (1 : D) := by
      have hsum0 : (x - lam • (1 : D)) * y + (P.eval lam) • (1 : D) = 0 := by
        simpa [y, Algebra.algebraMap_eq_smul_one] using haev.symm
      have hneg : -((x - lam • (1 : D)) * y) = (P.eval lam) • (1 : D) := by
        rw [eq_neg_of_add_eq_zero_left hsum0, neg_neg]
      calc
        (algebraMap ℂ D lam - x) * y = (lam • (1 : D) - x) * y := by
          rw [Algebra.algebraMap_eq_smul_one]
        _ = -((x - lam • (1 : D)) * y) := by noncomm_ring
        _ = (P.eval lam) • (1 : D) := hneg
    have hinv1 : (algebraMap ℂ D lam - x) * ((P.eval lam)⁻¹ • y) = 1 := by
      rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ heval, one_smul]
    have hinv2 : ((P.eval lam)⁻¹ • y) * (algebraMap ℂ D lam - x) = 1 := by
      calc
        ((P.eval lam)⁻¹ • y) * (algebraMap ℂ D lam - x)
            = (P.eval lam)⁻¹ • (y * (lam • (1 : D) - x)) := by
              rw [smul_mul_assoc, Algebra.algebraMap_eq_smul_one]
        _ = (P.eval lam)⁻¹ • (-(y * (x - lam • (1 : D)))) := by noncomm_ring
        _ = (P.eval lam)⁻¹ • (-((x - lam • (1 : D)) * y)) := by rw [hcomm]
        _ = (P.eval lam)⁻¹ • ((algebraMap ℂ D lam - x) * y) := by
              rw [Algebra.algebraMap_eq_smul_one]; noncomm_ring
        _ = (algebraMap ℂ D lam - x) * ((P.eval lam)⁻¹ • y) := by rw [mul_smul_comm]
        _ = 1 := hinv1
    exact ⟨⟨algebraMap ℂ D lam - x, (P.eval lam)⁻¹ • y, hinv1, hinv2⟩, rfl⟩
  · have : Subsingleton D := not_nontrivial_iff_subsingleton.mp hnt
    have hempty : spectrum ℂ x = ∅ := by
      ext lam
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      exact h ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    rw [hempty]
    exact Set.finite_empty
theorem countable_spectrum_of_theorem_S_d
    (hSd : ∀ (d : ℕ) (C : Type) [NormedRing C] [NormedAlgebra ℂ C] [CompleteSpace C],
      Ring.jacobson C = ⊥ →
      (∀ M : Ideal C, M.IsMaximal → M.FG) →
      (∀ (M Q : Ideal C), M.IsMaximal → [Q.IsTwoSided] →
        (∀ a : C, a ∈ Q ↔ ∀ x : C, a * x ∈ M) →
        ∃ k : ℕ, k ≤ d ∧ Nonempty ((C ⧸ Q) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
      Module.Finite ℂ C)
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (hss : Ring.jacobson B = ⊥)
    (hDZ : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (hfin_prim : ∀ (M Q : Ideal B), M.IsMaximal → [Q.IsTwoSided] →
      (∀ a : B, a ∈ Q ↔ ∀ x : B, a * x ∈ M) → Module.Finite ℂ (B ⧸ Q)) :
    ∀ b : B, (spectrum ℂ b).Countable := by
  classical
  obtain ⟨razmyslovC, _, razmyslovC_map, razmyslovC_eq_zero_of_lt, razmyslovC_ne_zero_of_ge, _⟩ :=
    R2R.razmyslov_package
  let core : ∀ {A : Type} [Ring A], Ideal A → Ideal A := fun {A} _ M =>
    { carrier := { a : A | ∀ x : A, a * x ∈ M }
      zero_mem' := fun x => by simp
      add_mem' := fun ha hb x => by rw [add_mul]; exact M.add_mem (ha x) (hb x)
      smul_mem' := fun c a ha x => by
        change (c * a) * x ∈ M; rw [mul_assoc]; exact M.mul_mem_left c (ha x) }
  have core_2s : ∀ {A : Type} [Ring A] (M : Ideal A), (core M).IsTwoSided := fun {A} _ M =>
    { mul_mem_of_left := fun b ha x => by rw [mul_assoc]; exact ha (b * x) }
  have core_le : ∀ {A : Type} [Ring A] (M : Ideal A), core M ≤ M :=
    fun M _ ha => by simpa using ha 1
  have core_spec : ∀ {A : Type} [Ring A] (M : Ideal A) (a : A),
      a ∈ core M ↔ ∀ x : A, a * x ∈ M := fun _ _ => Iff.rfl
  have isClosed_core : ∀ {A : Type} [NormedRing A] [CompleteSpace A]
      (M : Ideal A), M.IsMaximal → IsClosed (core M : Set A) := fun M hM =>
    isClosed_of_core_eq M (core M) hM (core_spec M)
  by_cases hnt : Nontrivial B
  swap
  · intro b
    have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
    have hempty : spectrum ℂ b = ∅ := by
      ext lam
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      exact h ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    rw [hempty]
    exact Set.countable_empty
  let deg : ∀ (M : Ideal B), M.IsMaximal → ℕ := fun M hM =>
    (_l2 M (core M) hM (core_spec M) (hfin_prim M (core M) hM (core_spec M))).choose
  have hdeg_pos : ∀ M : Ideal B, (hM : M.IsMaximal) → 0 < deg M hM := fun M hM =>
    (_l2 M (core M) hM (core_spec M) (hfin_prim M (core M) hM (core_spec M))).choose_spec.1
  have hdeg_iso : ∀ M : Ideal B, (hM : M.IsMaximal) →
      Nonempty ((B ⧸ core M) ≃ₐ[ℂ] Matrix (Fin (deg M hM)) (Fin (deg M hM)) ℂ) :=
    fun M hM => (_l2 M (core M) hM (core_spec M) (hfin_prim M (core M) hM (core_spec M))).choose_spec.2
  let J : ℕ → Ideal B := fun d =>
    ⨅ (M : { M : Ideal B // ∃ hM : M.IsMaximal, deg M hM ≤ d }), core M.1
  have hJ_twoSided : ∀ d : ℕ, (J d).IsTwoSided := fun d =>
    { mul_mem_of_left := fun b ha => by
        rw [Ideal.mem_iInf] at ha ⊢
        intro M
        exact Ideal.mul_mem_right b (core M.1) (ha M) }
  have hJ_closed : ∀ d : ℕ, IsClosed (J d : Set B) := fun d => by
    have hcoe : (J d : Set B) = ⋂ M : { M : Ideal B // ∃ hM : M.IsMaximal, deg M hM ≤ d },
        (core M.1 : Set B) := by
      ext x
      simp [J]
    rw [hcoe]
    exact isClosed_iInter fun M => isClosed_core M.1 M.2.1
  have hJ_fin : ∀ d : ℕ, Module.Finite ℂ (B ⧸ J d) := by
    intro d
    let _ : (J d).IsTwoSided := hJ_twoSided d
    let _ : SeminormedAddCommGroup (B ⧸ J d) := Submodule.Quotient.seminormedAddCommGroup (J d)
    let _ : NormedAddCommGroup (B ⧸ J d) := Submodule.Quotient.normedAddCommGroup (J d)
    let _ : NormedRing (B ⧸ J d) :=
      { (inferInstance : Ring (B ⧸ J d)), (inferInstance : NormedAddCommGroup (B ⧸ J d)) with
        dist_eq := dist_eq_norm_neg_add
        norm_mul_le := norm_mul_le_quotient (J d) }
    let _ : NormedAlgebra ℂ (B ⧸ J d) :=
      { Submodule.Quotient.normedSpace (J d) ℂ, Ideal.Quotient.algebra ℂ with }
    have : CompleteSpace (B ⧸ J d) := Submodule.Quotient.completeSpace (J d)
    let q : B →ₐ[ℂ] B ⧸ J d := { Ideal.Quotient.mk (J d) with commutes' := fun _ => rfl }
    have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hss_J : Ring.jacobson (B ⧸ J d) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := hq_surj z
      rw [Ideal.mem_bot]
      change Ideal.Quotient.mk (J d) x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.mem_iInf]
      intro M
      have hM1 : M.1.IsMaximal := M.2.1
      have hJleM : J d ≤ M.1 := (iInf_le _ M).trans (core_le M.1)
      let M' : Ideal (B ⧸ J d) := M.1.map q.toRingHom
      have hM'_comap : M'.comap q.toRingHom = M.1 := by
        apply le_antisymm
        · intro a ha
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q.toRingHom hq_surj] at ha
          obtain ⟨b, hbM, hba⟩ := ha
          have hdiff : a - b ∈ J d := by rw [← Ideal.Quotient.eq]; exact hba.symm
          simpa using M.1.add_mem (hJleM hdiff) hbM
        · intro a ha; exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q.toRingHom ha)
      have hM'_max : M'.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨?_, fun L w hML hxw hwL => ?_⟩
        · intro h1M'
          have h1M : (1 : B) ∈ M.1 := by rw [← hM'_comap, Ideal.mem_comap, map_one]; exact h1M'
          exact hM1.ne_top ((Ideal.eq_top_iff_one M.1).mpr h1M)
        · obtain ⟨a, rfl⟩ := hq_surj w
          have haM : a ∉ M.1 := fun h => hxw (Ideal.mem_map_of_mem q.toRingHom h)
          have hML' : M.1 ≤ L.comap q.toRingHom := fun b hb =>
            hML (Ideal.mem_map_of_mem q.toRingHom hb)
          simpa using (Ideal.isMaximal_iff.mp hM1).2 (L.comap q.toRingHom) a hML' haM hwL
      intro y
      have hxy : q (x * y) ∈ Ring.jacobson (B ⧸ J d) := by
        rw [map_mul]
        exact Ideal.mul_mem_right (q y) _ hz
      have hxyM' : q (x * y) ∈ M' := Ring.jacobson_le_of_isMaximal M' hxy
      rw [← hM'_comap]
      exact hxyM'
    have hDZ_J : ∀ N : Ideal (B ⧸ J d), N.IsMaximal → N.FG :=
      quotient_fg_of_maximal (J d) hDZ
    have hdeg_J : ∀ (N QN : Ideal (B ⧸ J d)), N.IsMaximal → [QN.IsTwoSided] →
        (∀ a : B ⧸ J d, a ∈ QN ↔ ∀ x : B ⧸ J d, a * x ∈ N) →
        ∃ k : ℕ, k ≤ d ∧ Nonempty (((B ⧸ J d) ⧸ QN) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) := by
      intro N QN hN hQN_2s hQN_spec
      let M : Ideal B := N.comap q.toRingHom
      have hM_max : M.IsMaximal := by
        rw [Ideal.isMaximal_def]
        refine ⟨fun htop => hN.ne_top ?_, fun K hK => ?_⟩
        · rw [Ideal.eq_top_iff_one]
          have h1 : (1 : B) ∈ M := htop ▸ Submodule.mem_top
          simpa [M, q] using h1
        · have hle : N ≤ K.map q.toRingHom := by
            intro w hw; obtain ⟨a, rfl⟩ := hq_surj w; exact Ideal.mem_map_of_mem q.toRingHom (hK.le hw)
          have hlt : N < K.map q.toRingHom := lt_of_le_of_ne hle fun heq => by
            obtain ⟨a, haK, haM⟩ := SetLike.exists_of_lt hK
            have hqa : q.toRingHom a ∈ N := by rw [heq]; exact Ideal.mem_map_of_mem q.toRingHom haK
            exact haM hqa
          have htop : K.map q.toRingHom = ⊤ := hN.out.2 _ hlt
          have hJleK : J d ≤ K := fun z hz => hK.le (by
            change q z ∈ N
            have : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
            rw [this]; exact N.zero_mem)
          rw [Ideal.eq_top_iff_one] at htop ⊢
          have h1map : (1 : B ⧸ J d) ∈ K.map q.toRingHom := htop
          rw [Ideal.map_eq_submodule_map] at h1map
          obtain ⟨a, haK, hqa⟩ := Submodule.mem_map.mp h1map
          have hqa' : Ideal.Quotient.mk (J d) a = 1 := hqa
          have hsub : 1 - a ∈ J d := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hqa', sub_self]
          simpa using K.add_mem (hJleK hsub) haK
      have hcore_eq : QN.comap q.toRingHom = core M := by
        ext a
        rw [Ideal.mem_comap]
        change q a ∈ QN ↔ _
        rw [hQN_spec (q a)]
        change (∀ w : B ⧸ J d, q a * w ∈ N) ↔ ∀ x : B, a * x ∈ M
        constructor
        · intro ha x; simpa [M, map_mul] using ha (q x)
        · intro ha w; obtain ⟨x, rfl⟩ := hq_surj w; simpa [M, map_mul] using ha x
      let π : B →ₐ[ℂ] (B ⧸ J d) ⧸ QN :=
        { (Ideal.Quotient.mk QN).comp q.toRingHom with
          commutes' := fun c => by
            change Ideal.Quotient.mk QN (q (algebraMap ℂ B c)) = _
            rw [q.commutes]; rfl }
      have hπ_surj : Function.Surjective π :=
        Ideal.Quotient.mk_surjective.comp hq_surj
      have hπ_ker : RingHom.ker π.toRingHom = core M := by
        ext a
        rw [RingHom.mem_ker, ← hcore_eq, Ideal.mem_comap]
        exact Ideal.Quotient.eq_zero_iff_mem
      have hker_le : core M ≤ RingHom.ker π.toRingHom := hπ_ker.symm.le
      let eIso : (B ⧸ core M) ≃ₐ[ℂ] ((B ⧸ J d) ⧸ QN) :=
        AlgEquiv.ofBijective
          { Ideal.Quotient.lift (core M) π.toRingHom hker_le with
            commutes' := fun c => π.commutes c }
          ⟨fun u v huv => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
            have hsub : π (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
            have hmem : a - b ∈ core M := by rwa [← hπ_ker, RingHom.mem_ker]
            exact Ideal.Quotient.eq.mpr hmem,
           fun w => by
            obtain ⟨a, rfl⟩ := hπ_surj w
            exact ⟨Ideal.Quotient.mk _ a, rfl⟩⟩
      have hC_vanish : ∀ (X Y : Fin ((d + 1) * (d + 1)) → B) (W : B),
          razmyslovC (d + 1) X Y W ∈ core M := by
        intro X Y W y
        have h_in_Jd : razmyslovC (d + 1) X Y W * y ∈ J d := by
          rw [Ideal.mem_iInf]
          intro M'
          refine Ideal.mul_mem_right y (core M'.1) ?_
          have hlt : deg M'.1 M'.2.1 < d + 1 := Nat.lt_succ_of_le M'.2.2
          obtain ⟨eM'⟩ := hdeg_iso M'.1 M'.2.1
          let fM' : B →+* Matrix (Fin (deg M'.1 M'.2.1)) (Fin (deg M'.1 M'.2.1)) ℂ :=
            eM'.toRingHom.comp (Ideal.Quotient.mk (core M'.1))
          have h0 : fM' (razmyslovC (d + 1) X Y W) = 0 := by
            rw [razmyslovC_map]
            exact razmyslovC_eq_zero_of_lt hlt _ _ _
          have hmk0 : Ideal.Quotient.mk (core M'.1)
              (razmyslovC (d + 1) X Y W) = 0 := by
            apply eM'.injective
            simpa [fM', map_zero] using h0
          exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
        have hJleM : J d ≤ M := fun z hz => by
          change q z ∈ N
          have : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
          rw [this]; exact N.zero_mem
        exact hJleM h_in_Jd
      have hdeg_le : deg M hM_max ≤ d := by
        by_contra hgt
        have hge : d + 1 ≤ deg M hM_max := Nat.lt_of_not_ge hgt
        obtain ⟨X₀, Y₀, W₀, hnz⟩ := razmyslovC_ne_zero_of_ge (Nat.succ_pos d) hge
        obtain ⟨eM⟩ := hdeg_iso M hM_max
        let fM : B →+* Matrix (Fin (deg M hM_max)) (Fin (deg M hM_max)) ℂ :=
          eM.toRingHom.comp (Ideal.Quotient.mk (core M))
        have hfM_surj : Function.Surjective fM :=
          eM.surjective.comp Ideal.Quotient.mk_surjective
        choose X hX using fun i => hfM_surj (X₀ i)
        choose Y hY using fun i => hfM_surj (Y₀ i)
        obtain ⟨W, hW⟩ := hfM_surj W₀
        have h0 : fM (razmyslovC (d + 1) X Y W) = 0 := by
          have hmem := hC_vanish X Y W
          have hmk0 : Ideal.Quotient.mk (core M)
              (razmyslovC (d + 1) X Y W) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          simp [fM, hmk0]
        rw [razmyslovC_map] at h0
        have hX' : fM ∘ X = X₀ := funext hX
        have hY' : fM ∘ Y = Y₀ := funext hY
        rw [hX', hY', hW] at h0
        exact hnz h0
      obtain ⟨eM⟩ := hdeg_iso M hM_max
      exact ⟨deg M hM_max, hdeg_le, ⟨eIso.symm.trans eM⟩⟩
    exact hSd d (B ⧸ J d) hss_J hDZ_J hdeg_J
  let Ω_d : ℕ → Set { Q : Ideal B // Q.IsTwoSided } := fun d =>
    { Q | ∃ (M : Ideal B) (hM : M.IsMaximal), deg M hM ≤ d ∧ Q.1 = core M }
  have hΩ_d_fin : ∀ d : ℕ, (Ω_d d).Finite := by
    intro d
    let _ : (J d).IsTwoSided := hJ_twoSided d
    have : Module.Finite ℂ (B ⧸ J d) := hJ_fin d
    let q : B →+* B ⧸ J d := Ideal.Quotient.mk (J d)
    have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
    let push : { Q : Ideal B // Q.IsTwoSided } → Ideal (B ⧸ J d) := fun Q => Q.1.map q
    let maxTwoSided : Set (Ideal (B ⧸ J d)) :=
      { Q' | Q'.IsTwoSided ∧ Q' ≠ ⊤ ∧ ∀ K : Ideal (B ⧸ J d), K.IsTwoSided → Q' < K → K = ⊤ }
    have hmax_fin : maxTwoSided.Finite := _l47
    have hmaps : Set.MapsTo push (Ω_d d) maxTwoSided := by
      intro Q hQ
      obtain ⟨M, hM, hMd, hQM⟩ := hQ
      have hJleQ : J d ≤ Q.1 := by
        rw [hQM]
        exact iInf_le (fun M' : { M' : Ideal B // ∃ hM' : M'.IsMaximal, deg M' hM' ≤ d } =>
          core M'.1) ⟨M, hM, hMd⟩
      have hcomap : (push Q).comap q = Q.1 := by
        apply le_antisymm
        · intro a ha
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q hq_surj] at ha
          obtain ⟨b, hbQ, hba⟩ := ha
          have hdiff : a - b ∈ J d := by rw [← Ideal.Quotient.eq]; exact hba.symm
          simpa using Q.1.add_mem (hJleQ hdiff) hbQ
        · intro a ha; exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q ha)
      have hQ'_two : (push Q).IsTwoSided :=
        { mul_mem_of_left := fun z hz => by
            obtain ⟨y, rfl⟩ := hq_surj z
            rw [Ideal.mem_map_iff_of_surjective q hq_surj] at hz ⊢
            obtain ⟨a, haQ, ha_eq⟩ := hz
            have : Q.1.IsTwoSided := Q.2
            refine ⟨a * y, Ideal.mul_mem_right y Q.1 haQ, ?_⟩
            rw [map_mul, ha_eq] }
      obtain ⟨eM⟩ := hdeg_iso M hM
      let π' : B ⧸ J d →ₐ[ℂ] Matrix (Fin (deg M hM)) (Fin (deg M hM)) ℂ :=
        { Ideal.Quotient.lift (J d) (eM.toRingHom.comp (Ideal.Quotient.mk (core M)))
            (fun z hz => by
              have hzQ : z ∈ core M := hQM ▸ hJleQ hz
              have hmk : Ideal.Quotient.mk (core M) z = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr hzQ
              simp [hmk]) with
          commutes' := fun c => by
            change eM (Ideal.Quotient.mk (core M) (algebraMap ℂ B c)) = _
            exact eM.commutes c }
      have hπ'_surj : Function.Surjective π' := fun m => by
        obtain ⟨u, rfl⟩ := eM.surjective m
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact ⟨q a, rfl⟩
      have hπ'_ker : RingHom.ker π'.toRingHom = push Q := by
        ext z
        obtain ⟨a, rfl⟩ := hq_surj z
        rw [RingHom.mem_ker]
        change eM (Ideal.Quotient.mk (core M) a) = 0 ↔ q a ∈ push Q
        rw [map_eq_zero_iff eM eM.injective, Ideal.Quotient.eq_zero_iff_mem, ← hQM, ← hcomap,
          Ideal.mem_comap]
      refine ⟨hQ'_two, ?_, ?_⟩
      · intro htop
        have h1 : (1 : B) ∈ (push Q).comap q := by
          rw [Ideal.mem_comap, map_one, htop]; exact Submodule.mem_top
        rw [hcomap, hQM] at h1
        exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (core_le M h1))
      · intro K hK hlt
        let K_mat : Ideal (Matrix (Fin (deg M hM)) (Fin (deg M hM)) ℂ) := K.map π'.toRingHom
        have hK_two : K_mat.IsTwoSided :=
          { mul_mem_of_left := fun m hm => by
              obtain ⟨z, rfl⟩ := hπ'_surj m
              rw [Ideal.mem_map_iff_of_surjective π'.toRingHom hπ'_surj] at hm ⊢
              obtain ⟨x, hxK, hx_eq⟩ := hm
              refine ⟨x * z, Ideal.mul_mem_right z K hxK, ?_⟩
              rw [map_mul, hx_eq]; rfl }
        have hK_ne : K_mat ≠ ⊥ := by
          intro hbot
          obtain ⟨z, hzK, hzQ⟩ := SetLike.exists_of_lt hlt
          have hz_ker : z ∈ RingHom.ker π'.toRingHom := by
            rw [RingHom.mem_ker]
            have : π' z ∈ K_mat := Ideal.mem_map_of_mem π'.toRingHom hzK
            rwa [hbot, Ideal.mem_bot] at this
          rw [hπ'_ker] at hz_ker
          exact hzQ hz_ker
        have hK_top := _l46 K_mat hK_two hK_ne
        have h1_mat : (1 : Matrix (Fin (deg M hM)) (Fin (deg M hM)) ℂ) ∈ K_mat :=
          hK_top ▸ Submodule.mem_top
        rw [Ideal.mem_map_iff_of_surjective π'.toRingHom hπ'_surj] at h1_mat
        obtain ⟨x, hxK, hx1⟩ := h1_mat
        have hsub : 1 - x ∈ RingHom.ker π'.toRingHom := by
          rw [RingHom.mem_ker, map_sub, map_one, hx1, sub_self]
        rw [hπ'_ker] at hsub
        rw [Ideal.eq_top_iff_one]
        simpa using K.add_mem (hlt.le hsub) hxK
    have hinj : Set.InjOn push (Ω_d d) := by
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      obtain ⟨M₁, hM₁, hMd₁, hQ₁M⟩ := hQ₁
      obtain ⟨M₂, hM₂, hMd₂, hQ₂M⟩ := hQ₂
      have hJle₁ : J d ≤ Q₁.1 := hQ₁M ▸
        iInf_le (fun M' : { M' : Ideal B // ∃ hM' : M'.IsMaximal, deg M' hM' ≤ d } =>
          core M'.1) ⟨M₁, hM₁, hMd₁⟩
      have hJle₂ : J d ≤ Q₂.1 := hQ₂M ▸
        iInf_le (fun M' : { M' : Ideal B // ∃ hM' : M'.IsMaximal, deg M' hM' ≤ d } =>
          core M'.1) ⟨M₂, hM₂, hMd₂⟩
      have h1 : (push Q₁).comap q = Q₁.1 := by
        apply le_antisymm
        · intro a ha
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q hq_surj] at ha
          obtain ⟨b, hb, hba⟩ := ha
          have hdiff : a - b ∈ J d := by rw [← Ideal.Quotient.eq]; exact hba.symm
          simpa using Q₁.1.add_mem (hJle₁ hdiff) hb
        · intro a ha; exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q ha)
      have h2 : (push Q₂).comap q = Q₂.1 := by
        apply le_antisymm
        · intro a ha
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q hq_surj] at ha
          obtain ⟨b, hb, hba⟩ := ha
          have hdiff : a - b ∈ J d := by rw [← Ideal.Quotient.eq]; exact hba.symm
          simpa using Q₂.1.add_mem (hJle₂ hdiff) hb
        · intro a ha; exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q ha)
      exact Subtype.ext (by rw [← h1, ← h2, heq])
    exact (hmax_fin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
  let Ω : Set { Q : Ideal B // Q.IsTwoSided } := ⋃ d : ℕ, Ω_d d
  have hΩ_count : Ω.Countable := Set.countable_iUnion fun d => (hΩ_d_fin d).countable
  have hΩ_mem : ∀ (M : Ideal B) (hM : M.IsMaximal),
      (⟨core M, core_2s M⟩ : { Q : Ideal B // Q.IsTwoSided }) ∈ Ω :=
    fun M hM => Set.mem_iUnion.mpr ⟨deg M hM, M, hM, le_rfl, rfl⟩
  intro b
  have hspec_sub : spectrum ℂ b ⊆ ⋃ Q ∈ Ω,
      @spectrum ℂ (B ⧸ Q.1) _ (@Ideal.Quotient.ring B _ Q.1 Q.2)
        (@Ideal.Quotient.algebra ℂ B _ _ _ Q.1 Q.2)
        (@Ideal.Quotient.mk B _ Q.1 Q.2 b) := by
    intro lam hlam
    let a : B := algebraMap ℂ B lam - b
    by_cases hleft : ∃ u : B, u * a = 1
    · exfalso
      obtain ⟨u, hu⟩ := hleft
      have hau : a * u ≠ 1 := fun h => hlam ⟨⟨a, u, h, hu⟩, rfl⟩
      have h1au : 1 - a * u ≠ 0 := sub_ne_zero.mpr (Ne.symm hau)
      have hnot_jac : 1 - a * u ∉ Ring.jacobson B := by
        rw [hss, Ideal.mem_bot]; exact h1au
      rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at hnot_jac
      push Not at hnot_jac
      obtain ⟨M, hM, hnotM⟩ := hnot_jac
      let Q := core M
      have hmk_ne0 : Ideal.Quotient.mk Q (1 - a * u) ≠ 0 := fun h0 =>
        hnotM (core_le M (Ideal.Quotient.eq_zero_iff_mem.mp h0))
      have : Module.Finite ℂ (B ⧸ Q) := hfin_prim M Q hM (core_spec M)
      let qa := Ideal.Quotient.mk Q a
      let qu := Ideal.Quotient.mk Q u
      have hqu_qa : qu * qa = 1 := by
        rw [← map_mul, hu, map_one]
      let L : (B ⧸ Q) →ₗ[ℂ] (B ⧸ Q) := LinearMap.mulLeft ℂ qa
      have hL_inj : Function.Injective L := fun x y hxy => by
        have : qu * (qa * x) = qu * (qa * y) := congrArg (qu * ·) hxy
        simpa [← mul_assoc, hqu_qa] using this
      have hL_surj : Function.Surjective L := (LinearMap.injective_iff_surjective).mp hL_inj
      obtain ⟨v, hv⟩ := hL_surj 1
      have hqa_v : qa * v = 1 := hv
      have huv : qu = v := by
        calc
          qu = qu * (qa * v) := by rw [hqa_v, mul_one]
          _ = (qu * qa) * v := by rw [mul_assoc]
          _ = v := by rw [hqu_qa, one_mul]
      have hqa_qu : qa * qu = 1 := huv ▸ hqa_v
      apply hmk_ne0
      rw [map_sub, map_one, map_mul]
      exact sub_eq_zero.mpr hqa_qu.symm
    · have hspan_ne_top : Ideal.span ({a} : Set B) ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one, Submodule.mem_span_singleton] at htop
        obtain ⟨u, hu⟩ := htop
        exact hleft ⟨u, by simpa [smul_eq_mul] using hu⟩
      obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal (Ideal.span ({a} : Set B)) hspan_ne_top
      have haM : a ∈ M := hleM (Ideal.subset_span (Set.mem_singleton a))
      let Q : { Q : Ideal B // Q.IsTwoSided } := ⟨core M, core_2s M⟩
      refine Set.mem_biUnion (hΩ_mem M hM) ?_
      let _ : Q.1.IsTwoSided := Q.2
      intro hunitQ
      obtain ⟨w, hw⟩ := hunitQ
      have hqa : Ideal.Quotient.mk Q.1 a =
          algebraMap ℂ (B ⧸ Q.1) lam - Ideal.Quotient.mk Q.1 b := by
        rw [map_sub]; rfl
      have hwinv : (↑w⁻¹ : B ⧸ Q.1) * Ideal.Quotient.mk Q.1 a = 1 := by
        rw [hqa, ← hw, w.inv_mul]
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (↑w⁻¹ : B ⧸ Q.1)
      have h1diff : 1 - u * a ∈ Q.1 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hu, hwinv, sub_self]
      have h1M : (1 : B) ∈ M := by
        have hdiffM : 1 - u * a ∈ M := core_le M h1diff
        have huaM : u * a ∈ M := M.mul_mem_left u haM
        simpa using M.add_mem hdiffM huaM
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  refine (hΩ_count.biUnion fun Q hQ => ?_).mono hspec_sub
  let _ : Q.1.IsTwoSided := Q.2
  obtain ⟨d, M, hM, _, hQM⟩ := Set.mem_iUnion.mp hQ
  have : Module.Finite ℂ (B ⧸ core M) := hfin_prim M (core M) hM (core_spec M)
  let eQ : (B ⧸ Q.1) ≃ₗ[ℂ] (B ⧸ core M) :=
    { toFun := Quotient.map' id fun a b h => by
        rw [Submodule.quotientRel_def] at h ⊢
        rw [← hQM]
        exact h
      invFun := Quotient.map' id fun a b h => by
        rw [Submodule.quotientRel_def] at h ⊢
        rw [hQM]
        exact h
      left_inv := fun q => Quotient.inductionOn' q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn' q fun _ => rfl
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ => rfl
      map_smul' := fun c q => Quotient.inductionOn' q fun _ => rfl }
  have : Module.Finite ℂ (B ⧸ Q.1) := Module.Finite.equiv eQ.symm
  exact (_l50 (Ideal.Quotient.mk Q.1 b)).countable
end P4CS
end R2Bridge
section P1RI
open scoped Topology
open Complex Metric
private lemma _l10 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  refine intervalIntegral.integral_congr fun _ _ => ?_
  exact map_smul L _ _
theorem _l64 {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] [Nontrivial E] (y : E) (lam : ℂ) (r : ℝ)
    (hr : 0 < r) (hlam : lam ∈ spectrum ℂ y)
    (hiso : ∀ z : ℂ, z ≠ lam → ‖z - lam‖ ≤ r → IsUnit (algebraMap ℂ E z - y))
    (hr_lt : r < ‖lam‖) :
    ∃ e₁ : E, e₁ * e₁ = e₁ ∧ e₁ ≠ 0 ∧
      ∀ (Q : Ideal E), Q.IsTwoSided → IsClosed (Q : Set E) → y ∈ Q → e₁ ∈ Q := by
  let rieszRes : E → ℂ → E := fun y' z => Ring.inverse (algebraMap ℂ E z - y')
  let rieszIdem : E → ℂ → ℝ → E := fun y' lam' r' =>
    (2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(lam', r'), rieszRes y' z)
  let rieszHol : E → ℂ → ℝ → ℂ → E := fun y' lam' r' w =>
    (2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(lam', r'), (z - w)⁻¹ • rieszRes y' z)
  have resolvent_identity : ∀ (y' : E) {z w : ℂ},
      z ∈ resolventSet ℂ y' → w ∈ resolventSet ℂ y' →
      rieszRes y' z - rieszRes y' w = (w - z) • (rieszRes y' z * rieszRes y' w) := by
    intro y' z w hz hw
    have hzu : IsUnit (algebraMap ℂ E z - y') := hz
    have hwu : IsUnit (algebraMap ℂ E w - y') := hw
    have h2 : rieszRes y' z * (algebraMap ℂ E z - y') = 1 := Ring.inverse_mul_cancel _ hzu
    have h3 : (algebraMap ℂ E w - y') * rieszRes y' w = 1 := Ring.mul_inverse_cancel _ hwu
    have hdiff : (algebraMap ℂ E w - y') - (algebraMap ℂ E z - y') = algebraMap ℂ E (w - z) := by
      rw [map_sub]; abel
    calc
      rieszRes y' z - rieszRes y' w
          = rieszRes y' z * 1 - 1 * rieszRes y' w := by simp
      _ = rieszRes y' z * ((algebraMap ℂ E w - y') * rieszRes y' w) -
            (rieszRes y' z * (algebraMap ℂ E z - y')) * rieszRes y' w := by rw [h3, h2]
      _ = rieszRes y' z * ((algebraMap ℂ E w - y') - (algebraMap ℂ E z - y')) * rieszRes y' w := by
            noncomm_ring
      _ = rieszRes y' z * (algebraMap ℂ E (w - z)) * rieszRes y' w := by rw [hdiff]
      _ = (algebraMap ℂ E (w - z)) * (rieszRes y' z * rieszRes y' w) := by
            rw [← Algebra.commutes, mul_assoc]
      _ = (w - z) • (rieszRes y' z * rieszRes y' w) := (Algebra.smul_def _ _).symm
  have rieszRes_hasDerivAt : ∀ (y' : E) {z : ℂ}, z ∈ resolventSet ℂ y' →
      HasDerivAt (rieszRes y') (-(rieszRes y' z ^ 2)) z := by
    intro y' z hz
    have h := spectrum.hasDerivAt_resolvent_const_left hz
    convert h <;> rfl
  have rieszRes_differentiableAt : ∀ (y' : E) {z : ℂ}, z ∈ resolventSet ℂ y' →
      DifferentiableAt ℂ (rieszRes y') z := fun y' _ hz =>
    (rieszRes_hasDerivAt y' hz).differentiableAt
  have rieszRes_continuousOn_of_subset : ∀ (y' : E) {s : Set ℂ},
      s ⊆ resolventSet ℂ y' → ContinuousOn (rieszRes y') s := fun y' _ hs _ hz =>
    (rieszRes_differentiableAt y' (hs hz)).continuousAt.continuousWithinAt
  have rieszRes_circleIntegrable : ∀ {s : ℝ}, 0 < s → s ≤ r → CircleIntegrable (rieszRes y) lam s := by
    intro s hs0 hsr
    refine ContinuousOn.circleIntegrable hs0.le ?_
    refine rieszRes_continuousOn_of_subset y fun z hz => ?_
    rw [mem_sphere_iff_norm] at hz
    refine hiso z ?_ (hz.symm ▸ hsr)
    intro hzl
    rw [hzl, sub_self, norm_zero] at hz
    exact hs0.ne hz
  have rieszIdem_mul_rieszRes : ∀ {w : ℂ}, w ∈ ball lam r → w ≠ lam →
      rieszIdem y lam r * rieszRes y w = rieszRes y w - rieszHol y lam r w := by
    intro w hw_ball hw_ne
    have hw_norm_lt : ‖w - lam‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw_ball
    have hw_res : w ∈ resolventSet ℂ y := hiso w hw_ne hw_norm_lt.le
    have hf_int : CircleIntegrable (rieszRes y) lam r := rieszRes_circleIntegrable hr le_rfl
    have hsub_int : CircleIntegrable (fun z => (z - w)⁻¹) lam r :=
      circleIntegrable_sub_inv_iff.mpr (Or.inr fun h => by
        rw [abs_of_pos hr, mem_sphere_iff_norm] at h
        exact hw_norm_lt.ne h)
    have h1_int : CircleIntegrable (fun z => (z - w)⁻¹ • rieszRes y w) lam r :=
      hsub_int.smul_continuousOn continuousOn_const
    have h2_int : CircleIntegrable (fun z => (z - w)⁻¹ • rieszRes y z) lam r := by
      refine hsub_int.smul_continuousOn (rieszRes_continuousOn_of_subset y fun z hz => ?_)
      rw [abs_of_pos hr, mem_sphere_iff_norm] at hz
      exact hiso z (fun h => by rw [h, sub_self, norm_zero] at hz; exact hr.ne hz) hz.le
    have hmul_eq : ∮ z in C(lam, r), rieszRes y z * rieszRes y w =
        (∮ z in C(lam, r), (z - w)⁻¹ • rieszRes y w) -
          (∮ z in C(lam, r), (z - w)⁻¹ • rieszRes y z) := by
      rw [← circleIntegral.integral_sub h1_int h2_int]
      refine circleIntegral.integral_congr hr.le fun z hz => ?_
      have hz_norm : ‖z - lam‖ = r := mem_sphere_iff_norm.mp hz
      have hz_ne_lam : z ≠ lam := by
        intro h; rw [h, sub_self, norm_zero] at hz_norm; exact hr.ne hz_norm
      have hz_res : z ∈ resolventSet ℂ y := hiso z hz_ne_lam hz_norm.le
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by
        intro h; rw [← h, hz_norm] at hw_norm_lt; exact lt_irrefl r hw_norm_lt)
      have hres_id := resolvent_identity y hz_res hw_res
      calc
        rieszRes y z * rieszRes y w
            = -((z - w)⁻¹ • ((w - z) • (rieszRes y z * rieszRes y w))) := by
              rw [smul_smul]
              have hinv : (z - w)⁻¹ * (w - z) = -1 := by
                rw [show w - z = -(z - w) by ring, mul_neg, inv_mul_cancel₀ hzw]
              rw [hinv, neg_one_smul, neg_neg]
        _ = -((z - w)⁻¹ • (rieszRes y z - rieszRes y w)) := by rw [hres_id]
        _ = (z - w)⁻¹ • rieszRes y w - (z - w)⁻¹ • rieszRes y z := by
              rw [smul_sub, neg_sub]
    let mulR : E →L[ℂ] E := (ContinuousLinearMap.mul ℂ E).flip (rieszRes y w)
    have hmulR : rieszIdem y lam r * rieszRes y w =
        (2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(lam, r), rieszRes y z * rieszRes y w) := by
      change mulR (rieszIdem y lam r) = _
      dsimp only [rieszIdem]
      rw [map_smul, _l10 mulR hf_int]
      rfl
    rw [hmulR, hmul_eq, smul_sub]
    have hconst_int : (2 * Real.pi * Complex.I)⁻¹ •
        (∮ z in C(lam, r), (z - w)⁻¹ • rieszRes y w) = rieszRes y w := by
      let smulR : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ (rieszRes y w)
      have hpull : (∮ z in C(lam, r), (z - w)⁻¹ • rieszRes y w) =
          (∮ z in C(lam, r), (z - w)⁻¹) • rieszRes y w := by
        change ∮ z in C(lam, r), smulR (z - w)⁻¹ = smulR (∮ z in C(lam, r), (z - w)⁻¹)
        have h_ci : CircleIntegrable (fun z => (z - w)⁻¹) lam r := hsub_int
        unfold circleIntegral
        rw [← smulR.intervalIntegral_comp_comm h_ci.out]
        refine intervalIntegral.integral_congr fun _ _ => ?_
        exact (map_smul smulR _ _).symm
      rw [hpull, circleIntegral.integral_sub_inv_of_mem_ball hw_ball, smul_smul, inv_mul_cancel₀,
        one_smul]
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hconst_int]
  have rieszIdem_eq_of_le : ∀ {s : ℝ}, 0 < s → s ≤ r → rieszIdem y lam s = rieszIdem y lam r := by
    intro s hs0 hsr
    dsimp only [rieszIdem]
    congr 1
    symm
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs0 hsr
      Set.countable_empty ?_ ?_
    · refine rieszRes_continuousOn_of_subset y fun z hz => ?_
      refine hiso z ?_ (by simpa only [mem_closedBall, dist_eq_norm] using hz.1)
      intro h; rw [h] at hz; exact hz.2 (mem_ball_self hs0)
    · intro z hz
      refine rieszRes_differentiableAt y (hiso z ?_ (by
        have := mem_ball.mp hz.1.1; rw [dist_eq_norm] at this; exact this.le))
      intro h; rw [h] at hz; exact hz.1.2 (mem_closedBall_self hs0.le)
  have he_idem : rieszIdem y lam r * rieszIdem y lam r = rieszIdem y lam r := by
    let s := r / 2
    have hs0 : 0 < s := half_pos hr
    have hsr : s ≤ r := half_le_self hr.le
    have hs_lt : s < r := half_lt_self hr
    have h_ann : rieszIdem y lam s = rieszIdem y lam r := rieszIdem_eq_of_le hs0 hsr
    have hs_int : CircleIntegrable (rieszRes y) lam s := rieszRes_circleIntegrable hs0 hsr
    have hr_int : CircleIntegrable (rieszRes y) lam r := rieszRes_circleIntegrable hr le_rfl
    let rNN : NNReal := ⟨r, hr.le⟩
    have hrNN : (0 : NNReal) < rNN := hr
    have hr_eq : (rNN : ℝ) = r := rfl
    have hF_fps := hasFPowerSeriesOn_cauchy_integral (f := rieszRes y) (c := lam) (R := rNN)
      (hr_eq.symm ▸ hr_int) hrNN
    have hF_diff : ∀ w ∈ ball lam r, DifferentiableAt ℂ (rieszHol y lam r) w := by
      intro w hw
      have hw' : w ∈ eball lam (rNN : ENNReal) := by
        rw [mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < rNN from hr)).mpr (mem_ball.mp hw)
      exact hF_fps.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hw')
    have hF_cont : ContinuousOn (rieszHol y lam r) (closedBall lam s) := by
      refine hF_fps.continuousOn.mono fun w hw => ?_
      rw [mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < rNN from hr)).mpr
        ((mem_closedBall.mp hw).trans_lt hs_lt)
    have hF_int_zero : ∮ w in C(lam, s), rieszHol y lam r w = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le Set.countable_empty
        hF_cont fun w hw => hF_diff w (ball_subset_ball hsr hw.1)
    have hF_ci : CircleIntegrable (rieszHol y lam r) lam s :=
      (hF_cont.mono sphere_subset_closedBall).circleIntegrable hs0.le
    have h_key_sphere : Set.EqOn (fun w => rieszIdem y lam r * rieszRes y w)
        (fun w => rieszRes y w - rieszHol y lam r w) (sphere lam s) := by
      intro w hw
      have hw_norm : ‖w - lam‖ = s := mem_sphere_iff_norm.mp hw
      refine rieszIdem_mul_rieszRes ?_ ?_
      · rw [mem_ball, dist_eq_norm, hw_norm]; exact hs_lt
      · intro h; rw [h, sub_self, norm_zero] at hw_norm; exact hs0.ne hw_norm
    let mulL : E →L[ℂ] E := ContinuousLinearMap.mul ℂ E (rieszIdem y lam r)
    calc
      rieszIdem y lam r * rieszIdem y lam r
          = rieszIdem y lam r * rieszIdem y lam s := by rw [h_ann]
      _ = (2 * Real.pi * Complex.I)⁻¹ • (∮ w in C(lam, s), rieszIdem y lam r * rieszRes y w) := by
            change mulL ((2 * Real.pi * Complex.I)⁻¹ • (∮ w in C(lam, s), rieszRes y w)) = _
            rw [map_smul, _l10 mulL hs_int]
            rfl
      _ = (2 * Real.pi * Complex.I)⁻¹ • (∮ w in C(lam, s), rieszRes y w - rieszHol y lam r w) := by
            congr 1
            exact circleIntegral.integral_congr hs0.le h_key_sphere
      _ = (2 * Real.pi * Complex.I)⁻¹ • ((∮ w in C(lam, s), rieszRes y w) -
            (∮ w in C(lam, s), rieszHol y lam r w)) := by
            rw [circleIntegral.integral_sub hs_int hF_ci]
      _ = rieszIdem y lam s := by rw [hF_int_zero, sub_zero]
      _ = rieszIdem y lam r := h_ann
  have he_ne : rieszIdem y lam r ≠ 0 := by
    intro he0
    have hr_int : CircleIntegrable (rieszRes y) lam r := rieszRes_circleIntegrable hr le_rfl
    let rNN : NNReal := ⟨r, hr.le⟩
    have hrNN : (0 : NNReal) < rNN := hr
    have hr_eq : (rNN : ℝ) = r := rfl
    have hF_fps := hasFPowerSeriesOn_cauchy_integral (f := rieszRes y) (c := lam) (R := rNN)
      (hr_eq.symm ▸ hr_int) hrNN
    have hF_cont : ContinuousAt (rieszHol y lam r) lam := by
      refine hF_fps.continuousOn.continuousAt (isOpen_eball.mem_nhds ?_)
      rw [mem_eball, edist_self]
      exact ENNReal.coe_pos.mpr hrNN
    have h_ev : ∀ᶠ w in 𝓝 lam, ‖rieszHol y lam r w‖ ≤ ‖rieszHol y lam r lam‖ + 1 :=
      hF_cont.norm.eventually_le_const (lt_add_one _)
    rw [Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ0, hδ⟩ := h_ev
    let ε := min (r / 2) (min (δ / 2) ((‖rieszHol y lam r lam‖ + 2)⁻¹))
    have hε0 : 0 < ε := lt_min (half_pos hr) (lt_min (half_pos hδ0) (inv_pos.mpr (by positivity)))
    let w : ℂ := lam + ε
    have hw_sub : w - lam = ε := by simp [w]
    have hw_norm : ‖w - lam‖ = ε := by
      rw [hw_sub, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hw_ne : w ≠ lam := by
      intro h; rw [h, sub_self, norm_zero] at hw_norm; exact hε0.ne hw_norm
    have hw_ball : w ∈ ball lam r := by
      rw [mem_ball, dist_eq_norm, hw_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have hw_δ : dist w lam < δ := by
      rw [dist_eq_norm, hw_norm]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ0)
    have hRw_eq : rieszRes y w = rieszHol y lam r w := by
      have hk := rieszIdem_mul_rieszRes hw_ball hw_ne
      rw [he0, zero_mul] at hk
      exact sub_eq_zero.mp hk.symm
    have hRw_norm : ‖rieszRes y w‖ ≤ ‖rieszHol y lam r lam‖ + 1 := by
      rw [hRw_eq]; exact hδ hw_δ
    have h_prod_lt : ‖(w - lam) • rieszRes y w‖ < 1 := by
      rw [norm_smul, hw_norm]
      calc
        ε * ‖rieszRes y w‖ ≤ (‖rieszHol y lam r lam‖ + 2)⁻¹ * (‖rieszHol y lam r lam‖ + 1) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
        _ < 1 := by
          rw [inv_mul_lt_one₀ (by positivity)]
          linarith
    have h_unit1 : IsUnit (1 - (w - lam) • rieszRes y w) :=
      isUnit_one_sub_of_norm_lt_one h_prod_lt
    have hw_norm_le : ‖w - lam‖ ≤ r := (by simpa only [mem_ball, dist_eq_norm] using hw_ball : ‖w - lam‖ < r).le
    have h_unit2 : IsUnit (algebraMap ℂ E w - y) := hiso w hw_ne hw_norm_le
    have h_alg : (algebraMap ℂ E w - y) * (1 - (w - lam) • rieszRes y w) = algebraMap ℂ E lam - y := by
      rw [mul_sub, mul_one, Algebra.mul_smul_comm, show rieszRes y w = Ring.inverse (algebraMap ℂ E w - y) from rfl,
        Ring.mul_inverse_cancel _ h_unit2, Algebra.smul_def, mul_one, map_sub]
      abel
    have h_unit_lam : IsUnit (algebraMap ℂ E lam - y) :=
      h_alg ▸ h_unit2.mul h_unit1
    exact hlam h_unit_lam
  refine ⟨rieszIdem y lam r, he_idem, he_ne, fun Q hQ_2s hQ_cl hyQ => ?_⟩
  let Qℂ : Submodule ℂ E := Q.restrictScalars ℂ
  have _ : IsClosed (Qℂ : Set E) := hQ_cl
  let _ : SeminormedAddCommGroup (E ⧸ Qℂ) := Submodule.Quotient.seminormedAddCommGroup Qℂ
  let _ : NormedAddCommGroup (E ⧸ Qℂ) := Submodule.Quotient.normedAddCommGroup Qℂ
  let _ : NormedSpace ℂ (E ⧸ Qℂ) := Submodule.Quotient.normedSpace Qℂ ℂ
  have _ : CompleteSpace (E ⧸ Qℂ) := Submodule.Quotient.completeSpace Qℂ
  let f : E →L[ℂ] (E ⧸ Qℂ) :=
    { toLinearMap := Qℂ.mkQ
      cont := continuous_quot_mk }
  have hf_kill : ∀ z ∈ sphere lam r, f (y * rieszRes y z) = 0 := fun z _ => by
    change Qℂ.mkQ (y * rieszRes y z) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right (rieszRes y z) Q hyQ
  have hf_int : CircleIntegrable (rieszRes y) lam r := rieszRes_circleIntegrable hr le_rfl
  have h0_not_mem : (0 : ℂ) ∉ closedBall lam r := by
    rw [mem_closedBall, dist_zero_left]; linarith
  have hz_ne_zero : ∀ z ∈ closedBall lam r, z ≠ 0 := fun z hz h0 => h0_not_mem (h0 ▸ hz)
  have hinv_zero : ∮ z in C(lam, r), (z⁻¹ : ℂ) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty (continuousOn_inv₀.mono fun z hz => hz_ne_zero z hz) ?_
    intro z hz
    exact differentiableAt_id.inv (hz_ne_zero z (ball_subset_closedBall hz.1))
  have h_sphere : Set.EqOn (fun z => f (rieszRes y z)) (fun z => z⁻¹ • f 1) (sphere lam r) := by
    intro z hz
    have hz_norm : ‖z - lam‖ = r := mem_sphere_iff_norm.mp hz
    have hz_ne_lam : z ≠ lam := by
      intro h; rw [h, sub_self, norm_zero] at hz_norm; exact hr.ne hz_norm
    have hz_u : IsUnit (algebraMap ℂ E z - y) := hiso z hz_ne_lam hz_norm.le
    have hmul : (algebraMap ℂ E z - y) * rieszRes y z = 1 := Ring.mul_inverse_cancel _ hz_u
    have h1 : z • rieszRes y z - y * rieszRes y z = 1 := by
      simpa only [sub_mul, ← Algebra.smul_def] using hmul
    have h2 : z • f (rieszRes y z) = f 1 := by
      have := congrArg f h1
      rw [map_sub, map_smul, hf_kill z hz, sub_zero] at this
      exact this
    have hz0 : z ≠ 0 := hz_ne_zero z (sphere_subset_closedBall hz)
    calc
      f (rieszRes y z) = z⁻¹ • (z • f (rieszRes y z)) := by rw [inv_smul_smul₀ hz0]
      _ = z⁻¹ • f 1 := by rw [h2]
  let smulF : ℂ →L[ℂ] (E ⧸ Qℂ) := ContinuousLinearMap.toSpanSingleton ℂ (f 1)
  have h_inv_int : CircleIntegrable (fun z : ℂ => z⁻¹) lam r :=
    ContinuousOn.circleIntegrable hr.le (continuousOn_inv₀.mono fun z hz => hz_ne_zero z (sphere_subset_closedBall hz))
  have hf_e : f (rieszIdem y lam r) = 0 := by
    dsimp only [rieszIdem]
    rw [map_smul, _l10 f hf_int, circleIntegral.integral_congr hr.le h_sphere]
    have hpull : (∮ z in C(lam, r), z⁻¹ • f 1) = (∮ z in C(lam, r), (z⁻¹ : ℂ)) • f 1 := by
      change (∮ z in C(lam, r), smulF z⁻¹) = smulF (∮ z in C(lam, r), z⁻¹)
      unfold circleIntegral
      rw [← smulF.intervalIntegral_comp_comm h_inv_int.out]
      refine intervalIntegral.integral_congr fun _ _ => ?_
      exact (map_smul smulF _ _).symm
    rw [hpull, hinv_zero, zero_smul, smul_zero]
  change Qℂ.mkQ (rieszIdem y lam r) = 0 at hf_e
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hf_e
  exact hf_e
end P1RI
section P2BT
namespace BTS
open scoped Topology
theorem exists_uncountable_spectrum_of_split
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Nontrivial B]
    (hsplit : ∀ e : B, e * e = e → e ≠ 0 →
      ∃ e₀ e₁ : B, e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧ e₀ ≠ 0 ∧ e₁ ≠ 0 ∧
        e₀ * e₁ = 0 ∧ e₁ * e₀ = 0 ∧ e₀ + e₁ = e) :
    ∃ x : B, ¬ (spectrum ℂ x).Countable := by
  let splitBranch : { e : B // e * e = e ∧ e ≠ 0 } → Bool → { e : B // e * e = e ∧ e ≠ 0 } :=
    fun p b =>
      let h := hsplit p.1 p.2.1 p.2.2
      if b then
        ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.2.1⟩
      else
        ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2.1⟩
  have splitBranch_add : ∀ p : { e : B // e * e = e ∧ e ≠ 0 },
      (splitBranch p false).1 + (splitBranch p true).1 = p.1 := by
    intro p
    simp only [splitBranch, Bool.false_eq_true, ↓reduceIte]
    exact (hsplit p.1 p.2.1 p.2.2).choose_spec.choose_spec.2.2.2.2.2.2
  have splitBranch_orthog : ∀ (p : { e : B // e * e = e ∧ e ≠ 0 }) {b₁ b₂ : Bool},
      b₁ ≠ b₂ → (splitBranch p b₁).1 * (splitBranch p b₂).1 = 0 := by
    intro p b₁ b₂ h
    cases b₁ <;> cases b₂
    · exact absurd rfl h
    · simp only [splitBranch, Bool.false_eq_true, ↓reduceIte]
      exact (hsplit p.1 p.2.1 p.2.2).choose_spec.choose_spec.2.2.2.2.1
    · simp only [splitBranch, Bool.false_eq_true, ↓reduceIte]
      exact (hsplit p.1 p.2.1 p.2.2).choose_spec.choose_spec.2.2.2.2.2.1
    · exact absurd rfl h
  have splitBranch_mul_parent : ∀ (p : { e : B // e * e = e ∧ e ≠ 0 }) (b : Bool),
      (splitBranch p b).1 * p.1 = (splitBranch p b).1 ∧
        p.1 * (splitBranch p b).1 = (splitBranch p b).1 := by
    intro p b
    have hadd := splitBranch_add p
    cases b
    · have horth := splitBranch_orthog p (by decide : false ≠ true)
      have horth' := splitBranch_orthog p (by decide : true ≠ false)
      have hidem := (splitBranch p false).2.1
      rw [← hadd, mul_add, add_mul, hidem, horth, horth', add_zero]
      exact ⟨rfl, rfl⟩
    · have horth := splitBranch_orthog p (by decide : true ≠ false)
      have horth' := splitBranch_orthog p (by decide : false ≠ true)
      have hidem := (splitBranch p true).2.1
      rw [← hadd, mul_add, add_mul, hidem, horth, horth', zero_add]
      exact ⟨rfl, rfl⟩
  let treeNode : (n : ℕ) → (Fin n → Bool) → { e : B // e * e = e ∧ e ≠ 0 } :=
    Nat.rec (fun _ => ⟨1, one_mul 1, one_ne_zero⟩)
      (fun n prev w => splitBranch (prev (Fin.init w)) (w (Fin.last n)))
  let eNode : (n : ℕ) → (Fin n → Bool) → B := fun n w => (treeNode n w).1
  have eNode_idem : ∀ (n : ℕ) (w : Fin n → Bool), eNode n w * eNode n w = eNode n w :=
    fun n w => (treeNode n w).2.1
  have eNode_ne_zero : ∀ (n : ℕ) (w : Fin n → Bool), eNode n w ≠ 0 :=
    fun n w => (treeNode n w).2.2
  let restrFin : ∀ {m n : ℕ}, m ≤ n → (Fin n → Bool) → (Fin m → Bool) :=
    fun {_ _} h w i => w ⟨i.1, lt_of_lt_of_le i.2 h⟩
  have eNode_prefix_mul : ∀ {m n : ℕ} (h : m ≤ n) (w : Fin n → Bool),
      eNode m (restrFin h w) * eNode n w = eNode n w ∧
      eNode n w * eNode m (restrFin h w) = eNode n w := by
    intro m n
    induction n generalizing m with
    | zero =>
      intro h w
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      have hw : restrFin h w = w := funext fun i => Fin.elim0 i
      rw [hw, eNode_idem]
      exact ⟨rfl, rfl⟩
    | succ n ih_n =>
      intro h w
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · have hw : restrFin h w = w := by ext i; rfl
        rw [hw, eNode_idem (n + 1) w]
        exact ⟨rfl, rfl⟩
      · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hparent := splitBranch_mul_parent (treeNode n (Fin.init w)) (w (Fin.last n))
        change eNode (n + 1) w * eNode n (Fin.init w) = eNode (n + 1) w ∧
            eNode n (Fin.init w) * eNode (n + 1) w = eNode (n + 1) w at hparent
        have ih := ih_n hmn (Fin.init w)
        have hrestr : restrFin hmn (Fin.init w) = restrFin h w := by ext i; rfl
        rw [hrestr] at ih
        constructor
        · calc
            eNode m (restrFin h w) * eNode (n + 1) w
                = eNode m (restrFin h w) * (eNode n (Fin.init w) * eNode (n + 1) w) := by
                  rw [hparent.2]
            _ = (eNode m (restrFin h w) * eNode n (Fin.init w)) * eNode (n + 1) w := by
                  rw [mul_assoc]
            _ = eNode n (Fin.init w) * eNode (n + 1) w := by rw [ih.1]
            _ = eNode (n + 1) w := hparent.2
        · calc
            eNode (n + 1) w * eNode m (restrFin h w)
                = (eNode (n + 1) w * eNode n (Fin.init w)) * eNode m (restrFin h w) := by
                  rw [hparent.1]
            _ = eNode (n + 1) w * (eNode n (Fin.init w) * eNode m (restrFin h w)) := by
                  rw [mul_assoc]
            _ = eNode (n + 1) w * eNode n (Fin.init w) := by rw [ih.2]
            _ = eNode (n + 1) w := hparent.1
  have eNode_orthog : ∀ {n : ℕ} {u v : Fin n → Bool}, u ≠ v → eNode n u * eNode n v = 0 := by
    intro n
    induction n with
    | zero => intro u v huv; exact absurd (Subsingleton.elim u v) huv
    | succ n ih_n =>
      intro u v huv
      by_cases hinit : Fin.init u = Fin.init v
      · have hlast : u (Fin.last n) ≠ v (Fin.last n) := by
          intro h
          apply huv
          ext i
          refine Fin.lastCases h (fun j => ?_) i
          exact congrFun hinit j
        change (splitBranch (treeNode n (Fin.init u)) (u (Fin.last n))).1 *
          (splitBranch (treeNode n (Fin.init v)) (v (Fin.last n))).1 = 0
        rw [hinit]
        exact splitBranch_orthog (treeNode n (Fin.init v)) hlast
      · have ih := ih_n hinit
        have hu := (splitBranch_mul_parent (treeNode n (Fin.init u)) (u (Fin.last n))).1
        have hv := (splitBranch_mul_parent (treeNode n (Fin.init v)) (v (Fin.last n))).2
        change eNode (n + 1) u * eNode n (Fin.init u) = eNode (n + 1) u at hu
        change eNode n (Fin.init v) * eNode (n + 1) v = eNode (n + 1) v at hv
        calc
          eNode (n + 1) u * eNode (n + 1) v
              = (eNode (n + 1) u * eNode n (Fin.init u)) *
                  (eNode n (Fin.init v) * eNode (n + 1) v) := by rw [hu, hv]
          _ = eNode (n + 1) u * (eNode n (Fin.init u) * eNode n (Fin.init v)) *
                eNode (n + 1) v := by noncomm_ring
          _ = 0 := by rw [ih]; simp
  let q : ℕ → B := fun k => ∑ w : Fin k → Bool, eNode (k + 1) (Fin.snoc w true)
  have qTerm_mul_eNode : ∀ {k N : ℕ} (hk : k < N) (w : Fin N → Bool),
      q k * eNode N w = if w ⟨k, hk⟩ then eNode N w else 0 := by
    intro k N hk w
    have hk1 : k + 1 ≤ N := hk
    have hpref := (eNode_prefix_mul hk1 w).1
    set wk1 : Fin (k + 1) → Bool := restrFin hk1 w
    dsimp only [q]
    rw [Finset.sum_mul]
    have hterm : ∀ u : Fin k → Bool,
        eNode (k + 1) (Fin.snoc u true) * eNode N w =
          if Fin.snoc u true = wk1 then eNode N w else 0 := by
      intro u
      by_cases hu : Fin.snoc u true = wk1
      · rw [if_pos hu, ← hpref, ← mul_assoc, hu, eNode_idem (k + 1) wk1, hpref]
      · rw [if_neg hu, ← hpref, ← mul_assoc, eNode_orthog hu, zero_mul]
    simp_rw [hterm]
    by_cases hwk : w ⟨k, hk⟩ = true
    · rw [if_pos hwk]
      have huniq : ∃! u : Fin k → Bool, Fin.snoc u true = wk1 := by
        refine ⟨Fin.init wk1, ?_, ?_⟩
        · ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [wk1, restrFin, hwk]
          · simp [Fin.snoc_castSucc, Fin.init]
        · intro u hu
          ext j
          have := congrFun hu j.castSucc
          simpa [Fin.snoc_castSucc, Fin.init] using this
      obtain ⟨u0, hu0, hu_uniq⟩ := huniq
      rw [Finset.sum_eq_single u0]
      · simp [hu0]
      · intro u _ hne
        rw [if_neg (fun h => hne (hu_uniq u h))]
      · intro hmem; exact absurd (Finset.mem_univ u0) hmem
    · have hwkf : w ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hwk
      rw [if_neg hwk]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg]
      intro heq
      have := congrFun heq (Fin.last k)
      simp [wk1, restrFin, hwkf] at this
  let epsSeq : ℕ → ℝ :=
    Nat.rec (1 / (4 * (‖q 0‖ + 1)))
      (fun k prev => min (prev / 3) ((2 : ℝ) ^ (-(k + 2 : ℤ)) / (‖q (k + 1)‖ + 1)))
  have epsSeq_pos : ∀ k : ℕ, 0 < epsSeq k := by
    intro k
    induction k with
    | zero => change 0 < 1 / (4 * (‖q 0‖ + 1)); positivity
    | succ k ih =>
      change 0 < min (epsSeq k / 3) ((2 : ℝ) ^ (-(k + 2 : ℤ)) / (‖q (k + 1)‖ + 1))
      exact lt_min (div_pos ih (by norm_num)) (div_pos (by positivity) (by positivity))
  have epsSeq_succ_le_third : ∀ k : ℕ, epsSeq (k + 1) ≤ epsSeq k / 3 := fun k => min_le_left _ _
  have epsSeq_mul_bound : ∀ k : ℕ, epsSeq k * (‖q k‖ + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    cases k with
    | zero =>
      have hpos : 0 < ‖q 0‖ + 1 := by positivity
      dsimp only [epsSeq]
      calc
        1 / (4 * (‖q 0‖ + 1)) * (‖q 0‖ + 1) = 1 / 4 := by field_simp [hpos.ne']
        _ ≤ (1 / 2 : ℝ) ^ (0 + 1) := by norm_num
    | succ k =>
      have hpos : 0 < ‖q (k + 1)‖ + 1 := by positivity
      have hle : epsSeq (k + 1) ≤ (2 : ℝ) ^ (-(k + 2 : ℤ)) / (‖q (k + 1)‖ + 1) :=
        min_le_right _ _
      calc
        epsSeq (k + 1) * (‖q (k + 1)‖ + 1)
            ≤ ((2 : ℝ) ^ (-(k + 2 : ℤ)) / (‖q (k + 1)‖ + 1)) * (‖q (k + 1)‖ + 1) := by gcongr
        _ = (2 : ℝ) ^ (-(k + 2 : ℤ)) := div_mul_cancel₀ _ hpos.ne'
        _ = (1 / 2 : ℝ) ^ (k + 2) := by
              rw [show (-(k + 2 : ℤ)) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
                inv_eq_one_div, div_pow, one_pow]
  have epsSeq_le_half_pow : ∀ k : ℕ, epsSeq k ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k => by
    have h1 : 1 ≤ ‖q k‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    have hpos : 0 ≤ epsSeq k := (epsSeq_pos k).le
    calc
      epsSeq k = epsSeq k * 1 := (mul_one _).symm
      _ ≤ epsSeq k * (‖q k‖ + 1) := mul_le_mul_of_nonneg_left h1 hpos
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := epsSeq_mul_bound k
  have epsSeq_add_le_third_pow : ∀ k m : ℕ,
      epsSeq (k + 1 + m) ≤ (1 / 3 : ℝ) ^ (m + 1) * epsSeq k := by
    intro k m
    induction m with
    | zero =>
      rw [Nat.add_zero, zero_add, pow_one, one_div]
      simpa only [div_eq_inv_mul, mul_comm] using epsSeq_succ_le_third k
    | succ m ih =>
      calc
        epsSeq (k + 1 + (m + 1))
            = epsSeq (k + 1 + m + 1) := by ring_nf
        _ ≤ epsSeq (k + 1 + m) / 3 := epsSeq_succ_le_third (k + 1 + m)
        _ ≤ ((1 / 3 : ℝ) ^ (m + 1) * epsSeq k) / 3 := by gcongr
        _ = (1 / 3 : ℝ) ^ (m + 2) * epsSeq k := by ring
  let lamR : (ℕ → Bool) → ℝ := fun δ => ∑' k : ℕ, if δ k then epsSeq k else 0
  have summable_epsSeq : Summable epsSeq := by
    have hsum_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
      simpa only [pow_succ'] using
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    exact Summable.of_nonneg_of_le (fun k => (epsSeq_pos k).le) epsSeq_le_half_pow hsum_half
  have summable_lamR : ∀ δ : ℕ → Bool, Summable (fun k : ℕ => if δ k then epsSeq k else 0) :=
    fun δ => Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact (epsSeq_pos k).le; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact (epsSeq_pos k).le])
      summable_epsSeq
  have lamR_injective : Function.Injective lamR := by
    intro δ₁ δ₂ hre
    by_contra hne
    have hdiff : ∃ k : ℕ, δ₁ k ≠ δ₂ k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let k := Nat.find hdiff
    have hk_ne : δ₁ k ≠ δ₂ k := Nat.find_spec hdiff
    have hk_min : ∀ j < k, δ₁ j = δ₂ j := fun j hj => not_not.mp (Nat.find_min hdiff hj)
    have hsum_third : (∑' m : ℕ, epsSeq (k + 1 + m)) ≤ (1 / 2 : ℝ) * epsSeq k := by
      have h_s1 : Summable (fun m : ℕ => epsSeq (k + 1 + m)) :=
        ((summable_nat_add_iff (k + 1)).mpr summable_epsSeq).congr fun m => by rw [add_comm]
      have h_s2 : Summable (fun m : ℕ => (1 / 3 : ℝ) ^ (m + 1) * epsSeq k) := by
        have hg : Summable (fun m : ℕ => (1 / 3 : ℝ) ^ m) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact ((hg.mul_left (1 / 3 : ℝ)).mul_right (epsSeq k)).congr fun m => by rw [pow_succ']
      calc
        ∑' m : ℕ, epsSeq (k + 1 + m)
            ≤ ∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1) * epsSeq k :=
              h_s1.tsum_le_tsum (epsSeq_add_le_third_pow k) h_s2
        _ = (∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1)) * epsSeq k := tsum_mul_right
        _ = (1 / 2 : ℝ) * epsSeq k := by
            have hgeo : (∑' m : ℕ, (1 / 3 : ℝ) ^ (m + 1)) = 1 / 2 := by
              have h0 : (∑' m : ℕ, (1 / 3 : ℝ) ^ m) = 3 / 2 := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
              simp_rw [pow_succ']
              rw [tsum_mul_left, h0]
              norm_num
            rw [hgeo]
    have hgap : ∀ a b : ℕ → Bool, a k = true → b k = false →
        (∀ j < k, a j = b j) → lamR b < lamR a := by
      intro a b ha hb hab
      have h1 := (summable_lamR a).sum_add_tsum_nat_add (k + 1)
      have h2 := (summable_lamR b).sum_add_tsum_nat_add (k + 1)
      have hprefix : ∑ i ∈ Finset.range k, (if a i then epsSeq i else 0) =
          ∑ i ∈ Finset.range k, (if b i then epsSeq i else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [hab j (Finset.mem_range.mp hj)]
      have hpa : ∑ i ∈ Finset.range (k + 1), (if a i then epsSeq i else 0) =
          (∑ i ∈ Finset.range k, (if a i then epsSeq i else 0)) + epsSeq k := by
        rw [Finset.sum_range_succ, if_pos ha]
      have hpb : ∑ i ∈ Finset.range (k + 1), (if b i then epsSeq i else 0) =
          ∑ i ∈ Finset.range k, (if b i then epsSeq i else 0) := by
        rw [Finset.sum_range_succ, if_neg (by simp [hb]), add_zero]
      have htail_b : (∑' m : ℕ, if b (m + (k + 1)) then epsSeq (m + (k + 1)) else 0) ≤
          ∑' m : ℕ, epsSeq (k + 1 + m) := by
        refine ((summable_nat_add_iff (k + 1)).mpr (summable_lamR b)).tsum_le_tsum ?_
          (((summable_nat_add_iff (k + 1)).mpr summable_epsSeq).congr fun m => by rw [add_comm])
        intro m; rw [add_comm m (k + 1)]; split_ifs <;> [exact le_rfl; exact (epsSeq_pos _).le]
      have htail_a : 0 ≤ ∑' m : ℕ, if a (m + (k + 1)) then epsSeq (m + (k + 1)) else 0 :=
        tsum_nonneg fun m => by split_ifs <;> [exact (epsSeq_pos (m + (k + 1))).le; exact le_rfl]
      have hεk : 0 < epsSeq k := epsSeq_pos k
      change (∑' i, if b i then epsSeq i else 0) < ∑' i, if a i then epsSeq i else 0
      rw [← h1, ← h2, hpa, hpb, hprefix]
      calc
        (∑ i ∈ Finset.range k, if b i then epsSeq i else 0) +
            ∑' m : ℕ, (if b (m + (k + 1)) then epsSeq (m + (k + 1)) else 0)
            ≤ (∑ i ∈ Finset.range k, if b i then epsSeq i else 0) + (1 / 2 : ℝ) * epsSeq k := by
              linarith [htail_b, hsum_third]
        _ < (∑ i ∈ Finset.range k, if b i then epsSeq i else 0) + epsSeq k := by linarith
        _ ≤ (∑ i ∈ Finset.range k, if b i then epsSeq i else 0) + epsSeq k +
            ∑' m : ℕ, (if a (m + (k + 1)) then epsSeq (m + (k + 1)) else 0) := by
              linarith [htail_a]
    cases h1 : δ₁ k <;> cases h2 : δ₂ k
    · exact hk_ne (h1.trans h2.symm)
    · exact absurd hre (hgap δ₂ δ₁ h2 h1 (fun j hj => (hk_min j hj).symm)).ne
    · exact absurd hre.symm (hgap δ₁ δ₂ h1 h2 hk_min).ne
    · exact hk_ne (h1.trans h2.symm)
  let x : B := ∑' k : ℕ, Complex.ofReal (epsSeq k) • q k
  have hsum_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa only [pow_succ'] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hsum_x : Summable (fun k : ℕ => Complex.ofReal (epsSeq k) • q k) := by
    refine Summable.of_norm_bounded hsum_half fun k => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (epsSeq_pos k).le]
    calc
      epsSeq k * ‖q k‖ ≤ epsSeq k * (‖q k‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (epsSeq_pos k).le
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) := epsSeq_mul_bound k
  let lam : (ℕ → Bool) → ℂ := fun δ => ((lamR δ : ℝ) : ℂ)
  have hlam_inj : Function.Injective lam := fun δ₁ δ₂ h =>
    lamR_injective (Complex.ofReal_inj.mp h)
  have hspec_mem : ∀ δ : ℕ → Bool, lam δ ∈ spectrum ℂ x := by
    intro δ hunit
    obtain ⟨u, hu⟩ := hunit
    have hu_left : (↑u⁻¹ : B) * (algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x) = 1 := by
      rw [← hu]; exact u.inv_mul
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖(↑u⁻¹ : B)‖ * (1 / 2 : ℝ) ^ N < 1 := by
      have htend : Filter.Tendsto (fun N : ℕ => ‖(↑u⁻¹ : B)‖ * (1 / 2 : ℝ) ^ N) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ‖(↑u⁻¹ : B)‖
      exact (htend.eventually (gt_mem_nhds zero_lt_one)).exists
    let wN : Fin N → Bool := fun i => δ i.1
    let eN : B := eNode N wN
    have heN_pos : 0 < ‖eN‖ := norm_pos_iff.mpr (eNode_ne_zero N wN)
    let smulE : ℂ →L[ℂ] B := ContinuousLinearMap.toSpanSingleton ℂ eN
    have hsum_lamC_base : Summable (fun k : ℕ => if δ k then Complex.ofReal (epsSeq k) else 0) := by
      have h := Complex.ofRealCLM.summable (summable_lamR δ)
      refine h.congr fun k => ?_
      split_ifs <;> simp
    have hsum_lamC : Summable (fun k : ℕ => if δ k then Complex.ofReal (epsSeq k) • eN else 0) := by
      have h := smulE.summable hsum_lamC_base
      refine h.congr fun k => ?_
      split_ifs <;> simp [smulE]
    have hlam_mul : algebraMap ℂ B ((lamR δ : ℝ) : ℂ) * eN =
        ∑' k : ℕ, if δ k then Complex.ofReal (epsSeq k) • eN else 0 := by
      have h_eq : (fun k : ℕ => if δ k then Complex.ofReal (epsSeq k) • eN else 0) =
          fun k => smulE (if δ k then Complex.ofReal (epsSeq k) else 0) := by
        ext k; split_ifs <;> simp [smulE]
      rw [← Algebra.smul_def, h_eq]
      change smulE ((lamR δ : ℝ) : ℂ) = ∑' k, smulE _
      have hlam_eq : ((lamR δ : ℝ) : ℂ) = ∑' k : ℕ, (if δ k then Complex.ofReal (epsSeq k) else 0) := by
        have h := Complex.ofRealCLM.map_tsum (summable_lamR δ)
        refine h.trans (tsum_congr fun k => ?_)
        split_ifs <;> simp
      rw [hlam_eq]
      exact smulE.map_tsum hsum_lamC_base
    let mulE : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip eN
    have hx_mul : x * eN = ∑' k : ℕ, Complex.ofReal (epsSeq k) • (q k * eN) := by
      change mulE x = _
      rw [mulE.map_tsum hsum_x]
      refine tsum_congr fun k => ?_
      change (Complex.ofReal (epsSeq k) • q k) * eN = Complex.ofReal (epsSeq k) • (q k * eN)
      rw [smul_mul_assoc]
    have hsum_xe : Summable (fun k : ℕ => Complex.ofReal (epsSeq k) • (q k * eN)) := by
      refine (mulE.summable hsum_x).congr fun k => ?_
      change (Complex.ofReal (epsSeq k) • q k) * eN = Complex.ofReal (epsSeq k) • (q k * eN)
      rw [smul_mul_assoc]
    have hdiff_sum : (algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x) * eN =
        ∑' k : ℕ, ((if δ k then Complex.ofReal (epsSeq k) • eN else 0) - Complex.ofReal (epsSeq k) • (q k * eN)) := by
      rw [sub_mul, hlam_mul, hx_mul, ← (hsum_lamC.tsum_sub hsum_xe)]
    have hsum_diff : Summable (fun k : ℕ =>
        (if δ k then Complex.ofReal (epsSeq k) • eN else 0) - Complex.ofReal (epsSeq k) • (q k * eN)) :=
      hsum_lamC.sub hsum_xe
    have hsplit_sum := hsum_diff.sum_add_tsum_nat_add N
    have hprefix_zero : ∑ k ∈ Finset.range N,
        ((if δ k then Complex.ofReal (epsSeq k) • eN else 0) - Complex.ofReal (epsSeq k) • (q k * eN)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hklt : k < N := Finset.mem_range.mp hk
      rw [qTerm_mul_eNode hklt wN]
      change (if δ k then Complex.ofReal (epsSeq k) • eN else 0) -
        Complex.ofReal (epsSeq k) • (if δ k then eN else 0) = 0
      split_ifs <;> simp
    rw [hprefix_zero, zero_add] at hsplit_sum
    have htail_bound : ∀ m : ℕ,
        ‖(if δ (m + N) then Complex.ofReal (epsSeq (m + N)) • eN else 0) -
          Complex.ofReal (epsSeq (m + N)) • (q (m + N) * eN)‖ ≤ (1 / 2 : ℝ) ^ (m + N + 1) * ‖eN‖ := by
      intro m
      have h1 : ‖if δ (m + N) then Complex.ofReal (epsSeq (m + N)) • eN else 0‖ ≤
          epsSeq (m + N) * ‖eN‖ := by
        split_ifs
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (epsSeq_pos _).le]
        · rw [norm_zero]; exact mul_nonneg (epsSeq_pos _).le (norm_nonneg _)
      have h2 : ‖Complex.ofReal (epsSeq (m + N)) • (q (m + N) * eN)‖ ≤
          epsSeq (m + N) * ‖q (m + N)‖ * ‖eN‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (epsSeq_pos _).le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (epsSeq_pos _).le
      calc
        ‖(if δ (m + N) then Complex.ofReal (epsSeq (m + N)) • eN else 0) -
            Complex.ofReal (epsSeq (m + N)) • (q (m + N) * eN)‖
            ≤ ‖if δ (m + N) then Complex.ofReal (epsSeq (m + N)) • eN else 0‖ +
              ‖Complex.ofReal (epsSeq (m + N)) • (q (m + N) * eN)‖ := norm_sub_le _ _
        _ ≤ epsSeq (m + N) * ‖eN‖ + epsSeq (m + N) * ‖q (m + N)‖ * ‖eN‖ := add_le_add h1 h2
        _ = (epsSeq (m + N) * (‖q (m + N)‖ + 1)) * ‖eN‖ := by ring
        _ ≤ (1 / 2 : ℝ) ^ (m + N + 1) * ‖eN‖ := by gcongr; exact epsSeq_mul_bound (m + N)
    have hsum_tail_rhs : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N + 1) * ‖eN‖) := by
      have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((hg.mul_left ((1 / 2 : ℝ) ^ (N + 1))).mul_right ‖eN‖).congr fun m => by
        rw [show m + N + 1 = (N + 1) + m by ring, pow_add]; ring
    have htsum_tail_rhs : (∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N + 1) * ‖eN‖) = (1 / 2 : ℝ) ^ N * ‖eN‖ := by
      rw [tsum_mul_right]
      congr 1
      have hgeo : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hpow : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N + 1)) =
          fun m => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m := by
        ext m; rw [show m + N + 1 = (N + 1) + m by ring, pow_add]
      rw [hpow, tsum_mul_left, hgeo]
      ring
    have hnorm_le : ‖(algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x) * eN‖ ≤ (1 / 2 : ℝ) ^ N * ‖eN‖ := by
      rw [hdiff_sum, ← hsplit_sum, ← htsum_tail_rhs]
      exact tsum_of_norm_bounded hsum_tail_rhs.hasSum htail_bound
    have hcontra : ‖eN‖ < ‖eN‖ := by
      calc
        ‖eN‖ = ‖((↑u⁻¹ : B) * (algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x)) * eN‖ := by
              rw [hu_left, one_mul]
        _ = ‖(↑u⁻¹ : B) * ((algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x) * eN)‖ := by rw [mul_assoc]
        _ ≤ ‖(↑u⁻¹ : B)‖ * ‖(algebraMap ℂ B ((lamR δ : ℝ) : ℂ) - x) * eN‖ := norm_mul_le _ _
        _ ≤ ‖(↑u⁻¹ : B)‖ * ((1 / 2 : ℝ) ^ N * ‖eN‖) := by gcongr
        _ = (‖(↑u⁻¹ : B)‖ * (1 / 2 : ℝ) ^ N) * ‖eN‖ := by ring
        _ < 1 * ‖eN‖ := mul_lt_mul_of_pos_right hN heN_pos
        _ = ‖eN‖ := one_mul _
    exact lt_irrefl _ hcontra
  refine ⟨x, fun hcount => ?_⟩
  have hrange_count : (Set.range lam).Countable := hcount.mono (Set.range_subset_iff.mpr hspec_mem)
  have hdom_count : Countable (ℕ → Bool) := by
    have : Countable (Set.range lam) := hrange_count.to_subtype
    exact Function.Injective.countable (f := Set.rangeFactorization lam) fun a b h =>
      hlam_inj (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hdiag := congrFun hn n
  cases hfn : f n n <;> simp [hfn] at hdiag
end BTS
end P2BT
section P3BT
namespace BMI
open scoped Topology
private lemma one_sub_mul_geom {A : Type*} [Ring A] (u : A) :
    ∀ k : ℕ, (1 - u) * ∑ j ∈ Finset.range k, u ^ j = 1 - u ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom u k, pow_succ']
    noncomm_ring
private lemma geom_mul_one_sub {A : Type*} [Ring A] (u : A) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, u ^ j) * (1 - u) = 1 - u ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_mul_one_sub u k, pow_succ]
    noncomm_ring
private lemma _l11 {A : Type*} [Ring A] {u : A} (hu : IsNilpotent u) :
    IsUnit (1 - u) := by
  obtain ⟨m, hm⟩ := hu
  refine ⟨⟨1 - u, ∑ j ∈ Finset.range m, u ^ j, ?_, ?_⟩, rfl⟩
  · rw [one_sub_mul_geom u m, hm, sub_zero]
  · rw [geom_mul_one_sub u m, hm, sub_zero]
private lemma _l38 {A : Type*} [Ring A] [Algebra ℂ A] [Nontrivial A]
    [Module.Finite ℂ A] (hss : Ring.jacobson A = ⊥)
    (hno_idem : ∀ q : A, q * q = q → q = 0 ∨ q = 1) (a : A) :
    ∃ c : ℂ, a = c • (1 : A) := by
  have hint : ∀ x : A, IsIntegral ℂ x := fun x => Algebra.IsIntegral.isIntegral x
  have hsingle : ∀ x : A, ∃ c : ℂ, IsNilpotent (x - c • (1 : A)) := by
    intro x
    let P := minpoly ℂ x
    have hP_monic : P.Monic := minpoly.monic (hint x)
    have hP_ne0 : P ≠ 0 := hP_monic.ne_zero
    have hP_eval : Polynomial.aeval x P = 0 := minpoly.aeval ℂ x
    have hP_deg : 0 < P.natDegree := minpoly.natDegree_pos (hint x)
    have hP_deg_ne0 : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP_ne0]
      exact Nat.cast_ne_zero.mpr hP_deg.ne'
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hP_deg_ne0
    have hdvd1 : Polynomial.X - Polynomial.C c ∣ P := Polynomial.dvd_iff_isRoot.mpr hc
    have hbound : ∃ k : ℕ, ¬ (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣ P := by
      refine ⟨P.natDegree, fun hd => ?_⟩
      have hle := Polynomial.natDegree_le_of_dvd hd hP_ne0
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
      omega
    classical
    let k := Nat.find hbound
    have hk_not : ¬ (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣ P := Nat.find_spec hbound
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk_eq, zero_add, pow_one] at hk_not
      exact hk_not hdvd1
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hk_dvd : (Polynomial.X - Polynomial.C c) ^ k ∣ P := by
      rw [hk']
      exact not_not.mp (Nat.find_min hbound (by omega))
    obtain ⟨Q, hPQ⟩ := hk_dvd
    have hQ_ndvd : ¬ (Polynomial.X - Polynomial.C c ∣ Q) := by
      intro hdQ
      apply hk_not
      rw [hPQ, pow_succ]
      exact mul_dvd_mul_left _ hdQ
    have hQ_ne0 : Q ≠ 0 := fun hQ0 => hP_ne0 (by rw [hPQ, hQ0, mul_zero])
    have hlin_monic : ((Polynomial.X - Polynomial.C c) ^ k).Monic :=
      (Polynomial.monic_X_sub_C c).pow k
    have hlin_ne0 : (Polynomial.X - Polynomial.C c) ^ k ≠ 0 :=
      pow_ne_zero k (Polynomial.X_sub_C_ne_zero c)
    by_cases hQ_deg : Q.natDegree = 0
    · have hQ_monic : Q.Monic :=
        Polynomial.Monic.of_mul_monic_left hlin_monic (hPQ ▸ hP_monic)
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
      rw [hQ1, mul_one] at hPQ
      refine ⟨c, k, ?_⟩
      have haev : Polynomial.aeval x P = 0 := hP_eval
      rw [hPQ, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one] at haev
      exact haev
    · have hQ_deg_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ_deg
      have hirr : Irreducible (Polynomial.X - Polynomial.C c) :=
        Polynomial.irreducible_X_sub_C c
      have hcop1 : IsCoprime (Polynomial.X - Polynomial.C c) Q :=
        hirr.coprime_iff_not_dvd.mpr hQ_ndvd
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C c) ^ k) Q :=
        hcop1.pow_left
      obtain ⟨U, V, hUV⟩ := hcop
      let q : A := Polynomial.aeval x (U * (Polynomial.X - Polynomial.C c) ^ k)
      have hq_def : Polynomial.aeval x (U * (Polynomial.X - Polynomial.C c) ^ k) = q := rfl
      have hq_idem : q * q = q := by
        have hmul : (U * (Polynomial.X - Polynomial.C c) ^ k) *
            (1 - U * (Polynomial.X - Polynomial.C c) ^ k) = U * V * P := by
          have h1sub : 1 - U * (Polynomial.X - Polynomial.C c) ^ k = V * Q := by
            rw [← hUV]; ring
          rw [h1sub, hPQ]; ring
        have hq0 : q * (1 - q) = 0 := by
          have := congrArg (Polynomial.aeval x) hmul
          rw [map_mul, map_sub, map_one, hq_def, map_mul, hP_eval, mul_zero] at this
          exact this
        calc
          q * q = q - q * (1 - q) := by noncomm_ring
          _ = q := by rw [hq0, sub_zero]
      rcases hno_idem q hq_idem with hq0 | hq1
      · have hdeg_lt : ((Polynomial.X - Polynomial.C c) ^ k).natDegree < P.natDegree := by
          rw [hPQ, Polynomial.natDegree_mul hlin_ne0 hQ_ne0]
          omega
        have haev_k : Polynomial.aeval x ((Polynomial.X - Polynomial.C c) ^ k) = 0 := by
          have hid : (Polynomial.X - Polynomial.C c) ^ k =
              (Polynomial.X - Polynomial.C c) ^ k * (U * (Polynomial.X - Polynomial.C c) ^ k) +
                V * P := by
            calc
              (Polynomial.X - Polynomial.C c) ^ k
                  = (Polynomial.X - Polynomial.C c) ^ k *
                      (U * (Polynomial.X - Polynomial.C c) ^ k + V * Q) := by rw [hUV, mul_one]
              _ = (Polynomial.X - Polynomial.C c) ^ k * (U * (Polynomial.X - Polynomial.C c) ^ k) +
                    V * ((Polynomial.X - Polynomial.C c) ^ k * Q) := by ring
              _ = _ := by rw [hPQ]
          have := congrArg (Polynomial.aeval x) hid
          rw [map_add, map_mul, hq_def, hq0, mul_zero, map_mul, hP_eval, mul_zero, add_zero] at this
          exact this
        have h_le := minpoly.min ℂ x hlin_monic haev_k
        have : ((Polynomial.X - Polynomial.C c) ^ k).degree < P.degree := by
          rw [Polynomial.degree_eq_natDegree hlin_ne0, Polynomial.degree_eq_natDegree hP_ne0]
          exact Nat.cast_lt.mpr hdeg_lt
        exact absurd this (not_lt.mpr h_le)
      · have hQ_monic : Q.Monic :=
          Polynomial.Monic.of_mul_monic_left hlin_monic (hPQ ▸ hP_monic)
        have hdeg_lt : Q.natDegree < P.natDegree := by
          rw [hPQ, Polynomial.natDegree_mul hlin_ne0 hQ_ne0,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          omega
        have haev_Q : Polynomial.aeval x Q = 0 := by
          have hmulP : Q * (U * (Polynomial.X - Polynomial.C c) ^ k) = U * P := by
            rw [hPQ]; ring
          have := congrArg (Polynomial.aeval x) hmulP
          rw [map_mul, hq_def, hq1, mul_one, map_mul, hP_eval, mul_zero] at this
          exact this
        have h_le := minpoly.min ℂ x hQ_monic haev_Q
        have : Q.degree < P.degree := by
          rw [Polynomial.degree_eq_natDegree hQ_ne0, Polynomial.degree_eq_natDegree hP_ne0]
          exact Nat.cast_lt.mpr hdeg_lt
        exact absurd this (not_lt.mpr h_le)
  have hnilp_zero : ∀ z : A, IsNilpotent z → z = 0 := by
    intro z hz
    have hz_jac : z ∈ Ring.jacobson A := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro b
      obtain ⟨c, hc⟩ := hsingle (b * z)
      have hc0 : c = 0 := by
        by_contra hne
        have hnilp_u : IsNilpotent (c⁻¹ • (c • (1 : A) - b * z)) := by
          obtain ⟨m, hm⟩ := hc
          refine ⟨m, ?_⟩
          have hsub : c⁻¹ • (c • (1 : A) - b * z) = (-c⁻¹) • (b * z - c • (1 : A)) := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul, neg_smul, smul_sub, smul_smul,
              inv_mul_cancel₀ hne, one_smul]
            abel
          rw [hsub, smul_pow, hm, smul_zero]
        have hu : IsUnit (1 - c⁻¹ • (c • (1 : A) - b * z)) :=
          _l11 hnilp_u
        have heq : 1 - c⁻¹ • (c • (1 : A) - b * z) = c⁻¹ • (b * z) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_sub_cancel]
        rw [heq] at hu
        obtain ⟨w, hw⟩ := hu
        have hw_inv : (c⁻¹ • ((↑w⁻¹ : A) * b)) * z = 1 := by
          calc
            (c⁻¹ • ((↑w⁻¹ : A) * b)) * z = (↑w⁻¹ : A) * (c⁻¹ • (b * z)) := by
              rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
            _ = (↑w⁻¹ : A) * (w : A) := by rw [hw]
            _ = 1 := w.inv_mul
        classical
        let m := Nat.find hz
        have hm : z ^ m = 0 := Nat.find_spec hz
        have hm0 : m ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hm
          exact one_ne_zero hm
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hm'_ne : z ^ m' ≠ 0 := Nat.find_min hz (by omega)
        apply hm'_ne
        calc
          z ^ m' = 1 * z ^ m' := (one_mul _).symm
          _ = ((c⁻¹ • ((↑w⁻¹ : A) * b)) * z) * z ^ m' := by rw [hw_inv]
          _ = (c⁻¹ • ((↑w⁻¹ : A) * b)) * (z * z ^ m') := by rw [mul_assoc]
          _ = (c⁻¹ • ((↑w⁻¹ : A) * b)) * z ^ m := by rw [← pow_succ', hm']
          _ = 0 := by rw [hm, mul_zero]
      rw [hc0, zero_smul, sub_zero] at hc
      have hnilp_neg : IsNilpotent (-(b * z)) := by
        obtain ⟨m, hm⟩ := hc
        exact ⟨m, by rw [neg_pow, hm, mul_zero]⟩
      obtain ⟨v, hv⟩ := _l11 hnilp_neg
      have hv_eq : (v : A) = b * z + 1 := by
        rw [hv, sub_neg_eq_add, add_comm]
      refine ⟨(↑v⁻¹ : A), ?_⟩
      rw [Ideal.mem_bot]
      calc
        (↑v⁻¹ : A) * b * z + (↑v⁻¹ : A) - 1 = (↑v⁻¹ : A) * (b * z + 1) - 1 := by noncomm_ring
        _ = (↑v⁻¹ : A) * (v : A) - 1 := by rw [hv_eq]
        _ = 0 := by rw [v.inv_mul, sub_self]
    rw [hss, Ideal.mem_bot] at hz_jac
    exact hz_jac
  obtain ⟨c, hc⟩ := hsingle a
  exact ⟨c, sub_eq_zero.mp (hnilp_zero _ hc)⟩
private lemma _l34 {S : Type*} [TopologicalSpace S] [T1Space S]
    [BaireSpace S] [Countable S] {U : Set S} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ x ∈ U, IsOpen ({x} : Set S) := by
  by_contra hno
  push Not at hno
  have h_open : ∀ w : U, IsOpen ({(w : S)}ᶜ : Set S) := fun _ => isClosed_singleton.isOpen_compl
  have h_dense : ∀ w : U, Dense ({(w : S)}ᶜ : Set S) := by
    intro w
    rw [dense_iff_closure_eq, closure_compl]
    suffices interior ({(w : S)} : Set S) = ∅ by rw [this, Set.compl_empty]
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hyw : y = w.1 := Set.mem_singleton_iff.mp (interior_subset hy)
    have heq : interior ({(w : S)} : Set S) = {(w : S)} := by
      refine Set.Subset.antisymm interior_subset ?_
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact hyw ▸ hy
    exact hno w.1 w.2 (heq ▸ isOpen_interior)
  have h_inter_dense : Dense (⋂ w : U, ({(w : S)}ᶜ : Set S)) :=
    dense_iInter_of_isOpen h_open h_dense
  obtain ⟨z, hzU, hz_inter⟩ := h_inter_dense.inter_open_nonempty U hU_open hU_ne
  exact (Set.mem_iInter.mp hz_inter ⟨z, hzU⟩) rfl
private lemma exists_corner_alg {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (hss : Ring.jacobson B = ⊥) {e : B} (he : e * e = e) (hne : e ≠ 0) :
    ∃ (E : Type) (_ : NormedRing E) (_ : NormedAlgebra ℂ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (val : E →L[ℂ] B),
      Function.Injective val ∧
      Ring.jacobson E = ⊥ ∧
      (∀ x : E, e * val x = val x ∧ val x * e = val x) ∧
      (∀ b : B, e * b = b → b * e = b → ∃ x : E, val x = b) ∧
      val 1 = e ∧
      (∀ x y : E, val (x * y) = val x * val y) ∧
      (∀ c : ℂ, val (algebraMap ℂ E c) = c • e) := by
  let E := { x : B // e * x = x ∧ x * e = x }
  letI : Zero E := ⟨⟨0, mul_zero e, zero_mul e⟩⟩
  letI : One E := ⟨⟨e, he, he⟩⟩
  letI : Add E := ⟨fun x y => ⟨x.1 + y.1, by rw [mul_add, x.2.1, y.2.1], by rw [add_mul, x.2.2, y.2.2]⟩⟩
  letI : Neg E := ⟨fun x => ⟨-x.1, by rw [mul_neg, x.2.1], by rw [neg_mul, x.2.2]⟩⟩
  letI : Sub E := ⟨fun x y => ⟨x.1 - y.1, by rw [mul_sub, x.2.1, y.2.1], by rw [sub_mul, x.2.2, y.2.2]⟩⟩
  letI : Mul E := ⟨fun x y => ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩⟩
  letI : AddCommGroup E :=
    { add_assoc := fun a b c => Subtype.ext (add_assoc _ _ _)
      zero_add := fun a => Subtype.ext (zero_add _)
      add_zero := fun a => Subtype.ext (add_zero _)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => Subtype.ext (neg_add_cancel _)
      add_comm := fun a b => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg _ _) }
  letI : Ring E :=
    { mul_assoc := fun a b c => Subtype.ext (mul_assoc _ _ _)
      one_mul := fun a => Subtype.ext a.2.1
      mul_one := fun a => Subtype.ext a.2.2
      zero_mul := fun a => Subtype.ext (zero_mul _)
      mul_zero := fun a => Subtype.ext (mul_zero _)
      left_distrib := fun a b c => Subtype.ext (mul_add _ _ _)
      right_distrib := fun a b c => Subtype.ext (add_mul _ _ _) }
  letI : SMul ℂ E := ⟨fun c x => ⟨c • x.1, by rw [Algebra.mul_smul_comm, x.2.1],
    by rw [Algebra.smul_mul_assoc, x.2.2]⟩⟩
  letI : Module ℂ E :=
    { one_smul := fun a => Subtype.ext (one_smul _ _)
      mul_smul := fun c d a => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun c => Subtype.ext (smul_zero _)
      smul_add := fun c a b => Subtype.ext (smul_add _ _ _)
      add_smul := fun c d a => Subtype.ext (add_smul _ _ _)
      zero_smul := fun a => Subtype.ext (zero_smul _ _) }
  letI : Algebra ℂ E :=
    { algebraMap :=
        { toFun := fun c => ⟨c • e, by rw [Algebra.mul_smul_comm, he], by rw [Algebra.smul_mul_assoc, he]⟩
          map_one' := Subtype.ext (one_smul _ _)
          map_mul' := fun c d => by
            apply Subtype.ext
            change (c * d) • e = (c • e) * (d • e)
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he, mul_smul]
          map_zero' := Subtype.ext (zero_smul _ _)
          map_add' := fun c d => Subtype.ext (add_smul _ _ _) }
      commutes' := fun c x => by
        apply Subtype.ext
        change (c • e) * x.1 = x.1 * (c • e)
        rw [Algebra.smul_mul_assoc, x.2.1, Algebra.mul_smul_comm, x.2.2]
      smul_def' := fun c x => by
        apply Subtype.ext
        change c • x.1 = (c • e) * x.1
        rw [Algebra.smul_mul_assoc, x.2.1] }
  letI : Norm E := ⟨fun x => ‖x.1‖⟩
  letI : Dist E := ⟨fun x y => dist x.1 y.1⟩
  letI : MetricSpace E := MetricSpace.induced Subtype.val Subtype.val_injective inferInstance
  letI : NormedRing E :=
    { dist_eq := fun x y => by
        change dist x.1 y.1 = ‖(-x + y).1‖
        exact NormedRing.dist_eq x.1 y.1
      norm_mul_le := fun a b => NormedRing.norm_mul_le a.1 b.1 }
  letI : NormedAlgebra ℂ E :=
    { norm_smul_le := fun c x => NormedAlgebra.norm_smul_le c x.1 }
  have hS_cl : IsClosed { x : B | e * x = x ∧ x * e = x } :=
    (isClosed_eq (continuous_const_mul e) continuous_id).inter
      (isClosed_eq (continuous_mul_const e) continuous_id)
  have hS_comp : CompleteSpace { x : B | e * x = x ∧ x * e = x } := hS_cl.completeSpace_coe
  let isoS : E ≃ᵢ { x : B | e * x = x ∧ x * e = x } :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  haveI : CompleteSpace E := isoS.symm.completeSpace_iff.mp hS_comp
  haveI : Nontrivial E := ⟨⟨1, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  let valCLM : E →L[ℂ] B :=
    { toLinearMap :=
        { toFun := Subtype.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_induced_dom }
  have hjac : Ring.jacobson E = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    have hx_val : x.1 ∈ Ring.jacobson B := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro b
      let u : E := ⟨e * b * e, by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩
      have hxu : x ∈ (⊥ : Ideal E).jacobson := by rwa [Ideal.jacobson_bot]
      obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.mp hxu u
      rw [Ideal.mem_bot] at hw
      have hw_val : w.1 * (u.1 * x.1 + e) = e := by
        have h := congrArg Subtype.val hw
        change w.1 * u.1 * x.1 + w.1 - e = 0 at h
        calc
          w.1 * (u.1 * x.1 + e) = w.1 * u.1 * x.1 + w.1 * e := by noncomm_ring
          _ = w.1 * u.1 * x.1 + w.1 := by rw [w.2.2]
          _ = e := sub_eq_zero.mp h
      let c : B := (1 - e) * b * x.1
      have hc_sq : c * c = 0 := by
        calc
          c * c = ((1 - e) * b * x.1) * ((1 - e) * b * x.1) := rfl
          _ = (1 - e) * b * (x.1 - x.1 * e) * b * x.1 := by noncomm_ring
          _ = 0 := by rw [x.2.2, sub_self]; simp
      have h_wc : w.1 * c = 0 := by
        calc
          w.1 * c = w.1 * ((1 - e) * b * x.1) := rfl
          _ = (w.1 - w.1 * e) * b * x.1 := by noncomm_ring
          _ = 0 := by rw [w.2.2, sub_self]; simp
      have h_eb : b * x.1 + 1 = (u.1 * x.1 + e) + (1 - e) + c := by
        have hux : u.1 * x.1 = e * b * x.1 := by
          change (e * b * e) * x.1 = e * b * x.1
          calc
            e * b * e * x.1 = e * b * (e * x.1) := by rw [mul_assoc]
            _ = e * b * x.1 := by rw [x.2.1]
        rw [hux]
        dsimp [c]
        noncomm_ring
      let z : B := (1 - c) * ((1 - e) + w.1)
      refine ⟨z, ?_⟩
      have h1 : ((1 - e) + w.1) * (b * x.1 + 1) = 1 + c := by
        rw [h_eb]
        have h_eu : (1 - e) * (u.1 * x.1 + e) = 0 := by
          change (1 - e) * ((e * b * e) * x.1 + e) = 0
          calc
            (1 - e) * ((e * b * e) * x.1 + e)
                = (e - e * e) * b * e * x.1 + (e - e * e) := by noncomm_ring
            _ = 0 := by rw [he, sub_self]; simp
        have h_ee : (1 - e) * (1 - e) = 1 - e := by
          calc
            (1 - e) * (1 - e) = 1 - 2 • e + e * e := by noncomm_ring
            _ = 1 - e := by rw [he]; abel
        have h_ec : (1 - e) * c = c := by
          dsimp [c]
          calc
            (1 - e) * ((1 - e) * b * x.1) = ((1 - e) * (1 - e)) * b * x.1 := by noncomm_ring
            _ = (1 - e) * b * x.1 := by rw [h_ee]
        have h_we : w.1 * (1 - e) = 0 := by
          calc
            w.1 * (1 - e) = w.1 - w.1 * e := by noncomm_ring
            _ = 0 := by rw [w.2.2, sub_self]
        calc
          ((1 - e) + w.1) * ((u.1 * x.1 + e) + (1 - e) + c)
              = (1 - e) * (u.1 * x.1 + e) + (1 - e) * (1 - e) + (1 - e) * c +
                  w.1 * (u.1 * x.1 + e) + w.1 * (1 - e) + w.1 * c := by noncomm_ring
          _ = 0 + (1 - e) + c + e + 0 + 0 := by
                rw [h_eu, h_ee, h_ec, hw_val, h_we, h_wc]
          _ = 1 + c := by abel
      have h2 : z * (b * x.1 + 1) = 1 := by
        dsimp [z]
        rw [mul_assoc, h1]
        calc
          (1 - c) * (1 + c) = 1 - c * c := by noncomm_ring
          _ = 1 := by rw [hc_sq, sub_zero]
      calc
        z * b * x.1 + z - 1 = z * (b * x.1 + 1) - 1 := by noncomm_ring
        _ = 0 := sub_eq_zero.mpr h2
    rw [hss, Ideal.mem_bot] at hx_val
    exact Subtype.ext hx_val
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, valCLM,
    Subtype.val_injective, hjac, fun x => x.2, fun b hb1 hb2 => ⟨⟨b, hb1, hb2⟩, rfl⟩,
    rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem _l28
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (hss : Ring.jacobson B = ⊥)
    (e : B) (he : e * e = e) (hne : e ≠ 0)
    (S : Submodule ℂ B) (hS : ∀ x : B, x ∈ S ↔ e * x = x ∧ x * e = x)
    (hfin : Module.Finite ℂ S) :
    ∃ p : B, p * p = p ∧ p ≠ 0 ∧ ∀ x : B, ∃ c : ℂ, p * x * p = c • p := by
  let cornerSub : B → Submodule ℂ B := fun p =>
    { carrier := { x : B | p * x = x ∧ x * p = x }
      add_mem' := fun hx hy => ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
      zero_mem' := ⟨mul_zero p, zero_mul p⟩
      smul_mem' := fun c x hx => ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
  have hSe : cornerSub e = S := by ext x; simp [cornerSub, hS]
  have hfin_e : Module.Finite ℂ (cornerSub e) := hSe ▸ hfin
  let P : ℕ → Prop := fun n =>
    ∃ (p : B), p * p = p ∧ p ≠ 0 ∧ e * p = p ∧ p * e = p ∧
      Module.finrank ℂ (cornerSub p) = n
  have hex : ∃ n, P n := ⟨Module.finrank ℂ (cornerSub e), e, he, hne, he, he, rfl⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨p, hp_idem, hp_ne, hp_l, hp_r, hp_rank⟩ := Nat.find_spec hex
  have hincl_le : cornerSub p ≤ cornerSub e := fun x hx =>
    ⟨by rw [← hx.1, ← mul_assoc, hp_l], by rw [← hx.2, mul_assoc, hp_r]⟩
  have hfin_p : Module.Finite ℂ (cornerSub p) :=
    Module.Finite.of_injective (Submodule.inclusion hincl_le) (Submodule.inclusion_injective hincl_le)
  obtain ⟨Ep, _, _, _, _, valp, hvalp_inj, hss_p, hmul_p, hsurj_p, h1_p, hmul_hom_p, _⟩ :=
    exists_corner_alg hss hp_idem hp_ne
  let eqEp : Ep ≃ₗ[ℂ] cornerSub p :=
    LinearEquiv.ofBijective
      { toFun := fun x => ⟨valp x, hmul_p x⟩
        map_add' := fun x y => Subtype.ext (valp.map_add x y)
        map_smul' := fun c x => by apply Subtype.ext; exact valp.map_smul c x }
      ⟨fun _ _ h => hvalp_inj (congrArg Subtype.val h),
       fun y =>
         ⟨(hsurj_p y.1 y.2.1 y.2.2).choose,
          Subtype.ext (hsurj_p y.1 y.2.1 y.2.2).choose_spec⟩⟩
  have hfin_Ep : Module.Finite ℂ Ep := Module.Finite.equiv eqEp.symm
  have hrank_Ep : Module.finrank ℂ Ep = n₀ := (eqEp.finrank_eq).trans hp_rank
  have hno_idem : ∀ q : Ep, q * q = q → q = 0 ∨ q = 1 := by
    intro q hq_idem
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    by_cases hq1 : q = 1
    · exact Or.inr hq1
    exfalso
    have hq_idem_val : valp q * valp q = valp q := by
      rw [← hmul_hom_p q q, hq_idem]
    have hq_ne_val : valp q ≠ 0 := fun h => hq0 (hvalp_inj (h.trans (map_zero valp).symm))
    have hq_el : e * valp q = valp q := by rw [← (hmul_p q).1, ← mul_assoc, hp_l]
    have hq_er : valp q * e = valp q := by rw [← (hmul_p q).2, mul_assoc, hp_r]
    let subQ : Submodule ℂ Ep :=
      { carrier := { x : Ep | q * x = x ∧ x * q = x }
        add_mem' := fun hx hy => ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
        zero_mem' := ⟨mul_zero q, zero_mul q⟩
        smul_mem' := fun c x hx => ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
    have hlt : subQ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have h1_mem : (1 : Ep) ∈ subQ := htop ▸ Submodule.mem_top
      exact hq1 (by simpa [subQ] using h1_mem.1)
    have hrank_lt : Module.finrank ℂ subQ < Module.finrank ℂ Ep :=
      (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq (finrank_top ℂ Ep)
    let pre : cornerSub (valp q) → Ep := fun y =>
      (hsurj_p y.1
        (by rw [← y.2.1, ← mul_assoc, (hmul_p q).1])
        (by rw [← y.2.2, mul_assoc, (hmul_p q).2])).choose
    have hpre : ∀ y : cornerSub (valp q), valp (pre y) = y.1 := fun y =>
      (hsurj_p y.1
        (by rw [← y.2.1, ← mul_assoc, (hmul_p q).1])
        (by rw [← y.2.2, mul_assoc, (hmul_p q).2])).choose_spec
    have hpre_mem : ∀ y : cornerSub (valp q), pre y ∈ subQ := by
      intro y
      refine ⟨hvalp_inj ?_, hvalp_inj ?_⟩
      · rw [hmul_hom_p, hpre y, y.2.1]
      · rw [hmul_hom_p, hpre y, y.2.2]
    let eqQP_fun : cornerSub (valp q) → subQ := fun y => ⟨pre y, hpre_mem y⟩
    let eqQP_lin : cornerSub (valp q) →ₗ[ℂ] subQ :=
      { toFun := eqQP_fun
        map_add' := fun u v => by
          apply Subtype.ext
          apply hvalp_inj
          change valp (pre (u + v)) = valp (pre u + pre v)
          rw [valp.map_add, hpre, hpre, hpre]
          rfl
        map_smul' := fun c u => by
          apply Subtype.ext
          apply hvalp_inj
          change valp (pre (c • u)) = valp (c • pre u)
          rw [valp.map_smul, hpre, hpre]
          rfl }
    let eqQP : cornerSub (valp q) ≃ₗ[ℂ] subQ :=
      LinearEquiv.ofBijective eqQP_lin
        ⟨fun u v huv => Subtype.ext (by
           have h := congrArg valp (congrArg Subtype.val huv)
           change valp (pre u) = valp (pre v) at h
           rwa [hpre, hpre] at h),
         fun z => by
           refine ⟨⟨valp z.1, by rw [← hmul_hom_p, z.2.1], by rw [← hmul_hom_p, z.2.2]⟩, ?_⟩
           apply Subtype.ext
           apply hvalp_inj
           exact hpre _⟩
    have hrank_q : Module.finrank ℂ (cornerSub (valp q)) < n₀ :=
      (lt_of_eq_of_lt eqQP.finrank_eq hrank_lt).trans_eq hrank_Ep
    exact Nat.find_min hex hrank_q ⟨valp q, hq_idem_val, hq_ne_val, hq_el, hq_er, rfl⟩
  refine ⟨p, hp_idem, hp_ne, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hsurj_p (p * x * p)
    (by rw [← mul_assoc, ← mul_assoc, hp_idem])
    (by rw [mul_assoc, hp_idem])
  obtain ⟨c, hc⟩ := _l38 hss_p hno_idem a
  refine ⟨c, ?_⟩
  have hc' := congrArg valp hc
  rw [ha, valp.map_smul, h1_p] at hc'
  exact hc'
theorem exists_minimal_idempotent_of_countable_spectrum
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [Nontrivial B]
    (hss : Ring.jacobson B = ⊥)
    (hcount : ∀ b : B, (spectrum ℂ b).Countable)
    (hfin_prim : ∀ (M Q : Ideal B), M.IsMaximal → [Q.IsTwoSided] →
      (∀ a : B, a ∈ Q ↔ ∀ x : B, a * x ∈ M) → Module.Finite ℂ (B ⧸ Q)) :
    ∃ p : B, p * p = p ∧ p ≠ 0 ∧ ∀ x : B, ∃ c : ℂ, p * x * p = c • p := by
  by_contra hno
  suffices hsplit : ∀ e : B, e * e = e → e ≠ 0 →
      ∃ e₀ e₁ : B, e₀ * e₀ = e₀ ∧ e₁ * e₁ = e₁ ∧ e₀ ≠ 0 ∧ e₁ ≠ 0 ∧
        e₀ * e₁ = 0 ∧ e₁ * e₀ = 0 ∧ e₀ + e₁ = e by
    obtain ⟨x, hx⟩ := BTS.exists_uncountable_spectrum_of_split hsplit
    exact hx (hcount x)
  intro e he hne
  have he_not_jac : e ∉ Ring.jacobson B := by rw [hss, Ideal.mem_bot]; exact hne
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf] at he_not_jac
  push Not at he_not_jac
  obtain ⟨M, hM, he_not_M⟩ := he_not_jac
  let Q : Ideal B :=
    { carrier := { a : B | ∀ x : B, a * x ∈ M }
      add_mem' := fun ha hb x => by rw [add_mul]; exact M.add_mem (ha x) (hb x)
      zero_mem' := fun x => by rw [zero_mul]; exact M.zero_mem
      smul_mem' := fun c a ha x => by
        change (c * a) * x ∈ M; rw [mul_assoc]; exact M.mul_mem_left c (ha x) }
  have hQ_2s : Q.IsTwoSided :=
    { mul_mem_of_left := fun b ha x => by rw [mul_assoc]; exact ha (b * x) }
  have hQ_spec : ∀ a : B, a ∈ Q ↔ ∀ x : B, a * x ∈ M := fun _ => Iff.rfl
  have he_not_Q : e ∉ Q := fun h => he_not_M (by simpa [Q] using h 1)
  have hQ_closed : IsClosed (Q : Set B) := R2Bridge.isClosed_of_core_eq M Q hM hQ_spec
  let Qℂ : Submodule ℂ B := Q.restrictScalars ℂ
  have _ : IsClosed (Qℂ : Set B) := hQ_closed
  obtain ⟨E, _, _, _, _, val, hval_inj, hss_E, hmul_E, hsurj_E, h1_E, hmul_hom_E, halg_E⟩ :=
    exists_corner_alg hss he hne
  by_cases hkill : ∀ y : E, val y ∈ Q → y = 0
  · exfalso
    let φ : E →ₗ[ℂ] (B ⧸ Qℂ) := Qℂ.mkQ.comp val.toLinearMap
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      change Qℂ.mkQ (val y) = 0 at hy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      exact hkill y hy
    let eqQ : (B ⧸ Q) ≃ₗ[ℂ] (B ⧸ Qℂ) :=
      { toFun := Quotient.map' id fun a b h => h
        invFun := Quotient.map' id fun a b h => h
        left_inv := fun q => Quotient.inductionOn' q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn' q fun _ => rfl
        map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun _ _ => rfl
        map_smul' := fun c q => Quotient.inductionOn' q fun _ => rfl }
    have : Module.Finite ℂ (B ⧸ Q) := hfin_prim M Q hM hQ_spec
    have : Module.Finite ℂ (B ⧸ Qℂ) := Module.Finite.equiv eqQ
    have : Module.Finite ℂ E := Module.Finite.of_injective φ hφ_inj
    let S_sub : Submodule ℂ B :=
      { carrier := { x : B | e * x = x ∧ x * e = x }
        add_mem' := fun hx hy => ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
        zero_mem' := ⟨mul_zero e, zero_mul e⟩
        smul_mem' := fun c x hx => ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩ }
    let eqS : E ≃ₗ[ℂ] S_sub :=
      LinearEquiv.ofBijective
        { toFun := fun x => ⟨val x, hmul_E x⟩
          map_add' := fun x y => Subtype.ext (val.map_add x y)
          map_smul' := fun c x => by apply Subtype.ext; exact val.map_smul c x }
        ⟨fun _ _ h => hval_inj (congrArg Subtype.val h),
         fun y =>
           ⟨(hsurj_E y.1 y.2.1 y.2.2).choose,
            Subtype.ext (hsurj_E y.1 y.2.1 y.2.2).choose_spec⟩⟩
    have hfin_sub : Module.Finite ℂ S_sub := Module.Finite.equiv eqS
    exact hno (_l28 hss e he hne S_sub (fun _ => Iff.rfl) hfin_sub)
  push Not at hkill
  obtain ⟨y₀, hy₀Q, hy₀_ne⟩ := hkill
  have hy₀_not_jac : y₀ ∉ Ring.jacobson E := by rw [hss_E, Ideal.mem_bot]; exact hy₀_ne
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hy₀_not_jac
  push Not at hy₀_not_jac
  obtain ⟨b, hb⟩ := hy₀_not_jac
  let y : E := (-b) * y₀
  have hyQ : val y ∈ Q := by
    change val ((-b) * y₀) ∈ Q
    rw [hmul_hom_E]
    exact Q.mul_mem_left _ hy₀Q
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ y := by
    intro hunit
    obtain ⟨u, hu⟩ := hunit
    have h_eq : (algebraMap ℂ E 1 - y) = 1 + b * y₀ := by
      rw [map_one]
      change 1 - (-b) * y₀ = 1 + b * y₀
      rw [neg_mul, sub_neg_eq_add]
    have h_inv : (↑u⁻¹ : E) * (1 + b * y₀) = 1 := by rw [← h_eq, ← hu, u.inv_mul]
    apply hb (↑u⁻¹ : E)
    rw [Ideal.mem_bot]
    calc
      (↑u⁻¹ : E) * b * y₀ + (↑u⁻¹ : E) - 1 = (↑u⁻¹ : E) * (1 + b * y₀) - 1 := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h_inv
  have hspec_sub : spectrum ℂ y ⊆ spectrum ℂ (val y) := by
    intro z hz hunitB
    apply hz
    obtain ⟨w, hw⟩ := hunitB
    let v : B := ↑w⁻¹
    have hw_eq : (w : B) = algebraMap ℂ B z - val y := hw
    have hwv : (w : B) * v = 1 := w.mul_inv
    have hvw : v * (w : B) = 1 := w.inv_mul
    have hwe : (w : B) * e = e * (w : B) := by
      rw [hw_eq, sub_mul, mul_sub, Algebra.commutes, (hmul_E y).2, (hmul_E y).1]
    obtain ⟨vE, hvE⟩ := hsurj_E (e * v * e) (by rw [← mul_assoc, ← mul_assoc, he]) (by rw [mul_assoc, he])
    have hzw_E : val (algebraMap ℂ E z - y) = (w : B) * e := by
      rw [val.map_sub, halg_E z, hw_eq, sub_mul, ← Algebra.smul_def, (hmul_E y).2]
    have hmul_r : (algebraMap ℂ E z - y) * vE = 1 := by
      apply hval_inj
      rw [hmul_hom_E, hzw_E, hvE, h1_E]
      calc
        (w : B) * e * (e * v * e) = (w : B) * (e * e) * v * e := by noncomm_ring
        _ = (w : B) * e * v * e := by rw [he]
        _ = (e * (w : B)) * v * e := by rw [hwe]
        _ = e * ((w : B) * v) * e := by noncomm_ring
        _ = e := by rw [hwv, mul_one, he]
    have hmul_l : vE * (algebraMap ℂ E z - y) = 1 := by
      apply hval_inj
      rw [hmul_hom_E, hzw_E, hvE, h1_E]
      calc
        (e * v * e) * ((w : B) * e) = e * v * ((e * (w : B)) * e) := by noncomm_ring
        _ = e * v * ((w : B) * e * e) := by rw [hwe]
        _ = e * (v * (w : B)) * (e * e) := by noncomm_ring
        _ = e := by rw [hvw, he, mul_one, he]
    exact ⟨⟨algebraMap ℂ E z - y, vE, hmul_r, hmul_l⟩, rfl⟩
  have hy_count : (spectrum ℂ y).Countable := (hcount (val y)).mono hspec_sub
  let S := { z : ℂ // z ∈ spectrum ℂ y }
  have hS_closed : IsClosed (spectrum ℂ y) := spectrum.isClosed y
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : Countable S := hy_count.to_subtype
  let U : Set S := { z : S | (1 / 2 : ℝ) < ‖(z : ℂ)‖ }
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have hU_ne : U.Nonempty := ⟨⟨1, h1_spec⟩, by change (1 / 2 : ℝ) < ‖(1 : ℂ)‖; norm_num⟩
  obtain ⟨w₀, hw₀U, hw₀_open⟩ := _l34 hU_open hU_ne
  rw [isOpen_induced_iff] at hw₀_open
  obtain ⟨V, hV_open, hV_eq⟩ := hw₀_open
  have hw₀V : (w₀ : ℂ) ∈ V := by
    have : w₀ ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; exact Set.mem_singleton w₀
    exact this
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hV_open (w₀ : ℂ) hw₀V
  let lam : ℂ := (w₀ : ℂ)
  have hlam_spec : lam ∈ spectrum ℂ y := w₀.2
  have hlam_norm : (1 / 2 : ℝ) < ‖lam‖ := hw₀U
  let r : ℝ := min (r₀ / 2) (‖lam‖ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos (by linarith))
  have hr_lt : r < ‖lam‖ := (min_le_right _ _).trans_lt (half_lt_self (by linarith))
  have hiso : ∀ z : ℂ, z ≠ lam → ‖z - lam‖ ≤ r → IsUnit (algebraMap ℂ E z - y) := by
    intro z hzne hzr
    by_contra hz_spec
    have hzV : z ∈ V := by
      refine hr₀_ball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      exact hzr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
    have hz_in : (⟨z, hz_spec⟩ : S) ∈ Subtype.val ⁻¹' V := hzV
    rw [hV_eq, Set.mem_singleton_iff] at hz_in
    exact hzne (congrArg Subtype.val hz_in)
  obtain ⟨e₁E, he₁E_idem, he₁E_ne, he₁E_mem⟩ :=
    _l64 y lam r hr_pos hlam_spec hiso hr_lt
  let IQ : Ideal E :=
    { carrier := { x : E | val x ∈ Q }
      add_mem' := fun {a b} ha hb => by
        change val (a + b) ∈ Q
        rw [val.map_add]
        exact Q.add_mem ha hb
      zero_mem' := by change val 0 ∈ Q; rw [map_zero]; exact Q.zero_mem
      smul_mem' := fun r {a} ha => by
        change val (r * a) ∈ Q
        rw [hmul_hom_E]
        exact Q.mul_mem_left _ ha }
  have hIQ_2s : IQ.IsTwoSided :=
    { mul_mem_of_left := fun {a} b ha => by
        change val (a * b) ∈ Q
        rw [hmul_hom_E]
        exact Ideal.mul_mem_right _ Q ha }
  have hIQ_cl : IsClosed (IQ : Set E) := hQ_closed.preimage val.continuous
  have he₁_in_Q : val e₁E ∈ Q := he₁E_mem IQ hIQ_2s hIQ_cl hyQ
  let e₁ : B := val e₁E
  let e₀ : B := e - e₁
  have he₁_idem : e₁ * e₁ = e₁ := by
    change val e₁E * val e₁E = val e₁E
    rw [← hmul_hom_E, he₁E_idem]
  have he₁_ne : e₁ ≠ 0 := fun h => he₁E_ne (hval_inj (h.trans (map_zero val).symm))
  have he₁_l : e * e₁ = e₁ := (hmul_E e₁E).1
  have he₁_r : e₁ * e = e₁ := (hmul_E e₁E).2
  have he₀_idem : e₀ * e₀ = e₀ := by
    dsimp [e₀]
    calc
      (e - e₁) * (e - e₁) = e * e - e * e₁ - e₁ * e + e₁ * e₁ := by noncomm_ring
      _ = e - e₁ := by rw [he, he₁_l, he₁_r, he₁_idem]; abel
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have heq : e = e₁ := sub_eq_zero.mp h0
    exact he_not_Q (heq ▸ he₁_in_Q)
  have he₀₁ : e₀ * e₁ = 0 := by
    dsimp [e₀]
    rw [sub_mul, he₁_l, he₁_idem, sub_self]
  have he₁₀ : e₁ * e₀ = 0 := by
    dsimp [e₀]
    rw [mul_sub, he₁_r, he₁_idem, sub_self]
  exact ⟨e₀, e₁, he₀_idem, he₁_idem, he₀_ne, he₁_ne, he₀₁, he₁₀, sub_add_cancel e e₁⟩
end BMI
end P3BT
theorem surj_perturb {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : Function.Surjective T) :
    ∃ ε > 0, ∀ T' : X →L[ℂ] Y, ‖T' - T‖ < ε → Function.Surjective T' := by
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hT
  refine ⟨(2 * C)⁻¹, by positivity, fun T' hδ y => ?_⟩
  let pre : Y → X := fun r => Classical.choose (hpre r)
  have hpre_eq : ∀ r, T (pre r) = r := fun r => (Classical.choose_spec (hpre r)).1
  have hpre_norm : ∀ r, ‖pre r‖ ≤ C * ‖r‖ := fun r => (Classical.choose_spec (hpre r)).2
  let r : ℕ → Y := Nat.rec y (fun _ rn => rn - T' (pre rn))
  let x : ℕ → X := fun n => pre (r n)
  have hr0 : r 0 = y := rfl
  have hr_succ : ∀ n, r (n + 1) = (T - T') (x n) := fun n => by
    change r n - T' (pre (r n)) = (T - T') (pre (r n))
    rw [sub_apply, hpre_eq]
  have hδC : C * ‖T' - T‖ ≤ (1 / 2 : ℝ) := by
    have h1 : C * ‖T' - T‖ < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left hδ hC
    have h2 : C * (2 * C)⁻¹ = (1 / 2 : ℝ) := by field_simp
    exact le_of_lt (h1.trans_eq h2)
  have hr_bound : ∀ n, ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [hr_succ]
      calc ‖(T - T') (x n)‖
          ≤ ‖T - T'‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T' - T‖ * ‖pre (r n)‖ := by rw [norm_sub_rev]
        _ ≤ ‖T' - T‖ * (C * ‖r n‖) := mul_le_mul_of_nonneg_left (hpre_norm (r n)) (norm_nonneg _)
        _ = (C * ‖T' - T‖) * ‖r n‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
            mul_le_mul hδC ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by ring
  have hsum_norm : Summable (fun n => ‖x n‖) := by
    have hgeom : Summable (fun n => (C * ‖y‖) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * ‖y‖)
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeom
    calc ‖x n‖
        = ‖pre (r n)‖ := rfl
      _ ≤ C * ‖r n‖ := hpre_norm (r n)
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hr_bound n) hC.le
      _ = (C * ‖y‖) * (1 / 2 : ℝ) ^ n := by ring
  have hx_sum : Summable x := hsum_norm.of_norm
  refine ⟨∑' n, x n, ?_⟩
  have hT'_sum : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, T' (x n))
      Filter.atTop (nhds (T' (∑' n, x n))) :=
    (T'.hasSum hx_sum.hasSum).tendsto_sum_nat
  have h_tele : ∀ N, ∑ n ∈ Finset.range N, T' (x n) = y - r N := by
    intro N
    have hstep : ∀ n, T' (x n) = r n - r (n + 1) := fun n => by
      change T' (pre (r n)) = r n - (r n - T' (pre (r n)))
      abel
    simp_rw [hstep]
    rw [Finset.sum_range_sub' r N, hr0]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖y‖) Filter.atTop (nhds (0 * ‖y‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖y‖
    rw [zero_mul] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => norm_nonneg _) hr_bound
  have hy_tendsto : Filter.Tendsto (fun N => y - r N) Filter.atTop (nhds y) := by
    simpa using tendsto_const_nhds.sub hr_tendsto
  simp_rw [h_tele] at hT'_sum
  exact tendsto_nhds_unique hT'_sum hy_tendsto
private lemma _l15 {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (S : Ideal A) (hS : IsClosed (S : Set A)) (hfg : S.FG)
    (U : Set A) (hU : U ⊆ (S : Set A)) (hdense : (S : Set A) ⊆ closure U) :
    ∃ G : Finset A, (G : Set A) ⊆ U ∧ S ≤ Ideal.span (G : Set A) := by
  obtain ⟨F, hF⟩ := hfg
  let k := F.card
  let g : Fin k → A := fun j => (F.equivFin.symm j : A)
  have hg_mem : ∀ j, g j ∈ S := fun j => by
    rw [← hF]
    exact Ideal.subset_span (F.equivFin.symm j).2
  let Sℂ : Submodule ℂ A := S.restrictScalars ℂ
  have hSℂ_closed : IsClosed (Sℂ : Set A) := hS
  have : CompleteSpace Sℂ := hSℂ_closed.completeSpace_coe
  let mkMap : ∀ (v : Fin k → A), (∀ j, v j ∈ S) → (Fin k → A) →L[ℂ] Sℂ := fun v hv =>
    { toLinearMap :=
        { toFun := fun x => ⟨∑ j, x j * v j, S.sum_mem (fun j _ => S.mul_mem_left (x j) (hv j))⟩
          map_add' := fun x y => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
          map_smul' := fun c x => Subtype.ext (by
            simp [Algebra.smul_mul_assoc, Finset.smul_sum]) }
      cont := Continuous.subtype_mk
        (continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const)) _ }
  let T : (Fin k → A) →L[ℂ] Sℂ := mkMap g hg_mem
  have hT_surj : Function.Surjective T := by
    intro ⟨y, hy⟩
    have hrange : Set.range g = (F : Set A) := by
      ext a
      constructor
      · rintro ⟨j, rfl⟩
        exact (F.equivFin.symm j).2
      · intro ha
        refine ⟨F.equivFin ⟨a, ha⟩, ?_⟩
        simp [g]
    have hy' : y ∈ Submodule.span A (Set.range g) := by
      rw [hrange]
      change y ∈ Ideal.span (F : Set A)
      rw [hF]
      exact hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, hc⟩ := hy'
    refine ⟨c, Subtype.ext ?_⟩
    simpa [T, mkMap, smul_eq_mul] using hc
  obtain ⟨ε, hε, hpert⟩ := surj_perturb T hT_surj
  let δ : ℝ := ε / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have happrox : ∀ j : Fin k, ∃ u ∈ U, ‖u - g j‖ < δ := fun j => by
    have hmem : g j ∈ closure U := hdense (hg_mem j)
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨u, huU, hdist⟩ := hmem δ hδ
    exact ⟨u, huU, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose g' hg'U hg'norm using happrox
  have hg'_mem : ∀ j, g' j ∈ S := fun j => hU (hg'U j)
  let T' : (Fin k → A) →L[ℂ] Sℂ := mkMap g' hg'_mem
  have hnorm_diff : ‖T' - T‖ < ε := by
    have hbound : ‖T' - T‖ ≤ ∑ j : Fin k, ‖g' j - g j‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg (fun j _ => norm_nonneg _)) (fun x => ?_)
      have hval : ((T' - T) x : A) = ∑ j, x j * (g' j - g j) := by
        simp [T', T, mkMap, mul_sub, Finset.sum_sub_distrib]
      change ‖((T' - T) x : A)‖ ≤ _
      rw [hval]
      calc ‖∑ j : Fin k, x j * (g' j - g j)‖
          ≤ ∑ j : Fin k, ‖x j * (g' j - g j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin k, ‖x j‖ * ‖g' j - g j‖ :=
            Finset.sum_le_sum (fun j _ => norm_mul_le _ _)
        _ ≤ ∑ j : Fin k, ‖x‖ * ‖g' j - g j‖ :=
            Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _))
        _ = (∑ j : Fin k, ‖g' j - g j‖) * ‖x‖ := by
            rw [← Finset.mul_sum, mul_comm]
    refine lt_of_le_of_lt hbound ?_
    calc ∑ j : Fin k, ‖g' j - g j‖
        ≤ ∑ _j : Fin k, δ := Finset.sum_le_sum (fun j _ => (hg'norm j).le)
      _ = (k : ℝ) * (ε / ((k : ℝ) + 1)) := by simp [δ]
      _ < ((k : ℝ) + 1) * (ε / ((k : ℝ) + 1)) := by
          gcongr
          linarith
      _ = ε := by field_simp
  have hT'_surj : Function.Surjective T' := hpert T' hnorm_diff
  classical
  refine ⟨Finset.univ.image g', ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    obtain ⟨j, _, rfl⟩ := hu
    exact hg'U j
  · intro y hy
    obtain ⟨x, hx⟩ := hT'_surj ⟨y, hy⟩
    have hy_eq : ∑ j : Fin k, x j * g' j = y := congrArg Subtype.val hx
    rw [← hy_eq]
    refine Ideal.sum_mem _ (fun j _ => ?_)
    exact Ideal.mul_mem_left _ (x j)
      (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem g' (Finset.mem_univ j))))
theorem _l20 {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (S : Ideal A) (hS : IsClosed (S : Set A)) (hfg : S.FG)
    {ι : Type*} [Nonempty ι] (I : ι → Ideal A)
    (hdir : Directed (· ≤ ·) I) (hle : ∀ i, I i ≤ S)
    (hdense : (S : Set A) ⊆ closure (⋃ i, (I i : Set A))) :
    ∃ i, I i = S := by
  have hU : (⋃ i, (I i : Set A)) ⊆ (S : Set A) := by
    intro a ha
    rw [Set.mem_iUnion] at ha
    obtain ⟨i, hi⟩ := ha
    exact hle i hi
  obtain ⟨G, hGU, hSG⟩ := _l15 S hS hfg (⋃ i, (I i : Set A)) hU hdense
  have hidx : ∀ a ∈ G, ∃ i, a ∈ I i := fun a ha => by
    have haU := hGU ha
    rwa [Set.mem_iUnion] at haU
  classical
  let idx : G → ι := fun a => Classical.choose (hidx a.1 a.2)
  have hidx_mem : ∀ a : G, (a : A) ∈ I (idx a) := fun a => Classical.choose_spec (hidx a.1 a.2)
  let s : Finset ι := G.attach.image idx
  obtain ⟨i₀, hi₀⟩ := hdir.finset_le s
  refine ⟨i₀, le_antisymm (hle i₀) (hSG.trans ?_)⟩
  rw [Ideal.span_le]
  intro a ha
  have his : idx ⟨a, ha⟩ ∈ s := Finset.mem_image_of_mem idx (Finset.mem_attach G ⟨a, ha⟩)
  exact hi₀ (idx ⟨a, ha⟩) his (hidx_mem ⟨a, ha⟩)
theorem _l35 {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (S : Ideal A) (hS : IsClosed (S : Set A)) (hfg : S.FG)
    (L : Set A) (hL : L ⊆ (S : Set A))
    (hdense : (S : Set A) ⊆ closure (Ideal.span L : Set A)) :
    ∃ F : Finset A, (F : Set A) ⊆ L ∧ S = Ideal.span (F : Set A) := by
  have hspan_le : (Ideal.span L : Set A) ⊆ (S : Set A) := by
    change Ideal.span L ≤ S
    exact Ideal.span_le.mpr hL
  obtain ⟨G, hG_span, hSG⟩ := _l15 S hS hfg (Ideal.span L : Set A) hspan_le hdense
  have hex : ∀ g : G, ∃ t : Finset A, (t : Set A) ⊆ L ∧ (g : A) ∈ Ideal.span (t : Set A) := by
    intro ⟨g, hg⟩
    have hg' : g ∈ Submodule.span A L := hG_span hg
    rw [Submodule.mem_span_iff_exists_finset_subset] at hg'
    obtain ⟨f, t, htL, _, hsum⟩ := hg'
    refine ⟨t, htL, ?_⟩
    change g ∈ Ideal.span (t : Set A)
    rw [← hsum]
    exact Submodule.sum_mem _ (fun a ha => Submodule.smul_mem _ (f a) (Submodule.subset_span ha))
  classical
  let t : G → Finset A := fun g => Classical.choose (hex g)
  have htL : ∀ g : G, (t g : Set A) ⊆ L := fun g => (Classical.choose_spec (hex g)).1
  have htg : ∀ g : G, (g : A) ∈ Ideal.span (t g : Set A) := fun g => (Classical.choose_spec (hex g)).2
  let F : Finset A := G.attach.biUnion t
  refine ⟨F, ?_, le_antisymm (hSG.trans ?_) (Ideal.span_le.mpr ?_)⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_biUnion] at ha
    obtain ⟨g, _, hga⟩ := ha
    exact htL g hga
  · rw [Ideal.span_le]
    intro g hg
    have hsub : (t ⟨g, hg⟩ : Set A) ⊆ (F : Set A) := by
      intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach G ⟨g, hg⟩, ha⟩)
    exact Ideal.span_mono hsub (htg ⟨g, hg⟩)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_biUnion] at ha
    obtain ⟨g, _, hga⟩ := ha
    exact hL (htL g hga)
private lemma _l1 {A : Type*} [NormedRing A]
    (U : Ideal A) (hU2 : U.IsTwoSided) : Ideal.IsTwoSided (U.topologicalClosure : Ideal A) :=
  ⟨fun {a} b ha => by
    change a ∈ closure (U : Set A) at ha
    change a * b ∈ closure (U : Set A)
    have hcont : Continuous (fun x : A => x * b) := continuous_mul_const b
    have himg : (fun x : A => x * b) '' (U : Set A) ⊆ (U : Set A) := by
      rintro _ ⟨x, hx, rfl⟩
      have : U.IsTwoSided := hU2
      exact U.mul_mem_right b hx
    exact (image_closure_subset_closure_image hcont).trans
      (closure_minimal (himg.trans subset_closure) isClosed_closure) ⟨a, ha, rfl⟩⟩
theorem _l8 {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hinf : ¬ Module.Finite ℂ A)
    (h91 : ∀ I : Ideal A, IsClosed (I : Set A) → Module.Finite ℂ (A ⧸ I) → I.FG) :
    ∃ I : Ideal A, I.IsTwoSided ∧ IsClosed (I : Set A) ∧ ¬ Module.Finite ℂ (A ⧸ I) ∧
      ∀ J : Ideal A, J.IsTwoSided → IsClosed (J : Set A) → I < J → Module.Finite ℂ (A ⧸ J) := by
  let S : Set (Ideal A) :=
    { I : Ideal A | I.IsTwoSided ∧ IsClosed (I : Set A) ∧ ¬ Module.Finite ℂ (A ⧸ I) }
  have hbot : (⊥ : Ideal A) ∈ S := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Submodule.bot_coe]
      exact isClosed_singleton
    · intro hfin
      have heq : (A ⧸ (⊥ : Ideal A)) ≃ₗ[ℂ] A :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).restrictScalars ℂ
      exact hinf (Module.Finite.equiv heq)
  have hzorn : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc_chain y hyc
    have hdir_c : DirectedOn (· ≤ ·) c := hc_chain.directedOn
    let U : Ideal A :=
      { carrier := ⋃ I ∈ c, (I : Set A)
        zero_mem' := Set.mem_biUnion hyc (zero_mem y)
        add_mem' := fun {a b} ha hb => by
          rw [Set.mem_iUnion₂] at ha hb ⊢
          obtain ⟨I₁, hI₁, haI₁⟩ := ha
          obtain ⟨I₂, hI₂, hbI₂⟩ := hb
          obtain ⟨I₃, hI₃, h13, h23⟩ := hdir_c I₁ hI₁ I₂ hI₂
          exact ⟨I₃, hI₃, I₃.add_mem (h13 haI₁) (h23 hbI₂)⟩
        smul_mem' := fun r {a} ha => by
          rw [Set.mem_iUnion₂] at ha ⊢
          obtain ⟨I₁, hI₁, haI₁⟩ := ha
          exact ⟨I₁, hI₁, I₁.smul_mem r haI₁⟩ }
    have hU2 : U.IsTwoSided := ⟨fun {a} b ha => by
      change a ∈ ⋃ I ∈ c, (I : Set A) at ha
      change a * b ∈ ⋃ I ∈ c, (I : Set A)
      rw [Set.mem_iUnion₂] at ha ⊢
      obtain ⟨I₁, hI₁, haI₁⟩ := ha
      have : I₁.IsTwoSided := (hcS hI₁).1
      exact ⟨I₁, hI₁, I₁.mul_mem_right b haI₁⟩⟩
    let I_inf : Ideal A := U.topologicalClosure
    have hI_inf_closed : IsClosed (I_inf : Set A) := U.isClosed_topologicalClosure
    have hI_inf2 : I_inf.IsTwoSided := _l1 U hU2
    have hI_inf_notfin : ¬ Module.Finite ℂ (A ⧸ I_inf) := by
      intro hfin
      have hfg : I_inf.FG := h91 I_inf hI_inf_closed hfin
      have : Nonempty c := ⟨⟨y, hyc⟩⟩
      let I_fn : c → Ideal A := fun i => i.1
      have hdir_fn : Directed (· ≤ ·) I_fn := fun i j => by
        obtain ⟨k, hk, hik, hjk⟩ := hdir_c i.1 i.2 j.1 j.2
        exact ⟨⟨k, hk⟩, hik, hjk⟩
      have hle_fn : ∀ i : c, I_fn i ≤ I_inf := fun i a ha => by
        apply U.le_topologicalClosure
        exact Set.mem_biUnion i.2 ha
      have hdense_fn : (I_inf : Set A) ⊆ closure (⋃ i : c, (I_fn i : Set A)) := by
        have hEq : (⋃ i : c, (I_fn i : Set A)) = (U : Set A) := by
          ext a
          simp [U, I_fn]
        rw [hEq, Submodule.topologicalClosure_coe]
      obtain ⟨i₀, hi₀⟩ := _l20 I_inf hI_inf_closed hfg I_fn
        hdir_fn hle_fn hdense_fn
      have hfin_i₀ : Module.Finite ℂ (A ⧸ i₀.1) := by
        rwa [← hi₀] at hfin
      exact (hcS i₀.2).2.2 hfin_i₀
    refine ⟨I_inf, ⟨hI_inf2, hI_inf_closed, hI_inf_notfin⟩, fun z hzc a ha => ?_⟩
    exact U.le_topologicalClosure (Set.mem_biUnion hzc ha)
  obtain ⟨I, _, hI_mem, hI_max⟩ := zorn_le_nonempty₀ S hzorn ⊥ hbot
  refine ⟨I, hI_mem.1, hI_mem.2.1, hI_mem.2.2, fun J hJ2 hJc hIJ => ?_⟩
  by_contra hnotfin
  have hle : J ≤ I := hI_max ⟨hJ2, hJc, hnotfin⟩ hIJ.le
  exact not_le_of_gt hIJ hle
private lemma _l27 {B : Type*} [Ring B] (hss : Ring.jacobson B = ⊥)
    {x : B} (hx : ∀ y : B, (y * x) * (y * x) = 0) : x = 0 := by
  have hxJ : x ∈ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * x, ?_⟩
    rw [Submodule.mem_bot]
    calc (1 - y * x) * y * x + (1 - y * x) - 1
        = (1 - y * x) * (y * x) + (1 - y * x) - 1 := by rw [mul_assoc]
      _ = (y * x - (y * x) * (y * x)) + (1 - y * x) - 1 := by rw [sub_mul, one_mul]
      _ = -((y * x) * (y * x)) := by abel
      _ = 0 := by simp [hx y]
  rwa [hss, Submodule.mem_bot] at hxJ
section TheoremSd
open Matrix
private lemma isClosed_center (A : Type*) [NormedRing A] [Algebra ℂ A] :
    IsClosed (Subalgebra.center ℂ A : Set A) := by
  have heq : (Subalgebra.center ℂ A : Set A) = ⋂ a : A, (fun z : A => z * a - a * z) ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, Subalgebra.mem_center_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, sub_eq_zero]
    exact ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩
  rw [heq]
  exact isClosed_iInter fun a =>
    isClosed_singleton.preimage ((continuous_mul_const a).sub (continuous_const_mul a))
private lemma dz_of_surjective {A B : Type*} [Ring A] [Ring B] (q : A →+* B)
    (hq : Function.Surjective q) (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG) :
    ∀ N : Ideal B, N.IsMaximal → N.FG := by
  intro N hN
  let M : Ideal A := N.comap q
  have hM_max : M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun L a hML haM haL => ?_⟩
    · intro h1M
      exact hN.ne_top ((Ideal.eq_top_iff_one N).mpr (by simpa [M] using h1M))
    · have hN_le : N ≤ L.map q := by
        intro y hy
        obtain ⟨x, rfl⟩ := hq y
        exact Ideal.mem_map_of_mem q (hML hy)
      have hqa_not : q a ∉ N := haM
      have hqa_in : q a ∈ L.map q := Ideal.mem_map_of_mem q haL
      have h1L : (1 : B) ∈ L.map q := (Ideal.isMaximal_iff.mp hN).2 (L.map q) (q a) hN_le hqa_not hqa_in
      rw [Ideal.mem_map_iff_of_surjective q hq] at h1L
      obtain ⟨u, huL, hu1⟩ := h1L
      have hdiff : 1 - u ∈ RingHom.ker q := by
        rw [RingHom.mem_ker, map_sub, map_one, hu1, sub_self]
      have hker_le : RingHom.ker q ≤ M := fun x hx => by
        change q x ∈ N
        rw [RingHom.mem_ker.mp hx]
        exact N.zero_mem
      simpa using L.add_mem (hML (hker_le hdiff)) huL
  obtain ⟨F, hF⟩ := hDZ M hM_max
  classical
  refine ⟨F.image q, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨a, haF, rfl⟩ := hy
    have haM : a ∈ M := by rw [← hF]; exact Ideal.subset_span haF
    exact haM
  · intro y hy
    obtain ⟨a, rfl⟩ := hq y
    have haM : a ∈ Ideal.span (F : Set A) := by rw [hF]; exact hy
    clear hy
    change a ∈ Submodule.span A (F : Set A) at haM
    induction haM using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hx))
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add]; exact Ideal.add_mem _ hx₁ hx₂
    | smul r x _ hx =>
      change q (r * x) ∈ Ideal.span ((F.image q : Finset B) : Set B)
      rw [map_mul]
      exact Ideal.mul_mem_left _ (q r) hx
private lemma _l56 {A : Type*} [Ring A] :
    Ring.jacobson (A ⧸ Ring.jacobson A) = ⊥ := by
  let q := Ideal.Quotient.mk (Ring.jacobson A)
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Submodule.mem_bot]
  change q a = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
  intro M hM
  have : Ideal.IsMaximal M := hM
  have hJM : Ring.jacobson A ≤ M := Ring.jacobson_le_of_isMaximal M
  let M' : Ideal (A ⧸ Ring.jacobson A) := Ideal.map q M
  have hM'_comap : M'.comap q = M := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective] at hx
      obtain ⟨b, hbM, hbx⟩ := hx
      have hdiff : x - b ∈ Ring.jacobson A := by
        rw [← Ideal.Quotient.eq]
        exact hbx.symm
      simpa using M.add_mem (hJM hdiff) hbM
    · intro x hx
      exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem q hx)
  have hM'_max : M'.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun L z hML hzM hzL => ?_⟩
    · intro h1
      have : (1 : A) ∈ M := by rw [← hM'_comap, Ideal.mem_comap, map_one]; exact h1
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hxM : x ∉ M := fun hx => hzM (Ideal.mem_map_of_mem q hx)
      have hML' : M ≤ L.comap q := fun b hb => hML (Ideal.mem_map_of_mem q hb)
      have h1L : (1 : A) ∈ L.comap q := (Ideal.isMaximal_iff.mp hM).2 (L.comap q) x hML' hxM hzL
      simpa using h1L
  have hmem : q a ∈ M' := Ring.jacobson_le_of_isMaximal M' hy
  rwa [← hM'_comap, Ideal.mem_comap]
private lemma _l44 {A : Type} [Ring A] [Algebra ℂ A]
    (core : ∀ {B : Type} [Ring B], Ideal B → Ideal B)
    (hcore_spec : ∀ {B : Type} [Ring B] (M : Ideal B) (a : B), a ∈ core M ↔ ∀ x : B, a * x ∈ M)
    (hcore_2s : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided)
    (I : Ideal A) [I.IsTwoSided] (N : Ideal (A ⧸ I)) :
    Nonempty (((A ⧸ I) ⧸ core N) ≃ₐ[ℂ] (A ⧸ core (N.comap (Ideal.Quotient.mk I)))) := by
  haveI : (core N).IsTwoSided := hcore_2s N
  haveI : (core (N.comap (Ideal.Quotient.mk I))).IsTwoSided := hcore_2s _
  let q : A →ₐ[ℂ] (A ⧸ I) :=
    { Ideal.Quotient.mk I with
      commutes' := fun _ => rfl }
  let M : Ideal A := N.comap q.toRingHom
  let q₁ : (A ⧸ I) →ₐ[ℂ] ((A ⧸ I) ⧸ core N) :=
    { Ideal.Quotient.mk (core N) with
      commutes' := fun _ => rfl }
  let comp : A →ₐ[ℂ] ((A ⧸ I) ⧸ core N) := q₁.comp q
  have hker : core M ≤ RingHom.ker comp.toRingHom := by
    intro a ha
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (core N) (q a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hcore_spec]
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change q (a * x) ∈ N
    exact (hcore_spec M a).mp ha x
  let f : (A ⧸ core M) →ₐ[ℂ] ((A ⧸ I) ⧸ core N) :=
    { Ideal.Quotient.lift (core M) comp.toRingHom hker with
      commutes' := fun c => by
        change comp (algebraMap ℂ A c) = algebraMap ℂ ((A ⧸ I) ⧸ core N) c
        exact comp.commutes c }
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk (core M) a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hcore_spec]
      intro x
      change Ideal.Quotient.mk (core N) (q a) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem, hcore_spec] at hz
      exact hz (q x)
    · intro w
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (core M) a, rfl⟩
  exact ⟨(AlgEquiv.ofBijective f hf_bij).symm⟩
private lemma _l65 {d : ℕ} (_hd : 0 < d)
    (b : Module.Basis (Fin (d * d)) ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (Matrix.of (fun r s : Fin (d * d) => Matrix.trace (b r * b s))).det ≠ 0 := by
  let stdMat : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun p q =>
    Matrix.of fun i j => if i = p ∧ j = q then 1 else 0
  let G : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
    Matrix.of (fun r s => Matrix.trace (b r * b s))
  intro hdet
  obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let U : Matrix (Fin d) (Fin d) ℂ := ∑ s : Fin (d * d), v s • b s
  have hU0 : U ≠ 0 := by
    intro hU
    apply hv0
    ext s
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    exact hli v hU s
  have htrace_b : ∀ r : Fin (d * d), Matrix.trace (b r * U) = 0 := fun r => by
    have h1 : (G *ᵥ v) r = 0 := congrFun hGv r
    simpa [G, U, Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.mul_sum,
      Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, mul_comm] using h1
  have htrace_all : ∀ X : Matrix (Fin d) (Fin d) ℂ, Matrix.trace (X * U) = 0 := fun X => by
    rw [← b.sum_repr X]
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul]
    exact Finset.sum_eq_zero (fun r _ => by rw [htrace_b r, smul_zero])
  have hex : ∃ q p : Fin d, U q p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hU0
    ext q p
    exact hall q p
  obtain ⟨q, p, hqp⟩ := hex
  have hcontr : Matrix.trace (stdMat p q * U) = U q p := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, stdMat, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro k _ hkq; simp [hkq]
      · intro h; exact absurd (Finset.mem_univ q) h
    · intro i _ hip
      exact Finset.sum_eq_zero (fun k _ => by simp [hip])
    · intro h; exact absurd (Finset.mem_univ p) h
  exact hqp (hcontr.symm.trans (htrace_all (stdMat p q)))
private lemma _l0 {d : ℕ} (hd : 0 < d)
    (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : ∀ X, Z * X = X * Z) :
    ∃ c : ℂ, Z = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let stdMat : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun p q =>
    Matrix.of fun i j => if i = p ∧ j = q then 1 else 0
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨Z i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 := congrFun (congrFun (hZ (stdMat i₀ i)) i₀) i
    dsimp only [Matrix.mul_apply, stdMat, Matrix.of_apply] at h1
    have hL : (∑ k : Fin d, Z i₀ k * (if k = i₀ ∧ i = i then (1 : ℂ) else 0)) = Z i₀ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hki₀; simp [hki₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ k : Fin d, (if i₀ = i₀ ∧ k = i then (1 : ℂ) else 0) * Z k i) = Z i i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at h1
    simp [← h1]
  · have h1 := congrFun (congrFun (hZ (stdMat j i₀)) i) i₀
    dsimp only [Matrix.mul_apply, stdMat, Matrix.of_apply] at h1
    have hL : (∑ k : Fin d, Z i k * (if k = j ∧ i₀ = i₀ then (1 : ℂ) else 0)) = Z i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ k : Fin d, (if i = j ∧ k = i₀ then (1 : ℂ) else 0) * Z k i₀) = 0 := by
      exact Finset.sum_eq_zero (fun k _ => by simp [hij])
    rw [hL, hR] at h1
    simp [hij, h1]
private lemma _l13 {A B : Type*} [Ring A] [Ring B]
    (q : A →+* B) (hq : Function.Surjective q) (N : Ideal B) (hN : N.IsMaximal) :
    (N.comap q).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun L a hML haM haL => ?_⟩
  · intro h1M
    exact hN.ne_top ((Ideal.eq_top_iff_one N).mpr (by simpa using h1M))
  · have hN_le : N ≤ L.map q := fun y hy => by
      obtain ⟨x, rfl⟩ := hq y
      exact Ideal.mem_map_of_mem q (hML hy)
    have h1L : (1 : B) ∈ L.map q :=
      (Ideal.isMaximal_iff.mp hN).2 (L.map q) (q a) hN_le haM (Ideal.mem_map_of_mem q haL)
    rw [Ideal.mem_map_iff_of_surjective q hq] at h1L
    obtain ⟨u, huL, hu1⟩ := h1L
    have hdiff : 1 - u ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_one, hu1, sub_self]
    have hker_le : RingHom.ker q ≤ N.comap q := fun x hx => by
      change q x ∈ N
      rw [RingHom.mem_ker.mp hx]
      exact N.zero_mem
    simpa using L.add_mem (hML (hker_le hdiff)) huL
private lemma _l57 {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (hW : Module.Finite ℂ W) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (N : Submodule ℂ V) : N.FG := by
  let _ : IsNoetherian ℂ W := @isNoetherian_of_isNoetherianRing_of_finite ℂ W _ _ _ _ hW
  let _ : IsNoetherian ℂ V := isNoetherian_of_injective f hf
  exact IsNoetherian.noetherian N
private lemma _l21
    (Z : Type) [CommRing Z] [Algebra ℂ Z] [Module.Finite ℂ Z]
    (hZ_red : ∀ z : Z, (∃ m : ℕ, z ^ m = 0) → z = 0) :
    ∃ (N : ℕ), Nonempty (Z ≃ₐ[ℂ] (Fin N → ℂ)) := by
  have : IsArtinianRing Z := IsArtinianRing.of_finite ℂ Z
  have hjacZ : Ring.jacobson Z = ⊥ := by
    obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := Z)
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    refine hZ_red z ⟨m, ?_⟩
    have hzm' : z ^ m ∈ (Ring.jacobson Z) ^ m := Ideal.pow_mem_pow hz m
    rw [hm, Ideal.zero_eq_bot] at hzm'
    exact hzm'
  have hssZ : IsSemisimpleRing Z := by
    let eBot : (Z ⧸ Ring.jacobson Z) ≃+* Z :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift (Ring.jacobson Z) (RingHom.id Z) (fun _ h => by
          rwa [hjacZ, Submodule.mem_bot] at h))
        ⟨fun x y hxy => by
          obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
          change x' = y' at hxy
          rw [hxy],
         fun z => ⟨Ideal.Quotient.mk _ z, rfl⟩⟩
    exact eBot.isSemisimpleRing
  obtain ⟨N, m_deg, hm_nz, ⟨eZ_mat⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ Z
  have hm_eq_one : ∀ t : Fin N, m_deg t = 1 := fun t => by
    have ht_pos : 0 < m_deg t := Nat.pos_of_ne_zero (hm_nz t).ne
    by_contra hne1
    have hge2 : 2 ≤ m_deg t := by omega
    let stdMat : Fin (m_deg t) → Fin (m_deg t) → Matrix (Fin (m_deg t)) (Fin (m_deg t)) ℂ :=
      fun p q => Matrix.of fun i j => if i = p ∧ j = q then 1 else 0
    let A₀₁ : ∀ i : Fin N, Matrix (Fin (m_deg i)) (Fin (m_deg i)) ℂ :=
      Pi.single t (stdMat ⟨0, by omega⟩ ⟨1, by omega⟩)
    let A₁₀ : ∀ i : Fin N, Matrix (Fin (m_deg i)) (Fin (m_deg i)) ℂ :=
      Pi.single t (stdMat ⟨1, by omega⟩ ⟨0, by omega⟩)
    have hcomm_mat : A₀₁ * A₁₀ = A₁₀ * A₀₁ := by
      apply eZ_mat.symm.injective
      rw [map_mul, map_mul, mul_comm]
    have ht_eq := congrFun hcomm_mat t
    simp only [A₀₁, A₁₀, Pi.mul_apply, Pi.single_eq_same] at ht_eq
    have h00_eq := congrFun (congrFun ht_eq ⟨0, by omega⟩) ⟨0, by omega⟩
    have hne01 : (⟨0, by omega⟩ : Fin (m_deg t)) ≠ ⟨1, by omega⟩ :=
      fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one
    have hL1 : (stdMat ⟨0, by omega⟩ ⟨1, by omega⟩ * stdMat ⟨1, by omega⟩ ⟨0, by omega⟩)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      simp only [Matrix.mul_apply, stdMat, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR0 : (stdMat ⟨1, by omega⟩ ⟨0, by omega⟩ * stdMat ⟨0, by omega⟩ ⟨1, by omega⟩)
        ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      simp only [Matrix.mul_apply, stdMat, Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [hne01]
    rw [hL1, hR0] at h00_eq
    exact one_ne_zero h00_eq
  let eZ_proj : (∀ t : Fin N, Matrix (Fin (m_deg t)) (Fin (m_deg t)) ℂ) ≃ₐ[ℂ] (Fin N → ℂ) :=
    { toFun := fun f t => f t ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩
      invFun := fun g t => g t • 1
      left_inv := fun f => by
        funext t
        ext i j
        have hi : i = ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ :=
          Fin.ext (by have := i.2; have := hm_eq_one t; omega)
        have hj : j = ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ :=
          Fin.ext (by have := j.2; have := hm_eq_one t; omega)
        subst hi; subst hj
        simp
      right_inv := fun g => by funext t; simp
      map_mul' := fun f₁ f₂ => by
        funext t
        have h1 : ∀ x : Fin (m_deg t), x = ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ := fun x =>
          Fin.ext (by have := x.2; have := hm_eq_one t; omega)
        rw [Pi.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single_of_mem ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ (Finset.mem_univ _)]
        · rfl
        · intro x _ hx; exact absurd (h1 x) hx
      map_add' := fun _ _ => rfl
      commutes' := fun c => by
        funext t
        change (algebraMap ℂ (Matrix (Fin (m_deg t)) (Fin (m_deg t)) ℂ) c)
          ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ ⟨0, Nat.pos_of_ne_zero (hm_nz t).ne⟩ = c
        rw [Algebra.algebraMap_eq_smul_one]
        simp }
  exact ⟨N, ⟨eZ_mat.trans eZ_proj⟩⟩
private lemma _l53
    (razmyslovC : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B)
    (univTrace : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B → B)
    (razmyslovC_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W : B), f (razmyslovC d X Y W) = razmyslovC d (f ∘ X) (f ∘ Y) (f W))
    (razmyslovC_eq_zero_of_lt : ∀ {k d : ℕ}, k < d → ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ), razmyslovC d X Y W = 0)
    (razmyslovC_linearIndependent : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B), razmyslovC d X Y W ≠ 0 → LinearIndependent ℂ X)
    (univTrace_def : ∀ {B : Type} [Ring B] (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), univTrace d X Y W a = ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W)
    (univTrace_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), f (univTrace d X Y W a) = univTrace d (f ∘ X) (f ∘ Y) (f W) (f a))
    (univTrace_matrix_eq : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ), univTrace d X Y W a = ((d : ℂ) * Matrix.trace a) • razmyslovC d X Y W)
    (d : ℕ) (hd2 : 2 ≤ d)
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A]
    (AllM : Type) (kM : AllM → ℕ) (hkM_pos : ∀ M, 0 < kM M) (hkM_le : ∀ M, kM M ≤ d)
    (φM : ∀ M : AllM, A →ₐ[ℂ] Matrix (Fin (kM M)) (Fin (kM M)) ℂ)
    (hφ_surj : ∀ M, Function.Surjective (φM M))
    (hφ_inj : ∀ a : A, (∀ M, φM M a = 0) → a = 0)
    (X₀ Y₀ : Fin (d * d) → A) (W₀ : A)
    (c₀ : Subalgebra.center ℂ A)
    (hc₀ : (c₀ : A) = razmyslovC d X₀ Y₀ W₀)
    (T₀ : A → Subalgebra.center ℂ A)
    (hT₀ : ∀ a : A, (T₀ a : A) = ((d * d : ℂ)⁻¹) • univTrace d X₀ Y₀ W₀ a) :
    let Z := Subalgebra.center ℂ A
    let G : Matrix (Fin (d * d)) (Fin (d * d)) Z :=
      Matrix.of (fun r s => (d : ℂ) • T₀ (X₀ r * X₀ s))
    let D : Z := G.det
    let coef : A → Fin (d * d) → Z :=
      fun a => G.adjugate *ᵥ (fun s => (d : ℂ) • T₀ (a * X₀ s))
    (∀ a : A, (D : A) * a = ∑ r : Fin (d * d), (coef a r : A) * X₀ r) ∧
    (∀ M : AllM, φM M (c₀ : A) ≠ 0 → kM M = d ∧ φM M (D : A) ≠ 0) := by
  intro Z G D coef
  have razmyslovC_algMap : ∀ {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
      (f : B →ₐ[ℂ] C) (d' : ℕ) (X Y : Fin (d' * d') → B) (W : B),
      f (razmyslovC d' X Y W) = razmyslovC d' (f ∘ X) (f ∘ Y) (f W) :=
    fun f d' X Y W => razmyslovC_map f.toRingHom d' X Y W
  have univTrace_algMap : ∀ {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
      (f : B →ₐ[ℂ] C) (d' : ℕ) (X Y : Fin (d' * d') → B) (W a : B),
      f (univTrace d' X Y W a) = univTrace d' (f ∘ X) (f ∘ Y) (f W) (f a) :=
    fun f d' X Y W a => univTrace_map f.toRingHom d' X Y W a
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hd2_pos : 0 < d * d := Nat.mul_pos hd_pos hd_pos
  have : Nonempty (Fin (d * d)) := ⟨⟨0, hd2_pos⟩⟩
  let ψM : ∀ M : AllM, Z →+* ℂ :=
    fun M =>
    { toFun := fun z => (φM M (z : A)) ⟨0, hkM_pos M⟩ ⟨0, hkM_pos M⟩
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by
        have hcent : ∀ z : Z, ∀ X, φM M (z : A) * X = X * φM M (z : A) := fun z X => by
          obtain ⟨x, rfl⟩ := hφ_surj M X
          rw [← map_mul, ← map_mul, z.2.comm x]
        obtain ⟨μ₁, hμ₁⟩ := _l0 (hkM_pos M) (φM M (z₁ : A)) (hcent z₁)
        obtain ⟨μ₂, hμ₂⟩ := _l0 (hkM_pos M) (φM M (z₂ : A)) (hcent z₂)
        have h1 : (φM M (z₁ : A)) ⟨0, hkM_pos M⟩ ⟨0, hkM_pos M⟩ = μ₁ := by simp [hμ₁]
        have h2 : (φM M (z₂ : A)) ⟨0, hkM_pos M⟩ ⟨0, hkM_pos M⟩ = μ₂ := by simp [hμ₂]
        have h12 : φM M ((z₁ * z₂ : Z) : A) = (μ₁ * μ₂) • 1 := by
          rw [Subalgebra.coe_mul, map_mul, hμ₁, hμ₂, smul_mul_smul_comm, one_mul]
        rw [h12]
        simp [h1, h2]
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by simp }
  have hψ_sum : ∀ (M : AllM) (g : Fin (d * d) → Z),
      ψM M (∑ s : Fin (d * d), g s) = ∑ s : Fin (d * d), ψM M (g s) := by
    intro M g
    classical
    induction (Finset.univ : Finset (Fin (d * d))) using Finset.induction_on with
    | empty => simp [(ψM M).map_zero]
    | insert j S hj ih => simp only [Finset.sum_insert hj, (ψM M).map_add, ih]
  have hadj : ∀ (M : AllM) (r s : Fin (d * d)),
      ψM M (G.adjugate r s) = (G.map (ψM M)).adjugate r s := fun M r s =>
    congrFun (congrFun (RingHom.map_adjugate (ψM M) G) r) s
  have hφ_scalar : ∀ M (z : Z), φM M (z : A) = (ψM M z) • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ) := by
    intro M z
    have hcent : ∀ X, φM M (z : A) * X = X * φM M (z : A) := fun X => by
      obtain ⟨x, rfl⟩ := hφ_surj M X
      rw [← map_mul, ← map_mul, z.2.comm x]
    obtain ⟨μ, hμ⟩ := _l0 (hkM_pos M) (φM M (z : A)) hcent
    have hμeq : (φM M (z : A)) ⟨0, hkM_pos M⟩ ⟨0, hkM_pos M⟩ = μ := by simp [hμ]
    change φM M (z : A) = _
    rw [hμ]
    congr 1
    exact hμeq.symm
  have hψ_smul : ∀ M (c : ℂ) (z : Z), ψM M (c • z) = c * ψM M z := fun M c z => by
    change (φM M ((c • z : Z) : A)) ⟨0, hkM_pos M⟩ ⟨0, hkM_pos M⟩ = _
    rw [Subalgebra.coe_smul, map_smul, Matrix.smul_apply, smul_eq_mul]
    rfl
  have hφ_D : ∀ M, φM M (D : A) = (G.map (ψM M)).det • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ) := by
    intro M
    rw [hφ_scalar M D]
    congr 1
    exact RingHom.map_det (ψM M) G
  have hT_eq_zero_of_lt : ∀ M, kM M < d → ∀ x : A, ψM M (T₀ x) = 0 := by
    intro M hlt x
    have h0 : φM M (T₀ x : A) = 0 := by
      rw [hT₀ x, map_smul, univTrace_algMap (φM M)]
      have hsum0 : univTrace d (φM M ∘ X₀) (φM M ∘ Y₀) (φM M W₀) (φM M x) = 0 := by
        rw [univTrace_def]
        refine Finset.sum_eq_zero (fun j _ => razmyslovC_eq_zero_of_lt hlt _ _ _)
      rw [hsum0, smul_zero]
    have h1 := congrFun (congrFun h0 ⟨0, hkM_pos M⟩) ⟨0, hkM_pos M⟩
    simpa [ψM] using h1
  have hkey_d : ∀ M (heq : kM M = d) (a : A),
      φM M ((D : A) * a) = φM M (∑ r : Fin (d * d), (coef a r : A) * X₀ r) ∧
      (φM M (c₀ : A) ≠ 0 → φM M (D : A) ≠ 0) := by
    intro M heq a
    let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
    let φd : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := eCast.toAlgHom.comp (φM M)
    have hφd_eq : ∀ x : A, φd x = 0 ↔ φM M x = 0 := fun x =>
      ⟨fun h => eCast.injective (by simpa [φd] using h), fun h => by simp [φd, h]⟩
    have hφd_scalar : ∀ z : Z, φd (z : A) = (ψM M z) • (1 : Matrix (Fin d) (Fin d) ℂ) := fun z => by
      change eCast (φM M (z : A)) = _
      rw [hφ_scalar M z, map_smul, map_one]
    have hφd_D : φd (D : A) = (G.map (ψM M)).det • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      change eCast (φM M (D : A)) = _
      rw [hφ_D M, map_smul, map_one]
    let α : ℂ := ψM M c₀
    have hc₀_val : φd (c₀ : A) = α • (1 : Matrix (Fin d) (Fin d) ℂ) := hφd_scalar c₀
    suffices hgoal : φd ((D : A) * a) = φd (∑ r : Fin (d * d), (coef a r : A) * X₀ r) ∧
        (φd (c₀ : A) ≠ 0 → φd (D : A) ≠ 0) by
      exact ⟨eCast.injective hgoal.1, fun hc hD => hgoal.2 (fun h => hc ((hφd_eq _).mp h)) ((hφd_eq _).mpr hD)⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    by_cases hα : α = 0
    · have hc₀0 : φd (c₀ : A) = 0 := by rw [hc₀_val, hα, zero_smul]
      have hT0 : ∀ x : A, ψM M (T₀ x) = 0 := fun x => by
        have h0 : φd (T₀ x : A) = 0 := by
          rw [hT₀ x, map_smul, univTrace_algMap φd, univTrace_matrix_eq,
            ← razmyslovC_algMap φd, ← hc₀, hc₀0, smul_zero, smul_zero]
        have h1 := congrFun (congrFun h0 ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
        rw [hφd_scalar] at h1
        simpa using h1
      have hG0 : G.map (ψM M) = 0 := by
        ext r s
        simp [G, hψ_smul, hT0]
      have hD0 : φd (D : A) = 0 := by
        rw [hφd_D, hG0, Matrix.det_zero, zero_smul]
      have hcoef0 : ∀ r, φd (coef a r : A) = 0 := fun r => by
        rw [hφd_scalar]
        have hv0 : (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s))) = 0 := by
          ext s; simp [hψ_smul, hT0]
        have hmap : (G.map (ψM M)).adjugate *ᵥ (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s))) = 0 := by
          rw [hv0, Matrix.mulVec_zero]
        have hcr : ψM M (coef a r) = 0 := by
          have hmv : ψM M (coef a r) =
              ((G.map (ψM M)).adjugate *ᵥ (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s)))) r := by
            change ψM M (∑ s : Fin (d * d), G.adjugate r s * ((d : ℂ) • T₀ (a * X₀ s))) =
              ∑ s : Fin (d * d), (G.map (ψM M)).adjugate r s * ψM M ((d : ℂ) • T₀ (a * X₀ s))
            rw [hψ_sum M]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [(ψM M).map_mul, hadj M r s]
          rw [hmv, hmap, Pi.zero_apply]
        rw [hcr, zero_smul]
      refine ⟨?_, fun h => absurd hc₀0 h⟩
      rw [map_mul, hD0, zero_mul, map_sum]
      exact (Finset.sum_eq_zero fun r _ => by rw [map_mul, hcoef0 r, zero_mul]).symm
    · have hX_ne : razmyslovC d (φd ∘ X₀) (φd ∘ Y₀) (φd W₀) ≠ 0 := by
        rw [← razmyslovC_algMap φd, ← hc₀, hc₀_val]
        intro h0
        have h1 := congrFun (congrFun h0 ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
        simp [hα] at h1
      have hli := razmyslovC_linearIndependent d (φd ∘ X₀) (φd ∘ Y₀) (φd W₀) hX_ne
      let b : Module.Basis (Fin (d * d)) ℂ (Matrix (Fin d) (Fin d) ℂ) :=
        Module.Basis.mk hli (by
          have hcard : Fintype.card (Fin (d * d)) =
              Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
            rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
          exact le_of_eq (Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hli).trans hcard)).symm)
      have hb_eq : ∀ r, b r = φd (X₀ r) := fun r => Module.Basis.mk_apply hli _ r
      have hψT : ∀ x : A, ψM M ((d : ℂ) • T₀ x) = Matrix.trace (φd x) * α := fun x => by
        have h1 : φd (((d : ℂ) • T₀ x : Z) : A) =
            (Matrix.trace (φd x) * α) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [Subalgebra.coe_smul, map_smul, hT₀ x, map_smul, univTrace_algMap φd,
            univTrace_matrix_eq, ← razmyslovC_algMap φd, ← hc₀, hc₀_val, smul_smul, smul_smul, smul_smul]
          congr 1
          field_simp [hd_ne]
        rw [hφd_scalar] at h1
        have h2 := congrFun (congrFun h1 ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
        simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] using h2
      let Gram : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
        Matrix.of (fun r s => Matrix.trace (b r * b s))
      have hG_eq : G.map (ψM M) = α • Gram := by
        ext r s
        change ψM M ((d : ℂ) • T₀ (X₀ r * X₀ s)) = α * Matrix.trace (b r * b s)
        rw [hψT, map_mul, ← hb_eq r, ← hb_eq s, mul_comm]
      have hD_ne : φd (D : A) ≠ 0 := by
        rw [hφd_D, hG_eq, Matrix.det_smul, Fintype.card_fin]
        intro h0
        have h1 := congrFun (congrFun h0 ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
          Matrix.zero_apply] at h1
        rcases mul_eq_zero.mp h1 with hpow | hgram
        · exact absurd hpow (pow_ne_zero _ hα)
        · exact _l65 hd_pos b hgram
      let γ : Fin (d * d) → ℂ := fun r => b.repr (φd a) r
      have ha_repr : φd a = ∑ r : Fin (d * d), γ r • b r := (b.sum_repr (φd a)).symm
      have hv_eq : (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s))) = (G.map (ψM M)) *ᵥ γ := by
        ext s
        rw [hψT (a * X₀ s), map_mul, ha_repr, ← hb_eq s, Finset.sum_mul, Matrix.trace_sum, Finset.sum_mul]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.map_apply]
        change γ r * Matrix.trace (b r * b s) * α = ψM M ((d : ℂ) • T₀ (X₀ s * X₀ r)) * γ r
        rw [hψT (X₀ s * X₀ r), map_mul, ← hb_eq s, ← hb_eq r, Matrix.trace_mul_comm (b s) (b r)]
        ring
      have hcoef_val : ∀ r, ψM M (coef a r) = ψM M D * γ r := fun r => by
        have hmv : ψM M (coef a r) =
            ((G.map (ψM M)).adjugate *ᵥ (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s)))) r := by
          change ψM M (∑ s : Fin (d * d), G.adjugate r s * ((d : ℂ) • T₀ (a * X₀ s))) =
            ∑ s : Fin (d * d), (G.map (ψM M)).adjugate r s * ψM M ((d : ℂ) • T₀ (a * X₀ s))
          rw [hψ_sum M]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(ψM M).map_mul, hadj M r s]
        rw [hmv, hv_eq, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.map_det]
        rfl
      refine ⟨?_, fun _ => hD_ne⟩
      rw [map_mul, hφd_scalar D, map_sum]
      calc (ψM M D • (1 : Matrix (Fin d) (Fin d) ℂ)) * φd a
          = ψM M D • φd a := by rw [smul_mul_assoc, one_mul]
        _ = ψM M D • (∑ r : Fin (d * d), γ r • b r) := by rw [← ha_repr]
        _ = ∑ r : Fin (d * d), (ψM M D * γ r) • b r := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
        _ = ∑ r : Fin (d * d), φd ((coef a r : A) * X₀ r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_mul, hφd_scalar (coef a r), hcoef_val r, smul_mul_assoc, one_mul, hb_eq]
  constructor
  · intro a
    rw [← sub_eq_zero]
    apply hφ_inj
    intro M
    rw [map_sub]
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · have hD0 : φM M (D : A) = 0 := by
        have hG0 : G.map (ψM M) = 0 := by
          ext r s
          simp [G, hψ_smul, hT_eq_zero_of_lt M hlt]
        rw [hφ_D, hG0, Matrix.det_zero, zero_smul]
      have hcoef0 : ∀ r, φM M (coef a r : A) = 0 := fun r => by
        rw [hφ_scalar]
        have hv0 : (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s))) = 0 := by
          ext s; simp [hψ_smul, hT_eq_zero_of_lt M hlt]
        have hmv : ψM M (coef a r) =
            ((G.map (ψM M)).adjugate *ᵥ (fun s => ψM M ((d : ℂ) • T₀ (a * X₀ s)))) r := by
          change ψM M (∑ s : Fin (d * d), G.adjugate r s * ((d : ℂ) • T₀ (a * X₀ s))) =
            ∑ s : Fin (d * d), (G.map (ψM M)).adjugate r s * ψM M ((d : ℂ) • T₀ (a * X₀ s))
          rw [hψ_sum M]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(ψM M).map_mul, hadj M r s]
        rw [hmv, hv0, Matrix.mulVec_zero, Pi.zero_apply, zero_smul]
      rw [map_mul, hD0, zero_mul, map_sum]
      simp [map_mul, hcoef0]
    · rw [(hkey_d M heq a).1, sub_self]
  · intro M hcM
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · exfalso
      apply hcM
      rw [hc₀, razmyslovC_algMap (φM M)]
      exact razmyslovC_eq_zero_of_lt hlt _ _ _
    · exact ⟨heq, (hkey_d M heq 0).2 hcM⟩
private lemma sd_center_max_fg
    (razmyslovC : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B)
    (univTrace : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B → B)
    (razmyslovC_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W : B), f (razmyslovC d X Y W) = razmyslovC d (f ∘ X) (f ∘ Y) (f W))
    (razmyslovC_eq_zero_of_lt : ∀ {k d : ℕ}, k < d → ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ), razmyslovC d X Y W = 0)
    (razmyslovC_linearIndependent : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B), razmyslovC d X Y W ≠ 0 → LinearIndependent ℂ X)
    (univTrace_def : ∀ {B : Type} [Ring B] (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), univTrace d X Y W a = ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W)
    (univTrace_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), f (univTrace d X Y W a) = univTrace d (f ∘ X) (f ∘ Y) (f W) (f a))
    (univTrace_matrix_eq : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ), univTrace d X Y W a = ((d : ℂ) * Matrix.trace a) • razmyslovC d X Y W)
    (h91 : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      (∀ M : Ideal B, M.IsMaximal → M.FG) → ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hPerturb : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      ∀ (S : Ideal B), IsClosed (S : Set B) → S.FG → ∀ (L : Set B), L ⊆ (S : Set B) →
        (S : Set B) ⊆ closure (Ideal.span L : Set B) → ∃ F : Finset B, (F : Set B) ⊆ L ∧ S = Ideal.span (F : Set B))
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (coreA : Ideal A → Ideal A)
    (_hcore_le : ∀ M : Ideal A, coreA M ≤ M)
    (hle_core : ∀ {I M : Ideal A}, [I.IsTwoSided] → I ≤ M → I ≤ coreA M)
    (d : ℕ) (hd2 : 2 ≤ d)
    (kM : { M : Ideal A // M.IsMaximal } → ℕ)
    (hkM_pos : ∀ M, 0 < kM M) (hkM_le : ∀ M, kM M ≤ d)
    (φM : (M : { M : Ideal A // M.IsMaximal }) → A →ₐ[ℂ] Matrix (Fin (kM M)) (Fin (kM M)) ℂ)
    (hφ_surj : ∀ M, Function.Surjective (φM M))
    (hφ_ker : ∀ M (a : A), φM M a = 0 ↔ a ∈ coreA M.1)
    (hφ_inj : ∀ a : A, (∀ M, φM M a = 0) → a = 0)
    (K : Ideal A) [K.IsTwoSided]
    (hL_K : Set.range (fun p : (Fin (d * d) → A) × (Fin (d * d) → A) × A => razmyslovC d p.1 p.2.1 p.2.2) ⊆ (K : Set A))
    (hfin_Q : Module.Finite ℂ (A ⧸ K))
    (s : ℕ) (X Y : Fin s → Fin (d * d) → A) (W : Fin s → A)
    (c : Fin s → A) (hc_raz : ∀ i, c i = razmyslovC d (X i) (Y i) (W i))
    (hc_Z : ∀ i, c i ∈ Subalgebra.center ℂ A)
    (hK_exists_rep : ∀ k ∈ K, ∃ a : Fin s → A, ∑ i : Fin s, a i * c i = k)
    (T : Fin s → A → Subalgebra.center ℂ A)
    (hT_def : ∀ i a, (T i a : A) = ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a)
    (hT_K : ∀ i a, (T i a : A) ∈ K)
    (hT_one : ∀ i, (T i 1 : A) = c i)
    (hT_Z : ∀ i (z : Subalgebra.center ℂ A) (a : A), T i ((z : A) * a) = z * T i a)
    (hT_add : ∀ i (a b : A), T i (a + b) = T i a + T i b)
    (hT_smul : ∀ i (μ : ℂ) (a : A), T i (μ • a) = μ • T i a)
    (E₀ : ∀ k ∈ K, Subalgebra.center ℂ A)
    (hE₀_eq : ∀ (k : A) (hk : k ∈ K) (a : Fin s → A), ∑ i, a i * c i = k → E₀ k hk = ∑ i, T i (a i))
    (hE₀_on_KZ : ∀ z : Subalgebra.center ℂ A, (hz : (z : A) ∈ K) → E₀ (z : A) hz = z)
    (hT_on_K : ∀ i k (hk : k ∈ K), T i k = E₀ k hk * ⟨c i, hc_Z i⟩) :
    ∀ 𝔪 : Ideal (Subalgebra.center ℂ A), 𝔪.IsMaximal → 𝔪.FG := by
  let AllM := { M : Ideal A // M.IsMaximal }
  let Z := Subalgebra.center ℂ A
  let Q := A ⧸ K
  let cZ : Fin s → Z := fun i => ⟨c i, hc_Z i⟩
  let K_Z : Ideal Z := K.comap Z.val.toRingHom
  intro 𝔪 h𝔪
  by_cases hKZ_le : K_Z ≤ 𝔪
  ·
    obtain ⟨BQ, hBQ⟩ := Module.finite_def.mp hfin_Q
    let qK : A →ₗ[ℂ] Q := K.mkQ.restrictScalars ℂ
    have hqK_surj : Function.Surjective qK := Ideal.Quotient.mk_surjective
    choose bLift hbLift using fun q : BQ => hqK_surj q.1
    have hb_span : ∀ a : A, ∃ (μ : BQ → ℂ) (k : A), k ∈ K ∧
        a = (∑ q : BQ, μ q • bLift q) + k := by
      intro a
      have haQ : qK a ∈ Submodule.span ℂ (BQ : Set Q) := by rw [hBQ]; trivial
      rw [Submodule.mem_span_finset] at haQ
      obtain ⟨μ, _, hμ⟩ := haQ
      refine ⟨fun q => μ q.1, a - ∑ q : BQ, μ q.1 • bLift q, ?_, by abel⟩
      rw [← Submodule.Quotient.mk_eq_zero K]
      change qK (a - ∑ q : BQ, μ q.1 • bLift q) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hbLift]
      have hattach : (∑ q : BQ, μ q.1 • (q : Q)) = ∑ q ∈ BQ, μ q • q := by
        rw [Finset.univ_eq_attach, Finset.sum_attach BQ (fun q => μ q • q)]
      rw [hattach, hμ, sub_self]
    classical
    let G_set : Finset Z :=
      (Finset.univ.image (fun p : Fin s × BQ => T p.1 (bLift p.2))) ∪
      (Finset.univ.image cZ)
    have hG_mem_T : ∀ (i : Fin s) (q : BQ), T i (bLift q) ∈ G_set := fun i q =>
      Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(i, q), Finset.mem_univ _, rfl⟩))
    have hG_mem_c : ∀ (i : Fin s), cZ i ∈ G_set := fun i =>
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hKZ_fg : K_Z = Ideal.span (G_set : Set Z) := by
      apply le_antisymm
      · intro z hz
        have hzK : (z : A) ∈ K := hz
        obtain ⟨a, ha⟩ := hK_exists_rep (z : A) hzK
        have hz_eq : z = ∑ i : Fin s, T i (a i) := by
          rw [← hE₀_on_KZ z hzK, hE₀_eq (z : A) hzK a ha]
        rw [hz_eq]
        refine Ideal.sum_mem _ fun i _ => ?_
        obtain ⟨μ, k, hk, ha_eq⟩ := hb_span (a i)
        rw [ha_eq, hT_add, hT_on_K i k hk]
        refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Finset.mem_coe.mpr (hG_mem_c i))))
        have hT_sum : T i (∑ q : BQ, μ q • bLift q) = ∑ q : BQ, μ q • T i (bLift q) := by
          classical
          induction (Finset.univ : Finset BQ) using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have h00 : T i 0 = 0 := by
              have : (0 : A) = (0 : ℂ) • (0 : A) := by simp
              rw [this, hT_smul, zero_smul]
            rw [h00]
          | insert q S hq ihS =>
            rw [Finset.sum_insert hq, Finset.sum_insert hq, hT_add, hT_smul, ihS]
        rw [hT_sum]
        refine Submodule.sum_mem _ fun q _ => ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr (hG_mem_T i q)))
      · rw [Ideal.span_le]
        intro g hg
        rw [Finset.mem_coe, Finset.mem_union] at hg
        rcases hg with hg | hg
        · rw [Finset.mem_image] at hg
          obtain ⟨⟨i, q⟩, _, rfl⟩ := hg
          exact hT_K i (bLift q)
        · rw [Finset.mem_image] at hg
          obtain ⟨i, _, rfl⟩ := hg
          exact hL_K ⟨(X i, Y i, W i), (hc_raz i).symm⟩
    let K_Z_sub : Submodule ℂ Z := K_Z.restrictScalars ℂ
    let f : (Z ⧸ K_Z_sub) →ₗ[ℂ] Q :=
      Submodule.liftQ K_Z_sub (qK.comp Z.val.toLinearMap) (fun z hz => by
        change qK (z : A) = 0
        change (z : A) ∈ K at hz
        exact (Submodule.Quotient.mk_eq_zero K).mpr hz)
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      induction w using Submodule.Quotient.induction_on with
      | H z =>
        change K.mkQ (z : A) = 0 at hw
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
        exact (Submodule.Quotient.mk_eq_zero K_Z_sub).mpr hw
    obtain ⟨F_m, hF_m⟩ := _l57
      hfin_Q f hf_inj ((𝔪.restrictScalars ℂ).map K_Z_sub.mkQ)
    have hm_mem_lift : ∀ w : F_m, ∃ z ∈ 𝔪, K_Z_sub.mkQ z = w.1 := fun ⟨w, hw⟩ => by
      have hw' : w ∈ (𝔪.restrictScalars ℂ).map K_Z_sub.mkQ := by
        rw [← hF_m]; exact Submodule.subset_span hw
      rcases Submodule.mem_map.mp hw' with ⟨z, hz, hzw⟩
      exact ⟨z, hz, hzw⟩
    choose mLift hmLift_mem hmLift_eq using hm_mem_lift
    classical
    refine ⟨G_set ∪ Finset.univ.image mLift, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      rw [Finset.mem_coe, Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact hKZ_le (by rw [hKZ_fg]; exact Ideal.subset_span hz)
      · rw [Finset.mem_image] at hz
        obtain ⟨w, _, rfl⟩ := hz
        exact hmLift_mem w
    · intro z hz
      have hqz : K_Z_sub.mkQ z ∈ Submodule.span ℂ (F_m : Set (Z ⧸ K_Z_sub)) := by
        rw [hF_m]
        exact Submodule.mem_map_of_mem hz
      rw [Submodule.mem_span_finset] at hqz
      obtain ⟨μ, _, hμ⟩ := hqz
      have hdiff : z - ∑ w : F_m, μ w.1 • mLift w ∈ K_Z := by
        change z - ∑ w : F_m, μ w.1 • mLift w ∈ K_Z_sub
        rw [← Submodule.Quotient.mk_eq_zero K_Z_sub]
        change K_Z_sub.mkQ (z - ∑ w : F_m, μ w.1 • mLift w) = 0
        rw [map_sub, map_sum]
        simp_rw [map_smul, hmLift_eq]
        have hattach : (∑ w : F_m, μ w.1 • w.1) = ∑ w ∈ F_m, μ w • w :=
          Finset.sum_attach F_m (fun w => μ w • w)
        rw [hattach, hμ, sub_self]
      have hdiff_span : z - ∑ w : F_m, μ w.1 • mLift w ∈ Ideal.span (G_set : Set Z) := by
        rwa [← hKZ_fg]
      have hsum_span : ∑ w : F_m, μ w.1 • mLift w ∈
          Ideal.span ((G_set ∪ Finset.univ.image mLift : Finset Z) : Set Z) := by
        refine Ideal.sum_mem _ fun w _ => ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))))
      have hdiff_span' : z - ∑ w : F_m, μ w.1 • mLift w ∈
          Ideal.span ((G_set ∪ Finset.univ.image mLift : Finset Z) : Set Z) :=
        Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hdiff_span
      simpa using Ideal.add_mem _ hdiff_span' hsum_span
  ·
    have hex_ci : ∃ i₀ : Fin s, cZ i₀ ∉ 𝔪 := by
      by_contra hall
      push Not at hall
      apply hKZ_le
      intro z hz
      have hzK : (z : A) ∈ K := hz
      obtain ⟨a, ha⟩ := hK_exists_rep (z : A) hzK
      have hz_sq : z * z ∈ 𝔪 := by
        have hzz : z * z = ∑ i : Fin s, cZ i * E₀ ((a i) * (z : A)) (K.mul_mem_left (a i) hzK) := by
          have hz2 : (z : A) * (z : A) = ∑ i : Fin s, (c i) * (a i * (z : A)) := by
            calc (z : A) * (z : A) = (∑ i, a i * c i) * (z : A) := by rw [ha]
              _ = ∑ i, (a i * c i) * (z : A) := Finset.sum_mul ..
              _ = ∑ i, c i * (a i * (z : A)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  calc (a i * c i) * (z : A)
                      = (c i * a i) * (z : A) := by rw [(hc_Z i).comm (a i)]
                    _ = c i * (a i * (z : A)) := mul_assoc _ _ _
          have hE_sum : E₀ ((z : A) * (z : A)) (K.mul_mem_left (z : A) hzK) =
              ∑ i : Fin s, cZ i * E₀ (a i * (z : A)) (K.mul_mem_left (a i) hzK) := by
            let f : Fin s → (Fin s → A) := fun i =>
              Classical.choose (hK_exists_rep (a i * (z : A)) (K.mul_mem_left (a i) hzK))
            have hf : ∀ i, ∑ j : Fin s, f i j * c j = a i * (z : A) := fun i =>
              Classical.choose_spec (hK_exists_rep (a i * (z : A)) (K.mul_mem_left (a i) hzK))
            have hrep : ∑ j : Fin s, (∑ i : Fin s, c i * f i j) * c j = (z : A) * (z : A) := by
              calc ∑ j : Fin s, (∑ i : Fin s, c i * f i j) * c j
                  = ∑ j : Fin s, ∑ i : Fin s, c i * (f i j * c j) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
                _ = ∑ i : Fin s, ∑ j : Fin s, c i * (f i j * c j) := Finset.sum_comm
                _ = ∑ i : Fin s, c i * (∑ j : Fin s, f i j * c j) := by
                      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                _ = ∑ i : Fin s, c i * (a i * (z : A)) := by
                      refine Finset.sum_congr rfl fun i _ => by rw [hf i]
                _ = (z : A) * (z : A) := hz2.symm
            rw [hE₀_eq _ (K.mul_mem_left (z : A) hzK) _ hrep]
            have hterm : ∀ j : Fin s, T j (∑ i : Fin s, c i * f i j) =
                ∑ i : Fin s, cZ i * T j (f i j) := fun j => by
              clear hz2 hrep
              induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
              | empty =>
                simp only [Finset.sum_empty]
                apply Subtype.ext
                have h00 : T j 0 = 0 := by
                  have : (0 : A) = (0 : ℂ) • (0 : A) := by simp
                  rw [this, hT_smul, zero_smul]
                exact congrArg Subtype.val h00
              | insert i S hi ihS =>
                rw [Finset.sum_insert hi, Finset.sum_insert hi, hT_add, hT_Z j (cZ i) (f i j), ihS]
            simp_rw [hterm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, hE₀_eq _ (K.mul_mem_left (a i) hzK) (f i) (hf i)]
          have hzz' := hE₀_on_KZ (z * z) (K.mul_mem_left (z : A) hzK)
          exact hzz'.symm.trans hE_sum
        rw [hzz]
        exact 𝔪.sum_mem fun i _ => 𝔪.mul_mem_right _ (hall i)
      exact h𝔪.isPrime.mem_of_pow_mem 2 (by simpa [sq] using hz_sq)
    obtain ⟨i₀, hi₀⟩ := hex_ci
    let I_m : Ideal A := Ideal.span ((fun z : Z => (z : A)) '' (𝔪 : Set Z))
    have hI_m2 : I_m.IsTwoSided := ⟨fun {a} b ha => by
      change a ∈ Submodule.span A _ at ha
      induction ha using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hz, rfl⟩ := hy
        have hcomm : (z : A) * b = b * (z : A) := (z.2.comm b).eq
        change (z : A) * b ∈ I_m
        rw [hcomm]
        exact I_m.mul_mem_left b (Ideal.subset_span ⟨z, hz, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact I_m.add_mem hx hy
      | smul r x _ hx =>
        change (r * x) * b ∈ I_m
        rw [mul_assoc]
        exact I_m.mul_mem_left r hx⟩
    have hI_m_ne_top : I_m ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ I_m := htop ▸ Submodule.mem_top
      change (1 : A) ∈ Submodule.span A _ at h1
      rw [Submodule.mem_span_iff_exists_finset_subset] at h1
      obtain ⟨f, t, ht_sub, _, hsum⟩ := h1
      have ht_mem : ∀ y ∈ t, ∃ z ∈ 𝔪, (z : A) = y := fun y hy => ht_sub hy
      choose yZ hyZ_mem hyZ_eq using fun y : t => ht_mem y.1 y.2
      have hci₀ : cZ i₀ ∈ 𝔪 := by
        have hc1 : cZ i₀ = T i₀ 1 := by apply Subtype.ext; exact (hT_one i₀).symm
        rw [hc1, ← hsum]
        have hT_fsum : ∀ u : Finset A, (∀ y ∈ u, ∃ z ∈ 𝔪, (z : A) = y) →
            T i₀ (∑ y ∈ u, f y * y) ∈ 𝔪 := by
          intro u hu
          classical
          induction u using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have h0 : T i₀ 0 = 0 := by
              apply Subtype.ext
              have h0' := congrArg Subtype.val (hT_smul i₀ 0 0)
              simpa using h0'
            rw [h0]
            exact 𝔪.zero_mem
          | insert a u' ha ihu =>
            rw [Finset.sum_insert ha, hT_add]
            obtain ⟨z, hz, rfl⟩ := hu a (Finset.mem_insert_self a u')
            have hterm : T i₀ (f (z : A) * (z : A)) = z * T i₀ (f (z : A)) := by
              rw [← z.2.comm (f (z : A))]
              exact hT_Z i₀ z (f (z : A))
            rw [hterm]
            exact 𝔪.add_mem (𝔪.mul_mem_right _ hz)
              (ihu (fun y hy => hu y (Finset.mem_insert_of_mem hy)))
        simpa [smul_eq_mul] using hT_fsum t ht_sub
      exact hi₀ hci₀
    obtain ⟨M_m, hM_m, hI_m_le⟩ := Ideal.exists_le_maximal I_m hI_m_ne_top
    let M_all : AllM := ⟨M_m, hM_m⟩
    have hI_m_core : I_m ≤ coreA M_m := hle_core hI_m_le
    let ψ_m : Z →+* ℂ :=
      { toFun := fun z => (φM M_all (z : A)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩
        map_one' := by simp
        map_mul' := fun z₁ z₂ => by
          have hcent : ∀ z : Z, ∀ X, φM M_all (z : A) * X = X * φM M_all (z : A) := fun z X => by
            obtain ⟨x, rfl⟩ := hφ_surj M_all X
            rw [← map_mul, ← map_mul, z.2.comm x]
          obtain ⟨μ₁, hμ₁⟩ := _l0 (hkM_pos M_all) (φM M_all (z₁ : A)) (hcent z₁)
          obtain ⟨μ₂, hμ₂⟩ := _l0 (hkM_pos M_all) (φM M_all (z₂ : A)) (hcent z₂)
          have h1 : (φM M_all (z₁ : A)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩ = μ₁ := by simp [hμ₁]
          have h2 : (φM M_all (z₂ : A)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩ = μ₂ := by simp [hμ₂]
          have h12 : φM M_all ((z₁ * z₂ : Z) : A) = (μ₁ * μ₂) • 1 := by
            rw [Subalgebra.coe_mul, map_mul, hμ₁, hμ₂, smul_mul_smul_comm, one_mul]
          rw [h12]
          simp [h1, h2]
        map_zero' := by simp
        map_add' := fun z₁ z₂ => by simp }
    have hφ_m_scalar : ∀ z : Z, φM M_all (z : A) =
        (ψ_m z) • (1 : Matrix (Fin (kM M_all)) (Fin (kM M_all)) ℂ) := fun z => by
      have hcent : ∀ X, φM M_all (z : A) * X = X * φM M_all (z : A) := fun X => by
        obtain ⟨x, rfl⟩ := hφ_surj M_all X
        rw [← map_mul, ← map_mul, z.2.comm x]
      obtain ⟨μ, hμ⟩ := _l0 (hkM_pos M_all) (φM M_all (z : A)) hcent
      have hμeq : (φM M_all (z : A)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩ = μ := by simp [hμ]
      change φM M_all (z : A) = _
      rw [hμ]
      congr 1
      exact hμeq.symm
    have hψ_ker : RingHom.ker ψ_m = 𝔪 := by
      have hm_le : 𝔪 ≤ RingHom.ker ψ_m := fun z hz => by
        rw [RingHom.mem_ker]
        have hz_core : (z : A) ∈ coreA M_m := hI_m_core (Ideal.subset_span ⟨z, hz, rfl⟩)
        have hz0 : φM M_all (z : A) = 0 := (hφ_ker M_all (z : A)).mpr hz_core
        simp [ψ_m, hz0]
      rcases eq_or_lt_of_le hm_le with h | hlt
      · exact h.symm
      · exfalso
        have htop : RingHom.ker ψ_m = ⊤ := (Ideal.isMaximal_def.mp h𝔪).2 _ hlt
        have h1 : (1 : Z) ∈ RingHom.ker ψ_m := htop ▸ Submodule.mem_top
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
    have hmem_zero : ∀ x : Z, x - (ψ_m x) • (1 : Z) ∈ 𝔪 := fun x => by
      rw [← hψ_ker, RingHom.mem_ker]
      change (φM M_all ((x - (ψ_m x) • (1 : Z) : Z) : A)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩ = 0
      rw [Subalgebra.coe_sub, Subalgebra.coe_smul, OneMemClass.coe_one, map_sub, map_smul, map_one]
      simp [ψ_m]
    have hci₀_ne : φM M_all (c i₀) ≠ 0 := by
      intro h0
      have hψ0 : ψ_m (cZ i₀) = 0 := by
        change (φM M_all (c i₀)) ⟨0, hkM_pos M_all⟩ ⟨0, hkM_pos M_all⟩ = 0
        rw [h0]; rfl
      have hmem : cZ i₀ ∈ 𝔪 := by rw [← hψ_ker, RingHom.mem_ker]; exact hψ0
      exact hi₀ hmem
    obtain ⟨h_cram, h_cram_ne⟩ := _l53 razmyslovC univTrace razmyslovC_map razmyslovC_eq_zero_of_lt razmyslovC_linearIndependent univTrace_def univTrace_map univTrace_matrix_eq d hd2 A AllM kM hkM_pos hkM_le
      φM hφ_surj hφ_inj (X i₀) (Y i₀) (W i₀) (cZ i₀) (hc_raz i₀) (T i₀) (hT_def i₀)
    obtain ⟨_, hD_ne⟩ := h_cram_ne M_all hci₀_ne
    let G_mat : Matrix (Fin (d * d)) (Fin (d * d)) Z :=
      Matrix.of (fun r s => (d : ℂ) • T i₀ (X i₀ r * X i₀ s))
    let D : Z := G_mat.det
    let coef : A → Fin (d * d) → Z :=
      fun a => G_mat.adjugate *ᵥ (fun s => (d : ℂ) • T i₀ (a * X i₀ s))
    have hψD_ne : ψ_m D ≠ 0 := fun h0 => by
      apply hD_ne
      change φM M_all (D : A) = 0
      rw [hφ_m_scalar D, h0, zero_smul]
    let I_m_cl : Ideal A := I_m.topologicalClosure
    have hI_m_cl_closed : IsClosed (I_m_cl : Set A) := I_m.isClosed_topologicalClosure
    have hI_m_cl_le_span : ∀ a : A, ∃ γ : Fin (d * d) → ℂ,
        a - ∑ r : Fin (d * d), γ r • X i₀ r ∈ I_m_cl := by
      intro a
      refine ⟨fun r => (ψ_m D)⁻¹ * ψ_m (coef a r), ?_⟩
      have hD_diff : (D : A) - (ψ_m D) • (1 : A) ∈ I_m :=
        Ideal.subset_span ⟨D - (ψ_m D) • (1 : Z), hmem_zero D, rfl⟩
      have hcoef_diff : ∀ r, (coef a r : A) - (ψ_m (coef a r)) • (1 : A) ∈ I_m := fun r =>
        Ideal.subset_span ⟨coef a r - (ψ_m (coef a r)) • (1 : Z), hmem_zero (coef a r), rfl⟩
      have h1 : (D : A) * a - (ψ_m D) • a ∈ I_m := by
        have : I_m.IsTwoSided := hI_m2
        have hmul := I_m.mul_mem_right a hD_diff
        simpa [sub_mul, smul_mul_assoc, one_mul] using hmul
      have h2 : (∑ r : Fin (d * d), (coef a r : A) * X i₀ r) -
          ∑ r : Fin (d * d), (ψ_m (coef a r)) • X i₀ r ∈ I_m := by
        rw [← Finset.sum_sub_distrib]
        refine I_m.sum_mem fun r _ => ?_
        have : I_m.IsTwoSided := hI_m2
        have hmul := I_m.mul_mem_right (X i₀ r) (hcoef_diff r)
        simpa [sub_mul, smul_mul_assoc, one_mul] using hmul
      have h3 : (ψ_m D) • a - ∑ r : Fin (d * d), (ψ_m (coef a r)) • X i₀ r ∈ I_m := by
        have heq := h_cram a
        change (D : A) * a = ∑ r : Fin (d * d), (coef a r : A) * X i₀ r at heq
        have hdiff' := I_m.sub_mem h2 h1
        rw [← heq] at hdiff'
        simpa using hdiff'
      have h4 := I_m.smul_mem (algebraMap ℂ A (ψ_m D)⁻¹) h3
      have h4' : a - ∑ r : Fin (d * d), ((ψ_m D)⁻¹ * ψ_m (coef a r)) • X i₀ r ∈ I_m := by
        convert h4 using 1
        rw [smul_eq_mul, ← Algebra.smul_def, smul_sub, smul_smul, inv_mul_cancel₀ hψD_ne,
          one_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
      exact I_m.le_topologicalClosure h4'
    have hfin_Imcl : Module.Finite ℂ (A ⧸ I_m_cl) := by
      classical
      rw [Module.finite_def]
      refine ⟨Finset.univ.image (fun r : Fin (d * d) => I_m_cl.mkQ (X i₀ r)), ?_⟩
      rw [eq_top_iff]
      intro w _
      induction w using Submodule.Quotient.induction_on with
      | H a =>
        obtain ⟨γ, ha_mem⟩ := hI_m_cl_le_span a
        have hmk : I_m_cl.mkQ a = ∑ r : Fin (d * d), γ r • I_m_cl.mkQ (X i₀ r) := by
          have h0 : I_m_cl.mkQ (a - ∑ r : Fin (d * d), γ r • X i₀ r) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ha_mem
          rw [map_sub, map_sum, sub_eq_zero] at h0
          simpa [map_smul] using h0
        change Submodule.mkQ I_m_cl a ∈ Submodule.span ℂ _
        rw [hmk]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ (γ r)
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
    have hImcl_fg : I_m_cl.FG := h91 A hDZ I_m_cl hI_m_cl_closed hfin_Imcl
    have hImcl_dense : (I_m_cl : Set A) ⊆ closure (Ideal.span ((fun z : Z => (z : A)) '' (𝔪 : Set Z)) : Set A) := by
      change (I_m_cl : Set A) ⊆ closure (I_m : Set A)
      rw [Submodule.topologicalClosure_coe]
    obtain ⟨F_y, hFy_sub, hImcl_eq⟩ := hPerturb A I_m_cl hI_m_cl_closed hImcl_fg
      ((fun z : Z => (z : A)) '' (𝔪 : Set Z)) (fun _ hx => I_m.le_topologicalClosure (Ideal.subset_span hx))
      hImcl_dense
    choose yZ hyZ_mem hyZ_eq using fun y : F_y => hFy_sub y.2
    let I₀ : Ideal Z := Ideal.span (Set.range yZ)
    have hI₀_le : I₀ ≤ 𝔪 := Ideal.span_le.mpr (by rintro _ ⟨y, rfl⟩; exact hyZ_mem y)
    have hci₀_mul : ∀ z ∈ 𝔪, cZ i₀ * z ∈ I₀ := by
      classical
      intro z hz
      have hz_cl : (z : A) ∈ I_m_cl := I_m.le_topologicalClosure (Ideal.subset_span ⟨z, hz, rfl⟩)
      rw [hImcl_eq] at hz_cl
      change (z : A) ∈ Submodule.span A (F_y : Set A) at hz_cl
      rw [Submodule.mem_span_finset] at hz_cl
      obtain ⟨a, _, ha_eq⟩ := hz_cl
      have hT_a : T i₀ (z : A) = ∑ y : F_y, T i₀ (a y.1 * y.1) := by
        rw [← ha_eq]
        have hsum_eq : ∑ y ∈ F_y, a y • y = ∑ y : F_y, a y.1 * y.1 := by
          simp only [smul_eq_mul]
          exact (Finset.sum_attach F_y (fun y => a y * y)).symm
        rw [hsum_eq]
        clear hz ha_eq hsum_eq
        induction (Finset.univ : Finset F_y) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          apply Subtype.ext
          have h0 := congrArg Subtype.val (hT_smul i₀ 0 0)
          simpa using h0
        | insert y S hy ihS =>
          rw [Finset.sum_insert hy, Finset.sum_insert hy, hT_add, ihS]
      have hcz : cZ i₀ * z = T i₀ (z : A) := by
        have hc1 : cZ i₀ = T i₀ 1 := by apply Subtype.ext; exact (hT_one i₀).symm
        calc cZ i₀ * z = z * cZ i₀ := mul_comm _ _
          _ = z * T i₀ 1 := by rw [hc1]
          _ = T i₀ ((z : A) * 1) := (hT_Z i₀ z 1).symm
          _ = T i₀ (z : A) := by rw [mul_one]
      rw [hcz, hT_a]
      refine Ideal.sum_mem _ fun y _ => ?_
      have hy_eq : T i₀ (a y.1 * y.1) = yZ y * T i₀ (a y.1) := by
        have hyZ' : (yZ y : A) = y.1 := hyZ_eq y
        rw [← hyZ', ← (yZ y).2.comm (a (yZ y : A))]
        exact hT_Z i₀ (yZ y) (a (yZ y : A))
      rw [hy_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)
    let u : Z := cZ i₀ - (ψ_m (cZ i₀)) • 1
    have hu_mem : u ∈ 𝔪 := hmem_zero (cZ i₀)
    have hψc_ne : ψ_m (cZ i₀) ≠ 0 := fun h0 => by
      apply hi₀
      rw [← hψ_ker, RingHom.mem_ker]
      exact h0
    classical
    refine ⟨Finset.univ.image yZ ∪ {u}, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro z hz
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
      rcases hz with ⟨y, _, rfl⟩ | rfl
      · exact hyZ_mem y
      · exact hu_mem
    · intro z hz
      have h1 : algebraMap ℂ Z (ψ_m (cZ i₀)) * z = cZ i₀ * z - u * z := by
        apply Subtype.ext
        change (algebraMap ℂ A (ψ_m (cZ i₀))) * (z : A) =
          (cZ i₀ : A) * (z : A) - ((cZ i₀ : A) - (ψ_m (cZ i₀)) • (1 : A)) * (z : A)
        rw [Algebra.smul_def, mul_one, sub_mul, sub_sub_cancel]
      have h2 : cZ i₀ * z ∈ Ideal.span ((Finset.univ.image yZ ∪ {u} : Finset Z) : Set Z) := by
        have hI₀' : I₀ ≤ Ideal.span ((Finset.univ.image yZ ∪ {u} : Finset Z) : Set Z) :=
          Ideal.span_mono (by
            rintro _ ⟨y, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))))
        exact hI₀' (hci₀_mul z hz)
      have h3 : u * z ∈ Ideal.span ((Finset.univ.image yZ ∪ {u} : Finset Z) : Set Z) :=
        Ideal.mul_mem_right z _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_singleton_self u))))
      have h4 := Ideal.sub_mem _ h2 h3
      rw [← h1] at h4
      have h5 := (Ideal.span ((Finset.univ.image yZ ∪ {u} : Finset Z) : Set Z)).mul_mem_left
        (algebraMap ℂ Z (ψ_m (cZ i₀))⁻¹) h4
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hψc_ne, map_one, one_mul] at h5
private lemma _l51
    (razmyslovC : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B)
    (univTrace : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B → B)
    (razmyslovC_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W : B), f (razmyslovC d X Y W) = razmyslovC d (f ∘ X) (f ∘ Y) (f W))
    (razmyslovC_eq_zero_of_lt : ∀ {k d : ℕ}, k < d → ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ), razmyslovC d X Y W = 0)
    (razmyslovC_linearIndependent : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B), razmyslovC d X Y W ≠ 0 → LinearIndependent ℂ X)
    (univTrace_def : ∀ {B : Type} [Ring B] (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), univTrace d X Y W a = ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W)
    (univTrace_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), f (univTrace d X Y W a) = univTrace d (f ∘ X) (f ∘ Y) (f W) (f a))
    (univTrace_matrix_eq : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ), univTrace d X Y W a = ((d : ℂ) * Matrix.trace a) • razmyslovC d X Y W)
    (hCommDZ : ∀ (Z : Type) [NormedCommRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z],
      (∀ M : Ideal Z, M.IsMaximal → M.FG) → Module.Finite ℂ Z)
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (coreA : Ideal A → Ideal A)
    (hcore_2s : ∀ M : Ideal A, (coreA M).IsTwoSided)
    (hcore_le : ∀ M : Ideal A, coreA M ≤ M)
    (hle_core : ∀ {I M : Ideal A}, [I.IsTwoSided] → I ≤ M → I ≤ coreA M)
    (d : ℕ) (hd2 : 2 ≤ d)
    (kM : { M : Ideal A // M.IsMaximal } → ℕ)
    (hkM_pos : ∀ M, 0 < kM M) (hkM_le : ∀ M, kM M ≤ d)
    (φM : (M : { M : Ideal A // M.IsMaximal }) → A →ₐ[ℂ] Matrix (Fin (kM M)) (Fin (kM M)) ℂ)
    (hφ_surj : ∀ M, Function.Surjective (φM M))
    (hφ_ker : ∀ M (a : A), φM M a = 0 ↔ a ∈ coreA M.1)
    (hφ_inj : ∀ a : A, (∀ M, φM M a = 0) → a = 0)
    (K : Ideal A) [K.IsTwoSided]
    (hfin_Q : Module.Finite ℂ (A ⧸ K))
    (s : ℕ) (X Y : Fin s → Fin (d * d) → A) (W : Fin s → A)
    (c : Fin s → A) (hc_raz : ∀ i, c i = razmyslovC d (X i) (Y i) (W i))
    (hc_Z : ∀ i, c i ∈ Subalgebra.center ℂ A)
    (hK_exists_rep : ∀ k ∈ K, ∃ a : Fin s → A, ∑ i : Fin s, a i * c i = k)
    (T : Fin s → A → Subalgebra.center ℂ A)
    (hT_def : ∀ i a, (T i a : A) = ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a)
    (hT_one : ∀ i, (T i 1 : A) = c i)
    (hT_Z : ∀ i (z : Subalgebra.center ℂ A) (a : A), T i ((z : A) * a) = z * T i a)
    (hT_add : ∀ i (a b : A), T i (a + b) = T i a + T i b)
    (hT_smul : ∀ i (μ : ℂ) (a : A), T i (μ • a) = μ • T i a)
    (hZ_max_fg : ∀ 𝔪 : Ideal (Subalgebra.center ℂ A), 𝔪.IsMaximal → 𝔪.FG) :
    Module.Finite ℂ A := by
  let AllM := { M : Ideal A // M.IsMaximal }
  let Z := Subalgebra.center ℂ A
  let Q := A ⧸ K
  let cZ : Fin s → Z := fun i => ⟨c i, hc_Z i⟩
  have hZ_closed : IsClosed (Z : Set A) := isClosed_center A
  let instNCR_Z : NormedCommRing Z :=
    { (inferInstance : CommRing Z), (inferInstance : NormedRing Z) with }
  let instNA_Z : @NormedAlgebra ℂ Z _ instNCR_Z.toSeminormedRing :=
    { (inferInstance : Algebra ℂ Z) with
      norm_smul_le := fun c z => norm_smul_le c (z : A) }
  have instCS_Z : @CompleteSpace Z instNCR_Z.toUniformSpace := hZ_closed.completeSpace_coe
  have hfin_Z : @Module.Finite ℂ Z _ (instNCR_Z.toAddCommGroup.toAddCommMonoid) (instNA_Z.toModule) :=
    @hCommDZ Z instNCR_Z instNA_Z instCS_Z hZ_max_fg
  have hZ_red : ∀ z : Z, (∃ m : ℕ, z ^ m = 0) → z = 0 := fun z ⟨m, hzm⟩ => by
    apply Subtype.ext
    apply hφ_inj
    intro M
    have hcent : ∀ X, φM M (z : A) * X = X * φM M (z : A) := fun X => by
      obtain ⟨x, rfl⟩ := hφ_surj M X
      rw [← map_mul, ← map_mul, z.2.comm x]
    obtain ⟨μ, hμ⟩ := _l0 (hkM_pos M) (φM M (z : A)) hcent
    have hpow : (μ ^ m) • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ) = 0 := by
      calc (μ ^ m) • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ)
          = (μ • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ)) ^ m := by
              rw [smul_pow, one_pow]
        _ = (φM M (z : A)) ^ m := by rw [← hμ]
        _ = φM M ((z ^ m : Z) : A) := by rw [Subalgebra.coe_pow, map_pow]
        _ = φM M (0 : A) := by rw [hzm, ZeroMemClass.coe_zero]
        _ = 0 := map_zero _
    have h10 : μ ^ m = 0 := by
      have := congrFun (congrFun hpow ⟨0, hkM_pos M⟩) ⟨0, hkM_pos M⟩
      simpa using this
    have hμ0 : μ = 0 := by by_contra h; exact pow_ne_zero m h h10
    rw [hμ, hμ0, zero_smul]
  obtain ⟨N, ⟨eZ⟩⟩ := @_l21 Z
    instNCR_Z.toCommRing instNA_Z.toAlgebra hfin_Z hZ_red
  let e_idem : Fin N → Z := fun t => eZ.symm (Pi.single t 1)
  have he_sum : ∑ t : Fin N, (e_idem t : A) = 1 := by
    rw [← AddSubmonoidClass.coe_finsetSum]
    have h1 : ∑ t : Fin N, e_idem t = 1 := by
      apply eZ.injective
      rw [map_sum, map_one]
      funext t
      simp [e_idem, Finset.sum_apply]
    rw [h1, OneMemClass.coe_one]
  have hz_idem : ∀ (z : Z) (t : Fin N), (z : A) * (e_idem t : A) = (eZ z t) • (e_idem t : A) := by
    intro z t
    rw [← Subalgebra.coe_mul, ← Subalgebra.coe_smul]
    congr 1
    apply eZ.injective
    rw [map_mul, map_smul]
    funext j
    by_cases hjt : j = t
    · subst hjt; simp [e_idem]
    · simp [e_idem, Pi.single_eq_of_ne hjt]
  have hBt_fg : ∀ t : Fin N, ∃ F_t : Finset A, ∀ a : A,
      a * (e_idem t : A) ∈ Submodule.span ℂ (F_t : Set A) := by
    intro t
    by_cases hci_zero : ∀ i : Fin s, eZ (cZ i) t = 0
    · obtain ⟨BQ, hBQ⟩ := Module.finite_def.mp hfin_Q
      let qK : A →ₗ[ℂ] Q := K.mkQ.restrictScalars ℂ
      have hqK_surj : Function.Surjective qK := Ideal.Quotient.mk_surjective
      choose bLift hbLift using fun q : BQ => hqK_surj q.1
      classical
      refine ⟨Finset.univ.image (fun q : BQ => bLift q * (e_idem t : A)), fun a => ?_⟩
      have haQ : qK a ∈ Submodule.span ℂ (BQ : Set Q) := by rw [hBQ]; trivial
      rw [Submodule.mem_span_finset] at haQ
      obtain ⟨μ, _, hμ⟩ := haQ
      let k : A := a - ∑ q : BQ, μ q.1 • bLift q
      have hkK : k ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero K]
        change qK k = 0
        dsimp [k]
        rw [map_sub, map_sum]
        simp_rw [map_smul, hbLift]
        have hattach : (∑ q ∈ BQ.attach, μ q.1 • q.1) = ∑ q ∈ BQ, μ q • q :=
          Finset.sum_attach BQ (fun q => μ q • q)
        rw [hattach, hμ, sub_self]
      have hke : k * (e_idem t : A) = 0 := by
        obtain ⟨u, hu⟩ := hK_exists_rep k hkK
        rw [← hu, Finset.sum_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_assoc, hz_idem (cZ i) t, hci_zero i, zero_smul, mul_zero]
      have ha_eq : a * (e_idem t : A) = ∑ q : BQ, μ q.1 • (bLift q * (e_idem t : A)) := by
        have h1 : a * (e_idem t : A) - (∑ q : BQ, μ q.1 • bLift q) * (e_idem t : A) = 0 := by
          rw [← sub_mul]; exact hke
        rw [sub_eq_zero.mp h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => smul_mul_assoc _ _ _
      rw [ha_eq]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
    · push Not at hci_zero
      obtain ⟨i₀, hi₀⟩ := hci_zero
      let ev_t : Z →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) t).comp eZ.toAlgHom
      let 𝔪_t : Ideal Z := RingHom.ker ev_t.toRingHom
      have h𝔪_max : 𝔪_t.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨fun h1 => by rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1,
          fun L z hML hzM hzL => ?_⟩
        have hev_ne : ev_t z ≠ 0 := hzM
        have hdiff : z - (ev_t z) • 1 ∈ 𝔪_t := by
          change ev_t (z - (ev_t z) • 1) = 0
          rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
        have h1' : (ev_t z) • (1 : Z) ∈ L := by
          have hsub := L.sub_mem hzL (hML hdiff)
          simpa using hsub
        have h1'' := L.mul_mem_left (algebraMap ℂ Z (ev_t z)⁻¹) h1'
        rwa [Algebra.smul_def, mul_one, ← map_mul, inv_mul_cancel₀ hev_ne, map_one] at h1''
      let I_m : Ideal A := Ideal.span ((fun z : Z => (z : A)) '' (𝔪_t : Set Z))
      have hI_m2 : I_m.IsTwoSided := ⟨fun {a} b ha => by
        change a ∈ Submodule.span A _ at ha
        induction ha using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨z, hz, rfl⟩ := hy
          change (z : A) * b ∈ I_m
          rw [(z.2.comm b).eq]
          exact I_m.mul_mem_left b (Ideal.subset_span ⟨z, hz, rfl⟩)
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact I_m.add_mem hx hy
        | smul r x _ hx =>
          change (r * x) * b ∈ I_m; rw [mul_assoc]; exact I_m.mul_mem_left r hx⟩
      have hI_m_ne_top : I_m ≠ ⊤ := by
        intro htop
        have h1 : (1 : A) ∈ I_m := htop ▸ Submodule.mem_top
        change (1 : A) ∈ Submodule.span A _ at h1
        rw [Submodule.mem_span_iff_exists_finset_subset] at h1
        obtain ⟨f, u, hu_sub, _, hsum⟩ := h1
        have hci₀_mem : cZ i₀ ∈ 𝔪_t := by
          have hc1 : cZ i₀ = T i₀ 1 := by apply Subtype.ext; exact (hT_one i₀).symm
          rw [hc1, ← hsum]
          have hT_fsum : ∀ u' : Finset A, (∀ y ∈ u', ∃ z ∈ 𝔪_t, (z : A) = y) →
              T i₀ (∑ y ∈ u', f y * y) ∈ 𝔪_t := by
            intro u' hu'
            classical
            induction u' using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              have h0 : T i₀ 0 = 0 := by
                apply Subtype.ext
                have h0' := congrArg Subtype.val (hT_smul i₀ 0 0)
                simpa using h0'
              rw [h0]; exact 𝔪_t.zero_mem
            | insert a u'' ha ihu =>
              rw [Finset.sum_insert ha, hT_add]
              obtain ⟨z, hz, rfl⟩ := hu' a (Finset.mem_insert_self a u'')
              have hterm : T i₀ (f (z : A) * (z : A)) = z * T i₀ (f (z : A)) := by
                rw [← z.2.comm (f (z : A))]; exact hT_Z i₀ z (f (z : A))
              rw [hterm]
              exact 𝔪_t.add_mem (𝔪_t.mul_mem_right _ hz)
                (ihu (fun y hy => hu' y (Finset.mem_insert_of_mem hy)))
          simpa [smul_eq_mul] using hT_fsum u hu_sub
        exact hi₀ hci₀_mem
      obtain ⟨M_m, hM_m, hI_m_le⟩ := Ideal.exists_le_maximal I_m hI_m_ne_top
      let M_all : AllM := ⟨M_m, hM_m⟩
      have hI_m_core : I_m ≤ coreA M_m := hle_core hI_m_le
      have hci₀_ne : φM M_all (c i₀) ≠ 0 := by
        intro h0
        have hmem_core : c i₀ ∈ coreA M_m := (hφ_ker M_all (c i₀)).mp h0
        have h1et : (1 : Z) - e_idem t ∈ 𝔪_t := by
          change ev_t ((1 : Z) - e_idem t) = 0
          rw [map_sub, map_one]
          have hev1 : ev_t (e_idem t) = 1 := by
            change (eZ (eZ.symm (Pi.single t 1))) t = 1
            rw [eZ.apply_symm_apply, Pi.single_eq_same]
          rw [hev1, sub_self]
        have he_core : (1 : A) - (e_idem t : A) ∈ coreA M_m := by
          have hmem : ((1 : Z) - e_idem t : A) ∈ coreA M_m :=
            hI_m_core (Ideal.subset_span ⟨1 - e_idem t, h1et, rfl⟩)
          simpa [Subalgebra.coe_sub, OneMemClass.coe_one] using hmem
        haveI : (coreA M_m).IsTwoSided := hcore_2s M_m
        have hce_core : c i₀ * ((1 : A) - (e_idem t : A)) ∈ coreA M_m :=
          (coreA M_m).mul_mem_left (c i₀) he_core
        have hce_eq : c i₀ * ((1 : A) - (e_idem t : A)) =
            c i₀ - (eZ (cZ i₀) t) • (e_idem t : A) := by
          rw [mul_sub, mul_one, hz_idem (cZ i₀) t]
        have he_in_core : (e_idem t : A) ∈ coreA M_m := by
          have hdiff := (coreA M_m).sub_mem hmem_core hce_core
          rw [hce_eq, sub_sub_cancel] at hdiff
          have hsm := (coreA M_m).mul_mem_left ((eZ (cZ i₀) t)⁻¹ • (1 : A)) hdiff
          rwa [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hi₀, one_smul] at hsm
        have h1_in_core : (1 : A) ∈ coreA M_m := by
          simpa using (coreA M_m).add_mem he_core he_in_core
        exact hM_m.ne_top ((Ideal.eq_top_iff_one M_m).mpr (hcore_le M_m h1_in_core))
      obtain ⟨h_cram, h_cram_ne⟩ := _l53 razmyslovC univTrace razmyslovC_map razmyslovC_eq_zero_of_lt razmyslovC_linearIndependent univTrace_def univTrace_map univTrace_matrix_eq d hd2 A AllM kM hkM_pos hkM_le
        φM hφ_surj hφ_inj (X i₀) (Y i₀) (W i₀) (cZ i₀) (hc_raz i₀) (T i₀) (hT_def i₀)
      obtain ⟨_, hD_ne⟩ := h_cram_ne M_all hci₀_ne
      let G_mat : Matrix (Fin (d * d)) (Fin (d * d)) Z :=
        Matrix.of (fun r s => (d : ℂ) • T i₀ (X i₀ r * X i₀ s))
      let D : Z := G_mat.det
      let coef : A → Fin (d * d) → Z :=
        fun a => G_mat.adjugate *ᵥ (fun s => (d : ℂ) • T i₀ (a * X i₀ s))
      have heD_ne : eZ D t ≠ 0 := by
        intro h0
        have hD_mem : D ∈ 𝔪_t := h0
        have hD_core : (D : A) ∈ coreA M_m := hI_m_core (Ideal.subset_span ⟨D, hD_mem, rfl⟩)
        exact hD_ne ((hφ_ker M_all (D : A)).mpr hD_core)
      classical
      refine ⟨Finset.univ.image (fun r : Fin (d * d) => X i₀ r * (e_idem t : A)), fun a => ?_⟩
      have hmul_e : (eZ D t) • (a * (e_idem t : A)) =
          ∑ r : Fin (d * d), (eZ (coef a r) t) • (X i₀ r * (e_idem t : A)) := by
        have h1 : ((D : A) * a) * (e_idem t : A) =
            (∑ r : Fin (d * d), (coef a r : A) * X i₀ r) * (e_idem t : A) := by
          have h1' := h_cram a
          change (D : A) * a = ∑ r : Fin (d * d), (coef a r : A) * X i₀ r at h1'
          rw [h1']
        have hL : ((D : A) * a) * (e_idem t : A) = (eZ D t) • (a * (e_idem t : A)) := by
          calc ((D : A) * a) * (e_idem t : A)
              = (a * (D : A)) * (e_idem t : A) := by rw [D.2.comm a]
            _ = a * ((D : A) * (e_idem t : A)) := mul_assoc _ _ _
            _ = a * ((eZ D t) • (e_idem t : A)) := by rw [hz_idem D t]
            _ = (eZ D t) • (a * (e_idem t : A)) := mul_smul_comm _ _ _
        have hR : (∑ r : Fin (d * d), (coef a r : A) * X i₀ r) * (e_idem t : A) =
            ∑ r : Fin (d * d), (eZ (coef a r) t) • (X i₀ r * (e_idem t : A)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          calc ((coef a r : A) * X i₀ r) * (e_idem t : A)
              = (X i₀ r * (coef a r : A)) * (e_idem t : A) := by rw [(coef a r).2.comm (X i₀ r)]
            _ = X i₀ r * ((coef a r : A) * (e_idem t : A)) := mul_assoc _ _ _
            _ = X i₀ r * ((eZ (coef a r) t) • (e_idem t : A)) := by rw [hz_idem (coef a r) t]
            _ = (eZ (coef a r) t) • (X i₀ r * (e_idem t : A)) := mul_smul_comm _ _ _
        rw [← hL, ← hR, h1]
      have ha_eq : a * (e_idem t : A) =
          ∑ r : Fin (d * d), ((eZ D t)⁻¹ * eZ (coef a r) t) • (X i₀ r * (e_idem t : A)) := by
        have h1 := congrArg ((eZ D t)⁻¹ • ·) hmul_e
        simp only [smul_smul, inv_mul_cancel₀ heD_ne, one_smul, Finset.smul_sum] at h1
        exact h1
      rw [ha_eq]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  choose F_t hF_t using hBt_fg
  classical
  let F_all : Finset A := Finset.univ.biUnion F_t
  rw [Module.finite_def]
  refine ⟨F_all, ?_⟩
  rw [eq_top_iff]
  intro a _
  have ha_sum : a = ∑ t : Fin N, a * (e_idem t : A) := by
    rw [← Finset.mul_sum, he_sum, mul_one]
  rw [ha_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem F_t (Finset.mem_univ t)))
    (hF_t t a)
private lemma theorem_S_d_base
    (hCommDZ : ∀ (Z : Type) [NormedCommRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z],
      (∀ M : Ideal Z, M.IsMaximal → M.FG) → Module.Finite ℂ Z)
    (core : ∀ {B : Type} [Ring B], Ideal B → Ideal B)
    (core_2s : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided)
    (core_le : ∀ {B : Type} [Ring B] (M : Ideal B), core M ≤ M)
    (ring_jacobson_eq_iInf_core : ∀ {B : Type} [Ring B], Ring.jacobson B = ⨅ (M : Ideal B) (_ : M.IsMaximal), core M)
    (d : ℕ) (_hd1 : d ≤ 1)
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hss : Ring.jacobson A = ⊥)
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (hdeg : ∀ M : Ideal A, M.IsMaximal →
      ∃ k : ℕ, k ≤ d ∧ Nonempty ((A ⧸ core M) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) :
    Module.Finite ℂ A := by
  haveI : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided := core_2s
  cases d with
  | zero =>
    have hno_max : ∀ M : Ideal A, ¬ M.IsMaximal := fun M hM => by
      obtain ⟨k, hk, ⟨e⟩⟩ := hdeg M hM
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      have h10 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
      have h1_core : (1 : A) ∈ core M := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply e.injective
        simpa [map_one, map_zero] using h10
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (core_le M h1_core))
    have h1_bot : (1 : A) ∈ (⊥ : Ideal A) := by
      rw [← hss, Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
      intro M hM
      exact False.elim (hno_max M hM)
    have hsub : Subsingleton A := subsingleton_of_zero_eq_one ((Ideal.mem_bot.mp h1_bot).symm)
    infer_instance
  | succ d' =>
    have hd0 : d' = 0 := by omega
    subst hd0
    have hcomm : ∀ a b : A, a * b = b * a := fun a b => by
      rw [← sub_eq_zero, ← Ideal.mem_bot, ← hss, ring_jacobson_eq_iInf_core]
      rw [Ideal.mem_iInf]
      intro M
      rw [Ideal.mem_iInf]
      intro hM
      obtain ⟨k, hk, ⟨e⟩⟩ := hdeg M hM
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply e.injective
      simp only [map_zero, map_sub, map_mul]
      have hk_le : k ≤ 1 := hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
      · exact Subsingleton.elim _ _
      · ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun t _ => ?_)
        rw [Subsingleton.elim t i, Subsingleton.elim j i]
        ring
    let instNCR : NormedCommRing A := { (inferInstance : NormedRing A) with mul_comm := hcomm }
    exact @hCommDZ A instNCR (inferInstance : NormedAlgebra ℂ A) (inferInstance : CompleteSpace A) hDZ
private lemma theorem_S_d_step
    (razmyslovC : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B)
    (univTrace : ∀ (d : ℕ) {B : Type} [Ring B], (Fin (d * d) → B) → (Fin (d * d) → B) → B → B → B)
    (razmyslovC_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W : B), f (razmyslovC d X Y W) = razmyslovC d (f ∘ X) (f ∘ Y) (f W))
    (razmyslovC_eq_zero_of_lt : ∀ {k d : ℕ}, k < d → ∀ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ), razmyslovC d X Y W = 0)
    (razmyslovC_ne_zero_of_ge : ∀ {d k : ℕ}, 0 < d → d ≤ k → ∃ (X Y : Fin (d * d) → Matrix (Fin k) (Fin k) ℂ) (W : Matrix (Fin k) (Fin k) ℂ), razmyslovC d X Y W ≠ 0)
    (razmyslovC_matrix_is_scalar : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ), ∃ μ : ℂ, razmyslovC d X Y W = μ • (1 : Matrix (Fin d) (Fin d) ℂ))
    (razmyslovC_linearIndependent : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B), razmyslovC d X Y W ≠ 0 → LinearIndependent ℂ X)
    (univTrace_def : ∀ {B : Type} [Ring B] (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), univTrace d X Y W a = ∑ j : Fin (d * d), razmyslovC d (Function.update X j (a * X j)) Y W)
    (univTrace_map : ∀ {B C : Type} [Ring B] [Ring C] (f : B →+* C) (d : ℕ) (X Y : Fin (d * d) → B) (W a : B), f (univTrace d X Y W a) = univTrace d (f ∘ X) (f ∘ Y) (f W) (f a))
    (univTrace_one : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B), univTrace d X Y W 1 = ((d * d : ℕ) : ℂ) • razmyslovC d X Y W)
    (univTrace_mul_central : ∀ {B : Type} [Ring B] (d : ℕ) (X Y : Fin (d * d) → B) (W a z : B), (∀ x : B, z * x = x * z) → univTrace d X Y W (z * a) = z * univTrace d X Y W a)
    (univTrace_add : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W a b : B), univTrace d X Y W (a + b) = univTrace d X Y W a + univTrace d X Y W b)
    (univTrace_smul : ∀ {B : Type} [Ring B] [Algebra ℂ B] (d : ℕ) (X Y : Fin (d * d) → B) (W : B) (μ : ℂ) (a : B), univTrace d X Y W (μ • a) = μ • univTrace d X Y W a)
    (univTrace_matrix_eq : ∀ (d : ℕ) (X Y : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ) (W a : Matrix (Fin d) (Fin d) ℂ), univTrace d X Y W a = ((d : ℂ) * Matrix.trace a) • razmyslovC d X Y W)
    (core : ∀ {B : Type} [Ring B], Ideal B → Ideal B)
    (core_2s : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided)
    (core_le : ∀ {B : Type} [Ring B] (M : Ideal B), core M ≤ M)
    (le_core_of_isTwoSided : ∀ {B : Type} [Ring B] {I M : Ideal B}, [I.IsTwoSided] → I ≤ M → I ≤ core M)
    (core_spec : ∀ {B : Type} [Ring B] (M : Ideal B) (a : B), a ∈ core M ↔ ∀ x : B, a * x ∈ M)
    (ring_jacobson_eq_iInf_core : ∀ {B : Type} [Ring B], Ring.jacobson B = ⨅ (M : Ideal B) (_ : M.IsMaximal), core M)
    (isClosed_core_of_isMaximal : ∀ {B : Type} [NormedRing B] [CompleteSpace B] (M : Ideal B), M.IsMaximal → IsClosed (core M : Set B))
    (hLeaf3 : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      Module.Finite ℂ (B ⧸ Ring.jacobson B) → (∀ M : Ideal B, M.IsMaximal → M.FG) → Module.Finite ℂ B)
    (hCommDZ : ∀ (Z : Type) [NormedCommRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z],
      (∀ M : Ideal Z, M.IsMaximal → M.FG) → Module.Finite ℂ Z)
    (h91 : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      (∀ M : Ideal B, M.IsMaximal → M.FG) → ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hPerturb : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      ∀ (S : Ideal B), IsClosed (S : Set B) → S.FG → ∀ (L : Set B), L ⊆ (S : Set B) →
        (S : Set B) ⊆ closure (Ideal.span L : Set B) → ∃ F : Finset B, (F : Set B) ⊆ L ∧ S = Ideal.span (F : Set B))
    (d'' : ℕ)
    (ih : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      Ring.jacobson A = ⊥ → (∀ M : Ideal A, M.IsMaximal → M.FG) →
      (∀ M : Ideal A, M.IsMaximal →
        ∃ k : ℕ, k ≤ d'' + 1 ∧ Nonempty ((A ⧸ core M) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
      Module.Finite ℂ A)
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hss : Ring.jacobson A = ⊥)
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG)
    (hdeg : ∀ M : Ideal A, M.IsMaximal →
      ∃ k : ℕ, k ≤ d'' + 2 ∧ Nonempty ((A ⧸ core M) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) :
    Module.Finite ℂ A := by
  have razmyslovC_algMap : ∀ {B C' : Type} [Ring B] [Ring C'] [Algebra ℂ B] [Algebra ℂ C']
      (f : B →ₐ[ℂ] C') (d' : ℕ) (X Y : Fin (d' * d') → B) (W : B),
      f (razmyslovC d' X Y W) = razmyslovC d' (f ∘ X) (f ∘ Y) (f W) :=
    fun f d' X Y W => razmyslovC_map f.toRingHom d' X Y W
  have univTrace_algMap : ∀ {B C' : Type} [Ring B] [Ring C'] [Algebra ℂ B] [Algebra ℂ C']
      (f : B →ₐ[ℂ] C') (d' : ℕ) (X Y : Fin (d' * d') → B) (W a : B),
      f (univTrace d' X Y W a) = univTrace d' (f ∘ X) (f ∘ Y) (f W) (f a) :=
    fun f d' X Y W a => univTrace_map f.toRingHom d' X Y W a
  haveI : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided := core_2s
  let d := d'' + 2
  have hd_eq : d'' + 1 + 1 = d := rfl
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let AllM := { M : Ideal A // M.IsMaximal }
  have hAll_ex : ∀ M : AllM, ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
      ∃ φ : A →ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ, Function.Surjective φ ∧
        (∀ a : A, φ a = 0 ↔ a ∈ core M.1) := fun M => by
    obtain ⟨k, hk, ⟨e⟩⟩ := hdeg M.1 M.2
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have h10 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
      have h1c : (1 : A) ∈ core M.1 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply e.injective
        simpa using h10
      exact M.2.ne_top ((Ideal.eq_top_iff_one M.1).mpr (core_le M.1 h1c))
    haveI : (core M.1).IsTwoSided := core_2s M.1
    let q : A →ₐ[ℂ] (A ⧸ core M.1) :=
      { Ideal.Quotient.mk (core M.1) with commutes' := fun _ => rfl }
    let φ := e.toAlgHom.comp q
    refine ⟨k, hk_pos, hk, φ, e.surjective.comp Ideal.Quotient.mk_surjective, fun a => ?_⟩
    constructor
    · intro ha
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact e.injective (by simpa [φ, q] using ha)
    · intro ha
      change e (Ideal.Quotient.mk (core M.1) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  choose kM hkM_pos hkM_le φM hφ_surj hφ_ker using hAll_ex
  have hφ_inj : ∀ a : A, (∀ M : AllM, φM M a = 0) → a = 0 := fun a ha => by
    rw [← Ideal.mem_bot, ← hss, ring_jacobson_eq_iInf_core, Ideal.mem_iInf]
    intro M
    rw [Ideal.mem_iInf]
    intro hM
    exact (hφ_ker ⟨M, hM⟩ a).mp (ha ⟨M, hM⟩)
  let Z := Subalgebra.center ℂ A
  have hZ_closed : IsClosed (Z : Set A) := isClosed_center A
  let instNCR_Z : NormedCommRing Z :=
    { (inferInstance : CommRing Z), (inferInstance : NormedRing Z) with }
  let instNA_Z : @NormedAlgebra ℂ Z _ instNCR_Z.toSeminormedRing :=
    { (inferInstance : Algebra ℂ Z) with
      norm_smul_le := fun c z => norm_smul_le c (z : A) }
  have instCS_Z : @CompleteSpace Z instNCR_Z.toUniformSpace := hZ_closed.completeSpace_coe
  have hC_cent : ∀ (X Y : Fin (d * d) → A) (W : A), razmyslovC d X Y W ∈ Z := by
    intro X Y W
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← sub_eq_zero]
    apply hφ_inj
    intro M
    rw [map_sub, map_mul, map_mul]
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · have h0 : φM M (razmyslovC d X Y W) = 0 := by
        rw [razmyslovC_algMap (φM M)]
        exact razmyslovC_eq_zero_of_lt hlt _ _ _
      simp [h0]
    · let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
      let φd : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := eCast.toAlgHom.comp (φM M)
      obtain ⟨μ, hμ_raw⟩ := razmyslovC_matrix_is_scalar d (φd ∘ X) (φd ∘ Y) (φd W)
      have hμd : φd (razmyslovC d X Y W) = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [razmyslovC_algMap φd]
        exact hμ_raw
      have hμ : φM M (razmyslovC d X Y W) = μ • (1 : Matrix (Fin (kM M)) (Fin (kM M)) ℂ) := by
        apply eCast.injective
        change φd (razmyslovC d X Y W) = eCast (μ • 1)
        rw [hμd, map_smul, map_one]
      rw [hμ, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  have hT_cent : ∀ (X Y : Fin (d * d) → A) (W a : A),
      ((d * d : ℂ)⁻¹) • univTrace d X Y W a ∈ Z := by
    intro X Y W a
    apply Z.smul_mem
    rw [univTrace_def]
    exact Z.sum_mem (fun j _ => hC_cent _ _ _)
  let L_d : Set A :=
    Set.range (fun p : (Fin (d * d) → A) × (Fin (d * d) → A) × A =>
      razmyslovC d p.1 p.2.1 p.2.2)
  let K₀ : Ideal A := Ideal.span L_d
  have hK₀2 : K₀.IsTwoSided := ⟨fun {a} b ha => by
    change a ∈ Submodule.span A L_d at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨X, Y, W⟩, rfl⟩ := hz
      have hcomm : razmyslovC d X Y W * b = b * razmyslovC d X Y W :=
        ((Subalgebra.mem_center_iff.mp (hC_cent X Y W)) b).symm
      rw [hcomm]
      exact K₀.mul_mem_left b (Ideal.subset_span ⟨(X, Y, W), rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact K₀.add_mem hx hy
    | smul r x _ hx =>
      change (r * x) * b ∈ K₀
      rw [mul_assoc]
      exact K₀.mul_mem_left r hx⟩
  let K : Ideal A := K₀.topologicalClosure
  have hK_closed : IsClosed (K : Set A) := K₀.isClosed_topologicalClosure
  have hK2 : K.IsTwoSided := ⟨fun {a} b ha => by
    change a ∈ closure (K₀ : Set A) at ha
    change a * b ∈ closure (K₀ : Set A)
    have himg : (fun x : A => x * b) '' (K₀ : Set A) ⊆ closure (K₀ : Set A) := by
      rintro _ ⟨x, hx, rfl⟩
      have : K₀.IsTwoSided := hK₀2
      exact subset_closure (K₀.mul_mem_right b hx)
    exact (image_closure_subset_closure_image (continuous_mul_const b)).trans
      (closure_minimal himg isClosed_closure) ⟨a, ha, rfl⟩⟩
  have hL_K : L_d ⊆ (K : Set A) := fun _ hx =>
    K₀.le_topologicalClosure (Ideal.subset_span hx)
  let Q := A ⧸ K
  have _ : IsClosed (K : Set A) := hK_closed
  let _ : SeminormedAddCommGroup Q := Submodule.Quotient.seminormedAddCommGroup K
  let _ : NormedAddCommGroup Q := Submodule.Quotient.normedAddCommGroup K
  let _ : NormedRing Q :=
    { (inferInstance : Ring Q), (inferInstance : NormedAddCommGroup Q) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := R2Bridge.norm_mul_le_quotient K }
  let _ : NormedAlgebra ℂ Q :=
    { Submodule.Quotient.normedSpace K ℂ, Ideal.Quotient.algebra ℂ with }
  have _ : CompleteSpace Q := Submodule.Quotient.completeSpace K
  have hDZ_Q : ∀ N : Ideal Q, N.IsMaximal → N.FG :=
    dz_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective hDZ
  have hJQ_closed : IsClosed (Ring.jacobson Q : Set Q) := by
    rw [ring_jacobson_eq_iInf_core]
    have heq : ((⨅ (M : Ideal Q) (_ : M.IsMaximal), core M : Ideal Q) : Set Q) =
        ⋂ (M : Ideal Q) (_ : M.IsMaximal), (core M : Set Q) := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter (fun M => isClosed_iInter (fun hM =>
      isClosed_core_of_isMaximal M hM))
  let Qbar := Q ⧸ Ring.jacobson Q
  have _ : IsClosed (Ring.jacobson Q : Set Q) := hJQ_closed
  let _ : SeminormedAddCommGroup Qbar := Submodule.Quotient.seminormedAddCommGroup (Ring.jacobson Q)
  let _ : NormedAddCommGroup Qbar := Submodule.Quotient.normedAddCommGroup (Ring.jacobson Q)
  let _ : NormedRing Qbar :=
    { (inferInstance : Ring Qbar), (inferInstance : NormedAddCommGroup Qbar) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := R2Bridge.norm_mul_le_quotient (Ring.jacobson Q) }
  let _ : NormedAlgebra ℂ Qbar :=
    { Submodule.Quotient.normedSpace (Ring.jacobson Q) ℂ, Ideal.Quotient.algebra ℂ with }
  have _ : CompleteSpace Qbar := Submodule.Quotient.completeSpace (Ring.jacobson Q)
  have hDZ_Qbar : ∀ N : Ideal Qbar, N.IsMaximal → N.FG :=
    dz_of_surjective (Ideal.Quotient.mk (Ring.jacobson Q)) Ideal.Quotient.mk_surjective hDZ_Q
  have hss_Qbar : Ring.jacobson Qbar = ⊥ := _l56
  have hdeg_Qbar : ∀ Nbar : Ideal Qbar, Nbar.IsMaximal →
      ∃ k : ℕ, k ≤ d'' + 1 ∧ Nonempty ((Qbar ⧸ core Nbar) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) := by
    intro Nbar hNbar
    let N : Ideal Q := Nbar.comap (Ideal.Quotient.mk (Ring.jacobson Q))
    have hN : N.IsMaximal :=
      _l13 _ Ideal.Quotient.mk_surjective Nbar hNbar
    let M : Ideal A := N.comap (Ideal.Quotient.mk K)
    have hM : M.IsMaximal :=
      _l13 _ Ideal.Quotient.mk_surjective N hN
    haveI : (core Nbar).IsTwoSided := core_2s Nbar
    haveI : (core M).IsTwoSided := core_2s M
    obtain ⟨k, hk_le, ⟨eM⟩⟩ := hdeg M hM
    obtain ⟨e₁⟩ := _l44 core core_spec core_2s (Ring.jacobson Q) Nbar
    obtain ⟨e₂⟩ := _l44 core core_spec core_2s K N
    let eTot : (Qbar ⧸ core Nbar) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
      (e₁.trans e₂).trans eM
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have h10 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
      have h1c : (1 : A) ∈ core M := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact eM.injective (by simpa using h10)
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (core_le M h1c))
    have hK_core : K ≤ core M := by
      refine le_core_of_isTwoSided (fun x hx => ?_)
      change Ideal.Quotient.mk K x ∈ N
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact N.zero_mem
    have hk_lt : k < d := by
      by_contra hge
      have hdk : d ≤ k := by omega
      obtain ⟨X', Y', W', hne⟩ := razmyslovC_ne_zero_of_ge hd_pos hdk
      haveI : (core M).IsTwoSided := core_2s M
      let qM : A →ₐ[ℂ] (A ⧸ core M) :=
        { Ideal.Quotient.mk (core M) with commutes' := fun _ => rfl }
      let ψ : A →ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ := eM.toAlgHom.comp qM
      have hψ_surj : Function.Surjective ψ := eM.surjective.comp Ideal.Quotient.mk_surjective
      choose X hX using fun j => hψ_surj (X' j)
      choose Y hY using fun j => hψ_surj (Y' j)
      obtain ⟨W, hW⟩ := hψ_surj W'
      have hval : ψ (razmyslovC d X Y W) = razmyslovC d X' Y' W' := by
        rw [razmyslovC_algMap ψ]
        have hX' : ψ ∘ X = X' := funext hX
        have hY' : ψ ∘ Y = Y' := funext hY
        rw [hX', hY', hW]
      have h0 : ψ (razmyslovC d X Y W) = 0 := by
        have hmem : razmyslovC d X Y W ∈ core M := hK_core (hL_K ⟨(X, Y, W), rfl⟩)
        change eM (Ideal.Quotient.mk (core M) (razmyslovC d X Y W)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      exact hne (hval.symm.trans h0)
    exact ⟨k, by omega, ⟨eTot⟩⟩
  have hfin_Qbar : Module.Finite ℂ Qbar :=
    ih Qbar hss_Qbar hDZ_Qbar hdeg_Qbar
  have hfin_Q : Module.Finite ℂ Q :=
    hLeaf3 Q hfin_Qbar hDZ_Q
  have hK_fg : K.FG := h91 A hDZ K hK_closed hfin_Q
  have hK_dense : (K : Set A) ⊆ closure (Ideal.span L_d : Set A) := by
    change (K : Set A) ⊆ closure (K₀ : Set A)
    rw [Submodule.topologicalClosure_coe]
  obtain ⟨F, hFL, hKF⟩ := hPerturb A K hK_closed hK_fg L_d hL_K hK_dense
  let s := F.card
  let c : Fin s → A := fun i => (F.equivFin.symm i : A)
  have hc_L : ∀ i : Fin s, c i ∈ L_d := fun i => hFL (F.equivFin.symm i).2
  choose pXYW hc_eq using hc_L
  let X : Fin s → Fin (d * d) → A := fun i => (pXYW i).1
  let Y : Fin s → Fin (d * d) → A := fun i => (pXYW i).2.1
  let W : Fin s → A := fun i => (pXYW i).2.2
  have hc_raz : ∀ i, c i = razmyslovC d (X i) (Y i) (W i) := fun i => (hc_eq i).symm
  have hc_Z : ∀ i, c i ∈ Z := fun i => by rw [hc_raz i]; exact hC_cent _ _ _
  let cZ : Fin s → Z := fun i => ⟨c i, hc_Z i⟩
  have hK_span_c : K = Ideal.span (Set.range c) := by
    have hrange : Set.range c = (F : Set A) := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (F.equivFin.symm i).2
      · intro ha; exact ⟨F.equivFin ⟨a, ha⟩, by simp [c]⟩
    rw [hrange, hKF]
  have hK_exists_rep : ∀ k ∈ K, ∃ a : Fin s → A, ∑ i : Fin s, a i * c i = k := by
    intro k hk
    rw [hK_span_c] at hk
    change k ∈ Submodule.span A (Set.range c) at hk
    rw [Submodule.mem_span_range_iff_exists_fun] at hk
    simpa [smul_eq_mul] using hk
  let T : Fin s → A → Z := fun i a =>
    ⟨((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a, hT_cent _ _ _ _⟩
  have hT_K : ∀ i a, (T i a : A) ∈ K := fun i a => by
    change ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a ∈ K
    rw [Algebra.smul_def, univTrace_def]
    refine K.mul_mem_left _ (K.sum_mem fun j _ => hL_K ⟨(_, Y i, W i), rfl⟩)
  have hT_one : ∀ i, (T i 1 : A) = c i := fun i => by
    change ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) 1 = c i
    rw [univTrace_one, ← hc_raz i, smul_smul]
    have h1 : (d * d : ℂ)⁻¹ * ((d * d : ℕ) : ℂ) = 1 := by push_cast; field_simp [hd_ne]
    rw [h1, one_smul]
  have hT_Z : ∀ i (z : Z) (a : A), T i ((z : A) * a) = z * T i a := fun i z a => by
    apply Subtype.ext
    change ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) ((z : A) * a) =
      (z : A) * (((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a)
    rw [univTrace_mul_central _ _ _ _ _ _ (fun x => z.2.comm x), ← Algebra.mul_smul_comm]
  have hT_add : ∀ i (a b : A), T i (a + b) = T i a + T i b := fun i a b => by
    apply Subtype.ext
    change ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) (a + b) =
      ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a +
      ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) b
    rw [univTrace_add, smul_add]
  have hT_smul : ∀ i (μ : ℂ) (a : A), T i (μ • a) = μ • T i a := fun i μ a => by
    apply Subtype.ext
    change ((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) (μ • a) =
      μ • (((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a)
    rw [univTrace_smul, smul_comm]
  have hT_trace_eq : ∀ (M : AllM) (a : Fin s → A),
      φM M ((∑ i : Fin s, T i (a i) : Z) : A) =
        φM M ((∑ i : Fin s, T i (a i) : Z) : A) := fun _ _ => rfl
  have hT_eval_lt : ∀ (M : AllM), kM M < d → ∀ i a, φM M (T i a : A) = 0 := fun M hlt i a => by
    change φM M (((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a) = 0
    rw [map_smul, univTrace_algMap (φM M)]
    have h0 : univTrace d (φM M ∘ X i) (φM M ∘ Y i) (φM M (W i)) (φM M a) = 0 := by
      rw [univTrace_def]
      exact Finset.sum_eq_zero fun j _ => razmyslovC_eq_zero_of_lt hlt _ _ _
    rw [h0, smul_zero]
  have hT_eval_d : ∀ (M : AllM) (heq : kM M = d) (i : Fin s) (a : A),
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq) (φM M (T i a : A)) =
        ((d : ℂ)⁻¹ * Matrix.trace (Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq) (φM M (a * c i)))) •
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro M heq i a
    let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
    let φd : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := eCast.toAlgHom.comp (φM M)
    have hcent : ∀ X, φd (c i) * X = X * φd (c i) := fun X => by
      obtain ⟨x, rfl⟩ := (eCast.surjective.comp (hφ_surj M)) X
      change φd (c i) * φd x = φd x * φd (c i)
      rw [← map_mul, ← map_mul, (hc_Z i).comm x]
    obtain ⟨μ, hμ⟩ := _l0 hd_pos (φd (c i)) hcent
    change φd (T i a : A) = _
    have h1 : φd (T i a : A) =
        ((d * d : ℂ)⁻¹ * ((d : ℂ) * Matrix.trace (φd a)) * μ) •
          (1 : Matrix (Fin d) (Fin d) ℂ) := by
      change φd (((d * d : ℂ)⁻¹) • univTrace d (X i) (Y i) (W i) a) = _
      rw [map_smul, univTrace_algMap φd, univTrace_matrix_eq, ← razmyslovC_algMap φd,
        ← hc_raz i, hμ, smul_smul, smul_smul]
    have h2 : Matrix.trace (φd (a * c i)) = Matrix.trace (φd a) * μ := by
      rw [map_mul, hμ, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
    change _ = ((d : ℂ)⁻¹ * Matrix.trace (φd (a * c i))) • (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [h1, h2]
    congr 1
    field_simp [hd_ne]
  have hE₀_wd : ∀ a a' : Fin s → A, (∑ i, a i * c i) = (∑ i, a' i * c i) →
      ∑ i, T i (a i) = ∑ i, T i (a' i) := by
    intro a a' hsum
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply hφ_inj
    intro M
    rw [map_sub, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · simp [hT_eval_lt M hlt]
    · let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
      apply eCast.injective
      rw [map_zero, map_sub, map_sum, map_sum]
      dsimp only [eCast]
      simp_rw [hT_eval_d M heq]
      rw [← Finset.sum_smul, ← Finset.sum_smul]
      have hL : (∑ i : Fin s, (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (a i * c i)))) =
          (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (∑ i, a i * c i))) := by
        rw [← Finset.mul_sum, map_sum, map_sum, Matrix.trace_sum]
      have hR : (∑ i : Fin s, (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (a' i * c i)))) =
          (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (∑ i, a' i * c i))) := by
        rw [← Finset.mul_sum, map_sum, map_sum, Matrix.trace_sum]
      rw [hL, hR, hsum, sub_self]
  let E₀ : ∀ k ∈ K, Z := fun k hk =>
    let a := Classical.choose (hK_exists_rep k hk)
    ∑ i : Fin s, T i (a i)
  have hE₀_eq : ∀ (k : A) (hk : k ∈ K) (a : Fin s → A),
      ∑ i, a i * c i = k → E₀ k hk = ∑ i, T i (a i) := fun k hk a ha =>
    hE₀_wd _ a ((Classical.choose_spec (hK_exists_rep k hk)).trans ha.symm)
  have hE₀_on_KZ : ∀ z : Z, (hz : (z : A) ∈ K) → E₀ (z : A) hz = z := by
    intro z hz
    obtain ⟨a, ha⟩ := hK_exists_rep (z : A) hz
    rw [hE₀_eq (z : A) hz a ha]
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply hφ_inj
    intro M
    rw [map_sub, AddSubmonoidClass.coe_finsetSum, map_sum]
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · have hK_core : K ≤ core M.1 := by
        have hK₀_core : K₀ ≤ core M.1 := by
          rw [Ideal.span_le]
          rintro _ ⟨⟨X', Y', W'⟩, rfl⟩
          change razmyslovC d X' Y' W' ∈ core M.1
          rw [← hφ_ker M, razmyslovC_algMap (φM M)]
          exact razmyslovC_eq_zero_of_lt hlt _ _ _
        exact closure_minimal (fun x hx => hK₀_core hx) (isClosed_core_of_isMaximal M.1 M.2)
      have hz0 : φM M (z : A) = 0 := (hφ_ker M (z : A)).mpr (hK_core hz)
      simp [hT_eval_lt M hlt, hz0]
    · let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
      let φd : A →ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ := eCast.toAlgHom.comp (φM M)
      have hcent : ∀ X, φd (z : A) * X = X * φd (z : A) := fun X => by
        obtain ⟨x, rfl⟩ := (eCast.surjective.comp (hφ_surj M)) X
        change φd (z : A) * φd x = φd x * φd (z : A)
        rw [← map_mul, ← map_mul, z.2.comm x]
      obtain ⟨μ, hμ⟩ := _l0 hd_pos (φd (z : A)) hcent
      apply eCast.injective
      rw [map_zero, map_sub, map_sum]
      dsimp only [eCast]
      simp_rw [hT_eval_d M heq]
      rw [← Finset.sum_smul]
      have hsum_tr : (∑ i : Fin s, (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (a i * c i)))) =
          (d : ℂ)⁻¹ * Matrix.trace (φd (z : A)) := by
        rw [← Finset.mul_sum]
        congr 1
        change ∑ i : Fin s, Matrix.trace (φd (a i * c i)) = Matrix.trace (φd (z : A))
        rw [← Matrix.trace_sum, ← map_sum, ha]
      have htr1 : (d : ℂ)⁻¹ * Matrix.trace (φd (z : A)) = μ := by
        rw [hμ, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        field_simp [hd_ne]
      rw [hsum_tr, htr1]
      change μ • (1 : Matrix (Fin d) (Fin d) ℂ) - φd (z : A) = 0
      rw [hμ, sub_self]
  have hT_on_K : ∀ (i : Fin s) (k : A) (hk : k ∈ K), T i k = E₀ k hk * cZ i := by
    intro i k hk
    apply Subtype.ext
    rw [← sub_eq_zero]
    apply hφ_inj
    intro M
    rw [map_sub, Subalgebra.coe_mul, map_mul]
    rcases lt_or_eq_of_le (hkM_le M) with hlt | heq
    · have hc0 : φM M (c i) = 0 := by
        rw [hc_raz i, razmyslovC_algMap (φM M)]
        exact razmyslovC_eq_zero_of_lt hlt _ _ _
      rw [hT_eval_lt M hlt, hc0, mul_zero, sub_self]
    · obtain ⟨a, ha⟩ := hK_exists_rep k hk
      rw [hE₀_eq k hk a ha]
      let eCast : Matrix (Fin (kM M)) (Fin (kM M)) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        Matrix.reindexAlgEquiv ℂ ℂ (finCongr heq)
      apply eCast.injective
      rw [map_zero, map_sub, hT_eval_d M heq, map_mul, map_mul, map_mul,
        AddSubmonoidClass.coe_finsetSum, map_sum, map_sum]
      dsimp only [eCast]
      simp_rw [hT_eval_d M heq]
      rw [← Finset.sum_smul]
      have hsum_tr : (∑ j : Fin s, (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M (a j * c j)))) =
          (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M k)) := by
        rw [← Finset.mul_sum, ← Matrix.trace_sum, ← map_sum, ← map_sum, ha]
      rw [hsum_tr]
      have hcent : ∀ X, eCast (φM M (c i)) * X = X * eCast (φM M (c i)) := fun X => by
        obtain ⟨x, rfl⟩ := (eCast.surjective.comp (hφ_surj M)) X
        change eCast (φM M (c i)) * eCast (φM M x) = eCast (φM M x) * eCast (φM M (c i))
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (hc_Z i).comm x]
      obtain ⟨μ, hμ⟩ := _l0 hd_pos (eCast (φM M (c i))) hcent
      have htr_kc : Matrix.trace (eCast (φM M k) * eCast (φM M (c i))) =
          Matrix.trace (eCast (φM M k)) * μ := by
        rw [hμ, mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
      rw [htr_kc, hμ, smul_mul_smul_comm, one_mul]
      have hscal : (d : ℂ)⁻¹ * (Matrix.trace (eCast (φM M k)) * μ) =
          (d : ℂ)⁻¹ * Matrix.trace (eCast (φM M k)) * μ := by ring
      rw [hscal, sub_self]
  have hZ_max_fg : ∀ 𝔪 : Ideal Z, 𝔪.IsMaximal → 𝔪.FG :=
    sd_center_max_fg razmyslovC univTrace razmyslovC_map razmyslovC_eq_zero_of_lt
      razmyslovC_linearIndependent univTrace_def univTrace_map univTrace_matrix_eq
      h91 hPerturb A hDZ core core_le le_core_of_isTwoSided
      d hd2 kM hkM_pos hkM_le φM hφ_surj hφ_ker hφ_inj
      K hL_K hfin_Q s X Y W c hc_raz hc_Z hK_exists_rep T (fun _ _ => rfl) hT_K hT_one hT_Z hT_add hT_smul
      E₀ hE₀_eq hE₀_on_KZ hT_on_K
  exact _l51 razmyslovC univTrace razmyslovC_map razmyslovC_eq_zero_of_lt
    razmyslovC_linearIndependent univTrace_def univTrace_map univTrace_matrix_eq
    hCommDZ A core core_2s core_le le_core_of_isTwoSided
    d hd2 kM hkM_pos hkM_le φM hφ_surj hφ_ker
    hφ_inj K hfin_Q s X Y W c hc_raz hc_Z hK_exists_rep T (fun _ _ => rfl) hT_one hT_Z hT_add hT_smul
    hZ_max_fg
theorem theorem_S_d
    (hLeaf3 : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      Module.Finite ℂ (B ⧸ Ring.jacobson B) → (∀ M : Ideal B, M.IsMaximal → M.FG) → Module.Finite ℂ B)
    (hCommDZ : ∀ (Z : Type) [NormedCommRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z],
      (∀ M : Ideal Z, M.IsMaximal → M.FG) → Module.Finite ℂ Z)
    (h91 : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      (∀ M : Ideal B, M.IsMaximal → M.FG) → ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hPerturb : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      ∀ (S : Ideal B), IsClosed (S : Set B) → S.FG → ∀ (L : Set B), L ⊆ (S : Set B) →
        (S : Set B) ⊆ closure (Ideal.span L : Set B) → ∃ F : Finset B, (F : Set B) ⊆ L ∧ S = Ideal.span (F : Set B))
    (d : ℕ)
    (C : Type) [NormedRing C] [NormedAlgebra ℂ C] [CompleteSpace C]
    (hssC : Ring.jacobson C = ⊥)
    (hDZC : ∀ M : Ideal C, M.IsMaximal → M.FG)
    (hdegC : ∀ (M Q : Ideal C), M.IsMaximal → [Q.IsTwoSided] →
      (∀ a : C, a ∈ Q ↔ ∀ x : C, a * x ∈ M) →
      ∃ k : ℕ, k ≤ d ∧ Nonempty ((C ⧸ Q) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) :
    Module.Finite ℂ C := by
  obtain ⟨razmyslovC, univTrace, razmyslovC_map, razmyslovC_eq_zero_of_lt, razmyslovC_ne_zero_of_ge,
    razmyslovC_matrix_is_scalar, razmyslovC_linearIndependent, univTrace_def, univTrace_map,
    univTrace_one, univTrace_mul_central, univTrace_add, univTrace_smul, univTrace_matrix_eq⟩ :=
    R2R.razmyslov_package
  let core : ∀ {B : Type} [Ring B], Ideal B → Ideal B := fun {B} _ M =>
    { carrier := { a : B | ∀ x : B, a * x ∈ M }
      zero_mem' := fun x => by simp [M.zero_mem]
      add_mem' := fun ha hb x => by
        change (_ + _) * x ∈ M
        rw [add_mul]
        exact M.add_mem (ha x) (hb x)
      smul_mem' := fun r {a} ha x => by
        rw [smul_eq_mul, mul_assoc]
        exact M.mul_mem_left r (ha x) }
  have core_2s : ∀ {B : Type} [Ring B] (M : Ideal B), (core M).IsTwoSided := fun M =>
    ⟨fun {a} b ha x => by rw [mul_assoc]; exact ha (b * x)⟩
  have core_le : ∀ {B : Type} [Ring B] (M : Ideal B), core M ≤ M :=
    fun M a ha => by simpa using ha 1
  have le_core_of_isTwoSided : ∀ {B : Type} [Ring B] {I M : Ideal B}, [I.IsTwoSided] → I ≤ M → I ≤ core M :=
    fun hIM _ ha x => hIM (Ideal.mul_mem_right x _ ha)
  have core_spec : ∀ {B : Type} [Ring B] (M : Ideal B) (a : B), a ∈ core M ↔ ∀ x : B, a * x ∈ M :=
    fun _ _ => Iff.rfl
  have ring_jacobson_eq_iInf_core : ∀ {B : Type} [Ring B],
      Ring.jacobson B = ⨅ (M : Ideal B) (_ : M.IsMaximal), core M := by
    intro B _
    refine le_antisymm ?_ ?_
    · rw [le_iInf₂_iff]
      intro M hM
      have : M.IsMaximal := hM
      exact le_core_of_isTwoSided (Ring.jacobson_le_of_isMaximal M)
    · intro a ha
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro M hM
      exact core_le M ((Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp ha) M)) hM)
  have isClosed_core_of_isMaximal : ∀ {B : Type} [NormedRing B] [CompleteSpace B]
      (M : Ideal B), M.IsMaximal → IsClosed (core M : Set B) :=
    fun M hM => R2Bridge.isClosed_of_core_eq M (core M) hM (fun _ => Iff.rfl)
  suffices hgoal : ∀ (d' : ℕ) (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      Ring.jacobson A = ⊥ → (∀ M : Ideal A, M.IsMaximal → M.FG) →
      (∀ M : Ideal A, M.IsMaximal →
        ∃ k : ℕ, k ≤ d' ∧ Nonempty ((A ⧸ core M) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
      Module.Finite ℂ A by
    exact hgoal d C hssC hDZC fun M hM => @hdegC M (core M) hM (core_2s M) (fun _ => Iff.rfl)
  intro d'
  induction d' with
  | zero =>
    intro A _ _ _ hss hDZ hdeg
    exact theorem_S_d_base hCommDZ core core_2s core_le ring_jacobson_eq_iInf_core 0 (by omega) A hss hDZ hdeg
  | succ k ih =>
    intro A _ _ _ hss hDZ hdeg
    cases k with
    | zero =>
      exact theorem_S_d_base hCommDZ core core_2s core_le ring_jacobson_eq_iInf_core 1 (by omega) A hss hDZ hdeg
    | succ d'' =>
      exact theorem_S_d_step razmyslovC univTrace razmyslovC_map razmyslovC_eq_zero_of_lt
        razmyslovC_ne_zero_of_ge razmyslovC_matrix_is_scalar razmyslovC_linearIndependent
        univTrace_def univTrace_map univTrace_one univTrace_mul_central univTrace_add
        univTrace_smul univTrace_matrix_eq core core_2s core_le le_core_of_isTwoSided
        core_spec ring_jacobson_eq_iInf_core isClosed_core_of_isMaximal
        hLeaf3 hCommDZ h91 hPerturb d'' ih A hss hDZ hdeg
end TheoremSd
namespace R3ModA
open Topology Metric
private lemma _l19 {B : Type} [Ring B] (a : B) :
    (Ideal.span (Set.range (fun uv : B × B => uv.1 * a * uv.2))).IsTwoSided :=
  ⟨fun {q} b hq => by
    change q ∈ Submodule.span B _ at hq
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hz
      rw [mul_assoc (u * a) v b]
      exact Ideal.subset_span ⟨(u, v * b), rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      change (r * x) * b ∈ Ideal.span (Set.range (fun uv : B × B => uv.1 * a * uv.2))
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ r hx⟩
private lemma _l1 {A : Type*} [NormedRing A]
    (U : Ideal A) (hU2 : U.IsTwoSided) : Ideal.IsTwoSided (U.topologicalClosure : Ideal A) :=
  ⟨fun {a} b ha => by
    change a ∈ closure (U : Set A) at ha
    change a * b ∈ closure (U : Set A)
    have hcont : Continuous (fun x : A => x * b) := continuous_mul_const b
    have himg : (fun x : A => x * b) '' (U : Set A) ⊆ (U : Set A) := by
      rintro _ ⟨x, hx, rfl⟩
      have : U.IsTwoSided := hU2
      exact U.mul_mem_right b hx
    exact (image_closure_subset_closure_image hcont).trans
      (closure_minimal (himg.trans subset_closure) isClosed_closure) ⟨a, ha, rfl⟩⟩
private lemma _l27 {B : Type*} [Ring B] (hss : Ring.jacobson B = ⊥)
    {x : B} (hx : ∀ y : B, (y * x) * (y * x) = 0) : x = 0 := by
  have hxJ : x ∈ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * x, ?_⟩
    rw [Submodule.mem_bot]
    calc (1 - y * x) * y * x + (1 - y * x) - 1
        = (1 - y * x) * (y * x) + (1 - y * x) - 1 := by rw [mul_assoc]
      _ = (y * x - (y * x) * (y * x)) + (1 - y * x) - 1 := by rw [sub_mul, one_mul]
      _ = -((y * x) * (y * x)) := by abel
      _ = 0 := by simp [hx y]
  rwa [hss, Submodule.mem_bot] at hxJ
theorem prime_of_just_infinite_semisimple {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B) (hss : Ring.jacobson B = ⊥)
    (hjust : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) :
    ∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0 := by
  intro a b hab
  by_contra hne
  push Not at hne
  obtain ⟨ha0, hb0⟩ := hne
  let I₀ : Ideal B := Ideal.span (Set.range (fun uv : B × B => uv.1 * a * uv.2))
  let J₀ : Ideal B := Ideal.span (Set.range (fun uv : B × B => uv.1 * b * uv.2))
  have hI₀2 : I₀.IsTwoSided := _l19 a
  have hJ₀2 : J₀.IsTwoSided := _l19 b
  let I : Ideal B := I₀.topologicalClosure
  let J : Ideal B := J₀.topologicalClosure
  have hI_cl : IsClosed (I : Set B) := I₀.isClosed_topologicalClosure
  have hJ_cl : IsClosed (J : Set B) := J₀.isClosed_topologicalClosure
  have hI2 : I.IsTwoSided := _l1 I₀ hI₀2
  have hJ2 : J.IsTwoSided := _l1 J₀ hJ₀2
  have haI : a ∈ I := I₀.le_topologicalClosure (Ideal.subset_span ⟨(1, 1), by simp⟩)
  have hbJ : b ∈ J := J₀.le_topologicalClosure (Ideal.subset_span ⟨(1, 1), by simp⟩)
  have hI_ne : I ≠ ⊥ := fun h => ha0 (by rwa [h, Submodule.mem_bot] at haI)
  have hJ_ne : J ≠ ⊥ := fun h => hb0 (by rwa [h, Submodule.mem_bot] at hbJ)
  have hfinI : Module.Finite ℂ (B ⧸ I) := hjust I hI2 hI_cl hI_ne
  have hfinJ : Module.Finite ℂ (B ⧸ J) := hjust J hJ2 hJ_cl hJ_ne
  have hIJ0 : ∀ x₀ ∈ I₀, ∀ y₀ ∈ J₀, x₀ * y₀ = 0 := by
    intro x₀ hx₀
    change x₀ ∈ Submodule.span B _ at hx₀
    induction hx₀ using Submodule.span_induction with
    | mem z₁ hz₁ =>
      obtain ⟨⟨u₁, v₁⟩, rfl⟩ := hz₁
      intro y₀ hy₀
      change y₀ ∈ Submodule.span B _ at hy₀
      have hright : ∀ w : B, (u₁ * a * w) * y₀ = 0 := by
        induction hy₀ using Submodule.span_induction with
        | mem z₂ hz₂ =>
          intro w
          obtain ⟨⟨u₂, v₂⟩, rfl⟩ := hz₂
          calc (u₁ * a * w) * (u₂ * b * v₂)
              = u₁ * (a * (w * u₂) * b) * v₂ := by simp only [mul_assoc]
            _ = u₁ * 0 * v₂ := by rw [hab (w * u₂)]
            _ = 0 := by simp
        | zero => intro w; exact mul_zero _
        | add y₁ y₂ _ _ hy₁ hy₂ => intro w; rw [mul_add, hy₁ w, hy₂ w, add_zero]
        | smul r y _ hy =>
          intro w
          change (u₁ * a * w) * (r * y) = 0
          calc (u₁ * a * w) * (r * y)
              = (u₁ * a * (w * r)) * y := by simp only [mul_assoc]
            _ = 0 := hy (w * r)
      exact hright v₁
    | zero => intro _ _; exact zero_mul _
    | add x₁ x₂ _ _ hx₁ hx₂ => intro y₀ hy₀; rw [add_mul, hx₁ y₀ hy₀, hx₂ y₀ hy₀, add_zero]
    | smul r x _ hx =>
      intro y₀ hy₀
      change (r * x) * y₀ = 0
      rw [mul_assoc, hx y₀ hy₀, mul_zero]
  have hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y = 0 := by
    intro x hx y hy
    have h1 : ∀ x₀ ∈ I₀, x₀ * y = 0 := fun x₀ hx₀ => by
      have hcl : IsClosed { z : B | x₀ * z = 0 } :=
        isClosed_singleton.preimage (continuous_const_mul x₀)
      exact (closure_minimal (fun z hz => hIJ0 x₀ hx₀ z hz) hcl) hy
    have hcl2 : IsClosed { z : B | z * y = 0 } :=
      isClosed_singleton.preimage (continuous_mul_const y)
    exact (closure_minimal h1 hcl2) hx
  have hIJ_bot : I ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine _l27 hss (fun y => ?_)
    have hyx : y * x ∈ J := J.mul_mem_left y hx.2
    calc (y * x) * (y * x)
        = y * (x * (y * x)) := by rw [mul_assoc]
      _ = y * 0 := by rw [hIJ x hx.1 (y * x) hyx]
      _ = 0 := mul_zero y
  let Iℂ : Submodule ℂ B := I.restrictScalars ℂ
  let Jℂ : Submodule ℂ B := J.restrictScalars ℂ
  have hfinIℂ : Module.Finite ℂ (B ⧸ Iℂ) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm
  have hfinJℂ : Module.Finite ℂ (B ⧸ Jℂ) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm
  let Φ : B →ₗ[ℂ] (B ⧸ Iℂ) × (B ⧸ Jℂ) :=
    (Iℂ.mkQ).prod (Jℂ.mkQ)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Prod.ext_iff.mp hx
    have hxI : x ∈ I := by
      change Iℂ.mkQ x = 0 at hx1
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx1
    have hxJ : x ∈ J := by
      change Jℂ.mkQ x = 0 at hx2
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx2
    have hxIJ : x ∈ I ⊓ J := ⟨hxI, hxJ⟩
    rwa [hIJ_bot, Submodule.mem_bot] at hxIJ
  exact hinf (Module.Finite.of_injective Φ hΦ_inj)
theorem no_minimal_idempotent_of_just_infinite_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (hprime : ∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0)
    (hjust : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hPerturb : ∀ (S : Ideal B), IsClosed (S : Set B) → S.FG → ∀ (L : Set B), L ⊆ (S : Set B) →
      (S : Set B) ⊆ closure (Ideal.span L : Set B) → ∃ F : Finset B, (F : Set B) ⊆ L ∧ S = Ideal.span (F : Set B)) :
    ∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0 := by
  intro p hp hmin
  have _ := hp
  by_contra hp0
  let L : Set B := Set.range (fun uv : B × B => uv.1 * p * uv.2)
  let K₀ : Ideal B := Ideal.span L
  have hK₀2 : K₀.IsTwoSided := _l19 p
  let K : Ideal B := K₀.topologicalClosure
  have hK_cl : IsClosed (K : Set B) := K₀.isClosed_topologicalClosure
  have hK2 : K.IsTwoSided := _l1 K₀ hK₀2
  have hpK : p ∈ K := K₀.le_topologicalClosure (Ideal.subset_span ⟨(1, 1), by simp⟩)
  have hK_ne : K ≠ ⊥ := fun h => hp0 (by rwa [h, Submodule.mem_bot] at hpK)
  have hfinQK : Module.Finite ℂ (B ⧸ K) := hjust K hK2 hK_cl hK_ne
  have hK_fg : K.FG := h91 K hK_cl hfinQK
  have hL_sub : L ⊆ (K : Set B) := fun z hz => K₀.le_topologicalClosure (Ideal.subset_span hz)
  have hK_dense : (K : Set B) ⊆ closure (Ideal.span L : Set B) := by
    rw [Submodule.topologicalClosure_coe]
  obtain ⟨F, hFL, hKF⟩ := hPerturb K hK_cl hK_fg L hL_sub hK_dense
  have hF_rep : ∀ y : F, ∃ uv : B × B, uv.1 * p * uv.2 = (y : B) := fun y => hFL y.2
  choose uv huv using hF_rep
  let W : Submodule ℂ B := Submodule.span ℂ (Set.range (fun y : F => p * (uv y).2))
  have hW_fin : Module.Finite ℂ W :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hpK_sub : ∀ k ∈ K, p * k ∈ W := by
    intro k hk
    have hkF : k ∈ (Ideal.span (F : Set B) : Submodule B B) := hKF ▸ hk
    rw [Submodule.mem_span_finset] at hkF
    obtain ⟨f, _, hfk⟩ := hkF
    rw [← hfk]
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Submodule.sum_mem W fun y hy => ?_
    obtain ⟨c, hc⟩ := hmin (f y * (uv ⟨y, hy⟩).1)
    have hmul : p * (f y * y) = c • (p * (uv ⟨y, hy⟩).2) := by
      calc p * (f y * y)
          = p * (f y * ((uv ⟨y, hy⟩).1 * p * (uv ⟨y, hy⟩).2)) := by rw [huv ⟨y, hy⟩]
        _ = (p * (f y * (uv ⟨y, hy⟩).1) * p) * (uv ⟨y, hy⟩).2 := by simp only [mul_assoc]
        _ = (c • p) * (uv ⟨y, hy⟩).2 := by rw [hc]
        _ = c • (p * (uv ⟨y, hy⟩).2) := by rw [Algebra.smul_mul_assoc]
    rw [hmul]
    exact Submodule.smul_mem W c (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
  let Kℂ : Submodule ℂ B := K.restrictScalars ℂ
  have hfinKℂ : Module.Finite ℂ (B ⧸ Kℂ) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ K).symm
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℂ) (M := B ⧸ Kℂ)
  let w : Fin n → B := fun i => (v i).out
  have hw_mk : ∀ i : Fin n, Kℂ.mkQ (w i) = v i := fun i => Quotient.out_eq (v i)
  let U : Submodule ℂ B := Submodule.span ℂ (Set.range (fun i : Fin n => p * w i))
  let pB : Submodule ℂ B := LinearMap.range (LinearMap.mulLeft ℂ p)
  have hpB_le : pB ≤ U ⊔ W := by
    rintro _ ⟨b, rfl⟩
    have hb_top : Kℂ.mkQ b ∈ Submodule.span ℂ (Set.range v) := hv ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hb_top
    obtain ⟨c, hc⟩ := hb_top
    have hmk : Kℂ.mkQ (b - ∑ i, c i • w i) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hw_mk, hc, sub_self]
    have hdiffK : b - ∑ i, c i • w i ∈ K := by
      change b - ∑ i, c i • w i ∈ Kℂ
      rwa [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    have h1 : p * (∑ i, c i • w i) ∈ U := by
      rw [Finset.mul_sum]
      refine Submodule.sum_mem U fun i _ => ?_
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem U (c i) (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : p * (b - ∑ i, c i • w i) ∈ W := hpK_sub _ hdiffK
    have heq : p * b = p * (∑ i, c i • w i) + p * (b - ∑ i, c i • w i) := by
      rw [← mul_add, add_sub_cancel]
    change p * b ∈ U ⊔ W
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have hUW_eq : U ⊔ W = Submodule.span ℂ
      (Set.range (fun i : Fin n => p * w i) ∪ Set.range (fun y : F => p * (uv y).2)) :=
    (Submodule.span_union _ _).symm
  have hUW_fin : Module.Finite ℂ ↥(U ⊔ W) := by
    rw [hUW_eq]
    exact Module.Finite.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
  have : Module.Finite ℂ ↥(U ⊔ W) := hUW_fin
  have hpB_fin : Module.Finite ℂ pB :=
    Module.Finite.of_injective (Submodule.inclusion hpB_le) (Submodule.inclusion_injective hpB_le)
  let Ψ : B →ₗ[ℂ] Module.End ℂ pB :=
    { toFun := fun b =>
        { toFun := fun ⟨y, hy⟩ => ⟨y * b, by
            obtain ⟨x, rfl⟩ := hy
            exact ⟨x * b, by simp [LinearMap.mulLeft, mul_assoc]⟩⟩
          map_add' := fun ⟨y₁, _⟩ ⟨y₂, _⟩ => by ext; exact add_mul y₁ y₂ b
          map_smul' := fun r ⟨y, _⟩ => by ext; exact Algebra.smul_mul_assoc r y b }
      map_add' := fun b₁ b₂ => by
        ext ⟨y, _⟩; exact mul_add y b₁ b₂
      map_smul' := fun r b => by
        ext ⟨y, _⟩; exact Algebra.mul_smul_comm r y b }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hpxb : ∀ x : B, p * x * b = 0 := fun x => by
      have h0 : Ψ b ⟨p * x, x, rfl⟩ = 0 := congrArg (fun f => f ⟨p * x, x, rfl⟩) hb
      exact congrArg Subtype.val h0
    exact (hprime p b hpxb).resolve_left hp0
  exact hinf (Module.Finite.of_injective Ψ hΨ_inj)
private lemma _l7 {A : Type}
    [NormedRing A] [CompleteSpace A] {x : A} (hx : ‖1 - x‖ < 1) :
    ∃ s : A, x * s = 1 ∧ s * x = 1 := by
  have hsum : Summable (fun n : ℕ => (1 - x) ^ n) :=
    summable_geometric_of_norm_lt_one hx
  let s := ∑' n : ℕ, (1 - x) ^ n
  have hleft : (1 - (1 - x)) * s = 1 := by
    have hs1 : (1 - x) * s = ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      rw [← hsum.tsum_mul_left]
      congr 1; funext n; rw [pow_succ']
    have hsplit : s = 1 + ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      simpa [pow_zero] using hsum.tsum_eq_zero_add
    calc (1 - (1 - x)) * s = s - (1 - x) * s := by rw [sub_mul, one_mul]
      _ = (1 + ∑' n : ℕ, (1 - x) ^ (n + 1)) - ∑' n : ℕ, (1 - x) ^ (n + 1) := by
          rw [hs1, ← hsplit]
      _ = 1 := add_sub_cancel_right 1 _
  have hright : s * (1 - (1 - x)) = 1 := by
    have hs1 : s * (1 - x) = ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      rw [← hsum.tsum_mul_right]
      congr 1; funext n; rw [pow_succ]
    have hsplit : s = 1 + ∑' n : ℕ, (1 - x) ^ (n + 1) := by
      simpa [pow_zero] using hsum.tsum_eq_zero_add
    calc s * (1 - (1 - x)) = s - s * (1 - x) := by rw [mul_sub, mul_one]
      _ = (1 + ∑' n : ℕ, (1 - x) ^ (n + 1)) - ∑' n : ℕ, (1 - x) ^ (n + 1) := by
          rw [hs1, ← hsplit]
      _ = 1 := add_sub_cancel_right 1 _
  rw [sub_sub_cancel] at hleft hright
  exact ⟨s, hleft, hright⟩
private lemma _l52 {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {p : B} (hp : p * p = p) (hp0 : p ≠ 0)
    (hdiv : ∀ z : B, p * z = z → z * p = z → z ≠ 0 →
      ∃ w : B, p * w = w ∧ w * p = w ∧ w * z = p) :
    ∀ x : B, ∃ c : ℂ, p * x * p = c • p := by
  let E := { x : B // p * x = x ∧ x * p = x }
  let : Zero E := ⟨⟨0, mul_zero p, zero_mul p⟩⟩
  let : One E := ⟨⟨p, hp, hp⟩⟩
  let : Add E := ⟨fun x y => ⟨x.1 + y.1, by rw [mul_add, x.2.1, y.2.1], by rw [add_mul, x.2.2, y.2.2]⟩⟩
  let : Neg E := ⟨fun x => ⟨-x.1, by rw [mul_neg, x.2.1], by rw [neg_mul, x.2.2]⟩⟩
  let : Sub E := ⟨fun x y => ⟨x.1 - y.1, by rw [mul_sub, x.2.1, y.2.1], by rw [sub_mul, x.2.2, y.2.2]⟩⟩
  let : Mul E := ⟨fun x y => ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩⟩
  let : AddCommGroup E :=
    { add_assoc := fun a b c => Subtype.ext (add_assoc _ _ _)
      zero_add := fun a => Subtype.ext (zero_add _)
      add_zero := fun a => Subtype.ext (add_zero _)
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a => Subtype.ext (neg_add_cancel _)
      add_comm := fun a b => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun a b => Subtype.ext (sub_eq_add_neg _ _) }
  let : Ring E :=
    { mul_assoc := fun a b c => Subtype.ext (mul_assoc _ _ _)
      one_mul := fun a => Subtype.ext a.2.1
      mul_one := fun a => Subtype.ext a.2.2
      zero_mul := fun a => Subtype.ext (zero_mul _)
      mul_zero := fun a => Subtype.ext (mul_zero _)
      left_distrib := fun a b c => Subtype.ext (mul_add _ _ _)
      right_distrib := fun a b c => Subtype.ext (add_mul _ _ _) }
  let : SMul ℂ E := ⟨fun c x => ⟨c • x.1, by rw [Algebra.mul_smul_comm, x.2.1],
    by rw [Algebra.smul_mul_assoc, x.2.2]⟩⟩
  let : Module ℂ E :=
    { one_smul := fun a => Subtype.ext (one_smul _ _)
      mul_smul := fun c d a => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun c => Subtype.ext (smul_zero _)
      smul_add := fun c a b => Subtype.ext (smul_add _ _ _)
      add_smul := fun c d a => Subtype.ext (add_smul _ _ _)
      zero_smul := fun a => Subtype.ext (zero_smul _ _) }
  let : Algebra ℂ E :=
    { algebraMap :=
        { toFun := fun c => ⟨c • p, by rw [Algebra.mul_smul_comm, hp], by rw [Algebra.smul_mul_assoc, hp]⟩
          map_one' := Subtype.ext (one_smul _ _)
          map_mul' := fun c d => by
            apply Subtype.ext
            change (c * d) • p = (c • p) * (d • p)
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hp, mul_smul]
          map_zero' := Subtype.ext (zero_smul _ _)
          map_add' := fun c d => Subtype.ext (add_smul _ _ _) }
      commutes' := fun c x => by
        apply Subtype.ext
        change (c • p) * x.1 = x.1 * (c • p)
        rw [Algebra.smul_mul_assoc, x.2.1, Algebra.mul_smul_comm, x.2.2]
      smul_def' := fun c x => by
        apply Subtype.ext
        change c • x.1 = (c • p) * x.1
        rw [Algebra.smul_mul_assoc, x.2.1] }
  let : Norm E := ⟨fun x => ‖x.1‖⟩
  let : Dist E := ⟨fun x y => dist x.1 y.1⟩
  let : MetricSpace E := MetricSpace.induced Subtype.val Subtype.val_injective inferInstance
  let : NormedRing E :=
    { dist_eq := fun x y => by
        change dist x.1 y.1 = ‖(-x + y).1‖
        exact NormedRing.dist_eq x.1 y.1
      norm_mul_le := fun a b => NormedRing.norm_mul_le a.1 b.1 }
  let : NormedAlgebra ℂ E :=
    { norm_smul_le := fun c x => NormedAlgebra.norm_smul_le c x.1 }
  have hS_cl : IsClosed { x : B | p * x = x ∧ x * p = x } :=
    (isClosed_eq (continuous_const_mul p) continuous_id).inter
      (isClosed_eq (continuous_mul_const p) continuous_id)
  have hS_comp : CompleteSpace { x : B | p * x = x ∧ x * p = x } := hS_cl.completeSpace_coe
  let isoS : E ≃ᵢ { x : B | p * x = x ∧ x * p = x } :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  have : CompleteSpace E := isoS.symm.completeSpace_iff.mp hS_comp
  have : Nontrivial E := ⟨⟨1, 0, fun h => hp0 (congrArg Subtype.val h)⟩⟩
  have hE_leftinv : ∀ a : E, a ≠ 0 → ∃ w : E, w * a = 1 := fun a ha => by
    have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
    obtain ⟨w, hw1, hw2, hwmul⟩ := hdiv a.1 a.2.1 a.2.2 ha0
    exact ⟨⟨w, hw1, hw2⟩, Subtype.ext hwmul⟩
  have hE_unit : ∀ a : E, a ≠ 0 → IsUnit a := fun a ha => by
    obtain ⟨w, hwa⟩ := hE_leftinv a ha
    have hw0 : w ≠ 0 := fun h => one_ne_zero (by rw [← hwa, h, zero_mul])
    obtain ⟨w', hw'w⟩ := hE_leftinv w hw0
    have haw : a * w = 1 := by
      calc a * w = 1 * (a * w) := (one_mul _).symm
        _ = (w' * w) * (a * w) := by rw [hw'w]
        _ = w' * ((w * a) * w) := by simp only [mul_assoc]
        _ = w' * (1 * w) := by rw [hwa]
        _ = 1 := by rw [one_mul, hw'w]
    exact ⟨⟨a, w, haw, hwa⟩, rfl⟩
  intro x
  let z : E := ⟨p * x * p, by rw [← mul_assoc, ← mul_assoc, hp], by rw [mul_assoc, hp]⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty z
  refine ⟨c, ?_⟩
  rw [spectrum.mem_iff] at hc
  have hz_eq : algebraMap ℂ E c - z = 0 := by
    by_contra hne
    exact hc (hE_unit _ hne)
  have hval := congrArg Subtype.val (sub_eq_zero.mp hz_eq)
  exact hval.symm
theorem no_unbounded_LRAU_of_semisimple_zero_socle {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hss : Ring.jacobson B = ⊥)
    (hnosoc : ∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0)
    (hMaxClosed : ∀ M : Ideal B, M.IsMaximal → IsClosed (M : Set B))
    (M : Ideal B) (hM : M.IsMaximal) (F : Finset B) (hF : Ideal.span (F : Set B) = M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖ := by
  have _ := hss
  by_contra hno
  push Not at hno
  have h1M : (1 : B) ∉ M := hM.ne_top ∘ fun h => Ideal.eq_top_of_isUnit_mem M h isUnit_one
  by_cases hFne : F.Nonempty
  swap
  · have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
    have hMbot : M = ⊥ := by rw [← hF, hFe, Finset.coe_empty, Ideal.span_empty]
    have h10 : (1 : B) ≠ 0 := fun h => h1M (h ▸ M.zero_mem)
    have hdiv1 : ∀ z : B, 1 * z = z → z * 1 = z → z ≠ 0 →
        ∃ w : B, 1 * w = w ∧ w * 1 = w ∧ w * z = 1 := by
      intro z _ _ hz0
      have hzM : z ∉ M := by rwa [hMbot, Submodule.mem_bot]
      have hsup : M ⊔ Ideal.span ({z} : Set B) = ⊤ :=
        hM.1.2 _ (lt_of_le_of_ne le_sup_left fun heq =>
          hzM (heq ▸ (le_sup_right : Ideal.span ({z} : Set B) ≤ M ⊔ Ideal.span ({z} : Set B))
            (Ideal.subset_span (Set.mem_singleton z))))
      have h1mem : (1 : B) ∈ M ⊔ Ideal.span ({z} : Set B) := hsup ▸ Submodule.mem_top
      obtain ⟨m, hm, s, hs, hms⟩ := Submodule.mem_sup.mp h1mem
      rw [hMbot, Submodule.mem_bot] at hm
      rw [hm, zero_add] at hms
      obtain ⟨w, rfl⟩ := Submodule.mem_span_singleton.mp hs
      rw [smul_eq_mul] at hms
      exact ⟨w, one_mul w, mul_one w, hms⟩
    have hmin1 := _l52 (one_mul (1 : B)) h10 hdiv1
    exact h10 (hnosoc 1 (one_mul 1) hmin1)
  have hM_cl : IsClosed (M : Set B) := hMaxClosed M hM
  let Msub : Submodule ℂ B := M.restrictScalars ℂ
  have hMsub_comp : CompleteSpace Msub := hM_cl.completeSpace_coe
  have : CompleteSpace Msub := hMsub_comp
  have hF_om : ∃ (C₀ : ℝ), 0 < C₀ ∧
      ∀ x ∈ M, ∃ r : F → B, x = ∑ a : F, r a * (a : B) ∧ ∀ a : F, ‖r a‖ ≤ C₀ * ‖x‖ := by
    let Φ : (F → B) →L[ℂ] Msub :=
      { toFun := fun r => ⟨∑ a : F, r a * (a : B), M.sum_mem fun a _ =>
          M.mul_mem_left (r a) (hF ▸ Ideal.subset_span a.2)⟩
        map_add' := fun r₁ r₂ => by ext; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c r => by ext; simp [Finset.smul_sum]
        cont := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_finsetSum Finset.univ fun a _ => ?_
          exact (continuous_apply a).mul continuous_const }
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ Ideal.span (F : Set B) := hF ▸ (hx : x ∈ M)
      rw [Submodule.mem_span_finset] at hx'
      obtain ⟨f, _, hfx⟩ := hx'
      refine ⟨fun a => f a, ?_⟩
      ext
      change ∑ a : F, f a * (a : B) = x
      rw [← hfx]
      simp only [smul_eq_mul]
      exact Finset.sum_coe_sort F (fun a => f a * a)
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := ContinuousLinearMap.exists_preimage_norm_le Φ hΦ_surj
    refine ⟨C₀, hC₀_pos, fun x hx => ?_⟩
    obtain ⟨r, hr, hrnorm⟩ := hC₀ ⟨x, hx⟩
    exact ⟨r, (congrArg Subtype.val hr).symm, fun a => (norm_le_pi_norm r a).trans (hrnorm)⟩
  obtain ⟨C₀, hC₀_pos, hOMF⟩ := hF_om
  let δ : ℝ := (2 * C₀ * ((F.card : ℝ) + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨d, hdM, hd_approx⟩ := hno δ hδ_pos
  let Rd : Msub →L[ℂ] Msub :=
    { toFun := fun x => ⟨x.1 * d, M.mul_mem_left x.1 hdM⟩
      map_add' := fun x y => by ext; simp [add_mul]
      map_smul' := fun c x => by ext; simp
      cont := Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _ }
  have hnorm_sub : ‖(1 : Msub →L[ℂ] Msub) - Rd‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    obtain ⟨r, hxr, hr_norm⟩ := hOMF x.1 x.2
    have hdiff : ((1 - Rd) x).1 = ∑ a : F, r a * ((a : B) - (a : B) * d) := by
      change x.1 - x.1 * d = _
      conv_lhs => rw [hxr]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_sub, mul_assoc]
    change ‖((1 - Rd) x).1‖ ≤ 1 / 2 * ‖x.1‖
    rw [hdiff]
    calc ‖∑ a : F, r a * ((a : B) - (a : B) * d)‖
        ≤ ∑ a : F, ‖r a * ((a : B) - (a : B) * d)‖ := norm_sum_le _ _
      _ ≤ ∑ a : F, ‖r a‖ * ‖(a : B) - (a : B) * d‖ := Finset.sum_le_sum fun a _ => norm_mul_le _ _
      _ ≤ ∑ _a : F, (C₀ * ‖x.1‖) * δ := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact mul_le_mul (hr_norm a) (hd_approx a a.2).le (norm_nonneg _)
            (mul_nonneg hC₀_pos.le (norm_nonneg _))
      _ = (F.card : ℝ) * (C₀ * ‖x.1‖ * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 * ‖x.1‖ := by
          have hle : (F.card : ℝ) ≤ (F.card : ℝ) + 1 := by linarith
          have h1 : (F.card : ℝ) * C₀ * δ ≤ 1 / 2 := by
            have h2 : ((F.card : ℝ) + 1) * C₀ * δ = 1 / 2 := by
              dsimp [δ]
              have hpos1 : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
              field_simp [hC₀_pos.ne', hpos1.ne']
            nlinarith [mul_nonneg hC₀_pos.le hδ_pos.le]
          nlinarith [norm_nonneg x.1]
  have hlt1 : ‖(1 : Msub →L[ℂ] Msub) - Rd‖ < 1 := lt_of_le_of_lt hnorm_sub (by norm_num)
  obtain ⟨S, hRS, hSR⟩ := @_l7 (Msub →L[ℂ] Msub) _ _ Rd hlt1
  let uM : Msub := S ⟨d, hdM⟩
  have hud : uM.1 * d = d := by
    have h1 : Rd uM = ⟨d, hdM⟩ := by
      change (Rd * S) ⟨d, hdM⟩ = ⟨d, hdM⟩
      rw [hRS]; rfl
    exact congrArg Subtype.val h1
  have hfix : ∀ x ∈ M, x * uM.1 = x := fun x hx => by
    let y : Msub := ⟨x - x * uM.1, M.sub_mem hx (M.mul_mem_left x uM.2)⟩
    have hRy : Rd y = 0 := by
      ext
      change (x - x * uM.1) * d = 0
      rw [sub_mul, mul_assoc, hud, sub_self]
    have hy0 : y = 0 := by
      have h1 : S (Rd y) = y := by
        change (S * Rd) y = y
        rw [hSR]; rfl
      rw [hRy, map_zero] at h1
      exact h1.symm
    exact (sub_eq_zero.mp (congrArg Subtype.val hy0)).symm
  let p : B := 1 - uM.1
  have huu : uM.1 * uM.1 = uM.1 := hfix uM.1 uM.2
  have hp : p * p = p := by
    calc (1 - uM.1) * (1 - uM.1)
        = 1 - uM.1 - uM.1 + uM.1 * uM.1 := by noncomm_ring
      _ = 1 - uM.1 := by rw [huu]; abel
  have hp0 : p ≠ 0 := by
    intro h0
    have h1eq : (1 : B) = uM.1 := sub_eq_zero.mp h0
    exact h1M (h1eq ▸ uM.2)
  have hMp : ∀ m ∈ M, m * p = 0 := fun m hm => by
    change m * (1 - uM.1) = 0
    rw [mul_sub, mul_one, hfix m hm, sub_self]
  have hdivp : ∀ z : B, p * z = z → z * p = z → z ≠ 0 →
      ∃ w : B, p * w = w ∧ w * p = w ∧ w * z = p := by
    intro z hpz hzp hz0
    have hzM : z ∉ M := fun hzM => hz0 (by rw [← hzp, hMp z hzM])
    have hsup : M ⊔ Ideal.span ({z} : Set B) = ⊤ :=
      hM.1.2 _ (lt_of_le_of_ne le_sup_left fun heq =>
        hzM (heq ▸ (le_sup_right : Ideal.span ({z} : Set B) ≤ M ⊔ Ideal.span ({z} : Set B))
          (Ideal.subset_span (Set.mem_singleton z))))
    have h1mem : (1 : B) ∈ M ⊔ Ideal.span ({z} : Set B) := hsup ▸ Submodule.mem_top
    obtain ⟨m₀, hm₀, s, hs, hms⟩ := Submodule.mem_sup.mp h1mem
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [smul_eq_mul] at hms
    let w : B := p * y * p
    refine ⟨w, by rw [← mul_assoc, ← mul_assoc, hp], by rw [mul_assoc, hp], ?_⟩
    have hm₀p : p * m₀ * p = 0 := by rw [mul_assoc, hMp m₀ hm₀, mul_zero]
    calc w * z = p * y * (p * z) := by simp only [w, mul_assoc]
      _ = p * y * (z * p) := by rw [hpz, hzp]
      _ = p * (y * z) * p := by simp only [mul_assoc]
      _ = p * (1 - m₀) * p := by rw [← hms]; simp [add_sub_cancel_left]
      _ = p * 1 * p - p * m₀ * p := by noncomm_ring
      _ = p := by rw [hm₀p, sub_zero, mul_one, hp]
  exact hp0 (hnosoc p hp (_l52 hp hp0 hdivp))
end R3ModA
namespace R3ModB2
open Filter Topology
noncomputable section
private def E_peak (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (v : B) : Set ℂ :=
  { w ∈ spectrum ℂ v |
    (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
    ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
      ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
        (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
        Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }
private lemma _l24
    {B : Type} [NormedRing B] [CompleteSpace B]
    {M : Ideal B} (hM : M.IsMaximal) {m : B} (hm : m ∈ M) :
    (1 : ℝ) ≤ ‖(1 : B) - m‖ := by
  by_contra hlt
  push Not at hlt
  exact hM.ne_top (Ideal.eq_top_of_norm_lt_one M hm hlt)
private lemma _l25
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    {x : B} (hx : ¬ ∃ u : B, u * x = 1) :
    ∃ M : Ideal B, M.IsMaximal ∧ x ∈ M := by
  set I : Ideal B := Ideal.span ({x} : Set B)
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ I := htop ▸ Submodule.mem_top
    change (1 : B) ∈ Submodule.span B ({x} : Set B) at h1
    rw [Submodule.mem_span_singleton] at h1
    rcases h1 with ⟨u, hu⟩
    exact hx ⟨u, by simpa [smul_eq_mul] using hu⟩
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI_ne
  exact ⟨M, hM, hIM (Ideal.subset_span rfl)⟩
private lemma peak_gap_seq
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {v : B} {w z : ℂ} (hwz : w ≠ z)
    {C : ℝ} {b : ℕ → B}
    {Mw Mz : Ideal B} (hMw : Mw.IsMaximal)
    (hvw : v - algebraMap ℂ B w ∈ Mw) (hvz : v - algebraMap ℂ B z ∈ Mz)
    (hbm1 : ∀ n, b n - 1 ∈ Mw) (hb_bd : ∀ n, ‖b n‖ ≤ C) :
    ∃ a : ℕ → B,
      (∀ n, a n ∈ Mz) ∧
      (∀ n, ‖a n‖ ≤ ‖w - z‖ * C + ‖b n * (v - algebraMap ℂ B w)‖) ∧
      (∀ n, ∀ m ∈ Mw, ‖w - z‖ ≤ ‖a n - m‖) := by
  let a : ℕ → B := fun n => b n * (v - algebraMap ℂ B z)
  have hvzw : v - algebraMap ℂ B z = (w - z) • (1 : B) + (v - algebraMap ℂ B w) := by
    simp only [← Algebra.algebraMap_eq_smul_one, map_sub]
    abel
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n
    exact Mz.mul_mem_left (b n) hvz
  · intro n
    have ha_decomp : a n = (w - z) • b n + b n * (v - algebraMap ℂ B w) := by
      calc
        a n = b n * ((w - z) • (1 : B) + (v - algebraMap ℂ B w)) := by simp only [a, hvzw]
        _ = (w - z) • b n + b n * (v - algebraMap ℂ B w) := by
          rw [mul_add, mul_smul_comm, mul_one]
    rw [ha_decomp]
    calc
      ‖(w - z) • b n + b n * (v - algebraMap ℂ B w)‖
        ≤ ‖(w - z) • b n‖ + ‖b n * (v - algebraMap ℂ B w)‖ := norm_add_le _ _
      _ = ‖w - z‖ * ‖b n‖ + ‖b n * (v - algebraMap ℂ B w)‖ := by rw [norm_smul]
      _ ≤ ‖w - z‖ * C + ‖b n * (v - algebraMap ℂ B w)‖ := by
        gcongr
        exact hb_bd n
  · intro n m hm
    have ha_sub_mem : a n - (w - z) • (1 : B) ∈ Mw := by
      have hid : a n - (w - z) • (1 : B) = (w - z) • (b n - 1) + b n * (v - algebraMap ℂ B w) := by
        calc
          a n - (w - z) • (1 : B)
            = b n * ((w - z) • (1 : B) + (v - algebraMap ℂ B w)) - (w - z) • (1 : B) := by
              simp only [a, hvzw]
          _ = (w - z) • (b n - 1) + b n * (v - algebraMap ℂ B w) := by
              rw [mul_add, mul_smul_comm, mul_one, smul_sub]
              abel
      rw [hid]
      refine Mw.add_mem ?_ (Mw.mul_mem_left (b n) hvw)
      rw [Algebra.smul_def]
      exact Mw.mul_mem_left _ (hbm1 n)
    set m' : B := (w - z)⁻¹ • (m - (a n - (w - z) • (1 : B)))
    have hm' : m' ∈ Mw := by
      have hm_diff : m - (a n - (w - z) • (1 : B)) ∈ Mw := Mw.sub_mem hm ha_sub_mem
      change (w - z)⁻¹ • (m - (a n - (w - z) • (1 : B))) ∈ Mw
      rw [Algebra.smul_def]
      exact Mw.mul_mem_left _ hm_diff
    have h1_le : (1 : ℝ) ≤ ‖(1 : B) - m'‖ :=
      _l24 hMw hm'
    have hwz_ne : w - z ≠ 0 := sub_ne_zero.mpr hwz
    have hsm_eq : (w - z) • ((1 : B) - m') = a n - m := by
      have hcancel : (w - z) * (w - z)⁻¹ = 1 := mul_inv_cancel₀ hwz_ne
      simp only [m']
      rw [smul_sub, smul_smul, hcancel, one_smul]
      abel
    calc
      ‖w - z‖ = ‖w - z‖ * 1 := (mul_one _).symm
      _ ≤ ‖w - z‖ * ‖(1 : B) - m'‖ := by gcongr
      _ = ‖(w - z) • ((1 : B) - m')‖ := (norm_smul _ _).symm
      _ = ‖a n - m‖ := by rw [hsm_eq]
private lemma _l60
    {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {M : Ideal B} (hClosed : IsClosed (M : Set B)) (hFG : M.FG) :
    ∃ (k : ℕ) (g : Fin k → B) (K : ℕ), 0 < K ∧
      (∀ i, g i ∈ M) ∧
      (∀ m ∈ M, ∃ c : Fin k → B, (∑ i, c i * g i = m) ∧ (∀ i, ‖c i‖ ≤ (K : ℝ) * ‖m‖)) := by
  let Msub : Submodule ℂ B :=
    { carrier := (M : Set B)
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun c x hx => by
        rw [Algebra.smul_def]
        exact M.mul_mem_left (algebraMap ℂ B c) hx }
  have hMsub_closed : IsClosed (Msub : Set B) := hClosed
  have : CompleteSpace Msub := hMsub_closed.completeSpace_coe
  rcases hFG with ⟨s, hs⟩
  let k : ℕ := s.card
  let g : Fin k → B := fun i => (s.equivFin.symm i : B)
  have hg_mem : ∀ i, g i ∈ M := by
    intro i
    rw [← hs]
    exact Ideal.subset_span (s.equivFin.symm i).property
  let fLM : (Fin k → B) →ₗ[ℂ] Msub :=
    { toFun := fun c => ⟨∑ i, c i * g i, M.sum_mem (fun i _ => M.mul_mem_left (c i) (hg_mem i))⟩
      map_add' := fun c d => by
        ext
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun α c => by
        ext
        simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_mul_assoc,
          Finset.smul_sum] }
  have hf_cont : Continuous fLM := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum Finset.univ (fun i _ => ?_)
    exact (continuous_apply i).mul continuous_const
  let f : (Fin k → B) →L[ℂ] Msub := ⟨fLM, hf_cont⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨m, hm⟩
    have hm_span : m ∈ Ideal.span (s : Set B) := by
      change m ∈ M at hm
      rwa [← hs] at hm
    rw [Submodule.mem_span_finset] at hm_span
    rcases hm_span with ⟨coeff, _hcoeff_supp, hsum⟩
    refine ⟨fun i => coeff (g i), ?_⟩
    ext
    simp only [f, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, fLM]
    calc
      ∑ i : Fin k, coeff (g i) * g i
        = ∑ x ∈ s, coeff x * x := by
          refine Finset.sum_bij (fun i _ => g i) (fun i _ => (s.equivFin.symm i).property)
            (fun i j _ _ hij => s.equivFin.symm.injective (Subtype.ext hij))
            (fun x hx => ⟨s.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [g]⟩)
            (fun _ _ => rfl)
      _ = m := by simpa [smul_eq_mul] using hsum
  obtain ⟨K0, _hK0pos, hK0⟩ := ContinuousLinearMap.exists_preimage_norm_le f hf_surj
  let K : ℕ := max 1 (Nat.ceil K0)
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK0_le : K0 ≤ (K : ℝ) := by
    calc
      K0 ≤ (Nat.ceil K0 : ℝ) := Nat.le_ceil K0
      _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil K0)
  refine ⟨k, g, K, hKpos, hg_mem, ?_⟩
  intro m hm
  obtain ⟨c, hfc, hc_norm⟩ := hK0 ⟨m, hm⟩
  refine ⟨c, ?_, ?_⟩
  · exact congrArg Subtype.val hfc
  · intro i
    calc
      ‖c i‖ ≤ ‖c‖ := norm_le_pi_norm c i
      _ ≤ K0 * ‖(⟨m, hm⟩ : Msub)‖ := hc_norm
      _ ≤ (K : ℝ) * ‖m‖ := by
        simpa [AddSubgroupClass.coe_norm] using mul_le_mul_of_nonneg_right hK0_le (norm_nonneg m)
private lemma _l26
    {B : Type} [NormedRing B] [TopologicalSpace.SeparableSpace B]
    (S : Set ℂ) (k : ℕ) (g : S → (Fin k → B)) (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ w z : S, w ≠ z → ε ≤ dist (g w) (g z)) :
    S.Countable := by
  have : Nonempty (Fin k → B) := ⟨0⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Fin k → B)
  have hchoose : ∀ w : S, ∃ n : ℕ, dist (g w) (D n) < ε / 2 := by
    intro w
    have hcl : g w ∈ closure (Set.range D) := hD.closure_range ▸ Set.mem_univ _
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
    rcases hy with ⟨n, rfl⟩
    exact ⟨n, hdist⟩
  choose idx hidx using hchoose
  have hinj : Function.Injective idx := by
    intro w z heq
    by_contra hne
    have h1 := hsep w z hne
    have h2 : dist (g w) (g z) < ε := by
      calc
        dist (g w) (g z) ≤ dist (g w) (D (idx w)) + dist (D (idx z)) (g z) := by
          rw [heq]; exact dist_triangle _ _ _
        _ = dist (g w) (D (idx w)) + dist (g z) (D (idx z)) := by rw [dist_comm (D (idx z)) (g z)]
        _ < ε / 2 + ε / 2 := add_lt_add (hidx w) (hidx z)
        _ = ε := add_halves ε
    linarith
  have : Countable S := Function.Injective.countable hinj
  exact Set.countable_coe_iff.mp this
private theorem _l39 {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    (hMaxClosed : ∀ M : Ideal B, M.IsMaximal → IsClosed (M : Set B))
    (hDZ : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) :
    (E_peak B v).Countable := by
  have hdata : ∀ w : ℂ, w ∈ E_peak B v →
      ∃ (M : Ideal B) (k K Cnat : ℕ) (g : Fin k → B) (b : ℕ → B),
        M.IsMaximal ∧ v - algebraMap ℂ B w ∈ M ∧
        0 < K ∧ 0 < Cnat ∧
        (∀ i, g i ∈ M) ∧
        (∀ m ∈ M, ∃ c : Fin k → B, (∑ i, c i * g i = m) ∧ (∀ i, ‖c i‖ ≤ (K : ℝ) * ‖m‖)) ∧
        (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ (Cnat : ℝ)) ∧
        Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) atTop (nhds 0) := by
    intro w hw
    rcases hw with ⟨_hw_spec, hnot, hpeak⟩
    obtain ⟨M, hM, hvw⟩ := _l25 hnot
    obtain ⟨k, g, K, hKpos, hg_mem, hOMT⟩ := _l60 (hMaxClosed M hM) (hDZ M hM)
    obtain ⟨C, b, _hCpos, hbm1, hb_bd, hbw_lim⟩ := hpeak M hM hvw
    let Cnat : ℕ := max 1 (Nat.ceil C)
    have hCnat_pos : 0 < Cnat := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hC_le : C ≤ (Cnat : ℝ) := by
      calc
        C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
        _ ≤ (Cnat : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil C)
    refine ⟨M, k, K, Cnat, g, b, hM, hvw, hKpos, hCnat_pos, hg_mem, hOMT, hbm1, ?_, hbw_lim⟩
    intro n
    exact (hb_bd n).trans hC_le
  let S : ℕ → ℕ → ℕ → Set ℂ := fun k K Cnat =>
    { w ∈ E_peak B v |
      ∃ (M : Ideal B) (g : Fin k → B) (b : ℕ → B),
        M.IsMaximal ∧ v - algebraMap ℂ B w ∈ M ∧
        0 < K ∧ 0 < Cnat ∧
        (∀ i, g i ∈ M) ∧
        (∀ m ∈ M, ∃ c : Fin k → B, (∑ i, c i * g i = m) ∧ (∀ i, ‖c i‖ ≤ (K : ℝ) * ‖m‖)) ∧
        (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ (Cnat : ℝ)) ∧
        Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) atTop (nhds 0) }
  have hcover : E_peak B v ⊆ ⋃ k, ⋃ K, ⋃ Cnat, S k K Cnat := by
    intro w hw
    obtain ⟨M, k, K, Cnat, g, b, rest⟩ := hdata w hw
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨Cnat, hw, M, g, b, rest⟩⟩⟩
  refine Set.Countable.mono hcover ?_
  refine Set.countable_iUnion (fun k => Set.countable_iUnion (fun K => Set.countable_iUnion (fun Cnat => ?_)))
  by_cases hS : (S k K Cnat).Nonempty
  · choose M_of g_of b_of hM_of hvw_of _hKpos hCpos hg_mem hOMT hbm1 hb_bd hbw_lim using
      fun w : S k K Cnat => w.property.2
    let ε : ℝ := (2 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1))⁻¹
    have hε : 0 < ε := by positivity
    refine _l26 (S k K Cnat) k g_of ε hε ?_
    intro w z hwz
    by_contra hlt
    push Not at hlt
    have hwz_val : (w : ℂ) ≠ (z : ℂ) := fun h => hwz (Subtype.ext h)
    obtain ⟨a, ha_mem, ha_bd, ha_gap⟩ := peak_gap_seq hwz_val
      (hM_of w) (hvw_of w) (hvw_of z) (hbm1 w) (hb_bd w)
    have hstep : ∀ n, ‖(w : ℂ) - (z : ℂ)‖ ≤ (k : ℝ) * (K : ℝ) * ε * ‖a n‖ := by
      intro n
      obtain ⟨c, hc_eq, hc_bd⟩ := hOMT z (a n) (ha_mem n)
      let m : B := ∑ i : Fin k, c i * g_of w i
      have hm_mem : m ∈ M_of w := (M_of w).sum_mem (fun i _ => (M_of w).mul_mem_left (c i) (hg_mem w i))
      have hgap_n := ha_gap n m hm_mem
      have hdiff_eq : a n - m = ∑ i : Fin k, c i * (g_of z i - g_of w i) := by
        calc
          a n - m = (∑ i, c i * g_of z i) - (∑ i, c i * g_of w i) := by rw [hc_eq]
          _ = ∑ i, (c i * g_of z i - c i * g_of w i) := by rw [Finset.sum_sub_distrib]
          _ = ∑ i, c i * (g_of z i - g_of w i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [mul_sub]
      calc
        ‖(w : ℂ) - (z : ℂ)‖ ≤ ‖a n - m‖ := hgap_n
        _ = ‖∑ i : Fin k, c i * (g_of z i - g_of w i)‖ := by rw [hdiff_eq]
        _ ≤ ∑ i : Fin k, ‖c i * (g_of z i - g_of w i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, (K : ℝ) * ‖a n‖ * ε := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          calc
            ‖c i * (g_of z i - g_of w i)‖ ≤ ‖c i‖ * ‖g_of z i - g_of w i‖ := norm_mul_le _ _
            _ ≤ ((K : ℝ) * ‖a n‖) * ε := by
              refine mul_le_mul (hc_bd i) ?_ (norm_nonneg _) (by positivity)
              calc
                ‖g_of z i - g_of w i‖ = dist (g_of z i) (g_of w i) := (dist_eq_norm _ _).symm
                _ ≤ dist (g_of z) (g_of w) := dist_le_pi_dist (g_of z) (g_of w) i
                _ = dist (g_of w) (g_of z) := dist_comm _ _
                _ ≤ ε := hlt.le
        _ = (k : ℝ) * (K : ℝ) * ε * ‖a n‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
    have hcoeff_le : (k : ℝ) * (K : ℝ) * ε * (Cnat : ℝ) ≤ (1 : ℝ) / 2 := by
      have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1) := by positivity
      have hnum_le : (k : ℝ) * (K : ℝ) * (Cnat : ℝ) ≤ ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1) := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hC0 : (0 : ℝ) ≤ Cnat := Nat.cast_nonneg Cnat
        nlinarith [mul_nonneg hk0 hK0]
      calc
        (k : ℝ) * (K : ℝ) * ε * (Cnat : ℝ)
          = ((k : ℝ) * (K : ℝ) * (Cnat : ℝ)) / (2 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1)) := by
            simp only [ε]; ring
        _ ≤ (((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1)) / (2 * ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1)) := by
            gcongr
        _ = 1 / 2 := by
            have h1 : ((k : ℝ) + 1) * ((K : ℝ) + 1) * ((Cnat : ℝ) + 1) ≠ 0 := by positivity
            field_simp
    have hrhs_tendsto :
        Tendsto (fun n => (k : ℝ) * (K : ℝ) * ε *
          (‖(w : ℂ) - (z : ℂ)‖ * (Cnat : ℝ) + ‖b_of w n * (v - algebraMap ℂ B (w : ℂ))‖))
          atTop (nhds ((k : ℝ) * (K : ℝ) * ε * (‖(w : ℂ) - (z : ℂ)‖ * (Cnat : ℝ)))) := by
      have hterm := (hbw_lim w).const_add (‖(w : ℂ) - (z : ℂ)‖ * (Cnat : ℝ))
      simpa using hterm.const_mul ((k : ℝ) * (K : ℝ) * ε)
    have hlim_le : ‖(w : ℂ) - (z : ℂ)‖ ≤ (k : ℝ) * (K : ℝ) * ε * (‖(w : ℂ) - (z : ℂ)‖ * (Cnat : ℝ)) := by
      refine ge_of_tendsto hrhs_tendsto ?_
      refine Eventually.of_forall (fun n => ?_)
      calc
        ‖(w : ℂ) - (z : ℂ)‖ ≤ (k : ℝ) * (K : ℝ) * ε * ‖a n‖ := hstep n
        _ ≤ (k : ℝ) * (K : ℝ) * ε * (‖(w : ℂ) - (z : ℂ)‖ * (Cnat : ℝ) + ‖b_of w n * (v - algebraMap ℂ B (w : ℂ))‖) := by
          gcongr
          exact ha_bd n
    have hwz_pos : 0 < ‖(w : ℂ) - (z : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz_val)
    have hhalf : ‖(w : ℂ) - (z : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖(w : ℂ) - (z : ℂ)‖ := by
      calc
        ‖(w : ℂ) - (z : ℂ)‖ ≤ ((k : ℝ) * (K : ℝ) * ε * (Cnat : ℝ)) * ‖(w : ℂ) - (z : ℂ)‖ := by
          linarith [hlim_le]
        _ ≤ (1 / 2 : ℝ) * ‖(w : ℂ) - (z : ℂ)‖ := by gcongr
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.countable_empty
theorem frontier_span_lt_maximal_of_no_left_ann {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B]
    (hMaxClosed : ∀ M : Ideal B, M.IsMaximal → IsClosed (M : Set B))
    (hClosedOfClFG : ∀ I : Ideal B, (Submodule.topologicalClosure I).FG → IsClosed (I : Set B))
    (hDZ : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) (w : ℂ) (hw : w ∈ frontier (spectrum ℂ v))
    (hl : ∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0)
    (M : Ideal B) (hM : M.IsMaximal) (hvw : v - algebraMap ℂ B w ∈ M) :
    Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M := by
  set x0 : B := v - algebraMap ℂ B w
  set I : Ideal B := Ideal.span ({x0} : Set B)
  have hM_closed : IsClosed (M : Set B) := hMaxClosed M hM
  have hI_le : I ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hvw)
  have hcl_le : Submodule.topologicalClosure I ≤ M :=
    Submodule.topologicalClosure_minimal I hI_le hM_closed
  refine lt_of_le_of_ne hcl_le ?_
  intro heq
  have hcl_fg : (Submodule.topologicalClosure I).FG := heq ▸ hDZ M hM
  have hI_closed : IsClosed (I : Set B) := hClosedOfClFG I hcl_fg
  have hI_eq_cl : Submodule.topologicalClosure I = I := hI_closed.submodule_topologicalClosure_eq
  have hI_eq_M : I = M := by rwa [hI_eq_cl] at heq
  let Msub : Submodule ℂ B :=
    { carrier := (M : Set B)
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun c x hx => by
        rw [Algebra.smul_def]
        exact M.mul_mem_left (algebraMap ℂ B c) hx }
  have : CompleteSpace Msub := hM_closed.completeSpace_coe
  let fLM : B →ₗ[ℂ] Msub :=
    { toFun := fun a => ⟨a * x0, M.mul_mem_left a hvw⟩
      map_add' := fun a b => by ext; exact add_mul a b x0
      map_smul' := fun c a => by ext; exact smul_mul_assoc c a x0 }
  have hf_cont : Continuous fLM :=
    Continuous.subtype_mk (continuous_id.mul continuous_const) _
  let f : B →L[ℂ] Msub := ⟨fLM, hf_cont⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨m, hm⟩
    have hmI : m ∈ I := hI_eq_M ▸ hm
    change m ∈ Submodule.span B ({x0} : Set B) at hmI
    rw [Submodule.mem_span_singleton] at hmI
    rcases hmI with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext
    simpa [f, fLM, smul_eq_mul] using ha
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hdiff : (a - b) * x0 = 0 := by
      have hval : a * x0 = b * x0 := congrArg Subtype.val hab
      rw [sub_mul, hval, sub_self]
    exact sub_eq_zero.mp (hl (a - b) hdiff)
  obtain ⟨K, hKpos, hK⟩ := ContinuousLinearMap.exists_preimage_norm_le f hf_surj
  have hlower : ∀ a : B, ‖a‖ ≤ K * ‖a * x0‖ := by
    intro a
    obtain ⟨a', ha', ha'_norm⟩ := hK (f a)
    have haa' : a' = a := hf_inj ha'
    rw [haa'] at ha'_norm
    simpa [f, fLM, AddSubgroupClass.coe_norm] using ha'_norm
  have hw_spec : w ∈ spectrum ℂ v := by
    have hcl : w ∈ closure (spectrum ℂ v) := hw.1
    rwa [(spectrum.isClosed v).closure_eq] at hcl
  have hw_cl_compl : w ∈ closure ((spectrum ℂ v)ᶜ) := by
    rw [frontier_eq_closure_inter_closure] at hw
    exact hw.2
  obtain ⟨ζ, hζ_notspec, hζ_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl_compl
  have hunit_n : ∀ n, IsUnit (v - algebraMap ℂ B (ζ n)) := by
    intro n
    have hmem : ζ n ∉ spectrum ℂ v := hζ_notspec n
    rw [spectrum.mem_iff] at hmem
    push Not at hmem
    have hneg := hmem.neg
    rwa [neg_sub] at hneg
  let r : ℕ → B := fun n => Ring.inverse (v - algebraMap ℂ B (ζ n))
  have h01 : (0 : B) ≠ 1 := fun h =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (h ▸ M.zero_mem))
  have hr_ne : ∀ n, r n ≠ 0 := by
    intro n hzero
    have hmul := Ring.inverse_mul_cancel (v - algebraMap ℂ B (ζ n)) (hunit_n n)
    change r n * (v - algebraMap ℂ B (ζ n)) = 1 at hmul
    rw [hzero, zero_mul] at hmul
    exact h01 hmul
  have hr_norm_pos : ∀ n, 0 < ‖r n‖ := fun n => norm_pos_iff.mpr (hr_ne n)
  have hr_inv_le : ∀ n, (‖r n‖)⁻¹ ≤ ‖w - ζ n‖ := by
    intro n
    set xn := v - algebraMap ℂ B (ζ n)
    have hdiff : xn - x0 = (w - ζ n) • (1 : B) := by
      simp only [xn, x0, ← Algebra.algebraMap_eq_smul_one, map_sub]
      abel
    have hid_sub : 1 - x0 * r n = (w - ζ n) • r n := by
      calc
        1 - x0 * r n = xn * r n - x0 * r n := by rw [Ring.mul_inverse_cancel xn (hunit_n n)]
        _ = (xn - x0) * r n := (sub_mul _ _ _).symm
        _ = ((w - ζ n) • (1 : B)) * r n := by rw [hdiff]
        _ = (w - ζ n) • r n := by rw [smul_mul_assoc, one_mul]
    have h1_le : (1 : ℝ) ≤ ‖(w - ζ n) • r n‖ := by
      by_contra hlt
      push Not at hlt
      rw [← hid_sub] at hlt
      have hprod_unit : IsUnit (x0 * r n) := by
        have h := isUnit_one_sub_of_norm_lt_one hlt
        simpa [sub_sub_cancel] using h
      have hx0_unit : IsUnit x0 := by
        have h := hprod_unit.mul (hunit_n n)
        rwa [mul_assoc, Ring.inverse_mul_cancel xn (hunit_n n), mul_one] at h
      have hneg_unit : IsUnit (algebraMap ℂ B w - v) := by
        have h := hx0_unit.neg
        rwa [neg_sub] at h
      rw [spectrum.mem_iff] at hw_spec
      exact hw_spec hneg_unit
    rw [norm_smul] at h1_le
    exact (inv_le_iff_one_le_mul₀ (hr_norm_pos n)).mpr (by simpa [mul_comm] using h1_le)
  let a : ℕ → B := fun n => ((‖r n‖)⁻¹ : ℂ) • r n
  have ha_norm : ∀ n, ‖a n‖ = 1 := by
    intro n
    simp only [a, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (hr_norm_pos n).ne'
  have hax_bound : ∀ n, ‖a n * x0‖ ≤ ‖w - ζ n‖ * (‖(1 : B)‖ + 1) := by
    intro n
    set xn := v - algebraMap ℂ B (ζ n)
    have hdiff : x0 = xn - (w - ζ n) • (1 : B) := by
      simp only [xn, x0, ← Algebra.algebraMap_eq_smul_one, map_sub]
      abel
    have hrx : r n * x0 = 1 - (w - ζ n) • r n := by
      calc
        r n * x0 = r n * (xn - (w - ζ n) • (1 : B)) := by rw [hdiff]
        _ = r n * xn - r n * ((w - ζ n) • (1 : B)) := mul_sub _ _ _
        _ = 1 - (w - ζ n) • r n := by
          rw [Ring.inverse_mul_cancel xn (hunit_n n), mul_smul_comm, mul_one]
    have hprod : a n * x0 = ((‖r n‖)⁻¹ : ℂ) • (1 : B) - (w - ζ n) • a n := by
      simp only [a]
      rw [smul_mul_assoc, hrx, smul_sub, smul_comm]
    calc
      ‖a n * x0‖ = ‖((‖r n‖)⁻¹ : ℂ) • (1 : B) - (w - ζ n) • a n‖ := by rw [hprod]
      _ ≤ ‖((‖r n‖)⁻¹ : ℂ) • (1 : B)‖ + ‖(w - ζ n) • a n‖ := norm_sub_le _ _
      _ = (‖r n‖)⁻¹ * ‖(1 : B)‖ + ‖w - ζ n‖ * 1 := by
        simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          ha_norm n]
      _ ≤ ‖w - ζ n‖ * ‖(1 : B)‖ + ‖w - ζ n‖ * 1 := by
        gcongr
        exact hr_inv_le n
      _ = ‖w - ζ n‖ * (‖(1 : B)‖ + 1) := by ring
  have hax_lim : Tendsto (fun n => ‖a n * x0‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun n => ‖w - ζ n‖ * (‖(1 : B)‖ + 1)) atTop (nhds 0) := by
      have hsub : Tendsto (fun n => w - ζ n) atTop (nhds (w - w)) := tendsto_const_nhds.sub hζ_lim
      rw [sub_self] at hsub
      simpa using hsub.norm.mul_const (‖(1 : B)‖ + 1)
    exact squeeze_zero (fun n => norm_nonneg _) hax_bound h1
  have h1_le_lim : (1 : ℝ) ≤ K * 0 := by
    refine ge_of_tendsto (hax_lim.const_mul K) ?_
    refine Eventually.of_forall (fun n => ?_)
    simpa [ha_norm n] using hlower (a n)
  linarith
end
theorem countable_peak_boundary_of_separable_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    (hMaxClosed : ∀ M : Ideal B, M.IsMaximal → IsClosed (M : Set B))
    (hDZ : ∀ M : Ideal B, M.IsMaximal → M.FG)
    (v : B) :
    { w ∈ spectrum ℂ v |
      (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
      ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
          (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
          Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable :=
  _l39 hMaxClosed hDZ v
end R3ModB2
namespace R3ModC
open scoped Topology
private lemma _l70 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hinf : ¬ Module.Finite ℂ X) : ¬ Module.Finite ℂ (StrongDual ℂ X) := by
  intro hfin
  let ev : X →ₗ[ℂ] (StrongDual ℂ X →ₗ[ℂ] ℂ) :=
    { toFun := fun x =>
        { toFun := fun φ => φ x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun x y => by ext φ; simp
      map_smul' := fun c x => by ext φ; simp }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ => ?_
    exact congrArg (fun f => f φ) (LinearMap.mem_ker.mp hx)
  exact hinf (Module.Finite.of_injective ev hinj)
private lemma _l41 {B : Type*} [Ring B] {x : B}
    (hx : x ∈ Ring.jacobson B) : IsUnit (1 - x) := by
  have left_inv : ∀ {y : B}, y ∈ Ring.jacobson B → ∃ u : B, u * (1 - y) = 1 := by
    intro y hy
    by_contra hno
    have hne : Ideal.span ({1 - y} : Set B) ≠ ⊤ := by
      intro htop
      have h1 : (1 : B) ∈ Ideal.span ({1 - y} : Set B) := by rw [htop]; exact Submodule.mem_top
      change (1 : B) ∈ Submodule.span B ({1 - y} : Set B) at h1
      rw [Submodule.mem_span_singleton] at h1
      obtain ⟨u, hu⟩ := h1
      exact hno ⟨u, by simpa [smul_eq_mul] using hu⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({1 - y} : Set B)) hne
    have h1y : 1 - y ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
    have hyM : y ∈ M := Ring.jacobson_le_of_isMaximal M hy
    have h1M : (1 : B) ∈ M := by simpa using M.add_mem h1y hyM
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  obtain ⟨u, hu⟩ := left_inv hx
  have hneg : -(u * x) ∈ Ring.jacobson B :=
    (Ring.jacobson B).neg_mem ((Ring.jacobson B).smul_mem u hx)
  obtain ⟨v, hv⟩ := left_inv hneg
  have hvu : v * u = 1 := by
    have heq : 1 - -(u * x) = u := by
      calc
        1 - -(u * x) = 1 + u * x := sub_neg_eq_add _ _
        _ = u * (1 - x) + u * x := by rw [hu]
        _ = u * ((1 - x) + x) := by rw [← mul_add]
        _ = u := by simp
    rwa [heq] at hv
  refine ⟨⟨1 - x, u, ?_, hu⟩, rfl⟩
  calc
    (1 - x) * u = (v * u) * (1 - x) * u := by rw [hvu, one_mul]
    _ = v * (u * (1 - x)) * u := by simp only [mul_assoc]
    _ = v * u := by rw [hu, mul_one]
    _ = 1 := hvu
private lemma _l17 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {z : B} (hz : z ∈ Ring.jacobson B) : spectralRadius ℂ z = 0 := by
  have hspec : spectrum ℂ z ⊆ {(0 : ℂ)} := by
    intro c hc
    rw [Set.mem_singleton_iff]
    by_contra hc0
    rw [spectrum.mem_iff] at hc
    apply hc
    have hmem : (c⁻¹ • (1 : B)) * z ∈ Ring.jacobson B :=
      (Ring.jacobson B).smul_mem (c⁻¹ • (1 : B)) hz
    have hunit : IsUnit (1 - (c⁻¹ • (1 : B)) * z) := _l41 hmem
    have hc_unit : IsUnit (algebraMap ℂ B c) := IsUnit.map (algebraMap ℂ B) (Ne.isUnit hc0)
    have heq : algebraMap ℂ B c - z = algebraMap ℂ B c * (1 - (c⁻¹ • (1 : B)) * z) := by
      rw [mul_sub, mul_one, ← Algebra.smul_def, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ hc0, one_smul, one_mul]
    rw [heq]
    exact hc_unit.mul hunit
  rw [spectralRadius]
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun c hc => ?_
  have hc0 : c = 0 := hspec hc
  simp [hc0]
private lemma _l18 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {z : B} (hz : z ∈ Ring.jacobson B) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ n : ℕ, δ ^ n ≤ ‖z ^ n‖ := by
  intro hpow
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius z
  rw [_l17 hz] at htend
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal δ ≤ ENNReal.ofReal (‖z ^ n‖ ^ (1 / (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    apply ENNReal.ofReal_le_ofReal
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow : (δ ^ n) ^ (1 / (n : ℝ)) ≤ ‖z ^ n‖ ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hδ.le n) (hpow n) (by positivity)
    rwa [← Real.rpow_natCast δ n, ← Real.rpow_mul hδ.le,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrpow
  have hle : ENNReal.ofReal δ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  exact (ENNReal.ofReal_pos.mpr hδ).not_ge hle
private noncomputable def mulRightCLM {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (b : B) :
    B →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := fun x => x * b
      map_add' := fun x y => add_mul x y b
      map_smul' := fun c x => by simp [Algebra.smul_def, mul_assoc] }
    ‖b‖
    fun x => by simpa [mul_comm] using norm_mul_le x b
@[simp]
private lemma mulRightCLM_apply {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (b x : B) :
    mulRightCLM b x = x * b :=
  rfl
private lemma _l43 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (L : List B) :
    (L.map mulRightCLM).prod = mulRightCLM L.reverse.prod := by
  induction L with
  | nil =>
      ext x
      simp
  | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      ext x
      simp [mul_assoc]
private lemma _l42 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (b : B) :
    ‖mulRightCLM b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x => by
    simpa [mul_comm] using norm_mul_le x b
private noncomputable def dualStep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : X →L[ℂ] X) : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X :=
  { toFun := fun φ => φ.comp S
    map_add' := fun _ _ => by ext _; rfl
    map_smul' := fun _ _ => by ext _; rfl }
private noncomputable def dualAnnSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {k : ℕ} (M0 : Submodule ℂ (StrongDual ℂ X)) (T : Fin k → (X →L[ℂ] X)) :
    ℕ → Submodule ℂ (StrongDual ℂ X)
  | 0 => M0
  | n + 1 => M0 ⊓ ⨅ i : Fin k, (dualAnnSeq M0 T n).comap (dualStep (T i))
theorem _l3 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hinf : ¬ Module.Finite ℂ X)
    {k : ℕ} (T : Fin k → (X →L[ℂ] X))
    (hclosed : IsClosed (LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → X) →ₗ[ℂ] X) : Set X))
    (hfincodim : Module.Finite ℂ (X ⧸ LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → X) →ₗ[ℂ] X))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ w : Fin n → Fin k,
      δ ^ n ≤ ‖(List.ofFn (fun i : Fin n => T (w i))).prod‖ := by
  classical
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have hrange_bot : LinearMap.range (∑ i : Fin 0, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin 0 → X) →ₗ[ℂ] X) = ⊥ := by
      simp
    rw [hrange_bot] at hfincodim
    exact hinf (Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl))
  let P : (Fin k → X) →L[ℂ] X :=
    ∑ i : Fin k, (T i).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => X) i)
  have hP_coe : (P : (Fin k → X) →ₗ[ℂ] X) =
      ∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) := by
    ext x
    simp [P]
  let R : Submodule ℂ X := LinearMap.range (P : (Fin k → X) →ₗ[ℂ] X)
  have hR_eq : R = LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → X) →ₗ[ℂ] X) :=
    congrArg LinearMap.range hP_coe
  have hR_closed : IsClosed (R : Set X) := by simpa [R, hP_coe] using hclosed
  have hR_fin : Module.Finite ℂ (X ⧸ R) :=
    Module.Finite.equiv (Submodule.quotEquivOfEq R _ hR_eq).symm
  have : CompleteSpace R := hR_closed.completeSpace_coe
  let P0 : (Fin k → X) →L[ℂ] R := P.codRestrict R fun x => ⟨x, rfl⟩
  have hP0_surj : Function.Surjective P0 := fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨C, hC_pos, hOMT⟩ := P0.exists_preimage_norm_le hP0_surj
  obtain ⟨V, hRV⟩ := R.exists_isCompl
  have hV_fin : Module.Finite ℂ V :=
    Module.Finite.equiv (R.quotientEquivOfIsCompl V hRV)
  have hV_closed : IsClosed (V : Set X) := Submodule.closed_of_finiteDimensional V
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let Φ : (↥R × ↥V) →L[ℂ] X :=
    (R.subtypeL.comp (ContinuousLinearMap.fst ℂ R V)) +
      (V.subtypeL.comp (ContinuousLinearMap.snd ℂ R V))
  have hΦ_inj : LinearMap.ker (Φ : (↥R × ↥V) →ₗ[ℂ] X) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨⟨r, hr⟩, ⟨v, hv⟩⟩ hmem
    rw [LinearMap.mem_ker] at hmem
    have hrv0 : r + v = 0 := hmem
    have hr_neg : r = -v := eq_neg_of_add_eq_zero_left hrv0
    have hrV : r ∈ R ⊓ V := ⟨hr, hr_neg ▸ V.neg_mem hv⟩
    rw [hRV.inf_eq_bot, Submodule.mem_bot] at hrV
    have hv0 : v = 0 := by simpa [hrV] using hr_neg.symm
    ext <;> simp [hrV, hv0]
  have hΦ_surj : LinearMap.range (Φ : (↥R × ↥V) →ₗ[ℂ] X) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ R ⊔ V := by rw [hRV.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨r, hr, v, hv, hrv⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨r, hr⟩, ⟨v, hv⟩), hrv⟩
  let Φe : (↥R × ↥V) ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective Φ hΦ_inj hΦ_surj
  let πR : X →L[ℂ] R := (ContinuousLinearMap.fst ℂ R V).comp Φe.symm.toContinuousLinearMap
  let πV : X →L[ℂ] V := (ContinuousLinearMap.snd ℂ R V).comp Φe.symm.toContinuousLinearMap
  have hdecomp : ∀ x : X, (πR x : X) + (πV x : X) = x := fun x => Φe.apply_symm_apply x
  let K : ℝ := max ‖πR‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hπR_bound : ∀ x : X, ‖(πR x : X)‖ ≤ K * ‖x‖ := fun x =>
    (πR.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  let resV : StrongDual ℂ X →ₗ[ℂ] (V →ₗ[ℂ] ℂ) :=
    { toFun := fun φ => φ.toLinearMap.comp V.subtype
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
  let M0 : Submodule ℂ (StrongDual ℂ X) := LinearMap.ker resV
  have hM0_fin : Module.Finite ℂ (StrongDual ℂ X ⧸ M0) :=
    Module.Finite.of_injective resV.quotKerEquivRange.toLinearMap resV.quotKerEquivRange.injective
  have hM0_mem : ∀ {φ : StrongDual ℂ X}, φ ∈ M0 ↔ ∀ v ∈ V, φ v = 0 := by
    intro φ
    simp only [M0, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    rfl
  let δ : ℝ := ((k : ℝ) * C * K)⁻¹
  have hkC_pos : 0 < (k : ℝ) * C * K := by positivity
  have hδ_pos : 0 < δ := inv_pos.mpr hkC_pos
  have hstep : ∀ {φ : StrongDual ℂ X}, φ ∈ M0 → φ ≠ 0 →
      ∃ i : Fin k, δ * ‖φ‖ ≤ ‖φ.comp (T i)‖ := by
    intro φ hφM hφ0
    by_contra hlt
    push Not at hlt
    have hsum_lt : (∑ i : Fin k, ‖φ.comp (T i)‖) < (k : ℝ) * (δ * ‖φ‖) := by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      simpa using Finset.sum_lt_sum_of_nonempty hne fun i _ => hlt i
    have hbound : ‖φ‖ ≤ (∑ i : Fin k, ‖φ.comp (T i)‖) * (C * K) := by
      refine φ.opNorm_le_bound (by positivity) fun x => ?_
      have hVx : x - (πR x : X) = (πV x : X) := (eq_sub_of_add_eq' (hdecomp x)).symm
      have hφx : φ x = φ (πR x : X) := by
        have h0 : φ (x - (πR x : X)) = 0 := by
          rw [hVx]
          exact (hM0_mem.mp hφM) _ (πV x).2
        simpa [sub_eq_zero] using h0
      obtain ⟨u, huP, hu_norm⟩ := hOMT (πR x)
      have huP' : ∑ i : Fin k, T i (u i) = (πR x : X) := by
        have h : P u = (πR x : X) := congrArg Subtype.val huP
        dsimp [P] at h
        rw [FunLike.coe_sum, Finset.sum_apply] at h
        simpa using h
      calc
        ‖φ x‖ = ‖φ (∑ i : Fin k, T i (u i))‖ := by rw [hφx, huP']
        _ = ‖∑ i : Fin k, (φ.comp (T i)) (u i)‖ := by simp [map_sum]
        _ ≤ ∑ i : Fin k, ‖(φ.comp (T i)) (u i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin k, ‖φ.comp (T i)‖ * ‖u i‖ :=
          Finset.sum_le_sum fun i _ => (φ.comp (T i)).le_opNorm (u i)
        _ ≤ ∑ i : Fin k, ‖φ.comp (T i)‖ * (C * K * ‖x‖) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc
            ‖u i‖ ≤ ‖u‖ := norm_le_pi_norm u i
            _ ≤ C * ‖πR x‖ := hu_norm
            _ ≤ C * (K * ‖x‖) := mul_le_mul_of_nonneg_left (hπR_bound x) hC_pos.le
            _ = C * K * ‖x‖ := by ring
        _ = (∑ i : Fin k, ‖φ.comp (T i)‖) * (C * K) * ‖x‖ := by
          rw [← Finset.sum_mul]; ring
    have hlt_self : ‖φ‖ < ‖φ‖ := by
      calc
        ‖φ‖ ≤ (∑ i : Fin k, ‖φ.comp (T i)‖) * (C * K) := hbound
        _ < ((k : ℝ) * (δ * ‖φ‖)) * (C * K) :=
          mul_lt_mul_of_pos_right hsum_lt (mul_pos hC_pos hK_pos)
        _ = ‖φ‖ := by
          dsimp [δ]
          have hne0 : (k : ℝ) * C * K ≠ 0 := hkC_pos.ne'
          field_simp [hne0]
    exact lt_irrefl _ hlt_self
  let M : ℕ → Submodule ℂ (StrongDual ℂ X) := dualAnnSeq M0 T
  have hM_fin : ∀ n : ℕ, Module.Finite ℂ (StrongDual ℂ X ⧸ M n) := by
    intro n
    induction n with
    | zero => exact hM0_fin
    | succ n ih =>
        let f : StrongDual ℂ X →ₗ[ℂ] (StrongDual ℂ X ⧸ M0) × (Fin k → (StrongDual ℂ X ⧸ M n)) :=
          { toFun := fun φ => (M0.mkQ φ, fun i => (M n).mkQ (dualStep (T i) φ))
            map_add' := fun φ ψ => by ext <;> simp
            map_smul' := fun c φ => by ext <;> simp }
        have hker : LinearMap.ker f = M (n + 1) := by
          ext φ
          rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff]
          change (M0.mkQ φ = 0 ∧ ∀ i : Fin k, (M n).mkQ (dualStep (T i) φ) = 0) ↔
            φ ∈ M0 ⊓ ⨅ i : Fin k, (M n).comap (dualStep (T i))
          simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf,
            Submodule.mem_iInf, Submodule.mem_comap]
        have : Module.Finite ℂ ((StrongDual ℂ X ⧸ M0) × (Fin k → (StrongDual ℂ X ⧸ M n))) :=
          Module.Finite.prod
        let q : (StrongDual ℂ X ⧸ M (n + 1)) →ₗ[ℂ]
            (StrongDual ℂ X ⧸ M0) × (Fin k → (StrongDual ℂ X ⧸ M n)) :=
          (M (n + 1)).liftQ f hker.symm.le
        refine Module.Finite.of_injective q ?_
        rw [← LinearMap.ker_eq_bot]
        exact Submodule.ker_liftQ_eq_bot (M (n + 1)) f hker.symm.le hker.le
  have hDual_inf : ¬ Module.Finite ℂ (StrongDual ℂ X) := _l70 hinf
  have hM_ne_bot : ∀ n : ℕ, M n ≠ ⊥ := by
    intro n hbot
    apply hDual_inf
    exact Module.Finite.equiv (Submodule.quotEquivOfEqBot (M n) hbot)
  have hind : ∀ n : ℕ, ∀ φ ∈ M n, φ ≠ 0 →
      ∃ w : Fin n → Fin k, δ ^ n * ‖φ‖ ≤ ‖φ.comp (List.ofFn (fun i : Fin n => T (w i))).prod‖ := by
    intro n
    induction n with
    | zero =>
        intro φ _ _
        refine ⟨Fin.elim0, ?_⟩
        simp only [pow_zero, one_mul, List.ofFn_zero, List.prod_nil]
        have hcomp1 : φ.comp (1 : X →L[ℂ] X) = φ := by ext x; rfl
        rw [hcomp1]
    | succ n ih =>
        intro φ hφ hφ0
        change φ ∈ M0 ⊓ ⨅ i : Fin k, (M n).comap (dualStep (T i)) at hφ
        have hφM0 : φ ∈ M0 := (Submodule.mem_inf.mp hφ).1
        obtain ⟨i0, hi0⟩ := hstep hφM0 hφ0
        have hφ'M : φ.comp (T i0) ∈ M n := by
          have h2 := (Submodule.mem_inf.mp hφ).2
          rw [Submodule.mem_iInf] at h2
          exact h2 i0
        have hφ'0 : φ.comp (T i0) ≠ 0 := by
          intro hzero
          have hle : δ * ‖φ‖ ≤ 0 := by simpa [hzero] using hi0
          exact hle.not_gt (mul_pos hδ_pos (norm_pos_iff.mpr hφ0))
        obtain ⟨w', hw'⟩ := ih (φ.comp (T i0)) hφ'M hφ'0
        refine ⟨Fin.cons (α := fun _ => Fin k) i0 w', ?_⟩
        have hprod : (List.ofFn (fun i : Fin (n + 1) => T ((Fin.cons (α := fun _ => Fin k) i0 w') i))).prod =
            T i0 * (List.ofFn (fun i : Fin n => T (w' i))).prod := by
          rw [List.ofFn_succ, List.prod_cons]
          congr 1
        have hcomp : φ.comp (T i0 * (List.ofFn (fun i : Fin n => T (w' i))).prod) =
            (φ.comp (T i0)).comp (List.ofFn (fun i : Fin n => T (w' i))).prod := by
          ext x
          rfl
        rw [hprod, hcomp]
        calc
          δ ^ (n + 1) * ‖φ‖ = δ ^ n * (δ * ‖φ‖) := by ring
          _ ≤ δ ^ n * ‖φ.comp (T i0)‖ := mul_le_mul_of_nonneg_left hi0 (pow_nonneg hδ_pos.le n)
          _ ≤ ‖(φ.comp (T i0)).comp (List.ofFn (fun i : Fin n => T (w' i))).prod‖ := hw'
  refine ⟨δ, hδ_pos, fun n => ?_⟩
  obtain ⟨φ, hφM, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hM_ne_bot n)
  obtain ⟨w, hw⟩ := hind n φ hφM hφ0
  refine ⟨w, ?_⟩
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hle : δ ^ n * ‖φ‖ ≤ ‖φ‖ * ‖(List.ofFn (fun i : Fin n => T (w i))).prod‖ :=
    hw.trans (ContinuousLinearMap.opNorm_comp_le φ _)
  nlinarith
theorem prime_of_just_infinite_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (hinf : ¬ Module.Finite ℂ B)
    (hjust : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG) :
    ∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0 := by
  classical
  intro a b hab
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  let mkTwoSided : B → Ideal B := fun c => Ideal.span (Set.range fun y : B => c * y)
  have htwo : ∀ c : B, (mkTwoSided c).IsTwoSided := by
    intro c
    refine ⟨fun {u} z hu => ?_⟩
    change u ∈ Submodule.span B (Set.range fun y : B => c * y) at hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨y, rfl⟩ := hw
        exact Ideal.subset_span ⟨y * z, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact (mkTwoSided c).zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ => simpa [add_mul] using (mkTwoSided c).add_mem ih₁ ih₂
    | smul r u _ ih =>
        change (r * u) * z ∈ mkTwoSided c
        rw [mul_assoc]
        exact (mkTwoSided c).smul_mem r ih
  have hmem_self : ∀ c : B, c ∈ mkTwoSided c := fun c =>
    Ideal.subset_span ⟨1, mul_one c⟩
  let Ia : Ideal B := mkTwoSided a
  let Ib : Ideal B := mkTwoSided b
  let Ka : Ideal B := Ia.topologicalClosure
  let Kb : Ideal B := Ib.topologicalClosure
  have hcl_two : ∀ {I : Ideal B}, I.IsTwoSided → @Ideal.IsTwoSided B _ I.topologicalClosure := by
    intro I hI
    refine ⟨fun {u} z hu => ?_⟩
    have hpre : IsClosed {w : B | w * z ∈ I.topologicalClosure} :=
      I.isClosed_topologicalClosure.preimage (continuous_mul_const z)
    have hsub : (I : Set B) ⊆ {w : B | w * z ∈ I.topologicalClosure} := fun w hw =>
      I.le_topologicalClosure (hI.mul_mem_of_left z hw)
    exact (closure_minimal hsub hpre) hu
  have hKa_ne : Ka ≠ ⊥ := fun h => ha (by
    have hmem : a ∈ Ka := Ia.le_topologicalClosure (hmem_self a)
    simpa [h] using hmem)
  have hKb_ne : Kb ≠ ⊥ := fun h => hb (by
    have hmem : b ∈ Kb := Ib.le_topologicalClosure (hmem_self b)
    simpa [h] using hmem)
  have hKa_fin : Module.Finite ℂ (B ⧸ Ka) :=
    hjust Ka (hcl_two (htwo a)) Ia.isClosed_topologicalClosure hKa_ne
  have hKb_fin : Module.Finite ℂ (B ⧸ Kb) :=
    hjust Kb (hcl_two (htwo b)) Ib.isClosed_topologicalClosure hKb_ne
  let N : Ideal B := Ka ⊓ Kb
  have hN_closed : IsClosed (N : Set B) :=
    Ia.isClosed_topologicalClosure.inter Ib.isClosed_topologicalClosure
  have hN_fin : Module.Finite ℂ (B ⧸ N) := by
    let g : B →ₗ[ℂ] (B ⧸ Ka) × (B ⧸ Kb) :=
      { toFun := fun x => (Ka.mkQ x, Kb.mkQ x)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hker : LinearMap.ker g = (N.restrictScalars ℂ) := by
      ext x
      simp [g, N, LinearMap.mem_ker, Prod.ext_iff, Submodule.Quotient.mk_eq_zero,
        Submodule.restrictScalars_mem]
    have hker_le : N.restrictScalars ℂ ≤ LinearMap.ker g := hker.symm.le
    let q : (B ⧸ N.restrictScalars ℂ) →ₗ[ℂ] (B ⧸ Ka) × (B ⧸ Kb) :=
      (N.restrictScalars ℂ).liftQ g hker_le
    have hq_inj : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot (N.restrictScalars ℂ) g hker_le hker.le
    let e : (B ⧸ N) ≃ₗ[ℂ] (B ⧸ N.restrictScalars ℂ) :=
      (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm
    exact Module.Finite.of_injective (q.comp e.toLinearMap) (hq_inj.comp e.injective)
  have hKaKb_zero : ∀ u ∈ Ka, ∀ v ∈ Kb, u * v = 0 := by
    have h0_gen : ∀ v ∈ Ib, ∀ y : B, (a * y) * v = 0 := by
      intro v hv
      change v ∈ Submodule.span B (Set.range fun z : B => b * z) at hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
          intro y
          obtain ⟨z, rfl⟩ := hw
          calc
            (a * y) * (b * z) = (a * y * b) * z := by simp only [mul_assoc]
            _ = 0 * z := by rw [hab y]
            _ = 0 := zero_mul z
      | zero => intro y; simp
      | add v₁ v₂ _ _ ih₁ ih₂ => intro y; simp [mul_add, ih₁ y, ih₂ y]
      | smul r v₁ _ ih =>
          intro y
          change (a * y) * (r * v₁) = 0
          simpa [mul_assoc] using ih (y * r)
    have h0 : ∀ u ∈ Ia, ∀ v ∈ Ib, u * v = 0 := by
      intro u hu v hv
      change u ∈ Submodule.span B (Set.range fun y : B => a * y) at hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
          obtain ⟨y, rfl⟩ := hw
          exact h0_gen v hv y
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
      | smul r u₁ _ ih =>
          change (r * u₁) * v = 0
          rw [mul_assoc, ih, mul_zero]
    have h1 : ∀ u ∈ Ia, ∀ v ∈ Kb, u * v = 0 := by
      intro u hu v hv
      have hpre : IsClosed {w : B | u * w = 0} :=
        isClosed_singleton.preimage (continuous_const_mul u)
      exact (closure_minimal (fun w hw => h0 u hu w hw) hpre) hv
    intro u hu v hv
    have hpre : IsClosed {w : B | w * v = 0} :=
      isClosed_singleton.preimage (continuous_mul_const v)
    exact (closure_minimal (fun w hw => h1 w hw v hv) hpre) hu
  have hNN : ∀ u ∈ N, ∀ v ∈ N, u * v = 0 := fun u hu v hv =>
    hKaKb_zero u hu.1 v hv.2
  obtain ⟨F, hF⟩ := h91 N hN_closed hN_fin
  have hN_sub_fin : Module.Finite ℂ N := by
    let term : F → ((F → (B ⧸ N)) →ₗ[ℂ] N) := fun f =>
      let mapB : B →ₗ[ℂ] N :=
        { toFun := fun c => ⟨c * f.1, N.mul_mem_left c (by rw [← hF]; exact Ideal.subset_span f.2)⟩
          map_add' := fun c₁ c₂ => Subtype.ext (add_mul c₁ c₂ f.1)
          map_smul' := fun r c => Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
      let mapQ : (B ⧸ N) →ₗ[ℂ] N :=
        ((N.restrictScalars ℂ).liftQ mapB fun c hc => by
          rw [LinearMap.mem_ker]
          exact Subtype.ext (hNN c hc f.1 (by rw [← hF]; exact Ideal.subset_span f.2))).comp
          (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm.toLinearMap
      mapQ.comp (LinearMap.proj f)
    let ψ : (F → (B ⧸ N)) →ₗ[ℂ] N := ∑ f : F, term f
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span B (F : Set B) := by
        change x ∈ (Ideal.span (F : Set B) : Ideal B)
        rwa [hF]
      rw [Submodule.mem_span_finset] at hx'
      obtain ⟨c, -, hc⟩ := hx'
      refine ⟨fun f => N.mkQ (c f.1), Subtype.ext ?_⟩
      have hterm : ∀ f : F, (term f (fun g => N.mkQ (c g.1)) : B) = c f.1 * f.1 := fun f => rfl
      simp only [ψ, LinearMap.coe_sum, Finset.sum_apply, Submodule.coe_sum, hterm]
      simpa [smul_eq_mul] using (Finset.sum_coe_sort F (fun a => c a * a)).trans hc
    exact Module.Finite.of_surjective ψ hψ_surj
  have : Module.Finite ℂ (N.restrictScalars ℂ) := hN_sub_fin
  have : Module.Finite ℂ (B ⧸ N.restrictScalars ℂ) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ N).symm
  exact hinf (Module.Finite.of_submodule_quotient (N.restrictScalars ℂ))
theorem zero_radical_center_of_just_infinite_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (hjust : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hClosedOfClFG : ∀ I : Ideal B, (Submodule.topologicalClosure I).FG → IsClosed (I : Set B)) :
    ∀ z ∈ Ring.jacobson B, (∀ x : B, z * x = x * z) → z = 0 := by
  classical
  intro z hz hcent
  by_contra hz0
  let I : Ideal B := Ideal.span {z}
  have hI_two : I.IsTwoSided := by
    refine ⟨fun {u} y hu => ?_⟩
    change u ∈ Submodule.span B ({z} : Set B) at hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
        rw [Set.mem_singleton_iff.mp hw, hcent y]
        exact I.mul_mem_left y (Ideal.subset_span (Set.mem_singleton z))
    | zero => rw [zero_mul]; exact I.zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ => simpa [add_mul] using I.add_mem ih₁ ih₂
    | smul r u₁ _ ih =>
        change (r * u₁) * y ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left r ih
  let K : Ideal B := I.topologicalClosure
  have hK_two : K.IsTwoSided := by
    refine ⟨fun {u} y hu => ?_⟩
    have hpre : IsClosed {w : B | w * y ∈ K} :=
      I.isClosed_topologicalClosure.preimage (continuous_mul_const y)
    have hsub : (I : Set B) ⊆ {w : B | w * y ∈ K} := fun w hw =>
      I.le_topologicalClosure (hI_two.mul_mem_of_left y hw)
    exact (closure_minimal hsub hpre) hu
  have hzI : z ∈ I := Ideal.subset_span (Set.mem_singleton z)
  have hK_ne : K ≠ ⊥ := fun h => hz0 (by
    have hmem : z ∈ K := I.le_topologicalClosure hzI
    simpa [h] using hmem)
  have hK_fin : Module.Finite ℂ (B ⧸ K) := hjust K hK_two I.isClosed_topologicalClosure hK_ne
  have hK_fg : K.FG := h91 K I.isClosed_topologicalClosure hK_fin
  have hI_closed : IsClosed (I : Set B) := hClosedOfClFG I hK_fg
  have hK_eq_I : K = I := SetLike.coe_injective hI_closed.closure_eq
  have hI_fin : Module.Finite ℂ (B ⧸ I) := by rwa [← hK_eq_I]
  let T : Fin 1 → (B →L[ℂ] B) := fun _ => mulRightCLM z
  have hrange_eq : LinearMap.range (∑ i : Fin 1, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin 1 → B) →ₗ[ℂ] B) =
      I.restrictScalars ℂ := by
    ext x
    simp only [Fin.sum_univ_one, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe, T, mulRightCLM_apply, Submodule.restrictScalars_mem]
    change (∃ f : Fin 1 → B, f 0 * z = x) ↔ x ∈ Submodule.span B ({z} : Set B)
    rw [Submodule.mem_span_singleton]
    simp only [smul_eq_mul]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨f 0, rfl⟩
    · rintro ⟨b, rfl⟩; exact ⟨fun _ => b, rfl⟩
  have hclosed' : IsClosed (LinearMap.range (∑ i : Fin 1, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin 1 → B) →ₗ[ℂ] B) : Set B) := by
    rw [hrange_eq]; exact hI_closed
  have hfincodim' : Module.Finite ℂ (B ⧸ LinearMap.range (∑ i : Fin 1, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin 1 → B) →ₗ[ℂ] B)) :=
    Module.Finite.equiv ((Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.trans
      (Submodule.quotEquivOfEq _ _ hrange_eq).symm)
  obtain ⟨δ, hδ_pos, hJSR⟩ := _l3 hinf T hclosed' hfincodim'
  apply _l18 hz hδ_pos
  intro n
  obtain ⟨w, hw⟩ := hJSR n
  have hprod : (List.ofFn (fun i : Fin n => T (w i))).prod = mulRightCLM (z ^ n) := by
    have hlist : List.ofFn (fun i : Fin n => T (w i)) =
        (List.replicate n z).map mulRightCLM := by
      rw [List.map_replicate]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [T]
    rw [hlist, _l43]
    simp
  rw [hprod] at hw
  exact hw.trans (_l42 (z ^ n))
theorem rad_pow_properties_and_pos_JSR {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (hjust : ∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K))
    (hfinJ : Module.Finite ℂ (B ⧸ Ring.jacobson B))
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hClosedOfClFG : ∀ I : Ideal B, (Submodule.topologicalClosure I).FG → IsClosed (I : Set B))
    (hMaxClosed : ∀ M : Ideal B, M.IsMaximal → IsClosed (M : Set B)) :
    (∀ n : ℕ, IsClosed (((Ring.jacobson B) ^ n : Ideal B) : Set B)) ∧
    (∀ n : ℕ, Module.Finite ℂ (B ⧸ ((Ring.jacobson B) ^ n : Ideal B))) ∧
    (∀ n : ℕ, (Ring.jacobson B) ^ (n + 1) < (Ring.jacobson B) ^ n) ∧
    ((⨅ n : ℕ, (Ring.jacobson B) ^ n) = ⊥) ∧
    (∀ F : Finset B, Ideal.span (F : Set B) = Ring.jacobson B →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ w : Fin n → B,
        (∀ i, w i ∈ F) ∧ δ ^ n ≤ ‖(List.ofFn w).prod‖) := by
  classical
  let J : Ideal B := Ring.jacobson B
  have hJ_closed : IsClosed (J : Set B) := by
    change IsClosed ((Ring.jacobson B : Ideal B) : Set B)
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.coe_sInf]
    exact isClosed_biInter fun M hM => hMaxClosed M hM
  have hone_mul_J : (1 : Ideal B) * J = J :=
    le_antisymm Ideal.mul_le_right fun x hx => by
      have h1 : (1 : B) ∈ (1 : Ideal B) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
      simpa using Ideal.mul_mem_mul h1 hx
  have hJ_mul_one : J * (1 : Ideal B) = J :=
    le_antisymm Ideal.mul_le_left fun x hx => by
      have h1 : (1 : B) ∈ (1 : Ideal B) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
      simpa using Ideal.mul_mem_mul hx h1
  have hpow_comm : ∀ n : ℕ, J ^ n * J = J * J ^ n := by
    intro n
    induction n with
    | zero =>
        rw [Submodule.pow_zero, hone_mul_J, hJ_mul_one]
    | succ n ih =>
        rw [Submodule.pow_succ, ih, mul_assoc, ih]
  have hpow_succ' : ∀ n : ℕ, J ^ (n + 1) = J * J ^ n := by
    intro n
    rw [Submodule.pow_succ, hpow_comm n]
  have hpow_two : ∀ n : ℕ, (J ^ n).IsTwoSided := by
    intro n
    induction n with
    | zero =>
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        exact ⟨fun _ _ => Submodule.mem_top⟩
    | succ n ih =>
        rw [Submodule.pow_succ]
        refine ⟨fun {u} b hu => ?_⟩
        refine Submodule.mul_induction_on hu ?_ ?_
        · intro x hx y hy
          rw [mul_assoc]
          exact Ideal.mul_mem_mul hx (Ideal.IsTwoSided.mul_mem_of_left b hy)
        · intro x y hx hy
          rw [add_mul]
          exact (J ^ n * J).add_mem hx hy
  have hpow_closed_fin : ∀ n : ℕ, IsClosed (((J ^ n : Ideal B) : Set B)) ∧
      Module.Finite ℂ (B ⧸ (J ^ n : Ideal B)) := by
    intro n
    induction n with
    | zero =>
        rw [Submodule.pow_zero, Ideal.one_eq_top]
        refine ⟨isClosed_univ, Module.finite_def.mpr ⟨∅, ?_⟩⟩
        ext q
        simp [Subsingleton.elim q 0]
    | succ n ih =>
        obtain ⟨hCn, hFn⟩ := ih
        obtain ⟨Fn, hFn_gen⟩ := h91 (J ^ n) hCn hFn
        have hle : (J ^ (n + 1)).restrictScalars ℂ ≤ (J ^ n).restrictScalars ℂ := by
          rw [hpow_succ']
          exact Ideal.mul_le_right
        let π : (B ⧸ J ^ (n + 1)) →ₗ[ℂ] (B ⧸ J ^ n) :=
          (Submodule.Quotient.restrictScalarsEquiv ℂ (J ^ n)).toLinearMap.comp
            (((J ^ (n + 1)).restrictScalars ℂ).mapQ ((J ^ n).restrictScalars ℂ) LinearMap.id hle |>.comp
              (Submodule.Quotient.restrictScalarsEquiv ℂ (J ^ (n + 1))).symm.toLinearMap)
        have hπ_surj : Function.Surjective π := by
          intro q
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact ⟨(J ^ (n + 1)).mkQ b, rfl⟩
        have hker_fin : Module.Finite ℂ (LinearMap.ker π) := by
          let term : Fn → ((Fn → (B ⧸ J)) →ₗ[ℂ] LinearMap.ker π) := fun f =>
            let mapB : B →ₗ[ℂ] LinearMap.ker π :=
              { toFun := fun b =>
                  ⟨(J ^ (n + 1)).mkQ (b * f.1), by
                    rw [LinearMap.mem_ker]
                    have hb : b * f.1 ∈ J ^ n :=
                      (J ^ n).mul_mem_left b (by rw [← hFn_gen]; exact Ideal.subset_span f.2)
                    change ((J ^ n).mkQ (b * f.1)) = 0
                    exact (Submodule.Quotient.mk_eq_zero (J ^ n)).mpr hb⟩
                map_add' := fun b₁ b₂ => Subtype.ext (by simp [add_mul])
                map_smul' := fun r b => Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
            let mapQ : (B ⧸ J) →ₗ[ℂ] LinearMap.ker π :=
              ((J.restrictScalars ℂ).liftQ mapB fun b hb => by
                rw [LinearMap.mem_ker]
                apply Subtype.ext
                have hbJ : b ∈ J := hb
                have hmem : b * f.1 ∈ J ^ (n + 1) := by
                  rw [hpow_succ']
                  exact Ideal.mul_mem_mul hbJ (by rw [← hFn_gen]; exact Ideal.subset_span f.2)
                change (J ^ (n + 1)).mkQ (b * f.1) = 0
                exact (Submodule.Quotient.mk_eq_zero (J ^ (n + 1))).mpr hmem).comp
                (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.toLinearMap
            mapQ.comp (LinearMap.proj f)
          let ψ : (Fn → (B ⧸ J)) →ₗ[ℂ] LinearMap.ker π := ∑ f : Fn, term f
          have hψ_surj : Function.Surjective ψ := by
            rintro ⟨q, hq⟩
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            have hx : x ∈ J ^ n := by
              rw [LinearMap.mem_ker] at hq
              have hq' : (J ^ n).mkQ x = 0 := hq
              exact (Submodule.Quotient.mk_eq_zero (J ^ n)).mp hq'
            rw [← hFn_gen] at hx
            change x ∈ Submodule.span B (Fn : Set B) at hx
            rw [Submodule.mem_span_finset] at hx
            obtain ⟨c, -, hc⟩ := hx
            refine ⟨fun f => J.mkQ (c f.1), Subtype.ext ?_⟩
            have hterm : ∀ f : Fn, (term f (fun g => J.mkQ (c g.1)) : B ⧸ J ^ (n + 1)) =
                (J ^ (n + 1)).mkQ (c f.1 * f.1) := fun f => rfl
            simp only [ψ, LinearMap.coe_sum, Finset.sum_apply, Submodule.coe_sum, hterm, ← map_sum]
            change (J ^ (n + 1)).mkQ (∑ f : Fn, c f.1 * f.1) = (J ^ (n + 1)).mkQ x
            congr 1
            simp_rw [← smul_eq_mul]
            exact (Finset.sum_coe_sort Fn (fun a => c a • a)).trans hc
          have : Module.Finite ℂ (Fn → (B ⧸ J)) := Module.Finite.pi
          exact Module.Finite.of_surjective ψ hψ_surj
        have : Module.Finite ℂ ((B ⧸ J ^ (n + 1)) ⧸ LinearMap.ker π) :=
          Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective π hπ_surj).symm
        have hF_succ : Module.Finite ℂ (B ⧸ J ^ (n + 1)) :=
          Module.Finite.of_submodule_quotient (LinearMap.ker π)
        let K : Ideal B := (J ^ (n + 1)).topologicalClosure
        have hleK : (J ^ (n + 1)).restrictScalars ℂ ≤ K.restrictScalars ℂ :=
          (J ^ (n + 1)).le_topologicalClosure
        let qK : (B ⧸ J ^ (n + 1)) →ₗ[ℂ] (B ⧸ K) :=
          (Submodule.Quotient.restrictScalarsEquiv ℂ K).toLinearMap.comp
            (((J ^ (n + 1)).restrictScalars ℂ).mapQ (K.restrictScalars ℂ) LinearMap.id hleK |>.comp
              (Submodule.Quotient.restrictScalarsEquiv ℂ (J ^ (n + 1))).symm.toLinearMap)
        have hqK_surj : Function.Surjective qK := by
          intro y
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          exact ⟨(J ^ (n + 1)).mkQ b, rfl⟩
        have hK_fin : Module.Finite ℂ (B ⧸ K) := Module.Finite.of_surjective qK hqK_surj
        have hK_fg : K.FG := h91 K (J ^ (n + 1)).isClosed_topologicalClosure hK_fin
        exact ⟨hClosedOfClFG (J ^ (n + 1)) hK_fg, hF_succ⟩
  have hClosed : ∀ n : ℕ, IsClosed (((J ^ n : Ideal B) : Set B)) := fun n => (hpow_closed_fin n).1
  have hFin : ∀ n : ℕ, Module.Finite ℂ (B ⧸ (J ^ n : Ideal B)) := fun n => (hpow_closed_fin n).2
  have hmul_eq_smul : ∀ I K : Ideal B, (I * K : Submodule B B) = I • K := fun I K =>
    le_antisymm
      (Ideal.mul_le.mpr fun _ ha _ hb => Submodule.smul_mem_smul ha hb)
      (Submodule.smul_le.mpr fun _ ha _ hb => Ideal.mul_mem_mul ha hb)
  have hStrict : ∀ n : ℕ, J ^ (n + 1) < J ^ n := by
    intro n
    have hle : J ^ (n + 1) ≤ J ^ n := by rw [hpow_succ']; exact Ideal.mul_le_right
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hfg : (J ^ n).FG := h91 (J ^ n) (hClosed n) (hFin n)
    have hsmul : (J ^ n : Submodule B B) ≤ J • (J ^ n : Submodule B B) := by
      conv_lhs => rw [← heq, hpow_succ', hmul_eq_smul]
    have hbot : J ^ n = ⊥ := Submodule.FG.eq_bot_of_le_jacobson_smul hfg hsmul
    have hB_fin : Module.Finite ℂ B := by
      have hfn : Module.Finite ℂ (B ⧸ (J ^ n : Ideal B)) := hFin n
      rw [hbot] at hfn
      have : Module.Finite ℂ (B ⧸ (⊥ : Ideal B).restrictScalars ℂ) :=
        Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ (⊥ : Ideal B)).symm
      exact Module.Finite.equiv (Submodule.quotEquivOfEqBot ((⊥ : Ideal B).restrictScalars ℂ) rfl)
    exact hinf hB_fin
  have hSep : (⨅ n : ℕ, J ^ n) = ⊥ := by
    let Kinf : Ideal B := ⨅ n : ℕ, J ^ n
    by_contra hne
    have hK_closed : IsClosed (Kinf : Set B) := by
      dsimp [Kinf]
      rw [Submodule.coe_iInf]
      exact isClosed_iInter hClosed
    have hK_two : Kinf.IsTwoSided := by
      refine ⟨fun {u} y hu => ?_⟩
      rw [Submodule.mem_iInf] at hu ⊢
      intro n
      exact (hpow_two n).mul_mem_of_left y (hu n)
    have hK_fin : Module.Finite ℂ (B ⧸ Kinf) := hjust Kinf hK_two hK_closed hne
    have : IsArtinian ℂ (B ⧸ Kinf) := inferInstance
    let chain : ℕ →o (Submodule ℂ (B ⧸ Kinf))ᵒᵈ :=
      { toFun := fun n => OrderDual.toDual (((J ^ n).restrictScalars ℂ).map (Kinf.mkQ.restrictScalars ℂ))
        monotone' := fun m n hmn => by
          change ((J ^ n).restrictScalars ℂ).map (Kinf.mkQ.restrictScalars ℂ) ≤
            ((J ^ m).restrictScalars ℂ).map (Kinf.mkQ.restrictScalars ℂ)
          exact Submodule.map_mono (Ideal.pow_le_pow_right hmn) }
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes chain
    have heq_map : ((J ^ N).restrictScalars ℂ).map (Kinf.mkQ.restrictScalars ℂ) =
        ((J ^ (N + 1)).restrictScalars ℂ).map (Kinf.mkQ.restrictScalars ℂ) :=
      congrArg OrderDual.ofDual (hN (N + 1) (Nat.le_succ N))
    have hker_le_N : LinearMap.ker (Kinf.mkQ.restrictScalars ℂ) ≤ (J ^ N).restrictScalars ℂ := by
      simpa [Submodule.ker_mkQ] using iInf_le (fun k => J ^ k) N
    have hker_le_N1 : LinearMap.ker (Kinf.mkQ.restrictScalars ℂ) ≤ (J ^ (N + 1)).restrictScalars ℂ := by
      simpa [Submodule.ker_mkQ] using iInf_le (fun k => J ^ k) (N + 1)
    have hcomap := congrArg (Submodule.comap (Kinf.mkQ.restrictScalars ℂ)) heq_map
    rw [Submodule.comap_map_eq_self hker_le_N, Submodule.comap_map_eq_self hker_le_N1] at hcomap
    have hEq : J ^ (N + 1) = J ^ N := SetLike.coe_injective (by simpa using congrArg SetLike.coe hcomap.symm)
    exact (hStrict N).ne hEq
  have hJSR_F : ∀ F : Finset B, Ideal.span (F : Set B) = J →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ w : Fin n → B,
        (∀ i, w i ∈ F) ∧ δ ^ n ≤ ‖(List.ofFn w).prod‖ := by
    intro F hF
    let k := F.card
    let e : Fin k ≃ F := F.equivFin.symm
    let T : Fin k → (B →L[ℂ] B) := fun i => mulRightCLM (e i).1
    have hrange_eq : LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → B) →ₗ[ℂ] B) =
        J.restrictScalars ℂ := by
      rw [← hF]
      ext y
      simp only [LinearMap.mem_range, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        ContinuousLinearMap.coe_coe, T, mulRightCLM_apply, Submodule.restrictScalars_mem]
      change (∃ f : Fin k → B, ∑ i : Fin k, f i * (e i).1 = y) ↔ y ∈ Submodule.span B (F : Set B)
      rw [Submodule.mem_span_finset]
      constructor
      · rintro ⟨f, rfl⟩
        refine ⟨fun b => if hb : b ∈ F then f (F.equivFin ⟨b, hb⟩) else 0,
          fun b hb => by by_contra hnot; exact hb (dif_neg hnot), ?_⟩
        rw [← Finset.sum_coe_sort F (fun b => (if hb : b ∈ F then f (F.equivFin ⟨b, hb⟩) else 0) • b)]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [e, smul_eq_mul]
      · rintro ⟨c, -, rfl⟩
        refine ⟨fun i => c (e i).1, ?_⟩
        rw [← Finset.sum_coe_sort F (fun b => c b • b), ← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [e, smul_eq_mul]
    have hclosed' : IsClosed (LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → B) →ₗ[ℂ] B) : Set B) := by
      rw [hrange_eq]; exact hJ_closed
    have hfincodim' : Module.Finite ℂ (B ⧸ LinearMap.range (∑ i : Fin k, (T i).toLinearMap.comp (LinearMap.proj i) : (Fin k → B) →ₗ[ℂ] B)) :=
      Module.Finite.equiv ((Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.trans
        (Submodule.quotEquivOfEq _ _ hrange_eq).symm)
    obtain ⟨δ, hδ_pos, hJSR⟩ := _l3 hinf T hclosed' hfincodim'
    refine ⟨δ, hδ_pos, fun n => ?_⟩
    obtain ⟨v, hv⟩ := hJSR n
    let w : Fin n → B := fun i => (e (v i.rev)).1
    refine ⟨w, fun i => (e (v i.rev)).2, ?_⟩
    have hlist : List.ofFn (fun i : Fin n => T (v i)) =
        (List.ofFn (fun i : Fin n => (e (v i)).1)).map mulRightCLM := by
      rw [List.map_ofFn]
      rfl
    have hrev : (List.ofFn (fun i : Fin n => (e (v i)).1)).reverse = List.ofFn w := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, w, Fin.rev]
      exact congrArg (fun j => (e (v j)).1) (Fin.ext (by
        dsimp
        omega))
    have hprod : (List.ofFn (fun i : Fin n => T (v i))).prod =
        mulRightCLM (List.ofFn w).prod := by
      rw [hlist, _l43, hrev]
    rw [hprod] at hv
    exact hv.trans (_l42 _)
  exact ⟨hClosed, hFin, hStrict, hSep, hJSR_F⟩
end R3ModC
namespace DZ
variable {K P W : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup W] [Module K W]
theorem _l16 (E : Submodule K (P × W))
    [Module.Finite K (P ⧸ E.map (LinearMap.fst K P W))]
    [Module.Finite K (W ⧸ E.comap (LinearMap.inr K P W))] :
    Module.Finite K ((P × W) ⧸ E) := by
  let U := E.map (LinearMap.fst K P W)
  let V := E.comap (LinearMap.inr K P W)
  let injectVertical : (W ⧸ V) →ₗ[K] ((P × W) ⧸ E) :=
    V.mapQ E (LinearMap.inr K P W) le_rfl
  let projectFirst : ((P × W) ⧸ E) →ₗ[K] (P ⧸ U) :=
    E.mapQ U (LinearMap.fst K P W) (Submodule.le_comap_map _ _)
  apply Module.Finite.of_exact (f := injectVertical) (g := projectFirst)
  · intro z
    obtain ⟨⟨p, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective E z
    constructor
    · intro hz
      change (Submodule.Quotient.mk p : P ⧸ U) = 0 at hz
      obtain ⟨⟨p', w'⟩, he, hp⟩ := (Submodule.Quotient.mk_eq_zero U).mp hz
      change p' = p at hp
      subst p'
      refine ⟨Submodule.Quotient.mk (w - w'), ?_⟩
      change (Submodule.Quotient.mk (0, w - w') : (P × W) ⧸ E) =
        Submodule.Quotient.mk (p, w)
      symm
      apply (Submodule.Quotient.eq E).mpr
      simpa using he
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective V y
      rw [← hy]
      change (Submodule.Quotient.mk (0 : P) : P ⧸ U) = 0
      simp
  · intro z
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective U z
    exact ⟨Submodule.Quotient.mk (p, 0), rfl⟩
end DZ
namespace DZ.ScalarGraph
variable {𝕜 B V D W : Type*} [Field 𝕜] [Ring B] [Algebra 𝕜 B]
  [AddCommGroup V] [Module 𝕜 V] [Module B V] [IsScalarTower 𝕜 B V]
  [AddCommGroup D] [Module 𝕜 D] [Module B D] [IsScalarTower 𝕜 B D]
  [AddCommGroup W] [Module 𝕜 W] [Module B W] [IsScalarTower 𝕜 B W]
theorem zero_of_finite_test [Module.Finite 𝕜 D] (q : V →ₗ[B] D) (g : V →ₗ[B] W)
    (hker : q.ker ≤ g.ker)
    (hW : ∀ P : Submodule B W, Module.Finite 𝕜 P → P = ⊥) : g = 0 := by
  let e := q.quotKerEquivRange.restrictScalars 𝕜
  have : Module.Finite 𝕜 q.range := Module.Finite.of_injective
    (q.range.subtype.restrictScalars 𝕜) Subtype.val_injective
  have : Module.Finite 𝕜 (V ⧸ q.ker) := Module.Finite.equiv e.symm
  let d := q.ker.liftQ g hker
  have : Module.Finite 𝕜 d.range := Module.Finite.of_surjective
    (d.rangeRestrict.restrictScalars 𝕜) d.surjective_rangeRestrict
  have hd : d = 0 := LinearMap.range_eq_bot.mp (hW d.range inferInstance)
  ext x
  exact DFunLike.congr_fun hd (q.ker.mkQ x)
theorem cofinite_map_is_coordinate_sum {n : ℕ} [SMulCommClass B 𝕜 W]
    (U : Submodule B (Fin n → W)) [Module.Finite 𝕜 ((Fin n → W) ⧸ U)]
    (f : U →ₗ[B] W)
    (hscalar : ∀ (Y : Submodule B W), Module.Finite 𝕜 (W ⧸ Y) →
      ∀ h : Y →ₗ[B] W, ∃ c : 𝕜, ∀ y : Y, h y = c • (y : W))
    (hW : ∀ P : Submodule B W, Module.Finite 𝕜 P → P = ⊥) :
    ∃ c : Fin n → 𝕜, ∀ u : U, f u = ∑ i, c i • (u : Fin n → W) i := by
  classical
  let single (i : Fin n) := LinearMap.single B (fun _ : Fin n => W) i
  let tests : W →ₗ[B] (Fin n → ((Fin n → W) ⧸ U)) :=
    LinearMap.pi fun i => U.mkQ.comp (single i)
  let Y := tests.ker
  have : Module.Finite 𝕜 tests.range := Module.Finite.of_injective
    (tests.range.subtype.restrictScalars 𝕜) Subtype.val_injective
  have hY : Module.Finite 𝕜 (W ⧸ Y) :=
    Module.Finite.equiv (tests.quotKerEquivRange.restrictScalars 𝕜).symm
  have hsingle (i : Fin n) (y : Y) : single i y.val ∈ U := by
    have h := congrFun (LinearMap.mem_ker.mp y.property) i
    exact (Submodule.Quotient.mk_eq_zero U).mp h
  let insertCoord (i : Fin n) : Y →ₗ[B] U :=
    ((single i).comp Y.subtype).codRestrict U (hsingle i)
  choose c hc using fun i => hscalar Y hY (f.comp (insertCoord i))
  let combination : U →ₗ[B] W := ∑ i, c i • (LinearMap.proj i).comp U.subtype
  have hcomb (u : U) : combination u = ∑ i, c i • (u : Fin n → W) i := by
    simp [combination, LinearMap.sum_apply]
  let q : U →ₗ[B] (Fin n → (W ⧸ Y)) :=
    LinearMap.pi fun i => Y.mkQ.comp ((LinearMap.proj i).comp U.subtype)
  have hker : q.ker ≤ (f - combination).ker := by
    intro u hu
    have huY (i : Fin n) : (u : Fin n → W) i ∈ Y := by
      have h := congrFun (LinearMap.mem_ker.mp hu) i
      exact (Submodule.Quotient.mk_eq_zero Y).mp h
    let y (i : Fin n) : Y := ⟨u.val i, huY i⟩
    have hdecomp : ∑ i, insertCoord i (y i) = u := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact LinearMap.sum_single_apply (fun _ : Fin n => W) (u : Fin n → W)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hcomb]
    calc
      f u = ∑ i, f (insertCoord i (y i)) := by conv_lhs => rw [← hdecomp, map_sum]
      _ = ∑ i, c i • (u : Fin n → W) i := Finset.sum_congr rfl fun i _ => hc i (y i)
  have hzero := zero_of_finite_test q (f - combination) hker hW
  exact ⟨c, fun u => (DFunLike.congr_fun (sub_eq_zero.mp hzero) u).trans (hcomb u)⟩
end DZ.ScalarGraph
namespace DZ
variable {K B W : Type*} [Field K] [Ring B] [Algebra K B]
  [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W] [SMulCommClass B K W]
theorem _l76
    (hcofinite : ∀ Y : Submodule B W, Y ≠ ⊥ → Module.Finite K (W ⧸ Y))
    (hscalar : ∀ (Y : Submodule B W), Module.Finite K (W ⧸ Y) →
      ∀ f : Y →ₗ[B] W, ∃ c : K, ∀ y : Y, f y = c • (y : W))
    (hW : ∀ Y : Submodule B W, Module.Finite K Y → Y = ⊥)
    {n : ℕ} (w : Fin n → W) (hw : LinearIndependent K w) :
    Module.Finite K ((Fin n → W) ⧸ (LinearMap.toSpanSingleton B _ w).range) := by
  classical
  induction n with
  | zero => infer_instance
  | succ n ih =>
    obtain ⟨htail, hhead⟩ := linearIndependent_finSucc.mp hw
    let q := LinearMap.toSpanSingleton B _ (Fin.tail w)
    let z := LinearMap.toSpanSingleton B _ (w 0)
    let E := (q.prod z).range
    let V := E.comap (LinearMap.inr B (Fin n → W) W)
    have hq : Module.Finite K ((Fin n → W) ⧸ q.range) := ih _ htail
    have hV : V ≠ ⊥ := by
      intro hbot
      have hker : q.ker ≤ z.ker := by
        intro b hb
        have hmem : z b ∈ V := ⟨b, Prod.ext (LinearMap.mem_ker.mp hb) rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      let f := (q.ker.liftQ z hker).comp q.quotKerEquivRange.symm.toLinearMap
      obtain ⟨c, hc⟩ := ScalarGraph.cofinite_map_is_coordinate_sum q.range f hscalar hW
      have heq := hc (q.rangeRestrict 1)
      have hf : f (q.rangeRestrict 1) = z 1 := by
        change q.ker.liftQ z hker (q.quotKerEquivRange.symm ⟨q 1, _⟩) = z 1
        rw [LinearMap.quotKerEquivRange_symm_apply_image]
        rfl
      rw [hf] at heq
      change z 1 = ∑ i, c i • q 1 i at heq
      simp only [q, z, LinearMap.toSpanSingleton_apply_one] at heq
      apply hhead
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hproj : (E.restrictScalars K).map (LinearMap.fst K (Fin n → W) W) =
        q.range.restrictScalars K := by
      ext x
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨(q b, z b), ⟨b, rfl⟩, rfl⟩
    have : Module.Finite K ((Fin n → W) ⧸
        (E.restrictScalars K).map (LinearMap.fst K (Fin n → W) W)) := by
      rw [hproj]; exact hq
    have : Module.Finite K (W ⧸ (E.restrictScalars K).comap (LinearMap.inr K (Fin n → W) W)) :=
      hcofinite V hV
    have : Module.Finite K (((Fin n → W) × W) ⧸ E) :=
      _l16 (E.restrictScalars K)
    let join : ((Fin n → W) × W) →ₗ[B] (Fin (n+1) → W) :=
      { toFun := fun p => Fin.cons p.2 p.1
        map_add' := by intro p r; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        map_smul' := by intro b p; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
    let full := LinearMap.toSpanSingleton B _ w
    have hj : E ≤ full.range.comap join := by
      rintro _ ⟨b, rfl⟩
      refine ⟨b, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    apply Module.Finite.of_surjective ((E.mapQ full.range join hj).restrictScalars K)
    intro t
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective full.range t
    refine ⟨E.mkQ (Fin.tail u, u 0), ?_⟩
    change full.range.mkQ (Fin.cons (u 0) (Fin.tail u)) = full.range.mkQ u
    rw [Fin.cons_self_tail]
end DZ
namespace DZ
open Topology Metric
noncomputable section
private lemma _l73 {A : Type*} [NormedRing A]
    (J : Ideal A) [J.IsTwoSided] (x y : A ⧸ J) :
    @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm (x * y) ≤
      @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm x *
        @norm (A ⧸ J) (Submodule.Quotient.seminormedAddCommGroup J).toNorm y := by
  let _ : SeminormedAddCommGroup (A ⧸ J) := Submodule.Quotient.seminormedAddCommGroup J
  refine le_of_forall_pos_le_add fun ε hε => by
    have hcont := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
      (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
    rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
    obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
    obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
    simp only [dist, abs_sub_lt_iff] at h
    specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J a]⟩
      ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le J b]⟩
    calc
      ‖Submodule.Quotient.mk (p := J) a * Submodule.Quotient.mk (p := J) b‖
          = ‖Submodule.Quotient.mk (p := J) (a * b)‖ := rfl
      _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le J (a * b)
      _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
      _ ≤ ‖Submodule.Quotient.mk (p := J) a‖ * ‖Submodule.Quotient.mk (p := J) b‖ + ε :=
          (sub_lt_iff_lt_add'.mp h.1).le
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
private def compactIdeal (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] :
    Ideal (W →L[ℂ] W) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' ha hb := ha.add hb
  smul_mem' a _ hb := hb.clm_comp a
private instance : (compactIdeal W).IsTwoSided where
  mul_mem_of_left b ha := ha.comp_clm b
omit [CompleteSpace W] in
private lemma _l68 (T : W →L[ℂ] W) (hf : T.toLinearMap.HasFiniteRange) :
    IsCompactOperator T := by
  let _ : FiniteDimensional ℂ T.range := Module.Finite.of_fg hf
  have h := isCompactOperator_of_locallyCompactSpace_dom T.rangeRestrict
  exact h.clm_comp T.range.subtypeL
omit [CompleteSpace W] in
private lemma _l49 (T : W →L[ℂ] W) (hf : T.IsFredholm) :
    IsUnit (Ideal.Quotient.mk (compactIdeal W) T) := by
  let q := Ideal.Quotient.mk (compactIdeal W)
  obtain ⟨S, hS⟩ := hf.exists_isQuasiInverse
  have hprod (u v : W →L[ℂ] W) (h : u.toLinearMap.IsLeftQuasiInverse v.toLinearMap) :
      q u * q v = 1 := by
    rw [← map_mul, ← map_one q]
    apply (Submodule.Quotient.eq (compactIdeal W)).mpr
    apply _l68
    exact LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp h.equiv
  exact isUnit_iff_exists.mpr ⟨q S, hprod T S hS.2, hprod S T hS.1⟩
theorem _l33 (T : W →L[ℂ] W) (hinf : ¬ Module.Finite ℂ W) :
    ∃ c : ℂ, ¬ (T - c • ContinuousLinearMap.id ℂ W).IsFredholm := by
  let J := compactIdeal W
  have hclosed : IsClosed (J : Set (W →L[ℂ] W)) := isClosed_setOfPred_isCompactOperator
  let Q := (W →L[ℂ] W) ⧸ J
  let _ : SeminormedAddCommGroup Q := Submodule.Quotient.seminormedAddCommGroup J
  let _ : NormedAddCommGroup Q := Submodule.Quotient.normedAddCommGroup J
  let _ : NormedRing Q :=
    { (inferInstance : Ring Q), (inferInstance : NormedAddCommGroup Q) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := _l73 J }
  let _ : NormedAlgebra ℂ Q :=
    { Submodule.Quotient.normedSpace J ℂ, Ideal.Quotient.algebra ℂ with }
  let _ : CompleteSpace Q := Submodule.Quotient.completeSpace J
  let _ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (by
    intro he
    have h : (1 : W →L[ℂ] W) ∈ J := he ▸ Submodule.mem_top
    exact hinf (FiniteDimensional.of_isCompactOperator_id h))
  let q := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨c, hc⟩ := spectrum.nonempty (q T)
  refine ⟨c, fun hf => (spectrum.mem_iff.mp hc) ?_⟩
  have hu := _l49 _ hf
  change IsUnit (q (T - c • (1 : W →L[ℂ] W))) at hu
  rw [map_sub, map_smul, map_one] at hu
  rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]
  exact hu.neg
end
end DZ
namespace DZ
variable {B W : Type*} [Ring B] [Algebra ℂ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W] [Module B W] [IsScalarTower ℂ B W] [SMulCommClass B ℂ W]
theorem _l69
    (hinf : ¬ Module.Finite ℂ W)
    (hjust : ∀ S : Submodule B W, S ≠ ⊥ → Module.Finite ℂ (W ⧸ S))
    (hclosed : ∀ S : Submodule B W, IsClosed (S : Set W))
    (hclosed₂ : ∀ S : Submodule B (W × W), IsClosed (S : Set (W × W)))
    (Y : Submodule B W) (hY : Module.Finite ℂ (W ⧸ Y)) (f : Y →ₗ[B] W) :
    ∃ c : ℂ, ∀ y : Y, f y = c • (y : W) := by
  classical
  let Yc := Y.restrictScalars ℂ
  have hYc : IsClosed (Yc : Set W) := hclosed Y
  let _ : Module.Finite ℂ (W ⧸ Yc) := hY
  let _ : CompleteSpace Y := (hclosed Y).completeSpace_coe
  let _ : CompleteSpace Yc := hYc.completeSpace_coe
  let G := (Y.subtype.prod f).range
  let g := f.restrictScalars ℂ
  have hGraph : IsClosed (g.graph : Set (Y × W)) := by
    convert (hclosed₂ G).preimage (show Continuous (fun p : Y × W => (p.1.val, p.2)) by fun_prop) using 1
    ext ⟨y,w⟩
    change w = f y ↔ ∃ t : Y, (t.val, f t) = (y.val, w)
    constructor
    · intro h
      exact ⟨y, by rw [h]⟩
    · rintro ⟨t, e⟩
      have ht : t = y := Subtype.ext (congrArg Prod.fst e)
      subst t
      exact (congrArg Prod.snd e).symm
  let fc : Y →L[ℂ] W := ⟨g, g.continuous_of_isClosed_graph hGraph⟩
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hYc
  let T := fc.comp p
  obtain ⟨c, hc⟩ := _l33 T hinf
  let u := T - c • ContinuousLinearMap.id ℂ W
  let d : Y →ₗ[B] W := f - c • Y.subtype
  have hu (y : Y) : u (y : W) = d y := by
    change f (p y.val) - c • y.val = f y - c • y.val
    rw [hp y]
  refine ⟨c, ?_⟩
  suffices hd : d = 0 by
    intro y
    exact sub_eq_zero.mp (DFunLike.congr_fun hd y)
  by_contra hd
  have hr : d.range ≠ ⊥ := fun h => hd (LinearMap.range_eq_bot.mp h)
  have hnoFinite (S : Submodule B W) (hS : Module.Finite ℂ S) : S = ⊥ := by
    by_contra hn
    have : Module.Finite ℂ (S.restrictScalars ℂ) := hS
    have : Module.Finite ℂ (W ⧸ S.restrictScalars ℂ) := hjust S hn
    exact hinf (Module.Finite.of_submodule_quotient (S.restrictScalars ℂ))
  have hinj : Function.Injective d := by
    by_contra hn
    let K := d.ker.map Y.subtype
    have hK : K ≠ ⊥ := by
      intro hk
      apply hn
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro y hy
      have : y.val ∈ K := ⟨y, hy, rfl⟩
      rw [hk] at this
      exact Subtype.ext this
    have : Module.Finite ℂ (W ⧸ K) := hjust K hK
    let q := K.mkQ.comp Y.subtype
    have hker : q.ker ≤ d.ker := by
      intro y hy
      obtain ⟨t, ht, he⟩ := (Submodule.Quotient.mk_eq_zero K).mp (LinearMap.mem_ker.mp hy)
      exact Subtype.ext he ▸ ht
    exact hd (ScalarGraph.zero_of_finite_test q d hker hnoFinite)
  let R := d.range.restrictScalars ℂ
  have hR : IsClosed (R : Set W) := hclosed d.range
  let _ : Module.Finite ℂ (W ⧸ R) := hjust d.range hr
  let _ : CompleteSpace R := hR.completeSpace_coe
  have hm : Set.MapsTo u Yc R := fun y hy => ⟨⟨y, hy⟩, (hu ⟨y, hy⟩).symm⟩
  let v := u.restrict hm
  have hvinj : Function.Injective v := by
    intro y z h
    apply hinj
    exact (hu y).symm.trans ((congrArg Subtype.val h).trans (hu z))
  have hvsur : Function.Surjective v := by
    rintro ⟨w, t, rfl⟩
    exact ⟨t, Subtype.ext (hu t)⟩
  let e := ContinuousLinearEquiv.ofBijective v (LinearMap.ker_eq_bot.mpr hvinj)
    (LinearMap.range_eq_top.mpr hvsur)
  exact hc (ContinuousLinearMap.IsFredholm.of_isInvertible_restrict hYc hR hm ⟨e, rfl⟩)
end DZ
namespace DZ
open Topology Metric
private theorem _l62 {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (T : X →L[ℂ] Z) (hs : Function.Surjective T) :
    {L : X →L[ℂ] Z | Function.Surjective L} ∈ 𝓝 T := by
  obtain ⟨inv, hpos⟩ := T.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let ε := inv.nnnorm⁻¹
  filter_upwards [Metric.ball_mem_nhds T (show 0 < (ε : ℝ) by positivity)] with L hL
  rw [Metric.mem_ball, dist_eq_norm] at hL
  have hnorm : ‖L - T‖₊ < ε := by exact_mod_cast (show ‖L - T‖ < (ε : ℝ) from hL)
  have happ : ApproximatesLinearOn L T Set.univ ‖L-T‖₊ := by
    intro x _ y _
    have h := (L - T).le_opNorm (x - y)
    rw [map_sub T]
    simpa [map_sub, sub_apply, sub_sub_sub_comm] using h
  have hopen := happ.open_image inv isOpen_univ (Or.inr hnorm)
  rw [Set.image_univ] at hopen
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨0, L.map_zero⟩
  exact (ball_zero_subset_range_iff_surjective hδ).mp hball
theorem _l66 {A M : Type*} [NormedRing A] [SeminormedAddCommGroup M]
    [Module A M] [IsBoundedSMul A M] (S : Submodule A M) : IsBoundedSMul A (M ⧸ S) := by
  apply IsBoundedSMul.of_norm_smul_le
  intro a x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < ε / (‖a‖ + 1) := by positivity
  obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt x hd
  calc
    _ ≤ ‖a • m‖ := Submodule.Quotient.norm_mk_le S _
    _ ≤ ‖a‖ * ‖m‖ := norm_smul_le _ _
    _ ≤ ‖a‖ * (‖(Submodule.Quotient.mk m : M ⧸ S)‖ + ε / (‖a‖ + 1)) :=
      mul_le_mul_of_nonneg_left hm.le (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      calc ‖a‖ * (ε / (‖a‖ + 1)) ≤ (‖a‖ + 1) * (ε / (‖a‖ + 1)) := by gcongr; linarith
           _ = ε := by field_simp
variable {A W : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] [Module A W]
  [IsScalarTower ℂ A W] [IsBoundedSMul A W]
theorem _l6 (S : Submodule A W)
    (hfg : S.topologicalClosure.FG) : IsClosed (S : Set W) := by
  classical
  let H := S.topologicalClosure
  let _ : CompleteSpace H := S.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨F, hF⟩ := hfg
  let _ : IsBoundedSMul A H := .of_norm_smul_le fun a w => norm_smul_le a (w : W)
  let g (i : F) : H := ⟨i.val, by change i.val ∈ S.topologicalClosure; rw [← hF]; exact Submodule.subset_span i.property⟩
  let combination (v : F → H) : (F → A) →L[ℂ] H :=
    ∑ i : F, ((ContinuousLinearMap.lsmul ℂ A).flip (v i)).comp (ContinuousLinearMap.proj i)
  have eval (v : F → H) (x : F → A) : combination v x = ∑ i, x i • v i := by
    simp [combination, sum_apply]
  have cont : Continuous combination := by
    unfold combination
    apply continuous_finsetSum _
    intro i _
    exact ((ContinuousLinearMap.compL ℂ (F → A) A H).flip (ContinuousLinearMap.proj i)).continuous.comp
      ((ContinuousLinearMap.lsmul ℂ A : A →L[ℂ] H →L[ℂ] H).flip.continuous.comp (continuous_apply i))
  have hs : Function.Surjective (combination g) := by
    intro y
    have hy : y.val ∈ Submodule.span A (Set.range (fun i : F => i.val)) := by
      change y.val ∈ Submodule.span A (Set.range ((↑) : F → W))
      rw [Subtype.range_coe]
      exact hF ▸ y.property
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext (by simpa [eval, g] using hx)⟩
  let incl : S → H := S.inclusion S.le_topologicalClosure
  have hdense : DenseRange incl :=
    (denseRange_inclusion_iff (s := (S : Set W)) (t := closure (S : Set W)) subset_closure).mpr Set.Subset.rfl
  have hd : DenseRange (Pi.map (fun _ : F => incl)) := DenseRange.piMap (fun _ => hdense)
  obtain ⟨v, hv⟩ := hd.mem_nhds (cont.continuousAt (_l62 _ hs))
  have he : H ≤ S := by
    intro y hy
    obtain ⟨x, hx⟩ := hv ⟨y, hy⟩
    have heq : ∑ i, x i • (v i).val = y := by
      rw [eval] at hx
      simpa [Pi.map, incl] using congrArg Subtype.val hx
    rw [← heq]
    exact S.sum_mem (fun i _ => S.smul_mem _ (v i).property)
  have heq : H = S := le_antisymm he S.le_topologicalClosure
  exact heq ▸ S.isClosed_topologicalClosure
theorem _l37 [IsNoetherian A W] (S : Submodule A W) :
    IsClosed (S : Set W) :=
  _l6 S (IsNoetherian.noetherian _)
theorem _l36 {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (I : Ideal B) (hI : IsClosed (I : Set B))
    (hN : IsNoetherian B (B ⧸ I)) (S : Submodule B ((B ⧸ I) × (B ⧸ I))) :
    IsClosed (S : Set ((B ⧸ I) × (B ⧸ I))) := by
  let _ : IsBoundedSMul B (B ⧸ I) := _l66 I
  exact _l37 S
end DZ
namespace DZ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
theorem _l31
    (hinf : ¬ Module.Finite ℂ A)
    (hfg : ∀ I : Ideal A, IsClosed (I : Set A) → Module.Finite ℂ (A ⧸ I) → I.FG)
    (hclosed_of_fg : ∀ S : Ideal A, S.topologicalClosure.FG → IsClosed (S : Set A)) :
    ∃ I : Ideal A, IsClosed (I : Set A) ∧ ¬ Module.Finite ℂ (A ⧸ I) ∧
      IsNoetherian A (A ⧸ I) ∧
      (∀ Y : Submodule A (A ⧸ I), IsClosed (Y : Set (A ⧸ I))) ∧
      ∀ Y : Submodule A (A ⧸ I), Y ≠ ⊥ → Module.Finite ℂ ((A ⧸ I) ⧸ Y) := by
  classical
  have inheritClosed (J : Ideal A) (h : Module.Finite ℂ (A ⧸ J.topologicalClosure)) :
      J.topologicalClosure = J := by
    apply SetLike.coe_injective
    exact (hclosed_of_fg J (hfg _ J.isClosed_topologicalClosure h)).closure_eq
  have finiteClosed (J : Ideal A) (h : Module.Finite ℂ (A ⧸ J)) : IsClosed (J : Set A) := by
    have hclfin : Module.Finite ℂ (A ⧸ J.topologicalClosure) :=
      Module.Finite.of_surjective ((Submodule.factor J.le_topologicalClosure).restrictScalars ℂ)
        (Submodule.factor_surjective J.le_topologicalClosure)
    exact inheritClosed J hclfin ▸ J.isClosed_topologicalClosure
  let S : Set (Ideal A) := {J | ¬ Module.Finite ℂ (A ⧸ J)}
  have hbot : (⊥ : Ideal A) ∈ S := by
    intro h
    exact hinf (Module.Finite.equiv ((Submodule.quotEquivOfEqBot (⊥ : Ideal A) rfl).restrictScalars ℂ))
  obtain ⟨I, _, hI, hmax⟩ := zorn_le_nonempty₀ S (by
    intro c hc hchain y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro hfin
    have hcompact := (Submodule.fg_iff_compact _).mp (hfg _ (finiteClosed _ hfin) hfin)
    obtain ⟨J, hJ, hle⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (Ideal A) _).mp
      hcompact c ⟨y, hy⟩ hchain.directedOn le_rfl
    exact hc hJ ((le_antisymm hle (le_sSup hJ)) ▸ hfin)) ⊥ hbot
  have hstrict (J : Ideal A) (hlt : I < J) : Module.Finite ℂ (A ⧸ J) := by
    by_contra h
    exact hlt.not_ge (hmax h hlt.le)
  have hIcl : IsClosed (I : Set A) := by
    by_cases heq : I.topologicalClosure = I
    · exact heq ▸ I.isClosed_topologicalClosure
    · have hlt := lt_of_le_of_ne I.le_topologicalClosure (Ne.symm heq)
      exact (heq (inheritClosed I (hstrict _ hlt))).elim
  have hpre (Y : Submodule A (A ⧸ I)) (hY : Y ≠ ⊥) : I < Y.comap I.mkQ := by
    refine lt_of_le_of_ne (fun a ha => ?_) ?_
    · change I.mkQ a ∈ Y
      simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr ha]
    · intro heq
      apply hY
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨a,rfl⟩ := I.mkQ_surjective y
      exact (Submodule.Quotient.mk_eq_zero I).mpr (heq ▸ (hy : a ∈ Y.comap I.mkQ))
  refine ⟨I, hIcl, hI, ⟨?_⟩, ?_, ?_⟩
  · intro Y
    by_cases hY : Y = ⊥
    · rw [hY]; exact Submodule.fg_bot
    · have h := hstrict _ (hpre Y hY)
      have hmap := Submodule.FG.map I.mkQ (hfg _ (finiteClosed _ h) h)
      rwa [Submodule.map_comap_eq_of_surjective I.mkQ_surjective] at hmap
  · intro Y
    apply (Submodule.isOpenQuotientMap_mkQ I).isQuotientMap.isClosed_preimage.mp
    by_cases hY : Y = ⊥
    · rw [hY]
      change IsClosed ((Submodule.comap I.mkQ ⊥ : Ideal A) : Set A)
      simpa using hIcl
    · exact finiteClosed _ (hstrict _ (hpre Y hY))
  · intro Y hY
    let J := Y.comap I.mkQ
    have : Module.Finite ℂ (A ⧸ J) := hstrict _ (hpre Y hY)
    let π := Y.mkQ.comp I.mkQ
    let q := J.liftQ π (by intro a ha; exact (Submodule.Quotient.mk_eq_zero Y).mpr ha)
    apply Module.Finite.of_surjective (q.restrictScalars ℂ)
    intro t
    obtain ⟨y, rfl⟩ := Y.mkQ_surjective t
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    exact ⟨J.mkQ a, rfl⟩
end DZ
namespace DZ
theorem _l32
    {K X A V : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K A] [FiniteDimensional K V]
    (E : Submodule K X) [FiniteDimensional K (X ⧸ E)]
    (π : X →ₗ[K] V) (hπ : Function.Surjective π) (f : A →ₗ[K] V)
    (hE : E ≤ f.range.comap π) :
    Module.finrank K V ≤ Module.finrank K A + Module.finrank K (X ⧸ E) := by
  have hsurj : Function.Surjective (E.mapQ f.range π hE) := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective f.range y
    obtain ⟨x, rfl⟩ := hπ v
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hc := LinearMap.finrank_le_finrank_of_surjective hsurj
  have hr := f.finrank_range_le
  have hsum := f.range.finrank_quotient_add_finrank
  omega
theorem _l55 (h : ℕ → ℕ)
    (bounds : ∀ n : ℕ, ∃ C : ℕ, ∀ k : ℕ, n * k ≤ h k + C) :
    Filter.Tendsto (fun k : ℕ => h k / k) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro n
  obtain ⟨C, hC⟩ := bounds (n + 1)
  apply Filter.eventually_atTop.mpr
  refine ⟨C + 1, ?_⟩
  intro k hk
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
  have hlarge := hC k
  rw [Nat.add_mul, Nat.one_mul] at hlarge
  omega
end DZ
namespace DZ
variable {K B W : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup W] [Module B W] [Module K W] [IsScalarTower K B W]
theorem finite_quotient_map (f : B →ₗ[B] W) (hf : Function.Surjective f)
    (J : Ideal B) [Module.Finite K (B ⧸ J)] :
    Module.Finite K (W ⧸ Submodule.map f J) := by
  let q := J.mapQ (Submodule.map f J) f (Submodule.le_comap_map _ _)
  apply Module.Finite.of_surjective (q.restrictScalars K)
  intro y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.map f J) y
  obtain ⟨b, rfl⟩ := hf w
  exact ⟨Submodule.Quotient.mk b, rfl⟩
theorem _l72 (f : B →ₗ[B] W) (hf : Function.Surjective f)
    (hinf : ¬ Module.Finite K W) [IsNoetherian B W]
    (hfin : ∀ k : ℕ, Module.Finite K (B ⧸ (Ring.jacobson B)^k)) (k : ℕ) :
    Submodule.map f ((Ring.jacobson B)^(k+1)) < Submodule.map f ((Ring.jacobson B)^k) := by
  let J := Ring.jacobson B
  change Submodule.map f (J^(k+1)) < Submodule.map f (J^k)
  have hmul : (J * J^k : Submodule B B) = J • (J^k : Ideal B) :=
    le_antisymm (Ideal.mul_le.mpr fun _ hx _ hy => Submodule.smul_mem_smul hx hy)
      (Submodule.smul_le.mpr fun _ hx _ hy => Ideal.mul_mem_mul hx hy)
  have hone_mul_J : (1 : Ideal B) * J = J :=
    le_antisymm Ideal.mul_le_right fun x hx => by
      have h1 : (1 : B) ∈ (1 : Ideal B) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
      simpa using Ideal.mul_mem_mul h1 hx
  have hJ_mul_one : J * (1 : Ideal B) = J :=
    le_antisymm Ideal.mul_le_left fun x hx => by
      have h1 : (1 : B) ∈ (1 : Ideal B) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
      simpa using Ideal.mul_mem_mul hx h1
  have hpow_comm : ∀ n : ℕ, J ^ n * J = J * J ^ n := by
    intro n
    induction n with
    | zero =>
        rw [Submodule.pow_zero, hone_mul_J, hJ_mul_one]
    | succ n ih =>
        rw [Submodule.pow_succ, ih, mul_assoc, ih]
  have hpow_succ' : ∀ n : ℕ, J ^ (n + 1) = J * J ^ n := by
    intro n
    rw [Submodule.pow_succ, hpow_comm n]
  rw [hpow_succ', hmul, Submodule.map_smul'']
  refine lt_of_le_of_ne (Submodule.smul_le.mpr fun a _ w hw => (Submodule.map f (J^k)).smul_mem a hw) ?_
  intro heq
  have hz := (IsNoetherian.noetherian (Submodule.map f (J^k))).eq_bot_of_le_jacobson_smul heq.ge
  let := hfin k
  have hq := finite_quotient_map (K := K) f hf (J^k)
  rw [hz] at hq
  exact hinf (Module.Finite.equiv ((Submodule.quotEquivOfEqBot (⊥ : Submodule B W) rfl).restrictScalars K))
theorem _l63 {P Q : Submodule B W} (h : P < Q)
    [Module.Finite K (W ⧸ P)] [Module.Finite K (W ⧸ Q)] :
    Module.finrank K (W ⧸ Q) < Module.finrank K (W ⧸ P) := by
  let f := (P.mapQ Q LinearMap.id h.le).restrictScalars K
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Q y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_surjective hs) ?_
  intro he
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm (f := f)).mpr hs
  apply h.not_ge
  intro w hw
  apply (Submodule.Quotient.mk_eq_zero P).mp
  apply hi
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero Q).mpr hw
theorem _l58 (f : B →ₗ[B] W) (hf : Function.Surjective f)
    (hinf : ¬ Module.Finite K W) [IsNoetherian B W]
    (hfin : ∀ k : ℕ, Module.Finite K (B ⧸ (Ring.jacobson B)^k)) (k : ℕ) :
    k ≤ Module.finrank K (W ⧸ Submodule.map f ((Ring.jacobson B)^k)) := by
  let (n : ℕ) := hfin n
  let (n : ℕ) := finite_quotient_map (K := K) f hf ((Ring.jacobson B)^n)
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := _l63 (K := K) (_l72 f hf hinf hfin k)
    omega
end DZ
namespace DZ
theorem _l59 {K B W : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W]
    (f : B →ₗ[B] W) (hf : Function.Surjective f)
    (J : Ideal B) [J.IsTwoSided] [Module.Finite K (B ⧸ J)]
    {n : ℕ} (w : Fin n → W)
    [horbit : Module.Finite K ((Fin n → W) ⧸ (LinearMap.toSpanSingleton B _ w).range)] :
    n * Module.finrank K (W ⧸ Submodule.map f J) ≤ Module.finrank K (B ⧸ J) +
      Module.finrank K ((Fin n → W) ⧸ (LinearMap.toSpanSingleton B _ w).range) := by
  classical
  let S := Submodule.map f J
  let eval := LinearMap.toSpanSingleton B _ w
  let π : (Fin n → W) →ₗ[B] (Fin n → (W ⧸ S)) := S.mkQ.compLeft (Fin n)
  have hπ : Function.Surjective π := by
    intro t
    choose v hv using fun i => S.mkQ_surjective (t i)
    exact ⟨v, funext hv⟩
  have hj : J ≤ (π.comp eval).ker := by
    intro b hb
    apply LinearMap.mem_ker.mpr
    funext i
    change S.mkQ (b • w i) = 0
    obtain ⟨a, ha⟩ := hf (w i)
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact ⟨b * a, J.mul_mem_right a hb, by rw [← ha]; exact f.map_smul b a⟩
  let g := J.liftQ (π.comp eval) hj
  have hE : eval.range.restrictScalars K ≤ (g.restrictScalars K).range.comap (π.restrictScalars K) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨J.mkQ b, rfl⟩
  have : Module.Finite K (W ⧸ S) := finite_quotient_map f hf J
  have : Module.Finite K ((Fin n → W) ⧸ eval.range.restrictScalars K) := horbit
  have h := _l32 (eval.range.restrictScalars K) (π.restrictScalars K)
    hπ (g.restrictScalars K) hE
  change n * Module.finrank K (W ⧸ S) ≤ Module.finrank K (B ⧸ J) +
    Module.finrank K ((Fin n → W) ⧸ eval.range.restrictScalars K)
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using h
theorem radical_growth_of_cofinite_ideal_fg {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hinf : ¬ Module.Finite ℂ A)
    (hfg : ∀ I : Ideal A, IsClosed (I : Set A) → Module.Finite ℂ (A ⧸ I) → I.FG)
    (hfin : ∀ k : ℕ, Module.Finite ℂ (A ⧸ (Ring.jacobson A)^k)) :
    Filter.Tendsto (fun k : ℕ => Module.finrank ℂ (A ⧸ (Ring.jacobson A)^k) / k)
      Filter.atTop Filter.atTop := by
  classical
  obtain ⟨I, hI, hdim, hN, hclosed, hjust⟩ :=
    _l31 hinf hfg (fun S h => _l6 S h)
  let W := A ⧸ I
  let _ : NormedAddCommGroup W := Submodule.Quotient.normedAddCommGroup I
  let _ : NormedSpace ℂ W := Submodule.Quotient.normedSpace I ℂ
  let _ : CompleteSpace W := Submodule.Quotient.completeSpace I
  have hnoFinite (P : Submodule A W) (hp : Module.Finite ℂ P) : P = ⊥ := by
    by_contra hn
    have : Module.Finite ℂ (P.restrictScalars ℂ) := hp
    have : Module.Finite ℂ (W ⧸ P.restrictScalars ℂ) := hjust P hn
    exact hdim (Module.Finite.of_submodule_quotient (P.restrictScalars ℂ))
  have hscalar := _l69 hdim hjust hclosed (_l36 I hI hN)
  apply _l55
  intro n
  have hr : Cardinal.aleph0 ≤ Module.rank ℂ W := le_of_not_gt (fun h => hdim (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := W)
    ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans hr)
  have := _l76 hjust hscalar hnoFinite w hw
  refine ⟨Module.finrank ℂ ((Fin n → W) ⧸ (LinearMap.toSpanSingleton A _ w).range), fun k => ?_⟩
  let _ := hfin k
  exact (Nat.mul_le_mul_left n (_l58 I.mkQ I.mkQ_surjective hdim hfin k)).trans
    (_l59 I.mkQ I.mkQ_surjective ((Ring.jacobson A)^k) w)
end DZ
namespace DZ
variable {K B X : Type*} [Field K] [Ring B] [Algebra K B]
  [AddCommGroup X] [Module B X] [Module K X] [IsScalarTower K B X]
private def layer (P Q : Submodule B X) : Submodule K (X ⧸ P) :=
  (Q.restrictScalars K).map (P.mkQ.restrictScalars K)
private theorem quotient_finrank_eq_add_layer {P Q : Submodule B X} (h : P ≤ Q)
    [Module.Finite K (X ⧸ P)] :
    Module.finrank K (X ⧸ P) = Module.finrank K (X ⧸ Q) + Module.finrank K (layer (K := K) P Q) := by
  let f := (Submodule.factor h).restrictScalars K
  have hf : Function.Surjective f := Submodule.factor_surjective h
  have he : f.ker = layer (K := K) P Q := by
    ext x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P x
    constructor
    · intro hx
      exact ⟨a, (Submodule.Quotient.mk_eq_zero Q).mp (LinearMap.mem_ker.mp hx), rfl⟩
    · rintro ⟨b, hb, heq⟩
      rw [← heq]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr hb
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rwa [LinearMap.range_eq_top.mpr hf, finrank_top, he, eq_comm] at hr
private theorem _l40 (P : ℕ → Submodule B X)
    (desc : ∀ k, P (k+1) ≤ P k)
    (finite : ∀ k, Module.Finite K (X ⧸ P k))
    (D : ℕ) (bound : ∀ k, Module.finrank K (layer (K := K) (P (k+1)) (P k)) ≤ D) (k : ℕ) :
    Module.finrank K (X ⧸ P k) ≤ Module.finrank K (X ⧸ P 0) + k*D := by
  induction k with
  | zero => simp
  | succ k ih =>
    let := finite (k+1)
    rw [quotient_finrank_eq_add_layer (K := K) (desc k), Nat.succ_mul]
    have := bound k
    omega
private theorem _l23 (P : ℕ → Submodule B X)
    (desc : ∀ k, P (k+1) ≤ P k)
    (finite : ∀ k, Module.Finite K (X ⧸ P k))
    (growth : Filter.Tendsto (fun k : ℕ => Module.finrank K (X ⧸ P k) / k)
      Filter.atTop Filter.atTop) (D N : ℕ) :
    ∃ k ≥ N, D < Module.finrank K (layer (K := K) (P (k+1)) (P k)) := by
  classical
  let d := fun k => Module.finrank K (layer (K := K) (P (k+1)) (P k))
  by_contra! h
  let C := max D ((Finset.range N).sup d)
  have bound (k : ℕ) : d k ≤ C := by
    by_cases hk : k < N
    · exact (Finset.le_sup (f := d) (Finset.mem_range.mpr hk)).trans (le_max_right ..)
    · exact (h k (by omega)).trans (le_max_left ..)
  let b := Module.finrank K (X ⧸ P 0)
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp growth) (b+C+1)
  let k := m+1
  have hk : 0 < k := Nat.succ_pos m
  have low := (Nat.le_div_iff_mul_le hk).mp (hm k (Nat.le_succ m))
  have high := _l40 P desc finite C bound k
  change Module.finrank K (X ⧸ P k) ≤ b + k*C at high
  have hb : b ≤ b*k := Nat.le_mul_of_pos_right _ hk
  nlinarith
end DZ
namespace DZ.NormalWords
variable {K A V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder ι]
private def Pivot (v : ι → V) (i : ι) : Prop :=
  v i ∉ Submodule.span K (v '' Set.Iio i)
private theorem independent (v : ι → V) :
    LinearIndependent K (fun i : {i // Pivot (K := K) v i} => v i.val) := by
  classical
  apply linearIndependent_iff'.2
  intro s g h i hi
  by_contra hn
  let t := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := Finset.max'_mem _ _
  have hms := Finset.mem_filter.mp hm
  let P := Submodule.span K (v '' Set.Iio m.val)
  have hsum : ∑ j ∈ s.erase m, g j • v j.val ∈ P := by
    apply Submodule.sum_mem
    intro j hj
    by_cases hzero : g j = 0
    · simp [hzero]
    apply P.smul_mem
    apply Submodule.subset_span
    have hle : j ≤ m := Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_erase.mp hj).2, hzero⟩)
    exact ⟨j.val, (show j < m from lt_of_le_of_ne hle (Finset.mem_erase.mp hj).1), rfl⟩
  have heq := Finset.sum_erase_add s (fun j => g j • v j.val) hms.1
  rw [h] at heq
  exact m.property ((P.smul_mem_iff hms.2).mp
    (by rwa [eq_neg_of_add_eq_zero_right heq, P.neg_mem_iff]))
private theorem span_eq (v : ι → V) [WellFoundedLT ι] :
    Submodule.span K (Set.range (fun i : {i // Pivot (K := K) v i} => v i.val)) =
      Submodule.span K (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  induction i using (wellFounded_lt : WellFounded ((· < ·) : ι → ι → Prop)).induction with
  | h i ih =>
    by_cases hp : Pivot (K := K) v i
    · exact Submodule.subset_span ⟨⟨i, hp⟩, rfl⟩
    simp only [Pivot, not_not] at hp
    exact (Submodule.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj)) hp
private theorem _l67 [Finite ι] (v : ι → V)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Module.finrank K V = Nat.card {i // Pivot (K := K) v i} := by
  classical
  let := Fintype.ofFinite {i // Pivot (K := K) v i}
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (Module.Basis.mk (independent v) (by rw [span_eq, hv]))
private abbrev Word (A : Type*) (n : ℕ) := {w : List A // w.length = n}
private theorem lex_suffix {A : Type*} [LinearOrder A] {u v : List A}
    (h : List.Lex (· < ·) u v) (hl : u.length = v.length) (s : List A) :
    List.Lex (· < ·) (u ++ s) (v ++ s) := by
  induction h with
  | nil => simp at hl
  | rel h => exact .rel h
  | cons _ ih => exact .cons (ih (by simpa using hl))
private def context [LinearOrder A] {n : ℕ} (p s : List A) (w : Word A n) :
    Word A (p.length + n + s.length) :=
  ⟨p ++ w.val ++ s, by simp [w.property, Nat.add_assoc]⟩
private theorem context_strictMono [LinearOrder A] {n : ℕ} (p s : List A) :
    StrictMono (context (n := n) p s) := by
  intro u v huv
  change List.Lex (· < ·) ((p ++ u.val) ++ s) ((p ++ v.val) ++ s)
  apply lex_suffix
  · exact List.Lex.append_left _ huv p
  · simp [u.property, v.property]
private theorem nonpivot_context [LinearOrder A] {n : ℕ} {T : Type*} [AddCommGroup T] [Module K T]
    (p s : List A) (v : Word A n → V) (w : Word A (p.length + n + s.length) → T)
    (L : V →ₗ[K] T) (hL : ∀ u, L (v u) = w (context p s u))
    (u : Word A n) (hu : ¬ Pivot (K := K) v u) :
    ¬ Pivot (K := K) w (context p s u) := by
  classical
  simp only [Pivot, not_not] at hu ⊢
  rw [← hL]
  apply (show Submodule.span K (v '' Set.Iio u) ≤
      (Submodule.span K (w '' Set.Iio (context p s u))).comap L from ?_) hu
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  change L (v z) ∈ Submodule.span K (w '' Set.Iio (context p s u))
  rw [hL]
  exact Submodule.subset_span ⟨context p s z, context_strictMono p s hz, rfl⟩
private instance [Finite A] {n : ℕ} : Finite (Word A n) :=
  inferInstanceAs (Finite (List.Vector A n))
section Graded
variable [LinearOrder A] {G : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, Module K (G n)]
private def language (v : ∀ n, Word A n → G n) : Set (List A) :=
  fun w => Pivot (K := K) (v w.length) ⟨w, rfl⟩
private theorem mem_language_iff (v : ∀ n, Word A n → G n) {n : ℕ} (w : Word A n) :
    w.val ∈ language (K := K) v ↔ Pivot (K := K) (v n) w := by
  obtain ⟨w, rfl⟩ := w
  rfl
private theorem factor_closed (v : ∀ n, Word A n → G n)
    (h : ∀ n (p s : List A), ∃ L : G n →ₗ[K] G (p.length + n + s.length),
      ∀ u, L (v n u) = v _ (context p s u))
    (p u s : List A) (hn : p ++ u ++ s ∈ language (K := K) v) :
    u ∈ language (K := K) v := by
  let w : Word A u.length := ⟨u, rfl⟩
  obtain ⟨L, hL⟩ := h u.length p s
  apply (mem_language_iff v w).mpr
  by_contra hp
  exact nonpivot_context p s _ _ L hL w hp ((mem_language_iff v (context p s w)).mp hn)
private theorem _l71 [Finite A] (v : ∀ n, Word A n → G n) (n : ℕ)
    (hv : Submodule.span K (Set.range (v n)) = ⊤) :
    Nat.card {w : List.Vector A n // w.val ∈ language (K := K) v} =
      Module.finrank K (G n) := by
  rw [_l67 (v n) hv]
  apply Nat.card_congr
  exact
    { toFun := fun w => ⟨w.val, (mem_language_iff v w.val).mp w.property⟩
      invFun := fun w => ⟨w.val, (mem_language_iff v w.val).mpr w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end Graded
end DZ.NormalWords
namespace DZ.FactorGrowth
variable {α : Type*} [Fintype α]
private abbrev Words (L : Set (List α)) (n : ℕ) := {v : List.Vector α n // v.val ∈ L}
private noncomputable def complexity (L : Set (List α)) (n : ℕ) := Nat.card (Words L n)
private def Factorial (L : Set (List α)) : Prop :=
  ∀ a w b : List α, a ++ w ++ b ∈ L → w ∈ L
private def RightCore (L : Set (List α)) : Set (List α) :=
  {w | ∀ d : ℕ, ∃ z : List α, d ≤ z.length ∧ w ++ z ∈ L}
omit [Fintype α] in
private theorem core_subset {L : Set (List α)} (hF : Factorial L) : RightCore L ⊆ L := by
  intro w hw
  obtain ⟨z, _, hz⟩ := hw 0
  exact hF [] w z hz
private theorem core_cutoff (L : Set (List α)) (n : ℕ) :
    ∃ D, ∀ w : List.Vector α n, ∀ z : List α, D ≤ z.length → w.val ++ z ∈ L →
      w.val ∈ RightCore L := by
  classical
  have counter (w : List.Vector α n) : ∃ d, w.val ∉ RightCore L →
      ∀ z : List α, d ≤ z.length → w.val ++ z ∉ L := by
    by_cases h : w.val ∈ RightCore L
    · exact ⟨0, fun hn => (hn h).elim⟩
    · change ¬ ∀ d : ℕ, ∃ z : List α, d ≤ z.length ∧ w.val ++ z ∈ L at h
      push Not at h
      obtain ⟨d, hd⟩ := h
      exact ⟨d, fun _ => hd⟩
  choose depth hdepth using counter
  refine ⟨Finset.univ.sup depth, fun w z hz hw => ?_⟩
  by_contra hn
  exact hdepth w hn z ((Finset.le_sup (f := depth) (Finset.mem_univ w)).trans hz) hw
private theorem core_next {L : Set (List α)} (w : List α) (hw : w ∈ RightCore L) :
    ∃ a : α, w ++ [a] ∈ RightCore L := by
  obtain ⟨D, hD⟩ := core_cutoff L (w.length + 1)
  obtain ⟨z, hz, hmem⟩ := hw (D+1)
  cases z with
  | nil => simp at hz
  | cons a z =>
    refine ⟨a, hD ⟨w ++ [a], by simp⟩ z (by simp at hz; omega) ?_⟩
    simpa using hmem
omit [Fintype α] in
private theorem core_take {L : Set (List α)} (w : List α) (hw : w ∈ RightCore L) (k : ℕ) :
    w.take k ∈ RightCore L := by
  intro d
  obtain ⟨z, hz, hm⟩ := hw d
  exact ⟨w.drop k ++ z, by simp; omega, by simpa [← List.append_assoc] using hm⟩
private def corePrefix (L : Set (List α)) (j : ℕ) (w : Words (RightCore L) (j+1)) :
    Words (RightCore L) j :=
  ⟨⟨w.val.val.take j, by simp [w.val.property]⟩, core_take _ w.property j⟩
private theorem prefix_surjective (L : Set (List α)) (j : ℕ) : Function.Surjective (corePrefix L j) := by
  intro w
  obtain ⟨a, ha⟩ := core_next w.val.val w.property
  refine ⟨⟨⟨w.val.val ++ [a], by simp [w.val.property]⟩, ha⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (w.val.val ++ [a]).take j = w.val.val
  exact List.take_left' w.val.property
private theorem _l75 {L : Set (List α)} (hf : Factorial L)
    {n : ℕ} (hn : complexity L n ≤ n) :
    ∃ j, Function.Injective (corePrefix L j) := by
  classical
  by_cases hempty : ([] : List α) ∈ RightCore L
  · let c (i : ℕ) := complexity (RightCore L) i
    have hzero : 0 < c 0 := by
      apply Nat.card_pos_iff.mpr
      exact ⟨⟨⟨⟨[], rfl⟩, hempty⟩⟩, inferInstance⟩
    have hcn : c n ≤ complexity L n := by
      apply Nat.card_le_card_of_injective (fun w : Words (RightCore L) n =>
        (⟨w.val, core_subset hf w.property⟩ : Words L n))
      intro a b h
      exact Subtype.ext (congrArg (fun x : Words L n => x.val) h)
    by_contra h
    push Not at h
    have hgrow (i : ℕ) : c i < c (i+1) := by
      by_contra! he
      exact h i ((prefix_surjective L i).bijective_of_nat_card_le he).injective
    have hlinear : ∀ i, i < c i := by
      intro i
      induction i with
      | zero => exact hzero
      | succ i hi => exact Nat.succ_lt_succ hi |>.trans_le (hgrow i)
    exact (hlinear n).not_ge (hcn.trans hn)
  · refine ⟨0, fun a _ _ => ?_⟩
    exact (hempty (by simpa using core_take a.val.val a.property 0)).elim
omit [Fintype α] in
private theorem window_in_core {L : Set (List α)} (hf : Factorial L) {k D : ℕ}
    (cutoff : ∀ w : List.Vector α k, ∀ z : List α, D ≤ z.length → w.val ++ z ∈ L →
      w.val ∈ RightCore L) (w : List α) (hw : w ∈ L) (t : ℕ) (ht : t+k+D ≤ w.length) :
    ((w.drop t).take k) ∈ RightCore L := by
  let v := (w.drop t).take k
  have hv : v.length = k := by simp [v]; omega
  apply cutoff ⟨v, hv⟩ ((w.drop t).drop k) (by simp; omega)
  change (w.drop t).take k ++ (w.drop t).drop k ∈ L
  rw [List.take_append_drop]
  apply hf (w.take t) (w.drop t) []
  simpa using hw
private def edges (j D m : ℕ) (w : List α) : (Fin j → Option α) × (Fin D → Option α) :=
  (fun i => w[i.val]?, fun i => w[m-D+i.val]?)
omit [Fintype α] in
private theorem edges_injective {L : Set (List α)} (hf : Factorial L) (j D : ℕ)
    (hd : Function.Injective (corePrefix L j))
    (hc : ∀ w : List.Vector α (j+1), ∀ z : List α, D ≤ z.length → w.val ++ z ∈ L →
      w.val ∈ RightCore L) (m : ℕ) :
    Function.Injective (fun w : Words L m => edges j D m w.val.val) := by
  intro a b he
  let u := a.val.val
  let v := b.val.val
  have hu : u.length = m := a.val.property
  have hv : v.length = m := b.val.property
  apply Subtype.ext
  apply Subtype.ext
  change u = v
  apply List.ext_getElem?
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlarge : m ≤ i
    · simp [List.getElem?_eq_none (by omega : u.length ≤ i),
        List.getElem?_eq_none (by omega : v.length ≤ i)]
    by_cases hfirst : i < j
    · exact congrFun (congrArg Prod.fst he) ⟨i, hfirst⟩
    by_cases hlast : m-D ≤ i
    · have h := congrFun (congrArg Prod.snd he) (⟨i-(m-D), by omega⟩ : Fin D)
      simpa only [edges, Nat.add_sub_of_le hlast] using h
    let t := i-j
    have ht : t+j = i := by dsimp [t]; omega
    let makeWindow (w : List α) (len : w.length = m) (mem : w ∈ L) :
        Words (RightCore L) (j+1) :=
      ⟨⟨(w.drop t).take (j+1), by simp [len]; omega⟩,
        window_in_core hf hc w mem t (by omega)⟩
    let U := makeWindow u hu a.property
    let V := makeWindow v hv b.property
    have heq : U = V := by
      apply hd
      apply Subtype.ext
      apply Subtype.ext
      change (((u.drop t).take (j+1)).take j) = (((v.drop t).take (j+1)).take j)
      simp only [List.take_take, Nat.min_eq_left (by omega : j ≤ j+1)]
      apply List.ext_getElem?
      intro r
      by_cases hr : r < j
      · simpa [List.getElem?_take_of_lt hr] using ih (t+r) (by omega)
      · simp [List.getElem?_eq_none (by simp; omega : ((u.drop t).take j).length ≤ r),
          List.getElem?_eq_none (by simp; omega : ((v.drop t).take j).length ≤ r)]
    have hz := congrArg (fun w : Words (RightCore L) (j+1) => w.val.val[j]?) heq
    change ((u.drop t).take (j+1))[j]? = ((v.drop t).take (j+1))[j]? at hz
    simpa [ht] using hz
private theorem _l61 {L : Set (List α)} (hf : Factorial L)
    {n : ℕ} (hn : complexity L n ≤ n) : ∃ C : ℕ, ∀ m, complexity L m ≤ C := by
  obtain ⟨j, hj⟩ := _l75 hf hn
  obtain ⟨D, hD⟩ := core_cutoff L (j+1)
  exact ⟨_, fun m => Nat.card_le_card_of_injective _ (edges_injective hf j D hj hD m)⟩
end DZ.FactorGrowth
namespace DZ
open FactorGrowth NormalWords
variable {K A : Type*} [Field K] [LinearOrder A] [Fintype A]
    {G : ℕ → Type*} [∀ n, AddCommGroup (G n)] [∀ n, Module K (G n)]
private theorem _l29 (v : ∀ n, Word A n → G n)
    (hspan : ∀ n, 0 < n → Submodule.span K (Set.range (v n)) = ⊤)
    (hctx : ∀ n (p s : List A), ∃ L : G n →ₗ[K] G (p.length + n + s.length),
      ∀ u, L (v n u) = v _ (context p s u))
    (hunbounded : ∀ D : ℕ, ∃ k ≥ 1, D < Module.finrank K (G k))
    (n : ℕ) (hn : 0 < n) : n + 1 ≤ Module.finrank K (G n) := by
  let L := language (K := K) v
  have hfac : Factorial L := factor_closed v hctx
  have hdim (i : ℕ) (hi : 0 < i) : complexity L i = Module.finrank K (G i) :=
    _l71 v i (hspan i hi)
  by_contra! h
  have hsmall : complexity L n ≤ n := by rw [hdim n hn]; omega
  obtain ⟨C, hC⟩ := _l61 hfac hsmall
  obtain ⟨k, hk, hlarge⟩ := hunbounded C
  exact (not_lt_of_ge (hC k)) ((hdim k hk).symm ▸ hlarge)
end DZ
namespace DZ
private theorem _l22 {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hpow_fin : ∀ k : ℕ, Module.Finite ℂ (B ⧸ ((Ring.jacobson B) ^ k : Ideal B))) (D N : ℕ) :
    ∃ k ≥ N, D < Module.finrank ℂ (layer (K := ℂ) ((Ring.jacobson B)^(k+1))
      ((Ring.jacobson B)^k)) := by
  apply _l23 (fun k => (Ring.jacobson B)^k)
  · intro k
    rw [Submodule.pow_succ]
    exact Ideal.mul_le_left
  · exact hpow_fin
  · exact radical_growth_of_cofinite_ideal_fg hinf h91 hpow_fin
end DZ
namespace DZ
private theorem _l45 {K B X : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup X] [Module B X] [Module K X] [IsScalarTower K B X]
    (P : ℕ → Submodule B X) (desc : ∀ k, P (k+1) ≤ P k)
    (finite : ∀ k, Module.Finite K (X ⧸ P k))
    (bound : ∀ k > 0, k+1 ≤ Module.finrank K (layer (K := K) (P (k+1)) (P k)))
    (n : ℕ) :
    2 * Module.finrank K (X ⧸ P 1) + n*(n+3) ≤ 2 * Module.finrank K (X ⧸ P (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let := finite (n+1+1)
    rw [quotient_finrank_eq_add_layer (K := K) (desc (n+1))]
    have h := bound (n+1) (Nat.succ_pos n)
    nlinarith
end DZ
namespace DZ.RadicalWords
open scoped Pointwise
variable {K B A : Type*} [Field K] [Ring B] [alg : Algebra K B]
private def wordValue (x : A → B) {n : ℕ} (w : List.Vector A n) : B :=
  (w.val.map x).prod
private theorem range_wordValue (x : A → B) (n : ℕ) :
    Set.range (wordValue x (n := n)) = Set.range x ^ n := by
  induction n with
  | zero =>
    ext b
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hw
      simp [wordValue]
    · intro hb
      have hb' : b = 1 := by simpa using hb
      exact ⟨⟨[], rfl⟩, by simp [wordValue, hb']⟩
  | succ n ih =>
    rw [pow_succ', ← ih]
    ext b
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      cases w with
      | nil => simp at hw
      | cons a w =>
        exact ⟨x a, ⟨a, rfl⟩, wordValue x ⟨w, Nat.succ.inj hw⟩,
          ⟨⟨w, Nat.succ.inj hw⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      exact ⟨⟨a :: w.val, by simp [w.property]⟩, rfl⟩
private theorem exists_letters (J : Ideal B) [Module.Finite K (layer (K := K) (J^2) J)] :
    ∃ (s : ℕ) (x : Fin s → B), (∀ i, x i ∈ J) ∧
      J.restrictScalars K ≤ Submodule.span K (Set.range x) ⊔ (J^2).restrictScalars K := by
  classical
  let L := layer (K := K) (J^2) J
  let b := Module.finBasis K L
  let q := (J^2).mkQ.restrictScalars K
  have reps : ∀ i, ∃ z ∈ J, q z = (b i : B ⧸ (J^2)) := fun i => (b i).property
  choose x hx hq using reps
  refine ⟨_, x, hx, ?_⟩
  have him : (Submodule.span K (Set.range x)).map q = L := by
    rw [Submodule.map_span, ← Set.range_comp]
    have he : q ∘ x = L.subtype ∘ b := funext hq
    rw [he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hker : q.ker = (J^2).restrictScalars K := by
    ext z
    exact Submodule.Quotient.mk_eq_zero _
  have h := (Submodule.map_le_iff_le_comap.mp
    (show (J.restrictScalars K).map q ≤ (Submodule.span K (Set.range x)).map q by rw [him]; rfl))
  rwa [Submodule.comap_map_eq, hker] at h
private theorem powers_le {U W : Submodule K B} (h : U ≤ W) (n : ℕ) :
    U ^ n ≤ W ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Submodule.smul_mono ih h
private theorem powers_mod_next {U W : Submodule K B} (hu : U ≤ W)
    (hw : W ≤ U ⊔ W ^ 2) (n : ℕ) (hn : 0 < n) :
    W ^ n ≤ U ^ n ⊔ W ^ (n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [Submodule.pow_one] using hw
    | succ k =>
      let m := k+1
      have hprev := ih (by omega)
      calc
        W ^ (m+1) ≤ (U ^ m ⊔ W ^ (m+1)) * W := Submodule.smul_mono hprev le_rfl
        _ = U ^ m * W ⊔ W ^ (m+2) := by rw [Submodule.sup_mul]; rfl
        _ ≤ (U ^ m * (U ⊔ W^2)) ⊔ W^(m+2) :=
          sup_le_sup_right (Submodule.smul_mono le_rfl hw) _
        _ ≤ U^(m+1) ⊔ W^(m+2) := by
          rw [Submodule.mul_sup]
          refine sup_le (sup_le le_sup_left ?_) le_sup_right
          exact le_trans (Submodule.smul_mono (powers_le hu m) le_rfl)
            ((Submodule.pow_add W (m := m) (n := 2) (by decide)).ge.trans le_sup_right)
private theorem word_mem (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J) {n : ℕ}
    (w : List.Vector A n) : wordValue x w ∈ J ^ n := by
  apply Submodule.pow_subset_pow J
  have h : wordValue x w ∈ Set.range x ^ n := by rw [← range_wordValue]; exact ⟨w,rfl⟩
  have hs : Set.range x ⊆ (J : Set B) := by rintro _ ⟨i,rfl⟩; exact hx i
  exact (Set.pow_subset_pow_left hs) h
private def eval (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J) {n : ℕ}
    (w : List.Vector A n) : layer (K := K) (J^(n+1)) (J^n) :=
  ⟨(J^(n+1)).mkQ (wordValue x w), wordValue x w, word_mem J hx w, rfl⟩
private theorem span_eval (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J)
    (hgen : J.restrictScalars K ≤ Submodule.span K (Set.range x) ⊔ (J^2).restrictScalars K)
    (n : ℕ) (hn : 0 < n) :
    Submodule.span K (Set.range (eval (K := K) J hx (n := n))) = ⊤ := by
  let W := J.restrictScalars K
  let U := Submodule.span K (Set.range x)
  let P := (J^(n+1)).restrictScalars K
  let q := (J^(n+1)).mkQ.restrictScalars K
  let L := layer (K := K) (J^(n+1)) (J^n)
  have hu : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)
  have hgen' : W ≤ U ⊔ W^2 := by
    rwa [← Submodule.restrictScalars_pow (I := J) (n := 2) (by decide)]
  have hp : q.ker = P := by ext z; exact Submodule.Quotient.mk_eq_zero _
  have hlarge : (J^n).restrictScalars K ≤ U^n ⊔ P := by
    rw [Submodule.restrictScalars_pow (Nat.ne_of_gt hn)]
    change W^n ≤ U^n ⊔ (J^(n+1)).restrictScalars K
    rw [Submodule.restrictScalars_pow (by omega : n+1 ≠ 0)]
    exact powers_mod_next hu hgen' n hn
  apply Submodule.map_injective_of_injective (show Function.Injective L.subtype from Subtype.val_injective)
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  have hv : L.subtype ∘ eval (K := K) J hx (n := n) = q ∘ (wordValue x (n := n)) := rfl
  rw [hv, Set.range_comp, ← Submodule.map_span, range_wordValue, ← Submodule.span_pow]
  change (U^n).map q = ((J^n).restrictScalars K).map q
  apply le_antisymm
  · apply Submodule.map_mono
    rw [Submodule.restrictScalars_pow (Nat.ne_of_gt hn)]
    exact powers_le hu n
  · apply Submodule.map_le_iff_le_comap.mpr
    rwa [Submodule.comap_map_eq, hp]
private theorem exists_spanning_words (J : Ideal B) [Module.Finite K (layer (K := K) (J^2) J)] :
    ∃ (s : ℕ) (x : Fin s → B) (hx : ∀ i, x i ∈ J), ∀ n : ℕ, 0 < n →
      Submodule.span K (Set.range (eval (K := K) J hx (n := n))) = ⊤ := by
  obtain ⟨s,x,hx,hgen⟩ := exists_letters (K := K) J
  exact ⟨s,x,hx,span_eval J hx hgen⟩
include alg in
private theorem sandwich_mem (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J)
    (p s : List A) {n : ℕ} (hn : 0 < n) {z : B} (hz : z ∈ J^n) :
    (p.map x).prod * z * (s.map x).prod ∈ J ^ (p.length + n + s.length) := by
  let W := J.restrictScalars K
  have words (l : List A) : (l.map x).prod ∈ W^l.length := by
    apply Submodule.pow_subset_pow W
    have hs : Set.range x ⊆ (W : Set B) := by rintro _ ⟨i,rfl⟩; exact hx i
    apply Set.pow_subset_pow_left hs
    rw [← range_wordValue]
    exact ⟨⟨l,rfl⟩,rfl⟩
  have hz' : z ∈ W^n := by
    change z ∈ (J.restrictScalars K)^n
    rw [← Submodule.restrictScalars_pow (Nat.ne_of_gt hn)]
    exact hz
  change _ ∈ (J ^ (p.length + n + s.length)).restrictScalars K
  rw [Submodule.restrictScalars_pow (by omega : p.length+n+s.length ≠ 0)]
  change _ ∈ W ^ (p.length + n + s.length)
  rw [pow_add, pow_add]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (words p) hz') (words s)
private def sandwichLinear (x : A → B) (p s : List A) : B →ₗ[K] B where
  toFun z := (p.map x).prod * z * (s.map x).prod
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp
private def quotientContext (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J)
    (p s : List A) (n : ℕ) :
    B ⧸ J^(n+1) →ₗ[K] B ⧸ J^(p.length+n+s.length+1) :=
  ((((J^(n+1)).restrictScalars K).liftQ
    (((J^(p.length+n+s.length+1)).mkQ.restrictScalars K).comp (sandwichLinear x p s))
    (by
      intro z hz
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      have h := sandwich_mem (K := K) J hx p s (n := n+1) (by omega) hz
      rw [show p.length+(n+1)+s.length = p.length+n+s.length+1 by omega] at h
      exact h)).comp
    (Submodule.Quotient.restrictScalarsEquiv K (J^(n+1))).symm.toLinearMap)
private def contextMap (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J)
    (p s : List A) (n : ℕ) (hn : 0 < n) :
    layer (K := K) (J^(n+1)) (J^n) →ₗ[K]
      layer (K := K) (J^(p.length+n+s.length+1)) (J^(p.length+n+s.length)) :=
  ((quotientContext J hx p s n).comp (layer (K := K) (J^(n+1)) (J^n)).subtype).codRestrict _
    (by
      rintro ⟨q,z,hz,rfl⟩
      exact ⟨_, sandwich_mem (K := K) J hx p s hn hz, rfl⟩)
private theorem contextMap_eval (J : Ideal B) {x : A → B} (hx : ∀ i, x i ∈ J)
    (p s : List A) {n : ℕ} (hn : 0 < n) (w : List.Vector A n) :
    contextMap (K := K) J hx p s n hn (eval J hx w) =
      eval J hx (⟨p ++ w.val ++ s, by simp [w.property, Nat.add_assoc]⟩ :
        List.Vector A (p.length+n+s.length)) := by
  apply Subtype.ext
  change (J^(p.length+n+s.length+1)).mkQ ((p.map x).prod * (w.val.map x).prod * (s.map x).prod) =
    (J^(p.length+n+s.length+1)).mkQ (((p ++ w.val ++ s).map x).prod)
  simp [mul_assoc]
end DZ.RadicalWords
namespace DZ
private theorem jacPowerOne {B : Type} [Ring B] (J : Ideal B) : J^1 = J := by
  rw [Submodule.pow_succ, Submodule.pow_zero]
  exact le_antisymm Ideal.mul_le_right fun x hx => by
    have h1 : (1 : B) ∈ (1 : Ideal B) := by rw [Ideal.one_eq_top]; exact Submodule.mem_top
    simpa using Ideal.mul_mem_mul h1 hx
private theorem pointwise_radical_layers_of_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hpow_fin : ∀ k : ℕ, Module.Finite ℂ (B ⧸ ((Ring.jacobson B) ^ k : Ideal B)))
    (n : ℕ) (hn : 0 < n) :
    n+1 ≤ Module.finrank ℂ (layer (K := ℂ) ((Ring.jacobson B)^(n+1)) ((Ring.jacobson B)^n)) := by
  classical
  let J := Ring.jacobson B
  let G (k : ℕ) := layer (K := ℂ) (J^(k+1)) (J^k)
  have _ : Nontrivial B := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    exact hinf inferInstance
  have _ : Module.Finite ℂ (B ⧸ J^2) := hpow_fin 2
  have _ : Module.Finite ℂ (layer (K := ℂ) (J^2) J) := inferInstance
  obtain ⟨s, x, hx, hspan⟩ := RadicalWords.exists_spanning_words (K := ℂ) J
  let v (k : ℕ) : NormalWords.Word (Fin s) k → G k := RadicalWords.eval J hx
  apply _l29 v hspan _ (_l22
    hinf h91 hpow_fin · 1) n hn
  intro k p t
  by_cases hk : 0 < k
  · exact ⟨RadicalWords.contextMap J hx p t k hk, RadicalWords.contextMap_eval J hx p t hk⟩
  · obtain rfl : k = 0 := by omega
    let empty : NormalWords.Word (Fin s) 0 := ⟨[], rfl⟩
    have he : v 0 empty ≠ 0 := by
      intro hz
      have hq : (J^(0+1)).mkQ (1 : B) = 0 := congrArg Subtype.val hz
      have h1 : (1 : B) ∈ J := by simpa only [Nat.zero_add, jacPowerOne] using (Submodule.Quotient.mk_eq_zero _).mp hq
      exact (Module.jacobson_lt_top B B).ne ((Ideal.eq_top_iff_one J).mpr h1)
    obtain ⟨f, hfe⟩ := Module.Projective.exists_dual_eq_one ℂ he
    refine ⟨f.smulRight (v _ (NormalWords.context p t empty)), fun w => ?_⟩
    have hw : w = empty := Subtype.ext (List.length_eq_zero_iff.mp w.property)
    subst w
    simp [LinearMap.smulRight_apply, hfe]
private theorem quadratic_radical_quotients_of_DZ {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hinf : ¬ Module.Finite ℂ B)
    (h91 : ∀ I : Ideal B, IsClosed (I : Set B) → Module.Finite ℂ (B ⧸ I) → I.FG)
    (hpow_fin : ∀ k : ℕ, Module.Finite ℂ (B ⧸ ((Ring.jacobson B) ^ k : Ideal B)))
    (n : ℕ) :
    2 * Module.finrank ℂ (B ⧸ Ring.jacobson B) + n*(n+3) ≤
      2 * Module.finrank ℂ (B ⧸ (Ring.jacobson B)^(n+1)) := by
  have h := _l45 (K := ℂ)
    (fun k => (Ring.jacobson B)^k)
    (fun k => by rw [Submodule.pow_succ]; exact Ideal.mul_le_left)
    hpow_fin
    (pointwise_radical_layers_of_DZ hinf h91 hpow_fin) n
  change 2 * Module.finrank ℂ (B ⧸ (Ring.jacobson B)^1) + _ ≤ _ at h
  rw [jacPowerOne] at h
  exact h
end DZ
namespace OMA.R_dales_zelazko_conjecture_R5
open Topology Metric
def H1 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∃ M : Ideal B, M.IsMaximal ∧ ∀ a : B, (∀ x : B, a * x ∈ M) → a = 0) →
    (∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0) →
    (∀ (M : Ideal B), M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖) →
    (TopologicalSpace.SeparableSpace B → ∀ v : B,
      { w ∈ spectrum ℂ v |
        (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
        ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
          ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
            (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
            Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable) →
    (∀ (v : B) (w : ℂ), w ∈ frontier (spectrum ℂ v) →
      (∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0) →
      ∀ (M : Ideal B), M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    Module.Finite ℂ B
def H2 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    Module.Finite ℂ (B ⧸ Ring.jacobson B) →
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∀ z ∈ Ring.jacobson B, (∀ x : B, z * x = x * z) → z = 0) →
    (∀ n : ℕ, IsClosed (((Ring.jacobson B) ^ n : Ideal B) : Set B)) →
    (∀ n : ℕ, Module.Finite ℂ (B ⧸ ((Ring.jacobson B) ^ n : Ideal B))) →
    (∀ n : ℕ, (Ring.jacobson B) ^ (n + 1) < (Ring.jacobson B) ^ n) →
    ((⨅ n : ℕ, (Ring.jacobson B) ^ n) = ⊥) →
    (∀ n : ℕ, 0 < n → Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ n) + (n + 1) ≤
      Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ (n + 1))) →
    (∀ n : ℕ, 2 * Module.finrank ℂ (B ⧸ Ring.jacobson B) + n * (n + 3) ≤
      2 * Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ (n + 1))) →
    (∀ F : Finset B, Ideal.span (F : Set B) = Ring.jacobson B →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ w : Fin n → B,
        (∀ i, w i ∈ F) ∧ δ ^ n ≤ ‖(List.ofFn w).prod‖) →
    Filter.Tendsto (fun k : ℕ => Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ k) / k)
      Filter.atTop Filter.atTop →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    Module.Finite ℂ B
lemma _l30 (A : Type) [NormedRing A] [CompleteSpace A] :
    IsClosed (Ring.jacobson A : Set A) := by
  have hcoe : (Ring.jacobson A : Set A) = ⋂ M : {M : Ideal A // M.IsMaximal}, (M.1 : Set A) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Subtype.forall]
    change x ∈ sInf {M : Ideal A | IsCoatom M} ↔ _
    rw [Submodule.mem_sInf]
    exact ⟨fun hx M hM => hx M hM.out, fun hx M hM => hx M ⟨hM⟩⟩
  rw [hcoe]
  exact isClosed_iInter fun M => R2Bridge.isClosed_of_isMaximal M.1 M.2
lemma _l12 {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (hinf : ¬ Module.Finite ℂ A)
    (hDZ : ∀ M : Ideal A, M.IsMaximal → M.FG) :
    ∃ (I : Ideal A) (_ : I.IsTwoSided), IsClosed (I : Set A) ∧
      ¬ Module.Finite ℂ (A ⧸ I) ∧
      ∀ K : Ideal (A ⧸ I), K.IsTwoSided → IsClosed (K : Set (A ⧸ I)) → K ≠ ⊥ →
        Module.Finite ℂ ((A ⧸ I) ⧸ K) := by
  have h91 : ∀ I : Ideal A, IsClosed (I : Set A) → Module.Finite ℂ (A ⧸ I) → I.FG :=
    fun I _ hfin => DZFC.fg_of_finite_codim_of_DZ hDZ I hfin
  obtain ⟨I, hI_2s, hI_cl, hI_inf, hI_max⟩ :=
    _l8 hinf h91
  refine ⟨I, hI_2s, hI_cl, hI_inf, fun K hK_2s hK_cl hK_ne => ?_⟩
  let _ : SeminormedAddCommGroup (A ⧸ I) := Submodule.Quotient.seminormedAddCommGroup I
  have hq_cont : Continuous (Ideal.Quotient.mk I : A → A ⧸ I) := continuous_quot_mk
  let K' : Ideal A := K.comap (Ideal.Quotient.mk I)
  have hK'_2s : K'.IsTwoSided := ⟨fun {a} b ha => by
    change Ideal.Quotient.mk I (a * b) ∈ K
    rw [map_mul]
    exact K.mul_mem_right (Ideal.Quotient.mk I b) ha⟩
  have hK'_cl : IsClosed (K' : Set A) := hK_cl.preimage hq_cont
  have hIK' : I < K' := by
    refine lt_of_le_of_ne (fun a ha => ?_) ?_
    · change Ideal.Quotient.mk I a ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact K.zero_mem
    · intro heq
      apply hK_ne
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hxI : x ∈ I := heq ▸ hy
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hxI) ▸ Submodule.zero_mem ⊥
  have hfin_K' : Module.Finite ℂ (A ⧸ K') := hI_max K' hK'_2s hK'_cl hIK'
  let π : A →ₐ[ℂ] ((A ⧸ I) ⧸ K) :=
    (Ideal.Quotient.mkₐ ℂ K).comp (Ideal.Quotient.mkₐ ℂ I)
  have hK'le : ∀ a ∈ K', π.toRingHom a = 0 := fun a ha => by
    change Ideal.Quotient.mk K (Ideal.Quotient.mk I a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let πQ : (A ⧸ K') →ₐ[ℂ] ((A ⧸ I) ⧸ K) :=
    { Ideal.Quotient.lift K' π.toRingHom hK'le with
      commutes' := fun c => by
        change Ideal.Quotient.lift K' π.toRingHom hK'le
          (Ideal.Quotient.mk K' (algebraMap ℂ A c)) = _
        simp only [Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes] }
  have hπQ_surj : Function.Surjective πQ.toLinearMap := fun z => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk K' x, rfl⟩
  exact Module.Finite.of_surjective πQ.toLinearMap hπQ_surj
lemma H2_raw_of_H2 (h2s : H2) :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      Module.Finite ℂ (A ⧸ Ring.jacobson A) →
      (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A := by
  intro A _ _ _ hfinJ_A hDZ_A
  by_contra hinf_A
  obtain ⟨I, hI_2s, hI_cl, hinf_B, hjust⟩ := _l12 hinf_A hDZ_A
  let B : Type := A ⧸ I
  let _ : SeminormedAddCommGroup B := Submodule.Quotient.seminormedAddCommGroup I
  let _ : NormedAddCommGroup B := Submodule.Quotient.normedAddCommGroup I
  let _ : NormedRing B :=
    { (inferInstance : Ring B), (inferInstance : NormedAddCommGroup B) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := R2Bridge.norm_mul_le_quotient I }
  let _ : NormedAlgebra ℂ B :=
    { Submodule.Quotient.normedSpace I ℂ, Ideal.Quotient.algebra ℂ with }
  have _ : CompleteSpace B := Submodule.Quotient.completeSpace I
  have hDZ_B : ∀ M : Ideal B, M.IsMaximal → M.FG := R2Bridge.quotient_fg_of_maximal I hDZ_A
  have h91_B : ∀ J : Ideal B, IsClosed (J : Set B) → Module.Finite ℂ (B ⧸ J) → J.FG :=
    fun J _ hfin => DZFC.fg_of_finite_codim_of_DZ hDZ_B J hfin
  have hfinJ_B : Module.Finite ℂ (B ⧸ Ring.jacobson B) := by
    let π : A →ₐ[ℂ] (B ⧸ Ring.jacobson B) :=
      (Ideal.Quotient.mkₐ ℂ (Ring.jacobson B)).comp (Ideal.Quotient.mkₐ ℂ I)
    have hJA_le : ∀ a ∈ Ring.jacobson A, π.toRingHom a = 0 := by
      intro a ha
      change Ideal.Quotient.mk (Ring.jacobson B) (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro M hM
      let M' : Ideal A := Ideal.comap (Ideal.Quotient.mk I) M
      have hM'_max : M'.IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨fun h1 => hM.ne_top (Ideal.eq_top_of_isUnit_mem M (by simpa [M'] using h1) isUnit_one),
          fun L x hM'L hxM' hxL => ?_⟩
        let Limg : Ideal B :=
          { carrier := (Ideal.Quotient.mk I) '' (L : Set A)
            zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
            add_mem' := by
              rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
              exact ⟨a₁ + a₂, L.add_mem ha₁ ha₂, map_add _ _ _⟩
            smul_mem' := by
              rintro r _ ⟨a₁, ha₁, rfl⟩
              obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
              exact ⟨r₀ * a₁, L.mul_mem_left r₀ ha₁, map_mul _ _ _⟩ }
        have h1Limg : (1 : B) ∈ Limg :=
          (Ideal.isMaximal_iff.mp hM).2 Limg (Ideal.Quotient.mk I x)
            (fun y hy => by
              obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
              exact ⟨z, hM'L hy, rfl⟩)
            hxM' ⟨x, hxL, rfl⟩
        obtain ⟨z, hzL, hz1⟩ := h1Limg
        have hsub : 1 - z ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hz1, sub_self]
        have hsubM' : 1 - z ∈ M' := by
          change Ideal.Quotient.mk I (1 - z) ∈ M
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hsub]
          exact M.zero_mem
        have h1L : (1 : A) = (1 - z) + z := by abel
        rw [h1L]
        exact L.add_mem (hM'L hsubM') hzL
      have haM' : a ∈ M' := by
        rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at ha
        exact ha M' hM'_max
      exact haM'
    let πQ : (A ⧸ Ring.jacobson A) →ₐ[ℂ] (B ⧸ Ring.jacobson B) :=
      { Ideal.Quotient.lift (Ring.jacobson A) π.toRingHom hJA_le with
        commutes' := fun c => by
          change Ideal.Quotient.lift (Ring.jacobson A) π.toRingHom hJA_le
            (Ideal.Quotient.mk (Ring.jacobson A) (algebraMap ℂ A c)) = _
          simp only [Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.commutes] }
    have hsurj : Function.Surjective πQ.toLinearMap := fun z => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (Ring.jacobson A) x, rfl⟩
    exact Module.Finite.of_surjective πQ.toLinearMap hsurj
  have hprime := R3ModC.prime_of_just_infinite_DZ hinf_B hjust h91_B
  have hcenter := R3ModC.zero_radical_center_of_just_infinite_DZ hinf_B hjust h91_B
    (fun J hJ => P_dzc.isClosed_of_closure_fg J hJ)
  obtain ⟨hpow_cl, hpow_fin, hpow_lt, hpow_sep, hJSR⟩ :=
    R3ModC.rad_pow_properties_and_pos_JSR hinf_B hjust hfinJ_B h91_B
      (fun J hJ => P_dzc.isClosed_of_closure_fg J hJ)
      (fun M hM => R2Bridge.isClosed_of_isMaximal M hM)
  have hlayer : ∀ n : ℕ, 0 < n →
      Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ n) + (n + 1) ≤
        Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ (n + 1)) := by
    intro n hn
    have _ := hpow_fin (n + 1)
    have hdesc : (Ring.jacobson B) ^ (n + 1) ≤ (Ring.jacobson B) ^ n := by
      rw [Submodule.pow_succ]; exact Ideal.mul_le_left
    have hsplit := DZ.quotient_finrank_eq_add_layer (K := ℂ) hdesc
    have hpt := DZ.pointwise_radical_layers_of_DZ hinf_B h91_B hpow_fin n hn
    rw [hsplit]
    exact Nat.add_le_add_left hpt _
  have hquad : ∀ n : ℕ, 2 * Module.finrank ℂ (B ⧸ Ring.jacobson B) + n * (n + 3) ≤
      2 * Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ (n + 1)) :=
    DZ.quadratic_radical_quotients_of_DZ hinf_B h91_B hpow_fin
  have hgrowth : Filter.Tendsto (fun k : ℕ => Module.finrank ℂ (B ⧸ (Ring.jacobson B) ^ k) / k)
      Filter.atTop Filter.atTop :=
    DZ.radical_growth_of_cofinite_ideal_fg hinf_B h91_B hpow_fin
  exact hinf_B (h2s B hfinJ_B hjust hprime hcenter hpow_cl hpow_fin hpow_lt hpow_sep hlayer hquad hJSR hgrowth hDZ_B)
theorem main : H1 → H2 → type_of% @OMA.S_dales_zelazko_conjecture.main := by
  intro h1s h2s A _ _ _ hDZ
  have h2 : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      Module.Finite ℂ (A ⧸ Ring.jacobson A) →
      (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A := H2_raw_of_H2 h2s
  have hCommDZ : ∀ (Z : Type) [NormedCommRing Z] [NormedAlgebra ℂ Z] [CompleteSpace Z],
      (∀ M : Ideal Z, M.IsMaximal → M.FG) → Module.Finite ℂ Z := by
    intro Z _ _ _ hDZ_Z
    let J : Ideal Z := Ring.jacobson Z
    have _ : IsClosed (J : Set Z) := _l30 Z
    let _ : SeminormedAddCommGroup (Z ⧸ J) := Submodule.Quotient.seminormedAddCommGroup J
    let _ : NormedAddCommGroup (Z ⧸ J) := Submodule.Quotient.normedAddCommGroup J
    let instNCR_Q : NormedCommRing (Z ⧸ J) :=
      { (inferInstance : CommRing (Z ⧸ J)), (inferInstance : NormedAddCommGroup (Z ⧸ J)) with
        dist_eq := dist_eq_norm_neg_add
        norm_mul_le := R2Bridge.norm_mul_le_quotient J }
    let instNA_Q : @NormedAlgebra ℂ (Z ⧸ J) _ instNCR_Q.toSeminormedRing :=
      { Submodule.Quotient.normedSpace J ℂ, Ideal.Quotient.algebra ℂ with }
    have instCS_Q : @CompleteSpace (Z ⧸ J) instNCR_Q.toUniformSpace :=
      Submodule.Quotient.completeSpace J
    have hfin_Q : Module.Finite ℂ (Z ⧸ J) :=
      @_l48 (Z ⧸ J) instNCR_Q instNA_Q instCS_Q
        (Ring.jacobson_quotient_jacobson Z) (R2Bridge.quotient_fg_of_maximal J hDZ_Z)
    exact h2 Z hfin_Q hDZ_Z
  have h91_all : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      (∀ M : Ideal B, M.IsMaximal → M.FG) → ∀ I : Ideal B, IsClosed (I : Set B) →
      Module.Finite ℂ (B ⧸ I) → I.FG :=
    fun B _ _ _ hDZ_B I _ hfin => DZFC.fg_of_finite_codim_of_DZ hDZ_B I hfin
  have hPerturb_all : ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
      ∀ (S : Ideal B), IsClosed (S : Set B) → S.FG → ∀ (L : Set B), L ⊆ (S : Set B) →
        (S : Set B) ⊆ closure (Ideal.span L : Set B) →
        ∃ F : Finset B, (F : Set B) ⊆ L ∧ S = Ideal.span (F : Set B) :=
    fun B _ _ _ S hS hfg L hL hdense => _l35 S hS hfg L hL hdense
  have hSd : ∀ (d : ℕ) (C : Type) [NormedRing C] [NormedAlgebra ℂ C] [CompleteSpace C],
      Ring.jacobson C = ⊥ →
      (∀ M : Ideal C, M.IsMaximal → M.FG) →
      (∀ (M Q : Ideal C), M.IsMaximal → [Q.IsTwoSided] →
        (∀ a : C, a ∈ Q ↔ ∀ x : C, a * x ∈ M) →
        ∃ k : ℕ, k ≤ d ∧ Nonempty ((C ⧸ Q) ≃ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
      Module.Finite ℂ C :=
    fun d C _ _ _ hss hDZ_C hdeg =>
      theorem_S_d h2 hCommDZ h91_all hPerturb_all d C hss hDZ_C hdeg
  by_contra hinf
  obtain ⟨I, hI_2s, hI_cl, hinf_B, hjust⟩ := _l12 hinf hDZ
  let B : Type := A ⧸ I
  let _ : SeminormedAddCommGroup B := Submodule.Quotient.seminormedAddCommGroup I
  let _ : NormedAddCommGroup B := Submodule.Quotient.normedAddCommGroup I
  let _ : NormedRing B :=
    { (inferInstance : Ring B), (inferInstance : NormedAddCommGroup B) with
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := R2Bridge.norm_mul_le_quotient I }
  let _ : NormedAlgebra ℂ B :=
    { Submodule.Quotient.normedSpace I ℂ, Ideal.Quotient.algebra ℂ with }
  have _ : CompleteSpace B := Submodule.Quotient.completeSpace I
  have hnt_B : Nontrivial B := by
    by_contra hnt
    have hsub : Subsingleton (A ⧸ I) := not_nontrivial_iff_subsingleton.mp hnt
    exact hinf_B ⟨⟨∅, by
      ext x
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Submodule.mem_top,
        iff_true]
      exact @Subsingleton.elim _ hsub x 0⟩⟩
  have hDZ_B : ∀ M : Ideal B, M.IsMaximal → M.FG := R2Bridge.quotient_fg_of_maximal I hDZ
  have hss_B : Ring.jacobson B = ⊥ := by
    by_contra hne
    have hJB_cl : IsClosed (Ring.jacobson B : Set B) := _l30 B
    have hfin_quot : Module.Finite ℂ (B ⧸ Ring.jacobson B) := hjust _ inferInstance hJB_cl hne
    exact hinf_B (h2 B hfin_quot hDZ_B)
  have hprime_B := R3ModA.prime_of_just_infinite_semisimple hinf_B hss_B hjust
  have hnosoc_B := R3ModA.no_minimal_idempotent_of_just_infinite_DZ hinf_B hprime_B hjust
    (fun J hJ hfin => DZFC.fg_of_finite_codim_of_DZ hDZ_B J hfin)
    (fun S hS hfg L hL hdense => _l35 S hS hfg L hL hdense)
  have hprim_B : ∃ M : Ideal B, M.IsMaximal ∧ ∀ a : B, (∀ x : B, a * x ∈ M) → a = 0 := by
    by_contra hnotprim
    push Not at hnotprim
    have hfin_prim_B : ∀ (M Q : Ideal B), M.IsMaximal → [Q.IsTwoSided] →
        (∀ a : B, a ∈ Q ↔ ∀ x : B, a * x ∈ M) → Module.Finite ℂ (B ⧸ Q) := by
      intro M Q hM hQ_2s hQ_spec
      have hQ_cl : IsClosed (Q : Set B) := R2Bridge.isClosed_of_core_eq M Q hM hQ_spec
      have hQ_ne : Q ≠ ⊥ := by
        intro hbot
        obtain ⟨a, ha, hane⟩ := hnotprim M hM
        have haQ : a ∈ Q := (hQ_spec a).mpr ha
        rw [hbot, Submodule.mem_bot] at haQ
        exact hane haQ
      exact hjust Q hQ_2s hQ_cl hQ_ne
    have hcount_B : ∀ b : B, (spectrum ℂ b).Countable :=
      R2Bridge.countable_spectrum_of_theorem_S_d hSd hss_B hDZ_B hfin_prim_B
    obtain ⟨p, hp_idem, hp_ne, hp_min⟩ :=
      BMI.exists_minimal_idempotent_of_countable_spectrum
        hss_B hcount_B hfin_prim_B
    exact hp_ne (hnosoc_B p hp_idem hp_min)
  have hnoLRAU_B : ∀ (M : Ideal B), M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖ :=
    fun M hM F hF => R3ModA.no_unbounded_LRAU_of_semisimple_zero_socle hss_B hnosoc_B
      (fun N hN => R2Bridge.isClosed_of_isMaximal N hN) M hM F hF
  have hEpeak_B : TopologicalSpace.SeparableSpace B → ∀ v : B,
      { w ∈ spectrum ℂ v |
        (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
        ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
          ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
            (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
            Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable :=
    fun hsep v => @R3ModB2.countable_peak_boundary_of_separable_DZ B _ _ _ hsep
      (fun N hN => R2Bridge.isClosed_of_isMaximal N hN) hDZ_B v
  have hTDZ_B : ∀ (v : B) (w : ℂ), w ∈ frontier (spectrum ℂ v) →
      (∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0) →
      ∀ (M : Ideal B), M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M :=
    fun v w hw hl M hM hvw => R3ModB2.frontier_span_lt_maximal_of_no_left_ann
      (fun N hN => R2Bridge.isClosed_of_isMaximal N hN)
      (fun J hJ => P_dzc.isClosed_of_closure_fg J hJ)
      hDZ_B v w hw hl M hM hvw
  exact hinf_B (h1s B hjust hss_B hprime_B hprim_B hnosoc_B hnoLRAU_B hEpeak_B hTDZ_B hDZ_B)
end OMA.R_dales_zelazko_conjecture_R5

import OMAStatements.S_mo_255240
import Mathlib

namespace P255240

open OMA.S_mo_255240

section Hoffman

variable {ι : Type} [Fintype ι] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Bad (b : ι → V) (T : Finset ι) : Prop :=
  ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, i ∉ T → μ i = 0) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • b i = 0

lemma sep (b : ι → V) (T : Finset ι) (h : ¬ Bad b T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ i, i ∉ T → w i = 0) →
      ∑ i, w i ≤ K * ‖∑ i, w i • b i‖ := by
  classical
  have h0 : (0 : V) ∉ convexHull ℝ (b '' (T : Set ι)) := by
    intro hmem
    rw [mem_convexHull_iff_exists_fintype] at hmem
    obtain ⟨κ, _, w, zf, hw0, hw1, hz, hsum⟩ := hmem
    choose c hcT hcb using hz
    apply h
    refine ⟨fun i => ∑ k, if c k = i then w k else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Finset.sum_nonneg (fun k _ => by split_ifs; exact hw0 k; exact le_rfl)
    · intro i hi
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro rfl
      exact hi (hcT k)
    · rw [Finset.sum_comm]
      simp [hw1]
    · simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      simp [ite_smul, hcb, hsum]
  have hc : IsCompact (convexHull ℝ (b '' (T : Set ι))) :=
    Set.Finite.isCompact_convexHull ℝ (T.finite_toSet.image b)
  obtain ⟨f, u, hu0, hub⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc.isClosed h0
  have hu : 0 < u := by simpa using hu0
  refine ⟨‖f‖ / u, by positivity, fun w hw hwT => ?_⟩
  have h1 : u * ∑ i, w i ≤ f (∑ i, w i • b i) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
    by_cases hi : i ∈ T
    · exact mul_le_mul_of_nonneg_left (hub _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)).le (hw i)
    · rw [hwT i hi]
      simp
  have h2 : f (∑ i, w i • b i) ≤ ‖f‖ * ‖∑ i, w i • b i‖ :=
    (Real.le_norm_self _).trans (f.le_opNorm _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  linarith

noncomputable def sgn (σ : ι → Bool) (i : ι) : ℝ := if σ i then 1 else -1

lemma hoffman (a : ι → V) : ∃ L : ℝ, 0 ≤ L ∧ ∀ p p' : ι → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ p' i) →
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i • a i = ∑ i, p i • a i ∧
      ∑ i, |q i - p' i| ≤ L * ‖∑ i, p i • a i - ∑ i, p' i • a i‖ := by
  classical
  have hK : ∀ σT : (ι → Bool) × Finset ι, ∃ K : ℝ, 0 ≤ K ∧
      (¬ Bad (fun i => sgn σT.1 i • a i) σT.2 →
        ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∀ i, i ∉ σT.2 → w i = 0) →
        ∑ i, w i ≤ K * ‖∑ i, w i • (sgn σT.1 i • a i)‖) := by
    intro σT
    by_cases hb : Bad (fun i => sgn σT.1 i • a i) σT.2
    · exact ⟨0, le_rfl, fun h => absurd hb h⟩
    · obtain ⟨K, hK0, hK⟩ := sep _ _ hb
      exact ⟨K, hK0, fun _ => hK⟩
  choose K hK0 hKb using hK
  refine ⟨∑ σT, K σT, Finset.sum_nonneg (fun σT _ => hK0 σT), ?_⟩
  intro p p' hp hp'
  -- the compact box
  set z := ∑ i, p i • a i with hz
  let B : Set (ι → ℝ) := Set.Icc (p ⊓ p') (p ⊔ p') ∩ {q | ∑ i, q i • a i = z}
  have hBc : IsCompact B := by
    apply IsCompact.inter_right isCompact_Icc
    exact isClosed_eq (by fun_prop) continuous_const
  have hBne : B.Nonempty := ⟨p, ⟨inf_le_left, le_sup_left⟩, rfl⟩
  have hg : ContinuousOn (fun q : ι → ℝ => ∑ i, |q i - p' i|) B := by
    apply Continuous.continuousOn
    fun_prop
  obtain ⟨q0, hq0B, hq0min⟩ := hBc.exists_isMinOn hBne hg
  have hq0box : ∀ i, min (p i) (p' i) ≤ q0 i ∧ q0 i ≤ max (p i) (p' i) :=
    fun i => ⟨hq0B.1.1 i, hq0B.1.2 i⟩
  have hq0z : ∑ i, q0 i • a i = z := hq0B.2
  let σ : ι → Bool := fun i => decide (p' i ≤ p i)
  let T : Finset ι := Finset.univ.filter (fun i => q0 i - p' i ≠ 0)
  have hsd : ∀ i, |q0 i - p' i| * sgn σ i = q0 i - p' i := by
    intro i
    have := hq0box i
    by_cases hi : p' i ≤ p i
    · have : sgn σ i = 1 := by simp [sgn, σ, hi]
      rw [this, mul_one, abs_of_nonneg]
      rw [min_eq_right hi] at *
      linarith [(hq0box i).1, min_eq_right hi ▸ (hq0box i).1]
    · have hs : sgn σ i = -1 := by simp [sgn, σ, hi]
      have hi' : p i ≤ p' i := (not_le.mp hi).le
      rw [hs, abs_of_nonpos]
      · ring
      · have := (hq0box i).2
        rw [max_eq_right hi'] at this
        linarith
  have hnb : ¬ Bad (fun i => sgn σ i • a i) T := by
    rintro ⟨μ, hμ0, hμT, hμ1, hμs⟩
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∑ i, μ i = 0 := Finset.sum_eq_zero (fun i _ => hμT i (by simp [hne]))
      linarith
    obtain ⟨i0, hi0T, hi0min⟩ := Finset.exists_min_image T (fun i => |q0 i - p' i|) hTne
    set t := |q0 i0 - p' i0| with ht
    have htpos : 0 < t := by
      have : q0 i0 - p' i0 ≠ 0 := by simpa [T] using hi0T
      exact abs_pos.mpr this
    have hμle : ∀ i, μ i ≤ 1 := by
      intro i
      rw [← hμ1]
      exact Finset.single_le_sum (fun j _ => hμ0 j) (Finset.mem_univ i)
    have htμ : ∀ i, t * μ i ≤ |q0 i - p' i| := by
      intro i
      by_cases hi : i ∈ T
      · have h1 := hi0min i hi
        have h2 := hμle i
        have h3 := hμ0 i
        nlinarith
      · rw [hμT i hi]
        simp
    let q : ι → ℝ := fun i => q0 i - t * μ i * sgn σ i
    have key : ∀ i, min (p i) (p' i) ≤ q i ∧ q i ≤ max (p i) (p' i) ∧
        |q i - p' i| = |q0 i - p' i| - t * μ i := by
      intro i
      have hb := hq0box i
      have h1 := htμ i
      have h2 : 0 ≤ t * μ i := mul_nonneg htpos.le (hμ0 i)
      by_cases hi : p' i ≤ p i
      · have hs : sgn σ i = 1 := by simp [sgn, σ, hi]
        rw [min_eq_right hi, max_eq_left hi] at *
        have hd : 0 ≤ q0 i - p' i := by linarith
        rw [abs_of_nonneg hd] at h1 ⊢
        have hqi : q i = q0 i - t * μ i := by simp [q, hs]
        rw [hqi]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [abs_of_nonneg (by linarith)]
        ring
      · have hs : sgn σ i = -1 := by simp [sgn, σ, hi]
        have hi' : p i ≤ p' i := (not_le.mp hi).le
        rw [min_eq_left hi', max_eq_right hi'] at *
        have hd : q0 i - p' i ≤ 0 := by linarith
        rw [abs_of_nonpos hd] at h1 ⊢
        have hqi : q i = q0 i + t * μ i := by simp [q, hs]
        rw [hqi]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [abs_of_nonpos (by linarith)]
        ring
    have hqB : q ∈ B := by
      refine ⟨⟨fun i => (key i).1, fun i => (key i).2.1⟩, ?_⟩
      show ∑ i, q i • a i = z
      have : ∑ i, q i • a i = ∑ i, q0 i • a i - t • ∑ i, μ i • (sgn σ i • a i) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [q, sub_smul, smul_smul]
        congr 2
        ring
      rw [this, hμs, hq0z]
      simp
    have hmin : ∑ i, |q0 i - p' i| ≤ ∑ i, |q i - p' i| := hq0min hqB
    have : ∑ i, |q i - p' i| = ∑ i, |q0 i - p' i| - t := by
      rw [Finset.sum_congr rfl (fun i _ => (key i).2.2), Finset.sum_sub_distrib, ← Finset.mul_sum,
        hμ1, mul_one]
    linarith
  have hbound := hKb (σ, T) hnb (fun i => |q0 i - p' i|) (fun i => abs_nonneg _)
    (fun i hi => by
      have : q0 i - p' i = 0 := by simpa [T] using hi
      simp [this])
  refine ⟨q0, ?_, hq0z, ?_⟩
  · intro i
    exact le_trans (le_min (hp i) (hp' i)) (hq0box i).1
  · have heq : ∑ i, |q0 i - p' i| • (sgn σ i • a i) = z - ∑ i, p' i • a i := by
      rw [← hq0z, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, hsd i, sub_smul]
    rw [heq] at hbound
    refine hbound.trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Finset.single_le_sum (f := K) (fun σT _ => hK0 σT) (Finset.mem_univ (σ, T))

end Hoffman

noncomputable def avec {n : ℕ} (x : Fin n → ℝ) (ij : Fin n × Fin n) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (Pi.single ij.1 1, Pi.single ij.2 1, Pi.single ij.1 (x ij.2 - x ij.1))

lemma A_eq {n : ℕ} (x : Fin n → ℝ) (p : Fin n → Fin n → ℝ) :
    ∑ ij : Fin n × Fin n, p ij.1 ij.2 • avec x ij =
      (fun i => ∑ j, p i j, fun j => ∑ i, p i j, fun i => ∑ j, p i j * (x j - x i)) := by
  classical
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [avec, Prod.fst_sum, Finset.sum_apply, Fintype.sum_prod_type, Pi.single_apply]
  · funext j
    simp [avec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Fintype.sum_prod_type,
      Pi.single_apply]
  · funext i
    simp [avec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Fintype.sum_prod_type,
      Pi.single_apply]

lemma mem_iff {n : ℕ} (x α β : Fin n → ℝ) (p : Fin n → Fin n → ℝ) :
    p ∈ M x α β ↔ (∀ i j, 0 ≤ p i j) ∧
      ∑ ij : Fin n × Fin n, p ij.1 ij.2 • avec x ij = (α, β, 0) := by
  rw [A_eq]
  have hd : ∀ i, ∑ j, p i j * (x j - x i) = ∑ j, p i j * x j - (∑ j, p i j) * x i := by
    intro i
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h3, Prod.ext (funext h1) (Prod.ext (funext h2) (funext fun i => ?_))⟩
    show ∑ j, p i j * (x j - x i) = 0
    rw [hd, h4, h1]
    ring
  · rintro ⟨h3, h⟩
    have h1 : ∀ i, ∑ j, p i j = α i := fun i => congrFun (congrArg Prod.fst h) i
    have h2 : ∀ j, ∑ i, p i j = β j := fun j => congrFun (congrArg (fun t => t.2.1) h) j
    have h4 : ∀ i, ∑ j, p i j * (x j - x i) = 0 := fun i => congrFun (congrArg (fun t => t.2.2) h) i
    refine ⟨h1, h2, h3, fun i => ?_⟩
    have := h4 i
    rw [hd, h1] at this
    linarith

lemma one_side {n : ℕ} (x : Fin n → ℝ) (c : Fin n → Fin n → ℝ) (L : ℝ)
    (hL : ∀ p p' : Fin n × Fin n → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ p' i) →
      ∃ q : Fin n × Fin n → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i • avec x i = ∑ i, p i • avec x i ∧
        ∑ i, |q i - p' i| ≤ L * ‖∑ i, p i • avec x i - ∑ i, p' i • avec x i‖)
    (α β α' β' : Fin n → ℝ) (hα : IsProb α) (hne : (M x α β).Nonempty)
    (hne' : (M x α' β').Nonempty) :
    P x c α' β' ≤ P x c α β + (∑ i, ∑ j, |c i j|) * L * ‖(α - α', β - β')‖ := by
  obtain ⟨p0, hp0⟩ := hne
  have hbdd : BddAbove ((fun p : Fin n → Fin n → ℝ => ∑ i, ∑ j, p i j * c i j) '' M x α β) := by
    refine ⟨∑ i, ∑ j, |c i j|, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h0 := hp.2.2.1 i j
    have h1 : p i j ≤ 1 := by
      calc p i j ≤ ∑ j, p i j :=
            Finset.single_le_sum (f := fun j => p i j) (fun j _ => hp.2.2.1 i j) (Finset.mem_univ j)
        _ = α i := hp.1 i
        _ ≤ ∑ i, α i := Finset.single_le_sum (f := α) (fun i _ => hα.1 i) (Finset.mem_univ i)
        _ = 1 := hα.2
    calc p i j * c i j ≤ p i j * |c i j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |c i j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |c i j| := one_mul _
  unfold P
  apply csSup_le (hne'.image _)
  rintro _ ⟨p', hp', rfl⟩
  have hp0' := (mem_iff x α β p0).1 hp0
  have hp'' := (mem_iff x α' β' p').1 hp'
  obtain ⟨q, hq0, hqA, hqd⟩ := hL (fun ij => p0 ij.1 ij.2) (fun ij => p' ij.1 ij.2)
    (fun ij => hp0'.1 _ _) (fun ij => hp''.1 _ _)
  have hqM : (fun i j => q (i, j)) ∈ M x α β := by
    rw [mem_iff]
    exact ⟨fun i j => hq0 _, hqA.trans hp0'.2⟩
  have hle := le_csSup hbdd (Set.mem_image_of_mem _ hqM)
  rw [hp0'.2, hp''.2] at hqd
  have hnorm : ‖((α, β, (0 : Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) - (α', β', 0)‖
      = ‖(α - α', β - β')‖ := by
    simp [Prod.norm_def]
  rw [hnorm] at hqd
  have hC : ∀ i j, |c i j| ≤ ∑ i, ∑ j, |c i j| := by
    intro i j
    calc |c i j| ≤ ∑ j, |c i j| :=
          Finset.single_le_sum (f := fun j => |c i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, |c i j| :=
          Finset.single_le_sum (f := fun i => ∑ j, |c i j|)
            (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i)
  have hdiff : ∑ i, ∑ j, p' i j * c i j - ∑ i, ∑ j, q (i, j) * c i j
      ≤ (∑ i, ∑ j, |c i j|) * ∑ ij : Fin n × Fin n, |q ij - p' ij.1 ij.2| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    calc p' i j * c i j - q (i, j) * c i j = (p' i j - q (i, j)) * c i j := by ring
      _ ≤ |(p' i j - q (i, j)) * c i j| := le_abs_self _
      _ = |c i j| * |q (i, j) - p' i j| := by rw [abs_mul, abs_sub_comm, mul_comm]
      _ ≤ (∑ i, ∑ j, |c i j|) * |q (i, j) - p' i j| :=
          mul_le_mul_of_nonneg_right (hC i j) (abs_nonneg _)
  have hCnn : 0 ≤ ∑ i, ∑ j, |c i j| :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have := mul_le_mul_of_nonneg_left hqd hCnn
  show ∑ i, ∑ j, p' i j * c i j ≤ _
  rw [mul_assoc]
  linarith

end P255240

open OMA.S_mo_255240 P255240 in
theorem OMA.solution : type_of% @OMA.S_mo_255240.main := by
  intro n x c _
  obtain ⟨L, hL0, hL⟩ := hoffman (avec x)
  have hCnn : 0 ≤ ∑ i, ∑ j, |c i j| :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  refine ⟨fun z => (∑ i, ∑ j, |c i j|) * L * ‖z‖, by fun_prop, fun z => by positivity, by simp, ?_⟩
  intro α β α' β' hα hβ hα' hβ' hne hne'
  have h1 := one_side x c L hL α β α' β' hα hne hne'
  have h2 := one_side x c L hL α' β' α β hα' hne' hne
  have hn : ‖(α' - α, β' - β)‖ = ‖(α - α', β - β')‖ := by
    rw [← norm_neg]
    simp
  rw [hn] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

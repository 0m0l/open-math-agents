import OMAStatements.S_mo_298478
import Mathlib

namespace OMA.MO298478

variable {K : Type*} [MetricSpace K] [CompactSpace K]

noncomputable def Φ (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (g : C(K, ℝ)) (t : K) (a : A) : ℝ :=
  ((f a : A) : C(K, ℝ)) t + (L : ℝ) * dist g (a : C(K, ℝ))

theorem Φ_cont (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    (g : C(K, ℝ)) : Continuous (fun p : K × A => Φ A f L g p.1 p.2) := by
  have h1 : Continuous (fun p : K × A => (((f p.2 : A) : C(K, ℝ)), p.1)) :=
    (continuous_subtype_val.comp (hf.continuous.comp continuous_snd)).prodMk continuous_fst
  have hev : Continuous (fun q : C(K, ℝ) × K => q.1 q.2) := by continuity
  have h2 : Continuous (fun p : K × A => ((f p.2 : A) : C(K, ℝ)) p.1) := hev.comp h1
  have h3 : Continuous (fun p : K × A => (L : ℝ) * dist g ((p.2 : A) : C(K, ℝ))) :=
    continuous_const.mul (continuous_const.dist (continuous_subtype_val.comp continuous_snd))
  exact h2.add h3

theorem Φ_cont_a (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    (g : C(K, ℝ)) (t : K) : Continuous (Φ A f L g t) :=
  (Φ_cont A f L hf g).comp (Continuous.prodMk continuous_const continuous_id)

noncomputable def F (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    [CompactSpace A] (g : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun t => sInf ((Φ A f L g t) '' Set.univ),
    IsCompact.continuous_sInf isCompact_univ (Φ_cont A f L hf g)⟩

theorem F_le (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    [CompactSpace A] (g : C(K, ℝ)) (t : K) (a : A) : F A f L hf g t ≤ Φ A f L g t a := by
  show sInf ((Φ A f L g t) '' Set.univ) ≤ Φ A f L g t a
  apply csInf_le
  · exact (isCompact_univ.image (Φ_cont_a A f L hf g t)).bddBelow
  · exact ⟨a, Set.mem_univ a, rfl⟩

theorem F_att (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    [CompactSpace A] [Nonempty A] (g : C(K, ℝ)) (t : K) :
    ∃ a : A, F A f L hf g t = Φ A f L g t a := by
  have hmem := (isCompact_univ.image (Φ_cont_a A f L hf g t)).sInf_mem
    (Set.univ_nonempty.image _)
  obtain ⟨a, _, ha⟩ := hmem
  exact ⟨a, ha.symm⟩

theorem Φ_shift (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (g h : C(K, ℝ)) (t : K) (a : A) :
    Φ A f L h t a ≤ Φ A f L g t a + (L : ℝ) * dist g h := by
  unfold Φ
  have h3 : dist h (a : C(K, ℝ)) ≤ dist g h + dist g (a : C(K, ℝ)) :=
    calc dist h (a : C(K, ℝ)) ≤ dist h g + dist g (a : C(K, ℝ)) := dist_triangle _ _ _
      _ = dist g h + dist g (a : C(K, ℝ)) := by rw [dist_comm h g]
  nlinarith [mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg L)]

theorem F_lip (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    [CompactSpace A] [Nonempty A] : LipschitzWith L (F A f L hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  rw [Real.dist_eq, abs_le]
  constructor
  · obtain ⟨a, ha⟩ := F_att A f L hf g t
    have h1 := F_le A f L hf h t a
    have h2 := Φ_shift A f L g h t a
    linarith
  · obtain ⟨a, ha⟩ := F_att A f L hf h t
    have h1 := F_le A f L hf g t a
    have h2 := Φ_shift A f L h g t a
    rw [dist_comm h g] at h2
    linarith

theorem F_ext (A : Set C(K, ℝ)) (f : A → A) (L : NNReal) (hf : LipschitzWith L f)
    [CompactSpace A] [Nonempty A] (a₀ : A) :
    F A f L hf (a₀ : C(K, ℝ)) = ((f a₀ : A) : C(K, ℝ)) := by
  ext t
  apply le_antisymm
  · have h1 := F_le A f L hf (a₀ : C(K, ℝ)) t a₀
    have h2 : Φ A f L (a₀ : C(K, ℝ)) t a₀ = ((f a₀ : A) : C(K, ℝ)) t := by
      unfold Φ
      rw [dist_self, mul_zero, add_zero]
    linarith
  · obtain ⟨a, ha⟩ := F_att A f L hf (a₀ : C(K, ℝ)) t
    rw [ha]
    unfold Φ
    have h1 : dist (f a₀) (f a) ≤ (L : ℝ) * dist a₀ a := hf.dist_le_mul a₀ a
    have h2 : dist (((f a₀ : A) : C(K, ℝ)) t) (((f a : A) : C(K, ℝ)) t) ≤
        dist ((f a₀ : A) : C(K, ℝ)) ((f a : A) : C(K, ℝ)) := ContinuousMap.dist_apply_le_dist t
    rw [Real.dist_eq] at h2
    have h3 := le_abs_self (((f a₀ : A) : C(K, ℝ)) t - ((f a : A) : C(K, ℝ)) t)
    have h4 : dist (f a₀) (f a) = dist ((f a₀ : A) : C(K, ℝ)) ((f a : A) : C(K, ℝ)) := rfl
    have h5 : dist a₀ a = dist (a₀ : C(K, ℝ)) (a : C(K, ℝ)) := rfl
    rw [h4, h5] at h1
    linarith

end OMA.MO298478

theorem OMA.solution : type_of% @OMA.S_mo_298478.main := by
  intro K _ _ A f L hA hf
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  by_cases hne : Nonempty A
  · haveI := hne
    exact ⟨OMA.MO298478.F A f L hf, OMA.MO298478.F_lip A f L hf,
      fun a => OMA.MO298478.F_ext A f L hf a⟩
  · exact ⟨fun _ => 0, LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_self]; positivity),
      fun a => (hne ⟨a⟩).elim⟩

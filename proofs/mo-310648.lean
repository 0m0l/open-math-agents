import OMAStatements.S_mo_310648
import Mathlib

namespace OMA.S_mo_310648
open Set

theorem ext_char {d : ℕ} (T : Bounds (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ (feasible T).extremePoints ℝ ↔ x ∈ feasible T ∧ ∃ A ⊆ T, tight A = {x} := by
  classical
  constructor
  · intro hx
    rw [mem_extremePoints] at hx
    obtain ⟨hxf, hx2⟩ := hx
    refine ⟨hxf, T.filter (fun b => b.1 x = b.2), Finset.filter_subset _ _, ?_⟩
    ext z
    simp only [mem_singleton_iff]
    constructor
    · intro hz
      have hz' : ∀ b ∈ T, b.1 x = b.2 → b.1 z = b.2 := by
        intro b hb hbx
        exact hz b (Finset.mem_filter.2 ⟨hb, hbx⟩)
      have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ b ∈ T,
          b.1 (x + ε • (z - x)) ≤ b.2 ∧ b.1 (x - ε • (z - x)) ≤ b.2 := by
        rw [Filter.eventually_all_finset]
        intro b hb
        by_cases hbx : b.1 x = b.2
        · refine Filter.Eventually.of_forall (fun ε => ?_)
          have := hz' b hb hbx
          simp [map_add, map_sub, map_smul, this, hbx]
        · have hlt : b.1 x < b.2 := lt_of_le_of_ne (hxf b hb) hbx
          have hc1 : Continuous (fun ε : ℝ => b.1 (x + ε • (z - x))) := by
            simp only [map_add, map_smul, smul_eq_mul]; fun_prop
          have hc2 : Continuous (fun ε : ℝ => b.1 (x - ε • (z - x))) := by
            simp only [map_sub, map_smul, smul_eq_mul]; fun_prop
          have e1 : ∀ᶠ ε in nhds (0:ℝ), b.1 (x + ε • (z - x)) < b.2 := by
            have := hc1.continuousAt (x := 0)
            refine this.eventually (gt_mem_nhds ?_)
            simpa using hlt
          have e2 : ∀ᶠ ε in nhds (0:ℝ), b.1 (x - ε • (z - x)) < b.2 := by
            have := hc2.continuousAt (x := 0)
            refine this.eventually (gt_mem_nhds ?_)
            simpa using hlt
          exact nhdsWithin_le_nhds ((e1.and e2).mono (fun ε h => ⟨h.1.le, h.2.le⟩))
      obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hεpos' : 0 < ε := hεpos
      have h1 : x + ε • (z - x) ∈ feasible T := fun b hb => (hε b hb).1
      have h2 : x - ε • (z - x) ∈ feasible T := fun b hb => (hε b hb).2
      have hseg : x ∈ openSegment ℝ (x + ε • (z - x)) (x - ε • (z - x)) :=
        ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
          rw [← smul_add]; simp [add_add_sub_cancel]; module⟩
      have := (hx2 _ h1 _ h2 hseg).1
      have h3 : ε • (z - x) = 0 := by simpa using this
      rcases smul_eq_zero.1 h3 with h | h
      · exact absurd h hεpos'.ne'
      · exact sub_eq_zero.1 h
    · rintro rfl
      intro b hb
      exact (Finset.mem_filter.1 hb).2
  · rintro ⟨hxf, A, hAT, hA⟩
    rw [mem_extremePoints]
    refine ⟨hxf, ?_⟩
    intro x₁ h1 x₂ h2 ⟨a, b, ha, hb, hab, hxe⟩
    have hxA : x ∈ tight A := by rw [hA]; rfl
    have key : ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 → ∀ y₁ ∈ feasible T, ∀ y₂ ∈ feasible T,
        a • y₁ + b • y₂ = x → y₁ = x := by
      intro a b ha hb hab y₁ hy₁ y₂ hy₂ he
      have : y₁ ∈ tight A := by
        intro c hc
        have e := hxA c hc
        have l1 := hy₁ c (hAT hc)
        have l2 := hy₂ c (hAT hc)
        rw [← he] at e
        simp only [map_add, map_smul, smul_eq_mul] at e
        have hs : a * c.2 + b * c.2 = c.2 := by rw [← add_mul, hab, one_mul]
        have n1 := mul_nonneg ha.le (sub_nonneg.2 l1)
        have n2 := mul_nonneg hb.le (sub_nonneg.2 l2)
        have z1 : a * (c.2 - c.1 y₁) = 0 := by nlinarith
        rcases mul_eq_zero.1 z1 with h | h
        · exact absurd h ha.ne'
        · linarith
      rw [hA] at this
      exact this
    have k1 := key a b ha hb hab x₁ h1 x₂ h2 hxe
    have k2 := key b a hb ha (by linarith) x₂ h2 x₁ h1 (by rw [add_comm]; exact hxe)
    exact ⟨k1, k2⟩

theorem exists_between {ι κ : Type} (N : Finset ι) (P : Finset κ) (lo : ι → ℝ) (up : κ → ℝ)
    (h : ∀ q ∈ N, ∀ p ∈ P, lo q ≤ up p) :
    ∃ t : ℝ, (∀ q ∈ N, lo q ≤ t) ∧ ∀ p ∈ P, t ≤ up p := by
  by_cases hN : N.Nonempty
  · obtain ⟨q0, hq0, hmax⟩ := Finset.exists_max_image N lo hN
    exact ⟨lo q0, hmax, fun p hp => h q0 hq0 p hp⟩
  · by_cases hP : P.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image P up hP
      refine ⟨up p0, ?_, hmin⟩
      intro q hq
      exact absurd ⟨q, hq⟩ hN
    · refine ⟨0, ?_, ?_⟩
      · intro q hq; exact absurd ⟨q, hq⟩ hN
      · intro p hp; exact absurd ⟨p, hp⟩ hP

theorem shadow_poly {E : Type} [AddCommGroup E] [Module ℝ E] (B : Bounds E) (w : E) :
    ∃ B' : Bounds E, feasible B' = {x | ∃ t : ℝ, x + t • w ∈ feasible B} := by
  classical
  set P : Finset ((E →ₗ[ℝ] ℝ) × ℝ) := B.filter (fun b => 0 < b.1 w) with hP
  set N : Finset ((E →ₗ[ℝ] ℝ) × ℝ) := B.filter (fun b => b.1 w < 0) with hN
  set Z : Finset ((E →ₗ[ℝ] ℝ) × ℝ) := B.filter (fun b => b.1 w = 0) with hZ
  let comb : ((E →ₗ[ℝ] ℝ) × ℝ) × ((E →ₗ[ℝ] ℝ) × ℝ) → ((E →ₗ[ℝ] ℝ) × ℝ) :=
    fun pq => ((pq.1.1 w) • pq.2.1 - (pq.2.1 w) • pq.1.1, (pq.1.1 w) * pq.2.2 - (pq.2.1 w) * pq.1.2)
  refine ⟨Z ∪ (P ×ˢ N).image comb, ?_⟩
  ext x
  simp only [feasible, mem_setOf_eq]
  constructor
  · intro hx
    -- find t
    have hlo : ∀ q ∈ N, ∀ p ∈ P,
        (q.1 x - q.2) / (-(q.1 w)) ≤ (p.2 - p.1 x) / (p.1 w) := by
      intro q hq p hp
      have hq' := Finset.mem_filter.1 hq
      have hp' := Finset.mem_filter.1 hp
      rw [div_le_div_iff₀ (by linarith [hq'.2]) hp'.2]
      have := hx (comb (p, q)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩))
      simp only [comb, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
      nlinarith [this]
    obtain ⟨t, ht1, ht2⟩ := exists_between N P (fun q => (q.1 x - q.2) / (-(q.1 w)))
      (fun p => (p.2 - p.1 x) / (p.1 w)) hlo
    refine ⟨t, ?_⟩
    intro b hb
    simp only [map_add, map_smul, smul_eq_mul]
    rcases lt_trichotomy (b.1 w) 0 with h | h | h
    · have := ht1 b (Finset.mem_filter.2 ⟨hb, h⟩)
      rw [div_le_iff₀ (by linarith)] at this
      nlinarith
    · have := hx b (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hb, h⟩))
      rw [h]; linarith
    · have := ht2 b (Finset.mem_filter.2 ⟨hb, h⟩)
      rw [le_div_iff₀ h] at this
      nlinarith
  · rintro ⟨t, ht⟩ b hb
    rcases Finset.mem_union.1 hb with hb | hb
    · have hb' := Finset.mem_filter.1 hb
      have := ht b hb'.1
      simp only [map_add, map_smul, smul_eq_mul, hb'.2, mul_zero, add_zero] at this
      exact this
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
      have hp' := Finset.mem_filter.1 hp
      have hq' := Finset.mem_filter.1 hq
      have h1 := ht p hp'.1
      have h2 := ht q hq'.1
      simp only [map_add, map_smul, smul_eq_mul] at h1 h2
      simp only [comb, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2 hp'.2.le, mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 hq'.2.le)]

theorem shadow_poly_iter {E : Type} [AddCommGroup E] [Module ℝ E] :
    ∀ (k : ℕ) (B : Bounds E) (w : Fin k → E),
    ∃ B' : Bounds E, feasible B' = {x | ∃ t : Fin k → ℝ, x + ∑ j, t j • w j ∈ feasible B} := by
  intro k
  induction k with
  | zero =>
    intro B w
    exact ⟨B, by ext x; simp⟩
  | succ k ih =>
    intro B w
    obtain ⟨B1, h1⟩ := ih B (fun j => w j.succ)
    obtain ⟨B2, h2⟩ := shadow_poly B1 (w 0)
    refine ⟨B2, ?_⟩
    rw [h2]
    ext x
    simp only [mem_setOf_eq, h1]
    constructor
    · rintro ⟨s, t', ht⟩
      refine ⟨Fin.cons s t', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      convert ht using 1
      abel
    · rintro ⟨t, ht⟩
      refine ⟨t 0, fun j => t j.succ, ?_⟩
      rw [Fin.sum_univ_succ] at ht
      convert ht using 1
      abel

theorem preimage_poly {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (g : F →ₗ[ℝ] E) (B : Bounds E) :
    ∃ B' : Bounds F, feasible B' = g ⁻¹' feasible B := by
  classical
  refine ⟨B.image (fun b => (b.1 ∘ₗ g, b.2)), ?_⟩
  ext x
  simp only [feasible, mem_setOf_eq, mem_preimage, Finset.mem_image, forall_exists_index, and_imp]
  constructor
  · intro h b hb
    exact h _ b hb rfl
  · rintro h _ b hb rfl
    exact h b hb

theorem cone_poly {d k : ℕ} (a : Fin k → Fin d → ℝ) (y : Fin d → ℝ) :
    ∃ B : Bounds (Fin d → ℝ), feasible B = translatedCone a y := by
  classical
  let E := (Fin d → ℝ) × (Fin k → ℝ)
  let φ : Fin d → (E →ₗ[ℝ] ℝ) := fun i =>
    (LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin d → ℝ) (Fin k → ℝ)) -
      ∑ j, (a j i - y i) • (LinearMap.proj j ∘ₗ LinearMap.snd ℝ (Fin d → ℝ) (Fin k → ℝ))
  let f1 : Fin k → (E →ₗ[ℝ] ℝ) × ℝ := fun j =>
    (-(LinearMap.proj j ∘ₗ LinearMap.snd ℝ (Fin d → ℝ) (Fin k → ℝ)), (0:ℝ))
  let f2 : Fin d → (E →ₗ[ℝ] ℝ) × ℝ := fun i => (φ i, y i)
  let f3 : Fin d → (E →ₗ[ℝ] ℝ) × ℝ := fun i => (-(φ i), -(y i))
  let B0 : Bounds E := (Finset.univ.image f1 ∪ Finset.univ.image f2) ∪ Finset.univ.image f3
  have hφ : ∀ (p : E) i, φ i p = p.1 i - ∑ j, (a j i - y i) * p.2 j := by
    intro p i; simp [φ] <;> rfl
  have hB0 : feasible B0 = {p : E | (∀ j, 0 ≤ p.2 j) ∧ p.1 = y + ∑ j, p.2 j • (a j - y)} := by
    ext p
    have e : ∀ i, ∑ j, p.2 j * (a j i - y i) = ∑ j, (a j i - y i) * p.2 j := by
      intro i; apply Finset.sum_congr rfl; intro j _; ring
    simp only [feasible, mem_setOf_eq]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have := h (f1 j) (by simp [B0])
        simp [f1] at this; exact this
      · funext i
        have a2 := h (f2 i) (by simp [B0])
        have a3 := h (f3 i) (by simp [B0])
        simp only [f2, f3, LinearMap.neg_apply] at a2 a3
        rw [hφ] at a2 a3
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linarith [e i]
    · rintro ⟨h1, h2⟩ b hb
      simp only [B0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hb
      have hi : ∀ i, p.1 i = y i + ∑ j, p.2 j * (a j i - y i) := by
        intro i
        have := congrFun h2 i
        simpa [Finset.sum_apply] using this
      rcases hb with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · simp [f1]; exact h1 j
      · simp only [f2]; rw [hφ]; linarith [hi i, e i]
      · simp only [f3, LinearMap.neg_apply]; rw [hφ]; linarith [hi i, e i]
  obtain ⟨B1, h1⟩ := shadow_poly_iter k B0 (fun j => ((0 : Fin d → ℝ), (Pi.single j (1:ℝ) : Fin k → ℝ)))
  obtain ⟨B2, h2⟩ := preimage_poly (LinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ)) B1
  refine ⟨B2, ?_⟩
  rw [h2, h1, hB0]
  ext z
  simp only [mem_preimage, mem_setOf_eq, translatedCone, LinearMap.inl_apply]
  have e : ∀ t : Fin k → ℝ, ((z, (0 : Fin k → ℝ)) : E) +
      ∑ j, t j • ((0 : Fin d → ℝ), (Pi.single j (1:ℝ) : Fin k → ℝ)) = (z, t) := by
    intro t
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  constructor
  · rintro ⟨t, ht⟩
    rw [e] at ht
    exact ⟨t, ht.1, ht.2⟩
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, ?_⟩
    rw [e]
    exact ⟨h1, h2⟩
theorem simplex_poly (d : ℕ) : ∃ S : Bounds (Fin d → ℝ), feasible S = simplex d := by
  classical
  refine ⟨(Finset.univ.image (fun i : Fin d => (-(LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ), (0:ℝ)))) ∪
    {(∑ i : Fin d, (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ), (1:ℝ))}, ?_⟩
  ext x
  simp only [feasible, simplex, mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (-(LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ), (0:ℝ)) (by simp)
      simpa using this
    · have := h (∑ i : Fin d, (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ), (1:ℝ)) (by simp)
      simpa [LinearMap.sum_apply] using this
  · rintro ⟨h1, h2⟩ b hb
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hb
    rcases hb with ⟨i, rfl⟩ | rfl
    · simpa using h1 i
    · simpa [LinearMap.sum_apply] using h2

theorem main_thm {d k : ℕ} (a : Fin k → Fin d → ℝ) (y : Fin d → ℝ) :
    ∃ B T : Bounds (Fin d → ℝ), feasible B = translatedCone a y ∧
    feasible T = simplex d ∩ translatedCone a y ∧
    (∀ x, x ∈ (feasible T).extremePoints ℝ ↔
      x ∈ feasible T ∧ ∃ A ⊆ T, tight A = {x}) ∧
    ((feasible T).extremePoints ℝ).Finite := by
  classical
  obtain ⟨B, hB⟩ := cone_poly a y
  obtain ⟨S, hS⟩ := simplex_poly d
  have hT : feasible (B ∪ S) = simplex d ∩ translatedCone a y := by
    rw [← hB, ← hS]
    ext x
    simp only [feasible, mem_inter_iff, mem_setOf_eq, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun b hb => h b (Or.inr hb), fun b hb => h b (Or.inl hb)⟩
    · rintro ⟨h1, h2⟩ b hb
      rcases hb with hb | hb
      · exact h2 b hb
      · exact h1 b hb
  refine ⟨B, B ∪ S, hB, hT, fun x => ext_char _ x, ?_⟩
  let f : ↥((B ∪ S).powerset) → (Fin d → ℝ) := fun A =>
    if h : ∃ x, tight A.1 = {x} then h.choose else 0
  refine (Set.finite_range f).subset ?_
  intro x hx
  obtain ⟨_, A, hAT, hA⟩ := (ext_char (B ∪ S) x).1 hx
  have h : ∃ x, tight A = {x} := ⟨x, hA⟩
  refine ⟨⟨A, Finset.mem_powerset.2 hAT⟩, ?_⟩
  simp only [f, dif_pos h]
  have h3 : ({x} : Set (Fin d → ℝ)) = {h.choose} := hA.symm.trans h.choose_spec
  exact (Set.singleton_eq_singleton_iff.1 h3).symm

end OMA.S_mo_310648

theorem OMA.solution : type_of% @OMA.S_mo_310648.main := by
  intro d k a y _ _
  exact OMA.S_mo_310648.main_thm a y

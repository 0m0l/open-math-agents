import FormalConjectures.ErdosProblems.«506»

open EuclideanGeometry Finset

def OMA.c : Fin 8 → Fin 2 → ℤ :=
  ![![0, 0], ![5, 0], ![-5, 0], ![0, 5], ![0, -5], ![3, 4], ![-3, 4], ![3, -4]]

def OMA.e : Finset (Fin 8) := univ.erase 0

def OMA.K : Finset (Finset (Fin 8)) :=
  insert e (((e.powersetCard 2).erase {1, 2}).erase {3, 4})

theorem OMA.solution : type_of% @Erdos506.erdos_506.variants.segre_n_eq_eight := by
  let pt (i : Fin 8) : ℝ² := WithLp.toLp 2 fun a => (c i a : ℝ)
  have hpt : Function.Injective pt := fun i j h =>
    (by decide : ∀ i j, (∀ a, c i a = c j a) → i = j) i j fun a => Int.cast_injective (congrArg (· a) h)
  have hp0 : pt 0 = 0 := by ext a; fin_cases a <;> simp [pt, c]
  let P := univ.map ⟨pt, hpt⟩
  have hmem i : pt i ∈ (P : Set ℝ²) := by simp [P]
  let C : Sphere ℝ² := ⟨0, Real.sqrt 25⟩
  have hC {i} (hi : i ≠ 0) : pt i ∈ C := by
    simp [C, mem_sphere, EuclideanSpace.norm_eq, Fin.sum_univ_two, pt]
    congr 1
    exact_mod_cast (by decide : ∀ i, i ≠ 0 → c i 0 ^ 2 + c i 1 ^ 2 = 25) i hi
  have eq3 {s₁ s₂ : Sphere ℝ²} {B : Finset (Fin 8)} (hB : 2 < B.card)
      (h1 : ∀ i ∈ B, pt i ∈ s₁) (h2 : ∀ i ∈ B, pt i ∈ s₂) : s₁ = s₂ := by
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.1 hB
    exact by_contra fun h =>
      (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) h (hpt.ne hij)
        (h1 i hi) (h1 j hj) (h1 k hk) (h2 i hi) (h2 j hj) (h2 k hk)).elim (hpt.ne hik.symm) (hpt.ne hjk.symm)
  have hanti {s : Sphere ℝ²} {i j} (h : i ≠ j ∧ ∀ a, c i a + c j a = 0)
      (h0 : pt 0 ∈ s) (hi : pt i ∈ s) (hj : pt j ∈ s) : False := by
    have hm : pt i + pt j = 0 := by ext a; simp [pt]; exact_mod_cast h.2 a
    have hr := s.dist_center_midpoint_lt_radius hi hj (hpt.ne h.1)
    rw [midpoint_eq_smul_add, hm, smul_zero, ← hp0, mem_sphere'.1 h0] at hr
    exact lt_irrefl _ hr
  refine ⟨P, by simp [P], ?_, ?_, ?_⟩
  · rw [collinear_iff_of_mem (hmem 0)]
    rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv _ (hmem 1)
    obtain ⟨b, hb⟩ := hv _ (hmem 3)
    have h1 := congrArg (· 0) ha
    have h2 := congrArg (· 1) ha.symm
    have h4 := congrArg (· 1) hb
    simp [hp0, pt, c] at h1 h2 h4
    rcases h2 with rfl | h <;> simp_all
  · rw [cospherical_iff_exists_sphere]
    rintro ⟨s, hs⟩
    exact hanti (i := 1) (j := 2) (by decide) (hs (hmem 0)) (hs (hmem 1)) (hs (hmem 2))
  · classical
    let A (s : Sphere ℝ²) := univ.filter (pt · ∈ s)
    let f s := (A s).erase 0
    have mA {s i} (h : i ∈ A s) : pt i ∈ s := (mem_filter.1 h).2
    have hcard s : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = (A s).card := by
      rw [show {p ∈ (P : Set ℝ²) | p ∈ s} = pt '' (A s : Set _) by
        ext p; simp [P, A]; aesop, Set.ncard_image_of_injective _ hpt, Set.ncard_coe_finset]
    have hfC : f C = e := by ext i; simp [f, A, e]; exact hC
    have hle2 {s} (hsc : s ≠ C) : (f s).card ≤ 2 :=
      by_contra fun h => hsc <| eq3 (by omega : 2 < (f s).card)
        (fun _ hi => mA (mem_erase.1 hi).2) fun _ hi => hC (mem_erase.1 hi).1
    have h0 {s} (hs : 3 ≤ (A s).card) (hsc : s ≠ C) : 0 ∈ A s :=
      by_contra fun h => by have := hle2 hsc; simp [f, erase_eq_of_notMem h] at this; omega
    have hCeq {s} (h : f s = f C) : s = C :=
      by_contra fun hsc => by have := hle2 hsc; rw [h, hfC] at this; simp [e] at this
    refine lt_of_le_of_lt ?_ (by decide : K.card < (8 - 1).choose 2)
    rw [Erdos506.numCircles, ← Set.ncard_coe_finset]
    simp_rw [hcard]
    refine Set.ncard_le_ncard_of_injOn f (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · by_cases hsc : s = C
      · simp [K, hsc, hfC]
      · have h0s := h0 hs hsc
        have h2 : (f s).card = 2 := by
          have := hle2 hsc; have := card_erase_of_mem h0s; dsimp [f] at *; omega
        have hne (i j : Fin 8) (hp : i ≠ j ∧ ∀ a, c i a + c j a = 0) : f s ≠ {i, j} := fun h => by
          have hi : i ∈ f s := h ▸ by simp
          have hj : j ∈ f s := h ▸ by simp
          exact hanti hp (mA h0s) (mA (mem_erase.1 hi).2) (mA (mem_erase.1 hj).2)
        simp [K, h2, hne 1 2 (by decide), hne 3 4 (by decide)]
        exact Or.inr (erase_subset_erase 0 (subset_univ _))
    · by_cases h1 : s₁ = C
      · subst h1; exact (hCeq heq.symm).symm
      by_cases h2 : s₂ = C
      · subst h2; exact hCeq heq
      have hA : A s₁ = A s₂ := by
        rw [← insert_erase (h0 hs₁ h1), ← insert_erase (h0 hs₂ h2)]; exact congrArg (insert 0) heq
      exact eq3 (B := A s₁) hs₁ (fun _ => mA) fun _ hi => mA (hA ▸ hi)

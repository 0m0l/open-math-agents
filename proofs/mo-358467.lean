import OMAStatements.S_mo_358467

open OMA.S_mo_358467

namespace OMA.P_mo_358467

def G (K : Type) [Field K] : (Fin 5 → K) →ₗ[K] Matrix (Fin 4) (Fin 4) K where
  toFun v := !![0, v 0, v 1, v 4; 0, 0, 0, v 2; 0, 0, 0, v 3; 0, 0, 0, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp

noncomputable def H : (Fin 3 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun v := G ℂ ![v 0, Complex.I * v 0, v 1, -Complex.I * v 1, v 2]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [G, mul_add]
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp [G, mul_comm, mul_left_comm]

theorem Ginj (K : Type) [Field K] : Function.Injective (G K) := by
  intro x y e
  funext i
  fin_cases i
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 1) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 2) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 1 3) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 2 3) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M 0 3) e

theorem Hinj : Function.Injective H := by
  intro x y e
  funext i
  fin_cases i
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 3) e
  · exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3) e

theorem Gbr (K : Type) [Field K] (v w : Fin 5 → K) :
    G K v * G K w - G K w * G K v =
      G K ![0, 0, 0, 0, v 0 * w 2 + v 1 * w 3 - (w 0 * v 2 + w 1 * v 3)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Hbr (v w : Fin 3 → ℂ) :
    H v * H w - H w * H v = H ![0, 0, 2 * (v 0 * w 1 - w 0 * v 1)] := by
  change G ℂ _ * G ℂ _ - G ℂ _ * G ℂ _ = _
  rw [Gbr]
  apply congrArg (G ℂ)
  funext i
  fin_cases i <;> simp [H]
  ring_nf
  simp [Complex.I_sq]
  ring

def Cspace : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) :=
  Submodule.span ℂ ((fun M : Matrix (Fin 4) (Fin 4) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
    (LinearMap.range (G ℝ) : Set (Matrix (Fin 4) (Fin 4) ℝ)))

theorem castG (v : Fin 5 → ℝ) :
    Matrix.map (G ℝ v) (algebraMap ℝ ℂ) = G ℂ (fun i => (v i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [G, Matrix.map_apply]

theorem Cspace_eq : Cspace = LinearMap.range (G ℂ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change Matrix.map (G ℝ v) (algebraMap ℝ ℂ) ∈ LinearMap.range (G ℂ)
    rw [castG]
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    have hr : G ℂ (fun i => ((v i).re : ℂ)) ∈ Cspace := by
      rw [← castG]
      exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
    have hi : G ℂ (fun i => ((v i).im : ℂ)) ∈ Cspace := by
      rw [← castG]
      exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
    have e : v = (fun i => ((v i).re : ℂ)) + Complex.I • (fun i => ((v i).im : ℂ)) := by
      funext i
      simpa [mul_comm] using (Complex.re_add_im (v i)).symm
    nth_rw 1 [e]
    rw [map_add, map_smul]
    exact Cspace.add_mem hr (Cspace.smul_mem _ hi)

theorem split (v : Fin 5 → ℂ) :
    ∃ a b : Fin 3 → ℂ, G ℂ v = H a + Matrix.map (H b) (starRingEnd ℂ) := by
  refine ⟨![(v 0 - Complex.I * v 1) / 2, (v 2 + Complex.I * v 3) / 2, v 4],
    ![star ((v 0 + Complex.I * v 1) / 2), star ((v 2 - Complex.I * v 3) / 2), 0], ?_⟩
  have htwo : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G, H, Matrix.map_apply, map_mul, map_neg, map_div₀, Complex.conj_I, htwo] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

noncomputable def Z : Matrix (Fin 4) (Fin 4) ℂ := H ![0, 0, 1]

theorem Zne : Z ≠ 0 := by
  intro e
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3) e
  change (1 : ℂ) = 0 at h
  exact one_ne_zero h

theorem Zstar : Matrix.map Z (starRingEnd ℂ) = Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z, H, G, Matrix.map_apply]

def proj (s : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ)) : s →ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.val 0 1, x.val 1 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem central (s : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ))
    (hs : s ≤ LinearMap.range H)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ s)
    (hd : Module.finrank ℂ s = 2) : Z ∈ s := by
  by_contra hn
  have hinj : Function.Injective (proj s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨v, hv⟩ := hs x.property
    change (x.val 0 1, x.val 1 3) = (0, 0) at hx
    rw [← hv] at hx
    have e : (v 0, v 1) = (0, 0) := hx
    have e0 : v 0 = 0 := congrArg Prod.fst e
    have e1 : v 1 = 0 := congrArg Prod.snd e
    have he : x.val = v 2 • Z := by
      rw [← hv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Z, H, G, e0, e1]
    by_cases hzero : v 2 = 0
    · apply Subtype.ext
      simpa [he, hzero]
    · exfalso
      apply hn
      have hm := s.smul_mem (v 2)⁻¹ x.property
      rwa [he, smul_smul, inv_mul_cancel₀ hzero, one_smul] at hm
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := proj s) (by rw [hd, Module.finrank_prod]; simp)).mp hinj
  obtain ⟨x, hx⟩ := hsur (1, 0)
  obtain ⟨y, hy⟩ := hsur (0, 1)
  obtain ⟨v, hv⟩ := hs x.property
  obtain ⟨w, hw⟩ := hs y.property
  change (x.val 0 1, x.val 1 3) = (1, 0) at hx
  change (y.val 0 1, y.val 1 3) = (0, 1) at hy
  rw [← hv] at hx
  rw [← hw] at hy
  have ev : (v 0, v 1) = (1, 0) := hx
  have ew : (w 0, w 1) = (0, 1) := hy
  have hmem := hc x.val x.property y.val y.property
  rw [← hv, ← hw, Hbr] at hmem
  have eq : H ![0, 0, 2 * (v 0 * w 1 - w 0 * v 1)] = (2 : ℂ) • Z := by
    have a : v 0 = 1 := congrArg Prod.fst ev
    have b : v 1 = 0 := congrArg Prod.snd ev
    have c : w 0 = 0 := congrArg Prod.fst ew
    have d : w 1 = 1 := congrArg Prod.snd ew
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, H, G, a, b, c, d]
  rw [eq] at hmem
  apply hn
  have := s.smul_mem (2 : ℂ)⁻¹ hmem
  simpa [smul_smul] using this

end OMA.P_mo_358467

open OMA.P_mo_358467

theorem OMA.solution : type_of% @OMA.S_mo_358467.main := by
  refine ⟨4, 2, LinearMap.range (G ℝ), LinearMap.range H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [Gbr]
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [Hbr]
    exact ⟨_, rfl⟩
  · rw [LinearMap.finrank_range_of_inj (Ginj ℝ), Module.finrank_fin_fun]
  · rw [LinearMap.finrank_range_of_inj Hinj, Module.finrank_fin_fun]
  · rintro _ ⟨v, rfl⟩
    change H v ∈ Cspace
    rw [Cspace_eq]
    exact ⟨_, rfl⟩
  · intro y hy
    change y ∈ Cspace at hy
    rw [Cspace_eq] at hy
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨a, b, hab⟩ := split v
    exact ⟨H a, ⟨a, rfl⟩, H b, ⟨b, rfl⟩, hab⟩
  · intro s hs hc hd
    have hz := central s hs hc hd
    exact ⟨Z, hz, Zne, by rw [Zstar]; exact hz⟩

import OMAStatements.S_mo_189050
namespace OMA.P_mo_189050
open OMA.S_mo_189050 Filter Topology

lemma dir (f : Plane → Plane) (L : Plane →L[ℂ] Plane) (h0 : f 0 = 0) (hf : HasFDerivAt f L 0)
    (hev : ∀ᶠ p in 𝓝 (0 : Plane), boundary p → (f p).1 * (f p).2 = 0) (d : Plane)
    (hd : ∀ t : ℂ, boundary (t • d)) : (L d).1 * (L d).2 = 0 := by
  have hf' : HasFDerivAt f L ((0 : ℂ) • d) := by rwa [zero_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • d) d 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const d
  have hg : HasDerivAt (fun t : ℂ => f (t • d)) (L d) 0 := hf'.comp_hasDerivAt (0 : ℂ) h1
  rw [hasDerivAt_iff_tendsto_slope] at hg
  have hc : Continuous (fun v : Plane => v.1 * v.2) := by fun_prop
  have hlim := (hc.tendsto (L d)).comp hg
  have hcont : Tendsto (fun t : ℂ => t • d) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℂ => t • d) := continuous_id.smul continuous_const
    simpa using this.tendsto 0
  have e : ∀ t : ℂ, ((fun v : Plane => v.1 * v.2) ∘ slope (fun t : ℂ => f (t • d)) 0) t =
      t⁻¹ * t⁻¹ * ((f (t • d)).1 * (f (t • d)).2) := by
    intro t
    simp [slope, h0]; ring
  have hev2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ((fun v : Plane => v.1 * v.2) ∘ slope (fun t : ℂ => f (t • d)) 0) t = 0 := by
    have := (hcont.eventually hev).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    filter_upwards [this] with t ht
    rw [e, ht (hd t), mul_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev2.mono fun t ht => ht.symm))

end OMA.P_mo_189050

open OMA.S_mo_189050 OMA.P_mo_189050 in
/-- The derivative maps each of the three boundary directions into an axis (limit of slopes);
three pairwise independent images on two axes contradict invertibility. -/
theorem OMA.solution : type_of% @OMA.S_mo_189050.main := by
  rintro ⟨f, L, h0, hf, hL, hev⟩
  have hu := dir f L h0 hf hev (1, 0) (fun t => by simp [boundary])
  have hv := dir f L h0 hf hev (0, 1) (fun t => by simp [boundary])
  have hw := dir f L h0 hf hev (1, 1) (fun t => by simp [boundary])
  have hLx : ∀ a b : ℂ, L (a, b) = a • L (1, 0) + b • L (0, 1) := by
    intro a b
    rw [show ((a, b) : Plane) = a • ((1, 0) : Plane) + b • ((0, 1) : Plane) by ext <;> simp,
      map_add, map_smul, map_smul]
  have hLw : L (1, 1) = L (1, 0) + L (0, 1) := by
    simpa using hLx 1 1
  rw [hLw] at hw
  simp only [Prod.fst_add, Prod.snd_add] at hw
  obtain ⟨x, hx⟩ := hL (1, 0)
  obtain ⟨y, hy⟩ := hL (0, 1)
  rw [← Prod.mk.eta (p := x), hLx] at hx
  rw [← Prod.mk.eta (p := y), hLx] at hy
  have ex1 := congrArg Prod.fst hx
  have ex2 := congrArg Prod.snd hx
  have ey1 := congrArg Prod.fst hy
  have ey2 := congrArg Prod.snd hy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ex1 ex2 ey1 ey2
  set u := L (1, 0)
  set v := L (0, 1)
  have hdet : (u.1 * v.2 - v.1 * u.2) * (x.1 * y.2 - x.2 * y.1) = 1 := by
    linear_combination (y.1 * u.2 + y.2 * v.2) * ex1 + ey2 - (y.1 * u.1 + y.2 * v.1) * ex2
  have hsq : (u.1 * v.2 - v.1 * u.2) * (u.1 * v.2 - v.1 * u.2) = 0 := by
    linear_combination (u.1 * v.2 + v.1 * u.2) * hw - (u.1 * v.2 + v.1 * u.2) * hu
      - (u.1 * v.2 + v.1 * u.2) * hv - 4 * (v.1 * v.2) * hu
  rw [mul_self_eq_zero.1 hsq, zero_mul] at hdet
  exact zero_ne_one hdet

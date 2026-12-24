import OMAStatements.S_mo_500513

open OMA.S_mo_500513
open Filter Topology

namespace OMA.P_mo_500513

theorem orbit_iff (t : Y) (p : Ambient) :
    (∃ a, shift a (graph t) = p) ↔ nu t = p.1 := by
  constructor
  · rintro ⟨a, ha⟩
    exact congrArg Prod.fst ha
  · intro h
    exact ⟨p.2 - t, Prod.ext h (by change (t : ℂ) + (p.2 - t) = p.2; abel)⟩

theorem nu_inj : Function.Injective (fun t : Y => nu t) := by
  intro s t h
  apply Subtype.ext
  have h₁ : (s : ℂ) * (s - 1) = (t : ℂ) * (t - 1) := congrArg Prod.fst h
  have h₂ : (s : ℂ) * (s * (s - 1)) = (t : ℂ) * (t * (t - 1)) := congrArg Prod.snd h
  by_cases hs : (s : ℂ) = 0
  · have ht : (t : ℂ) * (t - 1) = 0 := by simpa [hs] using h₁.symm
    exact hs.trans ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr t.property)).symm
  · rw [← h₁] at h₂
    exact mul_right_cancel₀ (mul_ne_zero hs (sub_ne_zero.mpr s.property)) h₂

theorem range_nu : Set.range (fun t : Y => nu t) = Set.range nu := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨z, rfl⟩
    by_cases hz : z = 1
    · subst z
      exact ⟨⟨0, zero_ne_one⟩, by norm_num [nu]⟩
    · exact ⟨⟨z, hz⟩, rfl⟩

theorem sat_image (Z : Set Y) :
    saturation Z = {p | p.1 ∈ (fun t : Y => nu t) '' Z} := by
  ext p
  change (∃ t ∈ Z, ∃ a, shift a (graph t) = p) ↔
    ∃ t ∈ Z, nu t = p.1
  simp only [orbit_iff]

theorem along_iff (ε : ℂ) (W : Set Y) (f : Y → ℂ) :
    along ε W f ↔ ∀ t ∈ W, ∀ᶠ s in 𝓝 t, f s = f t := by
  classical
  constructor
  · intro h t ht
    obtain ⟨U, hU, hpair, htU, g, hg, he⟩ := h t ht
    have hc : ∀ᶠ s : Y in 𝓝 t, g s = g t :=
      (continuous_subtype_val.continuousAt : ContinuousAt (Subtype.val : Y → ℂ) t).eventually
        (hg.1 t htU)
    filter_upwards [he, hc] with s hs hs'
    exact hs.trans (hs'.trans he.self_of_nhds.symm)
  · intro h t ht
    by_cases hz : (t : ℂ) = 0
    · let L : Set ℂ := {z | z.re < 1 / 2}
      let R : Set ℂ := {z | 1 / 2 < z.re}
      have hL : IsOpen L := isOpen_lt Complex.continuous_re continuous_const
      have hR : IsOpen R := isOpen_lt continuous_const Complex.continuous_re
      have htL : (t : ℂ) ∈ L := by norm_num [L, hz]
      have h0 : (0 : ℂ) ∈ L := by norm_num [L]
      have h1 : (1 : ℂ) ∈ R := by norm_num [R]
      have h1L : (1 : ℂ) ∉ L := by norm_num [L]
      let g (z : ℂ) := if z ∈ L then f t else ε * f t
      refine ⟨L ∪ R, hL.union hR, iff_of_true (Or.inl h0) (Or.inr h1),
        Or.inl htL, g, ⟨?_, ?_⟩, ?_⟩
      · intro z hz'
        rcases hz' with hzL | hzR
        · filter_upwards [hL.mem_nhds hzL] with s hs
          simp [g, hs, hzL]
        · have hzL : z ∉ L := by
            change ¬ z.re < (1 / 2 : ℝ)
            exact not_lt_of_gt (show (1 / 2 : ℝ) < z.re from hzR)
          filter_upwards [hR.mem_nhds hzR] with s hs
          have hsL : s ∉ L := by
            change ¬ s.re < (1 / 2 : ℝ)
            exact not_lt_of_gt (show (1 / 2 : ℝ) < s.re from hs)
          simp [g, hsL, hzL]
      · intro _
        simp [g, h1L, h0]
      · have he : ∀ᶠ s : Y in 𝓝 t, (s : ℂ) ∈ L :=
          (hL.preimage continuous_subtype_val).mem_nhds htL
        filter_upwards [h t ht, he] with s hs hsL
        simpa [g, hsL] using hs
    · let U : Set ℂ := {0}ᶜ ∩ {1}ᶜ
      refine ⟨U, isOpen_compl_singleton.inter isOpen_compl_singleton, by simp [U],
        by simpa [U] using And.intro hz t.property, fun _ => f t, ⟨?_, ?_⟩, h t ht⟩
      · exact fun _ _ => Eventually.of_forall fun _ => rfl
      · simp [U]

end OMA.P_mo_500513

open OMA.P_mo_500513

theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a h
    have ha : p.2 + a = p.2 := congrArg Prod.snd h
    exact add_left_cancel (ha.trans (add_zero p.2).symm)
  · intro p hp
    rw [← range_nu] at hp
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, (orbit_iff t p).2 ht,
      fun s hs => nu_inj (((orbit_iff s p).1 hs).trans ht.symm)⟩
  · intro Z hZ
    rw [sat_image]
    rcases hZ with hZ | rfl
    · exact Or.inl ⟨_, hZ.image _, rfl⟩
    · exact Or.inr (by rw [Set.image_univ, range_nu])
  · refine ⟨fun _ => 1, ⟨fun _ _ => Eventually.of_forall fun _ => rfl, by simp⟩, ?_⟩
    intro h
    have h' : (1 : ℂ) = 0 := congrFun h 0
    exact one_ne_zero h'
  · intro g hg
    have hc := (IsLocallyConstant.iff_eventually_eq g).2
      (fun t => hg.1 t (Set.mem_univ t))
    have h := hg.2 (Set.mem_univ 0)
    rw [hc.apply_eq_of_preconnectedSpace 1 0, neg_one_mul] at h
    have h0 : g 0 = 0 := by linear_combination h / 2
    exact funext fun t => (hc.apply_eq_of_preconnectedSpace t 0).trans h0
  · intro W _ f
    rw [along_iff, along_iff]

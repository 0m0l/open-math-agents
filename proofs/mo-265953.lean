import OMAStatements.S_mo_265953
import Mathlib

namespace OMA.P_mo_265953
open OMA.S_mo_265953 Filter
open scoped Topology

theorem part1 {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
    [TopologicalSpace Q] [IsTopologicalAddGroup H] [IsTopologicalAddGroup Q]
    [ConnectedSpace H] (p : H →+ Q)
    (hsurj : Function.Surjective p) (hloc : IsLocalHomeomorph p)
    (hχ : ∃ χ : p.ker →+ Coeff, ∃ k, χ k ≠ 0) : HasVanishingInflation p := by
  classical
  obtain ⟨χ, k, hk⟩ := hχ
  obtain ⟨e, he0, hpe⟩ := hloc 0
  have hp0 : e 0 = 0 := by rw [← hpe]; exact map_zero p
  have h0t : (0 : Q) ∈ e.target := hp0 ▸ e.map_source he0
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Q → H, (∀ q, p (s q) = q) ∧ (∀ q ∈ e.target, s q = e.symm q) := by
    refine ⟨fun q => if q ∈ e.target then e.symm q else (hsurj q).choose, fun q => ?_,
      fun q hq => if_pos hq⟩
    by_cases hq : q ∈ e.target
    · simp only [hq, if_true]; rw [hpe]; exact e.right_inv hq
    · simp only [hq, if_false]; exact (hsurj q).choose_spec
  have hs0 : s 0 = 0 := by rw [hs2 0 h0t, ← hp0, e.left_inv he0]
  -- s ∘ p = id near 0
  have hW : ∀ᶠ h in 𝓝 (0 : H), s (p h) = h := by
    filter_upwards [e.open_source.mem_nhds he0] with h hh
    rw [hpe, hs2 _ (e.map_source hh), e.left_inv hh]
  have hst : Tendsto s (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto e.symm (𝓝 0) (𝓝 0) := by
      have := (e.continuousAt_symm h0t).tendsto
      rwa [← hp0, e.left_inv he0, hp0] at this
    refine h1.congr' ?_
    filter_upwards [e.open_target.mem_nhds h0t] with q hq
    exact (hs2 q hq).symm
  have hadd : ∀ᶠ xy : Q × Q in 𝓝 (0, 0), s xy.1 + s xy.2 = s (xy.1 + xy.2) := by
    have ht : Tendsto (fun xy : Q × Q => s xy.1 + s xy.2) (𝓝 (0, 0)) (𝓝 0) := by
      have := (hst.comp (continuous_fst.tendsto ((0 : Q), (0 : Q)))).add
        (hst.comp (continuous_snd.tendsto ((0 : Q), (0 : Q))))
      simpa using this
    filter_upwards [ht hW] with xy hxy
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hxy
    rw [show p (s xy.1 + s xy.2) = xy.1 + xy.2 by rw [map_add, hs1, hs1]] at hxy
    exact hxy.symm
  let f : Q → Q → p.ker := fun x y => ⟨s x + s y - s (x + y), by simp [hs1]⟩
  let d : H → p.ker := fun h => ⟨h - s (p h), by simp [hs1]⟩
  have hfd : ∀ x y : H, f (p x) (p y) = d (x + y) - d x - d y := by
    intro x y; apply Subtype.ext; simp only [f, d, map_add, AddSubgroup.coe_sub]; abel
  refine ⟨fun x y => χ (f x y), ⟨fun x => ⟨?_, ?_⟩, ?_, fun x y z => ?_⟩, ?_, ?_⟩
  · show χ (f 0 x) = 0
    have : f 0 x = 0 := Subtype.ext (by simp [f, hs0])
    rw [this, map_zero]
  · show χ (f x 0) = 0
    have : f x 0 = 0 := Subtype.ext (by simp [f, hs0])
    rw [this, map_zero]
  · filter_upwards [hadd] with xy hxy
    show χ (f xy.1 xy.2) = 0
    have : f xy.1 xy.2 = 0 := Subtype.ext (by simp [f, hxy])
    rw [this, map_zero]
  · show χ (f y z) - χ (f (x + y) z) + χ (f x (y + z)) - χ (f x y) = 0
    rw [← map_sub, ← map_add, ← map_sub]
    have : f y z - f (x + y) z + f x (y + z) - f x y = 0 := by
      apply Subtype.ext
      simp only [f, AddSubgroup.coe_sub, AddSubgroup.coe_add, ZeroMemClass.coe_zero, add_assoc]
      abel
    rw [this, map_zero]
  · rintro ⟨b, hb0, hb⟩
    let ψ : H →+ Coeff := AddMonoidHom.mk' (fun h => χ (d h) + b (p h)) (by
      intro x y
      have h1 := hb (p x) (p y)
      simp only [coboundary] at h1
      have h2 : χ (d (x + y)) = χ (f (p x) (p y)) + χ (d x) + χ (d y) := by
        rw [hfd, map_sub, map_sub]; abel
      rw [h2, ← h1, map_add]; abel)
    have hψ : ∀ᶠ h in 𝓝 (0 : H), ψ h = 0 := by
      have hbp : ∀ᶠ h in 𝓝 (0 : H), b (p h) = 0 := by
        have : Tendsto p (𝓝 0) (𝓝 0) := by
          have := (hloc.continuous.tendsto (0 : H)); rwa [map_zero] at this
        exact this hb0
      filter_upwards [hW, hbp] with h h1 h2
      have : d h = 0 := Subtype.ext (by simp [d, h1])
      simp [ψ, this, h2]
    have hopen : IsOpen (ψ.ker : Set H) :=
      AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (by
        filter_upwards [hψ] with h hh; exact hh)
    have huniv : (ψ.ker : Set H) = Set.univ :=
      IsClopen.eq_univ ⟨AddSubgroup.isClosed_of_isOpen _ hopen, hopen⟩ ⟨0, ψ.ker.zero_mem⟩
    have hkmem : (k : H) ∈ (ψ.ker : Set H) := huniv ▸ Set.mem_univ _
    have hb00 : b 0 = 0 := hb0.self_of_nhds
    have hpk : p k = 0 := AddMonoidHom.mem_ker.mp k.2
    have hdk : d k = k := Subtype.ext (by simp [d, hpk, hs0])
    apply hk
    have : ψ k = 0 := hkmem
    simpa [ψ, hdk, hpk, hb00] using this
  · refine ⟨fun h => -χ (d h), ?_, fun x y => ?_⟩
    · filter_upwards [hW] with h hh
      have : d h = 0 := Subtype.ext (by simp [d, hh])
      rw [this, map_zero, neg_zero]
    · simp only [coboundary]
      rw [hfd, map_sub, map_sub]; abel

end OMA.P_mo_265953

/-- Extension-cocycle construction: with a section s locally inverse to p, c = χ(s x + s y − s(x+y)) inflates to the coboundary of −χ(h − s(p h)); if c were a coboundary of b, h ↦ χ(h − s(p h)) + b(p h) would be a locally trivial character of connected H restricting to χ on the kernel. The circle case applies this with χ the inclusion of the n-torsion. -/
theorem OMA.solution : type_of% @OMA.S_mo_265953.main := by
  refine ⟨fun p _ hsurj hloc hχ => OMA.P_mo_265953.part1 p hsurj hloc hχ, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hunit : IsUnit ((n : ℝ)) := (Nat.cast_ne_zero.mpr hn0.ne').isUnit
  have hcov : IsCoveringMap (nsmulAddMonoidHom (α := UnitAddCircle) n) :=
    (AddCircle.isAddQuotientCoveringMap_nsmul (1 : ℝ) hunit).isCoveringMap
  have hsurj : Function.Surjective (nsmulAddMonoidHom (α := UnitAddCircle) n) := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨((x / n : ℝ) : UnitAddCircle), ?_⟩
      simp only [nsmulAddMonoidHom_apply]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn0.ne')]
  have hfin : Finite (nsmulAddMonoidHom (α := UnitAddCircle) n).ker := by
    have := (AddCircle.finite_torsion (p := (1 : ℝ)) hn0).to_subtype
    exact this
  refine ⟨hsurj, hcov, hfin, OMA.P_mo_265953.part1 _ hsurj hcov.isLocalHomeomorph ?_⟩
  have hord := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hn0
  refine ⟨(nsmulAddMonoidHom (α := UnitAddCircle) n).ker.subtype,
    ⟨((1 / n : ℝ) : UnitAddCircle), by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
      have h0 := addOrderOf_nsmul_eq_zero (((1 / n : ℝ)) : UnitAddCircle)
      rwa [hord] at h0⟩, ?_⟩
  intro h
  simp only [AddSubgroup.coe_subtype] at h
  rw [h, addOrderOf_zero] at hord
  omega

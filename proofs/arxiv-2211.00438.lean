import OMAStatements.S_arxiv_2211_00438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hφG hφ hT huniq
  rcases hT with ⟨r₀⟩
  classical
  choose c hc hc_uniq using huniq r₀
  let ψfun : D → D := fun x => c x 1
  have hψ_add : ∀ x y : D, ψfun (x + y) = ψfun x + ψfun y := by
    intro x y
    have hsum : (∑ q : Q, r₀.val q • φ (c x q + c y q)) = x + y := by
      simp only [map_add, smul_add, Finset.sum_add_distrib, hc x, hc y]
    have hceq : (fun q => c x q + c y q) = c (x + y) :=
      hc_uniq (x + y) (fun q => c x q + c y q) hsum
    exact congrFun hceq.symm 1
  let ψ : D →+ D := AddMonoidHom.mk' ψfun hψ_add
  have hψ_left : Function.LeftInverse ψ φ := by
    intro x
    let f : Q → D := fun q => if q = 1 then x else 0
    have hsum : (∑ q : Q, r₀.val q • φ (f q)) = φ x := by
      have : ∀ q : Q, r₀.val q • φ (f q) = if q = 1 then φ x else 0 := by
        intro q
        by_cases hq : q = 1
        · subst hq; simp [f, r₀.2.2]
        · simp [f, hq]
      simp [this]
    have hceq : f = c (φ x) := hc_uniq (φ x) f hsum
    have h1 := congrFun hceq.symm 1
    simpa [ψ, ψfun, f] using h1
  have hψ_vanish : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    set q₀ := π g
    have hker : π ((r₀.val q₀)⁻¹ * g) = 1 := by
      simp [map_mul, map_inv, r₀.2.1, q₀]
    obtain ⟨h, hh⟩ := hφG _ hker
    have hg_eq : g = r₀.val q₀ * φG h := by
      rw [hh, mul_inv_cancel_left]
    let f : Q → D := fun q => if q = q₀ then h • x else 0
    have hsum : (∑ q : Q, r₀.val q • φ (f q)) = g • φ x := by
      have : ∀ q : Q, r₀.val q • φ (f q) = if q = q₀ then g • φ x else 0 := by
        intro q
        by_cases hq : q = q₀
        · subst hq
          simp only [f, ↓reduceIte, hφ]
          rw [← mul_smul, ← hg_eq]
        · simp [f, hq]
      simp [this]
    have hceq : f = c (g • φ x) := hc_uniq (g • φ x) f hsum
    have h1 := congrFun hceq.symm 1
    have hq₀_ne : (1 : Q) ≠ q₀ := Ne.symm hg
    simpa [ψ, ψfun, f, hq₀_ne] using h1
  have huniq_ψ : ∀ ψ' : D →+ D, Function.LeftInverse ψ' φ →
      (∀ g x, π g ≠ 1 → ψ' (g • φ x) = 0) → ψ' = ψ := by
    intro ψ' hψ'_left hψ'_vanish
    ext x
    have hx := hc x
    calc ψ' x = ψ' (∑ q : Q, r₀.val q • φ (c x q)) := by rw [hx]
      _ = ∑ q : Q, ψ' (r₀.val q • φ (c x q)) := map_sum ψ' _ _
      _ = ∑ q : Q, (if q = 1 then c x 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro q _
          by_cases hq : q = 1
          · subst hq; simp [r₀.2.2, hψ'_left _]
          · have hπq : π (r₀.val q) ≠ 1 := by rw [r₀.2.1]; exact hq
            simp [hq, hψ'_vanish _ _ hπq]
      _ = c x 1 := by simp
      _ = ψ x := rfl
  refine ⟨ψ, ⟨hψ_left, hψ_vanish, ?_, ?_⟩, ?_⟩
  · intro r x
    obtain ⟨cr, hcr, _⟩ := huniq r x
    have hψ_cr : ∀ q : Q, ψ ((r.val q)⁻¹ • x) = cr q := by
      intro q
      calc ψ ((r.val q)⁻¹ • x)
          = ψ ((r.val q)⁻¹ • ∑ q' : Q, r.val q' • φ (cr q')) := by rw [hcr]
        _ = ψ (∑ q' : Q, ((r.val q)⁻¹ * r.val q') • φ (cr q')) := by
            simp [Finset.smul_sum, mul_smul]
        _ = ∑ q' : Q, ψ (((r.val q)⁻¹ * r.val q') • φ (cr q')) := map_sum ψ _ _
        _ = ∑ q' : Q, (if q' = q then cr q else 0) := by
            refine Finset.sum_congr rfl ?_
            intro q' _
            by_cases hqq' : q' = q
            · subst hqq'; simp [hψ_left _]
            · have hπne : π ((r.val q)⁻¹ * r.val q') ≠ 1 := by
                simp only [map_mul, map_inv, r.2.1, ne_eq, inv_mul_eq_one]
                exact Ne.symm hqq'
              simp [hqq', hψ_vanish _ _ hπne]
        _ = cr q := by simp
    simp_rw [hψ_cr]
    exact hcr
  · intro aG a haπ hasmul haφ x
    let ψ' : D →+ D := (a.symm.toAddMonoidHom.comp ψ).comp a.toAddMonoidHom
    have hψ'_left : Function.LeftInverse ψ' φ := by
      intro y
      simp [ψ', haφ, hψ_left _]
    have hψ'_vanish : ∀ g y, π g ≠ 1 → ψ' (g • φ y) = 0 := by
      intro g y hg
      have hπa : π (aG g) ≠ 1 := fun h => hg ((haπ g).mp h)
      simp only [ψ', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hasmul, haφ]
      rw [hψ_vanish _ _ hπa, map_zero]
    have h_eq := huniq_ψ ψ' hψ'_left hψ'_vanish
    have hx := DFunLike.congr_fun h_eq x
    simp only [ψ', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hx
    exact a.symm_apply_eq.mp hx
  · intro ψ' ⟨h1, h2, _, _⟩
    exact huniq_ψ ψ' h1 h2

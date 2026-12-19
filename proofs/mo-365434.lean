import OMAStatements.S_mo_365434
import Mathlib

namespace P365434
open OMA.S_mo_365434

open Classical in
/-- A lattice hom into `Bool` defined by a prime ideal. -/
noncomputable def ofPrime {L : Type} [DistribLattice L] (J : Order.Ideal L) (hJ : J.IsPrime) :
    LatticeHom L Bool where
  toFun x := if x ∈ J then false else true
  map_sup' x y := by
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [hx, hy, Order.Ideal.sup_mem_iff]
  map_inf' x y := by
    have h : x ⊓ y ∈ J ↔ x ∈ J ∨ y ∈ J :=
      ⟨hJ.mem_or_mem, fun h => h.elim (fun hx => J.lower inf_le_left hx)
        (fun hy => J.lower inf_le_right hy)⟩
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J <;> simp [hx, hy, h]

def constHom (L : Type) [DistribLattice L] (b : Bool) : LatticeHom L Bool where
  toFun _ := b
  map_sup' _ _ := by simp
  map_inf' _ _ := by simp

theorem extend {L : Type} [DistribLattice L] (S : Sublattice L) (ψ : LatticeHom S Bool)
    (h1 : ∃ f, ψ f = true) (h0 : ∃ f, ψ f = false) :
    ∃ χ : LatticeHom L Bool, ∀ f : S, χ f = ψ f := by
  classical
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f0, hf0⟩ := h0
  let U : Set L := {x | ∃ f : S, ψ f = true ∧ (f : L) ≤ x}
  let D : Set L := {x | ∃ f : S, ψ f = false ∧ x ≤ (f : L)}
  have hU : Order.IsPFilter U := by
    refine Order.IsPFilter.of_def ⟨f1, f1, hf1, le_rfl⟩ ?_ ?_
    · rintro x ⟨f, hf, hfx⟩ y ⟨f', hf', hfy⟩
      refine ⟨((f ⊓ f' : S) : L), ⟨f ⊓ f', by simp [map_inf, hf, hf'], le_rfl⟩, ?_, ?_⟩
      · exact (Sublattice.coe_inf f f').symm ▸ (inf_le_left.trans hfx)
      · exact (Sublattice.coe_inf f f').symm ▸ (inf_le_right.trans hfy)
    · rintro x y hxy ⟨f, hf, hfx⟩
      exact ⟨f, hf, hfx.trans hxy⟩
  have hD : Order.IsIdeal D := by
    refine ⟨?_, ⟨f0, f0, hf0, le_rfl⟩, ?_⟩
    · rintro a b hba ⟨f, hf, haf⟩
      exact ⟨f, hf, hba.trans haf⟩
    · rintro x ⟨f, hf, hxf⟩ y ⟨f', hf', hyf⟩
      refine ⟨((f ⊔ f' : S) : L), ⟨f ⊔ f', by simp [map_sup, hf, hf'], le_rfl⟩, ?_, ?_⟩
      · exact (Sublattice.coe_sup f f').symm ▸ (hxf.trans le_sup_left)
      · exact (Sublattice.coe_sup f f').symm ▸ (hyf.trans le_sup_right)
  have hdisj : Disjoint ((hU.toPFilter : Order.PFilter L) : Set L) (hD.toIdeal : Set L) := by
    rw [Set.disjoint_left]
    intro x hxU hxD
    obtain ⟨f, hf, hfx⟩ : x ∈ U := hxU
    obtain ⟨f', hf', hxf'⟩ : x ∈ D := hxD
    have hle : f ≤ f' := by
      show (f : L) ≤ (f' : L)
      exact hfx.trans hxf'
    have := OrderHomClass.mono ψ hle
    rw [hf, hf'] at this
    exact absurd this (by decide)
  obtain ⟨J, hJ, hDJ, hJdisj⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  refine ⟨ofPrime J hJ, fun f => ?_⟩
  cases hψ : ψ f
  · have hmem : (f : L) ∈ J := hDJ (show (f : L) ∈ D from ⟨f, hψ, le_rfl⟩)
    simp [ofPrime, hmem]
  · have hnot : (f : L) ∉ J := by
      intro hmem
      exact Set.disjoint_left.mp hJdisj (show (f : L) ∈ U from ⟨f, hψ, le_rfl⟩) hmem
    simp [ofPrime, hnot]

end P365434

open P365434 in
theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by
  classical
  intro L _ g hfree α hα hex
  set Fs := OMA.S_mo_365434.fixedSublattice α with hFs
  obtain ⟨X, h, hF⟩ := hex
  let φ : (Fin 3 → Bool) → LatticeHom L Bool := fun v => Classical.choose (hfree Bool v)
  have hφ : ∀ v x, φ v (g x) = v x := fun v => (Classical.choose_spec (hfree Bool v)).1
  have huniq : ∀ v (ψ : LatticeHom L Bool), (∀ x, ψ (g x) = v x) → ψ = φ v :=
    fun v ψ hψ => (Classical.choose_spec (hfree Bool v)).2 ψ hψ
  let αh : LatticeHom L L :=
    { toFun := α, map_sup' := fun a b => α.map_sup a b, map_inf' := fun a b => α.map_inf a b }
  have hswap : ∀ v (f : L), α f = f → φ v f = φ (v ∘ Equiv.swap (1 : Fin 3) 2) f := by
    intro v f hf
    have e : (φ v).comp αh = φ (v ∘ Equiv.swap (1 : Fin 3) 2) := by
      apply huniq
      intro x
      show φ v (α (g x)) = _
      rw [hα x, hφ]
      rfl
    rw [← e]
    show φ v f = φ v (α f)
    rw [hf]
  let res : (Fin 3 → Bool) → LatticeHom Fs Bool := fun v => (φ v).comp Fs.subtype
  have hres : ∀ v (f : Fs), res v f = φ v f := fun v f => rfl
  -- fixed elements
  have hg0 : g 0 ∈ Fs := by
    show α (g 0) = g 0
    rw [hα]; rfl
  have hj : g 1 ⊔ g 2 ∈ Fs := by
    show α (g 1 ⊔ g 2) = g 1 ⊔ g 2
    rw [OrderIso.map_sup, hα, hα]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact sup_comm _ _
  have hm : g 1 ⊓ g 2 ∈ Fs := by
    show α (g 1 ⊓ g 2) = g 1 ⊓ g 2
    rw [OrderIso.map_inf, hα, hα]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact inf_comm _ _
  -- every hom from Fs is a restriction
  have hcover : ∀ ψ : LatticeHom Fs Bool, ∃ v, ψ = res v := by
    intro ψ
    by_cases h1 : ∃ f, ψ f = true
    · by_cases h0 : ∃ f, ψ f = false
      · obtain ⟨χ, hχ⟩ := extend Fs ψ h1 h0
        refine ⟨fun x => χ (g x), ?_⟩
        have e := huniq (fun x => χ (g x)) χ (fun x => rfl)
        apply DFunLike.ext
        intro f
        rw [hres, ← e, hχ]
      · push Not at h0
        refine ⟨fun _ => true, ?_⟩
        have e := huniq (fun _ => true) (constHom L true) (fun x => rfl)
        apply DFunLike.ext
        intro f
        rw [hres, ← e]
        have := h0 f
        cases hψ : ψ f
        · exact absurd hψ this
        · rfl
    · push Not at h1
      refine ⟨fun _ => false, ?_⟩
      have e := huniq (fun _ => false) (constHom L false) (fun x => rfl)
      apply DFunLike.ext
      intro f
      rw [hres, ← e]
      have := h1 f
      cases hψ : ψ f
      · rfl
      · exact absurd hψ this
  -- the six representatives
  let S6 := {v : Fin 3 → Bool // v 1 ≤ v 2}
  let r6 : S6 → LatticeHom Fs Bool := fun v => res v.1
  have hval0 : ∀ v, res v ⟨g 0, hg0⟩ = v 0 := fun v => hφ v 0
  have hvalj : ∀ v, res v ⟨g 1 ⊔ g 2, hj⟩ = (v 1 || v 2) := by
    intro v
    show φ v (g 1 ⊔ g 2) = _
    rw [map_sup, hφ, hφ]
    rfl
  have hvalm : ∀ v, res v ⟨g 1 ⊓ g 2, hm⟩ = (v 1 && v 2) := by
    intro v
    show φ v (g 1 ⊓ g 2) = _
    rw [map_inf, hφ, hφ]
    rfl
  have hinj : Function.Injective r6 := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ e
    have e0 := congrArg (fun ψ : LatticeHom Fs Bool => ψ ⟨g 0, hg0⟩) e
    have ej := congrArg (fun ψ : LatticeHom Fs Bool => ψ ⟨g 1 ⊔ g 2, hj⟩) e
    have em := congrArg (fun ψ : LatticeHom Fs Bool => ψ ⟨g 1 ⊓ g 2, hm⟩) e
    simp only [r6, hval0, hvalj, hvalm] at e0 ej em
    have key : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || b) = (c || d) →
        (a && b) = (c && d) → a = c ∧ b = d := by decide
    obtain ⟨k1, k2⟩ := key _ _ _ _ hv hw ej em
    apply Subtype.ext
    funext i
    fin_cases i
    · exact e0
    · exact k1
    · exact k2
  have hsurj : Function.Surjective r6 := by
    intro ψ
    obtain ⟨v, rfl⟩ := hcover ψ
    by_cases hv : v 1 ≤ v 2
    · exact ⟨⟨v, hv⟩, rfl⟩
    · refine ⟨⟨v ∘ Equiv.swap (1 : Fin 3) 2, ?_⟩, ?_⟩
      · simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
        revert hv
        cases v 1 <;> cases v 2 <;> simp
      · apply DFunLike.ext
        intro f
        show φ (v ∘ Equiv.swap (1 : Fin 3) 2) f = φ v f
        exact (hswap v f f.2).symm
  -- the free side
  let E : LatticeHom Fs Bool → (X → Bool) := fun ψ => ψ ∘ h
  have hEinj : Function.Injective E := by
    intro ψ ψ' e
    obtain ⟨χ, -, hχ⟩ := hF Bool (ψ ∘ h)
    have a := hχ ψ (fun x => rfl)
    have b := hχ ψ' (fun x => (congrFun e x).symm)
    rw [a, b]
  have hEsurj : Function.Surjective E := by
    intro f
    obtain ⟨χ, hχ, -⟩ := hF Bool f
    exact ⟨χ, funext hχ⟩
  have c1 : Nat.card S6 = Nat.card (X → Bool) :=
    (Nat.card_congr (Equiv.ofBijective r6 ⟨hinj, hsurj⟩)).trans
      (Nat.card_congr (Equiv.ofBijective E ⟨hEinj, hEsurj⟩))
  have c6 : Nat.card S6 = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [c6] at c1
  by_cases hX : Finite X
  · rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at c1
    have hk : Nat.card X < 3 := by
      by_contra hc
      push Not at hc
      have : 2 ^ 3 ≤ 2 ^ Nat.card X := Nat.pow_le_pow_right (by norm_num) hc
      omega
    generalize Nat.card X = k at c1 hk
    interval_cases k <;> norm_num at c1
  · rw [not_finite_iff_infinite] at hX
    have : Infinite (X → Bool) := by
      refine Infinite.of_injective (fun x : X => fun y => decide (y = x)) ?_
      intro x y e
      have := congrFun e x
      simpa [eq_comm] using this
    rw [Nat.card_eq_zero_of_infinite] at c1
    omega

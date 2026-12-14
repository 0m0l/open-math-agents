import OMAStatements.S_mo_50576

namespace MO50576

open scoped BigOperators Matrix ComplexOrder
open Matrix Finset

section FlagIntersection

private lemma finrank_inf_ge {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U W : Submodule ℂ V) :
    Module.finrank ℂ U + Module.finrank ℂ W ≤
      Module.finrank ℂ (U ⊓ W : Submodule ℂ V) + Module.finrank ℂ V := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 := Submodule.finrank_le (U ⊔ W)
  omega

private lemma finrank_inf_three_ge {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U W Z : Submodule ℂ V) :
    Module.finrank ℂ U + Module.finrank ℂ W + Module.finrank ℂ Z ≤
      Module.finrank ℂ (U ⊓ W ⊓ Z : Submodule ℂ V) + 2 * Module.finrank ℂ V := by
  have h1 := finrank_inf_ge U W
  have h2 := finrank_inf_ge (U ⊓ W) Z
  omega

private lemma finrank_span_singleton_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {w : V} (hw : w ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ ({w} : Set V)) = 1 :=
  finrank_span_singleton hw

private lemma finrank_quotient_span_singleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : V} (hw : w ≠ 0) :
    Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) = Module.finrank ℂ V - 1 := by
  have h := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ ({w} : Set V))
  rw [finrank_span_singleton_eq_one hw] at h
  omega

private lemma finrank_map_mkQ_of_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : V} (hw : w ≠ 0) {U : Submodule ℂ V} (hwU : w ∈ U) :
    Module.finrank ℂ (U.map (Submodule.span ℂ ({w} : Set V)).mkQ) = Module.finrank ℂ U - 1 := by
  let L := Submodule.span ℂ ({w} : Set V)
  let f : U →ₗ[ℂ] V ⧸ L := L.mkQ.comp U.subtype
  have hrange : LinearMap.range f = U.map L.mkQ := by
    ext x; simp [f, Submodule.mem_map]
  have hker_eq : (LinearMap.ker f).map U.subtype = U ⊓ L := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hyU⟩, hyL, rfl⟩
      exact ⟨hyU, (Submodule.Quotient.mk_eq_zero L).mp hyL⟩
    · rintro ⟨hxU, hxL⟩
      exact ⟨⟨x, hxU⟩, (Submodule.Quotient.mk_eq_zero L).mpr hxL, rfl⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ (U ⊓ L : Submodule ℂ V) := by
    rw [← hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker f))
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hrk
  have hinf : (U ⊓ L : Submodule ℂ V) = L := by
    rw [inf_eq_right]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwU)
  rw [hinf, finrank_span_singleton_eq_one hw] at hrk
  change Module.finrank ℂ (U.map L.mkQ) = Module.finrank ℂ U - 1
  omega

private lemma finrank_map_mkQ_of_notMem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : V} {U : Submodule ℂ V} (hwU : w ∉ U) :
    Module.finrank ℂ (U.map (Submodule.span ℂ ({w} : Set V)).mkQ) = Module.finrank ℂ U := by
  let L := Submodule.span ℂ ({w} : Set V)
  let f : U →ₗ[ℂ] V ⧸ L := L.mkQ.comp U.subtype
  have hrange : LinearMap.range f = U.map L.mkQ := by
    ext x; simp [f, Submodule.mem_map]
  have hker_eq : (LinearMap.ker f).map U.subtype = U ⊓ L := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hyU⟩, hyL, rfl⟩
      exact ⟨hyU, (Submodule.Quotient.mk_eq_zero L).mp hyL⟩
    · rintro ⟨hxU, hxL⟩
      exact ⟨⟨x, hxU⟩, (Submodule.Quotient.mk_eq_zero L).mpr hxL, rfl⟩
  have hker_dim : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ (U ⊓ L : Submodule ℂ V) := by
    rw [← hker_eq]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker f))
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hrk
  have hinf : (U ⊓ L : Submodule ℂ V) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : w ∈ U := by
        have := U.smul_mem c⁻¹ hx.1
        simpa [smul_smul, inv_mul_cancel₀ hc] using this
      exact hwU this
  rw [hinf, finrank_bot] at hrk
  change Module.finrank ℂ (U.map L.mkQ) = Module.finrank ℂ U
  omega

private lemma map_mkQ_comap_inf {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℂ V) (Wbar : Submodule ℂ (V ⧸ L)) (U : Submodule ℂ V) :
    ((Wbar.comap L.mkQ) ⊓ U).map L.mkQ = Wbar ⊓ U.map L.mkQ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨x, ⟨hxW, hxU⟩, rfl⟩
    exact ⟨hxW, x, hxU, rfl⟩
  · rintro ⟨hyW, x, hxU, rfl⟩
    exact ⟨x, ⟨hyW, hxU⟩, rfl⟩

private lemma finrank_comap_mkQ_inf_of_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : V} (hw : w ≠ 0)
    (Wbar : Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) {U : Submodule ℂ V} (hwU : w ∈ U) :
    Module.finrank ℂ ((Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U : Submodule ℂ V) =
      Module.finrank ℂ (Wbar ⊓ U.map (Submodule.span ℂ ({w} : Set V)).mkQ :
        Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) + 1 := by
  have hwW : w ∈ Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ := by
    change (Submodule.span ℂ ({w} : Set V)).mkQ w ∈ Wbar
    have h0 : (Submodule.span ℂ ({w} : Set V)).mkQ w = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span rfl)
    rw [h0]
    exact Wbar.zero_mem
  have hwWU : w ∈ (Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U := ⟨hwW, hwU⟩
  have h1 := finrank_map_mkQ_of_mem hw hwWU
  rw [map_mkQ_comap_inf (Submodule.span ℂ ({w} : Set V)) Wbar U] at h1
  have hpos : 1 ≤ Module.finrank ℂ
      ((Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U : Submodule ℂ V) := by
    have hle : Submodule.span ℂ ({w} : Set V) ≤
        (Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwWU)
    have hdim := Submodule.finrank_mono hle
    rw [finrank_span_singleton_eq_one hw] at hdim
    exact hdim
  omega

private lemma finrank_comap_mkQ_inf_of_notMem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {w : V}
    (Wbar : Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) {U : Submodule ℂ V} (hwU : w ∉ U) :
    Module.finrank ℂ ((Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U : Submodule ℂ V) =
      Module.finrank ℂ (Wbar ⊓ U.map (Submodule.span ℂ ({w} : Set V)).mkQ :
        Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) := by
  have hwWU : w ∉ (Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ) ⊓ U := fun h => hwU h.2
  have h1 := finrank_map_mkQ_of_notMem hwWU
  rw [map_mkQ_comap_inf (Submodule.span ℂ ({w} : Set V)) Wbar U] at h1
  exact h1.symm

private lemma finrank_sup_span_singleton_of_notMem {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : Submodule ℂ V) {u : V} (hu : u ∉ P) :
    Module.finrank ℂ (P ⊔ Submodule.span ℂ ({u} : Set V) : Submodule ℂ V) =
      Module.finrank ℂ P + 1 := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ P.zero_mem)
  have hinf : (P ⊓ Submodule.span ℂ ({u} : Set V) : Submodule ℂ V) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : u ∈ P := by
        have := P.smul_mem c⁻¹ hx.1
        simpa [smul_smul, inv_mul_cancel₀ hc] using this
      exact hu this
  have h := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span ℂ ({u} : Set V))
  rw [hinf, finrank_bot, finrank_span_singleton_eq_one hu0] at h
  omega

private lemma finrank_inf_le_of_le_add_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (W P Q : Submodule ℂ V) (hPQ : P ≤ Q)
    (hdim : Module.finrank ℂ Q = Module.finrank ℂ P + 1) :
    Module.finrank ℂ (W ⊓ Q : Submodule ℂ V) ≤ Module.finrank ℂ (W ⊓ P : Submodule ℂ V) + 1 := by
  have hsup : ((W ⊓ Q) ⊔ P : Submodule ℂ V) ≤ Q := sup_le inf_le_right hPQ
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ Q) P
  have h2 := Submodule.finrank_mono hsup
  have h3 : ((W ⊓ Q) ⊓ P : Submodule ℂ V) = W ⊓ P := by
    rw [inf_assoc, inf_eq_right.mpr hPQ]
  rw [h3] at h1
  omega

private lemma exists_mem_notMem_of_finrank_lt {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P Q : Submodule ℂ V)
    (h : Module.finrank ℂ P < Module.finrank ℂ Q) :
    ∃ u : V, u ∈ Q ∧ u ∉ P := by
  by_contra hno
  push Not at hno
  have hle : Q ≤ P := fun x hx => hno x hx
  have := Submodule.finrank_mono hle
  omega

private lemma enlarge_antitone_flag {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m : ℕ} (t₀ : Fin (m + 1)) (p : Fin (m + 1) → ℕ)
    (hp : StrictMono p) (hp_bd : ∀ t, 1 ≤ p t ∧ p t ≤ Module.finrank ℂ V)
    (A : Fin (m + 1) → Submodule ℂ V) (hA_anti : Antitone A)
    (hA_dim : ∀ t, Module.finrank ℂ (A t) = Module.finrank ℂ V + 1 - p t)
    (w : V) (hw : w ≠ 0) (hwA : w ∈ A t₀) :
    let L := Submodule.span ℂ ({w} : Set V)
    let π := L.mkQ
    ∃ A' : Fin m → Submodule ℂ (V ⧸ L),
      Antitone A' ∧
      (∀ t : Fin m, Module.finrank ℂ (A' t) =
        Module.finrank ℂ (V ⧸ L) + 1 - (if t.val < t₀.val then p t.castSucc else p t.succ - 1)) ∧
      (∀ t : Fin m, t.val < t₀.val → A' t = (A t.castSucc).map π) ∧
      (∀ t : Fin m, t₀.val ≤ t.val →
        (w ∉ A t.succ → A' t = (A t.succ).map π) ∧
        (w ∈ A t.succ → (A t.succ).map π ≤ A' t ∧
          Module.finrank ℂ (A' t) = Module.finrank ℂ ((A t.succ).map π) + 1 ∧
          A' t ≤ (A t₀).map π)) := by
  classical
  intro L π
  have hV_dim := finrank_quotient_span_singleton hw
  by_cases hnext : ∃ h : t₀.val + 1 < m + 1, w ∈ A ⟨t₀.val + 1, h⟩
  · rcases hnext with ⟨hnext_lt, hw_next⟩
    let t₁ : Fin (m + 1) := ⟨t₀.val + 1, hnext_lt⟩
    have ht01 : t₀ < t₁ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
    have hp01 : p t₀ < p t₁ := hp ht01
    have hdim0 : Module.finrank ℂ ((A t₀).map π) = Module.finrank ℂ V - p t₀ := by
      change Module.finrank ℂ ((A t₀).map (Submodule.span ℂ ({w} : Set V)).mkQ) = _
      rw [finrank_map_mkQ_of_mem hw hwA, hA_dim t₀]
      have := hp_bd t₀; omega
    have hdim1 : Module.finrank ℂ ((A t₁).map π) = Module.finrank ℂ V - p t₁ := by
      change Module.finrank ℂ ((A t₁).map (Submodule.span ℂ ({w} : Set V)).mkQ) = _
      rw [finrank_map_mkQ_of_mem hw hw_next, hA_dim t₁]
      have := hp_bd t₁; omega
    have hlt_dim : Module.finrank ℂ ((A t₁).map π) < Module.finrank ℂ ((A t₀).map π) := by
      have := hp_bd t₀; have := hp_bd t₁; omega
    obtain ⟨u, hu0, hu1⟩ := exists_mem_notMem_of_finrank_lt ((A t₁).map π) ((A t₀).map π) hlt_dim
    let A' : Fin m → Submodule ℂ (V ⧸ L) := fun t =>
      if t.val < t₀.val then (A t.castSucc).map π
      else if w ∈ A t.succ then (A t.succ).map π ⊔ Submodule.span ℂ ({u} : Set (V ⧸ L))
      else (A t.succ).map π
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hab_val : a.val ≤ b.val := hab
      by_cases ha : a.val < t₀.val
      · by_cases hb : b.val < t₀.val
        · simp only [A', if_pos ha, if_pos hb]
          exact Submodule.map_mono (hA_anti (Fin.le_def.mpr hab_val))
        · simp only [A', if_pos ha, if_neg hb]
          have h0a : (A t₀).map π ≤ (A a.castSucc).map π :=
            Submodule.map_mono (hA_anti (Fin.le_def.mpr (le_of_lt ha)))
          have hba : (A b.succ).map π ≤ (A t₀).map π :=
            Submodule.map_mono (hA_anti (Fin.le_def.mpr (by dsimp; omega)))
          split_ifs
          · exact (sup_le hba (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu0))).trans h0a
          · exact hba.trans h0a
      · have hb : ¬ b.val < t₀.val := by omega
        simp only [A', if_neg ha, if_neg hb]
        have hab_succ : a.succ ≤ b.succ := Fin.le_def.mpr (by dsimp; omega)
        have hsub : (A b.succ).map π ≤ (A a.succ).map π :=
          Submodule.map_mono (hA_anti hab_succ)
        by_cases hwb : w ∈ A b.succ
        · have hwa : w ∈ A a.succ := hA_anti hab_succ hwb
          rw [if_pos hwb, if_pos hwa]
          exact sup_le_sup_right hsub _
        · rw [if_neg hwb]
          split_ifs
          · exact hsub.trans le_sup_left
          · exact hsub
    · intro t
      by_cases hlt : t.val < t₀.val
      · have hAeq : A' t = (A t.castSucc).map π := by simp [A', if_pos hlt]
        rw [hAeq, if_pos hlt]
        have hwt : w ∈ A t.castSucc := hA_anti (Fin.le_def.mpr (le_of_lt hlt)) hwA
        change Module.finrank ℂ ((A t.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
          Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) + 1 - p t.castSucc
        rw [finrank_map_mkQ_of_mem hw hwt, hA_dim t.castSucc, hV_dim]
        have := hp_bd t.castSucc; omega
      · rw [if_neg hlt]
        have ht1 : t₁ ≤ t.succ := Fin.le_def.mpr (by dsimp [t₁]; omega)
        have hp_ge2 : 2 ≤ p t.succ := by
          have hlt' : t₀ < t.succ := Fin.lt_def.mpr (by dsimp; omega)
          have := hp hlt'; have := hp_bd t₀; omega
        have hbd := hp_bd t.succ
        by_cases hwt : w ∈ A t.succ
        · have hAeq : A' t = (A t.succ).map π ⊔ Submodule.span ℂ ({u} : Set (V ⧸ L)) := by
            simp [A', if_neg hlt, if_pos hwt]
          rw [hAeq]
          have hu_not : u ∉ (A t.succ).map π := fun hm =>
            hu1 (Submodule.map_mono (hA_anti ht1) hm)
          rw [finrank_sup_span_singleton_of_notMem _ hu_not]
          change Module.finrank ℂ ((A t.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) + 1 =
            Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) + 1 - (p t.succ - 1)
          rw [finrank_map_mkQ_of_mem hw hwt, hA_dim t.succ, hV_dim]
          omega
        · have hAeq : A' t = (A t.succ).map π := by simp [A', if_neg hlt, if_neg hwt]
          rw [hAeq]
          change Module.finrank ℂ ((A t.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
            Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) + 1 - (p t.succ - 1)
          rw [finrank_map_mkQ_of_notMem hwt, hA_dim t.succ, hV_dim]
          omega
    · intro t hlt
      simp [A', if_pos hlt]
    · intro t hge
      have hlt : ¬ t.val < t₀.val := by omega
      have ht1 : t₁ ≤ t.succ := Fin.le_def.mpr (by dsimp [t₁]; omega)
      constructor
      · intro hnot; simp [A', if_neg hlt, if_neg hnot]
      · intro hmem
        have hAeq : A' t = (A t.succ).map π ⊔ Submodule.span ℂ ({u} : Set (V ⧸ L)) := by
          simp [A', if_neg hlt, if_pos hmem]
        rw [hAeq]
        have hu_not : u ∉ (A t.succ).map π := fun hm =>
          hu1 (Submodule.map_mono (hA_anti ht1) hm)
        refine ⟨le_sup_left, finrank_sup_span_singleton_of_notMem _ hu_not, ?_⟩
        exact sup_le (Submodule.map_mono (hA_anti (Fin.le_def.mpr (by dsimp; omega))))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu0))
  · push Not at hnext
    let A' : Fin m → Submodule ℂ (V ⧸ L) := fun t => (A (t₀.succAbove t)).map π
    have hnot_after : ∀ t : Fin m, t₀.val ≤ t.val → w ∉ A t.succ := by
      intro t hge hw_in
      have hlt : t₀.val + 1 < m + 1 := by omega
      have hle : (⟨t₀.val + 1, hlt⟩ : Fin (m + 1)) ≤ t.succ := Fin.le_def.mpr (by dsimp; omega)
      exact hnext hlt (hA_anti hle hw_in)
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact Submodule.map_mono (hA_anti (t₀.succAbove_le_succAbove_iff.mpr hab))
    · intro t
      by_cases hlt : t.val < t₀.val
      · have hsucc : t₀.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt t₀ t hlt
        have hAeq : A' t = (A t.castSucc).map π := by simp [A', hsucc]
        rw [hAeq, if_pos hlt]
        have hwt : w ∈ A t.castSucc := hA_anti (Fin.le_def.mpr (le_of_lt hlt)) hwA
        change Module.finrank ℂ ((A t.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
          Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) + 1 - p t.castSucc
        rw [finrank_map_mkQ_of_mem hw hwt, hA_dim t.castSucc, hV_dim]
        have := hp_bd t.castSucc; omega
      · have hsucc : t₀.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc t₀ t (Fin.le_def.mpr (by dsimp; omega))
        have hAeq : A' t = (A t.succ).map π := by simp [A', hsucc]
        rw [hAeq, if_neg hlt]
        have hnot := hnot_after t (by omega)
        change Module.finrank ℂ ((A t.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
          Module.finrank ℂ (V ⧸ Submodule.span ℂ ({w} : Set V)) + 1 - (p t.succ - 1)
        rw [finrank_map_mkQ_of_notMem hnot, hA_dim t.succ, hV_dim]
        have hlt' : t₀ < t.succ := Fin.lt_def.mpr (by dsimp; omega)
        have := hp hlt'; have := hp_bd t₀; have := hp_bd t.succ; omega
    · intro t hlt
      have hsucc : t₀.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt t₀ t hlt
      simp [A', hsucc]
    · intro t hge
      have hsucc : t₀.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc t₀ t (Fin.le_def.mpr (by dsimp; omega))
      refine ⟨fun _ => by simp [A', hsucc], fun hmem => absurd hmem (hnot_after t hge)⟩

private lemma enlarge_monotone_flag {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m : ℕ} (t₀ : Fin (m + 1)) (q : Fin (m + 1) → ℕ)
    (hq : StrictMono q) (hq_bd : ∀ t, 1 ≤ q t ∧ q t ≤ Module.finrank ℂ V)
    (C : Fin (m + 1) → Submodule ℂ V) (hC_mono : Monotone C)
    (hC_dim : ∀ t, Module.finrank ℂ (C t) = q t)
    (w : V) (hw : w ≠ 0) (hwC : w ∈ C t₀) :
    let L := Submodule.span ℂ ({w} : Set V)
    let π := L.mkQ
    ∃ C' : Fin m → Submodule ℂ (V ⧸ L),
      Monotone C' ∧
      (∀ t : Fin m, Module.finrank ℂ (C' t) =
        if t.val < t₀.val then q t.castSucc else q t.succ - 1) ∧
      (∀ t : Fin m, t₀.val ≤ t.val → C' t = (C t.succ).map π) ∧
      (∀ t : Fin m, t.val < t₀.val →
        (w ∉ C t.castSucc → C' t = (C t.castSucc).map π) ∧
        (w ∈ C t.castSucc → (C t.castSucc).map π ≤ C' t ∧
          Module.finrank ℂ (C' t) = Module.finrank ℂ ((C t.castSucc).map π) + 1 ∧
          C' t ≤ (C t₀).map π)) := by
  classical
  intro L π
  by_cases hprev : ∃ h : 0 < t₀.val, w ∈ C ⟨t₀.val - 1, by omega⟩
  · rcases hprev with ⟨hprev_pos, hw_prev⟩
    let t₁ : Fin (m + 1) := ⟨t₀.val - 1, by omega⟩
    have ht10 : t₁ < t₀ := Fin.lt_def.mpr (by dsimp [t₁]; omega)
    have hq10 : q t₁ < q t₀ := hq ht10
    have hdim0 : Module.finrank ℂ ((C t₀).map π) = q t₀ - 1 := by
      change Module.finrank ℂ ((C t₀).map (Submodule.span ℂ ({w} : Set V)).mkQ) = _
      rw [finrank_map_mkQ_of_mem hw hwC, hC_dim t₀]
    have hdim1 : Module.finrank ℂ ((C t₁).map π) = q t₁ - 1 := by
      change Module.finrank ℂ ((C t₁).map (Submodule.span ℂ ({w} : Set V)).mkQ) = _
      rw [finrank_map_mkQ_of_mem hw hw_prev, hC_dim t₁]
    have hlt_dim : Module.finrank ℂ ((C t₁).map π) < Module.finrank ℂ ((C t₀).map π) := by
      have := hq_bd t₁; have := hq_bd t₀; omega
    obtain ⟨z, hz0, hz1⟩ := exists_mem_notMem_of_finrank_lt ((C t₁).map π) ((C t₀).map π) hlt_dim
    let C' : Fin m → Submodule ℂ (V ⧸ L) := fun t =>
      if t.val < t₀.val then
        if w ∈ C t.castSucc then (C t.castSucc).map π ⊔ Submodule.span ℂ ({z} : Set (V ⧸ L))
        else (C t.castSucc).map π
      else (C t.succ).map π
    refine ⟨C', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      have hab_val : a.val ≤ b.val := hab
      by_cases hb : b.val < t₀.val
      · have ha : a.val < t₀.val := by omega
        simp only [C', if_pos ha, if_pos hb]
        have hab_cast : a.castSucc ≤ b.castSucc := Fin.le_def.mpr hab_val
        have hsub : (C a.castSucc).map π ≤ (C b.castSucc).map π :=
          Submodule.map_mono (hC_mono hab_cast)
        by_cases hwa : w ∈ C a.castSucc
        · have hwb : w ∈ C b.castSucc := hC_mono hab_cast hwa
          rw [if_pos hwa, if_pos hwb]
          exact sup_le_sup_right hsub _
        · rw [if_neg hwa]
          split_ifs
          · exact hsub.trans le_sup_left
          · exact hsub
      · by_cases ha : a.val < t₀.val
        · simp only [C', if_pos ha, if_neg hb]
          have ha0 : (C a.castSucc).map π ≤ (C t₀).map π :=
            Submodule.map_mono (hC_mono (Fin.le_def.mpr (le_of_lt ha)))
          have h0b : (C t₀).map π ≤ (C b.succ).map π :=
            Submodule.map_mono (hC_mono (Fin.le_def.mpr (by dsimp; omega)))
          split_ifs
          · exact (sup_le ha0 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz0))).trans h0b
          · exact ha0.trans h0b
        · simp only [C', if_neg ha, if_neg hb]
          exact Submodule.map_mono (hC_mono (Fin.le_def.mpr (by dsimp; omega)))
    · intro t
      by_cases hlt : t.val < t₀.val
      · rw [if_pos hlt]
        have ht1 : t.castSucc ≤ t₁ := Fin.le_def.mpr (by dsimp [t₁]; omega)
        by_cases hwt : w ∈ C t.castSucc
        · have hCeq : C' t = (C t.castSucc).map π ⊔ Submodule.span ℂ ({z} : Set (V ⧸ L)) := by
            simp [C', if_pos hlt, if_pos hwt]
          rw [hCeq]
          have hz_not : z ∉ (C t.castSucc).map π := fun hm =>
            hz1 (Submodule.map_mono (hC_mono ht1) hm)
          rw [finrank_sup_span_singleton_of_notMem _ hz_not]
          change Module.finrank ℂ ((C t.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) + 1 =
            q t.castSucc
          rw [finrank_map_mkQ_of_mem hw hwt, hC_dim t.castSucc]
          have := hq_bd t.castSucc; omega
        · have hCeq : C' t = (C t.castSucc).map π := by simp [C', if_pos hlt, if_neg hwt]
          rw [hCeq]
          change Module.finrank ℂ ((C t.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
            q t.castSucc
          rw [finrank_map_mkQ_of_notMem hwt, hC_dim t.castSucc]
      · have hCeq : C' t = (C t.succ).map π := by simp [C', if_neg hlt]
        rw [hCeq, if_neg hlt]
        have hwt : w ∈ C t.succ := hC_mono (Fin.le_def.mpr (by dsimp; omega)) hwC
        change Module.finrank ℂ ((C t.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) = q t.succ - 1
        rw [finrank_map_mkQ_of_mem hw hwt, hC_dim t.succ]
    · intro t hge
      have hlt : ¬ t.val < t₀.val := by omega
      simp [C', if_neg hlt]
    · intro t hlt
      have ht1 : t.castSucc ≤ t₁ := Fin.le_def.mpr (by dsimp [t₁]; omega)
      constructor
      · intro hnot; simp [C', if_pos hlt, if_neg hnot]
      · intro hmem
        have hCeq : C' t = (C t.castSucc).map π ⊔ Submodule.span ℂ ({z} : Set (V ⧸ L)) := by
          simp [C', if_pos hlt, if_pos hmem]
        rw [hCeq]
        have hz_not : z ∉ (C t.castSucc).map π := fun hm =>
          hz1 (Submodule.map_mono (hC_mono ht1) hm)
        refine ⟨le_sup_left, finrank_sup_span_singleton_of_notMem _ hz_not, ?_⟩
        exact sup_le (Submodule.map_mono (hC_mono (Fin.le_def.mpr (le_of_lt hlt))))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz0))
  · push Not at hprev
    let C' : Fin m → Submodule ℂ (V ⧸ L) := fun t => (C (t₀.succAbove t)).map π
    have hnot_before : ∀ t : Fin m, t.val < t₀.val → w ∉ C t.castSucc := by
      intro t hlt hw_in
      have hpos : 0 < t₀.val := by omega
      have hle : t.castSucc ≤ (⟨t₀.val - 1, by omega⟩ : Fin (m + 1)) := Fin.le_def.mpr (by dsimp; omega)
      exact hprev hpos (hC_mono hle hw_in)
    refine ⟨C', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact Submodule.map_mono (hC_mono (t₀.succAbove_le_succAbove_iff.mpr hab))
    · intro t
      by_cases hlt : t.val < t₀.val
      · have hsucc : t₀.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt t₀ t hlt
        have hCeq : C' t = (C t.castSucc).map π := by simp [C', hsucc]
        rw [hCeq, if_pos hlt]
        have hnot := hnot_before t hlt
        change Module.finrank ℂ ((C t.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) =
          q t.castSucc
        rw [finrank_map_mkQ_of_notMem hnot, hC_dim t.castSucc]
      · have hsucc : t₀.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc t₀ t (Fin.le_def.mpr (by dsimp; omega))
        have hCeq : C' t = (C t.succ).map π := by simp [C', hsucc]
        rw [hCeq, if_neg hlt]
        have hwt : w ∈ C t.succ := hC_mono (Fin.le_def.mpr (by dsimp; omega)) hwC
        change Module.finrank ℂ ((C t.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) = q t.succ - 1
        rw [finrank_map_mkQ_of_mem hw hwt, hC_dim t.succ]
    · intro t hge
      have hsucc : t₀.succAbove t = t.succ :=
        Fin.succAbove_of_le_castSucc t₀ t (Fin.le_def.mpr (by dsimp; omega))
      simp [C', hsucc]
    · intro t hlt
      have hsucc : t₀.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt t₀ t hlt
      refine ⟨fun _ => by simp [C', hsucc], fun hmem => absurd hmem (hnot_before t hlt)⟩

private lemma exists_subspace_flag :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (p q j : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
      (A B C : Fin m → Submodule ℂ V),
      StrictMono p → StrictMono q → StrictMono j →
      (∀ t, 1 ≤ p t ∧ p t ≤ Module.finrank ℂ V) →
      (∀ t, 1 ≤ q t ∧ q t ≤ Module.finrank ℂ V) →
      (∀ s, 1 ≤ j s ∧ j s ≤ Module.finrank ℂ V) →
      (∀ t, q t + (σ t).val + 1 = p t + j (σ t)) →
      Antitone A → Antitone B → Monotone C →
      (∀ t, Module.finrank ℂ (A t) = Module.finrank ℂ V + 1 - p t) →
      (∀ s, Module.finrank ℂ (B s) = Module.finrank ℂ V + 1 - j s) →
      (∀ t, Module.finrank ℂ (C t) = q t) →
      ∃ W : Submodule ℂ V,
        Module.finrank ℂ W = m ∧
        (∀ t : Fin m, m - t.val ≤ Module.finrank ℂ (W ⊓ A t : Submodule ℂ V)) ∧
        (∀ s : Fin m, m - s.val ≤ Module.finrank ℂ (W ⊓ B s : Submodule ℂ V)) ∧
        (∀ t : Fin m, t.val + 1 ≤ Module.finrank ℂ (W ⊓ C t : Submodule ℂ V)) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ p q j σ A B C _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨⊥, finrank_bot ℂ V, fun t => Fin.elim0 t, fun s => Fin.elim0 s, fun t => Fin.elim0 t⟩
  | succ m ih =>
    intro V _ _ _ p q j σ A B C hp hq hj hp_bd hq_bd hj_bd hshift
      hA_anti hB_anti hC_mono hA_dim hB_dim hC_dim
    let t₀ : Fin (m + 1) := σ.symm 0
    have hσ0 : σ t₀ = 0 := Equiv.apply_symm_apply σ 0
    have hshift0 : q t₀ + 1 = p t₀ + j 0 := by
      have := hshift t₀
      rw [hσ0] at this
      simpa using this
    have hinf_pos : 1 ≤ Module.finrank ℂ (A t₀ ⊓ B 0 ⊓ C t₀ : Submodule ℂ V) := by
      have h3 := finrank_inf_three_ge (A t₀) (B 0) (C t₀)
      rw [hA_dim t₀, hB_dim 0, hC_dim t₀] at h3
      have := hp_bd t₀; have := hj_bd 0; have := hq_bd t₀
      omega
    have hfin_pos : 0 < Module.finrank ℂ (A t₀ ⊓ B 0 ⊓ C t₀ : Submodule ℂ V) := by omega
    have : Nontrivial (A t₀ ⊓ B 0 ⊓ C t₀ : Submodule ℂ V) :=
      Module.nontrivial_of_finrank_pos hfin_pos
    obtain ⟨⟨w, hw_mem⟩, hw_ne'⟩ := exists_ne (0 : (A t₀ ⊓ B 0 ⊓ C t₀ : Submodule ℂ V))
    have hw : w ≠ 0 := fun h => hw_ne' (Subtype.ext h)
    have hwA : w ∈ A t₀ := hw_mem.1.1
    have hwB : w ∈ B 0 := hw_mem.1.2
    have hwC : w ∈ C t₀ := hw_mem.2
    let L := Submodule.span ℂ ({w} : Set V)
    have hV_dim : Module.finrank ℂ (V ⧸ L) = Module.finrank ℂ V - 1 :=
      finrank_quotient_span_singleton hw
    obtain ⟨A', hA'_anti, hA'_dim, hA'_lt, hA'_ge⟩ :=
      enlarge_antitone_flag t₀ p hp hp_bd A hA_anti hA_dim w hw hwA
    obtain ⟨B', hB'_anti, hB'_dim, _, hB'_ge⟩ :=
      enlarge_antitone_flag 0 j hj hj_bd B hB_anti hB_dim w hw hwB
    obtain ⟨C', hC'_mono, hC'_dim, hC'_ge, hC'_lt⟩ :=
      enlarge_monotone_flag t₀ q hq hq_bd C hC_mono hC_dim w hw hwC
    let p' : Fin m → ℕ := fun t => if t.val < t₀.val then p t.castSucc else p t.succ - 1
    let q' : Fin m → ℕ := fun t => if t.val < t₀.val then q t.castSucc else q t.succ - 1
    let j' : Fin m → ℕ := fun s => j s.succ - 1
    have hσ_ne0 : ∀ t : Fin m, σ (t₀.succAbove t) ≠ 0 := by
      intro t h
      have : t₀.succAbove t = t₀ := σ.injective (h.trans hσ0.symm)
      exact Fin.succAbove_ne t₀ t this
    let σ'_fun : Fin m → Fin m := fun t => (σ (t₀.succAbove t)).pred (hσ_ne0 t)
    have hσ'_inj : Function.Injective σ'_fun := by
      intro a b hab
      have h1 : σ (t₀.succAbove a) = σ (t₀.succAbove b) := by
        have := congrArg Fin.succ hab
        simpa [σ'_fun] using this
      exact Fin.succAbove_right_injective (σ.injective h1)
    let σ' : Equiv.Perm (Fin m) := Equiv.ofBijective σ'_fun (Finite.injective_iff_bijective.mp hσ'_inj)
    have hp'_mono : StrictMono p' := by
      intro a b hab
      by_cases ha : a.val < t₀.val <;> by_cases hb : b.val < t₀.val
      · simp only [p', if_pos ha, if_pos hb]; exact hp (show a.castSucc < b.castSucc from hab)
      · simp only [p', if_pos ha, if_neg hb]
        have h1 : p a.castSucc < p t₀ := hp (show a.castSucc < t₀ from ha)
        have h2 : p t₀ < p b.succ := hp (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        omega
      · omega
      · simp only [p', if_neg ha, if_neg hb]
        have h1 : p a.succ < p b.succ := hp (Fin.succ_lt_succ_iff.mpr hab)
        have h2 : p t₀ < p a.succ := hp (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        have := hp_bd t₀; omega
    have hq'_mono : StrictMono q' := by
      intro a b hab
      by_cases ha : a.val < t₀.val <;> by_cases hb : b.val < t₀.val
      · simp only [q', if_pos ha, if_pos hb]; exact hq (show a.castSucc < b.castSucc from hab)
      · simp only [q', if_pos ha, if_neg hb]
        have h1 : q a.castSucc < q t₀ := hq (show a.castSucc < t₀ from ha)
        have h2 : q t₀ < q b.succ := hq (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        omega
      · omega
      · simp only [q', if_neg ha, if_neg hb]
        have h1 : q a.succ < q b.succ := hq (Fin.succ_lt_succ_iff.mpr hab)
        have h2 : q t₀ < q a.succ := hq (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        have := hq_bd t₀; omega
    have hj'_mono : StrictMono j' := by
      intro a b hab
      simp only [j']
      have h1 : j a.succ < j b.succ := hj (Fin.succ_lt_succ_iff.mpr hab)
      have h2 : j 0 < j a.succ := hj (Fin.succ_pos a)
      have := hj_bd 0; omega
    have hp'_bd : ∀ t, 1 ≤ p' t ∧ p' t ≤ Module.finrank ℂ (V ⧸ L) := by
      intro t; rw [hV_dim]
      by_cases hlt : t.val < t₀.val
      · simp only [p', if_pos hlt]
        have h1 := hp (show t.castSucc < t₀ from hlt)
        have := hp_bd t.castSucc; have := hp_bd t₀; omega
      · simp only [p', if_neg hlt]
        have h1 := hp (show t₀ < t.succ from Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        have := hp_bd t₀; have := hp_bd t.succ; omega
    have hq'_bd : ∀ t, 1 ≤ q' t ∧ q' t ≤ Module.finrank ℂ (V ⧸ L) := by
      intro t; rw [hV_dim]
      by_cases hlt : t.val < t₀.val
      · simp only [q', if_pos hlt]
        have h1 := hq (show t.castSucc < t₀ from hlt)
        have := hq_bd t.castSucc; have := hq_bd t₀; omega
      · simp only [q', if_neg hlt]
        have h1 := hq (show t₀ < t.succ from Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        have := hq_bd t₀; have := hq_bd t.succ; omega
    have hj'_bd : ∀ s, 1 ≤ j' s ∧ j' s ≤ Module.finrank ℂ (V ⧸ L) := by
      intro s; rw [hV_dim]; simp only [j']
      have h1 := hj (Fin.succ_pos s); have := hj_bd 0; have := hj_bd s.succ; omega
    have hshift' : ∀ t, q' t + (σ' t).val + 1 = p' t + j' (σ' t) := by
      intro t
      have hσ_succ : (σ' t).succ = σ (t₀.succAbove t) := Fin.succ_pred _ (hσ_ne0 t)
      have hval : (σ' t).val + 1 = (σ (t₀.succAbove t)).val := by
        have := congrArg Fin.val hσ_succ; simpa using this
      have hj_eq : j' (σ' t) = j (σ (t₀.succAbove t)) - 1 := by simp [j', hσ_succ]
      have hj_ge2 : 2 ≤ j (σ (t₀.succAbove t)) := by
        have hpos : (0 : Fin (m + 1)) < σ (t₀.succAbove t) := Fin.pos_of_ne_zero (hσ_ne0 t)
        have := hj hpos; have := hj_bd 0; omega
      have horig := hshift (t₀.succAbove t)
      by_cases hlt : t.val < t₀.val
      · have hsa : t₀.succAbove t = t.castSucc := Fin.succAbove_of_castSucc_lt t₀ t hlt
        simp only [p', q', if_pos hlt]
        rw [hsa] at horig hval hj_eq hj_ge2
        omega
      · have hsa : t₀.succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc t₀ t (Fin.le_def.mpr (by dsimp; omega))
        simp only [p', q', if_neg hlt]
        rw [hsa] at horig hval hj_eq hj_ge2
        have hlt_t : t₀ < t.succ := Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)
        have := hp hlt_t; have := hq hlt_t; have := hp_bd t₀; have := hq_bd t₀
        omega
    have hB'_dim' : ∀ s : Fin m, Module.finrank ℂ (B' s) = Module.finrank ℂ (V ⧸ L) + 1 - j' s := by
      intro s; simpa [j'] using hB'_dim s
    obtain ⟨Wbar, hWbar_dim, hWbar_A, hWbar_B, hWbar_C⟩ :=
      ih p' q' j' σ' A' B' C' hp'_mono hq'_mono hj'_mono hp'_bd hq'_bd hj'_bd hshift'
        hA'_anti hB'_anti hC'_mono hA'_dim hB'_dim' hC'_dim
    let W : Submodule ℂ V := Wbar.comap (Submodule.span ℂ ({w} : Set V)).mkQ
    have hwW : w ∈ W := by
      change (Submodule.span ℂ ({w} : Set V)).mkQ w ∈ Wbar
      have h0 : (Submodule.span ℂ ({w} : Set V)).mkQ w = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span rfl)
      rw [h0]
      exact Wbar.zero_mem
    have hW_dim : Module.finrank ℂ W = m + 1 := by
      have h := finrank_comap_mkQ_inf_of_mem hw Wbar (Submodule.mem_top : w ∈ (⊤ : Submodule ℂ V))
      rw [inf_top_eq, Submodule.map_top,
        LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _), inf_top_eq] at h
      exact h.trans (by rw [hWbar_dim])
    have hinf_mem : ∀ U : Submodule ℂ V, w ∈ U →
        Module.finrank ℂ (W ⊓ U : Submodule ℂ V) =
          Module.finrank ℂ (Wbar ⊓ U.map (Submodule.span ℂ ({w} : Set V)).mkQ :
            Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) + 1 :=
      fun U hU => finrank_comap_mkQ_inf_of_mem hw Wbar hU
    have hinf_not : ∀ U : Submodule ℂ V, w ∉ U →
        Module.finrank ℂ (W ⊓ U : Submodule ℂ V) =
          Module.finrank ℂ (Wbar ⊓ U.map (Submodule.span ℂ ({w} : Set V)).mkQ :
            Submodule ℂ (V ⧸ Submodule.span ℂ ({w} : Set V))) :=
      fun U hU => finrank_comap_mkQ_inf_of_notMem Wbar hU
    refine ⟨W, hW_dim, ?_, ?_, ?_⟩
    · intro t
      rcases lt_trichotomy t.val t₀.val with hlt | heq | hgt
      · let t' : Fin m := ⟨t.val, by omega⟩
        have htc : t'.castSucc = t := Fin.ext rfl
        have hwt : w ∈ A t := hA_anti (Fin.le_def.mpr (le_of_lt hlt)) hwA
        rw [hinf_mem (A t) hwt]
        have h2 := hA'_lt t' hlt
        rw [htc] at h2
        have h3 := hWbar_A t'
        rw [h2] at h3
        have ht'_val : t'.val = t.val := rfl
        omega
      · have hteq : t = t₀ := Fin.ext heq
        subst hteq
        by_cases hlast : t₀.val = m
        · have hle : L ≤ W ⊓ A t₀ :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwA⟩)
          have hdim := Submodule.finrank_mono hle
          rw [finrank_span_singleton_eq_one hw] at hdim
          rw [hlast]; omega
        · have ht0_lt : t₀.val < m := by have := t₀.isLt; omega
          let t' : Fin m := ⟨t₀.val, ht0_lt⟩
          have hge : t₀.val ≤ t'.val := le_rfl
          have ht'_val : t'.val = t₀.val := rfl
          by_cases hwn : w ∈ A t'.succ
          · obtain ⟨_, _, hle0⟩ := (hA'_ge t' hge).2 hwn
            rw [hinf_mem (A t₀) hwA]
            have h2 := hWbar_A t'
            have h3 := Submodule.finrank_mono (inf_le_inf_left Wbar hle0)
            omega
          · have hnot_mem : w ∉ W ⊓ A t'.succ := fun h => hwn h.2
            have hsub : (W ⊓ A t'.succ : Submodule ℂ V) ⊔ L ≤ W ⊓ A t₀ :=
              sup_le (inf_le_inf_left W (hA_anti (Fin.le_def.mpr (by dsimp [t']; omega))))
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwA⟩))
            have hsup_dim := finrank_sup_span_singleton_of_notMem (W ⊓ A t'.succ) hnot_mem
            have hmono := Submodule.finrank_mono hsub
            have h1 := hinf_not (A t'.succ) hwn
            have h2 := (hA'_ge t' hge).1 hwn
            have h3 := hWbar_A t'
            rw [h2] at h3
            rw [show (W ⊓ A t'.succ : Submodule ℂ V) ⊔ L =
              (W ⊓ A t'.succ : Submodule ℂ V) ⊔ Submodule.span ℂ ({w} : Set V) from rfl,
              hsup_dim, h1] at hmono
            omega
      · let t' : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
        have hts : t'.succ = t := Fin.ext (by simp [t']; omega)
        have hge : t₀.val ≤ t'.val := by simp [t']; omega
        have ht'_val : t'.val = t.val - 1 := rfl
        by_cases hwt : w ∈ A t
        · have hwt' : w ∈ A t'.succ := hts.symm ▸ hwt
          obtain ⟨hle_map, hdim_eq, _⟩ := (hA'_ge t' hge).2 hwt'
          rw [hinf_mem (A t) hwt]
          have h2 := finrank_inf_le_of_le_add_one Wbar
            ((A t'.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) (A' t') hle_map hdim_eq
          have h3 := hWbar_A t'
          rw [hts] at h2
          omega
        · have hwt' : w ∉ A t'.succ := hts.symm ▸ hwt
          rw [hinf_not (A t) hwt]
          have h2 := (hA'_ge t' hge).1 hwt'
          have h3 := hWbar_A t'
          rw [h2, hts] at h3
          omega
    · intro s
      by_cases hs0 : s.val = 0
      · have hseq : s = 0 := Fin.ext hs0
        subst hseq
        by_cases hm0 : m = 0
        · have hle : L ≤ W ⊓ B 0 :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwB⟩)
          have hdim := Submodule.finrank_mono hle
          rw [finrank_span_singleton_eq_one hw] at hdim
          simp only [Fin.val_zero]; omega
        · let s' : Fin m := ⟨0, by omega⟩
          have hge : (0 : Fin (m + 1)).val ≤ s'.val := Nat.zero_le _
          have hs'_val : s'.val = 0 := rfl
          by_cases hwn : w ∈ B s'.succ
          · obtain ⟨_, _, hle0⟩ := (hB'_ge s' hge).2 hwn
            rw [hinf_mem (B 0) hwB]
            have h2 := hWbar_B s'
            have h3 := Submodule.finrank_mono (inf_le_inf_left Wbar hle0)
            simp only [Fin.val_zero]; omega
          · have hnot_mem : w ∉ W ⊓ B s'.succ := fun h => hwn h.2
            have hsub : (W ⊓ B s'.succ : Submodule ℂ V) ⊔ L ≤ W ⊓ B 0 :=
              sup_le (inf_le_inf_left W (hB_anti (Fin.zero_le _)))
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwB⟩))
            have hsup_dim := finrank_sup_span_singleton_of_notMem (W ⊓ B s'.succ) hnot_mem
            have hmono := Submodule.finrank_mono hsub
            have h1 := hinf_not (B s'.succ) hwn
            have h2 := (hB'_ge s' hge).1 hwn
            have h3 := hWbar_B s'
            rw [h2] at h3
            rw [show (W ⊓ B s'.succ : Submodule ℂ V) ⊔ L =
              (W ⊓ B s'.succ : Submodule ℂ V) ⊔ Submodule.span ℂ ({w} : Set V) from rfl,
              hsup_dim, h1] at hmono
            simp only [Fin.val_zero]; omega
      · let s' : Fin m := ⟨s.val - 1, by have := s.isLt; omega⟩
        have hss : s'.succ = s := Fin.ext (by simp [s']; omega)
        have hge : (0 : Fin (m + 1)).val ≤ s'.val := Nat.zero_le _
        have hs'_val : s'.val = s.val - 1 := rfl
        by_cases hws : w ∈ B s
        · have hws' : w ∈ B s'.succ := hss.symm ▸ hws
          obtain ⟨hle_map, hdim_eq, _⟩ := (hB'_ge s' hge).2 hws'
          rw [hinf_mem (B s) hws]
          have h2 := finrank_inf_le_of_le_add_one Wbar
            ((B s'.succ).map (Submodule.span ℂ ({w} : Set V)).mkQ) (B' s') hle_map hdim_eq
          have h3 := hWbar_B s'
          rw [hss] at h2
          omega
        · have hws' : w ∉ B s'.succ := hss.symm ▸ hws
          rw [hinf_not (B s) hws]
          have h2 := (hB'_ge s' hge).1 hws'
          have h3 := hWbar_B s'
          rw [h2, hss] at h3
          omega
    · intro t
      rcases lt_trichotomy t.val t₀.val with hlt | heq | hgt
      · let t' : Fin m := ⟨t.val, by have := t₀.isLt; omega⟩
        have htc : t'.castSucc = t := Fin.ext rfl
        have ht'_val : t'.val = t.val := rfl
        by_cases hwt : w ∈ C t
        · have hwt' : w ∈ C t'.castSucc := htc.symm ▸ hwt
          obtain ⟨hle_map, hdim_eq, _⟩ := (hC'_lt t' hlt).2 hwt'
          rw [hinf_mem (C t) hwt]
          have h2 := finrank_inf_le_of_le_add_one Wbar
            ((C t'.castSucc).map (Submodule.span ℂ ({w} : Set V)).mkQ) (C' t') hle_map hdim_eq
          have h3 := hWbar_C t'
          rw [htc] at h2
          omega
        · have hwt' : w ∉ C t'.castSucc := htc.symm ▸ hwt
          rw [hinf_not (C t) hwt]
          have h2 := (hC'_lt t' hlt).1 hwt'
          have h3 := hWbar_C t'
          rw [h2, htc] at h3
          omega
      · have hteq : t = t₀ := Fin.ext heq
        subst hteq
        by_cases hzero : t₀.val = 0
        · have hle : L ≤ W ⊓ C t₀ :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwC⟩)
          have hdim := Submodule.finrank_mono hle
          rw [finrank_span_singleton_eq_one hw] at hdim
          rw [hzero]; omega
        · let t' : Fin m := ⟨t₀.val - 1, by have := t₀.isLt; omega⟩
          have hlt' : t'.val < t₀.val := by simp only [t']; omega
          have ht'_val : t'.val = t₀.val - 1 := rfl
          by_cases hwp : w ∈ C t'.castSucc
          · obtain ⟨_, _, hle0⟩ := (hC'_lt t' hlt').2 hwp
            rw [hinf_mem (C t₀) hwC]
            have h2 := hWbar_C t'
            have h3 := Submodule.finrank_mono (inf_le_inf_left Wbar hle0)
            omega
          · have hnot_mem : w ∉ W ⊓ C t'.castSucc := fun h => hwp h.2
            have hsub : (W ⊓ C t'.castSucc : Submodule ℂ V) ⊔ L ≤ W ⊓ C t₀ :=
              sup_le (inf_le_inf_left W (hC_mono (Fin.le_def.mpr (le_of_lt hlt'))))
                (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hwW, hwC⟩))
            have hsup_dim := finrank_sup_span_singleton_of_notMem (W ⊓ C t'.castSucc) hnot_mem
            have hmono := Submodule.finrank_mono hsub
            have h1 := hinf_not (C t'.castSucc) hwp
            have h2 := (hC'_lt t' hlt').1 hwp
            have h3 := hWbar_C t'
            rw [h2] at h3
            rw [show (W ⊓ C t'.castSucc : Submodule ℂ V) ⊔ L =
              (W ⊓ C t'.castSucc : Submodule ℂ V) ⊔ Submodule.span ℂ ({w} : Set V) from rfl,
              hsup_dim, h1] at hmono
            omega
      · let t' : Fin m := ⟨t.val - 1, by have := t.isLt; omega⟩
        have hts : t'.succ = t := Fin.ext (by simp [t']; omega)
        have hge : t₀.val ≤ t'.val := by simp [t']; omega
        have ht'_val : t'.val = t.val - 1 := rfl
        have hwt : w ∈ C t := hC_mono (Fin.le_def.mpr (le_of_lt hgt)) hwC
        rw [hinf_mem (C t) hwt]
        have h2 := hC'_ge t' hge
        rw [hts] at h2
        have h3 := hWbar_C t'
        rw [h2] at h3
        omega

end FlagIntersection

section HermitianTrace

private lemma orthonormal_linearIndependent_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {u : Fin m → EuclideanSpace ℂ ι} (hu : Orthonormal ℂ u) :
    LinearIndependent ℂ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h1 := congrArg (fun v => inner ℂ (u a) v) hc
  simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
  have horth := orthonormal_iff_ite.mp hu
  simpa [horth] using h1

private lemma sum_inner_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {W : Submodule ℂ (EuclideanSpace ℂ ι)} (hW : Module.finrank ℂ W = m)
    {u : Fin m → EuclideanSpace ℂ ι} (hu : Orthonormal ℂ u) (huW : ∀ a, u a ∈ W)
    {x : EuclideanSpace ℂ ι} (hx : x ∈ W) :
    ∑ a : Fin m, inner ℂ (u a) x • u a = x := by
  have hu_li : LinearIndependent ℂ u := orthonormal_linearIndependent_euclidean hu
  have hS_le : Submodule.span ℂ (Set.range u) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact huW a)
  have hS_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = m := by
    simpa using finrank_span_eq_card hu_li
  have hS_eq : Submodule.span ℂ (Set.range u) = W :=
    Submodule.eq_of_le_of_finrank_eq hS_le (by rw [hS_dim, hW])
  have hxS : x ∈ Submodule.span ℂ (Set.range u) := hS_eq.symm ▸ hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxS
  have hcoeff : ∀ b : Fin m, inner ℂ (u b) x = c b := by
    intro b
    rw [← hc, inner_sum]
    have horth := orthonormal_iff_ite.mp hu
    simp [inner_smul_right, horth]
  calc ∑ a : Fin m, inner ℂ (u a) x • u a
      = ∑ a : Fin m, c a • u a := Finset.sum_congr rfl fun a _ => by rw [hcoeff a]
    _ = x := hc

private lemma sum_inner_eq_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {W : Submodule ℂ (EuclideanSpace ℂ ι)} (hW : Module.finrank ℂ W = m)
    (T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    {u v : Fin m → EuclideanSpace ℂ ι}
    (hu : Orthonormal ℂ u) (huW : ∀ a, u a ∈ W)
    (hv : Orthonormal ℂ v) (hvW : ∀ b, v b ∈ W) :
    ∑ a : Fin m, inner ℂ (u a) (T (u a)) = ∑ b : Fin m, inner ℂ (v b) (T (v b)) := by
  have hexp : ∀ a : Fin m,
      inner ℂ (u a) (T (u a)) =
        ∑ b : Fin m, ∑ c : Fin m,
          (starRingEnd ℂ (inner ℂ (v b) (u a)) * inner ℂ (v c) (u a)) *
            inner ℂ (v b) (T (v c)) := by
    intro a
    have hua : u a = ∑ b : Fin m, inner ℂ (v b) (u a) • v b :=
      (sum_inner_smul_eq hW hv hvW (huW a)).symm
    have hTua : T (u a) = ∑ c : Fin m, inner ℂ (v c) (u a) • T (v c) := by
      conv_lhs => rw [hua]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul]
    rw [congrArg₂ (inner ℂ) hua hTua, sum_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ b : Fin m, ∑ c : Fin m,
      (∑ a : Fin m, starRingEnd ℂ (inner ℂ (v b) (u a)) * inner ℂ (v c) (u a)) *
        inner ℂ (v b) (T (v c))
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hdelta : ∀ c : Fin m,
        ∑ a : Fin m, starRingEnd ℂ (inner ℂ (v b) (u a)) * inner ℂ (v c) (u a) =
          if c = b then (1 : ℂ) else 0 := by
      intro c
      have h1 : ∀ a : Fin m,
          starRingEnd ℂ (inner ℂ (v b) (u a)) * inner ℂ (v c) (u a) =
            inner ℂ (v c) (inner ℂ (u a) (v b) • u a) := by
        intro a
        rw [inner_smul_right, inner_conj_symm]
      simp_rw [h1]
      rw [← inner_sum, sum_inner_smul_eq hW hu huW (hvW b)]
      exact orthonormal_iff_ite.mp hv c b
    simp_rw [hdelta]
    simp

private lemma exists_orthonormal_mem_flag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    ∀ (m : ℕ) (F : Fin m → Submodule ℂ (EuclideanSpace ℂ ι)),
      (∀ t : Fin m, t.val + 1 ≤
        Module.finrank ℂ (W ⊓ F t : Submodule ℂ (EuclideanSpace ℂ ι))) →
      ∃ u : Fin m → EuclideanSpace ℂ ι, Orthonormal ℂ u ∧ (∀ t, u t ∈ W) ∧ (∀ t, u t ∈ F t) := by
  intro m
  induction m with
  | zero =>
    intro F _
    refine ⟨Fin.elim0, ?_, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    rw [orthonormal_iff_ite]
    intro i; exact Fin.elim0 i
  | succ m ih =>
    intro F hF
    obtain ⟨u₀, hu₀, hu₀W, hu₀F⟩ := ih (fun t => F t.castSucc) (fun t => hF t.castSucc)
    let P : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range u₀)
    have hP_dim : Module.finrank ℂ P = m := by
      have h := finrank_span_eq_card (orthonormal_linearIndependent_euclidean hu₀)
      simpa [P] using h
    let U : Submodule ℂ (EuclideanSpace ℂ ι) := (W ⊓ F (Fin.last m)) ⊓ Pᗮ
    have hU_pos : 0 < Module.finrank ℂ U := by
      have h1 := finrank_inf_ge (W ⊓ F (Fin.last m)) Pᗮ
      have h2 := P.finrank_add_finrank_orthogonal
      rw [hP_dim] at h2
      have h3 := hF (Fin.last m)
      simp only [Fin.val_last] at h3
      dsimp only [U]
      omega
    have : Nontrivial U := Module.nontrivial_of_finrank_pos hU_pos
    obtain ⟨⟨z, hzU⟩, hz_ne'⟩ := exists_ne (0 : U)
    have hz : z ≠ 0 := fun h => hz_ne' (Subtype.ext h)
    have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let w : EuclideanSpace ℂ ι := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hznorm]
    have hwW : w ∈ W := W.smul_mem _ hzU.1.1
    have hwF : w ∈ F (Fin.last m) := (F (Fin.last m)).smul_mem _ hzU.1.2
    have hw_orth : w ∈ Pᗮ := Pᗮ.smul_mem _ hzU.2
    refine ⟨Fin.snoc u₀ w, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
      · simp [Fin.snoc_last, inner_self_eq_norm_sq_to_K, hw_norm]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j).ne']
        have hjP : u₀ j ∈ P := Submodule.subset_span ⟨j, rfl⟩
        have h0 : inner ℂ (u₀ j) w = 0 := hw_orth (u₀ j) hjP
        exact inner_eq_zero_symm.mp h0
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i).ne]
        have hiP : u₀ i ∈ P := Submodule.subset_span ⟨i, rfl⟩
        exact hw_orth (u₀ i) hiP
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact orthonormal_iff_ite.mp hu₀ i j
    · intro t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simpa [Fin.snoc_last] using hwW
      · simpa [Fin.snoc_castSucc] using hu₀W i
    · intro t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simpa [Fin.snoc_last] using hwF
      · simpa [Fin.snoc_castSucc] using hu₀F i

private lemma hermitian_rayleigh_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : EuclideanSpace ℂ ι) :
    let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
    Complex.re (inner ℂ x (Matrix.toEuclideanLin M x)) =
      ∑ k : Fin (Fintype.card ι), hM.eigenvalues₀ k * ‖e.repr x k‖ ^ 2 := by
  intro e
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hx : x = ∑ k, e.repr x k • e k := (e.sum_repr x).symm
  have hTx : Matrix.toEuclideanLin M x =
      ∑ k, (e.repr x k * (hM.eigenvalues₀ k : ℂ)) • e k := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace k
    change e.repr x k • Matrix.toEuclideanLin M (e k) = _
    rw [heig, smul_smul]
    rfl
  have hinner : inner ℂ x (Matrix.toEuclideanLin M x) =
      ∑ k, (hM.eigenvalues₀ k : ℂ) * (starRingEnd ℂ (e.repr x k) * e.repr x k) := by
    rw [congrArg₂ (inner ℂ) hx hTx, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    have horth := orthonormal_iff_ite.mp e.orthonormal
    simp only [inner_smul_left, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsq : starRingEnd ℂ (e.repr x k) * e.repr x k = ((‖e.repr x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma norm_sq_eq_sum_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι))
    (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = ∑ k : Fin (Fintype.card ι), ‖e.repr x k‖ ^ 2 := by
  have h1 : ‖x‖ ^ 2 = ‖e.repr x‖ ^ 2 := by rw [e.repr.norm_map]
  rw [h1, EuclideanSpace.norm_sq_eq]

private lemma repr_eq_zero_of_mem_span_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι))
    (S : Set (Fin (Fintype.card ι))) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ Submodule.span ℂ (e '' S)) {k : Fin (Fintype.card ι)} (hk : k ∉ S) :
    e.repr x k = 0 := by
  rw [e.repr_apply_apply]
  have horth : e k ∈ (Submodule.span ℂ (e '' S))ᗮ := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, hl, rfl⟩
      have hne : l ≠ k := fun h => hk (h ▸ hl)
      exact (orthonormal_iff_ite.mp e.orthonormal l k).trans (if_neg hne)
    · simp
    · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
    · intro c u _ hu; rw [inner_smul_left, hu, mul_zero]
  exact inner_eq_zero_symm.mp (horth x hx)

private lemma finrank_span_orthonormal_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι))
    (S : Finset (Fin (Fintype.card ι))) :
    Module.finrank ℂ (Submodule.span ℂ (e '' (S : Set (Fin (Fintype.card ι))))) = S.card := by
  have hset : e '' (S : Set (Fin (Fintype.card ι))) = Set.range (fun k : S => e k.1) := by
    ext x; simp
  rw [hset]
  have hli : LinearIndependent ℂ (fun k : S => e k.1) :=
    e.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have h := finrank_span_eq_card hli
  simpa using h

private lemma card_filter_ge_fin {N r : ℕ} (_hr : r ≤ N) :
    (Finset.univ.filter (fun k : Fin N => r ≤ k.val)).card = N - r := by
  have hbij : (Finset.univ.filter (fun k : Fin N => r ≤ k.val)).card =
      (Finset.Ico r N).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr ⟨hk, k.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      rw [Finset.mem_Ico] at hb
      exact ⟨⟨b, hb.2⟩, by simp [hb.1], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_filter_le_fin {N r : ℕ} (hr : r < N) :
    (Finset.univ.filter (fun k : Fin N => k.val ≤ r)).card = r + 1 := by
  have hbij : (Finset.univ.filter (fun k : Fin N => k.val ≤ r)).card =
      (Finset.Icc 0 r).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨⟨b, by omega⟩, by simp [hb.2], rfl⟩
  rw [hbij, Nat.card_Icc]
  omega

private lemma permuted_thompson_freede_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {m : ℕ} (p q j : Fin m → ℕ) (σ : Equiv.Perm (Fin m))
    (hp : StrictMono p) (hq : StrictMono q) (hj : StrictMono j)
    (hp_bd : ∀ t, 1 ≤ p t ∧ p t ≤ Fintype.card ι)
    (hq_bd : ∀ t, 1 ≤ q t ∧ q t ≤ Fintype.card ι)
    (hj_bd : ∀ s, 1 ≤ j s ∧ j s ≤ Fintype.card ι)
    (hshift : ∀ t, q t + (σ t).val + 1 = p t + j (σ t)) :
    ∑ t : Fin m, (hX.add hY).eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩ ≤
      ∑ t : Fin m, hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ +
        ∑ s : Fin m, hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ := by
  let hXY : (X + Y).IsHermitian := hX.add hY
  let N := Fintype.card ι
  have hE_dim : Module.finrank ℂ (EuclideanSpace ℂ ι) = N := finrank_euclideanSpace
  let eX := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hX).eigenvectorBasis finrank_euclideanSpace
  let eY := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hY).eigenvectorBasis finrank_euclideanSpace
  let eXY := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hXY).eigenvectorBasis finrank_euclideanSpace
  let SA : Fin m → Finset (Fin N) := fun t => Finset.univ.filter (fun k : Fin N => p t - 1 ≤ k.val)
  let SB : Fin m → Finset (Fin N) := fun s => Finset.univ.filter (fun k : Fin N => j s - 1 ≤ k.val)
  let SC : Fin m → Finset (Fin N) := fun t => Finset.univ.filter (fun k : Fin N => k.val ≤ q t - 1)
  let A : Fin m → Submodule ℂ (EuclideanSpace ℂ ι) := fun t => Submodule.span ℂ (eX '' (SA t : Set (Fin N)))
  let B : Fin m → Submodule ℂ (EuclideanSpace ℂ ι) := fun s => Submodule.span ℂ (eY '' (SB s : Set (Fin N)))
  let C : Fin m → Submodule ℂ (EuclideanSpace ℂ ι) := fun t => Submodule.span ℂ (eXY '' (SC t : Set (Fin N)))
  have hA_anti : Antitone A := by
    intro a b hab
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    simp only [Finset.mem_coe, SA, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := hp.monotone hab
    omega
  have hB_anti : Antitone B := by
    intro a b hab
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    simp only [Finset.mem_coe, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := hj.monotone hab
    omega
  have hC_mono : Monotone C := by
    intro a b hab
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    simp only [Finset.mem_coe, SC, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have := hq.monotone hab
    omega
  have hA_dim : ∀ t, Module.finrank ℂ (A t) = Module.finrank ℂ (EuclideanSpace ℂ ι) + 1 - p t := by
    intro t
    rw [hE_dim, finrank_span_orthonormal_image eX (SA t)]
    have := hp_bd t
    rw [card_filter_ge_fin (by omega)]
    omega
  have hB_dim : ∀ s, Module.finrank ℂ (B s) = Module.finrank ℂ (EuclideanSpace ℂ ι) + 1 - j s := by
    intro s
    rw [hE_dim, finrank_span_orthonormal_image eY (SB s)]
    have := hj_bd s
    rw [card_filter_ge_fin (by omega)]
    omega
  have hC_dim : ∀ t, Module.finrank ℂ (C t) = q t := by
    intro t
    rw [finrank_span_orthonormal_image eXY (SC t)]
    have := hq_bd t
    rw [card_filter_le_fin (by omega)]
    omega
  obtain ⟨W, hW_dim, hWA, hWB, hWC⟩ :=
    exists_subspace_flag m p q j σ A B C hp hq hj
      (fun t => by rw [hE_dim]; exact hp_bd t)
      (fun t => by rw [hE_dim]; exact hq_bd t)
      (fun s => by rw [hE_dim]; exact hj_bd s)
      hshift hA_anti hB_anti hC_mono hA_dim hB_dim hC_dim
  obtain ⟨uA', huA'_orth, huA'W, huA'F⟩ :=
    exists_orthonormal_mem_flag W m (fun t => A t.rev) (fun t => by
      have h := hWA t.rev
      have hrev := Fin.val_rev t
      have ht := t.isLt
      omega)
  let uA : Fin m → EuclideanSpace ℂ ι := fun t => uA' t.rev
  have huA_orth : Orthonormal ℂ uA := huA'_orth.comp Fin.rev Fin.rev_injective
  have huAW : ∀ t, uA t ∈ W := fun t => huA'W t.rev
  have huAF : ∀ t, uA t ∈ A t := fun t => by simpa [uA, Fin.rev_rev] using huA'F t.rev
  obtain ⟨uB', huB'_orth, huB'W, huB'F⟩ :=
    exists_orthonormal_mem_flag W m (fun s => B s.rev) (fun s => by
      have h := hWB s.rev
      have hrev := Fin.val_rev s
      have hs := s.isLt
      omega)
  let uB : Fin m → EuclideanSpace ℂ ι := fun s => uB' s.rev
  have huB_orth : Orthonormal ℂ uB := huB'_orth.comp Fin.rev Fin.rev_injective
  have huBW : ∀ s, uB s ∈ W := fun s => huB'W s.rev
  have huBF : ∀ s, uB s ∈ B s := fun s => by simpa [uB, Fin.rev_rev] using huB'F s.rev
  obtain ⟨uC, huC_orth, huCW, huCF⟩ := exists_orthonormal_mem_flag W m C hWC
  have hC_bound : ∀ t : Fin m,
      hXY.eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩ ≤
        Complex.re (inner ℂ (uC t) (Matrix.toEuclideanLin (X + Y) (uC t))) := by
    intro t
    rw [hermitian_rayleigh_eq hXY (uC t)]
    have hnorm : ‖uC t‖ ^ 2 = 1 := by rw [huC_orth.1 t]; norm_num
    have hsum1 : ∑ k : Fin N, ‖eXY.repr (uC t) k‖ ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_repr eXY (uC t), hnorm]
    calc hXY.eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩
        = hXY.eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩ *
            ∑ k : Fin N, ‖eXY.repr (uC t) k‖ ^ 2 := by rw [hsum1, mul_one]
      _ = ∑ k : Fin N, hXY.eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩ *
            ‖eXY.repr (uC t) k‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin N, hXY.eigenvalues₀ k * ‖eXY.repr (uC t) k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k ∈ SC t
          · have hle : k ≤ ⟨q t - 1, by have := hq_bd t; omega⟩ := by
              simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Fin.le_def.mpr hk
            exact mul_le_mul_of_nonneg_right (hXY.eigenvalues₀_antitone hle) (sq_nonneg _)
          · have h0 : eXY.repr (uC t) k = 0 :=
              repr_eq_zero_of_mem_span_image eXY (SC t : Set (Fin N)) (huCF t)
                (by simpa using hk)
            simp [h0]
  have hA_bound : ∀ t : Fin m,
      Complex.re (inner ℂ (uA t) (Matrix.toEuclideanLin X (uA t))) ≤
        hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ := by
    intro t
    rw [hermitian_rayleigh_eq hX (uA t)]
    have hnorm : ‖uA t‖ ^ 2 = 1 := by rw [huA_orth.1 t]; norm_num
    have hsum1 : ∑ k : Fin N, ‖eX.repr (uA t) k‖ ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_repr eX (uA t), hnorm]
    calc ∑ k : Fin N, hX.eigenvalues₀ k * ‖eX.repr (uA t) k‖ ^ 2
        ≤ ∑ k : Fin N, hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ *
            ‖eX.repr (uA t) k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k ∈ SA t
          · have hle : ⟨p t - 1, by have := hp_bd t; omega⟩ ≤ k := by
              simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Fin.le_def.mpr hk
            exact mul_le_mul_of_nonneg_right (hX.eigenvalues₀_antitone hle) (sq_nonneg _)
          · have h0 : eX.repr (uA t) k = 0 :=
              repr_eq_zero_of_mem_span_image eX (SA t : Set (Fin N)) (huAF t)
                (by simpa using hk)
            simp [h0]
      _ = hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ *
            ∑ k : Fin N, ‖eX.repr (uA t) k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ := by rw [hsum1, mul_one]
  have hB_bound : ∀ s : Fin m,
      Complex.re (inner ℂ (uB s) (Matrix.toEuclideanLin Y (uB s))) ≤
        hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ := by
    intro s
    rw [hermitian_rayleigh_eq hY (uB s)]
    have hnorm : ‖uB s‖ ^ 2 = 1 := by rw [huB_orth.1 s]; norm_num
    have hsum1 : ∑ k : Fin N, ‖eY.repr (uB s) k‖ ^ 2 = 1 := by
      rw [← norm_sq_eq_sum_repr eY (uB s), hnorm]
    calc ∑ k : Fin N, hY.eigenvalues₀ k * ‖eY.repr (uB s) k‖ ^ 2
        ≤ ∑ k : Fin N, hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ *
            ‖eY.repr (uB s) k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k ∈ SB s
          · have hle : ⟨j s - 1, by have := hj_bd s; omega⟩ ≤ k := by
              simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Fin.le_def.mpr hk
            exact mul_le_mul_of_nonneg_right (hY.eigenvalues₀_antitone hle) (sq_nonneg _)
          · have h0 : eY.repr (uB s) k = 0 :=
              repr_eq_zero_of_mem_span_image eY (SB s : Set (Fin N)) (huBF s)
                (by simpa using hk)
            simp [h0]
      _ = hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ *
            ∑ k : Fin N, ‖eY.repr (uB s) k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ := by rw [hsum1, mul_one]
  have htrX := sum_inner_eq_of_orthonormal hW_dim (Matrix.toEuclideanLin X) huC_orth huCW huA_orth huAW
  have htrY := sum_inner_eq_of_orthonormal hW_dim (Matrix.toEuclideanLin Y) huC_orth huCW huB_orth huBW
  have htr_add :
      ∑ t : Fin m, Complex.re (inner ℂ (uC t) (Matrix.toEuclideanLin (X + Y) (uC t))) =
        ∑ t : Fin m, Complex.re (inner ℂ (uA t) (Matrix.toEuclideanLin X (uA t))) +
          ∑ s : Fin m, Complex.re (inner ℂ (uB s) (Matrix.toEuclideanLin Y (uB s))) := by
    have h1 : ∑ t : Fin m, inner ℂ (uC t) (Matrix.toEuclideanLin (X + Y) (uC t)) =
        (∑ t : Fin m, inner ℂ (uA t) (Matrix.toEuclideanLin X (uA t))) +
          (∑ s : Fin m, inner ℂ (uB s) (Matrix.toEuclideanLin Y (uB s))) := by
      rw [← htrX, ← htrY, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_add, LinearMap.add_apply, inner_add_right]
    have hre := congrArg Complex.re h1
    simpa [map_sum, Complex.add_re] using hre
  calc ∑ t : Fin m, hXY.eigenvalues₀ ⟨q t - 1, by have := hq_bd t; omega⟩
      ≤ ∑ t : Fin m, Complex.re (inner ℂ (uC t) (Matrix.toEuclideanLin (X + Y) (uC t))) :=
        Finset.sum_le_sum fun t _ => hC_bound t
    _ = ∑ t : Fin m, Complex.re (inner ℂ (uA t) (Matrix.toEuclideanLin X (uA t))) +
          ∑ s : Fin m, Complex.re (inner ℂ (uB s) (Matrix.toEuclideanLin Y (uB s))) := htr_add
    _ ≤ ∑ t : Fin m, hX.eigenvalues₀ ⟨p t - 1, by have := hp_bd t; omega⟩ +
          ∑ s : Fin m, hY.eigenvalues₀ ⟨j s - 1, by have := hj_bd s; omega⟩ :=
        add_le_add (Finset.sum_le_sum fun t _ => hA_bound t)
          (Finset.sum_le_sum fun s _ => hB_bound s)

end HermitianTrace

section HermitianDilation

private lemma multiset_sort_eq_of_perm_pairwise {s : Multiset ℝ} {l : List ℝ}
    (hperm : (l : Multiset ℝ) = s) (hp : l.Pairwise (· ≥ ·)) :
    s.sort (· ≥ ·) = l := by
  have h1 : (s.sort (· ≥ ·)).Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hperm]
  exact h1.eq_of_pairwise' (Multiset.pairwise_sort s (· ≥ ·)) hp

private lemma sv_eq_abs_eigenvalues_sort {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (i : ℕ) :
    OMA.S_mo_50576.sv M i =
      ((Finset.univ.val.map (fun k => |hM.eigenvalues k|)).sort (· ≥ ·)).getD (i - 1) 0 := by
  unfold OMA.S_mo_50576.sv
  congr 2
  let hMM := Matrix.isHermitian_conjTranspose_mul_self M
  have hchar : (Mᴴ * M).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (((hM.eigenvalues k ^ 2 : ℝ) : ℂ))) := by
    have hMM_eq : Mᴴ * M = M * M := by rw [hM.eq]
    rw [hMM_eq]
    have hspec := hM.spectral_theorem
    let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    have hM_eq : M = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hM2 : M * M = U * (D * D) * star U := by
      calc M * M = (U * D * star U) * (U * D * star U) := by rw [hM_eq]
        _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hD2 : D * D = Matrix.diagonal (fun k => ((hM.eigenvalues k ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      simp [sq, Complex.ofReal_mul]
    rw [hM2, hD2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : (Mᴴ * M).charpoly.roots =
      Multiset.map (fun k : Fin n => ((hM.eigenvalues k ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _
  have hre : Multiset.map hMM.eigenvalues Finset.univ.val =
      Multiset.map (fun k : Fin n => hM.eigenvalues k ^ 2) Finset.univ.val := by
    have h1 := congrArg (Multiset.map RCLike.re) (hMM.roots_charpoly_eq_eigenvalues.symm.trans hroots)
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at h1
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h1
  have hsqrt := congrArg (Multiset.map Real.sqrt) hre
  simpa [Multiset.map_map, Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt

private lemma sv_antitone {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    OMA.S_mo_50576.sv M b ≤ OMA.S_mo_50576.sv M a := by
  unfold OMA.S_mo_50576.sv
  let s := Finset.univ.val.map (fun k : Fin n =>
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues k))
  let L := s.sort (· ≥ ·)
  have hlen : L.length = n := by simp [L, s]
  have hp : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort s (· ≥ ·)
  have hget : ∀ k (hk : k < L.length), L.getD k 0 = L[k] := fun k hk => List.getD_eq_getElem _ _ hk
  rw [hget (b - 1) (by omega), hget (a - 1) (by omega)]
  by_cases heq : a = b
  · subst heq; exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp (a - 1) (b - 1) (by omega) (by omega) (by omega)

private lemma sv_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) :
    0 ≤ OMA.S_mo_50576.sv M i := by
  unfold OMA.S_mo_50576.sv
  let s := Finset.univ.val.map (fun k : Fin n =>
    Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues k))
  let L := s.sort (· ≥ ·)
  by_cases hlt : i - 1 < L.length
  · rw [List.getD_eq_getElem _ _ hlt]
    have hmem : L[i - 1] ∈ L := List.getElem_mem hlt
    rw [Multiset.mem_sort] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨k, _, hk⟩
    rw [← hk]
    exact Real.sqrt_nonneg _
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

private abbrev DilIdx (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

private def dil {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (DilIdx n) (DilIdx n) ℂ :=
  Matrix.fromBlocks M 0 0 (Matrix.fromBlocks (-M) 0 0 0)

private lemma dil_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (dil M).IsHermitian := by
  unfold Matrix.IsHermitian dil
  simp [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, hM.eq]

private lemma dil_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    dil (A + B) = dil A + dil B := by
  simp [dil, Matrix.fromBlocks_add, add_comm]

private lemma card_dilIdx (n : ℕ) : Fintype.card (DilIdx n) = 3 * n := by
  simp [DilIdx]
  omega

private lemma multiset_map_add_neg_eq_abs {n : ℕ} (f : Fin n → ℝ) :
    Finset.univ.val.map f + Finset.univ.val.map (fun k => -f k) =
      Finset.univ.val.map (fun k => |f k|) + Finset.univ.val.map (fun k => -|f k|) := by
  have hpt : ∀ x : ℝ, ({x, -x} : Multiset ℝ) = {|x|, -|x|} := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, neg_neg, Multiset.pair_comm]
  have hsum : ∀ s : Multiset (Fin n),
      s.map f + s.map (fun k => -f k) =
        s.map (fun k => |f k|) + s.map (fun k => -|f k|) := by
    intro s
    refine Multiset.induction_on s (by simp) fun a s ih => ?_
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
    have h1 : -f a ::ₘ (f a ::ₘ (s.map f + s.map (fun k => -f k))) =
        ({f a, -f a} : Multiset ℝ) + (s.map f + s.map (fun k => -f k)) := by
      rw [Multiset.cons_swap]
      simp [Multiset.insert_eq_cons]
    have h2 : -|f a| ::ₘ (|f a| ::ₘ (s.map (fun k => |f k|) + s.map (fun k => -|f k|))) =
        ({|f a|, -|f a|} : Multiset ℝ) +
          (s.map (fun k => |f k|) + s.map (fun k => -|f k|)) := by
      rw [Multiset.cons_swap]
      simp [Multiset.insert_eq_cons]
    rw [h1, h2, hpt (f a), ih]
  exact hsum Finset.univ.val

private lemma dil_eigenvalues₀_list {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    let L := (Finset.univ.val.map (fun k => |hM.eigenvalues k|)).sort (· ≥ ·)
    List.ofFn (dil_isHermitian hM).eigenvalues₀ =
      L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg := by
  intro L
  let hD := dil_isHermitian hM
  rw [← hD.sort_roots_charpoly_eq_eigenvalues₀]
  have hchar_neg : (-M).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (((-hM.eigenvalues k : ℝ) : ℂ))) := by
    have hspec := hM.spectral_theorem
    let U : Matrix (Fin n) (Fin n) ℂ := hM.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
    have hM_eq : -M = U * (-D) * star U := by
      have h1 : M = U * D * star U := by simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
      rw [h1]; simp
    have hnegD : -D = Matrix.diagonal (fun k => ((-hM.eigenvalues k : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    rw [hM_eq, hnegD, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hchar_zero : (0 : Matrix (Fin n) (Fin n) ℂ).charpoly =
      ∏ _k : Fin n, (Polynomial.X - Polynomial.C (0 : ℂ)) := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => (0 : ℂ)) := by
      ext i j; simp
    rw [h0, Matrix.charpoly_diagonal]
  have hchar_dil : (dil M).charpoly =
      M.charpoly * ((-M).charpoly * (0 : Matrix (Fin n) (Fin n) ℂ).charpoly) := by
    simp only [dil, Matrix.charpoly_fromBlocks_zero₁₂]
  have hneM : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hneNeg : (-M).charpoly ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  have hneZero : (0 : Matrix (Fin n) (Fin n) ℂ).charpoly ≠ 0 := (Matrix.charpoly_monic 0).ne_zero
  have hroots_dil : (dil M).charpoly.roots =
      M.charpoly.roots + ((-M).charpoly.roots + (0 : Matrix (Fin n) (Fin n) ℂ).charpoly.roots) := by
    rw [hchar_dil, Polynomial.roots_mul (mul_ne_zero hneM (mul_ne_zero hneNeg hneZero)),
      Polynomial.roots_mul (mul_ne_zero hneNeg hneZero)]
  have hroots_neg : (-M).charpoly.roots =
      Multiset.map (fun k : Fin n => ((-hM.eigenvalues k : ℝ) : ℂ)) Finset.univ.val := by
    rw [hchar_neg, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _
  have hroots_zero : (0 : Matrix (Fin n) (Fin n) ℂ).charpoly.roots =
      Multiset.replicate n (0 : ℂ) := by
    rw [hchar_zero, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_const',
        Finset.card_val, Finset.card_univ, Fintype.card_fin]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have hmult : ((L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg : List ℝ) : Multiset ℝ) =
      (dil M).charpoly.roots.map RCLike.re := by
    rw [hroots_dil, Multiset.map_add, Multiset.map_add, hM.roots_charpoly_eq_eigenvalues,
      hroots_neg, hroots_zero]
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, Multiset.map_replicate,
      ← Multiset.coe_add]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.zero_re]
    have hL_coe : (L : Multiset ℝ) = Finset.univ.val.map (fun k => |hM.eigenvalues k|) :=
      Multiset.sort_eq _ _
    have hLrev : ((L.reverse.map Neg.neg : List ℝ) : Multiset ℝ) =
        Finset.univ.val.map (fun k => -|hM.eigenvalues k|) := by
      rw [← Multiset.map_coe, Multiset.coe_reverse, hL_coe, Multiset.map_map]
      rfl
    have hrep : ((List.replicate n (0 : ℝ) : List ℝ) : Multiset ℝ) = Multiset.replicate n 0 := rfl
    rw [hL_coe, hLrev, hrep]
    have habs := multiset_map_add_neg_eq_abs hM.eigenvalues
    calc Finset.univ.val.map (fun k => |hM.eigenvalues k|) + Multiset.replicate n 0 +
          Finset.univ.val.map (fun k => -|hM.eigenvalues k|)
        = (Finset.univ.val.map (fun k => |hM.eigenvalues k|) +
            Finset.univ.val.map (fun k => -|hM.eigenvalues k|)) + Multiset.replicate n 0 := by ac_rfl
      _ = (Finset.univ.val.map hM.eigenvalues + Finset.univ.val.map (fun k => -hM.eigenvalues k)) +
            Multiset.replicate n 0 := by rw [← habs]
      _ = Finset.univ.val.map hM.eigenvalues +
            (Finset.univ.val.map (fun x => -hM.eigenvalues x) + Multiset.replicate n 0) :=
          add_assoc _ _ _
  have hL_nonneg : ∀ x ∈ L, (0 : ℝ) ≤ x := by
    intro x hx
    rw [Multiset.mem_sort] at hx
    rcases Multiset.mem_map.mp hx with ⟨k, _, hk⟩
    rw [← hk]; exact abs_nonneg _
  have hL_pair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
  have hLrev_pair : (L.reverse.map Neg.neg).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    refine hL_pair.imp ?_
    intro a b hab
    exact neg_le_neg hab
  have hrep_pair : (List.replicate n (0 : ℝ)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_replicate]
    exact Or.inr le_rfl
  have hpair : (L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, hLrev_pair, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hL_pair, hrep_pair, ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at hb
      rw [hb.2]
      exact hL_nonneg a ha
    · intro a ha b hb
      rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
      have hy0 : 0 ≤ y := hL_nonneg y (List.mem_reverse.mp hy)
      rcases List.mem_append.mp ha with ha1 | ha2
      · have ha0 : 0 ≤ a := hL_nonneg a ha1
        linarith
      · rw [List.mem_replicate] at ha2
        rw [ha2.2]
        linarith
  exact multiset_sort_eq_of_perm_pairwise hmult hpair

private lemma dil_eigenvalues₀_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    (dil_isHermitian hM).eigenvalues₀ ⟨r - 1, by rw [card_dilIdx]; omega⟩ =
      OMA.S_mo_50576.sv M r := by
  let L := (Finset.univ.val.map (fun k => |hM.eigenvalues k|)).sort (· ≥ ·)
  have hL_len : L.length = n := by simp [L]
  have hlist := dil_eigenvalues₀_list hM
  have hlt : r - 1 < (List.ofFn (dil_isHermitian hM).eigenvalues₀).length := by
    rw [List.length_ofFn, card_dilIdx]; omega
  have hget := congrArg (fun l : List ℝ => l.getD (r - 1) 0) hlist
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hget
  have hlt2 : r - 1 < (L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg).length := by
    simp [hL_len]; omega
  rw [List.getD_eq_getElem _ _ hlt2, List.getElem_append_left (by simp [hL_len]; omega),
    List.getElem_append_left (by omega)] at hget
  rw [sv_eq_abs_eigenvalues_sort hM r, List.getD_eq_getElem _ _ (show r - 1 < L.length by omega)]
  exact hget

private lemma dil_eigenvalues₀_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    (dil_isHermitian hM).eigenvalues₀ ⟨n + r - 1, by rw [card_dilIdx]; omega⟩ = 0 := by
  let L := (Finset.univ.val.map (fun k => |hM.eigenvalues k|)).sort (· ≥ ·)
  have hL_len : L.length = n := by simp [L]
  have hlist := dil_eigenvalues₀_list hM
  have hlt : n + r - 1 < (List.ofFn (dil_isHermitian hM).eigenvalues₀).length := by
    rw [List.length_ofFn, card_dilIdx]; omega
  have hget := congrArg (fun l : List ℝ => l.getD (n + r - 1) 0) hlist
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hget
  have hlt2 : n + r - 1 < (L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg).length := by
    simp [hL_len]; omega
  rw [List.getD_eq_getElem _ _ hlt2, List.getElem_append_left (by simp [hL_len]; omega),
    List.getElem_append_right (by omega), List.getElem_replicate] at hget
  exact hget

private lemma dil_eigenvalues₀_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n) :
    (dil_isHermitian hM).eigenvalues₀ ⟨3 * n - r, by rw [card_dilIdx]; omega⟩ =
      -OMA.S_mo_50576.sv M r := by
  let L := (Finset.univ.val.map (fun k => |hM.eigenvalues k|)).sort (· ≥ ·)
  have hL_len : L.length = n := by simp [L]
  have hlist := dil_eigenvalues₀_list hM
  have hlt : 3 * n - r < (List.ofFn (dil_isHermitian hM).eigenvalues₀).length := by
    rw [List.length_ofFn, card_dilIdx]; omega
  have hget := congrArg (fun l : List ℝ => l.getD (3 * n - r) 0) hlist
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hget
  have hlt2 : 3 * n - r < (L ++ List.replicate n (0 : ℝ) ++ L.reverse.map Neg.neg).length := by
    simp [hL_len]; omega
  rw [List.getD_eq_getElem _ _ hlt2, List.getElem_append_right (by simp [hL_len]; omega),
    List.getElem_map, List.getElem_reverse] at hget
  rw [sv_eq_abs_eigenvalues_sort hM r, List.getD_eq_getElem _ _ (show r - 1 < L.length by omega)]
  simp only [List.length_append, List.length_replicate] at hget
  have hidx : L.length - 1 - (3 * n - r - (L.length + n)) = r - 1 := by omega
  simpa [hidx] using hget

end HermitianDilation

section MainAssembly

private lemma strictMono_add_sub_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    {a b : Fin m} (hab : a ≤ b) :
    f a + (b.val - a.val) ≤ f b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; omega
  | succ d ih =>
    have hb_pos : 0 < b.val := by omega
    let b' : Fin m := ⟨b.val - 1, by have := b.isLt; omega⟩
    have hab' : a ≤ b' := Fin.le_def.mpr (by dsimp [b']; omega)
    have hprev := ih hab' (by dsimp [b']; omega)
    have hlt : b' < b := Fin.lt_def.mpr (by dsimp [b']; omega)
    have hstep := hf hlt
    dsimp [b'] at hprev hstep
    omega

private lemma strictMono_add_one_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    (h1 : ∀ s, 1 ≤ f s) (s : Fin m) :
    s.val + 1 ≤ f s := by
  have h0 : (⟨0, Nat.pos_of_ne_zero (by have := s.isLt; omega)⟩ : Fin m) ≤ s :=
    Fin.le_def.mpr (Nat.zero_le _)
  have h := strictMono_add_sub_le hf h0
  have hf0 := h1 ⟨0, Nat.pos_of_ne_zero (by have := s.isLt; omega)⟩
  dsimp at h
  omega

private theorem mo_50576_main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.IsHermitian →
      ∀ (m : ℕ) (I J : Fin m → ℕ), StrictMono I → StrictMono J →
        (∀ s, 1 ≤ I s ∧ I s ≤ n) → (∀ s, 1 ≤ J s ∧ J s ≤ n) →
        (∀ s : Fin m, I s + J s ≤ (s.val + 1) + n) →
        ∑ s : Fin m, max (OMA.S_mo_50576.sv (A + B) (I s + J s - (s.val + 1)))
            (OMA.S_mo_50576.sv A (I s + J s - (s.val + 1))) ≤
          ∑ s : Fin m, min (OMA.S_mo_50576.sv (A + B) (I s)) (OMA.S_mo_50576.sv A (I s)) +
            ∑ s : Fin m, OMA.S_mo_50576.sv B (J s) := by
  classical
  intro n A B hA hB m I J hI hJ hI_bd hJ_bd hIJ
  let k : Fin m → ℕ := fun s => I s + J s - (s.val + 1)
  have hJ_ge : ∀ s : Fin m, s.val + 1 ≤ J s := fun s =>
    strictMono_add_one_le hJ (fun r => (hJ_bd r).1) s
  have hk_ge : ∀ s : Fin m, I s ≤ k s := by
    intro s; have := hJ_ge s; dsimp [k]; omega
  have hk_bd : ∀ s : Fin m, 1 ≤ k s ∧ k s ≤ n := by
    intro s; have := hI_bd s; have := hJ_ge s; have := hIJ s; dsimp [k]; omega
  have hk_mono : StrictMono k := by
    intro a b hab
    have hIlt := hI hab
    have hJstep := strictMono_add_sub_le hJ (le_of_lt hab)
    have hJa := hJ_ge a
    have hJb := hJ_ge b
    dsimp [k]
    omega
  let isPos : Fin m → Prop := fun s => OMA.S_mo_50576.sv A (I s) < OMA.S_mo_50576.sv (A + B) (k s)
  let isNeg : Fin m → Prop := fun s => OMA.S_mo_50576.sv (A + B) (I s) < OMA.S_mo_50576.sv A (k s)
  have hdisj : ∀ s : Fin m, ¬ (isPos s ∧ isNeg s) := by
    intro s ⟨hp, hn⟩
    have h1 := sv_antitone A (hI_bd s).1 (hk_ge s) (hk_bd s).2
    have h2 := sv_antitone (A + B) (hI_bd s).1 (hk_ge s) (hk_bd s).2
    linarith
  let P : Fin m → ℕ := fun s =>
    if isPos s then I s else if isNeg s then 3 * n + 1 - k s else n + I s
  let Q : Fin m → ℕ := fun s =>
    if isPos s then k s else if isNeg s then 3 * n + 1 - I s else n + k s
  have hP_bd : ∀ s, 1 ≤ P s ∧ P s ≤ 3 * n := by
    intro s; have := hI_bd s; have := hk_bd s
    dsimp [P]; split_ifs <;> omega
  have hQ_bd : ∀ s, 1 ≤ Q s ∧ Q s ≤ 3 * n := by
    intro s; have := hI_bd s; have := hk_bd s
    dsimp [Q]; split_ifs <;> omega
  have hPQ_shift : ∀ s : Fin m, Q s + s.val + 1 = P s + J s := by
    intro s
    have h1 := hI_bd s; have h2 := hk_bd s; have h3 := hJ_ge s
    dsimp [k] at h2
    dsimp [P, Q, k]; split_ifs <;> omega
  have hP_inj : Function.Injective P := by
    intro a b hab
    have haI := hI_bd a; have hbI := hI_bd b
    have hak := hk_bd a; have hbk := hk_bd b
    dsimp [P] at hab
    by_cases hpa : isPos a <;> by_cases hpb : isPos b
    · rw [if_pos hpa, if_pos hpb] at hab; exact hI.injective hab
    · rw [if_pos hpa, if_neg hpb] at hab; split_ifs at hab <;> omega
    · rw [if_neg hpa, if_pos hpb] at hab; split_ifs at hab <;> omega
    · rw [if_neg hpa, if_neg hpb] at hab
      by_cases hna : isNeg a <;> by_cases hnb : isNeg b
      · rw [if_pos hna, if_pos hnb] at hab
        exact hk_mono.injective (by omega)
      · rw [if_pos hna, if_neg hnb] at hab; omega
      · rw [if_neg hna, if_pos hnb] at hab; omega
      · rw [if_neg hna, if_neg hnb] at hab
        exact hI.injective (by omega)
  have hPQ_lt : ∀ a b : Fin m, P a < P b → Q a < Q b := by
    intro a b hlt
    have haI := hI_bd a; have hbI := hI_bd b
    have hak := hk_bd a; have hbk := hk_bd b
    dsimp [P, Q] at hlt ⊢
    by_cases hpa : isPos a <;> by_cases hpb : isPos b
    · rw [if_pos hpa, if_pos hpb] at hlt ⊢
      exact hk_mono (hI.lt_iff_lt.mp hlt)
    · rw [if_pos hpa, if_neg hpb] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
    · rw [if_neg hpa, if_pos hpb] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
    · rw [if_neg hpa, if_neg hpb] at hlt ⊢
      by_cases hna : isNeg a <;> by_cases hnb : isNeg b
      · rw [if_pos hna, if_pos hnb] at hlt ⊢
        have hba : k b < k a := by omega
        have hIba : I b < I a := hI (hk_mono.lt_iff_lt.mp hba)
        omega
      · rw [if_pos hna, if_neg hnb] at hlt ⊢; omega
      · rw [if_neg hna, if_pos hnb] at hlt ⊢; omega
      · rw [if_neg hna, if_neg hnb] at hlt ⊢
        have hIab : I a < I b := by omega
        have hkab : k a < k b := hk_mono (hI.lt_iff_lt.mp hIab)
        omega
  let L : List (Fin m) := (List.finRange m).mergeSort (fun a b => decide (P a ≤ P b))
  have hL_perm : L.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hL_len : L.length = m := by rw [hL_perm.length_eq, List.length_finRange]
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (List.nodup_finRange m)
  have hL_pair : L.Pairwise (fun a b => P a ≤ P b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (P a ≤ P b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (P a) (P b))
      (List.finRange m)
    exact h.imp (fun {a b} hab => of_decide_eq_true hab)
  let σ_fun : Fin m → Fin m := fun t => L[t.val]'(by omega)
  have hσ_inj : Function.Injective σ_fun := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hab)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hp_mono : StrictMono (fun t => P (σ t)) := by
    intro a b hab
    have hle : P (σ a) ≤ P (σ b) :=
      List.pairwise_iff_getElem.mp hL_pair a.val b.val (by omega) (by omega) hab
    have hne : P (σ a) ≠ P (σ b) := fun heq => hab.ne (σ.injective (hP_inj heq))
    dsimp only; omega
  have hq_mono : StrictMono (fun t => Q (σ t)) := fun a b hab => hPQ_lt _ _ (hp_mono hab)
  have hDA : (dil A).IsHermitian := dil_isHermitian hA
  have hDB : (dil B).IsHermitian := dil_isHermitian hB
  have hDAB : (dil (A + B)).IsHermitian := dil_isHermitian (hA.add hB)
  have hcard : Fintype.card (DilIdx n) = 3 * n := card_dilIdx n
  have hTF := permuted_thompson_freede_hermitian hDA hDB
    (fun t => P (σ t)) (fun t => Q (σ t)) J σ hp_mono hq_mono hJ
    (fun t => by rw [hcard]; exact hP_bd (σ t))
    (fun t => by rw [hcard]; exact hQ_bd (σ t))
    (fun s => by rw [hcard]; have := hJ_bd s; omega)
    (fun t => hPQ_shift (σ t))
  have hsum_Q :
      ∑ t : Fin m, (hDA.add hDB).eigenvalues₀ ⟨Q (σ t) - 1, by rw [hcard]; have := hQ_bd (σ t); omega⟩ =
        ∑ s : Fin m, hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ := by
    have hadd_eq : dil A + dil B = dil (A + B) := (dil_add A B).symm
    have hrew : ∀ (x : Fin (Fintype.card (DilIdx n))),
        (hDA.add hDB).eigenvalues₀ x = hDAB.eigenvalues₀ x := by
      intro x
      have hchar : (dil A + dil B).charpoly = (dil (A + B)).charpoly := by rw [hadd_eq]
      have hlist : List.ofFn (hDA.add hDB).eigenvalues₀ = List.ofFn hDAB.eigenvalues₀ := by
        rw [← (hDA.add hDB).sort_roots_charpoly_eq_eigenvalues₀,
          ← hDAB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
      exact congrFun (List.ofFn_injective hlist) x
    simp_rw [hrew]
    exact Equiv.sum_comp σ (fun s => hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩)
  have hsum_P :
      ∑ t : Fin m, hDA.eigenvalues₀ ⟨P (σ t) - 1, by rw [hcard]; have := hP_bd (σ t); omega⟩ =
        ∑ s : Fin m, hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ :=
    Equiv.sum_comp σ (fun s => hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩)
  have hsum_J :
      ∑ s : Fin m, hDB.eigenvalues₀ ⟨J s - 1, by rw [hcard]; have := hJ_bd s; omega⟩ =
        ∑ s : Fin m, OMA.S_mo_50576.sv B (J s) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    exact dil_eigenvalues₀_pos hB (hJ_bd s).1 (hJ_bd s).2
  rw [hsum_Q, hsum_P, hsum_J] at hTF
  have hterm : ∀ s : Fin m,
      max (OMA.S_mo_50576.sv (A + B) (k s)) (OMA.S_mo_50576.sv A (k s)) -
        min (OMA.S_mo_50576.sv (A + B) (I s)) (OMA.S_mo_50576.sv A (I s)) ≤
      hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ -
        hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ := by
    intro s
    have hA_anti_s := sv_antitone A (hI_bd s).1 (hk_ge s) (hk_bd s).2
    have hAB_anti_s := sv_antitone (A + B) (hI_bd s).1 (hk_ge s) (hk_bd s).2
    by_cases hp : isPos s
    · have hQeq : Q s = k s := by simp [Q, hp]
      have hPeq : P s = I s := by simp [P, hp]
      have h1 : hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ =
          OMA.S_mo_50576.sv (A + B) (k s) := by
        simpa [hQeq] using dil_eigenvalues₀_pos (hA.add hB) (hk_bd s).1 (hk_bd s).2
      have h2 : hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ =
          OMA.S_mo_50576.sv A (I s) := by
        simpa [hPeq] using dil_eigenvalues₀_pos hA (hI_bd s).1 (hI_bd s).2
      rw [h1, h2]
      have hmax : max (OMA.S_mo_50576.sv (A + B) (k s)) (OMA.S_mo_50576.sv A (k s)) =
          OMA.S_mo_50576.sv (A + B) (k s) := max_eq_left (by linarith)
      have hmin : min (OMA.S_mo_50576.sv (A + B) (I s)) (OMA.S_mo_50576.sv A (I s)) =
          OMA.S_mo_50576.sv A (I s) := min_eq_right (by linarith)
      rw [hmax, hmin]
    · by_cases hn : isNeg s
      · have hQeq : Q s - 1 = 3 * n - I s := by
          have := hI_bd s; simp only [Q, if_neg hp, if_pos hn]; omega
        have hPeq : P s - 1 = 3 * n - k s := by
          have := hk_bd s; simp only [P, if_neg hp, if_pos hn]; omega
        have h1 : hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ =
            -OMA.S_mo_50576.sv (A + B) (I s) := by
          have hfin : (⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ : Fin (Fintype.card (DilIdx n))) =
              ⟨3 * n - I s, by rw [hcard]; have := hI_bd s; omega⟩ := Fin.ext hQeq
          rw [hfin]
          exact dil_eigenvalues₀_neg (hA.add hB) (hI_bd s).1 (hI_bd s).2
        have h2 : hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ =
            -OMA.S_mo_50576.sv A (k s) := by
          have hfin : (⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ : Fin (Fintype.card (DilIdx n))) =
              ⟨3 * n - k s, by rw [hcard]; have := hk_bd s; omega⟩ := Fin.ext hPeq
          rw [hfin]
          exact dil_eigenvalues₀_neg hA (hk_bd s).1 (hk_bd s).2
        rw [h1, h2]
        have hmax : max (OMA.S_mo_50576.sv (A + B) (k s)) (OMA.S_mo_50576.sv A (k s)) =
            OMA.S_mo_50576.sv A (k s) := max_eq_right (by linarith)
        have hmin : min (OMA.S_mo_50576.sv (A + B) (I s)) (OMA.S_mo_50576.sv A (I s)) =
            OMA.S_mo_50576.sv (A + B) (I s) := min_eq_left (by linarith)
        rw [hmax, hmin]; linarith
      · have hQeq : Q s - 1 = n + k s - 1 := by simp only [Q, if_neg hp, if_neg hn]
        have hPeq : P s - 1 = n + I s - 1 := by simp only [P, if_neg hp, if_neg hn]
        have h1 : hDAB.eigenvalues₀ ⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ = 0 := by
          have hfin : (⟨Q s - 1, by rw [hcard]; have := hQ_bd s; omega⟩ : Fin (Fintype.card (DilIdx n))) =
              ⟨n + k s - 1, by rw [hcard]; have := hk_bd s; omega⟩ := Fin.ext hQeq
          rw [hfin]
          exact dil_eigenvalues₀_zero (hA.add hB) (hk_bd s).1 (hk_bd s).2
        have h2 : hDA.eigenvalues₀ ⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ = 0 := by
          have hfin : (⟨P s - 1, by rw [hcard]; have := hP_bd s; omega⟩ : Fin (Fintype.card (DilIdx n))) =
              ⟨n + I s - 1, by rw [hcard]; have := hI_bd s; omega⟩ := Fin.ext hPeq
          rw [hfin]
          exact dil_eigenvalues₀_zero hA (hI_bd s).1 (hI_bd s).2
        rw [h1, h2, sub_zero]
        have hp' : OMA.S_mo_50576.sv (A + B) (k s) ≤ OMA.S_mo_50576.sv A (I s) := not_lt.mp hp
        have hn' : OMA.S_mo_50576.sv A (k s) ≤ OMA.S_mo_50576.sv (A + B) (I s) := not_lt.mp hn
        have hle : max (OMA.S_mo_50576.sv (A + B) (k s)) (OMA.S_mo_50576.sv A (k s)) ≤
            min (OMA.S_mo_50576.sv (A + B) (I s)) (OMA.S_mo_50576.sv A (I s)) := by
          exact max_le (le_min hAB_anti_s hp') (le_min hn' hA_anti_s)
        linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun s _ => hterm s
  simp only [Finset.sum_sub_distrib] at hsum_le
  linarith

end MainAssembly

end MO50576

theorem OMA.solution : type_of% @OMA.S_mo_50576.main :=
  MO50576.mo_50576_main

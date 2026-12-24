import OMAStatements.S_arxiv_2305_11268
import Mathlib

open OMA.S_arxiv_2305_11268

private lemma derived_normal {G : Type} [Group G] (n : ℕ) : (derived (G := G) n).Normal := by
  induction n with
  | zero => unfold derived; infer_instance
  | succ k ih =>
    have := ih
    unfold derived
    infer_instance

private lemma derived_antitone_step {G : Type} [Group G] (n : ℕ) :
    derived (G := G) (n + 1) ≤ derived (G := G) n := by
  have := derived_normal (G := G) n
  change ⁅derived (G := G) n, derived (G := G) n⁆ ≤ derived (G := G) n
  exact Subgroup.commutator_le_left (derived (G := G) n) (derived (G := G) n)

private lemma derived_map_le {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (derived (G := G) n).map f ≤ derived (G := H) n := by
  induction n with
  | zero => simp [derived]
  | succ k ih =>
    unfold derived
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_11268.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    refine ⟨derived_normal, derived_antitone_step, ?_, ?_, ?_⟩
    · intro m n hmn
      induction hmn with
      | refl => exact le_refl _
      | step _ ih => exact (derived_antitone_step _).trans ih
    · intro e n
      apply le_antisymm
      · exact derived_map_le e.toMonoidHom n
      · intro x hx
        have h := derived_map_le e.symm.toMonoidHom n ⟨x, hx, rfl⟩
        exact ⟨e.symm x, h, e.apply_symm_apply x⟩
    · intro H _ f n
      exact derived_map_le f n
  · intro G _
    unfold derived
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact mul_comm y x
  · intro K _ V _ _ _ g B L hdim hsym hnd hiso hLdim
    let φ : V →ₗ[K] Module.Dual K L :=
      { toFun := fun v => (B v).comp L.subtype
        map_add' := fun v₁ v₂ => by ext w; simp
        map_smul' := fun c v => by ext w; simp }
    let ψ : V →ₗ[K] Module.Dual K V := B
    have hψ_inj : Function.Injective ψ := by
      rw [LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
      intro x hx
      exact hnd x fun y => by
        have := congrArg (fun f => f y) (LinearMap.mem_ker.mp hx)
        simpa [ψ] using this
    have hφ_surj : Function.Surjective φ := by
      have hcomp : φ = (Submodule.dualRestrict L).comp ψ := rfl
      rw [hcomp]
      have hψ_surj : Function.Surjective ψ := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ψ
        have hker : Module.finrank K (LinearMap.ker ψ) = 0 := by
          rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot]
        have hdual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
          Subspace.dual_finrank_eq
        exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
      have hres_surj : Function.Surjective (Submodule.dualRestrict L) := by
        obtain ⟨M, hM⟩ := Submodule.exists_isCompl L
        intro f
        refine ⟨f.comp (Submodule.projectionOnto L M hM), ?_⟩
        ext ⟨x, hx⟩
        change f ((Submodule.projectionOnto L M hM) (⟨x, hx⟩ : L)) = f ⟨x, hx⟩
        rw [Submodule.projectionOnto_apply_left hM ⟨x, hx⟩]
      exact hres_surj.comp hψ_surj
    have hL_le_ker : L ≤ LinearMap.ker φ := by
      intro x hx
      rw [LinearMap.mem_ker]
      ext ⟨y, hy⟩
      exact hiso x hx y hy
    have hker_dim : Module.finrank K (LinearMap.ker φ) = g := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq] at hrk
      omega
    have hL_eq_ker : L = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hL_le_ker (by omega)
    refine ⟨?_, ?_⟩
    · intro v
      have hmem : v ∈ L ↔ v ∈ LinearMap.ker φ :=
        ⟨fun hv => hL_le_ker hv, fun hv => (le_of_eq hL_eq_ker.symm) hv⟩
      rw [hmem, LinearMap.mem_ker]
      constructor
      · intro h; ext ⟨w, hw⟩; exact h w hw
      · intro h w hw; simpa [φ] using congrArg (fun f => f ⟨w, hw⟩) h
    · intro P hP
      have hinf : P ⊓ L = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hxP, hxL⟩
        by_contra hne
        exact hP x hxP hne (hiso x hxL x hxL)
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq P L
      rw [hinf, finrank_bot, add_zero] at hsup
      have hle : Module.finrank K (P ⊔ L : Submodule K V) ≤ Module.finrank K V :=
        Submodule.finrank_le _
      omega
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      change ∑ i : Fin g, _ = ∑ i : Fin g, _
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro x hx
      funext k
      have hk : k.val < 2 * g := k.isLt
      let i : Fin g := ⟨k.val / 2, by omega⟩
      by_cases heven : k.val % 2 = 0
      · let y : Fin (2 * g) → ℝ := fun j => if j.val = 2 * i.val + 1 then 1 else 0
        have hy := hx y
        change ∑ j : Fin g, _ = 0 at hy
        rw [Finset.sum_eq_single i] at hy
        · have hkeq : k = ⟨2 * i.val, by omega⟩ := by ext; dsimp [i]; omega
          simp only [y, show 2 * i.val ≠ 2 * i.val + 1 by omega, ↓reduceIte, mul_one, mul_zero,
            add_zero] at hy
          rw [hkeq]; exact hy
        · intro j _ hji
          have h1 : 2 * j.val + 1 ≠ 2 * i.val + 1 := by
            intro heq; apply hji; ext; omega
          have h2 : 2 * j.val ≠ 2 * i.val + 1 := by omega
          simp only [y, h1, h2, ↓reduceIte, mul_zero, add_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · let y : Fin (2 * g) → ℝ := fun j => if j.val = 2 * i.val then 1 else 0
        have hy := hx y
        change ∑ j : Fin g, _ = 0 at hy
        rw [Finset.sum_eq_single i] at hy
        · have hkeq : k = ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp [i]; omega
          simp only [y, show 2 * i.val + 1 ≠ 2 * i.val by omega, ↓reduceIte, mul_one, mul_zero,
            zero_add] at hy
          rw [hkeq]; exact hy
        · intro j _ hji
          have h1 : 2 * j.val ≠ 2 * i.val := by
            intro heq; apply hji; ext; omega
          have h2 : 2 * j.val + 1 ≠ 2 * i.val := by omega
          simp only [y, h1, h2, ↓reduceIte, mul_zero, add_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    · let f : (Fin g → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
        { toFun := fun c k => if h : k.val % 2 = 0 then c ⟨k.val / 2, by omega⟩ else 0
          map_add' := fun c₁ c₂ => by
            funext k; by_cases h : k.val % 2 = 0 <;> simp [h]
          map_smul' := fun r c => by
            funext k; by_cases h : k.val % 2 = 0 <;> simp [h] }
      have hf_inj : Function.Injective f := by
        intro c₁ c₂ hc
        funext i
        have hi := congrFun hc ⟨2 * i.val, by omega⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, show (2 * i.val) % 2 = 0 by omega,
          ↓reduceDIte, show (2 * i.val) / 2 = i.val by omega] at hi
        exact hi
      refine ⟨LinearMap.range f, ?_, ?_⟩
      · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
        change ∑ i : Fin g, _ = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [f]
      · rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_fin_fun]

import OMAStatements.S_mo_300372
import Mathlib

open OMA.S_mo_300372

private lemma continuous_of_closed_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (F : X → Y) (hG : IsClosed (funcGraph F)) : Continuous F := by
  rw [continuous_iff_isClosed]
  intro S hS
  have heq : F ⁻¹' S = Prod.fst '' (funcGraph F ∩ (Set.univ ×ˢ S)) := by
    ext x
    constructor
    · intro hx; exact ⟨(x, F x), ⟨rfl, ⟨trivial, hx⟩⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hb, ⟨_, hS'⟩⟩, rfl⟩
      change F a ∈ S
      rwa [← hb]
  rw [heq]
  have hclosed : IsClosed (funcGraph F ∩ (Set.univ ×ˢ S)) :=
    hG.inter (isClosed_univ.prod hS)
  exact isClosedMap_fst_of_compactSpace _ hclosed

theorem OMA.solution : type_of% @OMA.S_mo_300372.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ _ F hF
    exact isClosed_eq continuous_snd (hF.comp continuous_fst)
  · intro X Y _ _ _ F hG
    exact continuous_of_closed_graph F hG
  · intro X Y _ _ _ _ F
    exact ⟨continuous_of_closed_graph F, fun hF => isClosed_eq continuous_snd (hF.comp continuous_fst)⟩
  · intro X Y _ _ _ _ _ F hG hbij
    have hcont : Continuous F := continuous_of_closed_graph F hG
    let e : X ≃ Y := Equiv.ofBijective F hbij
    exact ⟨hcont.homeoOfEquivCompactToT2 (f := e), fun _ => rfl⟩
  · intro X Y Z _ _ _ _ _ _ F G hF hG
    have hcF := continuous_of_closed_graph F hF
    have hcG := continuous_of_closed_graph G hG
    exact isClosed_eq continuous_snd ((hcG.comp hcF).comp continuous_fst)
  · intro C D _ _ _ _ _ F hG hbij
    have hhomeo : ∀ d, ∃ h : C d ≃ₜ D d, ∀ x, h x = F d x := fun d =>
      ⟨(continuous_of_closed_graph (F d) (hG d)).homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (F d) (hbij d)), fun _ => rfl⟩
    choose hd hdeq using hhomeo
    refine ⟨{
      toFun := fun p => ⟨p.1, hd p.1 p.2⟩
      invFun := fun p => ⟨p.1, (hd p.1).symm p.2⟩
      left_inv := fun ⟨d, x⟩ => by simp
      right_inv := fun ⟨d, y⟩ => by simp
      continuous_toFun := continuous_sigma fun d => (continuous_sigmaMk (i := d)).comp (hd d).continuous
      continuous_invFun := continuous_sigma fun d => (continuous_sigmaMk (i := d)).comp (hd d).continuous_symm
    }, fun d x => by
      change Sigma.mk d (hd d x) = Sigma.mk d (F d x)
      rw [hdeq d x]⟩
  · intro X Y _ _ _ _ _ _ _ F
    have hbij : Function.Bijective F :=
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y =>
        let ⟨x⟩ := ‹Nonempty X›; ⟨x, Subsingleton.elim _ _⟩⟩
    exact ⟨isClosed_eq continuous_snd ((continuous_of_const fun x y => Subsingleton.elim _ _).comp continuous_fst), hbij⟩
  · constructor
    · have heq : funcGraph recipZero =
          ({p : ℝ × ℝ | p.1 * p.2 = 1} ∪ {(0, 0)}) := by
        ext ⟨x, y⟩
        simp only [funcGraph, recipZero, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
          Prod.mk.injEq]
        by_cases hx : x = 0
        · subst hx; simp
        · simp only [hx, ↓reduceIte, false_and, or_false]
          constructor
          · intro hy; rw [hy, mul_inv_cancel₀ hx]
          · intro hxy
            exact (eq_inv_of_mul_eq_one_right hxy)
      rw [heq]
      exact (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).union isClosed_singleton
    · intro hcont
      have h0 : Filter.Tendsto recipZero (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
        simpa [recipZero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      have hsub : ∀ n : ℕ, recipZero ((n + 1 : ℝ)⁻¹) = (n + 1 : ℝ) := fun n => by
        have hne : ((n + 1 : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
        simp [recipZero, hne]
      have hseq : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) Filter.atTop (nhds (0 : ℝ)) := by
        have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop := by
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        exact tendsto_inv_atTop_zero.comp hnat
      have hlim : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℝ))) Filter.atTop (nhds (0 : ℝ)) :=
        (h0.comp hseq).congr fun n => hsub n
      have hgt : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (n + 1 : ℝ) :=
        Filter.Eventually.of_forall fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hgt
      linarith

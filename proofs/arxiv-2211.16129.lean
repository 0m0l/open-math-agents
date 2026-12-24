import OMAStatements.S_arxiv_2211_16129
import Mathlib

namespace OMA_H_S
open Module LinearMap

lemma pull {K A C : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup C] [Module K C]
    (D : C →ₗ[K] C →ₗ[K] K) (q : A →ₗ[K] C) (hq : Function.Surjective q) :
    finrank K (range (D.compl₁₂ q q)) = finrank K (range D) := by
  have h : D.compl₁₂ q q = q.dualMap ∘ₗ D ∘ₗ q := by
    ext a b; rfl
  rw [h, range_comp, range_comp_of_range_eq_top _ (range_eq_top.2 hq)]
  exact (Submodule.equivMapOfInjective _
    (dualMap_injective_of_surjective hq) _).finrank_eq.symm

lemma drop {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : V →ₗ[K] V →ₗ[K] K) (hB : B.IsAlt) (x : V) (hx : B x ≠ 0) :
    finrank K (range (B.compl₁₂ (ker (B x)).subtype (ker (B x)).subtype)) + 2
      = finrank K (range B) := by
  set H := ker (B x) with hH
  set C := B.compl₁₂ H.subtype H.subtype with hC
  have hxH : x ∈ H := by rw [hH, mem_ker]; exact hB x
  have hker : (ker C).map H.subtype = ker B ⊔ Submodule.span K {x} := by
    apply le_antisymm
    · rintro _ ⟨h, hh, rfl⟩
      have h0 : ker (B x) ≤ ker (B h.1) := by
        intro z hz
        have := LinearMap.congr_fun (mem_ker.1 hh) ⟨z, hz⟩
        simpa [hC] using this
      have hm : B h.1 ∈ Submodule.span K (Set.range fun _ : Unit => B x) := by
        apply mem_span_of_iInf_ker_le_ker
        simpa using h0
      rw [Set.range_const, Submodule.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm
      rw [Submodule.mem_sup]
      refine ⟨h.1 - c • x, ?_, c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x),
        by simp⟩
      rw [mem_ker, map_sub, map_smul, hc, sub_self]
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
      constructor
      · intro z hz
        rw [mem_ker] at hz
        have : z ∈ H := by
          rw [hH, mem_ker, ← hB.neg, hz]; simp
        refine ⟨⟨z, this⟩, ?_, rfl⟩
        refine mem_ker.2 (LinearMap.ext fun w => ?_)
        simp [hC, hz]
      · refine ⟨⟨x, hxH⟩, ?_, rfl⟩
        refine mem_ker.2 (LinearMap.ext fun w => ?_)
        have := w.2
        simpa [hC, hH] using this
  have hxk : x ∉ ker B := fun h => hx (mem_ker.1 h)
  have h1 : finrank K (ker C) = finrank K (ker B) + 1 := by
    rw [← Submodule.finrank_map_subtype_eq H (ker C), hker, Submodule.finrank_sup_span_singleton hxk]
  have h2 : finrank K H + 1 = finrank K V := Module.Dual.finrank_ker_add_one_of_ne_zero hx
  have h3 := finrank_range_add_finrank_ker C
  have h4 := finrank_range_add_finrank_ker B
  omega

lemma ev {K : Type*} [Field K] (n : ℕ) : ∀ (V : Type _) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K), B.IsAlt → finrank K (range B) = n →
      Even n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hB hn
    by_cases h : B = 0
    · subst h
      rw [range_zero, finrank_bot] at hn
      subst hn; exact Even.zero
    obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (LinearMap.ext hc)
    have h2 := drop B hB x hx
    have := ih (n - 2) (by omega) (ker (B x))
      (B.compl₁₂ (ker (B x)).subtype (ker (B x)).subtype) (fun a => hB a.1) (by omega)
    have e : n = (n - 2) + 2 := by omega
    rw [e]; exact this.add even_two

end OMA_H_S

open OMA.S_arxiv_2211_16129 OMA_H_S Module LinearMap in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_16129.main := by
  intro K _ V _ _ _ σ V₁ V₆ U₇ hV h1 h16 h6 h67 h7 hvan hrad hrank e heU he
  obtain ⟨v, hvV, hv0⟩ : ∃ v ∈ V₁, v ≠ 0 := by
    apply (Submodule.ne_bot_iff _).1
    intro h; rw [h, finrank_bot] at h1; omega
  have hV1 : V₁ = Submodule.span K {v} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hv0, h1]
  set B := contract σ e with hBd
  have hB : B.IsAlt := fun x =>
    σ.map_eq_zero_of_eq ![e, x, x] (i := 1) (j := 2) rfl (by decide)
  have hsw : ∀ a b c : V, σ ![a, b, c] = -σ ![b, a, c] := fun a b c => by
    have h := σ.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
    have heq : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
      ext i; fin_cases i <;> rfl
    rw [heq] at h
    exact by rw [h, neg_neg]
  have hU : U₇ = V₆ ⊔ Submodule.span K {e} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]; exact ⟨h67, heU⟩
    · rw [Submodule.finrank_sup_span_singleton he, h6, h7]
  have hBv : B v ≠ 0 := by
    intro h
    apply he
    refine hrad v hvV hv0 e fun y => ?_
    have := LinearMap.congr_fun h y
    change σ ![e, v, y] = 0 at this
    rw [hsw, this, neg_zero]
  have hPm : ∀ x, x ∈ perpSubmodule σ V₁ U₇ ↔ B v x = 0 := by
    intro x
    constructor
    · intro hx
      change σ ![e, v, x] = 0
      rw [hsw, hx v hvV e heU, neg_zero]
    · intro hx v₁ hv₁ u hu
      change σ ![e, v, x] = 0 at hx
      have h0 : contract σ v e x = 0 := by
        change σ ![v, e, x] = 0
        rw [hsw, hx, neg_zero]
      have hu0 : contract σ v u x = 0 := by
        rw [hU, Submodule.mem_sup] at hu
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, smul_zero, add_zero]
        exact hvan v hvV a ha x
      rw [hV1, Submodule.mem_span_singleton] at hv₁
      obtain ⟨c, rfl⟩ := hv₁
      change contract σ (c • v) u x = 0
      have : contract σ (c • v) u x = c * contract σ v u x := by
        change σ ![c • v, u, x] = c * σ ![v, u, x]
        have h := σ.map_update_smul ![v, u, x] 0 c v
        have hu' : ∀ z : V, Function.update ![v, u, x] 0 z = ![z, u, x] := fun z => by
          ext i; fin_cases i <;> rfl
        rw [hu', hu'] at h
        exact h
      rw [this, hu0, mul_zero]
  have hP : perpSubmodule σ V₁ U₇ = ker (B v) := by
    ext x; rw [hPm, mem_ker]
  have hd : ∀ (W L : Submodule K V) (hL : ∀ u ∈ L, ∀ w ∈ W, B u w = 0 ∧ B w u = 0),
      finrank K (range (descendForm B W L hL)) = finrank K (range (B.compl₁₂ W.subtype W.subtype)) := by
    intro W L hL
    rw [← pull (descendForm B W L hL) (L.comap W.subtype).mkQ (Submodule.mkQ_surjective _)]
    rfl
  unfold sigmaL sigmaPrime
  rw [hd, hd, pull B (⊤ : Submodule K V).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩), hP]
  have a := drop B hB v hBv
  have b := ev _ V B hB rfl
  have c : 4 < finrank K (range B) := by
    refine hrank e fun h => he (h16 h)
  rw [Nat.even_iff] at b
  omega

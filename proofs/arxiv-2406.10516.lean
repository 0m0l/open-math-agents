import OMAStatements.S_arxiv_2406_10516
import Mathlib

open OMA.S_arxiv_2406_10516
open scoped TensorProduct

private lemma forgetful_inj {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    {grA : ℕ → Submodule ℚ A} {grB : ℕ → Submodule ℚ B} {d : ℕ}
    (π : ForgetfulData grA grB d) : Function.Injective π.pull := by
  intro a₁ a₂ h
  have h1 := congrArg (fun b => π.push (b * π.psi)) h
  rw [π.hsection, π.hsection] at h1
  exact smul_right_injective A π.hcoeff h1

private lemma forgetful_witness {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    {grA : ℕ → Submodule ℚ A} {grB : ℕ → Submodule ℚ B} {d : ℕ}
    (π : ForgetfulData grA grB d)
    (hB_mul : ∀ i j a b, a ∈ grB i → b ∈ grB j → a * b ∈ grB (i + j))
    {k : ℕ} (hk : k ≤ d) {β : A} (hβ : β ∈ grA k) (hβne : β ≠ 0)
    (hpair : ∀ γ ∈ grA (d - k), β * γ = 0) :
    π.pull β ∈ grB k ∧ π.pull β ≠ 0 ∧ ∀ δ ∈ grB (d + 2 - k), π.pull β * δ = 0 := by
  have hmem : π.pull β ∈ grB k := π.hpull_deg k β hβ
  have hne : π.pull β ≠ 0 := by
    intro h0
    apply hβne
    exact forgetful_inj π (by rw [h0, map_zero])
  refine ⟨hmem, hne, ?_⟩
  intro δ hδ
  have hdeg_prod : π.pull β * δ ∈ grB (d + 2) := by
    have := hB_mul k (d + 2 - k) (π.pull β) δ hmem hδ
    have heq : k + (d + 2 - k) = d + 2 := by omega
    rwa [heq] at this
  apply π.hsocle_inj _ hdeg_prod
  rw [π.hproj]
  have hdeg_push : π.push δ ∈ grA (d - k) := by
    have heq : d + 2 - k = (d - k) + 2 := by omega
    rw [heq] at hδ
    exact π.hpush_deg (d - k) δ hδ
  exact hpair _ hdeg_push

private lemma forgetful_not_gor {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    {grA : ℕ → Submodule ℚ A} {grB : ℕ → Submodule ℚ B} {d : ℕ}
    (π : ForgetfulData grA grB d)
    (hB_mul : ∀ i j a b, a ∈ grB i → b ∈ grB j → a * b ∈ grB (i + j))
    (hng : ¬ IsGorenstein grA d) : ¬ IsGorenstein grB (d + 2) := by
  intro hgB
  apply hng
  intro k hk β hβ hpair
  by_contra hβne
  obtain ⟨hmem, hne, hpd⟩ := forgetful_witness π hB_mul hk hβ hβne hpair
  exact hne (hgB k (by omega) (π.pull β) hmem hpd)

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10516.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: socles (nonzero linear map between 1-dim ℚ-spaces is bijective)
    intro A B _ _ _ _ U V f hU hV ⟨u₀, hu₀⟩
    haveI : FiniteDimensional ℚ U := Module.finite_of_finrank_pos (by omega)
    haveI : FiniteDimensional ℚ V := Module.finite_of_finrank_pos (by omega)
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot]
      have hker_ne : LinearMap.ker f ≠ ⊤ := by
        intro ht
        have : u₀ ∈ LinearMap.ker f := by rw [ht]; trivial
        exact hu₀ this
      have hlt : Module.finrank ℚ (LinearMap.ker f) < Module.finrank ℚ (⊤ : Submodule ℚ U) :=
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hker_ne)
      rw [finrank_top, hU] at hlt
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top]
      have hrg : Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ U :=
        LinearMap.finrank_range_of_inj hinj
      rw [hU, ← hV] at hrg
      exact Submodule.eq_top_of_finrank_eq hrg
    exact ⟨hinj, hsurj⟩
  · -- Part 2: lem:increasemarkings
    intro A B _ _ _ _ grA grB d π _hA_mul hB_mul
    refine ⟨forgetful_inj π, ?_, forgetful_not_gor π hB_mul⟩
    intro k hk β hβ hβne hpair
    exact forgetful_witness π hB_mul hk hβ hβne hpair
  · -- Part 3: lem:increasegenus
    intro A A₁ E C _ _ _ _ _ _ _ _ grA grA₁ grC d π hA₁_mul hA₁_vanish ψE s
      φ_pull φ_push pr1_push hφ_push_deg hφ_proj hself hpr1_one hpr1_psi hkunneth hngA hgC
    apply hngA
    intro k hk β hβ hpair
    by_contra hβne
    obtain ⟨hα_mem, hα_ne, hα_pair⟩ := forgetful_witness π hA₁_mul hk hβ hβne hpair
    set α : A₁ := π.pull β
    set w : C := φ_push (α ⊗ₜ[ℚ] (1 : E))
    have hw_mem : w ∈ grC (k + 2) := hφ_push_deg k α hα_mem
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : pr1_push (φ_pull w) = 0 := by rw [hw0, map_zero, map_zero]
      rw [show w = φ_push (α ⊗ₜ[ℚ] (1 : E)) from rfl, hself α, map_add, hpr1_one, zero_add] at h1
      rw [show (α ⊗ₜ[ℚ] (-ψE) : A₁ ⊗[ℚ] E) = -(α ⊗ₜ[ℚ] ψE) from TensorProduct.tmul_neg α ψE,
          map_neg, hpr1_psi] at h1
      have : α = 0 := by
        have h2 := neg_eq_zero.mp h1
        exact smul_right_injective A₁ (by norm_num : (1 / 24 : ℚ) ≠ 0) (by simpa using h2)
      exact hα_ne this
    have hw_pair : ∀ ζ ∈ grC (d + 6 - (k + 2)), w * ζ = 0 := by
      intro ζ hζ
      have hdeg : d + 6 - (k + 2) = d + 4 - k := by omega
      rw [hdeg] at hζ
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hφζ⟩ := hkunneth k hk ζ hζ
      rw [show w = φ_push (α ⊗ₜ[ℚ] (1 : E)) from rfl, hφ_proj, hφζ, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul]
      have h1 : α * γ₁ = 0 := by
        have hmem := hA₁_mul k (d + 4 - k) α γ₁ hα_mem hγ₁
        have heq : k + (d + 4 - k) = d + 4 := by omega
        rw [heq, hA₁_vanish] at hmem
        exact (Submodule.mem_bot ℚ).mp hmem
      have h2 : α * γ₂ = 0 := hα_pair γ₂ hγ₂
      rw [h1, h2, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero, map_zero]
    exact hw_ne (hgC (k + 2) (by omega) w hw_mem hw_pair)
  · -- Part 4: iteration of lem:increasemarkings
    intro R _ _ gr d₀ πs hmul hng0 m
    induction m with
    | zero => simpa using hng0
    | succ m ih =>
      have hstep := forgetful_not_gor (πs m) (hmul (m + 1)) ih
      have heq : d₀ + 2 * (m + 1) = d₀ + 2 * m + 2 := by omega
      rwa [heq]

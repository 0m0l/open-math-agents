import OMAStatements.S_mo_371827

/-!
Proof for MathOverflow 371827: taking `I = range (k ↦ φ (2 * k))` for a pointwise
convergent subsequence `f ∘ φ → g`, any `x` with `f_i(x) ≤ r` on `I` and `f_i(x) ≥ s`
off `I` would satisfy `s ≤ g(x) ≤ r`, contradicting `r < s`.
Credit: @yhay81
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  intro X A hcomp r s hrs f hf
  obtain ⟨φ, g, hφ, hlim⟩ := hcomp f hf
  refine ⟨Set.range (fun k : ℕ => φ (2 * k)), ?_⟩
  rintro ⟨x, hle, hge⟩
  have heven_mono : StrictMono (fun k : ℕ => 2 * k) := fun a b hab => by dsimp only; omega
  have hodd_mono : StrictMono (fun k : ℕ => 2 * k + 1) := fun a b hab => by dsimp only; omega
  have hlim_even : Tendsto (fun k : ℕ => f (φ (2 * k)) x) atTop (𝓝 (g x)) :=
    (hlim x).comp heven_mono.tendsto_atTop
  have hlim_odd : Tendsto (fun k : ℕ => f (φ (2 * k + 1)) x) atTop (𝓝 (g x)) :=
    (hlim x).comp hodd_mono.tendsto_atTop
  have hg_le : g x ≤ r :=
    le_of_tendsto hlim_even (Eventually.of_forall fun k => hle (φ (2 * k)) ⟨k, rfl⟩)
  have hg_ge : s ≤ g x :=
    ge_of_tendsto hlim_odd (Eventually.of_forall fun k => hge (φ (2 * k + 1)) (by
      rintro ⟨m, hm⟩
      have h2 : 2 * m = 2 * k + 1 := hφ.injective hm
      omega))
  linarith

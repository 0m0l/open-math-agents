import OMAStatements.S_arxiv_2408_05489
import Mathlib

open OMA.S_arxiv_2408_05489 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_05489.main := by
  intro X Y G _ _ A K f hgen hsurj hf
  let S : Subgroup G :=
    { carrier := {g : G | ∃ σ ∈ K.inner, ∀ y : X, σ (f y) = f (g • y)}
      mul_mem' := by
        rintro a b ⟨σ, hσ, h1⟩ ⟨τ, hτ, h2⟩
        refine ⟨σ * τ, K.inner.mul_mem hσ hτ, fun y => ?_⟩
        rw [Equiv.Perm.mul_apply, h2, h1, mul_smul]
      one_mem' := ⟨1, K.inner.one_mem, fun y => by simp⟩
      inv_mem' := by
        rintro a ⟨σ, hσ, h1⟩
        refine ⟨σ⁻¹, K.inner.inv_mem hσ, fun y => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, h1, smul_inv_smul] }
  have hS : ∀ g : G, ∃ σ : K.inner, ∀ y : X, σ.val (f y) = f (g • y) := by
    intro g
    have hle : Subgroup.closure (Set.range A.element) ≤ S := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨K.translation (f x), Subgroup.subset_closure ⟨f x, rfl⟩, fun y => (hf x y).symm⟩
    have hg : g ∈ S := hle (hgen ▸ Subgroup.mem_top g)
    obtain ⟨σ, hσ, h⟩ := hg
    exact ⟨⟨σ, hσ⟩, h⟩
  have uniq : ∀ σ τ : K.inner, (∀ y, σ.val (f y) = τ.val (f y)) → σ = τ := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact h x
  choose σ hσ using hS
  let ρ : G →* K.inner :=
    { toFun := σ
      map_one' := uniq _ _ (fun y => by rw [hσ]; simp)
      map_mul' := fun a b => uniq _ _ (fun y => by
        rw [hσ, Subgroup.coe_mul, Equiv.Perm.mul_apply, hσ, hσ, mul_smul]) }
  refine ⟨⟨ρ, ⟨fun x => uniq _ _ (fun y => ?_), fun g x => hσ g x⟩, ?_⟩, ?_⟩
  · show (σ (A.element x)).val (f y) = K.op (f x) (f y)
    rw [hσ, hf]
  · rintro ρ' ⟨_, h2⟩
    ext g : 1
    apply uniq
    intro y
    rw [h2]
    exact (hσ g y).symm
  · intro ρ' h1
    have key : ∀ τ ∈ K.inner, ∃ g, (ρ' g).val = τ := by
      intro τ hτ
      unfold Kei.inner at hτ
      induction hτ using Subgroup.closure_induction with
      | mem τ hm =>
        obtain ⟨y, rfl⟩ := hm
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨A.element x, by rw [h1]; rfl⟩
      | one => exact ⟨1, by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨g, hg⟩ := ha
        obtain ⟨h, hh⟩ := hb
        exact ⟨g * h, by simp [hg, hh]⟩
      | inv a _ ha =>
        obtain ⟨g, hg⟩ := ha
        exact ⟨g⁻¹, by simp [hg]⟩
    rintro ⟨τ, hτ⟩
    obtain ⟨g, hg⟩ := key τ hτ
    exact ⟨g, Subtype.ext hg⟩

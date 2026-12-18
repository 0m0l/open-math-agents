import OMAStatements.S_arxiv_2606_26802
import Mathlib

private lemma leastPos {n r : ℕ} (u : Fin n → Fin r) (hu : Function.Surjective u) : ∃ f : Fin r → Fin n, (∀ a, u (f a) = a) ∧ ∀ a i, u i = a → f a ≤ i := by
  classical
  let s (a : Fin r) := Finset.univ.filter (fun i => u i = a)
  have hn (a) : (s a).Nonempty := by
    obtain ⟨i, hi⟩ := hu a
    exact ⟨i, by simpa [s]⟩
  refine ⟨fun a => (s a).min' (hn a), fun a => ?_, fun a i hi => ?_⟩
  · simpa [s] using Finset.min'_mem (s a) (hn a)
  · exact Finset.min'_le _ _ (by simpa [s])

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  classical
  intro r d u hu nd
  obtain ⟨f, hf, hl⟩ := leastPos u hu
  let s := Finset.univ.image f
  have hc : s.card = r := by simp [s, Finset.card_image_of_injective _ (Function.LeftInverse.injective hf)]
  let g := s.orderEmbOfFin hc
  have fg (a) : f (u (g a)) = g a := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hc a)
    change f (u (g a)) = g a
    change f x = g a at hx
    rw [← hx, hf]
  have inj : Function.Injective (fun a => u (g a)) := by
    intro a b h
    apply g.injective
    grind
  let e := Equiv.ofBijective _ ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  have he (a) : e a = u (g a) := rfl
  refine ⟨e.symm, ⟨⟨g, g.strictMono, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro a
    exact e.symm_apply_apply a
  · intro a i h
    have hh : u i = e a := (e.symm_apply_eq.mp h)
    rw [← fg a]
    exact hl _ _ hh
  · intro i j h
    exact fun q => nd i j h (e.symm.injective q)
  · rintro p ⟨⟨k, hk, hv, hm⟩, _⟩
    have eqk (a) : k a = f (u (k a)) := by
      apply le_antisymm _ (hl _ _ rfl)
      apply hm
      simpa [Function.comp_def, hf] using hv a
    have kg : k = g := Finset.orderEmbOfFin_unique hc (fun a => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (eqk a).symm⟩) hk
    subst k
    ext x
    have h := hv (e.symm x)
    change p (e (e.symm x)) = e.symm x at h
    grind

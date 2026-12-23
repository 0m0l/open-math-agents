import OMAStatements.S_mo_256448
open OMA.S_mo_256448
namespace OMAAux_S_mo_256448

theorem main_aux :
    ∀ (A B : Type) [BooleanAlgebra A] [BooleanAlgebra B] [Nontrivial B]
      (h : BoundedLatticeHom A B) (x y : A) (b : B),
      (∃ g : BoundedLatticeHom A B, g x ≤ g y ∧ ∀ z, symmDiff (h z) (g z) ≤ b) ↔
        x \ y ≠ ⊤ ∧ h (x \ y) ≤ b  := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hs⟩
    have hg0 : g (x \ y) = ⊥ := by
      rw [map_sdiff', sdiff_eq_bot_iff]
      exact hg
    constructor
    · intro ht
      rw [ht, map_top] at hg0
      exact top_ne_bot hg0
    · have := hs (x \ y)
      rw [hg0, symmDiff_bot] at this
      exact this
  · rintro ⟨hne, hle⟩
    have hdis : Disjoint ((Order.PFilter.principal (⊤ : A)) : Set A)
        ((Order.Ideal.principal (x \ y)) : Set A) := by
      rw [Set.disjoint_left]
      intro a ha ha'
      have h1 : ⊤ ≤ a := by simpa using ha
      have h2 : a ≤ x \ y := by simpa using ha'
      exact hne (top_le_iff.mp (le_trans h1 h2))
    obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdis
    have hxy : x \ y ∈ J := hIJ (show x \ y ≤ x \ y from le_refl _)
    have htop : (⊤ : A) ∉ J := by
      intro ht
      exact Set.disjoint_left.mp hFJ (show (⊤ : A) ∈ Order.PFilter.principal (⊤ : A) by simp) ht
    have hsup : ∀ a c : A, a ⊔ c ∈ J ↔ a ∈ J ∧ c ∈ J := fun a c => Order.Ideal.sup_mem_iff
    have hinf : ∀ a c : A, a ⊓ c ∈ J ↔ a ∈ J ∨ c ∈ J := by
      intro a c
      constructor
      · exact fun h => hJ.mem_or_mem h
      · rintro (h | h)
        · exact J.lower inf_le_left h
        · exact J.lower inf_le_right h
    have hbot : (⊥ : A) ∈ J := J.lower bot_le hxy
    classical
    let φ : A → B := fun a => if a ∈ J then ⊥ else b
    have φsup : ∀ a c, φ (a ⊔ c) = φ a ⊔ φ c := by
      intro a c
      by_cases ha : a ∈ J <;> by_cases hc : c ∈ J <;> simp [φ, hsup, ha, hc]
    have φinf : ∀ a c, φ (a ⊓ c) = φ a ⊓ φ c := by
      intro a c
      by_cases ha : a ∈ J <;> by_cases hc : c ∈ J <;> simp [φ, hinf, ha, hc]
    have φle : ∀ a, φ a ≤ b := by
      intro a
      by_cases ha : a ∈ J <;> simp [φ, ha]
    let gf : A → B := fun a => (h a \ b) ⊔ φ a
    have gsup : ∀ a c, gf (a ⊔ c) = gf a ⊔ gf c := by
      intro a c
      simp only [gf, map_sup, φsup, sup_sdiff]
      ac_rfl
    have ginf : ∀ a c, gf (a ⊓ c) = gf a ⊓ gf c := by
      intro a c
      have d : ∀ u v : B, v ≤ b → (u \ b) ⊓ v = ⊥ := fun u v hv =>
        (disjoint_sdiff_self_left.mono_right hv).eq_bot
      simp only [gf, map_inf, φinf]
      rw [inf_sup_left, inf_sup_right, inf_sup_right, d _ _ (φle c),
        inf_comm (φ a) (h c \ b), d _ _ (φle a), sup_bot_eq, bot_sup_eq]
      congr 1
      rw [sdiff_eq, sdiff_eq, sdiff_eq]
      rw [inf_inf_inf_comm, inf_idem]
    have gtop : gf ⊤ = ⊤ := by
      simp [gf, φ, htop]
    have gbot : gf ⊥ = ⊥ := by
      simp [gf, φ, hbot]
    let g : BoundedLatticeHom A B :=
      { toFun := gf, map_sup' := gsup, map_inf' := ginf, map_top' := gtop, map_bot' := gbot }
    refine ⟨g, ?_, ?_⟩
    · rw [← sdiff_eq_bot_iff, ← map_sdiff']
      show (h (x \ y) \ b) ⊔ φ (x \ y) = ⊥
      rw [sdiff_eq_bot_iff.mpr hle]
      simp [φ, hxy]
    · intro z
      show symmDiff (h z) ((h z \ b) ⊔ φ z) ≤ b
      rw [symmDiff_def]
      apply sup_le
      · rw [sdiff_le_iff]
        calc h z ≤ (h z \ b) ⊔ b := le_sdiff_sup
          _ ≤ ((h z \ b) ⊔ φ z) ⊔ b := sup_le_sup_right le_sup_left _
      · rw [sdiff_le_iff]
        exact sup_le (le_trans sdiff_le le_sup_left) (le_trans (φle z) le_sup_right)
end OMAAux_S_mo_256448

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by exact @OMAAux_S_mo_256448.main_aux

import OMAStatements.S_mo_158546

namespace OMA.P_mo_158546

open OMA.S_mo_158546

private lemma cocycle_one {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] {f : G →* MulAut M} {c : G → M}
    (hc : IsCocycle f c) : c 1 = 1 := by
  have h := hc.2 1 1
  simp only [mul_one, map_one, MulAut.one_apply] at h
  have h2 := congrArg (· * (c 1)⁻¹) h
  simpa [mul_assoc] using h2.symm

private lemma cocycle_continuous_twist {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    {f : G →* MulAut M} {c : G → M}
    (hc : IsCocycle f c) (hf : ∀ t : M, Continuous (fun x : G => f x t)) (t : M) :
    Continuous (fun x : G => t⁻¹ * c x * f x t) := by
  have hpair : Continuous (fun x : G => (c x, f x t)) := hc.1.prodMk (hf t)
  have hmul : Continuous (fun p : M × M => t⁻¹ * p.1 * p.2) := continuous_of_discreteTopology
  exact hmul.comp hpair

private lemma cocycle_twist {G M : Type*} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    {f : G →* MulAut M} {c : G → M}
    (hc : IsCocycle f c) (hf : ∀ t : M, Continuous (fun x : G => f x t)) (t : M) :
    IsCocycle f (fun x : G => t⁻¹ * c x * f x t) := by
  refine ⟨cocycle_continuous_twist hc hf t, ?_⟩
  intro x y
  dsimp only
  rw [hc.2 x y]
  simp only [map_mul, map_inv, MulAut.mul_apply, mul_assoc, mul_inv_cancel_left]

end OMA.P_mo_158546

theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi fixed equiv V I hI
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    refine ⟨?_, ?_⟩
    · refine ⟨continuous_of_discreteTopology.comp (hd.1.comp hq.continuous), ?_⟩
      intro x y
      dsimp only
      rw [map_mul, hd.2 (q x) (q y), map_mul, equiv]
    · intro v
      refine ⟨1, ?_⟩
      intro n hn
      have hqn : q n = 1 := (hI v) hn
      dsimp only
      rw [hqn, OMA.P_mo_158546.cocycle_one hd, map_one, map_one, inv_one, mul_one]
  · intro d e hd he
    constructor
    · rintro ⟨t, ht⟩
      have hfixed : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have hqn : q n = 1 := hn
        have h1 := ht n
        rw [hqn, OMA.P_mo_158546.cocycle_one hd, OMA.P_mo_158546.cocycle_one he,
          map_one, mul_one] at h1
        calc a n t = t * (t⁻¹ * a n t) := by group
          _ = t * 1 := by rw [← h1]
          _ = t := mul_one t
      obtain ⟨u, hu⟩ := (fixed t).mpr hfixed
      refine ⟨u, ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := hq.surjective y
      apply hi
      have h1 := ht x
      rw [map_mul, map_mul, map_inv, ← equiv, hu]
      exact h1
    · rintro ⟨u, hu⟩
      refine ⟨ι u, ?_⟩
      intro x
      rw [hu (q x), map_mul, map_mul, map_inv, equiv]
  · intro c hc
    constructor
    · rintro ⟨d, hd, t, ht⟩
      refine ⟨t, ?_⟩
      intro n hn
      have hqn : q n = 1 := hn
      have h1 := ht n
      rw [hqn, OMA.P_mo_158546.cocycle_one hd, map_one] at h1
      calc c n = t * (t⁻¹ * c n * a n t) * (a n t)⁻¹ := by group
        _ = t * 1 * (a n t)⁻¹ := by rw [← h1]
        _ = t * (a n t)⁻¹ := by group
    · rintro ⟨t, ht⟩
      let c' : Γ → A := fun x => t⁻¹ * c x * a x t
      have hc' : OMA.S_mo_158546.IsCocycle a c' := OMA.P_mo_158546.cocycle_twist hc ha t
      have hker : ∀ n ∈ q.ker, c' n = 1 := by
        intro n hn
        dsimp [c']
        rw [ht n hn]
        group
      have hdesc : ∀ x y : Γ, q x = q y → c' x = c' y := by
        intro x y hxy
        have hn : x⁻¹ * y ∈ q.ker := by
          change q (x⁻¹ * y) = 1
          rw [map_mul, map_inv, hxy, inv_mul_cancel]
        have hy : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
        rw [hy, hc'.2 x (x⁻¹ * y), hker _ hn, map_one, mul_one]
      have hinv : ∀ x : Γ, ∀ n ∈ q.ker, a n (c' x) = c' x := by
        intro x n hn
        have hm : x⁻¹ * n * x ∈ q.ker := by
          change q (x⁻¹ * n * x) = 1
          rw [map_mul, map_mul, map_inv, (show q n = 1 from hn), mul_one, inv_mul_cancel]
        have hnx : n * x = x * (x⁻¹ * n * x) := by group
        have h1 : c' (n * x) = a n (c' x) := by
          rw [hc'.2 n x, hker n hn, one_mul]
        have h2 : c' (n * x) = c' x := by
          rw [hnx, hc'.2 x (x⁻¹ * n * x), hker _ hm, map_one, mul_one]
        exact h1.symm.trans h2
      have hex : ∀ y : Q, ∃ u : B, ∀ x : Γ, q x = y → ι u = c' x := by
        intro y
        obtain ⟨x₀, hx₀⟩ := hq.surjective y
        obtain ⟨u, hu⟩ := (fixed (c' x₀)).mpr (hinv x₀)
        refine ⟨u, ?_⟩
        intro x hx
        rw [hu, hdesc x₀ x (hx₀.trans hx.symm)]
      choose d hd_eq using hex
      refine ⟨d, ⟨?_, ?_⟩, t, ?_⟩
      · rw [hq.continuous_iff, continuous_def]
        intro s _
        have hpre : (d ∘ q) ⁻¹' s = c' ⁻¹' (ι '' s) := by
          ext x
          simp only [Set.mem_preimage, Function.comp_apply, Set.mem_image]
          constructor
          · intro h
            exact ⟨d (q x), h, hd_eq (q x) x rfl⟩
          · rintro ⟨u, hu, hu_eq⟩
            have hdu : d (q x) = u := hi ((hd_eq (q x) x rfl).trans hu_eq.symm)
            rwa [hdu]
        rw [hpre]
        exact hc'.1.isOpen_preimage _ (isOpen_discrete _)
      · intro y z
        obtain ⟨x, rfl⟩ := hq.surjective y
        obtain ⟨w, rfl⟩ := hq.surjective z
        apply hi
        rw [map_mul, ← equiv, hd_eq (q x * q w) (x * w) (map_mul q x w),
          hd_eq (q x) x rfl, hd_eq (q w) w rfl, hc'.2 x w]
      · intro x
        exact hd_eq (q x) x rfl

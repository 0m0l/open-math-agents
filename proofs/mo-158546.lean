import OMAStatements.S_mo_158546
import Mathlib

namespace OMA.S_mo_158546

theorem cocycle_one {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
    (a : Γ →* MulAut A) (c : Γ → A) (hc : IsCocycle a c) : c 1 = 1 := by
  have h := hc.2 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h
  exact (mul_eq_left.mp h.symm)

end OMA.S_mo_158546

open OMA.S_mo_158546 in
theorem OMA.solution : type_of% @OMA.S_mo_158546.main := by
  intro Γ Q A B _ _ _ _ _ _ _ _ _ _ q hq a b ha ι hi fixed equiv V I hI
  have hιc : Continuous ι := continuous_of_discreteTopology
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    refine ⟨⟨hιc.comp (hd.1.comp hq.continuous), ?_⟩, ?_⟩
    · intro x y
      simp only [map_mul]
      rw [hd.2, map_mul, equiv]
    · intro v
      refine ⟨1, fun n hn => ?_⟩
      have : q n = 1 := hI v hn
      simp [this, cocycle_one b d hd]
  · intro d e hd he
    constructor
    · rintro ⟨t, ht⟩
      have hfix : ∀ n ∈ q.ker, a n t = t := by
        intro n hn
        have h1 := ht n
        rw [MonoidHom.mem_ker.mp hn, cocycle_one b d hd, cocycle_one b e he] at h1
        simp only [map_one, mul_one] at h1
        have h2 : t⁻¹ * a n t = 1 := h1.symm
        calc a n t = t * (t⁻¹ * a n t) := by group
          _ = t := by rw [h2, mul_one]
      obtain ⟨u, hu⟩ := (fixed t).mpr hfix
      refine ⟨u, fun y => ?_⟩
      obtain ⟨x, rfl⟩ := hq.surjective y
      apply hi
      rw [map_mul, map_mul, map_inv, hu, ← equiv x u, hu]
      exact ht x
    · rintro ⟨u, hu⟩
      refine ⟨ι u, fun x => ?_⟩
      rw [hu (q x), map_mul, map_mul, map_inv, equiv]
  · intro c hc
    constructor
    · rintro ⟨d, hd, t, ht⟩
      refine ⟨t, fun n hn => ?_⟩
      have h1 := ht n
      rw [MonoidHom.mem_ker.mp hn, cocycle_one b d hd, map_one] at h1
      calc c n = t * (t⁻¹ * c n * a n t) * (a n t)⁻¹ := by group
        _ = t * (a n t)⁻¹ := by rw [← h1]; group
    · rintro ⟨t, ht⟩
      set c' : Γ → A := fun x => t⁻¹ * c x * a x t with hc'def
      have hcoc : ∀ x y, c' (x * y) = c' x * a x (c' y) := by
        intro x y
        simp only [hc'def, hc.2, map_mul, MulAut.mul_apply, map_inv]
        group
      have hker : ∀ n ∈ q.ker, c' n = 1 := by
        intro n hn
        simp only [hc'def, ht n hn]
        group
      have hright : ∀ x, ∀ n ∈ q.ker, c' (x * n) = c' x := by
        intro x n hn
        rw [hcoc, hker n hn, map_one, mul_one]
      have hq_eq : ∀ x x', q x = q x' → c' x = c' x' := by
        intro x x' h
        have hn : x⁻¹ * x' ∈ q.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
        have := hright x (x⁻¹ * x') hn
        rw [mul_inv_cancel_left] at this
        exact this.symm
      have hfixc : ∀ x, ∀ n ∈ q.ker, a n (c' x) = c' x := by
        intro x n hn
        have h1 := hcoc n x
        rw [hker n hn, one_mul] at h1
        rw [← h1]
        apply hq_eq
        rw [map_mul, MonoidHom.mem_ker.mp hn, one_mul]
      have hc'cont : Continuous c' := by
        have h1 : Continuous (fun x => (c x, a x t)) := hc.1.prodMk (ha t)
        have h2 : Continuous (fun p : A × A => t⁻¹ * p.1 * p.2) := continuous_of_discreteTopology
        exact h2.comp h1
      let s := Function.surjInv hq.surjective
      have hs : ∀ y, q (s y) = y := Function.surjInv_eq hq.surjective
      let d : Q → B := fun y => Classical.choose ((fixed (c' (s y))).mpr (hfixc (s y)))
      have hd : ∀ y, ι (d y) = c' (s y) := fun y =>
        Classical.choose_spec ((fixed (c' (s y))).mpr (hfixc (s y)))
      have key : ∀ x, ι (d (q x)) = c' x := by
        intro x
        rw [hd]
        exact hq_eq _ _ (hs (q x))
      refine ⟨d, ⟨?_, ?_⟩, t, fun x => key x⟩
      · rw [hq.continuous_iff]
        rw [continuous_discrete_rng]
        intro u
        have : (d ∘ q) ⁻¹' {u} = c' ⁻¹' {ι u} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp]
          rw [← key x]
          exact ⟨fun h => by rw [h], fun h => hi h⟩
        rw [this]
        exact (isOpen_discrete _).preimage hc'cont
      · intro y z
        obtain ⟨x, rfl⟩ := hq.surjective y
        obtain ⟨w, rfl⟩ := hq.surjective z
        apply hi
        rw [← map_mul, key, map_mul, key, ← equiv, key, hcoc]

import OMAStatements.S_mo_339004
import Mathlib

open OMA.S_mo_339004

theorem contract_aux {K : Type*} [Field K] (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
    [∀ n, Module K (V n)]
    (dd : ∀ n, V (n+1) →ₗ[K] V n) (h0 : Function.Surjective (dd 0))
    (h : ∀ n, LinearMap.range (dd (n+1)) = LinearMap.ker (dd n)) :
    ∃ δ : ∀ n, V n →ₗ[K] V (n+1), dd 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, dd (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ dd n = LinearMap.id := by
  have hσ : ∀ n, ∃ σ : V n →ₗ[K] V (n+1), ∀ w ∈ LinearMap.range (dd n), dd n (σ w) = w := by
    intro n
    obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective (dd n).rangeRestrict
      (LinearMap.range_rangeRestrict _)
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨g, fun w hw => ?_⟩
    have h1 := LinearMap.congr_fun hf ⟨w, hw⟩
    have h2 := congrArg Subtype.val h1
    have hg' : g w = f ⟨w, hw⟩ := LinearMap.congr_fun hg ⟨w, hw⟩
    rw [hg']
    simpa [LinearMap.rangeRestrict] using h2
  choose σ hσ using hσ
  let D : ∀ n, V n →ₗ[K] V (n+1) := fun n =>
    Nat.rec (motive := fun n => V n →ₗ[K] V (n+1)) (σ 0)
      (fun k Dk => σ (k+1) ∘ₗ (LinearMap.id - Dk ∘ₗ dd k)) n
  have hD0 : D 0 = σ 0 := rfl
  have hDs : ∀ k, D (k+1) = σ (k+1) ∘ₗ (LinearMap.id - D k ∘ₗ dd k) := fun k => rfl
  have Q : ∀ n, (∀ u ∈ LinearMap.range (dd n), dd n (D n u) = u) →
      ∀ v, dd (n+1) (D (n+1) v) + D n (dd n v) = v := by
    intro n hE v
    have hw : v - D n (dd n v) ∈ LinearMap.range (dd (n+1)) := by
      rw [h]
      have e : dd n (D n (dd n v)) = dd n v := hE _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, map_sub, e, sub_self]
    have h5 := hσ (n+1) _ hw
    have e : (σ (n+1) ∘ₗ (LinearMap.id - D n ∘ₗ dd n)) v
        = σ (n+1) (v - D n (dd n v)) := by simp
    rw [hDs, e, h5]
    abel
  have E : ∀ n, ∀ u ∈ LinearMap.range (dd n), dd n (D n u) = u := by
    intro n
    induction n with
    | zero =>
      intro u _
      rw [hD0]
      exact hσ 0 u (by obtain ⟨x, hx⟩ := h0 u; exact ⟨x, hx⟩)
    | succ k ih =>
      intro u hu
      have q := Q k ih u
      have hk : dd k u = 0 := by
        have : u ∈ LinearMap.ker (dd k) := by rw [← h]; exact hu
        exact this
      rw [hk, map_zero, add_zero] at q
      exact q
  refine ⟨D, ?_, fun n => ?_⟩
  · exact LinearMap.ext fun v => E 0 v (by obtain ⟨x, hx⟩ := h0 v; exact ⟨x, hx⟩)
  · exact LinearMap.ext fun v => by
      have := Q n (E n) v
      simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε hε h0 h1 h2 h3
  refine contract_aux (K := K) (CE K G) d ?_ h3
  intro k
  have := h0 (algebraMap K _ k)
  rw [AlgHom.commutes] at this
  exact ⟨_, this⟩

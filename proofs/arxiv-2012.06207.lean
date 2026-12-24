import OMAStatements.S_arxiv_2012_06207
import Mathlib

namespace OMA_Helpers

theorem chase (R A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Type) [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup D₁] [Module R D₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup C₂] [Module R C₂] [AddCommGroup D₂] [Module R D₂]
    (α₁ : A₁ →ₗ[R] B₁) (β₁ : B₁ →ₗ[R] C₁) (γ₁ : C₁ →ₗ[R] D₁)
    (α₂ : A₂ →ₗ[R] B₂) (β₂ : B₂ →ₗ[R] C₂) (γ₂ : C₂ →ₗ[R] D₂)
    (fA : A₁ →ₗ[R] A₂) (φT : B₁ →ₗ[R] B₂) (φ : C₁ →ₗ[R] C₂) (fD : D₁ →ₗ[R] D₂)
    (e1 : Function.Exact α₁ β₁) (e2 : Function.Exact β₁ γ₁) (s1 : Function.Surjective γ₁)
    (e3 : Function.Exact α₂ β₂) (e4 : Function.Exact β₂ γ₂)
    (c1 : φT.comp α₁ = α₂.comp fA) (c2 : φ.comp β₁ = β₂.comp φT)
    (c3 : fD.comp γ₁ = γ₂.comp φ)
    (hA : Function.Bijective fA) (hD : Function.Bijective fD) (hT : Function.Surjective φT) :
    Function.Exact (β₁.comp (LinearMap.ker φT).subtype) φ ∧ Function.Surjective φ := by
  have c1' : ∀ x, φT (α₁ x) = α₂ (fA x) := fun x => LinearMap.congr_fun c1 x
  have c2' : ∀ x, φ (β₁ x) = β₂ (φT x) := fun x => LinearMap.congr_fun c2 x
  have c3' : ∀ x, fD (γ₁ x) = γ₂ (φ x) := fun x => LinearMap.congr_fun c3 x
  constructor
  · intro c
    constructor
    · intro hc
      have h1 : γ₁ c = 0 := hD.1 (by rw [c3', hc, map_zero, map_zero])
      obtain ⟨b, rfl⟩ := (e2 c).1 h1
      obtain ⟨a2, ha2⟩ := (e3 (φT b)).1 (by rw [← c2', hc])
      obtain ⟨a, rfl⟩ := hA.2 a2
      refine ⟨⟨b - α₁ a, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, c1', ha2, sub_self]
      · change β₁ (b - α₁ a) = β₁ b
        rw [map_sub, (e1 (α₁ a)).2 ⟨a, rfl⟩, sub_zero]
    · rintro ⟨⟨k, hk⟩, rfl⟩
      change φ (β₁ k) = 0
      rw [c2', LinearMap.mem_ker.1 hk, map_zero]
  · intro c
    obtain ⟨d, hd⟩ := hD.2 (γ₂ c)
    obtain ⟨c', rfl⟩ := s1 d
    obtain ⟨b2, hb2⟩ := (e4 (c - φ c')).1 (by rw [map_sub, ← c3', hd, sub_self])
    obtain ⟨b, rfl⟩ := hT b2
    exact ⟨c' + β₁ b, by rw [map_add, c2', hb2]; abel⟩

theorem ext_low (n m : ℕ) (G : ℕ → Type) [∀ j, AddCommGroup (G j)]
    (y : ∀ j : Fin (m - n), G (n + 1 + j.1)) :
    ∃ x : ∀ j : Fin (m + 1), G j.1, (∀ i, i.1 ≤ n → x i = 0) ∧
      ∀ (j : Fin (m - n)) (h : n + 1 + j.1 < m + 1), x ⟨n + 1 + j.1, h⟩ = y j := by
  have key : ∀ i : Fin (m + 1), ∃ z : G i.1, (i.1 ≤ n → z = 0) ∧
      ∀ (j : Fin (m - n)) (h : n + 1 + j.1 = i.1), z = h ▸ y j := by
    rintro ⟨i, hi⟩
    by_cases h : i ≤ n
    · exact ⟨0, fun _ => rfl, fun j hj => by simp only at hj; omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - (n + 1), by omega⟩
      refine ⟨y ⟨k, by omega⟩, fun h' => absurd h' h, ?_⟩
      rintro ⟨j, hj⟩ h'
      obtain rfl : j = k := by simp only at h'; omega
      rfl
  choose x hx using key
  exact ⟨x, fun i => (hx i).1, fun j h => (hx ⟨n + 1 + j.1, h⟩).2 j rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_06207.main := by
  refine ⟨?_, ?_⟩
  · intro R A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      α₁ β₁ γ₁ α₂ β₂ γ₂ fA φT φ fD e1 e2 s1 e3 e4 _ c1 c2 c3 hA hD hT
    exact OMA_Helpers.chase R A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ α₁ β₁ γ₁ α₂ β₂ γ₂ fA φT φ fD
      e1 e2 s1 e3 e4 c1 c2 c3 hA hD hT
  · intro R _ n m hnm G _ _ A₁ C₁ D₁ A₂ C₂ D₂ _ _ _ _ _ _ _ _ _ _ _ _
      α₁ β₁ γ₁ α₂ β₂ γ₂ fA φ fD φT e1 e2 s1 e3 e4 _ c1 c2 c3 hA hD
    have hφ : ∀ (x : ∀ j : Fin (m + 1), G j.1) (j : Fin (n + 1)),
        φT x j = x ⟨j.1, by omega⟩ := fun _ _ => rfl
    have hT : Function.Surjective φT := by
      intro y
      refine ⟨fun i => if h : i.1 < n + 1 then y ⟨i.1, h⟩ else 0, ?_⟩
      funext j
      rw [hφ]
      exact dif_pos j.2
    obtain ⟨hex, hs⟩ := OMA_Helpers.chase R A₁ _ C₁ D₁ A₂ _ C₂ D₂ α₁ β₁ γ₁ α₂ β₂ γ₂ fA φT φ fD
      e1 e2 s1 e3 e4 c1 c2 c3 hA hD hT
    let f : (LinearMap.ker φT) →ₗ[R] (∀ j : Fin (m - n), G (n + 1 + j.1)) :=
      { toFun := fun x j => x.1 ⟨n + 1 + j.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf : Function.Bijective f := by
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨x, hx⟩ h0
        apply Subtype.ext
        funext ⟨i, hi⟩
        by_cases h : i < n + 1
        · exact congrFun (LinearMap.mem_ker.1 hx) ⟨i, h⟩
        · obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - (n + 1), by omega⟩
          exact congrFun h0 ⟨k, by omega⟩
      · intro y
        obtain ⟨x, h1, h2⟩ := OMA_Helpers.ext_low n m G y
        refine ⟨⟨x, ?_⟩, ?_⟩
        · rw [LinearMap.mem_ker]
          funext j
          exact h1 _ (Nat.lt_succ_iff.1 j.2)
        · funext j
          exact h2 j _
    let e := LinearEquiv.ofBijective f hf
    refine ⟨⟨e⟩, ⟨(β₁.comp (LinearMap.ker φT).subtype).comp e.symm.toLinearMap, ?_, hs⟩, ?_⟩
    · intro c
      rw [hex c]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨e k, by simp⟩
      · rintro ⟨k, rfl⟩
        exact ⟨e.symm k, rfl⟩
    · intro hmn
      refine ⟨?_, hs⟩
      rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨⟨k, hk⟩, rfl⟩ := (hex c).1 hc
      have : k = 0 := by
        funext i
        exact congrFun (LinearMap.mem_ker.1 hk) ⟨i.1, by omega⟩
      subst this
      exact map_zero β₁

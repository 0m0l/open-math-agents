import OMAStatements.S_arxiv_2302_11625
import Mathlib

open OMA.S_arxiv_2302_11625

namespace OMAHelp

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

lemma normal_map (e : R ≃ₐ[K] R) (x : R) (hx : IsNormalElement x) :
    IsNormalElement (e x) := by
  unfold IsNormalElement at hx ⊢
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : x * e.symm w ∈ Set.range (· * x) := by
      rw [← hx]
      exact ⟨e.symm w, rfl⟩
    obtain ⟨v, hv⟩ := h1
    refine ⟨e v, ?_⟩
    have h2 := congrArg e hv
    simpa [map_mul] using h2
  · rintro ⟨w, rfl⟩
    have h1 : e.symm w * x ∈ Set.range (x * ·) := by
      rw [hx]
      exact ⟨e.symm w, rfl⟩
    obtain ⟨v, hv⟩ := h1
    refine ⟨e v, ?_⟩
    have h2 := congrArg e hv
    simpa [map_mul] using h2

lemma adjoin_map (e : R ≃ₐ[K] R) (y : R)
    (hy : y ∈ Algebra.adjoin K {x : R | IsNormalElement x}) :
    e y ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  have h : (Algebra.adjoin K {x : R | IsNormalElement x}).map (e : R →ₐ[K] R)
      ≤ Algebra.adjoin K {x : R | IsNormalElement x} := by
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨x, hx, rfl⟩
    exact normal_map e x hx
  exact h ⟨y, hy, rfl⟩

lemma piece_map (grade : ℕ → Submodule K R) (e : R ≃ₐ[K] R)
    (he : ∀ d x, e x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (y : R)
    (hy : y ∈ normalPiece grade d) : e y ∈ normalPiece grade d := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hy
  exact Submodule.mem_inf.mpr ⟨adjoin_map e y h1, (he d y).mpr h2⟩

lemma symm_grade (grade : ℕ → Submodule K R) (e : R ≃ₐ[K] R)
    (he : ∀ d x, e x ∈ grade d ↔ x ∈ grade d) :
    ∀ d x, e.symm x ∈ grade d ↔ x ∈ grade d := by
  intro d x
  rw [← he d (e.symm x), e.apply_symm_apply]

lemma common_map (grade : ℕ → Submodule K R) (e : R ≃ₐ[K] R)
    (he : ∀ d x, e x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x : R)
    (hx : x ∈ commonCommuting (grade 1) (normalPiece grade d) c) :
    e x ∈ commonCommuting (grade 1) (normalPiece grade d) c := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨(he 1 x).mpr h1, ?_⟩
  intro y hy
  have hy' := piece_map grade e.symm (symm_grade grade e he) d y hy
  have h3 := congrArg e (h2 _ hy')
  simpa [map_mul, map_smul] using h3

lemma with_map (grade : ℕ → Submodule K R) (e : R ≃ₐ[K] R)
    (he : ∀ d x, e x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x y : R)
    (hy : y ∈ commutingWith (normalPiece grade d) c x) :
    e y ∈ commutingWith (normalPiece grade d) c (e x) := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨piece_map grade e he d y h1, ?_⟩
  have h3 := congrArg e h2
  simpa [map_mul, map_smul] using h3

lemma rank_with (grade : ℕ → Submodule K R) (e : R ≃ₐ[K] R)
    (he : ∀ d x, e x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x : R) :
    Module.rank K (commutingWith (normalPiece grade d) c (e x)) =
      Module.rank K (commutingWith (normalPiece grade d) c x) := by
  have h : (commutingWith (normalPiece grade d) c x).map e.toLinearEquiv.toLinearMap
      = commutingWith (normalPiece grade d) c (e x) := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact with_map grade e he d c x y hy
    · intro z hz
      have h1 := with_map grade e.symm (symm_grade grade e he) d c (e x) z hz
      rw [e.symm_apply_apply] at h1
      exact ⟨e.symm z, h1, e.apply_symm_apply z⟩
  rw [← h]
  exact (LinearEquiv.rank_eq (e.toLinearEquiv.submoduleMap
    (commutingWith (normalPiece grade d) c x))).symm

end OMAHelp

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hφ q d ℓ m S c C γ
  have hs := OMAHelp.symm_grade grade φ hφ
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact OMAHelp.common_map grade φ hφ d c x hx
    · intro z hz
      have h1 := OMAHelp.common_map grade φ.symm hs d c z hz
      exact ⟨φ.symm z, h1, φ.apply_symm_apply z⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨(hφ 1 x).mpr h1, ?_⟩
      exact (OMAHelp.rank_with grade φ hφ d c x).trans h2
    · rintro z ⟨h1, h2⟩
      refine ⟨φ.symm z, ⟨(hs 1 z).mpr h1, ?_⟩, φ.apply_symm_apply z⟩
      exact (OMAHelp.rank_with grade φ.symm hs d c z).trans h2

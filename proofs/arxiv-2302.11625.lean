import OMAStatements.S_arxiv_2302_11625
import Mathlib

namespace OMA.P_arxiv_2302_11625

open OMA.S_arxiv_2302_11625

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

theorem normal_map (ψ : R ≃ₐ[K] R) (x : R) (hx : IsNormalElement x) :
    IsNormalElement (ψ x) := by
  unfold IsNormalElement at *
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    have : ψ.symm (ψ x * a) ∈ Set.range (x * ·) := ⟨ψ.symm a, by simp⟩
    rw [hx] at this
    obtain ⟨b, hb⟩ := this
    refine ⟨ψ b, ?_⟩
    have := congrArg ψ hb
    simpa using this
  · rintro ⟨a, rfl⟩
    have : ψ.symm (a * ψ x) ∈ Set.range (· * x) := ⟨ψ.symm a, by simp⟩
    rw [← hx] at this
    obtain ⟨b, hb⟩ := this
    refine ⟨ψ b, ?_⟩
    have := congrArg ψ hb
    simpa using this

theorem adjoin_map (ψ : R ≃ₐ[K] R) (x : R)
    (hx : x ∈ Algebra.adjoin K {x : R | IsNormalElement x}) :
    ψ x ∈ Algebra.adjoin K {x : R | IsNormalElement x} := by
  have h1 : ψ x ∈ (Algebra.adjoin K {x : R | IsNormalElement x}).map (ψ : R →ₐ[K] R) :=
    ⟨x, hx, rfl⟩
  rw [AlgHom.map_adjoin] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  exact normal_map ψ y hy

theorem symm_grade (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) :
    ∀ d x, ψ.symm x ∈ grade d ↔ x ∈ grade d := by
  intro d x
  rw [← hψ d (ψ.symm x)]
  simp

theorem S_map (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (x : R)
    (hx : x ∈ normalPiece grade d) : ψ x ∈ normalPiece grade d := by
  unfold normalPiece at *
  rw [Submodule.mem_inf] at *
  exact ⟨adjoin_map ψ x hx.1, (hψ d x).2 hx.2⟩

theorem C_map (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x : R)
    (hx : x ∈ commonCommuting (grade 1) (normalPiece grade d) c) :
    ψ x ∈ commonCommuting (grade 1) (normalPiece grade d) c := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨(hψ 1 x).2 h1, fun y hy => ?_⟩
  have hy' := S_map grade ψ.symm (symm_grade grade ψ hψ) d y hy
  have e := congrArg ψ (h2 _ hy')
  simpa using e

theorem cw_map (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x y : R)
    (hy : y ∈ commutingWith (normalPiece grade d) c x) :
    ψ y ∈ commutingWith (normalPiece grade d) c (ψ x) := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨S_map grade ψ hψ d y h1, ?_⟩
  have e := congrArg ψ h2
  simpa using e

theorem cw_eq (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x : R) :
    (commutingWith (normalPiece grade d) c x).map ψ.toLinearEquiv.toLinearMap =
      commutingWith (normalPiece grade d) c (ψ x) := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact cw_map grade ψ hψ d c x y hy
  · intro hz
    refine ⟨ψ.symm z, ?_, by simp⟩
    have := cw_map grade ψ.symm (symm_grade grade ψ hψ) d c (ψ x) z hz
    simpa using this

theorem rank_eq (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d : ℕ) (c : K) (x : R) :
    Module.rank K (commutingWith (normalPiece grade d) c (ψ x)) =
      Module.rank K (commutingWith (normalPiece grade d) c x) := by
  rw [← cw_eq grade ψ hψ d c x]
  exact rank_map_eq ψ.toLinearEquiv.injective _

theorem gamma_map (grade : ℕ → Submodule K R) (ψ : R ≃ₐ[K] R)
    (hψ : ∀ d x, ψ x ∈ grade d ↔ x ∈ grade d) (d ℓ : ℕ) (c : K) (x : R)
    (hx : x ∈ grade 1 ∧ Module.rank K (commutingWith (normalPiece grade d) c x) = (ℓ : Cardinal)) :
    ψ x ∈ grade 1 ∧ Module.rank K (commutingWith (normalPiece grade d) c (ψ x)) = (ℓ : Cardinal) :=
  ⟨(hψ 1 x).2 hx.1, by rw [rank_eq grade ψ hψ d c x]; exact hx.2⟩

theorem solution_main : type_of% @OMA.S_arxiv_2302_11625.main := by
  intro K R _ _ _ grade _ φ hφ q d ℓ m
  refine ⟨?_, ?_⟩
  · ext z
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact C_map grade φ hφ d _ y hy
    · intro hz
      refine ⟨φ.symm z, C_map grade φ.symm (symm_grade grade φ hφ) d _ z hz, by simp⟩
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact gamma_map grade φ hφ d ℓ _ y hy
    · intro hz
      refine ⟨φ.symm z, gamma_map grade φ.symm (symm_grade grade φ hφ) d ℓ _ z hz, by simp⟩

end OMA.P_arxiv_2302_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11625.main :=
  OMA.P_arxiv_2302_11625.solution_main

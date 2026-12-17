import OMAStatements.S_mo_433491
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8A

open OMA.S_mo_433491

theorem polar_anti {n : ℕ} (Λ₁ Λ₂ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (h : Λ₁ ≤ Λ₂) : polar Λ₂ ≤ polar Λ₁ :=
  fun _ hx y hy => hx y (h hy)

theorem le_polar_polar {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    Λ ≤ polar (polar Λ) := by
  intro y hy x hx
  obtain ⟨k, hk⟩ := hx y hy
  exact ⟨k, by rw [real_inner_comm]; exact hk⟩

theorem inner_single_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    @inner ℝ _ _ x (EuclideanSpace.single i (1:ℝ)) = x i := by
  simp [EuclideanSpace.inner_single_right]

theorem int_self {n : ℕ} : polar (intLattice n) = intLattice n := by
  ext x
  constructor
  · intro hx i
    have hs : EuclideanSpace.single i (1:ℝ) ∈ intLattice n := by
      intro j
      by_cases hij : j = i
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    obtain ⟨k, hk⟩ := hx _ hs
    exact ⟨k, by rw [← hk, inner_single_eq]⟩
  · intro hx y hy
    choose a ha using hx
    choose b hb using hy
    refine ⟨∑ i, b i * a i, ?_⟩
    rw [PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ha i, hb i]
    simp

end OMA.X217w8A

theorem OMA.solution : type_of% @OMA.S_mo_433491.main := by
  intro n
  refine ⟨OMA.X217w8A.polar_anti, OMA.X217w8A.le_polar_polar, ?_, OMA.X217w8A.int_self⟩
  intro Λ
  exact le_antisymm (OMA.X217w8A.polar_anti _ _ (OMA.X217w8A.le_polar_polar Λ))
    (OMA.X217w8A.le_polar_polar _)

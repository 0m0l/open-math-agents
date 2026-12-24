import OMAStatements.S_mo_206959
import Mathlib

namespace OMA.W223d
open OMA.S_mo_206959 Polynomial

theorem grid_inj {n : ℕ} (hn : 0 < n) : Function.Injective (grid (n := n)) := by
  intro i j h
  unfold grid at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp at h
  have h2 : (i.val : ℝ) = j.val := by linarith
  exact Fin.ext (by exact_mod_cast h2)

theorem poly_eq {n : ℕ} (hn : 0 < n) (f g : Polynomial ℝ) (hf : f.natDegree < n)
    (hg : g.natDegree < n) (h : ∀ i : Fin n, f.eval (grid i) = g.eval (grid i)) : f = g := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin n))
    (v := grid) ((grid_inj hn).injOn)
  · rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hf)
  · rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hg)
  · intro i _; exact h i

theorem perm_id {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : StrictMono σ) : ∀ i, σ i = i := by
  intro i
  apply le_antisymm
  · have h2 : StrictMono (σ.symm) := by
      intro a b hab
      by_contra hc
      rw [not_lt] at hc
      have := h.monotone hc
      simp at this
      exact absurd hab (not_lt.mpr this)
    have := h2.id_le (σ i)
    simpa using this
  · exact h.id_le i

theorem aux : ∀ n : ℕ, 0 < n →
    Function.Injective (fun z : {p // Admissible n p} × Equiv.Perm (Fin n) =>
      observed z.1.val z.2) := by
  intro n hn
  rintro ⟨⟨p, hp⟩, π⟩ ⟨⟨q, hq⟩, τ⟩ h
  simp only at h
  have hobs : ∀ i j, evaluate p (grid (π i)) (grid (π j)) =
      evaluate q (grid (τ i)) (grid (τ j)) := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa [observed] using this
  -- the permutations agree
  have hσ : StrictMono (π.symm.trans τ) := by
    intro a b hab
    have h1 := hp.2.2.1 hab
    simp only at h1
    have ea := hobs (π.symm a) (π.symm a)
    have eb := hobs (π.symm b) (π.symm b)
    simp only [Equiv.apply_symm_apply] at ea eb
    rw [ea, eb] at h1
    exact hq.2.2.1.lt_iff_lt.mp h1
  have hπ : π = τ := by
    ext i
    have := perm_id _ hσ (π i)
    simp at this
    rw [this]
  subst hπ
  have hobs2 : ∀ a b : Fin n, evaluate p (grid a) (grid b) = evaluate q (grid a) (grid b) := by
    intro a b
    have := hobs (π.symm a) (π.symm b)
    simpa using this
  have hmap : ∀ b : Fin n, p.map (evalRingHom (grid b)) = q.map (evalRingHom (grid b)) := by
    intro b
    apply poly_eq hn
    · exact lt_of_le_of_lt natDegree_map_le hp.1
    · exact lt_of_le_of_lt natDegree_map_le hq.1
    · intro a; exact hobs2 a b
  have hpq : p = q := by
    ext1 k
    apply poly_eq hn _ _ (hp.2.1 k) (hq.2.1 k)
    intro b
    have := congrArg (fun r => r.coeff k) (hmap b)
    simpa [coeff_map] using this
  subst hpq
  rfl

end OMA.W223d

theorem OMA.solution : type_of% @OMA.S_mo_206959.main := OMA.W223d.aux

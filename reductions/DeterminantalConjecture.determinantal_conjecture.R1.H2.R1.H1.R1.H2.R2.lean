import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1

/-! Order-four reduction through real orthogonal responses and seven support contacts. -/

-- Credit: @1tomaszmiller

open scoped BigOperators

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2

open OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1
  (factor_support hull_of_real_support retained_of_full)

/-- A real-entry unitary attains at least the signed response of any given
four-dimensional unitary in a fixed spectral support test. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
    ∀ (U : unitary (Matrix n n ℂ)) (a b : n → ℂ),
    let w (G : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, G.val i (σ i)) * (star G.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    ∃ V : unitary (Matrix n n ℂ), (∀ i j, (V.val i j).im = 0) ∧
      (∑ σ, w U σ * p σ) ≤ (∑ σ, w V σ * p σ)

/-- A strict real-orthogonal violation can be moved to spectra with at least
seven maximizing permutation labels, keeping the matrix and reference fixed. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
    ∀ U : unitary (Matrix n n ℂ), (∀ i j, (U.val i j).im = 0) →
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (a b : n → ℂ) (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    ∀ (s : Equiv.Perm n) (a b : n → ℂ),
      (∀ σ, p a b σ ≤ p a b s) → p a b s < (∑ σ, w σ * p a b σ) →
      ∃ a' b' : n → ℂ, (∀ σ, p a' b' σ ≤ p a' b' s) ∧
        7 ≤ (Finset.univ.filter (fun σ => p a' b' σ = p a' b' s)).card ∧
        p a' b' s < (∑ σ, w σ * p a' b' σ)

/-- Only spectral support tests with at least seven maximizing labels
are needed for the real-orthogonal order-four calculation. -/
def H3 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
    ∀ U : unitary (Matrix n n ℂ), (∀ i j, (U.val i j).im = 0) →
    ∀ (s : Equiv.Perm n) (a b : n → ℂ),
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (∀ σ, p σ ≤ p s) → 7 ≤ (Finset.univ.filter (fun σ => p σ = p s)).card →
      (∑ σ, w σ * p σ) ≤ p s

theorem full_order_four_hull (orthogonal : H1) (deform : H2) (contact : H3)
    (n : Type) [Fintype n] [DecidableEq n] (hn : Fintype.card n = 4)
    (U : unitary (Matrix n n ℂ)) :
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    ∀ a b : n → ℂ, (∑ σ, w σ • (∏ i, (a i + b (σ i)))) ∈
      convexHull ℝ (Set.range fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i))) := by
  classical
  let w (G : unitary (Matrix n n ℂ)) (σ : Equiv.Perm n) :=
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, G.val i (σ i)) * (star G.val).det).re
  have real_support (G : unitary (Matrix n n ℂ)) (hG : ∀ i j, (G.val i j).im = 0)
      (s : Equiv.Perm n) (a b : n → ℂ)
      (hs : ∀ σ : Equiv.Perm n, (∏ i, (a i + b (σ i))).re ≤ (∏ i, (a i + b (s i))).re) :
      (∑ σ, w G σ * (∏ i, (a i + b (σ i))).re) ≤ (∏ i, (a i + b (s i))).re := by
    by_contra! hbad
    obtain ⟨a', b', hmax, hncontact, hw⟩ := deform n hn G hG s a b hs hbad
    exact (not_lt_of_ge (contact n hn G hG s a' b' hmax hncontact)) hw
  change ∀ a b : n → ℂ, (∑ σ, w U σ • (∏ i, (a i + b (σ i)))) ∈
    convexHull ℝ (Set.range fun (σ : Equiv.Perm n) => ∏ i, (a i + b (σ i)))
  intro a b
  have hcard : 0 < (Finset.univ : Finset n).card := by rw [Finset.card_univ, hn]; decide
  apply hull_of_real_support (w U) Finset.univ hcard
  intro a' b'
  let p (σ : Equiv.Perm n) := (∏ i, (a' i + b' (σ i))).re
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm n)) p ⟨Equiv.refl n, Finset.mem_univ _⟩
  refine ⟨s, ?_⟩
  have hmax (σ : Equiv.Perm n) : p σ ≤ p s := hs σ (Finset.mem_univ σ)
  obtain ⟨V, hV, hdom⟩ := orthogonal n hn U a' b'
  simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change (∑ σ, w U σ * p σ) ≤ p s
  exact hdom.trans (real_support V hV s a' b' hmax)

theorem main : H1 → H2 → H3 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  classical
  intro orthogonal deform contact n _ _ hn U
  let e : Fin 4 ≃ n := (Fintype.equivFinOfCardEq hn).symm
  let k := e 0
  let i := e 1
  let j := e 2
  let l := e 3
  have hij : i ≠ j := fun h => (by decide : (1 : Fin 4) ≠ 2) (e.injective h)
  have hil : i ≠ l := fun h => (by decide : (1 : Fin 4) ≠ 3) (e.injective h)
  have hjl : j ≠ l := fun h => (by decide : (2 : Fin 4) ≠ 3) (e.injective h)
  have hrows : Finset.univ.erase k = {i,j,l} := by
    ext x
    obtain ⟨r, rfl⟩ := e.surjective x
    fin_cases r <;> simp [k, i, j, l]
  refine ⟨k, i, j, l, hrows, hij, hil, hjl, ?_⟩
  intro b f s w V hf hmax _ _
  obtain ⟨d, g, hg⟩ := factor_support f hf
  let a : n → ℂ := fun r => if r = i then 0 else if r = j then 1 else d
  let p (σ : Equiv.Perm n) : ℂ := ∏ r ∈ ({i,j,l} : Finset n), (a r + b (σ r))
  have heval (σ : Equiv.Perm n) : f (V σ) = g (p σ) := by
    change f (b (σ i) * (1 + b (σ j)), (b (σ i) * (1 + b (σ j))) * b (σ l)) = g (p σ)
    rw [hg]
    congr 1
    simp [p, a, hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
    ring
  have hh : (∑ σ, w σ • p σ) ∈ convexHull ℝ (Set.range p) :=
    retained_of_full w (full_order_four_hull orthogonal deform contact n hn U) a b {i,j,l}
  have hsubset : Set.range p ⊆ g ⁻¹' Set.Iic (g (p s)) := by
    rintro _ ⟨σ, rfl⟩
    simpa only [Set.mem_preimage, Set.mem_Iic, heval] using hmax σ
  have hh' := convexHull_min hsubset ((convex_Iic (g (p s))).linear_preimage g) hh
  simpa only [Set.mem_preimage, Set.mem_Iic, map_sum, map_smul, smul_eq_mul, heval] using hh'

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2


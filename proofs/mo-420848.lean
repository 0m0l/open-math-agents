import OMAStatements.S_mo_420848
import Mathlib
-- Credit: @pankajarm


open MvPolynomial

theorem OMA.S_mo_420848_pderiv_comm {σ R : Type*} [CommSemiring R] (i j : σ)
    (p : MvPolynomial σ R) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have h0 : ∀ (a b c : σ), pderiv a (pderiv b (X c : MvPolynomial σ R)) = 0 := by
    intro a b c
    by_cases h : c = b
    · subst h; rw [pderiv_X_self, pderiv_one]
    · rw [pderiv_X_of_ne h, map_zero]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c h =>
    simp only [pderiv_mul, map_add, h0, mul_zero, add_zero, h]
    ring

theorem OMA.S_mo_420848_sym1 {k : Type} [CommRing k] {n : ℕ} (i0 i1 : Fin n) (b : Bool)
    (f : MvPolynomial (Fin n × Bool) k) (hf : OMA.S_mo_420848.IsSymPoly f) :
    constantCoeff (pderiv (i1, b) f) = constantCoeff (pderiv (i0, b) f) := by
  have hinj : Function.Injective (fun p : Fin n × Bool => ((Equiv.swap i0 i1) p.1, p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hpq
    exact Prod.ext hpq.1 hpq.2
  have h1 := hf (Equiv.swap i0 i1)
  unfold OMA.S_mo_420848.permAct at h1
  have h2 := pderiv_rename (R := k) hinj (i0, b) f
  rw [h1] at h2
  simp only [Equiv.swap_apply_left] at h2
  rw [h2, constantCoeff_rename]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420848.main) := by
  rintro ⟨k, _, _, n, hn, H⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k := fun p =>
    if p.2 = true then 0 else C (n : k) * X (p.1, true) - ∑ i : Fin n, X (i, true)
  have hω : OMA.S_mo_420848.IsSymForm ω := by
    intro σ p
    obtain ⟨j, b⟩ := p
    cases b
    · simp only [ω, OMA.S_mo_420848.permAct, Bool.false_eq_true, if_false, map_sub, map_mul,
        rename_C, rename_X, map_sum]
      congr 1
      exact Equiv.sum_comp σ (fun i => (X (i, true) : MvPolynomial (Fin n × Bool) k))
    · simp [ω]
  obtain ⟨m, g, f, hs, hr⟩ := H ω hω
  let L : Bool → (Fin n × Bool → MvPolynomial (Fin n × Bool) k) → k := fun u F =>
    constantCoeff (pderiv (i0, !u) (F (i0, u))) - constantCoeff (pderiv (i1, !u) (F (i0, u)))
    - constantCoeff (pderiv (i0, !u) (F (i1, u))) + constantCoeff (pderiv (i1, !u) (F (i1, u)))
  have hL : ∀ u, L u ω = ∑ r : Fin m, L u (fun p => g r * pderiv p (f r)) := by
    intro u
    simp only [L, hr, map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm : ∀ r, L false (fun p => g r * pderiv p (f r)) =
      L true (fun p => g r * pderiv p (f r)) := by
    intro r
    obtain ⟨hg, hf⟩ := hs r
    simp only [L, Bool.not_false, Bool.not_true, pderiv_mul, map_add, map_mul]
    rw [OMA.S_mo_420848_sym1 i0 i1 false (f r) hf, OMA.S_mo_420848_sym1 i0 i1 true (f r) hf,
      OMA.S_mo_420848_pderiv_comm (i0, true) (i0, false),
      OMA.S_mo_420848_pderiv_comm (i1, true) (i0, false),
      OMA.S_mo_420848_pderiv_comm (i0, true) (i1, false),
      OMA.S_mo_420848_pderiv_comm (i1, true) (i1, false)]
    ring
  have hT : L true ω = 0 := by simp [L, ω]
  have hF : L false ω = 2 * (n : k) := by
    have hne : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    simp [L, ω, pderiv_X, Pi.single_apply, hne, hne.symm]
    ring
  have : (2 * (n : k)) = 0 := by
    rw [← hF, hL, Finset.sum_congr rfl (fun r _ => hterm r), ← hL, hT]
  have h2 : ((2 * n : ℕ) : k) = 0 := by push_cast; exact this
  rw [Nat.cast_eq_zero] at h2
  omega

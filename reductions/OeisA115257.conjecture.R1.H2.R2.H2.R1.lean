import OMAReductions.R_OeisA115257_conjecture_R1_H2_R2

-- Reduction OeisA115257.conjecture.R1.H2.R2.H2.R1 of step OeisA115257.conjecture.R1.H2.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_OeisA115257_conjecture_R1_H2_R2_H2_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/-- Exclude just the small irreducible factors surviving the Newton tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ r : ℕ, n = 2^r) →
    (¬ ∃ r : ℕ, 1 ≤ r ∧ 2^(r+1) < n ∧ n ≤ 3*2^r) →
    ∀ g : Polynomial ℚ, g.Monic → Irreducible g → 2 ≤ g.natDegree →
      3 * g.natDegree ≤ n →
      (∀ p s t m : ℕ, p.Prime → 0 < s → s.Coprime t →
        (∀ i : ℕ, padicNorm p ((polyQ n).coeff i)^s * (p : ℚ)^(t*i) ≤ 1) →
        padicNorm p ((polyQ n).coeff m)^s * (p : ℚ)^(t*m) = 1 →
        g.natDegree < s → m + g.natDegree ≤ n) →
      ¬ g ∣ polyQ n

/-- Exclude a product of exactly two irreducibles, counting multiplicities. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ r : ℕ, n = 2^r) →
    (¬ ∃ r : ℕ, 1 ≤ r ∧ 2^(r+1) < n ∧ n ≤ 3*2^r) →
    ∀ g h : Polynomial ℚ, g.Monic → Irreducible g → Irreducible h →
      n < 3 * g.natDegree → g.natDegree ≤ h.natDegree →
      (∀ p s t m : ℕ, p.Prime → 0 < s → s.Coprime t →
        (∀ i : ℕ, padicNorm p ((polyQ n).coeff i)^s * (p : ℚ)^(t*i) ≤ 1) →
        padicNorm p ((polyQ n).coeff m)^s * (p : ℚ)^(t*m) = 1 →
        g.natDegree < s → m + g.natDegree ≤ n) →
      polyQ n ≠ g * h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA115257.conjecture.R1.H2.R2.lean
lemma truncDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have h := coeff_family true n i
    simpa only [if_true, if_neg (not_le.mpr hi)] using h
  · exact le_natDegree_of_ne_zero (coeff_top true n)

-- The degree-one argument follows irreducible_aux in the original reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA115257.conjecture.R1.lean
lemma notLinear {n : ℕ} (hn : 3 ≤ n) (g : Polynomial ℚ) (hg : g.Monic)
    (hd : g.natDegree = 1) (hdv : g ∣ polyQ n) : False := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    rw [show n = 2*m by omega] at hdv
    exact even_no_linear_factor true m g hd hdv
  · have hd' : g.degree = 1 := by rw [degree_eq_natDegree hg.ne_zero, hd]; rfl
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hd'
    obtain ⟨u, hu⟩ := hdv
    have hz : (polyQ n).eval x = 0 := by rw [hu, eval_mul, hx.eq_zero, zero_mul]
    exact odd_no_root true n hn ho x hz

/-- Any reducible divisor of degree at most 2n/3 has a monic factor of
positive degree at most n/3. Descend until that smaller factor is irreducible. -/
lemma medium {n : ℕ} (hn : 3 ≤ n)
    (small : ∀ u : Polynomial ℚ, u.Monic → Irreducible u → 2 ≤ u.natDegree →
      3 * u.natDegree ≤ n → u ∣ polyQ n → False)
    (d : ℕ) : ∀ f : Polynomial ℚ, f.natDegree = d → 0 < d → 3*d ≤ 2*n →
      f ∣ polyQ n → Irreducible f := by
  refine Nat.strongRecOn (motive := fun k => ∀ f : Polynomial ℚ, f.natDegree = k →
    0 < k → 3*k ≤ 2*n → f ∣ polyQ n → Irreducible f) d ?_
  intro d ih
  intro f hf hd hbound hdiv
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hf
    omega
  have hnu : ¬ IsUnit f := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff_lt_natDegree_lt hf0 hnu]
  intro u hu hmem hud
  obtain ⟨hpos, hhalf⟩ := Finset.mem_Ioc.mp hmem
  have huv := dvd_trans hud hdiv
  by_cases hlin : u.natDegree = 1
  · exact notLinear hn u hu hlin huv
  have hir := ih u.natDegree (by omega) u rfl hpos (by omega) huv
  exact small u hu hir (by omega) (by omega) huv

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R2.H2 := by
  intro h₁ h₂ n hn hp hr g hg hd hlo hedge hdiv
  have hlarge : 3 ≤ n := by omega
  have hsmall : ∀ u : Polynomial ℚ, u.Monic → Irreducible u → 2 ≤ u.natDegree →
      3 * u.natDegree ≤ n → u ∣ polyQ n → False := by
    intro u hu hi hdeg hthird hud
    refine h₁ n hn hp hr u hu hi hdeg hthird ?_ hud
    intro p s t m hprime hs hc hb hf hlt
    have hz : (polyQ n).coeff 0 = 1 := by
      have h := coeff_family true n 0
      simpa [Nat.centralBinom] using h
    simpa only [truncDegree] using
      OMA.R_OeisA115257_conjecture_R1_H2_R2.edge_degree hprime hs hc hz hb hf hud hlt
  have gi := medium hlarge hsmall g.natDegree g rfl (by omega) (by omega) hdiv
  have hgt : n < 3 * g.natDegree := lt_of_not_ge (fun h => hsmall g hg gi hd h hdiv)
  obtain ⟨v, hv⟩ := hdiv
  have hv0 : v ≠ 0 := by
    intro he
    have hh := truncDegree n
    rw [hv, he, mul_zero, natDegree_zero] at hh
    omega
  have hsum := truncDegree n
  rw [hv, natDegree_mul hg.ne_zero hv0] at hsum
  have hvd : v ∣ polyQ n := ⟨g, hv.trans (mul_comm _ _)⟩
  have vi := medium hlarge hsmall v.natDegree v rfl (by omega) (by omega) hvd
  exact h₂ n hn hp hr g v hg gi vi hgt (by omega) hedge hv

end OMA.R_OeisA115257_conjecture_R1_H2_R2_H2_R1

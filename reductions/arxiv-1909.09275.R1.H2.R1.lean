import OMAReductions.R_arxiv_1909_09275_R1

-- Reduction arxiv-1909.09275.R1.H2.R1 of step arxiv-1909.09275.R1.H2
-- Credit: @TheBeems
-- Source: Adelstein and Fong, Closed geodesics on doubled polygons, arXiv:1909.09275,
-- Section 3 (in particular Proposition 3.3 for the doubled triangle).

namespace OMA.R_arxiv_1909_09275_R1_H2_R1

open OMA.S_arxiv_1909_09275

private lemma boundary_nonempty {p : ℕ} (x : Pt p) : Nonempty (bdry p) := by
  have hsub : poly p ⊆ Metric.closedBall (0 : ℂ) 1 := by
    unfold poly
    refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
    rintro z ⟨j, rfl⟩
    simp [vtx, Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.mul_re,
      Complex.mul_im]
  have hproper : poly p ≠ Set.univ := by
    intro heq
    have htwo : (2 : ℂ) ∈ poly p := by
      rw [heq]
      exact Set.mem_univ _
    have h := hsub htwo
    norm_num [Metric.mem_closedBall, dist_zero_right] at h
  obtain ⟨b, hb⟩ := (nonempty_frontier_iff (s := poly p)).mpr
    ⟨⟨(x.1 : ℂ), x.1.2⟩, hproper⟩
  exact ⟨⟨b, hb⟩⟩

private lemma projected_le {p : ℕ} [Nonempty (bdry p)] (x y : Pt p) :
    dist (x.1 : ℂ) (y.1 : ℂ) ≤ D p x y := by
  by_cases h : x.2 = y.2
  · rw [D, if_pos h, dist_eq_norm]
  · simp only [D, if_neg h]
    apply le_ciInf
    intro b
    simpa only [dist_eq_norm] using dist_triangle (x.1 : ℂ) (b : ℂ) (y.1 : ℂ)

private lemma doubled_comm {p : ℕ} (x y : Pt p) : D p x y = D p y x := by
  by_cases h : x.2 = y.2
  · simpa only [D, if_pos h, if_pos h.symm] using norm_sub_rev (x.1 : ℂ) (y.1 : ℂ)
  · simp only [D, if_neg h, if_neg (Ne.symm h)]
    congr 1
    funext b
    rw [norm_sub_rev (x.1 : ℂ) (b : ℂ), norm_sub_rev (b : ℂ) (y.1 : ℂ), add_comm]

private lemma doubled_triangle {p : ℕ} [Nonempty (bdry p)] (x y z : Pt p) :
    D p x z ≤ D p x y + D p y z := by
  have sameLeft (a b c : Pt p) (hab : a.2 = b.2) (hac : a.2 ≠ c.2) :
      D p a c ≤ D p a b + D p b c := by
    have hbc : b.2 ≠ c.2 := fun h => hac (hab.trans h)
    simp only [D, if_pos hab, if_neg hac, if_neg hbc]
    apply le_add_ciInf
    intro w
    have hbelow : BddBelow (Set.range fun v : bdry p =>
        ‖(a.1 : ℂ) - v‖ + ‖(v : ℂ) - c.1‖) := by
      refine ⟨0, ?_⟩
      rintro s ⟨v, rfl⟩
      positivity
    apply (ciInf_le hbelow w).trans
    have ht := dist_triangle (a.1 : ℂ) (b.1 : ℂ) (w : ℂ)
    simp only [dist_eq_norm] at ht
    linarith
  by_cases hxz : x.2 = z.2
  · calc
      D p x z = dist (x.1 : ℂ) (z.1 : ℂ) := by rw [D, if_pos hxz, dist_eq_norm]
      _ ≤ dist (x.1 : ℂ) (y.1 : ℂ) + dist (y.1 : ℂ) (z.1 : ℂ) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (projected_le x y) (projected_le y z)
  by_cases hxy : x.2 = y.2
  · exact sameLeft x y z hxy hxz
  have hyz : y.2 = z.2 := by
    cases hx : x.2 <;> cases hy : y.2 <;> cases hz : z.2 <;> simp_all
  calc
    D p x z = D p z x := doubled_comm x z
    _ ≤ D p z y + D p y x := sameLeft z y x hyz.symm (Ne.symm hxz)
    _ = D p x y + D p y z := by rw [doubled_comm z y, doubled_comm y x, add_comm]

private lemma least_period {p : ℕ} [Nonempty (bdry p)] (γ : ℝ → Pt p) {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hperiod : ∀ t, D p (γ (t + L)) (γ t) = 0)
    (hloc : ∀ s t : ℝ, |s - t| ≤ r → D p (γ s) (γ t) = |s - t|) :
    ∃ T : ℝ, 0 < T ∧ (∀ t, D p (γ (t + T)) (γ t) = 0) ∧
      ∀ u : ℝ, 0 < u → (∀ t, D p (γ (t + u)) (γ t) = 0) → T ≤ u := by
  let periods : Set ℝ := {T | 0 < T ∧ ∀ t, D p (γ (t + T)) (γ t) = 0}
  have hb : BddBelow periods := by
    refine ⟨0, ?_⟩
    intro u hu
    exact hu.1.le
  have hne : periods.Nonempty := ⟨L, hL, hperiod⟩
  obtain ⟨T, hT, hnear⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf periods) hr)
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro u hu hpu
  by_contra! hsmall
  have huInf := csInf_le hb (show u ∈ periods from ⟨hu, hpu⟩)
  have heq : |T - u - 0| = T - u := by rw [sub_zero, abs_of_pos (sub_pos.mpr hsmall)]
  have hab : D p (γ (T - u)) (γ T) = 0 := by
    rw [doubled_comm]
    simpa only [sub_add_cancel] using hpu (T - u)
  have hbc : D p (γ T) (γ 0) = 0 := by simpa only [zero_add] using hT.2 0
  have hlen : D p (γ (T - u)) (γ 0) = T - u := by
    rw [hloc (T - u) 0 (by rw [heq]; linarith), heq]
  have ht := doubled_triangle (γ (T - u)) (γ T) (γ 0)
  rw [hab, hbc, hlen] at ht
  linarith

private lemma dist_le_time {p : ℕ} [Nonempty (bdry p)] (γ : ℝ → Pt p) {r : ℝ}
    (hr : 0 < r) (hloc : ∀ s t : ℝ, |s - t| ≤ r → D p (γ s) (γ t) = |s - t|)
    (t u : ℝ) (htu : t ≤ u) : D p (γ u) (γ t) ≤ u - t := by
  have near (v w : ℝ) (hvw : v ≤ w) (hclose : w - v ≤ r) :
      D p (γ w) (γ v) = w - v := by
    have h := abs_of_nonneg (sub_nonneg.mpr hvw)
    rw [hloc w v (by rwa [h]), h]
  have aux : ∀ n : ℕ, ∀ w : ℝ, t ≤ w → w - t ≤ (n : ℝ) * r →
      D p (γ w) (γ t) ≤ w - t := by
    intro n
    induction n with
    | zero =>
      intro w htw hw
      have hzero : w - t ≤ 0 := by simpa using hw
      exact (near t w htw (hzero.trans hr.le)).le
    | succ n ih =>
      intro w htw hw
      by_cases hwSmall : w - t ≤ r
      · exact (near t w htw hwSmall).le
      have htw' : t ≤ w - r := by linarith
      have hw' : w - r - t ≤ (n : ℝ) * r := by push_cast at hw; linarith
      calc
        D p (γ w) (γ t) ≤ D p (γ w) (γ (w - r)) + D p (γ (w - r)) (γ t) :=
          doubled_triangle _ _ _
        _ ≤ (w - (w - r)) + (w - r - t) :=
          add_le_add (near _ _ (by linarith) (by linarith)).le (ih _ htw' hw')
        _ = w - t := by ring
  obtain ⟨n, hn⟩ := exists_nat_ge ((u - t) / r)
  exact aux n u htu ((div_le_iff₀ hr).mp hn)

/-- A primitive traversal of the doubled triangle has a shortcut on some arc of length at most
one fifth of its period. -/
def H1 : Prop :=
  ∀ (γ : ℝ → Pt 3) (T : ℝ), 0 < T →
    (∀ t, D 3 (γ (t + T)) (γ t) = 0) →
    (∀ u : ℝ, 0 < u → (∀ t, D 3 (γ (t + u)) (γ t) = 0) → T ≤ u) →
    (∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s - t| ≤ r → D 3 (γ s) (γ t) = |s - t|) →
    ∃ t d : ℝ, 0 < d ∧ d ≤ T / 5 ∧ D 3 (γ (t + d)) (γ t) < d

/-- On a doubled prime polygon with at least five edges, only a primitive traversal and a
shortcut no longer than the prescribed arc need be considered. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ (γ : ℝ → Pt p) (T : ℝ), 0 < T →
    (∀ t, D p (γ (t + T)) (γ t) = 0) →
    (∀ u : ℝ, 0 < u → (∀ t, D p (γ (t + u)) (γ t) = 0) → T ≤ u) →
    (∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s - t| ≤ r → D p (γ s) (γ t) = |s - t|) →
    ∃ t d : ℝ, 0 < d ∧ d ≤ T / (2 * p - 1 : ℕ) ∧ D p (γ (t + d)) (γ t) < d

theorem main : H1 → H2 → OMA.R_arxiv_1909_09275_R1.H2 := by
  intro htriangle hprime p hp hp₂ γ L hL hLperiod ⟨r, hr, hloc⟩
  let : Nonempty (bdry p) := boundary_nonempty (γ 0)
  obtain ⟨T, hT, hTperiod, hTleast⟩ := least_period γ hL hr hLperiod hloc
  have hTL := hTleast L hL hLperiod
  have hloc' : ∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s - t| ≤ r → D p (γ s) (γ t) = |s - t| :=
    ⟨r, hr, hloc⟩
  obtain ⟨t, d, hd, hdt, hshort⟩ : ∃ t d : ℝ,
      0 < d ∧ d ≤ T / (2 * p - 1 : ℕ) ∧ D p (γ (t + d)) (γ t) < d := by
    by_cases hthree : p = 3
    · subst p
      simpa using htriangle γ T hT hTperiod hTleast hloc'
    have hp₂' := hp.two_le
    have hfour : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    exact hprime p hp (by omega) γ T hT hTperiod hTleast hloc'
  have hdL : d ≤ L / (2 * p - 1 : ℕ) :=
    hdt.trans (div_le_div_of_nonneg_right hTL (by positivity))
  have hbound := dist_le_time γ hr hloc (t + d) (t + L / (2 * p - 1 : ℕ))
    (by linarith only [hdL])
  refine ⟨t, (doubled_triangle (γ (t + L / (2 * p - 1 : ℕ))) (γ (t + d)) (γ t)).trans_lt ?_⟩
  linarith only [hbound, hshort]

end OMA.R_arxiv_1909_09275_R1_H2_R1

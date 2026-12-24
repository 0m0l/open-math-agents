import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R2
-- Credit: @bravehon8690
namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped Topology Classical

/-- Equidistribution of the parity of algebraic rank in height order. -/
def H1 : Prop := ∀ r : ℕ, r < 2 →
  Tendsto (fun H : ℕ ↦ (({E ∈ heightLE H | E.rank % 2 = r}.ncard : ℝ) /
    (heightLE H).ncard)) atTop (𝓝 (1 / 2))

/-- A consequence of the predicted average p-Selmer size p+1 for unbounded primes.
The slack of one allows an eventual inequality. Nonnegativity allows any subsum. -/
def H2 : Prop := ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B ≤ p ∧ ∀ᶠ H : ℕ in atTop,
    ∀ S : Finset RatEllipticCurve, (S : Set RatEllipticCurve) ⊆ heightLE H →
      ∑ E ∈ S, p ^ E.rank ≤ (p+2) * (heightLE H).ncard

lemma gap_bound (r k p H : ℕ) (hr : r < 2) (hk : 0 < k) (hp : 2*k ≤ p)
    (h : ∀ S : Finset RatEllipticCurve, (S : Set RatEllipticCurve) ⊆ heightLE H →
      ∑ E ∈ S, p ^ E.rank ≤ (p+2) * (heightLE H).ncard) :
    dist (({E ∈ heightLE H | E.rank = r}.ncard : ℝ) / (heightLE H).ncard)
      (({E ∈ heightLE H | E.rank % 2 = r}.ncard : ℝ) / (heightLE H).ncard) ≤
        1 / (k : ℝ) := by
  let A := {E ∈ heightLE H | E.rank = r}
  let P := {E ∈ heightLE H | E.rank % 2 = r}
  let N := (heightLE H).ncard
  change dist ((A.ncard : ℝ) / N) ((P.ncard : ℝ) / N) ≤ _
  by_cases hN : N = 0
  · rw [hN]
    simp
  have hF : (heightLE H).Finite := by
    by_contra hinf
    exact hN (Set.Infinite.ncard hinf)
  have ha : A ⊆ P := fun E hE => ⟨hE.1, by rw [hE.2, Nat.mod_eq_of_lt hr]⟩
  have hP : P.Finite := hF.subset (fun _ he => he.1)
  let D := P \ A
  have hD : D.Finite := hP.subset Set.sdiff_subset
  have hb : D.ncard * p^2 ≤ (p+2)*N := by
    rw [Set.ncard_eq_toFinset_card D hD, ← smul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ (h hD.toFinset ?_)
    · apply Finset.sum_le_sum
      intro E hE
      obtain ⟨⟨he, hmod⟩, hn⟩ := hD.mem_toFinset.mp hE
      have hne : E.rank ≠ r := fun heq => hn ⟨he,heq⟩
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · intro E hE
      exact (hD.mem_toFinset.mp hE).1.1
  have hsmall : k * D.ncard ≤ N := by
    have hc : (p+2)*k ≤ p^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p+2 by omega)
    calc
      _ = D.ncard * ((p+2)*k) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hc).trans hb
  have he : (D.ncard : ℝ) + A.ncard = P.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset ha hP
  have hreal : (k : ℝ) * D.ncard ≤ N := by exact_mod_cast hsmall
  rw [dist_comm, Real.dist_eq, ← sub_div, ← he, add_sub_cancel_right,
    abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one := by
  intro h1 h2 r hr
  have hlt : r < 2 := by omega
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨p,_,hp,hpH⟩ := h2 (2*(k+1))
  filter_upwards [hpH, Metric.tendsto_nhds.mp (h1 r hlt) (ε/2) (half_pos hε)] with H hH hh
  refine lt_of_le_of_lt (dist_triangle _
    (({E ∈ heightLE H | E.rank % 2 = r}.ncard : ℝ) / (heightLE H).ncard) _) ?_
  have hg := gap_bound r (k+1) p H hlt (by omega) hp hH
  push_cast at hg
  exact (add_lt_add (lt_of_le_of_lt hg hk) hh).trans_eq (add_halves ε)

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R2

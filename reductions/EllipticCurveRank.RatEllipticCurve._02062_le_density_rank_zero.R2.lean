import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Credit: @bigdegenenergy

/-! Rank-domination form of the finite counting argument for Theorem 5 of
Bhargava and Shankar, arXiv:1312.7859. `H1` is elementary finiteness and
nonemptiness of the height boxes. `H2` packages a Selmer-type rank bound
`rank ≤ s` with the subfamily statistics (density of the subfamily, parity
equidistribution of `s`, and the mean of `5 ^ s`). -/

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R2

def H1 : Prop := ∀ᶠ H : ℕ in atTop, (heightLE H).Finite ∧ (heightLE H).Nonempty

def H2 : Prop := ∃ s : RatEllipticCurve → ℕ, (∀ E, E.rank ≤ s E) ∧
  ∀ᶠ H : ℕ in atTop, ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
    ∃ F ⊆ T, 54999 * T.card ≤ 100000 * F.card ∧
      49999 * F.card ≤ 100000 * (F.filter fun E => Even (s E)).card ∧
      100000 * (∑ E ∈ F, 5 ^ s E) ≤ 600001 * F.card

lemma weight (k : ℕ) :
    5 + (if Even k then 20 else 0) ≤ 5 ^ k + (if k = 0 then 24 else 0) := by
  rcases k with _ | k
  · decide
  rcases k with _ | k
  · decide
  have h := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ k + 2 by omega)
  change 5 + (if Even (k + 2) then 20 else 0) ≤ 5 ^ (k + 2) + (if k + 2 = 0 then 24 else 0)
  rw [if_neg (by omega : k + 2 ≠ 0), add_zero]
  split <;> omega

lemma tally {α : Type*} (F : Finset α) (s : α → ℕ) :
    5 * F.card + 20 * (F.filter fun E => Even (s E)).card ≤
      (∑ E ∈ F, 5 ^ s E) + 24 * (F.filter fun E => s E = 0).card := by
  have h := Finset.sum_le_sum (s := F) (fun E _ => weight (s E))
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter, Nat.mul_comm] using h

theorem main : H1 → H2 →
    type_of% @EllipticCurveRank.RatEllipticCurve._02062_le_density_rank_zero := by
  classical
  intro fin stats
  obtain ⟨s, hrank, hst⟩ := stats
  have bounds : ∀ᶠ H : ℕ in atTop,
      let d := ({E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard : ℝ)
      0.2062 ≤ d ∧ d ≤ 1 := by
    filter_upwards [fin, hst] with H hH hdata
    obtain ⟨hf, hn⟩ := hH
    let U := hf.toFinset
    have hU : (U : Set RatEllipticCurve) = heightLE H := Set.Finite.coe_toFinset hf
    obtain ⟨F, hFU, hsize, heven, hmoment⟩ := hdata U hU
    have hpos : U.Nonempty := by
      obtain ⟨E, hE⟩ := hn
      exact ⟨E, by rw [← Finset.mem_coe, hU]; exact hE⟩
    let Z := F.filter fun E => s E = 0
    let R := {E ∈ heightLE H | E.rank = 0}
    have hsub : (Z : Set RatEllipticCurve) ⊆ R := by
      intro E hE
      obtain ⟨hf', hz⟩ := mem_filter.mp hE
      refine ⟨hU ▸ hFU hf', ?_⟩
      have := hrank E
      omega
    have hRU : R ⊆ (U : Set RatEllipticCurve) := fun E hE => hU ▸ hE.1
    have rf := U.finite_toSet.subset hRU
    have hZR : Z.card ≤ R.ncard := by simpa using Set.ncard_le_ncard hsub rf
    have hRUc : R.ncard ≤ U.card := by simpa using Set.ncard_le_ncard hRU U.finite_toSet
    have t := tally F s
    change _ ≤ _ + 24 * Z.card at t
    have key : 2062 * U.card ≤ 10000 * R.ncard := by
      linarith only [hsize, heven, hmoment, t, hZR]
    have hu : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hpos
    change 0.2062 ≤ (R.ncard : ℝ) / (heightLE H).ncard ∧ (R.ncard : ℝ) / (heightLE H).ncard ≤ 1
    rw [← hU, Set.ncard_coe_finset]
    constructor
    · apply (le_div_iff₀ hu).mpr
      have keyR : (2062 : ℝ) * U.card ≤ 10000 * R.ncard := by exact_mod_cast key
      linarith
    · apply (div_le_iff₀ hu).mpr
      simpa using (show (R.ncard : ℝ) ≤ U.card by exact_mod_cast hRUc)
  exact le_liminf_of_le
    (isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (bounds.mono fun _ h => h.2))
    (bounds.mono fun _ h => h.1)

end OMA.R_EllipticCurveRank_RatEllipticCurve__02062_le_density_rank_zero_R2

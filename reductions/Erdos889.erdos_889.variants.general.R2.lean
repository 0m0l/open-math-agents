import FormalConjectures.ErdosProblems.«889»
import Mathlib

/-!
# Factorial offsets in Erdős Problem 889

The factorial-offset family has a direct prime-counting witness at `k = l`.
The reduction leaves only divergence on its complement.

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R2

open Filter Topology Erdos889

/-- Divergence along the factorial offsets. -/
def H1 : Prop :=
  ∀ l : ℕ, Tendsto (fun m : ℕ => v_l l (m.factorial - l)) atTop (𝓝 ⊤)

/-- The remaining divergence problem, restricted to the complement. -/
def H2 : Prop :=
  ∀ l : ℕ, Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

/-- Every prime in `(l, m]` contributes at the single index `k = l`. -/
theorem prime_mem_factorial_offset {l m p : ℕ} (hl : l ≤ m.factorial)
    (hp : p.Prime) (hlp : l < p) (hpm : p ≤ m) :
    p ∈ (((m.factorial - l) + l).primeFactors.filter
      (fun q => ∀ i ∈ Finset.range l, ¬ q ∣ (m.factorial - l) + i)) := by
  have he : m.factorial - l + l = m.factorial := Nat.sub_add_cancel hl
  have hd : p ∣ m.factorial := Nat.dvd_factorial hp.pos hpm
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [he, Nat.mem_primeFactors]
    exact ⟨hp, hd, Nat.factorial_ne_zero m⟩
  · intro i hi hdiv
    have hil := Finset.mem_range.mp hi
    have hdiff : m.factorial - (m.factorial - l + i) = l - i := by omega
    have hd' : p ∣ l - i := hdiff ▸ Nat.dvd_sub hd hdiv
    have hp' : p ≤ l - i := Nat.le_of_dvd (by omega) hd'
    omega

/-- Infinitely many primes remain after discarding those at most `l`. -/
theorem factorial_offsets : H1 := by
  intro l
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro b
  have hinf : ({p : ℕ | Nat.Prime p} \ {p : ℕ | p ≤ l}).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat l)
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (b + 1)
  refine eventually_atTop.mpr ⟨max l (s.sup id), fun m hm => ?_⟩
  have hl : l ≤ m.factorial := (le_max_left _ _).trans (hm.trans (Nat.self_le_factorial m))
  have hc : s.card ≤ v (m.factorial - l) l := by
    unfold v
    apply Finset.card_le_card
    intro p hp
    have hp' : Nat.Prime p ∧ ¬ p ≤ l := hs hp
    have hpm : p ≤ m := (Finset.le_sup (f := id) hp).trans ((le_max_right _ _).trans hm)
    exact prime_mem_factorial_offset hl hp'.1 (lt_of_not_ge hp'.2) hpm
  have hv : (v (m.factorial - l) l : ℕ∞) ≤ v_l l (m.factorial - l) := by
    unfold v_l
    exact (le_iSup (fun _ : l ≤ l => (v (m.factorial - l) l : ℕ∞)) (le_refl l)).trans
      (le_iSup (fun k => ⨆ _ : l ≤ k, (v (m.factorial - l) k : ℕ∞)) l)
  exact (ENat.natCast_lt_natCast.mpr (show b < v (m.factorial - l) l by omega)).trans_le hv

/-- A factorial offset above `M!` cannot arise from an index below `M`. -/
theorem main : H1 → H2 → type_of% @Erdos889.erdos_889.variants.general := by
  intro h1 h2 l
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro b
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ENat.tendsto_nhds_top_iff_natCast_lt.mp (h1 l) b)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp
    (ENat.tendsto_nhds_top_iff_natCast_lt.mp (h2 l) b))
  refine eventually_atTop.mpr ⟨max (M.factorial + 1) N, fun n hn => ?_⟩
  by_cases hr : n ∈ Set.range (fun m : ℕ => m.factorial - l)
  · obtain ⟨m, rfl⟩ := hr
    apply hM m
    by_contra! hlt
    have hfac := Nat.factorial_le hlt.le
    have hlarge := (le_max_left (M.factorial + 1) N).trans hn
    change M.factorial + 1 ≤ m.factorial - l at hlarge
    omega
  · exact hN n ((le_max_right _ _).trans hn) hr

end OMA.R_Erdos889_erdos_889_variants_general_R2

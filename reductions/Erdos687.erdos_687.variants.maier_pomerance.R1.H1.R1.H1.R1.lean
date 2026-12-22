import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1_H1_R1

open Asymptotics Erdos687 Filter
open scoped Classical

/-- Open sieve estimate. At some length on the desired scale, every partial
sieve leaves more points than the total capacity of the omitted primes. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∃ y : ℕ,
    (y : ℝ) ≤ C * ((x : ℝ) * Real.log x ^ (2 : ℝ)) ∧
    let z := x - x / (⌈Real.log x ^ (2 : ℕ)⌉₊ + 1)
    ∀ a : ℕ → ℕ,
      ((Finset.Ioc z x).filter Nat.Prime).card *
        (y / (z + 1) + 1) < ((Finset.Icc 1 y).filter fun m =>
          ∀ p : ℕ, p ≤ z → Nat.Prime p → ¬ Nat.ModEq p m (a p)).card

/-- Capacity bound for arbitrary finite families of moduli above z. -/
def H2 : Prop :=
  ∀ (z y : ℕ) (P S : Finset ℕ) (a : ℕ → ℕ),
    (∀ p ∈ P, z < p) →
    (∀ m ∈ S, m ≤ y ∧ ∃ p ∈ P, Nat.ModEq p m (a p)) →
    S.card ≤ P.card * (y / (z + 1) + 1)

lemma capacity : H2 := by
  intro z y P S a hp hs
  classical
  let f (m : ℕ) := if h : m ∈ S then (hs m h).2.choose else 0
  have hf (m : ℕ) (hm : m ∈ S) : f m ∈ P ∧ Nat.ModEq (f m) m (a (f m)) := by
    simp only [f, dif_pos hm]
    exact (hs m hm).2.choose_spec
  let T := P ×ˢ Finset.range (y / (z + 1) + 1)
  suffices S.card ≤ T.card by simpa [T] using this
  apply Finset.card_le_card_of_injOn (fun m => (f m, m / f m))
  · intro m hm
    exact Finset.mem_product.mpr ⟨(hf m hm).1, Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.div_le_div_right (hs m hm).1).trans
        (Nat.div_le_div_left (hp _ (hf m hm).1) (Nat.succ_pos z))))⟩
  · intro m hm n hn he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have h := (hf m hm).2
    rw [he₁] at h he₂
    have hr : m % f n = n % f n := h.trans (hf n hn).2.symm
    calc
      m = m % f n + f n * (m / f n) := (Nat.mod_add_div _ _).symm
      _ = n := by rw [hr, he₂, Nat.mod_add_div]

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩ hcap
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  obtain ⟨y, hy, hsurv⟩ := hx
  let z := x - x / (⌈Real.log x ^ (2 : ℕ)⌉₊ + 1)
  have bound : Y x ≤ y := by
    refine csSup_le ⟨0, fun _ => 0, by simp⟩ ?_
    rintro b ⟨a, ha⟩
    by_contra! hb
    apply (hsurv a).not_ge
    refine hcap z y _ _ a (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1) ?_
    intro m hm
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    obtain ⟨p, hpx, hprime, he⟩ := ha m (Finset.mem_Icc.mpr ⟨hl, hu.trans hb.le⟩)
    have hlt : z < p := lt_of_not_ge fun h => hs p h hprime he
    exact ⟨hu, p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hpx⟩, hprime⟩, he⟩
  simp only [Real.norm_eq_abs, Real.rpow_two] at *
  rw [abs_of_nonneg (show 0 ≤ (Y x : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (x : ℝ) * Real.log x ^ (2 : ℕ) by positivity)]
  exact (Nat.cast_le.mpr bound).trans hy

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R1_H1_R1

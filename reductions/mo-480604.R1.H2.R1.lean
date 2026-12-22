-- Credit: @MBimrose
import OMAReductions.R_mo_480604_R1

/-!
# A monotone Tauberian split of the cumulative-flux step

The merged reduction `mo-480604.R1` reduces the target to an eventual sign
condition `H1` on the insertion flux and to convergence of its partial sums
`H2`.  Here `H2` is split into a weak tail monotonicity hypothesis and a
Cesaro-mean hypothesis.  Each hypothesis is individually weaker than `H2`;
together they are equivalent to `H2`, and the standard monotone Tauberian
argument below recovers `H2`.
-/

namespace OMA.R_mo_480604_R1_H2_R1

open OMA.S_mo_480604 Filter
open scoped BigOperators Topology Classical

/-- The insertion flux used in `OMA.R_mo_480604_R1.H2`. -/
private noncomputable def flux (n : ℕ) : ℝ :=
  let F (k m : ℕ) (π : Equiv.Perm (Fin m)) := Finset.univ.filter fun s : Finset (Fin m) =>
    ∃ a b : Finset (Fin m), StrictMonoOn π (a : Set _) ∧ StrictAntiOn π (b : Set _) ∧
      s = (if k = 0 then a else if k = 1 then b else a ∪ b)
  let ins (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) :=
    (finSuccEquiv' (Fin.last n)).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)
  let gain (n : ℕ) (x : Fin (n+1) × Equiv.Perm (Fin n)) (k : ℕ) : ℤ :=
    if (F k n x.2).sup Finset.card < (F k (n+1) (ins n x)).sup Finset.card then 1 else 0
  (∑ x : Fin (n+1) × Equiv.Perm (Fin n), ((gain n x 2 - gain n x 0 - gain n x 1 : ℤ) : ℝ)) /
      ((n+1).factorial : ℝ)

/-- Partial sums of the insertion flux. -/
private noncomputable def partialSum (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, flux n

/-- Eventual weak monotonicity of the cumulative flux. -/
def H1 : Prop := ∀ᶠ n in atTop, partialSum n ≤ partialSum (n+1)

/-- The Cesaro mean of the cumulative flux tends to minus one half. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => ((N+1 : ℝ)⁻¹) * ∑ n ∈ Finset.range (N+1), partialSum n)
    atTop (𝓝 (-(1/2 : ℝ)))

lemma mono_tail {f : ℕ → ℝ} {M : ℕ} (hm : ∀ n ≥ M, f n ≤ f (n+1)) :
    ∀ {a b : ℕ}, M ≤ a → a ≤ b → f a ≤ f b := by
  intro a b ha hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact ih.trans (hm b (le_trans ha hab))

private lemma div_succ_tendsto_zero (C : ℝ) :
    Tendsto (fun N : ℕ => C / (N+1 : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := C)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [div_eq_mul_inv, mul_comm] using h

/-- A bounded-in-the-mean monotone Tauberian theorem: if a sequence is
eventually nondecreasing and its Cesaro averages converge to `L`, then the
sequence itself converges to `L`. -/
private lemma tendsto_of_cesaro_of_eventually_mono {f : ℕ → ℝ} {L : ℝ}
    (hm : ∀ᶠ n in atTop, f n ≤ f (n+1))
    (hc : Tendsto (fun N : ℕ => ((N+1 : ℝ)⁻¹) * ∑ n ∈ Finset.range (N+1), f n)
      atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  obtain ⟨M, hM⟩ := (eventually_atTop.1 hm)
  have mono : ∀ {a b : ℕ}, M ≤ a → a ≤ b → f a ≤ f b := mono_tail hM
  have havg : ∀ N : ℕ, ((N+1 : ℝ)⁻¹) * ∑ n ∈ Finset.range (N+1), f n =
      (∑ n ∈ Finset.range (N+1), f n) / (N+1 : ℝ) := by
    intro N; rw [div_eq_inv_mul]
  rw [tendsto_order] at hc ⊢
  obtain ⟨hc_low, hc_high⟩ := hc
  constructor
  · -- Lower eventual bound.
    intro a ha
    let mid : ℝ := (L + a) / 2
    have hamid : a < mid := by dsimp [mid]; linarith
    have hmidL : mid < L := by dsimp [mid]; linarith
    have hevMid : ∀ᶠ N : ℕ in atTop,
        mid < ((N+1 : ℝ)⁻¹) * ∑ n ∈ Finset.range (N+1), f n := hc_low mid hmidL
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ n ≥ N, f n ≤ a := by
      intro N
      by_contra h
      push_neg at h
      exact hnot (eventually_atTop.2 ⟨N, h⟩)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevMid
    let C : ℝ := ∑ k ∈ Finset.range M, f k
    let D : ℝ := C - (M : ℝ) * a
    have hD : Tendsto (fun N : ℕ => a + D / (N+1 : ℝ)) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add (div_succ_tendsto_zero D)
    have hevD : ∀ᶠ N : ℕ in atTop, a + D / (N+1 : ℝ) < mid :=
      (tendsto_order.1 hD).2 mid hamid
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hevD
    obtain ⟨n, hnN, hna⟩ := hfreq (max (max M N₀) N₁)
    have hnM : M ≤ n := by omega
    have hnN₀ : N₀ ≤ n := by omega
    have hnN₁ : N₁ ≤ n := by omega
    have hsum_le : ∑ k ∈ Finset.range (n+1), f k ≤ C + ((n+1-M : ℕ) : ℝ) * a := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun k => f k) (show M ≤ n+1 by omega)
      rw [← hsplit]
      have htail : ∑ k ∈ Finset.Ico M (n+1), f k ≤ ((Finset.Ico M (n+1)).card : ℝ) * a := by
        have hterm : ∀ k ∈ Finset.Ico M (n+1), f k ≤ a := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hkn : k ≤ n := by omega
          exact (mono hk.1 hkn).trans hna
        calc ∑ k ∈ Finset.Ico M (n+1), f k
            ≤ ∑ _k ∈ Finset.Ico M (n+1), a := Finset.sum_le_sum hterm
          _ = ((Finset.Ico M (n+1)).card : ℝ) * a := by simp
      have hsumM : (∑ k ∈ Finset.range M, f k) = C := rfl
      rw [hsumM]
      have hcard : ((Finset.Ico M (n+1)).card : ℝ) = ((n+1-M : ℕ) : ℝ) := by
        rw [Nat.card_Ico]
      rw [hcard] at htail
      exact add_le_add le_rfl htail
    have hcast : ((n+1-M : ℕ) : ℝ) = (n+1 : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub (show M ≤ n+1 by omega)]
      push_cast
      ring
    have hbound : ((n+1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (n+1), f k ≤ a + D / (n+1 : ℝ) := by
      have hpos : (0 : ℝ) < (n+1 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (inv_pos.2 hpos))
      have hcalc : ((n+1 : ℝ)⁻¹) * (C + ((n+1-M : ℕ) : ℝ) * a) =
          a + D / (n+1 : ℝ) := by
        rw [hcast]
        dsimp [D]
        field_simp [ne_of_gt hpos]
        ring
      rwa [hcalc] at hmul
    have h1 : mid < ((n+1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (n+1), f k := hN₀ n hnN₀
    have h2 : a + D / (n+1 : ℝ) < mid := hN₁ n hnN₁
    linarith
  · -- Upper eventual bound.
    intro b hb
    let mid : ℝ := (L + b) / 2
    have Lmid : L < mid := by dsimp [mid]; linarith
    have midb : mid < b := by dsimp [mid]; linarith
    have hevMid : ∀ᶠ N : ℕ in atTop,
        ((N+1 : ℝ)⁻¹) * ∑ n ∈ Finset.range (N+1), f n < mid := hc_high mid Lmid
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ n ≥ N, b ≤ f n := by
      intro N
      by_contra h
      push_neg at h
      exact hnot (eventually_atTop.2 ⟨N, fun n hn => lt_of_lt_of_le (h n hn) le_rfl⟩)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevMid
    obtain ⟨n, hnN, hnb⟩ := hfreq (max M N₀)
    have hnM : M ≤ n := by omega
    have hnN₀ : N₀ ≤ n := by omega
    let C : ℝ := ∑ k ∈ Finset.range n, f k
    let D : ℝ := C - (n : ℝ) * b
    have hD : Tendsto (fun N : ℕ => b + D / (N+1 : ℝ)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add (div_succ_tendsto_zero D)
    have hevD : ∀ᶠ N : ℕ in atTop, mid < b + D / (N+1 : ℝ) :=
      (tendsto_order.1 hD).1 mid midb
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hevD
    let N : ℕ := max (max n N₀) N₁
    have hNn : n ≤ N := by omega
    have hNN₀ : N₀ ≤ N := by omega
    have hNN₁ : N₁ ≤ N := by omega
    have hsum_ge : b + D / (N+1 : ℝ) ≤ ((N+1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N+1), f k := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun k => f k) (show n ≤ N+1 by omega)
      rw [← hsplit]
      have htail : ((Finset.Ico n (N+1)).card : ℝ) * b ≤ ∑ k ∈ Finset.Ico n (N+1), f k := by
        have hterm : ∀ k ∈ Finset.Ico n (N+1), b ≤ f k := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          exact hnb.trans (mono hnM hk.1)
        calc ((Finset.Ico n (N+1)).card : ℝ) * b
            = ∑ _k ∈ Finset.Ico n (N+1), b := by simp
          _ ≤ ∑ k ∈ Finset.Ico n (N+1), f k := Finset.sum_le_sum hterm
      have hcard : ((Finset.Ico n (N+1)).card : ℝ) = (N+1 : ℝ) - (n : ℝ) := by
        rw [Nat.card_Ico, Nat.cast_sub (show n ≤ N+1 by omega)]
        push_cast
        ring
      rw [hcard] at htail
      have hpos : (0 : ℝ) < (N+1 : ℝ) := by positivity
      have hCeq : C = ∑ k ∈ Finset.range n, f k := rfl
      have hge : C + ((N+1 : ℝ) - (n : ℝ)) * b ≤
          ∑ k ∈ Finset.range n, f k + ∑ k ∈ Finset.Ico n (N+1), f k := by
        rw [hCeq]; linarith
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt (inv_pos.2 hpos))
      have hcalc : ((N+1 : ℝ)⁻¹) * (C + ((N+1 : ℝ) - (n : ℝ)) * b) =
          b + D / (N+1 : ℝ) := by
        dsimp [D]
        field_simp [ne_of_gt hpos]
        ring
      rwa [hcalc] at hmul
    have h1 : mid < b + D / (N+1 : ℝ) := hN₁ N hNN₁
    have h2 : ((N+1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (N+1), f k < mid := hN₀ N hNN₀
    linarith

theorem main : H1 → H2 → OMA.R_mo_480604_R1.H2 := by
  intro hw hc
  dsimp only [OMA.R_mo_480604_R1.H2]
  change Tendsto partialSum atTop (𝓝 (-(1/2 : ℝ)))
  apply tendsto_of_cesaro_of_eventually_mono
  · exact hw
  · exact hc

end OMA.R_mo_480604_R1_H2_R1

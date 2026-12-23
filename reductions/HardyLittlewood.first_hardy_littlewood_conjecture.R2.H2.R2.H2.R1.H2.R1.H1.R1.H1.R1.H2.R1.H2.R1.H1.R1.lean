import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1: Selberg Squarefree-Coprime Reduction

This reduction simplifies the Selberg main quadratic form `parent.H1` by restricting the sieve
weights `lam` to integers `d` that are squarefree and coprime to `W`:
- `H1`: Pure multiplicative Selberg quadratic form with local density
  `2 ^ (Nat.lcm d₁ d₂).primeFactors.card / Nat.lcm d₁ d₂`.
- `H2`: Exact local root-count equality for squarefree `q` coprime to `W` once `W` is divisible by
  all primes up to `m i₁ + m i₂`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset
open scoped Topology

/-- Pure multiplicative Selberg quadratic form over squarefree weights coprime to `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let z := Nat.sqrt (Nat.sqrt N)
      ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
        (∀ d, ¬ (Squarefree d ∧ Nat.Coprime d W) → lam d = 0) ∧
        (Real.log ((N : ℝ) + 2)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card /
                ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ C

/-- Exact local root-count equality for squarefree `q` coprime to `W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), Function.Injective m →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ (W : ℕ), 0 < W → (∀ p, p.Prime → p ≤ m i₁ + m i₂ → p ∣ W) →
    ∀ (r : ZMod W), ∀ q : ℕ, 0 < q → Squarefree q → Nat.Coprime q W →
      ((Finset.range (W * q)).filter (fun x : ℕ =>
        (x : ZMod W) = r ∧ q ∣ (x + m i₁) * (x + m i₂))).card = 2 ^ q.primeFactors.card

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  intro x hx
  by_contra hnu
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    exact hne (zero_dvd_iff.mp hx)
  have hx1 : x ≠ 1 := by
    intro h1
    exact hnu (h1 ▸ isUnit_one)
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hpp : p ^ 2 ∣ Nat.lcm a b := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hpx hpx) hx
  have hle : 2 ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hne).mp hpp
  rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply] at hle
  rcases le_max_iff.mp hle with hle_a | hle_b
  · have hdvd : p * p ∣ a := by
      rw [← sq]
      exact (hp.pow_dvd_iff_le_factorization ha0).mpr hle_a
    exact hp.ne_one (Nat.isUnit_iff.mp (ha p hdvd))
  · have hdvd : p * p ∣ b := by
      rw [← sq]
      exact (hp.pow_dvd_iff_le_factorization hb0).mpr hle_b
    exact hp.ne_one (Nat.isUnit_iff.mp (hb p hdvd))

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 k m _hzero _heven hinj _hlocal i₁ i₂ h12
  set M : ℕ := m i₁ + m i₂
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.Icc 3 M).filter Nat.Prime).attach.map
      ⟨fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).1⟩,
        fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  refine Filter.eventually_atTop.mpr ⟨s₀, ?_⟩
  intro s hs
  dsimp only
  set W : ℕ := 2 * ∏ q ∈ s, (q : ℕ)
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have hWdiv : ∀ p : ℕ, p.Prime → p ≤ M → p ∣ W := by
    intro p hp hpM
    by_cases hp2 : p = 2
    · rw [hp2]
      exact dvd_mul_right 2 _
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have hmem_filt : p ∈ (Finset.Icc 3 M).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpM⟩, hp⟩
      have hmem_s₀ : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s₀ := by
        rw [Finset.mem_map]
        exact ⟨⟨p, hmem_filt⟩, Finset.mem_attach _ _, rfl⟩
      have hmem_s : (⟨p, hp, hp3⟩ : {q : ℕ // q.Prime ∧ 3 ≤ q}) ∈ s := hs hmem_s₀
      have hdvd_prod : p ∣ ∏ q ∈ s, (q : ℕ) :=
        Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hmem_s
      exact dvd_mul_of_dvd_right hdvd_prod 2
  intro r _hr
  obtain ⟨C, hC, hN⟩ := hH1 W hWpos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN] with N hN_ex
  obtain ⟨lam, hlam1, hlam_bd, hlam_supp, hquad⟩ := hN_ex
  refine ⟨lam, hlam1, hlam_bd, ?_⟩
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hsum_eq :
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          ((((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
            (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ) /
            ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          ((2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card /
            ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro d₁ hd₁
    apply Finset.sum_congr rfl
    intro d₂ hd₂
    by_cases h1 : Squarefree d₁ ∧ Nat.Coprime d₁ W
    · by_cases h2 : Squarefree d₂ ∧ Nat.Coprime d₂ W
      · have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
        have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
        have hq_pos : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')
        have hq_sqf : Squarefree (Nat.lcm d₁ d₂) := squarefree_lcm h1.1 h2.1
        have hq_cop : Nat.Coprime (Nat.lcm d₁ d₂) W :=
          (h1.2.mul_left h2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        have hcard := hH2 m hinj i₁ i₂ h12 W hWpos hWdiv r (Nat.lcm d₁ d₂) hq_pos hq_sqf hq_cop
        rw [hcard]
        push_cast
        rfl
      · rw [hlam_supp d₂ h2, mul_zero, zero_mul, zero_mul]
    · rw [hlam_supp d₁ h1, zero_mul, zero_mul, zero_mul]
  rw [hsum_eq]
  exact hquad

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

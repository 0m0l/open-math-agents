import FormalConjectures.ErdosProblems.«241»
import Mathlib

-- Reduction Erdos241.erdos_241.R3 of Erdős Problem 241
-- Credit: @jsk1004ha

/-!
# Prime-Cube Normalized Balanced Wide Reduction for Erdős Problem 241

This reduction splits `Erdos241.erdos_241` (`f(N, 3) ~ N^(1/3)`) into four independent
components:

* `H1` (proved): Bose-Chowla algebraic lower bound at prime cubes, `p ≤ Erdos241.f (p ^ 3) 3`.
* `H2` (proved): Short-interval prime density (`∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∃ p prime, n < p ≤ (1 + δ) n`),
  which interpolates both `H1` from below and `H4` from above in `main`.
* `H3` (proved): Combinatorial normalization for `B_3` subsets `A ⊆ [1, M]` (`M ≥ 24`), yielding
  either `|A|^3 ≤ M` or a translated/reflected `B_3` set `B ⊆ [0, M]` with `0 ∈ B`, wide diameter
  `> M / 24`, reflection balance `2 * ∑ x ∈ B, x ≤ |B| * M`, sorted-triple uniqueness, and
  signed-difference multiplicity `≤ 2` off `B`.
* `H4` (irreducible open core): Prime-cube normalized wide balanced upper bound
  `|B| ≤ (1 + o(1)) * p` for `B ⊆ [0, p ^ 3]`.
-/

namespace OMA.R_Erdos241_erdos_241_R3

open Filter Finset
open scoped Asymptotics

/-- Bose-Chowla prime-cube lower bound: every prime `p` gives a `B_3` subset of `[1, p^3]`
of cardinality `p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Erdos241.f (p ^ 3) 3

/-- Short-interval prime density: for every `δ > 0`, every sufficiently large `n` has a prime
`p` in `(n, (1 + δ) * n]`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (1 + δ) * (n : ℝ)

/-- Combinatorial normalization, reflection balance, and signed-difference multiplicity cap for
`B_3` sets `A ⊆ [1, M]` (`M ≥ 24`): either `|A|^3 ≤ M`, or some translation/reflection produces a
`B_3` set `B ⊆ [0, M]` with `0 ∈ B`, diameter `> M / 24`, `2 * ∑ x ∈ B, x ≤ |B| * M`, sorted-triple
uniqueness, and `|{ (a, b, c) ∈ B^3 : a + b - c = u }| ≤ 2` for every `u ∉ B`. -/
def H3 : Prop :=
  ∀ (M : ℕ) (A : Finset ℕ), 24 ≤ M → A ⊆ Finset.Icc 1 M →
    (∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) →
    A.card ^ 3 ≤ M ∨
      ∃ B : Finset ℕ, B.card = A.card ∧ 0 ∈ B ∧ B ⊆ Finset.Icc 0 M ∧
        (∃ d ∈ B, M / 24 < d) ∧
        2 * (∑ x ∈ B, x) ≤ B.card * M ∧
        (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
          a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
          a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
          a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∧
        (∀ u : ℤ, (∀ x ∈ B, u ≠ (x : ℤ)) →
          ((B ×ˢ B ×ˢ B).filter (fun t ↦ (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)).card ≤ 2)

/-- Open additive-combinatorial core: normalized wide balanced `B_3` subsets of `[0, p^3]` with
off-set signed-difference multiplicity `≤ 2` have size at most `(1 + o(1)) * p`. -/
def H4 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ p, 0 ≤ ε p) ∧
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∀ B : Finset ℕ, 0 ∈ B → B ⊆ Finset.Icc 0 (p ^ 3) →
        (∃ d ∈ B, p ^ 3 / 24 < d) →
        2 * (∑ x ∈ B, x) ≤ B.card * p ^ 3 →
        (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
          a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
          a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
          a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) →
        (∀ u : ℤ, (∀ x ∈ B, u ≠ (x : ℤ)) →
          ((B ×ˢ B ×ˢ B).filter (fun t ↦ (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)).card ≤ 2) →
        (B.card : ℝ) ≤ (1 + ε p) * (p : ℝ)

lemma monotone_f : Monotone (fun N : ℕ ↦ Erdos241.f N 3) := by
  classical
  intro M N hMN
  unfold Erdos241.f
  apply Finset.sup_mono
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨hA.1.trans (Finset.Icc_subset_Icc_right hMN), hA.2⟩

lemma rpow_third_cubed (N : ℕ) : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

lemma lower_asymptotic (h1 : H1) (h2 : H2) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (1 - c) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (Erdos241.f N 3 : ℝ) := by
  let δ := min (c / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδc : δ ≤ c := (min_le_left _ _).trans (by linarith)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n₀, hn₀⟩ := h2 δ hδ
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun N : ℕ ↦ (1 - δ) * (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hδ₁)).mpr hroot
  filter_upwards [(tendsto_nat_floor_atTop.comp hscaled).eventually_ge_atTop n₀] with N hN
  let rootN : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  let t : ℝ := (1 - δ) * rootN
  have hroot₀ : 0 ≤ rootN := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hδ₁.le) hroot₀
  obtain ⟨p, hpp, hpt, hpδ⟩ := hn₀ ⌊t⌋₊ hN
  have hp_gt : t < (p : ℝ) := (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast Nat.succ_le_of_lt hpt)
  have hp_le : (p : ℝ) ≤ rootN := calc
    (p : ℝ) ≤ (1 + δ) * (⌊t⌋₊ : ℝ) := hpδ
    _ ≤ (1 + δ) * t := mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by linarith)
    _ = (1 - δ ^ 2) * rootN := by dsimp [t]; ring
    _ ≤ rootN := by nlinarith [mul_nonneg (sq_nonneg δ) hroot₀]
  have hcubed : p ^ 3 ≤ N := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p) hp_le 3
    rw [rpow_third_cubed] at h
    exact_mod_cast h
  have hf : p ≤ Erdos241.f N 3 := (h1 p hpp).trans (monotone_f hcubed)
  calc
    (1 - c) * rootN ≤ t := mul_le_mul_of_nonneg_right (by linarith) hroot₀
    _ ≤ (p : ℝ) := hp_gt.le
    _ ≤ (Erdos241.f N 3 : ℝ) := by exact_mod_cast hf

lemma upper_asymptotic (h2 : H2) (h3 : H3) (h4 : H4) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (Erdos241.f N 3 : ℝ) ≤ (1 + c) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  classical
  let c' := min (c / 3) (1 / 4)
  have hc' : 0 < c' := lt_min (by positivity) (by norm_num)
  have hc'₁ : c' ≤ 1 / 4 := min_le_right _ _
  have hc'c : c' ≤ c / 3 := min_le_left _ _
  obtain ⟨ε, hεo, hεpos, hH4⟩ := h4
  obtain ⟨n₀, hn₀⟩ := h2 c' hc'
  have hε_bound : ∀ᶠ p : ℕ in atTop, ε p ≤ c' := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hεo hc'] with p hp
    rw [norm_one, mul_one, Real.norm_of_nonneg (hεpos p)] at hp
    exact hp
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hε_bound.and hH4)
  let M₀ : ℕ := max n₀ (max P₀ 3)
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_nat_floor_atTop.comp hroot).eventually_ge_atTop M₀] with N hN
  let rootN : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hroot₀ : 0 ≤ rootN := Real.rpow_nonneg (Nat.cast_nonneg N) _
  let m : ℕ := ⌊rootN⌋₊
  have hm_n₀ : n₀ ≤ m := (le_max_left _ _).trans hN
  have hm_P₀ : P₀ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hm_3 : 3 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨p, hpp, hmp, hp_le⟩ := hn₀ m hm_n₀
  have hp_P₀ : P₀ ≤ p := hm_P₀.trans hmp.le
  obtain ⟨hεp, hpH4⟩ := hP₀ p hp_P₀
  have hN_lt_p3 : N < p ^ 3 := by
    have h1 : rootN < (p : ℝ) := (Nat.lt_floor_add_one rootN).trans_le (by exact_mod_cast Nat.succ_le_of_lt hmp)
    have h2' : (N : ℝ) < (p : ℝ) ^ 3 := by
      calc
        (N : ℝ) = rootN ^ 3 := (rpow_third_cubed N).symm
        _ < (p : ℝ) ^ 3 := pow_lt_pow_left₀ h1 hroot₀ (by norm_num)
    exact_mod_cast h2'
  have h24_le : 24 ≤ p ^ 3 := by
    have hp4 : 4 ≤ p := by omega
    have h64 : 4 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp4 3
    omega
  let T : ℝ := (1 + c') * (p : ℝ)
  have hT_nonneg : 0 ≤ T := mul_nonneg (by linarith) (Nat.cast_nonneg p)
  have hf_le_floor : Erdos241.f N 3 ≤ ⌊T⌋₊ := by
    unfold Erdos241.f
    apply Finset.sup_le
    intro A hA
    obtain ⟨hA_sub, hA_B3⟩ := Finset.mem_filter.mp hA
    have hA_Icc : A ⊆ Finset.Icc 1 (p ^ 3) :=
      (Finset.mem_powerset.mp hA_sub).trans (Finset.Icc_subset_Icc_right hN_lt_p3.le)
    apply Nat.le_floor
    rcases h3 (p ^ 3) A h24_le hA_Icc hA_B3 with hsmall | ⟨B, hBcard, h0B, hBIcc, hwide, hbal, hB3, hdiff⟩
    · have hA_le_p : A.card ≤ p := by
        by_contra hlt
        push Not at hlt
        have : p ^ 3 < A.card ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
        omega
      calc
        (A.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hA_le_p
        _ ≤ T := by dsimp [T]; nlinarith [mul_nonneg hc'.le (Nat.cast_nonneg p)]
    · have hB_bound : (B.card : ℝ) ≤ (1 + ε p) * (p : ℝ) :=
        hpH4 hpp B h0B hBIcc hwide hbal hB3 hdiff
      calc
        (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hBcard.symm
        _ ≤ (1 + ε p) * (p : ℝ) := hB_bound
        _ ≤ T := by dsimp [T]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
  have hp_root : (p : ℝ) ≤ (1 + c') * rootN := calc
    (p : ℝ) ≤ (1 + c') * (m : ℝ) := hp_le
    _ ≤ (1 + c') * rootN := mul_le_mul_of_nonneg_left (Nat.floor_le hroot₀) (by linarith)
  have hprod : (1 + c') * (1 + c') ≤ 1 + c := by
    nlinarith
  calc
    (Erdos241.f N 3 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hf_le_floor
    _ ≤ T := Nat.floor_le hT_nonneg
    _ = (1 + c') * (p : ℝ) := rfl
    _ ≤ (1 + c') * ((1 + c') * rootN) := mul_le_mul_of_nonneg_left hp_root (by linarith)
    _ = ((1 + c') * (1 + c')) * rootN := by ring
    _ ≤ (1 + c) * rootN := mul_le_mul_of_nonneg_right hprod hroot₀

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos241.erdos_241 := by
  intro h1 h2 h3 h4
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [lower_asymptotic h1 h2 c hc, upper_asymptotic h2 h3 h4 c hc] with N hlo hhi
  have hP : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hP, abs_le]
  constructor <;> linarith

end OMA.R_Erdos241_erdos_241_R3

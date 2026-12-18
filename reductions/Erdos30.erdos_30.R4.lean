import FormalConjectures.ErdosProblems.«30»
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R4 of Erdős Problem 30
-- Credit: @Lexovian

/-!
# 48-step linear-ramp `0.9812 N^(1/4)` bound, Chebyshev `ψ → θ` BHP stripping, and stride-6 reduction

This root reduction of `Erdos30.erdos_30` (`∀ ε > 0, h(N) - √N = O_ε(N^ε)`) proves unconditionally
in Lean 4 (`0 sorry`, `decide +kernel`):
1. **Single-scalar 48-step asymmetric linear-ramp Sidon certificate** (`single_scalar_ramp_poly_bound`
   and `sidon_diameter_k48_ramp`), verified in `O(dim)` via the two-state sliding recurrence
   `checkRampGo` (`excess = 323344570461`, asymptotic `N^(1/4)` constant `0.94287553`), establishing
   unconditionally for every `N ≥ 10^18`:
   $$(Erdos30.h\ N : \mathbb{R}) \le \sqrt{N} + \frac{2453}{2500} N^{1/4} = \sqrt{N} + 0.9812\, N^{1/4}$$
   (`h_upper_quarter_pow`), strictly beating Carter–Hunter–O'Bryant (`0.98183`) and closing the
   entire upper-bound regime `ε ≥ 1/4` (including the quarter-power endpoint `ε = 1/4`).
2. **General Prime-Power Bose Sidon Theorem** (`bose_sidon`): for every prime power `q = p^r`
   (`IsPrimePow q`), `q ≤ Erdos30.h (q^2 - 1)` via discrete logarithms in `(GaloisField p (2 * r))ˣ`.
3. **Unconditional Chebyshev `ψ → θ` prime-power stripping and BHP `21/40` transfer**:
   using `Chebyshev.psi_sub_theta_le_mul_sqrt`, the single-exponent Baker–Harman–Pintz (2001)
   short-interval `Chebyshev.psi` bound at `21/40` yields genuine primes `p ∈ [m - m^(2ε), m]` for
   all `ε ∈ [21/80, 1/2)`, while `ε ≥ 1/2` is closed unconditionally.
4. **Exact prime-power extraction from `Chebyshev.psi`** (`exists_primePow_of_psi_lt`) and
   **stride-6 square interpolation**, reducing `Erdos30.erdos_30` to three clean hypotheses:
   - `H1`: Published unconditional Baker–Harman–Pintz (2001) `Chebyshev.psi` lower bound at `21/40`.
   - `H2`: Sub-BHP (`0 < δ < 21/40`) short-interval `Chebyshev.psi` strict growth.
   - `H3`: Strictly sub-quarter-power (`0 < δ < 1/2`) Sidon upper bound at stride-6 squares `(6 * s)^2`.
-/

namespace OMA.R_Erdos30_erdos_30_R4

open Finset Filter
open scoped Asymptotics

/-- Published unconditional Baker–Harman–Pintz (2001) short-interval `Chebyshev.psi` lower bound at
the single exponent `21/40`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ((21 : ℝ) / 40) / 2 ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40))

/-- Sub-BHP short-interval `Chebyshev.psi` strict growth on `0 < δ < 21/40`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ) < Chebyshev.psi (n : ℝ)

/-- Strictly sub-quarter-power (`0 < δ < 1/2`) Sidon upper bound at stride-6 squares `(6 * s)^2`. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ s : ℕ, K ≤ s →
    (Erdos30.h ((6 * s) ^ 2) : ℝ) ≤ 6 * (s : ℝ) + (6 * (s : ℝ)) ^ δ

section Proof

-- ============================================================================
-- Section 1: Basic Sidon extremal helpers & General Prime-Power Bose Theorem
-- ============================================================================

private lemma card_le_h {N : ℕ} {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) : A.card ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hS⟩)

private lemma h_mono {M N : ℕ} (hMN : M ≤ N) : Erdos30.h M ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_mono
  intro B hB
  rw [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
  exact ⟨hB.1.trans (Finset.Icc_subset_Icc_right hMN), hB.2⟩

private lemma exists_sidon_card_eq_h (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  set S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp [IsSidon]⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

private lemma add_pow_prime_pow {p n : ℕ} [Fact p.Prime]
    (r : ℕ) (x y : GaloisField p n) :
    (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact add_pow_char (x ^ (p ^ r)) (y ^ (p ^ r)) p

private lemma bose_sidon {q : ℕ} (hq : IsPrimePow q) : q ≤ Erdos30.h (q ^ 2 - 1) := by
  classical
  obtain ⟨p, r, hp_prime, hr, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  set q : ℕ := p ^ r
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (2 * r)
  let : Fintype L := Fintype.ofFinite (GaloisField p (2 * r))
  have hcardL : Nat.card L = q ^ 2 := by
    rw [GaloisField.card p (2 * r) (by omega), mul_comm 2 r, pow_mul]
  have hq2 : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hcardU : Nat.card Lˣ = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hg_pow_ne : (g : L) ^ q ≠ (g : L) := by
    intro heq
    have h1 : g ^ (q - 1) = 1 := by
      apply Units.ext
      have hmul : (g : L) ^ (q - 1) * (g : L) = 1 * (g : L) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq, one_mul]
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd : orderOf g ∣ q - 1 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hq_sq : 4 ≤ q ^ 2 := by nlinarith
    have hle' : q ^ 2 ≤ q := by omega
    nlinarith
  have hadd_pow : ∀ x y : L, (x + y) ^ q = x ^ q + y ^ q := fun x y =>
    add_pow_prime_pow r (x : GaloisField p (2 * r)) (y : GaloisField p (2 * r))
  let F : Finset L := insert 0 ((Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L))
  have hF_fix : ∀ c ∈ F, c ^ q = c := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with rfl | ⟨k, _, rfl⟩
    · exact zero_pow (by omega)
    · have hbase : (g ^ (q + 1)) ^ q = g ^ (q + 1) := by
        rw [← pow_mul]
        have hexp : (q + 1) * q = (q ^ 2 - 1) + (q + 1) := by
          zify [show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hexp, pow_add, ← hord, pow_orderOf_eq_one, one_mul]
      have hpow : ((g ^ (q + 1)) ^ k) ^ q = (g ^ (q + 1)) ^ k := by
        rw [← pow_mul, mul_comm k q, pow_mul, hbase]
      exact_mod_cast congrArg Units.val hpow
  have hF_card : F.card = q := by
    have h0 : (0 : L) ∉ (Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k _ hk
      exact Units.ne_zero _ hk
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rw [Finset.card_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (by omega)).symm
      have hu : (g ^ (q + 1)) ^ k₁ = (g ^ (q + 1)) ^ k₂ := Units.ext heq
      have h1 : g ^ ((q + 1) * (k₂ - k₁)) = 1 := by
        rw [pow_mul]
        have hmul : (g ^ (q + 1)) ^ k₁ * (g ^ (q + 1)) ^ (k₂ - k₁) = (g ^ (q + 1)) ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hu]
        exact mul_left_cancel hmul
      have hdvd : q ^ 2 - 1 ∣ (q + 1) * (k₂ - k₁) := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      rw [hfac] at hdvd
      have hdvd' : q - 1 ∣ k₂ - k₁ := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  have hne_zero : ∀ c ∈ F, (g : L) + c ≠ 0 := by
    intro c hc hzero
    have h1 : ((g : L) + c) ^ q = 0 := by rw [hzero, zero_pow (by omega)]
    rw [hadd_pow, hF_fix c hc] at h1
    apply hg_pow_ne
    linear_combination h1 - hzero
  have hex_log : ∀ c ∈ F, ∃ a ∈ Finset.Icc 1 (q ^ 2 - 1), (g : L) ^ a = (g : L) + c := by
    intro c hc
    let u : Lˣ := Units.mk0 ((g : L) + c) (hne_zero c hc)
    obtain ⟨m, hm⟩ := hg u
    have hpos : 0 < orderOf g := by
      rw [hord]; have : 4 ≤ q ^ 2 := by nlinarith
      omega
    have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
    have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hpos)
    set k : ℕ := (m % (orderOf g : ℤ)).toNat
    have hk_lt : k < q ^ 2 - 1 := by
      have : k < orderOf g := by dsimp [k]; zify; rwa [Int.toNat_of_nonneg hnn]
      exact this.trans_eq hord
    have hgk : g ^ k = u := by
      dsimp [k]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]
      exact hm
    by_cases hk0 : k = 0
    · refine ⟨q ^ 2 - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      have hu1 : u = 1 := by rw [← hgk, hk0, pow_zero]
      have hg1 : g ^ (q ^ 2 - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
      simpa [u] using congrArg Units.val (hg1.trans hu1.symm)
    · refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa [u] using congrArg Units.val hgk
  let f : L → ℕ := fun c ↦ if hc : c ∈ F then Classical.choose (hex_log c hc) else 0
  have hf_mem : ∀ c ∈ F, f c ∈ Finset.Icc 1 (q ^ 2 - 1) := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).1
  have hf_pow : ∀ c ∈ F, (g : L) ^ f c = (g : L) + c := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).2
  let A : Finset ℕ := F.image f
  have hA_sub : A ⊆ Finset.Icc 1 (q ^ 2 - 1) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact hf_mem c hc
  have hA_card : A.card = q := by
    rw [Finset.card_image_of_injOn, hF_card]
    intro c₁ hc₁ c₂ hc₂ heq
    have hp1 := hf_pow c₁ hc₁
    have hp2 := hf_pow c₂ hc₂
    rw [heq] at hp1
    exact add_left_cancel (hp1.symm.trans hp2)
  have hA_sidon : IsSidon (A : Set ℕ) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [A, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁, rfl⟩ := ha₁
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨c₂, hc₂, rfl⟩ := ha₂
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hprod : ((g : L) + c₁) * ((g : L) + c₂) = ((g : L) + d₁) * ((g : L) + d₂) := by
      rw [← hf_pow c₁ hc₁, ← hf_pow c₂ hc₂, ← hf_pow d₁ hd₁, ← hf_pow d₂ hd₂,
        ← pow_add, ← pow_add, hsum]
    have hlin : (c₁ + c₂) * (g : L) + c₁ * c₂ = (d₁ + d₂) * (g : L) + d₁ * d₂ := by
      linear_combination hprod
    have hlin_q : (c₁ + c₂) * (g : L) ^ q + c₁ * c₂ = (d₁ + d₂) * (g : L) ^ q + d₁ * d₂ := by
      have h := congrArg (fun x : L ↦ x ^ q) hlin
      simp only [hadd_pow, mul_pow, hF_fix c₁ hc₁, hF_fix c₂ hc₂, hF_fix d₁ hd₁, hF_fix d₂ hd₂] at h
      exact h
    have hdiff : (c₁ + c₂ - (d₁ + d₂)) * ((g : L) ^ q - (g : L)) = 0 := by
      linear_combination hlin_q - hlin
    have hsum_c : c₁ + c₂ = d₁ + d₂ := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact (hg_pow_ne (sub_eq_zero.mp h)).elim
    have hprod_c : c₁ * c₂ = d₁ * d₂ := by
      linear_combination hlin - (g : L) * hsum_c
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_c - hprod_c
    rcases mul_eq_zero.mp hquad with h | h
    · have h1 : c₁ = d₁ := sub_eq_zero.mp h
      have h2 : c₂ = d₂ := by linear_combination hsum_c - h1
      exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
    · have h1 : c₁ = d₂ := sub_eq_zero.mp h
      have h2 : c₂ = d₁ := by linear_combination hsum_c - h1
      exact Or.inr ⟨congrArg f h1, congrArg f h2⟩
  exact hA_card.symm.trans_le (card_le_h hA_sidon hA_sub)

-- ============================================================================
-- Section 2: 48-step single-scalar linear-ramp Sidon bound (`0.9812 * N^(1/4)`)
-- ============================================================================

private def wChunks : List (List ℕ) := [
  [2084, 4211, 6382, 8598, 10860, 13170, 15528, 17934, 20391, 22900, 25460, 28032, 30742, 33466, 36246, 39085, 41982, 44940, 47960, 51042, 54189, 57401, 60679, 64028, 67445, 70933, 74495, 78130, 81841, 85629, 89497, 93444, 97474, 101588, 105788, 110075],
  [114452, 118920, 123481, 128136, 132889, 137741, 142694, 147750, 152912, 158181, 163559, 169050, 72572, 74041, 75495, 76935, 78359, 79765, 81153, 82520, 83865, 85188, 86485, 87745, 89000, 90214, 91396, 92545, 93659, 94735, 95773, 96769, 97721, 98628, 99487, 100296],
  [101051, 101751, 102393, 102975, 103492, 103943, 104325, 104634, 104867, 105021, 105092, 105078, 104974, 104776, 104482, 104086, 103585, 102974, 102250, 101407, 100442, 99349, 98123, 96760, 95254, 95725, 96178, 96609, 97019, 97408, 97775, 98122, 98447, 98750, 99025, 99293],
  [99535, 99754, 99953, 100131, 100289, 100428, 100546, 100646, 100726, 100789, 100834, 100862, 100874, 100870, 100852, 100820, 100775, 100718, 100651, 100574, 100490, 100399, 100302, 100203, 100101, 99999, 99900, 99804, 99715, 99635, 99565, 99509, 99470, 99449, 99451, 99479],
  [99535, 99625, 99706, 99780, 99846, 99905, 99957, 100002, 100041, 100070, 100094, 100124, 100142, 100154, 100163, 100167, 100168, 100165, 100160, 100152, 100141, 100129, 100115, 100100, 100085, 100068, 100051, 100035, 100018, 100003, 99988, 99974, 99961, 99950, 99941, 99933],
  [99928, 99924, 99923, 99923, 99926, 99930, 99936, 99944, 99952, 99963, 99974, 99985, 99995, 100005, 100013, 100019, 100024, 100028, 100030, 100032, 100032, 100021, 100031, 100030, 100028, 100026, 100023, 100019, 100017, 100014, 100011, 100008, 100005, 100002, 99999, 99997],
  [99994, 99993, 99991, 99990, 99989, 99988, 99988, 99988, 99988, 99989, 99990, 99991, 99992, 99993, 99995, 99996, 99998, 99999, 100001, 100002, 100003, 100004, 100005, 100006, 100006, 100006, 100006, 100006, 100006, 100006, 100000, 100000, 100000, 100002, 100003, 100002],
  [100002, 100001, 100001, 100000, 100000, 99999, 99999, 99999, 99999, 99998, 99998, 99998, 99998, 99998, 99999, 99999, 99998, 99999, 99999, 100000, 100000, 100000, 100000, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100001, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  [100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
]

private def wList : List ℕ := wChunks.flatten
private def extList : List ℕ := wList ++ List.replicate 48 100000
private def wVal (b : ℕ) : ℕ := if b < 432 then wList.getD b 0 else 100000

private def sumSqList : List ℕ → ℕ
  | [] => 0
  | v :: vs => v * v + sumSqList vs

private def rampAux : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, c => c * v + rampAux vs (c + 1)

private def sumTake48 (xs : List ℕ) : ℕ := (xs.take 48).sum
private def rampTake48 (xs : List ℕ) : ℕ := rampAux (xs.take 48) 1

private def checkRampGo : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, s1, 0 => decide (117600000 ≤ s1)
  | wIn :: ins, wOut :: outs, s0, s1, rem + 1 =>
    decide (117600000 ≤ s1) &&
      checkRampGo ins outs (s0 + wIn - wOut) (s1 + 48 * wIn - s0) rem
  | _, _, _, _, _ => false

private def checkRampCert : Bool :=
  checkRampGo (extList.drop 48) extList (sumTake48 extList) (rampTake48 extList) 432

private theorem hWListLen : wList.length = 432 := by decide +kernel
private theorem hSumSqVal : sumSqList wList = 3840000000000 + 323344570461 := by decide +kernel
private theorem hRampCertOk : checkRampCert = true := by decide +kernel

private lemma rampAux_succ (ls : List ℕ) :
    ∀ c : ℕ, rampAux ls (c + 1) = rampAux ls c + ls.sum := by
  induction ls with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [rampAux, List.sum_cons, ih (c + 1)]
    ring

private lemma rampAux_append_singleton (ls : List ℕ) (a : ℕ) :
    ∀ c : ℕ, rampAux (ls ++ [a]) c = rampAux ls c + (c + ls.length) * a := by
  induction ls with
  | nil => intro c; simp [rampAux]
  | cons v vs ih =>
    intro c
    simp only [List.cons_append, rampAux, List.length_cons, ih (c + 1)]
    ring

private lemma rampAux_eq_finset_sum (ys : List ℕ) :
    ∀ c : ℕ, rampAux ys c = ∑ q ∈ Finset.range ys.length, (c + q) * ys.getD q 0 := by
  induction ys with
  | nil => intro _; simp [rampAux]
  | cons v vs ih =>
    intro c
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, rampAux, ih (c + 1)]
    have hcongr : ∑ k ∈ Finset.range vs.length, (c + 1 + k) * vs.getD k 0 =
        ∑ k ∈ Finset.range vs.length, (c + (k + 1)) * vs.getD k 0 := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcongr]
    omega

private lemma step_sums_48 (wOut : ℕ) (ts : List ℕ) (hlen : 48 ≤ ts.length) :
    let a := ts[47]'(by omega)
    sumTake48 (wOut :: ts) + a - wOut = sumTake48 ts ∧
      rampTake48 (wOut :: ts) + 48 * a - sumTake48 (wOut :: ts) = rampTake48 ts := by
  intro a
  have htake1 : (wOut :: ts).take 48 = wOut :: ts.take 47 := rfl
  have h47 : 47 < ts.length := by omega
  have htake2 : ts.take 48 = ts.take 47 ++ [a] := List.take_succ_eq_append_getElem h47
  have hlen47 : (ts.take 47).length = 47 := by simp [Nat.min_eq_left (by omega : 47 ≤ ts.length)]
  have hs0_1 : sumTake48 (wOut :: ts) = wOut + (ts.take 47).sum := by simp [sumTake48, htake1]
  have hs0_2 : sumTake48 ts = (ts.take 47).sum + a := by simp [sumTake48, htake2]
  have hr1 : rampTake48 (wOut :: ts) = wOut + (rampAux (ts.take 47) 1 + (ts.take 47).sum) := by
    unfold rampTake48
    rw [htake1]
    simp only [rampAux, one_mul, ← rampAux_succ (ts.take 47) 1]
  have hr2 : rampTake48 ts = rampAux (ts.take 47) 1 + 48 * a := by
    unfold rampTake48
    rw [htake2, rampAux_append_singleton, hlen47]
  omega

private lemma checkRampGo_spec :
    ∀ (rem : ℕ) (ys : List ℕ),
      rem + 48 ≤ ys.length →
      checkRampGo (ys.drop 48) ys (sumTake48 ys) (rampTake48 ys) rem = true →
      ∀ k ≤ rem, 117600000 ≤ rampTake48 (ys.drop k) := by
  intro rem
  induction rem with
  | zero =>
    intro ys _ hok k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold checkRampGo at hok
    simpa using hok
  | succ rem ih =>
    intro ys hlen hok
    cases ys with
    | nil => simp at hlen
    | cons wOut ts =>
      have hts : 48 ≤ ts.length := by simp at hlen; omega
      have hdrop_ne : (wOut :: ts).drop 48 ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
        omega
      obtain ⟨wIn, ins, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
      have hwIn : wIn = ts[47]'(by omega) := by
        have h0 := congrArg (fun l => l[0]?) hdrop
        simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at h0
        change (ts[47]?) = some wIn at h0
        rw [List.getElem?_eq_getElem (by omega)] at h0
        exact (Option.some.inj h0).symm
      have hins : ins = ts.drop 48 := by
        have ht := congrArg List.tail hdrop
        simp only [List.tail_cons] at ht
        rw [← ht, ← List.drop_one, List.drop_drop]
        rfl
      rw [hdrop] at hok
      unfold checkRampGo at hok
      rw [Bool.and_eq_true] at hok
      obtain ⟨hcur, hrec⟩ := hok
      have hsteps := step_sums_48 wOut ts hts
      rw [hwIn, hins, hsteps.1, hsteps.2] at hrec
      have htail := ih ts (by simp at hlen; omega) hrec
      intro k hk
      cases k with
      | zero => simpa using hcur
      | succ k => exact htail k (by omega)

private lemma extList_length : extList.length = 480 := by simp [extList, hWListLen]

private lemma extList_getD (j : ℕ) (hj : j < 480) : extList.getD j 0 = wVal j := by
  unfold extList wVal
  rw [List.getD_eq_getElem?_getD]
  by_cases h432 : j < 432
  · rw [if_pos h432, List.getElem?_append_left (by rw [hWListLen]; exact h432),
      List.getD_eq_getElem?_getD]
  · rw [if_neg h432, List.getElem?_append_right (by rw [hWListLen]; omega), hWListLen,
      List.getElem?_replicate]
    simp [show j - 432 < 48 by omega]

private lemma ramp_cover_block (p : ℕ) :
    117600000 ≤ ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
  by_cases hp : p ≤ 432
  · have hcov := checkRampGo_spec 432 extList (by rw [extList_length]) hRampCertOk p hp
    unfold rampTake48 at hcov
    have hlen : ((extList.drop p).take 48).length = 48 := by simp [extList_length]; omega
    rw [rampAux_eq_finset_sum, hlen] at hcov
    have heq : ∑ q ∈ Finset.range 48, (1 + q) * ((extList.drop p).take 48).getD q 0 =
        ∑ q ∈ Finset.range 48, (q + 1) * wVal (p + q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      have hget : ((extList.drop p).take 48).getD q 0 = extList.getD (p + q) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hq, List.getElem?_drop]
      rw [hget, extList_getD (p + q) (by omega), Nat.add_comm 1 q]
    rwa [heq] at hcov
  · have hall : ∀ q ∈ Finset.range 48, (q + 1) * wVal (p + q) = (q + 1) * 100000 := by
      intro q _
      unfold wVal
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hall]
    decide

private lemma sum_mul_range {f : ℕ → ℕ} (m h : ℕ) :
    ∑ u ∈ Finset.range (m * h), f u =
      ∑ q ∈ Finset.range m, ∑ s ∈ Finset.range h, f (q * h + s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sumSqList_eq_finset :
    ∀ xs : List ℕ, sumSqList xs = ∑ i ∈ Finset.range xs.length, (xs.getD i 0) ^ 2 := by
  intro xs
  induction xs with
  | nil => simp [sumSqList]
  | cons v vs ih =>
    rw [List.length_cons, Finset.sum_range_succ', sumSqList, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

private def phiH (h j : ℕ) : ℕ := wVal (j / h)
private def UH (h x j : ℕ) : ℕ := if x ≤ j ∧ j < x + 48 * h then (j - x) / h + 1 else 0

private lemma sum_phiH_sq {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N) :
    ∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2 =
      10000000000 * N + 323344570461 * h := by
  have hsplit : N + 48 * h = 432 * h + (N - 384 * h) := by omega
  rw [hsplit, Finset.sum_range_add, sum_mul_range 432 h]
  have hleft : ∑ q ∈ Finset.range 432, ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 =
      h * sumSqList wList := by
    have hinner : ∀ q ∈ Finset.range 432,
        ∑ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = h * (wList.getD q 0) ^ 2 := by
      intro q hq
      rw [Finset.mem_range] at hq
      have hs_eq : ∀ s ∈ Finset.range h, (phiH h (q * h + s)) ^ 2 = (wList.getD q 0) ^ 2 := by
        intro s hs
        rw [Finset.mem_range] at hs
        unfold phiH wVal
        have hdiv : (q * h + s) / h = q := by
          rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
        rw [hdiv, if_pos hq]
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sumSqList_eq_finset, hWListLen]
  have hright : ∑ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 =
      (N - 384 * h) * 10000000000 := by
    have hk_eq : ∀ k ∈ Finset.range (N - 384 * h), (phiH h (432 * h + k)) ^ 2 = 10000000000 := by
      intro k _
      unfold phiH wVal
      have hge : 432 ≤ (432 * h + k) / h := by
        rw [Nat.mul_comm 432 h, Nat.mul_add_div hh]
        exact Nat.le_add_right 432 (k / h)
      rw [if_neg (by omega)]
      norm_num
    rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hleft, hright, hSumSqVal]
  zify [hN]
  ring

private lemma cover_single {N h x : ℕ} (hh : 1 ≤ h) (hx : x < N) :
    117600000 * h ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
  have hsplit1 : N + 48 * h = x + (48 * h + (N - x)) := by omega
  rw [hsplit1, Finset.sum_range_add]
  have hzero1 : ∑ j ∈ Finset.range x, phiH h j * UH h x j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero1, zero_add, Finset.sum_range_add]
  have hzero2 : ∑ k ∈ Finset.range (N - x), phiH h (x + (48 * h + k)) * UH h x (x + (48 * h + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold UH
    rw [if_neg (by omega), mul_zero]
  rw [hzero2, add_zero]
  have hact : ∑ u ∈ Finset.range (48 * h), phiH h (x + u) * UH h x (x + u) =
      ∑ u ∈ Finset.range (48 * h), wVal ((x + u) / h) * (u / h + 1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    unfold phiH UH
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  rw [hact, sum_mul_range 48 h]
  set p := x / h
  set r := x % h
  have hr_lt : r < h := Nat.mod_lt x hh
  have hx_eq : h * p + r = x := Nat.div_add_mod x h
  have hinner : ∀ q ∈ Finset.range 48,
      ∑ s ∈ Finset.range h, wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) =
        (h - r) * ((q + 1) * wVal (p + q)) + r * ((q + 1) * wVal (p + 1 + q)) := by
    intro q _
    have hsplit_sum := Finset.sum_range_add
      (fun s => wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1)) (h - r) r
    rw [Nat.sub_add_cancel hr_lt.le] at hsplit_sum
    rw [hsplit_sum]
    have hs1 : ∀ s ∈ Finset.range (h - r),
        wVal ((x + (q * h + s)) / h) * ((q * h + s) / h + 1) = (q + 1) * wVal (p + q) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hd1 : (q * h + s) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + s)) / h = p + q := by
        have he : x + (q * h + s) = h * (p + q) + (r + s) := by rw [← hx_eq]; ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    have hs2 : ∀ t ∈ Finset.range r,
        wVal ((x + (q * h + (h - r + t))) / h) * ((q * h + (h - r + t)) / h + 1) =
          (q + 1) * wVal (p + 1 + q) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hd1 : (q * h + (h - r + t)) / h = q := by
        rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      have hd2 : (x + (q * h + (h - r + t))) / h = p + 1 + q := by
        have he : x + (q * h + (h - r + t)) = h * (p + 1 + q) + t := by
          have hr_add : r + (h - r) = h := Nat.add_sub_of_le hr_lt.le
          calc
            x + (q * h + (h - r + t)) = (h * p + r) + (q * h + ((h - r) + t)) := by rw [hx_eq]
            _ = h * p + q * h + (r + (h - r)) + t := by ring
            _ = h * p + q * h + h + t := by rw [hr_add]
            _ = h * (p + 1 + q) + t := by ring
        rw [he, Nat.mul_add_div hh, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hd1, hd2, mul_comm]
    rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2,
      Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
      smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hc1 := ramp_cover_block p
  have hc2 := ramp_cover_block (p + 1)
  nlinarith [Nat.sub_add_cancel hr_lt.le]

private lemma parseval_conv_1d (g : ℕ → ℕ) :
    ∀ M : ℕ,
      2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
        ∑ v ∈ Finset.range M, g v ^ 2 =
      (∑ u ∈ Finset.range M, g u) ^ 2 := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp [sq]
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      rw [Finset.sum_Ico_succ_top hM1]
      have hsubM : M + 1 - M = 1 := by omega
      rw [hsubM, Finset.sum_range_one, zero_add]
      have hpeel : ∀ d ∈ Finset.Ico 1 M,
          ∑ v ∈ Finset.range (M + 1 - d), g (v + d) * g v =
            (∑ v ∈ Finset.range (M - d), g (v + d) * g v) + g M * g (M - d) := by
        intro d hd
        rw [Finset.mem_Ico] at hd
        have hlen : M + 1 - d = (M - d) + 1 := by omega
        rw [hlen, Finset.sum_range_succ, Nat.sub_add_cancel hd.2.le]
      rw [Finset.sum_congr rfl hpeel, Finset.sum_add_distrib]
      have hreflect : (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0 =
          g M * ∑ w ∈ Finset.range M, g w := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hstep := Finset.sum_range_succ (fun k => g M * g (M - 1 - k)) (M - 1)
        rw [Nat.sub_add_cancel hM1, Nat.sub_self (M - 1)] at hstep
        have heq_sum : ∑ k ∈ Finset.range (M - 1), g M * g (M - (1 + k)) =
            ∑ k ∈ Finset.range (M - 1), g M * g (M - 1 - k) := by
          refine Finset.sum_congr rfl fun k _ => by congr 2; omega
        rw [heq_sum, ← hstep, Finset.sum_range_reflect (fun w => g M * g w) M, ← Finset.mul_sum]
      have hcross : 2 * ((∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            (∑ d ∈ Finset.Ico 1 M, g M * g (M - d)) + g M * g 0) +
            ∑ v ∈ Finset.range (M + 1), g v ^ 2 =
          (2 * (∑ d ∈ Finset.Ico 1 M, ∑ v ∈ Finset.range (M - d), g (v + d) * g v) +
            ∑ v ∈ Finset.range M, g v ^ 2) +
            2 * (g M * ∑ w ∈ Finset.range M, g w) + g M ^ 2 := by
        rw [Finset.sum_range_succ]
        linarith [hreflect]
      rw [hcross, ih, Finset.sum_range_succ]
      ring

private lemma sum_kern_linear (h : ℕ) (hh : 1 ≤ h) :
    ∑ u ∈ Finset.range (48 * h), (u / h + 1) = 1176 * h ∧
      ∑ u ∈ Finset.range (48 * h), (u / h + 1) ^ 2 = 38024 * h := by
  rw [sum_mul_range 48 h, sum_mul_range 48 h]
  have h1 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) = h * (q + 1) := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, (q * h + s) / h + 1 = q + 1 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∀ q ∈ Finset.range 48, ∑ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = h * (q + 1) ^ 2 := by
    intro q _
    have hs : ∀ s ∈ Finset.range h, ((q * h + s) / h + 1) ^ 2 = (q + 1) ^ 2 := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [Nat.mul_comm q h, Nat.mul_add_div hh, Nat.div_eq_of_lt hs, add_zero]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum]
  have c1 : ∑ q ∈ Finset.range 48, (q + 1) = 1176 := by decide
  have c2 : ∑ q ∈ Finset.range 48, (q + 1) ^ 2 = 38024 := by decide
  rw [c1, c2]
  exact ⟨mul_comm h 1176, mul_comm h 38024⟩

private def corrH (h d : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (48 * h - d), ((v + d) / h + 1) * (v / h + 1)

private lemma overlap_UH {N h x y : ℕ} (hxy : x ≤ y) (hy : y < N) :
    ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = corrH h (y - x) := by
  by_cases hd : 48 * h ≤ y - x
  · have hzeroL : ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold UH
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    have hzeroR : corrH h (y - x) = 0 := by
      unfold corrH
      rw [Nat.sub_eq_zero_of_le hd, Finset.range_zero, Finset.sum_empty]
    rw [hzeroL, hzeroR]
  · push Not at hd
    have hsplit1 : N + 48 * h = y + ((48 * h - (y - x)) + (N - x)) := by omega
    rw [hsplit1, Finset.sum_range_add]
    have hz1 : ∑ j ∈ Finset.range y, UH h x j * UH h y j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      unfold UH
      rw [if_neg (by omega : ¬ (y ≤ j ∧ j < y + 48 * h)), mul_zero]
    rw [hz1, zero_add, Finset.sum_range_add]
    have hz2 : ∑ k ∈ Finset.range (N - x),
        UH h x (y + (48 * h - (y - x) + k)) * UH h y (y + (48 * h - (y - x) + k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold UH
      rw [if_neg (by omega : ¬ (x ≤ y + (48 * h - (y - x) + k) ∧
        y + (48 * h - (y - x) + k) < x + 48 * h)), zero_mul]
    rw [hz2, add_zero]
    unfold corrH
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    unfold UH
    rw [if_pos (by omega), if_pos (by omega)]
    have he1 : y + v - x = v + (y - x) := by omega
    have he2 : y + v - y = v := by omega
    rw [he1, he2]

private lemma sidon_ramp_energy_le {N h : ℕ} (hh : 1 ≤ h) {X : Finset ℕ}
    (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 ≤
      (1176 * h) ^ 2 + 38024 * h * X.card := by
  classical
  have hexp : ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2 =
      ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    calc
      ∑ j ∈ Finset.range (N + 48 * h), (∑ x ∈ X, UH h x j) ^ 2
          = ∑ j ∈ Finset.range (N + 48 * h), ∑ x ∈ X, ∑ y ∈ X, UH h x j * UH h y j := by
            refine Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum]
      _ = ∑ j ∈ Finset.range (N + 48 * h), ∑ p ∈ X ×ˢ X, UH h p.1 j * UH h p.2 j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_product' _ _ _).symm
      _ = ∑ p ∈ X ×ˢ X, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j :=
            Finset.sum_comm
  let P_lt := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let P_gt := (X ×ˢ X).filter (fun p => p.2 < p.1)
  have hpart1 : X ×ˢ X = X.diag ∪ (P_lt ∪ P_gt) := by
    ext ⟨a, b⟩
    simp only [P_lt, P_gt, Finset.mem_product, Finset.mem_union, Finset.mem_diag, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, hlt⟩)
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, hgt⟩)
    · rintro (⟨ha, rfl⟩ | ⟨⟨ha, hb⟩, _⟩ | ⟨⟨ha, hb⟩, _⟩)
      · exact ⟨ha, ha⟩
      · exact ⟨ha, hb⟩
      · exact ⟨ha, hb⟩
  have hdisj1 : Disjoint X.diag (P_lt ∪ P_gt) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hd hu
    simp only [P_lt, P_gt, Finset.mem_diag, Finset.mem_union, Finset.mem_filter] at hd hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P_lt, P_gt, Finset.mem_filter] at h1 h2
    omega
  rw [hexp, hpart1, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  obtain ⟨hlin1, hlin2⟩ := sum_kern_linear h hh
  have hdiag : ∑ p ∈ X.diag, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      X.card * (38024 * h) := by
    rw [Finset.sum_diag]
    have hx_eq : ∀ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), UH h x j * UH h x j = 38024 * h := by
      intro x hx
      rw [overlap_UH le_rfl (Finset.mem_range.mp (hX hx)), Nat.sub_self]
      unfold corrH
      simpa [sq] using hlin2
    rw [Finset.sum_congr rfl hx_eq, Finset.sum_const, smul_eq_mul]
  have hsym : ∑ p ∈ P_gt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ he; exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro p hp; simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp [P_gt, hp.1.1, hp.1.2, hp.2], rfl⟩
    · intro p _; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let P_act := P_lt.filter (fun p => p.2 - p.1 < 48 * h)
  have hlt_eq : ∑ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
      ∑ p ∈ P_act, corrH h (p.2 - p.1) := by
    have h1 : ∀ p ∈ P_lt, ∑ j ∈ Finset.range (N + 48 * h), UH h p.1 j * UH h p.2 j =
        corrH h (p.2 - p.1) := by
      intro p hp
      simp only [P_lt, Finset.mem_filter, Finset.mem_product] at hp
      exact overlap_UH hp.2.le (Finset.mem_range.mp (hX hp.1.2))
    rw [Finset.sum_congr rfl h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hge : 48 * h ≤ p.2 - p.1 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hlt⟩)
    unfold corrH
    rw [Nat.sub_eq_zero_of_le hge, Finset.range_zero, Finset.sum_empty]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P_act : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [P_act, P_lt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have := Finset.IsSidon.eq_of_tsub hSidon h₁.1.1.2 h₁.1.1.1 h₂.1.1.2 h₂.1.1.1 h₁.1.2 h₂.1.2 heq
    exact Prod.ext this.2 this.1
  have himg_sub : P_act.image (fun p => p.2 - p.1) ⊆ Finset.Ico 1 (48 * h) := by
    intro d hd
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
    simp only [P_act, P_lt, Finset.mem_filter] at hp
    exact Finset.mem_Ico.mpr ⟨by omega, hp.2⟩
  have hoff_le : ∑ p ∈ P_act, corrH h (p.2 - p.1) ≤ ∑ d ∈ Finset.Ico 1 (48 * h), corrH h d := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset himg_sub
  have hparseval := parseval_conv_1d (fun u => u / h + 1) (48 * h)
  rw [hlin1, hlin2] at hparseval
  change 2 * (∑ d ∈ Finset.Ico 1 (48 * h), corrH h d) + 38024 * h = (1176 * h) ^ 2 at hparseval
  rw [hdiag, hsym, hlt_eq]
  nlinarith

private lemma cauchy_schwarz_nat (M : ℕ) (f g : ℕ → ℕ) :
    (∑ i ∈ Finset.range M, f i * g i) ^ 2 ≤
      (∑ i ∈ Finset.range M, f i ^ 2) * (∑ i ∈ Finset.range M, g i ^ 2) := by
  have hZ : (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2 ≤
      (∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ i ∈ Finset.range M, (g i : ℤ) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        ((f i : ℤ) * (g j : ℤ) - (f j : ℤ) * (g i : ℤ)) ^ 2 =
        2 * ((∑ i ∈ Finset.range M, (f i : ℤ) ^ 2) * (∑ j ∈ Finset.range M, (g j : ℤ) ^ 2) -
          (∑ i ∈ Finset.range M, (f i : ℤ) * (g i : ℤ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f x : ℤ) * (g y : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s2 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M, ((f y : ℤ) * (g x : ℤ)) ^ 2 =
          (∑ x ∈ Finset.range M, (f x : ℤ) ^ 2) * (∑ y ∈ Finset.range M, (g y : ℤ) ^ 2) := by
        rw [Finset.sum_comm]
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      have s3 : ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
          2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
          2 * (∑ x ∈ Finset.range M, (f x : ℤ) * (g x : ℤ)) ^ 2 := by
        have hinner : ∀ x ∈ Finset.range M,
            ∑ y ∈ Finset.range M, 2 * ((f x : ℤ) * (g y : ℤ)) * ((f y : ℤ) * (g x : ℤ)) =
              2 * ((f x : ℤ) * (g x : ℤ)) * ∑ y ∈ Finset.range M, (f y : ℤ) * (g y : ℤ) := by
          intro x _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum, sq]
        ring
      rw [s1, s2, s3]
      ring
    linarith
  exact_mod_cast hZ

private theorem single_scalar_ramp_poly_bound {N h : ℕ} (hh : 1 ≤ h) (hN : 384 * h ≤ N)
    {X : Finset ℕ} (hSidon : IsSidon (X : Set ℕ)) (hX : X ⊆ Finset.range N) :
    35280000000000 * h * X.card ^ 2 ≤
      (10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card) := by
  let G : ℕ → ℕ := fun j => ∑ x ∈ X, UH h x j
  have hcov_sum : 117600000 * h * X.card ≤ ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j := by
    have hcomm : ∑ j ∈ Finset.range (N + 48 * h), phiH h j * G j =
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j := by
      simp only [G, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcomm]
    have hle : ∑ _x ∈ X, 117600000 * h ≤
        ∑ x ∈ X, ∑ j ∈ Finset.range (N + 48 * h), phiH h j * UH h x j :=
      Finset.sum_le_sum fun x hx => cover_single hh (Finset.mem_range.mp (hX hx))
    simpa [mul_comm] using hle
  have hcs := cauchy_schwarz_nat (N + 48 * h) (phiH h) G
  have hsq_cov : (117600000 * h * X.card) ^ 2 ≤
      (∑ j ∈ Finset.range (N + 48 * h), (phiH h j) ^ 2) *
        (∑ j ∈ Finset.range (N + 48 * h), (G j) ^ 2) :=
    (Nat.pow_le_pow_left hcov_sum 2).trans hcs
  rw [sum_phiH_sq hh hN] at hsq_cov
  have henergy := sidon_ramp_energy_le hh hSidon hX
  have hprod := hsq_cov.trans (Nat.mul_le_mul_left _ henergy)
  have hdiv : (392 * h) * (35280000000000 * h * X.card ^ 2) ≤
      (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by
    calc
      (392 * h) * (35280000000000 * h * X.card ^ 2) = (117600000 * h * X.card) ^ 2 := by ring
      _ ≤ (10000000000 * N + 323344570461 * h) * ((1176 * h) ^ 2 + 38024 * h * X.card) := hprod
      _ = (392 * h) * ((10000000000 * N + 323344570461 * h) * (3528 * h + 97 * X.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hdiv (by omega)

private theorem sidon_diameter_k48_ramp {A : Finset ℕ} (hSidon : IsSidon (A : Set ℕ))
    (hk : 1000000000 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≤ b ∧
      500 * A.card ^ 2 ≤ 500 * (b - a + 1) + 943 * A.card * Nat.sqrt A.card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := Finset.min'_mem A hne
  have hb : b ∈ A := Finset.max'_mem A hne
  refine ⟨a, ha, b, hb, Finset.min'_le A b hb, ?_⟩
  set k := A.card
  set M := b - a
  set N := M + 1
  by_cases hNk : k ^ 2 ≤ N
  · omega
  · push Not at hNk
    let X := A.image (fun x => x - a)
    have hX_sub : X ⊆ Finset.range N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h1 := Finset.min'_le A x hx
      have h2 := Finset.le_max' A x hx
      exact Finset.mem_range.mpr (by omega)
    have hX_card : X.card = k := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A x₂ hx₂
      change x₁ - a = x₂ - a at heq
      omega
    have hX_sidon : IsSidon (X : Set ℕ) := by
      intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hsum
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hv₂
      have h1 := Finset.min'_le A x₁ hx₁
      have h2 := Finset.min'_le A y₁ hy₁
      have h3 := Finset.min'_le A x₂ hx₂
      have h4 := Finset.min'_le A y₂ hy₂
      have hsumA : x₁ + x₂ = y₁ + y₂ := by omega
      rcases hSidon x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsumA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have helem := Erdos30.erdos_30.variants.elementary_difference_count X M hX_sidon hX_sub
    rw [hX_card] at helem
    set s := Nat.sqrt k
    have hs_sq : s ^ 2 ≤ k := Nat.sqrt_le' k
    have hk_lt_s : k < (s + 1) ^ 2 := Nat.lt_succ_sqrt' k
    have hs_ge : 31622 ≤ s := Nat.le_sqrt.mpr (by omega)
    set h := (2917 * k * s) / 100000
    have hh_hi : 100000 * h ≤ 2917 * k * s := Nat.mul_div_le _ _
    have hh_lo : 2917 * k * s < 100000 * (h + 1) := by
      have := Nat.div_add_mod (2917 * k * s) 100000
      have := Nat.mod_lt (2917 * k * s) (by decide : 0 < 100000)
      omega
    have hs_le_h : s ≤ h := by
      have : 100000 * s ≤ 2917 * k * s :=
        Nat.mul_le_mul_right s (show 100000 ≤ 2917 * k by omega)
      omega
    have hh1 : 1 ≤ h := by omega
    have h384 : 384 * h ≤ N := by
      have hks : 25 * s ≤ k - 1 := by
        zify [show 1 ≤ k by omega]
        nlinarith [hs_sq, hs_ge]
      have h1 : 100000 * (2 * (384 * h)) ≤ 100000 * (25 * (k * s)) := by
        calc
          100000 * (2 * (384 * h)) = 768 * (100000 * h) := by ring
          _ ≤ 768 * (2917 * k * s) := Nat.mul_le_mul_left 768 hh_hi
          _ = 2240256 * (k * s) := by ring
          _ ≤ 2500000 * (k * s) := Nat.mul_le_mul_right (k * s) (by norm_num)
          _ = 100000 * (25 * (k * s)) := by ring
      have h2 : 2 * (384 * h) ≤ 25 * (k * s) :=
        Nat.le_of_mul_le_mul_left h1 (by norm_num : 0 < 100000)
      have h3 : 25 * (k * s) ≤ 2 * M := by
        calc
          25 * (k * s) = k * (25 * s) := by ring
          _ ≤ k * (k - 1) := Nat.mul_le_mul_left k hks
          _ ≤ 2 * M := helem
      omega
    have hpoly := single_scalar_ramp_poly_bound hh1 h384 hX_sidon hX_sub
    rw [hX_card] at hpoly
    have hNk3 : N * k ≤ k ^ 3 := by
      have := Nat.mul_le_mul_right k hNk.le
      simpa [pow_succ, sq, mul_assoc] using this
    have hk_s : k ≤ s * (s + 2) := by nlinarith
    have hk3_bound : 2917 * k ^ 3 ≤ 100000 * ((h + 1) * k * (s + 2)) := by
      calc
        2917 * k ^ 3 = 2917 * (k ^ 2 * k) := by ring
        _ ≤ 2917 * (k ^ 2 * (s * (s + 2))) := Nat.mul_le_mul_left 2917 (Nat.mul_le_mul_left (k ^ 2) hk_s)
        _ = (2917 * k * s) * (k * (s + 2)) := by ring
        _ ≤ (100000 * (h + 1)) * (k * (s + 2)) := Nat.mul_le_mul_right _ hh_lo.le
        _ = 100000 * ((h + 1) * k * (s + 2)) := by ring
    have hh2_bound : 100000 * h ^ 2 ≤ 2917 * (h * k * s) := by
      calc
        100000 * h ^ 2 = h * (100000 * h) := by ring
        _ ≤ h * (2917 * k * s) := Nat.mul_le_mul_left h hh_hi
        _ = 2917 * (h * k * s) := by ring
    have hexpand_hks : (h + 1) * k * (s + 2) ≤ h * k * s + 5 * (h * k) := by
      have hks_hk : k * s ≤ h * k := by
        rw [mul_comm k s]; exact Nat.mul_le_mul_right k hs_le_h
      have hk_hk : k ≤ h * k := Nat.le_mul_of_pos_left k hh1
      calc
        (h + 1) * k * (s + 2) = h * k * s + 2 * (h * k) + k * s + 2 * k := by ring
        _ ≤ h * k * s + 2 * (h * k) + h * k + 2 * (h * k) := by omega
        _ = h * k * s + 5 * (h * k) := by ring
    have h30000 : 30000 * (h * k) ≤ h * k * s := by
      have : 30000 ≤ s := by omega
      calc
        30000 * (h * k) = (h * k) * 30000 := mul_comm _ _
        _ ≤ (h * k) * s := Nat.mul_le_mul_left (h * k) this
        _ = h * k * s := by ring
    have hpoly_sub : 35280000000000 * h * (k ^ 2 - N) ≤
        970000000000 * (N * k) + 1140759644586408 * h ^ 2 + 31364423334717 * (h * k) := by
      zify [hNk.le] at hpoly ⊢
      linarith [show (10000000000 * (N : ℤ) + 323344570461 * h) * (3528 * h + 97 * k) =
        35280000000000 * h * N + 970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
          31364423334717 * (h * k) by ring,
        show 35280000000000 * (h : ℤ) * (k ^ 2 - N) =
          35280000000000 * h * k ^ 2 - 35280000000000 * h * N by ring]
    have hscaled : 10291176000000000000000 * h * (k ^ 2 - N) ≤
        19408597191465196580712 * (h * k * s) := by
      calc
        10291176000000000000000 * h * (k ^ 2 - N)
            = 291700000 * (35280000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 291700000 * (970000000000 * (N * k) + 1140759644586408 * h ^ 2 +
              31364423334717 * (h * k)) := Nat.mul_le_mul_left _ hpoly_sub
        _ = 97000000000000000 * (2917 * (N * k)) +
              3327595883258552136 * (100000 * h ^ 2) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 97000000000000000 * (2917 * k ^ 3) +
              3327595883258552136 * (2917 * (h * k * s)) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
            · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2917 hNk3)
            · exact Nat.mul_le_mul_left _ hh2_bound
        _ ≤ 97000000000000000 * (100000 * ((h + 1) * k * (s + 2))) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq (by ring))) le_rfl
            exact Nat.mul_le_mul_left _ hk3_bound
        _ = 9700000000000000000000 * ((h + 1) * k * (s + 2)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by ring
        _ ≤ 9700000000000000000000 * (h * k * s + 5 * (h * k)) +
              9706597191465196580712 * (h * k * s) +
              9149002286736948900000 * (h * k) := by
            refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hexpand_hks) le_rfl) le_rfl
        _ = 19406597191465196580712 * (h * k * s) +
              57649002286736948900000 * (h * k) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              60000000000000000000000 * (h * k) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_right (h * k) (by norm_num))
        _ = 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (30000 * (h * k)) := by ring
        _ ≤ 19406597191465196580712 * (h * k * s) +
              2000000000000000000 * (h * k * s) :=
            Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h30000)
        _ = 19408597191465196580712 * (h * k * s) := by ring
    have hmul500 : (10291176000000000000000 * h) * (500 * (k ^ 2 - N)) ≤
        (10291176000000000000000 * h) * (943 * k * s) := by
      calc
        (10291176000000000000000 * h) * (500 * (k ^ 2 - N))
            = 500 * (10291176000000000000000 * h * (k ^ 2 - N)) := by ring
        _ ≤ 500 * (19408597191465196580712 * (h * k * s)) := Nat.mul_le_mul_left 500 hscaled
        _ = 9704298595732598290356000 * (h * k * s) := by ring
        _ ≤ 9704578968000000000000000 * (h * k * s) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = (10291176000000000000000 * h) * (943 * k * s) := by ring
    have hpos_fac : 0 < 10291176000000000000000 * h := Nat.mul_pos (by norm_num) hh1
    have hdiv := Nat.le_of_mul_le_mul_left hmul500 hpos_fac
    have hsub_eq : 500 * (k ^ 2 - N) + 500 * N = 500 * k ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hNk.le]
    linarith

/-- Unconditional `0.9812 * N^(1/4)` Sidon upper bound for all `N ≥ 10^18`. -/
private theorem h_upper_quarter_pow {N : ℕ} (hN : 1000000000 ^ 2 ≤ N) :
    (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + (2453 : ℝ) / 2500 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < 1000000000 ^ 2 by norm_num).trans_le hN
  obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hu_def]
  have hu_pos : 0 < u := hu_def ▸ Real.rpow_pos_of_pos hN_pos _
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    rw [hu_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = ((N : ℝ).sqrt) ^ 2 := by rw [hu2]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  obtain ⟨k, hk_def⟩ : ∃ m : ℕ, m = Erdos30.h N := ⟨_, rfl⟩
  rw [← hk_def]
  by_cases hk1 : k < 1000000000
  · have hsqrt_ge : (1000000000 : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      exact_mod_cast hN
    have hk_lt : (k : ℝ) < 1000000000 := by exact_mod_cast hk1
    linarith
  · push Not at hk1
    obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := exists_sidon_card_eq_h N
    rw [← hk_def] at hA_card
    have hKA : 1000000000 ≤ A.card := by rwa [hA_card]
    obtain ⟨a, ha, b, hb, hba, hdiam⟩ := sidon_diameter_k48_ramp hA_sid hKA
    rw [hA_card] at hdiam
    have haI := Finset.mem_Icc.mp (hA_sub ha)
    have hbI := Finset.mem_Icc.mp (hA_sub hb)
    have hbaN : b - a + 1 ≤ N := by omega
    have hpolyN : 500 * k ^ 2 ≤ 500 * N + 943 * k * Nat.sqrt k :=
      hdiam.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 500 hbaN) _)
    obtain ⟨s, hs_def⟩ : ∃ r : ℕ, r = Nat.sqrt k := ⟨_, rfl⟩
    rw [← hs_def] at hpolyN
    have hs_ge : 31622 ≤ s := hs_def ▸ Nat.le_sqrt.mpr (by omega)
    have hs_sq : s ^ 2 ≤ k := hs_def ▸ Nat.sqrt_le' k
    have h943_le : 943 * k * s ≤ k ^ 2 := by
      have h1 : 943 * s ≤ k := by nlinarith
      nlinarith
    have h499 : 499 * k ^ 2 ≤ 500 * N := by omega
    have h499R : 499 * (k : ℝ) ^ 2 ≤ 500 * u ^ 4 := by
      rw [hu4]; exact_mod_cast h499
    have hk_le_u2 : 50 * (k : ℝ) ≤ 51 * u ^ 2 := by
      have hsq : (50 * (k : ℝ)) ^ 2 ≤ (51 * u ^ 2) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hsqrtk_le : 50 * (s : ℝ) ≤ 51 * u := by
      have h1 : (s : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hs_sq
      have hsq : (50 * (s : ℝ)) ^ 2 ≤ (51 * u) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    have hks_le : 2500 * ((k : ℝ) * (s : ℝ)) ≤ 2601 * u ^ 3 := by
      have hm := mul_le_mul hk_le_u2 hsqrtk_le (by positivity) (by positivity)
      linarith [show (50 * (k : ℝ)) * (50 * (s : ℝ)) = 2500 * ((k : ℝ) * (s : ℝ)) by ring,
        show (51 * u ^ 2) * (51 * u) = 2601 * u ^ 3 by ring]
    have hpolyR : 500 * (k : ℝ) ^ 2 ≤ 500 * u ^ 4 + 943 * (k : ℝ) * (s : ℝ) := by
      rw [hu4]; exact_mod_cast hpolyN
    rw [← hu2]
    by_cases hku : (k : ℝ) ≤ u ^ 2
    · linarith
    · push Not at hku
      have hdiff_mul : 2 * u ^ 2 * ((k : ℝ) - u ^ 2) ≤ (k : ℝ) ^ 2 - u ^ 4 := by nlinarith
      have h1 : 2500000 * (u ^ 2 * ((k : ℝ) - u ^ 2)) ≤ 2452743 * u ^ 3 := by
        linarith [hdiff_mul, hpolyR, hks_le,
          show 2 * u ^ 2 * ((k : ℝ) - u ^ 2) = 2 * (u ^ 2 * ((k : ℝ) - u ^ 2)) by ring,
          show 943 * (k : ℝ) * (s : ℝ) = 943 * ((k : ℝ) * (s : ℝ)) by ring]
      have h2 : u ^ 2 * (2500 * ((k : ℝ) - u ^ 2) - 2453 * u) ≤ 0 := by
        nlinarith [hu_pos, h1]
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
      have h3 : 2500 * ((k : ℝ) - u ^ 2) - 2453 * u ≤ 0 :=
        nonpos_of_mul_nonpos_right h2 hu2_pos
      linarith

-- ============================================================================
-- Section 3: Chebyshev `ψ → θ` stripping, BHP transfer, and `main`
-- ============================================================================

private lemma theta_mono_le {x y : ℝ} (hxy : x ≤ y) :
    Chebyshev.theta x ≤ Chebyshev.theta y := by
  unfold Chebyshev.theta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxy)⟩, hp.2⟩

private lemma exists_prime_of_theta_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.theta y < Chebyshev.theta (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ y ≤ (p : ℝ) ∧ p ≤ n := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := lt_of_not_ge fun hge => not_le_of_gt (hnone p hp.2 hge) hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
  linarith

private lemma exists_primePow_of_psi_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.psi y < Chebyshev.psi (n : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ (q : ℝ) ∧ q ≤ n := by
  by_contra hnone
  push Not at hnone
  have hle : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    calc
      ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Ioc 0 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
            have hkpp : ¬ IsPrimePow k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
      _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Ioc]
            have hky : (k : ℝ) < y :=
              lt_of_not_ge fun hge => not_le_of_gt (hnone k hk.2 hge) hk.1.2
            exact ⟨hk.1.1, (Nat.le_floor_iff hy).mpr hky.le⟩
  linarith

private lemma theta_lt_of_bhp (h1 : H1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40)) < Chebyshev.theta (n : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, hlim.eventually_ge_atTop (2 * (max C 0 + 1)), eventually_ge_atTop 1]
    with n hpsi_n hbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set y : ℝ := (n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40)
  have hstrip_n : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      max C 0 * Real.sqrt (n : ℝ) :=
    (hC (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (n : ℝ)))
  have htheta_y : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hpow_gt : 2 * (max C 0 + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [Real.sqrt_eq_rpow]
    calc
      2 * (max C 0 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 40 + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((21 : ℝ) / 40) := by norm_num
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstrict : max C 0 * Real.sqrt (n : ℝ) < (n : ℝ) ^ ((21 : ℝ) / 40) / 2 := by nlinarith
  dsimp [y] at htheta_y ⊢
  linarith

private lemma lower_bound_all (h1 : H1) (h2 : H2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ).sqrt - (Erdos30.h N : ℝ) ≤ 3 * (N : ℝ) ^ ε := by
  by_cases hhalf : (1 : ℝ) / 2 ≤ ε
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hsqrt_le : (N : ℝ).sqrt ≤ (N : ℝ) ^ ε := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hhalf
    have hh_nn : (0 : ℝ) ≤ (Erdos30.h N : ℝ) := Nat.cast_nonneg _
    have hpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith
  · push Not at hhalf
    have hpp_ev : ∀ᶠ m : ℕ in Filter.atTop,
        ∃ q : ℕ, IsPrimePow q ∧ (m : ℝ) - (m : ℝ) ^ (2 * ε) ≤ (q : ℝ) ∧ q ≤ m := by
      by_cases hbhp : (21 : ℝ) / 40 ≤ 2 * ε
      · filter_upwards [theta_lt_of_bhp h1, eventually_ge_atTop 1] with m hlt hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hpow_le : (m : ℝ) ^ (2 * ε) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_one _)
        have hpow_mono : (m : ℝ) ^ ((21 : ℝ) / 40) ≤ (m : ℝ) ^ (2 * ε) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 hbhp
        have htheta_eps : Chebyshev.theta ((m : ℝ) - (m : ℝ) ^ (2 * ε)) < Chebyshev.theta (m : ℝ) :=
          (theta_mono_le (by linarith)).trans_lt hlt
        obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt (by linarith) htheta_eps
        exact ⟨p, hp.isPrimePow, hplo, hphi⟩
      · push Not at hbhp
        filter_upwards [h2 (2 * ε) (by linarith) hbhp, eventually_ge_atTop 1] with m hpsi hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hpow_le : (m : ℝ) ^ (2 * ε) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_one _)
        exact exists_primePow_of_psi_lt (by linarith) hpsi
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hpp_ev
    rw [eventually_atTop]
    refine ⟨max (M₀ ^ 2) 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hNM : M₀ ^ 2 ≤ N := (le_max_left _ _).trans hN
    set m := Nat.sqrt N
    have hm_ge : M₀ ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hNM)
    obtain ⟨q, hq_pp, hq_lo, hq_le⟩ := hM₀ m hm_ge
    have hq_sq : q ^ 2 - 1 ≤ N := by
      have h1 : q ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hq_le 2
      have h2 : m ^ 2 ≤ N := Nat.sqrt_le' N
      omega
    have hh_ge : (q : ℝ) ≤ (Erdos30.h N : ℝ) := by
      exact_mod_cast (bose_sidon hq_pp).trans (h_mono hq_sq)
    have hm_le_sqrt : (m : ℝ) ≤ (N : ℝ).sqrt :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
    have hsqrt_lt : (N : ℝ).sqrt < (m : ℝ) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Real.sqrt_lt' (by positivity)]
      exact_mod_cast Nat.lt_succ_sqrt' N
    have hm_pow : (m : ℝ) ^ (2 * ε) ≤ (N : ℝ) ^ ε := by
      calc
        (m : ℝ) ^ (2 * ε) ≤ ((N : ℝ).sqrt) ^ (2 * ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_sqrt (by linarith)
        _ = ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 * ε) := by rw [Real.sqrt_eq_rpow]
        _ = (N : ℝ) ^ ((1 : ℝ) / 2 * (2 * ε)) := by rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        _ = (N : ℝ) ^ ε := by ring_nf
    have hN_pow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hN1) hε.le
    linarith

private lemma upper_bound_all (h3 : H3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, (Erdos30.h N : ℝ) - (N : ℝ).sqrt ≤ 3 * (N : ℝ) ^ ε := by
  by_cases hquarter : (1 : ℝ) / 4 ≤ ε
  · filter_upwards [eventually_ge_atTop (1000000000 ^ 2)] with N hN
    have hup := h_upper_quarter_pow hN
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 1 ≤ 1000000000 ^ 2 by norm_num).trans hN
    have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hquarter
    have hpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith
  · push Not at hquarter
    obtain ⟨K, hK⟩ := h3 (2 * ε) (by linarith) (by linarith)
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (max ((6 * K) ^ 2) 49),
      hlim.eventually_ge_atTop (7 : ℝ)] with N hN hN7
    have hNK : (6 * K) ^ 2 ≤ N := (le_max_left _ _).trans hN
    have hN49 : 49 ≤ N := (le_max_right _ _).trans hN
    set m := Nat.sqrt N
    let s : ℕ := (m + 1) / 6 + 1
    have hm1_le : m + 1 ≤ 6 * s := by dsimp [s]; omega
    have hs_hi : 6 * s ≤ m + 7 := by dsimp [s]; omega
    have hKs : K ≤ s := by
      have h6K_le_m : 6 * K ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hNK)
      omega
    have hN_le_sq : N ≤ (6 * s) ^ 2 :=
      (Nat.lt_succ_sqrt' N).le.trans (Nat.pow_le_pow_left hm1_le 2)
    have hh_le : (Erdos30.h N : ℝ) ≤ (Erdos30.h ((6 * s) ^ 2) : ℝ) := by
      exact_mod_cast h_mono hN_le_sq
    have hs_bound := hK s hKs
    have hm_le_sqrt : (m : ℝ) ≤ (N : ℝ).sqrt :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)
    have hsqrt_ge7 : (7 : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
      exact_mod_cast hN49
    have h6s_le_2sqrt : 6 * (s : ℝ) ≤ 2 * (N : ℝ).sqrt := by
      have hsR : 6 * (s : ℝ) ≤ (m : ℝ) + 7 := by exact_mod_cast hs_hi
      linarith
    have h6s_le_sqrt7 : 6 * (s : ℝ) ≤ (N : ℝ).sqrt + 7 := by
      have hsR : 6 * (s : ℝ) ≤ (m : ℝ) + 7 := by exact_mod_cast hs_hi
      linarith
    have h2pow : (2 : ℝ) ^ (2 * ε) ≤ 2 := by
      calc
        (2 : ℝ) ^ (2 * ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h6s_pow : (6 * (s : ℝ)) ^ (2 * ε) ≤ 2 * (N : ℝ) ^ ε := by
      calc
        (6 * (s : ℝ)) ^ (2 * ε) ≤ (2 * (N : ℝ).sqrt) ^ (2 * ε) :=
          Real.rpow_le_rpow (by positivity) h6s_le_2sqrt (by linarith)
        _ = (2 : ℝ) ^ (2 * ε) * ((N : ℝ).sqrt) ^ (2 * ε) :=
          Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
        _ = (2 : ℝ) ^ (2 * ε) * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 * ε) := by
          rw [Real.sqrt_eq_rpow]
        _ = (2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε := by
          rw [← Real.rpow_mul (Nat.cast_nonneg N)]
          ring_nf
        _ ≤ 2 * (N : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    linarith

end Proof

theorem main : H1 → H2 → H3 → type_of% @Erdos30.erdos_30 := by
  intro h1 h2 h3 ε hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  filter_upwards [lower_bound_all h1 h2 hε, upper_bound_all h3 hε] with N hlo hup
  have hpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow_nn, abs_le]
  exact ⟨by linarith, by linarith⟩

end OMA.R_Erdos30_erdos_30_R4

import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dyadic collision-energy reduction for digit `m` balance over `1` modulo `8`.

For `m ≥ 3`, splitting each residue `r < 2 ^ m` with `r % 8 = 1` into `r` and `2 ^ m + r` modulo
`2 ^ (m + 1)` yields the exact algebraic identity `(a - b)^2 = 2 * (a^2 + b^2) - (a + b)^2`.
Summing over `r < 2 ^ m` with `r % 8 = 1`, the normalized collision energy `E m K` satisfies
`E (m + 1) K - E m K = (2 ^ m / K ^ 2) * ∑ r, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K)^2`.
In particular, `E m K` is nondecreasing in `m`.

`H1` : `E m K` is uniformly bounded in `m` for large `K`.
`H2` : for every large `m`, `E m K` converges as `K → ∞`.

Together, `H1` and `H2` force the limiting energies `L m` to be monotone and bounded above,
so `L (m + 1) - L m → 0`. Cauchy-Schwarz across the at most `2 ^ m` terms then bounds the `L^1`
digit-balance sum in the target by `K * sqrt (E (m + 1) K - E m K) ≤ η * K`.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

private noncomputable def N (m r K : ℕ) : ℝ :=
  (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ)

private noncomputable def energy (m K : ℕ) : ℝ :=
  ((2 ^ m : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1), (N m r K) ^ 2) / (K : ℝ) ^ 2

private noncomputable def diffSum (m K : ℕ) : ℝ :=
  ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
    |N (m + 1) r K - N (m + 1) (2 ^ m + r) K|

private lemma N_split {m r K : ℕ} (hr : r < 2 ^ m) :
    N m r K = N (m + 1) r K + N (m + 1) (2 ^ m + r) K := by
  unfold N
  let A := (range K).filter fun k => u k % 2 ^ m = r
  let B := (range K).filter fun k => u k % 2 ^ (m + 1) = r
  let C := (range K).filter fun k => u k % 2 ^ (m + 1) = 2 ^ m + r
  have hdisj : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro k hkB hkC
    have h1 := (mem_filter.mp hkB).2
    have h2 := (mem_filter.mp hkC).2
    omega
  have hunion : A = B ∪ C := by
    ext k
    simp only [A, B, C, mem_union, mem_filter]
    constructor
    · rintro ⟨hk, hmod⟩
      have hlt : u k % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt _ (by positivity)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have hsub : (u k % 2 ^ (m + 1)) % 2 ^ m = r := by
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ m)), hmod]
      have hdiv := Nat.div_add_mod (u k % 2 ^ (m + 1)) (2 ^ m)
      rw [hsub] at hdiv
      have hq : u k % 2 ^ (m + 1) / 2 ^ m < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hlt)
      generalize u k % 2 ^ (m + 1) / 2 ^ m = q at hq hdiv
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with hq0 | hq1
      · left; exact ⟨hk, by rw [← hdiv, hq0]; omega⟩
      · right; exact ⟨hk, by rw [← hdiv, hq1]; omega⟩
    · rintro (⟨hk, h1⟩ | ⟨hk, h2⟩)
      · refine ⟨hk, ?_⟩
        rw [← Nat.mod_mod_of_dvd (u k) (pow_dvd_pow 2 (Nat.le_succ m)), h1]
        exact Nat.mod_eq_of_lt hr
      · refine ⟨hk, ?_⟩
        rw [← Nat.mod_mod_of_dvd (u k) (pow_dvd_pow 2 (Nat.le_succ m)), h2, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt hr
  have hcard : A.card = B.card + C.card := by
    rw [hunion, card_union_of_disjoint hdisj]
  exact_mod_cast hcard

private lemma sum_split_mod8 {m : ℕ} (hm : 3 ≤ m) (g : ℕ → ℝ) :
    ∑ x ∈ (range (2 ^ (m + 1))).filter (fun x => x % 8 = 1), g x =
      ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1), (g r + g (2 ^ m + r)) := by
  let S := (range (2 ^ m)).filter (fun r => r % 8 = 1)
  let T := (range (2 ^ (m + 1))).filter (fun x => x % 8 = 1)
  have hdvd : 8 ∣ 2 ^ m := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact pow_dvd_pow 2 hm
  have hmod8 : 2 ^ m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ', two_mul]
  have hdisj : Disjoint S (S.image (2 ^ m + ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hlt : x < 2 ^ m := mem_range.mp (mem_filter.mp hx1).1
    obtain ⟨r, _, rfl⟩ := mem_image.mp hx2
    omega
  have hunion : T = S ∪ S.image (2 ^ m + ·) := by
    ext x
    simp only [T, S, mem_union, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hxlt, hx8⟩
      by_cases hlt : x < 2 ^ m
      · left; exact ⟨hlt, hx8⟩
      · right
        refine ⟨x - 2 ^ m, ⟨?_, ?_⟩, ?_⟩
        · omega
        · have : x = 2 ^ m + (x - 2 ^ m) := by omega
          omega
        · omega
    · rintro (⟨hlt, h8⟩ | ⟨r, ⟨rlt, r8⟩, rfl⟩)
      · exact ⟨by omega, h8⟩
      · exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun r => 2 ^ m + r) (S : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    omega
  change ∑ x ∈ T, g x = ∑ r ∈ S, (g r + g (2 ^ m + r))
  rw [hunion, sum_union hdisj, sum_image (fun a ha b hb hab => hinj ha hb hab), sum_add_distrib]

private lemma energy_diff {m K : ℕ} (hm : 3 ≤ m) :
    energy (m + 1) K - energy m K =
      ((2 ^ m : ℕ) : ℝ) *
        (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
          (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2) / (K : ℝ) ^ 2 := by
  unfold energy
  rw [sum_split_mod8 hm (fun x => (N (m + 1) x K) ^ 2)]
  have hsum :
      ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1), (N m r K) ^ 2 =
        ∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
          (N (m + 1) r K + N (m + 1) (2 ^ m + r) K) ^ 2 := by
    apply sum_congr rfl
    intro r hr
    rw [N_split (mem_range.mp (mem_filter.mp hr).1)]
  rw [hsum]
  have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
    rw [pow_succ']
    push_cast
    ring
  rw [hpow, ← sub_div]
  congr 1
  rw [mul_comm (2 : ℝ) ((2 ^ m : ℕ) : ℝ), mul_assoc ((2 ^ m : ℕ) : ℝ) 2 _, ← mul_sub]
  congr 1
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  ring

private lemma energy_mono {m K : ℕ} (hm : 3 ≤ m) :
    energy m K ≤ energy (m + 1) K := by
  rw [← sub_nonneg, energy_diff hm]
  positivity

private lemma diffSum_sq_le {m K : ℕ} (hm : 3 ≤ m) (hK : 1 ≤ K) :
    (diffSum m K) ^ 2 ≤ (K : ℝ) ^ 2 * (energy (m + 1) K - energy m K) := by
  let S := (range (2 ^ m)).filter (fun r => r % 8 = 1)
  have hcs := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun r => |N (m + 1) r K - N (m + 1) (2 ^ m + r) K|)
  have hcard : (S.card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans (by rw [card_range])
  have hsq : ∑ r ∈ S, |N (m + 1) r K - N (m + 1) (2 ^ m + r) K| ^ 2 =
      ∑ r ∈ S, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2 :=
    sum_congr rfl fun r _ => sq_abs _
  have hsum_nn : 0 ≤ ∑ r ∈ S, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hbound : (diffSum m K) ^ 2 ≤
      ((2 ^ m : ℕ) : ℝ) * ∑ r ∈ S, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2 := by
    refine hcs.trans ?_
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hcard hsum_nn
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [energy_diff hm]
  have heq : (K : ℝ) ^ 2 *
      (((2 ^ m : ℕ) : ℝ) *
        (∑ r ∈ S, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2) / (K : ℝ) ^ 2) =
      ((2 ^ m : ℕ) : ℝ) * ∑ r ∈ S, (N (m + 1) r K - N (m + 1) (2 ^ m + r) K) ^ 2 := by
    field_simp
  rw [heq]
  exact hbound

/-- Normalized collision energy on residues `1` modulo `8` is uniformly bounded in `m`. -/
def H1 : Prop := ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  ((2 ^ m : ℕ) : ℝ) *
    (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
      (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ) ^ 2) ≤ C * (K : ℝ) ^ 2

/-- For every large `m`, the normalized collision energy on residues `1` modulo `8` converges. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, ∃ L : ℝ,
  Tendsto (fun K : ℕ =>
    ((2 ^ m : ℕ) : ℝ) *
      (∑ r ∈ (range (2 ^ m)).filter (fun r => r % 8 = 1),
        (((range K).filter fun k => u k % 2 ^ m = r).card : ℝ) ^ 2) / (K : ℝ) ^ 2)
    atTop (𝓝 L)

theorem main : H1 → H2 → OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 η hη
  obtain ⟨C, hC⟩ := h1
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp hC
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp h2
  let M := max 3 (max M1 M2)
  have hL_exists : ∀ n : ℕ, ∃ l : ℝ, Tendsto (fun K : ℕ => energy (M + n) K) atTop (𝓝 l) := by
    intro n
    simpa [energy, N] using
      hM2 (M + n) (le_trans (le_max_right M1 M2) (le_trans (le_max_right 3 _) (Nat.le_add_right M n)))
  choose L hLTend using hL_exists
  have hL_mono : Monotone L := by
    apply monotone_nat_of_le_succ
    intro n
    have hm3 : 3 ≤ M + n := le_trans (le_max_left 3 _) (Nat.le_add_right M n)
    exact le_of_tendsto_of_tendsto (hLTend n) (hLTend (n + 1))
      (Eventually.of_forall fun _ => energy_mono hm3)
  have hL_bdd : BddAbove (Set.range L) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hm1 : M1 ≤ M + n := le_trans (le_max_left M1 M2) (le_trans (le_max_right 3 _) (Nat.le_add_right M n))
    refine le_of_tendsto (hLTend n) ?_
    filter_upwards [hM1 (M + n) hm1, eventually_gt_atTop 0] with K hKC hK0
    have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
    unfold energy N
    rw [div_le_iff₀ (by positivity)]
    exact hKC
  have hLim : Tendsto L atTop (𝓝 (⨆ n, L n)) := tendsto_atTop_ciSup hL_mono hL_bdd
  have hDiffLim : Tendsto (fun n => L (n + 1) - L n) atTop (𝓝 0) := by
    simpa [sub_self] using (hLim.comp (tendsto_add_atTop_nat 1)).sub hLim
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hDiffLim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η ^ 2 / 2)))
  rw [eventually_atTop]
  refine ⟨M + N0, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = M + n := ⟨m - M, by omega⟩
  have hn : N0 ≤ n := by omega
  have hdiff_lt : L (n + 1) - L n < η ^ 2 / 2 := hN0 n hn
  have hETend : Tendsto (fun K : ℕ => energy (M + n + 1) K - energy (M + n) K) atTop
      (𝓝 (L (n + 1) - L n)) := (hLTend (n + 1)).sub (hLTend n)
  have hEv : ∀ᶠ K : ℕ in atTop, energy (M + n + 1) K - energy (M + n) K < η ^ 2 :=
    hETend.eventually (gt_mem_nhds (by linarith [sq_pos_of_pos hη]))
  filter_upwards [hEv, eventually_ge_atTop 1] with K hEK hK1
  have hm3 : 3 ≤ M + n := le_trans (le_max_left 3 _) (Nat.le_add_right M n)
  have hsq : (diffSum (M + n) K) ^ 2 ≤ (η * (K : ℝ)) ^ 2 := by
    calc
      (diffSum (M + n) K) ^ 2 ≤ (K : ℝ) ^ 2 * (energy (M + n + 1) K - energy (M + n) K) :=
        diffSum_sq_le hm3 hK1
      _ ≤ (K : ℝ) ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left hEK.le (by positivity)
      _ = (η * (K : ℝ)) ^ 2 := by ring
  have hnn : 0 ≤ η * (K : ℝ) := by positivity
  have hres : diffSum (M + n) K ≤ η * (K : ℝ) := by nlinarith
  simpa [diffSum, N] using hres

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

import FormalConjectures.ErdosProblems.«1109»
import Mathlib

/-!
# A progression reduction for Erdős Problem 1109

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos1109_erdos_1109_variants_polylog_R2

open Filter Asymptotics
open scoped Pointwise

/-- A progression with positive step coprime to 3 and squarefree pairwise sums
(including self-sums) has at most four terms. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, (∀ n ∈ A + A, Squarefree n) →
    (∃ a d : ℕ, 0 < d ∧ d.Coprime 3 ∧
      A = (Finset.range A.card).image (fun i => a + i * d)) →
    A.card ≤ 4

/-- The open remainder: a uniform eventual bound for admissible sets outside
that progression family. Both constants are independent of N and of the set. -/
def H2 : Prop :=
  ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (∀ n ∈ A + A, Squarefree n) →
      (¬ ∃ a d : ℕ, 0 < d ∧ d.Coprime 3 ∧
        A = (Finset.range A.card).image (fun i => a + i * d)) →
      (A.card : ℝ) ≤ K * (Real.log N) ^ C

/-- The nine offsets hit zero modulo 9 for every starting residue and
step residue not divisible by 3. The certificate is over residues only. -/
lemma zero_residue : ∀ x r : Fin 9, ¬ 3 ∣ r.val →
    ∃ k : Fin 9, 9 ∣ x.val + k.val * r.val := by
  decide

lemma progression_bound : H1 := by
  intro A hsq hprog
  obtain ⟨a, d, _, hd, hA⟩ := hprog
  by_contra! hlarge
  let x : Fin 9 := ⟨(2 * a) % 9, Nat.mod_lt _ (by decide)⟩
  let r : Fin 9 := ⟨d % 9, Nat.mod_lt _ (by decide)⟩
  have hnd : ¬ 3 ∣ d := (Nat.prime_three.coprime_iff_not_dvd).mp hd.symm
  have hnr : ¬ 3 ∣ r.val := by
    change ¬ 3 ∣ d % 9
    omega
  obtain ⟨k, hk⟩ := zero_residue x r hnr
  have hx : Nat.ModEq 9 (2 * a) x.val := by simp [Nat.ModEq, x]
  have hr : Nat.ModEq 9 d r.val := by simp [Nat.ModEq, r]
  have hdiv : 9 ∣ 2 * a + k.val * d :=
    (hx.add (hr.mul_left k.val)).dvd_iff (dvd_refl 9) |>.mpr hk
  -- Split the offset between two indices in {0, ..., 4}.
  let i : ℕ := min k.val 4
  let j : ℕ := k.val - i
  have himem (t : ℕ) (ht : t ≤ 4) : a + t * d ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hi : i ≤ 4 := min_le_right _ _
  have hj : j ≤ 4 := by have := k.isLt; dsimp [j, i]; omega
  have hij : i + j = k.val := by dsimp [j, i]; omega
  have hsum : (a + i * d) + (a + j * d) = 2 * a + k.val * d := by
    rw [← hij]
    ring
  have hmem := Finset.add_mem_add (himem i hi) (himem j hj)
  rw [hsum] at hmem
  exact (Nat.squarefree_iff_prime_squarefree.mp (hsq _ hmem))
    3 Nat.prime_three hdiv

/-- The progression `1, 21, 41, 61` shows the four-term bound is sharp. -/
lemma progression_bound_sharp :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 61 ∧ (∀ n ∈ A + A, Squarefree n) ∧
      (∃ a d : ℕ, 0 < d ∧ d.Coprime 3 ∧
        A = (Finset.range A.card).image (fun i => a + i * d)) ∧ A.card = 4 := by
  refine ⟨{1, 21, 41, 61}, by decide, ?_, ⟨1, 20, by decide, by decide, by decide⟩,
    by decide⟩
  have hcheck : ∀ n ∈ ({1, 21, 41, 61} : Finset ℕ) + {1, 21, 41, 61},
      (0 < n ∧ n ≤ 122) ∧ ∀ p : Fin 12, 2 ≤ p.val → ¬ p.val * p.val ∣ n := by
    decide
  intro n hn
  obtain ⟨⟨hpos, hmax⟩, hncheck⟩ := hcheck n hn
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hpp := Nat.le_of_dvd hpos hd
  have hlt : p < 12 := by
    by_contra! hge
    have hle := Nat.mul_le_mul hge hge
    omega
  exact hncheck ⟨p, hlt⟩ hp.two_le hd

/-- The supremum in the definition of `f` is attained: the empty set gives
nonemptiness and all candidate sizes are bounded by the size of the interval. -/
lemma exists_maximizer (N : ℕ) : ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = Erdos1109.f N := by
  let S : Set ℕ := {k | ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}
  change sSup S ∈ S
  apply Nat.sSup_mem
  · refine ⟨0, ?_⟩
    change ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ (∀ n ∈ A + A, Squarefree n) ∧ A.card = 0
    exact ⟨∅, by simp⟩
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro k ⟨A, hA, _, rfl⟩
    exact Finset.card_le_card hA

/-- Split the maximizing set into the two families. Once log N is at least
one, the constant bound in the progression case is absorbed by the same power
of log N as in the open remainder. -/
theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109.variants.polylog := by
  intro hprog hrest
  obtain ⟨C, hC, K, hK, hrest⟩ := hrest
  refine ⟨C, hC, IsBigO.of_bound (max 4 K) ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hrest, hlog] with N hN hlogN
  obtain ⟨A, hA, hsq, hcard⟩ := exists_maximizer N
  have hpow : 1 ≤ (Real.log N) ^ C := Real.one_le_rpow hlogN hC.le
  change ‖(Erdos1109.f N : ℝ)‖ ≤ max 4 K * ‖(Real.log N) ^ C‖
  rw [← hcard, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (zero_le_one.trans hpow)]
  by_cases hAP : ∃ a d : ℕ, 0 < d ∧ d.Coprime 3 ∧
    A = (Finset.range A.card).image (fun i => a + i * d)
  · have h4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast hprog A hsq hAP
    calc
      (A.card : ℝ) ≤ 4 := h4
      _ ≤ 4 * (Real.log N) ^ C := by linarith
      _ ≤ max 4 K * (Real.log N) ^ C :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hpow)
  · exact (hN A hA hsq hAP).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hpow))

end OMA.R_Erdos1109_erdos_1109_variants_polylog_R2

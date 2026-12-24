import OMAReductions.R_oeis_a284815_R2

-- Reduction oeis-a284815.R2.H2.R1 of step oeis-a284815.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a284815_R2_H2_R1

open Finset

/-- The weights W are the decimal columns. The correction E uses the
prime congruences and the single L-divisibility condition. -/
theorem compress {P : Finset ℕ} {L M K : ℕ} {E W a : ℕ → ℕ}
    (kill : ∀ p ∈ P, M ∣ p * E p)
    (total : M ∣ L * (1 + ∑ p ∈ P, E p))
    (repr : K = ∑ p ∈ P, a p * W p) (base : L ∣ K)
    (matchP : ∀ p ∈ P, K % p = a p) :
    M ∣ ∑ p ∈ P, a p * (W p + E p) := by
  have h : (∑ p ∈ P, a p * E p) ≡ ∑ p ∈ P, K * E p [MOD M] := by
    apply Nat.ModEq.sum
    intro p hp
    rw [← matchP p hp]
    have h0 := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (kill p hp) (K / p))
    calc
      _ ≡ K % p * E p + p * E p * (K / p) [MOD M] := by
        simpa using (Nat.ModEq.refl (n := M) (K % p * E p)).add h0.symm
      _ = K * E p := by
        calc
          _ = (K % p + p * (K / p)) * E p := by ring
          _ = _ := by rw [Nat.mod_add_div]
  simp_rw [mul_add]
  rw [sum_add_distrib,← repr]
  apply Nat.modEq_zero_iff_dvd.mp
  refine ((Nat.ModEq.refl K).add h).trans ?_
  rw [← mul_sum,show K + K * ∑ p ∈ P, E p = K * (1 + ∑ p ∈ P, E p) by ring]
  exact Nat.modEq_zero_iff_dvd.mpr (total.trans (mul_dvd_mul base (dvd_refl _)))

/-- A single scalar creates a short nonnegative row modulo M.
No linear independence or floating-point estimates enter the check. -/
theorem separate {P : Finset ℕ} {M t : ℕ} {a B : ℕ → ℕ}
    (ann : M ∣ ∑ p ∈ P, a p * B p)
    (digits : ∀ p ∈ P, a p < 10)
    (small : 9 * (∑ p ∈ P, t * B p % M) < M)
    (hit : ∃ p ∈ P, 0 < a p ∧ 0 < t * B p % M) : False := by
  have pos : 0 < ∑ p ∈ P, a p * (t * B p % M) := by
    obtain ⟨p,hp,ha,hr⟩ := hit
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨p,hp,Nat.mul_pos ha hr⟩
  have lt : (∑ p ∈ P, a p * (t * B p % M)) < M := by
    rw [mul_sum] at small
    exact lt_of_le_of_lt (sum_le_sum fun p hp =>
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (digits p hp))) small
  have h : (∑ p ∈ P, a p * (t * B p % M)) ≡ t * ∑ p ∈ P, a p * B p [MOD M] := by
    rw [mul_sum]
    apply Nat.ModEq.sum
    intro p _
    rw [mul_left_comm t (a p)]
    exact (Nat.mod_modEq _ _).mul_left _
  exact pos.ne' ((h.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right ann t))).eq_of_lt_of_lt lt (by omega))

/-- CRT projectors with a negative sign. -/
def H1 : Prop :=
  ∀ P Z : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    (∀ z ∈ Z, ∀ p ∈ P, ¬p ∣ z) →
    let L := Z.lcm id
    let M := L * ∏ p ∈ P, p
    ∃ E : ℕ → ℕ, (∀ p ∈ P, M ∣ p * E p) ∧ M ∣ L * (1 + ∑ p ∈ P, E p)

/-- The remaining search has a single scalar t and no unknown digits.
Only columns capable of carrying the leading digit need positive residues. -/
def H2 : Prop :=
  ∀ n : ℕ, 97 ≤ n →
    let N := n+1
    let P := (Ioc (N/4) N).filter Nat.Prime
    let Z := (Icc 2 N).filter (fun m => ∀ p ∈ P, ¬p ∣ m)
    let L := Z.lcm id
    let M := L * ∏ p ∈ P, p
    let W := fun p : ℕ => ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j
    (∃ p ∈ P, p ∣ N) →
    ∀ E : ℕ → ℕ, (∀ p ∈ P, M ∣ p * E p) → M ∣ L * (1 + ∑ p ∈ P, E p) →
    ∃ t : ℕ, 9 * (∑ p ∈ P, t * (W p + E p) % M) < M ∧
      ∀ p ∈ P, p ∣ N → 0 < t * (W p + E p) % M

theorem main : H1 → H2 → OMA.R_oeis_a284815_R2.H2 := by
  intro crt short n hn N P Z a digits K lead base same _
  obtain ⟨p,hp,divP,ha⟩ := lead
  obtain ⟨E,kill,total⟩ := crt P Z (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2)
  obtain ⟨t,small,hit⟩ := short n hn ⟨p,hp,divP⟩ E kill total
  let W := fun p : ℕ => ∑ j ∈ (range n).filter (fun j => p ∣ j+2), 10^j
  have ann := compress (W := W) (K := K) kill total rfl base same
  exact separate ann digits small ⟨p,hp,ha,hit p hp divP⟩

end OMA.R_oeis_a284815_R2_H2_R1

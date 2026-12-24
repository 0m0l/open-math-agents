import OMAReductions.R_oeis_a375552_R1_H1_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-
# Divergent prime weights for bounded concatenation searches

Credit: @William7743 with OpenAI Codex.
The weighted split is by @para1lel. The product construction in
A375552Local.forced_composites, contributed by @ZhezhengJiuhan, gives
arbitrarily large prime inputs. We retain the entire progression and use
the prime-supported von Mangoldt series in the unit class to get divergence.
In fact the obstruction rules out all positive candidate suffixes up to
the bound, even if the suffix itself need not be prime.
-/

namespace WeightedConcatenation

open ArithmeticFunction OMA.S_oeis_a375552

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/proofs/oeis-a375552.R1.H1.R1.H2.lean#L11-L39 (via LTS Wiki)
/-- Generalize the sibling construction to a finite family of increasing affine
forms. The product of their values at one is a common obstruction modulus. -/
theorem affine_obstruction (S : Finset ℕ) (a b : ℕ → ℕ)
    (ha : ∀ q ∈ S, 0 < a q) (hab : ∀ q ∈ S, 1 < a q + b q) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, 1 < p → p ≡ 1 [MOD M] →
      ∀ q ∈ S, ¬ (p * a q + b q).Prime := by
  let v (q : ℕ) := a q + b q
  refine ⟨∏ q ∈ S, v q, Finset.prod_pos (fun q hq => lt_trans Nat.zero_lt_one (hab q hq)), ?_⟩
  intro p hp hm q hq
  have h : p ≡ 1 [MOD v q] := hm.of_dvd (Finset.dvd_prod_of_mem v hq)
  have eq : p * a q + b q ≡ v q [MOD v q] := by
    simpa only [one_mul] using (h.mul_right (a q)).add_right (b q)
  have dv : v q ∣ p * a q + b q :=
    Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have lt : v q < p * a q + b q := by
    have hmul := Nat.mul_lt_mul_of_pos_right hp (ha q hq)
    rw [one_mul] at hmul
    exact Nat.add_lt_add_right hmul _
  exact Nat.not_prime_of_dvd_of_lt dv (hab q hq) lt

/-- A set containing every prime in the class 1 modulo a positive integer
has divergent logarithmic prime weight. -/
theorem weighted_divergence (S : Set ℕ) (M : ℕ) (hM : 0 < M)
    (inside : ∀ p : ℕ, p.Prime → p ≡ 1 [MOD M] → p ∈ S) :
    ¬ Summable (S.indicator (fun p : ℕ => Real.log (p:ℝ) / p)) := by
  let _ : NeZero M := ⟨hM.ne'⟩
  intro hS
  apply vonMangoldt.not_summable_residueClass_prime_div (a := (1 : ZMod M)) isUnit_one
  refine Summable.of_nonneg_of_le ?_ ?_ hS
  · intro p
    apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact vonMangoldt.residueClass_nonneg _ _
    · exact le_rfl
  · intro p
    have nn : 0 ≤ S.indicator (fun n : ℕ => Real.log (n:ℝ) / n) p :=
      Set.indicator_apply_nonneg fun _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
    by_cases hp : p.Prime
    · rw [if_pos hp]
      by_cases hc : (p : ZMod M) = 1
      · have hm : p ≡ 1 [MOD M] :=
          (ZMod.natCast_eq_natCast_iff p 1 M).mp (by simpa only [Nat.cast_one] using hc)
        rw [Set.indicator_of_mem (inside p hp hm)]
        simp only [vonMangoldt.residueClass, Set.indicator_of_mem
          (show p ∈ {n : ℕ | (n : ZMod M) = 1} from hc),vonMangoldt_apply_prime hp,le_refl]
      · unfold vonMangoldt.residueClass
        rw [Set.indicator_of_notMem (show p ∉ {n : ℕ | (n : ZMod M) = 1} from hc),zero_div]
        exact nn
    · rw [if_neg hp,zero_div]
      exact nn

theorem decimal_obstruction (B : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, 1 < p → p ≡ 1 [MOD M] →
      ∀ q : ℕ, 1 ≤ q → q ≤ B → ¬ (cat (p+q) q).Prime := by
  let a (q : ℕ) := 10 ^ (Nat.digits 10 q).length
  let b (q : ℕ) := q * a q + q
  have ha (q) (_ : q ∈ Finset.Icc 1 B) : 0 < a q := by unfold a; positivity
  have hab (q) (hq : q ∈ Finset.Icc 1 B) : 1 < a q + b q := by
    have hlen := ha q hq
    have hql := (Finset.mem_Icc.mp hq).1
    unfold b
    omega
  obtain ⟨M,hM,h⟩ := affine_obstruction _ _ _ ha hab
  refine ⟨M,hM,?_⟩
  intro p hp hmod q hq hB
  have eq : cat (p+q) q = p*a q + b q := by
    unfold cat b a
    rw [Nat.add_mul,Nat.add_assoc]
  rw [eq]
  exact h p hp hmod q (Finset.mem_Icc.mpr ⟨hq,hB⟩)

end WeightedConcatenation

theorem OMA.solution : OMA.R_oeis_a375552_R1_H1_R2.H2 := by
  intro B
  obtain ⟨M,hM,h⟩ := WeightedConcatenation.decimal_obstruction B
  apply WeightedConcatenation.weighted_divergence _ M hM
  intro p hp hm
  exact ⟨hp,fun q hq hB => h p hp.one_lt hm q hq.one_le hB⟩

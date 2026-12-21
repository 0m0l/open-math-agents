import OMAStatements.S_oeis_a305058
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases


/-!
# A305058: separate the exceptional residue classes

The only term outside the multiples of four is 6. The reduction checks
that 12 is a term independently, by bounding its complete totient fiber.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a305058_R1
open OMA.S_oeis_a305058 (IsTerm)

private def w (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private theorem w_mul {a b : ℕ} (h : a.Coprime b) : w (a*b) = w a*w b := by
  have ht := Nat.prime_two.dvd_mul (m := a) (n := b)
  have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha,hb⟩
    have hd := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at hd
    omega
  by_cases ha : 2 ∣ a <;> by_cases hb : 2 ∣ b
  · exact (hnot ⟨ha,hb⟩).elim
  · simp [w,ht,ha,hb]
  · simp [w,ht,ha,hb]
  · simp [w,ht,ha,hb]

private theorem totient_sq_bound (n : ℕ) : n ≤ 2*n.totient^2 := by
  have strong : ∀ n : ℕ, n ≤ w n * n.totient^2 := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p a hp ha
      obtain ⟨k,rfl⟩ : ∃ k, a = k+1 := ⟨a-1,by omega⟩
      have hpk : 1 ≤ p^k := Nat.pow_pos hp.pos
      rw [Nat.totient_prime_pow_succ hp]
      by_cases he : p=2
      · subst p
        have h2 : 2 ∣ (2:ℕ)^(k+1) := dvd_pow_self _ (by omega)
        simp only [w,h2,if_true,show 2-1=1 by decide,mul_one]
        rw [pow_succ]
        nlinarith
      · have h2 : ¬2 ∣ p^(k+1) := fun h =>
          he ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
            (Nat.prime_two.dvd_of_dvd_pow h)).symm
        have hle : p ≤ (p-1)^2 := by
          have hpp : 2 ≤ p-1 := by have := hp.two_le; omega
          rw [pow_two]
          exact (show p ≤ (p-1)*2 by omega).trans (Nat.mul_le_mul_left _ hpp)
        simp only [w,h2,if_false,one_mul]
        calc
          p^(k+1) = p^k*p := pow_succ _ _
          _ ≤ (p^k*p^k)*(p-1)^2 :=
            Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left (p^k) hpk) hle
          _ = _ := by ring
    · decide
    · decide
    · intro a b _ _ h ha hb
      rw [Nat.totient_mul h,w_mul h]
      calc
        _ ≤ (w a*a.totient^2)*(w b*b.totient^2) := Nat.mul_le_mul ha hb
        _ = _ := by ring
  exact (strong n).trans (Nat.mul_le_mul_right _ (by unfold w; split <;> omega))

private def smallFiber (t : ℕ) : Finset ℕ :=
  (Finset.range (2*t^2+1)).filter (fun x => 0 < x ∧ x.totient=t)

private theorem smallFiber_ncard (t : ℕ) :
    Set.ncard {x : ℕ | 0 < x ∧ x.totient=t} = (smallFiber t).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  change (0 < x ∧ x.totient=t) ↔ x ∈ smallFiber t
  simp only [smallFiber,Finset.mem_filter,Finset.mem_range]
  refine ⟨fun h => ⟨Nat.lt_succ_of_le ?_,h⟩,And.right⟩
  simpa [h.2] using totient_sq_bound x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem twelve_is_term : IsTerm 12 := by
  unfold IsTerm
  rw [smallFiber_ncard]
  decide


/-- All terms outside the multiples of four are accounted for by the exception 6. -/
def H1 : Prop :=
  ∀ t : ℕ, IsTerm t → ¬ 4 ∣ t → t = 6

/-- Find a larger multiple for each term that is divisible by four. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ∣ t → IsTerm t → ∃ u : ℕ, t < u ∧ t ∣ u ∧ IsTerm u

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305058.main := by
  intro exceptional h t ht
  by_cases h4 : 4 ∣ t
  · exact h t h4 ht
  · obtain rfl := exceptional t ht h4
    exact ⟨12, by decide, by decide, twelve_is_term⟩

end OMA.R_oeis_a305058_R1


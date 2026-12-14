import OMAStatements.S_oeis_a394409
import Mathlib.Tactic

-- Reduction oeis-a394409.R2
-- Credit: @nixhound
namespace OMA.R_oeis_a394409_R2

open OMA.S_oeis_a394409

/-- Each prime occurs as a cell value in the greedy triangle. -/
def H1 : Prop := ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
  (∀ r c, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c)) ∧
  ∀ p : ℕ, p.Prime → ∃ r c, c ≤ r ∧ a r c = p

/-- A pure prime power can be extended: somewhere a larger value is chosen
while all earlier neighbors are divisible by the same prime. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, a 0 0 = 2 →
  (∀ r c, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c)) →
  ∀ p k : ℕ, p.Prime → 0 < k → (∃ i j, j ≤ i ∧ a i j = p^k) →
  ∃ r c, 0 < r ∧ c ≤ r ∧ p^(k+1) < a r c ∧
    ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d → p ∣ a s d

lemma forced_multiple {a : ℕ → ℕ → ℕ} {r c p v : ℕ} (hp : p.Prime)
    (hv : 0 < v) (hd : p ∣ v) (hl : v < a r c)
    (hg : IsLeast {w | Eligible a r c w} (a r c))
    (hall : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d → p ∣ a s d) :
    ∃ i j, j ≤ i ∧ a i j = v := by
  by_contra! h
  apply hl.not_ge
  apply hg.2
  refine ⟨hv,fun i j hj _ => h i j hj,?_⟩
  intro s d hds he hn
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv)
    (Nat.dvd_gcd hd (hall s d hds he hn)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394409.main := by
  rintro ⟨a,top,g,seed⟩ extend
  refine ⟨a,top,g,?_⟩
  intro v hv
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have powers (k : ℕ) : ∃ i j, j ≤ i ∧ a i j = p^(k+1) := by
    induction k with
    | zero => simpa using seed p hp
    | succ k ih =>
      obtain ⟨r,c,hr,hc,hl,hall⟩ := extend a top g p (k+1) hp (by omega) ih
      exact forced_multiple hp (pow_pos hp.pos _) (dvd_pow_self _ (by omega)) hl (g r c hr hc) hall
  obtain ⟨r,c,hr,hc,hl,hall⟩ := extend a top g p (v+1) hp (by omega) (powers v)
  have hsize : v < p^((v+1)+1) := by
    have h := Nat.lt_pow_self (n := (v+1)+1) hp.one_lt
    omega
  exact forced_multiple hp (by omega) hd (hsize.trans hl) (g r c hr hc) hall

end OMA.R_oeis_a394409_R2

import OMAReductions.R_oeis_a400414_R1
import Mathlib

/-!
# The finite cycle certificate of A400414

`advance` sends a prime to the least prime above a bound determined by its prime index.
Iterating from `11` returns to `11` after thirteen steps, and the thirteen iterates form
the announced cycle.  Every single step is established by identifying the least prime
above an explicit bound: the target only has to be prime and the finitely many smaller
candidates composite, which the kernel checks arithmetically.
-/


namespace OMA.R_oeis_a400414_R1

open OMA.S_oeis_a400414

/-- The least prime above `b` is `q`, given that `q` is prime and no smaller candidate is. -/
lemma sInf_primes_eq (b q : ℕ) (hq : q.Prime) (hb : b < q)
    (hmin : ∀ r, r.Prime → b < r → q ≤ r) :
    sInf {x : ℕ | x.Prime ∧ b < x} = q := by
  refine le_antisymm (Nat.sInf_le (show q ∈ {x : ℕ | x.Prime ∧ b < x} from ⟨hq, hb⟩)) ?_
  have hne : {x : ℕ | x.Prime ∧ b < x}.Nonempty := ⟨q, hq, hb⟩
  obtain ⟨hp, hgt⟩ := Nat.sInf_mem hne
  exact hmin _ hp hgt

set_option maxRecDepth 100000 in
lemma step0 : advance 11 = 23 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 22 23 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step1 : advance 23 = 47 := by
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 46 47 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step2 : advance 47 = 97 := by
  have hc : Nat.count Nat.Prime 47 = 14 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 94 97 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step3 : advance 97 = 197 := by
  have hc : Nat.count Nat.Prime 97 = 24 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 194 197 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step4 : advance 197 = 397 := by
  have hc : Nat.count Nat.Prime 197 = 44 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 394 397 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step5 : advance 397 = 199 := by
  have hc : Nat.count Nat.Prime 397 = 77 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 198 199 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step6 : advance 199 = 101 := by
  have hc : Nat.count Nat.Prime 199 = 45 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 99 101 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step7 : advance 101 = 53 := by
  have hc : Nat.count Nat.Prime 101 = 25 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 50 53 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step8 : advance 53 = 29 := by
  have hc : Nat.count Nat.Prime 53 = 15 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 26 29 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step9 : advance 29 = 17 := by
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 14 17 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step10 : advance 17 = 37 := by
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 34 37 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step11 : advance 37 = 19 := by
  have hc : Nat.count Nat.Prime 37 = 11 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 18 19 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

set_option maxRecDepth 100000 in
lemma step12 : advance 19 = 11 := by
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  rw [advance]
  simp only [hc]
  norm_num
  exact sInf_primes_eq 9 11 (by norm_num) (by norm_num) (by
    intro r hr hlt
    by_contra h
    push Not at h
    interval_cases r <;> exact absurd hr (by norm_num))

/-- The thirteen iterates of `advance` starting at `11`. -/
lemma it1 : advance^[1] 11 = 23 := by simpa using step0
lemma it2 : advance^[(2)] 11 = 47 := by
  rw [show (2 : ℕ) = (1 : ℕ).succ from rfl, Function.iterate_succ_apply', it1,
    step1]
lemma it3 : advance^[(3)] 11 = 97 := by
  rw [show (3 : ℕ) = (2 : ℕ).succ from rfl, Function.iterate_succ_apply', it2,
    step2]
lemma it4 : advance^[(4)] 11 = 197 := by
  rw [show (4 : ℕ) = (3 : ℕ).succ from rfl, Function.iterate_succ_apply', it3,
    step3]
lemma it5 : advance^[(5)] 11 = 397 := by
  rw [show (5 : ℕ) = (4 : ℕ).succ from rfl, Function.iterate_succ_apply', it4,
    step4]
lemma it6 : advance^[(6)] 11 = 199 := by
  rw [show (6 : ℕ) = (5 : ℕ).succ from rfl, Function.iterate_succ_apply', it5,
    step5]
lemma it7 : advance^[(7)] 11 = 101 := by
  rw [show (7 : ℕ) = (6 : ℕ).succ from rfl, Function.iterate_succ_apply', it6,
    step6]
lemma it8 : advance^[(8)] 11 = 53 := by
  rw [show (8 : ℕ) = (7 : ℕ).succ from rfl, Function.iterate_succ_apply', it7,
    step7]
lemma it9 : advance^[(9)] 11 = 29 := by
  rw [show (9 : ℕ) = (8 : ℕ).succ from rfl, Function.iterate_succ_apply', it8,
    step8]
lemma it10 : advance^[(10)] 11 = 17 := by
  rw [show (10 : ℕ) = (9 : ℕ).succ from rfl, Function.iterate_succ_apply', it9,
    step9]
lemma it11 : advance^[(11)] 11 = 37 := by
  rw [show (11 : ℕ) = (10 : ℕ).succ from rfl, Function.iterate_succ_apply', it10,
    step10]
lemma it12 : advance^[(12)] 11 = 19 := by
  rw [show (12 : ℕ) = (11 : ℕ).succ from rfl, Function.iterate_succ_apply', it11,
    step11]

lemma it13 : advance^[13] 11 = 11 := by
  rw [show (13 : ℕ) = (12 : ℕ).succ from rfl, Function.iterate_succ_apply', it12, step12]

set_option maxRecDepth 100000 in
/-- The finite certificate: the cycle closes and the iterates are exactly `cycle`. -/
theorem cycle_certificate : H1 := by
  unfold H1
  refine ⟨it13, ?_⟩
  have h0 : advance^[0] 11 = 11 := rfl
  have hrange : Finset.range 13 = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
    decide
  rw [hrange]
  simp only [Finset.image_insert, Finset.image_singleton, h0, it1, it2, it3, it4, it5, it6, it7,
    it8, it9, it10, it11, it12, cycle]


end OMA.R_oeis_a400414_R1

/-- The finite cycle certificate of A400414: thirteen steps return to `11` and the
iterates are exactly the announced cycle. -/
theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := OMA.R_oeis_a400414_R1.cycle_certificate

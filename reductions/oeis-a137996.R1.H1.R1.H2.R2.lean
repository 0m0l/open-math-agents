import OMAReductions.R_oeis_a137996_R1_H1_R1

-- Reduction oeis-a137996.R1.H1.R1.H2.R2 of step oeis-a137996.R1.H1.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a137996_R1_H1_R1_H2_R2

open scoped Classical

lemma residual_id {n k : ℕ} (h : 2 ≤ n-k*(k+1)/2) :
    2*n = 2*(n-k*(k+1)/2) + k*(k+1) := by
  have := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  omega

/-- A common prime divisor of the remainders must divide the
difference of the indices or their sum plus one. -/
lemma collision {n i j q : ℕ} (qp : q.Prime) (ij : i < j)
    (hi : 2 ≤ n-i*(i+1)/2) (hj : 2 ≤ n-j*(j+1)/2)
    (di : q ∣ n-i*(i+1)/2) (dj : q ∣ n-j*(j+1)/2) :
    q ≤ i+j+1 := by
  have eq : 2*(n-i*(i+1)/2) = 2*(n-j*(j+1)/2) + (j-i)*(i+j+1) := by
    have sub : (j-i)*(i+j+1) + i*(i+j+1) = j*(i+j+1) := by
      rw [← add_mul,Nat.sub_add_cancel ij.le]
    nlinarith [residual_id hi,residual_id hj]
  have d : q ∣ (j-i)*(i+j+1) := by
    rw [← Nat.dvd_add_right (dvd_mul_of_dvd_right dj 2), ← eq]
    exact dvd_mul_of_dvd_right di _
  rcases qp.dvd_mul.mp d with h|h
  · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
  · exact Nat.le_of_dvd (by omega) h

/-- All composite survivors lie in the initial half-cutoff, even
though the sieve uses the entire range of triangular numbers. -/
lemma early {n k y : ℕ} (bound : 8*n ≤ 9*y^2)
    (h : 2 ≤ n-k*(k+1)/2) (rough : y < (n-k*(k+1)/2).minFac)
    (comp : ¬ (n-k*(k+1)/2).Prime) : 2*k < y := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n-k*(k+1)/2) comp
  by_contra! late
  have le := Nat.pow_le_pow_left late 2
  have lt := Nat.pow_le_pow_left (show y+1 ≤ (n-k*(k+1)/2).minFac from rough) 2
  nlinarith [residual_id h]

lemma square_condition {n k q : ℕ} (h : 2 ≤ n-k*(k+1)/2)
    (d : q ∣ n-k*(k+1)/2) : ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q] := by
  have eq : 8*n+1 = (2*k+1)^2 + 8*(n-k*(k+1)/2) := by nlinarith [residual_id h]
  refine ⟨2*k+1, Nat.ModEq.symm ?_⟩
  rw [Nat.modEq_iff_dvd' (by omega),eq,Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right d _

/-- This counts every prime representation left by the sieve.
Each composite survivor accounts for a different possible prime. -/
theorem packing {n y : ℕ} (bound : 8*n ≤ 9*y^2) (S : Finset ℕ)
    (good : ∀ i ∈ S, 2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac) :
    S.card ≤ (S.filter fun i => (n-i*(i+1)/2).Prime).card +
      ((Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
        ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]).card := by
  let r (i : ℕ) := n-i*(i+1)/2
  let T := S.filter fun i => ¬ (r i).Prime
  have info {i : ℕ} (hi : i ∈ T) : 2 ≤ r i ∧ y < (r i).minFac ∧
      ¬(r i).Prime ∧ 2*i < y := by
    obtain ⟨mem,comp⟩ := Finset.mem_filter.mp hi
    obtain ⟨h,rough⟩ := good i mem
    exact ⟨h,rough,comp,early bound h rough comp⟩
  have separate {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (lt : i < j)
      (same : (r i).minFac = (r j).minFac) : False := by
    obtain ⟨a,b,_,c⟩ := info hi
    obtain ⟨d,_,_,e⟩ := info hj
    have dd : (r i).minFac ∣ r j := same.symm ▸ Nat.minFac_dvd (r j)
    have le := collision (Nat.minFac_prime (by omega : r i ≠ 1)) lt
      (n := n) a d (Nat.minFac_dvd (r i)) dd
    omega
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => (r i).Prime)]
  apply Nat.add_le_add_left
  apply Finset.card_le_card_of_injOn (fun i => (r i).minFac)
  · intro i hi
    obtain ⟨a,b,c,_⟩ := info hi
    have le := Nat.minFac_sq_le_self (by omega : 0 < r i) c
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨b,
      Nat.le_sqrt'.mpr (le.trans (Nat.sub_le _ _))⟩, Nat.minFac_prime (by omega : r i ≠ 1),
        square_condition (n := n) (k := i) a (Nat.minFac_dvd (r i))⟩
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt (fun h => separate hj hi h he.symm))
      (le_of_not_gt (fun h => separate hi hj h he))

open OMA.S_oeis_a137996

/-- When 3 divides n, two index classes are removed by 3.
Count only the primes for which the discriminant is a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → Even n → 3 ∣ n → (∀ k : ℕ, k*(k+1)/2 ≠ n) →
    ∃ y : ℕ, 8*n ≤ 9*y^2 ∧ y + n.sqrt.sqrt/3 ≤ n.sqrt ∧
      ((Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
        ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]).card <
      ((Finset.range (n+1)).filter fun i =>
        2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card

/-- Otherwise at most one class is removed by 3.
Here the comparison uses the whole interval of primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → Even n → ¬3 ∣ n → (∀ k : ℕ, k*(k+1)/2 ≠ n) →
    ∃ y : ℕ, 8*n ≤ 9*y^2 ∧ y + n.sqrt.sqrt/3 ≤ n.sqrt ∧
      ((Finset.Ioc y n.sqrt).filter Nat.Prime).card <
      ((Finset.range (n+1)).filter fun i =>
        2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1_H1_R1.H2 := by
  intro first second n hn he
  by_cases tr : ∃ k : ℕ, k*(k+1)/2 = n
  · obtain ⟨k,h⟩ := tr
    exact ⟨0,k,Or.inl rfl,by simpa using h⟩
  push Not at tr
  obtain ⟨y,bound,lt⟩ : ∃ y : ℕ, 8*n ≤ 9*y^2 ∧
      ((Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
        ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]).card <
      ((Finset.range (n+1)).filter fun i =>
        2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card := by
    by_cases d : 3 ∣ n
    · obtain ⟨y,hy,_,lt⟩ := first n hn he d tr
      exact ⟨y,hy,lt⟩
    · obtain ⟨y,hy,_,lt⟩ := second n hn he d tr
      refine ⟨y,hy,lt_of_le_of_lt (Finset.card_le_card ?_) lt⟩
      intro q hq
      obtain ⟨hq,prime,_⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq,prime⟩
  let S := (Finset.range (n+1)).filter fun i =>
    2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac
  have good : ∀ i ∈ S, 2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have estimate := packing bound S good
  have pos : 0 < (S.filter fun i => (n-i*(i+1)/2).Prime).card := by
    change _ < S.card at lt
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨hi,prime⟩ := Finset.mem_filter.mp hi
  have := (good i hi).1
  exact ⟨_,i,Or.inr prime, Nat.sub_add_cancel (by omega)⟩

end OMA.R_oeis_a137996_R1_H1_R1_H2_R2

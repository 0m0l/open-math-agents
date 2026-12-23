import FormalConjectures.Wikipedia.Euclid

-- Reduction EuclidNumbers.euclid_numbers_are_square_free.R2 of Euclid Numbers conjecture — euclid numbers are square free
-- Credit: @i-qedaudit
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R2


theorem prod_linear {ι : Type*} (s : Finset ι) (v t : ι → ℤ) (p : ℤ)
    (h : ∀ i ∈ s, v i ≡ 1 + p*t i [ZMOD p^2]) :
    (∏ i ∈ s, v i) ≡ 1 + p*(∑ i ∈ s, t i) [ZMOD p^2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    apply ((h a (Finset.mem_insert_self a s)).mul hs).trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(t a * ∑ i ∈ s, t i), by ring⟩

theorem expanded_fermat {ι : Type*} (s : Finset ι) (v : ι → ℤ) {p : ℕ} (hp : p.Prime)
    (h : ∀ i ∈ s, ¬(p : ℤ) ∣ v i) :
    (∏ i ∈ s, v i)^(p-1) ≡
      1+(p : ℤ)*(∑ i ∈ s, (v i^(p-1)-1)/(p:ℤ)) [ZMOD (p:ℤ)^2] := by
  rw [← Finset.prod_pow]
  apply prod_linear
  intro i hi
  have hc : IsCoprime (v i) (p:ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr (h i hi)).symm
  have eq := Int.mul_ediv_cancel_of_dvd (Int.prime_dvd_pow_sub_one hp hc)
  rw [eq]
  simp

theorem tangency {p x : ℤ} {k : ℕ} (hp : Prime p) (hn : ¬p ∣ (k:ℤ)) (hx : p ∣ x-1) :
    p^2 ∣ x^k-1 ↔ p^2 ∣ x-1 := by
  have h : p^2 ∣ (x^k-1) - (x-1)*(k:ℤ) := by
    have ht := (pow_dvd_pow_of_dvd hx 2).trans (sq_dvd_add_pow_sub_sub (x-1) (1:ℤ) k)
    have heq : (1+(x-1))^k - (1:ℤ)^(k-1)*(x-1)*k - 1^k = x^k-1-(x-1)*k := by
      rw [show (1:ℤ)+(x-1) = x by ring]; simp only [one_pow, one_mul]; ring
    rw [heq] at ht
    exact ht
  constructor
  · intro h1
    apply ((hp.coprime_iff_not_dvd.mpr hn).pow_left (m:=2)).dvd_of_dvd_mul_right
    have ht := dvd_sub h1 h
    simpa only [sub_sub_cancel] using ht
  · intro h1
    have h2 : p^2 ∣ (x-1)*(k:ℤ) := dvd_mul_of_dvd_left h1 (k:ℤ)
    simpa only [sub_add_cancel] using dvd_add h h2

theorem divided_square {p s : ℤ} (hp : p ≠ 0) :
    1+p*s ≡ 1 [ZMOD p^2] ↔ p ∣ s := by
  rw [Int.modEq_iff_dvd]
  have identity : (1:ℤ)-(1+p*s) = -(p*s) := by ring
  rw [identity, dvd_neg, pow_two]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ hp
    simpa only [mul_assoc] using ha
  · exact fun h => mul_dvd_mul_left p h

theorem square_criterion {ι : Type*} (s : Finset ι) (v : ι → ℤ) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hv : ∀ i ∈ s, ¬(p : ℤ) ∣ v i)
    (hfirst : (p:ℤ) ∣ (∏ i ∈ s, v i)+1) :
    ((p:ℤ)^2 ∣ (∏ i ∈ s, v i)+1) ↔
      (p:ℤ) ∣ ∑ i ∈ s, (v i^(p-1)-1)/(p:ℤ) := by
  let a := ∏ i ∈ s, v i
  have oddp := hp.odd_of_ne_two (by omega)
  have evenk : Even (p-1) := by obtain ⟨j,hj⟩ := oddp; exact ⟨j,by omega⟩
  have cop : ¬(p:ℤ) ∣ ((p-1:ℕ):ℤ) := by
    have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact_mod_cast hn
  have first : (p:ℤ) ∣ -a-1 := by
    rw [show -a-1 = -(a+1) by ring]
    exact dvd_neg.mpr hfirst
  have lift := tangency (Nat.prime_iff_prime_int.mp hp) cop first
  rw [evenk.neg_pow] at lift
  have eqn : -a-1 = -(a+1) := by ring
  rw [eqn, dvd_neg] at lift
  have expand := expanded_fermat s v hp hv
  have eq : a^(p-1) ≡ 1 [ZMOD (p:ℤ)^2] ↔
      (p:ℤ) ∣ ∑ i ∈ s, (v i^(p-1)-1)/(p:ℤ) := by
    rw [← divided_square (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)]
    exact ⟨fun u => expand.symm.trans u, fun u => expand.trans u⟩
  change ((p:ℤ)^2 ∣ a+1) ↔ _
  rw [← lift, ← eq]
  rw [Int.modEq_iff_dvd, show (1:ℤ)-a^(p-1) = -(a^(p-1)-1) by ring, dvd_neg]


/-- All indices are covered even though the proposed prime divisor is bounded. -/
def H1 : Prop := ∀ n q : ℕ, q.Prime → q ≤ 100000 → ¬ q^2 ∣ EuclidNumbers.Euclid n

/-- At an ordinary prime divisor, only the additive Fermat quotient modulo that prime remains. -/
def H2 : Prop := ∀ n q : ℕ, q.Prime → 100000 < q → q ∣ EuclidNumbers.Euclid n →
    ¬ (q : ℤ) ∣ ∑ i ∈ Finset.range n, (((Nat.nth Nat.Prime i : ℤ)^(q-1)-1)/(q:ℤ))

theorem main : H1 → H2 → type_of% @EuclidNumbers.euclid_numbers_are_square_free := by
  intro small large n
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq hbad
  rw [← pow_two] at hbad
  by_cases hs : q ≤ 100000
  · exact small n q hq hs hbad
  have hbig : 100000 < q := by omega
  have hfirst : q ∣ EuclidNumbers.Euclid n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hbad
  let v : ℕ → ℤ := fun i => Nat.nth Nat.Prime i
  have he : (EuclidNumbers.Euclid n : ℤ) = (∏ i ∈ Finset.range n, v i)+1 := by
    simp [EuclidNumbers.Euclid, v, add_comm]
  have hfirstZ : (q:ℤ) ∣ (∏ i ∈ Finset.range n, v i)+1 := by
    rw [←he]
    exact_mod_cast hfirst
  have hbadZ : (q:ℤ)^2 ∣ (∏ i ∈ Finset.range n, v i)+1 := by
    rw [←he]
    exact_mod_cast hbad
  have hv : ∀ i ∈ Finset.range n, ¬ (q : ℤ) ∣ v i := by
    intro i hi hqi
    have htotal := hqi.trans (Finset.dvd_prod_of_mem v hi)
    have hone : (q:ℤ) ∣ 1 := by simpa using dvd_sub hfirstZ htotal
    exact hq.not_dvd_one (by exact_mod_cast hone)
  exact large n q hq hbig hfirst
    ((square_criterion (Finset.range n) v hq (by omega) hv hfirstZ).mp hbadZ)

end OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R2

import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3

-- Reduction Erdos931.erdos_931.variants.exists_prime.R3.H2.R2 of step Erdos931.erdos_931.variants.exists_prime.R3.H2
-- Credit: @minimumnz

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R2

/-!
Let D be the width of the product interval containing all cross-products.
Suppose the supports agree and a common prime P divides X₀ and Y₀ from the
two blocks. If p divides X and Y, the products XY₀ and X₀Y are multiples
of Pp in an interval of width D. For Pp > D they must be equal. Thus large
factor matches all have a single fixed ratio. Two successive terms of the
later block cannot both be matched at that ratio, as this would force
Y₀ to divide the smaller X₀.
-/
open Finset

lemma hit {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    p ∈ (∏ i ∈ Icc 1 k, (n+i)).primeFactors ↔ p - n % p ≤ k := by
  have hlt := Nat.mod_lt n hp.pos
  constructor
  · intro h
    obtain ⟨i,hi,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.dvd_of_mem_primeFactors h)
    rw [mem_Icc] at hi
    have hh : p ∣ n%p+i := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
      exact Nat.mod_eq_zero_of_dvd hd
    have := Nat.le_of_dvd (by omega : 0 < n%p+i) hh
    omega
  · intro h
    have hd : p ∣ n + (p-n%p) := by
      refine ⟨n/p+1,?_⟩
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mod_add_div n p
      omega
    have hi : p-n%p ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,h⟩
    refine Nat.mem_primeFactors.mpr ⟨hp,hd.trans (dvd_prod_of_mem _ hi),?_⟩
    exact prod_ne_zero_iff.mpr fun i hi => by rw [mem_Icc] at hi; omega

lemma aligned {L U r s p P : ℕ} (hr : L ≤ r) (hr' : r ≤ U)
    (hs : L ≤ s) (hs' : s ≤ U) (hd : P*p ∣ r) (he : P*p ∣ s)
    (hb : U-L < P*p) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < s-r) (Nat.dvd_sub he hd)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < r-s) (Nat.dvd_sub hd he)
    omega

lemma bounds {A B k l i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 l) :
    (A+1)*(B+1) ≤ (A+i)*(B+j) ∧ (A+i)*(B+j) ≤ (A+k)*(B+l) := by
  rw [mem_Icc] at hi hj
  constructor <;> gcongr <;> omega

lemma common {A B k l : ℕ}
    (h : (∏ i ∈ Icc 1 k, (A+i)).primeFactors = (∏ j ∈ Icc 1 l, (B+j)).primeFactors)
    (p : ℕ) (hp : p.Prime) (i : ℕ) (hi : i ∈ Icc 1 k) (hd : p ∣ A+i) :
    ∃ j ∈ Icc 1 l, p ∣ B+j := by
  have hm : p ∈ (∏ i ∈ Icc 1 k, (A+i)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd.trans (dvd_prod_of_mem _ hi),
      prod_ne_zero_iff.mpr fun t ht => by rw [mem_Icc] at ht;omega⟩
  rw [h] at hm
  exact (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.dvd_of_mem_primeFactors hm)

/-- In the smooth case only residues for l < p ≤ √D need to be distinguished. -/
def H1 : Prop :=
  ∀ k l A B : ℕ, 3 ≤ l → l ≤ k → k < A → 100000 ≤ A →
    A+k ≤ B → B < 2*A →
    let D := (A+k)*(B+l) - (A+1)*(B+1)
    (∀ i ∈ Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ A+i → p < A ∧ p*p ≤ D) →
    (∀ j ∈ Icc 1 l, ∀ p : ℕ, p.Prime → p ∣ B+j → p < A ∧ p*p ≤ D) →
    ∃ p : ℕ, p.Prime ∧ l < p ∧ p*p ≤ D ∧ ¬ (p-A%p ≤ k ↔ p-B%p ≤ l)

/-- Given a large shared prime P, every term with a prime above D/P must have
a partner on the same rational line as the P-pair. In particular one term in
each adjacent pair of the second interval is D/P-smooth. The remaining task
is to separate the two lists of residues below this smaller cutoff. -/
def H2 : Prop :=
  ∀ k l A B : ℕ, 3 ≤ l → l ≤ k → k < A → 100000 ≤ A →
    A+k ≤ B → B < 2*A →
    let D := (A+k)*(B+l) - (A+1)*(B+1)
    ∀ P u v : ℕ, P.Prime → D < P*P →
    u ∈ Icc 1 k → v ∈ Icc 1 l → P ∣ A+u → P ∣ B+v →
    (∀ i ∈ Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ A+i →
      p < A ∧ (D < P*p → ∃ j ∈ Icc 1 l, (A+i)*(B+v) = (A+u)*(B+j))) →
    (∀ j ∈ Icc 1 l, ∀ p : ℕ, p.Prime → p ∣ B+j →
      p < A ∧ (D < P*p → ∃ i ∈ Icc 1 k, (A+i)*(B+v) = (A+u)*(B+j))) →
    (∀ j ∈ Ico 1 l, ∃ t ∈ Icc j (j+1), ∀ p : ℕ, p.Prime → p ∣ B+t → P*p ≤ D) →
    ∃ p : ℕ, p.Prime ∧ l < p ∧ P*p ≤ D ∧ ¬ (p-A%p ≤ k ↔ p-B%p ≤ l)

lemma adjacent {A B k l u v P D : ℕ}
    (hg : A+k ≤ B) (hu : u ∈ Icc 1 k) (hv : v ∈ Icc 1 l)
    (h : ∀ j ∈ Icc 1 l, ∀ p : ℕ, p.Prime → p ∣ B+j →
      p < A ∧ (D < P*p → ∃ i ∈ Icc 1 k, (A+i)*(B+v) = (A+u)*(B+j))) :
    ∀ j ∈ Ico 1 l, ∃ t ∈ Icc j (j+1), ∀ p : ℕ, p.Prime → p ∣ B+t → P*p ≤ D := by
  intro j hj
  rw [mem_Ico] at hj
  by_contra! no
  obtain ⟨p,hp,hd,hl⟩ := no j (mem_Icc.mpr (by omega))
  obtain ⟨q,hq,he,hm⟩ := no (j+1) (mem_Icc.mpr (by omega))
  obtain ⟨r,_,hr⟩ := (h j (mem_Icc.mpr (by omega)) p hp hd).2 hl
  obtain ⟨s,_,hs⟩ := (h (j+1) (mem_Icc.mpr (by omega)) q hq he).2 hm
  rw [mem_Icc] at hu hv
  have hdiv : B+v ∣ A+u := by
    have h₁ : B+v ∣ (A+u)*(B+j) := hr ▸ dvd_mul_left _ _
    have h₂ : B+v ∣ (A+u)*(B+(j+1)) := hs ▸ dvd_mul_left _ _
    rw [← Nat.add_assoc B, Nat.mul_add, Nat.mul_one] at h₂
    exact (Nat.dvd_add_right h₁).mp h₂
  have := Nat.le_of_dvd (by omega : 0 < A+u) hdiv
  omega

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R3.H2 := by
  intro small big k l A B hl hk ha hA hg hb s₁ s₂ same
  let D := (A+k)*(B+l) - (A+1)*(B+1)
  have eq (p : ℕ) (hp : p.Prime) : p-A%p ≤ k ↔ p-B%p ≤ l := by
    rw [← hit hp,← hit hp,same]
  by_cases hs : ∀ i ∈ Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ A+i → p*p ≤ D
  · have hs' (j) (hj : j ∈ Icc 1 l) (p : ℕ) (hp : p.Prime) (hd : p ∣ B+j) : p*p ≤ D := by
      obtain ⟨i,hi,he⟩ := common same.symm p hp j hj hd
      exact hs i hi p hp he
    obtain ⟨p,hp,_,_,hne⟩ := small k l A B hl hk ha hA hg hb
      (fun i hi p hp hd => ⟨s₁ i hi p hp hd,hs i hi p hp hd⟩)
      (fun j hj p hp hd => ⟨s₂ j hj p hp hd,hs' j hj p hp hd⟩)
    exact hne (eq p hp)
  push Not at hs
  obtain ⟨u,hu,P,hP,hPu,hlarge⟩ := hs
  obtain ⟨v,hv,hPv⟩ := common same P hP u hu hPu
  have line (i) (hi : i ∈ Icc 1 k) (j) (hj : j ∈ Icc 1 l)
      (p) (hpi : p ∣ A+i) (hpj : p ∣ B+j) (ht : D < P*p) :
      (A+i)*(B+v) = (A+u)*(B+j) := by
    obtain ⟨r,r'⟩ := bounds (A:=A) (B:=B) hi hv
    obtain ⟨s,s'⟩ := bounds (A:=A) (B:=B) hu hj
    exact aligned r r' s s' (by rw [Nat.mul_comm P]; exact Nat.mul_dvd_mul hpi hPv)
      (Nat.mul_dvd_mul hPu hpj) ht
  have right : ∀ j ∈ Icc 1 l, ∀ p : ℕ, p.Prime → p ∣ B+j →
      p < A ∧ (D < P*p → ∃ i ∈ Icc 1 k, (A+i)*(B+v) = (A+u)*(B+j)) := by
    intro j hj p hp hd
    obtain ⟨i,hi,he⟩ := common same.symm p hp j hj hd
    exact ⟨s₂ j hj p hp hd,fun ht => ⟨i,hi,line i hi j hj p he hd ht⟩⟩
  obtain ⟨p,hp,_,_,hne⟩ := big k l A B hl hk ha hA hg hb P u v hP hlarge hu hv hPu hPv
    (by
      intro i hi p hp hd
      obtain ⟨j,hj,he⟩ := common same p hp i hi hd
      exact ⟨s₁ i hi p hp hd,fun ht => ⟨j,hj,line i hi j hj p hd he ht⟩⟩)
    right (adjacent hg hu hv right)
  exact hne (eq p hp)

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R2

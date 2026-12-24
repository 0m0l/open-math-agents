import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2
-- Credit: @kumagi

/-!
We count only primes p ≡ -1 mod 32. Ordinary links have the form
p+1 = c q for c ∈ {2,4,8,16}. Modulo 3 and 5 an infinite path must
eventually have constant multiplier 2 or 8, impossible by Fermat.
The sum of inverse shifted primes in a forest with k starts is at most
twice the sum at the starts. Thus any family of fixed positive limiting
abundancy above one must have a bounded start. Removing it either decreases
k or produces another bounded start along an ordinary link. This argument
does not assume a bound on the exponents of Mersenne primes.

The child count adapts @physbuzz's exponent-five reduction. The residue
argument builds on the exponent-eleven pure ray reduction. We use the
parent's normalization and the ancestor's prime ownership and 3-budget.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

/-- Bound the number of Mersenne prime divisors. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 13 →
    (∀ d ∈ ({2, 4, 6, 9, 11, 16, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    ((n.primeFactors.filter fun p => 32 ∣ p+1 ∧ p+1 = 2^((p+1).factorization 2))).card ≤ C

/-- Bound the count of the other prime divisors in the single residue class. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 13 →
    (∀ d ∈ ({2, 4, 6, 9, 11, 16, 21, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    ((n.primeFactors.filter fun p => 32 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))).card ≤ C

lemma no_constant (S : ℕ → Prop) (c : ℕ) (hc : c = 2 ∨ c = 8)
    (pr : ∀ p, S p → p.Prime ∧ 5 < p)
    (step : ∀ p, S p → ∃ q, S q ∧ q+1 = c*p) {p : ℕ} (hp : S p) : False := by
  obtain ⟨pp,lp⟩ := pr p hp
  have co : p.Coprime c := by
    have h : p.Coprime 2 := pp.coprime_iff_not_dvd.mpr fun h =>
      (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    rcases hc with rfl|rfl
    · exact h
    · exact h.pow_right 3
  have run (i : ℕ) : ∃ q, S q ∧ p+i ≤ q ∧
      (c-1)*q = c^i*((c-1)*p-1)+1 := by
    induction i with
    | zero => exact ⟨p,hp,by omega,by rw [pow_zero,one_mul]; rcases hc with rfl|rfl <;> omega⟩
    | succ i ih =>
      obtain ⟨q,hq,le,eq⟩ := ih
      obtain ⟨r,hr,e⟩ := step q hq
      refine ⟨r,hr,?_,?_⟩
      · rcases hc with rfl|rfl <;> omega
      · rw [pow_succ',mul_assoc]
        rcases hc with rfl|rfl <;> norm_num at e eq ⊢ <;> omega
  obtain ⟨q,hq,le,eq⟩ := run (p-1)
  have h' := ((Nat.ModEq.pow_card_sub_one_eq_one pp co.symm).mul_right ((c-1)*p-1)).add_right 1
  have t : 1 ≤ (c-1)*p := by rcases hc with rfl|rfl <;> omega
  rw [←eq,one_mul,Nat.sub_add_cancel t] at h'
  have dv : p ∣ (c-1)*q := Nat.dvd_of_mod_eq_zero (by
    change ((c-1)*q)%p = ((c-1)*p)%p at h'
    simpa using h')
  rcases pp.dvd_mul.mp dv with d|d
  · rcases hc with rfl|rfl
    · have := Nat.le_of_dvd (by decide : 0 < 2-1) d
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 8-1) d
      by_cases e : p=7
      · -- For c = 8 and p = 7 restart at its successor.
        subst p
        obtain ⟨r,hr,er⟩ := step 7 hp
        have r55 : r = 55 := by omega
        exact (by decide : ¬Nat.Prime 55) (r55 ▸ (pr r hr).1)
      have ne : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) pp
      omega
  · have := (Nat.prime_dvd_prime_iff_eq pp (pr q hq).1).mp d
    omega

theorem no_walk (S : ℕ → Prop) (pr : ∀ p, S p → p.Prime ∧ 3 < p)
    (step : ∀ p, S p → ∃ q, S q ∧ (q+1 = 2*p ∨ q+1 = 4*p ∨ q+1 = 8*p ∨ q+1 = 16*p))
    {p : ℕ} (hp : S p) : False := by
  have next {x : ℕ} (hx : S x) : ∃ q, S q ∧ 5 < q ∧ q%3 = 1 ∧ q%5 ≠ 0 ∧
      (q+1 = 2*x ∨ q+1 = 4*x ∨ q+1 = 8*x ∨ q+1 = 16*x) := by
    obtain ⟨q,hq,e⟩ := step x hx
    have := (pr x hx).2
    have big : 5 < q := by omega
    have ne (t : ℕ) (ht : t.Prime) (lt : t < q) : q%t ≠ 0 :=
      fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq ht (pr q hq).1).mp (Nat.dvd_of_mod_eq_zero h))
    have n3 := ne 3 Nat.prime_three (by omega)
    refine ⟨q,hq,big,?_,ne 5 (by decide) big,e⟩
    have nx : x%3 ≠ 0 := fun h => (by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr x hx).1).mp (Nat.dvd_of_mod_eq_zero h)
      omega)
    omega
  have not3 (x : ℕ) (h : S x ∧ 5 < x ∧ x%3=1 ∧ x%5=3) : False := by
    apply no_constant (fun t => S t ∧ 5<t ∧ t%3=1 ∧ t%5=3) 8 (Or.inr rfl)
      (fun t ht => ⟨(pr t ht.1).1,ht.2.1⟩) _ h
    rintro t ⟨ht,_,t3,t5⟩
    obtain ⟨q,hq,b,u,v,e⟩ := next ht
    exact ⟨q,⟨hq,b,u,by omega⟩,by omega⟩
  have not2 (x : ℕ) (h : S x) (u : x%3=1) (v : x%5=2) : False := by
    obtain ⟨q,hq,b,f,g,e⟩ := next h
    exact not3 q ⟨hq,b,f,by omega⟩
  have keep {x : ℕ} (h : S x) (u : x%3=1) (v : x%5 ≠ 0) :
      ∃ q, (S q ∧ 5<q ∧ q%3=1 ∧ q%5=1) ∧ (x%5=1 → q+1=2*x) := by
    obtain ⟨q,hq,b,f,g,e⟩ := next h
    have nq : q%5 ≠ 2 := not2 q hq f
    have nq' : q%5 ≠ 3 := fun d => not3 q ⟨hq,b,f,d⟩
    exact ⟨q,⟨hq,b,f,by omega⟩,by omega⟩
  obtain ⟨x,hx,_,u,v,_⟩ := next hp
  obtain ⟨y,hy,_⟩ := keep hx u v
  apply no_constant (fun t => S t ∧ 5<t ∧ t%3=1 ∧ t%5=1) 2 (Or.inl rfl)
    (fun t ht => ⟨(pr t ht.1).1,ht.2.1⟩) _ hy
  rintro t ⟨ht,_,t3,t5⟩
  obtain ⟨q,hq,e⟩ := keep ht t3 (by omega)
  exact ⟨q,hq,e t5⟩

lemma prod_bounds (P : Finset ℕ) (pr : ∀ x ∈ P, 3 < x) :
    1 - (∑ x ∈ P, 1/((x:ℚ)-1)) ≤ (∏ x ∈ P, (x:ℚ)/(x+1)) ∧
      (∏ x ∈ P, (x:ℚ)/(x+1)) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P h ih =>
    have hx : (3:ℚ) < x := by exact_mod_cast pr x (mem_insert_self ..)
    obtain ⟨l,u⟩ := ih (fun y hy => pr y (mem_insert_of_mem hy))
    rw [sum_insert h,prod_insert h]
    have hb : 1/((x:ℚ)+1) ≤ 1/(x-1:ℚ) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have he : (x:ℚ)/(x+1) = 1 - 1/(x+1:ℚ) := by field_simp; ring
    constructor
    · rw [he]
      nlinarith [mul_le_mul_of_nonneg_left u (by positivity : (0:ℚ) ≤ 1/(x+1:ℚ))]
    · exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (x:ℚ)/(x+1))).trans
        (by rw [mul_one]; exact (div_le_iff₀ (by positivity)).mpr (by linarith))

lemma forest_tail (R : ℕ → ℕ → Prop) [DecidableRel R]
    (grow : ∀ x y, R x y → 2*x ≤ y+1)
    (P : Finset ℕ) (pr : ∀ x ∈ P, 3 < x) (own : (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, R x y → R x z → y=z))
    (k M : ℕ) (cnt : (P.filter fun y => ¬∃ x ∈ P, R x y).card ≤ k)
    (large : ∀ y ∈ (P.filter fun y => ¬∃ x ∈ P, R x y), M+1 < y) (pos : 0 < M) :
    (∑ x ∈ P, 1/((x:ℚ)-1)) ≤ 2*k/(M:ℚ) := by
  let D := fun y => ∃ x ∈ P, R x y
  let T := P.filter D
  let w := fun x : ℕ => 1/((x:ℚ)-1)
  have claimed : ∀ y ∈ T, ∃ x ∈ P, R x y := fun _ h => (mem_filter.mp h).2
  choose! f hf link using claimed
  have inj : Set.InjOn f T := by
    intro y hy z hz eq
    exact own (f y) (hf y hy) y (filter_subset _ _ hy) z (filter_subset _ _ hz)
      (link y hy) (eq.symm ▸ link z hz)
  have wt : ∀ x ∈ P, (3:ℚ) < x := fun x hx => by exact_mod_cast pr x hx
  have internal : 2*(∑ y ∈ T, w y) ≤ ∑ x ∈ P, w x := by
    rw [mul_sum]
    calc
      _ ≤ ∑ y ∈ T, w (f y) := by
        apply sum_le_sum
        intro y hy
        have x := wt _ (hf y hy)
        have l := wt y (filter_subset _ _ hy)
        have g : 2*(f y:ℚ) ≤ y+1 := by exact_mod_cast grow _ _ (link y hy)
        dsimp [w]
        rw [←mul_div_assoc]
        exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
      _ = ∑ x ∈ T.image f, w x := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact image_subset_iff.mpr hf
        · intro x hx _
          exact one_div_nonneg.mpr (by linarith [wt x hx])
  have outer : (∑ y ∈ P with ¬D y, w y) ≤ k/(M:ℚ) := by
    calc
      _ ≤ ∑ _y ∈ P.filter (fun y => ¬D y), 1/(M:ℚ) := by
        apply sum_le_sum
        intro y hy
        have l : (M:ℚ)+1 < y := by exact_mod_cast large y hy
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cnt) (by positivity)
  have split : (∑ x ∈ T, w x) + (∑ y ∈ P with ¬D y, w y) = ∑ x ∈ P, w x :=
    sum_filter_add_sum_filter_not P D w
  change (∑ x ∈ P, w x) ≤ _
  rw [mul_div_assoc]
  linarith


lemma fix_small (D : ℕ → ℕ → Prop) {M : ℕ}
    (h : ∀ B : ℕ, ∃ p ≤ M, ∃ a > B, D p a) :
    ∃ p ≤ M, ∀ B : ℕ, ∃ a > B, D p a := by
  by_contra! bad
  choose! f hf using bad
  obtain ⟨p,hp,a,ha,d⟩ := h (∑ i ∈ range (M+1), f i)
  have l : f p ≤ ∑ i ∈ range (M+1), f i :=
    single_le_sum (f:=f) (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega))
  exact hf p hp a (by omega) d

lemma erased_starts (R : ℕ → ℕ → Prop) [DecidableRel R]
    {P : Finset ℕ} {p k : ℕ}
    (own : (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, R x y → R x z → y=z))
    (sp : p ∈ (P.filter fun y => ¬∃ x ∈ P, R x y))
    (cnt : (P.filter fun y => ¬∃ x ∈ P, R x y).card ≤ k) :
    let T := ((P.erase p).filter fun y => ¬∃ x ∈ P.erase p, R x y)
    T.card < k ∨ (T.card ≤ k ∧ ∃ y ∈ T, R p y) := by
  let U := (P.filter fun y => ¬∃ x ∈ P, R x y)
  let T := ((P.erase p).filter fun y => ¬∃ x ∈ P.erase p, R x y)
  have dec : (U.erase p).card < k := by
    have pos := card_pos.mpr (show U.Nonempty from ⟨p,sp⟩)
    change U.card ≤ k at cnt
    rw [card_erase_of_mem (show p ∈ U from sp)]
    omega
  have old (z : ℕ) (hz : z ∈ T) (no : ¬R p z) : z ∈ U.erase p := by
    obtain ⟨m,h⟩ := mem_filter.mp hz
    refine mem_erase.mpr ⟨ne_of_mem_erase m,mem_filter.mpr ⟨mem_of_mem_erase m,?_⟩⟩
    rintro ⟨x,hx,e⟩
    exact h ⟨x,mem_erase.mpr ⟨fun a => no (a ▸ e),hx⟩,e⟩
  by_cases ex : ∃ y ∈ T, R p y
  · refine Or.inr ⟨?_,ex⟩
    obtain ⟨y,hy,e⟩ := ex
    have sub : T ⊆ insert y (U.erase p) := by
      intro z hz
      by_cases r : R p z
      · exact mem_insert.mpr (.inl (own p (mem_filter.mp sp).1 z
          (mem_of_mem_erase (mem_filter.mp hz).1) y (mem_of_mem_erase (mem_filter.mp hy).1) r e))
      · exact mem_insert_of_mem (old z hz r)
    exact (card_le_card sub).trans ((card_insert_le ..).trans dec)
  · exact Or.inl (lt_of_le_of_lt (card_le_card (show T ⊆ U.erase p from
      fun z hz => old z hz (fun e => ex ⟨z,hz,e⟩))) dec)

set_option maxHeartbeats 1200000 in
theorem starts_bound (k : ℕ) (C : ℚ) (hc : 0 < C) :
    let R := (fun x y : ℕ => y+1=2*x ∨ y+1=4*x ∨ y+1=8*x ∨ y+1=16*x)
    ∃ A : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ,
      (fun (C : ℚ) (a : ℕ) (P : Finset ℕ) =>
      (∀ x ∈ P, x.Prime ∧ 3 < x) ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, R x y → R x z → y=z) ∧
      (∏ x ∈ P, (x:ℚ)/(x+1)) = C*(1+1/(2:ℚ)^a)) C a P →
      (P.filter fun y => ¬∃ x ∈ P, R x y).card ≤ k → a ≤ A := by
  let R := (fun x y : ℕ => y+1=2*x ∨ y+1=4*x ∨ y+1=8*x ∨ y+1=16*x)
  let ok := (fun (C : ℚ) (a : ℕ) (P : Finset ℕ) =>
      (∀ x ∈ P, x.Prime ∧ 3 < x) ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, R x y → R x z → y=z) ∧
      (∏ x ∈ P, (x:ℚ)/(x+1)) = C*(1+1/(2:ℚ)^a))
  let roots := fun P : Finset ℕ => (P.filter fun y => ¬∃ x ∈ P, R x y)
  have grow : ∀ x y, R x y → 2*x ≤ y+1 := by
    intro x y e
    dsimp [R] at e
    omega
  change ∃ A : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ, ok C a P → (roots P).card ≤ k → a ≤ A
  induction k using Nat.strong_induction_on generalizing C with
  | h k ih =>
    by_contra! unb
    have lt : C < 1 := by
      obtain ⟨a,P,⟨pr,_,eq⟩,_,_⟩ := unb 0
      have hi := (prod_bounds P (fun x hx => (pr x hx).2)).2
      rw [eq] at hi
      nlinarith [show 0 < C*(1/(2:ℚ)^a) by positivity]
    let S := fun p : ℕ => ∃ c : ℚ, 0 < c ∧ ∀ B : ℕ, ∃ a > B, ∃ P : Finset ℕ,
        ok c a P ∧ (roots P).card ≤ k ∧ p ∈ roots P
    have sp : ∀ p, S p → p.Prime ∧ 3 < p := by
      rintro p ⟨c,_,v⟩
      obtain ⟨a,_,P,h,_,hp⟩ := v 0
      exact h.1 p (mem_filter.mp hp).1
    have step : ∀ p, S p → ∃ q, S q ∧ R p q := by
      rintro p ⟨c,hc',v⟩
      let d := c * ((p:ℚ)+1)/p
      have pp := (sp p ⟨c,hc',v⟩).2
      have hd : 0 < d := by dsimp [d]; positivity
      let D := fun y a => R p y ∧ ∃ P : Finset ℕ,
        ok d a P ∧ (roots P).card ≤ k ∧ y ∈ roots P
      have existsY : ∀ B : ℕ, ∃ y ≤ 16*p, ∃ a > B, D y a := by
        intro B
        have kp : 0 < k := by
          obtain ⟨a,_,P,_,n,m⟩ := v 0
          exact (card_pos.mpr ⟨p,m⟩).trans_le n
        obtain ⟨A,bound⟩ := ih (k-1) (by omega) d hd
        obtain ⟨a,ha,P,⟨pr,own,eq⟩,n,m⟩ := v (max A B)
        have pm : p ∈ P := (mem_filter.mp m).1
        have new : ok d a (P.erase p) := by
          refine ⟨fun x hx => pr x (mem_of_mem_erase hx),fun x hx y hy z hz =>
            own x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z (mem_of_mem_erase hz),?_⟩
          rw [← prod_erase_mul _ _ pm] at eq
          have pn : (p:ℚ) ≠ 0 := by positivity
          dsimp [d]
          rw [← mul_div_assoc] at eq
          have ee := (div_eq_iff (by positivity : (p:ℚ)+1 ≠ 0)).mp eq
          apply mul_right_cancel₀ pn
          rw [ee]
          field_simp
        rcases erased_starts R own m n with drop|⟨cnt,y,hy,e⟩
        · have := bound a _ new (Nat.le_sub_one_of_lt drop)
          omega
        · exact ⟨y,by dsimp [R] at e; omega,a,by omega,e,_,new,cnt,hy⟩
      obtain ⟨y,_,w⟩ := fix_small D existsY
      obtain ⟨a,_,e,_⟩ := w 0
      refine ⟨y,⟨d,hd,?_⟩,e⟩
      intro B
      obtain ⟨a,ha,_,u⟩ := w B
      exact ⟨a,ha,u⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (4*k/(1-C))
    let M := m+1
    have mp : 0 < M := by dsimp [M]; omega
    have tiny : 2*k/(M:ℚ) < (1-C)/2 := by
      have l : 4*k/(1-C) < (M:ℚ) := hm.trans (by dsimp [M]; push_cast; linarith)
      have t := (div_lt_iff₀ (by linarith : 0 < 1-C)).mp l
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    obtain ⟨b,hb⟩ := exists_nat_gt (2*C/(1-C))
    have ex : ∀ B : ℕ, ∃ p ≤ M+1, ∃ a > B, ∃ P : Finset ℕ,
        ok C a P ∧ (roots P).card ≤ k ∧ p ∈ roots P := by
      intro B
      obtain ⟨a,P,h,n,ha⟩ := unb (max B b)
      obtain ⟨pr,own,eq⟩ := h
      have t : 2*C/(1-C) < (2:ℚ)^a := hb.trans (by
        exact_mod_cast (show b < 2^a from lt_trans (by omega : b<a) (Nat.lt_two_pow_self)))
      have small : C*(1+1/(2:ℚ)^a) < 1-(1-C)/2 := by
        have l := (div_lt_iff₀ (by linarith : 0 < 1-C)).mp t
        rw [mul_add,mul_one,←mul_div_assoc,mul_one]
        rw [←lt_sub_iff_add_lt']
        apply (div_lt_iff₀ (by positivity)).mpr
        linarith
      by_contra! bad
      have large : ∀ y ∈ roots P, M+1 < y := by
        intro y hy
        by_contra! e
        exact bad y e a (by omega) P ⟨pr,own,eq⟩ n hy
      have ht := forest_tail R grow P (fun x hx => (pr x hx).2) own k M n large mp
      have lo := (prod_bounds P (fun x hx => (pr x hx).2)).1
      rw [eq] at lo
      linarith
    obtain ⟨p,_,w⟩ := fix_small _ ex
    exact no_walk S sp step (p:=p) ⟨C,hc,w⟩

lemma branch_children {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (_no3 : 3 ∉ P)
    (closed : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (square : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, ¬r*r ∣ p+1)
    {p : ℕ} (hp : p ∈ P) (low : ¬(32 ∣ p+1 ∨ p ≤ 15)) (clean : ¬3 ∣ p+1) :
    1+(if p ∈ (P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r))) then 1 else 0) ≤ (P.filter (fun r => r ∣ p+1)).card := by
  have pp:=pr p hp
  have po:=pp.1.odd_of_ne_two pp.2
  obtain ⟨m,hm⟩:=po
  have binary : ∃ x : ℕ, 1 < x ∧ ¬2 ∣ x ∧
      (p+1=2*x ∨ p+1=4*x ∨ p+1=8*x ∨ p+1=16*x) := by
    by_cases a : 4 ∣ p+1
    · by_cases b : 8 ∣ p+1
      · by_cases c : 16 ∣ p+1
        · exact ⟨(p+1)/16,by omega,by omega,by omega⟩
        · exact ⟨(p+1)/8,by omega,by omega,by omega⟩
      · exact ⟨(p+1)/4,by omega,by omega,by omega⟩
    · exact ⟨m+1,by omega,by omega,by omega⟩
  obtain ⟨x,large,odd,eq⟩ := binary
  have xd : x ∣ p+1 := by
    rcases eq with e|e|e|e <;> rw [e] <;> exact dvd_mul_left _ _
  let r:=x.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ x := Nat.minFac_dvd _
  have all {t : ℕ} (pt : t.Prime) (ht : t ∣ x) :
      t ∈ P.filter (fun z => z ∣ p+1) ∧ t ≠ 2 ∧ t ≠ 3 := by
    have d : t ∣ p+1 := ht.trans xd
    have nt : t ≠ 2 := by rintro rfl;exact odd ht
    have th : t ≠ 3 := by rintro rfl;exact clean d
    exact ⟨mem_filter.mpr ⟨closed _ pt nt th _ hp d,d⟩,nt,th⟩
  obtain ⟨rm,r2,r3⟩:=all rp rd
  by_cases ex : p ∈ (P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r)))
  · rw [if_pos ex]
    obtain ⟨z,hz⟩:=rd
    have nz : z ≠ 1 := by
      intro h;rw [h,mul_one] at hz
      exact (mem_filter.mp ex).2 ⟨r,(mem_filter.mp rm).1,by omega⟩
    let t:=z.minFac
    have tp : t.Prime := Nat.minFac_prime nz
    have tz : t ∣ z := Nat.minFac_dvd _
    have tx : t ∣ x := hz ▸ dvd_mul_of_dvd_right tz _
    have neq : r ≠ t := by
      intro h
      have sq : r*r ∣ x := by rw [hz];exact Nat.mul_dvd_mul_left _ (h ▸ tz)
      exact square r rp r2 r3 p hp (sq.trans xd)
    exact one_lt_card.mpr ⟨r,rm,t,(all tp tx).1,neq⟩
  · rw [if_neg ex]
    exact card_pos.mpr ⟨r,rm⟩

theorem exceptional_count {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (no3 : 3 ∉ P)
    (closed : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (owned : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (square : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ p ∈ P, ¬r*r ∣ p+1) :
    ((P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r)))).card ≤ 2*((P.filter (fun p => 32 ∣ p+1 ∨ p ≤ 15)).card+
      (P.filter (fun p => 3 ∣ p+1)).card) := by
  let children:=fun p => P.filter (fun r => r ∣ p+1)
  have dis : (P : Set ℕ).PairwiseDisjoint children := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hr'
    exact ne (owned r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hr').2)
  have small : P.biUnion children ⊆ P := by
    intro r hr;obtain ⟨q,_,hq⟩:=mem_biUnion.mp hr;exact (mem_filter.mp hq).1
  have edges:=card_le_card small
  rw [card_biUnion dis] at edges
  have sumB:=sum_le_sum (s:=P) (f:=fun p => 1+(if p ∈ (P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r))) then 1 else 0 : ℕ))
    (g:=fun p => (children p).card+((if 32 ∣ p+1 ∨ p ≤ 15 then 1 else 0)+(if 3 ∣ p+1 then 1 else 0))*2)
    (fun p hp => by
      by_cases hi : 32 ∣ p+1 ∨ p ≤ 15
      · simp only [if_pos hi];split_ifs <;> omega
      by_cases cl : 3 ∣ p+1
      · simp only [if_neg hi,if_pos cl];split_ifs <;> omega
      simpa [hi,cl,children] using branch_children pr no3 closed square hp hi cl)
  simp only [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,mul_one,sum_boole] at sumB
  have ex : P.filter (fun p => p ∈ (P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r))))=(P.filter (fun x => ¬∃ r ∈ P, (x+1=2*r ∨ x+1=4*r ∨ x+1=8*r ∨ x+1=16*r))) := by
    ext x;simp only [mem_filter];tauto
  rw [ex] at sumB
  simp only [Nat.cast_id] at sumB
  omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨L,leaves⟩ ⟨J,jumps⟩
  let C : ℚ := (1+3^13)/(2*3^13)
  obtain ⟨A,bound⟩ := starts_bound (2*(L+J+16+13)) C (by dsimp [C]; positivity)
  refine ⟨A,?_⟩
  intro n hn rep e13 sieve force o1 o2 o3
  have l := leaves n hn rep e13 sieve force o1 o2 o3
  have j := jumps n hn rep e13 sieve force o1 o2 o3
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let a := padicValNat 2 n
  obtain ⟨pr,no3,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.setup3 hn rep
  rw [e13] at eq
  change (∀ x ∈ P, x.Prime ∧ x ≠ 2) at pr
  change 3 ∉ P at no3
  change (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P,p) at eq
  obtain ⟨cl,_,uniq,_,_,sq,_,_⟩ := facts pr (prime_dvd_prime_pow (e:=13) Nat.prime_three) eq
  have own : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hr
    exact uniq r (pr r hr).1 (pr r hr).2
      (fun h => no3 ((mem_singleton.mp h) ▸ hr))
  have cnt := exceptional_count pr no3
    (fun r rp r2 r3 => cl r rp r2 (by simpa using r3)) own
    (fun r rp r2 r3 => sq r rp r2 (by simpa using r3))
  have three : (P.filter fun p => 3 ∣ p+1).card ≤ 13 := by
    by_contra! large
    have div := prod_dvd_prod_of_dvd (s:=P.filter fun p => 3 ∣ p+1) (fun _ => 3) (fun q => q+1)
      (fun q hq => (mem_filter.mp hq).2)
    rw [prod_const] at div
    exact budget_kernel3 pr no3 eq (filter_subset _ _)
      ((pow_dvd_pow 3 large).trans (dvd_mul_of_dvd_right div _))
  have wide : (P.filter fun p => 32 ∣ p+1 ∨ p ≤ 15).card ≤ L+J+16 := by
    let X := n.primeFactors.filter fun p => 32 ∣ p+1 ∧ p+1 = 2^((p+1).factorization 2)
    let Y := n.primeFactors.filter fun p => 32 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2)
    have sub : (P.filter fun p => 32 ∣ p+1 ∨ p ≤ 15) ⊆ X ∪ Y ∪ range 16 := by
      intro p hp
      obtain ⟨m,h⟩ := mem_filter.mp hp
      have pm : p ∈ n.primeFactors := mem_of_mem_erase (mem_filter.mp m).1
      rcases h with h|h
      · apply mem_union_left
        by_cases e : p+1 = 2^((p+1).factorization 2)
        · exact mem_union_left _ (mem_filter.mpr ⟨pm,h,e⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨pm,h,e⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le X Y).trans (Nat.add_le_add l j)) (card_range _).le))
  have rd {x y : ℕ} (e : y+1=2*x ∨ y+1=4*x ∨ y+1=8*x ∨ y+1=16*x) : x ∣ y+1 := by
    rcases e with h|h|h|h <;> rw [h] <;> exact dvd_mul_left _ _
  refine bound a P ⟨?_,fun x hx y hy z hz f g => own x hx y hy z hz (rd f) (rd g),?_⟩
    (cnt.trans (Nat.mul_le_mul_left _ (Nat.add_le_add wide three)))
  · intro x hx
    obtain ⟨xp,x2⟩ := pr x hx
    have x3 : x ≠ 3 := by rintro rfl; exact no3 hx
    have := xp.two_le
    exact ⟨xp,by omega⟩
  · have eq' : ((2:ℚ)^a+1)*(1+3^13)*(∏ p ∈ P, ((p:ℚ)+1)) =
        2^(a+1)*3^13*(∏ p ∈ P,(p:ℚ)) := by
      have e := congrArg (fun z : ℕ => (z:ℚ)) eq
      push_cast at e
      convert e using 1 <;> norm_num
    rw [pow_succ (2:ℚ) a] at eq'
    rw [prod_div_distrib]
    have pos : (0:ℚ) < ∏ p ∈ P, ((p:ℚ)+1) := prod_pos fun p _ => by positivity
    apply (div_eq_iff pos.ne').mpr
    dsimp [C]
    field_simp
    linarith only [eq']

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R3

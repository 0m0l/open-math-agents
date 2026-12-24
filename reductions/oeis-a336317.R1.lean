import OMAStatements.S_oeis_a336317

-- Reduction oeis-a336317.R1 of A336317: Numbers k such that A122111(k) [conjugated prime factorization of k] is one of Ore's Harmonic numbers (in A001599).
-- Credit: @dysfunctionalsapien
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a336317_R1

open OMA.S_oeis_a336317 ArithmeticFunction

private lemma bounds (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b ∧ ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, List.foldr_cons] at *
    obtain ⟨u,v⟩ := ih (fun x hx => h x (.inr hx))
    refine ⟨max_le (h a (.inl rfl)) u, ?_⟩
    rintro x (rfl | hx)
    · exact le_max_left _ _
    · exact (v _ hx).trans (le_max_right _ _)

private lemma transform {k p : ℕ} (hk : 1 < k) (hp : p.Prime) (hd : p ∣ k)
    (hm : ∀ q : ℕ, q.Prime → q ∣ k → q ≤ p) (hs : p ^ 2 ∣ k) :
    1 < conj k ∧ ¬ 2 ∣ conj k := by
  let l := k.primeFactorsList.map Nat.primeCounting
  obtain ⟨u,v⟩ := bounds l p.primeCounting (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact Nat.monotone_primeCounting (hm q (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)))
  have lo := v p.primeCounting (List.mem_map.mpr
    ⟨p, (Nat.mem_primeFactorsList (by omega : k ≠ 0)).mpr ⟨hp,hd⟩, rfl⟩)
  have nz : p.primeCounting ≠ 0 := mt Nat.primeCounting_eq_zero_iff.mp
    (not_le.mpr hp.one_lt)
  let s := Finset.Icc 1 (l.foldr max 0)
  let f := fun j : ℕ => Nat.nth Nat.Prime (l.countP (fun a => decide (j ≤ a)) - 1)
  have big : ∀ j ∈ s, 2 < f j := by
    intro j hj
    have h := (Finset.mem_Icc.mp hj).2.trans u
    have hcount : 2 ≤ l.countP (fun a => decide (j ≤ a)) := by
      obtain ⟨m,he⟩ := hs
      rw [pow_two, mul_assoc] at he
      have hm0 : m ≠ 0 := by intro e; simp [e] at he; omega
      have perm := (Nat.perm_primeFactorsList_mul hp.ne_zero
        (mul_ne_zero hp.ne_zero hm0)).trans
        ((Nat.perm_primeFactorsList_mul hp.ne_zero hm0).append_left p.primeFactorsList)
      rw [Nat.primeFactorsList_prime hp] at perm
      unfold l
      rw [he, List.countP_eq_length_filter,
        ((perm.map Nat.primeCounting).filter (fun a => decide (j ≤ a))).length_eq]
      simp [h]
    unfold f
    exact lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime _)
  change 1 < ∏ j ∈ s, f j ∧ ¬ 2 ∣ ∏ j ∈ s, f j
  constructor
  · have hprod := Finset.prod_lt_prod_of_nonempty (s := s) (f := fun _ => 1) (g := f)
      (fun _ _ => Nat.zero_lt_one) (fun j hj => lt_trans (by decide : 1 < 2) (big j hj))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    simpa using hprod
  · intro hdv
    obtain ⟨j,hj,h2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp hdv
    have hpr : (f j).Prime := Nat.prime_nth_prime _
    exact (big j hj).ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2)

private lemma edge {n g : ℕ} (hn : 1 < n) (hg : 1 < g)
    (hd : g ∣ n) (he : g ∣ sigma 1 n) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
      q ∣ ∑ i ∈ Finset.range (n.factorization r + 1), r ^ i := by
  obtain ⟨q,hq,hgq⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hn0 : n ≠ 0 := by omega
  rw [sigma_one_apply, Nat.sum_divisors hn0] at he
  obtain ⟨r,hr,hrq⟩ := (hq.prime.dvd_finsetProd_iff _).mp (hgq.trans he)
  refine ⟨q, Nat.mem_primeFactors.mpr ⟨hq,hgq.trans hd,hn0⟩, r, hr, ?_, hrq⟩
  rintro rfl
  rw [Finset.sum_range_succ', pow_zero] at hrq
  have hdv : q ∣ ∑ i ∈ Finset.range (n.factorization q), q ^ (i+1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self _ (by omega)
  exact hq.not_dvd_one ((Nat.dvd_add_right hdv).mp hrq)

private lemma geomOdd (p : ℕ) (hp : ¬ 2 ∣ p) (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, ¬ 2 ∣ t ∧ k ∣ (∑ i ∈ Finset.range k, p ^ i) * t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 2 ∣ k
    · obtain ⟨m,rfl⟩ := h
      obtain ⟨t,ht,hd⟩ := ih m (by omega) (by omega)
      refine ⟨t,ht,?_⟩
      rw [two_mul, Finset.sum_range_add]
      simp_rw [pow_add, ← Finset.mul_sum]
      rw [← one_add_mul, mul_assoc, ← two_mul]
      have hm : ¬ 2 ∣ p ^ m := fun h => hp (Nat.prime_two.dvd_of_dvd_pow h)
      exact mul_dvd_mul (by omega : 2 ∣ 1 + p ^ m) hd
    · exact ⟨k,h,dvd_mul_left _ _⟩

private lemma oddMultiplier {n : ℕ} (hn : n ≠ 0) (ho : ¬ 2 ∣ n) :
    ∃ t : ℕ, ¬ 2 ∣ t ∧ sigma 0 n ∣ sigma 1 n * t := by
  rw [sigma_zero_apply, Nat.card_divisors hn, sigma_one_apply, Nat.sum_divisors hn]
  have aux : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      ∃ t : ℕ, ¬ 2 ∣ t ∧ (∏ p ∈ s, (n.factorization p + 1)) ∣
        (∏ p ∈ s, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) * t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1,by decide,by simp⟩
    | @insert p s h ih =>
      intro hsub
      obtain ⟨t,ht,hd⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      have hp := Nat.dvd_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))
      obtain ⟨u,hu,he⟩ := geomOdd p (fun h => ho (h.trans hp)) (n.factorization p + 1)
        (Nat.succ_pos _)
      refine ⟨u*t, fun h => (Nat.prime_two.dvd_mul.mp h).elim hu ht, ?_⟩
      rw [Finset.prod_insert h, Finset.prod_insert h, mul_mul_mul_comm]
      exact mul_dvd_mul he hd
  exact aux _ (Finset.Subset.refl _)

-- Separate odd multiperfect numbers from nonintegral abundancy ratios.
def H1 : Prop := ∀ n a : ℕ, 1 < n → ¬ 2 ∣ n → 1 < a → (∃ c : ℕ, ¬ 2 ∣ c ∧ sigma 0 n = a * c) →
  sigma 1 n ≠ n * a

def H2 : Prop := ∀ n a b : ℕ, 1 < n → ¬ 2 ∣ n → 1 < b → b < a →
  a.Coprime b → b ∣ n → (∃ c : ℕ, ¬ 2 ∣ c ∧ sigma 0 n = a * c) →
  (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
    q ∣ ∑ i ∈ Finset.range (n.factorization r + 1), r ^ i) →
  sigma 1 n * b ≠ n * a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336317.main := by
  rintro h1 h2 k hk hh ⟨p,hp,hd,hm,hs⟩
  let n := conj k
  obtain ⟨hn,ho⟩ := transform hk hp hd hm hs
  change 1 < n at hn
  have hsum : n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hpos := Finset.single_le_sum (f := fun i : ℕ => i)
      (fun i _ => Nat.zero_le i) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
    omega
  let g := Nat.gcd (sigma 1 n) n
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  let a := sigma 1 n / g
  let b := n / g
  have ea : g * a = sigma 1 n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hab : b < a := lt_of_mul_lt_mul_left (by rw [eb, ea]; exact hsum : g * b < g * a)
    (Nat.zero_le _)
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hv : sigma 1 n ∣ n * sigma 0 n := hh.2
  have ha : a ∣ sigma 0 n := by
    apply cop.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [ea, ← mul_assoc, eb]
    exact hv
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eb; omega)
  have hodd : ∃ c : ℕ, ¬ 2 ∣ c ∧ sigma 0 n = a * c := by
    obtain ⟨c,hc⟩ := ha
    obtain ⟨t,ht,hdv⟩ := oddMultiplier (by omega : n ≠ 0) ho
    rw [hc, ← ea, mul_comm g a, mul_assoc] at hdv
    have hct := Nat.dvd_of_mul_dvd_mul_left (show 0 < a by omega) hdv
    refine ⟨c, fun h => ?_, hc⟩
    exact (Nat.prime_two.dvd_mul.mp (h.trans hct)).elim
      (fun h2 => ho (h2.trans (show g ∣ n from ⟨b, eb.symm⟩))) ht
  by_cases hb1 : b = 1
  · rw [hb1, mul_one] at eb
    exact h1 n a hn ho (by omega) hodd (by rw [← ea, eb])
  have hgt : 1 < g := by
    by_contra! h
    rw [show g = 1 by omega, one_mul] at ea
    have hd0 : 0 < sigma 0 n := by
      rw [sigma_zero_apply]
      exact Finset.card_pos.mpr ⟨n, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
    have hle := Nat.le_of_dvd hd0 ha
    rw [sigma_zero_apply] at hle
    exact hsum.not_ge (ea ▸ hle.trans (Nat.card_divisors_le_self n))
  have hgn : g ∣ n := ⟨b,eb.symm⟩
  apply h2 n a b hn ho (by omega) hab cop ⟨g, by rw [mul_comm, eb]⟩ hodd
    (edge hn hgt hgn ⟨a,ea.symm⟩)
  calc
    sigma 1 n * b = g * a * b := by rw [ea]
    _ = g * b * a := by ring
    _ = n * a := by rw [eb]

end OMA.R_oeis_a336317_R1 

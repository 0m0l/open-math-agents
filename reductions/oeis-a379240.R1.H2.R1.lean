import OMAReductions.R_oeis_a379240_R1

/-! The indexing of the primorial log follows @longvvy's zero-defect proof,
lefttosolve2/open-math-agents pull request 256695.
-/

namespace OMA.R_oeis_a379240_R1_H2_R1

open OMA.S_oeis_a379240

private theorem indexed_prime (k : ℕ) : (pr k).Prime := Nat.prime_nth_prime k

private theorem indexed_prime_strict : StrictMono pr :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem weight_pos (k : ℕ) : 0 < P k := by
  unfold P
  exact Finset.prod_pos fun i _ => (indexed_prime i).pos

private theorem weight_succ (k : ℕ) : P (k + 1) = P k * pr k := by
  simp [P, Finset.prod_range_succ]

private theorem weight_dvd {k l : ℕ} (h : k ≤ l) : P k ∣ P l := by
  induction l, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ l _ ih =>
    rw [weight_succ]
    exact dvd_mul_of_dvd_left ih _

private theorem logarithm_as_prefix {n K : ℕ} (hn : 0 < n) (hK : n < K) :
    A276085 n = ∑ k ∈ Finset.range K, n.factorization (pr k) * P k := by
  have nth_count {p : ℕ} (hp : p.Prime) : pr (Nat.count Nat.Prime p) = p :=
    Nat.nth_count hp
  have hsub : n.primeFactors.image (Nat.count Nat.Prime) ⊆ Finset.range K := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hindex := indexed_prime_strict.id_le (Nat.count Nat.Prime p)
    rw [nth_count (Nat.prime_of_mem_primeFactors hp)] at hindex
    exact Finset.mem_range.mpr
      ((hindex.trans (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))).trans_lt hK)
  unfold A276085
  calc
    _ = ∑ p ∈ n.primeFactors, n.factorization (pr (Nat.count Nat.Prime p)) *
          P (Nat.count Nat.Prime p) := by
            exact Finset.sum_congr rfl fun p hp => by rw [nth_count (Nat.prime_of_mem_primeFactors hp)]
    _ = ∑ k ∈ n.primeFactors.image (Nat.count Nat.Prime), n.factorization (pr k) * P k := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          simpa only [nth_count (Nat.prime_of_mem_primeFactors ha),
            nth_count (Nat.prime_of_mem_primeFactors hb)] using congrArg pr hab
    _ = _ := by
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      have hzero : n.factorization (pr k) = 0 := by
        by_contra he
        have prime := indexed_prime k
        have mem := prime.mem_primeFactors
          ((prime.dvd_iff_one_le_factorization hn.ne').mpr (Nat.pos_of_ne_zero he)) hn.ne'
        exact hnot (Finset.mem_image.mpr ⟨pr k, mem, indexed_prime_strict.injective (nth_count prime)⟩)
      simp [hzero]

private theorem logarithm_mod_prefix {n k : ℕ} (hn : 0 < n) :
    A276085 n % P k =
      (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) % P k := by
  have hprefix (K : ℕ) (hk : k ≤ K) :
      (∑ l ∈ Finset.range K, n.factorization (pr l) * P l) % P k =
        (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) % P k := by
    induction K, hk using Nat.le_induction with
    | base => rfl
    | succ K hK ih =>
      have hd : P k ∣ n.factorization (pr K) * P K :=
        dvd_mul_of_dvd_right (weight_dvd hK) _
      rw [Finset.sum_range_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero,
        Nat.mod_mod, ih]
  rw [logarithm_as_prefix hn (K := n + k + 1) (by omega)]
  exact hprefix _ (by omega)

private theorem carries {n : ℕ} (hn : 0 < n) :
    let c := fun k => (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) / P k
    c 0 = 0 ∧ ∀ k,
      c (k + 1) = (n.factorization (pr k) + c k) / pr k ∧
      A276085 n / P k % pr k = (n.factorization (pr k) + c k) % pr k := by
  let c := fun k => (∑ l ∈ Finset.range k, n.factorization (pr l) * P l) / P k
  change c 0 = 0 ∧ _
  refine ⟨by simp [c], fun k => ?_⟩
  have hstep :
      (∑ l ∈ Finset.range (k + 1), n.factorization (pr l) * P l) / P k =
        n.factorization (pr k) + c k := by
    rw [Finset.sum_range_succ, mul_comm (n.factorization (pr k)) (P k),
      Nat.add_mul_div_left _ _ (weight_pos k), add_comm]
  constructor
  · dsimp only [c] at hstep ⊢
    rw [weight_succ, ← Nat.div_div_eq_div_mul, hstep]
  · have eq := congrArg (fun x : ℕ => x / P k) (logarithm_mod_prefix (k := k + 1) hn)
    rw [weight_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hstep] at eq
    exact eq

private theorem decoded_pos (m : ℕ) : 0 < A276086 m := by
  unfold A276086
  exact Finset.prod_pos fun k _ => pow_pos (indexed_prime k).pos _

private theorem decoded_exponent (m k : ℕ) :
    (A276086 m).factorization (pr k) = m / P k % pr k := by
  unfold A276086
  rw [Nat.factorization_prod_apply (fun l _ => pow_ne_zero _ (indexed_prime l).ne_zero)]
  have summand (l : ℕ) :
      (pr l ^ (m / P l % pr l)).factorization (pr k) =
        if l = k then m / P k % pr k else 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, (indexed_prime l).factorization,
      Finsupp.single_apply]
    by_cases h : l = k
    · subst l
      simp
    · have hpr : pr l ≠ pr k := fun he => h (indexed_prime_strict.injective he)
      simp [h, hpr]
  simp_rw [summand]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    have hK : m < k := by simp only [Finset.mem_range, not_lt] at h; omega
    have weight_ge (l : ℕ) : l < P l := by
      induction l with
      | zero => simp [P]
      | succ l ih =>
        rw [weight_succ]
        have := Nat.mul_le_mul_left (P l) (indexed_prime l).two_le
        omega
    rw [Nat.div_eq_of_lt (hK.trans (weight_ge k)), Nat.zero_mod]

private theorem same_carry_gives_same_input {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {c : ℕ → ℕ}
    (ci : ∀ k, c (k + 1) = (i.factorization (pr k) + c k) / pr k ∧
      A276085 i / P k % pr k = (i.factorization (pr k) + c k) % pr k)
    (cj : ∀ k, c (k + 1) = (j.factorization (pr k) + c k) / pr k ∧
      A276085 j / P k % pr k = (j.factorization (pr k) + c k) % pr k)
    (hD : 0 < A376418 i) (he : A376418 i = A376418 j) : i = j := by
  let u := A276086 (A276085 i)
  let v := A276086 (A276085 j)
  have hd : 0 < i - u := hD
  change i - u = j - v at he
  have hcross : i * v = j * u := by
    apply Nat.eq_of_factorization_eq (mul_ne_zero hi.ne' (decoded_pos _).ne')
      (mul_ne_zero hj.ne' (decoded_pos _).ne')
    intro p
    rw [Nat.factorization_mul hi.ne' (decoded_pos _).ne',
      Nat.factorization_mul hj.ne' (decoded_pos _).ne', Finsupp.add_apply, Finsupp.add_apply]
    by_cases hp : p.Prime
    · obtain ⟨k, rfl⟩ : ∃ k, pr k = p := ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩
      rw [decoded_exponent, decoded_exponent, (ci k).2, (cj k).2]
      have di := Nat.mod_add_div (i.factorization (pr k) + c k) (pr k)
      have dj := Nat.mod_add_div (j.factorization (pr k) + c k) (pr k)
      rw [← (ci k).1] at di
      rw [← (cj k).1] at dj
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hi' : i = u + (i - u) := by omega
  have hj' : j = v + (i - u) := by omega
  have eq : (i - u) * v = (i - u) * u := by
    have heq : (u + (i - u)) * v = (v + (i - u)) * u := by
      conv_rhs => rw [← hj']
      conv_lhs => rw [← hi']
      exact hcross
    rw [add_mul, add_mul, mul_comm v u] at heq
    exact Nat.add_left_cancel heq
  have huv := (Nat.mul_left_cancel_iff hd).mp eq
  omega

private theorem gcd_adjacent {i j p : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hp : p.Prime) (hg : A085731 i = A085731 j)
    (gcd_formula : ∀ n p : ℕ, 0 < n → p.Prime →
      (A085731 n).factorization p =
        n.factorization p - if p ∣ n.factorization p then 0 else 1)
    (hlt : i.factorization p < j.factorization p) :
    j.factorization p = i.factorization p + 1 := by
  have he := congrArg (fun n : ℕ => n.factorization p) hg
  rw [gcd_formula i p hi hp, gcd_formula j p hj hp] at he
  split at he <;> split at he <;> omega

private theorem carry_collision {i j k c : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hg : A085731 i = A085731 j) (hD : 0 < A376418 i) (he : A376418 i = A376418 j)
    (gcd_formula : ∀ n p : ℕ, 0 < n → p.Prime →
      (A085731 n).factorization p =
        n.factorization p - if p ∣ n.factorization p then 0 else 1)
    (hlt : (i.factorization (pr k) + c) / pr k < (j.factorization (pr k) + c) / pr k)
    (di : (A276086 (A276085 i)).factorization (pr k) =
      (i.factorization (pr k) + c) % pr k)
    (dj : (A276086 (A276085 j)).factorization (pr k) =
      (j.factorization (pr k) + c) % pr k) :
    i.factorization (pr k) = 0 ∧ j.factorization (pr k) = 1 ∧ c % pr k = pr k - 1 := by
  let p := pr k
  have hp := indexed_prime k
  change p.Prime at hp
  have hsmall : i.factorization p < j.factorization p := by
    by_contra! h
    exact (not_lt_of_ge (Nat.div_le_div_right (Nat.add_le_add_right h c))) hlt
  have hadj := gcd_adjacent hi hj hp hg gcd_formula hsmall
  change (i.factorization p + c) / p < (j.factorization p + c) / p at hlt
  change _ = (i.factorization p + c) % p at di
  change _ = (j.factorization p + c) % p at dj
  have step : (j.factorization p + c) = (i.factorization p + c) + 1 := by omega
  have hdi : (i.factorization p + c) % p = p - 1 := by
    have next := Nat.add_mod (i.factorization p + c) 1 p
    by_contra h
    have small : (i.factorization p + c) % p + 1 < p := by
      have := Nat.mod_lt (i.factorization p + c) hp.pos
      omega
    rw [Nat.mod_eq_of_lt (show 1 < p from hp.two_le), Nat.mod_eq_of_lt small, ← step] at next
    have h1 := Nat.mod_add_div (i.factorization p + c) p
    have h2 := Nat.mod_add_div (j.factorization p + c) p
    rw [next] at h2
    have ht : p * ((i.factorization p + c) / p) < p * ((j.factorization p + c) / p) :=
      Nat.mul_lt_mul_of_pos_left hlt hp.pos
    omega
  have hdj : (j.factorization p + c) % p = 0 := by
    rw [step, Nat.add_mod, hdi, Nat.mod_eq_of_lt (show 1 < p from hp.two_le)]
    rw [Nat.sub_add_cancel (by have := hp.two_le; omega), Nat.mod_self]
  have hzero : i.factorization p = 0 := by
    by_contra hne
    have hi0 : p ∣ i := (hp.dvd_iff_one_le_factorization hi.ne').mpr (Nat.pos_of_ne_zero hne)
    have hj0 : p ∣ j := (hp.dvd_iff_one_le_factorization hj.ne').mpr (by omega)
    have bu : p ∣ A276086 (A276085 i) := by
      apply (hp.dvd_iff_one_le_factorization (decoded_pos _).ne').mpr
      change 1 ≤ (A276086 (A276085 i)).factorization (pr k)
      rw [di, hdi]
      have := hp.two_le
      omega
    have bv : ¬ p ∣ A276086 (A276085 j) := by
      rw [hp.dvd_iff_one_le_factorization (decoded_pos _).ne']
      change ¬ 1 ≤ (A276086 (A276085 j)).factorization (pr k)
      rw [dj, hdj]
      decide
    have dvd_i : p ∣ A376418 i := Nat.dvd_sub hi0 bu
    have dvd_j : p ∣ A376418 j := he ▸ dvd_i
    have dec_j : A276086 (A276085 j) ≤ j := by
      have hd : 0 < A376418 j := he ▸ hD
      unfold A376418 at hd
      omega
    have hj_sum : A376418 j + A276086 (A276085 j) = j :=
      Nat.sub_add_cancel dec_j
    have hsum : p ∣ A376418 j + A276086 (A276085 j) := by rwa [hj_sum]
    exact bv ((Nat.dvd_add_iff_right dvd_j).mpr hsum)
  change i.factorization p = 0 ∧ j.factorization p = 1 ∧ c % p = p - 1
  refine ⟨hzero, by rw [hadj, hzero], ?_⟩
  simpa only [hzero, zero_add] using hdi

/-- Formula for the prime exponents of the derivative gcd. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime →
    (A085731 n).factorization p =
      n.factorization p - if p ∣ n.factorization p then 0 else 1

/-- A remaining collision must begin its different carries at a prime
appearing to the first power on only one side, with incoming carry equal
on both sides and congruent to minus one modulo that prime. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → 0 < A376418 i → 0 < A376418 j →
    Squarefree (i / i.gcd j) → Squarefree (j / i.gcd j) →
    i.factorization 2 / 2 = j.factorization 2 / 2 →
    deriv i = deriv j → A085731 i = A085731 j →
    (∃ k : ℕ,
      let a := (∑ l ∈ Finset.range k, i.factorization (pr l) * P l) / P k
      let b := (∑ l ∈ Finset.range k, j.factorization (pr l) * P l) / P k
      a = b ∧ a % pr k = pr k - 1 ∧
        ((i.factorization (pr k) = 0 ∧ j.factorization (pr k) = 1) ∨
         (j.factorization (pr k) = 0 ∧ i.factorization (pr k) = 1))) →
    A376418 i ≠ A376418 j

theorem main : H1 → H2 → OMA.R_oeis_a379240_R1.H2 := by
  intro gcd_formula claim i j hi hj hne hD hE sqi sqj two hd hg he
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  let a := fun k => (∑ l ∈ Finset.range k, i.factorization (pr l) * P l) / P k
  let b := fun k => (∑ l ∈ Finset.range k, j.factorization (pr l) * P l) / P k
  have ⟨ha0, ha⟩ := carries hi'
  have ⟨hb0, hb⟩ := carries hj'
  change a 0 = 0 at ha0
  change b 0 = 0 at hb0
  change ∀ k, a (k+1) = (i.factorization (pr k) + a k) / pr k ∧
    A276085 i / P k % pr k = (i.factorization (pr k) + a k) % pr k at ha
  change ∀ k, b (k+1) = (j.factorization (pr k) + b k) / pr k ∧
    A276085 j / P k % pr k = (j.factorization (pr k) + b k) % pr k at hb
  have hex : ∃ k, a k ≠ b k := by
    by_contra! h
    have eq : a = b := funext h
    rw [← eq] at hb
    exact hne (same_carry_gives_same_input hi' hj' ha hb hD he)
  let k := Nat.find hex
  have hk : a k ≠ b k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz] at hk
    exact hk (ha0.trans hb0.symm)
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hab : a l = b l := Classical.not_not.mp (Nat.find_min hex (show l < k by omega))
  apply claim i j hi hj hne hD hE sqi sqj two hd hg _ he
  refine ⟨l, hab, ?_⟩
  rw [hl, (ha l).1, (hb l).1, ← hab] at hk
  have dI := (decoded_exponent (A276085 i) l).trans (ha l).2
  have dJ := (decoded_exponent (A276085 j) l).trans (hb l).2
  rw [← hab] at dJ
  rcases lt_or_gt_of_ne hk with h | h
  · obtain ⟨ei, ej, hc⟩ := carry_collision hi' hj' hg hD he gcd_formula h dI dJ
    exact ⟨hc, Or.inl ⟨ei, ej⟩⟩
  · obtain ⟨ej, ei, hc⟩ := carry_collision hj' hi' hg.symm hE he.symm gcd_formula h dJ dI
    exact ⟨hc, Or.inr ⟨ej, ei⟩⟩

end OMA.R_oeis_a379240_R1_H2_R1

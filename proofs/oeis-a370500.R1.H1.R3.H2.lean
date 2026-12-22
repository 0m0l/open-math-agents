import OMAReductions.R_oeis_a370500_R1_H1_R3

/-!
The greedy construction and indexing lemmas through terms_tend_to_infinity
are adapted from https://github.com/lefttosolve2/open-math-agents/pull/249154
(file proofs/oeis-a370500.R1.H1.R2.H2.lean). The recurrence argument and odd_alternative
are from https://lefttosolve.com/p/oeis-a370500.R1.H1, desk notes
2405748, 2405753 and 2405759.
-/

namespace Greedy370500

open OMA.S_oeis_a370500

/-- Every noninitial value has a prime factor contributing at least two to its sum. -/
theorem two_le_sopfr (m : ℕ) (hm : 2 ≤ m) : 2 ≤ sopfr m := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  exact hp.two_le.trans (List.le_sum_of_mem
    ((Nat.mem_primeFactorsList_iff_dvd (by omega : m ≠ 0) hp).mpr hd))

/-- Large prime powers give compatible neighbors beyond every finite bound. -/
theorem exists_large_compatible (m B : ℕ) (hm : 2 ≤ m) :
    ∃ x, B < x ∧ m.Coprime x ∧ ¬ (sopfr m).Coprime (sopfr x) := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max m B + 1)
  have hpm : m < p := by omega
  have hpB : B < p := by omega
  have hr := two_le_sopfr m hm
  have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd (by omega : 0 < m) hd).not_gt hpm)
  refine ⟨p ^ sopfr m, hpB.trans_le (le_self_pow (by omega) (by omega)),
    hc.symm.pow_right _, ?_⟩
  have hsum : sopfr (p ^ sopfr m) = sopfr m * p := by
    simp [sopfr, hp.primeFactorsList_pow]
  rw [hsum]
  intro h
  have hs := h.of_dvd_right (dvd_mul_right (sopfr m) p)
  have : sopfr m = 1 := by simpa using hs
  omega

/-- The natural-number infimum satisfies every requirement on the next term. -/
theorem next_spec (l : List ℕ) (h : 2 ≤ l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ (next l).Coprime (l.headD 0) ∧
      ¬ (sopfr (next l)).Coprime (sopfr (l.headD 0)) := by
  obtain ⟨x, hx, hc, hs⟩ := exists_large_compatible (l.headD 0) l.sum h
  apply Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ y ∉ l ∧ y.Coprime (l.headD 0) ∧
    ¬ (sopfr y).Coprime (sopfr (l.headD 0))})
  refine ⟨x, ?_, fun hmem => hx.not_ge (List.le_sum_of_mem hmem),
    hc.symm, fun hcop => hs hcop.symm⟩
  omega

private noncomputable def indexed : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => next (terms k)

private theorem history_eq (k : ℕ) :
    (terms k).reverse = (List.range (k + 2)).map indexed := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private theorem value_succ (k : ℕ) : a (k + 1) = indexed k := by
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, history_eq]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
  simp

private theorem mem_history {m k : ℕ} :
    m ∈ terms k ↔ ∃ j < k + 2, indexed j = m := by
  rw [← List.mem_reverse, history_eq]
  simp

private theorem head_indexed (k : ℕ) : (terms k).headD 0 = indexed (k + 1) := by
  cases k <;> rfl

private theorem head_ge_two (k : ℕ) : 2 ≤ (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hpos, hnew, _, _⟩ := next_spec (terms k) ih
    have hone : 1 ∈ terms k := mem_history.mpr ⟨0, by omega, rfl⟩
    have hne : next (terms k) ≠ 1 := fun h => hnew (h ▸ hone)
    change 2 ≤ next (terms k)
    omega


theorem a_one : a 1 = 1 := value_succ 0

theorem maps_pos : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  cases n with
  | zero => omega
  | succ k =>
    rw [value_succ]
    cases k with
    | zero => decide
    | succ k => exact le_trans (by decide : 1 ≤ 2) ((head_indexed k) ▸ head_ge_two k)

private theorem indexed_ne_before {i j : ℕ} (hij : i < j) : indexed i ≠ indexed j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      decide
    | succ j =>
      have hm : indexed i ∈ terms j := mem_history.mpr ⟨i, hij, rfl⟩
      intro he
      change indexed i = next (terms j) at he
      exact (next_spec (terms j) (head_ge_two j)).2.1 (he ▸ hm)

theorem inj_pos : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [value_succ] at he
      rcases lt_trichotomy i j with h | h | h
      · exact (indexed_ne_before h he).elim
      · rw [h]
      · exact (indexed_ne_before h he.symm).elim

theorem greedy_le {m i : ℕ} (hi : 2 ≤ i) (hm : 2 ≤ m)
    (hmiss : ∀ j, 1 ≤ j → j ≤ i → a j ≠ m)
    (hc : m.Coprime (a i)) (hs : ¬ (sopfr m).Coprime (sopfr (a i))) :
    a (i + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  rw [value_succ, indexed]
  apply Nat.sInf_le
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, he⟩ := mem_history.mp h
    exact hmiss (j + 1) (by omega) (by omega) ((value_succ j).trans he)
  · simpa only [head_indexed, value_succ] using hc
  · simpa only [head_indexed, value_succ] using hs

theorem terms_tend_to_infinity : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have hz : a 0 = 0 := by simp [a]
  have hi : Function.Injective a := by
    intro i j hij
    by_cases h₁ : i = 0
    · subst i
      by_contra h₂
      have hpos : 1 ≤ a j := maps_pos (show 1 ≤ j by omega)
      omega
    by_cases h₂ : j = 0
    · subst j
      have hpos : 1 ≤ a i := maps_pos (show 1 ≤ i by omega)
      omega
    exact inj_pos (show 1 ≤ i by omega) (show 1 ≤ j by omega) hij
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

end Greedy370500

namespace OMA.S_oeis_a370500

private lemma add_sopfr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    sopfr (a*b) = sopfr a + sopfr b := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul ha.ne' hb.ne').sum_eq,List.sum_append]

private lemma same_sum {x y : ℕ} (s t : List ℕ)
    (hx : s.prod=x) (hy : t.prod=y) (hs : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ t, Nat.Prime p) (he : s.sum=t.sum) : sopfr x=sopfr y :=
  (Nat.primeFactorsList_unique hx hs).sum_eq.symm.trans
    (he.trans (Nat.primeFactorsList_unique hy ht).sum_eq)

private lemma odd_block (k : ℕ) :
    ∃ y : ℕ, 0 < y ∧ y < 30*2^k ∧ Odd y ∧ sopfr y = sopfr (30*2^k) ∧
      ∀ z : ℕ, Nat.Coprime 1155 z → Nat.Coprime y z := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 5
    · have aux (w : ℕ) (hd : w ∣ 1155^3) (z : ℕ) (hc : Nat.Coprime 1155 z) :
          Nat.Coprime w z := Nat.Coprime.of_dvd_left hd (hc.pow_left 3)
      interval_cases k
      · exact ⟨25,by decide,by decide,by decide,
          same_sum [5,5] [2,3,5] (by decide) (by decide) (by decide) (by decide) (by decide),aux _ (by decide)⟩
      · exact ⟨35,by decide,by decide,by decide,
          same_sum [5,7] [2,2,3,5] (by decide) (by decide) (by decide) (by decide) (by decide),aux _ (by decide)⟩
      · exact ⟨33,by decide,by decide,by decide,
          same_sum [3,11] [2,2,2,3,5] (by decide) (by decide) (by decide) (by decide) (by decide),aux _ (by decide)⟩
      · exact ⟨55,by decide,by decide,by decide,
          same_sum [5,11] [2,2,2,2,3,5] (by decide) (by decide) (by decide) (by decide) (by decide),aux _ (by decide)⟩
      · exact ⟨375,by decide,by decide,by decide,
          same_sum [3,5,5,5] [2,2,2,2,2,3,5] (by decide) (by decide) (by decide) (by decide) (by decide),aux _ (by decide)⟩
    obtain ⟨y,hp,hl,ho,he,hc⟩ := ih (k-5) (by omega)
    have eq : 30*2^k = 30*2^(k-5)*32 := by
      calc
        _ = 30*2^(k-5+5) := by rw [show k-5+5=k by omega]
        _ = _ := by rw [pow_add,← mul_assoc,show (2:ℕ)^5=32 by decide]
    rw [eq]
    refine ⟨y*25, by positivity, ?_, ho.mul (by decide), ?_, ?_⟩
    · omega
    · rw [add_sopfr hp (by decide),add_sopfr (by positivity) (by decide),he]
      rw [show sopfr 25 = sopfr 32 from same_sum [5,5] [2,2,2,2,2] (by decide) (by decide) (by decide) (by decide) (by decide)]
    · intro z hz
      exact (hc z hz).mul_left (Nat.Coprime.of_dvd_left (by decide : 25 ∣ 1155^2) (hz.pow_left 2))
/-- An odd, smaller alternative at the same sum of prime factors. It is
coprime to every predecessor to which the original number was coprime. -/
theorem odd_alternative {x : ℕ} (hx : 0 < x) (hd : 2310 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y < x ∧ Odd y ∧ sopfr y = sopfr x ∧
      ∀ z : ℕ, Nat.Coprime x z → Nat.Coprime y z := by
  obtain ⟨t,ht⟩ := hd
  have ht0 : t ≠ 0 := by omega
  obtain ⟨k,m,hm,htm⟩ := Nat.exists_eq_two_pow_mul_odd ht0
  have eq : x = 30*2^k*(77*m) := by rw [ht,htm]; ring
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  have hs : 0 < 77*m := by positivity
  obtain ⟨y,hp,hl,ho,he,hc⟩ := odd_block k
  refine ⟨y*(77*m), by positivity, ?_, ho.mul ((by decide : Odd (77:ℕ)).mul hm), ?_, ?_⟩
  · rw [eq]
    exact Nat.mul_lt_mul_of_pos_right hl hs
  · rw [eq, add_sopfr hp hs, add_sopfr (by positivity) hs, he]
  · intro z hz
    have h1 : 1155 ∣ x := dvd_trans (by decide : 1155 ∣ 2310) ⟨t,ht⟩
    have h2 : 77*m ∣ x := by rw [eq]; exact dvd_mul_left _ _
    exact (hc z (Nat.Coprime.of_dvd_left h1 hz)).mul_left (Nat.Coprime.of_dvd_left h2 hz)

end OMA.S_oeis_a370500

open OMA.S_oeis_a370500 Greedy370500

namespace Recurrence370500

private def Miss (m : ℕ) := 2 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → a j ≠ m

/-- After all small outputs are exhausted, an omitted candidate with a
compatible sum must fail the coprimality test. -/
private theorem forced {m : ℕ} (hm : Miss m) :
    ∃ B : ℕ, ∀ n : ℕ, B < a n → ¬ (sopfr m).Coprime (sopfr (a n)) →
      ¬ m.Coprime (a n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (terms_tend_to_infinity.eventually (Filter.eventually_gt_atTop m))
  refine ⟨∑ j ∈ Finset.range (N + 2), a j, ?_⟩
  intro n hn hs hc
  have hn' : N + 2 ≤ n := by
    by_contra! h
    exact hn.not_ge (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h))
  exact (hN (n + 1) (by omega)).not_ge
    (greedy_le (by omega) hm.1 (fun j hj _ => hm.2 j hj) hc hs)

/-- A sufficiently high even power of a prime avoiding a missed number
cannot occur, if the exponent is a multiple of that number's sum. -/
private theorem miss_power {m p : ℕ} (hm : Miss m) (hp : p.Prime) (hc : p.Coprime m) :
    ∃ k : ℕ, Miss (p ^ k) ∧ 2 ∣ sopfr (p ^ k) := by
  obtain ⟨B,hB⟩ := forced hm
  let k := 2 * (B + 1) * sopfr m
  have hs := two_le_sopfr _ hm.1
  have hk : B < k := by unfold k; nlinarith
  have hp2 := hp.two_le
  have hbig : B < p ^ k :=
    hk.trans (Nat.lt_pow_self hp2)
  have he : sopfr (p ^ k) = k * p := by simp [sopfr, hp.primeFactorsList_pow]
  refine ⟨k, ⟨hp2.trans (le_self_pow (by omega) (by omega)), ?_⟩, ?_⟩
  · intro j _ hj
    have h := hB j (by rw [hj]; exact hbig)
    rw [hj, he] at h
    apply h _ (hc.pow_left k).symm
    intro hcop
    have hd : sopfr m ∣ k * p := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have : sopfr m = 1 := by simpa using hcop.of_dvd_right hd
    omega
  · rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private theorem forced_prime {m : ℕ} (hm : Miss m) {p : ℕ} (hp : p.Prime) :
    ∃ B : ℕ, ∀ n : ℕ, B < a n → 2 ∣ sopfr (a n) → p ∣ a n := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (m+p+1)
  have hc : q.Coprime m := hprime.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd (by have := hm.1; omega : 0 < m) h).not_gt (by omega)
  obtain ⟨j,hj,_⟩ := miss_power hm hprime hc
  have hqp : q.Coprime p := hprime.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd hp.pos h).not_gt (by omega)
  obtain ⟨k,hk,h2⟩ := miss_power hj hp (hqp.symm.pow_right j)
  obtain ⟨B,hB⟩ := forced hk
  refine ⟨B, ?_⟩
  intro n hn he
  by_contra h
  exact hB n hn (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h2,he⟩)
    ((hp.coprime_iff_not_dvd.mpr h).pow_left k)

private theorem sum_bound (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) :
    l ≠ [] → 2 ≤ l.sum ∧ l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro _
    have hp := hl p (by simp)
    rw [List.sum_cons, List.prod_cons]
    by_cases h : l = []
    · simp [h, hp]
    obtain ⟨hlow, hle⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h
    exact ⟨by omega, calc
      p + l.sum ≤ p * l.sum := by nlinarith
      _ ≤ p * l.prod := Nat.mul_le_mul_left _ hle⟩

private theorem value_bound {x : ℕ} (hx : 0 < x) : x ≤ 2 ^ sopfr x := by
  have aux (l : List ℕ) : l.prod ≤ 2 ^ l.sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le ih
  simpa only [Nat.prod_primeFactorsList hx.ne', sopfr] using aux x.primeFactorsList

/-- A smaller admissible substitute for the current term must already
have appeared. -/
private theorem seen {n y : ℕ} (hn : 3 ≤ n) (hy : 2 ≤ y) (hlt : y < a n)
    (hs : sopfr y = sopfr (a n))
    (hc : ∀ z, (a n).Coprime z → y.Coprime z) : ∃ j, 1 ≤ j ∧ a j = y := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have hnext : a (k + 3) = next (terms k) := by rw [value_succ, indexed]
  have hhead : a (k + 2) = (terms k).headD 0 := (value_succ _).trans (head_indexed k).symm
  obtain ⟨_, _, hcop, hsum⟩ := next_spec _ (head_ge_two k)
  rw [← hnext, ← hhead] at hcop hsum
  by_contra! h
  exact hlt.not_ge (greedy_le (i := k + 2) (by omega) hy
    (fun j hj _ => h j hj) (hc _ hcop) (by rw [hs]; exact hsum))

private theorem large_hits {m : ℕ} (hm : Miss m) :
    ∃ B : ℕ, ∀ n : ℕ, B < a n → 2 ∣ sopfr (a n) → 2310 ∣ a n := by
  obtain ⟨b,hb⟩ := forced_prime hm Nat.prime_two
  obtain ⟨c,hc⟩ := forced_prime hm Nat.prime_three
  obtain ⟨d,hd⟩ := forced_prime hm (by decide : Nat.Prime 5)
  obtain ⟨e,he⟩ := forced_prime hm (by decide : Nat.Prime 7)
  obtain ⟨f,hf⟩ := forced_prime hm (by decide : Nat.Prime 11)
  refine ⟨b+c+d+e+f, ?_⟩
  intro n hn h
  have h2 := hb n (by omega) h
  have h3 := hc n (by omega) h
  have h5 := hd n (by omega) h
  have h7 := he n (by omega) h
  have h11 := hf n (by omega) h
  exact (show Nat.Coprime 210 11 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3) h5) h7) h11

end Recurrence370500

open Recurrence370500

theorem OMA.solution : OMA.R_oeis_a370500_R1_H1_R3.H2 := by
  intro hits m hm
  change 1 ≤ m at hm
  change ∃ j : ℕ, 1 ≤ j ∧ a j = m
  by_contra! miss
  have h1 := miss 1 le_rfl
  rw [a_one] at h1
  obtain ⟨B,hB⟩ := large_hits (m := m) ⟨by omega, miss⟩
  obtain ⟨n,hn,hnx,he⟩ := hits (B + 2 ^ (B + 2) + a 2)
  have hxB : B < a n := lt_of_le_of_lt
    ((Nat.le_add_right B _).trans (Nat.le_add_right _ _)) hnx
  have hx2 : a 2 < a n := lt_of_le_of_lt (Nat.le_add_left _ _) hnx
  have hn3 : 3 ≤ n := by
    by_contra! h
    have : n = 2 := by omega
    subst n
    omega
  have hd := hB n (by omega) he
  obtain ⟨y,hy,hlt,ho,hs,hc⟩ := odd_alternative (by omega) hd
  have hsB : B + 2 < sopfr y := by
    rw [hs]
    by_contra! h
    have hu := (value_bound (x := a n) (by omega)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  have hne : y.primeFactorsList ≠ [] := by
    intro hz
    simp [sopfr, hz] at hsB
  have hu := (sum_bound _ (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le) hne).2
  rw [Nat.prod_primeFactorsList hy.ne'] at hu
  change sopfr y ≤ y at hu
  obtain ⟨j,_,hj⟩ := seen hn3 (by omega) hlt hs hc
  have hd' := hB j (by rw [hj]; omega) (by rw [hj,hs]; exact he)
  rw [hj] at hd'
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
    (dvd_trans (by decide : 2 ∣ 2310) hd'))

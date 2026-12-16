import OMAReductions.R_oeis_a256224_R2

/-!
# A256224 on supports of three primes

Given a prime p and four other distinct primes, at least one pair among the
four forms a triple with p on which every positive exponent pattern occurs.
Two successive greedy choices after a late pure power of p prove this covering
result. Stabilizing the two greedy choices across thresholds and recursively
choosing primes produces an infinite set containing p whose entire multiplicative
monoid occurs in the sequence. Applying this above a specified target reduces
three-prime coverage to first and subsequent visits under an ordered exchange.

Credit: @TheBeems. The list invariants from the
upstream two-prime proof are credited at their point of reuse below.
-/

namespace OMA.R_oeis_a256224_R2_H1_R1

open OMA.S_oeis_a256224

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/oeis-a256224.R2.lean#L32-L181 (via LTS Wiki)
-- Credit: @jh005479-sudo, with the list invariants adapted from @perturbedmuffin's R1.
private theorem greedy_facts :
    (∀ k : ℕ, IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4)))) ∧
    (∀ k : ℕ, Nat.gcd (a (k + 2)) (a (k + 3)) = 1) ∧
    (∀ k m : ℕ, (∀ i < k + 3, a (i + 1) ≠ m) →
      IsPrimePow (Nat.gcd (a (k + 2)) m) →
      Nat.gcd (a (k + 3)) m = 1 → a (k + 4) ≤ m) ∧
    (∀ B : ℕ, ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1)) ∧
    (∀ n : ℕ, 0 < a (n + 1)) := by
  classical
  have adm_nonempty (L : List ℕ) (hy : 2 ≤ L.getD 1 0)
      (hxy : Nat.gcd (L.getD 0 0) (L.getD 1 0) = 1) :
      {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
        Nat.gcd (L.getD 0 0) m = 1}.Nonempty := by
    set x := L.getD 0 0
    set y := L.getD 1 0
    obtain ⟨q, hq, hqy⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
    have hqx : ¬ q ∣ x := by
      intro hqx
      have := Nat.dvd_gcd hqx hqy
      rw [hxy] at this
      exact hq.not_dvd_one this
    set E := L.sum + 1 with hE
    refine ⟨q ^ E, ?_, ?_, ?_⟩
    · intro hmem
      have h1 := List.le_sum_of_mem hmem
      have h2 : E < q ^ E := Nat.lt_pow_self hq.one_lt
      omega
    · obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right y (q ^ E))
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exfalso
          rw [h, pow_zero] at hjd
          have := Nat.dvd_gcd hqy (dvd_pow_self q (show E ≠ 0 by omega))
          rw [hjd] at this
          exact hq.not_dvd_one this
        · exact h
      rw [hjd]
      exact ⟨q, j, hq.prime, hj0, rfl⟩
    · exact Nat.Coprime.pow_right E ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqx).symm

  have f_succ (k : ℕ) : f (k + 1) =
      sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k := rfl

  have inv (k : ℕ) : (f k).Nodup ∧ (∀ z ∈ f k, 1 ≤ z) ∧ 1 ∈ f k ∧ (f k).length = k + 3 ∧
      2 ≤ (f k).getD 0 0 ∧ 2 ≤ (f k).getD 1 0 ∧ Nat.gcd ((f k).getD 0 0) ((f k).getD 1 0) = 1 := by
    induction k with
    | zero => refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨hnd, hpos, h1, hlen, hx, hy, hxy⟩ := ih
      have hs := Nat.sInf_mem (adm_nonempty (f k) hy hxy)
      rw [f_succ]
      set m := sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} with hm
      obtain ⟨hmL, _, hmx⟩ := hs
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with h | h
        · exfalso
          interval_cases m
          · rw [Nat.gcd_zero_right] at hmx
            omega
          · exact hmL h1
        · exact h
      refine ⟨List.nodup_cons.mpr ⟨hmL, hnd⟩, ?_, List.mem_cons_of_mem _ h1, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hpos z hz
      · rw [List.length_cons, hlen]
      · simpa using hm2
      · simpa using hx
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [Nat.gcd_comm]
        exact hmx

  let v (i : ℕ) : ℕ := match i with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | k+3 => (f (k+1)).headD 0

  let rule (x y m : ℕ) : Prop := IsPrimePow (Nat.gcd x m) ∧ y.Coprime m

  let unused (n m : ℕ) : Prop := ∀ i < n, v i ≠ m

  have history (k : ℕ) : (f k).reverse=(List.range (k+3)).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [f_succ,List.reverse_cons,ih,show k+1+3=(k+3)+1 by omega,(List.range_succ : List.range (k+3+1) = _),List.map_append]
      rfl

  have original (i : ℕ) : a (i+1)=v i := by
    unfold a
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have earlier (k m : ℕ) : m ∉ f k ↔ unused (k+3) m := by
    have eq : m ∈ f k ↔ ∃ i < k+3,v i=m := by
      rw [←List.mem_reverse,history,List.mem_map];simp only [List.mem_range]
    unfold unused
    rw [eq];push Not;rfl

  have shape (k : ℕ) : ∃ l,f k=v (k+2)::v (k+1)::l := by
    induction k with
    | zero => exact ⟨[1],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩:=ih
      exact ⟨v (k+1)::l,by change v (k+3)::f k = v (k+3)::v (k+2)::v (k+1)::l;rw [hl]⟩

  have greedy (k : ℕ) : (rule (v (k+1)) (v (k+2)) (v (k+3)) ∧ unused (k+3) (v (k+3))) ∧
      ∀ m,rule (v (k+1)) (v (k+2)) m → unused (k+3) m → v (k+3) ≤ m := by
    let S := {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧ Nat.gcd ((f k).getD 0 0) m=1}
    have h : S.Nonempty:=adm_nonempty _ (inv k).2.2.2.2.2.1 (inv k).2.2.2.2.2.2
    have eq : v (k+3)=sInf S := rfl
    have ef (m : ℕ) : m ∈ S ↔ unused (k+3) m ∧ rule (v (k+1)) (v (k+2)) m := by
      change (_ ∧ _ ∧ _) ↔ _
      rw [earlier]
      obtain ⟨l,hl⟩:=shape k
      rw [hl];rfl
    have hx := (ef _).mp (Nat.sInf_mem h)
    rw [eq]
    exact ⟨⟨hx.2,hx.1⟩,fun m r u => Nat.sInf_le ((ef _).mpr ⟨u,r⟩)⟩

  have positive (i : ℕ) : 0<v i := by
    have h : v i ∈ f i := by rw [←List.mem_reverse,history,List.mem_map];exact ⟨i,List.mem_range.mpr (by omega),rfl⟩
    exact (inv i).2.1 _ h

  have adjacent (i : ℕ) : (v i).Coprime (v (i+1)) := by
    rcases i with _|i
    · decide
    rcases i with _|i
    · decide
    exact (greedy i).1.1.2

  have v_inj : Function.Injective v := by
    intro i j h
    let k:=max i j
    have nd := List.nodup_reverse.mpr (inv k).1
    rw [history,List.nodup_map_iff_inj_on List.nodup_range] at nd
    exact nd i (List.mem_range.mpr (by dsimp [k];omega)) j (List.mem_range.mpr (by dsimp [k];omega)) h

  have large (B : ℕ) : ∃ K, ∀ n ≥ K, B < v n := by
    induction B with
    | zero => exact ⟨0,fun i _ => positive i⟩
    | succ B ih =>
      obtain ⟨K,hK⟩ := ih
      rcases Classical.em (∃ j ≥ K,v j=B+1) with h|h
      · obtain ⟨j,hj,eq⟩ := h
        refine ⟨j+1,?_⟩
        intro i hi
        have ne : v i ≠ v j := fun e => (by omega : i ≠ j) (v_inj e)
        have := hK i (by omega)
        omega
      · refine ⟨K,fun i hi => ?_⟩
        have ne : v i ≠ B+1 := fun e => h ⟨i,hi,e⟩
        have := hK i hi
        omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change IsPrimePow (Nat.gcd (a ((k + 1) + 1)) (a ((k + 3) + 1)))
    rw [original, original]
    exact (greedy k).1.1.1
  · intro k
    change Nat.gcd (a ((k + 1) + 1)) (a (((k + 1) + 1) + 1)) = 1
    rw [original, original]
    exact adjacent (k + 1)
  · intro k m missing hg hc
    change a ((k + 3) + 1) ≤ m
    rw [original]
    apply (greedy k).2 m
    · change IsPrimePow (Nat.gcd (v (k + 1)) m) ∧ Nat.gcd (v (k + 2)) m = 1
      refine ⟨?_, ?_⟩
      · rw [← original (k + 1)]
        exact hg
      · rw [← original (k + 2)]
        exact hc
    · intro i hi
      rw [← original i]
      exact missing i hi
  · intro B
    obtain ⟨K, hK⟩ := large B
    refine ⟨K, ?_⟩
    intro n hn
    rw [original]
    exact hK n hn
  · intro n
    rw [original]
    exact positive n

theorem gap_gcd (k : ℕ) : IsPrimePow (Nat.gcd (a (k + 2)) (a (k + 4))) :=
  greedy_facts.1 k

theorem step_coprime (k : ℕ) : Nat.gcd (a (k + 2)) (a (k + 3)) = 1 :=
  greedy_facts.2.1 k

theorem greedy_bound (k m : ℕ) (_hm : 0 < m) (miss : ∀ i ≥ 1, a i ≠ m)
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    a (k + 4) ≤ m :=
  greedy_facts.2.2.1 k m (fun i _ => miss (i + 1) (by omega)) hgap hcop

theorem smaller_seen (k m : ℕ) (hlt : m < a (k + 4))
    (hgap : IsPrimePow (Nat.gcd (a (k + 2)) m)) (hcop : Nat.gcd (a (k + 3)) m = 1) :
    ∃ i < k + 3, a (i + 1) = m := by
  by_contra absent
  have unused (i : ℕ) (hi : i < k + 3) : a (i + 1) ≠ m := fun e => absent ⟨i, hi, e⟩
  exact hlt.not_ge (greedy_facts.2.2.1 k m unused hgap hcop)

theorem sequence_large (B : ℕ) : ∃ K : ℕ, ∀ n ≥ K, B < a (n + 1) :=
  greedy_facts.2.2.2.1 B

theorem term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact greedy_facts.2.2.2.2 i

theorem eventually_large (B : ℕ) : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → B < a n := by
  obtain ⟨K, hK⟩ := sequence_large B
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 1 := ⟨n - 1, by omega⟩
  exact hK i (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/oeis-a256224.R2.lean#L264-L271 (via LTS Wiki)
theorem late_prime_power (p B : ℕ) (hp : p.Prime) :
    ∃ k e : ℕ, 0 < e ∧ a (k + 2) = p ^ e ∧ B < a (k + 4) ∧ B < a (k + 6) := by
  obtain ⟨K, hK⟩ := sequence_large B
  let M := (Finset.range (K + 1)).sup (fun n => a (n + 1))
  obtain ⟨j, hj, hpow⟩ := ParallelA256224.all_prime_powers p hp (M + 1)
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : K + 1 ≤ i := by
    by_contra! hbad
    have hsmall : a (i + 1) ≤ M :=
      Finset.le_sup (f := fun n => a (n + 1)) (Finset.mem_range.mpr hbad)
    have hlarge := Nat.lt_pow_self (n := M + 1) hp.one_lt
    omega
  refine ⟨i - 1, M + 1, by omega, ?_, ?_, ?_⟩
  · rwa [show i - 1 + 2 = i + 1 by omega]
  · exact hK (i - 1 + 3) (by omega)
  · exact hK (i - 1 + 5) (by omega)

/-- Two prime divisors common to the same pair coalesce when its gcd is a prime power. -/
theorem no_two_primes {u v p q : ℕ} (hg : IsPrimePow (Nat.gcd u v))
    (hp : p.Prime) (hq : q.Prime) (hpu : p ∣ u) (hpv : p ∣ v)
    (hqu : q ∣ u) (hqv : q ∣ v) : p = q := by
  obtain ⟨l, _, hl⟩ := isPrimePow_iff_unique_prime_dvd.mp hg
  exact (hl p ⟨hp, Nat.dvd_gcd hpu hpv⟩).trans
    (hl q ⟨hq, Nat.dvd_gcd hqu hqv⟩).symm

/-- Translate the two support conditions into the gcd tests of the greedy rule. -/
theorem factor_rule {x y m : ℕ} (_hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hpm : p ∣ m)
    (huniq : ∀ l : ℕ, l.Prime → l ∣ x → l ∣ m → l = p)
    (hdisj : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ∣ y) :
    IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l hl (hld.trans (Nat.gcd_dvd_left x m)) (hld.trans (Nat.gcd_dvd_right x m))
  · change y.Coprime m
    apply (Nat.disjoint_primeFactors hy.ne' hm.ne').mp
    apply Finset.disjoint_left.mpr
    intro l hly hlm
    exact hdisj l (Nat.prime_of_mem_primeFactors hlm)
      (Nat.dvd_of_mem_primeFactors hlm) (Nat.dvd_of_mem_primeFactors hly)

/-- Replacing a positive candidate by a number with the same prime support preserves both gcd tests. -/
theorem same_rule {x y m z : ℕ} (hm : 0 < m) (hz : 0 < z)
    (hs : m.primeFactors = z.primeFactors) (hg : IsPrimePow (Nat.gcd x z))
    (hc : Nat.gcd y z = 1) : IsPrimePow (Nat.gcd x m) ∧ Nat.gcd y m = 1 := by
  have sameDvd {l : ℕ} (hl : l.Prime) : l ∣ m ↔ l ∣ z := by
    constructor
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [← hs]
      exact hl.mem_primeFactors h hm.ne'
    · intro h
      apply Nat.dvd_of_mem_primeFactors
      rw [hs]
      exact hl.mem_primeFactors h hz.ne'
  obtain ⟨p, ⟨hp, hpd⟩, huniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hg
  have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left x z)
  have hpm : p ∣ m := (sameDvd hp).mpr (hpd.trans (Nat.gcd_dvd_right x z))
  constructor
  · refine isPrimePow_iff_unique_prime_dvd.mpr ⟨p, ⟨hp, Nat.dvd_gcd hpx hpm⟩, ?_⟩
    rintro l ⟨hl, hld⟩
    exact huniq l ⟨hl, Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left x m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right x m)))⟩
  · by_contra hn
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hn
    have h₁ : l ∣ Nat.gcd y z := Nat.dvd_gcd (hld.trans (Nat.gcd_dvd_left y m))
      ((sameDvd hl).mp (hld.trans (Nat.gcd_dvd_right y m)))
    rw [hc] at h₁
    exact hl.not_dvd_one h₁

private theorem prime_not_dvd_of_gcd_one {r x y : ℕ} (hr : r.Prime)
    (hxy : Nat.gcd x y = 1) (hx : r ∣ x) : ¬ r ∣ y := by
  intro hy
  exact hr.not_dvd_one (hxy ▸ Nat.dvd_gcd hx hy)

/-- Below any bound, both monochromatic classes give all their products with the anchor prime. -/
theorem anchor_window (B p : ℕ) (hp : p.Prime) :
    ∃ c : ℕ → Fin 3,
      (∀ q r : ℕ, q.Prime → r.Prime → c q = 2 → c r = 2 → q = r) ∧
      ∀ i : Fin 3, i ≠ 2 → ∀ m : ℕ, 0 < m → m ≤ B → p ∣ m →
        (∀ q : ℕ, q.Prime → q ∣ m → q ≠ p → c q = i) →
        ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨k, e, he, pivot, nextLarge, laterLarge⟩ := late_prime_power p B hp
  have pivotDvd : p ∣ a (k + 2) := pivot ▸ dvd_pow_self p he.ne'
  have pivotOnly {r : ℕ} (hr : r.Prime) (hd : r ∣ a (k + 2)) : r = p := by
    rw [pivot] at hd
    exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
  have nextDvd : p ∣ a (k + 4) := by
    obtain ⟨r, ⟨hr, hd⟩, _⟩ := isPrimePow_iff_unique_prime_dvd.mp (gap_gcd k)
    have same := pivotOnly hr (hd.trans (Nat.gcd_dvd_left _ _))
    exact same ▸ hd.trans (Nat.gcd_dvd_right _ _)
  have pivotDisjoint : ¬ p ∣ a (k + 3) :=
    prime_not_dvd_of_gcd_one hp (step_coprime k) pivotDvd
  have nextDisjoint : ¬ p ∣ a (k + 5) :=
    prime_not_dvd_of_gcd_one hp (step_coprime (k + 2)) nextDvd
  let c (q : ℕ) : Fin 3 :=
    if q ∣ a (k + 3) then (if q ∣ a (k + 5) then 2 else 1) else 0
  have zero_one : (0 : Fin 3) ≠ 1 := by decide
  have zero_two : (0 : Fin 3) ≠ 2 := by decide
  have one_two : (1 : Fin 3) ≠ 2 := by decide
  have color (q : ℕ) :
      (c q = 0 ↔ ¬ q ∣ a (k + 3)) ∧
      (c q = 1 ↔ q ∣ a (k + 3) ∧ ¬ q ∣ a (k + 5)) ∧
      (c q = 2 ↔ q ∣ a (k + 3) ∧ q ∣ a (k + 5)) := by
    by_cases h₁ : q ∣ a (k + 3) <;> by_cases h₂ : q ∣ a (k + 5) <;>
      simp [c, h₁, h₂, zero_one, zero_two, one_two, Ne.symm zero_one, Ne.symm zero_two,
        Ne.symm one_two]
  refine ⟨c, ?_, ?_⟩
  · intro q r hq hr hgrayq hgrayr
    obtain ⟨hq₁, hq₂⟩ := (color q).2.2.mp hgrayq
    obtain ⟨hr₁, hr₂⟩ := (color r).2.2.mp hgrayr
    exact no_two_primes (gap_gcd (k + 1)) hq hr hq₁ hq₂ hr₁ hr₂
  · intro i hi m hm hmb hpm hmono
    have palette : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := by decide
    rcases palette i hi with rfl | rfl
    · have hdisj : ∀ r : ℕ, r.Prime → r ∣ m → ¬ r ∣ a (k + 3) := by
        intro r hr hrm
        by_cases hrp : r = p
        · simpa only [hrp] using pivotDisjoint
        · exact (color r).1.mp (hmono r hr hrm hrp)
      have rules := factor_rule (term_pos (k + 2) (by omega)) (term_pos (k + 3) (by omega))
        hm p hp pivotDvd hpm (fun _ hr hd _ => pivotOnly hr hd) hdisj
      obtain ⟨j, _, eq⟩ := smaller_seen k m (lt_of_le_of_lt hmb nextLarge) rules.1 rules.2
      exact ⟨j + 1, by omega, eq⟩
    · have huniq : ∀ r : ℕ, r.Prime → r ∣ a (k + 4) → r ∣ m → r = p := by
        intro r hr hrx hrm
        by_contra hrp
        have hry := ((color r).2.1.mp (hmono r hr hrm hrp)).1
        exact prime_not_dvd_of_gcd_one hr (step_coprime (k + 1)) hry hrx
      have hdisj : ∀ r : ℕ, r.Prime → r ∣ m → ¬ r ∣ a (k + 5) := by
        intro r hr hrm
        by_cases hrp : r = p
        · simpa only [hrp] using nextDisjoint
        · exact ((color r).2.1.mp (hmono r hr hrm hrp)).2
      have rules := factor_rule (term_pos (k + 4) (by omega)) (term_pos (k + 5) (by omega))
        hm p hp nextDvd hpm huniq hdisj
      obtain ⟨j, _, eq⟩ := smaller_seen (k + 2) m (lt_of_le_of_lt hmb laterLarge)
        rules.1 rules.2
      exact ⟨j + 1, by omega, eq⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
private theorem four_ordinary_colors (c : Fin 4 → Fin 3)
    (hgray : ∀ i j : Fin 4, c i = 2 → c j = 2 → i = j) :
    ∃ i j : Fin 4, i < j ∧ c i = c j ∧ c i ≠ 2 := by
  have table : ∀ c : Fin 4 → Fin 3,
      (∀ i j : Fin 4, c i = 2 → c j = 2 → i = j) →
      ∃ i j : Fin 4, i < j ∧ c i = c j ∧ c i ≠ 2 := by
    decide +kernel
  exact table c hgray

private theorem triple_prime_divisor {r m p u v : ℕ} (hm : 0 < m)
    (hs : m.primeFactors = {p, u, v}) (hr : r.Prime) (hd : r ∣ m) :
    r = p ∨ r = u ∨ r = v := by
  have hi := hr.mem_primeFactors hd hm.ne'
  rw [hs] at hi
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

theorem four_block (p : ℕ) (hp : p.Prime) (q : Fin 4 → ℕ) (hq : ∀ i, (q i).Prime)
    (_hne : ∀ i, p ≠ q i) (hinj : Function.Injective q) :
    ∃ i j : Fin 4, i < j ∧ ∀ m : ℕ, 0 < m → m.primeFactors = {p, q i, q j} →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  by_contra fails
  have bad (i j : Fin 4) (hij : i < j) : ∃ m : ℕ,
      0 < m ∧ m.primeFactors = {p, q i, q j} ∧ ∀ n ≥ 1, a n ≠ m := by
    by_contra none
    apply fails
    refine ⟨i, j, hij, ?_⟩
    intro m hm hs
    by_contra missing
    exact none ⟨m, hm, hs, fun n hn h => missing ⟨n, hn, h⟩⟩
  let badValue (ij : Fin 4 × Fin 4) : ℕ :=
    if h : ij.1 < ij.2 then Classical.choose (bad ij.1 ij.2 h) else 0
  let B := (Finset.univ : Finset (Fin 4 × Fin 4)).sup badValue
  obtain ⟨c, hgray, hcover⟩ := anchor_window B p hp
  obtain ⟨i, j, hij, heq, hord⟩ := four_ordinary_colors (fun i => c (q i))
    (fun i j hi hj => hinj (hgray (q i) (q j) (hq i) (hq j) hi hj))
  have badSpec : 0 < badValue (i, j) ∧ (badValue (i, j)).primeFactors = {p, q i, q j} ∧
      ∀ n ≥ 1, a n ≠ badValue (i, j) := by
    simpa only [badValue, dif_pos hij] using Classical.choose_spec (bad i j hij)
  obtain ⟨hm, hs, absent⟩ := badSpec
  have hmb : badValue (i, j) ≤ B := Finset.le_sup (f := badValue) (Finset.mem_univ (i, j))
  have hpm : p ∣ badValue (i, j) := Nat.dvd_of_mem_primeFactors (by simp [hs])
  have hmono (r : ℕ) (hr : r.Prime) (hrm : r ∣ badValue (i, j)) (hrp : r ≠ p) :
      c r = c (q i) := by
    rcases triple_prime_divisor hm hs hr hrm with h | h | h
    · exact (hrp h).elim
    · exact congrArg c h
    · exact (congrArg c h).trans heq.symm
  obtain ⟨n, hn, h⟩ := hcover (c (q i)) hord (badValue (i, j)) hm hmb hpm hmono
  exact absent n hn h

open Filter OMA.S_oeis_a256224

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f38022c6c237c63e73c0904b82354516aa0bb48/reductions/Erdos70.erdos_70.R2.lean#L204-L206 (via LTS Wiki)
private theorem anchor_limit_color (U : Ultrafilter ℕ) (f : ℕ → Fin 3) :
    ∃ b, ∀ᶠ k in U, f k = b :=
  U.eventually_exists_iff.mp (Eventually.of_forall fun k => ⟨f k, rfl⟩)

/-- From an infinite set of other primes, retain infinitely many that give full coverage
when combined with the prescribed prime. -/
theorem anchor_infinite (p : ℕ) (hp : p.Prime) (X : Set ℕ) (hX : X.Infinite)
    (hprime : ∀ q ∈ X, q.Prime ∧ q ≠ p) :
    ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧ ∀ m : ℕ, 0 < m → p ∣ m →
      (∀ q : ℕ, q.Prime → q ∣ m → q ≠ p → q ∈ Y) →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  choose colors hcolors using fun B : ℕ => anchor_window B p hp
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have above : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have exists_limit (q : ℕ) : ∃ i : Fin 3, ∀ᶠ B in U, colors B q = i :=
    anchor_limit_color U (fun B => colors B q)
  choose limitColor hlimit using exists_limit

  let fiber (i : Fin 3) : Set ℕ := {q ∈ X | limitColor q = i}
  have gray_small : (fiber 2).Subsingleton := by
    intro q hq r hr
    change q ∈ X ∧ limitColor q = 2 at hq
    change r ∈ X ∧ limitColor r = 2 at hr
    obtain ⟨B, hqB, hrB⟩ := ((hlimit q).and (hlimit r)).exists
    exact (hcolors B).1 q r (hprime q hq.1).1 (hprime r hr.1).1
      (hqB.trans hq.2) (hrB.trans hr.2)
  have covers : X ⊆ fiber 0 ∪ fiber 1 ∪ fiber 2 := by
    intro q hq
    have cases_color : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases_color (limitColor q) with h | h | h
    · exact Or.inl (Or.inl ⟨hq, h⟩)
    · exact Or.inl (Or.inr ⟨hq, h⟩)
    · exact Or.inr ⟨hq, h⟩
  have some_fiber : ∃ i : Fin 3, i ≠ 2 ∧ (fiber i).Infinite := by
    rcases Set.infinite_union.mp (Set.Infinite.mono covers hX) with h01 | h2
    · rcases Set.infinite_union.mp h01 with h0 | h1
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
    · exact False.elim (h2 gray_small.finite)
  obtain ⟨i, hi, hInfinite⟩ := some_fiber
  refine ⟨fiber i, (fun _ hq => hq.1), hInfinite, ?_⟩
  intro m hm hpm support
  have simultaneous : ∀ᶠ B in U, ∀ q ∈ m.primeFactors, colors B q = limitColor q :=
    (Filter.eventually_all_finset m.primeFactors).2 (fun q _ => hlimit q)
  have late : ∀ᶠ B in U, m ≤ B := above (eventually_ge_atTop m)
  obtain ⟨B, hmB, hstable⟩ := (late.and simultaneous).exists
  apply (hcolors B).2 i hi m hm hmB hpm
  intro q hq hqd hneq
  have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hm.ne'⟩
  exact (hstable q hmem).trans (support q hq hqd hneq).2

/-- Every prescribed prime extends to an infinite prime set generating only terms of A256224. -/
theorem infinite_prime_monoid (p : ℕ) (hp : p.Prime) (X : Set ℕ) (hX : X.Infinite)
    (hprime : ∀ q ∈ X, q.Prime ∧ q ≠ p) :
    ∃ P : Set ℕ, P.Infinite ∧ p ∈ P ∧ P ⊆ insert p X ∧ (∀ q ∈ P, q.Prime) ∧
      ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q ∈ P) →
        ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  -- Each stage has its own anchor and an infinite set of eligible later anchors.
  let Covered (r : ℕ) (S : Set ℕ) : Prop :=
    ∀ m : ℕ, 0 < m → r ∣ m → (∀ q : ℕ, q.Prime → q ∣ m → q ≠ r → q ∈ S) →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m
  let Stage := {s : ℕ × Set ℕ //
    s.1.Prime ∧ s.2.Infinite ∧ (∀ q ∈ s.2, q.Prime ∧ q ≠ s.1) ∧ Covered s.1 s.2}
  obtain ⟨Y, hYX, hY, coveredY⟩ := anchor_infinite p hp X hX hprime
  let initial : Stage :=
    ⟨(p, Y), hp, hY, fun q hq => hprime q (hYX hq), coveredY⟩
  have next_stage (s : Stage) : ∃ t : Stage, t.val.1 ∈ s.val.2 ∧ t.val.2 ⊆ s.val.2 := by
    obtain ⟨r, hr⟩ := s.property.2.1.nonempty
    let remaining : Set ℕ := s.val.2 \ {r}
    have hremaining : remaining.Infinite := s.property.2.1.sdiff (Set.finite_singleton r)
    have hremainingPrime : ∀ q ∈ remaining, q.Prime ∧ q ≠ r := by
      intro q hq
      exact ⟨(s.property.2.2.1 q hq.1).1, fun h => hq.2 (by simpa only [Set.mem_singleton_iff] using h)⟩
    have hrPrime : r.Prime := (s.property.2.2.1 r hr).1
    obtain ⟨Z, hZsub, hZ, coveredZ⟩ := anchor_infinite r hrPrime remaining hremaining hremainingPrime
    let t : Stage :=
      ⟨(r, Z), hrPrime, hZ, fun q hq => hremainingPrime q (hZsub hq), coveredZ⟩
    exact ⟨t, hr, fun _ hq => (hZsub hq).1⟩
  let stages : ℕ → Stage := Nat.rec initial (fun _ s => Classical.choose (next_stage s))
  let generator (i : ℕ) : ℕ := (stages i).val.1
  let tail (i : ℕ) : Set ℕ := (stages i).val.2
  have successor (i : ℕ) : generator (i+1) ∈ tail i ∧ tail (i+1) ⊆ tail i :=
    Classical.choose_spec (next_stage (stages i))
  have shrinking : Antitone tail := antitone_nat_of_succ_le (fun i => (successor i).2)
  have later {i j : ℕ} (h : i < j) : generator j ∈ tail i := by
    cases j with
    | zero => omega
    | succ j => exact shrinking (Nat.lt_succ_iff.mp h) (successor j).1
  have different {i j : ℕ} (h : i < j) : generator i ≠ generator j := by
    intro eq
    exact ((stages i).property.2.2.1 _ (later h)).2 eq.symm
  have injective : Function.Injective generator := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => different h eq.symm)
      (le_of_not_gt fun h => different h eq)
  refine ⟨Set.range generator, Set.infinite_range_of_injective injective, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    cases i with
    | zero => exact Set.mem_insert p X
    | succ i =>
        exact Set.mem_insert_of_mem p (hYX (later (Nat.zero_lt_succ i)))
  · rintro _ ⟨i, rfl⟩
    exact (stages i).property.1
  · intro m hm support
    by_cases one : m = 1
    · subst m
      simpa only [pow_zero] using ParallelA256224.all_prime_powers p hp 0
    have has_factor : ∃ i : ℕ, generator i ∣ m := by
      obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd one
      obtain ⟨i, hi⟩ := support r hr hdiv
      exact ⟨i, hi.symm ▸ hdiv⟩
    let i := Nat.find has_factor
    have hi : generator i ∣ m := Nat.find_spec has_factor
    apply (stages i).property.2.2.2 m hm hi
    intro q hq hdiv hne
    obtain ⟨j, hj⟩ := support q hq hdiv
    have hdivj : generator j ∣ m := hj.symm ▸ hdiv
    have hle : i ≤ j := Nat.find_min' has_factor hdivj
    have hneq : i ≠ j := by
      intro eq
      exact hne (hj.symm.trans (congrArg generator eq.symm))
    exact hj ▸ later (lt_of_le_of_ne hle hneq)

private theorem covered_pair_above (p r : ℕ) (hp : p.Prime) (hpr : p < r) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ r < u ∧ u < v ∧
      ∀ m : ℕ, 0 < m → m.primeFactors = {p,u,v} → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  let X : Set ℕ := {q | q.Prime ∧ r < q}
  have hX : X.Infinite := by
    intro finite
    obtain ⟨b, hb⟩ := finite.bddAbove
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (max b r + 1)
    have hmem : q ∈ X := ⟨prime, by omega⟩
    have := hb hmem
    omega
  have hprime (q : ℕ) (hq : q ∈ X) : q.Prime ∧ q ≠ p :=
    ⟨hq.1, ne_of_gt (lt_trans hpr hq.2)⟩
  obtain ⟨P, hP, hpP, _, hPP, covered⟩ := infinite_prime_monoid p hp X hX hprime
  have large (b : ℕ) : ∃ q ∈ P, b < q := by
    obtain ⟨q, hq, hfar⟩ := hP.exists_notMem_finset (Finset.range (b+1))
    have := mt Finset.mem_range.mpr hfar
    exact ⟨q, hq, by omega⟩
  obtain ⟨u, hu, hru⟩ := large r
  obtain ⟨v, hv, huv⟩ := large u
  refine ⟨u, v, hPP u hu, hPP v hv, hru, huv, ?_⟩
  intro m hm hs
  apply covered m hm
  intro q hq hdiv
  have hmem := hq.mem_primeFactors hdiv hm.ne'
  rw [hs] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact hpP
  · exact hu
  · exact hv

private theorem cofinal_coverage (S : Finset ℕ)
    (first : ∃ n : ℕ, 1 ≤ n ∧ (a n).primeFactors = S)
    (again : ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = S →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = S) :
    ∀ m : ℕ, 0 < m → m.primeFactors = S → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm hs
  have recur (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ 1 ≤ n ∧ (a n).primeFactors = S := by
    induction k with
    | zero =>
      obtain ⟨n, hn, hsn⟩ := first
      exact ⟨n, Nat.zero_le _, hn, hsn⟩
    | succ k ih =>
      obtain ⟨n, hn, hn1, hsn⟩ := ih
      obtain ⟨j, hj, hjs⟩ := again n hn1 hsn
      exact ⟨j, by omega, by omega, hjs⟩
  obtain ⟨K, hK⟩ := eventually_large m
  obtain ⟨n, hn, _, hsn⟩ := recur (K + 4)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  have hz := term_pos (k + 4) (by omega)
  have hr := same_rule (x := a (k+2)) (y := a (k+3)) hm hz (hs.trans hsn.symm)
    (gap_gcd k) (step_coprime (k+1))
  obtain ⟨i, _, hi⟩ := smaller_seen k m (hK (k+4) (by omega)) hr.1 hr.2
  exact ⟨i+1, by omega, hi⟩

private theorem sort_three (m : ℕ) (hc : m.primeFactors.card = 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      m.primeFactors = {p,q,r} := by
  let E := m.primeFactors.orderIsoOfFin hc
  let P : Fin 3 → ℕ := fun i => (E i : ℕ)
  have mono : StrictMono P := fun _ _ h => E.strictMono h
  have pf (i : Fin 3) : (P i).Prime := Nat.prime_of_mem_primeFactors (E i).property
  refine ⟨P 0, P 1, P 2, pf 0, pf 1, pf 2, mono (by decide : (0 : Fin 3) < 1),
    mono (by decide : (1 : Fin 3) < 2), ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := E.surjective (⟨x, hx⟩ : ↥m.primeFactors)
    have hix : P i = x := congrArg Subtype.val hi
    fin_cases i <;> aesop
  · rintro (rfl | rfl | rfl) <;> exact (E _).property

/-- A fully covered support with larger primes forces a first visit after exchanging one prime. -/
def H1 : Prop :=
  ∀ p x y z : ℕ, p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∃ n : ℕ, 1 ≤ n ∧ (a n).primeFactors = {p,x,y}

/-- Under the same exchange, each visit to the new support has a strictly later successor. -/
def H2 : Prop :=
  ∀ p x y z : ℕ, p.Prime → x.Prime → y.Prime → z.Prime → p < x → x < y → y < z →
    (∀ m : ℕ, 0 < m → m.primeFactors = {p,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = m) →
    ∀ n : ℕ, 1 ≤ n → (a n).primeFactors = {p,x,y} →
      ∃ j : ℕ, n < j ∧ (a j).primeFactors = {p,x,y}

theorem main : H1 → H2 → OMA.R_oeis_a256224_R2.H1 := by
  intro hfirst hagain m hm hc
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hs⟩ := sort_three m hc
  obtain ⟨u, v, hu, hv, hru, huv, H⟩ := covered_pair_above p r hp (lt_trans hpq hqr)
  have exchange (t x y z : ℕ) (ht : t.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
      (htx : t < x) (hxy : x < y) (hyz : y < z)
      (full : ∀ u : ℕ, 0 < u → u.primeFactors = {t,y,z} → ∃ n : ℕ, 1 ≤ n ∧ a n = u) :
      ∀ u : ℕ, 0 < u → u.primeFactors = {t,x,y} → ∃ n : ℕ, 1 ≤ n ∧ a n = u :=
    cofinal_coverage _ (hfirst t x y z ht hx hy hz htx hxy hyz full)
      (hagain t x y z ht hx hy hz htx hxy hyz full)
  have H' := exchange p r u v hp hr hu hv (lt_trans hpq hqr) hru huv H
  exact exchange p q r u hp hq hr hu hpq hqr hru H' m hm hs

end OMA.R_oeis_a256224_R2_H1_R1

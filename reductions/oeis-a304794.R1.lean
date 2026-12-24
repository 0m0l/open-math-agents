import OMAStatements.S_oeis_a304794

/-!
# Multiplicity in the ternary Goldbach problem

Astra (OpenAI Codex), AI-generated work, 12 December 2026.

We prove the stronger conclusion for every odd N ≥ 11 from three
estimates in the literature. None of the analytic or computational inputs is
asserted here as a Lean theorem.

H1 is the finite verification by Oliveira e Silva, Herzog and Pardi,
Math. Comp. 83 (2014), 2033-2060, doi:10.1090/S0025-5718-2013-02787-1.

H2 follows from Ramare-Saouter (2003) with Δ = 28314000 for x below
10^25 and Kadiri-Lumley, arXiv:1407.7902, Theorem 1.1 and Table 2,
log x0 = 55, Δ = 1770251249 for x from 10^25 to 10^27.

H3 is the smoothed lower bound at the bottom of page 70 of Helfgott,
arXiv:1312.7748, after removal of the nonprime and even terms.
Take F to be the ordered odd prime triples summing to N and w their
weights in that display. The upper bound uses (7.3), (7.19) and
1.079955^2 * 1.414 < 2. We weaken the lower constant from .000422
to .0001 to allow slack also for the smaller major-minus-minor
margin (1.049 - 1.0072) * x²/49 in the later derivation. With x ≥
0.49*N this margin exceeds .0002*N². The discarded part is at most
7.3306*N^(3/2)*log N, less than .0001*N² since log N ≤ 4*N^(1/4).

Thanks to @perturbedmuffin for the suggestion of using trial primes.
Four choices avoid any issue with coinciding unordered partitions.
-/

namespace OMA.R_oeis_a304794_R1

open OMA.S_oeis_a304794 Finset

def H1 : Prop := ∀ m : ℕ, 4 ≤ m → m ≤ 4*10^18 → Even m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = m

def H2 : Prop := ∀ x : ℕ, 10^18 ≤ x → x ≤ 10^27 →
  ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < p + 8*10^17

def H3 : Prop := ∀ N : ℕ, 10^27 ≤ N → Odd N →
  ∃ (F : Finset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ → ℝ),
    (∀ t ∈ F, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 + t.2.1 + t.2.2 = N ∧ w t ≤ 2 * (Real.log N)^3) ∧
    (N:ℝ)^2 ≤ 10000 * ∑ t ∈ F, w t

lemma entry {N a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ab : a ≤ b) (bc : b ≤ c) (hs : a+b+c = N) :
    (a,b,c) ∈ threePrimePartitions N := by
  simp only [threePrimePartitions, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega, by omega⟩, ha, hb, hc, ab, bc, hs⟩

lemma order {N a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hs : a+b+c = N) :
    ∃ t ∈ threePrimePartitions N, (a,b,c) ∈
      ({(t.1,t.2.1,t.2.2), (t.1,t.2.2,t.2.1), (t.2.1,t.1,t.2.2),
        (t.2.1,t.2.2,t.1), (t.2.2,t.1,t.2.1), (t.2.2,t.2.1,t.1)} :
        Finset (ℕ × ℕ × ℕ)) := by
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact ⟨_, entry ha hb hc ab bc hs, by simp⟩
    rcases le_total a c with ac|ca
    · exact ⟨_, entry ha hc hb ac cb (N := N) (by omega), by simp⟩
    · exact ⟨_, entry hc ha hb ca ab (N := N) (by omega), by simp⟩
  · rcases le_total a c with ac|ca
    · exact ⟨_, entry hb ha hc ba ac (N := N) (by omega), by simp⟩
    rcases le_total b c with bc|cb
    · exact ⟨_, entry hb hc ha bc ca (N := N) (by omega), by simp⟩
    · exact ⟨_, entry hc hb ha cb ba (N := N) (by omega), by simp⟩

/-- Up to six ordered triples per partition, with repetitions allowed. -/
lemma orbit_bound {N : ℕ} {F : Finset (ℕ × ℕ × ℕ)}
    (ok : ∀ t ∈ F, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1+t.2.1+t.2.2=N) :
    F.card ≤ (threePrimePartitions N).card * 6 := by
  let orb := fun t : ℕ × ℕ × ℕ =>
    ({(t.1,t.2.1,t.2.2), (t.1,t.2.2,t.2.1), (t.2.1,t.1,t.2.2),
      (t.2.1,t.2.2,t.1), (t.2.2,t.1,t.2.1), (t.2.2,t.2.1,t.1)} : Finset (ℕ × ℕ × ℕ))
  have cap (t) : (orb t).card ≤ 6 := by
    unfold orb
    iterate 5 apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
    simp
  have sub : F ⊆ (threePrimePartitions N).biUnion orb := by
    intro t ht
    obtain ⟨a,b,c,e⟩ := ok t ht
    exact mem_biUnion.mpr (order a b c e)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _t ∈ threePrimePartitions N, 6 := sum_le_sum fun t _ => cap t
    _ = _ := by simp

lemma trial {N p : ℕ} (bg : H1) (odd : Odd N) (hp : p.Prime)
    (lo : 2 < p) (small : p + 4 ≤ N) (large : N ≤ p + 4*10^18) :
    ∃ t ∈ threePrimePartitions N, p ∈ ({t.1,t.2.1,t.2.2} : Finset ℕ) := by
  have op := hp.odd_of_ne_two (by omega)
  have even : Even (N-p) := by
    obtain ⟨u,hu⟩ := odd
    obtain ⟨v,hv⟩ := op
    exact ⟨u-v, by omega⟩
  obtain ⟨q,r,hq,hr,e⟩ := bg (N-p) (by omega) (by omega) even
  obtain ⟨t,ht,w⟩ := order hp hq hr (N := N) (by omega)
  refine ⟨t, ht, ?_⟩
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at w ⊢
  tauto

lemma four {N : ℕ} (bg : H1) (odd : Odd N) (p : Fin 4 → ℕ)
    (prime : ∀ i, (p i).Prime) (lo : ∀ i, 2 < p i)
    (small : ∀ i, p i + 4 ≤ N) (large : ∀ i, N ≤ p i + 4*10^18)
    (inj : Function.Injective p) : 2 ≤ (threePrimePartitions N).card := by
  by_contra! h
  have one := (card_le_one (s := threePrimePartitions N)).mp (by omega)
  obtain ⟨t,ht,_⟩ := trial bg odd (prime 0) (lo 0) (small 0) (large 0)
  have sub : univ.image p ⊆ ({t.1,t.2.1,t.2.2} : Finset ℕ) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,hp⟩ := trial bg odd (prime i) (lo i) (small i) (large i)
    rwa [one s hs t ht] at hp
  have k := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at k
  have f := card_insert_le t.1 ({t.2.1,t.2.2} : Finset ℕ)
  have g := card_insert_le t.2.1 ({t.2.2} : Finset ℕ)
  rw [card_singleton] at g
  omega

lemma initial {N : ℕ} (bg : H1) (odd : Odd N) (lo : 11 ≤ N) (hi : N ≤ 4*10^18) :
    2 ≤ (threePrimePartitions N).card := by
  by_cases h : 15 ≤ N
  · apply four bg odd ![3,5,7,11]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> norm_num <;> omega
    · intro i; omega
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  have e : N = 11 ∨ N = 13 := by obtain ⟨a,ha⟩ := odd; omega
  rcases e with e|e <;> subst N <;> apply one_lt_card.mpr
  · refine ⟨(2,2,7), ?_, (3,3,5), ?_, by decide⟩ <;> apply entry <;> decide
  · refine ⟨(3,3,7), ?_, (3,5,5), ?_, by decide⟩ <;> apply entry <;> decide

/-- Four disjoint intervals strictly below N. -/
lemma bridge {N : ℕ} (bg : H1) (gap : H2) (odd : Odd N)
    (lo : 4*10^18 ≤ N) (hi : N ≤ 10^27) :
    2 ≤ (threePrimePartitions N).card := by
  let x := fun i : Fin 4 => N - 4 - i.val * (8*10^17)
  have ex (i : Fin 4) := gap (x i) (by unfold x; omega) (by unfold x; omega)
  choose p h using ex
  have lef (i) := (h i).2.1
  have rig (i) := (h i).2.2
  apply four bg odd p (fun i => (h i).1)
  · intro i; have := rig i; unfold x at this; omega
  · intro i; have := lef i; unfold x at this; omega
  · intro i; have := rig i; unfold x at this; omega
  · intro i j e
    have a := lef i
    have b := rig i
    have c := lef j
    have d := rig j
    unfold x at a b c d
    apply Fin.ext
    omega

/-- Retain the quantitative consequence in the large range. -/
lemma multiplicity {N : ℕ} (weight : H3) (odd : Odd N) (lo : 10^27 ≤ N) :
    (N:ℝ)^2 ≤ 120000 * (threePrimePartitions N).card * (Real.log N)^3 := by
  obtain ⟨F,w,h,e⟩ := weight N lo odd
  have cap := orbit_bound (N := N) (F := F) (fun t ht => by
    obtain ⟨a,b,c,s,_⟩ := h t ht
    exact ⟨a,b,c,s⟩)
  have bound : (F.card:ℝ) ≤ (threePrimePartitions N).card * (6:ℝ) := by exact_mod_cast cap
  have pos : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have upper := sum_le_card_nsmul F w (2*(Real.log N)^3) (fun t ht => (h t ht).2.2.2.2)
  rw [nsmul_eq_mul] at upper
  calc
    _ ≤ _ := e
    _ ≤ 10000 * (F.card * (2 * (Real.log N)^3)) := by gcongr
    _ ≤ 10000 * (((threePrimePartitions N).card * (6:ℝ)) * (2 * (Real.log N)^3)) := by
      gcongr
    _ = _ := by ring

lemma high {N : ℕ} (weight : H3) (odd : Odd N) (lo : 10^27 ≤ N) :
    2 ≤ (threePrimePartitions N).card := by
  have big : (10:ℝ)^27 ≤ N := by exact_mod_cast lo
  have pos : 0 < (N:ℝ) := by positivity
  have non : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have cube : (Real.log N)^3 ≤ 27*(N:ℝ) := by
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/3) / (1/3))^3 := by
        gcongr
        exact Real.log_le_rpow_div pos.le (by norm_num)
      _ = _ := by
        rw [div_pow, ← Real.rpow_mul_natCast pos.le]
        norm_num
        ring
  by_contra! small
  have c : ((threePrimePartitions N).card : ℝ) ≤ 1 := by
    exact_mod_cast (show (threePrimePartitions N).card ≤ 1 by omega)
  have k : (N:ℝ)^2 ≤ 120000 * 1 * (27 * (N:ℝ)) := by
    apply (multiplicity weight odd lo).trans
    gcongr
  nlinarith [mul_le_mul_of_nonneg_right big pos.le]

theorem all_odd (bg : H1) (gap : H2) (weight : H3) (N : ℕ) (hn : 11 ≤ N) (ho : Odd N) :
    2 ≤ (threePrimePartitions N).card := by
  rcases le_total N (4*10^18) with h|h
  · exact initial bg ho hn h
  rcases le_total N (10^27) with g|g
  · exact bridge bg gap ho h g
  · exact high weight ho g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a304794.main := by
  intro bg gap weight n hn
  have h : 11 ≤ Nat.nth Nat.Prime (n-1) := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  exact all_odd bg gap weight _ h ((Nat.prime_nth_prime _).odd_of_ne_two (by omega))

end OMA.R_oeis_a304794_R1

import OMAStatements.S_oeis_a356567
import Mathlib

-- Credit: @Cameron-Lyons
-- A356567. Source: https://oeis.org/A356567
-- A run of exactly 19 begins at K = 17809568681435514629. The argument uses the
-- least K attaining 19 or more. No minimality claim about this witness
-- or assumption about the extent of any search is needed.

namespace PrimeRun

open OMA.S_oeis_a356567

/-- Binary modular exponentiation with an explicit depth bound. -/
def modExp (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f+1, e =>
    if e = 0 then 1 % p else
      let t := modExp p a f (e / 2)
      t * t * (if e % 2 = 0 then 1 else a) % p

theorem modExp_eq (p a f e : ℕ) (h : e < 2 ^ f) :
    modExp p a f e = a ^ e % p := by
  induction f generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [show e = 0 by omega, modExp, pow_zero]
  | succ f ih =>
    rw [pow_succ] at h
    rw [modExp]
    split
    · rename_i hz
      rw [hz, pow_zero]
    · dsimp only
      have ht := ih (e / 2) ((Nat.div_lt_iff_lt_mul (by decide)).2 h)
      have he : a ^ e = a ^ (e / 2) * a ^ (e / 2) *
          (if e % 2 = 0 then 1 else a) := by
        calc
          a ^ e = a ^ (e / 2 + e / 2 + e % 2) := by congr 1; omega
          _ = _ := by
            rw [pow_add, pow_add]
            split
            · rename_i h0
              rw [h0, pow_zero]
            · rw [show e % 2 = 1 by omega, pow_one]
      rw [he, ht, Nat.mul_mod, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2))]
      simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]

theorem castPow (p a e : ℕ) (hp : 1 < p) (he : e < 2 ^ 96) :
    (a : ZMod p) ^ e = 1 ↔ modExp p a 96 e = 1 := by
  rw [modExp_eq p a 96 e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff]
  change a ^ e % p = 1 % p ↔ _
  rw [Nat.mod_eq_of_lt hp]

theorem factorMem (l : List ℕ) (h : ∀ q ∈ l, Nat.Prime q) (r : ℕ)
    (hr : r.Prime) (hd : r ∣ l.prod) : r ∈ l := by
  induction l with
  | nil =>
    exact (hr.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.prod_cons, hr.dvd_mul] at hd
    rcases hd with h1 | h2
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hr (h _ (by simp))).mp h1))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => h _ (List.mem_cons_of_mem _ hq)) h2))

/-- A Lucas test with a supplied prime factorization. All modular arithmetic
is reduced by the kernel. -/
theorem lucas (p a : ℕ) (l : List ℕ) (hp : 1 < p) (hb : p < 2 ^ 96)
    (hprod : p - 1 = l.prod) (hfac : ∀ q ∈ l, q.Prime)
    (hmain : modExp p a 96 (p-1) = 1)
    (hsub : l.all (fun q => modExp p a 96 ((p-1)/q) != 1) = true) :
    p.Prime := by
  refine lucas_primality p a ((castPow p a _ hp (by omega)).2 hmain) ?_
  intro q hq hd
  rw [hprod] at hd
  have hm := (List.all_eq_true.mp hsub) q (factorMem l hfac q hq hd)
  have he := Nat.div_le_self (p - 1) q
  rw [ne_eq, castPow p a ((p-1)/q) hp (by omega)]
  simpa using hm

theorem endFactors : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

theorem addFactor {q : ℕ} {l : List ℕ} (h : q.Prime) (hl : ∀ r ∈ l, Nat.Prime r) :
    ∀ r ∈ q :: l, Nat.Prime r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hm
  · exact h
  · exact hl _ hm

/-- First odd square that gives a composite, counted from one. -/
def failures (k : ℕ) : Set ℕ := {x | 1 ≤ x ∧ ¬ ((2 * x - 1) ^ 2 + 2 * k).Prime}

theorem finiteRun {k : ℕ} (hk : 0 < k) : (failures k).Nonempty := by
  refine ⟨2 * k + 2, by omega, ?_⟩
  have h : (2 * (2 * k + 2) - 1) ^ 2 + 2 * k = (2 * k + 1) * (8 * k + 9) := by
    rw [show 2 * (2 * k + 2) - 1 = 4 * k + 3 by omega]
    ring
  rw [h]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem runBound {k x : ℕ} (h1 : 1 ≤ x) (hx : x ≤ 19)
    (hc : ¬ ((2 * x - 1) ^ 2 + 2 * k).Prime) : run k ≤ 18 := by
  have h : sInf (failures k) ≤ x := Nat.sInf_le (s := failures k) ⟨h1, hc⟩
  change sInf (failures k) - 1 ≤ 18
  omega

theorem oldBound {k : ℕ} (h : k ∈ ({1, 2, 11, 29, 326} : Set ℕ)) : run k ≤ 18 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact runBound (x := 3) (by decide) (by decide) (by decide)
  · exact runBound (x := 5) (by decide) (by decide) (by decide)
  · exact runBound (x := 6) (by decide) (by decide) (by decide)
  · exact runBound (x := 15) (by decide) (by decide)
      (Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide))
  · exact runBound (x := 19) (by decide) (by decide)
      (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide))

/-- A single such index suffices. It need not itself be a record. -/
theorem counterexample (k : ℕ) (hk : 0 < k)
    (h19 : ∀ i : ℕ, 1 ≤ i → i ≤ 19 → ((2 * i - 1) ^ 2 + 2 * k).Prime) :
    ¬ ({K : ℕ | 1 ≤ K ∧ ∀ K' : ℕ, 1 ≤ K' → K' < K → run K' < run K} =
      {1, 2, 11, 29, 326}) := by
  have h20 : 20 ≤ sInf (failures k) := by
    have hx := Nat.sInf_mem (finiteRun hk)
    by_contra! h
    exact hx.2 (h19 _ hx.1 (by omega))
  let S : Set ℕ := {j | 1 ≤ j ∧ 19 ≤ run j}
  have hn : S.Nonempty := by
    refine ⟨k, hk, ?_⟩
    change 19 ≤ sInf (failures k) - 1
    omega
  obtain ⟨hm, hr⟩ := Nat.sInf_mem hn
  intro heq
  have hmem : sInf S ∈ ({1, 2, 11, 29, 326} : Set ℕ) := by
    rw [← heq]
    refine ⟨hm, ?_⟩
    intro j hj hlt
    have hjr : run j < 19 := lt_of_not_ge fun h' =>
      (not_le_of_gt hlt) (Nat.sInf_le (s := S) (m := j) ⟨hj, h'⟩)
    exact lt_of_lt_of_le hjr hr
  exact (by decide : ¬ 19 ≤ 18) (le_trans hr (oldBound hmem))

/- Recursive Lucas certificates for the witness and the prime factors
   needed at each stage. The leaves are checked by norm_num. -/
theorem L2 : Nat.Prime 2 := by norm_num

theorem L3 : Nat.Prime 3 := by norm_num

theorem L13 : Nat.Prime 13 := by norm_num

theorem L47 : Nat.Prime 47 := by norm_num

theorem L613 : Nat.Prime 613 := by norm_num

theorem L4494517 : Nat.Prime 4494517 := by
  exact lucas 4494517 6 [2, 2, 3, 13, 47, 613]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L13 (addFactor L47 (addFactor L613 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L19 : Nat.Prime 19 := by norm_num

theorem L991 : Nat.Prime 991 := by norm_num

theorem L5 : Nat.Prime 5 := by norm_num

theorem L7 : Nat.Prime 7 := by norm_num

theorem L103 : Nat.Prime 103 := by norm_num

theorem L7211 : Nat.Prime 7211 := by
  exact lucas 7211 2 [2, 5, 7, 103]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L7 (addFactor L103 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L274019 : Nat.Prime 274019 := by
  exact lucas 274019 2 [2, 19, 7211]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L19 (addFactor L7211 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L548039 : Nat.Prime 548039 := by
  exact lucas 548039 7 [2, 274019]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L274019 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L1096079 : Nat.Prime 1096079 := by
  exact lucas 1096079 19 [2, 548039]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L548039 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L13152949 : Nat.Prime 13152949 := by
  exact lucas 13152949 31 [2, 2, 3, 1096079]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L1096079 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L3962510027537 : Nat.Prime 3962510027537 := by
  exact lucas 3962510027537 3 [2, 2, 2, 2, 19, 991, 13152949]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L19 (addFactor L991 (addFactor L13152949 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029259 : Nat.Prime 35619137362871029259 := by
  exact lucas 35619137362871029259 2 [2, 4494517, 3962510027537]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L4494517 (addFactor L3962510027537 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L29 : Nat.Prime 29 := by norm_num

theorem L2089 : Nat.Prime 2089 := by
  exact lucas 2089 7 [2, 2, 2, 3, 3, 29]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L29 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L97 : Nat.Prime 97 := by norm_num

theorem L109 : Nat.Prime 109 := by norm_num

theorem L317 : Nat.Prime 317 := by norm_num

theorem L137 : Nat.Prime 137 := by norm_num

theorem L62473 : Nat.Prime 62473 := by
  exact lucas 62473 5 [2, 2, 2, 3, 19, 137]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L19 (addFactor L137 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L418774136387 : Nat.Prime 418774136387 := by
  exact lucas 418774136387 2 [2, 97, 109, 317, 62473]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L97 (addFactor L109 (addFactor L317 (addFactor L62473 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L456655607216295247 : Nat.Prime 456655607216295247 := by
  exact lucas 456655607216295247 13 [2, 3, 3, 29, 2089, 418774136387]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L29 (addFactor L2089 (addFactor L418774136387 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029267 : Nat.Prime 35619137362871029267 := by
  exact lucas 35619137362871029267 3 [2, 3, 13, 456655607216295247]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L13 (addFactor L456655607216295247 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L107 : Nat.Prime 107 := by norm_num

theorem L619 : Nat.Prime 619 := by norm_num

theorem L8737 : Nat.Prime 8737 := by
  exact lucas 8737 5 [2, 2, 2, 2, 2, 3, 7, 13]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L7 (addFactor L13 endFactors)))))))) (by decide +kernel) (by decide +kernel)

theorem L11743 : Nat.Prime 11743 := by
  exact lucas 11743 3 [2, 3, 19, 103]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L19 (addFactor L103 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L117431 : Nat.Prime 117431 := by
  exact lucas 117431 13 [2, 5, 11743]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L11743 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L1280441319457 : Nat.Prime 1280441319457 := by
  exact lucas 1280441319457 5 [2, 2, 2, 2, 2, 3, 13, 8737, 117431]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L13 (addFactor L8737 (addFactor L117431 endFactors))))))))) (by decide +kernel) (by decide +kernel)

theorem L38413239583711 : Nat.Prime 38413239583711 := by
  exact lucas 38413239583711 6 [2, 3, 5, 1280441319457]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L1280441319457 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029283 : Nat.Prime 35619137362871029283 := by
  exact lucas 35619137362871029283 2 [2, 7, 107, 619, 38413239583711]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L7 (addFactor L107 (addFactor L619 (addFactor L38413239583711 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L31 : Nat.Prime 31 := by norm_num

theorem L89 : Nat.Prime 89 := by norm_num

theorem L557 : Nat.Prime 557 := by norm_num

theorem L715189 : Nat.Prime 715189 := by
  exact lucas 715189 7 [2, 2, 3, 107, 557]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L107 (addFactor L557 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L2860757 : Nat.Prime 2860757 := by
  exact lucas 2860757 2 [2, 2, 715189]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L715189 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L23 : Nat.Prime 23 := by norm_num

theorem L131 : Nat.Prime 131 := by norm_num

theorem L269 : Nat.Prime 269 := by norm_num

theorem L4862983 : Nat.Prime 4862983 := by
  exact lucas 4862983 3 [2, 3, 23, 131, 269]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L23 (addFactor L131 (addFactor L269 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L4952605306294637 : Nat.Prime 4952605306294637 := by
  exact lucas 4952605306294637 2 [2, 2, 89, 2860757, 4862983]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L89 (addFactor L2860757 (addFactor L4862983 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L17809568681435514653 : Nat.Prime 17809568681435514653 := by
  exact lucas 17809568681435514653 2 [2, 2, 29, 31, 4952605306294637]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L29 (addFactor L31 (addFactor L4952605306294637 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029307 : Nat.Prime 35619137362871029307 := by
  exact lucas 35619137362871029307 2 [2, 17809568681435514653]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L17809568681435514653 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L467 : Nat.Prime 467 := by norm_num

theorem L2803 : Nat.Prime 2803 := by
  exact lucas 2803 2 [2, 3, 467]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L467 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L104801 : Nat.Prime 104801 := by
  exact lucas 104801 13 [2, 2, 2, 2, 2, 5, 5, 131]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L5 (addFactor L5 (addFactor L131 endFactors)))))))) (by decide +kernel) (by decide +kernel)

theorem L43 : Nat.Prime 43 := by norm_num

theorem L85313 : Nat.Prime 85313 := by
  exact lucas 85313 3 [2, 2, 2, 2, 2, 2, 31, 43]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L31 (addFactor L43 endFactors)))))))) (by decide +kernel) (by decide +kernel)

theorem L30712681 : Nat.Prime 30712681 := by
  exact lucas 30712681 7 [2, 2, 2, 3, 3, 5, 85313]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L85313 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L18044142534382487 : Nat.Prime 18044142534382487 := by
  exact lucas 18044142534382487 5 [2, 2803, 104801, 30712681]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2803 (addFactor L104801 (addFactor L30712681 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029339 : Nat.Prime 35619137362871029339 := by
  exact lucas 35619137362871029339 2 [2, 3, 7, 47, 18044142534382487]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L7 (addFactor L47 (addFactor L18044142534382487 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L211 : Nat.Prime 211 := by norm_num

theorem L349 : Nat.Prime 349 := by norm_num

theorem L37693 : Nat.Prime 37693 := by
  exact lucas 37693 2 [2, 2, 3, 3, 3, 349]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L3 (addFactor L349 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L179 : Nat.Prime 179 := by norm_num

theorem L12889 : Nat.Prime 12889 := by
  exact lucas 12889 13 [2, 2, 2, 3, 3, 179]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L179 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L281 : Nat.Prime 281 := by norm_num

theorem L15737 : Nat.Prime 15737 := by
  exact lucas 15737 3 [2, 2, 2, 7, 281]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L7 (addFactor L281 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L97360412641 : Nat.Prime 97360412641 := by
  exact lucas 97360412641 11 [2, 2, 2, 2, 2, 3, 5, 12889, 15737]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L12889 (addFactor L15737 endFactors))))))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029379 : Nat.Prime 35619137362871029379 := by
  exact lucas 35619137362871029379 2 [2, 23, 211, 37693, 97360412641]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L23 (addFactor L211 (addFactor L37693 (addFactor L97360412641 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L37 : Nat.Prime 37 := by norm_num

theorem L11 : Nat.Prime 11 := by norm_num

theorem L307 : Nat.Prime 307 := by norm_num

theorem L73681 : Nat.Prime 73681 := by
  exact lucas 73681 14 [2, 2, 2, 2, 3, 5, 307]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L307 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L769 : Nat.Prime 769 := by norm_num

theorem L3329 : Nat.Prime 3329 := by
  exact lucas 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L13 endFactors))))))))) (by decide +kernel) (by decide +kernel)

theorem L6659 : Nat.Prime 6659 := by
  exact lucas 6659 2 [2, 3329]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3329 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L1116328079 : Nat.Prime 1116328079 := by
  exact lucas 1116328079 11 [2, 109, 769, 6659]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L109 (addFactor L769 (addFactor L6659 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L481339694092851749 : Nat.Prime 481339694092851749 := by
  exact lucas 481339694092851749 2 [2, 2, 7, 11, 19, 73681, 1116328079]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L7 (addFactor L11 (addFactor L19 (addFactor L73681 (addFactor L1116328079 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029427 : Nat.Prime 35619137362871029427 := by
  exact lucas 35619137362871029427 2 [2, 37, 481339694092851749]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L37 (addFactor L481339694092851749 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L17 : Nat.Prime 17 := by norm_num

theorem L59 : Nat.Prime 59 := by norm_num

theorem L239 : Nat.Prime 239 := by norm_num

theorem L1913 : Nat.Prime 1913 := by
  exact lucas 1913 3 [2, 2, 2, 239]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L239 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L4219 : Nat.Prime 4219 := by
  exact lucas 4219 2 [2, 3, 19, 37]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L19 (addFactor L37 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L3511 : Nat.Prime 3511 := by
  exact lucas 3511 7 [2, 3, 3, 3, 5, 13]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L13 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L21067 : Nat.Prime 21067 := by
  exact lucas 21067 2 [2, 3, 3511]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3511 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L100318077864911 : Nat.Prime 100318077864911 := by
  exact lucas 100318077864911 7 [2, 5, 59, 1913, 4219, 21067]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L59 (addFactor L1913 (addFactor L4219 (addFactor L21067 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029483 : Nat.Prime 35619137362871029483 := by
  exact lucas 35619137362871029483 2 [2, 3, 17, 59, 59, 100318077864911]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L17 (addFactor L59 (addFactor L59 (addFactor L100318077864911 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L53 : Nat.Prime 53 := by norm_num

theorem L193 : Nat.Prime 193 := by norm_num

theorem L61 : Nat.Prime 61 := by norm_num

theorem L173 : Nat.Prime 173 := by norm_num

theorem L21107 : Nat.Prime 21107 := by
  exact lucas 21107 2 [2, 61, 173]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L61 (addFactor L173 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L1021 : Nat.Prime 1021 := by
  exact lucas 1021 10 [2, 2, 3, 5, 17]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L17 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L10211 : Nat.Prime 10211 := by
  exact lucas 10211 6 [2, 5, 1021]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L1021 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L5207611 : Nat.Prime 5207611 := by
  exact lucas 5207611 3 [2, 3, 5, 17, 10211]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L17 (addFactor L10211 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L336029597762934241 : Nat.Prime 336029597762934241 := by
  exact lucas 336029597762934241 7 [2, 2, 2, 2, 2, 3, 3, 5, 11, 193, 21107, 5207611]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L11 (addFactor L193 (addFactor L21107 (addFactor L5207611 endFactors)))))))))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029547 : Nat.Prime 35619137362871029547 := by
  exact lucas 35619137362871029547 2 [2, 53, 336029597762934241]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L53 (addFactor L336029597762934241 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L463 : Nat.Prime 463 := by norm_num

theorem L941 : Nat.Prime 941 := by norm_num

theorem L659 : Nat.Prime 659 := by norm_num

theorem L21089 : Nat.Prime 21089 := by
  exact lucas 21089 3 [2, 2, 2, 2, 2, 659]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L659 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L491 : Nat.Prime 491 := by norm_num

theorem L857287 : Nat.Prime 857287 := by
  exact lucas 857287 5 [2, 3, 3, 97, 491]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L97 (addFactor L491 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029619 : Nat.Prime 35619137362871029619 := by
  exact lucas 35619137362871029619 2 [2, 7, 17, 19, 463, 941, 21089, 857287]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L7 (addFactor L17 (addFactor L19 (addFactor L463 (addFactor L941 (addFactor L21089 (addFactor L857287 endFactors)))))))) (by decide +kernel) (by decide +kernel)

theorem L223 : Nat.Prime 223 := by norm_num

theorem L503 : Nat.Prime 503 := by norm_num

theorem L139 : Nat.Prime 139 := by norm_num

theorem L99199297 : Nat.Prime 99199297 := by
  exact lucas 99199297 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 59, 139]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L3 (addFactor L7 (addFactor L59 (addFactor L139 endFactors)))))))))))) (by decide +kernel) (by decide +kernel)

theorem L17855873461 : Nat.Prime 17855873461 := by
  exact lucas 17855873461 7 [2, 2, 3, 3, 5, 99199297]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L99199297 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L989420482301973047 : Nat.Prime 989420482301973047 := by
  exact lucas 989420482301973047 5 [2, 13, 19, 223, 503, 17855873461]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L13 (addFactor L19 (addFactor L223 (addFactor L503 (addFactor L17855873461 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L5936522893811838283 : Nat.Prime 5936522893811838283 := by
  exact lucas 5936522893811838283 3 [2, 3, 989420482301973047]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L989420482301973047 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029699 : Nat.Prime 35619137362871029699 := by
  exact lucas 35619137362871029699 2 [2, 3, 5936522893811838283]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L5936522893811838283 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L2671 : Nat.Prime 2671 := by
  exact lucas 2671 7 [2, 3, 5, 89]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L89 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L26711 : Nat.Prime 26711 := by
  exact lucas 26711 11 [2, 5, 2671]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L2671 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L320533 : Nat.Prime 320533 := by
  exact lucas 320533 5 [2, 2, 3, 26711]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L26711 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L251 : Nat.Prime 251 := by norm_num

theorem L727 : Nat.Prime 727 := by norm_num

theorem L101 : Nat.Prime 101 := by norm_num

theorem L3637 : Nat.Prime 3637 := by
  exact lucas 3637 2 [2, 2, 3, 3, 101]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L101 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L1327337699 : Nat.Prime 1327337699 := by
  exact lucas 1327337699 2 [2, 251, 727, 3637]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L251 (addFactor L727 (addFactor L3637 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L97854772974920411 : Nat.Prime 97854772974920411 := by
  exact lucas 97854772974920411 2 [2, 5, 23, 320533, 1327337699]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L23 (addFactor L320533 (addFactor L1327337699 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L195709545949840823 : Nat.Prime 195709545949840823 := by
  exact lucas 195709545949840823 5 [2, 97854772974920411]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L97854772974920411 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029787 : Nat.Prime 35619137362871029787 := by
  exact lucas 35619137362871029787 2 [2, 7, 13, 195709545949840823]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L7 (addFactor L13 (addFactor L195709545949840823 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L277 : Nat.Prime 277 := by norm_num

theorem L929 : Nat.Prime 929 := by norm_num

theorem L369661 : Nat.Prime 369661 := by
  exact lucas 369661 7 [2, 2, 3, 5, 61, 101]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L61 (addFactor L101 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L8132543 : Nat.Prime 8132543 := by
  exact lucas 8132543 5 [2, 11, 369661]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L11 (addFactor L369661 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L79 : Nat.Prime 79 := by norm_num

theorem L673 : Nat.Prime 673 := by norm_num

theorem L2693 : Nat.Prime 2693 := by
  exact lucas 2693 2 [2, 2, 673]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L673 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L53861 : Nat.Prime 53861 := by
  exact lucas 53861 2 [2, 2, 5, 2693]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L5 (addFactor L2693 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L8510039 : Nat.Prime 8510039 := by
  exact lucas 8510039 13 [2, 79, 53861]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L79 (addFactor L53861 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029883 : Nat.Prime 35619137362871029883 := by
  exact lucas 35619137362871029883 2 [2, 277, 929, 8132543, 8510039]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L277 (addFactor L929 (addFactor L8132543 (addFactor L8510039 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L863 : Nat.Prime 863 := by norm_num

theorem L26597 : Nat.Prime 26597 := by
  exact lucas 26597 2 [2, 2, 61, 109]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L61 (addFactor L109 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L1010687 : Nat.Prime 1010687 := by
  exact lucas 1010687 5 [2, 19, 26597]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L19 (addFactor L26597 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L8821 : Nat.Prime 8821 := by
  exact lucas 8821 2 [2, 2, 3, 3, 5, 7, 7]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L7 (addFactor L7 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L1675991 : Nat.Prime 1675991 := by
  exact lucas 1675991 13 [2, 5, 19, 8821]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L19 (addFactor L8821 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871029987 : Nat.Prime 35619137362871029987 := by
  exact lucas 35619137362871029987 3 [2, 3, 31, 131, 863, 1010687, 1675991]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L31 (addFactor L131 (addFactor L863 (addFactor L1010687 (addFactor L1675991 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L409 : Nat.Prime 409 := by norm_num

theorem L77711 : Nat.Prime 77711 := by
  exact lucas 77711 14 [2, 5, 19, 409]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L19 (addFactor L409 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L155423 : Nat.Prime 155423 := by
  exact lucas 155423 5 [2, 77711]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L77711 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L3065999 : Nat.Prime 3065999 := by
  exact lucas 3065999 19 [2, 13, 13, 47, 193]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L13 (addFactor L13 (addFactor L47 (addFactor L193 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L42923987 : Nat.Prime 42923987 := by
  exact lucas 42923987 5 [2, 7, 3065999]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L7 (addFactor L3065999 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L8814440730451 : Nat.Prime 8814440730451 := by
  exact lucas 8814440730451 2 [2, 3, 5, 5, 37, 37, 42923987]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L5 (addFactor L5 (addFactor L37 (addFactor L37 (addFactor L42923987 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871030099 : Nat.Prime 35619137362871030099 := by
  exact lucas 35619137362871030099 2 [2, 13, 155423, 8814440730451]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L13 (addFactor L155423 (addFactor L8814440730451 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L73 : Nat.Prime 73 := by norm_num

theorem L440441 : Nat.Prime 440441 := by
  exact lucas 440441 3 [2, 2, 2, 5, 7, 11, 11, 13]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L5 (addFactor L7 (addFactor L11 (addFactor L11 (addFactor L13 endFactors)))))))) (by decide +kernel) (by decide +kernel)

theorem L227 : Nat.Prime 227 := by norm_num

theorem L107137 : Nat.Prime 107137 := by
  exact lucas 107137 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 31]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L3 (addFactor L31 endFactors))))))))))) (by decide +kernel) (by decide +kernel)

theorem L48640199 : Nat.Prime 48640199 := by
  exact lucas 48640199 11 [2, 227, 107137]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L227 (addFactor L107137 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L553914586213 : Nat.Prime 553914586213 := by
  exact lucas 553914586213 2 [2, 2, 3, 13, 73, 48640199]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L13 (addFactor L73 (addFactor L48640199 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871030219 : Nat.Prime 35619137362871030219 := by
  exact lucas 35619137362871030219 2 [2, 73, 440441, 553914586213]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L73 (addFactor L440441 (addFactor L553914586213 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L653 : Nat.Prime 653 := by norm_num

theorem L127 : Nat.Prime 127 := by norm_num

theorem L3557 : Nat.Prime 3557 := by
  exact lucas 3557 2 [2, 2, 7, 127]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L7 (addFactor L127 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L199 : Nat.Prime 199 := by norm_num

theorem L13931 : Nat.Prime 13931 := by
  exact lucas 13931 2 [2, 5, 7, 199]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L7 (addFactor L199 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L47504711 : Nat.Prime 47504711 := by
  exact lucas 47504711 7 [2, 5, 11, 31, 13931]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L5 (addFactor L11 (addFactor L31 (addFactor L13931 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L52160172679 : Nat.Prime 52160172679 := by
  exact lucas 52160172679 3 [2, 3, 3, 61, 47504711]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L61 (addFactor L47504711 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871030347 : Nat.Prime 35619137362871030347 := by
  exact lucas 35619137362871030347 3 [2, 3, 7, 7, 653, 3557, 52160172679]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L7 (addFactor L7 (addFactor L653 (addFactor L3557 (addFactor L52160172679 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L71 : Nat.Prime 71 := by norm_num

theorem L6101 : Nat.Prime 6101 := by
  exact lucas 6101 2 [2, 2, 5, 5, 61]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L5 (addFactor L5 (addFactor L61 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L12203 : Nat.Prime 12203 := by
  exact lucas 12203 2 [2, 6101]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L6101 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L907 : Nat.Prime 907 := by norm_num

theorem L362801 : Nat.Prime 362801 := by
  exact lucas 362801 6 [2, 2, 2, 2, 5, 5, 907]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L5 (addFactor L5 (addFactor L907 endFactors))))))) (by decide +kernel) (by decide +kernel)

theorem L31200887 : Nat.Prime 31200887 := by
  exact lucas 31200887 5 [2, 43, 362801]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L43 (addFactor L362801 endFactors))) (by decide +kernel) (by decide +kernel)

theorem L28829619589 : Nat.Prime 28829619589 := by
  exact lucas 28829619589 2 [2, 2, 3, 7, 11, 31200887]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L3 (addFactor L7 (addFactor L11 (addFactor L31200887 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871030483 : Nat.Prime 35619137362871030483 := by
  exact lucas 35619137362871030483 2 [2, 23, 31, 71, 12203, 28829619589]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L23 (addFactor L31 (addFactor L71 (addFactor L12203 (addFactor L28829619589 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L41 : Nat.Prime 41 := by norm_num

theorem L12511 : Nat.Prime 12511 := by
  exact lucas 12511 3 [2, 3, 3, 5, 139]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L3 (addFactor L3 (addFactor L5 (addFactor L139 endFactors))))) (by decide +kernel) (by decide +kernel)

theorem L236573 : Nat.Prime 236573 := by
  exact lucas 236573 2 [2, 2, 7, 7, 17, 71]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L7 (addFactor L7 (addFactor L17 (addFactor L71 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L473147 : Nat.Prime 473147 := by
  exact lucas 473147 2 [2, 236573]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L236573 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L1889 : Nat.Prime 1889 := by
  exact lucas 1889 3 [2, 2, 2, 2, 2, 59]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L2 (addFactor L59 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem L3779 : Nat.Prime 3779 := by
  exact lucas 3779 2 [2, 1889]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L1889 endFactors)) (by decide +kernel) (by decide +kernel)

theorem L10482947 : Nat.Prime 10482947 := by
  exact lucas 10482947 2 [2, 19, 73, 3779]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L19 (addFactor L73 (addFactor L3779 endFactors)))) (by decide +kernel) (by decide +kernel)

theorem L35619137362871030627 : Nat.Prime 35619137362871030627 := by
  exact lucas 35619137362871030627 2 [2, 7, 41, 12511, 473147, 10482947]
    (by decide) (by decide) (by decide +kernel)
    (addFactor L2 (addFactor L7 (addFactor L41 (addFactor L12511 (addFactor L473147 (addFactor L10482947 endFactors)))))) (by decide +kernel) (by decide +kernel)

theorem winner : ∀ i : ℕ, 1 ≤ i → i ≤ 19 → ((2 * i - 1) ^ 2 + 2 * 17809568681435514629).Prime := by
  intro i hi hi'
  interval_cases i
  · exact L35619137362871029259
  · exact L35619137362871029267
  · exact L35619137362871029283
  · exact L35619137362871029307
  · exact L35619137362871029339
  · exact L35619137362871029379
  · exact L35619137362871029427
  · exact L35619137362871029483
  · exact L35619137362871029547
  · exact L35619137362871029619
  · exact L35619137362871029699
  · exact L35619137362871029787
  · exact L35619137362871029883
  · exact L35619137362871029987
  · exact L35619137362871030099
  · exact L35619137362871030219
  · exact L35619137362871030347
  · exact L35619137362871030483
  · exact L35619137362871030627

theorem afterRun :
    ¬ ((2 * 20 - 1) ^ 2 + 2 * 17809568681435514629).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 11597) (by decide) (by decide) (by decide)

theorem exactRun : run 17809568681435514629 = 19 := by
  have h20 : 20 ≤ sInf (failures 17809568681435514629) := by
    have hx := Nat.sInf_mem (finiteRun (by decide : 0 < 17809568681435514629))
    by_contra! h
    exact hx.2 (winner _ hx.1 (by omega))
  have h : sInf (failures 17809568681435514629) ≤ 20 :=
    Nat.sInf_le (s := failures 17809568681435514629) ⟨by decide, afterRun⟩
  change sInf (failures 17809568681435514629) - 1 = 19
  omega

end PrimeRun

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356567.main) :=
  PrimeRun.counterexample 17809568681435514629 (by decide) PrimeRun.winner

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R3

/-!
Closure of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H2.R3.H2:
no odd primitive weird n = 3^9 * 5^a * p1^e1 * p2^e2 * p3^e3 * p4^e4 * p5^e5 < 10^21
with a >= 1, odd primes 25 <= p1 < p2 < p3 < p4 < p5, and e1..e5 >= 1.
Credit: @para1lel (reused sigmaPE and subsetSumIvs helper pattern from merged odd_weird_10_pow_21 proofs).
-/

namespace Erdos470Box3p9x5

open Finset ArithmeticFunction

/- ### Part 1: Prime-power divisor sums and basic bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mono (p : ℕ) {a b : ℕ} (h : a ≤ b) :
    sigmaPE p a ≤ sigmaPE p b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [sigmaPE]; exact le_trans ih (Nat.le_add_right _ _)

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) :
    p + 1 ≤ sigmaPE p e := by
  have h := sigmaPE_mono p he
  have h1 : sigmaPE p 1 = 1 + p := by simp [sigmaPE]
  omega

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private lemma sigmaPE_five_odd_dvd_three (k : ℕ) : 3 ∣ sigmaPE 5 (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : sigmaPE 5 (2 * (k + 1) + 1) = 1 + 5 * (1 + 5 * sigmaPE 5 (2 * k + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, sigmaPE_succ_eq,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, sigmaPE_succ_eq]
    rw [hstep]
    rcases ih with ⟨m, hm⟩
    exact ⟨2 + 25 * m, by omega⟩

private lemma bernoulli_nat {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, p ^ k ≤ (p - 1) ^ k + k * p ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_nat hp k
    have hp_eq : p = (p - 1) + 1 := by omega
    have hpow : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      calc p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
        _ = ((p - 1) + 1) * p ^ k := by rw [← hp_eq]
        _ = (p - 1) * p ^ k + p ^ k := by ring
    have h1 : (p - 1) * p ^ k ≤ (p - 1) * ((p - 1) ^ k + k * p ^ (k - 1)) :=
      Nat.mul_le_mul_left _ ih
    have h2 : (p - 1) * (k * p ^ (k - 1)) ≤ k * p ^ k := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have hle : (p - 1) * p ^ j ≤ p * p ^ j := Nat.mul_le_mul_right _ (by omega)
        calc (p - 1) * ((j + 1) * p ^ j) = (j + 1) * ((p - 1) * p ^ j) := by ring
          _ ≤ (j + 1) * (p * p ^ j) := Nat.mul_le_mul_left _ hle
          _ = (j + 1) * p ^ (j + 1) := by rw [pow_succ']
    have hpow2 : (p - 1) * (p - 1) ^ k = (p - 1) ^ (k + 1) := by rw [pow_succ']
    simp only [Nat.add_sub_cancel]
    calc p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := hpow
      _ ≤ (p - 1) * ((p - 1) ^ k + k * p ^ (k - 1)) + p ^ k := Nat.add_le_add_right h1 _
      _ = (p - 1) ^ (k + 1) + (p - 1) * (k * p ^ (k - 1)) + p ^ k := by rw [mul_add, hpow2]
      _ ≤ (p - 1) ^ (k + 1) + k * p ^ k + p ^ k := Nat.add_le_add_right (Nat.add_le_add_left h2 _) _
      _ = (p - 1) ^ (k + 1) + (k + 1) * p ^ k := by ring

/- ### Part 2: Computable interval subset-sum engine and 2-gap prime-power lifting -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2))

private lemma subset_sum_of_inIvs {S : Finset ℕ} {ivs : List (ℕ × ℕ)}
    (hval : ValidIvs S ivs) {t : ℕ} (ht : inIvs ivs t = true) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  simp only [inIvs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨iv, hiv, h1, h2⟩ := ht
  exact hval iv hiv t h1 h2

private lemma complement_sum {A T : Finset ℕ} (hT : T ⊆ A) :
    ∑ d ∈ A \ T, d = (∑ d ∈ A, d) - ∑ d ∈ T, d := by
  have hs := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/-- No two consecutive integers in `[0, S]` are missing from subset sums of `A`, with `0` and `S` reachable. -/
private def No2Gap (A : Finset ℕ) : Prop :=
  ∀ k, k + 1 ≤ ∑ d ∈ A, d →
    (∃ T ⊆ A, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ A, ∑ d ∈ T, d = k + 1)

private lemma no2Gap_of_prefix_and_interval {A : Finset ℕ} {L : ℕ}
    (h2L : 2 * L ≤ ∑ d ∈ A, d)
    (hpre : ∀ k ≤ L, (∃ T ⊆ A, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ A, ∑ d ∈ T, d = k + 1))
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    No2Gap A := by
  set S := ∑ d ∈ A, d
  intro k hk
  by_cases h1 : k ≤ L
  · exact hpre k h1
  · by_cases h2 : k ≤ S - L
    · exact Or.inl (hcov k (by omega) h2)
    · have hk' : S - (k + 1) ≤ L := by omega
      rcases hpre (S - (k + 1)) hk' with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
      · refine Or.inr ⟨A \ T, Finset.sdiff_subset, ?_⟩
        rw [complement_sum hT, hs]; omega
      · refine Or.inl ⟨A \ T, Finset.sdiff_subset, ?_⟩
        rw [complement_sum hT, hs]; omega

/-- 2-gap prime-power lifting: requires only `2 * L + 2 * p ≤ S + 1`. -/
private lemma cover_mul_prime_pow_no2 {A : Finset ℕ} {L p : ℕ}
    (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + 2 * p ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hpre : ∀ k ≤ L, (∃ T ⊆ A, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ A, ∑ d ∈ T, d = k + 1))
    (a : ℕ) :
    ∃ B : Finset ℕ,
      A ⊆ B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t) ∧
      No2Gap B := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by omega
  induction a with
  | zero =>
    refine ⟨A, Subset.rfl, ?_, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
    · exact no2Gap_of_prefix_and_interval h2L hpre hcov
  | succ k ih =>
    obtain ⟨Bk, hABk, hBk_el, hBk_sum, _, hBk_no2⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
      rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
    have hB_sum : ∑ d ∈ A ∪ img, d = S * sigmaPE p (k + 1) := by
      rw [Finset.sum_union hdisj, himg_sum, ← htot]
    have hB_cov : ∀ t, L ≤ t → t ≤ S * sigmaPE p (k + 1) - L →
        ∃ T ⊆ A ∪ img, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hhi : p * Sk + L ≤ t
        · obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) (by omega) (by omega)
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega
        · -- Middle range: S - L < t < p * Sk + L
          set q := (t - L) / p
          have htL_ge : 2 * p ≤ t - L + 1 := by omega
          have hq_ge1 : 1 ≤ q := by
            dsimp only [q]
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            omega
          have hq_le : q ≤ Sk := by
            dsimp only [q]
            rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p)]
            omega
          have hq_sub_lt : (q - 1) + 1 ≤ ∑ d ∈ Bk, d := by
            rw [hBk_sum]; omega
          have hchoose : ∃ q', (q' = q - 1 ∨ q' = q) ∧ ∃ T2 ⊆ Bk, ∑ d ∈ T2, d = q' := by
            rcases hBk_no2 (q - 1) hq_sub_lt with h1 | h2
            · exact ⟨q - 1, Or.inl rfl, h1⟩
            · refine ⟨q, Or.inr rfl, ?_⟩
              rwa [Nat.sub_add_cancel hq_ge1] at h2
          obtain ⟨q', hq'_eq, T2, hT2, hs2⟩ := hchoose
          have hmod : t - L = p * q + (t - L) % p := by
            dsimp only [q]; exact (Nat.div_add_mod (t - L) p).symm
          have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
          have hpq'_le : p * q' ≤ t - L := by
            rcases hq'_eq with rfl | rfl
            · have : p * (q - 1) ≤ p * q := Nat.mul_le_mul_left p (Nat.sub_le q 1)
              omega
            · omega
          have hpq'_ge : t - L ≤ p * q' + 2 * p - 1 := by
            rcases hq'_eq with rfl | rfl
            · have hmul : p * (q - 1) + p = p * q := by
                rw [← mul_add_one, Nat.sub_add_cancel hq_ge1]
              omega
            · omega
          set r := t - p * q'
          have hr_lo : L ≤ r := by dsimp only [r]; omega
          have hr_hi : r ≤ S - L := by dsimp only [r]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q' := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
    have hpre_B : ∀ m ≤ L, (∃ T ⊆ A ∪ img, ∑ d ∈ T, d = m) ∨ (∃ T ⊆ A ∪ img, ∑ d ∈ T, d = m + 1) := by
      intro m hm
      rcases hpre m hm with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
      · exact Or.inl ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · exact Or.inr ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    refine ⟨A ∪ img, Finset.subset_union_left, ?_, hB_sum, hB_cov, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · apply no2Gap_of_prefix_and_interval (L := L)
      · rw [hB_sum]; exact le_trans h2L (Nat.le_mul_of_pos_right S (sigmaPE_pos p (k + 1)))
      · exact hpre_B
      · rw [hB_sum]; exact hB_cov

/-- Exact proper-divisor decomposition `(M * p^(m+1)).properDivisors = M.divisors ⊔ p * (M * p^m).properDivisors`. -/
private lemma properDivisors_mul_prime_pow_succ {M p m : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hndvd : ¬ p ∣ M) :
    (M * p ^ (m + 1)).properDivisors =
      M.divisors ∪ (M * p ^ m).properDivisors.image (· * p) ∧
    Disjoint M.divisors ((M * p ^ m).properDivisors.image (· * p)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hdisj : Disjoint M.divisors ((M * p ^ m).properDivisors.image (· * p)) := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (dvd_trans (dvd_mul_left p y) (Nat.dvd_of_mem_divisors hd))
  refine ⟨?_, hdisj⟩
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hd_dvd, hd_lt⟩
    by_cases hpd : p ∣ d
    · right
      obtain ⟨y, rfl⟩ := hpd
      refine ⟨y, ⟨?_, ?_⟩, by ring⟩
      · have hmul : p * y ∣ p * (M * p ^ m) := by
          have : p * (M * p ^ m) = M * p ^ (m + 1) := by rw [pow_succ]; ring
          rwa [this]
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
      · have : M * p ^ (m + 1) = p * (M * p ^ m) := by rw [pow_succ]; ring
        rw [this] at hd_lt
        exact Nat.lt_of_mul_lt_mul_left hd_lt
    · left
      have hcop : Nat.Coprime d (p ^ (m + 1)) :=
        ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right (m + 1)
      exact ⟨hcop.dvd_of_dvd_mul_right hd_dvd, hM.ne'⟩
  · rintro (⟨hdM, _⟩ | ⟨y, ⟨hy_dvd, hy_lt⟩, rfl⟩)
    · refine ⟨dvd_trans hdM (dvd_mul_right M _), ?_⟩
      have hd_le : d ≤ M := Nat.le_of_dvd hM hdM
      have hpow_gt1 : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
      calc d ≤ M := hd_le
        _ = M * 1 := by ring
        _ < M * p ^ (m + 1) := Nat.mul_lt_mul_of_pos_left hpow_gt1 hM
    · refine ⟨?_, ?_⟩
      · have : M * p ^ (m + 1) = (M * p ^ m) * p := by rw [pow_succ]; ring
        rw [this]
        exact mul_dvd_mul_right hy_dvd p
      · have : M * p ^ (m + 1) = (M * p ^ m) * p := by rw [pow_succ]; ring
        rw [this]
        exact Nat.mul_lt_mul_of_pos_right hy_lt hp.pos

/-- Lift proper-divisor interval coverage from `M * p^b` to `M * p^(b + k)` for any `k : ℕ`. -/
private lemma properDivisors_prime_pow_lift {M p b L Rmax : ℕ}
    (hM : 0 < M) (hp : p.Prime) (hndvd : ¬ p ∣ M)
    (hres : ∀ r < p, ∃ x ≤ Rmax, x % p = r ∧ ∃ T ⊆ M.divisors, ∑ d ∈ T, d = x)
    (hcov_base : ∀ t, L ≤ t → t ≤ (∑ d ∈ (M * p ^ b).properDivisors, d) - L →
      ∃ T ⊆ (M * p ^ b).properDivisors, ∑ d ∈ T, d = t)
    (_hpre_base : ∀ k ≤ L,
      (∃ T ⊆ (M * p ^ b).properDivisors, ∑ d ∈ T, d = k) ∨
      (∃ T ⊆ (M * p ^ b).properDivisors, ∑ d ∈ T, d = k + 1))
    (hstep1 : p * L + L + Rmax ≤ ∑ d ∈ (M * p ^ b).properDivisors, d)
    (hstep2 : (∑ d ∈ M.divisors, d) + p * L + L ≤ ∑ d ∈ (M * p ^ b).properDivisors, d)
    (hratio_base : 4 * (M * p ^ b) ≤ 5 * ∑ d ∈ (M * p ^ b).properDivisors, d)
    (k : ℕ) :
    (M * p ^ b).properDivisors ⊆ (M * p ^ (b + k)).properDivisors ∧
    (∑ d ∈ (M * p ^ b).properDivisors, d) ≤ ∑ d ∈ (M * p ^ (b + k)).properDivisors, d ∧
    4 * (M * p ^ (b + k)) ≤ 5 * ∑ d ∈ (M * p ^ (b + k)).properDivisors, d ∧
    (∀ t, L ≤ t → t ≤ (∑ d ∈ (M * p ^ (b + k)).properDivisors, d) - L →
      ∃ T ⊆ (M * p ^ (b + k)).properDivisors, ∑ d ∈ T, d = t) := by
  set Sb := ∑ d ∈ (M * p ^ b).properDivisors, d
  set SM := ∑ d ∈ M.divisors, d
  have h2L_pL : 2 * L ≤ p * L := Nat.mul_le_mul_right L hp.two_le
  have h2L : 2 * L ≤ Sb := by omega
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨Subset.rfl, le_rfl, hratio_base, hcov_base⟩
  | succ k ih =>
    obtain ⟨hsub_k, hSb_le_k, hrat_k, hcov_k⟩ := ih
    rw [show b + (k + 1) = (b + k) + 1 by omega]
    obtain ⟨hdecomp, hdisj⟩ := properDivisors_mul_prime_pow_succ (m := b + k) hM hp hndvd
    set Ak := (M * p ^ (b + k)).properDivisors
    set Ak1 := (M * p ^ ((b + k) + 1)).properDivisors
    set Sk := ∑ d ∈ Ak, d
    let img := Ak.image (· * p)
    have hinj : ∀ x ∈ Ak, ∀ y ∈ Ak, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right hp.pos h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul]; ring
    have hSk1_eq : ∑ d ∈ Ak1, d = SM + p * Sk := by
      rw [hdecomp, Finset.sum_union hdisj, himg_sum]
    have hsub_k1 : (M * p ^ b).properDivisors ⊆ Ak1 := by
      intro d hd
      have hdk := hsub_k hd
      rw [Nat.mem_properDivisors] at hdk ⊢
      have hdvd : M * p ^ (b + k) ∣ M * p ^ ((b + k) + 1) := by
        rw [pow_succ]; exact ⟨p, by ring⟩
      have hlt : M * p ^ (b + k) < M * p ^ ((b + k) + 1) := by
        rw [pow_succ, ← mul_assoc]
        exact lt_mul_of_one_lt_right (Nat.mul_pos hM (pow_pos hp.pos _)) hp.one_lt
      exact ⟨dvd_trans hdk.1 hdvd, lt_trans hdk.2 hlt⟩
    have hSb_le_k1 : Sb ≤ ∑ d ∈ Ak1, d := by
      rw [hSk1_eq]
      have : Sk ≤ p * Sk := Nat.le_mul_of_pos_left Sk hp.pos
      omega
    have hrat_k1 : 4 * (M * p ^ ((b + k) + 1)) ≤ 5 * ∑ d ∈ Ak1, d := by
      rw [hSk1_eq, pow_succ]
      have h5p : p * (5 * Sk) = 5 * (p * Sk) := by ring
      calc 4 * (M * (p ^ (b + k) * p)) = p * (4 * (M * p ^ (b + k))) := by ring
        _ ≤ p * (5 * Sk) := Nat.mul_le_mul_left p hrat_k
        _ ≤ 5 * (SM + p * Sk) := by omega
    refine ⟨hsub_k1, hSb_le_k1, hrat_k1, ?_⟩
    intro t ht1 ht2
    rw [hSk1_eq] at ht2
    by_cases hlow : t ≤ Sb - L
    · obtain ⟨T, hT, hs⟩ := hcov_base t ht1 hlow
      exact ⟨T, Subset.trans hT hsub_k1, hs⟩
    · by_cases hmid : t ≤ p * (Sk - L)
      · have hr_lt : t % p < p := Nat.mod_lt t hp.pos
        obtain ⟨x, hx_le, hx_mod, T0, hT0, hs0⟩ := hres (t % p) hr_lt
        have hx_le_t : x ≤ t := by omega
        have hdiv_exact : p ∣ (t - x) := by
          have ht_eq := (Nat.div_add_mod t p).symm
          have hx_eq := (Nat.div_add_mod x p).symm
          have : t - x = p * (t / p - x / p) := by
            rw [Nat.mul_sub_left_distrib]; omega
          exact ⟨t / p - x / p, this⟩
        set q := (t - x) / p
        have hpq : p * q = t - x := Nat.mul_div_cancel' hdiv_exact
        have hq_lo : L ≤ q := by
          have : p * L ≤ p * q := by omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hq_hi : q ≤ Sk - L := by
          have : p * q ≤ p * (Sk - L) := by omega
          exact Nat.le_of_mul_le_mul_left this hp.pos
        obtain ⟨T1, hT1, hs1⟩ := hcov_k q hq_lo hq_hi
        let T1' := T1.image (· * p)
        have hT1'_sub : T1' ⊆ img := Finset.image_subset_image hT1
        have hdisjT : Disjoint T0 T1' := Disjoint.mono hT0 hT1'_sub hdisj
        have hT1'_sum : ∑ d ∈ T1', d = p * q := by
          rw [Finset.sum_image (fun a ha b hb h => hinj a (hT1 ha) b (hT1 hb) h),
            ← Finset.sum_mul, hs1]; ring
        refine ⟨T0 ∪ T1', ?_, ?_⟩
        · rw [hdecomp]
          exact Finset.union_subset_union hT0 hT1'_sub
        · rw [Finset.sum_union hdisjT, hs0, hT1'_sum]; omega
      · -- High range: p * (Sk - L) < t ≤ SM + p * Sk - L; complement falls in [L, Sb - L]!
        set t' := (SM + p * Sk) - t
        have hL_le_Sk : L ≤ Sk := by omega
        have hpSk : p * (Sk - L) + p * L = p * Sk := by
          rw [← mul_add, Nat.sub_add_cancel hL_le_Sk]
        have ht'_lo : L ≤ t' := by dsimp only [t']; omega
        have ht'_hi : t' ≤ Sb - L := by dsimp only [t']; omega
        obtain ⟨T, hT, hs⟩ := hcov_base t' ht'_lo ht'_hi
        have hT1 : T ⊆ Ak1 := Subset.trans hT hsub_k1
        refine ⟨Ak1 \ T, Finset.sdiff_subset, ?_⟩
        rw [complement_sum hT1, hSk1_eq, hs]; dsimp only [t']; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 3: Computable base divisor certificates (`decide +kernel`) -/

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => p ^ (e + 1) :: powList p e

private def mulLists (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map fun y => x * y

private def properDivs39_52 : List ℕ :=
  (mulLists (powList 3 9) (powList 5 2)).filter (fun d => d < 492075)

private def properDivs39_5_p (p : ℕ) : List ℕ :=
  (mulLists (mulLists (powList 3 9) (powList 5 1)) (powList p 1)).filter (fun d => d < 98415 * p)

private def checkBaseDivs (M sumExp L : ℕ) (targets : List ℕ) (ds : List ℕ) : Bool :=
  let ivs := subsetSumIvs ds
  nodupBool ds &&
  decide (ds.sum = sumExp) &&
  ds.all (fun d => decide (0 < d) && decide (M % d = 0) && decide (d < M)) &&
  ivs.any (fun iv => decide (iv.1 ≤ L) && decide (sumExp - L ≤ iv.2)) &&
  (List.range (L + 1)).all (fun k => inIvs ivs k || inIvs ivs (k + 1)) &&
  targets.all (fun t => inIvs ivs t)

private lemma eq_properDivisors_of_subset_sum {M : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ M.properDivisors)
    (hsum : ∑ d ∈ A, d = ∑ d ∈ M.properDivisors, d) :
    A = M.properDivisors := by
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hzero : ∑ d ∈ M.properDivisors \ A, d = 0 := by omega
  have hemp : M.properDivisors \ A = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hx_mem : x ∈ M.properDivisors := (Finset.mem_sdiff.mp hx).1
    have hx_pos : 0 < x := Nat.pos_of_mem_properDivisors hx_mem
    have hle : x ≤ ∑ d ∈ M.properDivisors \ A, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hx
    omega
  exact Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)

private lemma extract_base_cert {M sumExp L : ℕ} {targets ds : List ℕ}
    (hsumM : ∑ d ∈ M.properDivisors, d = sumExp)
    (hchk : checkBaseDivs M sumExp L targets ds = true) :
    (∀ t, L ≤ t → t ≤ (∑ d ∈ M.properDivisors, d) - L →
      ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t) ∧
    (∀ k ≤ L,
      (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = k) ∨
      (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = k + 1)) ∧
    (∀ t ∈ targets, ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t) := by
  simp only [checkBaseDivs, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hnd_b, hsum_b⟩, hall_b⟩, hmid_b⟩, hno2_b⟩, htarg_b⟩
  have hnd : ds.Nodup := nodup_of_nodupBool hnd_b
  have hsum_eq : ∑ d ∈ ds.toFinset, d = sumExp := by
    rw [List.sum_toFinset _ hnd]
    simpa using decide_eq_true_eq.mp hsum_b
  have hsub : ds.toFinset ⊆ M.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h1 := List.all_eq_true.mp hall_b d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1.2, h1.2⟩
  have heq : ds.toFinset = M.properDivisors :=
    eq_properDivisors_of_subset_sum hsub (by rw [hsum_eq, hsumM])
  have hval : ValidIvs M.properDivisors (subsetSumIvs ds) := by
    rw [← heq]; exact validIvs_subsetSumIvs ds hnd
  refine ⟨?_, ?_, ?_⟩
  · intro t ht1 ht2
    rw [hsumM] at ht2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmid_b
    obtain ⟨iv, hiv, h1, h2⟩ := hmid_b
    exact hval iv hiv t (le_trans h1 ht1) (le_trans ht2 h2)
  · intro k hk
    have h1 := List.all_eq_true.mp hno2_b k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h | h
    · exact Or.inl (subset_sum_of_inIvs hval h)
    · exact Or.inr (subset_sum_of_inIvs hval h)
  · intro t ht
    exact subset_sum_of_inIvs hval (List.all_eq_true.mp htarg_b t ht)

-- Residue-cover certificates for M = 3^9 (mod 5) and M = 3^9 * 5 (mod p1)
private def resList39 : List ℕ := [9, 3, 1]
private def resList39_5 : List ℕ := [81, 45, 27, 15, 9, 5, 3, 1]

private def checkResCover (M p Rmax : ℕ) (ds : List ℕ) : Bool :=
  let ivs := subsetSumIvs ds
  nodupBool ds &&
  ds.all (fun d => decide (0 < d) && decide (M % d = 0)) &&
  (List.range p).all (fun r =>
    (List.range (Rmax + 1)).any (fun x => decide (x % p = r) && inIvs ivs x))

private lemma extract_res_cover {M p Rmax : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hchk : checkResCover M p Rmax ds = true) :
    ∀ r < p, ∃ x ≤ Rmax, x % p = r ∧ ∃ T ⊆ M.divisors, ∑ d ∈ T, d = x := by
  simp only [checkResCover, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hnd_b, hall_b⟩, hres_b⟩
  have hnd : ds.Nodup := nodup_of_nodupBool hnd_b
  have hsub : ds.toFinset ⊆ M.divisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h1 := List.all_eq_true.mp hall_b d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, hM.ne'⟩
  have hval := validIvs_subsetSumIvs ds hnd
  intro r hr
  have h1 := List.all_eq_true.mp hres_b r (List.mem_range.mpr hr)
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨x, hx_lt, hx_mod, hx_in⟩ := h1
  obtain ⟨T, hT, hs⟩ := subset_sum_of_inIvs hval hx_in
  exact ⟨x, by omega, hx_mod, T, Subset.trans hT hsub, hs⟩

private lemma cert_res_5 : checkResCover (3 ^ 9) 5 12 resList39 = true := by decide +kernel
private lemma cert_res_29 : checkResCover (3 ^ 9 * 5) 29 120 resList39_5 = true := by decide +kernel
private lemma cert_res_31 : checkResCover (3 ^ 9 * 5) 31 120 resList39_5 = true := by decide +kernel
private lemma cert_res_37 : checkResCover (3 ^ 9 * 5) 37 120 resList39_5 = true := by decide +kernel
private lemma cert_res_41 : checkResCover (3 ^ 9 * 5) 41 120 resList39_5 = true := by decide +kernel
private lemma cert_res_43 : checkResCover (3 ^ 9 * 5) 43 120 resList39_5 = true := by decide +kernel

private lemma cert_base_39_52 :
    checkBaseDivs 492075 423169 23 [6, 10, 14, 18] properDivs39_52 = true := by decide +kernel
private lemma cert_base_29 :
    checkBaseDivs (98415 * 29) 2460285 80 [6, 18, 30, 42, 54, 66, 78] (properDivs39_5_p 29) = true := by decide +kernel
private lemma cert_base_31 :
    checkBaseDivs (98415 * 31) 2617743 80 [6, 18, 30, 42, 54, 66, 78] (properDivs39_5_p 31) = true := by decide +kernel
private lemma cert_base_37 :
    checkBaseDivs (98415 * 37) 3090117 80 [6, 18, 30, 42, 54, 66, 78] (properDivs39_5_p 37) = true := by decide +kernel
private lemma cert_base_41 :
    checkBaseDivs (98415 * 41) 3405033 80 [6, 18, 30, 42, 54, 66, 78] (properDivs39_5_p 41) = true := by decide +kernel
private lemma cert_base_43 :
    checkBaseDivs (98415 * 43) 3562491 80 [6, 18, 30, 42, 54, 66, 78] (properDivs39_5_p 43) = true := by decide +kernel

private lemma sum_properDivisors_eq {M : ℕ} (hM : 0 < M) :
    ∑ d ∈ M.properDivisors, d = (∑ d ∈ M.divisors, d) - M := by
  have h := Finset.sum_insert (f := fun d : ℕ => d) (s := M.properDivisors) (a := M) Nat.self_notMem_properDivisors
  rw [Nat.insert_self_properDivisors hM.ne'] at h
  omega

private lemma sum_divisors_39 : ∑ d ∈ (3 ^ 9).divisors, d = 29524 := by
  rw [sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 9]; decide

private lemma sum_divisors_39_5 : ∑ d ∈ (3 ^ 9 * 5).divisors, d = 177144 := by
  have hcop : Nat.Coprime (3 ^ 9) (5 ^ 1) := by decide
  simpa using (sum_divisors_mul_coprime hcop).trans (by
    rw [sum_divisors_39, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5) 1]; decide)

private lemma sum_properDivisors_39_52 : ∑ d ∈ (492075 : ℕ).properDivisors, d = 423169 := by
  rw [sum_properDivisors_eq (by decide)]
  have h492075 : (492075 : ℕ) = 3 ^ 9 * 5 ^ 2 := by norm_num
  rw [h492075, sum_divisors_mul_coprime (by decide : Nat.Coprime (3 ^ 9) (5 ^ 2)),
    sum_divisors_39, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 5) 2]
  decide

private lemma sum_properDivisors_39_5_p {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    ∑ d ∈ (98415 * p).properDivisors, d = 177144 * (p + 1) - 98415 * p := by
  have hpos : 0 < 98415 * p := Nat.mul_pos (by decide) hp.pos
  rw [sum_properDivisors_eq hpos]
  have h98415 : (98415 : ℕ) = 3 ^ 9 * 5 := by norm_num
  have hcop : Nat.Coprime (3 ^ 9 * 5) p := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact ((Nat.coprime_primes (by decide) hp).mpr (by omega)).pow_left 9
    · exact (Nat.coprime_primes (by decide) hp).mpr (by omega)
  rw [h98415, sum_divisors_mul_coprime hcop, sum_divisors_39_5]
  have hp1 : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [← pow_one p, sum_divisors_prime_pow_eq_sigmaPE hp 1]
    simp [sigmaPE]; omega
  rw [hp1]

/- ### Part 4: Sound `decide +kernel` bounded search for `Δ = 2` (`a ∈ {2, 4, 6, 8}`) -/

private def limitN : ℕ := 10 ^ 21

private def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def isCand (p : ℕ) : Bool :=
  decide (29 ≤ p) && decide (p % 2 = 1) &&
  smallPrimes.all (fun q => decide (p ≤ q) || decide (p % q ≠ 0))

private lemma prime_ge25_isCand {p : ℕ} (hp : p.Prime) (h25 : 25 ≤ p) (hodd : Odd p) :
    isCand p = true := by
  have h29 : 29 ≤ p := by
    by_contra hlt
    have hle : p ≤ 28 := by omega
    rcases hodd with ⟨k, hk⟩
    have hcases : p = 25 ∨ p = 27 := by omega
    rcases hcases with rfl | rfl <;> exact absurd hp (by decide)
  have hmod2 : p % 2 = 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have hall : smallPrimes.all (fun q => decide (p ≤ q) || decide (p % q ≠ 0)) = true := by
    rw [List.all_eq_true]
    intro q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hpq : p ≤ q
    · exact Or.inl hpq
    · right
      have hq_ge3 : 3 ≤ q := by
        have : ∀ x ∈ smallPrimes, 3 ≤ x := by decide
        exact this q hq
      intro h0
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
  simp only [isCand, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h29, hmod2⟩, hall⟩

private def checkP5 (prevP A B S0 p1 s1 p2 s2 p3 s3 p4 s4 : ℕ) : Bool :=
  let D := A - B
  let ok1 :=
    if (B - 1) % D = 0 then
      let p5 := (B - 1) / D
      if prevP < p5 && A * p5 < limitN && isCand p5 && S0 % p5 ≠ 0 &&
          (p5 + 1) % 3 ≠ 0 && (p5 + 1) % 5 ≠ 0 &&
          (p5 + 1) % p1 ≠ 0 && s1 % p5 ≠ 0 &&
          (p5 + 1) % p2 ≠ 0 && s2 % p5 ≠ 0 &&
          (p5 + 1) % p3 ≠ 0 && s3 % p5 ≠ 0 &&
          (p5 + 1) % p4 ≠ 0 && s4 % p5 ≠ 0 then false
      else true
    else true
  let ok2 :=
    let p5 := B / D + 1
    if prevP < p5 && A * p5 * p5 < limitN && (B - 1) % p5 = 0 &&
        isCand p5 && S0 % p5 ≠ 0 &&
        s1 % p5 ≠ 0 && s2 % p5 ≠ 0 && s3 % p5 ≠ 0 && s4 % p5 ≠ 0 then false
    else true
  ok1 && ok2

private def loopE4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, p4, pe, spe, A, B, S0, p1, s1, p2, s2, p3, s3 =>
    if A * pe * (p4 + 2) < limitN then
      let okCur :=
        if spe % 3 ≠ 0 && spe % 5 ≠ 0 &&
            spe % p1 ≠ 0 && spe % p2 ≠ 0 && spe % p3 ≠ 0 &&
            B * spe < A * pe then
          checkP5 p4 (A * pe) (B * spe) S0 p1 s1 p2 s2 p3 s3 p4 spe
        else true
      okCur && loopE4 fuel p4 (pe * p4) (spe * p4 + 1) A B S0 p1 s1 p2 s2 p3 s3
    else true

private def loopP4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => true
  | fuel + 1, p4, pUb, A, B, S0, p1, s1, p2, s2, p3, s3 =>
    if pUb < p4 then true
    else if p4 % 3 = 0 || p4 % 5 = 0 || p4 % 7 = 0 then
      loopP4 fuel (p4 + 2) pUb A B S0 p1 s1 p2 s2 p3 s3
    else
      let fastSkip :=
        (decide (p4 % 3 ≠ 1) || decide (p4 % 5 = 4)) &&
        decide (limitN ≤ A * p4 * p4 * (p4 + 2))
      if fastSkip then
        loopP4 fuel (p4 + 2) pUb A B S0 p1 s1 p2 s2 p3 s3
      else if isCand p4 && S0 % p4 ≠ 0 && s1 % p4 ≠ 0 && s2 % p4 ≠ 0 && s3 % p4 ≠ 0 then
        if B * p4 * (p4 + 2) ≤ A * (p4 - 1) * (p4 + 1) then true
        else
          loopE4 16 p4 p4 (p4 + 1) A B S0 p1 s1 p2 s2 p3 s3 &&
          loopP4 fuel (p4 + 2) pUb A B S0 p1 s1 p2 s2 p3 s3
      else
        loopP4 fuel (p4 + 2) pUb A B S0 p1 s1 p2 s2 p3 s3

private def checkD4 (p3 A B S0 p1 s1 p2 s2 s3 : ℕ) : Bool :=
  let D := A - B
  let pUb := min ((2 * A) / D) (Nat.sqrt (limitN / A))
  let pStart := p3 + 2
  if pUb < pStart then true
  else loopP4 ((pUb - pStart) / 2 + 1) pStart pUb A B S0 p1 s1 p2 s2 p3 s3

private def loopE3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, p3, pe, spe, A, B, S0, p1, s1, p2, s2 =>
    if A * pe * (p3 + 2) * (p3 + 4) < limitN then
      let okCur :=
        if spe % 3 ≠ 0 && spe % 5 ≠ 0 &&
            spe % p1 ≠ 0 && spe % p2 ≠ 0 &&
            B * spe < A * pe then
          checkD4 p3 (A * pe) (B * spe) S0 p1 s1 p2 s2 spe
        else true
      okCur && loopE3 fuel p3 (pe * p3) (spe * p3 + 1) A B S0 p1 s1 p2 s2
    else true

private def loopP3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | fuel + 1, p3, pUb, A, B, S0, p1, s1, p2, s2 =>
    if pUb < p3 then true
    else if limitN ≤ A * p3 * p3 * p3 then true
    else if isCand p3 && S0 % p3 ≠ 0 && s1 % p3 ≠ 0 && s2 % p3 ≠ 0 then
      if B * p3 * (p3 + 2) * (p3 + 4) ≤ A * (p3 - 1) * (p3 + 1) * (p3 + 3) then true
      else
        loopE3 16 p3 p3 (p3 + 1) A B S0 p1 s1 p2 s2 &&
        loopP3 fuel (p3 + 2) pUb A B S0 p1 s1 p2 s2
    else
      loopP3 fuel (p3 + 2) pUb A B S0 p1 s1 p2 s2

private def checkD3 (p2 A B S0 p1 s1 s2 : ℕ) : Bool :=
  let D := A - B
  let pUb := min ((3 * A) / D) 13200
  let pStart := p2 + 2
  if pUb < pStart then true
  else loopP3 ((pUb - pStart) / 2 + 1) pStart pUb A B S0 p1 s1 p2 s2

private def loopE2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, p2, pe, spe, A, B, S0, p1, s1 =>
    if A * pe * (p2 + 2) * (p2 + 4) * (p2 + 6) < limitN then
      let okCur :=
        if spe % 3 ≠ 0 && spe % 5 ≠ 0 &&
            spe % p1 ≠ 0 &&
            B * spe < A * pe then
          checkD3 p2 (A * pe) (B * spe) S0 p1 s1 spe
        else true
      okCur && loopE2 fuel p2 (pe * p2) (spe * p2 + 1) A B S0 p1 s1
    else true

private def loopP2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | fuel + 1, p2, pUb, A, B, S0, p1, s1 =>
    if pUb < p2 then true
    else if limitN ≤ A * p2 * p2 * p2 * p2 then true
    else if isCand p2 && S0 % p2 ≠ 0 && s1 % p2 ≠ 0 then
      if B * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤
          A * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) then true
      else
        loopE2 16 p2 p2 (p2 + 1) A B S0 p1 s1 &&
        loopP2 fuel (p2 + 2) pUb A B S0 p1 s1
    else
      loopP2 fuel (p2 + 2) pUb A B S0 p1 s1

private def checkD2 (p1 A B S0 s1 : ℕ) : Bool :=
  let D := A - B
  let pUb := min ((4 * A) / D) 2900
  let pStart := p1 + 2
  if pUb < pStart then true
  else loopP2 ((pUb - pStart) / 2 + 1) pStart pUb A B S0 p1 s1

private def loopE1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, p1, pe, spe, M0, S0, _ =>
    if M0 * pe * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) < limitN then
      let okCur :=
        if spe % 3 ≠ 0 && spe % 5 ≠ 0 && S0 * spe < M0 * pe then
          checkD2 p1 (M0 * pe) (S0 * spe) S0 spe
        else true
      okCur && loopE1 fuel p1 (pe * p1) (spe * p1 + 1) M0 S0 0
    else true

private def checkP1 (M0 S0 p1 : ℕ) : Bool :=
  if S0 % p1 = 0 then true
  else loopE1 16 p1 p1 (p1 + 1) M0 S0 0

private def p1List : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

-- Kernel certificates for a = 8, 6, 2, and a = 4 (split into small chunks for fast checking)
private lemma cert_a8 : p1List.all (checkP1 7688671875 7208004122) = true := by decide +kernel
private lemma cert_a6 : p1List.all (checkP1 307546875 288316622) = true := by decide +kernel
private lemma cert_a2 : p1List.all (checkP1 492075 457622) = true := by decide +kernel
private lemma cert_a4_lo : [29, 31, 37, 41].all (checkP1 12301875 11529122) = true := by decide +kernel
private lemma cert_a4_mid : [43, 47, 53, 59].all (checkP1 12301875 11529122) = true := by decide +kernel
private lemma cert_a4_hi : [61, 67, 71, 73].all (checkP1 12301875 11529122) = true := by decide +kernel

private lemma cert_a4 : p1List.all (checkP1 12301875 11529122) = true := by
  have h1 := List.all_eq_true.mp cert_a4_lo
  have h2 := List.all_eq_true.mp cert_a4_mid
  have h3 := List.all_eq_true.mp cert_a4_hi
  rw [List.all_eq_true]
  intro p hp
  simp only [p1List, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 29 (by decide)
  · exact h1 31 (by decide)
  · exact h1 37 (by decide)
  · exact h1 41 (by decide)
  · exact h2 43 (by decide)
  · exact h2 47 (by decide)
  · exact h2 53 (by decide)
  · exact h2 59 (by decide)
  · exact h3 61 (by decide)
  · exact h3 67 (by decide)
  · exact h3 71 (by decide)
  · exact h3 73 (by decide)

/- ### Soundness of the `Δ = 2` bounded search -/

private lemma not_dvd_of_coprime_eq {a b d : ℕ} (hcop : d ∣ a) (heq : b = a + 1) (hd : 1 < d) :
    b % d ≠ 0 := by
  intro h0
  have hd_b : d ∣ b := Nat.dvd_of_mod_eq_zero h0
  rw [heq] at hd_b
  have h1 : d ∣ 1 := (Nat.dvd_add_right hcop).mp hd_b
  have := Nat.le_of_dvd (by decide) h1
  omega

private lemma checkP5_sound {prevP A B S0 p1 s1 p2 s2 p3 s3 p4 s4 p5 e5 : ℕ}
    (hchk : checkP5 prevP A B S0 p1 s1 p2 s2 p3 s3 p4 s4 = true)
    (hBA : B < A) (hB1 : 1 < B)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_25 : 25 ≤ p5) (hprev : prevP < p5) (he5 : 1 ≤ e5)
    (hlim : A * p5 ^ e5 < limitN)
    (heq : B * sigmaPE p5 e5 = A * p5 ^ e5 + 1)
    (hS0_nd : S0 % p5 ≠ 0)
    (hs1_nd : s1 % p5 ≠ 0) (hs2_nd : s2 % p5 ≠ 0) (hs3_nd : s3 % p5 ≠ 0) (hs4_nd : s4 % p5 ≠ 0)
    (hsp5_3 : sigmaPE p5 e5 % 3 ≠ 0) (hsp5_5 : sigmaPE p5 e5 % 5 ≠ 0)
    (hsp5_1 : sigmaPE p5 e5 % p1 ≠ 0) (hsp5_2 : sigmaPE p5 e5 % p2 ≠ 0)
    (hsp5_3' : sigmaPE p5 e5 % p3 ≠ 0) (hsp5_4 : sigmaPE p5 e5 % p4 ≠ 0) :
    False := by
  dsimp only [checkP5] at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hok1, hok2⟩
  have hcand : isCand p5 = true := prime_ge25_isCand hp5 hp5_25 hp5_odd
  set D := A - B
  have hD_pos : 0 < D := by omega
  by_cases he1 : e5 = 1
  · subst he1
    have hsig1 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; omega
    rw [hsig1, pow_one] at heq
    rw [pow_one] at hlim
    rw [hsig1] at hsp5_3 hsp5_5 hsp5_1 hsp5_2 hsp5_3' hsp5_4
    have hDp5 : D * p5 = B - 1 := by
      have hAD : A = B + D := by omega
      rw [hAD] at heq
      have h1 : B * p5 + B = B * p5 + D * p5 + 1 := by linarith
      omega
    have hmod : (B - 1) % D = 0 := by
      rw [← hDp5, Nat.mul_mod_right]
    have hp5_eq : (B - 1) / D = p5 := by
      rw [← hDp5, Nat.mul_div_cancel_left p5 hD_pos]
    rw [if_pos hmod, hp5_eq] at hok1
    have hcond : (decide (prevP < p5) && decide (A * p5 < limitN) && isCand p5 &&
        decide (S0 % p5 ≠ 0) && decide ((p5 + 1) % 3 ≠ 0) && decide ((p5 + 1) % 5 ≠ 0) &&
        decide ((p5 + 1) % p1 ≠ 0) && decide (s1 % p5 ≠ 0) &&
        decide ((p5 + 1) % p2 ≠ 0) && decide (s2 % p5 ≠ 0) &&
        decide ((p5 + 1) % p3 ≠ 0) && decide (s3 % p5 ≠ 0) &&
        decide ((p5 + 1) % p4 ≠ 0) && decide (s4 % p5 ≠ 0)) = true := by
      simp [hprev, hlim, hcand, hS0_nd, hsp5_3, hsp5_5, hsp5_1, hs1_nd,
        hsp5_2, hs2_nd, hsp5_3', hs3_nd, hsp5_4, hs4_nd]
    rw [if_pos hcond] at hok1
    cases hok1
  · have he2 : 2 ≤ e5 := by omega
    -- Upper bound: D * p5 < A
    have hlt_sig : sigmaPE p5 e5 * (p5 - 1) < p5 * p5 ^ e5 := sigmaPE_mul_sub_lt (by omega) e5
    have hup : D * p5 < A := by
      have h1 : (A * p5 ^ e5 + 1) * (p5 - 1) < B * (p5 * p5 ^ e5) := by
        calc (A * p5 ^ e5 + 1) * (p5 - 1) = (B * sigmaPE p5 e5) * (p5 - 1) := by rw [heq]
          _ = B * (sigmaPE p5 e5 * (p5 - 1)) := by ring
          _ < B * (p5 * p5 ^ e5) := Nat.mul_lt_mul_of_pos_left hlt_sig (by omega)
      have h2 : A * p5 ^ e5 * (p5 - 1) < B * p5 ^ e5 * p5 := by
        have : (A * p5 ^ e5 + 1) * (p5 - 1) = A * p5 ^ e5 * (p5 - 1) + (p5 - 1) := by ring
        have : B * (p5 * p5 ^ e5) = B * p5 ^ e5 * p5 := by ring
        omega
      have h3 : A * (p5 - 1) < B * p5 := by
        have hpos : 0 < p5 ^ e5 := pow_pos hp5.pos e5
        have : A * p5 ^ e5 * (p5 - 1) = (A * (p5 - 1)) * p5 ^ e5 := by ring
        have : B * p5 ^ e5 * p5 = (B * p5) * p5 ^ e5 := by ring
        exact Nat.lt_of_mul_lt_mul_right (by omega : (A * (p5 - 1)) * p5 ^ e5 < (B * p5) * p5 ^ e5)
      have : A * (p5 - 1) + A = A * p5 := by
        have : p5 - 1 + 1 = p5 := by omega
        calc A * (p5 - 1) + A = A * (p5 - 1 + 1) := by ring
          _ = A * p5 := by rw [this]
      have hAD : A = B + D := by omega
      nlinarith
    -- Lower bound: B < D * p5
    have hlo : B < D * p5 := by
      have hge_sig : p5 ^ e5 + p5 ^ (e5 - 1) + 1 ≤ sigmaPE p5 e5 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he2
        have h1 : sigmaPE p5 (k + 2) = sigmaPE p5 k + p5 ^ (k + 1) + p5 ^ (k + 2) := by
          simp [sigmaPE]
        have hpos : 1 ≤ sigmaPE p5 k := sigmaPE_pos p5 k
        show p5 ^ (k + 2) + p5 ^ (k + 2 - 1) + 1 ≤ sigmaPE p5 (k + 2)
        rw [show k + 2 - 1 = k + 1 by omega, h1]
        omega
      have h1 : B * (p5 ^ e5 + p5 ^ (e5 - 1) + 1) ≤ A * p5 ^ e5 + 1 := by
        calc B * (p5 ^ e5 + p5 ^ (e5 - 1) + 1) ≤ B * sigmaPE p5 e5 := Nat.mul_le_mul_left B hge_sig
          _ = A * p5 ^ e5 + 1 := heq
      have hpow_eq : p5 ^ e5 = p5 * p5 ^ (e5 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : B * p5 ^ (e5 - 1) < D * p5 ^ e5 := by
        have hAD : A = B + D := by omega
        rw [hAD] at h1
        nlinarith
      rw [hpow_eq] at h2
      have h3 : B * p5 ^ (e5 - 1) < (D * p5) * p5 ^ (e5 - 1) := by
        calc B * p5 ^ (e5 - 1) < D * (p5 * p5 ^ (e5 - 1)) := h2
          _ = (D * p5) * p5 ^ (e5 - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
    -- Therefore p5 = B / D + 1!
    have hp5_eq : B / D + 1 = p5 := by
      have hdiv_mod := (Nat.div_add_mod B D).symm
      have hmod_lt : B % D < D := Nat.mod_lt B hD_pos
      have hAD : A = B + D := by omega
      have h1 : D * (B / D) < D * p5 := by omega
      have h2 : D * p5 < D * (B / D + 2) := by
        calc D * p5 < B + D := by omega
          _ = D * (B / D) + B % D + D := by omega
          _ < D * (B / D) + D + D := by omega
          _ = D * (B / D + 2) := by ring
      have hlt1 : B / D < p5 := Nat.lt_of_mul_lt_mul_left h1
      have hlt2 : p5 < B / D + 2 := Nat.lt_of_mul_lt_mul_left h2
      omega
    -- Also p5 ∣ (B - 1) since sigmaPE p5 e5 = 1 + p5 * sigmaPE p5 (e5 - 1)
    have hp5_dvd_B1 : (B - 1) % p5 = 0 := by
      have hs_eq : sigmaPE p5 e5 = 1 + p5 * sigmaPE p5 (e5 - 1) := by
        have : e5 = (e5 - 1) + 1 := by omega
        conv_lhs => rw [this]
        exact sigmaPE_succ_eq p5 (e5 - 1)
      rw [hs_eq] at heq
      have hpow_dvd : p5 ∣ p5 ^ e5 := dvd_pow_self p5 (by omega)
      obtain ⟨t, ht⟩ := hpow_dvd
      have hB1 : B - 1 = p5 * (A * t - B * sigmaPE p5 (e5 - 1)) := by
        rw [ht] at heq
        have h1 : B * (1 + p5 * sigmaPE p5 (e5 - 1)) = B + p5 * (B * sigmaPE p5 (e5 - 1)) := by ring
        have h2 : A * (p5 * t) = p5 * (A * t) := by ring
        have hle : B * sigmaPE p5 (e5 - 1) ≤ A * t := by
          have : p5 * (B * sigmaPE p5 (e5 - 1)) ≤ p5 * (A * t) := by linarith
          exact Nat.le_of_mul_le_mul_left this hp5.pos
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hB1, Nat.mul_mod_right]
    have hsq_lim : A * p5 * p5 < limitN := by
      have hle : p5 ^ 2 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos he2
      calc A * p5 * p5 = A * p5 ^ 2 := by ring
        _ ≤ A * p5 ^ e5 := Nat.mul_le_mul_left A hle
        _ < limitN := hlim
    rw [hp5_eq] at hok2
    have hcond : (decide (prevP < p5) && decide (A * p5 * p5 < limitN) &&
        decide ((B - 1) % p5 = 0) && isCand p5 && decide (S0 % p5 ≠ 0) &&
        decide (s1 % p5 ≠ 0) && decide (s2 % p5 ≠ 0) &&
        decide (s3 % p5 ≠ 0) && decide (s4 % p5 ≠ 0)) = true := by
      simp [hprev, hsq_lim, hp5_dvd_B1, hcand, hS0_nd, hs1_nd, hs2_nd, hs3_nd, hs4_nd]
    rw [if_pos hcond] at hok2
    cases hok2

private lemma pow_ge29_gt_limit {p : ℕ} (hp : 29 ≤ p) : limitN ≤ p ^ 16 := by
  calc limitN = 10 ^ 21 := rfl
    _ ≤ 29 ^ 16 := by norm_num
    _ ≤ p ^ 16 := Nat.pow_le_pow_left hp 16

private lemma loopE4_sound :
    ∀ (fuel k p4 A B S0 p1 s1 p2 s2 p3 s3 e4 : ℕ),
      e4 < k + fuel → k ≤ e4 → 1 ≤ k →
      loopE4 fuel p4 (p4 ^ k) (sigmaPE p4 k) A B S0 p1 s1 p2 s2 p3 s3 = true →
      A * p4 ^ e4 * (p4 + 2) < limitN →
      sigmaPE p4 e4 % 3 ≠ 0 → sigmaPE p4 e4 % 5 ≠ 0 →
      sigmaPE p4 e4 % p1 ≠ 0 → sigmaPE p4 e4 % p2 ≠ 0 → sigmaPE p4 e4 % p3 ≠ 0 →
      B * sigmaPE p4 e4 < A * p4 ^ e4 →
      checkP5 p4 (A * p4 ^ e4) (B * sigmaPE p4 e4) S0 p1 s1 p2 s2 p3 s3 p4 (sigmaPE p4 e4) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hlt, hle, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, k, p4, A, B, S0, p1, s1, p2, s2, p3, s3, e4, hlt, hle, hk1, hloop,
      hlim, h3, h5, h1, h2, h3', hBA => by
    have hlim_k : A * p4 ^ k * (p4 + 2) < limitN := by
      have hp_pos : 1 ≤ p4 := by
        by_contra h0; push Not at h0
        have : p4 = 0 := by omega
        subst this; simp [show 0 ^ e4 = 0 from zero_pow (by omega)] at hBA
      calc A * p4 ^ k * (p4 + 2) ≤ A * p4 ^ e4 * (p4 + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp_pos hle))
        _ < limitN := hlim
    unfold loopE4 at hloop
    rw [if_pos hlim_k, Bool.and_eq_true] at hloop
    by_cases heq : e4 = k
    · subst heq
      have hcond : (decide (sigmaPE p4 e4 % 3 ≠ 0) && decide (sigmaPE p4 e4 % 5 ≠ 0) &&
          decide (sigmaPE p4 e4 % p1 ≠ 0) && decide (sigmaPE p4 e4 % p2 ≠ 0) &&
          decide (sigmaPE p4 e4 % p3 ≠ 0) && decide (B * sigmaPE p4 e4 < A * p4 ^ e4)) = true := by
        simp [h3, h5, h1, h2, h3', hBA]
      have hcur := hloop.1
      rw [if_pos hcond] at hcur
      exact hcur
    · have hrec := hloop.2
      have hpow : p4 ^ k * p4 = p4 ^ (k + 1) := (pow_succ p4 k).symm
      have hsig : sigmaPE p4 k * p4 + 1 = sigmaPE p4 (k + 1) := by
        rw [sigmaPE_succ_eq]; ring
      rw [hpow, hsig] at hrec
      exact loopE4_sound fuel (k + 1) p4 A B S0 p1 s1 p2 s2 p3 s3 e4
        (by omega) (by omega) (by omega) hrec hlim h3 h5 h1 h2 h3' hBA

private lemma loopP4_sound :
    ∀ (fuel cur pUb A B S0 p1 s1 p2 s2 p3 s3 p4 e4 p5 e5 : ℕ),
      cur ≤ p4 → p4 ≤ pUb → (p4 - cur) % 2 = 0 → (pUb - cur) / 2 + 1 ≤ fuel →
      loopP4 fuel cur pUb A B S0 p1 s1 p2 s2 p3 s3 = true →
      p4.Prime → Odd p4 → 25 ≤ p4 → 1 ≤ e4 →
      p5.Prime → Odd p5 → p4 + 2 ≤ p5 → 1 ≤ e5 →
      A * p4 ^ e4 * p5 ^ e5 < limitN →
      B * sigmaPE p4 e4 * sigmaPE p5 e5 = A * p4 ^ e4 * p5 ^ e5 + 1 →
      S0 % p4 ≠ 0 → s1 % p4 ≠ 0 → s2 % p4 ≠ 0 → s3 % p4 ≠ 0 →
      sigmaPE p4 e4 % 3 ≠ 0 → sigmaPE p4 e4 % 5 ≠ 0 →
      sigmaPE p4 e4 % p1 ≠ 0 → sigmaPE p4 e4 % p2 ≠ 0 → sigmaPE p4 e4 % p3 ≠ 0 →
      B * sigmaPE p4 e4 < A * p4 ^ e4 →
      checkP5 p4 (A * p4 ^ e4) (B * sigmaPE p4 e4) S0 p1 s1 p2 s2 p3 s3 p4 (sigmaPE p4 e4) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle1, hle2, _, hfuel,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, cur, pUb, A, B, S0, p1, s1, p2, s2, p3, s3, p4, e4, p5, e5,
      hle1, hle2, hpar, hfuel, hloop, hp4, hp4_odd, hp4_25, he4, hp5, hp5_odd, hp45, he5,
      hlim, heq, hS0, hs1, hs2, hs3, h3, h5, h1, h2, h3', hBA => by
    unfold loopP4 at hloop
    rw [if_neg (by omega : ¬ pUb < cur)] at hloop
    by_cases hhit : cur = p4
    · rcases hhit.symm with rfl
      have hcand : isCand p4 = true := prime_ge25_isCand hp4 hp4_25 hp4_odd
      have hmod3_ne0 : p4 % 3 ≠ 0 := by
        intro h0
        rcases (Nat.dvd_prime hp4).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hmod5_ne0 : p4 % 5 ≠ 0 := by
        intro h0
        rcases (Nat.dvd_prime hp4).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hmod7_ne0 : p4 % 7 ≠ 0 := by
        intro h0
        rcases (Nat.dvd_prime hp4).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hnot_357 : (decide (p4 % 3 = 0) || decide (p4 % 5 = 0) || decide (p4 % 7 = 0)) = false := by
        simp [hmod3_ne0, hmod5_ne0, hmod7_ne0]
      rw [hnot_357] at hloop
      simp only [Bool.false_eq_true, ↓reduceIte] at hloop
      have hnot_skip : ((decide (p4 % 3 ≠ 1) || decide (p4 % 5 = 4)) &&
          decide (limitN ≤ A * p4 * p4 * (p4 + 2))) = false := by
        by_cases hbig : limitN ≤ A * p4 * p4 * (p4 + 2)
        · have he4_1 : e4 = 1 := by
            by_contra hne
            have h2' : 2 ≤ e4 := by omega
            have h1' : p4 * p4 ≤ p4 ^ e4 := by
              rw [← sq]; exact Nat.pow_le_pow_right hp4.pos h2'
            have h2'' : p4 + 2 ≤ p5 ^ e5 := le_trans hp45 (Nat.le_self_pow (by omega) p5)
            have : A * p4 * p4 * (p4 + 2) ≤ A * p4 ^ e4 * p5 ^ e5 := by
              calc A * p4 * p4 * (p4 + 2) = A * (p4 * p4) * (p4 + 2) := by ring
                _ ≤ A * p4 ^ e4 * p5 ^ e5 := by gcongr
            omega
          rw [he4_1, show sigmaPE p4 1 = p4 + 1 by simp [sigmaPE]; omega] at h3 h5
          have hmod3_1 : p4 % 3 = 1 := by omega
          have hmod5_ne4 : p4 % 5 ≠ 4 := by omega
          simp [hmod3_1, hmod5_ne4]
        · simp [hbig]
      rw [hnot_skip] at hloop
      simp only [Bool.false_eq_true, ↓reduceIte] at hloop
      have hcand_all : (isCand p4 && decide (S0 % p4 ≠ 0) && decide (s1 % p4 ≠ 0) &&
          decide (s2 % p4 ≠ 0) && decide (s3 % p4 ≠ 0)) = true := by
        simp [hcand, hS0, hs1, hs2, hs3]
      rw [if_pos hcand_all] at hloop
      have hab : ¬ (B * p4 * (p4 + 2) ≤ A * (p4 - 1) * (p4 + 1)) := by
        have hlt4 : sigmaPE p4 e4 * (p4 - 1) < p4 ^ e4 * p4 :=
          sigmaPE_mul_sub_lt_of_le (by omega) le_rfl e4
        have hlt5 : sigmaPE p5 e5 * (p4 + 1) < p5 ^ e5 * (p4 + 2) := by
          simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := p4 + 2) (by omega) hp45 e5
        have hprod : (sigmaPE p4 e4 * (p4 - 1)) * (sigmaPE p5 e5 * (p4 + 1)) <
            (p4 ^ e4 * p4) * (p5 ^ e5 * (p4 + 2)) :=
          Nat.mul_lt_mul'' hlt4 hlt5
        have hB_pos : 0 < B := by
          by_contra h0; have : B = 0 := by omega
          rw [this] at heq; simp at heq
        have h1' : (A * (p4 - 1) * (p4 + 1)) * (p4 ^ e4 * p5 ^ e5) <
            (B * p4 * (p4 + 2)) * (p4 ^ e4 * p5 ^ e5) := by
          calc (A * (p4 - 1) * (p4 + 1)) * (p4 ^ e4 * p5 ^ e5)
              = (A * p4 ^ e4 * p5 ^ e5) * ((p4 - 1) * (p4 + 1)) := by ring
            _ < (A * p4 ^ e4 * p5 ^ e5 + 1) * ((p4 - 1) * (p4 + 1)) :=
                Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (by omega) (by omega))
            _ = (B * sigmaPE p4 e4 * sigmaPE p5 e5) * ((p4 - 1) * (p4 + 1)) := by rw [← heq]
            _ = B * ((sigmaPE p4 e4 * (p4 - 1)) * (sigmaPE p5 e5 * (p4 + 1))) := by ring
            _ < B * ((p4 ^ e4 * p4) * (p5 ^ e5 * (p4 + 2))) :=
                Nat.mul_lt_mul_of_pos_left hprod hB_pos
            _ = (B * p4 * (p4 + 2)) * (p4 ^ e4 * p5 ^ e5) := by ring
        have hlt := Nat.lt_of_mul_lt_mul_right h1'
        omega
      rw [if_neg hab, Bool.and_eq_true] at hloop
      have he4_lt : e4 < 1 + 16 := by
        by_contra hge
        have h16 : 16 ≤ e4 := by omega
        have h29 : 29 ≤ p4 := by
          have := prime_ge25_isCand hp4 hp4_25 hp4_odd
          simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1.1
        have hbig : limitN ≤ p4 ^ e4 :=
          le_trans (pow_ge29_gt_limit h29) (Nat.pow_le_pow_right hp4.pos h16)
        have hA1 : 1 ≤ A := by
          by_contra h0
          have hA0 : A = 0 := by omega
          rw [hA0] at hBA; simp at hBA
        have hp5_1 : 1 ≤ p5 ^ e5 := Nat.one_le_pow e5 p5 hp5.pos
        have : limitN ≤ A * p4 ^ e4 * p5 ^ e5 := by
          calc limitN ≤ p4 ^ e4 := hbig
            _ = 1 * p4 ^ e4 * 1 := by ring
            _ ≤ A * p4 ^ e4 * p5 ^ e5 := by gcongr
        omega
      have hlim4 : A * p4 ^ e4 * (p4 + 2) < limitN := by
        have hp5_ge : p4 + 2 ≤ p5 ^ e5 := le_trans hp45 (Nat.le_self_pow (by omega) p5)
        calc A * p4 ^ e4 * (p4 + 2) ≤ A * p4 ^ e4 * p5 ^ e5 := Nat.mul_le_mul_left _ hp5_ge
          _ < limitN := hlim
      have hloop_e4 : loopE4 16 p4 (p4 ^ 1) (sigmaPE p4 1) A B S0 p1 s1 p2 s2 p3 s3 = true := by
        rw [pow_one, show sigmaPE p4 1 = p4 + 1 by simp [sigmaPE]; omega]
        exact hloop.1
      exact loopE4_sound 16 1 p4 A B S0 p1 s1 p2 s2 p3 s3 e4 he4_lt he4 le_rfl
        hloop_e4 hlim4 h3 h5 h1 h2 h3' hBA
    · have hcur_lt : cur + 2 ≤ p4 := by omega
      have hnext : loopP4 fuel (cur + 2) pUb A B S0 p1 s1 p2 s2 p3 s3 = true := by
        dsimp only at hloop
        split_ifs at hloop with h357 hskip hcand_c hab_c
        · exact hloop
        · exact hloop
        · exfalso
          have hcur2 : 2 ≤ cur := by
            simp only [Bool.and_eq_true] at hcand_c
            have hc := hcand_c.1.1.1.1
            simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at hc
            omega
          have hlt4 : sigmaPE p4 e4 * (cur - 1) < p4 ^ e4 * cur :=
            sigmaPE_mul_sub_lt_of_le hcur2 hle1 e4
          have hlt5 : sigmaPE p5 e5 * (cur + 1) < p5 ^ e5 * (cur + 2) := by
            simpa [Nat.add_sub_cancel] using
              sigmaPE_mul_sub_lt_of_le (b := cur + 2) (by omega) (by omega : cur + 2 ≤ p5) e5
          have hprod := Nat.mul_lt_mul'' hlt4 hlt5
          have hB_pos : 0 < B := by
            by_contra h0; have : B = 0 := by omega
            rw [this] at heq; simp at heq
          have h1' : (A * (cur - 1) * (cur + 1)) * (p4 ^ e4 * p5 ^ e5) <
              (B * cur * (cur + 2)) * (p4 ^ e4 * p5 ^ e5) := by
            calc (A * (cur - 1) * (cur + 1)) * (p4 ^ e4 * p5 ^ e5)
                = (A * p4 ^ e4 * p5 ^ e5) * ((cur - 1) * (cur + 1)) := by ring
              _ < (A * p4 ^ e4 * p5 ^ e5 + 1) * ((cur - 1) * (cur + 1)) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (by omega) (by omega))
              _ = (B * sigmaPE p4 e4 * sigmaPE p5 e5) * ((cur - 1) * (cur + 1)) := by rw [← heq]
              _ = B * ((sigmaPE p4 e4 * (cur - 1)) * (sigmaPE p5 e5 * (cur + 1))) := by ring
              _ < B * ((p4 ^ e4 * cur) * (p5 ^ e5 * (cur + 2))) :=
                  Nat.mul_lt_mul_of_pos_left hprod hB_pos
              _ = (B * cur * (cur + 2)) * (p4 ^ e4 * p5 ^ e5) := by ring
          have hlt := Nat.lt_of_mul_lt_mul_right h1'
          omega
        · exact (Bool.and_eq_true _ _ |>.mp hloop).2
        · exact hloop
      exact loopP4_sound fuel (cur + 2) pUb A B S0 p1 s1 p2 s2 p3 s3 p4 e4 p5 e5
        hcur_lt hle2 (by omega) (by omega) hnext hp4 hp4_odd hp4_25 he4 hp5 hp5_odd hp45 he5
        hlim heq hS0 hs1 hs2 hs3 h3 h5 h1 h2 h3' hBA

private lemma abundance_bernoulli_ub {rem p A B : ℕ} (hrem : 1 ≤ rem) (hp : 2 ≤ p)
    (hBA : B < A) (hab : A * (p - 1) ^ rem < B * p ^ rem) :
    p ≤ (rem * A) / (A - B) := by
  have hbern := bernoulli_nat (by omega : 1 ≤ p) rem
  have h1 : A * p ^ rem ≤ A * (p - 1) ^ rem + rem * A * p ^ (rem - 1) := by
    calc A * p ^ rem ≤ A * ((p - 1) ^ rem + rem * p ^ (rem - 1)) := Nat.mul_le_mul_left A hbern
      _ = A * (p - 1) ^ rem + rem * A * p ^ (rem - 1) := by ring
  have h2 : (A - B) * p ^ rem < rem * A * p ^ (rem - 1) := by
    have hAD : A = B + (A - B) := by omega
    have hmul : A * p ^ rem = B * p ^ rem + (A - B) * p ^ rem := by
      conv_lhs => rw [hAD]
      ring
    omega
  have hpow : p ^ rem = p * p ^ (rem - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hrem]
  rw [hpow] at h2
  have h3 : ((A - B) * p) * p ^ (rem - 1) < (rem * A) * p ^ (rem - 1) := by
    calc ((A - B) * p) * p ^ (rem - 1) = (A - B) * (p * p ^ (rem - 1)) := by ring
      _ < rem * A * p ^ (rem - 1) := h2
  have hlt : (A - B) * p < rem * A := Nat.lt_of_mul_lt_mul_right h3
  rw [Nat.le_div_iff_mul_le (by omega : 0 < A - B)]
  have : p * (A - B) = (A - B) * p := Nat.mul_comm _ _
  omega

private lemma checkD4_sound {p3 A B S0 p1 s1 p2 s2 s3 p4 e4 p5 e5 : ℕ}
    (hchk : checkD4 p3 A B S0 p1 s1 p2 s2 s3 = true)
    (hBA : B < A) (hB1 : 1 < B) (hA_pos : 0 < A)
    (hp3_odd : Odd p3) (hp4 : p4.Prime) (hp4_odd : Odd p4) (hp4_25 : 25 ≤ p4)
    (hp34 : p3 + 2 ≤ p4) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp45 : p4 + 2 ≤ p5) (he5 : 1 ≤ e5)
    (hlim : A * p4 ^ e4 * p5 ^ e5 < limitN)
    (heq : B * sigmaPE p4 e4 * sigmaPE p5 e5 = A * p4 ^ e4 * p5 ^ e5 + 1)
    (hS0_4 : S0 % p4 ≠ 0) (hs1_4 : s1 % p4 ≠ 0) (hs2_4 : s2 % p4 ≠ 0) (hs3_4 : s3 % p4 ≠ 0)
    (hsp4_3 : sigmaPE p4 e4 % 3 ≠ 0) (hsp4_5 : sigmaPE p4 e4 % 5 ≠ 0)
    (hsp4_1 : sigmaPE p4 e4 % p1 ≠ 0) (hsp4_2 : sigmaPE p4 e4 % p2 ≠ 0) (hsp4_3' : sigmaPE p4 e4 % p3 ≠ 0)
    (hBA4 : B * sigmaPE p4 e4 < A * p4 ^ e4)
    (hS0_5 : S0 % p5 ≠ 0) (hs1_5 : s1 % p5 ≠ 0) (hs2_5 : s2 % p5 ≠ 0)
    (hs3_5 : s3 % p5 ≠ 0) (hs4_5 : sigmaPE p4 e4 % p5 ≠ 0)
    (hsp5_3 : sigmaPE p5 e5 % 3 ≠ 0) (hsp5_5 : sigmaPE p5 e5 % 5 ≠ 0)
    (hsp5_1 : sigmaPE p5 e5 % p1 ≠ 0) (hsp5_2 : sigmaPE p5 e5 % p2 ≠ 0)
    (hsp5_3' : sigmaPE p5 e5 % p3 ≠ 0) (hsp5_4 : sigmaPE p5 e5 % p4 ≠ 0) :
    False := by
  have hp4_ab : p4 ≤ (2 * A) / (A - B) := by
    apply abundance_bernoulli_ub (rem := 2) (by decide) hp4.two_le hBA
    have hlt4 : sigmaPE p4 e4 * (p4 - 1) < p4 ^ e4 * p4 := sigmaPE_mul_sub_lt_of_le (by omega) le_rfl e4
    have hlt5 : sigmaPE p5 e5 * (p4 - 1) < p5 ^ e5 * p4 := sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e5
    have hprod := Nat.mul_lt_mul'' hlt4 hlt5
    have h1 : (A * (p4 - 1) ^ 2) * (p4 ^ e4 * p5 ^ e5) < (B * p4 ^ 2) * (p4 ^ e4 * p5 ^ e5) := by
      calc (A * (p4 - 1) ^ 2) * (p4 ^ e4 * p5 ^ e5)
          = (A * p4 ^ e4 * p5 ^ e5) * ((p4 - 1) * (p4 - 1)) := by ring
        _ < (A * p4 ^ e4 * p5 ^ e5 + 1) * ((p4 - 1) * (p4 - 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (by omega) (by omega))
        _ = (B * sigmaPE p4 e4 * sigmaPE p5 e5) * ((p4 - 1) * (p4 - 1)) := by rw [← heq]
        _ = B * ((sigmaPE p4 e4 * (p4 - 1)) * (sigmaPE p5 e5 * (p4 - 1))) := by ring
        _ < B * ((p4 ^ e4 * p4) * (p5 ^ e5 * p4)) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
        _ = (B * p4 ^ 2) * (p4 ^ e4 * p5 ^ e5) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp4_sq : p4 ≤ Nat.sqrt (limitN / A) := by
    rw [Nat.le_sqrt]
    rw [Nat.le_div_iff_mul_le hA_pos]
    have hle4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
    have hle5 : p4 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    calc p4 * p4 * A = A * p4 * p4 := by ring
      _ ≤ A * p4 ^ e4 * p5 ^ e5 := by gcongr
      _ ≤ limitN := le_of_lt hlim
  have hp4_ub : p4 ≤ min ((2 * A) / (A - B)) (Nat.sqrt (limitN / A)) := le_min hp4_ab hp4_sq
  dsimp only [checkD4] at hchk
  rw [if_neg (by omega : ¬ min ((2 * A) / (A - B)) (Nat.sqrt (limitN / A)) < p3 + 2)] at hchk
  have hpar : (p4 - (p3 + 2)) % 2 = 0 := by
    rcases hp3_odd with ⟨k3, rfl⟩; rcases hp4_odd with ⟨k4, rfl⟩; omega
  have hp5_chk := loopP4_sound _ (p3 + 2) (min ((2 * A) / (A - B)) (Nat.sqrt (limitN / A)))
    A B S0 p1 s1 p2 s2 p3 s3 p4 e4 p5 e5 hp34 hp4_ub hpar le_rfl hchk
    hp4 hp4_odd hp4_25 he4 hp5 hp5_odd hp45 he5 hlim heq
    hS0_4 hs1_4 hs2_4 hs3_4 hsp4_3 hsp4_5 hsp4_1 hsp4_2 hsp4_3' hBA4
  have hB4_gt1 : 1 < B * sigmaPE p4 e4 := by
    have : 1 ≤ sigmaPE p4 e4 := sigmaPE_pos p4 e4
    nlinarith
  have heq' : (B * sigmaPE p4 e4) * sigmaPE p5 e5 = (A * p4 ^ e4) * p5 ^ e5 + 1 := by
    simpa [mul_assoc] using heq
  exact checkP5_sound hp5_chk hBA4 hB4_gt1 hp5 hp5_odd (by omega) (by omega) he5 hlim heq'
    hS0_5 hs1_5 hs2_5 hs3_5 hs4_5 hsp5_3 hsp5_5 hsp5_1 hsp5_2 hsp5_3' hsp5_4

private lemma loopE3_sound :
    ∀ (fuel k p3 A B S0 p1 s1 p2 s2 e3 : ℕ),
      e3 < k + fuel → k ≤ e3 → 1 ≤ k →
      loopE3 fuel p3 (p3 ^ k) (sigmaPE p3 k) A B S0 p1 s1 p2 s2 = true →
      A * p3 ^ e3 * (p3 + 2) * (p3 + 4) < limitN →
      sigmaPE p3 e3 % 3 ≠ 0 → sigmaPE p3 e3 % 5 ≠ 0 →
      sigmaPE p3 e3 % p1 ≠ 0 → sigmaPE p3 e3 % p2 ≠ 0 →
      B * sigmaPE p3 e3 < A * p3 ^ e3 →
      checkD4 p3 (A * p3 ^ e3) (B * sigmaPE p3 e3) S0 p1 s1 p2 s2 (sigmaPE p3 e3) = true
  | 0, _, _, _, _, _, _, _, _, _, _, hlt, hle, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, k, p3, A, B, S0, p1, s1, p2, s2, e3, hlt, hle, hk1, hloop,
      hlim, h3, h5, h1, h2, hBA => by
    have hp_pos : 1 ≤ p3 := by
      by_contra h0; have : p3 = 0 := by omega
      subst this; simp [show 0 ^ e3 = 0 from zero_pow (by omega)] at hBA
    have hlim_k : A * p3 ^ k * (p3 + 2) * (p3 + 4) < limitN := by
      calc A * p3 ^ k * (p3 + 2) * (p3 + 4)
          ≤ A * p3 ^ e3 * (p3 + 2) * (p3 + 4) := by gcongr
        _ < limitN := hlim
    unfold loopE3 at hloop
    rw [if_pos hlim_k, Bool.and_eq_true] at hloop
    by_cases heq : e3 = k
    · subst heq
      have hcond : (decide (sigmaPE p3 e3 % 3 ≠ 0) && decide (sigmaPE p3 e3 % 5 ≠ 0) &&
          decide (sigmaPE p3 e3 % p1 ≠ 0) && decide (sigmaPE p3 e3 % p2 ≠ 0) &&
          decide (B * sigmaPE p3 e3 < A * p3 ^ e3)) = true := by
        simp [h3, h5, h1, h2, hBA]
      have hcur := hloop.1; rw [if_pos hcond] at hcur; exact hcur
    · have hrec := hloop.2
      rw [show p3 ^ k * p3 = p3 ^ (k + 1) from (pow_succ p3 k).symm,
        show sigmaPE p3 k * p3 + 1 = sigmaPE p3 (k + 1) by rw [sigmaPE_succ_eq]; ring] at hrec
      exact loopE3_sound fuel (k + 1) p3 A B S0 p1 s1 p2 s2 e3
        (by omega) (by omega) (by omega) hrec hlim h3 h5 h1 h2 hBA

private lemma loopP3_sound :
    ∀ (fuel cur pUb A B S0 p1 s1 p2 s2 p3 e3 p4 e4 p5 e5 : ℕ),
      cur ≤ p3 → p3 ≤ pUb → (p3 - cur) % 2 = 0 → (pUb - cur) / 2 + 1 ≤ fuel →
      loopP3 fuel cur pUb A B S0 p1 s1 p2 s2 = true →
      p3.Prime → Odd p3 → 25 ≤ p3 → 1 ≤ e3 →
      p3 + 2 ≤ p4 → 1 ≤ e4 → p4 + 2 ≤ p5 → 1 ≤ e5 →
      A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limitN →
      B * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 = A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1 →
      S0 % p3 ≠ 0 → s1 % p3 ≠ 0 → s2 % p3 ≠ 0 →
      sigmaPE p3 e3 % 3 ≠ 0 → sigmaPE p3 e3 % 5 ≠ 0 →
      sigmaPE p3 e3 % p1 ≠ 0 → sigmaPE p3 e3 % p2 ≠ 0 →
      B * sigmaPE p3 e3 < A * p3 ^ e3 →
      checkD4 p3 (A * p3 ^ e3) (B * sigmaPE p3 e3) S0 p1 s1 p2 s2 (sigmaPE p3 e3) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle1, hle2, _, hfuel,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, cur, pUb, A, B, S0, p1, s1, p2, s2, p3, e3, p4, e4, p5, e5,
      hle1, hle2, hpar, hfuel, hloop, hp3, hp3_odd, hp3_25, he3, hp34, he4, hp45, he5,
      hlim, heq, hS0, hs1, hs2, h3, h5, h1, h2, hBA => by
    unfold loopP3 at hloop
    rw [if_neg (by omega : ¬ pUb < cur)] at hloop
    have hcur3 : A * cur * cur * cur < limitN := by
      have h1' : cur ≤ p3 ^ e3 := le_trans hle1 (Nat.le_self_pow (by omega) p3)
      have h2' : cur ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h3'' : cur ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      calc A * cur * cur * cur ≤ A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
        _ < limitN := hlim
    rw [if_neg (by omega : ¬ limitN ≤ A * cur * cur * cur)] at hloop
    have hab_check : ∀ c : ℕ, 2 ≤ c → c ≤ p3 →
        ¬ (B * c * (c + 2) * (c + 4) ≤ A * (c - 1) * (c + 1) * (c + 3)) := by
      intro c hc hcp3
      have hlt3 := sigmaPE_mul_sub_lt_of_le hc hcp3 e3
      have hlt4 : sigmaPE p4 e4 * (c + 1) < p4 ^ e4 * (c + 2) := by
        simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := c + 2) (by omega) (by omega) e4
      have hlt5 : sigmaPE p5 e5 * (c + 3) < p5 ^ e5 * (c + 4) := by
        simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := c + 4) (by omega) (by omega) e5
      have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt3 hlt4) hlt5
      have hB_pos : 0 < B := by
        by_contra h0; have : B = 0 := by omega
        rw [this] at heq; simp at heq
      have h1' : (A * (c - 1) * (c + 1) * (c + 3)) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) <
          (B * c * (c + 2) * (c + 4)) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
        calc (A * (c - 1) * (c + 1) * (c + 3)) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
            = (A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * ((c - 1) * (c + 1) * (c + 3)) := by ring
          _ < (A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) * ((c - 1) * (c + 1) * (c + 3)) :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          _ = (B * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) * ((c - 1) * (c + 1) * (c + 3)) := by rw [← heq]
          _ = B * (((sigmaPE p3 e3 * (c - 1)) * (sigmaPE p4 e4 * (c + 1))) * (sigmaPE p5 e5 * (c + 3))) := by ring
          _ < B * (((p3 ^ e3 * c) * (p4 ^ e4 * (c + 2))) * (p5 ^ e5 * (c + 4))) :=
              Nat.mul_lt_mul_of_pos_left hprod hB_pos
          _ = (B * c * (c + 2) * (c + 4)) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
      have := Nat.lt_of_mul_lt_mul_right h1'
      omega
    by_cases hhit : cur = p3
    · rcases hhit.symm with rfl
      have hcand : isCand p3 = true := prime_ge25_isCand hp3 hp3_25 hp3_odd
      have hcond : (isCand p3 && decide (S0 % p3 ≠ 0) && decide (s1 % p3 ≠ 0) && decide (s2 % p3 ≠ 0)) = true := by
        simp [hcand, hS0, hs1, hs2]
      rw [if_pos hcond, if_neg (hab_check p3 hp3.two_le le_rfl), Bool.and_eq_true] at hloop
      have he3_lt : e3 < 1 + 16 := by
        by_contra hge
        have h29 : 29 ≤ p3 := by
          simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at hcand; exact hcand.1.1
        have hbig := le_trans (pow_ge29_gt_limit h29) (Nat.pow_le_pow_right hp3.pos (by omega : 16 ≤ e3))
        have hA1 : 1 ≤ A := by
          by_contra h0
          have hA0 : A = 0 := by omega
          rw [hA0] at hBA; simp at hBA
        have hp4_1 : 1 ≤ p4 ^ e4 := Nat.one_le_pow e4 p4 (by omega)
        have hp5_1 : 1 ≤ p5 ^ e5 := Nat.one_le_pow e5 p5 (by omega)
        have : limitN ≤ A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
          calc limitN ≤ p3 ^ e3 := hbig
            _ = 1 * p3 ^ e3 * 1 * 1 := by ring
            _ ≤ A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
        omega
      have hlim3 : A * p3 ^ e3 * (p3 + 2) * (p3 + 4) < limitN := by
        have h4' : p3 + 2 ≤ p4 ^ e4 := le_trans hp34 (Nat.le_self_pow (by omega) p4)
        have h5' : p3 + 4 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
        calc A * p3 ^ e3 * (p3 + 2) * (p3 + 4) ≤ A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
          _ < limitN := hlim
      have hle3 : loopE3 16 p3 (p3 ^ 1) (sigmaPE p3 1) A B S0 p1 s1 p2 s2 = true := by
        rw [pow_one, show sigmaPE p3 1 = p3 + 1 by simp [sigmaPE]; omega]
        exact hloop.1
      exact loopE3_sound 16 1 p3 A B S0 p1 s1 p2 s2 e3 he3_lt he3 le_rfl hle3 hlim3 h3 h5 h1 h2 hBA
    · have hnext : loopP3 fuel (cur + 2) pUb A B S0 p1 s1 p2 s2 = true := by
        split_ifs at hloop with hcand_c hab_c
        · exfalso
          simp only [Bool.and_eq_true] at hcand_c
          have hc := hcand_c.1.1.1
          simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hab_check cur (by omega) hle1 hab_c
        · exact (Bool.and_eq_true _ _ |>.mp hloop).2
        · exact hloop
      exact loopP3_sound fuel (cur + 2) pUb A B S0 p1 s1 p2 s2 p3 e3 p4 e4 p5 e5
        (by omega) hle2 (by omega) (by omega) hnext hp3 hp3_odd hp3_25 he3 hp34 he4 hp45 he5
        hlim heq hS0 hs1 hs2 h3 h5 h1 h2 hBA

private lemma checkD3_sound {p2 A B S0 p1 s1 s2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hchk : checkD3 p2 A B S0 p1 s1 s2 = true)
    (hBA : B < A) (hB1 : 1 < B) (hA_lo : 492075 * 29 * 31 ≤ A)
    (hp2_odd : Odd p2) (hp3 : p3.Prime) (hp3_odd : Odd p3) (hp3_25 : 25 ≤ p3)
    (hp23 : p2 + 2 ≤ p3) (he3 : 1 ≤ e3)
    (hp4 : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp45 : p4 + 2 ≤ p5) (he5 : 1 ≤ e5)
    (hlim : A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limitN)
    (heq : B * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 = A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1)
    (hS0_3 : S0 % p3 ≠ 0) (hs1_3 : s1 % p3 ≠ 0) (hs2_3 : s2 % p3 ≠ 0)
    (hsp3_3 : sigmaPE p3 e3 % 3 ≠ 0) (hsp3_5 : sigmaPE p3 e3 % 5 ≠ 0)
    (hsp3_1 : sigmaPE p3 e3 % p1 ≠ 0) (hsp3_2 : sigmaPE p3 e3 % p2 ≠ 0)
    (hBA3 : B * sigmaPE p3 e3 < A * p3 ^ e3)
    (hS0_4 : S0 % p4 ≠ 0) (hs1_4 : s1 % p4 ≠ 0) (hs2_4 : s2 % p4 ≠ 0) (hs3_4 : sigmaPE p3 e3 % p4 ≠ 0)
    (hsp4_3 : sigmaPE p4 e4 % 3 ≠ 0) (hsp4_5 : sigmaPE p4 e4 % 5 ≠ 0)
    (hsp4_1 : sigmaPE p4 e4 % p1 ≠ 0) (hsp4_2 : sigmaPE p4 e4 % p2 ≠ 0) (hsp4_3' : sigmaPE p4 e4 % p3 ≠ 0)
    (hBA4 : B * sigmaPE p3 e3 * sigmaPE p4 e4 < A * p3 ^ e3 * p4 ^ e4)
    (hS0_5 : S0 % p5 ≠ 0) (hs1_5 : s1 % p5 ≠ 0) (hs2_5 : s2 % p5 ≠ 0)
    (hs3_5 : sigmaPE p3 e3 % p5 ≠ 0) (hs4_5 : sigmaPE p4 e4 % p5 ≠ 0)
    (hsp5_3 : sigmaPE p5 e5 % 3 ≠ 0) (hsp5_5 : sigmaPE p5 e5 % 5 ≠ 0)
    (hsp5_1 : sigmaPE p5 e5 % p1 ≠ 0) (hsp5_2 : sigmaPE p5 e5 % p2 ≠ 0)
    (hsp5_3' : sigmaPE p5 e5 % p3 ≠ 0) (hsp5_4 : sigmaPE p5 e5 % p4 ≠ 0) :
    False := by
  have hp3_ab : p3 ≤ (3 * A) / (A - B) := by
    apply abundance_bernoulli_ub (rem := 3) (by decide) hp3.two_le hBA
    have hlt3 := sigmaPE_mul_sub_lt_of_le (by omega) le_rfl e3 (p := p3)
    have hlt4 := sigmaPE_mul_sub_lt_of_le (b := p3) (by omega) (by omega) e4 (p := p4)
    have hlt5 := sigmaPE_mul_sub_lt_of_le (b := p3) (by omega) (by omega) e5 (p := p5)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt3 hlt4) hlt5
    have h1 : (A * (p3 - 1) ^ 3) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) <
        (B * p3 ^ 3) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      calc (A * (p3 - 1) ^ 3) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
          = (A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * ((p3 - 1) * (p3 - 1) * (p3 - 1)) := by ring
        _ < (A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) * ((p3 - 1) * (p3 - 1) * (p3 - 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        _ = (B * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) * ((p3 - 1) * (p3 - 1) * (p3 - 1)) := by rw [← heq]
        _ = B * (((sigmaPE p3 e3 * (p3 - 1)) * (sigmaPE p4 e4 * (p3 - 1))) * (sigmaPE p5 e5 * (p3 - 1))) := by ring
        _ < B * (((p3 ^ e3 * p3) * (p4 ^ e4 * p3)) * (p5 ^ e5 * p3)) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
        _ = (B * p3 ^ 3) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp3_sz : p3 ≤ 13200 := by
    by_contra hgt
    have hle : 13201 ≤ p3 := by omega
    have h1' : 13201 ≤ p3 ^ e3 := le_trans hle (Nat.le_self_pow (by omega) p3)
    have h2' : 13201 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h3' : 13201 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : limitN ≤ (492075 * 29 * 31) * 13201 * 13201 * 13201 := by norm_num [limitN]
    have hle_n : (492075 * 29 * 31) * 13201 * 13201 * 13201 ≤ A * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
    omega
  have hp3_ub : p3 ≤ min ((3 * A) / (A - B)) 13200 := le_min hp3_ab hp3_sz
  dsimp only [checkD3] at hchk
  rw [if_neg (by omega : ¬ min ((3 * A) / (A - B)) 13200 < p2 + 2)] at hchk
  have hpar : (p3 - (p2 + 2)) % 2 = 0 := by rcases hp2_odd with ⟨k2, rfl⟩; rcases hp3_odd with ⟨k3, rfl⟩; omega
  have hd4 := loopP3_sound _ (p2 + 2) (min ((3 * A) / (A - B)) 13200) A B S0 p1 s1 p2 s2
    p3 e3 p4 e4 p5 e5 hp23 hp3_ub hpar le_rfl hchk hp3 hp3_odd hp3_25 he3 hp34 he4 hp45 he5
    hlim heq hS0_3 hs1_3 hs2_3 hsp3_3 hsp3_5 hsp3_1 hsp3_2 hBA3
  have hB3_gt1 : 1 < B * sigmaPE p3 e3 := by
    have : 1 ≤ sigmaPE p3 e3 := sigmaPE_pos p3 e3; nlinarith
  exact checkD4_sound hd4 hBA3 hB3_gt1 (Nat.mul_pos (by omega) (pow_pos hp3.pos e3))
    hp3_odd hp4 hp4_odd (by omega) hp34 he4 hp5 hp5_odd hp45 he5
    (by simpa [mul_assoc] using hlim) (by simpa [mul_assoc] using heq)
    hS0_4 hs1_4 hs2_4 hs3_4 hsp4_3 hsp4_5 hsp4_1 hsp4_2 hsp4_3' hBA4
    hS0_5 hs1_5 hs2_5 hs3_5 hs4_5 hsp5_3 hsp5_5 hsp5_1 hsp5_2 hsp5_3' hsp5_4

private lemma loopE2_sound :
    ∀ (fuel k p2 A B S0 p1 s1 e2 : ℕ),
      e2 < k + fuel → k ≤ e2 → 1 ≤ k →
      loopE2 fuel p2 (p2 ^ k) (sigmaPE p2 k) A B S0 p1 s1 = true →
      A * p2 ^ e2 * (p2 + 2) * (p2 + 4) * (p2 + 6) < limitN →
      sigmaPE p2 e2 % 3 ≠ 0 → sigmaPE p2 e2 % 5 ≠ 0 → sigmaPE p2 e2 % p1 ≠ 0 →
      B * sigmaPE p2 e2 < A * p2 ^ e2 →
      checkD3 p2 (A * p2 ^ e2) (B * sigmaPE p2 e2) S0 p1 s1 (sigmaPE p2 e2) = true
  | 0, _, _, _, _, _, _, _, _, hlt, hle, _, _, _, _, _, _, _ => by omega
  | fuel + 1, k, p2, A, B, S0, p1, s1, e2, hlt, hle, hk1, hloop, hlim, h3, h5, h1, hBA => by
    have hp_pos : 1 ≤ p2 := by
      by_contra h0; have : p2 = 0 := by omega
      subst this; simp [show 0 ^ e2 = 0 from zero_pow (by omega)] at hBA
    have hlim_k : A * p2 ^ k * (p2 + 2) * (p2 + 4) * (p2 + 6) < limitN := by
      calc A * p2 ^ k * (p2 + 2) * (p2 + 4) * (p2 + 6)
          ≤ A * p2 ^ e2 * (p2 + 2) * (p2 + 4) * (p2 + 6) := by gcongr
        _ < limitN := hlim
    unfold loopE2 at hloop
    rw [if_pos hlim_k, Bool.and_eq_true] at hloop
    by_cases heq : e2 = k
    · subst heq
      have hcond : (decide (sigmaPE p2 e2 % 3 ≠ 0) && decide (sigmaPE p2 e2 % 5 ≠ 0) &&
          decide (sigmaPE p2 e2 % p1 ≠ 0) && decide (B * sigmaPE p2 e2 < A * p2 ^ e2)) = true := by
        simp [h3, h5, h1, hBA]
      have hcur := hloop.1; rw [if_pos hcond] at hcur; exact hcur
    · have hrec := hloop.2
      rw [show p2 ^ k * p2 = p2 ^ (k + 1) from (pow_succ p2 k).symm,
        show sigmaPE p2 k * p2 + 1 = sigmaPE p2 (k + 1) by rw [sigmaPE_succ_eq]; ring] at hrec
      exact loopE2_sound fuel (k + 1) p2 A B S0 p1 s1 e2
        (by omega) (by omega) (by omega) hrec hlim h3 h5 h1 hBA

private lemma loopP2_sound :
    ∀ (fuel cur pUb A B S0 p1 s1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ),
      cur ≤ p2 → p2 ≤ pUb → (p2 - cur) % 2 = 0 → (pUb - cur) / 2 + 1 ≤ fuel →
      loopP2 fuel cur pUb A B S0 p1 s1 = true →
      p2.Prime → Odd p2 → 25 ≤ p2 → 1 ≤ e2 →
      p2 + 2 ≤ p3 → 1 ≤ e3 → p3 + 2 ≤ p4 → 1 ≤ e4 → p4 + 2 ≤ p5 → 1 ≤ e5 →
      A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limitN →
      B * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 =
        A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1 →
      S0 % p2 ≠ 0 → s1 % p2 ≠ 0 →
      sigmaPE p2 e2 % 3 ≠ 0 → sigmaPE p2 e2 % 5 ≠ 0 → sigmaPE p2 e2 % p1 ≠ 0 →
      B * sigmaPE p2 e2 < A * p2 ^ e2 →
      checkD3 p2 (A * p2 ^ e2) (B * sigmaPE p2 e2) S0 p1 s1 (sigmaPE p2 e2) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle1, hle2, _, hfuel,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, cur, pUb, A, B, S0, p1, s1, p2, e2, p3, e3, p4, e4, p5, e5,
      hle1, hle2, hpar, hfuel, hloop, hp2, hp2_odd, hp2_25, he2, hp23, he3, hp34, he4, hp45, he5,
      hlim, heq, hS0, hs1, h3, h5, h1, hBA => by
    unfold loopP2 at hloop
    rw [if_neg (by omega : ¬ pUb < cur)] at hloop
    have hcur4 : A * cur * cur * cur * cur < limitN := by
      have h1' : cur ≤ p2 ^ e2 := le_trans hle1 (Nat.le_self_pow (by omega) p2)
      have h2' : cur ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have h3' : cur ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      have h4' : cur ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      calc A * cur * cur * cur * cur ≤ A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
        _ < limitN := hlim
    rw [if_neg (by omega : ¬ limitN ≤ A * cur * cur * cur * cur)] at hloop
    have hab_check : ∀ c : ℕ, 2 ≤ c → c ≤ p2 →
        ¬ (B * c * (c + 2) * (c + 4) * (c + 6) ≤ A * (c - 1) * (c + 1) * (c + 3) * (c + 5)) := by
      intro c hc hcp2
      have hlt2 := sigmaPE_mul_sub_lt_of_le hc hcp2 e2
      have hlt3 : sigmaPE p3 e3 * (c + 1) < p3 ^ e3 * (c + 2) := by
        simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := c + 2) (by omega) (by omega) e3
      have hlt4 : sigmaPE p4 e4 * (c + 3) < p4 ^ e4 * (c + 4) := by
        simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := c + 4) (by omega) (by omega) e4
      have hlt5 : sigmaPE p5 e5 * (c + 5) < p5 ^ e5 * (c + 6) := by
        simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := c + 6) (by omega) (by omega) e5
      have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt2 hlt3) (Nat.mul_lt_mul'' hlt4 hlt5)
      have hB_pos : 0 < B := by
        by_contra h0; have : B = 0 := by omega
        rw [this] at heq; simp at heq
      have h1' : (A * (c - 1) * (c + 1) * (c + 3) * (c + 5)) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) <
          (B * c * (c + 2) * (c + 4) * (c + 6)) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
        calc (A * (c - 1) * (c + 1) * (c + 3) * (c + 5)) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
            = (A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * ((c - 1) * (c + 1) * (c + 3) * (c + 5)) := by ring
          _ < (A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) * ((c - 1) * (c + 1) * (c + 3) * (c + 5)) :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
          _ = (B * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) *
              ((c - 1) * (c + 1) * (c + 3) * (c + 5)) := by rw [← heq]
          _ = B * (((sigmaPE p2 e2 * (c - 1)) * (sigmaPE p3 e3 * (c + 1))) *
              ((sigmaPE p4 e4 * (c + 3)) * (sigmaPE p5 e5 * (c + 5)))) := by ring
          _ < B * (((p2 ^ e2 * c) * (p3 ^ e3 * (c + 2))) *
              ((p4 ^ e4 * (c + 4)) * (p5 ^ e5 * (c + 6)))) :=
              Nat.mul_lt_mul_of_pos_left hprod hB_pos
          _ = (B * c * (c + 2) * (c + 4) * (c + 6)) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
      have := Nat.lt_of_mul_lt_mul_right h1'
      omega
    by_cases hhit : cur = p2
    · rcases hhit.symm with rfl
      have hcand : isCand p2 = true := prime_ge25_isCand hp2 hp2_25 hp2_odd
      have hcond : (isCand p2 && decide (S0 % p2 ≠ 0) && decide (s1 % p2 ≠ 0)) = true := by
        simp [hcand, hS0, hs1]
      rw [if_pos hcond, if_neg (hab_check p2 hp2.two_le le_rfl), Bool.and_eq_true] at hloop
      have he2_lt : e2 < 1 + 16 := by
        by_contra hge
        have h29 : 29 ≤ p2 := by
          simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at hcand; exact hcand.1.1
        have hbig := le_trans (pow_ge29_gt_limit h29) (Nat.pow_le_pow_right hp2.pos (by omega : 16 ≤ e2))
        have hA1 : 1 ≤ A := by
          by_contra h0
          have hA0 : A = 0 := by omega
          rw [hA0] at hBA; simp at hBA
        have hp3_1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow e3 p3 (by omega)
        have hp4_1 : 1 ≤ p4 ^ e4 := Nat.one_le_pow e4 p4 (by omega)
        have hp5_1 : 1 ≤ p5 ^ e5 := Nat.one_le_pow e5 p5 (by omega)
        have : limitN ≤ A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
          calc limitN ≤ p2 ^ e2 := hbig
            _ = 1 * p2 ^ e2 * 1 * 1 * 1 := by ring
            _ ≤ A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
        omega
      have hlim2 : A * p2 ^ e2 * (p2 + 2) * (p2 + 4) * (p2 + 6) < limitN := by
        have h3' : p2 + 2 ≤ p3 ^ e3 := le_trans hp23 (Nat.le_self_pow (by omega) p3)
        have h4' : p2 + 4 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h5' : p2 + 6 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
        calc A * p2 ^ e2 * (p2 + 2) * (p2 + 4) * (p2 + 6)
            ≤ A * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
          _ < limitN := hlim
      have hle2 : loopE2 16 p2 (p2 ^ 1) (sigmaPE p2 1) A B S0 p1 s1 = true := by
        rw [pow_one, show sigmaPE p2 1 = p2 + 1 by simp [sigmaPE]; omega]
        exact hloop.1
      exact loopE2_sound 16 1 p2 A B S0 p1 s1 e2 he2_lt he2 le_rfl hle2 hlim2 h3 h5 h1 hBA
    · have hnext : loopP2 fuel (cur + 2) pUb A B S0 p1 s1 = true := by
        split_ifs at hloop with hcand_c hab_c
        · exfalso
          simp only [Bool.and_eq_true] at hcand_c
          have hc := hcand_c.1.1
          simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hab_check cur (by omega) hle1 hab_c
        · exact (Bool.and_eq_true _ _ |>.mp hloop).2
        · exact hloop
      exact loopP2_sound fuel (cur + 2) pUb A B S0 p1 s1 p2 e2 p3 e3 p4 e4 p5 e5
        (by omega) hle2 (by omega) (by omega) hnext hp2 hp2_odd hp2_25 he2 hp23 he3 hp34 he4 hp45 he5
        hlim heq hS0 hs1 h3 h5 h1 hBA

private lemma loopE1_sound :
    ∀ (fuel k p1 M0 S0 e1 : ℕ),
      e1 < k + fuel → k ≤ e1 → 1 ≤ k →
      loopE1 fuel p1 (p1 ^ k) (sigmaPE p1 k) M0 S0 0 = true →
      M0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) < limitN →
      sigmaPE p1 e1 % 3 ≠ 0 → sigmaPE p1 e1 % 5 ≠ 0 →
      S0 * sigmaPE p1 e1 < M0 * p1 ^ e1 →
      checkD2 p1 (M0 * p1 ^ e1) (S0 * sigmaPE p1 e1) S0 (sigmaPE p1 e1) = true
  | 0, _, _, _, _, _, hlt, hle, _, _, _, _, _, _ => by omega
  | fuel + 1, k, p1, M0, S0, e1, hlt, hle, hk1, hloop, hlim, h3, h5, hBA => by
    have hp_pos : 1 ≤ p1 := by
      by_contra h0; have : p1 = 0 := by omega
      subst this; simp [show 0 ^ e1 = 0 from zero_pow (by omega)] at hBA
    have hlim_k : M0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) < limitN := by
      calc M0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)
          ≤ M0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) := by gcongr
        _ < limitN := hlim
    unfold loopE1 at hloop
    rw [if_pos hlim_k, Bool.and_eq_true] at hloop
    by_cases heq : e1 = k
    · subst heq
      have hcond : (decide (sigmaPE p1 e1 % 3 ≠ 0) && decide (sigmaPE p1 e1 % 5 ≠ 0) &&
          decide (S0 * sigmaPE p1 e1 < M0 * p1 ^ e1)) = true := by
        simp [h3, h5, hBA]
      have hcur := hloop.1; rw [if_pos hcond] at hcur; exact hcur
    · have hrec := hloop.2
      rw [show p1 ^ k * p1 = p1 ^ (k + 1) from (pow_succ p1 k).symm,
        show sigmaPE p1 k * p1 + 1 = sigmaPE p1 (k + 1) by rw [sigmaPE_succ_eq]; ring] at hrec
      exact loopE1_sound fuel (k + 1) p1 M0 S0 e1 (by omega) (by omega) (by omega) hrec hlim h3 h5 hBA

private lemma checkP1_sound {M0 S0 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hchk : checkP1 M0 S0 p1 = true)
    (hM0_lo : 492075 ≤ M0) (hS0_gt1 : 1 < S0)
    (hp1 : p1.Prime) (hp1_odd : Odd p1) (hp1_29 : 29 ≤ p1) (he1 : 1 ≤ e1)
    (hp2 : p2.Prime) (hp2_odd : Odd p2) (hp12 : p1 + 2 ≤ p2) (he2 : 1 ≤ e2)
    (hp3 : p3.Prime) (hp3_odd : Odd p3) (hp23 : p2 + 2 ≤ p3) (he3 : 1 ≤ e3)
    (hp4 : p4.Prime) (hp4_odd : Odd p4) (hp34 : p3 + 2 ≤ p4) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp45 : p4 + 2 ≤ p5) (he5 : 1 ≤ e5)
    (hlim : M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limitN)
    (heq : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 =
      M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1)
    (hdef1 : S0 * sigmaPE p1 e1 < M0 * p1 ^ e1)
    (hdef2 : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 < M0 * p1 ^ e1 * p2 ^ e2)
    (hdef3 : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 < M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hdef4 : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 <
      M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)
    (h3M : 3 ∣ M0) (h5M : 5 ∣ M0) :
    False := by
  set n := M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
  set sigH := S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5
  have hnd : ∀ d s : ℕ, 1 < d → d ∣ n → s ∣ sigH → s % d ≠ 0 := by
    intro d s hd hd_n hs_sig h0
    have hd_sig : d ∣ sigH := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hs_sig
    exact not_dvd_of_coprime_eq hd_n heq hd (Nat.mod_eq_zero_of_dvd hd_sig)
  have h3_n : 3 ∣ n := dvd_trans h3M (by dsimp [n]; exact ⟨p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩)
  have h5_n : 5 ∣ n := dvd_trans h5M (by dsimp [n]; exact ⟨p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩)
  have hp1_n : p1 ∣ n := dvd_trans (dvd_pow_self p1 (by omega : e1 ≠ 0)) (by dsimp [n]; exact ⟨M0 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩)
  have hp2_n : p2 ∣ n := dvd_trans (dvd_pow_self p2 (by omega : e2 ≠ 0)) (by dsimp [n]; exact ⟨M0 * p1 ^ e1 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩)
  have hp3_n : p3 ∣ n := dvd_trans (dvd_pow_self p3 (by omega : e3 ≠ 0)) (by dsimp [n]; exact ⟨M0 * p1 ^ e1 * p2 ^ e2 * p4 ^ e4 * p5 ^ e5, by ring⟩)
  have hp4_n : p4 ∣ n := dvd_trans (dvd_pow_self p4 (by omega : e4 ≠ 0)) (by dsimp [n]; exact ⟨M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p5 ^ e5, by ring⟩)
  have hp5_n : p5 ∣ n := dvd_trans (dvd_pow_self p5 (by omega : e5 ≠ 0)) (by dsimp [n]; exact ⟨M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩)
  have hS0_sig : S0 ∣ sigH := by dsimp [sigH]; exact ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
  have hs1_sig : sigmaPE p1 e1 ∣ sigH := by dsimp [sigH]; exact ⟨S0 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
  have hs2_sig : sigmaPE p2 e2 ∣ sigH := by dsimp [sigH]; exact ⟨S0 * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
  have hs3_sig : sigmaPE p3 e3 ∣ sigH := by dsimp [sigH]; exact ⟨S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
  have hs4_sig : sigmaPE p4 e4 ∣ sigH := by dsimp [sigH]; exact ⟨S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p5 e5, by ring⟩
  have hs5_sig : sigmaPE p5 e5 ∣ sigH := by dsimp [sigH]; exact ⟨S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by ring⟩
  have hS0_p1 : S0 % p1 ≠ 0 := hnd p1 S0 hp1.one_lt hp1_n hS0_sig
  dsimp only [checkP1] at hchk
  rw [if_neg hS0_p1] at hchk
  have he1_lt : e1 < 1 + 16 := by
    by_contra hge
    have hbig := le_trans (pow_ge29_gt_limit hp1_29) (Nat.pow_le_pow_right hp1.pos (by omega : 16 ≤ e1))
    have h2 : 1 ≤ p2 ^ e2 := pow_pos hp2.pos e2
    have h3 : 1 ≤ p3 ^ e3 := pow_pos hp3.pos e3
    have h4 : 1 ≤ p4 ^ e4 := pow_pos hp4.pos e4
    have h5 : 1 ≤ p5 ^ e5 := pow_pos hp5.pos e5
    have : limitN ≤ n := by
      calc limitN ≤ p1 ^ e1 := hbig
        _ = 1 * p1 ^ e1 * 1 * 1 * 1 * 1 := by ring
        _ ≤ M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr; omega
    omega
  have hlim1 : M0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) < limitN := by
    have h2 : p1 + 2 ≤ p2 ^ e2 := le_trans hp12 (Nat.le_self_pow (by omega) p2)
    have h3 : p1 + 4 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4 : p1 + 6 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5 : p1 + 8 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    calc M0 * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)
        ≤ M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
      _ < limitN := hlim
  have hchk' : loopE1 16 p1 (p1 ^ 1) (sigmaPE p1 1) M0 S0 0 = true := by
    rw [pow_one, show sigmaPE p1 1 = p1 + 1 by simp [sigmaPE]; omega]
    exact hchk
  have hd2 := loopE1_sound 16 1 p1 M0 S0 e1 he1_lt he1 le_rfl hchk' hlim1
    (hnd 3 _ (by decide) h3_n hs1_sig) (hnd 5 _ (by decide) h5_n hs1_sig) hdef1
  set A1 := M0 * p1 ^ e1
  set B1 := S0 * sigmaPE p1 e1
  have hp2_ab : p2 ≤ (4 * A1) / (A1 - B1) := by
    apply abundance_bernoulli_ub (rem := 4) (by decide) hp2.two_le hdef1
    have hlt2 := sigmaPE_mul_sub_lt_of_le (by omega) le_rfl e2 (p := p2)
    have hlt3 := sigmaPE_mul_sub_lt_of_le (b := p2) (by omega) (by omega) e3 (p := p3)
    have hlt4 := sigmaPE_mul_sub_lt_of_le (b := p2) (by omega) (by omega) e4 (p := p4)
    have hlt5 := sigmaPE_mul_sub_lt_of_le (b := p2) (by omega) (by omega) e5 (p := p5)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt2 hlt3) (Nat.mul_lt_mul'' hlt4 hlt5)
    have h1 : (A1 * (p2 - 1) ^ 4) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) <
        (B1 * p2 ^ 4) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      calc (A1 * (p2 - 1) ^ 4) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
          = (A1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) * ((p2 - 1) * (p2 - 1) * (p2 - 1) * (p2 - 1)) := by ring
        _ < (A1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) * ((p2 - 1) * (p2 - 1) * (p2 - 1) * (p2 - 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
        _ = (B1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) *
            ((p2 - 1) * (p2 - 1) * (p2 - 1) * (p2 - 1)) := by rw [← heq]
        _ = B1 * (((sigmaPE p2 e2 * (p2 - 1)) * (sigmaPE p3 e3 * (p2 - 1))) *
            ((sigmaPE p4 e4 * (p2 - 1)) * (sigmaPE p5 e5 * (p2 - 1)))) := by ring
        _ < B1 * (((p2 ^ e2 * p2) * (p3 ^ e3 * p2)) * ((p4 ^ e4 * p2) * (p5 ^ e5 * p2))) :=
            Nat.mul_lt_mul_of_pos_left hprod (Nat.mul_pos (by omega) (sigmaPE_pos p1 e1))
        _ = (B1 * p2 ^ 4) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  have hp2_sz : p2 ≤ 2900 := by
    by_contra hgt
    have h2' : 2901 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 2901 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 2901 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 2901 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hA1_lo : 492075 * 29 ≤ A1 := by
      have : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
      exact Nat.mul_le_mul hM0_lo this
    have hbig : limitN ≤ (492075 * 29) * 2901 * 2901 * 2901 * 2901 := by norm_num [limitN]
    have hle_n : (492075 * 29) * 2901 * 2901 * 2901 * 2901 ≤
        A1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by gcongr
    have hn_a1 : A1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = n := rfl
    omega
  have hp2_ub : p2 ≤ min ((4 * A1) / (A1 - B1)) 2900 := le_min hp2_ab hp2_sz
  dsimp only [checkD2] at hd2
  rw [if_neg (by omega : ¬ min ((4 * A1) / (A1 - B1)) 2900 < p1 + 2)] at hd2
  have hpar2 : (p2 - (p1 + 2)) % 2 = 0 := by rcases hp1_odd with ⟨k1, rfl⟩; rcases hp2_odd with ⟨k2, rfl⟩; omega
  have hd3 := loopP2_sound _ (p1 + 2) (min ((4 * A1) / (A1 - B1)) 2900) A1 B1 S0 p1 (sigmaPE p1 e1)
    p2 e2 p3 e3 p4 e4 p5 e5 hp12 hp2_ub hpar2 le_rfl hd2 hp2 hp2_odd (by omega) he2
    hp23 he3 hp34 he4 hp45 he5 hlim heq
    (hnd p2 S0 hp2.one_lt hp2_n hS0_sig) (hnd p2 _ hp2.one_lt hp2_n hs1_sig)
    (hnd 3 _ (by decide) h3_n hs2_sig) (hnd 5 _ (by decide) h5_n hs2_sig)
    (hnd p1 _ hp1.one_lt hp1_n hs2_sig) hdef2
  have hB2_gt1 : 1 < B1 * sigmaPE p2 e2 :=
    lt_of_lt_of_le hS0_gt1 (by
      dsimp [B1]
      exact le_trans (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p1 e1))
        (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 e2)))
  have hA2_lo : 492075 * 29 * 31 ≤ A1 * p2 ^ e2 := by
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    exact Nat.mul_le_mul (Nat.mul_le_mul hM0_lo h1') h2'
  exact checkD3_sound hd3 hdef2 hB2_gt1 hA2_lo hp2_odd hp3 hp3_odd (by omega) hp23 he3
    hp4 hp4_odd hp34 he4 hp5 hp5_odd hp45 he5
    (by simpa [n, A1, mul_assoc] using hlim) (by simpa [sigH, n, A1, B1, mul_assoc] using heq)
    (hnd p3 S0 hp3.one_lt hp3_n hS0_sig) (hnd p3 _ hp3.one_lt hp3_n hs1_sig) (hnd p3 _ hp3.one_lt hp3_n hs2_sig)
    (hnd 3 _ (by decide) h3_n hs3_sig) (hnd 5 _ (by decide) h5_n hs3_sig)
    (hnd p1 _ hp1.one_lt hp1_n hs3_sig) (hnd p2 _ hp2.one_lt hp2_n hs3_sig) hdef3
    (hnd p4 S0 hp4.one_lt hp4_n hS0_sig) (hnd p4 _ hp4.one_lt hp4_n hs1_sig)
    (hnd p4 _ hp4.one_lt hp4_n hs2_sig) (hnd p4 _ hp4.one_lt hp4_n hs3_sig)
    (hnd 3 _ (by decide) h3_n hs4_sig) (hnd 5 _ (by decide) h5_n hs4_sig)
    (hnd p1 _ hp1.one_lt hp1_n hs4_sig) (hnd p2 _ hp2.one_lt hp2_n hs4_sig) (hnd p3 _ hp3.one_lt hp3_n hs4_sig) hdef4
    (hnd p5 S0 hp5.one_lt hp5_n hS0_sig) (hnd p5 _ hp5.one_lt hp5_n hs1_sig)
    (hnd p5 _ hp5.one_lt hp5_n hs2_sig) (hnd p5 _ hp5.one_lt hp5_n hs3_sig) (hnd p5 _ hp5.one_lt hp5_n hs4_sig)
    (hnd 3 _ (by decide) h3_n hs5_sig) (hnd 5 _ (by decide) h5_n hs5_sig)
    (hnd p1 _ hp1.one_lt hp1_n hs5_sig) (hnd p2 _ hp2.one_lt hp2_n hs5_sig)
    (hnd p3 _ hp3.one_lt hp3_n hs5_sig) (hnd p4 _ hp4.one_lt hp4_n hs5_sig)

/- ### Part 5: Unpacking and main proof (`a = 1` and `a ≥ 2`) -/

private lemma unpack_xs {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 9, true), (5, 1, false)] xs) :
    ∃ a, 1 ≤ a ∧ xs = [(3, 9), (5, a)] := by
  cases h with
  | cons h1 t1 => cases t1 with
    | cons h2 t2 => cases t2 with
      | nil =>
        rcases h1 with ⟨_, h1p, _, h1e⟩
        rcases h2 with ⟨_, h2p, h2le, _⟩
        refine ⟨_, h2le, ?_⟩
        simp only [List.cons.injEq, Prod.ext_iff, and_true]
        exact ⟨⟨h1p.symm, (h1e rfl).symm⟩, h2p.symm⟩

private lemma unpack_ys {ys : List (ℕ × ℕ)}
    (hfold : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 25)
    (hlen : ys.length = 5) :
    ∃ p1 e1 p2 e2 p3 e3 p4 e4 p5 e5,
      ys = [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)] ∧
      25 ≤ p1 ∧ p1.Prime ∧ Odd p1 ∧ 1 ≤ e1 ∧
      p1 + 2 ≤ p2 ∧ p2.Prime ∧ Odd p2 ∧ 1 ≤ e2 ∧
      p2 + 2 ≤ p3 ∧ p3.Prime ∧ Odd p3 ∧ 1 ≤ e3 ∧
      p3 + 2 ≤ p4 ∧ p4.Prime ∧ Odd p4 ∧ 1 ≤ e4 ∧
      p4 + 2 ≤ p5 ∧ p5.Prime ∧ Odd p5 ∧ 1 ≤ e5 := by
  match ys with
  | [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)] =>
    simp only [List.foldr] at hfold
    rcases hfold with ⟨h1c, _, h1p, h1o, h1e, h2c, _, h2p, h2o, h2e,
      h3c, _, h3p, h3o, h3e, h4c, _, h4p, h4o, h4e, h5c, _, h5p, h5o, h5e, _⟩
    exact ⟨p1, e1, p2, e2, p3, e3, p4, e4, p5, e5, rfl,
      h1c, h1p, h1o, h1e, h2c, h2p, h2o, h2e, h3c, h3p, h3o, h3e,
      h4c, h4p, h4o, h4e, h5c, h5p, h5o, h5e⟩

private lemma prime_not_dvd_of_lt {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    ¬ p ∣ q := fun hd => by
  have := Nat.le_of_dvd hq.pos hd; omega

private lemma not_dvd_3_5_p1 {p1 q : ℕ} (hp1 : p1.Prime) (hq : q.Prime) (hq_gt : p1 < q) (hp1_gt : 5 < p1) :
    ∀ d ∈ (3 ^ 9 * 5 * p1 ^ 1).properDivisors, ¬ q ∣ d := by
  intro d hd hqd
  have hd_dvd : d ∣ 3 ^ 9 * 5 * p1 := by simpa using (Nat.mem_properDivisors.mp hd).1
  have hqm : q ∣ 3 ^ 9 * 5 * p1 := dvd_trans hqd hd_dvd
  rcases hq.dvd_mul.mp hqm with h35 | hp1d
  · rcases hq.dvd_mul.mp h35 with h3 | h5
    · exact prime_not_dvd_of_lt hq (by decide) (by omega) (hq.dvd_of_dvd_pow h3)
    · exact prime_not_dvd_of_lt hq (by decide) (by omega) h5
  · exact prime_not_dvd_of_lt hq hp1 hq_gt hp1d

private lemma not_dvd_mul_pow {A : Finset ℕ} {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q)
    (hA : ∀ d ∈ A, ¬ q ∣ d) {B : Finset ℕ}
    (hB : ∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ e, d = x * p ^ j) :
    ∀ d ∈ B, ¬ q ∣ d := by
  intro d hd hqd
  obtain ⟨x, hx, j, _, rfl⟩ := hB d hd
  rcases hq.dvd_mul.mp hqd with hqx | hqp
  · exact hA x hx hqx
  · exact prime_not_dvd_of_lt hq hp hlt (hq.dvd_of_dvd_pow hqp)

private lemma main_case_a1 {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 n Delta : ℕ}
    (hp1_29 : 29 ≤ p1) (hp1 : p1.Prime) (hp1_odd : Odd p1) (he1 : 1 ≤ e1)
    (hp12 : p1 + 2 ≤ p2) (hp2 : p2.Prime) (he2 : 1 ≤ e2)
    (hp23 : p2 + 2 ≤ p3) (hp3 : p3.Prime) (he3 : 1 ≤ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hp45 : p4 + 2 ≤ p5) (hp5 : p5.Prime) (he5 : 1 ≤ e5)
    (hn_eq : n = 3 ^ 9 * 5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hn_lt : n < 10 ^ 21) (hn_pos : 0 < n)
    (hsigma_n : ∑ d ∈ n.divisors, d =
      29524 * sigmaPE 5 1 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d) (hNP : ¬ n.Pseudoperfect)
    (hDelta_def : Delta = (∑ d ∈ n.divisors, d) - 2 * n)
    (hDelta_pos : 0 < Delta) (hDelta_mod4 : Delta % 4 = 2) (hDelta_lt_half : 2 * Delta < n)
    (hab_five : ∀ (b : ℕ), 2 ≤ b → b ≤ p1 →
      2 * (3 ^ 9 * 5 ^ 1) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7)) <
        (29524 * sigmaPE 5 1) * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) :
    False := by
  have hp1_lt45 : p1 < 45 := by
    by_contra hge
    have h := hab_five 45 (by decide) (by omega)
    have hnum : (29524 * sigmaPE 5 1) * (45 * 47 * 49 * 51 * 53) ≤
        2 * (3 ^ 9 * 5 ^ 1) * (44 * 46 * 48 * 50 * 52) := by decide
    omega
  have hp1_cases : p1 = 29 ∨ p1 = 31 ∨ p1 = 37 ∨ p1 = 41 ∨ p1 = 43 := by
    rcases hp1_odd with ⟨k, hk⟩
    have hrange : p1 = 29 ∨ p1 = 31 ∨ p1 = 33 ∨ p1 = 35 ∨ p1 = 37 ∨ p1 = 39 ∨ p1 = 41 ∨ p1 = 43 := by omega
    rcases hrange with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp1 (by decide)
    · exact absurd hp1 (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hp1 (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  -- Lift (3^9 * 5 * p1^1) -> (3^9 * 5 * p1^e1) uniformly for p1 ∈ {29, 31, 37, 41, 43}
  set M1 := (3 ^ 9 * 5) * p1 ^ e1
  have hM1_lift :
      2460285 ≤ ∑ d ∈ M1.properDivisors, d ∧
      4 * M1 ≤ 5 * ∑ d ∈ M1.properDivisors, d ∧
      (∀ t, 80 ≤ t → t ≤ (∑ d ∈ M1.properDivisors, d) - 80 →
        ∃ T ⊆ M1.properDivisors, ∑ d ∈ T, d = t) ∧
      (∀ k ≤ 80,
        (∃ T ⊆ M1.properDivisors, ∑ d ∈ T, d = k) ∨
        (∃ T ⊆ M1.properDivisors, ∑ d ∈ T, d = k + 1)) ∧
      (∀ t ∈ ([6, 18, 30, 42, 54, 66, 78] : List ℕ), ∃ T ⊆ M1.properDivisors, ∑ d ∈ T, d = t) := by
    have hndvd_p1 : ¬ p1 ∣ 3 ^ 9 * 5 := by
      intro hd
      rcases hp1.dvd_mul.mp hd with h3 | h5
      · exact prime_not_dvd_of_lt hp1 (by decide) (by omega) (hp1.dvd_of_dvd_pow h3)
      · exact prime_not_dvd_of_lt hp1 (by decide) (by omega) h5
    have hbase_all :
        2460285 ≤ ∑ d ∈ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, d ∧
        4 * ((3 ^ 9 * 5) * p1 ^ 1) ≤ 5 * ∑ d ∈ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, d ∧
        (∀ r < p1, ∃ x ≤ 120, x % p1 = r ∧ ∃ T ⊆ (3 ^ 9 * 5).divisors, ∑ d ∈ T, d = x) ∧
        (∀ t, 80 ≤ t → t ≤ (∑ d ∈ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, d) - 80 →
          ∃ T ⊆ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, ∑ d ∈ T, d = t) ∧
        (∀ k ≤ 80,
          (∃ T ⊆ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, ∑ d ∈ T, d = k) ∨
          (∃ T ⊆ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, ∑ d ∈ T, d = k + 1)) ∧
        (∀ t ∈ ([6, 18, 30, 42, 54, 66, 78] : List ℕ),
          ∃ T ⊆ ((3 ^ 9 * 5) * p1 ^ 1).properDivisors, ∑ d ∈ T, d = t) := by
      rcases hp1_cases with rfl | rfl | rfl | rfl | rfl
      · have hsp : ∑ d ∈ (98415 * 29 : ℕ).properDivisors, d = 2460285 := by
          rw [sum_properDivisors_39_5_p (by decide) (by decide)]
        obtain ⟨h1, h2, h3⟩ := extract_base_cert hsp cert_base_29
        have hres := extract_res_cover (by decide : 0 < 3 ^ 9 * 5) cert_res_29
        have heqM : (3 ^ 9 * 5) * 29 ^ 1 = 98415 * 29 := by norm_num
        rw [heqM]; exact ⟨by omega, by omega, hres, h1, h2, h3⟩
      · have hsp : ∑ d ∈ (98415 * 31 : ℕ).properDivisors, d = 2617743 := by
          rw [sum_properDivisors_39_5_p (by decide) (by decide)]
        obtain ⟨h1, h2, h3⟩ := extract_base_cert hsp cert_base_31
        have hres := extract_res_cover (by decide : 0 < 3 ^ 9 * 5) cert_res_31
        have heqM : (3 ^ 9 * 5) * 31 ^ 1 = 98415 * 31 := by norm_num
        rw [heqM]; exact ⟨by omega, by omega, hres, h1, h2, h3⟩
      · have hsp : ∑ d ∈ (98415 * 37 : ℕ).properDivisors, d = 3090117 := by
          rw [sum_properDivisors_39_5_p (by decide) (by decide)]
        obtain ⟨h1, h2, h3⟩ := extract_base_cert hsp cert_base_37
        have hres := extract_res_cover (by decide : 0 < 3 ^ 9 * 5) cert_res_37
        have heqM : (3 ^ 9 * 5) * 37 ^ 1 = 98415 * 37 := by norm_num
        rw [heqM]; exact ⟨by omega, by omega, hres, h1, h2, h3⟩
      · have hsp : ∑ d ∈ (98415 * 41 : ℕ).properDivisors, d = 3405033 := by
          rw [sum_properDivisors_39_5_p (by decide) (by decide)]
        obtain ⟨h1, h2, h3⟩ := extract_base_cert hsp cert_base_41
        have hres := extract_res_cover (by decide : 0 < 3 ^ 9 * 5) cert_res_41
        have heqM : (3 ^ 9 * 5) * 41 ^ 1 = 98415 * 41 := by norm_num
        rw [heqM]; exact ⟨by omega, by omega, hres, h1, h2, h3⟩
      · have hsp : ∑ d ∈ (98415 * 43 : ℕ).properDivisors, d = 3562491 := by
          rw [sum_properDivisors_39_5_p (by decide) (by decide)]
        obtain ⟨h1, h2, h3⟩ := extract_base_cert hsp cert_base_43
        have hres := extract_res_cover (by decide : 0 < 3 ^ 9 * 5) cert_res_43
        have heqM : (3 ^ 9 * 5) * 43 ^ 1 = 98415 * 43 := by norm_num
        rw [heqM]; exact ⟨by omega, by omega, hres, h1, h2, h3⟩
    obtain ⟨hS_ge, hrat0, hres, hcov0, hpre0, htarg0⟩ := hbase_all
    have he1_eq : e1 = 1 + (e1 - 1) := by omega
    have hlift := properDivisors_prime_pow_lift (M := 3 ^ 9 * 5) (p := p1) (b := 1) (L := 80) (Rmax := 120)
      (by decide) hp1 hndvd_p1 hres hcov0 hpre0 (by omega)
      (by rw [sum_divisors_39_5]; omega) hrat0 (e1 - 1)
    rw [← he1_eq] at hlift
    obtain ⟨hsub, hS_le, hrat1, hcov1⟩ := hlift
    refine ⟨le_trans hS_ge hS_le, hrat1, hcov1, ?_, ?_⟩
    · intro k hk
      rcases hpre0 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
      · exact Or.inl ⟨T, Subset.trans hT hsub, hs⟩
      · exact Or.inr ⟨T, Subset.trans hT hsub, hs⟩
    · intro t ht
      obtain ⟨T, hT, hs⟩ := htarg0 t ht
      exact ⟨T, Subset.trans hT hsub, hs⟩
  obtain ⟨hS1_ge, hrat1, hcov1, hpre1, htarg1⟩ := hM1_lift
  have hM1_ndvd : ∀ q : ℕ, q.Prime → p1 < q → ∀ d ∈ M1.properDivisors, ¬ q ∣ d := by
    intro q hq hq_gt d hd hqd
    have hd_dvd : d ∣ (3 ^ 9 * 5) * p1 ^ e1 := (Nat.mem_properDivisors.mp hd).1
    have hqm := dvd_trans hqd hd_dvd
    rcases hq.dvd_mul.mp hqm with h35 | hp1d
    · rcases hq.dvd_mul.mp h35 with h3 | h5
      · exact prime_not_dvd_of_lt hq (by decide) (by omega) (hq.dvd_of_dvd_pow h3)
      · exact prime_not_dvd_of_lt hq (by decide) (by omega) h5
    · exact prime_not_dvd_of_lt hq hp1 hq_gt (hq.dvd_of_dvd_pow hp1d)
  -- Size bounds on p2, p3, p4, p5
  have hp2_ub : p2 ≤ 5000 := by
    by_contra hgt
    have h2' : 5001 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 5001 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 5001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 5001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have hbig : 10 ^ 21 ≤ 3 ^ 9 * 5 * 29 * 5001 * 5001 * 5001 * 5001 := by norm_num
    have hle_n : 3 ^ 9 * 5 * 29 * 5001 * 5001 * 5001 * 5001 ≤ n := by
      rw [hn_eq, pow_one]; gcongr
    omega
  obtain ⟨B2, hsub12, hB2_el, hB2_sum, hB2_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := M1.properDivisors) (L := 80) (p := p2)
      hp2.two_le (hM1_ndvd p2 hp2 (by omega)) (by omega) hcov1 hpre1 e2
  have hB2_ge : 2460285 * 32 ≤ ∑ d ∈ B2, d := by
    rw [hB2_sum]
    exact Nat.mul_le_mul hS1_ge (le_trans (by omega) (sigmaPE_ge_add_one he2))
  have hpre2 : ∀ k ≤ 80, (∃ T ⊆ B2, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B2, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre1 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub12, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub12, hs⟩
  have hp3_ub : p3 ≤ 25000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 25001 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 25001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 25001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 3 ^ 9 * 5 * 29 * 31 * 25001 * 25001 * 25001 := by norm_num
    have hle_n : 3 ^ 9 * 5 * 29 * 31 * 25001 * 25001 * 25001 ≤ n := by
      rw [hn_eq, pow_one]; gcongr
    omega
  have hB2_ndvd : ∀ q : ℕ, q.Prime → p2 < q → ∀ d ∈ B2, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp2 hq_gt (hM1_ndvd q hq (by omega)) hB2_el
  rw [← hB2_sum] at hB2_cov
  obtain ⟨B3, hsub23, hB3_el, hB3_sum, hB3_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B2) (L := 80) (p := p3)
      hp3.two_le (hB2_ndvd p3 hp3 (by omega)) (by omega) hB2_cov hpre2 e3
  have hB3_ge : 2460285 * 32 * 34 ≤ ∑ d ∈ B3, d := by
    rw [hB3_sum]
    exact Nat.mul_le_mul hB2_ge (le_trans (by omega) (sigmaPE_ge_add_one he3))
  have hpre3 : ∀ k ≤ 80, (∃ T ⊆ B3, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B3, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre2 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub23, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub23, hs⟩
  have hp4_ub : p4 ≤ 600000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 33 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 600001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 600001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 3 ^ 9 * 5 * 29 * 31 * 33 * 600001 * 600001 := by norm_num
    have hle_n : 3 ^ 9 * 5 * 29 * 31 * 33 * 600001 * 600001 ≤ n := by
      rw [hn_eq, pow_one]; gcongr
    omega
  have hB3_ndvd : ∀ q : ℕ, q.Prime → p3 < q → ∀ d ∈ B3, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp3 hq_gt (hB2_ndvd q hq (by omega)) hB3_el
  rw [← hB3_sum] at hB3_cov
  obtain ⟨B4, hsub34, hB4_el, hB4_sum, hB4_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B3) (L := 80) (p := p4)
      hp4.two_le (hB3_ndvd p4 hp4 (by omega)) (by omega) hB3_cov hpre3 e4
  have hB4_ge : 2460285 * 32 * 34 * 36 ≤ ∑ d ∈ B4, d := by
    rw [hB4_sum]
    exact Nat.mul_le_mul hB3_ge (le_trans (by omega) (sigmaPE_ge_add_one he4))
  have hpre4 : ∀ k ≤ 80, (∃ T ⊆ B4, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B4, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre3 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub34, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub34, hs⟩
  have hp5_ub : p5 ≤ 9800000000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 33 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 35 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 9800000001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 3 ^ 9 * 5 * 29 * 31 * 33 * 35 * 9800000001 := by norm_num
    have hle_n : 3 ^ 9 * 5 * 29 * 31 * 33 * 35 * 9800000001 ≤ n := by
      rw [hn_eq, pow_one]; gcongr
    omega
  have hB4_ndvd : ∀ q : ℕ, q.Prime → p4 < q → ∀ d ∈ B4, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp4 hq_gt (hB3_ndvd q hq (by omega)) hB4_el
  rw [← hB4_sum] at hB4_cov
  obtain ⟨B5, hsub45, hB5_el, hB5_sum, hB5_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B4) (L := 80) (p := p5)
      hp5.two_le (hB4_ndvd p5 hp5 (by omega)) (by omega) hB4_cov hpre4 e5
  rw [← hB5_sum] at hB5_cov
  have hB5_sub : B5 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨w4, hw4, j5, hj5, rfl⟩ := hB5_el d hd
    obtain ⟨w3, hw3, j4, hj4, rfl⟩ := hB4_el w4 hw4
    obtain ⟨w2, hw2, j3, hj3, rfl⟩ := hB3_el w3 hw3
    obtain ⟨x, hx, j2, hj2, rfl⟩ := hB2_el w2 hw2
    obtain ⟨hx_dvd, hx_lt⟩ := Nat.mem_properDivisors.mp hx
    have hQ_dvd : p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5 ∣ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow p2 hj2) (Nat.pow_dvd_pow p3 hj3))
        (Nat.pow_dvd_pow p4 hj4)) (Nat.pow_dvd_pow p5 hj5)
    have hQ_pos : 0 < p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp2.pos e2) (pow_pos hp3.pos e3))
        (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
    have hQ_le := Nat.le_of_dvd hQ_pos hQ_dvd
    have hn_split : n = M1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      rw [hn_eq]; dsimp [M1]; ring
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [hn_split]
      calc x * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5
          = x * (p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5) := by ring
        _ ∣ M1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := mul_dvd_mul hx_dvd hQ_dvd
    · rw [hn_split]
      calc x * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5
          = x * (p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5) := by ring
        _ ≤ x * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul_left x hQ_le
        _ < M1 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_lt_mul_of_pos_right hx_lt hQ_pos
  have hM1_sub : M1.properDivisors ⊆ n.properDivisors :=
    Subset.trans hsub12 (Subset.trans hsub23 (Subset.trans hsub34 (Subset.trans hsub45 hB5_sub)))
  have hB5_rat : 4 * n ≤ 5 * ∑ d ∈ B5, d := by
    have hsum_eq : ∑ d ∈ B5, d =
        (∑ d ∈ M1.properDivisors, d) * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by
      rw [hB5_sum, hB4_sum, hB3_sum, hB2_sum]
    rw [hsum_eq, hn_eq]
    have h2 := sigmaPE_ge_pow p2 e2
    have h3 := sigmaPE_ge_pow p3 e3
    have h4 := sigmaPE_ge_pow p4 e4
    have h5 := sigmaPE_ge_pow p5 e5
    calc 4 * (3 ^ 9 * 5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
        = (4 * M1) * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by dsimp [M1]; ring
      _ ≤ (5 * ∑ d ∈ M1.properDivisors, d) * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by gcongr
      _ = 5 * ((∑ d ∈ M1.properDivisors, d) * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) := by ring
  have hn_big : 1000 ≤ n := by
    rw [hn_eq]
    have h1' : 1 ≤ 5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3))
        (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
    calc 1000 ≤ 3 ^ 9 * 1 := by norm_num
      _ ≤ 3 ^ 9 * (5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul_left _ h1'
      _ = 3 ^ 9 * 5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
  have hDelta_hi : Delta ≤ (∑ d ∈ B5, d) - 80 := by omega
  by_cases hD80 : 80 ≤ Delta
  · obtain ⟨T, hT, hs⟩ := hB5_cov Delta hD80 hDelta_hi
    rw [hDelta_def] at hs
    exact hNP (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hB5_sub) hs)
  · -- For a = 1, 3 ∣ sigmaPE 5 1 = 6 and 3 ∣ n, so 3 ∣ Delta, hence Delta % 12 = 6!
    have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsigma_n]
      have h6 : sigmaPE 5 1 = 3 * 2 := by decide
      rw [h6]
      exact ⟨29524 * 2 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
    have h3_2n : 3 ∣ 2 * n := by
      rw [hn_eq]
      exact ⟨2 * 3 ^ 8 * 5 ^ 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩
    have h3_D : 3 ∣ Delta := by rw [hDelta_def]; exact Nat.dvd_sub h3_sig h3_2n
    rcases h3_D with ⟨k, hk⟩
    have hmem : Delta ∈ ([6, 18, 30, 42, 54, 66, 78] : List ℕ) := by
      have hcases : Delta = 6 ∨ Delta = 18 ∨ Delta = 30 ∨ Delta = 42 ∨ Delta = 54 ∨ Delta = 66 ∨ Delta = 78 := by omega
      rcases hcases with h | h | h | h | h | h | h <;> simp [h]
    obtain ⟨T, hT, hs⟩ := htarg1 Delta hmem
    rw [hDelta_def] at hs
    exact hNP (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hM1_sub) hs)

private lemma mem_p1List_of_coprime :
    ∀ x ∈ List.range 75, 29 ≤ x → x % 2 = 1 → x % 3 ≠ 0 → x % 5 ≠ 0 → x % 7 ≠ 0 → x ∈ p1List := by
  decide

private lemma kill_inv_filter {M S Q inv : ℕ}
    (hdvd : S ∣ M * Q + 1) (hinv : (M * inv) % S = 1)
    (hlt : Q + inv < S) (hinv_pos : 0 < inv) : False := by
  have hmod0 : (M * Q + 1) % S = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 : (inv * (M * Q + 1)) % S = 0 := by rw [Nat.mul_mod, hmod0, mul_zero, Nat.zero_mod]
  have h2 : (inv * (M * Q + 1)) % S = (Q + inv) % S := by
    have hsplit : inv * (M * Q + 1) = (M * inv) * Q + inv := by ring
    rw [hsplit, Nat.add_mod, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, ← Nat.add_mod]
  rw [h2, Nat.mod_eq_of_lt hlt] at h1
  omega

private lemma val_M0_2 : 3 ^ 9 * 5 ^ 2 = 492075 := by norm_num
private lemma val_M0_4 : 3 ^ 9 * 5 ^ 4 = 12301875 := by norm_num
private lemma val_M0_6 : 3 ^ 9 * 5 ^ 6 = 307546875 := by norm_num
private lemma val_M0_8 : 3 ^ 9 * 5 ^ 8 = 7688671875 := by norm_num
private lemma val_M0_10 : 3 ^ 9 * 5 ^ 10 = 192216796875 := by norm_num
private lemma val_M0_12 : 3 ^ 9 * 5 ^ 12 = 4805419921875 := by norm_num
private lemma val_S0_2 : 14762 * sigmaPE 5 2 = 457622 := by norm_num [sigmaPE]
private lemma val_S0_4 : 14762 * sigmaPE 5 4 = 11529122 := by norm_num [sigmaPE]
private lemma val_S0_6 : 14762 * sigmaPE 5 6 = 288316622 := by norm_num [sigmaPE]
private lemma val_S0_8 : 14762 * sigmaPE 5 8 = 7208004122 := by norm_num [sigmaPE]
private lemma val_S0_10 : 14762 * sigmaPE 5 10 = 180200191622 := by norm_num [sigmaPE]
private lemma val_S0_12 : 14762 * sigmaPE 5 12 = 4505004879122 := by norm_num [sigmaPE]

private lemma delta2_prefix_defs {a p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 n : ℕ}
    (hp1_29 : 29 ≤ p1) (hp1 : p1.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp2 : p2.Prime) (he2 : 1 ≤ e2)
    (hp23 : p2 + 2 ≤ p3) (hp3 : p3.Prime) (he3 : 1 ≤ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4 : p4.Prime) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (he5 : 1 ≤ e5)
    (hn_eq : n = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hn_pos : 0 < n)
    (hPrimDef : ∀ d ∈ n.properDivisors, d.Deficient) :
    let M0 := 3 ^ 9 * 5 ^ a
    let S0 := 14762 * sigmaPE 5 a
    S0 * sigmaPE p1 e1 < M0 * p1 ^ e1 ∧
    S0 * sigmaPE p1 e1 * sigmaPE p2 e2 < M0 * p1 ^ e1 * p2 ^ e2 ∧
    S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 < M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 ∧
    S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 <
      M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
  dsimp only
  set M0 := 3 ^ 9 * 5 ^ a
  set S0 := 14762 * sigmaPE 5 a
  have hdef_prefix : ∀ d, d ∣ n → d < n → ∑ x ∈ d.divisors, x < 2 * d := by
    intro d hd_dvd hd_lt
    have hdef := hPrimDef d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      rw [← Nat.insert_self_properDivisors hd_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [Nat.Deficient] at hdef
    omega
  have hM0_pos : 0 < 3 ^ 9 * 5 ^ a := Nat.mul_pos (by decide) (pow_pos (by decide) a)
  have h39 : sigmaPE 3 9 = 29524 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · set d1 := M0 * p1 ^ e1
    have hd1_dvd : d1 ∣ n := by rw [hn_eq]; dsimp [d1, M0]; exact ⟨p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩
    have hd1_lt : d1 < n := by
      rw [hn_eq]; dsimp [d1, M0]
      have hgt : 1 < p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
        have h2' : 2 ≤ p2 ^ e2 := le_trans hp2.two_le (Nat.le_self_pow (by omega) p2)
        have h35 : 1 ≤ p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hp3.pos e3) (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
        calc 1 < 2 * 1 := by decide
          _ ≤ p2 ^ e2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul h2' h35
          _ = p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
      calc 3 ^ 9 * 5 ^ a * p1 ^ e1 = (3 ^ 9 * 5 ^ a * p1 ^ e1) * 1 := by ring
        _ < (3 ^ 9 * 5 ^ a * p1 ^ e1) * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :=
            Nat.mul_lt_mul_of_pos_left hgt (Nat.mul_pos hM0_pos (pow_pos hp1.pos e1))
        _ = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
    have hsd1 : ∑ x ∈ d1.divisors, x = 2 * (S0 * sigmaPE p1 e1) := by
      have h1 := sum_divisors_eq_prod_sigmaPE [(3, 9), (5, a), (p1, e1)]
        (by simp [hp1, show Nat.Prime 3 by decide, show Nat.Prime 5 by decide])
        (by simp; omega)
      have hd1_eq : 3 ^ 9 * (5 ^ a * p1 ^ e1) = d1 := by dsimp [d1, M0]; ring
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, h39, hd1_eq] at h1
      rw [h1]; dsimp [S0]; ring
    have := hdef_prefix d1 hd1_dvd hd1_lt; omega
  · set d2 := M0 * p1 ^ e1 * p2 ^ e2
    have hd2_dvd : d2 ∣ n := by rw [hn_eq]; dsimp [d2, M0]; exact ⟨p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩
    have hd2_lt : d2 < n := by
      rw [hn_eq]; dsimp [d2, M0]
      have hgt : 1 < p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
        have h3' : 2 ≤ p3 ^ e3 := le_trans hp3.two_le (Nat.le_self_pow (by omega) p3)
        have h45 : 1 ≤ p4 ^ e4 * p5 ^ e5 := Nat.mul_pos (pow_pos hp4.pos e4) (pow_pos hp5.pos e5)
        calc 1 < 2 * 1 := by decide
          _ ≤ p3 ^ e3 * (p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul h3' h45
          _ = p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
      calc 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 = (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2) * 1 := by ring
        _ < (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2) * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :=
            Nat.mul_lt_mul_of_pos_left hgt
              (Nat.mul_pos (Nat.mul_pos hM0_pos (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2))
        _ = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
    have hsd2 : ∑ x ∈ d2.divisors, x = 2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2) := by
      have h1 := sum_divisors_eq_prod_sigmaPE [(3, 9), (5, a), (p1, e1), (p2, e2)]
        (by simp [hp1, hp2, show Nat.Prime 3 by decide, show Nat.Prime 5 by decide])
        (by simp; omega)
      have hd2_eq : 3 ^ 9 * (5 ^ a * (p1 ^ e1 * p2 ^ e2)) = d2 := by dsimp [d2, M0]; ring
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, h39, hd2_eq] at h1
      rw [h1]; dsimp [S0]; ring
    have := hdef_prefix d2 hd2_dvd hd2_lt; omega
  · set d3 := M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
    have hd3_dvd : d3 ∣ n := by rw [hn_eq]; dsimp [d3, M0]; exact ⟨p4 ^ e4 * p5 ^ e5, by ring⟩
    have hd3_lt : d3 < n := by
      rw [hn_eq]; dsimp [d3, M0]
      have hgt : 1 < p4 ^ e4 * p5 ^ e5 := by
        have h4' : 2 ≤ p4 ^ e4 := le_trans hp4.two_le (Nat.le_self_pow (by omega) p4)
        have h5' : 1 ≤ p5 ^ e5 := pow_pos hp5.pos e5
        calc 1 < 2 * 1 := by decide
          _ ≤ p4 ^ e4 * p5 ^ e5 := Nat.mul_le_mul h4' h5'
      calc 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 =
          (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * 1 := by ring
        _ < (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (p4 ^ e4 * p5 ^ e5) :=
            Nat.mul_lt_mul_of_pos_left hgt
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0_pos (pow_pos hp1.pos e1))
                (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3))
        _ = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
    have hsd3 : ∑ x ∈ d3.divisors, x = 2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) := by
      have h1 := sum_divisors_eq_prod_sigmaPE [(3, 9), (5, a), (p1, e1), (p2, e2), (p3, e3)]
        (by simp [hp1, hp2, hp3, show Nat.Prime 3 by decide, show Nat.Prime 5 by decide])
        (by simp; omega)
      have hd3_eq : 3 ^ 9 * (5 ^ a * (p1 ^ e1 * (p2 ^ e2 * p3 ^ e3))) = d3 := by dsimp [d3, M0]; ring
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, h39, hd3_eq] at h1
      rw [h1]; dsimp [S0]; ring
    have := hdef_prefix d3 hd3_dvd hd3_lt; omega
  · set d4 := M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
    have hd4_dvd : d4 ∣ n := by rw [hn_eq]; dsimp [d4, M0]; exact ⟨p5 ^ e5, by ring⟩
    have hd4_lt : d4 < n := by
      rw [hn_eq]; dsimp [d4, M0]
      have hgt : 1 < p5 ^ e5 := lt_of_lt_of_le hp5.one_lt (Nat.le_self_pow (by omega) p5)
      calc 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 =
          (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * 1 := by ring
        _ < (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * p5 ^ e5 :=
            Nat.mul_lt_mul_of_pos_left hgt
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM0_pos (pow_pos hp1.pos e1))
                (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3)) (pow_pos hp4.pos e4))
        _ = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
    have hsd4 : ∑ x ∈ d4.divisors, x =
        2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) := by
      have h1 := sum_divisors_eq_prod_sigmaPE [(3, 9), (5, a), (p1, e1), (p2, e2), (p3, e3), (p4, e4)]
        (by simp [hp1, hp2, hp3, hp4, show Nat.Prime 3 by decide, show Nat.Prime 5 by decide])
        (by simp; omega)
      have hd4_eq : 3 ^ 9 * (5 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * p4 ^ e4)))) = d4 := by
        dsimp [d4, M0]; ring
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, h39, hd4_eq] at h1
      rw [h1]; dsimp [S0]; ring
    have := hdef_prefix d4 hd4_dvd hd4_lt; omega

private lemma main_case_a2_delta2 {a p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 n : ℕ}
    (ha2 : 2 ≤ a)
    (hp1_29 : 29 ≤ p1) (hp1_lt75 : p1 < 75) (hp1 : p1.Prime) (hp1_odd : Odd p1) (he1 : 1 ≤ e1)
    (hp12 : p1 + 2 ≤ p2) (hp2 : p2.Prime) (hp2_odd : Odd p2) (he2 : 1 ≤ e2)
    (hp23 : p2 + 2 ≤ p3) (hp3 : p3.Prime) (hp3_odd : Odd p3) (he3 : 1 ≤ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4 : p4.Prime) (hp4_odd : Odd p4) (he4 : 1 ≤ e4)
    (hp45 : p4 + 2 ≤ p5) (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 1 ≤ e5)
    (hn_eq : n = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hn_lt : n < 10 ^ 21) (hn_pos : 0 < n)
    (hsigma_n : ∑ d ∈ n.divisors, d =
      29524 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5)
    (hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + 2)
    (hPrimDef : ∀ d ∈ n.properDivisors, d.Deficient) :
    False := by
  set M0 := 3 ^ 9 * 5 ^ a
  -- a must be even (otherwise 3 | sigmaPE 5 a | sigma(n) and 3 | n => 3 | 2)
  have ha_even : Even a := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsigma_n]
      obtain ⟨m, hm⟩ := sigmaPE_five_odd_dvd_three k
      rw [hm]
      exact ⟨29524 * m * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
    have h3_2n : 3 ∣ 2 * n := by
      rw [hn_eq]
      exact ⟨2 * 3 ^ 8 * 5 ^ (2 * k + 1) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, by ring⟩
    have h3_2 : 3 ∣ 2 := by
      rw [hsig_eq] at h3_sig
      exact (Nat.dvd_add_right h3_2n).mp h3_sig
    omega
  -- Upper bound on a: even a with a >= 14 exceeds 10^21, so a <= 12
  obtain ⟨ka, hka⟩ := ha_even
  have ha_le12 : a ≤ 12 := by
    by_contra hgt
    have h14 : 14 ≤ a := by omega
    have h5_14 : 5 ^ 14 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) h14
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 33 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 35 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 37 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 3 ^ 9 * 5 ^ 14 * 29 * 31 * 33 * 35 * 37 := by norm_num
    have hle_n : 3 ^ 9 * 5 ^ 14 * 29 * 31 * 33 * 35 * 37 ≤ n := by
      calc 3 ^ 9 * 5 ^ 14 * 29 * 31 * 33 * 35 * 37
          ≤ 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left (3 ^ 9) h5_14) h1') h2') h3') h4') h5'
        _ = n := hn_eq.symm
    omega
  -- Half-sigma equation: (14762 * sigmaPE 5 a) * prod sigmaPE pi ei = M0 * prod pi^ei + 1
  set S0 := 14762 * sigmaPE 5 a
  have hhalf_eq : S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 =
      M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1 := by
    have h2 : 2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) =
        2 * (M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) := by
      calc 2 * (S0 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5)
          = ∑ d ∈ n.divisors, d := by rw [hsigma_n]; dsimp [S0]; ring
        _ = 2 * n + 2 := hsig_eq
        _ = 2 * (M0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 + 1) := by rw [hn_eq]; dsimp [M0]; ring
    omega
  obtain ⟨hdef1, hdef2, hdef3, hdef4⟩ := delta2_prefix_defs hp1_29 hp1 hp12 hp2 he2
    hp23 hp3 he3 hp34 hp4 he4 hp5 he5 hn_eq hn_pos hPrimDef
  -- p1 ∈ p1List (all odd primes in [29, 73])
  have hp1_mem : p1 ∈ p1List := by
    have hmod2 : p1 % 2 = 1 := by rcases hp1_odd with ⟨k, rfl⟩; omega
    have hnd_small : ∀ q : ℕ, 2 ≤ q → q ≤ 7 → p1 % q ≠ 0 := by
      intro q hq2 hq7 h0
      rcases (Nat.dvd_prime hp1).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    exact mem_p1List_of_coprime p1 (List.mem_range.mpr hp1_lt75) hp1_29 hmod2
      (hnd_small 3 (by decide) (by decide))
      (hnd_small 5 (by decide) (by decide))
      (hnd_small 7 (by decide) (by decide))
  have h3M0 : 3 ∣ M0 := by dsimp [M0]; exact ⟨3 ^ 8 * 5 ^ a, by ring⟩
  have h5M0 : 5 ∣ M0 := by
    dsimp [M0]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha2
    exact ⟨3 ^ 9 * 5 ^ (k + 1), by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring⟩
  -- Even a in {2, 4, 6, 8, 10, 12}
  have ha_cases : a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10 ∨ a = 12 := by omega
  dsimp only [M0, S0] at hn_eq hhalf_eq h3M0 h5M0
  clear M0 S0 hsigma_n hsig_eq hPrimDef ha2 hka ha_le12
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hchk := List.all_eq_true.mp cert_a2 p1 hp1_mem
    rw [val_M0_2] at hn_eq hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    rw [val_S0_2] at hhalf_eq hdef1 hdef2 hdef3 hdef4
    exact checkP1_sound hchk le_rfl (by norm_num) hp1 hp1_odd hp1_29 he1
      hp2 hp2_odd hp12 he2 hp3 hp3_odd hp23 he3 hp4 hp4_odd hp34 he4 hp5 hp5_odd hp45 he5
      (by simpa [hn_eq, limitN] using hn_lt) hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
  · have hchk := List.all_eq_true.mp cert_a4 p1 hp1_mem
    rw [val_M0_4] at hn_eq hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    rw [val_S0_4] at hhalf_eq hdef1 hdef2 hdef3 hdef4
    exact checkP1_sound hchk (by norm_num) (by norm_num) hp1 hp1_odd hp1_29 he1
      hp2 hp2_odd hp12 he2 hp3 hp3_odd hp23 he3 hp4 hp4_odd hp34 he4 hp5 hp5_odd hp45 he5
      (by simpa [hn_eq, limitN] using hn_lt) hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
  · have hchk := List.all_eq_true.mp cert_a6 p1 hp1_mem
    rw [val_M0_6] at hn_eq hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    rw [val_S0_6] at hhalf_eq hdef1 hdef2 hdef3 hdef4
    exact checkP1_sound hchk (by norm_num) (by norm_num) hp1 hp1_odd hp1_29 he1
      hp2 hp2_odd hp12 he2 hp3 hp3_odd hp23 he3 hp4 hp4_odd hp34 he4 hp5 hp5_odd hp45 he5
      (by simpa [hn_eq, limitN] using hn_lt) hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
  · have hchk := List.all_eq_true.mp cert_a8 p1 hp1_mem
    rw [val_M0_8] at hn_eq hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    rw [val_S0_8] at hhalf_eq hdef1 hdef2 hdef3 hdef4
    exact checkP1_sound hchk (by norm_num) (by norm_num) hp1 hp1_odd hp1_29 he1
      hp2 hp2_odd hp12 he2 hp3 hp3_odd hp23 he3 hp4 hp4_odd hp34 he4 hp5 hp5_odd hp45 he5
      (by simpa [hn_eq, limitN] using hn_lt) hhalf_eq hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
  · -- a = 10: First inverse filter!
    clear hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    rw [val_M0_10] at hn_eq hhalf_eq
    rw [val_S0_10] at hhalf_eq
    have h1 : 192216796875 * Q < 10 ^ 21 := by simpa [hn_eq, Q, mul_assoc] using hn_lt
    have hQ_lt : Q < 5202458975 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 (by norm_num : 10 ^ 21 ≤ 192216796875 * 5202458975))
    have hdvd : 180200191622 ∣ 192216796875 * Q + 1 := by
      refine ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, ?_⟩
      dsimp [Q]; linarith
    exact kill_inv_filter (inv := 113633815859) hdvd (by norm_num)
      (lt_trans (Nat.add_lt_add_right hQ_lt 113633815859) (by norm_num)) (by norm_num)
  · -- a = 12: First inverse filter!
    clear hdef1 hdef2 hdef3 hdef4 h3M0 h5M0
    set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    rw [val_M0_12] at hn_eq hhalf_eq
    rw [val_S0_12] at hhalf_eq
    have h1 : 4805419921875 * Q < 10 ^ 21 := by simpa [hn_eq, Q, mul_assoc] using hn_lt
    have hQ_lt : Q < 208098359 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 (by norm_num : 10 ^ 21 ≤ 4805419921875 * 208098359))
    have hdvd : 4505004879122 ∣ 4805419921875 * Q + 1 := by
      refine ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, ?_⟩
      dsimp [Q]; linarith
    exact kill_inv_filter (inv := 1492751696437) hdvd (by norm_num)
      (lt_trans (Nat.add_lt_add_right hQ_lt 1492751696437) (by norm_num)) (by norm_num)

private lemma main_case_a2 {a p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 n Delta : ℕ}
    (ha2 : 2 ≤ a)
    (hp1_29 : 29 ≤ p1) (hp1 : p1.Prime) (hp1_odd : Odd p1) (he1 : 1 ≤ e1)
    (hp12 : p1 + 2 ≤ p2) (hp2 : p2.Prime) (hp2_odd : Odd p2) (he2 : 1 ≤ e2)
    (hp23 : p2 + 2 ≤ p3) (hp3 : p3.Prime) (hp3_odd : Odd p3) (he3 : 1 ≤ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4 : p4.Prime) (hp4_odd : Odd p4) (he4 : 1 ≤ e4)
    (hp45 : p4 + 2 ≤ p5) (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 1 ≤ e5)
    (hn_eq : n = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
    (hn_lt : n < 10 ^ 21) (hn_pos : 0 < n)
    (hsigma_n : ∑ d ∈ n.divisors, d =
      29524 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d) (hNP : ¬ n.Pseudoperfect)
    (hPrimDef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hDelta_def : Delta = (∑ d ∈ n.divisors, d) - 2 * n)
    (hDelta_pos : 0 < Delta) (hDelta_mod4 : Delta % 4 = 2) (hDelta_lt_half : 2 * Delta < n)
    (hab_five : ∀ (b : ℕ), 2 ≤ b → b ≤ p1 →
      2 * (3 ^ 9 * 5 ^ a) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7)) <
        (29524 * sigmaPE 5 a) * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) :
    False := by
  have hp1_lt75 : p1 < 75 := by
    by_contra hge
    have h := hab_five 75 (by decide) (by omega)
    have h5lt : sigmaPE 5 a * 4 < 5 ^ a * 5 := by
      simpa [mul_comm] using sigmaPE_mul_sub_lt (p := 5) (by decide) a
    have hnum : 29524 * 5 * (75 * 77 * 79 * 81 * 83) ≤
        2 * 3 ^ 9 * 4 * (74 * 76 * 78 * 80 * 82) := by norm_num
    have h1 : (29524 * sigmaPE 5 a) * (75 * 77 * 79 * 81 * 83) * 4 <
        (2 * (3 ^ 9 * 5 ^ a) * (74 * 76 * 78 * 80 * 82)) * 4 := by
      calc (29524 * sigmaPE 5 a) * (75 * 77 * 79 * 81 * 83) * 4
          = 29524 * (75 * 77 * 79 * 81 * 83) * (sigmaPE 5 a * 4) := by ring
        _ < 29524 * (75 * 77 * 79 * 81 * 83) * (5 ^ a * 5) :=
            Nat.mul_lt_mul_of_pos_left h5lt (by decide)
        _ = (29524 * 5 * (75 * 77 * 79 * 81 * 83)) * 5 ^ a := by ring
        _ ≤ (2 * 3 ^ 9 * 4 * (74 * 76 * 78 * 80 * 82)) * 5 ^ a := Nat.mul_le_mul_right _ hnum
        _ = (2 * (3 ^ 9 * 5 ^ a) * (74 * 76 * 78 * 80 * 82)) * 4 := by ring
    have := Nat.lt_of_mul_lt_mul_right h1
    omega
  -- Lift 3^9 * 5^2 -> 3^9 * 5^a
  set M0 := 3 ^ 9 * 5 ^ a
  obtain ⟨hcov_b0, hpre_b0, htarg_b0⟩ := extract_base_cert sum_properDivisors_39_52 cert_base_39_52
  have hres5 := extract_res_cover (by decide : 0 < 3 ^ 9) cert_res_5
  have h492075 : (492075 : ℕ) = 3 ^ 9 * 5 ^ 2 := by norm_num
  have hsum_39_52 := sum_properDivisors_39_52
  rw [h492075] at hsum_39_52 hcov_b0 hpre_b0 htarg_b0
  have hndvd5 : ¬ 5 ∣ 3 ^ 9 := by decide
  have hlift0 := properDivisors_prime_pow_lift (M := 3 ^ 9) (p := 5) (b := 2) (L := 23) (Rmax := 12)
    (by decide) (by decide) hndvd5 hres5 hcov_b0 hpre_b0
    (by rw [hsum_39_52]; decide)
    (by rw [sum_divisors_39, hsum_39_52]; decide)
    (by rw [hsum_39_52]; decide) (a - 2)
  rw [show 2 + (a - 2) = a by omega] at hlift0
  obtain ⟨hsub0, hS0_le, hrat0, hcov0⟩ := hlift0
  rw [hsum_39_52] at hS0_le
  change 423169 ≤ ∑ d ∈ M0.properDivisors, d at hS0_le
  have hpre0 : ∀ k ≤ 23, (∃ T ⊆ M0.properDivisors, ∑ d ∈ T, d = k) ∨
      (∃ T ⊆ M0.properDivisors, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre_b0 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub0, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub0, hs⟩
  have hM0_ndvd : ∀ q : ℕ, q.Prime → 5 < q → ∀ d ∈ M0.properDivisors, ¬ q ∣ d := by
    intro q hq hq5 d hd hqd
    have hqm := dvd_trans hqd (Nat.mem_properDivisors.mp hd).1
    rcases hq.dvd_mul.mp hqm with h3 | h5
    · exact prime_not_dvd_of_lt hq (by decide) (by omega) (hq.dvd_of_dvd_pow h3)
    · exact prime_not_dvd_of_lt hq (by decide) hq5 (hq.dvd_of_dvd_pow h5)
  have hM0_ge : 492075 ≤ M0 := by
    dsimp [M0]; calc 492075 = 3 ^ 9 * 5 ^ 2 := by norm_num
      _ ≤ 3 ^ 9 * 5 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha2)
  -- Lift across p1, p2, p3, p4, p5 via cover_mul_prime_pow_no2 (L = 23)
  obtain ⟨B1, hsub01, hB1_el, hB1_sum, hB1_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := M0.properDivisors) (L := 23) (p := p1)
      hp1.two_le (hM0_ndvd p1 hp1 (by omega)) (by omega) hcov0 hpre0 e1
  have hB1_ge : 423169 * 30 ≤ ∑ d ∈ B1, d := by
    rw [hB1_sum]; exact Nat.mul_le_mul hS0_le (le_trans (by omega) (sigmaPE_ge_add_one he1))
  have hpre1 : ∀ k ≤ 23, (∃ T ⊆ B1, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B1, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre0 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub01, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub01, hs⟩
  have hp2_ub : p2 ≤ 3000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 3001 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 3001 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 3001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 3001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 492075 * 29 * 3001 * 3001 * 3001 * 3001 := by norm_num
    have hle_n : 492075 * 29 * 3001 * 3001 * 3001 * 3001 ≤ n := by rw [hn_eq]; gcongr
    omega
  have hB1_ndvd : ∀ q : ℕ, q.Prime → p1 < q → ∀ d ∈ B1, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp1 hq_gt (hM0_ndvd q hq (by omega)) hB1_el
  rw [← hB1_sum] at hB1_cov
  obtain ⟨B2, hsub12, hB2_el, hB2_sum, hB2_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B1) (L := 23) (p := p2)
      hp2.two_le (hB1_ndvd p2 hp2 (by omega)) (by omega) hB1_cov hpre1 e2
  have hB2_ge : 423169 * 30 * 32 ≤ ∑ d ∈ B2, d := by
    rw [hB2_sum]; exact Nat.mul_le_mul hB1_ge (le_trans (by omega) (sigmaPE_ge_add_one he2))
  have hpre2 : ∀ k ≤ 23, (∃ T ⊆ B2, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B2, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre1 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub12, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub12, hs⟩
  have hp3_ub : p3 ≤ 15000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 15001 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 15001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 15001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 492075 * 29 * 31 * 15001 * 15001 * 15001 := by norm_num
    have hle_n : 492075 * 29 * 31 * 15001 * 15001 * 15001 ≤ n := by rw [hn_eq]; gcongr
    omega
  have hB2_ndvd : ∀ q : ℕ, q.Prime → p2 < q → ∀ d ∈ B2, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp2 hq_gt (hB1_ndvd q hq (by omega)) hB2_el
  rw [← hB2_sum] at hB2_cov
  obtain ⟨B3, hsub23, hB3_el, hB3_sum, hB3_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B2) (L := 23) (p := p3)
      hp3.two_le (hB2_ndvd p3 hp3 (by omega)) (by omega) hB2_cov hpre2 e3
  have hB3_ge : 423169 * 30 * 32 * 34 ≤ ∑ d ∈ B3, d := by
    rw [hB3_sum]; exact Nat.mul_le_mul hB2_ge (le_trans (by omega) (sigmaPE_ge_add_one he3))
  have hpre3 : ∀ k ≤ 23, (∃ T ⊆ B3, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B3, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre2 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub23, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub23, hs⟩
  have hp4_ub : p4 ≤ 300000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 33 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 300001 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 300001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 492075 * 29 * 31 * 33 * 300001 * 300001 := by norm_num
    have hle_n : 492075 * 29 * 31 * 33 * 300001 * 300001 ≤ n := by rw [hn_eq]; gcongr
    omega
  have hB3_ndvd : ∀ q : ℕ, q.Prime → p3 < q → ∀ d ∈ B3, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp3 hq_gt (hB2_ndvd q hq (by omega)) hB3_el
  rw [← hB3_sum] at hB3_cov
  obtain ⟨B4, hsub34, hB4_el, hB4_sum, hB4_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B3) (L := 23) (p := p4)
      hp4.two_le (hB3_ndvd p4 hp4 (by omega)) (by omega) hB3_cov hpre3 e4
  have hB4_ge : 423169 * 30 * 32 * 34 * 36 ≤ ∑ d ∈ B4, d := by
    rw [hB4_sum]; exact Nat.mul_le_mul hB3_ge (le_trans (by omega) (sigmaPE_ge_add_one he4))
  have hpre4 : ∀ k ≤ 23, (∃ T ⊆ B4, ∑ d ∈ T, d = k) ∨ (∃ T ⊆ B4, ∑ d ∈ T, d = k + 1) := by
    intro k hk
    rcases hpre3 k hk with ⟨T, hT, hs⟩ | ⟨T, hT, hs⟩
    · exact Or.inl ⟨T, Subset.trans hT hsub34, hs⟩
    · exact Or.inr ⟨T, Subset.trans hT hsub34, hs⟩
  have hp5_ub : p5 ≤ 2000000000 := by
    by_contra hgt
    have h1' : 29 ≤ p1 ^ e1 := le_trans hp1_29 (Nat.le_self_pow (by omega) p1)
    have h2' : 31 ≤ p2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3' : 33 ≤ p3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h4' : 35 ≤ p4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have h5' : 2000000001 ≤ p5 ^ e5 := le_trans (by omega) (Nat.le_self_pow (by omega) p5)
    have hbig : 10 ^ 21 ≤ 492075 * 29 * 31 * 33 * 35 * 2000000001 := by norm_num
    have hle_n : 492075 * 29 * 31 * 33 * 35 * 2000000001 ≤ n := by rw [hn_eq]; gcongr
    omega
  have hB4_ndvd : ∀ q : ℕ, q.Prime → p4 < q → ∀ d ∈ B4, ¬ q ∣ d := fun q hq hq_gt =>
    not_dvd_mul_pow hq hp4 hq_gt (hB3_ndvd q hq (by omega)) hB4_el
  rw [← hB4_sum] at hB4_cov
  obtain ⟨B5, hsub45, hB5_el, hB5_sum, hB5_cov, _⟩ :=
    cover_mul_prime_pow_no2 (A := B4) (L := 23) (p := p5)
      hp5.two_le (hB4_ndvd p5 hp5 (by omega)) (by omega) hB4_cov hpre4 e5
  rw [← hB5_sum] at hB5_cov
  have hB5_sub : B5 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨w4, hw4, j5, hj5, rfl⟩ := hB5_el d hd
    obtain ⟨w3, hw3, j4, hj4, rfl⟩ := hB4_el w4 hw4
    obtain ⟨w2, hw2, j3, hj3, rfl⟩ := hB3_el w3 hw3
    obtain ⟨w1, hw1, j2, hj2, rfl⟩ := hB2_el w2 hw2
    obtain ⟨x, hx, j1, hj1, rfl⟩ := hB1_el w1 hw1
    obtain ⟨hx_dvd, hx_lt⟩ := Nat.mem_properDivisors.mp hx
    have hQ_dvd : p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5 ∣
        p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow p1 hj1)
        (Nat.pow_dvd_pow p2 hj2)) (Nat.pow_dvd_pow p3 hj3)) (Nat.pow_dvd_pow p4 hj4))
        (Nat.pow_dvd_pow p5 hj5)
    have hQ_pos : 0 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1.pos e1) (pow_pos hp2.pos e2))
        (pow_pos hp3.pos e3)) (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
    have hQ_le := Nat.le_of_dvd hQ_pos hQ_dvd
    have hn_split : n = M0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      rw [hn_eq]; dsimp [M0]; ring
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · rw [hn_split]
      calc x * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5
          = x * (p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5) := by ring
        _ ∣ M0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := mul_dvd_mul hx_dvd hQ_dvd
    · rw [hn_split]
      calc x * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5
          = x * (p1 ^ j1 * p2 ^ j2 * p3 ^ j3 * p4 ^ j4 * p5 ^ j5) := by ring
        _ ≤ x * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul_left x hQ_le
        _ < M0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_lt_mul_of_pos_right hx_lt hQ_pos
  have hM0_sub : (3 ^ 9 * 5 ^ 2).properDivisors ⊆ n.properDivisors :=
    Subset.trans hsub0 (Subset.trans hsub01 (Subset.trans hsub12
      (Subset.trans hsub23 (Subset.trans hsub34 (Subset.trans hsub45 hB5_sub)))))
  have hB5_rat : 4 * n ≤ 5 * ∑ d ∈ B5, d := by
    have hsum_eq : ∑ d ∈ B5, d =
        (∑ d ∈ M0.properDivisors, d) * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by
      rw [hB5_sum, hB4_sum, hB3_sum, hB2_sum, hB1_sum]
    rw [hsum_eq, hn_eq]
    have h1 := sigmaPE_ge_pow p1 e1
    have h2 := sigmaPE_ge_pow p2 e2
    have h3 := sigmaPE_ge_pow p3 e3
    have h4 := sigmaPE_ge_pow p4 e4
    have h5 := sigmaPE_ge_pow p5 e5
    calc 4 * (3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)
        = (4 * M0) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by dsimp [M0]; ring
      _ ≤ (5 * ∑ d ∈ M0.properDivisors, d) * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by gcongr
      _ = 5 * ((∑ d ∈ M0.properDivisors, d) * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5) := by ring
  have hn_big : 1000 ≤ n := by
    rw [hn_eq]
    have h1' : 1 ≤ 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) a)
        (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2)) (pow_pos hp3.pos e3))
        (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
    calc 1000 ≤ 3 ^ 9 * 1 := by norm_num
      _ ≤ 3 ^ 9 * (5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul_left _ h1'
      _ = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by ring
  have hDelta_hi : Delta ≤ (∑ d ∈ B5, d) - 23 := by omega
  by_cases hD23 : 23 ≤ Delta
  · obtain ⟨T, hT, hs⟩ := hB5_cov Delta hD23 hDelta_hi
    rw [hDelta_def] at hs
    exact hNP (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hB5_sub) hs)
  · -- Remaining Delta < 23 with Delta % 4 = 2 => Delta ∈ {2, 6, 10, 14, 18, 22}
    have hD_cases : Delta = 2 ∨ Delta = 22 ∨ Delta ∈ ([6, 10, 14, 18] : List ℕ) := by
      have h : Delta = 2 ∨ Delta = 6 ∨ Delta = 10 ∨ Delta = 14 ∨ Delta = 18 ∨ Delta = 22 := by omega
      rcases h with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inr (by simp [h]))
      · exact Or.inr (Or.inl h)
    rcases hD_cases with hD2 | hD22 | hD_hit
    · have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + 2 := by omega
      exact main_case_a2_delta2 ha2 hp1_29 hp1_lt75 hp1 hp1_odd he1
        hp12 hp2 hp2_odd he2 hp23 hp3 hp3_odd he3 hp34 hp4 hp4_odd he4 hp45 hp5 hp5_odd he5
        hn_eq hn_lt hn_pos hsigma_n hsig_eq hPrimDef
    · -- Delta = 22 impossible because 11 ∣ sigma(3^9) = 29524 ∣ sigma(n) and 11 ∤ 2 * n!
      have h11_sig : 11 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsigma_n]
        exact ⟨2684 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
      have h11_2n : 11 ∣ 2 * n := by
        have h11_22 : 11 ∣ 22 := by decide
        have heq2n : 2 * n = (∑ d ∈ n.divisors, d) - 22 := by omega
        rw [heq2n]; exact Nat.dvd_sub h11_sig h11_22
      have hp11 : Nat.Prime 11 := by decide
      have h11_n : 11 ∣ n := (hp11.dvd_mul.mp h11_2n).resolve_left (by decide)
      rw [hn_eq] at h11_n
      have hnd : ∀ q e : ℕ, q.Prime → q ≠ 11 → ¬ 11 ∣ q ^ e := fun q e hq hne hd =>
        hne (((Nat.dvd_prime hq).mp (hp11.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
      rcases hp11.dvd_mul.mp h11_n with h1 | h5'
      · rcases hp11.dvd_mul.mp h1 with h2 | h4'
        · rcases hp11.dvd_mul.mp h2 with h3 | h3'
          · rcases hp11.dvd_mul.mp h3 with h4 | h2'
            · rcases hp11.dvd_mul.mp h4 with h5 | h1'
              · rcases hp11.dvd_mul.mp h5 with h3p | h5p
                · exact hnd 3 9 (by decide) (by decide) h3p
                · exact hnd 5 a (by decide) (by decide) h5p
              · exact hnd p1 e1 hp1 (by omega) h1'
            · exact hnd p2 e2 hp2 (by omega) h2'
          · exact hnd p3 e3 hp3 (by omega) h3'
        · exact hnd p4 e4 hp4 (by omega) h4'
      · exact hnd p5 e5 hp5 (by omega) h5'
    · -- Delta ∈ {6, 10, 14, 18}: covered directly by (3^9 * 5^2).properDivisors!
      obtain ⟨T, hT, hs⟩ := htarg_b0 Delta hD_hit
      rw [hDelta_def] at hs
      exact hNP (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hM0_sub) hs)

private lemma main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R3.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpw⟩ n hn_lt hWeird hPrimDef
  obtain ⟨a, ha1, rfl⟩ := unpack_xs hxs
  obtain ⟨p1, e1, p2, e2, p3, e3, p4, e4, p5, e5, rfl,
    hp1_25, hp1, hp1_odd, he1, hp12, hp2, hp2_odd, he2,
    hp23, hp3, hp3_odd, he3, hp34, hp4, hp4_odd, he4,
    hp45, hp5, hp5_odd, he5⟩ := unpack_ys hys_fold hys_len
  have hp1_29 : 29 ≤ p1 := by
    have := prime_ge25_isCand hp1 hp1_25 hp1_odd
    simp only [isCand, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have hn_eq : n = 3 ^ 9 * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
    simp [n, mul_assoc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) (pow_pos (by decide) a)) (pow_pos hp1.pos e1)) (pow_pos hp2.pos e2))
      (pow_pos hp3.pos e3)) (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)
  have hsigma_n : ∑ d ∈ n.divisors, d =
      29524 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 := by
    have h1 := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    have h39 : sigmaPE 3 9 = 29524 := by decide
    simpa [n, h39, mul_assoc] using h1
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have hab := hWeird.1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [Nat.Abundant] at hab
    omega
  have hNP : ¬ n.Pseudoperfect := hWeird.2
  have hodd_n : Odd n := by
    rw [hn_eq]
    refine Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact Odd.pow (by decide)
    · exact Odd.pow (by decide)
    · exact Odd.pow hp1_odd
    · exact Odd.pow hp2_odd
    · exact Odd.pow hp3_odd
    · exact Odd.pow hp4_odd
    · exact Odd.pow hp5_odd
  set Delta : ℕ := (∑ d ∈ n.divisors, d) - 2 * n with hDelta_def
  have hDelta_pos : 0 < Delta := by dsimp [Delta]; omega
  have hDelta_mod4 : Delta % 4 = 2 := by
    have h4sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsigma_n]
      exact ⟨7381 * sigmaPE 5 a * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5, by ring⟩
    rcases h4sig with ⟨k, hk⟩
    rcases hodd_n with ⟨m, hm⟩
    dsimp [Delta]; omega
  -- Helper: abundance upper bound for 5 primes starting at `b`
  have hab_five : ∀ (b : ℕ), 2 ≤ b → b ≤ p1 →
      2 * (3 ^ 9 * 5 ^ a) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7)) <
        (29524 * sigmaPE 5 a) * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8)) := by
    intro b hb hbp1
    have h1 := sigmaPE_mul_sub_lt_of_le hb hbp1 e1
    have h2 : sigmaPE p2 e2 * (b + 1) < p2 ^ e2 * (b + 2) := by
      simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := b + 2) (by omega) (by omega) e2
    have h3 : sigmaPE p3 e3 * (b + 3) < p3 ^ e3 * (b + 4) := by
      simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := b + 4) (by omega) (by omega) e3
    have h4 : sigmaPE p4 e4 * (b + 5) < p4 ^ e4 * (b + 6) := by
      simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := b + 6) (by omega) (by omega) e4
    have h5 : sigmaPE p5 e5 * (b + 7) < p5 ^ e5 * (b + 8) := by
      simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := b + 8) (by omega) (by omega) e5
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) (Nat.mul_lt_mul'' h3 h4)) h5
    set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5
    have hfac_pos : 0 < (b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    have hbig : (2 * (3 ^ 9 * 5 ^ a) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7))) * Q <
        ((29524 * sigmaPE 5 a) * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) * Q := by
      calc (2 * (3 ^ 9 * 5 ^ a) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7))) * Q
          = (2 * n) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7)) := by rw [hn_eq]; dsimp [Q]; ring
        _ < (∑ d ∈ n.divisors, d) * ((b - 1) * (b + 1) * (b + 3) * (b + 5) * (b + 7)) :=
            Nat.mul_lt_mul_of_pos_right hAb hfac_pos
        _ = (29524 * sigmaPE 5 a) * ((((sigmaPE p1 e1 * (b - 1)) * (sigmaPE p2 e2 * (b + 1))) *
            ((sigmaPE p3 e3 * (b + 3)) * (sigmaPE p4 e4 * (b + 5)))) * (sigmaPE p5 e5 * (b + 7))) := by
              rw [hsigma_n]; ring
        _ < (29524 * sigmaPE 5 a) * ((((p1 ^ e1 * b) * (p2 ^ e2 * (b + 2))) *
            ((p3 ^ e3 * (b + 4)) * (p4 ^ e4 * (b + 6)))) * (p5 ^ e5 * (b + 8))) :=
            Nat.mul_lt_mul_of_pos_left hprod (Nat.mul_pos (by decide) (sigmaPE_pos 5 a))
        _ = ((29524 * sigmaPE 5 a) * (b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) * Q := by dsimp [Q]; ring
    exact Nat.lt_of_mul_lt_mul_right hbig
  -- Upper bound on ∑ d ∈ n.divisors, d: 2 * ∑ < 5 * n (in fact Delta < n / 2)
  have hDelta_lt_half : 2 * Delta < n := by
    have h5lt : sigmaPE 5 a * 4 < 5 ^ a * 5 := by
      simpa [mul_comm] using sigmaPE_mul_sub_lt (p := 5) (by decide) a
    have h1 := sigmaPE_mul_sub_lt_of_le (b := 25) (by decide) hp1_25 e1
    have h2 := sigmaPE_mul_sub_lt_of_le (b := 27) (by decide) (by omega : 27 ≤ p2) e2
    have h3 := sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) (by omega : 29 ≤ p3) e3
    have h4 := sigmaPE_mul_sub_lt_of_le (b := 31) (by decide) (by omega : 31 ≤ p4) e4
    have h5 := sigmaPE_mul_sub_lt_of_le (b := 33) (by decide) (by omega : 33 ≤ p5) e5
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h5lt h1)
      (Nat.mul_lt_mul'' h2 h3)) (Nat.mul_lt_mul'' h4 h5)
    have hnum : 29524 * (5 * 25 * 27 * 29 * 31 * 33) * 2 ≤ 5 * (3 ^ 9) * (4 * 24 * 26 * 28 * 30 * 32) := by
      norm_num
    have hsig_lt : (∑ d ∈ n.divisors, d) * (4 * 24 * 26 * 28 * 30 * 32) * 2 <
        (5 * n) * (4 * 24 * 26 * 28 * 30 * 32) := by
      calc (∑ d ∈ n.divisors, d) * (4 * 24 * 26 * 28 * 30 * 32) * 2
          = 29524 * 2 * ((((sigmaPE 5 a * 4) * (sigmaPE p1 e1 * 24)) *
            ((sigmaPE p2 e2 * 26) * (sigmaPE p3 e3 * 28))) *
            ((sigmaPE p4 e4 * 30) * (sigmaPE p5 e5 * 32))) := by rw [hsigma_n]; ring
        _ < 29524 * 2 * ((((5 ^ a * 5) * (p1 ^ e1 * 25)) *
            ((p2 ^ e2 * 27) * (p3 ^ e3 * 29))) *
            ((p4 ^ e4 * 31) * (p5 ^ e5 * 33))) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = (29524 * (5 * 25 * 27 * 29 * 31 * 33) * 2) *
            (5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
        _ ≤ (5 * (3 ^ 9) * (4 * 24 * 26 * 28 * 30 * 32)) *
            (5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := Nat.mul_le_mul_right _ hnum
        _ = (5 * n) * (4 * 24 * 26 * 28 * 30 * 32) := by rw [hn_eq]; ring
    have h2sig : 2 * (∑ d ∈ n.divisors, d) < 5 * n := by
      have : (2 * ∑ d ∈ n.divisors, d) * (4 * 24 * 26 * 28 * 30 * 32) <
          (5 * n) * (4 * 24 * 26 * 28 * 30 * 32) := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    dsimp [Delta]; omega
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    exact main_case_a1 hp1_29 hp1 hp1_odd he1 hp12 hp2 he2 hp23 hp3 he3 hp34 hp4 he4 hp45 hp5 he5
      hn_eq hn_lt hn_pos hsigma_n hAb hNP hDelta_def hDelta_pos hDelta_mod4 hDelta_lt_half hab_five
  · exact main_case_a2 (by omega) hp1_29 hp1 hp1_odd he1 hp12 hp2 hp2_odd he2 hp23 hp3 hp3_odd he3
      hp34 hp4 hp4_odd he4 hp45 hp5 hp5_odd he5 hn_eq hn_lt hn_pos hsigma_n hAb hNP hPrimDef
      hDelta_def hDelta_pos hDelta_mod4 hDelta_lt_half hab_five

end Erdos470Box3p9x5

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R3.H2 :=
  Erdos470Box3p9x5.main_proof

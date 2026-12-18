import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln01


/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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




/- ### Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- ### Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- ### Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

theorem ext_from {fs : List (ℕ × ℕ)} {p s U k E a : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, a ≤ e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, a ≤ e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

private def ClosesW (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private lemma linkI {p a s u : ℕ} {ex : Bool}
    (h : ∀ e, a ≤ e → (ex = true → a = e) → Ext ([(3, 2), (5, 1), (7, 1)] ++ [(p, e)]) s u 3) :
    ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (p, a, ex)] s u 3 (10 ^ 21) := by
  intro xs ys hU ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 2 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, ha3, hex3⟩
  exact h e3 ha3 hex3 ys hU hys hlen hpr hpw hlt hW hD

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def RootOK (fs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsD fs) = ivs) && nodupBool (divsD fs) &&
    (divsD fs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runD {k : ℕ} {fs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootOK fs ivs = true) (h : (go k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootOK, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  exact run_sound h hI hdl hdv rfl rfl (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hN0

private def F_n01r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1)]
private def I_n01r0 : List (ℕ × ℕ) := [(0, 1), (3, 59640), (59642, 59643), (60165, 60166), (60168, 119805), (119807, 119808)]
private def V_n01r0 : PLift (RootOK F_n01r0 I_n01r0 = true) := ⟨by decide +kernel⟩
private def c_n01w0 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 193 233 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (233, 1)]
private def I_n01r1 : List (ℕ × ℕ) := [(0, 1), (3, 14016624), (14016626, 14016627), (14018445, 14018446), (14018448, 28035069), (28035071, 28035072)]
private def V_n01r1 : PLift (RootOK F_n01r1 I_n01r1 = true) := ⟨by decide +kernel⟩
private def c_n01w1 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 235 16963 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w2 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 16963 18413 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w3 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 18413 19963 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w4 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 19963 21465 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w5 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 21465 22953 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w6 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 22953 24431 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w7 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 24431 25983 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w8 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 25983 27499 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w9 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 27499 29003 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w10 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 29003 30555 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w11 : PLift ((go 2 F_n01r1 (pp F_n01r1) (ps F_n01r1) 30555 0 I_n01r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n0 : Ext F_n01r1 235 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n01r1.down c_n01w1.down (by decide) (by decide)) (runD V_n01r1.down c_n01w2.down (by decide) (by decide))) (ext_split (runD V_n01r1.down c_n01w3.down (by decide) (by decide)) (ext_split (runD V_n01r1.down c_n01w4.down (by decide) (by decide)) (runD V_n01r1.down c_n01w5.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r1.down c_n01w6.down (by decide) (by decide)) (ext_split (runD V_n01r1.down c_n01w7.down (by decide) (by decide)) (runD V_n01r1.down c_n01w8.down (by decide) (by decide)))) (ext_split (runD V_n01r1.down c_n01w9.down (by decide) (by decide)) (ext_split (runD V_n01r1.down c_n01w10.down (by decide) (by decide)) (runD V_n01r1.down c_n01w11.down (by decide) (by decide))))))

private def F_n01r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (233, 2)]
private def I_n01r2 : List (ℕ × ℕ) := [(0, 1), (3, 3265993896), (3265993898, 3265993899), (3266297685, 3266297686), (3266297688, 6532291581), (6532291583, 6532291584)]
private def V_n01r2 : PLift (RootOK F_n01r2 I_n01r2 = true) := ⟨by decide +kernel⟩
private def c_n01w12 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 235 23445 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w13 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 23445 25401 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w14 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 25401 27357 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w15 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 27357 29301 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w16 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 29301 31265 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w17 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 31265 33223 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w18 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 33223 35179 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w19 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 35179 37179 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w20 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 37179 39181 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w21 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 39181 41169 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w22 : PLift ((go 2 F_n01r2 (pp F_n01r2) (ps F_n01r2) 41169 0 I_n01r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n1 : Ext F_n01r2 235 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n01r2.down c_n01w12.down (by decide) (by decide)) (runD V_n01r2.down c_n01w13.down (by decide) (by decide))) (ext_split (runD V_n01r2.down c_n01w14.down (by decide) (by decide)) (ext_split (runD V_n01r2.down c_n01w15.down (by decide) (by decide)) (runD V_n01r2.down c_n01w16.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r2.down c_n01w17.down (by decide) (by decide)) (ext_split (runD V_n01r2.down c_n01w18.down (by decide) (by decide)) (runD V_n01r2.down c_n01w19.down (by decide) (by decide)))) (ext_split (runD V_n01r2.down c_n01w20.down (by decide) (by decide)) (ext_split (runD V_n01r2.down c_n01w21.down (by decide) (by decide)) (runD V_n01r2.down c_n01w22.down (by decide) (by decide))))))

private def F_n01r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (233, 3)]
private def I_n01r3 : List (ℕ × ℕ) := [(0, 1), (3, 760976698272), (760976698274, 760976698275), (761047360605, 761047360606), (761047360608, 1522024058877), (1522024058879, 1522024058880)]
private def V_n01r3 : PLift (RootOK F_n01r3 I_n01r3 = true) := ⟨by decide +kernel⟩
private def c_n01w23 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 235 23671 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w24 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 23671 25835 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w25 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 25835 27987 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w26 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 27987 30159 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w27 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 30159 32331 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w28 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 32331 34475 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w29 : PLift ((go 2 F_n01r3 (pp F_n01r3) (ps F_n01r3) 34475 0 I_n01r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n2 : Ext F_n01r3 235 0 2 :=
  (ext_split (ext_split (runD V_n01r3.down c_n01w23.down (by decide) (by decide)) (ext_split (runD V_n01r3.down c_n01w24.down (by decide) (by decide)) (runD V_n01r3.down c_n01w25.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r3.down c_n01w26.down (by decide) (by decide)) (runD V_n01r3.down c_n01w27.down (by decide) (by decide))) (ext_split (runD V_n01r3.down c_n01w28.down (by decide) (by decide)) (runD V_n01r3.down c_n01w29.down (by decide) (by decide)))))

private def F_n01r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (233, 4)]
private def I_n01r4 : List (ℕ × ℕ) := [(0, 1), (3, 177307570817880), (177307570817882, 177307570817883), (177324035020965, 177324035020966), (177324035020968, 354631605838845), (354631605838847, 354631605838848)]
private def V_n01r4 : PLift (RootOK F_n01r4 I_n01r4 = true) := ⟨by decide +kernel⟩
private def c_n01w30 : PLift ((go 2 F_n01r4 (pp F_n01r4) (ps F_n01r4) 235 0 I_n01r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n3 : Ext F_n01r4 235 0 2 :=
  (runD V_n01r4.down c_n01w30.down (by decide) (by decide))

private def c_n01w31 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 235 239 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (239, 1)]
private def I_n01r5 : List (ℕ × ℕ) := [(0, 1), (3, 14374482), (14374484, 14374485), (14379435, 14379436), (14379438, 28753917), (28753919, 28753920)]
private def V_n01r5 : PLift (RootOK F_n01r5 I_n01r5 = true) := ⟨by decide +kernel⟩
private def c_n01w32 : PLift ((go 2 F_n01r5 (pp F_n01r5) (ps F_n01r5) 241 7197 I_n01r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w33 : PLift ((go 2 F_n01r5 (pp F_n01r5) (ps F_n01r5) 7197 8629 I_n01r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w34 : PLift ((go 2 F_n01r5 (pp F_n01r5) (ps F_n01r5) 8629 10047 I_n01r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w35 : PLift ((go 2 F_n01r5 (pp F_n01r5) (ps F_n01r5) 10047 11503 I_n01r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w36 : PLift ((go 2 F_n01r5 (pp F_n01r5) (ps F_n01r5) 11503 0 I_n01r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n4 : Ext F_n01r5 241 0 2 :=
  (ext_split (ext_split (runD V_n01r5.down c_n01w32.down (by decide) (by decide)) (runD V_n01r5.down c_n01w33.down (by decide) (by decide))) (ext_split (runD V_n01r5.down c_n01w34.down (by decide) (by decide)) (ext_split (runD V_n01r5.down c_n01w35.down (by decide) (by decide)) (runD V_n01r5.down c_n01w36.down (by decide) (by decide)))))

private def F_n01r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (239, 2)]
private def I_n01r6 : List (ℕ × ℕ) := [(0, 1), (3, 3435621720), (3435621722, 3435621723), (3436684965, 3436684966), (3436684968, 6872306685), (6872306687, 6872306688)]
private def V_n01r6 : PLift (RootOK F_n01r6 I_n01r6 = true) := ⟨by decide +kernel⟩
private def c_n01w37 : PLift ((go 2 F_n01r6 (pp F_n01r6) (ps F_n01r6) 241 8285 I_n01r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w38 : PLift ((go 2 F_n01r6 (pp F_n01r6) (ps F_n01r6) 8285 10135 I_n01r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w39 : PLift ((go 2 F_n01r6 (pp F_n01r6) (ps F_n01r6) 10135 12067 I_n01r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w40 : PLift ((go 2 F_n01r6 (pp F_n01r6) (ps F_n01r6) 12067 0 I_n01r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n5 : Ext F_n01r6 241 0 2 :=
  (ext_split (ext_split (runD V_n01r6.down c_n01w37.down (by decide) (by decide)) (runD V_n01r6.down c_n01w38.down (by decide) (by decide))) (ext_split (runD V_n01r6.down c_n01w39.down (by decide) (by decide)) (runD V_n01r6.down c_n01w40.down (by decide) (by decide))))

private def F_n01r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (239, 3)]
private def I_n01r7 : List (ℕ × ℕ) := [(0, 1), (3, 821113711602), (821113711604, 821113711605), (821367706635, 821367706636), (821367706638, 1642481418237), (1642481418239, 1642481418240)]
private def V_n01r7 : PLift (RootOK F_n01r7 I_n01r7 = true) := ⟨by decide +kernel⟩
private def c_n01w41 : PLift ((go 2 F_n01r7 (pp F_n01r7) (ps F_n01r7) 241 8353 I_n01r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w42 : PLift ((go 2 F_n01r7 (pp F_n01r7) (ps F_n01r7) 8353 10211 I_n01r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w43 : PLift ((go 2 F_n01r7 (pp F_n01r7) (ps F_n01r7) 10211 12131 I_n01r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w44 : PLift ((go 2 F_n01r7 (pp F_n01r7) (ps F_n01r7) 12131 0 I_n01r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n6 : Ext F_n01r7 241 0 2 :=
  (ext_split (ext_split (runD V_n01r7.down c_n01w41.down (by decide) (by decide)) (runD V_n01r7.down c_n01w42.down (by decide) (by decide))) (ext_split (runD V_n01r7.down c_n01w43.down (by decide) (by decide)) (runD V_n01r7.down c_n01w44.down (by decide) (by decide))))

private def F_n01r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (239, 4)]
private def I_n01r8 : List (ℕ × ℕ) := [(0, 1), (3, 196246177193400), (196246177193402, 196246177193403), (196306881885765, 196306881885766), (196306881885768, 392553059079165), (392553059079167, 392553059079168)]
private def V_n01r8 : PLift (RootOK F_n01r8 I_n01r8 = true) := ⟨by decide +kernel⟩
private def c_n01w45 : PLift ((go 2 F_n01r8 (pp F_n01r8) (ps F_n01r8) 241 0 I_n01r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n7 : Ext F_n01r8 241 0 2 :=
  (runD V_n01r8.down c_n01w45.down (by decide) (by decide))

private def F_n01r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (241, 1)]
private def I_n01r9 : List (ℕ × ℕ) := [(0, 1), (3, 14493768), (14493770, 14493771), (14499765, 14499766), (14499768, 28993533), (28993535, 28993536)]
private def V_n01r9 : PLift (RootOK F_n01r9 I_n01r9 = true) := ⟨by decide +kernel⟩
private def c_n01w46 : PLift ((go 2 F_n01r9 (pp F_n01r9) (ps F_n01r9) 243 6221 I_n01r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w47 : PLift ((go 2 F_n01r9 (pp F_n01r9) (ps F_n01r9) 6221 7639 I_n01r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w48 : PLift ((go 2 F_n01r9 (pp F_n01r9) (ps F_n01r9) 7639 9049 I_n01r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w49 : PLift ((go 2 F_n01r9 (pp F_n01r9) (ps F_n01r9) 9049 0 I_n01r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n8 : Ext F_n01r9 243 0 2 :=
  (ext_split (ext_split (runD V_n01r9.down c_n01w46.down (by decide) (by decide)) (runD V_n01r9.down c_n01w47.down (by decide) (by decide))) (ext_split (runD V_n01r9.down c_n01w48.down (by decide) (by decide)) (runD V_n01r9.down c_n01w49.down (by decide) (by decide))))

private def F_n01r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (241, 2)]
private def I_n01r10 : List (ℕ × ℕ) := [(0, 1), (3, 3493118616), (3493118618, 3493118619), (3494443365, 3494443366), (3494443368, 6987561981), (6987561983, 6987561984)]
private def V_n01r10 : PLift (RootOK F_n01r10 I_n01r10 = true) := ⟨by decide +kernel⟩
private def c_n01w50 : PLift ((go 2 F_n01r10 (pp F_n01r10) (ps F_n01r10) 243 6841 I_n01r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w51 : PLift ((go 2 F_n01r10 (pp F_n01r10) (ps F_n01r10) 6841 8699 I_n01r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w52 : PLift ((go 2 F_n01r10 (pp F_n01r10) (ps F_n01r10) 8699 0 I_n01r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n9 : Ext F_n01r10 243 0 2 :=
  (ext_split (runD V_n01r10.down c_n01w50.down (by decide) (by decide)) (ext_split (runD V_n01r10.down c_n01w51.down (by decide) (by decide)) (runD V_n01r10.down c_n01w52.down (by decide) (by decide))))

private def F_n01r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (241, 3)]
private def I_n01r11 : List (ℕ × ℕ) := [(0, 1), (3, 841841706984), (841841706986, 841841706987), (842160850965, 842160850966), (842160850968, 1684002557949), (1684002557951, 1684002557952)]
private def V_n01r11 : PLift (RootOK F_n01r11 I_n01r11 = true) := ⟨by decide +kernel⟩
private def c_n01w53 : PLift ((go 2 F_n01r11 (pp F_n01r11) (ps F_n01r11) 243 7133 I_n01r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w54 : PLift ((go 2 F_n01r11 (pp F_n01r11) (ps F_n01r11) 7133 8995 I_n01r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w55 : PLift ((go 2 F_n01r11 (pp F_n01r11) (ps F_n01r11) 8995 0 I_n01r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n10 : Ext F_n01r11 243 0 2 :=
  (ext_split (runD V_n01r11.down c_n01w53.down (by decide) (by decide)) (ext_split (runD V_n01r11.down c_n01w54.down (by decide) (by decide)) (runD V_n01r11.down c_n01w55.down (by decide) (by decide))))

private def F_n01r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (241, 4)]
private def I_n01r12 : List (ℕ × ℕ) := [(0, 1), (3, 202883851503672), (202883851503674, 202883851503675), (202960765082565, 202960765082566), (202960765082568, 405844616586237), (405844616586239, 405844616586240)]
private def V_n01r12 : PLift (RootOK F_n01r12 I_n01r12 = true) := ⟨by decide +kernel⟩
private def c_n01w56 : PLift ((go 2 F_n01r12 (pp F_n01r12) (ps F_n01r12) 243 0 I_n01r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n11 : Ext F_n01r12 243 0 2 :=
  (runD V_n01r12.down c_n01w56.down (by decide) (by decide))

private def c_n01w57 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 243 251 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (251, 1)]
private def I_n01r13 : List (ℕ × ℕ) := [(0, 1), (3, 15090198), (15090200, 15090201), (15101415, 15101416), (15101418, 30191613), (30191615, 30191616)]
private def V_n01r13 : PLift (RootOK F_n01r13 I_n01r13 = true) := ⟨by decide +kernel⟩
private def c_n01w58 : PLift ((go 2 F_n01r13 (pp F_n01r13) (ps F_n01r13) 253 4001 I_n01r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w59 : PLift ((go 2 F_n01r13 (pp F_n01r13) (ps F_n01r13) 4001 0 I_n01r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n12 : Ext F_n01r13 253 0 2 :=
  (ext_split (runD V_n01r13.down c_n01w58.down (by decide) (by decide)) (runD V_n01r13.down c_n01w59.down (by decide) (by decide)))

private def F_n01r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (251, 2)]
private def I_n01r14 : List (ℕ × ℕ) := [(0, 1), (3, 3787760256), (3787760258, 3787760259), (3790455165, 3790455166), (3790455168, 7578215421), (7578215423, 7578215424)]
private def V_n01r14 : PLift (RootOK F_n01r14 I_n01r14 = true) := ⟨by decide +kernel⟩
private def c_n01w60 : PLift ((go 2 F_n01r14 (pp F_n01r14) (ps F_n01r14) 253 4201 I_n01r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w61 : PLift ((go 2 F_n01r14 (pp F_n01r14) (ps F_n01r14) 4201 5591 I_n01r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w62 : PLift ((go 2 F_n01r14 (pp F_n01r14) (ps F_n01r14) 5591 0 I_n01r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n13 : Ext F_n01r14 253 0 2 :=
  (ext_split (runD V_n01r14.down c_n01w60.down (by decide) (by decide)) (ext_split (runD V_n01r14.down c_n01w61.down (by decide) (by decide)) (runD V_n01r14.down c_n01w62.down (by decide) (by decide))))

private def F_n01r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (251, 3)]
private def I_n01r15 : List (ℕ × ℕ) := [(0, 1), (3, 950727944814), (950727944816, 950727944817), (951404246415, 951404246416), (951404246418, 1902132191229), (1902132191231, 1902132191232)]
private def V_n01r15 : PLift (RootOK F_n01r15 I_n01r15 = true) := ⟨by decide +kernel⟩
private def c_n01w63 : PLift ((go 2 F_n01r15 (pp F_n01r15) (ps F_n01r15) 253 4605 I_n01r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w64 : PLift ((go 2 F_n01r15 (pp F_n01r15) (ps F_n01r15) 4605 0 I_n01r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n14 : Ext F_n01r15 253 0 2 :=
  (ext_split (runD V_n01r15.down c_n01w63.down (by decide) (by decide)) (runD V_n01r15.down c_n01w64.down (by decide) (by decide)))

private def F_n01r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (251, 4)]
private def I_n01r16 : List (ℕ × ℕ) := [(0, 1), (3, 238632714268872), (238632714268874, 238632714268875), (238802465850165, 238802465850166), (238802465850168, 477435180119037), (477435180119039, 477435180119040)]
private def V_n01r16 : PLift (RootOK F_n01r16 I_n01r16 = true) := ⟨by decide +kernel⟩
private def c_n01w65 : PLift ((go 2 F_n01r16 (pp F_n01r16) (ps F_n01r16) 253 0 I_n01r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n15 : Ext F_n01r16 253 0 2 :=
  (runD V_n01r16.down c_n01w65.down (by decide) (by decide))

private def c_n01w66 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 253 257 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (257, 1)]
private def I_n01r17 : List (ℕ × ℕ) := [(0, 1), (3, 15448056), (15448058, 15448059), (15462405, 15462406), (15462408, 30910461), (30910463, 30910464)]
private def V_n01r17 : PLift (RootOK F_n01r17 I_n01r17 = true) := ⟨by decide +kernel⟩
private def c_n01w67 : PLift ((go 2 F_n01r17 (pp F_n01r17) (ps F_n01r17) 259 3391 I_n01r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w68 : PLift ((go 2 F_n01r17 (pp F_n01r17) (ps F_n01r17) 3391 0 I_n01r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n16 : Ext F_n01r17 259 0 2 :=
  (ext_split (runD V_n01r17.down c_n01w67.down (by decide) (by decide)) (runD V_n01r17.down c_n01w68.down (by decide) (by decide)))

private def F_n01r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (257, 2)]
private def I_n01r18 : List (ℕ × ℕ) := [(0, 1), (3, 3970270968), (3970270970, 3970270971), (3973838085, 3973838086), (3973838088, 7944109053), (7944109055, 7944109056)]
private def V_n01r18 : PLift (RootOK F_n01r18 I_n01r18 = true) := ⟨by decide +kernel⟩
private def c_n01w69 : PLift ((go 2 F_n01r18 (pp F_n01r18) (ps F_n01r18) 259 3573 I_n01r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w70 : PLift ((go 2 F_n01r18 (pp F_n01r18) (ps F_n01r18) 3573 0 I_n01r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n17 : Ext F_n01r18 259 0 2 :=
  (ext_split (runD V_n01r18.down c_n01w69.down (by decide) (by decide)) (runD V_n01r18.down c_n01w70.down (by decide) (by decide)))

private def F_n01r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (257, 3)]
private def I_n01r19 : List (ℕ × ℕ) := [(0, 1), (3, 1020359759352), (1020359759354, 1020359759355), (1021276387845, 1021276387846), (1021276387848, 2041636147197), (2041636147199, 2041636147200)]
private def V_n01r19 : PLift (RootOK F_n01r19 I_n01r19 = true) := ⟨by decide +kernel⟩
private def c_n01w71 : PLift ((go 2 F_n01r19 (pp F_n01r19) (ps F_n01r19) 259 4013 I_n01r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w72 : PLift ((go 2 F_n01r19 (pp F_n01r19) (ps F_n01r19) 4013 0 I_n01r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n18 : Ext F_n01r19 259 0 2 :=
  (ext_split (runD V_n01r19.down c_n01w71.down (by decide) (by decide)) (runD V_n01r19.down c_n01w72.down (by decide) (by decide)))

private def F_n01r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (257, 4)]
private def I_n01r20 : List (ℕ × ℕ) := [(0, 1), (3, 262232458274040), (262232458274042, 262232458274043), (262468031676165, 262468031676166), (262468031676168, 524700489950205), (524700489950207, 524700489950208)]
private def V_n01r20 : PLift (RootOK F_n01r20 I_n01r20 = true) := ⟨by decide +kernel⟩
private def c_n01w73 : PLift ((go 2 F_n01r20 (pp F_n01r20) (ps F_n01r20) 259 0 I_n01r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n19 : Ext F_n01r20 259 0 2 :=
  (runD V_n01r20.down c_n01w73.down (by decide) (by decide))

private def c_n01w74 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 259 263 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (263, 1)]
private def I_n01r21 : List (ℕ × ℕ) := [(0, 1), (3, 15805914), (15805916, 15805917), (15823395, 15823396), (15823398, 31629309), (31629311, 31629312)]
private def V_n01r21 : PLift (RootOK F_n01r21 I_n01r21 = true) := ⟨by decide +kernel⟩
private def c_n01w75 : PLift ((go 2 F_n01r21 (pp F_n01r21) (ps F_n01r21) 265 2963 I_n01r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w76 : PLift ((go 2 F_n01r21 (pp F_n01r21) (ps F_n01r21) 2963 0 I_n01r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n20 : Ext F_n01r21 265 0 2 :=
  (ext_split (runD V_n01r21.down c_n01w75.down (by decide) (by decide)) (runD V_n01r21.down c_n01w76.down (by decide) (by decide)))

private def F_n01r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (263, 2)]
private def I_n01r22 : List (ℕ × ℕ) := [(0, 1), (3, 4157075976), (4157075978, 4157075979), (4161552885, 4161552886), (4161552888, 8318628861), (8318628863, 8318628864)]
private def V_n01r22 : PLift (RootOK F_n01r22 I_n01r22 = true) := ⟨by decide +kernel⟩
private def c_n01w77 : PLift ((go 2 F_n01r22 (pp F_n01r22) (ps F_n01r22) 265 3209 I_n01r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w78 : PLift ((go 2 F_n01r22 (pp F_n01r22) (ps F_n01r22) 3209 0 I_n01r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n21 : Ext F_n01r22 265 0 2 :=
  (ext_split (runD V_n01r22.down c_n01w77.down (by decide) (by decide)) (runD V_n01r22.down c_n01w78.down (by decide) (by decide)))

private def F_n01r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (263, 3)]
private def I_n01r23 : List (ℕ × ℕ) := [(0, 1), (3, 1093311102282), (1093311102284, 1093311102285), (1094488408755, 1094488408756), (1094488408758, 2187799511037), (2187799511039, 2187799511040)]
private def V_n01r23 : PLift (RootOK F_n01r23 I_n01r23 = true) := ⟨by decide +kernel⟩
private def c_n01w79 : PLift ((go 2 F_n01r23 (pp F_n01r23) (ps F_n01r23) 265 3607 I_n01r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w80 : PLift ((go 2 F_n01r23 (pp F_n01r23) (ps F_n01r23) 3607 0 I_n01r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n22 : Ext F_n01r23 265 0 2 :=
  (ext_split (runD V_n01r23.down c_n01w79.down (by decide) (by decide)) (runD V_n01r23.down c_n01w80.down (by decide) (by decide)))

private def F_n01r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (263, 4)]
private def I_n01r24 : List (ℕ × ℕ) := [(0, 1), (3, 287540820020760), (287540820020762, 287540820020763), (287850451502565, 287850451502566), (287850451502568, 575391271523325), (575391271523327, 575391271523328)]
private def V_n01r24 : PLift (RootOK F_n01r24 I_n01r24 = true) := ⟨by decide +kernel⟩
private def c_n01w81 : PLift ((go 2 F_n01r24 (pp F_n01r24) (ps F_n01r24) 265 0 I_n01r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n23 : Ext F_n01r24 265 0 2 :=
  (runD V_n01r24.down c_n01w81.down (by decide) (by decide))

private def c_n01w82 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 265 269 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (269, 1)]
private def I_n01r25 : List (ℕ × ℕ) := [(0, 1), (3, 16163772), (16163774, 16163775), (16184385, 16184386), (16184388, 32348157), (32348159, 32348160)]
private def V_n01r25 : PLift (RootOK F_n01r25 I_n01r25 = true) := ⟨by decide +kernel⟩
private def c_n01w83 : PLift ((go 2 F_n01r25 (pp F_n01r25) (ps F_n01r25) 271 2659 I_n01r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w84 : PLift ((go 2 F_n01r25 (pp F_n01r25) (ps F_n01r25) 2659 0 I_n01r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n24 : Ext F_n01r25 271 0 2 :=
  (ext_split (runD V_n01r25.down c_n01w83.down (by decide) (by decide)) (runD V_n01r25.down c_n01w84.down (by decide) (by decide)))

private def F_n01r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (269, 2)]
private def I_n01r26 : List (ℕ × ℕ) := [(0, 1), (3, 4348175280), (4348175282, 4348175283), (4353599565, 4353599566), (4353599568, 8701774845), (8701774847, 8701774848)]
private def V_n01r26 : PLift (RootOK F_n01r26 I_n01r26 = true) := ⟨by decide +kernel⟩
private def c_n01w85 : PLift ((go 2 F_n01r26 (pp F_n01r26) (ps F_n01r26) 271 2939 I_n01r26 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w86 : PLift ((go 2 F_n01r26 (pp F_n01r26) (ps F_n01r26) 2939 0 I_n01r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n25 : Ext F_n01r26 271 0 2 :=
  (ext_split (runD V_n01r26.down c_n01w85.down (by decide) (by decide)) (runD V_n01r26.down c_n01w86.down (by decide) (by decide)))

private def F_n01r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (269, 3)]
private def I_n01r27 : List (ℕ × ℕ) := [(0, 1), (3, 1169659270932), (1169659270934, 1169659270935), (1171118282985, 1171118282986), (1171118282988, 2340777553917), (2340777553919, 2340777553920)]
private def V_n01r27 : PLift (RootOK F_n01r27 I_n01r27 = true) := ⟨by decide +kernel⟩
private def c_n01w87 : PLift ((go 2 F_n01r27 (pp F_n01r27) (ps F_n01r27) 271 0 I_n01r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n26 : Ext F_n01r27 271 0 2 :=
  (runD V_n01r27.down c_n01w87.down (by decide) (by decide))

private def F_n01r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (269, 4)]
private def I_n01r28 : List (ℕ × ℕ) := [(0, 1), (3, 314638344001320), (314638344001322, 314638344001323), (315030818122965, 315030818122966), (315030818122968, 629669162124285), (629669162124287, 629669162124288)]
private def V_n01r28 : PLift (RootOK F_n01r28 I_n01r28 = true) := ⟨by decide +kernel⟩
private def c_n01w88 : PLift ((go 2 F_n01r28 (pp F_n01r28) (ps F_n01r28) 271 0 I_n01r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n27 : Ext F_n01r28 271 0 2 :=
  (runD V_n01r28.down c_n01w88.down (by decide) (by decide))

private def F_n01r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (271, 1)]
private def I_n01r29 : List (ℕ × ℕ) := [(0, 1), (3, 16283058), (16283060, 16283061), (16304715, 16304716), (16304718, 32587773), (32587775, 32587776)]
private def V_n01r29 : PLift (RootOK F_n01r29 I_n01r29 = true) := ⟨by decide +kernel⟩
private def c_n01w89 : PLift ((go 2 F_n01r29 (pp F_n01r29) (ps F_n01r29) 273 2571 I_n01r29 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w90 : PLift ((go 2 F_n01r29 (pp F_n01r29) (ps F_n01r29) 2571 0 I_n01r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n28 : Ext F_n01r29 273 0 2 :=
  (ext_split (runD V_n01r29.down c_n01w89.down (by decide) (by decide)) (runD V_n01r29.down c_n01w90.down (by decide) (by decide)))

private def F_n01r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (271, 2)]
private def I_n01r30 : List (ℕ × ℕ) := [(0, 1), (3, 4412829336), (4412829338, 4412829339), (4418577765, 4418577766), (4418577768, 8831407101), (8831407103, 8831407104)]
private def V_n01r30 : PLift (RootOK F_n01r30 I_n01r30 = true) := ⟨by decide +kernel⟩
private def c_n01w91 : PLift ((go 2 F_n01r30 (pp F_n01r30) (ps F_n01r30) 273 2849 I_n01r30 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w92 : PLift ((go 2 F_n01r30 (pp F_n01r30) (ps F_n01r30) 2849 0 I_n01r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n29 : Ext F_n01r30 273 0 2 :=
  (ext_split (runD V_n01r30.down c_n01w91.down (by decide) (by decide)) (runD V_n01r30.down c_n01w92.down (by decide) (by decide)))

private def F_n01r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (271, 3)]
private def I_n01r31 : List (ℕ × ℕ) := [(0, 1), (3, 1195876870674), (1195876870676, 1195876870677), (1197434574315, 1197434574316), (1197434574318, 2393311444989), (2393311444991, 2393311444992)]
private def V_n01r31 : PLift (RootOK F_n01r31 I_n01r31 = true) := ⟨by decide +kernel⟩
private def c_n01w93 : PLift ((go 2 F_n01r31 (pp F_n01r31) (ps F_n01r31) 273 0 I_n01r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n30 : Ext F_n01r31 273 0 2 :=
  (runD V_n01r31.down c_n01w93.down (by decide) (by decide))

private def F_n01r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (271, 4)]
private def I_n01r32 : List (ℕ × ℕ) := [(0, 1), (3, 324082632073272), (324082632073274, 324082632073275), (324504769639365, 324504769639366), (324504769639368, 648587401712637), (648587401712639, 648587401712640)]
private def V_n01r32 : PLift (RootOK F_n01r32 I_n01r32 = true) := ⟨by decide +kernel⟩
private def c_n01w94 : PLift ((go 2 F_n01r32 (pp F_n01r32) (ps F_n01r32) 273 0 I_n01r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n31 : Ext F_n01r32 273 0 2 :=
  (runD V_n01r32.down c_n01w94.down (by decide) (by decide))

private def c_n01w95 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 273 277 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (277, 1)]
private def I_n01r33 : List (ℕ × ℕ) := [(0, 1), (3, 16640916), (16640918, 16640919), (16665705, 16665706), (16665708, 33306621), (33306623, 33306624)]
private def V_n01r33 : PLift (RootOK F_n01r33 I_n01r33 = true) := ⟨by decide +kernel⟩
private def c_n01w96 : PLift ((go 2 F_n01r33 (pp F_n01r33) (ps F_n01r33) 279 2377 I_n01r33 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w97 : PLift ((go 2 F_n01r33 (pp F_n01r33) (ps F_n01r33) 2377 0 I_n01r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n32 : Ext F_n01r33 279 0 2 :=
  (ext_split (runD V_n01r33.down c_n01w96.down (by decide) (by decide)) (runD V_n01r33.down c_n01w97.down (by decide) (by decide)))

private def F_n01r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (277, 2)]
private def I_n01r34 : List (ℕ × ℕ) := [(0, 1), (3, 4609654368), (4609654370, 4609654371), (4616400285, 4616400286), (4616400288, 9226054653), (9226054655, 9226054656)]
private def V_n01r34 : PLift (RootOK F_n01r34 I_n01r34 = true) := ⟨by decide +kernel⟩
private def c_n01w98 : PLift ((go 2 F_n01r34 (pp F_n01r34) (ps F_n01r34) 279 2683 I_n01r34 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w99 : PLift ((go 2 F_n01r34 (pp F_n01r34) (ps F_n01r34) 2683 0 I_n01r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n33 : Ext F_n01r34 279 0 2 :=
  (ext_split (runD V_n01r34.down c_n01w98.down (by decide) (by decide)) (runD V_n01r34.down c_n01w99.down (by decide) (by decide)))

private def F_n01r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (277, 3)]
private def I_n01r35 : List (ℕ × ℕ) := [(0, 1), (3, 1276874380572), (1276874380574, 1276874380575), (1278742878945, 1278742878946), (1278742878948, 2555617259517), (2555617259519, 2555617259520)]
private def V_n01r35 : PLift (RootOK F_n01r35 I_n01r35 = true) := ⟨by decide +kernel⟩
private def c_n01w100 : PLift ((go 2 F_n01r35 (pp F_n01r35) (ps F_n01r35) 279 0 I_n01r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n34 : Ext F_n01r35 279 0 2 :=
  (runD V_n01r35.down c_n01w100.down (by decide) (by decide))

private def F_n01r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (277, 4)]
private def I_n01r36 : List (ℕ × ℕ) := [(0, 1), (3, 353694203539080), (353694203539082, 353694203539083), (354211777467765, 354211777467766), (354211777467768, 707905981006845), (707905981006847, 707905981006848)]
private def V_n01r36 : PLift (RootOK F_n01r36 I_n01r36 = true) := ⟨by decide +kernel⟩
private def c_n01w101 : PLift ((go 2 F_n01r36 (pp F_n01r36) (ps F_n01r36) 279 0 I_n01r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n35 : Ext F_n01r36 279 0 2 :=
  (runD V_n01r36.down c_n01w101.down (by decide) (by decide))

private def c_n01w102 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 279 281 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (281, 1)]
private def I_n01r37 : List (ℕ × ℕ) := [(0, 1), (3, 16879488), (16879490, 16879491), (16906365, 16906366), (16906368, 33785853), (33785855, 33785856)]
private def V_n01r37 : PLift (RootOK F_n01r37 I_n01r37 = true) := ⟨by decide +kernel⟩
private def c_n01w103 : PLift ((go 2 F_n01r37 (pp F_n01r37) (ps F_n01r37) 283 2313 I_n01r37 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w104 : PLift ((go 2 F_n01r37 (pp F_n01r37) (ps F_n01r37) 2313 0 I_n01r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n36 : Ext F_n01r37 283 0 2 :=
  (ext_split (runD V_n01r37.down c_n01w103.down (by decide) (by decide)) (runD V_n01r37.down c_n01w104.down (by decide) (by decide)))

private def F_n01r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (281, 2)]
private def I_n01r38 : List (ℕ × ℕ) := [(0, 1), (3, 4743256776), (4743256778, 4743256779), (4750688565, 4750688566), (4750688568, 9493945341), (9493945343, 9493945344)]
private def V_n01r38 : PLift (RootOK F_n01r38 I_n01r38 = true) := ⟨by decide +kernel⟩
private def c_n01w105 : PLift ((go 2 F_n01r38 (pp F_n01r38) (ps F_n01r38) 283 0 I_n01r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n37 : Ext F_n01r38 283 0 2 :=
  (runD V_n01r38.down c_n01w105.down (by decide) (by decide))

private def F_n01r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (281, 3)]
private def I_n01r39 : List (ℕ × ℕ) := [(0, 1), (3, 1332855274704), (1332855274706, 1332855274707), (1334943486765, 1334943486766), (1334943486768, 2667798761469), (2667798761471, 2667798761472)]
private def V_n01r39 : PLift (RootOK F_n01r39 I_n01r39 = true) := ⟨by decide +kernel⟩
private def c_n01w106 : PLift ((go 2 F_n01r39 (pp F_n01r39) (ps F_n01r39) 283 0 I_n01r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n38 : Ext F_n01r39 283 0 2 :=
  (runD V_n01r39.down c_n01w106.down (by decide) (by decide))

private def F_n01r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (281, 4)]
private def I_n01r40 : List (ℕ × ℕ) := [(0, 1), (3, 374532332312472), (374532332312474, 374532332312475), (375119119780965, 375119119780966), (375119119780968, 749651452093437), (749651452093439, 749651452093440)]
private def V_n01r40 : PLift (RootOK F_n01r40 I_n01r40 = true) := ⟨by decide +kernel⟩
private def c_n01w107 : PLift ((go 2 F_n01r40 (pp F_n01r40) (ps F_n01r40) 283 0 I_n01r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n39 : Ext F_n01r40 283 0 2 :=
  (runD V_n01r40.down c_n01w107.down (by decide) (by decide))

private def F_n01r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (283, 1)]
private def I_n01r41 : List (ℕ × ℕ) := [(0, 1), (3, 16998774), (16998776, 16998777), (17026695, 17026696), (17026698, 34025469), (34025471, 34025472)]
private def V_n01r41 : PLift (RootOK F_n01r41 I_n01r41 = true) := ⟨by decide +kernel⟩
private def c_n01w108 : PLift ((go 2 F_n01r41 (pp F_n01r41) (ps F_n01r41) 285 2259 I_n01r41 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w109 : PLift ((go 2 F_n01r41 (pp F_n01r41) (ps F_n01r41) 2259 0 I_n01r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n40 : Ext F_n01r41 285 0 2 :=
  (ext_split (runD V_n01r41.down c_n01w108.down (by decide) (by decide)) (runD V_n01r41.down c_n01w109.down (by decide) (by decide)))

private def F_n01r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (283, 2)]
private def I_n01r42 : List (ℕ × ℕ) := [(0, 1), (3, 4810773696), (4810773698, 4810773699), (4818554685, 4818554686), (4818554688, 9629328381), (9629328383, 9629328384)]
private def V_n01r42 : PLift (RootOK F_n01r42 I_n01r42 = true) := ⟨by decide +kernel⟩
private def c_n01w110 : PLift ((go 2 F_n01r42 (pp F_n01r42) (ps F_n01r42) 285 0 I_n01r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n41 : Ext F_n01r42 285 0 2 :=
  (runD V_n01r42.down c_n01w110.down (by decide) (by decide))

private def F_n01r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (283, 3)]
private def I_n01r43 : List (ℕ × ℕ) := [(0, 1), (3, 1361449076622), (1361449076624, 1361449076625), (1363650975855, 1363650975856), (1363650975858, 2725100052477), (2725100052479, 2725100052480)]
private def V_n01r43 : PLift (RootOK F_n01r43 I_n01r43 = true) := ⟨by decide +kernel⟩
private def c_n01w111 : PLift ((go 2 F_n01r43 (pp F_n01r43) (ps F_n01r43) 285 0 I_n01r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n42 : Ext F_n01r43 285 0 2 :=
  (runD V_n01r43.down c_n01w111.down (by decide) (by decide))

private def F_n01r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (283, 4)]
private def I_n01r44 : List (ℕ × ℕ) := [(0, 1), (3, 385290088804680), (385290088804682, 385290088804683), (385913226166965, 385913226166966), (385913226166968, 771203314971645), (771203314971647, 771203314971648)]
private def V_n01r44 : PLift (RootOK F_n01r44 I_n01r44 = true) := ⟨by decide +kernel⟩
private def c_n01w112 : PLift ((go 2 F_n01r44 (pp F_n01r44) (ps F_n01r44) 285 0 I_n01r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n43 : Ext F_n01r44 285 0 2 :=
  (runD V_n01r44.down c_n01w112.down (by decide) (by decide))

private def c_n01w113 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 285 293 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (293, 1)]
private def I_n01r45 : List (ℕ × ℕ) := [(0, 1), (3, 17595204), (17595206, 17595207), (17628345, 17628346), (17628348, 35223549), (35223551, 35223552)]
private def V_n01r45 : PLift (RootOK F_n01r45 I_n01r45 = true) := ⟨by decide +kernel⟩
private def c_n01w114 : PLift ((go 2 F_n01r45 (pp F_n01r45) (ps F_n01r45) 295 2083 I_n01r45 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w115 : PLift ((go 2 F_n01r45 (pp F_n01r45) (ps F_n01r45) 2083 0 I_n01r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n44 : Ext F_n01r45 295 0 2 :=
  (ext_split (runD V_n01r45.down c_n01w114.down (by decide) (by decide)) (runD V_n01r45.down c_n01w115.down (by decide) (by decide)))

private def F_n01r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (293, 2)]
private def I_n01r46 : List (ℕ × ℕ) := [(0, 1), (3, 5155515456), (5155515458, 5155515459), (5165105085, 5165105086), (5165105088, 10320620541), (10320620543, 10320620544)]
private def V_n01r46 : PLift (RootOK F_n01r46 I_n01r46 = true) := ⟨by decide +kernel⟩
private def c_n01w116 : PLift ((go 2 F_n01r46 (pp F_n01r46) (ps F_n01r46) 295 0 I_n01r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n45 : Ext F_n01r46 295 0 2 :=
  (runD V_n01r46.down c_n01w116.down (by decide) (by decide))

private def F_n01r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (293, 3)]
private def I_n01r47 : List (ℕ × ℕ) := [(0, 1), (3, 1510566149292), (1510566149294, 1510566149295), (1513375789905, 1513375789906), (1513375789908, 3023941939197), (3023941939199, 3023941939200)]
private def V_n01r47 : PLift (RootOK F_n01r47 I_n01r47 = true) := ⟨by decide +kernel⟩
private def c_n01w117 : PLift ((go 2 F_n01r47 (pp F_n01r47) (ps F_n01r47) 295 0 I_n01r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n46 : Ext F_n01r47 295 0 2 :=
  (runD V_n01r47.down c_n01w117.down (by decide) (by decide))

private def F_n01r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (293, 4)]
private def I_n01r48 : List (ℕ × ℕ) := [(0, 1), (3, 442595881863240), (442595881863242, 442595881863243), (443419106442165, 443419106442166), (443419106442168, 886014988305405), (886014988305407, 886014988305408)]
private def V_n01r48 : PLift (RootOK F_n01r48 I_n01r48 = true) := ⟨by decide +kernel⟩
private def c_n01w118 : PLift ((go 2 F_n01r48 (pp F_n01r48) (ps F_n01r48) 295 0 I_n01r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n47 : Ext F_n01r48 295 0 2 :=
  (runD V_n01r48.down c_n01w118.down (by decide) (by decide))

private def c_n01w119 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 295 307 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (307, 1)]
private def I_n01r49 : List (ℕ × ℕ) := [(0, 1), (3, 18430206), (18430208, 18430209), (18470655, 18470656), (18470658, 36900861), (36900863, 36900864)]
private def V_n01r49 : PLift (RootOK F_n01r49 I_n01r49 = true) := ⟨by decide +kernel⟩
private def c_n01w120 : PLift ((go 2 F_n01r49 (pp F_n01r49) (ps F_n01r49) 309 0 I_n01r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n48 : Ext F_n01r49 309 0 2 :=
  (runD V_n01r49.down c_n01w120.down (by decide) (by decide))

private def F_n01r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (307, 2)]
private def I_n01r50 : List (ℕ × ℕ) := [(0, 1), (3, 5658193968), (5658193970, 5658193971), (5670491085, 5670491086), (5670491088, 11328685053), (11328685055, 11328685056)]
private def V_n01r50 : PLift (RootOK F_n01r50 I_n01r50 = true) := ⟨by decide +kernel⟩
private def c_n01w121 : PLift ((go 2 F_n01r50 (pp F_n01r50) (ps F_n01r50) 309 0 I_n01r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n49 : Ext F_n01r50 309 0 2 :=
  (runD V_n01r50.down c_n01w121.down (by decide) (by decide))

private def F_n01r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (307, 3)]
private def I_n01r51 : List (ℕ × ℕ) := [(0, 1), (3, 1737065668902), (1737065668904, 1737065668905), (1740840763095, 1740840763096), (1740840763098, 3477906431997), (3477906431999, 3477906432000)]
private def V_n01r51 : PLift (RootOK F_n01r51 I_n01r51 = true) := ⟨by decide +kernel⟩
private def c_n01w122 : PLift ((go 2 F_n01r51 (pp F_n01r51) (ps F_n01r51) 309 0 I_n01r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n50 : Ext F_n01r51 309 0 2 :=
  (runD V_n01r51.down c_n01w122.down (by decide) (by decide))

private def F_n01r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (307, 4)]
private def I_n01r52 : List (ℕ × ℕ) := [(0, 1), (3, 533279160473640), (533279160473642, 533279160473643), (534438114270165, 534438114270166), (534438114270168, 1067717274743805), (1067717274743807, 1067717274743808)]
private def V_n01r52 : PLift (RootOK F_n01r52 I_n01r52 = true) := ⟨by decide +kernel⟩
private def c_n01w123 : PLift ((go 2 F_n01r52 (pp F_n01r52) (ps F_n01r52) 309 0 I_n01r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n51 : Ext F_n01r52 309 0 2 :=
  (runD V_n01r52.down c_n01w123.down (by decide) (by decide))

private def c_n01w124 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 309 311 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (311, 1)]
private def I_n01r53 : List (ℕ × ℕ) := [(0, 1), (3, 18668778), (18668780, 18668781), (18711315, 18711316), (18711318, 37380093), (37380095, 37380096)]
private def V_n01r53 : PLift (RootOK F_n01r53 I_n01r53 = true) := ⟨by decide +kernel⟩
private def c_n01w125 : PLift ((go 2 F_n01r53 (pp F_n01r53) (ps F_n01r53) 313 0 I_n01r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n52 : Ext F_n01r53 313 0 2 :=
  (runD V_n01r53.down c_n01w125.down (by decide) (by decide))

private def F_n01r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (311, 2)]
private def I_n01r54 : List (ℕ × ℕ) := [(0, 1), (3, 5806110696), (5806110698, 5806110699), (5819218965, 5819218966), (5819218968, 11625329661), (11625329663, 11625329664)]
private def V_n01r54 : PLift (RootOK F_n01r54 I_n01r54 = true) := ⟨by decide +kernel⟩
private def c_n01w126 : PLift ((go 2 F_n01r54 (pp F_n01r54) (ps F_n01r54) 313 0 I_n01r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n53 : Ext F_n01r54 313 0 2 :=
  (runD V_n01r54.down c_n01w126.down (by decide) (by decide))

private def F_n01r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (311, 3)]
private def I_n01r55 : List (ℕ × ℕ) := [(0, 1), (3, 1805700547194), (1805700547196, 1805700547197), (1809777098115, 1809777098116), (1809777098118, 3615477645309), (3615477645311, 3615477645312)]
private def V_n01r55 : PLift (RootOK F_n01r55 I_n01r55 = true) := ⟨by decide +kernel⟩
private def c_n01w127 : PLift ((go 2 F_n01r55 (pp F_n01r55) (ps F_n01r55) 313 0 I_n01r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n54 : Ext F_n01r55 313 0 2 :=
  (runD V_n01r55.down c_n01w127.down (by decide) (by decide))

private def F_n01r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (311, 4)]
private def I_n01r56 : List (ℕ × ℕ) := [(0, 1), (3, 561572870298072), (561572870298074, 561572870298075), (562840677513765, 562840677513766), (562840677513768, 1124413547811837), (1124413547811839, 1124413547811840)]
private def V_n01r56 : PLift (RootOK F_n01r56 I_n01r56 = true) := ⟨by decide +kernel⟩
private def c_n01w128 : PLift ((go 2 F_n01r56 (pp F_n01r56) (ps F_n01r56) 313 0 I_n01r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n55 : Ext F_n01r56 313 0 2 :=
  (runD V_n01r56.down c_n01w128.down (by decide) (by decide))

private def F_n01r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (313, 1)]
private def I_n01r57 : List (ℕ × ℕ) := [(0, 1), (3, 18788064), (18788066, 18788067), (18831645, 18831646), (18831648, 37619709), (37619711, 37619712)]
private def V_n01r57 : PLift (RootOK F_n01r57 I_n01r57 = true) := ⟨by decide +kernel⟩
private def c_n01w129 : PLift ((go 2 F_n01r57 (pp F_n01r57) (ps F_n01r57) 315 0 I_n01r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n56 : Ext F_n01r57 315 0 2 :=
  (runD V_n01r57.down c_n01w129.down (by decide) (by decide))

private def F_n01r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (313, 2)]
private def I_n01r58 : List (ℕ × ℕ) := [(0, 1), (3, 5880784776), (5880784778, 5880784779), (5894304885, 5894304886), (5894304888, 11775089661), (11775089663, 11775089664)]
private def V_n01r58 : PLift (RootOK F_n01r58 I_n01r58 = true) := ⟨by decide +kernel⟩
private def c_n01w130 : PLift ((go 2 F_n01r58 (pp F_n01r58) (ps F_n01r58) 315 0 I_n01r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n57 : Ext F_n01r58 315 0 2 :=
  (runD V_n01r58.down c_n01w130.down (by decide) (by decide))

private def F_n01r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (313, 3)]
private def I_n01r59 : List (ℕ × ℕ) := [(0, 1), (3, 1840685755632), (1840685755634, 1840685755635), (1844917429005, 1844917429006), (1844917429008, 3685603184637), (3685603184639, 3685603184640)]
private def V_n01r59 : PLift (RootOK F_n01r59 I_n01r59 = true) := ⟨by decide +kernel⟩
private def c_n01w131 : PLift ((go 2 F_n01r59 (pp F_n01r59) (ps F_n01r59) 315 0 I_n01r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n58 : Ext F_n01r59 315 0 2 :=
  (runD V_n01r59.down c_n01w131.down (by decide) (by decide))

private def F_n01r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (313, 4)]
private def I_n01r60 : List (ℕ × ℕ) := [(0, 1), (3, 576134641633560), (576134641633562, 576134641633563), (577459155278565, 577459155278566), (577459155278568, 1153593796912125), (1153593796912127, 1153593796912128)]
private def V_n01r60 : PLift (RootOK F_n01r60 I_n01r60 = true) := ⟨by decide +kernel⟩
private def c_n01w132 : PLift ((go 2 F_n01r60 (pp F_n01r60) (ps F_n01r60) 315 0 I_n01r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n59 : Ext F_n01r60 315 0 2 :=
  (runD V_n01r60.down c_n01w132.down (by decide) (by decide))

private def c_n01w133 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 315 317 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (317, 1)]
private def I_n01r61 : List (ℕ × ℕ) := [(0, 1), (3, 19026636), (19026638, 19026639), (19072305, 19072306), (19072308, 38098941), (38098943, 38098944)]
private def V_n01r61 : PLift (RootOK F_n01r61 I_n01r61 = true) := ⟨by decide +kernel⟩
private def c_n01w134 : PLift ((go 2 F_n01r61 (pp F_n01r61) (ps F_n01r61) 319 1671 I_n01r61 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w135 : PLift ((go 2 F_n01r61 (pp F_n01r61) (ps F_n01r61) 1671 0 I_n01r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n60 : Ext F_n01r61 319 0 2 :=
  (ext_split (runD V_n01r61.down c_n01w134.down (by decide) (by decide)) (runD V_n01r61.down c_n01w135.down (by decide) (by decide)))

private def F_n01r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (317, 2)]
private def I_n01r62 : List (ℕ × ℕ) := [(0, 1), (3, 6031564368), (6031564370, 6031564371), (6045920685, 6045920686), (6045920688, 12077485053), (12077485055, 12077485056)]
private def V_n01r62 : PLift (RootOK F_n01r62 I_n01r62 = true) := ⟨by decide +kernel⟩
private def c_n01w136 : PLift ((go 2 F_n01r62 (pp F_n01r62) (ps F_n01r62) 319 0 I_n01r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n61 : Ext F_n01r62 319 0 2 :=
  (runD V_n01r62.down c_n01w136.down (by decide) (by decide))

private def F_n01r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (317, 3)]
private def I_n01r63 : List (ℕ × ℕ) := [(0, 1), (3, 1912006025412), (1912006025414, 1912006025415), (1916556857145, 1916556857146), (1916556857148, 3828562882557), (3828562882559, 3828562882560)]
private def V_n01r63 : PLift (RootOK F_n01r63 I_n01r63 = true) := ⟨by decide +kernel⟩
private def c_n01w137 : PLift ((go 2 F_n01r63 (pp F_n01r63) (ps F_n01r63) 319 0 I_n01r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n62 : Ext F_n01r63 319 0 2 :=
  (runD V_n01r63.down c_n01w137.down (by decide) (by decide))

private def F_n01r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (317, 4)]
private def I_n01r64 : List (ℕ × ℕ) := [(0, 1), (3, 606105910176360), (606105910176362, 606105910176363), (607548523714965, 607548523714966), (607548523714968, 1213654433891325), (1213654433891327, 1213654433891328)]
private def V_n01r64 : PLift (RootOK F_n01r64 I_n01r64 = true) := ⟨by decide +kernel⟩
private def c_n01w138 : PLift ((go 2 F_n01r64 (pp F_n01r64) (ps F_n01r64) 319 0 I_n01r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n63 : Ext F_n01r64 319 0 2 :=
  (runD V_n01r64.down c_n01w138.down (by decide) (by decide))

private def c_n01w139 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 319 331 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (331, 1)]
private def I_n01r65 : List (ℕ × ℕ) := [(0, 1), (3, 19861638), (19861640, 19861641), (19914615, 19914616), (19914618, 39776253), (39776255, 39776256)]
private def V_n01r65 : PLift (RootOK F_n01r65 I_n01r65 = true) := ⟨by decide +kernel⟩
private def c_n01w140 : PLift ((go 2 F_n01r65 (pp F_n01r65) (ps F_n01r65) 333 0 I_n01r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n64 : Ext F_n01r65 333 0 2 :=
  (runD V_n01r65.down c_n01w140.down (by decide) (by decide))

private def F_n01r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (331, 2)]
private def I_n01r66 : List (ℕ × ℕ) := [(0, 1), (3, 6574322976), (6574322978, 6574322979), (6591737565, 6591737566), (6591737568, 13166060541), (13166060543, 13166060544)]
private def V_n01r66 : PLift (RootOK F_n01r66 I_n01r66 = true) := ⟨by decide +kernel⟩
private def c_n01w141 : PLift ((go 2 F_n01r66 (pp F_n01r66) (ps F_n01r66) 333 0 I_n01r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n65 : Ext F_n01r66 333 0 2 :=
  (runD V_n01r66.down c_n01w141.down (by decide) (by decide))

private def F_n01r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (331, 3)]
private def I_n01r67 : List (ℕ × ℕ) := [(0, 1), (3, 2176101025854), (2176101025856, 2176101025857), (2181865134015, 2181865134016), (2181865134018, 4357966159869), (4357966159871, 4357966159872)]
private def V_n01r67 : PLift (RootOK F_n01r67 I_n01r67 = true) := ⟨by decide +kernel⟩
private def c_n01w142 : PLift ((go 2 F_n01r67 (pp F_n01r67) (ps F_n01r67) 333 0 I_n01r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n66 : Ext F_n01r67 333 0 2 :=
  (runD V_n01r67.down c_n01w142.down (by decide) (by decide))

private def F_n01r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (331, 4)]
private def I_n01r68 : List (ℕ × ℕ) := [(0, 1), (3, 720289439678472), (720289439678474, 720289439678475), (722197359358965, 722197359358966), (722197359358968, 1442486799037437), (1442486799037439, 1442486799037440)]
private def V_n01r68 : PLift (RootOK F_n01r68 I_n01r68 = true) := ⟨by decide +kernel⟩
private def c_n01w143 : PLift ((go 2 F_n01r68 (pp F_n01r68) (ps F_n01r68) 333 0 I_n01r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n67 : Ext F_n01r68 333 0 2 :=
  (runD V_n01r68.down c_n01w143.down (by decide) (by decide))

private def c_n01w144 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 333 337 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (337, 1)]
private def I_n01r69 : List (ℕ × ℕ) := [(0, 1), (3, 20219496), (20219498, 20219499), (20275605, 20275606), (20275608, 40495101), (40495103, 40495104)]
private def V_n01r69 : PLift (RootOK F_n01r69 I_n01r69 = true) := ⟨by decide +kernel⟩
private def c_n01w145 : PLift ((go 2 F_n01r69 (pp F_n01r69) (ps F_n01r69) 339 0 I_n01r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n68 : Ext F_n01r69 339 0 2 :=
  (runD V_n01r69.down c_n01w145.down (by decide) (by decide))

private def F_n01r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (337, 2)]
private def I_n01r70 : List (ℕ × ℕ) := [(0, 1), (3, 6814090968), (6814090970, 6814090971), (6832878885, 6832878886), (6832878888, 13646969853), (13646969855, 13646969856)]
private def V_n01r70 : PLift (RootOK F_n01r70 I_n01r70 = true) := ⟨by decide +kernel⟩
private def c_n01w146 : PLift ((go 2 F_n01r70 (pp F_n01r70) (ps F_n01r70) 339 0 I_n01r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n69 : Ext F_n01r70 339 0 2 :=
  (runD V_n01r70.down c_n01w146.down (by decide) (by decide))

private def F_n01r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (337, 3)]
private def I_n01r71 : List (ℕ × ℕ) := [(0, 1), (3, 2296348777032), (2296348777034, 2296348777035), (2302680184245, 2302680184246), (2302680184248, 4599028961277), (4599028961279, 4599028961280)]
private def V_n01r71 : PLift (RootOK F_n01r71 I_n01r71 = true) := ⟨by decide +kernel⟩
private def c_n01w147 : PLift ((go 2 F_n01r71 (pp F_n01r71) (ps F_n01r71) 339 0 I_n01r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n70 : Ext F_n01r71 339 0 2 :=
  (runD V_n01r71.down c_n01w147.down (by decide) (by decide))

private def F_n01r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (337, 4)]
private def I_n01r72 : List (ℕ × ℕ) := [(0, 1), (3, 773869537980600), (773869537980602, 773869537980603), (776003222090565, 776003222090566), (776003222090568, 1549872760071165), (1549872760071167, 1549872760071168)]
private def V_n01r72 : PLift (RootOK F_n01r72 I_n01r72 = true) := ⟨by decide +kernel⟩
private def c_n01w148 : PLift ((go 2 F_n01r72 (pp F_n01r72) (ps F_n01r72) 339 0 I_n01r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n71 : Ext F_n01r72 339 0 2 :=
  (runD V_n01r72.down c_n01w148.down (by decide) (by decide))

private def c_n01w149 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 339 347 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (347, 1)]
private def I_n01r73 : List (ℕ × ℕ) := [(0, 1), (3, 20815926), (20815928, 20815929), (20877255, 20877256), (20877258, 41693181), (41693183, 41693184)]
private def V_n01r73 : PLift (RootOK F_n01r73 I_n01r73 = true) := ⟨by decide +kernel⟩
private def c_n01w150 : PLift ((go 2 F_n01r73 (pp F_n01r73) (ps F_n01r73) 349 0 I_n01r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n72 : Ext F_n01r73 349 0 2 :=
  (runD V_n01r73.down c_n01w150.down (by decide) (by decide))

private def F_n01r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (347, 2)]
private def I_n01r74 : List (ℕ × ℕ) := [(0, 1), (3, 7223247168), (7223247170, 7223247171), (7244407485, 7244407486), (7244407488, 14467654653), (14467654655, 14467654656)]
private def V_n01r74 : PLift (RootOK F_n01r74 I_n01r74 = true) := ⟨by decide +kernel⟩
private def c_n01w151 : PLift ((go 2 F_n01r74 (pp F_n01r74) (ps F_n01r74) 349 0 I_n01r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n73 : Ext F_n01r74 349 0 2 :=
  (runD V_n01r74.down c_n01w151.down (by decide) (by decide))

private def F_n01r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (347, 3)]
private def I_n01r75 : List (ℕ × ℕ) := [(0, 1), (3, 2506466888142), (2506466888144, 2506466888145), (2513809397295, 2513809397296), (2513809397298, 5020276285437), (5020276285439, 5020276285440)]
private def V_n01r75 : PLift (RootOK F_n01r75 I_n01r75 = true) := ⟨by decide +kernel⟩
private def c_n01w152 : PLift ((go 2 F_n01r75 (pp F_n01r75) (ps F_n01r75) 349 0 I_n01r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n74 : Ext F_n01r75 349 0 2 :=
  (runD V_n01r75.down c_n01w152.down (by decide) (by decide))

private def F_n01r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (347, 4)]
private def I_n01r76 : List (ℕ × ℕ) := [(0, 1), (3, 869744010306120), (869744010306122, 869744010306123), (872291860861365, 872291860861366), (872291860861368, 1742035871167485), (1742035871167487, 1742035871167488)]
private def V_n01r76 : PLift (RootOK F_n01r76 I_n01r76 = true) := ⟨by decide +kernel⟩
private def c_n01w153 : PLift ((go 2 F_n01r76 (pp F_n01r76) (ps F_n01r76) 349 0 I_n01r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n75 : Ext F_n01r76 349 0 2 :=
  (runD V_n01r76.down c_n01w153.down (by decide) (by decide))

private def F_n01r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (349, 1)]
private def I_n01r77 : List (ℕ × ℕ) := [(0, 1), (3, 20935212), (20935214, 20935215), (20997585, 20997586), (20997588, 41932797), (41932799, 41932800)]
private def V_n01r77 : PLift (RootOK F_n01r77 I_n01r77 = true) := ⟨by decide +kernel⟩
private def c_n01w154 : PLift ((go 2 F_n01r77 (pp F_n01r77) (ps F_n01r77) 351 0 I_n01r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n76 : Ext F_n01r77 351 0 2 :=
  (runD V_n01r77.down c_n01w154.down (by decide) (by decide))

private def F_n01r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (349, 2)]
private def I_n01r78 : List (ℕ × ℕ) := [(0, 1), (3, 7306509840), (7306509842, 7306509843), (7328157165, 7328157166), (7328157168, 14634667005), (14634667007, 14634667008)]
private def V_n01r78 : PLift (RootOK F_n01r78 I_n01r78 = true) := ⟨by decide +kernel⟩
private def c_n01w155 : PLift ((go 2 F_n01r78 (pp F_n01r78) (ps F_n01r78) 351 0 I_n01r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n77 : Ext F_n01r78 351 0 2 :=
  (runD V_n01r78.down c_n01w155.down (by decide) (by decide))

private def F_n01r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (349, 3)]
private def I_n01r79 : List (ℕ × ℕ) := [(0, 1), (3, 2549972055012), (2549972055014, 2549972055015), (2557526850585, 2557526850586), (2557526850588, 5107498905597), (5107498905599, 5107498905600)]
private def V_n01r79 : PLift (RootOK F_n01r79 I_n01r79 = true) := ⟨by decide +kernel⟩
private def c_n01w156 : PLift ((go 2 F_n01r79 (pp F_n01r79) (ps F_n01r79) 351 0 I_n01r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n78 : Ext F_n01r79 351 0 2 :=
  (runD V_n01r79.down c_n01w156.down (by decide) (by decide))

private def F_n01r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (349, 4)]
private def I_n01r80 : List (ℕ × ℕ) := [(0, 1), (3, 889940247320040), (889940247320042, 889940247320043), (892576870854165, 892576870854166), (892576870854168, 1782517118174205), (1782517118174207, 1782517118174208)]
private def V_n01r80 : PLift (RootOK F_n01r80 I_n01r80 = true) := ⟨by decide +kernel⟩
private def c_n01w157 : PLift ((go 2 F_n01r80 (pp F_n01r80) (ps F_n01r80) 351 0 I_n01r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n79 : Ext F_n01r80 351 0 2 :=
  (runD V_n01r80.down c_n01w157.down (by decide) (by decide))

private def c_n01w158 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 351 353 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (353, 1)]
private def I_n01r81 : List (ℕ × ℕ) := [(0, 1), (3, 21173784), (21173786, 21173787), (21238245, 21238246), (21238248, 42412029), (42412031, 42412032)]
private def V_n01r81 : PLift (RootOK F_n01r81 I_n01r81 = true) := ⟨by decide +kernel⟩
private def c_n01w159 : PLift ((go 2 F_n01r81 (pp F_n01r81) (ps F_n01r81) 355 0 I_n01r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n80 : Ext F_n01r81 355 0 2 :=
  (runD V_n01r81.down c_n01w159.down (by decide) (by decide))

private def F_n01r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (353, 2)]
private def I_n01r82 : List (ℕ × ℕ) := [(0, 1), (3, 7474466616), (7474466618, 7474466619), (7497100485, 7497100486), (7497100488, 14971567101), (14971567103, 14971567104)]
private def V_n01r82 : PLift (RootOK F_n01r82 I_n01r82 = true) := ⟨by decide +kernel⟩
private def c_n01w160 : PLift ((go 2 F_n01r82 (pp F_n01r82) (ps F_n01r82) 355 0 I_n01r82 [[345, 137, 369, 318, 109, 57, 156, 153, 145, 25, 5, 2]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n81 : Ext F_n01r82 355 0 2 :=
  (runD V_n01r82.down c_n01w160.down (by decide) (by decide))

private def F_n01r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (353, 3)]
private def I_n01r83 : List (ℕ × ℕ) := [(0, 1), (3, 2638486836312), (2638486836314, 2638486836315), (2646476471205, 2646476471206), (2646476471208, 5284963307517), (5284963307519, 5284963307520)]
private def V_n01r83 : PLift (RootOK F_n01r83 I_n01r83 = true) := ⟨by decide +kernel⟩
private def c_n01w161 : PLift ((go 2 F_n01r83 (pp F_n01r83) (ps F_n01r83) 355 0 I_n01r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n82 : Ext F_n01r83 355 0 2 :=
  (runD V_n01r83.down c_n01w161.down (by decide) (by decide))

private def F_n01r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (353, 4)]
private def I_n01r84 : List (ℕ × ℕ) := [(0, 1), (3, 931385853339000), (931385853339002, 931385853339003), (934206194335365, 934206194335366), (934206194335368, 1865592047674365), (1865592047674367, 1865592047674368)]
private def V_n01r84 : PLift (RootOK F_n01r84 I_n01r84 = true) := ⟨by decide +kernel⟩
private def c_n01w162 : PLift ((go 2 F_n01r84 (pp F_n01r84) (ps F_n01r84) 355 0 I_n01r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n83 : Ext F_n01r84 355 0 2 :=
  (runD V_n01r84.down c_n01w162.down (by decide) (by decide))

private def c_n01w163 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 355 359 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (359, 1)]
private def I_n01r85 : List (ℕ × ℕ) := [(0, 1), (3, 21531642), (21531644, 21531645), (21599235, 21599236), (21599238, 43130877), (43130879, 43130880)]
private def V_n01r85 : PLift (RootOK F_n01r85 I_n01r85 = true) := ⟨by decide +kernel⟩
private def c_n01w164 : PLift ((go 2 F_n01r85 (pp F_n01r85) (ps F_n01r85) 361 0 I_n01r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n84 : Ext F_n01r85 361 0 2 :=
  (runD V_n01r85.down c_n01w164.down (by decide) (by decide))

private def F_n01r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (359, 2)]
private def I_n01r86 : List (ℕ × ℕ) := [(0, 1), (3, 7729980360), (7729980362, 7729980363), (7754125365, 7754125366), (7754125368, 15484105725), (15484105727, 15484105728)]
private def V_n01r86 : PLift (RootOK F_n01r86 I_n01r86 = true) := ⟨by decide +kernel⟩
private def c_n01w165 : PLift ((go 2 F_n01r86 (pp F_n01r86) (ps F_n01r86) 361 0 I_n01r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n85 : Ext F_n01r86 361 0 2 :=
  (runD V_n01r86.down c_n01w165.down (by decide) (by decide))

private def F_n01r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (359, 3)]
private def I_n01r87 : List (ℕ × ℕ) := [(0, 1), (3, 2775063070122), (2775063070124, 2775063070125), (2783731006035, 2783731006036), (2783731006038, 5558794076157), (5558794076159, 5558794076160)]
private def V_n01r87 : PLift (RootOK F_n01r87 I_n01r87 = true) := ⟨by decide +kernel⟩
private def c_n01w166 : PLift ((go 2 F_n01r87 (pp F_n01r87) (ps F_n01r87) 361 0 I_n01r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n86 : Ext F_n01r87 361 0 2 :=
  (runD V_n01r87.down c_n01w166.down (by decide) (by decide))

private def F_n01r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (359, 4)]
private def I_n01r88 : List (ℕ × ℕ) := [(0, 1), (3, 996247642294680), (996247642294682, 996247642294683), (999359431166565, 999359431166566), (999359431166568, 1995607073461245), (1995607073461247, 1995607073461248)]
private def V_n01r88 : PLift (RootOK F_n01r88 I_n01r88 = true) := ⟨by decide +kernel⟩
private def c_n01w167 : PLift ((go 2 F_n01r88 (pp F_n01r88) (ps F_n01r88) 361 0 I_n01r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n87 : Ext F_n01r88 361 0 2 :=
  (runD V_n01r88.down c_n01w167.down (by decide) (by decide))

private def c_n01w168 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 361 367 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (367, 1)]
private def I_n01r89 : List (ℕ × ℕ) := [(0, 1), (3, 22008786), (22008788, 22008789), (22080555, 22080556), (22080558, 44089341), (44089343, 44089344)]
private def V_n01r89 : PLift (RootOK F_n01r89 I_n01r89 = true) := ⟨by decide +kernel⟩
private def c_n01w169 : PLift ((go 2 F_n01r89 (pp F_n01r89) (ps F_n01r89) 369 0 I_n01r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n88 : Ext F_n01r89 369 0 2 :=
  (runD V_n01r89.down c_n01w169.down (by decide) (by decide))

private def F_n01r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (367, 2)]
private def I_n01r90 : List (ℕ × ℕ) := [(0, 1), (3, 8077345368), (8077345370, 8077345371), (8103563685, 8103563686), (8103563688, 16180909053), (16180909055, 16180909056)]
private def V_n01r90 : PLift (RootOK F_n01r90 I_n01r90 = true) := ⟨by decide +kernel⟩
private def c_n01w170 : PLift ((go 2 F_n01r90 (pp F_n01r90) (ps F_n01r90) 369 0 I_n01r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n89 : Ext F_n01r90 369 0 2 :=
  (runD V_n01r90.down c_n01w170.down (by decide) (by decide))

private def F_n01r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (367, 3)]
private def I_n01r91 : List (ℕ × ℕ) := [(0, 1), (3, 2964385870962), (2964385870964, 2964385870965), (2974007872395, 2974007872396), (2974007872398, 5938393743357), (5938393743359, 5938393743360)]
private def V_n01r91 : PLift (RootOK F_n01r91 I_n01r91 = true) := ⟨by decide +kernel⟩
private def c_n01w171 : PLift ((go 2 F_n01r91 (pp F_n01r91) (ps F_n01r91) 369 0 I_n01r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n90 : Ext F_n01r91 369 0 2 :=
  (runD V_n01r91.down c_n01w171.down (by decide) (by decide))

private def F_n01r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (367, 4)]
private def I_n01r92 : List (ℕ × ℕ) := [(0, 1), (3, 1087929614763960), (1087929614763962, 1087929614763963), (1091460889168965, 1091460889168966), (1091460889168968, 2179390503932925), (2179390503932927, 2179390503932928)]
private def V_n01r92 : PLift (RootOK F_n01r92 I_n01r92 = true) := ⟨by decide +kernel⟩
private def c_n01w172 : PLift ((go 2 F_n01r92 (pp F_n01r92) (ps F_n01r92) 369 0 I_n01r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n91 : Ext F_n01r92 369 0 2 :=
  (runD V_n01r92.down c_n01w172.down (by decide) (by decide))

private def c_n01w173 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 369 373 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (373, 1)]
private def I_n01r93 : List (ℕ × ℕ) := [(0, 1), (3, 22366644), (22366646, 22366647), (22441545, 22441546), (22441548, 44808189), (44808191, 44808192)]
private def V_n01r93 : PLift (RootOK F_n01r93 I_n01r93 = true) := ⟨by decide +kernel⟩
private def c_n01w174 : PLift ((go 2 F_n01r93 (pp F_n01r93) (ps F_n01r93) 375 0 I_n01r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n92 : Ext F_n01r93 375 0 2 :=
  (runD V_n01r93.down c_n01w174.down (by decide) (by decide))

private def F_n01r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (373, 2)]
private def I_n01r94 : List (ℕ × ℕ) := [(0, 1), (3, 8342879136), (8342879138, 8342879139), (8370696285, 8370696286), (8370696288, 16713575421), (16713575423, 16713575424)]
private def V_n01r94 : PLift (RootOK F_n01r94 I_n01r94 = true) := ⟨by decide +kernel⟩
private def c_n01w175 : PLift ((go 2 F_n01r94 (pp F_n01r94) (ps F_n01r94) 375 0 I_n01r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n93 : Ext F_n01r94 375 0 2 :=
  (runD V_n01r94.down c_n01w175.down (by decide) (by decide))

private def F_n01r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (373, 3)]
private def I_n01r95 : List (ℕ × ℕ) := [(0, 1), (3, 3111894038652), (3111894038654, 3111894038655), (3122269714305, 3122269714306), (3122269714308, 6234163752957), (6234163752959, 6234163752960)]
private def V_n01r95 : PLift (RootOK F_n01r95 I_n01r95 = true) := ⟨by decide +kernel⟩
private def c_n01w176 : PLift ((go 2 F_n01r95 (pp F_n01r95) (ps F_n01r95) 375 0 I_n01r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n94 : Ext F_n01r95 375 0 2 :=
  (runD V_n01r95.down c_n01w176.down (by decide) (by decide))

private def F_n01r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (373, 4)]
private def I_n01r96 : List (ℕ × ℕ) := [(0, 1), (3, 1160736476538120), (1160736476538122, 1160736476538123), (1164606603435765, 1164606603435766), (1164606603435768, 2325343079973885), (2325343079973887, 2325343079973888)]
private def V_n01r96 : PLift (RootOK F_n01r96 I_n01r96 = true) := ⟨by decide +kernel⟩
private def c_n01w177 : PLift ((go 2 F_n01r96 (pp F_n01r96) (ps F_n01r96) 375 0 I_n01r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n95 : Ext F_n01r96 375 0 2 :=
  (runD V_n01r96.down c_n01w177.down (by decide) (by decide))

private def c_n01w178 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 375 379 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (379, 1)]
private def I_n01r97 : List (ℕ × ℕ) := [(0, 1), (3, 22724502), (22724504, 22724505), (22802535, 22802536), (22802538, 45527037), (45527039, 45527040)]
private def V_n01r97 : PLift (RootOK F_n01r97 I_n01r97 = true) := ⟨by decide +kernel⟩
private def c_n01w179 : PLift ((go 2 F_n01r97 (pp F_n01r97) (ps F_n01r97) 381 0 I_n01r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n96 : Ext F_n01r97 381 0 2 :=
  (runD V_n01r97.down c_n01w179.down (by decide) (by decide))

private def F_n01r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (379, 2)]
private def I_n01r98 : List (ℕ × ℕ) := [(0, 1), (3, 8612707200), (8612707202, 8612707203), (8642160765, 8642160766), (8642160768, 17254867965), (17254867967, 17254867968)]
private def V_n01r98 : PLift (RootOK F_n01r98 I_n01r98 = true) := ⟨by decide +kernel⟩
private def c_n01w180 : PLift ((go 2 F_n01r98 (pp F_n01r98) (ps F_n01r98) 381 0 I_n01r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n97 : Ext F_n01r98 381 0 2 :=
  (runD V_n01r98.down c_n01w180.down (by decide) (by decide))

private def F_n01r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (379, 3)]
private def I_n01r99 : List (ℕ × ℕ) := [(0, 1), (3, 3264216149742), (3264216149744, 3264216149745), (3275378929935, 3275378929936), (3275378929938, 6539595079677), (6539595079679, 6539595079680)]
private def V_n01r99 : PLift (RootOK F_n01r99 I_n01r99 = true) := ⟨by decide +kernel⟩
private def c_n01w181 : PLift ((go 2 F_n01r99 (pp F_n01r99) (ps F_n01r99) 381 0 I_n01r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n98 : Ext F_n01r99 381 0 2 :=
  (runD V_n01r99.down c_n01w181.down (by decide) (by decide))

private def F_n01r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (379, 4)]
private def I_n01r100 : List (ℕ × ℕ) := [(0, 1), (3, 1237137920873160), (1237137920873162, 1237137920873163), (1241368614445365, 1241368614445366), (1241368614445368, 2478506535318525), (2478506535318527, 2478506535318528)]
private def V_n01r100 : PLift (RootOK F_n01r100 I_n01r100 = true) := ⟨by decide +kernel⟩
private def c_n01w182 : PLift ((go 2 F_n01r100 (pp F_n01r100) (ps F_n01r100) 381 0 I_n01r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n99 : Ext F_n01r100 381 0 2 :=
  (runD V_n01r100.down c_n01w182.down (by decide) (by decide))

private def c_n01w183 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 381 383 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (383, 1)]
private def I_n01r101 : List (ℕ × ℕ) := [(0, 1), (3, 22963074), (22963076, 22963077), (23043195, 23043196), (23043198, 46006269), (46006271, 46006272)]
private def V_n01r101 : PLift (RootOK F_n01r101 I_n01r101 = true) := ⟨by decide +kernel⟩
private def c_n01w184 : PLift ((go 2 F_n01r101 (pp F_n01r101) (ps F_n01r101) 385 0 I_n01r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n100 : Ext F_n01r101 385 0 2 :=
  (runD V_n01r101.down c_n01w184.down (by decide) (by decide))

private def F_n01r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (383, 2)]
private def I_n01r102 : List (ℕ × ℕ) := [(0, 1), (3, 8794978296), (8794978298, 8794978299), (8825543685, 8825543686), (8825543688, 17620521981), (17620521983, 17620521984)]
private def V_n01r102 : PLift (RootOK F_n01r102 I_n01r102 = true) := ⟨by decide +kernel⟩
private def c_n01w185 : PLift ((go 2 F_n01r102 (pp F_n01r102) (ps F_n01r102) 385 0 I_n01r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n101 : Ext F_n01r102 385 0 2 :=
  (runD V_n01r102.down c_n01w185.down (by decide) (by decide))

private def F_n01r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (383, 3)]
private def I_n01r103 : List (ℕ × ℕ) := [(0, 1), (3, 3368476808322), (3368476808324, 3368476808325), (3380183231355, 3380183231356), (3380183231358, 6748660039677), (6748660039679, 6748660039680)]
private def V_n01r103 : PLift (RootOK F_n01r103 I_n01r103 = true) := ⟨by decide +kernel⟩
private def c_n01w186 : PLift ((go 2 F_n01r103 (pp F_n01r103) (ps F_n01r103) 385 0 I_n01r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n102 : Ext F_n01r103 385 0 2 :=
  (runD V_n01r103.down c_n01w186.down (by decide) (by decide))

private def F_n01r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (383, 4)]
private def I_n01r104 : List (ℕ × ℕ) := [(0, 1), (3, 1290126617708280), (1290126617708282, 1290126617708283), (1294610177608965, 1294610177608966), (1294610177608968, 2584736795317245), (2584736795317247, 2584736795317248)]
private def V_n01r104 : PLift (RootOK F_n01r104 I_n01r104 = true) := ⟨by decide +kernel⟩
private def c_n01w187 : PLift ((go 2 F_n01r104 (pp F_n01r104) (ps F_n01r104) 385 0 I_n01r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n103 : Ext F_n01r104 385 0 2 :=
  (runD V_n01r104.down c_n01w187.down (by decide) (by decide))

private def c_n01w188 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 385 389 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (389, 1)]
private def I_n01r105 : List (ℕ × ℕ) := [(0, 1), (3, 23320932), (23320934, 23320935), (23404185, 23404186), (23404188, 46725117), (46725119, 46725120)]
private def V_n01r105 : PLift (RootOK F_n01r105 I_n01r105 = true) := ⟨by decide +kernel⟩
private def c_n01w189 : PLift ((go 2 F_n01r105 (pp F_n01r105) (ps F_n01r105) 391 0 I_n01r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n104 : Ext F_n01r105 391 0 2 :=
  (runD V_n01r105.down c_n01w189.down (by decide) (by decide))

private def F_n01r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (389, 2)]
private def I_n01r106 : List (ℕ × ℕ) := [(0, 1), (3, 9071963520), (9071963522, 9071963523), (9104227965, 9104227966), (9104227968, 18176191485), (18176191487, 18176191488)]
private def V_n01r106 : PLift (RootOK F_n01r106 I_n01r106 = true) := ⟨by decide +kernel⟩
private def c_n01w190 : PLift ((go 2 F_n01r106 (pp F_n01r106) (ps F_n01r106) 391 0 I_n01r106 [[379, 138, 235, 63, 161, 162, 149, 75, 24, 8, 7, 2]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n105 : Ext F_n01r106 391 0 2 :=
  (runD V_n01r106.down c_n01w190.down (by decide) (by decide))

private def F_n01r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (389, 3)]
private def I_n01r107 : List (ℕ × ℕ) := [(0, 1), (3, 3528993930252), (3528993930254, 3528993930255), (3541544678385, 3541544678386), (3541544678388, 7070538608637), (7070538608639, 7070538608640)]
private def V_n01r107 : PLift (RootOK F_n01r107 I_n01r107 = true) := ⟨by decide +kernel⟩
private def c_n01w191 : PLift ((go 2 F_n01r107 (pp F_n01r107) (ps F_n01r107) 391 0 I_n01r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n106 : Ext F_n01r107 391 0 2 :=
  (runD V_n01r107.down c_n01w191.down (by decide) (by decide))

private def F_n01r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (389, 4)]
private def I_n01r108 : List (ℕ × ℕ) := [(0, 1), (3, 1372778638989000), (1372778638989002, 1372778638989003), (1377660879891765, 1377660879891766), (1377660879891768, 2750439518880765), (2750439518880767, 2750439518880768)]
private def V_n01r108 : PLift (RootOK F_n01r108 I_n01r108 = true) := ⟨by decide +kernel⟩
private def c_n01w192 : PLift ((go 2 F_n01r108 (pp F_n01r108) (ps F_n01r108) 391 0 I_n01r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n107 : Ext F_n01r108 391 0 2 :=
  (runD V_n01r108.down c_n01w192.down (by decide) (by decide))

private def c_n01w193 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 391 397 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (397, 1)]
private def I_n01r109 : List (ℕ × ℕ) := [(0, 1), (3, 23798076), (23798078, 23798079), (23885505, 23885506), (23885508, 47683581), (47683583, 47683584)]
private def V_n01r109 : PLift (RootOK F_n01r109 I_n01r109 = true) := ⟨by decide +kernel⟩
private def c_n01w194 : PLift ((go 2 F_n01r109 (pp F_n01r109) (ps F_n01r109) 399 0 I_n01r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n108 : Ext F_n01r109 399 0 2 :=
  (runD V_n01r109.down c_n01w194.down (by decide) (by decide))

private def F_n01r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (397, 2)]
private def I_n01r110 : List (ℕ × ℕ) := [(0, 1), (3, 9447957168), (9447957170, 9447957171), (9482545485, 9482545486), (9482545488, 18930502653), (18930502655, 18930502656)]
private def V_n01r110 : PLift (RootOK F_n01r110 I_n01r110 = true) := ⟨by decide +kernel⟩
private def c_n01w195 : PLift ((go 2 F_n01r110 (pp F_n01r110) (ps F_n01r110) 399 0 I_n01r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n109 : Ext F_n01r110 399 0 2 :=
  (runD V_n01r110.down c_n01w195.down (by decide) (by decide))

private def F_n01r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (397, 3)]
private def I_n01r111 : List (ℕ × ℕ) := [(0, 1), (3, 3750839116692), (3750839116694, 3750839116695), (3764570557545, 3764570557546), (3764570557548, 7515409674237), (7515409674239, 7515409674240)]
private def V_n01r111 : PLift (RootOK F_n01r111 I_n01r111 = true) := ⟨by decide +kernel⟩
private def c_n01w196 : PLift ((go 2 F_n01r111 (pp F_n01r111) (ps F_n01r111) 399 0 I_n01r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n110 : Ext F_n01r111 399 0 2 :=
  (runD V_n01r111.down c_n01w196.down (by decide) (by decide))

private def F_n01r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (397, 4)]
private def I_n01r112 : List (ℕ × ℕ) := [(0, 1), (3, 1489083129447720), (1489083129447722, 1489083129447723), (1494534511345365, 1494534511345366), (1494534511345368, 2983617640793085), (2983617640793087, 2983617640793088)]
private def V_n01r112 : PLift (RootOK F_n01r112 I_n01r112 = true) := ⟨by decide +kernel⟩
private def c_n01w197 : PLift ((go 2 F_n01r112 (pp F_n01r112) (ps F_n01r112) 399 0 I_n01r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n111 : Ext F_n01r112 399 0 2 :=
  (runD V_n01r112.down c_n01w197.down (by decide) (by decide))

private def c_n01w198 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 399 401 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (401, 1)]
private def I_n01r113 : List (ℕ × ℕ) := [(0, 1), (3, 24036648), (24036650, 24036651), (24126165, 24126166), (24126168, 48162813), (48162815, 48162816)]
private def V_n01r113 : PLift (RootOK F_n01r113 I_n01r113 = true) := ⟨by decide +kernel⟩
private def c_n01w199 : PLift ((go 2 F_n01r113 (pp F_n01r113) (ps F_n01r113) 403 0 I_n01r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n112 : Ext F_n01r113 403 0 2 :=
  (runD V_n01r113.down c_n01w199.down (by decide) (by decide))

private def F_n01r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (401, 2)]
private def I_n01r114 : List (ℕ × ℕ) := [(0, 1), (3, 9638816856), (9638816858, 9638816859), (9674592165, 9674592166), (9674592168, 19313409021), (19313409023, 19313409024)]
private def V_n01r114 : PLift (RootOK F_n01r114 I_n01r114 = true) := ⟨by decide +kernel⟩
private def c_n01w200 : PLift ((go 2 F_n01r114 (pp F_n01r114) (ps F_n01r114) 403 0 I_n01r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n113 : Ext F_n01r114 403 0 2 :=
  (runD V_n01r114.down c_n01w200.down (by decide) (by decide))

private def F_n01r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (401, 3)]
private def I_n01r115 : List (ℕ × ℕ) := [(0, 1), (3, 3865165680264), (3865165680266, 3865165680267), (3879511458165, 3879511458166), (3879511458168, 7744677138429), (7744677138431, 7744677138432)]
private def V_n01r115 : PLift (RootOK F_n01r115 I_n01r115 = true) := ⟨by decide +kernel⟩
private def c_n01w201 : PLift ((go 2 F_n01r115 (pp F_n01r115) (ps F_n01r115) 403 0 I_n01r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n114 : Ext F_n01r115 403 0 2 :=
  (runD V_n01r115.down c_n01w201.down (by decide) (by decide))

private def F_n01r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (401, 4)]
private def I_n01r116 : List (ℕ × ℕ) := [(0, 1), (3, 1549931437906872), (1549931437906874, 1549931437906875), (1555684094724165, 1555684094724166), (1555684094724168, 3105615532631037), (3105615532631039, 3105615532631040)]
private def V_n01r116 : PLift (RootOK F_n01r116 I_n01r116 = true) := ⟨by decide +kernel⟩
private def c_n01w202 : PLift ((go 2 F_n01r116 (pp F_n01r116) (ps F_n01r116) 403 0 I_n01r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n115 : Ext F_n01r116 403 0 2 :=
  (runD V_n01r116.down c_n01w202.down (by decide) (by decide))

private def c_n01w203 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 403 409 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (409, 1)]
private def I_n01r117 : List (ℕ × ℕ) := [(0, 1), (3, 24513792), (24513794, 24513795), (24607485, 24607486), (24607488, 49121277), (49121279, 49121280)]
private def V_n01r117 : PLift (RootOK F_n01r117 I_n01r117 = true) := ⟨by decide +kernel⟩
private def c_n01w204 : PLift ((go 2 F_n01r117 (pp F_n01r117) (ps F_n01r117) 411 0 I_n01r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n116 : Ext F_n01r117 411 0 2 :=
  (runD V_n01r117.down c_n01w204.down (by decide) (by decide))

private def F_n01r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (409, 2)]
private def I_n01r118 : List (ℕ × ℕ) := [(0, 1), (3, 10026261960), (10026261962, 10026261963), (10064461365, 10064461366), (10064461368, 20090723325), (20090723327, 20090723328)]
private def V_n01r118 : PLift (RootOK F_n01r118 I_n01r118 = true) := ⟨by decide +kernel⟩
private def c_n01w205 : PLift ((go 2 F_n01r118 (pp F_n01r118) (ps F_n01r118) 411 0 I_n01r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n117 : Ext F_n01r118 411 0 2 :=
  (runD V_n01r118.down c_n01w205.down (by decide) (by decide))

private def F_n01r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (409, 3)]
private def I_n01r119 : List (ℕ × ℕ) := [(0, 1), (3, 4100741262672), (4100741262674, 4100741262675), (4116364698285, 4116364698286), (4116364698288, 8217105960957), (8217105960959, 8217105960960)]
private def V_n01r119 : PLift (RootOK F_n01r119 I_n01r119 = true) := ⟨by decide +kernel⟩
private def c_n01w206 : PLift ((go 2 F_n01r119 (pp F_n01r119) (ps F_n01r119) 411 0 I_n01r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n118 : Ext F_n01r119 411 0 2 :=
  (runD V_n01r119.down c_n01w206.down (by decide) (by decide))

private def F_n01r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (409, 4)]
private def I_n01r120 : List (ℕ × ℕ) := [(0, 1), (3, 1677203176553880), (1677203176553882, 1677203176553883), (1683593161598565, 1683593161598566), (1683593161598568, 3360796338152445), (3360796338152447, 3360796338152448)]
private def V_n01r120 : PLift (RootOK F_n01r120 I_n01r120 = true) := ⟨by decide +kernel⟩
private def c_n01w207 : PLift ((go 2 F_n01r120 (pp F_n01r120) (ps F_n01r120) 411 0 I_n01r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n119 : Ext F_n01r120 411 0 2 :=
  (runD V_n01r120.down c_n01w207.down (by decide) (by decide))

private def c_n01w208 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 411 419 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (419, 1)]
private def I_n01r121 : List (ℕ × ℕ) := [(0, 1), (3, 25110222), (25110224, 25110225), (25209135, 25209136), (25209138, 50319357), (50319359, 50319360)]
private def V_n01r121 : PLift (RootOK F_n01r121 I_n01r121 = true) := ⟨by decide +kernel⟩
private def c_n01w209 : PLift ((go 2 F_n01r121 (pp F_n01r121) (ps F_n01r121) 421 0 I_n01r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n120 : Ext F_n01r121 421 0 2 :=
  (runD V_n01r121.down c_n01w209.down (by decide) (by decide))

private def F_n01r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (419, 2)]
private def I_n01r122 : List (ℕ × ℕ) := [(0, 1), (3, 10521304080), (10521304082, 10521304083), (10562627565, 10562627566), (10562627568, 21083931645), (21083931647, 21083931648)]
private def V_n01r122 : PLift (RootOK F_n01r122 I_n01r122 = true) := ⟨by decide +kernel⟩
private def c_n01w210 : PLift ((go 2 F_n01r122 (pp F_n01r122) (ps F_n01r122) 421 0 I_n01r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n121 : Ext F_n01r122 421 0 2 :=
  (runD V_n01r122.down c_n01w210.down (by decide) (by decide))

private def F_n01r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (419, 3)]
private def I_n01r123 : List (ℕ × ℕ) := [(0, 1), (3, 4408426530582), (4408426530584, 4408426530585), (4425740949735, 4425740949736), (4425740949738, 8834167480317), (8834167480319, 8834167480320)]
private def V_n01r123 : PLift (RootOK F_n01r123 I_n01r123 = true) := ⟨by decide +kernel⟩
private def c_n01w211 : PLift ((go 2 F_n01r123 (pp F_n01r123) (ps F_n01r123) 421 0 I_n01r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n122 : Ext F_n01r123 421 0 2 :=
  (runD V_n01r123.down c_n01w211.down (by decide) (by decide))

private def F_n01r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (419, 4)]
private def I_n01r124 : List (ℕ × ℕ) := [(0, 1), (3, 1847130716434920), (1847130716434922, 1847130716434923), (1854385457938965, 1854385457938966), (1854385457938968, 3701516174373885), (3701516174373887, 3701516174373888)]
private def V_n01r124 : PLift (RootOK F_n01r124 I_n01r124 = true) := ⟨by decide +kernel⟩
private def c_n01w212 : PLift ((go 2 F_n01r124 (pp F_n01r124) (ps F_n01r124) 421 0 I_n01r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n123 : Ext F_n01r124 421 0 2 :=
  (runD V_n01r124.down c_n01w212.down (by decide) (by decide))

private def F_n01r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (421, 1)]
private def I_n01r125 : List (ℕ × ℕ) := [(0, 1), (3, 25229508), (25229510, 25229511), (25329465, 25329466), (25329468, 50558973), (50558975, 50558976)]
private def V_n01r125 : PLift (RootOK F_n01r125 I_n01r125 = true) := ⟨by decide +kernel⟩
private def c_n01w213 : PLift ((go 2 F_n01r125 (pp F_n01r125) (ps F_n01r125) 423 0 I_n01r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n124 : Ext F_n01r125 423 0 2 :=
  (runD V_n01r125.down c_n01w213.down (by decide) (by decide))

private def F_n01r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (421, 2)]
private def I_n01r126 : List (ℕ × ℕ) := [(0, 1), (3, 10621743936), (10621743938, 10621743939), (10663704765, 10663704766), (10663704768, 21285448701), (21285448703, 21285448704)]
private def V_n01r126 : PLift (RootOK F_n01r126 I_n01r126 = true) := ⟨by decide +kernel⟩
private def c_n01w214 : PLift ((go 2 F_n01r126 (pp F_n01r126) (ps F_n01r126) 423 0 I_n01r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n125 : Ext F_n01r126 423 0 2 :=
  (runD V_n01r126.down c_n01w214.down (by decide) (by decide))

private def F_n01r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (421, 3)]
private def I_n01r127 : List (ℕ × ℕ) := [(0, 1), (3, 4471754318124), (4471754318126, 4471754318127), (4489419706065, 4489419706066), (4489419706068, 8961174024189), (8961174024191, 8961174024192)]
private def V_n01r127 : PLift (RootOK F_n01r127 I_n01r127 = true) := ⟨by decide +kernel⟩
private def c_n01w215 : PLift ((go 2 F_n01r127 (pp F_n01r127) (ps F_n01r127) 423 0 I_n01r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n126 : Ext F_n01r127 423 0 2 :=
  (runD V_n01r127.down c_n01w215.down (by decide) (by decide))

private def F_n01r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (421, 4)]
private def I_n01r128 : List (ℕ × ℕ) := [(0, 1), (3, 1882608568051272), (1882608568051274, 1882608568051275), (1890045696253365, 1890045696253366), (1890045696253368, 3772654264304637), (3772654264304639, 3772654264304640)]
private def V_n01r128 : PLift (RootOK F_n01r128 I_n01r128 = true) := ⟨by decide +kernel⟩
private def c_n01w216 : PLift ((go 2 F_n01r128 (pp F_n01r128) (ps F_n01r128) 423 0 I_n01r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n127 : Ext F_n01r128 423 0 2 :=
  (runD V_n01r128.down c_n01w216.down (by decide) (by decide))

private def c_n01w217 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 423 431 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (431, 1)]
private def I_n01r129 : List (ℕ × ℕ) := [(0, 1), (3, 25825938), (25825940, 25825941), (25931115, 25931116), (25931118, 51757053), (51757055, 51757056)]
private def V_n01r129 : PLift (RootOK F_n01r129 I_n01r129 = true) := ⟨by decide +kernel⟩
private def c_n01w218 : PLift ((go 2 F_n01r129 (pp F_n01r129) (ps F_n01r129) 433 0 I_n01r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n128 : Ext F_n01r129 433 0 2 :=
  (runD V_n01r129.down c_n01w218.down (by decide) (by decide))

private def F_n01r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (431, 2)]
private def I_n01r130 : List (ℕ × ℕ) := [(0, 1), (3, 11131100376), (11131100378, 11131100379), (11176310565, 11176310566), (11176310568, 22307410941), (22307410943, 22307410944)]
private def V_n01r130 : PLift (RootOK F_n01r130 I_n01r130 = true) := ⟨by decide +kernel⟩
private def c_n01w219 : PLift ((go 2 F_n01r130 (pp F_n01r130) (ps F_n01r130) 433 0 I_n01r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n129 : Ext F_n01r130 433 0 2 :=
  (runD V_n01r130.down c_n01w219.down (by decide) (by decide))

private def F_n01r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (431, 3)]
private def I_n01r131 : List (ℕ × ℕ) := [(0, 1), (3, 4797504383154), (4797504383156, 4797504383157), (4816989853515, 4816989853516), (4816989853518, 9614494236669), (9614494236671, 9614494236672)]
private def V_n01r131 : PLift (RootOK F_n01r131 I_n01r131 = true) := ⟨by decide +kernel⟩
private def c_n01w220 : PLift ((go 2 F_n01r131 (pp F_n01r131) (ps F_n01r131) 433 0 I_n01r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n130 : Ext F_n01r131 433 0 2 :=
  (runD V_n01r131.down c_n01w220.down (by decide) (by decide))

private def F_n01r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (431, 4)]
private def I_n01r132 : List (ℕ × ℕ) := [(0, 1), (3, 2067724389260472), (2067724389260474, 2067724389260475), (2076122626864965, 2076122626864966), (2076122626864968, 4143847016125437), (4143847016125439, 4143847016125440)]
private def V_n01r132 : PLift (RootOK F_n01r132 I_n01r132 = true) := ⟨by decide +kernel⟩
private def c_n01w221 : PLift ((go 2 F_n01r132 (pp F_n01r132) (ps F_n01r132) 433 0 I_n01r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n131 : Ext F_n01r132 433 0 2 :=
  (runD V_n01r132.down c_n01w221.down (by decide) (by decide))

private def F_n01r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (433, 1)]
private def I_n01r133 : List (ℕ × ℕ) := [(0, 1), (3, 25945224), (25945226, 25945227), (26051445, 26051446), (26051448, 51996669), (51996671, 51996672)]
private def V_n01r133 : PLift (RootOK F_n01r133 I_n01r133 = true) := ⟨by decide +kernel⟩
private def c_n01w222 : PLift ((go 2 F_n01r133 (pp F_n01r133) (ps F_n01r133) 435 0 I_n01r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n132 : Ext F_n01r133 435 0 2 :=
  (runD V_n01r133.down c_n01w222.down (by decide) (by decide))

private def F_n01r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (433, 2)]
private def I_n01r134 : List (ℕ × ℕ) := [(0, 1), (3, 11234403096), (11234403098, 11234403099), (11280275685, 11280275686), (11280275688, 22514678781), (22514678783, 22514678784)]
private def V_n01r134 : PLift (RootOK F_n01r134 I_n01r134 = true) := ⟨by decide +kernel⟩
private def c_n01w223 : PLift ((go 2 F_n01r134 (pp F_n01r134) (ps F_n01r134) 435 0 I_n01r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n133 : Ext F_n01r134 435 0 2 :=
  (runD V_n01r134.down c_n01w223.down (by decide) (by decide))

private def F_n01r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (433, 3)]
private def I_n01r135 : List (ℕ × ℕ) := [(0, 1), (3, 4864496661672), (4864496661674, 4864496661675), (4884359371605, 4884359371606), (4884359371608, 9748856033277), (9748856033279, 9748856033280)]
private def V_n01r135 : PLift (RootOK F_n01r135 I_n01r135 = true) := ⟨by decide +kernel⟩
private def c_n01w224 : PLift ((go 2 F_n01r135 (pp F_n01r135) (ps F_n01r135) 435 0 I_n01r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n134 : Ext F_n01r135 435 0 2 :=
  (runD V_n01r135.down c_n01w224.down (by decide) (by decide))

private def F_n01r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (433, 4)]
private def I_n01r136 : List (ℕ × ℕ) := [(0, 1), (3, 2106327054625080), (2106327054625082, 2106327054625083), (2114927607904965, 2114927607904966), (2114927607904968, 4221254662530045), (4221254662530047, 4221254662530048)]
private def V_n01r136 : PLift (RootOK F_n01r136 I_n01r136 = true) := ⟨by decide +kernel⟩
private def c_n01w225 : PLift ((go 2 F_n01r136 (pp F_n01r136) (ps F_n01r136) 435 0 I_n01r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n135 : Ext F_n01r136 435 0 2 :=
  (runD V_n01r136.down c_n01w225.down (by decide) (by decide))

private def c_n01w226 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 435 439 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (439, 1)]
private def I_n01r137 : List (ℕ × ℕ) := [(0, 1), (3, 26303082), (26303084, 26303085), (26412435, 26412436), (26412438, 52715517), (52715519, 52715520)]
private def V_n01r137 : PLift (RootOK F_n01r137 I_n01r137 = true) := ⟨by decide +kernel⟩
private def c_n01w227 : PLift ((go 2 F_n01r137 (pp F_n01r137) (ps F_n01r137) 441 0 I_n01r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n136 : Ext F_n01r137 441 0 2 :=
  (runD V_n01r137.down c_n01w227.down (by decide) (by decide))

private def F_n01r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (439, 2)]
private def I_n01r138 : List (ℕ × ℕ) := [(0, 1), (3, 11547174120), (11547174122, 11547174123), (11595058965, 11595058966), (11595058968, 23142233085), (23142233087, 23142233088)]
private def V_n01r138 : PLift (RootOK F_n01r138 I_n01r138 = true) := ⟨by decide +kernel⟩
private def c_n01w228 : PLift ((go 2 F_n01r138 (pp F_n01r138) (ps F_n01r138) 441 0 I_n01r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n137 : Ext F_n01r138 441 0 2 :=
  (runD V_n01r138.down c_n01w228.down (by decide) (by decide))

private def F_n01r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (439, 3)]
private def I_n01r139 : List (ℕ × ℕ) := [(0, 1), (3, 5069209559802), (5069209559804, 5069209559805), (5090230885635, 5090230885636), (5090230885638, 10159440445437), (10159440445439, 10159440445440)]
private def V_n01r139 : PLift (RootOK F_n01r139 I_n01r139 = true) := ⟨by decide +kernel⟩
private def c_n01w229 : PLift ((go 2 F_n01r139 (pp F_n01r139) (ps F_n01r139) 441 0 I_n01r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n138 : Ext F_n01r139 441 0 2 :=
  (runD V_n01r139.down c_n01w229.down (by decide) (by decide))

private def F_n01r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (439, 4)]
private def I_n01r140 : List (ℕ × ℕ) := [(0, 1), (3, 2225382996874200), (2225382996874202, 2225382996874203), (2234611358793765, 2234611358793766), (2234611358793768, 4459994355667965), (4459994355667967, 4459994355667968)]
private def V_n01r140 : PLift (RootOK F_n01r140 I_n01r140 = true) := ⟨by decide +kernel⟩
private def c_n01w230 : PLift ((go 2 F_n01r140 (pp F_n01r140) (ps F_n01r140) 441 0 I_n01r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n139 : Ext F_n01r140 441 0 2 :=
  (runD V_n01r140.down c_n01w230.down (by decide) (by decide))

private def c_n01w231 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 441 443 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (443, 1)]
private def I_n01r141 : List (ℕ × ℕ) := [(0, 1), (3, 26541654), (26541656, 26541657), (26653095, 26653096), (26653098, 53194749), (53194751, 53194752)]
private def V_n01r141 : PLift (RootOK F_n01r141 I_n01r141 = true) := ⟨by decide +kernel⟩
private def c_n01w232 : PLift ((go 2 F_n01r141 (pp F_n01r141) (ps F_n01r141) 445 0 I_n01r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n140 : Ext F_n01r141 445 0 2 :=
  (runD V_n01r141.down c_n01w232.down (by decide) (by decide))

private def F_n01r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (443, 2)]
private def I_n01r142 : List (ℕ × ℕ) := [(0, 1), (3, 11758073856), (11758073858, 11758073859), (11807321085, 11807321086), (11807321088, 23565394941), (23565394943, 23565394944)]
private def V_n01r142 : PLift (RootOK F_n01r142 I_n01r142 = true) := ⟨by decide +kernel⟩
private def c_n01w233 : PLift ((go 2 F_n01r142 (pp F_n01r142) (ps F_n01r142) 445 0 I_n01r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n141 : Ext F_n01r142 445 0 2 :=
  (runD V_n01r142.down c_n01w233.down (by decide) (by decide))

private def F_n01r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (443, 3)]
private def I_n01r143 : List (ℕ × ℕ) := [(0, 1), (3, 5208826839342), (5208826839344, 5208826839345), (5230643240655, 5230643240656), (5230643240658, 10439470079997), (10439470079999, 10439470080000)]
private def V_n01r143 : PLift (RootOK F_n01r143 I_n01r143 = true) := ⟨by decide +kernel⟩
private def c_n01w234 : PLift ((go 2 F_n01r143 (pp F_n01r143) (ps F_n01r143) 445 0 I_n01r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n142 : Ext F_n01r143 445 0 2 :=
  (runD V_n01r143.down c_n01w234.down (by decide) (by decide))

private def F_n01r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (443, 4)]
private def I_n01r144 : List (ℕ × ℕ) := [(0, 1), (3, 2307510289949640), (2307510289949642, 2307510289949643), (2317174955610165, 2317174955610166), (2317174955610168, 4624685245559805), (4624685245559807, 4624685245559808)]
private def V_n01r144 : PLift (RootOK F_n01r144 I_n01r144 = true) := ⟨by decide +kernel⟩
private def c_n01w235 : PLift ((go 2 F_n01r144 (pp F_n01r144) (ps F_n01r144) 445 0 I_n01r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n143 : Ext F_n01r144 445 0 2 :=
  (runD V_n01r144.down c_n01w235.down (by decide) (by decide))

private def c_n01w236 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 445 449 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (449, 1)]
private def I_n01r145 : List (ℕ × ℕ) := [(0, 1), (3, 26899512), (26899514, 26899515), (27014085, 27014086), (27014088, 53913597), (53913599, 53913600)]
private def V_n01r145 : PLift (RootOK F_n01r145 I_n01r145 = true) := ⟨by decide +kernel⟩
private def c_n01w237 : PLift ((go 2 F_n01r145 (pp F_n01r145) (ps F_n01r145) 451 0 I_n01r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n144 : Ext F_n01r145 451 0 2 :=
  (runD V_n01r145.down c_n01w237.down (by decide) (by decide))

private def F_n01r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (449, 2)]
private def I_n01r146 : List (ℕ × ℕ) := [(0, 1), (3, 12078002040), (12078002042, 12078002043), (12129324165, 12129324166), (12129324168, 24207326205), (24207326207, 24207326208)]
private def V_n01r146 : PLift (RootOK F_n01r146 I_n01r146 = true) := ⟨by decide +kernel⟩
private def c_n01w238 : PLift ((go 2 F_n01r146 (pp F_n01r146) (ps F_n01r146) 451 0 I_n01r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n145 : Ext F_n01r146 451 0 2 :=
  (runD V_n01r146.down c_n01w238.down (by decide) (by decide))

private def F_n01r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (449, 3)]
private def I_n01r147 : List (ℕ × ℕ) := [(0, 1), (3, 5423023037112), (5423023037114, 5423023037115), (5446066550085, 5446066550086), (5446066550088, 10869089587197), (10869089587199, 10869089587200)]
private def V_n01r147 : PLift (RootOK F_n01r147 I_n01r147 = true) := ⟨by decide +kernel⟩
private def c_n01w239 : PLift ((go 2 F_n01r147 (pp F_n01r147) (ps F_n01r147) 451 0 I_n01r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n146 : Ext F_n01r147 451 0 2 :=
  (runD V_n01r147.down c_n01w239.down (by decide) (by decide))

private def F_n01r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (449, 4)]
private def I_n01r148 : List (ℕ × ℕ) := [(0, 1), (3, 2434937343784440), (2434937343784442, 2434937343784443), (2445283880988165, 2445283880988166), (2445283880988168, 4880221224772605), (4880221224772607, 4880221224772608)]
private def V_n01r148 : PLift (RootOK F_n01r148 I_n01r148 = true) := ⟨by decide +kernel⟩
private def c_n01w240 : PLift ((go 2 F_n01r148 (pp F_n01r148) (ps F_n01r148) 451 0 I_n01r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n147 : Ext F_n01r148 451 0 2 :=
  (runD V_n01r148.down c_n01w240.down (by decide) (by decide))

private def c_n01w241 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 451 457 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (457, 1)]
private def I_n01r149 : List (ℕ × ℕ) := [(0, 1), (3, 27376656), (27376658, 27376659), (27495405, 27495406), (27495408, 54872061), (54872063, 54872064)]
private def V_n01r149 : PLift (RootOK F_n01r149 I_n01r149 = true) := ⟨by decide +kernel⟩
private def c_n01w242 : PLift ((go 2 F_n01r149 (pp F_n01r149) (ps F_n01r149) 459 0 I_n01r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n148 : Ext F_n01r149 459 0 2 :=
  (runD V_n01r149.down c_n01w242.down (by decide) (by decide))

private def F_n01r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (457, 2)]
private def I_n01r150 : List (ℕ × ℕ) := [(0, 1), (3, 12511252968), (12511252970, 12511252971), (12565400085, 12565400086), (12565400088, 25076653053), (25076653055, 25076653056)]
private def V_n01r150 : PLift (RootOK F_n01r150 I_n01r150 = true) := ⟨by decide +kernel⟩
private def c_n01w243 : PLift ((go 2 F_n01r150 (pp F_n01r150) (ps F_n01r150) 459 0 I_n01r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n149 : Ext F_n01r150 459 0 2 :=
  (runD V_n01r150.down c_n01w243.down (by decide) (by decide))

private def F_n01r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (457, 3)]
private def I_n01r151 : List (ℕ × ℕ) := [(0, 1), (3, 5717642727552), (5717642727554, 5717642727555), (5742387838845, 5742387838846), (5742387838848, 11460030566397), (11460030566399, 11460030566400)]
private def V_n01r151 : PLift (RootOK F_n01r151 I_n01r151 = true) := ⟨by decide +kernel⟩
private def c_n01w244 : PLift ((go 2 F_n01r151 (pp F_n01r151) (ps F_n01r151) 459 0 I_n01r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n150 : Ext F_n01r151 459 0 2 :=
  (runD V_n01r151.down c_n01w244.down (by decide) (by decide))

private def F_n01r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (457, 4)]
private def I_n01r152 : List (ℕ × ℕ) := [(0, 1), (3, 2612962726612440), (2612962726612442, 2612962726612443), (2624271242352165, 2624271242352166), (2624271242352168, 5237233968964605), (5237233968964607, 5237233968964608)]
private def V_n01r152 : PLift (RootOK F_n01r152 I_n01r152 = true) := ⟨by decide +kernel⟩
private def c_n01w245 : PLift ((go 2 F_n01r152 (pp F_n01r152) (ps F_n01r152) 459 0 I_n01r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n151 : Ext F_n01r152 459 0 2 :=
  (runD V_n01r152.down c_n01w245.down (by decide) (by decide))

private def c_n01w246 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 459 461 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (461, 1)]
private def I_n01r153 : List (ℕ × ℕ) := [(0, 1), (3, 27615228), (27615230, 27615231), (27736065, 27736066), (27736068, 55351293), (55351295, 55351296)]
private def V_n01r153 : PLift (RootOK F_n01r153 I_n01r153 = true) := ⟨by decide +kernel⟩
private def c_n01w247 : PLift ((go 2 F_n01r153 (pp F_n01r153) (ps F_n01r153) 463 0 I_n01r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n152 : Ext F_n01r153 463 0 2 :=
  (runD V_n01r153.down c_n01w247.down (by decide) (by decide))

private def F_n01r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (461, 2)]
private def I_n01r154 : List (ℕ × ℕ) := [(0, 1), (3, 12730741296), (12730741298, 12730741299), (12786325965, 12786325966), (12786325968, 25517067261), (25517067263, 25517067264)]
private def V_n01r154 : PLift (RootOK F_n01r154 I_n01r154 = true) := ⟨by decide +kernel⟩
private def c_n01w248 : PLift ((go 2 F_n01r154 (pp F_n01r154) (ps F_n01r154) 463 0 I_n01r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n153 : Ext F_n01r154 463 0 2 :=
  (runD V_n01r154.down c_n01w248.down (by decide) (by decide))

private def F_n01r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (461, 3)]
private def I_n01r155 : List (ℕ × ℕ) := [(0, 1), (3, 5868871858644), (5868871858646, 5868871858647), (5894496269865, 5894496269866), (5894496269868, 11763368128509), (11763368128511, 11763368128512)]
private def V_n01r155 : PLift (RootOK F_n01r155 I_n01r155 = true) := ⟨by decide +kernel⟩
private def c_n01w249 : PLift ((go 2 F_n01r155 (pp F_n01r155) (ps F_n01r155) 463 0 I_n01r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n154 : Ext F_n01r155 463 0 2 :=
  (runD V_n01r155.down c_n01w249.down (by decide) (by decide))

private def F_n01r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (461, 4)]
private def I_n01r156 : List (ℕ × ℕ) := [(0, 1), (3, 2705549926956072), (2705549926956074, 2705549926956075), (2717362780407765, 2717362780407766), (2717362780407768, 5422912707363837), (5422912707363839, 5422912707363840)]
private def V_n01r156 : PLift (RootOK F_n01r156 I_n01r156 = true) := ⟨by decide +kernel⟩
private def c_n01w250 : PLift ((go 2 F_n01r156 (pp F_n01r156) (ps F_n01r156) 463 0 I_n01r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n155 : Ext F_n01r156 463 0 2 :=
  (runD V_n01r156.down c_n01w250.down (by decide) (by decide))

private def F_n01r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (463, 1)]
private def I_n01r157 : List (ℕ × ℕ) := [(0, 1), (3, 27734514), (27734516, 27734517), (27856395, 27856396), (27856398, 55590909), (55590911, 55590912)]
private def V_n01r157 : PLift (RootOK F_n01r157 I_n01r157 = true) := ⟨by decide +kernel⟩
private def c_n01w251 : PLift ((go 2 F_n01r157 (pp F_n01r157) (ps F_n01r157) 465 0 I_n01r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n156 : Ext F_n01r157 465 0 2 :=
  (runD V_n01r157.down c_n01w251.down (by decide) (by decide))

private def F_n01r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (463, 2)]
private def I_n01r158 : List (ℕ × ℕ) := [(0, 1), (3, 12841201176), (12841201178, 12841201179), (12897510885, 12897510886), (12897510888, 25738712061), (25738712063, 25738712064)]
private def V_n01r158 : PLift (RootOK F_n01r158 I_n01r158 = true) := ⟨by decide +kernel⟩
private def c_n01w252 : PLift ((go 2 F_n01r158 (pp F_n01r158) (ps F_n01r158) 465 0 I_n01r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n157 : Ext F_n01r158 465 0 2 :=
  (runD V_n01r158.down c_n01w252.down (by decide) (by decide))

private def F_n01r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (463, 3)]
private def I_n01r159 : List (ℕ × ℕ) := [(0, 1), (3, 5945476265682), (5945476265684, 5945476265685), (5971547539755, 5971547539756), (5971547539758, 11917023805437), (11917023805439, 11917023805440)]
private def V_n01r159 : PLift (RootOK F_n01r159 I_n01r159 = true) := ⟨by decide +kernel⟩
private def c_n01w253 : PLift ((go 2 F_n01r159 (pp F_n01r159) (ps F_n01r159) 465 0 I_n01r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n158 : Ext F_n01r159 465 0 2 :=
  (runD V_n01r159.down c_n01w253.down (by decide) (by decide))

private def F_n01r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (463, 4)]
private def I_n01r160 : List (ℕ × ℕ) := [(0, 1), (3, 2752755511131960), (2752755511131962, 2752755511131963), (2764826510906565, 2764826510906566), (2764826510906568, 5517582022038525), (5517582022038527, 5517582022038528)]
private def V_n01r160 : PLift (RootOK F_n01r160 I_n01r160 = true) := ⟨by decide +kernel⟩
private def c_n01w254 : PLift ((go 2 F_n01r160 (pp F_n01r160) (ps F_n01r160) 465 0 I_n01r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n159 : Ext F_n01r160 465 0 2 :=
  (runD V_n01r160.down c_n01w254.down (by decide) (by decide))

private def c_n01w255 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 465 467 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (467, 1)]
private def I_n01r161 : List (ℕ × ℕ) := [(0, 1), (3, 27973086), (27973088, 27973089), (28097055, 28097056), (28097058, 56070141), (56070143, 56070144)]
private def V_n01r161 : PLift (RootOK F_n01r161 I_n01r161 = true) := ⟨by decide +kernel⟩
private def c_n01w256 : PLift ((go 2 F_n01r161 (pp F_n01r161) (ps F_n01r161) 469 0 I_n01r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n160 : Ext F_n01r161 469 0 2 :=
  (runD V_n01r161.down c_n01w256.down (by decide) (by decide))

private def F_n01r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (467, 2)]
private def I_n01r162 : List (ℕ × ℕ) := [(0, 1), (3, 13063552368), (13063552370, 13063552371), (13121324685, 13121324686), (13121324688, 26184877053), (26184877055, 26184877056)]
private def V_n01r162 : PLift (RootOK F_n01r162 I_n01r162 = true) := ⟨by decide +kernel⟩
private def c_n01w257 : PLift ((go 2 F_n01r162 (pp F_n01r162) (ps F_n01r162) 469 0 I_n01r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n161 : Ext F_n01r162 469 0 2 :=
  (runD V_n01r162.down c_n01w257.down (by decide) (by decide))

private def F_n01r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (467, 3)]
private def I_n01r163 : List (ℕ × ℕ) := [(0, 1), (3, 6100679077062), (6100679077064, 6100679077065), (6127658627895, 6127658627896), (6127658627898, 12228337704957), (12228337704959, 12228337704960)]
private def V_n01r163 : PLift (RootOK F_n01r163 I_n01r163 = true) := ⟨by decide +kernel⟩
private def c_n01w258 : PLift ((go 2 F_n01r163 (pp F_n01r163) (ps F_n01r163) 469 0 I_n01r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n162 : Ext F_n01r163 469 0 2 :=
  (runD V_n01r163.down c_n01w258.down (by decide) (by decide))

private def F_n01r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (467, 4)]
private def I_n01r164 : List (ℕ × ℕ) := [(0, 1), (3, 2849017129109160), (2849017129109162, 2849017129109163), (2861616579226965, 2861616579226966), (2861616579226968, 5710633708336125), (5710633708336127, 5710633708336128)]
private def V_n01r164 : PLift (RootOK F_n01r164 I_n01r164 = true) := ⟨by decide +kernel⟩
private def c_n01w259 : PLift ((go 2 F_n01r164 (pp F_n01r164) (ps F_n01r164) 469 0 I_n01r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n163 : Ext F_n01r164 469 0 2 :=
  (runD V_n01r164.down c_n01w259.down (by decide) (by decide))

private def c_n01w260 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 469 479 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (479, 1)]
private def I_n01r165 : List (ℕ × ℕ) := [(0, 1), (3, 28688802), (28688804, 28688805), (28819035, 28819036), (28819038, 57507837), (57507839, 57507840)]
private def V_n01r165 : PLift (RootOK F_n01r165 I_n01r165 = true) := ⟨by decide +kernel⟩
private def c_n01w261 : PLift ((go 2 F_n01r165 (pp F_n01r165) (ps F_n01r165) 481 0 I_n01r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n164 : Ext F_n01r165 481 0 2 :=
  (runD V_n01r165.down c_n01w261.down (by decide) (by decide))

private def F_n01r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (479, 2)]
private def I_n01r166 : List (ℕ × ℕ) := [(0, 1), (3, 13742057400), (13742057402, 13742057403), (13804317765, 13804317766), (13804317768, 27546375165), (27546375167, 27546375168)]
private def V_n01r166 : PLift (RootOK F_n01r166 I_n01r166 = true) := ⟨by decide +kernel⟩
private def c_n01w262 : PLift ((go 2 F_n01r166 (pp F_n01r166) (ps F_n01r166) 481 0 I_n01r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n165 : Ext F_n01r166 481 0 2 :=
  (runD V_n01r166.down c_n01w262.down (by decide) (by decide))

private def F_n01r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (479, 3)]
private def I_n01r167 : List (ℕ × ℕ) := [(0, 1), (3, 6582445615842), (6582445615844, 6582445615845), (6612268209435, 6612268209436), (6612268209438, 13194713825277), (13194713825279, 13194713825280)]
private def V_n01r167 : PLift (RootOK F_n01r167 I_n01r167 = true) := ⟨by decide +kernel⟩
private def c_n01w263 : PLift ((go 2 F_n01r167 (pp F_n01r167) (ps F_n01r167) 481 0 I_n01r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n166 : Ext F_n01r167 481 0 2 :=
  (runD V_n01r167.down c_n01w263.down (by decide) (by decide))

private def F_n01r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (479, 4)]
private def I_n01r168 : List (ℕ × ℕ) := [(0, 1), (3, 3152991450109560), (3152991450109562, 3152991450109563), (3167276472319365, 3167276472319366), (3167276472319368, 6320267922428925), (6320267922428927, 6320267922428928)]
private def V_n01r168 : PLift (RootOK F_n01r168 I_n01r168 = true) := ⟨by decide +kernel⟩
private def c_n01w264 : PLift ((go 2 F_n01r168 (pp F_n01r168) (ps F_n01r168) 481 0 I_n01r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n167 : Ext F_n01r168 481 0 2 :=
  (runD V_n01r168.down c_n01w264.down (by decide) (by decide))

private def c_n01w265 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 481 487 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (487, 1)]
private def I_n01r169 : List (ℕ × ℕ) := [(0, 1), (3, 29165946), (29165948, 29165949), (29300355, 29300356), (29300358, 58466301), (58466303, 58466304)]
private def V_n01r169 : PLift (RootOK F_n01r169 I_n01r169 = true) := ⟨by decide +kernel⟩
private def c_n01w266 : PLift ((go 2 F_n01r169 (pp F_n01r169) (ps F_n01r169) 489 0 I_n01r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n168 : Ext F_n01r169 489 0 2 :=
  (runD V_n01r169.down c_n01w266.down (by decide) (by decide))

private def F_n01r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (487, 2)]
private def I_n01r170 : List (ℕ × ℕ) := [(0, 1), (3, 14203936968), (14203936970, 14203936971), (14269272885, 14269272886), (14269272888, 28473209853), (28473209855, 28473209856)]
private def V_n01r170 : PLift (RootOK F_n01r170 I_n01r170 = true) := ⟨by decide +kernel⟩
private def c_n01w267 : PLift ((go 2 F_n01r170 (pp F_n01r170) (ps F_n01r170) 489 0 I_n01r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n169 : Ext F_n01r170 489 0 2 :=
  (runD V_n01r170.down c_n01w267.down (by decide) (by decide))

private def F_n01r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (487, 3)]
private def I_n01r171 : List (ℕ × ℕ) := [(0, 1), (3, 6917317424682), (6917317424684, 6917317424685), (6949135894995, 6949135894996), (6949135894998, 13866453319677), (13866453319679, 13866453319680)]
private def V_n01r171 : PLift (RootOK F_n01r171 I_n01r171 = true) := ⟨by decide +kernel⟩
private def c_n01w268 : PLift ((go 2 F_n01r171 (pp F_n01r171) (ps F_n01r171) 489 0 I_n01r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n170 : Ext F_n01r171 489 0 2 :=
  (runD V_n01r171.down c_n01w268.down (by decide) (by decide))

private def F_n01r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (487, 4)]
private def I_n01r172 : List (ℕ × ℕ) := [(0, 1), (3, 3368733585941400), (3368733585941402, 3368733585941403), (3384229180862565, 3384229180862566), (3384229180862568, 6752962766803965), (6752962766803967, 6752962766803968)]
private def V_n01r172 : PLift (RootOK F_n01r172 I_n01r172 = true) := ⟨by decide +kernel⟩
private def c_n01w269 : PLift ((go 2 F_n01r172 (pp F_n01r172) (ps F_n01r172) 489 0 I_n01r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n171 : Ext F_n01r172 489 0 2 :=
  (runD V_n01r172.down c_n01w269.down (by decide) (by decide))

private def c_n01w270 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 489 491 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (491, 1)]
private def I_n01r173 : List (ℕ × ℕ) := [(0, 1), (3, 29404518), (29404520, 29404521), (29541015, 29541016), (29541018, 58945533), (58945535, 58945536)]
private def V_n01r173 : PLift (RootOK F_n01r173 I_n01r173 = true) := ⟨by decide +kernel⟩
private def c_n01w271 : PLift ((go 2 F_n01r173 (pp F_n01r173) (ps F_n01r173) 493 0 I_n01r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n172 : Ext F_n01r173 493 0 2 :=
  (runD V_n01r173.down c_n01w271.down (by decide) (by decide))

private def F_n01r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (491, 2)]
private def I_n01r174 : List (ℕ × ℕ) := [(0, 1), (3, 14437739616), (14437739618, 14437739619), (14504638365, 14504638366), (14504638368, 28942377981), (28942377983, 28942377984)]
private def V_n01r174 : PLift (RootOK F_n01r174 I_n01r174 = true) := ⟨by decide +kernel⟩
private def c_n01w272 : PLift ((go 2 F_n01r174 (pp F_n01r174) (ps F_n01r174) 493 0 I_n01r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n173 : Ext F_n01r174 493 0 2 :=
  (runD V_n01r174.down c_n01w272.down (by decide) (by decide))

private def F_n01r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (491, 3)]
private def I_n01r175 : List (ℕ × ℕ) := [(0, 1), (3, 7088930272734), (7088930272736, 7088930272737), (7121777437215, 7121777437216), (7121777437218, 14210707709949), (14210707709951, 14210707709952)]
private def V_n01r175 : PLift (RootOK F_n01r175 I_n01r175 = true) := ⟨by decide +kernel⟩
private def c_n01w273 : PLift ((go 2 F_n01r175 (pp F_n01r175) (ps F_n01r175) 493 0 I_n01r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n174 : Ext F_n01r175 493 0 2 :=
  (runD V_n01r175.down c_n01w273.down (by decide) (by decide))

private def F_n01r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (491, 4)]
private def I_n01r176 : List (ℕ × ℕ) := [(0, 1), (3, 3480664764033672), (3480664764033674, 3480664764033675), (3496792721672565, 3496792721672566), (3496792721672568, 6977457485706237), (6977457485706239, 6977457485706240)]
private def V_n01r176 : PLift (RootOK F_n01r176 I_n01r176 = true) := ⟨by decide +kernel⟩
private def c_n01w274 : PLift ((go 2 F_n01r176 (pp F_n01r176) (ps F_n01r176) 493 0 I_n01r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n175 : Ext F_n01r176 493 0 2 :=
  (runD V_n01r176.down c_n01w274.down (by decide) (by decide))

private def c_n01w275 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 493 499 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (499, 1)]
private def I_n01r177 : List (ℕ × ℕ) := [(0, 1), (3, 29881662), (29881664, 29881665), (30022335, 30022336), (30022338, 59903997), (59903999, 59904000)]
private def V_n01r177 : PLift (RootOK F_n01r177 I_n01r177 = true) := ⟨by decide +kernel⟩
private def c_n01w276 : PLift ((go 2 F_n01r177 (pp F_n01r177) (ps F_n01r177) 501 0 I_n01r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n176 : Ext F_n01r177 501 0 2 :=
  (runD V_n01r177.down c_n01w276.down (by decide) (by decide))

private def F_n01r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (499, 2)]
private def I_n01r178 : List (ℕ × ℕ) := [(0, 1), (3, 14911070640), (14911070642, 14911070643), (14981145165, 14981145166), (14981145168, 29892215805), (29892215807, 29892215808)]
private def V_n01r178 : PLift (RootOK F_n01r178 I_n01r178 = true) := ⟨by decide +kernel⟩
private def c_n01w277 : PLift ((go 2 F_n01r178 (pp F_n01r178) (ps F_n01r178) 501 0 I_n01r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n177 : Ext F_n01r178 501 0 2 :=
  (runD V_n01r178.down c_n01w277.down (by decide) (by decide))

private def F_n01r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (499, 3)]
private def I_n01r179 : List (ℕ × ℕ) := [(0, 1), (3, 7440624370662), (7440624370664, 7440624370665), (7475591437335, 7475591437336), (7475591437338, 14916215807997), (14916215807999, 14916215808000)]
private def V_n01r179 : PLift (RootOK F_n01r179 I_n01r179 = true) := ⟨by decide +kernel⟩
private def c_n01w278 : PLift ((go 2 F_n01r179 (pp F_n01r179) (ps F_n01r179) 501 0 I_n01r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n178 : Ext F_n01r179 501 0 2 :=
  (runD V_n01r179.down c_n01w278.down (by decide) (by decide))

private def F_n01r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (499, 4)]
private def I_n01r180 : List (ℕ × ℕ) := [(0, 1), (3, 3712871561081640), (3712871561081642, 3712871561081643), (3730320127230165, 3730320127230166), (3730320127230168, 7443191688311805), (7443191688311807, 7443191688311808)]
private def V_n01r180 : PLift (RootOK F_n01r180 I_n01r180 = true) := ⟨by decide +kernel⟩
private def c_n01w279 : PLift ((go 2 F_n01r180 (pp F_n01r180) (ps F_n01r180) 501 0 I_n01r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n179 : Ext F_n01r180 501 0 2 :=
  (runD V_n01r180.down c_n01w279.down (by decide) (by decide))

private def c_n01w280 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 501 503 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (503, 1)]
private def I_n01r181 : List (ℕ × ℕ) := [(0, 1), (3, 30120234), (30120236, 30120237), (30262995, 30262996), (30262998, 60383229), (60383231, 60383232)]
private def V_n01r181 : PLift (RootOK F_n01r181 I_n01r181 = true) := ⟨by decide +kernel⟩
private def c_n01w281 : PLift ((go 2 F_n01r181 (pp F_n01r181) (ps F_n01r181) 505 0 I_n01r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n180 : Ext F_n01r181 505 0 2 :=
  (runD V_n01r181.down c_n01w281.down (by decide) (by decide))

private def F_n01r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (503, 2)]
private def I_n01r182 : List (ℕ × ℕ) := [(0, 1), (3, 15150599016), (15150599018, 15150599019), (15222286485, 15222286486), (15222286488, 30372885501), (30372885503, 30372885504)]
private def V_n01r182 : PLift (RootOK F_n01r182 I_n01r182 = true) := ⟨by decide +kernel⟩
private def c_n01w282 : PLift ((go 2 F_n01r182 (pp F_n01r182) (ps F_n01r182) 505 0 I_n01r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n181 : Ext F_n01r182 505 0 2 :=
  (runD V_n01r182.down c_n01w282.down (by decide) (by decide))

private def F_n01r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (503, 3)]
private def I_n01r183 : List (ℕ × ℕ) := [(0, 1), (3, 7620751426362), (7620751426364, 7620751426365), (7656810101955, 7656810101956), (7656810101958, 15277561528317), (15277561528319, 15277561528320)]
private def V_n01r183 : PLift (RootOK F_n01r183 I_n01r183 = true) := ⟨by decide +kernel⟩
private def c_n01w283 : PLift ((go 2 F_n01r183 (pp F_n01r183) (ps F_n01r183) 505 0 I_n01r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n182 : Ext F_n01r183 505 0 2 :=
  (runD V_n01r183.down c_n01w283.down (by decide) (by decide))

private def F_n01r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (503, 4)]
private def I_n01r184 : List (ℕ × ℕ) := [(0, 1), (3, 3833237967581400), (3833237967581402, 3833237967581403), (3851375481283365, 3851375481283366), (3851375481283368, 7684613448864765), (7684613448864767, 7684613448864768)]
private def V_n01r184 : PLift (RootOK F_n01r184 I_n01r184 = true) := ⟨by decide +kernel⟩
private def c_n01w284 : PLift ((go 2 F_n01r184 (pp F_n01r184) (ps F_n01r184) 505 0 I_n01r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n183 : Ext F_n01r184 505 0 2 :=
  (runD V_n01r184.down c_n01w284.down (by decide) (by decide))

private def c_n01w285 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 505 509 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (509, 1)]
private def I_n01r185 : List (ℕ × ℕ) := [(0, 1), (3, 30478092), (30478094, 30478095), (30623985, 30623986), (30623988, 61102077), (61102079, 61102080)]
private def V_n01r185 : PLift (RootOK F_n01r185 I_n01r185 = true) := ⟨by decide +kernel⟩
private def c_n01w286 : PLift ((go 2 F_n01r185 (pp F_n01r185) (ps F_n01r185) 511 0 I_n01r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n184 : Ext F_n01r185 511 0 2 :=
  (runD V_n01r185.down c_n01w286.down (by decide) (by decide))

private def F_n01r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (509, 2)]
private def I_n01r186 : List (ℕ × ℕ) := [(0, 1), (3, 15513470160), (15513470162, 15513470163), (15587608365, 15587608366), (15587608368, 31101078525), (31101078527, 31101078528)]
private def V_n01r186 : PLift (RootOK F_n01r186 I_n01r186 = true) := ⟨by decide +kernel⟩
private def c_n01w287 : PLift ((go 2 F_n01r186 (pp F_n01r186) (ps F_n01r186) 511 0 I_n01r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n185 : Ext F_n01r186 511 0 2 :=
  (runD V_n01r186.down c_n01w287.down (by decide) (by decide))

private def F_n01r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (509, 3)]
private def I_n01r187 : List (ℕ × ℕ) := [(0, 1), (3, 7896356432772), (7896356432774, 7896356432775), (7934092657785, 7934092657786), (7934092657788, 15830449090557), (15830449090559, 15830449090560)]
private def V_n01r187 : PLift (RootOK F_n01r187 I_n01r187 = true) := ⟨by decide +kernel⟩
private def c_n01w288 : PLift ((go 2 F_n01r187 (pp F_n01r187) (ps F_n01r187) 511 0 I_n01r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n186 : Ext F_n01r187 511 0 2 :=
  (runD V_n01r187.down c_n01w288.down (by decide) (by decide))

private def c_n01w289 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 511 521 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (521, 1)]
private def I_n01r188 : List (ℕ × ℕ) := [(0, 1), (3, 31193808), (31193810, 31193811), (31345965, 31345966), (31345968, 62539773), (62539775, 62539776)]
private def V_n01r188 : PLift (RootOK F_n01r188 I_n01r188 = true) := ⟨by decide +kernel⟩
private def c_n01w290 : PLift ((go 2 F_n01r188 (pp F_n01r188) (ps F_n01r188) 523 0 I_n01r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n187 : Ext F_n01r188 523 0 2 :=
  (runD V_n01r188.down c_n01w290.down (by decide) (by decide))

private def F_n01r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (521, 2)]
private def I_n01r189 : List (ℕ × ℕ) := [(0, 1), (3, 16252095336), (16252095338, 16252095339), (16331247765, 16331247766), (16331247768, 32583343101), (32583343103, 32583343104)]
private def V_n01r189 : PLift (RootOK F_n01r189 I_n01r189 = true) := ⟨by decide +kernel⟩
private def c_n01w291 : PLift ((go 2 F_n01r189 (pp F_n01r189) (ps F_n01r189) 523 0 I_n01r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n188 : Ext F_n01r189 523 0 2 :=
  (runD V_n01r189.down c_n01w291.down (by decide) (by decide))

private def F_n01r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (521, 3)]
private def I_n01r190 : List (ℕ × ℕ) := [(0, 1), (3, 8467341791424), (8467341791426, 8467341791427), (8508580085565, 8508580085566), (8508580085568, 16975921876989), (16975921876991, 16975921876992)]
private def V_n01r190 : PLift (RootOK F_n01r190 I_n01r190 = true) := ⟨by decide +kernel⟩
private def c_n01w292 : PLift ((go 2 F_n01r190 (pp F_n01r190) (ps F_n01r190) 523 0 I_n01r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n189 : Ext F_n01r190 523 0 2 :=
  (runD V_n01r190.down c_n01w292.down (by decide) (by decide))

private def F_n01r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (523, 1)]
private def I_n01r191 : List (ℕ × ℕ) := [(0, 1), (3, 31313094), (31313096, 31313097), (31466295, 31466296), (31466298, 62779389), (62779391, 62779392)]
private def V_n01r191 : PLift (RootOK F_n01r191 I_n01r191 = true) := ⟨by decide +kernel⟩
private def c_n01w293 : PLift ((go 2 F_n01r191 (pp F_n01r191) (ps F_n01r191) 525 0 I_n01r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n190 : Ext F_n01r191 525 0 2 :=
  (runD V_n01r191.down c_n01w293.down (by decide) (by decide))

private def F_n01r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (523, 2)]
private def I_n01r192 : List (ℕ × ℕ) := [(0, 1), (3, 16376869536), (16376869538, 16376869539), (16456872285, 16456872286), (16456872288, 32833741821), (32833741823, 32833741824)]
private def V_n01r192 : PLift (RootOK F_n01r192 I_n01r192 = true) := ⟨by decide +kernel⟩
private def c_n01w294 : PLift ((go 2 F_n01r192 (pp F_n01r192) (ps F_n01r192) 525 0 I_n01r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n191 : Ext F_n01r192 525 0 2 :=
  (runD V_n01r192.down c_n01w294.down (by decide) (by decide))

private def F_n01r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (523, 3)]
private def I_n01r193 : List (ℕ × ℕ) := [(0, 1), (3, 8565102888702), (8565102888704, 8565102888705), (8606944205055, 8606944205056), (8606944205058, 17172047093757), (17172047093759, 17172047093760)]
private def V_n01r193 : PLift (RootOK F_n01r193 I_n01r193 = true) := ⟨by decide +kernel⟩
private def c_n01w295 : PLift ((go 2 F_n01r193 (pp F_n01r193) (ps F_n01r193) 525 0 I_n01r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n192 : Ext F_n01r193 525 0 2 :=
  (runD V_n01r193.down c_n01w295.down (by decide) (by decide))

private def c_n01w296 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 525 541 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (541, 1)]
private def I_n01r194 : List (ℕ × ℕ) := [(0, 1), (3, 32386668), (32386670, 32386671), (32549265, 32549266), (32549268, 64935933), (64935935, 64935936)]
private def V_n01r194 : PLift (RootOK F_n01r194 I_n01r194 = true) := ⟨by decide +kernel⟩
private def c_n01w297 : PLift ((go 2 F_n01r194 (pp F_n01r194) (ps F_n01r194) 543 0 I_n01r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n193 : Ext F_n01r194 543 0 2 :=
  (runD V_n01r194.down c_n01w297.down (by decide) (by decide))

private def F_n01r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (541, 2)]
private def I_n01r195 : List (ℕ × ℕ) := [(0, 1), (3, 17521308816), (17521308818, 17521308819), (17609152365, 17609152366), (17609152368, 35130461181), (35130461183, 35130461184)]
private def V_n01r195 : PLift (RootOK F_n01r195 I_n01r195 = true) := ⟨by decide +kernel⟩
private def c_n01w298 : PLift ((go 2 F_n01r195 (pp F_n01r195) (ps F_n01r195) 543 0 I_n01r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n194 : Ext F_n01r195 543 0 2 :=
  (runD V_n01r195.down c_n01w298.down (by decide) (by decide))

private def F_n01r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (541, 3)]
private def I_n01r196 : List (ℕ × ℕ) := [(0, 1), (3, 9479028190884), (9479028190886, 9479028190887), (9526551429465, 9526551429466), (9526551429468, 19005579620349), (19005579620351, 19005579620352)]
private def V_n01r196 : PLift (RootOK F_n01r196 I_n01r196 = true) := ⟨by decide +kernel⟩
private def c_n01w299 : PLift ((go 2 F_n01r196 (pp F_n01r196) (ps F_n01r196) 543 0 I_n01r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n195 : Ext F_n01r196 543 0 2 :=
  (runD V_n01r196.down c_n01w299.down (by decide) (by decide))

private def c_n01w300 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 543 547 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (547, 1)]
private def I_n01r197 : List (ℕ × ℕ) := [(0, 1), (3, 32744526), (32744528, 32744529), (32910255, 32910256), (32910258, 65654781), (65654783, 65654784)]
private def V_n01r197 : PLift (RootOK F_n01r197 I_n01r197 = true) := ⟨by decide +kernel⟩
private def c_n01w301 : PLift ((go 2 F_n01r197 (pp F_n01r197) (ps F_n01r197) 549 0 I_n01r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n196 : Ext F_n01r197 549 0 2 :=
  (runD V_n01r197.down c_n01w301.down (by decide) (by decide))

private def F_n01r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (547, 2)]
private def I_n01r198 : List (ℕ × ℕ) := [(0, 1), (3, 17911377168), (17911377170, 17911377171), (18001909485, 18001909486), (18001909488, 35913286653), (35913286655, 35913286656)]
private def V_n01r198 : PLift (RootOK F_n01r198 I_n01r198 = true) := ⟨by decide +kernel⟩
private def c_n01w302 : PLift ((go 2 F_n01r198 (pp F_n01r198) (ps F_n01r198) 549 0 I_n01r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n197 : Ext F_n01r198 549 0 2 :=
  (runD V_n01r198.down c_n01w302.down (by decide) (by decide))

private def F_n01r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (547, 3)]
private def I_n01r199 : List (ℕ × ℕ) := [(0, 1), (3, 9797523432342), (9797523432344, 9797523432345), (9847044488295, 9847044488296), (9847044488298, 19644567920637), (19644567920639, 19644567920640)]
private def V_n01r199 : PLift (RootOK F_n01r199 I_n01r199 = true) := ⟨by decide +kernel⟩
private def c_n01w303 : PLift ((go 2 F_n01r199 (pp F_n01r199) (ps F_n01r199) 549 0 I_n01r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n198 : Ext F_n01r199 549 0 2 :=
  (runD V_n01r199.down c_n01w303.down (by decide) (by decide))

private def c_n01w304 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 549 557 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (557, 1)]
private def I_n01r200 : List (ℕ × ℕ) := [(0, 1), (3, 33340956), (33340958, 33340959), (33511905, 33511906), (33511908, 66852861), (66852863, 66852864)]
private def V_n01r200 : PLift (RootOK F_n01r200 I_n01r200 = true) := ⟨by decide +kernel⟩
private def c_n01w305 : PLift ((go 2 F_n01r200 (pp F_n01r200) (ps F_n01r200) 559 0 I_n01r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n199 : Ext F_n01r200 559 0 2 :=
  (runD V_n01r200.down c_n01w305.down (by decide) (by decide))

private def F_n01r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (557, 2)]
private def I_n01r201 : List (ℕ × ℕ) := [(0, 1), (3, 18571033968), (18571033970, 18571033971), (18666131085, 18666131086), (18666131088, 37237165053), (37237165055, 37237165056)]
private def V_n01r201 : PLift (RootOK F_n01r201 I_n01r201 = true) := ⟨by decide +kernel⟩
private def c_n01w306 : PLift ((go 2 F_n01r201 (pp F_n01r201) (ps F_n01r201) 559 0 I_n01r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n200 : Ext F_n01r201 559 0 2 :=
  (runD V_n01r201.down c_n01w306.down (by decide) (by decide))

private def F_n01r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (557, 3)]
private def I_n01r202 : List (ℕ × ℕ) := [(0, 1), (3, 10344066041652), (10344066041654, 10344066041655), (10397035014345, 10397035014346), (10397035014348, 20741101055997), (20741101055999, 20741101056000)]
private def V_n01r202 : PLift (RootOK F_n01r202 I_n01r202 = true) := ⟨by decide +kernel⟩
private def c_n01w307 : PLift ((go 2 F_n01r202 (pp F_n01r202) (ps F_n01r202) 559 0 I_n01r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n201 : Ext F_n01r202 559 0 2 :=
  (runD V_n01r202.down c_n01w307.down (by decide) (by decide))

private def c_n01w308 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 559 563 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (563, 1)]
private def I_n01r203 : List (ℕ × ℕ) := [(0, 1), (3, 33698814), (33698816, 33698817), (33872895, 33872896), (33872898, 67571709), (67571711, 67571712)]
private def V_n01r203 : PLift (RootOK F_n01r203 I_n01r203 = true) := ⟨by decide +kernel⟩
private def c_n01w309 : PLift ((go 2 F_n01r203 (pp F_n01r203) (ps F_n01r203) 565 0 I_n01r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n202 : Ext F_n01r203 565 0 2 :=
  (runD V_n01r203.down c_n01w309.down (by decide) (by decide))

private def F_n01r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (563, 2)]
private def I_n01r204 : List (ℕ × ℕ) := [(0, 1), (3, 18972553776), (18972553778, 18972553779), (19070439885, 19070439886), (19070439888, 38042993661), (38042993663, 38042993664)]
private def V_n01r204 : PLift (RootOK F_n01r204 I_n01r204 = true) := ⟨by decide +kernel⟩
private def c_n01w310 : PLift ((go 2 F_n01r204 (pp F_n01r204) (ps F_n01r204) 565 0 I_n01r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n203 : Ext F_n01r204 565 0 2 :=
  (runD V_n01r204.down c_n01w310.down (by decide) (by decide))

private def F_n01r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (563, 3)]
private def I_n01r205 : List (ℕ × ℕ) := [(0, 1), (3, 10681547897382), (10681547897384, 10681547897385), (10736657655255, 10736657655256), (10736657655258, 21418205552637), (21418205552639, 21418205552640)]
private def V_n01r205 : PLift (RootOK F_n01r205 I_n01r205 = true) := ⟨by decide +kernel⟩
private def c_n01w311 : PLift ((go 2 F_n01r205 (pp F_n01r205) (ps F_n01r205) 565 0 I_n01r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n204 : Ext F_n01r205 565 0 2 :=
  (runD V_n01r205.down c_n01w311.down (by decide) (by decide))

private def c_n01w312 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 565 569 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (569, 1)]
private def I_n01r206 : List (ℕ × ℕ) := [(0, 1), (3, 34056672), (34056674, 34056675), (34233885, 34233886), (34233888, 68290557), (68290559, 68290560)]
private def V_n01r206 : PLift (RootOK F_n01r206 I_n01r206 = true) := ⟨by decide +kernel⟩
private def c_n01w313 : PLift ((go 2 F_n01r206 (pp F_n01r206) (ps F_n01r206) 571 0 I_n01r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n205 : Ext F_n01r206 571 0 2 :=
  (runD V_n01r206.down c_n01w313.down (by decide) (by decide))

private def F_n01r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (569, 2)]
private def I_n01r207 : List (ℕ × ℕ) := [(0, 1), (3, 19378367880), (19378367882, 19378367883), (19479080565, 19479080566), (19479080568, 38857448445), (38857448447, 38857448448)]
private def V_n01r207 : PLift (RootOK F_n01r207 I_n01r207 = true) := ⟨by decide +kernel⟩
private def c_n01w314 : PLift ((go 2 F_n01r207 (pp F_n01r207) (ps F_n01r207) 571 0 I_n01r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n206 : Ext F_n01r207 571 0 2 :=
  (runD V_n01r207.down c_n01w314.down (by decide) (by decide))

private def F_n01r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (569, 3)]
private def I_n01r208 : List (ℕ × ℕ) := [(0, 1), (3, 11026291445232), (11026291445234, 11026291445235), (11083596841485, 11083596841486), (11083596841488, 22109888286717), (22109888286719, 22109888286720)]
private def V_n01r208 : PLift (RootOK F_n01r208 I_n01r208 = true) := ⟨by decide +kernel⟩
private def c_n01w315 : PLift ((go 2 F_n01r208 (pp F_n01r208) (ps F_n01r208) 571 0 I_n01r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n207 : Ext F_n01r208 571 0 2 :=
  (runD V_n01r208.down c_n01w315.down (by decide) (by decide))

private def F_n01r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (571, 1)]
private def I_n01r209 : List (ℕ × ℕ) := [(0, 1), (3, 34175958), (34175960, 34175961), (34354215, 34354216), (34354218, 68530173), (68530175, 68530176)]
private def V_n01r209 : PLift (RootOK F_n01r209 I_n01r209 = true) := ⟨by decide +kernel⟩
private def c_n01w316 : PLift ((go 2 F_n01r209 (pp F_n01r209) (ps F_n01r209) 573 0 I_n01r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n208 : Ext F_n01r209 573 0 2 :=
  (runD V_n01r209.down c_n01w316.down (by decide) (by decide))

private def F_n01r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (571, 2)]
private def I_n01r210 : List (ℕ × ℕ) := [(0, 1), (3, 19514593536), (19514593538, 19514593539), (19616256765, 19616256766), (19616256768, 39130850301), (39130850303, 39130850304)]
private def V_n01r210 : PLift (RootOK F_n01r210 I_n01r210 = true) := ⟨by decide +kernel⟩
private def c_n01w317 : PLift ((go 2 F_n01r210 (pp F_n01r210) (ps F_n01r210) 573 0 I_n01r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n209 : Ext F_n01r210 573 0 2 :=
  (runD V_n01r210.down c_n01w317.down (by decide) (by decide))

private def F_n01r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (191, 1), (571, 3)]
private def I_n01r211 : List (ℕ × ℕ) := [(0, 1), (3, 11142833030574), (11142833030576, 11142833030577), (11200882612815, 11200882612816), (11200882612818, 22343715643389), (22343715643391, 22343715643392)]
private def V_n01r211 : PLift (RootOK F_n01r211 I_n01r211 = true) := ⟨by decide +kernel⟩
private def c_n01w318 : PLift ((go 2 F_n01r211 (pp F_n01r211) (ps F_n01r211) 573 0 I_n01r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n210 : Ext F_n01r211 573 0 2 :=
  (runD V_n01r211.down c_n01w318.down (by decide) (by decide))

private def c_n01w319 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 573 587 I_n01r0 [[393, 265, 244, 107, 197, 78, 148, 26, 4, 1]]).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w320 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 587 593 I_n01r0 [[224, 242, 216, 202, 121, 108, 53, 11, 10, 4, 6, 0]]).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w321 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 593 599 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w322 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 599 601 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w323 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 601 607 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w324 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 607 613 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w325 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 613 617 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w326 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 617 619 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w327 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 619 641 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w328 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 641 647 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w329 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 647 661 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w330 : PLift ((go 3 F_n01r0 (pp F_n01r0) (ps F_n01r0) 661 0 I_n01r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n211 : Ext F_n01r0 193 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n01r0.down c_n01w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 233) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n0, n01n1, n01n2, n01n3]) (by decide)) (runD V_n01r0.down c_n01w31.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 239) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n4, n01n5, n01n6, n01n7]) (by decide)) (ext_peel (p := 241) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n8, n01n9, n01n10, n01n11]) (by decide))) (ext_split (runD V_n01r0.down c_n01w57.down (by decide) (by decide)) (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n12, n01n13, n01n14, n01n15]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w66.down (by decide) (by decide)) (ext_split (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n16, n01n17, n01n18, n01n19]) (by decide)) (runD V_n01r0.down c_n01w74.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n20, n01n21, n01n22, n01n23]) (by decide)) (runD V_n01r0.down c_n01w82.down (by decide) (by decide))) (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n24, n01n25, n01n26, n01n27]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n28, n01n29, n01n30, n01n31]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n01r0.down c_n01w95.down (by decide) (by decide)) (ext_split (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n32, n01n33, n01n34, n01n35]) (by decide)) (runD V_n01r0.down c_n01w102.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n36, n01n37, n01n38, n01n39]) (by decide)) (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n40, n01n41, n01n42, n01n43]) (by decide))) (ext_split (runD V_n01r0.down c_n01w113.down (by decide) (by decide)) (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n44, n01n45, n01n46, n01n47]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w119.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n48, n01n49, n01n50, n01n51]) (by decide)) (runD V_n01r0.down c_n01w124.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n52, n01n53, n01n54, n01n55]) (by decide)) (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n56, n01n57, n01n58, n01n59]) (by decide))) (ext_split (runD V_n01r0.down c_n01w133.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n60, n01n61, n01n62, n01n63]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n01r0.down c_n01w139.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n64, n01n65, n01n66, n01n67]) (by decide)) (runD V_n01r0.down c_n01w144.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n68, n01n69, n01n70, n01n71]) (by decide)) (runD V_n01r0.down c_n01w149.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n72, n01n73, n01n74, n01n75]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n76, n01n77, n01n78, n01n79]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w158.down (by decide) (by decide)) (ext_split (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n80, n01n81, n01n82, n01n83]) (by decide)) (runD V_n01r0.down c_n01w163.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n84, n01n85, n01n86, n01n87]) (by decide)) (runD V_n01r0.down c_n01w168.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n88, n01n89, n01n90, n01n91]) (by decide)) (runD V_n01r0.down c_n01w173.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n92, n01n93, n01n94, n01n95]) (by decide)) (ext_split (runD V_n01r0.down c_n01w178.down (by decide) (by decide)) (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n96, n01n97, n01n98, n01n99]) (by decide)))) (ext_split (ext_split (runD V_n01r0.down c_n01w183.down (by decide) (by decide)) (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n100, n01n101, n01n102, n01n103]) (by decide))) (ext_split (runD V_n01r0.down c_n01w188.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n104, n01n105, n01n106, n01n107]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w193.down (by decide) (by decide)) (ext_split (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n108, n01n109, n01n110, n01n111]) (by decide)) (runD V_n01r0.down c_n01w198.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n112, n01n113, n01n114, n01n115]) (by decide)) (runD V_n01r0.down c_n01w203.down (by decide) (by decide))) (ext_split (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n116, n01n117, n01n118, n01n119]) (by decide)) (runD V_n01r0.down c_n01w208.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n120, n01n121, n01n122, n01n123]) (by decide)) (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n124, n01n125, n01n126, n01n127]) (by decide)) (runD V_n01r0.down c_n01w217.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n128, n01n129, n01n130, n01n131]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n132, n01n133, n01n134, n01n135]) (by decide))) (ext_split (runD V_n01r0.down c_n01w226.down (by decide) (by decide)) (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n136, n01n137, n01n138, n01n139]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w231.down (by decide) (by decide)) (ext_split (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n140, n01n141, n01n142, n01n143]) (by decide)) (runD V_n01r0.down c_n01w236.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n144, n01n145, n01n146, n01n147]) (by decide)) (runD V_n01r0.down c_n01w241.down (by decide) (by decide))) (ext_split (ext_peel (p := 457) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n148, n01n149, n01n150, n01n151]) (by decide)) (runD V_n01r0.down c_n01w246.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 461) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n152, n01n153, n01n154, n01n155]) (by decide)) (ext_split (ext_peel (p := 463) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n156, n01n157, n01n158, n01n159]) (by decide)) (runD V_n01r0.down c_n01w255.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 467) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n160, n01n161, n01n162, n01n163]) (by decide)) (runD V_n01r0.down c_n01w260.down (by decide) (by decide))) (ext_split (ext_peel (p := 479) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n164, n01n165, n01n166, n01n167]) (by decide)) (runD V_n01r0.down c_n01w265.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 487) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n168, n01n169, n01n170, n01n171]) (by decide)) (ext_split (runD V_n01r0.down c_n01w270.down (by decide) (by decide)) (ext_peel (p := 491) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n172, n01n173, n01n174, n01n175]) (by decide)))) (ext_split (ext_split (runD V_n01r0.down c_n01w275.down (by decide) (by decide)) (ext_peel (p := 499) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n176, n01n177, n01n178, n01n179]) (by decide))) (ext_split (runD V_n01r0.down c_n01w280.down (by decide) (by decide)) (ext_peel (p := 503) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n180, n01n181, n01n182, n01n183]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n01r0.down c_n01w285.down (by decide) (by decide)) (ext_split (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n184, n01n185, n01n186]) (by decide)) (runD V_n01r0.down c_n01w289.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n187, n01n188, n01n189]) (by decide)) (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n190, n01n191, n01n192]) (by decide))) (ext_split (runD V_n01r0.down c_n01w296.down (by decide) (by decide)) (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n193, n01n194, n01n195]) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w300.down (by decide) (by decide)) (ext_split (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n196, n01n197, n01n198]) (by decide)) (runD V_n01r0.down c_n01w304.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 557) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n199, n01n200, n01n201]) (by decide)) (runD V_n01r0.down c_n01w308.down (by decide) (by decide))) (ext_split (ext_peel (p := 563) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n202, n01n203, n01n204]) (by decide)) (runD V_n01r0.down c_n01w312.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 569) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n205, n01n206, n01n207]) (by decide)) (ext_split (ext_peel (p := 571) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n208, n01n209, n01n210]) (by decide)) (runD V_n01r0.down c_n01w319.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r0.down c_n01w320.down (by decide) (by decide)) (runD V_n01r0.down c_n01w321.down (by decide) (by decide))) (ext_split (runD V_n01r0.down c_n01w322.down (by decide) (by decide)) (runD V_n01r0.down c_n01w323.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r0.down c_n01w324.down (by decide) (by decide)) (ext_split (runD V_n01r0.down c_n01w325.down (by decide) (by decide)) (runD V_n01r0.down c_n01w326.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r0.down c_n01w327.down (by decide) (by decide)) (runD V_n01r0.down c_n01w328.down (by decide) (by decide))) (ext_split (runD V_n01r0.down c_n01w329.down (by decide) (by decide)) (runD V_n01r0.down c_n01w330.down (by decide) (by decide)))))))))

private def F_n01r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1)]
private def I_n01r212 : List (ℕ × ℕ) := [(0, 1), (3, 91158), (91160, 91161), (92295, 92296), (92298, 183453), (183455, 183456)]
private def V_n01r212 : PLift (RootOK F_n01r212 I_n01r212 = true) := ⟨by decide +kernel⟩
private def c_n01w331 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 295 307 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (307, 1)]
private def I_n01r213 : List (ℕ × ℕ) := [(0, 1), (3, 28169880), (28169882, 28169883), (28334565, 28334566), (28334568, 56504445), (56504447, 56504448)]
private def V_n01r213 : PLift (RootOK F_n01r213 I_n01r213 = true) := ⟨by decide +kernel⟩
private def c_n01w332 : PLift ((go 2 F_n01r213 (pp F_n01r213) (ps F_n01r213) 309 0 I_n01r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n212 : Ext F_n01r213 309 0 2 :=
  (runD V_n01r213.down c_n01w332.down (by decide) (by decide))

private def F_n01r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (307, 2)]
private def I_n01r214 : List (ℕ × ℕ) := [(0, 1), (3, 8648337534), (8648337536, 8648337537), (8698711455, 8698711456), (8698711458, 17347048989), (17347048991, 17347048992)]
private def V_n01r214 : PLift (RootOK F_n01r214 I_n01r214 = true) := ⟨by decide +kernel⟩
private def c_n01w333 : PLift ((go 2 F_n01r214 (pp F_n01r214) (ps F_n01r214) 309 0 I_n01r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n213 : Ext F_n01r214 309 0 2 :=
  (runD V_n01r214.down c_n01w333.down (by decide) (by decide))

private def F_n01r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (307, 3)]
private def I_n01r215 : List (ℕ × ℕ) := [(0, 1), (3, 2655039807312), (2655039807314, 2655039807315), (2670504416685, 2670504416686), (2670504416688, 5325544223997), (5325544223999, 5325544224000)]
private def V_n01r215 : PLift (RootOK F_n01r215 I_n01r215 = true) := ⟨by decide +kernel⟩
private def c_n01w334 : PLift ((go 2 F_n01r215 (pp F_n01r215) (ps F_n01r215) 309 0 I_n01r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n214 : Ext F_n01r215 309 0 2 :=
  (runD V_n01r215.down c_n01w334.down (by decide) (by decide))

private def F_n01r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (307, 4)]
private def I_n01r216 : List (ℕ × ℕ) := [(0, 1), (3, 815097221029158), (815097221029160, 815097221029161), (819844855922295, 819844855922296), (819844855922298, 1634942076951453), (1634942076951455, 1634942076951456)]
private def V_n01r216 : PLift (RootOK F_n01r216 I_n01r216 = true) := ⟨by decide +kernel⟩
private def c_n01w335 : PLift ((go 2 F_n01r216 (pp F_n01r216) (ps F_n01r216) 309 0 I_n01r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n215 : Ext F_n01r216 309 0 2 :=
  (runD V_n01r216.down c_n01w335.down (by decide) (by decide))

private def c_n01w336 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 309 311 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (311, 1)]
private def I_n01r217 : List (ℕ × ℕ) := [(0, 1), (3, 28534524), (28534526, 28534527), (28703745, 28703746), (28703748, 57238269), (57238271, 57238272)]
private def V_n01r217 : PLift (RootOK F_n01r217 I_n01r217 = true) := ⟨by decide +kernel⟩
private def c_n01w337 : PLift ((go 2 F_n01r217 (pp F_n01r217) (ps F_n01r217) 313 0 I_n01r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n216 : Ext F_n01r217 313 0 2 :=
  (runD V_n01r217.down c_n01w337.down (by decide) (by decide))

private def F_n01r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (311, 2)]
private def I_n01r218 : List (ℕ × ℕ) := [(0, 1), (3, 8874421350), (8874421352, 8874421353), (8926864695, 8926864696), (8926864698, 17801286045), (17801286047, 17801286048)]
private def V_n01r218 : PLift (RootOK F_n01r218 I_n01r218 = true) := ⟨by decide +kernel⟩
private def c_n01w338 : PLift ((go 2 F_n01r218 (pp F_n01r218) (ps F_n01r218) 313 0 I_n01r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n217 : Ext F_n01r218 313 0 2 :=
  (runD V_n01r218.down c_n01w338.down (by decide) (by decide))

private def F_n01r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (311, 3)]
private def I_n01r219 : List (ℕ × ℕ) := [(0, 1), (3, 2759945224236), (2759945224238, 2759945224239), (2776254920145, 2776254920146), (2776254920148, 5536200144381), (5536200144383, 5536200144384)]
private def V_n01r219 : PLift (RootOK F_n01r219 I_n01r219 = true) := ⟨by decide +kernel⟩
private def c_n01w339 : PLift ((go 2 F_n01r219 (pp F_n01r219) (ps F_n01r219) 313 0 I_n01r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n218 : Ext F_n01r219 313 0 2 :=
  (runD V_n01r219.down c_n01w339.down (by decide) (by decide))

private def F_n01r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (311, 4)]
private def I_n01r220 : List (ℕ × ℕ) := [(0, 1), (3, 858342964921782), (858342964921784, 858342964921785), (863415280165095, 863415280165096), (863415280165098, 1721758245086877), (1721758245086879, 1721758245086880)]
private def V_n01r220 : PLift (RootOK F_n01r220 I_n01r220 = true) := ⟨by decide +kernel⟩
private def c_n01w340 : PLift ((go 2 F_n01r220 (pp F_n01r220) (ps F_n01r220) 313 0 I_n01r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n219 : Ext F_n01r220 313 0 2 :=
  (runD V_n01r220.down c_n01w340.down (by decide) (by decide))

private def F_n01r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (313, 1)]
private def I_n01r221 : List (ℕ × ℕ) := [(0, 1), (3, 28716846), (28716848, 28716849), (28888335, 28888336), (28888338, 57605181), (57605183, 57605184)]
private def V_n01r221 : PLift (RootOK F_n01r221 I_n01r221 = true) := ⟨by decide +kernel⟩
private def c_n01w341 : PLift ((go 2 F_n01r221 (pp F_n01r221) (ps F_n01r221) 315 0 I_n01r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n220 : Ext F_n01r221 315 0 2 :=
  (runD V_n01r221.down c_n01w341.down (by decide) (by decide))

private def F_n01r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (313, 2)]
private def I_n01r222 : List (ℕ × ℕ) := [(0, 1), (3, 8988557190), (8988557192, 8988557193), (9042048855, 9042048856), (9042048858, 18030606045), (18030606047, 18030606048)]
private def V_n01r222 : PLift (RootOK F_n01r222 I_n01r222 = true) := ⟨by decide +kernel⟩
private def c_n01w342 : PLift ((go 2 F_n01r222 (pp F_n01r222) (ps F_n01r222) 315 0 I_n01r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n221 : Ext F_n01r222 315 0 2 :=
  (runD V_n01r222.down c_n01w342.down (by decide) (by decide))

private def F_n01r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (313, 3)]
private def I_n01r223 : List (ℕ × ℕ) := [(0, 1), (3, 2813418584862), (2813418584864, 2813418584865), (2830161291615, 2830161291616), (2830161291618, 5643579876477), (5643579876479, 5643579876480)]
private def V_n01r223 : PLift (RootOK F_n01r223 I_n01r223 = true) := ⟨by decide +kernel⟩
private def c_n01w343 : PLift ((go 2 F_n01r223 (pp F_n01r223) (ps F_n01r223) 315 0 I_n01r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n222 : Ext F_n01r223 315 0 2 :=
  (runD V_n01r223.down c_n01w343.down (by decide) (by decide))

private def F_n01r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (313, 4)]
private def I_n01r224 : List (ℕ × ℕ) := [(0, 1), (3, 880600017246198), (880600017246200, 880600017246201), (885840484275495, 885840484275496), (885840484275498, 1766440501521693), (1766440501521695, 1766440501521696)]
private def V_n01r224 : PLift (RootOK F_n01r224 I_n01r224 = true) := ⟨by decide +kernel⟩
private def c_n01w344 : PLift ((go 2 F_n01r224 (pp F_n01r224) (ps F_n01r224) 315 0 I_n01r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n223 : Ext F_n01r224 315 0 2 :=
  (runD V_n01r224.down c_n01w344.down (by decide) (by decide))

private def c_n01w345 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 315 317 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (317, 1)]
private def I_n01r225 : List (ℕ × ℕ) := [(0, 1), (3, 29081490), (29081492, 29081493), (29257515, 29257516), (29257518, 58339005), (58339007, 58339008)]
private def V_n01r225 : PLift (RootOK F_n01r225 I_n01r225 = true) := ⟨by decide +kernel⟩
private def c_n01w346 : PLift ((go 2 F_n01r225 (pp F_n01r225) (ps F_n01r225) 319 0 I_n01r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n224 : Ext F_n01r225 319 0 2 :=
  (runD V_n01r225.down c_n01w346.down (by decide) (by decide))

private def F_n01r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (317, 2)]
private def I_n01r226 : List (ℕ × ℕ) := [(0, 1), (3, 9219016734), (9219016736, 9219016737), (9274632255, 9274632256), (9274632258, 18493648989), (18493648991, 18493648992)]
private def V_n01r226 : PLift (RootOK F_n01r226 I_n01r226 = true) := ⟨by decide +kernel⟩
private def c_n01w347 : PLift ((go 2 F_n01r226 (pp F_n01r226) (ps F_n01r226) 319 0 I_n01r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n225 : Ext F_n01r226 319 0 2 :=
  (runD V_n01r226.down c_n01w347.down (by decide) (by decide))

private def F_n01r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (317, 3)]
private def I_n01r227 : List (ℕ × ℕ) := [(0, 1), (3, 2922428489082), (2922428489084, 2922428489085), (2940058424835, 2940058424836), (2940058424838, 5862486913917), (5862486913919, 5862486913920)]
private def V_n01r227 : PLift (RootOK F_n01r227 I_n01r227 = true) := ⟨by decide +kernel⟩
private def c_n01w348 : PLift ((go 2 F_n01r227 (pp F_n01r227) (ps F_n01r227) 319 0 I_n01r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n226 : Ext F_n01r227 319 0 2 :=
  (runD V_n01r227.down c_n01w348.down (by decide) (by decide))

private def F_n01r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (317, 4)]
private def I_n01r228 : List (ℕ × ℕ) := [(0, 1), (3, 926409831223398), (926409831223400, 926409831223401), (931998520672695, 931998520672696), (931998520672698, 1858408351896093), (1858408351896095, 1858408351896096)]
private def V_n01r228 : PLift (RootOK F_n01r228 I_n01r228 = true) := ⟨by decide +kernel⟩
private def c_n01w349 : PLift ((go 2 F_n01r228 (pp F_n01r228) (ps F_n01r228) 319 0 I_n01r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n227 : Ext F_n01r228 319 0 2 :=
  (runD V_n01r228.down c_n01w349.down (by decide) (by decide))

private def c_n01w350 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 319 331 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (331, 1)]
private def I_n01r229 : List (ℕ × ℕ) := [(0, 1), (3, 30357744), (30357746, 30357747), (30549645, 30549646), (30549648, 60907389), (60907391, 60907392)]
private def V_n01r229 : PLift (RootOK F_n01r229 I_n01r229 = true) := ⟨by decide +kernel⟩
private def c_n01w351 : PLift ((go 2 F_n01r229 (pp F_n01r229) (ps F_n01r229) 333 0 I_n01r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n228 : Ext F_n01r229 333 0 2 :=
  (runD V_n01r229.down c_n01w351.down (by decide) (by decide))

private def F_n01r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (331, 2)]
private def I_n01r230 : List (ℕ × ℕ) := [(0, 1), (3, 10048597710), (10048597712, 10048597713), (10111932495, 10111932496), (10111932498, 20160530205), (20160530207, 20160530208)]
private def V_n01r230 : PLift (RootOK F_n01r230 I_n01r230 = true) := ⟨by decide +kernel⟩
private def c_n01w352 : PLift ((go 2 F_n01r230 (pp F_n01r230) (ps F_n01r230) 333 0 I_n01r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n229 : Ext F_n01r230 333 0 2 :=
  (runD V_n01r230.down c_n01w352.down (by decide) (by decide))

private def F_n01r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (331, 3)]
private def I_n01r231 : List (ℕ × ℕ) := [(0, 1), (3, 3326086026456), (3326086026458, 3326086026459), (3347049655845, 3347049655846), (3347049655848, 6673135682301), (6673135682303, 6673135682304)]
private def V_n01r231 : PLift (RootOK F_n01r231 I_n01r231 = true) := ⟨by decide +kernel⟩
private def c_n01w353 : PLift ((go 2 F_n01r231 (pp F_n01r231) (ps F_n01r231) 333 0 I_n01r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n230 : Ext F_n01r231 333 0 2 :=
  (runD V_n01r231.down c_n01w353.down (by decide) (by decide))

private def F_n01r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (331, 4)]
private def I_n01r232 : List (ℕ × ℕ) := [(0, 1), (3, 1100934474941382), (1100934474941384, 1100934474941385), (1107873436084695, 1107873436084696), (1107873436084698, 2208807911026077), (2208807911026079, 2208807911026080)]
private def V_n01r232 : PLift (RootOK F_n01r232 I_n01r232 = true) := ⟨by decide +kernel⟩
private def c_n01w354 : PLift ((go 2 F_n01r232 (pp F_n01r232) (ps F_n01r232) 333 0 I_n01r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n231 : Ext F_n01r232 333 0 2 :=
  (runD V_n01r232.down c_n01w354.down (by decide) (by decide))

private def c_n01w355 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 333 337 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (337, 1)]
private def I_n01r233 : List (ℕ × ℕ) := [(0, 1), (3, 30904710), (30904712, 30904713), (31103415, 31103416), (31103418, 62008125), (62008127, 62008128)]
private def V_n01r233 : PLift (RootOK F_n01r233 I_n01r233 = true) := ⟨by decide +kernel⟩
private def c_n01w356 : PLift ((go 2 F_n01r233 (pp F_n01r233) (ps F_n01r233) 339 0 I_n01r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n232 : Ext F_n01r233 339 0 2 :=
  (runD V_n01r233.down c_n01w356.down (by decide) (by decide))

private def F_n01r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (337, 2)]
private def I_n01r234 : List (ℕ × ℕ) := [(0, 1), (3, 10415071734), (10415071736, 10415071737), (10481850855, 10481850856), (10481850858, 20896922589), (20896922591, 20896922592)]
private def V_n01r234 : PLift (RootOK F_n01r234 I_n01r234 = true) := ⟨by decide +kernel⟩
private def c_n01w357 : PLift ((go 2 F_n01r234 (pp F_n01r234) (ps F_n01r234) 339 0 I_n01r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n233 : Ext F_n01r234 339 0 2 :=
  (runD V_n01r234.down c_n01w357.down (by decide) (by decide))

private def F_n01r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (337, 3)]
private def I_n01r235 : List (ℕ × ℕ) := [(0, 1), (3, 3509879358822), (3509879358824, 3509879358825), (3532383738135, 3532383738136), (3532383738138, 7042263096957), (7042263096959, 7042263096960)]
private def V_n01r235 : PLift (RootOK F_n01r235 I_n01r235 = true) := ⟨by decide +kernel⟩
private def c_n01w358 : PLift ((go 2 F_n01r235 (pp F_n01r235) (ps F_n01r235) 339 0 I_n01r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n234 : Ext F_n01r235 339 0 2 :=
  (runD V_n01r235.down c_n01w358.down (by decide) (by decide))

private def F_n01r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (337, 4)]
private def I_n01r236 : List (ℕ × ℕ) := [(0, 1), (3, 1182829344107478), (1182829344107480, 1182829344107481), (1190413319751495, 1190413319751496), (1190413319751498, 2373242663858973), (2373242663858975, 2373242663858976)]
private def V_n01r236 : PLift (RootOK F_n01r236 I_n01r236 = true) := ⟨by decide +kernel⟩
private def c_n01w359 : PLift ((go 2 F_n01r236 (pp F_n01r236) (ps F_n01r236) 339 0 I_n01r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n235 : Ext F_n01r236 339 0 2 :=
  (runD V_n01r236.down c_n01w359.down (by decide) (by decide))

private def c_n01w360 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 339 347 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (347, 1)]
private def I_n01r237 : List (ℕ × ℕ) := [(0, 1), (3, 31816320), (31816322, 31816323), (32026365, 32026366), (32026368, 63842685), (63842687, 63842688)]
private def V_n01r237 : PLift (RootOK F_n01r237 I_n01r237 = true) := ⟨by decide +kernel⟩
private def c_n01w361 : PLift ((go 2 F_n01r237 (pp F_n01r237) (ps F_n01r237) 349 0 I_n01r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n236 : Ext F_n01r237 349 0 2 :=
  (runD V_n01r237.down c_n01w361.down (by decide) (by decide))

private def F_n01r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (347, 2)]
private def I_n01r238 : List (ℕ × ℕ) := [(0, 1), (3, 11040447534), (11040447536, 11040447537), (11113148655, 11113148656), (11113148658, 22153596189), (22153596191, 22153596192)]
private def V_n01r238 : PLift (RootOK F_n01r238 I_n01r238 = true) := ⟨by decide +kernel⟩
private def c_n01w362 : PLift ((go 2 F_n01r238 (pp F_n01r238) (ps F_n01r238) 349 0 I_n01r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n237 : Ext F_n01r238 349 0 2 :=
  (runD V_n01r238.down c_n01w362.down (by decide) (by decide))

private def F_n01r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (347, 3)]
private def I_n01r239 : List (ℕ × ℕ) := [(0, 1), (3, 3831035478792), (3831035478794, 3831035478795), (3856262583285, 3856262583286), (3856262583288, 7687298062077), (7687298062079, 7687298062080)]
private def V_n01r239 : PLift (RootOK F_n01r239 I_n01r239 = true) := ⟨by decide +kernel⟩
private def c_n01w363 : PLift ((go 2 F_n01r239 (pp F_n01r239) (ps F_n01r239) 349 0 I_n01r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n238 : Ext F_n01r239 349 0 2 :=
  (runD V_n01r239.down c_n01w363.down (by decide) (by decide))

private def F_n01r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (347, 4)]
private def I_n01r240 : List (ℕ × ℕ) := [(0, 1), (3, 1329369311325318), (1329369311325320, 1329369311325321), (1338123116399895, 1338123116399896), (1338123116399898, 2667492427725213), (2667492427725215, 2667492427725216)]
private def V_n01r240 : PLift (RootOK F_n01r240 I_n01r240 = true) := ⟨by decide +kernel⟩
private def c_n01w364 : PLift ((go 2 F_n01r240 (pp F_n01r240) (ps F_n01r240) 349 0 I_n01r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n239 : Ext F_n01r240 349 0 2 :=
  (runD V_n01r240.down c_n01w364.down (by decide) (by decide))

private def F_n01r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (349, 1)]
private def I_n01r241 : List (ℕ × ℕ) := [(0, 1), (3, 31998642), (31998644, 31998645), (32210955, 32210956), (32210958, 64209597), (64209599, 64209600)]
private def V_n01r241 : PLift (RootOK F_n01r241 I_n01r241 = true) := ⟨by decide +kernel⟩
private def c_n01w365 : PLift ((go 2 F_n01r241 (pp F_n01r241) (ps F_n01r241) 351 0 I_n01r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n240 : Ext F_n01r241 351 0 2 :=
  (runD V_n01r241.down c_n01w365.down (by decide) (by decide))

private def F_n01r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (349, 2)]
private def I_n01r242 : List (ℕ × ℕ) := [(0, 1), (3, 11167710558), (11167710560, 11167710561), (11241623295, 11241623296), (11241623298, 22409333853), (22409333855, 22409333856)]
private def V_n01r242 : PLift (RootOK F_n01r242 I_n01r242 = true) := ⟨by decide +kernel⟩
private def c_n01w366 : PLift ((go 2 F_n01r242 (pp F_n01r242) (ps F_n01r242) 351 0 I_n01r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n241 : Ext F_n01r242 351 0 2 :=
  (runD V_n01r242.down c_n01w366.down (by decide) (by decide))

private def F_n01r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (349, 3)]
private def I_n01r243 : List (ℕ × ℕ) := [(0, 1), (3, 3897531169242), (3897531169244, 3897531169245), (3923326529955, 3923326529956), (3923326529958, 7820857699197), (7820857699199, 7820857699200)]
private def V_n01r243 : PLift (RootOK F_n01r243 I_n01r243 = true) := ⟨by decide +kernel⟩
private def c_n01w367 : PLift ((go 2 F_n01r243 (pp F_n01r243) (ps F_n01r243) 351 0 I_n01r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n242 : Ext F_n01r243 351 0 2 :=
  (runD V_n01r243.down c_n01w367.down (by decide) (by decide))

private def F_n01r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (349, 4)]
private def I_n01r244 : List (ℕ × ℕ) := [(0, 1), (3, 1360238378249958), (1360238378249960, 1360238378249961), (1369240958954295, 1369240958954296), (1369240958954298, 2729479337204253), (2729479337204255, 2729479337204256)]
private def V_n01r244 : PLift (RootOK F_n01r244 I_n01r244 = true) := ⟨by decide +kernel⟩
private def c_n01w368 : PLift ((go 2 F_n01r244 (pp F_n01r244) (ps F_n01r244) 351 0 I_n01r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n243 : Ext F_n01r244 351 0 2 :=
  (runD V_n01r244.down c_n01w368.down (by decide) (by decide))

private def c_n01w369 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 351 353 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (353, 1)]
private def I_n01r245 : List (ℕ × ℕ) := [(0, 1), (3, 32363286), (32363288, 32363289), (32580135, 32580136), (32580138, 64943421), (64943423, 64943424)]
private def V_n01r245 : PLift (RootOK F_n01r245 I_n01r245 = true) := ⟨by decide +kernel⟩
private def c_n01w370 : PLift ((go 2 F_n01r245 (pp F_n01r245) (ps F_n01r245) 355 0 I_n01r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n244 : Ext F_n01r245 355 0 2 :=
  (runD V_n01r245.down c_n01w370.down (by decide) (by decide))

private def F_n01r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (353, 2)]
private def I_n01r246 : List (ℕ × ℕ) := [(0, 1), (3, 11424424470), (11424424472, 11424424473), (11500787655, 11500787656), (11500787658, 22925212125), (22925212127, 22925212128)]
private def V_n01r246 : PLift (RootOK F_n01r246 I_n01r246 = true) := ⟨by decide +kernel⟩
private def c_n01w371 : PLift ((go 2 F_n01r246 (pp F_n01r246) (ps F_n01r246) 355 0 I_n01r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n245 : Ext F_n01r246 355 0 2 :=
  (runD V_n01r246.down c_n01w371.down (by decide) (by decide))

private def F_n01r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (353, 3)]
private def I_n01r247 : List (ℕ × ℕ) := [(0, 1), (3, 4032822022422), (4032822022424, 4032822022425), (4059778042215, 4059778042216), (4059778042218, 8092600064637), (8092600064639, 8092600064640)]
private def V_n01r247 : PLift (RootOK F_n01r247 I_n01r247 = true) := ⟨by decide +kernel⟩
private def c_n01w372 : PLift ((go 2 F_n01r247 (pp F_n01r247) (ps F_n01r247) 355 0 I_n01r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n246 : Ext F_n01r247 355 0 2 :=
  (runD V_n01r247.down c_n01w372.down (by decide) (by decide))

private def F_n01r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (353, 4)]
private def I_n01r248 : List (ℕ × ℕ) := [(0, 1), (3, 1423586174099478), (1423586174099480, 1423586174099481), (1433101648901895, 1433101648901896), (1433101648901898, 2856687823001373), (2856687823001375, 2856687823001376)]
private def V_n01r248 : PLift (RootOK F_n01r248 I_n01r248 = true) := ⟨by decide +kernel⟩
private def c_n01w373 : PLift ((go 2 F_n01r248 (pp F_n01r248) (ps F_n01r248) 355 0 I_n01r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n247 : Ext F_n01r248 355 0 2 :=
  (runD V_n01r248.down c_n01w373.down (by decide) (by decide))

private def c_n01w374 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 355 359 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (359, 1)]
private def I_n01r249 : List (ℕ × ℕ) := [(0, 1), (3, 32910252), (32910254, 32910255), (33133905, 33133906), (33133908, 66044157), (66044159, 66044160)]
private def V_n01r249 : PLift (RootOK F_n01r249 I_n01r249 = true) := ⟨by decide +kernel⟩
private def c_n01w375 : PLift ((go 2 F_n01r249 (pp F_n01r249) (ps F_n01r249) 361 0 I_n01r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n248 : Ext F_n01r249 361 0 2 :=
  (runD V_n01r249.down c_n01w375.down (by decide) (by decide))

private def F_n01r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (359, 2)]
private def I_n01r250 : List (ℕ × ℕ) := [(0, 1), (3, 11814964998), (11814965000, 11814965001), (11895071895, 11895071896), (11895071898, 23710036893), (23710036895, 23710036896)]
private def V_n01r250 : PLift (RootOK F_n01r250 I_n01r250 = true) := ⟨by decide +kernel⟩
private def c_n01w376 : PLift ((go 2 F_n01r250 (pp F_n01r250) (ps F_n01r250) 361 0 I_n01r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n249 : Ext F_n01r250 361 0 2 :=
  (runD V_n01r250.down c_n01w376.down (by decide) (by decide))

private def F_n01r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (359, 3)]
private def I_n01r251 : List (ℕ × ℕ) := [(0, 1), (3, 4241572618812), (4241572618814, 4241572618815), (4270330810305, 4270330810306), (4270330810308, 8511903429117), (8511903429119, 8511903429120)]
private def V_n01r251 : PLift (RootOK F_n01r251 I_n01r251 = true) := ⟨by decide +kernel⟩
private def c_n01w377 : PLift ((go 2 F_n01r251 (pp F_n01r251) (ps F_n01r251) 361 0 I_n01r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n250 : Ext F_n01r251 361 0 2 :=
  (runD V_n01r251.down c_n01w377.down (by decide) (by decide))

private def F_n01r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (359, 4)]
private def I_n01r252 : List (ℕ × ℕ) := [(0, 1), (3, 1522724570338038), (1522724570338040, 1522724570338041), (1533048760899495, 1533048760899496), (1533048760899498, 3055773331237533), (3055773331237535, 3055773331237536)]
private def V_n01r252 : PLift (RootOK F_n01r252 I_n01r252 = true) := ⟨by decide +kernel⟩
private def c_n01w378 : PLift ((go 2 F_n01r252 (pp F_n01r252) (ps F_n01r252) 361 0 I_n01r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n251 : Ext F_n01r252 361 0 2 :=
  (runD V_n01r252.down c_n01w378.down (by decide) (by decide))

private def c_n01w379 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 361 367 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (367, 1)]
private def I_n01r253 : List (ℕ × ℕ) := [(0, 1), (3, 33639540), (33639542, 33639543), (33872265, 33872266), (33872268, 67511805), (67511807, 67511808)]
private def V_n01r253 : PLift (RootOK F_n01r253 I_n01r253 = true) := ⟨by decide +kernel⟩
private def c_n01w380 : PLift ((go 2 F_n01r253 (pp F_n01r253) (ps F_n01r253) 369 0 I_n01r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n252 : Ext F_n01r253 369 0 2 :=
  (runD V_n01r253.down c_n01w380.down (by decide) (by decide))

private def F_n01r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (367, 2)]
private def I_n01r254 : List (ℕ × ℕ) := [(0, 1), (3, 12345895734), (12345895736, 12345895737), (12431121255, 12431121256), (12431121258, 24777016989), (24777016991, 24777016992)]
private def V_n01r254 : PLift (RootOK F_n01r254 I_n01r254 = true) := ⟨by decide +kernel⟩
private def c_n01w381 : PLift ((go 2 F_n01r254 (pp F_n01r254) (ps F_n01r254) 369 0 I_n01r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n253 : Ext F_n01r254 369 0 2 :=
  (runD V_n01r254.down c_n01w381.down (by decide) (by decide))

private def F_n01r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (367, 3)]
private def I_n01r255 : List (ℕ × ℕ) := [(0, 1), (3, 4530943918932), (4530943918934, 4530943918935), (4562221500585, 4562221500586), (4562221500588, 9093165419517), (9093165419519, 9093165419520)]
private def V_n01r255 : PLift (RootOK F_n01r255 I_n01r255 = true) := ⟨by decide +kernel⟩
private def c_n01w382 : PLift ((go 2 F_n01r255 (pp F_n01r255) (ps F_n01r255) 369 0 I_n01r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n254 : Ext F_n01r255 369 0 2 :=
  (runD V_n01r255.down c_n01w382.down (by decide) (by decide))

private def F_n01r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (367, 4)]
private def I_n01r256 : List (ℕ × ℕ) := [(0, 1), (3, 1662856418432598), (1662856418432600, 1662856418432601), (1674335290714695, 1674335290714696), (1674335290714698, 3337191709147293), (3337191709147295, 3337191709147296)]
private def V_n01r256 : PLift (RootOK F_n01r256 I_n01r256 = true) := ⟨by decide +kernel⟩
private def c_n01w383 : PLift ((go 2 F_n01r256 (pp F_n01r256) (ps F_n01r256) 369 0 I_n01r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n255 : Ext F_n01r256 369 0 2 :=
  (runD V_n01r256.down c_n01w383.down (by decide) (by decide))

private def c_n01w384 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 369 373 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (373, 1)]
private def I_n01r257 : List (ℕ × ℕ) := [(0, 1), (3, 34186506), (34186508, 34186509), (34426035, 34426036), (34426038, 68612541), (68612543, 68612544)]
private def V_n01r257 : PLift (RootOK F_n01r257 I_n01r257 = true) := ⟨by decide +kernel⟩
private def c_n01w385 : PLift ((go 2 F_n01r257 (pp F_n01r257) (ps F_n01r257) 375 0 I_n01r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n256 : Ext F_n01r257 375 0 2 :=
  (runD V_n01r257.down c_n01w385.down (by decide) (by decide))

private def F_n01r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (373, 2)]
private def I_n01r258 : List (ℕ × ℕ) := [(0, 1), (3, 12751751310), (12751751312, 12751751313), (12840911055, 12840911056), (12840911058, 25592662365), (25592662367, 25592662368)]
private def V_n01r258 : PLift (RootOK F_n01r258 I_n01r258 = true) := ⟨by decide +kernel⟩
private def c_n01w386 : PLift ((go 2 F_n01r258 (pp F_n01r258) (ps F_n01r258) 375 0 I_n01r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n257 : Ext F_n01r258 375 0 2 :=
  (runD V_n01r258.down c_n01w386.down (by decide) (by decide))

private def F_n01r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (373, 3)]
private def I_n01r259 : List (ℕ × ℕ) := [(0, 1), (3, 4756403423202), (4756403423204, 4756403423205), (4789659823515, 4789659823516), (4789659823518, 9546063246717), (9546063246719, 9546063246720)]
private def V_n01r259 : PLift (RootOK F_n01r259 I_n01r259 = true) := ⟨by decide +kernel⟩
private def c_n01w387 : PLift ((go 2 F_n01r259 (pp F_n01r259) (ps F_n01r259) 375 0 I_n01r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n258 : Ext F_n01r259 375 0 2 :=
  (runD V_n01r259.down c_n01w387.down (by decide) (by decide))

private def F_n01r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (373, 4)]
private def I_n01r260 : List (ℕ × ℕ) := [(0, 1), (3, 1774138477038918), (1774138477038920, 1774138477038921), (1786543114171095, 1786543114171096), (1786543114171098, 3560681591210013), (3560681591210015, 3560681591210016)]
private def V_n01r260 : PLift (RootOK F_n01r260 I_n01r260 = true) := ⟨by decide +kernel⟩
private def c_n01w388 : PLift ((go 2 F_n01r260 (pp F_n01r260) (ps F_n01r260) 375 0 I_n01r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n259 : Ext F_n01r260 375 0 2 :=
  (runD V_n01r260.down c_n01w388.down (by decide) (by decide))

private def c_n01w389 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 375 379 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (379, 1)]
private def I_n01r261 : List (ℕ × ℕ) := [(0, 1), (3, 34733472), (34733474, 34733475), (34979805, 34979806), (34979808, 69713277), (69713279, 69713280)]
private def V_n01r261 : PLift (RootOK F_n01r261 I_n01r261 = true) := ⟨by decide +kernel⟩
private def c_n01w390 : PLift ((go 2 F_n01r261 (pp F_n01r261) (ps F_n01r261) 381 0 I_n01r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n260 : Ext F_n01r261 381 0 2 :=
  (runD V_n01r261.down c_n01w390.down (by decide) (by decide))

private def F_n01r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (379, 2)]
private def I_n01r262 : List (ℕ × ℕ) := [(0, 1), (3, 13164170478), (13164170480, 13164170481), (13257346095, 13257346096), (13257346098, 26421516573), (26421516575, 26421516576)]
private def V_n01r262 : PLift (RootOK F_n01r262 I_n01r262 = true) := ⟨by decide +kernel⟩
private def c_n01w391 : PLift ((go 2 F_n01r262 (pp F_n01r262) (ps F_n01r262) 381 0 I_n01r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n261 : Ext F_n01r262 381 0 2 :=
  (runD V_n01r262.down c_n01w391.down (by decide) (by decide))

private def F_n01r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (379, 3)]
private def I_n01r263 : List (ℕ × ℕ) := [(0, 1), (3, 4989220795752), (4989220795754, 4989220795755), (5024534170005, 5024534170006), (5024534170008, 10013754965757), (10013754965759, 10013754965760)]
private def V_n01r263 : PLift (RootOK F_n01r263 I_n01r263 = true) := ⟨by decide +kernel⟩
private def c_n01w392 : PLift ((go 2 F_n01r263 (pp F_n01r263) (ps F_n01r263) 381 0 I_n01r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n262 : Ext F_n01r263 381 0 2 :=
  (runD V_n01r263.down c_n01w392.down (by decide) (by decide))

private def F_n01r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (379, 4)]
private def I_n01r264 : List (ℕ × ℕ) := [(0, 1), (3, 1890914681774598), (1890914681774600, 1890914681774601), (1904298450431895, 1904298450431896), (1904298450431898, 3795213132206493), (3795213132206495, 3795213132206496)]
private def V_n01r264 : PLift (RootOK F_n01r264 I_n01r264 = true) := ⟨by decide +kernel⟩
private def c_n01w393 : PLift ((go 2 F_n01r264 (pp F_n01r264) (ps F_n01r264) 381 0 I_n01r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n263 : Ext F_n01r264 381 0 2 :=
  (runD V_n01r264.down c_n01w393.down (by decide) (by decide))

private def c_n01w394 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 381 383 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (383, 1)]
private def I_n01r265 : List (ℕ × ℕ) := [(0, 1), (3, 35098116), (35098118, 35098119), (35348985, 35348986), (35348988, 70447101), (70447103, 70447104)]
private def V_n01r265 : PLift (RootOK F_n01r265 I_n01r265 = true) := ⟨by decide +kernel⟩
private def c_n01w395 : PLift ((go 2 F_n01r265 (pp F_n01r265) (ps F_n01r265) 385 0 I_n01r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n264 : Ext F_n01r265 385 0 2 :=
  (runD V_n01r265.down c_n01w395.down (by decide) (by decide))

private def F_n01r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (383, 2)]
private def I_n01r266 : List (ℕ × ℕ) := [(0, 1), (3, 13442763030), (13442763032, 13442763033), (13538661255, 13538661256), (13538661258, 26981424285), (26981424287, 26981424288)]
private def V_n01r266 : PLift (RootOK F_n01r266 I_n01r266 = true) := ⟨by decide +kernel⟩
private def c_n01w396 : PLift ((go 2 F_n01r266 (pp F_n01r266) (ps F_n01r266) 385 0 I_n01r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n265 : Ext F_n01r266 385 0 2 :=
  (runD V_n01r266.down c_n01w396.down (by decide) (by decide))

private def F_n01r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (383, 3)]
private def I_n01r267 : List (ℕ × ℕ) := [(0, 1), (3, 5148578425092), (5148578425094, 5148578425095), (5185307260665, 5185307260666), (5185307260668, 10333885685757), (10333885685759, 10333885685760)]
private def V_n01r267 : PLift (RootOK F_n01r267 I_n01r267 = true) := ⟨by decide +kernel⟩
private def c_n01w397 : PLift ((go 2 F_n01r267 (pp F_n01r267) (ps F_n01r267) 385 0 I_n01r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n266 : Ext F_n01r267 385 0 2 :=
  (runD V_n01r267.down c_n01w397.down (by decide) (by decide))

private def F_n01r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (383, 4)]
private def I_n01r268 : List (ℕ × ℕ) := [(0, 1), (3, 1971905536994838), (1971905536994840, 1971905536994841), (1985972680834695, 1985972680834696), (1985972680834698, 3957878217829533), (3957878217829535, 3957878217829536)]
private def V_n01r268 : PLift (RootOK F_n01r268 I_n01r268 = true) := ⟨by decide +kernel⟩
private def c_n01w398 : PLift ((go 2 F_n01r268 (pp F_n01r268) (ps F_n01r268) 385 0 I_n01r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n267 : Ext F_n01r268 385 0 2 :=
  (runD V_n01r268.down c_n01w398.down (by decide) (by decide))

private def c_n01w399 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 385 389 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (389, 1)]
private def I_n01r269 : List (ℕ × ℕ) := [(0, 1), (3, 35645082), (35645084, 35645085), (35902755, 35902756), (35902758, 71547837), (71547839, 71547840)]
private def V_n01r269 : PLift (RootOK F_n01r269 I_n01r269 = true) := ⟨by decide +kernel⟩
private def c_n01w400 : PLift ((go 2 F_n01r269 (pp F_n01r269) (ps F_n01r269) 391 0 I_n01r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n268 : Ext F_n01r269 391 0 2 :=
  (runD V_n01r269.down c_n01w400.down (by decide) (by decide))

private def F_n01r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (389, 2)]
private def I_n01r270 : List (ℕ × ℕ) := [(0, 1), (3, 13866121518), (13866121520, 13866121521), (13966171695, 13966171696), (13966171698, 27832293213), (27832293215, 27832293216)]
private def V_n01r270 : PLift (RootOK F_n01r270 I_n01r270 = true) := ⟨by decide +kernel⟩
private def c_n01w401 : PLift ((go 2 F_n01r270 (pp F_n01r270) (ps F_n01r270) 391 0 I_n01r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n269 : Ext F_n01r270 391 0 2 :=
  (runD V_n01r270.down c_n01w401.down (by decide) (by decide))

private def F_n01r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (389, 3)]
private def I_n01r271 : List (ℕ × ℕ) := [(0, 1), (3, 5393921455122), (5393921455124, 5393921455125), (5432840789355, 5432840789356), (5432840789358, 10826762244477), (10826762244479, 10826762244480)]
private def V_n01r271 : PLift (RootOK F_n01r271 I_n01r271 = true) := ⟨by decide +kernel⟩
private def c_n01w402 : PLift ((go 2 F_n01r271 (pp F_n01r271) (ps F_n01r271) 391 0 I_n01r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n270 : Ext F_n01r271 391 0 2 :=
  (runD V_n01r271.down c_n01w402.down (by decide) (by decide))

private def F_n01r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 1), (389, 4)]
private def I_n01r272 : List (ℕ × ℕ) := [(0, 1), (3, 2098235446227078), (2098235446227080, 2098235446227081), (2113375067059095, 2113375067059096), (2113375067059098, 4211610513286173), (4211610513286175, 4211610513286176)]
private def V_n01r272 : PLift (RootOK F_n01r272 I_n01r272 = true) := ⟨by decide +kernel⟩
private def c_n01w403 : PLift ((go 2 F_n01r272 (pp F_n01r272) (ps F_n01r272) 391 0 I_n01r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n271 : Ext F_n01r272 391 0 2 :=
  (runD V_n01r272.down c_n01w403.down (by decide) (by decide))

private def c_n01w404 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 391 401 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w405 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 401 409 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w406 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 409 419 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w407 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 419 421 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w408 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 421 431 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w409 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 431 433 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w410 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 433 439 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w411 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 439 449 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w412 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 449 463 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w413 : PLift ((go 3 F_n01r212 (pp F_n01r212) (ps F_n01r212) 463 0 I_n01r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n272 : Ext F_n01r212 295 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n01r212.down c_n01w331.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n212, n01n213, n01n214, n01n215]) (by decide))) (ext_split (runD V_n01r212.down c_n01w336.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n216, n01n217, n01n218, n01n219]) (by decide)))) (ext_split (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n220, n01n221, n01n222, n01n223]) (by decide)) (runD V_n01r212.down c_n01w345.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n224, n01n225, n01n226, n01n227]) (by decide)) (ext_split (runD V_n01r212.down c_n01w350.down (by decide) (by decide)) (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n228, n01n229, n01n230, n01n231]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n01r212.down c_n01w355.down (by decide) (by decide)) (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n232, n01n233, n01n234, n01n235]) (by decide))) (ext_split (runD V_n01r212.down c_n01w360.down (by decide) (by decide)) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n236, n01n237, n01n238, n01n239]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n240, n01n241, n01n242, n01n243]) (by decide))))) (ext_split (ext_split (runD V_n01r212.down c_n01w369.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n244, n01n245, n01n246, n01n247]) (by decide))) (ext_split (runD V_n01r212.down c_n01w374.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n248, n01n249, n01n250, n01n251]) (by decide)) (runD V_n01r212.down c_n01w379.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n252, n01n253, n01n254, n01n255]) (by decide)) (runD V_n01r212.down c_n01w384.down (by decide) (by decide))) (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n256, n01n257, n01n258, n01n259]) (by decide)) (runD V_n01r212.down c_n01w389.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n260, n01n261, n01n262, n01n263]) (by decide)) (runD V_n01r212.down c_n01w394.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n264, n01n265, n01n266, n01n267]) (by decide)) (ext_split (runD V_n01r212.down c_n01w399.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n268, n01n269, n01n270, n01n271]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n01r212.down c_n01w404.down (by decide) (by decide)) (runD V_n01r212.down c_n01w405.down (by decide) (by decide))) (ext_split (runD V_n01r212.down c_n01w406.down (by decide) (by decide)) (ext_split (runD V_n01r212.down c_n01w407.down (by decide) (by decide)) (runD V_n01r212.down c_n01w408.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r212.down c_n01w409.down (by decide) (by decide)) (runD V_n01r212.down c_n01w410.down (by decide) (by decide))) (ext_split (runD V_n01r212.down c_n01w411.down (by decide) (by decide)) (ext_split (runD V_n01r212.down c_n01w412.down (by decide) (by decide)) (runD V_n01r212.down c_n01w413.down (by decide) (by decide))))))))

private def F_n01r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2)]
private def I_n01r273 : List (ℕ × ℕ) := [(0, 1), (3, 26710794), (26710796, 26710797), (27042435, 27042436), (27042438, 53753229), (53753231, 53753232)]
private def V_n01r273 : PLift (RootOK F_n01r273 I_n01r273 = true) := ⟨by decide +kernel⟩
private def c_n01w414 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 295 307 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (307, 1)]
private def I_n01r274 : List (ℕ × ℕ) := [(0, 1), (3, 8253967908), (8253967910, 8253967911), (8302027545, 8302027546), (8302027548, 16555995453), (16555995455, 16555995456)]
private def V_n01r274 : PLift (RootOK F_n01r274 I_n01r274 = true) := ⟨by decide +kernel⟩
private def c_n01w415 : PLift ((go 2 F_n01r274 (pp F_n01r274) (ps F_n01r274) 309 0 I_n01r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n273 : Ext F_n01r274 309 0 2 :=
  (runD V_n01r274.down c_n01w415.down (by decide) (by decide))

private def F_n01r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (307, 2)]
private def I_n01r275 : List (ℕ × ℕ) := [(0, 1), (3, 2534021901906), (2534021901908, 2534021901909), (2548722456315, 2548722456316), (2548722456318, 5082744358221), (5082744358223, 5082744358224)]
private def V_n01r275 : PLift (RootOK F_n01r275 I_n01r275 = true) := ⟨by decide +kernel⟩
private def c_n01w416 : PLift ((go 2 F_n01r275 (pp F_n01r275) (ps F_n01r275) 309 0 I_n01r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n274 : Ext F_n01r275 309 0 2 :=
  (runD V_n01r275.down c_n01w416.down (by decide) (by decide))

private def F_n01r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (307, 3)]
private def I_n01r276 : List (ℕ × ℕ) := [(0, 1), (3, 777944777639292), (777944777639294, 777944777639295), (782457794088705, 782457794088706), (782457794088708, 1560402571727997), (1560402571727999, 1560402571728000)]
private def V_n01r276 : PLift (RootOK F_n01r276 I_n01r276 = true) := ⟨by decide +kernel⟩
private def c_n01w417 : PLift ((go 2 F_n01r276 (pp F_n01r276) (ps F_n01r276) 309 0 I_n01r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n275 : Ext F_n01r276 309 0 2 :=
  (runD V_n01r276.down c_n01w417.down (by decide) (by decide))

private def c_n01w418 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 309 311 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (311, 1)]
private def I_n01r277 : List (ℕ × ℕ) := [(0, 1), (3, 8360811096), (8360811098, 8360811099), (8410197285, 8410197286), (8410197288, 16771008381), (16771008383, 16771008384)]
private def V_n01r277 : PLift (RootOK F_n01r277 I_n01r277 = true) := ⟨by decide +kernel⟩
private def c_n01w419 : PLift ((go 2 F_n01r277 (pp F_n01r277) (ps F_n01r277) 313 0 I_n01r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n276 : Ext F_n01r277 313 0 2 :=
  (runD V_n01r277.down c_n01w419.down (by decide) (by decide))

private def F_n01r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (311, 2)]
private def I_n01r278 : List (ℕ × ℕ) := [(0, 1), (3, 2600266005018), (2600266005020, 2600266005021), (2615571355635, 2615571355636), (2615571355638, 5215837360653), (5215837360655, 5215837360656)]
private def V_n01r278 : PLift (RootOK F_n01r278 I_n01r278 = true) := ⟨by decide +kernel⟩
private def c_n01w420 : PLift ((go 2 F_n01r278 (pp F_n01r278) (ps F_n01r278) 313 0 I_n01r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n277 : Ext F_n01r278 313 0 2 :=
  (runD V_n01r278.down c_n01w420.down (by decide) (by decide))

private def F_n01r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (311, 3)]
private def I_n01r279 : List (ℕ × ℕ) := [(0, 1), (3, 808682781314760), (808682781314762, 808682781314763), (813442691602485, 813442691602486), (813442691602488, 1622125472917245), (1622125472917247, 1622125472917248)]
private def V_n01r279 : PLift (RootOK F_n01r279 I_n01r279 = true) := ⟨by decide +kernel⟩
private def c_n01w421 : PLift ((go 2 F_n01r279 (pp F_n01r279) (ps F_n01r279) 313 0 I_n01r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n278 : Ext F_n01r279 313 0 2 :=
  (runD V_n01r279.down c_n01w421.down (by decide) (by decide))

private def F_n01r280 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (313, 1)]
private def I_n01r280 : List (ℕ × ℕ) := [(0, 1), (3, 8414232690), (8414232692, 8414232693), (8464282155, 8464282156), (8464282158, 16878514845), (16878514847, 16878514848)]
private def V_n01r280 : PLift (RootOK F_n01r280 I_n01r280 = true) := ⟨by decide +kernel⟩
private def c_n01w422 : PLift ((go 2 F_n01r280 (pp F_n01r280) (ps F_n01r280) 315 0 I_n01r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n279 : Ext F_n01r280 315 0 2 :=
  (runD V_n01r280.down c_n01w422.down (by decide) (by decide))

private def F_n01r281 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (313, 2)]
private def I_n01r281 : List (ℕ × ℕ) := [(0, 1), (3, 2633708586138), (2633708586140, 2633708586141), (2649320314515, 2649320314516), (2649320314518, 5283028900653), (5283028900655, 5283028900656)]
private def V_n01r281 : PLift (RootOK F_n01r281 I_n01r281 = true) := ⟨by decide +kernel⟩
private def c_n01w423 : PLift ((go 2 F_n01r281 (pp F_n01r281) (ps F_n01r281) 315 0 I_n01r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n280 : Ext F_n01r281 315 0 2 :=
  (runD V_n01r281.down c_n01w423.down (by decide) (by decide))

private def F_n01r282 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (313, 3)]
private def I_n01r282 : List (ℕ × ℕ) := [(0, 1), (3, 824350841215362), (824350841215364, 824350841215365), (829237258443195, 829237258443196), (829237258443198, 1653588099658557), (1653588099658559, 1653588099658560)]
private def V_n01r282 : PLift (RootOK F_n01r282 I_n01r282 = true) := ⟨by decide +kernel⟩
private def c_n01w424 : PLift ((go 2 F_n01r282 (pp F_n01r282) (ps F_n01r282) 315 0 I_n01r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n281 : Ext F_n01r282 315 0 2 :=
  (runD V_n01r282.down c_n01w424.down (by decide) (by decide))

private def c_n01w425 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 315 317 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r283 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (317, 1)]
private def I_n01r283 : List (ℕ × ℕ) := [(0, 1), (3, 8521075878), (8521075880, 8521075881), (8572451895, 8572451896), (8572451898, 17093527773), (17093527775, 17093527776)]
private def V_n01r283 : PLift (RootOK F_n01r283 I_n01r283 = true) := ⟨by decide +kernel⟩
private def c_n01w426 : PLift ((go 2 F_n01r283 (pp F_n01r283) (ps F_n01r283) 319 0 I_n01r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n282 : Ext F_n01r283 319 0 2 :=
  (runD V_n01r283.down c_n01w426.down (by decide) (by decide))

private def F_n01r284 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (317, 2)]
private def I_n01r284 : List (ℕ × ℕ) := [(0, 1), (3, 2701234807506), (2701234807508, 2701234807509), (2717467250715, 2717467250716), (2717467250718, 5418702058221), (5418702058223, 5418702058224)]
private def V_n01r284 : PLift (RootOK F_n01r284 I_n01r284 = true) := ⟨by decide +kernel⟩
private def c_n01w427 : PLift ((go 2 F_n01r284 (pp F_n01r284) (ps F_n01r284) 319 0 I_n01r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n283 : Ext F_n01r284 319 0 2 :=
  (runD V_n01r284.down c_n01w427.down (by decide) (by decide))

private def F_n01r285 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (317, 3)]
private def I_n01r285 : List (ℕ × ℕ) := [(0, 1), (3, 856291487733582), (856291487733584, 856291487733585), (861437118476655, 861437118476656), (861437118476658, 1717728606210237), (1717728606210239, 1717728606210240)]
private def V_n01r285 : PLift (RootOK F_n01r285 I_n01r285 = true) := ⟨by decide +kernel⟩
private def c_n01w428 : PLift ((go 2 F_n01r285 (pp F_n01r285) (ps F_n01r285) 319 0 I_n01r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n284 : Ext F_n01r285 319 0 2 :=
  (runD V_n01r285.down c_n01w428.down (by decide) (by decide))

private def c_n01w429 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 319 331 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r286 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (331, 1)]
private def I_n01r286 : List (ℕ × ℕ) := [(0, 1), (3, 8895027036), (8895027038, 8895027039), (8951045985, 8951045986), (8951045988, 17846073021), (17846073023, 17846073024)]
private def V_n01r286 : PLift (RootOK F_n01r286 I_n01r286 = true) := ⟨by decide +kernel⟩
private def c_n01w430 : PLift ((go 2 F_n01r286 (pp F_n01r286) (ps F_n01r286) 333 0 I_n01r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n285 : Ext F_n01r286 333 0 2 :=
  (runD V_n01r286.down c_n01w430.down (by decide) (by decide))

private def F_n01r287 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (331, 2)]
private def I_n01r287 : List (ℕ × ℕ) := [(0, 1), (3, 2944307703138), (2944307703140, 2944307703141), (2962796221035, 2962796221036), (2962796221038, 5907103924173), (5907103924175, 5907103924176)]
private def V_n01r287 : PLift (RootOK F_n01r287 I_n01r287 = true) := ⟨by decide +kernel⟩
private def c_n01w431 : PLift ((go 2 F_n01r287 (pp F_n01r287) (ps F_n01r287) 333 0 I_n01r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n286 : Ext F_n01r287 333 0 2 :=
  (runD V_n01r287.down c_n01w431.down (by decide) (by decide))

private def F_n01r288 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (331, 3)]
private def I_n01r288 : List (ℕ × ℕ) := [(0, 1), (3, 974565903492900), (974565903492902, 974565903492903), (980685549162585, 980685549162586), (980685549162588, 1955251452655485), (1955251452655487, 1955251452655488)]
private def V_n01r288 : PLift (RootOK F_n01r288 I_n01r288 = true) := ⟨by decide +kernel⟩
private def c_n01w432 : PLift ((go 2 F_n01r288 (pp F_n01r288) (ps F_n01r288) 333 0 I_n01r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n287 : Ext F_n01r288 333 0 2 :=
  (runD V_n01r288.down c_n01w432.down (by decide) (by decide))

private def c_n01w433 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 333 337 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r289 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (337, 1)]
private def I_n01r289 : List (ℕ × ℕ) := [(0, 1), (3, 9055291818), (9055291820, 9055291821), (9113300595, 9113300596), (9113300598, 18168592413), (18168592415, 18168592416)]
private def V_n01r289 : PLift (RootOK F_n01r289 I_n01r289 = true) := ⟨by decide +kernel⟩
private def c_n01w434 : PLift ((go 2 F_n01r289 (pp F_n01r289) (ps F_n01r289) 339 0 I_n01r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n288 : Ext F_n01r289 339 0 2 :=
  (runD V_n01r289.down c_n01w434.down (by decide) (by decide))

private def F_n01r290 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (337, 2)]
private def I_n01r290 : List (ℕ × ℕ) := [(0, 1), (3, 3051687096906), (3051687096908, 3051687096909), (3071182300515, 3071182300516), (3071182300518, 6122869397421), (6122869397423, 6122869397424)]
private def V_n01r290 : PLift (RootOK F_n01r290 I_n01r290 = true) := ⟨by decide +kernel⟩
private def c_n01w435 : PLift ((go 2 F_n01r290 (pp F_n01r290) (ps F_n01r290) 339 0 I_n01r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n289 : Ext F_n01r290 339 0 2 :=
  (runD V_n01r290.down c_n01w435.down (by decide) (by decide))

private def F_n01r291 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (337, 3)]
private def I_n01r291 : List (ℕ × ℕ) := [(0, 1), (3, 1028418605411562), (1028418605411564, 1028418605411565), (1034988435273555, 1034988435273556), (1034988435273558, 2063407040685117), (2063407040685119, 2063407040685120)]
private def V_n01r291 : PLift (RootOK F_n01r291 I_n01r291 = true) := ⟨by decide +kernel⟩
private def c_n01w436 : PLift ((go 2 F_n01r291 (pp F_n01r291) (ps F_n01r291) 339 0 I_n01r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n290 : Ext F_n01r291 339 0 2 :=
  (runD V_n01r291.down c_n01w436.down (by decide) (by decide))

private def c_n01w437 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 339 347 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r292 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (347, 1)]
private def I_n01r292 : List (ℕ × ℕ) := [(0, 1), (3, 9322399788), (9322399790, 9322399791), (9383724945, 9383724946), (9383724948, 18706124733), (18706124735, 18706124736)]
private def V_n01r292 : PLift (RootOK F_n01r292 I_n01r292 = true) := ⟨by decide +kernel⟩
private def c_n01w438 : PLift ((go 2 F_n01r292 (pp F_n01r292) (ps F_n01r292) 349 0 I_n01r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n291 : Ext F_n01r292 349 0 2 :=
  (runD V_n01r292.down c_n01w438.down (by decide) (by decide))

private def F_n01r293 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (347, 2)]
private def I_n01r293 : List (ℕ × ℕ) := [(0, 1), (3, 3234926480706), (3234926480708, 3234926480709), (3256152555915, 3256152555916), (3256152555918, 6491079036621), (6491079036623, 6491079036624)]
private def V_n01r293 : PLift (RootOK F_n01r293 I_n01r293 = true) := ⟨by decide +kernel⟩
private def c_n01w439 : PLift ((go 2 F_n01r293 (pp F_n01r293) (ps F_n01r293) 349 0 I_n01r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n292 : Ext F_n01r293 349 0 2 :=
  (runD V_n01r293.down c_n01w439.down (by decide) (by decide))

private def F_n01r294 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (347, 3)]
private def I_n01r294 : List (ℕ × ℕ) := [(0, 1), (3, 1122519542559252), (1122519542559254, 1122519542559255), (1129884936902505, 1129884936902506), (1129884936902508, 2252404479461757), (2252404479461759, 2252404479461760)]
private def V_n01r294 : PLift (RootOK F_n01r294 I_n01r294 = true) := ⟨by decide +kernel⟩
private def c_n01w440 : PLift ((go 2 F_n01r294 (pp F_n01r294) (ps F_n01r294) 349 0 I_n01r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n293 : Ext F_n01r294 349 0 2 :=
  (runD V_n01r294.down c_n01w440.down (by decide) (by decide))

private def F_n01r295 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (349, 1)]
private def I_n01r295 : List (ℕ × ℕ) := [(0, 1), (3, 9375821382), (9375821384, 9375821385), (9437809815, 9437809816), (9437809818, 18813631197), (18813631199, 18813631200)]
private def V_n01r295 : PLift (RootOK F_n01r295 I_n01r295 = true) := ⟨by decide +kernel⟩
private def c_n01w441 : PLift ((go 2 F_n01r295 (pp F_n01r295) (ps F_n01r295) 351 0 I_n01r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n294 : Ext F_n01r295 351 0 2 :=
  (runD V_n01r295.down c_n01w441.down (by decide) (by decide))

private def F_n01r296 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (349, 2)]
private def I_n01r296 : List (ℕ × ℕ) := [(0, 1), (3, 3272215416594), (3272215416596, 3272215416597), (3293795625435, 3293795625436), (3293795625438, 6566011042029), (6566011042031, 6566011042032)]
private def V_n01r296 : PLift (RootOK F_n01r296 I_n01r296 = true) := ⟨by decide +kernel⟩
private def c_n01w442 : PLift ((go 2 F_n01r296 (pp F_n01r296) (ps F_n01r296) 351 0 I_n01r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n295 : Ext F_n01r296 351 0 2 :=
  (runD V_n01r296.down c_n01w442.down (by decide) (by decide))

private def F_n01r297 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (349, 3)]
private def I_n01r297 : List (ℕ × ℕ) := [(0, 1), (3, 1142003234145582), (1142003234145584, 1142003234145585), (1149534673276815, 1149534673276816), (1149534673276818, 2291537907422397), (2291537907422399, 2291537907422400)]
private def V_n01r297 : PLift (RootOK F_n01r297 I_n01r297 = true) := ⟨by decide +kernel⟩
private def c_n01w443 : PLift ((go 2 F_n01r297 (pp F_n01r297) (ps F_n01r297) 351 0 I_n01r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n296 : Ext F_n01r297 351 0 2 :=
  (runD V_n01r297.down c_n01w443.down (by decide) (by decide))

private def c_n01w444 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 351 353 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r298 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (353, 1)]
private def I_n01r298 : List (ℕ × ℕ) := [(0, 1), (3, 9482664570), (9482664572, 9482664573), (9545979555, 9545979556), (9545979558, 19028644125), (19028644127, 19028644128)]
private def V_n01r298 : PLift (RootOK F_n01r298 I_n01r298 = true) := ⟨by decide +kernel⟩
private def c_n01w445 : PLift ((go 2 F_n01r298 (pp F_n01r298) (ps F_n01r298) 355 0 I_n01r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n297 : Ext F_n01r298 355 0 2 :=
  (runD V_n01r298.down c_n01w445.down (by decide) (by decide))

private def F_n01r299 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (353, 2)]
private def I_n01r299 : List (ℕ × ℕ) := [(0, 1), (3, 3347434347498), (3347434347500, 3347434347501), (3369730782915, 3369730782916), (3369730782918, 6717165130413), (6717165130415, 6717165130416)]
private def V_n01r299 : PLift (RootOK F_n01r299 I_n01r299 = true) := ⟨by decide +kernel⟩
private def c_n01w446 : PLift ((go 2 F_n01r299 (pp F_n01r299) (ps F_n01r299) 355 0 I_n01r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n298 : Ext F_n01r299 355 0 2 :=
  (runD V_n01r299.down c_n01w446.down (by decide) (by decide))

private def F_n01r300 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (353, 3)]
private def I_n01r300 : List (ℕ × ℕ) := [(0, 1), (3, 1181644378421082), (1181644378421084, 1181644378421085), (1189514966368995, 1189514966368996), (1189514966368998, 2371159344790077), (2371159344790079, 2371159344790080)]
private def V_n01r300 : PLift (RootOK F_n01r300 I_n01r300 = true) := ⟨by decide +kernel⟩
private def c_n01w447 : PLift ((go 2 F_n01r300 (pp F_n01r300) (ps F_n01r300) 355 0 I_n01r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n299 : Ext F_n01r300 355 0 2 :=
  (runD V_n01r300.down c_n01w447.down (by decide) (by decide))

private def c_n01w448 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 355 359 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r301 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (359, 1)]
private def I_n01r301 : List (ℕ × ℕ) := [(0, 1), (3, 9642929352), (9642929354, 9642929355), (9708234165, 9708234166), (9708234168, 19351163517), (19351163519, 19351163520)]
private def V_n01r301 : PLift (RootOK F_n01r301 I_n01r301 = true) := ⟨by decide +kernel⟩
private def c_n01w449 : PLift ((go 2 F_n01r301 (pp F_n01r301) (ps F_n01r301) 361 0 I_n01r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n300 : Ext F_n01r301 361 0 2 :=
  (runD V_n01r301.down c_n01w449.down (by decide) (by decide))

private def F_n01r302 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (359, 2)]
private def I_n01r302 : List (ℕ × ℕ) := [(0, 1), (3, 3461865391674), (3461865391676, 3461865391677), (3485256065235, 3485256065236), (3485256065238, 6947121456909), (6947121456911, 6947121456912)]
private def V_n01r302 : PLift (RootOK F_n01r302 I_n01r302 = true) := ⟨by decide +kernel⟩
private def c_n01w450 : PLift ((go 2 F_n01r302 (pp F_n01r302) (ps F_n01r302) 361 0 I_n01r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n301 : Ext F_n01r302 361 0 2 :=
  (runD V_n01r302.down c_n01w450.down (by decide) (by decide))

private def F_n01r303 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 2), (359, 3)]
private def I_n01r303 : List (ℕ × ℕ) := [(0, 1), (3, 1242809729365272), (1242809729365274, 1242809729365275), (1251206927419365, 1251206927419366), (1251206927419368, 2494016656784637), (2494016656784639, 2494016656784640)]
private def V_n01r303 : PLift (RootOK F_n01r303 I_n01r303 = true) := ⟨by decide +kernel⟩
private def c_n01w451 : PLift ((go 2 F_n01r303 (pp F_n01r303) (ps F_n01r303) 361 0 I_n01r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n302 : Ext F_n01r303 361 0 2 :=
  (runD V_n01r303.down c_n01w451.down (by decide) (by decide))

private def c_n01w452 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 361 367 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w453 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 367 371 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w454 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 371 379 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w455 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 379 383 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w456 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 383 389 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w457 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 389 397 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w458 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 397 401 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w459 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 401 409 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w460 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 409 419 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w461 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 419 421 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w462 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 421 433 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w463 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 433 443 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w464 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 443 461 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w465 : PLift ((go 3 F_n01r273 (pp F_n01r273) (ps F_n01r273) 461 0 I_n01r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n303 : Ext F_n01r273 295 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n01r273.down c_n01w414.down (by decide) (by decide)) (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n273, n01n274, n01n275]) (by decide))) (ext_split (runD V_n01r273.down c_n01w418.down (by decide) (by decide)) (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n276, n01n277, n01n278]) (by decide)))) (ext_split (ext_split (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n279, n01n280, n01n281]) (by decide)) (runD V_n01r273.down c_n01w425.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n282, n01n283, n01n284]) (by decide)) (runD V_n01r273.down c_n01w429.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n285, n01n286, n01n287]) (by decide)) (runD V_n01r273.down c_n01w433.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n288, n01n289, n01n290]) (by decide)) (runD V_n01r273.down c_n01w437.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n291, n01n292, n01n293]) (by decide)) (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n294, n01n295, n01n296]) (by decide))) (ext_split (runD V_n01r273.down c_n01w444.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n297, n01n298, n01n299]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n01r273.down c_n01w448.down (by decide) (by decide)) (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n300, n01n301, n01n302]) (by decide))) (ext_split (runD V_n01r273.down c_n01w452.down (by decide) (by decide)) (runD V_n01r273.down c_n01w453.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r273.down c_n01w454.down (by decide) (by decide)) (runD V_n01r273.down c_n01w455.down (by decide) (by decide))) (ext_split (runD V_n01r273.down c_n01w456.down (by decide) (by decide)) (runD V_n01r273.down c_n01w457.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n01r273.down c_n01w458.down (by decide) (by decide)) (runD V_n01r273.down c_n01w459.down (by decide) (by decide))) (ext_split (runD V_n01r273.down c_n01w460.down (by decide) (by decide)) (runD V_n01r273.down c_n01w461.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r273.down c_n01w462.down (by decide) (by decide)) (runD V_n01r273.down c_n01w463.down (by decide) (by decide))) (ext_split (runD V_n01r273.down c_n01w464.down (by decide) (by decide)) (runD V_n01r273.down c_n01w465.down (by decide) (by decide)))))))

private def F_n01r304 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 3)]
private def I_n01r304 : List (ℕ × ℕ) := [(0, 1), (3, 7826264142), (7826264144, 7826264145), (7923433455, 7923433456), (7923433458, 15749697597), (15749697599, 15749697600)]
private def V_n01r304 : PLift (RootOK F_n01r304 I_n01r304 = true) := ⟨by decide +kernel⟩
private def c_n01w466 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 295 307 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r305 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 3), (307, 1)]
private def I_n01r305 : List (ℕ × ℕ) := [(0, 1), (3, 2418412790112), (2418412790114, 2418412790115), (2432494070685, 2432494070686), (2432494070688, 4850906860797), (4850906860799, 4850906860800)]
private def V_n01r305 : PLift (RootOK F_n01r305 I_n01r305 = true) := ⟨by decide +kernel⟩
private def c_n01w467 : PLift ((go 2 F_n01r305 (pp F_n01r305) (ps F_n01r305) 309 0 I_n01r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n304 : Ext F_n01r305 309 0 2 :=
  (runD V_n01r305.down c_n01w467.down (by decide) (by decide))

private def F_n01r306 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 3), (307, 2)]
private def I_n01r306 : List (ℕ × ℕ) := [(0, 1), (3, 742468476262902), (742468476262904, 742468476262905), (746775679700295, 746775679700296), (746775679700298, 1489244155963197), (1489244155963199, 1489244155963200)]
private def V_n01r306 : PLift (RootOK F_n01r306 I_n01r306 = true) := ⟨by decide +kernel⟩
private def c_n01w468 : PLift ((go 2 F_n01r306 (pp F_n01r306) (ps F_n01r306) 309 0 I_n01r306 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n305 : Ext F_n01r306 309 0 2 :=
  (runD V_n01r306.down c_n01w468.down (by decide) (by decide))

private def c_n01w469 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 309 311 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n01r307 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 3), (311, 1)]
private def I_n01r307 : List (ℕ × ℕ) := [(0, 1), (3, 2449717846692), (2449717846694, 2449717846695), (2464187804505, 2464187804506), (2464187804508, 4913905651197), (4913905651199, 4913905651200)]
private def V_n01r307 : PLift (RootOK F_n01r307 I_n01r307 = true) := ⟨by decide +kernel⟩
private def c_n01w470 : PLift ((go 2 F_n01r307 (pp F_n01r307) (ps F_n01r307) 313 0 I_n01r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n306 : Ext F_n01r307 313 0 2 :=
  (runD V_n01r307.down c_n01w470.down (by decide) (by decide))

private def F_n01r308 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 3), (311, 2)]
private def I_n01r308 : List (ℕ × ℕ) := [(0, 1), (3, 761878000019742), (761878000019744, 761878000019745), (766362407201055, 766362407201056), (766362407201058, 1528240407220797), (1528240407220799, 1528240407220800)]
private def V_n01r308 : PLift (RootOK F_n01r308 I_n01r308 = true) := ⟨by decide +kernel⟩
private def c_n01w471 : PLift ((go 2 F_n01r308 (pp F_n01r308) (ps F_n01r308) 313 0 I_n01r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n307 : Ext F_n01r308 313 0 2 :=
  (runD V_n01r308.down c_n01w471.down (by decide) (by decide))

private def c_n01w472 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 313 317 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w473 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 317 331 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w474 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 331 337 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w475 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 337 347 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w476 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 347 349 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w477 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 349 353 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w478 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 353 359 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w479 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 359 367 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w480 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 367 373 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w481 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 373 379 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w482 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 379 383 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w483 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 383 397 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w484 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 397 409 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w485 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 409 421 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w486 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 421 439 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w487 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 439 467 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w488 : PLift ((go 3 F_n01r304 (pp F_n01r304) (ps F_n01r304) 467 0 I_n01r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n308 : Ext F_n01r304 295 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n01r304.down c_n01w466.down (by decide) (by decide)) (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n304, n01n305]) (by decide))) (ext_split (runD V_n01r304.down c_n01w469.down (by decide) (by decide)) (ext_split (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n01n306, n01n307]) (by decide)) (runD V_n01r304.down c_n01w472.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r304.down c_n01w473.down (by decide) (by decide)) (runD V_n01r304.down c_n01w474.down (by decide) (by decide))) (ext_split (runD V_n01r304.down c_n01w475.down (by decide) (by decide)) (ext_split (runD V_n01r304.down c_n01w476.down (by decide) (by decide)) (runD V_n01r304.down c_n01w477.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n01r304.down c_n01w478.down (by decide) (by decide)) (runD V_n01r304.down c_n01w479.down (by decide) (by decide))) (ext_split (runD V_n01r304.down c_n01w480.down (by decide) (by decide)) (ext_split (runD V_n01r304.down c_n01w481.down (by decide) (by decide)) (runD V_n01r304.down c_n01w482.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n01r304.down c_n01w483.down (by decide) (by decide)) (ext_split (runD V_n01r304.down c_n01w484.down (by decide) (by decide)) (runD V_n01r304.down c_n01w485.down (by decide) (by decide)))) (ext_split (runD V_n01r304.down c_n01w486.down (by decide) (by decide)) (ext_split (runD V_n01r304.down c_n01w487.down (by decide) (by decide)) (runD V_n01r304.down c_n01w488.down (by decide) (by decide)))))))

private def F_n01r309 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (293, 4)]
private def I_n01r309 : List (ℕ × ℕ) := [(0, 1), (3, 2293095395106), (2293095395108, 2293095395109), (2321566002315, 2321566002316), (2321566002318, 4614661397421), (4614661397423, 4614661397424)]
private def V_n01r309 : PLift (RootOK F_n01r309 I_n01r309 = true) := ⟨by decide +kernel⟩
private def c_n01w489 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 295 313 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w490 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 313 331 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w491 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 331 347 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w492 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 347 353 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w493 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 353 373 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w494 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 373 397 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w495 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 397 431 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n01w496 : PLift ((go 3 F_n01r309 (pp F_n01r309) (ps F_n01r309) 431 0 I_n01r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n01n309 : Ext F_n01r309 295 0 3 :=
  (ext_split (ext_split (ext_split (runD V_n01r309.down c_n01w489.down (by decide) (by decide)) (runD V_n01r309.down c_n01w490.down (by decide) (by decide))) (ext_split (runD V_n01r309.down c_n01w491.down (by decide) (by decide)) (runD V_n01r309.down c_n01w492.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n01r309.down c_n01w493.down (by decide) (by decide)) (runD V_n01r309.down c_n01w494.down (by decide) (by decide))) (ext_split (runD V_n01r309.down c_n01w495.down (by decide) (by decide)) (runD V_n01r309.down c_n01w496.down (by decide) (by decide)))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (191, 1, true)] 193 0 3 (10 ^ 21) :=
  linkI (p := 191) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n01n211)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (293, 1, false)] 295 0 3 (10 ^ 21) :=
  linkI (p := 293) (a := 1) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n01n272, n01n303, n01n308, n01n309]) e hae)

end Erdos470S173Ln01

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2]
  exact ⟨Erdos470S173Ln01.k_0, Erdos470S173Ln01.k_1⟩

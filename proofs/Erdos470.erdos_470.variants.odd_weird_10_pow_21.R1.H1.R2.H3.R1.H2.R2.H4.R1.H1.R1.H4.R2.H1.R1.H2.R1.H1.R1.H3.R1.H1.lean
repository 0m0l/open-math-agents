import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H3.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln12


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

private def F_n12r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1)]
private def I_n12r0 : List (ℕ × ℕ) := [(0, 1), (3, 62112), (62114, 62115), (62685, 62686), (62688, 124797), (124799, 124800)]
private def V_n12r0 : PLift (RootOK F_n12r0 I_n12r0 = true) := ⟨by decide +kernel⟩
private def c_n12w0 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 201 223 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (223, 1)]
private def I_n12r1 : List (ℕ × ℕ) := [(0, 1), (3, 13976442), (13976444, 13976445), (13978755, 13978756), (13978758, 27955197), (27955199, 27955200)]
private def V_n12r1 : PLift (RootOK F_n12r1 I_n12r1 = true) := ⟨by decide +kernel⟩
private def c_n12w1 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 225 13555 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w2 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 13555 15053 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w3 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 15053 16531 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w4 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 16531 18033 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w5 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 18033 19521 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w6 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 19521 21017 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w7 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 21017 22501 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w8 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 22501 23981 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w9 : PLift ((go 2 F_n12r1 (pp F_n12r1) (ps F_n12r1) 23981 0 I_n12r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n0 : Ext F_n12r1 225 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n12r1.down c_n12w1.down (by decide) (by decide)) (runD V_n12r1.down c_n12w2.down (by decide) (by decide))) (ext_split (runD V_n12r1.down c_n12w3.down (by decide) (by decide)) (runD V_n12r1.down c_n12w4.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r1.down c_n12w5.down (by decide) (by decide)) (runD V_n12r1.down c_n12w6.down (by decide) (by decide))) (ext_split (runD V_n12r1.down c_n12w7.down (by decide) (by decide)) (ext_split (runD V_n12r1.down c_n12w8.down (by decide) (by decide)) (runD V_n12r1.down c_n12w9.down (by decide) (by decide))))))

private def F_n12r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (223, 2)]
private def I_n12r2 : List (ℕ × ℕ) := [(0, 1), (3, 3116872032), (3116872034, 3116872035), (3117262365, 3117262366), (3117262368, 6234134397), (6234134399, 6234134400)]
private def V_n12r2 : PLift (RootOK F_n12r2 I_n12r2 = true) := ⟨by decide +kernel⟩
private def c_n12w10 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 225 17891 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w11 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 17891 19835 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w12 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 19835 21755 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w13 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 21755 23675 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w14 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 23675 25639 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w15 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 25639 27625 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w16 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 27625 29565 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w17 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 29565 31563 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w18 : PLift ((go 2 F_n12r2 (pp F_n12r2) (ps F_n12r2) 31563 0 I_n12r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n1 : Ext F_n12r2 225 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n12r2.down c_n12w10.down (by decide) (by decide)) (runD V_n12r2.down c_n12w11.down (by decide) (by decide))) (ext_split (runD V_n12r2.down c_n12w12.down (by decide) (by decide)) (runD V_n12r2.down c_n12w13.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r2.down c_n12w14.down (by decide) (by decide)) (runD V_n12r2.down c_n12w15.down (by decide) (by decide))) (ext_split (runD V_n12r2.down c_n12w16.down (by decide) (by decide)) (ext_split (runD V_n12r2.down c_n12w17.down (by decide) (by decide)) (runD V_n12r2.down c_n12w18.down (by decide) (by decide))))))

private def F_n12r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (223, 3)]
private def I_n12r3 : List (ℕ × ℕ) := [(0, 1), (3, 695062588602), (695062588604, 695062588605), (695149507395, 695149507396), (695149507398, 1390212095997), (1390212095999, 1390212096000)]
private def V_n12r3 : PLift (RootOK F_n12r3 I_n12r3 = true) := ⟨by decide +kernel⟩
private def c_n12w19 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 225 18131 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w20 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 18131 20275 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w21 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 20275 22235 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w22 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 22235 24149 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w23 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 24149 26121 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w24 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 26121 28083 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w25 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 28083 30045 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w26 : PLift ((go 2 F_n12r3 (pp F_n12r3) (ps F_n12r3) 30045 0 I_n12r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n2 : Ext F_n12r3 225 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n12r3.down c_n12w19.down (by decide) (by decide)) (runD V_n12r3.down c_n12w20.down (by decide) (by decide))) (ext_split (runD V_n12r3.down c_n12w21.down (by decide) (by decide)) (runD V_n12r3.down c_n12w22.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r3.down c_n12w23.down (by decide) (by decide)) (runD V_n12r3.down c_n12w24.down (by decide) (by decide))) (ext_split (runD V_n12r3.down c_n12w25.down (by decide) (by decide)) (runD V_n12r3.down c_n12w26.down (by decide) (by decide)))))

private def F_n12r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (223, 4)]
private def I_n12r4 : List (ℕ × ℕ) := [(0, 1), (3, 154998957383712), (154998957383714, 154998957383715), (155018340149085, 155018340149086), (155018340149088, 310017297532797), (310017297532799, 310017297532800)]
private def V_n12r4 : PLift (RootOK F_n12r4 I_n12r4 = true) := ⟨by decide +kernel⟩
private def c_n12w27 : PLift ((go 2 F_n12r4 (pp F_n12r4) (ps F_n12r4) 225 0 I_n12r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n3 : Ext F_n12r4 225 0 2 :=
  (runD V_n12r4.down c_n12w27.down (by decide) (by decide))

private def c_n12w28 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 225 227 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (227, 1)]
private def I_n12r5 : List (ℕ × ℕ) := [(0, 1), (3, 14224902), (14224904, 14224905), (14229495, 14229496), (14229498, 28454397), (28454399, 28454400)]
private def V_n12r5 : PLift (RootOK F_n12r5 I_n12r5 = true) := ⟨by decide +kernel⟩
private def c_n12w29 : PLift ((go 2 F_n12r5 (pp F_n12r5) (ps F_n12r5) 229 7603 I_n12r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w30 : PLift ((go 2 F_n12r5 (pp F_n12r5) (ps F_n12r5) 7603 9041 I_n12r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w31 : PLift ((go 2 F_n12r5 (pp F_n12r5) (ps F_n12r5) 9041 10475 I_n12r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w32 : PLift ((go 2 F_n12r5 (pp F_n12r5) (ps F_n12r5) 10475 11969 I_n12r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w33 : PLift ((go 2 F_n12r5 (pp F_n12r5) (ps F_n12r5) 11969 0 I_n12r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n4 : Ext F_n12r5 229 0 2 :=
  (ext_split (ext_split (runD V_n12r5.down c_n12w29.down (by decide) (by decide)) (runD V_n12r5.down c_n12w30.down (by decide) (by decide))) (ext_split (runD V_n12r5.down c_n12w31.down (by decide) (by decide)) (ext_split (runD V_n12r5.down c_n12w32.down (by decide) (by decide)) (runD V_n12r5.down c_n12w33.down (by decide) (by decide)))))

private def F_n12r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (227, 2)]
private def I_n12r6 : List (ℕ × ℕ) := [(0, 1), (3, 3229178232), (3229178234, 3229178235), (3230095365, 3230095366), (3230095368, 6459273597), (6459273599, 6459273600)]
private def V_n12r6 : PLift (RootOK F_n12r6 I_n12r6 = true) := ⟨by decide +kernel⟩
private def c_n12w34 : PLift ((go 2 F_n12r6 (pp F_n12r6) (ps F_n12r6) 229 8939 I_n12r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w35 : PLift ((go 2 F_n12r6 (pp F_n12r6) (ps F_n12r6) 8939 10817 I_n12r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w36 : PLift ((go 2 F_n12r6 (pp F_n12r6) (ps F_n12r6) 10817 12709 I_n12r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w37 : PLift ((go 2 F_n12r6 (pp F_n12r6) (ps F_n12r6) 12709 0 I_n12r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n5 : Ext F_n12r6 229 0 2 :=
  (ext_split (ext_split (runD V_n12r6.down c_n12w34.down (by decide) (by decide)) (runD V_n12r6.down c_n12w35.down (by decide) (by decide))) (ext_split (runD V_n12r6.down c_n12w36.down (by decide) (by decide)) (runD V_n12r6.down c_n12w37.down (by decide) (by decide))))

private def F_n12r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (227, 3)]
private def I_n12r7 : List (ℕ × ℕ) := [(0, 1), (3, 733023584142), (733023584144, 733023584145), (733231647855, 733231647856), (733231647858, 1466255231997), (1466255231999, 1466255232000)]
private def V_n12r7 : PLift (RootOK F_n12r7 I_n12r7 = true) := ⟨by decide +kernel⟩
private def c_n12w38 : PLift ((go 2 F_n12r7 (pp F_n12r7) (ps F_n12r7) 229 8941 I_n12r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w39 : PLift ((go 2 F_n12r7 (pp F_n12r7) (ps F_n12r7) 8941 10825 I_n12r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w40 : PLift ((go 2 F_n12r7 (pp F_n12r7) (ps F_n12r7) 10825 12721 I_n12r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w41 : PLift ((go 2 F_n12r7 (pp F_n12r7) (ps F_n12r7) 12721 0 I_n12r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n6 : Ext F_n12r7 229 0 2 :=
  (ext_split (ext_split (runD V_n12r7.down c_n12w38.down (by decide) (by decide)) (runD V_n12r7.down c_n12w39.down (by decide) (by decide))) (ext_split (runD V_n12r7.down c_n12w40.down (by decide) (by decide)) (runD V_n12r7.down c_n12w41.down (by decide) (by decide))))

private def F_n12r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (227, 4)]
private def I_n12r8 : List (ℕ × ℕ) := [(0, 1), (3, 166396353725712), (166396353725714, 166396353725715), (166443584063085, 166443584063086), (166443584063088, 332839937788797), (332839937788799, 332839937788800)]
private def V_n12r8 : PLift (RootOK F_n12r8 I_n12r8 = true) := ⟨by decide +kernel⟩
private def c_n12w42 : PLift ((go 2 F_n12r8 (pp F_n12r8) (ps F_n12r8) 229 0 I_n12r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n7 : Ext F_n12r8 229 0 2 :=
  (runD V_n12r8.down c_n12w42.down (by decide) (by decide))

private def F_n12r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (229, 1)]
private def I_n12r9 : List (ℕ × ℕ) := [(0, 1), (3, 14349132), (14349134, 14349135), (14354865, 14354866), (14354868, 28703997), (28703999, 28704000)]
private def V_n12r9 : PLift (RootOK F_n12r9 I_n12r9 = true) := ⟨by decide +kernel⟩
private def c_n12w43 : PLift ((go 2 F_n12r9 (pp F_n12r9) (ps F_n12r9) 231 6371 I_n12r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w44 : PLift ((go 2 F_n12r9 (pp F_n12r9) (ps F_n12r9) 6371 7817 I_n12r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w45 : PLift ((go 2 F_n12r9 (pp F_n12r9) (ps F_n12r9) 7817 9227 I_n12r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w46 : PLift ((go 2 F_n12r9 (pp F_n12r9) (ps F_n12r9) 9227 0 I_n12r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n8 : Ext F_n12r9 231 0 2 :=
  (ext_split (ext_split (runD V_n12r9.down c_n12w43.down (by decide) (by decide)) (runD V_n12r9.down c_n12w44.down (by decide) (by decide))) (ext_split (runD V_n12r9.down c_n12w45.down (by decide) (by decide)) (runD V_n12r9.down c_n12w46.down (by decide) (by decide))))

private def F_n12r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (229, 2)]
private def I_n12r10 : List (ℕ × ℕ) := [(0, 1), (3, 3286076712), (3286076714, 3286076715), (3287264085, 3287264086), (3287264088, 6573340797), (6573340799, 6573340800)]
private def V_n12r10 : PLift (RootOK F_n12r10 I_n12r10 = true) := ⟨by decide +kernel⟩
private def c_n12w47 : PLift ((go 2 F_n12r10 (pp F_n12r10) (ps F_n12r10) 231 7121 I_n12r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w48 : PLift ((go 2 F_n12r10 (pp F_n12r10) (ps F_n12r10) 7121 8969 I_n12r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w49 : PLift ((go 2 F_n12r10 (pp F_n12r10) (ps F_n12r10) 8969 10837 I_n12r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w50 : PLift ((go 2 F_n12r10 (pp F_n12r10) (ps F_n12r10) 10837 0 I_n12r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n9 : Ext F_n12r10 231 0 2 :=
  (ext_split (ext_split (runD V_n12r10.down c_n12w47.down (by decide) (by decide)) (runD V_n12r10.down c_n12w48.down (by decide) (by decide))) (ext_split (runD V_n12r10.down c_n12w49.down (by decide) (by decide)) (runD V_n12r10.down c_n12w50.down (by decide) (by decide))))

private def F_n12r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (229, 3)]
private def I_n12r11 : List (ℕ × ℕ) := [(0, 1), (3, 752511692532), (752511692534, 752511692535), (752783475465, 752783475466), (752783475468, 1505295167997), (1505295167999, 1505295168000)]
private def V_n12r11 : PLift (RootOK F_n12r11 I_n12r11 = true) := ⟨by decide +kernel⟩
private def c_n12w51 : PLift ((go 2 F_n12r11 (pp F_n12r11) (ps F_n12r11) 231 7395 I_n12r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w52 : PLift ((go 2 F_n12r11 (pp F_n12r11) (ps F_n12r11) 7395 9269 I_n12r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w53 : PLift ((go 2 F_n12r11 (pp F_n12r11) (ps F_n12r11) 9269 0 I_n12r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n10 : Ext F_n12r11 231 0 2 :=
  (ext_split (runD V_n12r11.down c_n12w51.down (by decide) (by decide)) (ext_split (runD V_n12r11.down c_n12w52.down (by decide) (by decide)) (runD V_n12r11.down c_n12w53.down (by decide) (by decide))))

private def F_n12r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (229, 4)]
private def I_n12r12 : List (ℕ × ℕ) := [(0, 1), (3, 172325177715312), (172325177715314, 172325177715315), (172387415881485, 172387415881486), (172387415881488, 344712593596797), (344712593596799, 344712593596800)]
private def V_n12r12 : PLift (RootOK F_n12r12 I_n12r12 = true) := ⟨by decide +kernel⟩
private def c_n12w54 : PLift ((go 2 F_n12r12 (pp F_n12r12) (ps F_n12r12) 231 0 I_n12r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n11 : Ext F_n12r12 231 0 2 :=
  (runD V_n12r12.down c_n12w54.down (by decide) (by decide))

private def c_n12w55 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 231 233 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (233, 1)]
private def I_n12r13 : List (ℕ × ℕ) := [(0, 1), (3, 14597592), (14597594, 14597595), (14605605, 14605606), (14605608, 29203197), (29203199, 29203200)]
private def V_n12r13 : PLift (RootOK F_n12r13 I_n12r13 = true) := ⟨by decide +kernel⟩
private def c_n12w56 : PLift ((go 2 F_n12r13 (pp F_n12r13) (ps F_n12r13) 235 5021 I_n12r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w57 : PLift ((go 2 F_n12r13 (pp F_n12r13) (ps F_n12r13) 5021 6397 I_n12r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w58 : PLift ((go 2 F_n12r13 (pp F_n12r13) (ps F_n12r13) 6397 0 I_n12r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n12 : Ext F_n12r13 235 0 2 :=
  (ext_split (runD V_n12r13.down c_n12w56.down (by decide) (by decide)) (ext_split (runD V_n12r13.down c_n12w57.down (by decide) (by decide)) (runD V_n12r13.down c_n12w58.down (by decide) (by decide))))

private def F_n12r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (233, 2)]
private def I_n12r14 : List (ℕ × ℕ) := [(0, 1), (3, 3401364432), (3401364434, 3401364435), (3403105965, 3403105966), (3403105968, 6804470397), (6804470399, 6804470400)]
private def V_n12r14 : PLift (RootOK F_n12r14 I_n12r14 = true) := ⟨by decide +kernel⟩
private def c_n12w59 : PLift ((go 2 F_n12r14 (pp F_n12r14) (ps F_n12r14) 235 5407 I_n12r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w60 : PLift ((go 2 F_n12r14 (pp F_n12r14) (ps F_n12r14) 5407 6971 I_n12r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w61 : PLift ((go 2 F_n12r14 (pp F_n12r14) (ps F_n12r14) 6971 0 I_n12r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n13 : Ext F_n12r14 235 0 2 :=
  (ext_split (runD V_n12r14.down c_n12w59.down (by decide) (by decide)) (ext_split (runD V_n12r14.down c_n12w60.down (by decide) (by decide)) (runD V_n12r14.down c_n12w61.down (by decide) (by decide))))

private def F_n12r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (233, 3)]
private def I_n12r15 : List (ℕ × ℕ) := [(0, 1), (3, 792518038152), (792518038154, 792518038155), (792923689845, 792923689846), (792923689848, 1585441727997), (1585441727999, 1585441728000)]
private def V_n12r15 : PLift (RootOK F_n12r15 I_n12r15 = true) := ⟨by decide +kernel⟩
private def c_n12w62 : PLift ((go 2 F_n12r15 (pp F_n12r15) (ps F_n12r15) 235 5743 I_n12r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w63 : PLift ((go 2 F_n12r15 (pp F_n12r15) (ps F_n12r15) 5743 7603 I_n12r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w64 : PLift ((go 2 F_n12r15 (pp F_n12r15) (ps F_n12r15) 7603 0 I_n12r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n14 : Ext F_n12r15 235 0 2 :=
  (ext_split (runD V_n12r15.down c_n12w62.down (by decide) (by decide)) (ext_split (runD V_n12r15.down c_n12w63.down (by decide) (by decide)) (runD V_n12r15.down c_n12w64.down (by decide) (by decide))))

private def F_n12r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (233, 4)]
private def I_n12r16 : List (ℕ × ℕ) := [(0, 1), (3, 184656703014912), (184656703014914, 184656703014915), (184751219733885, 184751219733886), (184751219733888, 369407922748797), (369407922748799, 369407922748800)]
private def V_n12r16 : PLift (RootOK F_n12r16 I_n12r16 = true) := ⟨by decide +kernel⟩
private def c_n12w65 : PLift ((go 2 F_n12r16 (pp F_n12r16) (ps F_n12r16) 235 0 I_n12r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n15 : Ext F_n12r16 235 0 2 :=
  (runD V_n12r16.down c_n12w65.down (by decide) (by decide))

private def c_n12w66 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 235 239 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (239, 1)]
private def I_n12r17 : List (ℕ × ℕ) := [(0, 1), (3, 14970282), (14970284, 14970285), (14981715, 14981716), (14981718, 29951997), (29951999, 29952000)]
private def V_n12r17 : PLift (RootOK F_n12r17 I_n12r17 = true) := ⟨by decide +kernel⟩
private def c_n12w67 : PLift ((go 2 F_n12r17 (pp F_n12r17) (ps F_n12r17) 241 3917 I_n12r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w68 : PLift ((go 2 F_n12r17 (pp F_n12r17) (ps F_n12r17) 3917 0 I_n12r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n16 : Ext F_n12r17 241 0 2 :=
  (ext_split (runD V_n12r17.down c_n12w67.down (by decide) (by decide)) (runD V_n12r17.down c_n12w68.down (by decide) (by decide)))

private def F_n12r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (239, 2)]
private def I_n12r18 : List (ℕ × ℕ) := [(0, 1), (3, 3578022912), (3578022914, 3578022915), (3580629885, 3580629886), (3580629888, 7158652797), (7158652799, 7158652800)]
private def V_n12r18 : PLift (RootOK F_n12r18 I_n12r18 = true) := ⟨by decide +kernel⟩
private def c_n12w69 : PLift ((go 2 F_n12r18 (pp F_n12r18) (ps F_n12r18) 241 4105 I_n12r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w70 : PLift ((go 2 F_n12r18 (pp F_n12r18) (ps F_n12r18) 4105 5489 I_n12r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w71 : PLift ((go 2 F_n12r18 (pp F_n12r18) (ps F_n12r18) 5489 0 I_n12r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n17 : Ext F_n12r18 241 0 2 :=
  (ext_split (runD V_n12r18.down c_n12w69.down (by decide) (by decide)) (ext_split (runD V_n12r18.down c_n12w70.down (by decide) (by decide)) (runD V_n12r18.down c_n12w71.down (by decide) (by decide))))

private def F_n12r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (239, 3)]
private def I_n12r19 : List (ℕ × ℕ) := [(0, 1), (3, 855147601482), (855147601484, 855147601485), (855770542515, 855770542516), (855770542518, 1710918143997), (1710918143999, 1710918144000)]
private def V_n12r19 : PLift (RootOK F_n12r19 I_n12r19 = true) := ⟨by decide +kernel⟩
private def c_n12w72 : PLift ((go 2 F_n12r19 (pp F_n12r19) (ps F_n12r19) 241 4581 I_n12r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w73 : PLift ((go 2 F_n12r19 (pp F_n12r19) (ps F_n12r19) 4581 0 I_n12r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n18 : Ext F_n12r19 241 0 2 :=
  (ext_split (runD V_n12r19.down c_n12w72.down (by decide) (by decide)) (runD V_n12r19.down c_n12w73.down (by decide) (by decide)))

private def F_n12r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (239, 4)]
private def I_n12r20 : List (ℕ × ℕ) := [(0, 1), (3, 204380276879712), (204380276879714, 204380276879715), (204529159661085, 204529159661086), (204529159661088, 408909436540797), (408909436540799, 408909436540800)]
private def V_n12r20 : PLift (RootOK F_n12r20 I_n12r20 = true) := ⟨by decide +kernel⟩
private def c_n12w74 : PLift ((go 2 F_n12r20 (pp F_n12r20) (ps F_n12r20) 241 0 I_n12r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n19 : Ext F_n12r20 241 0 2 :=
  (runD V_n12r20.down c_n12w74.down (by decide) (by decide))

private def F_n12r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (241, 1)]
private def I_n12r21 : List (ℕ × ℕ) := [(0, 1), (3, 15094512), (15094514, 15094515), (15107085, 15107086), (15107088, 30201597), (30201599, 30201600)]
private def V_n12r21 : PLift (RootOK F_n12r21 I_n12r21 = true) := ⟨by decide +kernel⟩
private def c_n12w75 : PLift ((go 2 F_n12r21 (pp F_n12r21) (ps F_n12r21) 243 3643 I_n12r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w76 : PLift ((go 2 F_n12r21 (pp F_n12r21) (ps F_n12r21) 3643 0 I_n12r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n20 : Ext F_n12r21 243 0 2 :=
  (ext_split (runD V_n12r21.down c_n12w75.down (by decide) (by decide)) (runD V_n12r21.down c_n12w76.down (by decide) (by decide)))

private def F_n12r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (241, 2)]
private def I_n12r22 : List (ℕ × ℕ) := [(0, 1), (3, 3637902912), (3637902914, 3637902915), (3640807485, 3640807486), (3640807488, 7278710397), (7278710399, 7278710400)]
private def V_n12r22 : PLift (RootOK F_n12r22 I_n12r22 = true) := ⟨by decide +kernel⟩
private def c_n12w77 : PLift ((go 2 F_n12r22 (pp F_n12r22) (ps F_n12r22) 243 3863 I_n12r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w78 : PLift ((go 2 F_n12r22 (pp F_n12r22) (ps F_n12r22) 3863 0 I_n12r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n21 : Ext F_n12r22 243 0 2 :=
  (ext_split (runD V_n12r22.down c_n12w77.down (by decide) (by decide)) (runD V_n12r22.down c_n12w78.down (by decide) (by decide)))

private def F_n12r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (241, 3)]
private def I_n12r23 : List (ℕ × ℕ) := [(0, 1), (3, 876734727312), (876734727314, 876734727315), (877434603885, 877434603886), (877434603888, 1754169331197), (1754169331199, 1754169331200)]
private def V_n12r23 : PLift (RootOK F_n12r23 I_n12r23 = true) := ⟨by decide +kernel⟩
private def c_n12w79 : PLift ((go 2 F_n12r23 (pp F_n12r23) (ps F_n12r23) 243 4281 I_n12r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w80 : PLift ((go 2 F_n12r23 (pp F_n12r23) (ps F_n12r23) 4281 0 I_n12r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n22 : Ext F_n12r23 243 0 2 :=
  (ext_split (runD V_n12r23.down c_n12w79.down (by decide) (by decide)) (runD V_n12r23.down c_n12w80.down (by decide) (by decide)))

private def F_n12r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (241, 4)]
private def I_n12r24 : List (ℕ × ℕ) := [(0, 1), (3, 211293069407712), (211293069407714, 211293069407715), (211461739536285, 211461739536286), (211461739536288, 422754808943997), (422754808943999, 422754808944000)]
private def V_n12r24 : PLift (RootOK F_n12r24 I_n12r24 = true) := ⟨by decide +kernel⟩
private def c_n12w81 : PLift ((go 2 F_n12r24 (pp F_n12r24) (ps F_n12r24) 243 0 I_n12r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n23 : Ext F_n12r24 243 0 2 :=
  (runD V_n12r24.down c_n12w81.down (by decide) (by decide))

private def c_n12w82 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 243 251 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (251, 1)]
private def I_n12r25 : List (ℕ × ℕ) := [(0, 1), (3, 15715662), (15715664, 15715665), (15733935, 15733936), (15733938, 31449597), (31449599, 31449600)]
private def V_n12r25 : PLift (RootOK F_n12r25 I_n12r25 = true) := ⟨by decide +kernel⟩
private def c_n12w83 : PLift ((go 2 F_n12r25 (pp F_n12r25) (ps F_n12r25) 253 2843 I_n12r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w84 : PLift ((go 2 F_n12r25 (pp F_n12r25) (ps F_n12r25) 2843 0 I_n12r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n24 : Ext F_n12r25 253 0 2 :=
  (ext_split (runD V_n12r25.down c_n12w83.down (by decide) (by decide)) (runD V_n12r25.down c_n12w84.down (by decide) (by decide)))

private def F_n12r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (251, 2)]
private def I_n12r26 : List (ℕ × ℕ) := [(0, 1), (3, 3944756712), (3944756714, 3944756715), (3949217685, 3949217686), (3949217688, 7893974397), (7893974399, 7893974400)]
private def V_n12r26 : PLift (RootOK F_n12r26 I_n12r26 = true) := ⟨by decide +kernel⟩
private def c_n12w85 : PLift ((go 2 F_n12r26 (pp F_n12r26) (ps F_n12r26) 253 3109 I_n12r26 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w86 : PLift ((go 2 F_n12r26 (pp F_n12r26) (ps F_n12r26) 3109 0 I_n12r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n25 : Ext F_n12r26 253 0 2 :=
  (ext_split (runD V_n12r26.down c_n12w85.down (by decide) (by decide)) (runD V_n12r26.down c_n12w86.down (by decide) (by decide)))

private def F_n12r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (251, 3)]
private def I_n12r27 : List (ℕ × ℕ) := [(0, 1), (3, 990134060262), (990134060264, 990134060265), (991253638935, 991253638936), (991253638938, 1981387699197), (1981387699199, 1981387699200)]
private def V_n12r27 : PLift (RootOK F_n12r27 I_n12r27 = true) := ⟨by decide +kernel⟩
private def c_n12w87 : PLift ((go 2 F_n12r27 (pp F_n12r27) (ps F_n12r27) 253 3535 I_n12r27 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w88 : PLift ((go 2 F_n12r27 (pp F_n12r27) (ps F_n12r27) 3535 0 I_n12r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n26 : Ext F_n12r27 253 0 2 :=
  (ext_split (runD V_n12r27.down c_n12w87.down (by decide) (by decide)) (runD V_n12r27.down c_n12w88.down (by decide) (by decide)))

private def F_n12r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (251, 4)]
private def I_n12r28 : List (ℕ × ℕ) := [(0, 1), (3, 248523649251312), (248523649251314, 248523649251315), (248804663372685, 248804663372686), (248804663372688, 497328312623997), (497328312623999, 497328312624000)]
private def V_n12r28 : PLift (RootOK F_n12r28 I_n12r28 = true) := ⟨by decide +kernel⟩
private def c_n12w89 : PLift ((go 2 F_n12r28 (pp F_n12r28) (ps F_n12r28) 253 0 I_n12r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n27 : Ext F_n12r28 253 0 2 :=
  (runD V_n12r28.down c_n12w89.down (by decide) (by decide))

private def c_n12w90 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 253 257 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (257, 1)]
private def I_n12r29 : List (ℕ × ℕ) := [(0, 1), (3, 16088352), (16088354, 16088355), (16110045, 16110046), (16110048, 32198397), (32198399, 32198400)]
private def V_n12r29 : PLift (RootOK F_n12r29 I_n12r29 = true) := ⟨by decide +kernel⟩
private def c_n12w91 : PLift ((go 2 F_n12r29 (pp F_n12r29) (ps F_n12r29) 259 2539 I_n12r29 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w92 : PLift ((go 2 F_n12r29 (pp F_n12r29) (ps F_n12r29) 2539 0 I_n12r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n28 : Ext F_n12r29 259 0 2 :=
  (ext_split (runD V_n12r29.down c_n12w91.down (by decide) (by decide)) (runD V_n12r29.down c_n12w92.down (by decide) (by decide)))

private def F_n12r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (257, 2)]
private def I_n12r30 : List (ℕ × ℕ) := [(0, 1), (3, 4134832032), (4134832034, 4134832035), (4140281565, 4140281566), (4140281568, 8275113597), (8275113599, 8275113600)]
private def V_n12r30 : PLift (RootOK F_n12r30 I_n12r30 = true) := ⟨by decide +kernel⟩
private def c_n12w93 : PLift ((go 2 F_n12r30 (pp F_n12r30) (ps F_n12r30) 259 2835 I_n12r30 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w94 : PLift ((go 2 F_n12r30 (pp F_n12r30) (ps F_n12r30) 2835 0 I_n12r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n29 : Ext F_n12r30 259 0 2 :=
  (ext_split (runD V_n12r30.down c_n12w93.down (by decide) (by decide)) (runD V_n12r30.down c_n12w94.down (by decide) (by decide)))

private def F_n12r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (257, 3)]
private def I_n12r31 : List (ℕ × ℕ) := [(0, 1), (3, 1062651957792), (1062651957794, 1062651957795), (1064052362205, 1064052362206), (1064052362208, 2126704319997), (2126704319999, 2126704320000)]
private def V_n12r31 : PLift (RootOK F_n12r31 I_n12r31 = true) := ⟨by decide +kernel⟩
private def c_n12w95 : PLift ((go 2 F_n12r31 (pp F_n12r31) (ps F_n12r31) 259 0 I_n12r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n30 : Ext F_n12r31 259 0 2 :=
  (runD V_n12r31.down c_n12w95.down (by decide) (by decide))

private def F_n12r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (257, 4)]
private def I_n12r32 : List (ℕ × ℕ) := [(0, 1), (3, 273101553278112), (273101553278114, 273101553278115), (273461457086685, 273461457086686), (273461457086688, 546563010364797), (546563010364799, 546563010364800)]
private def V_n12r32 : PLift (RootOK F_n12r32 I_n12r32 = true) := ⟨by decide +kernel⟩
private def c_n12w96 : PLift ((go 2 F_n12r32 (pp F_n12r32) (ps F_n12r32) 259 0 I_n12r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n31 : Ext F_n12r32 259 0 2 :=
  (runD V_n12r32.down c_n12w96.down (by decide) (by decide))

private def c_n12w97 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 259 263 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (263, 1)]
private def I_n12r33 : List (ℕ × ℕ) := [(0, 1), (3, 16461042), (16461044, 16461045), (16486155, 16486156), (16486158, 32947197), (32947199, 32947200)]
private def V_n12r33 : PLift (RootOK F_n12r33 I_n12r33 = true) := ⟨by decide +kernel⟩
private def c_n12w98 : PLift ((go 2 F_n12r33 (pp F_n12r33) (ps F_n12r33) 265 2351 I_n12r33 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w99 : PLift ((go 2 F_n12r33 (pp F_n12r33) (ps F_n12r33) 2351 0 I_n12r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n32 : Ext F_n12r33 265 0 2 :=
  (ext_split (runD V_n12r33.down c_n12w98.down (by decide) (by decide)) (runD V_n12r33.down c_n12w99.down (by decide) (by decide)))

private def F_n12r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (263, 2)]
private def I_n12r34 : List (ℕ × ℕ) := [(0, 1), (3, 4329379632), (4329379634, 4329379635), (4335858765, 4335858766), (4335858768, 8665238397), (8665238399, 8665238400)]
private def V_n12r34 : PLift (RootOK F_n12r34 I_n12r34 = true) := ⟨by decide +kernel⟩
private def c_n12w100 : PLift ((go 2 F_n12r34 (pp F_n12r34) (ps F_n12r34) 265 2659 I_n12r34 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w101 : PLift ((go 2 F_n12r34 (pp F_n12r34) (ps F_n12r34) 2659 0 I_n12r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n33 : Ext F_n12r34 265 0 2 :=
  (ext_split (runD V_n12r34.down c_n12w100.down (by decide) (by decide)) (runD V_n12r34.down c_n12w101.down (by decide) (by decide)))

private def F_n12r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (263, 3)]
private def I_n12r35 : List (ℕ × ℕ) := [(0, 1), (3, 1138626968802), (1138626968804, 1138626968805), (1140330855195, 1140330855196), (1140330855198, 2278957823997), (2278957823999, 2278957824000)]
private def V_n12r35 : PLift (RootOK F_n12r35 I_n12r35 = true) := ⟨by decide +kernel⟩
private def c_n12w102 : PLift ((go 2 F_n12r35 (pp F_n12r35) (ps F_n12r35) 265 0 I_n12r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n34 : Ext F_n12r35 265 0 2 :=
  (runD V_n12r35.down c_n12w102.down (by decide) (by decide))

private def F_n12r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (263, 4)]
private def I_n12r36 : List (ℕ × ℕ) := [(0, 1), (3, 299458892920512), (299458892920514, 299458892920515), (299907014916285, 299907014916286), (299907014916288, 599365907836797), (599365907836799, 599365907836800)]
private def V_n12r36 : PLift (RootOK F_n12r36 I_n12r36 = true) := ⟨by decide +kernel⟩
private def c_n12w103 : PLift ((go 2 F_n12r36 (pp F_n12r36) (ps F_n12r36) 265 0 I_n12r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n35 : Ext F_n12r36 265 0 2 :=
  (runD V_n12r36.down c_n12w103.down (by decide) (by decide))

private def c_n12w104 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 265 269 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (269, 1)]
private def I_n12r37 : List (ℕ × ℕ) := [(0, 1), (3, 16833732), (16833734, 16833735), (16862265, 16862266), (16862268, 33695997), (33695999, 33696000)]
private def V_n12r37 : PLift (RootOK F_n12r37 I_n12r37 = true) := ⟨by decide +kernel⟩
private def c_n12w105 : PLift ((go 2 F_n12r37 (pp F_n12r37) (ps F_n12r37) 271 2203 I_n12r37 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w106 : PLift ((go 2 F_n12r37 (pp F_n12r37) (ps F_n12r37) 2203 0 I_n12r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n36 : Ext F_n12r37 271 0 2 :=
  (ext_split (runD V_n12r37.down c_n12w105.down (by decide) (by decide)) (runD V_n12r37.down c_n12w106.down (by decide) (by decide)))

private def F_n12r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (269, 2)]
private def I_n12r38 : List (ℕ × ℕ) := [(0, 1), (3, 4528399512), (4528399514, 4528399515), (4535949285, 4535949286), (4535949288, 9064348797), (9064348799, 9064348800)]
private def V_n12r38 : PLift (RootOK F_n12r38 I_n12r38 = true) := ⟨by decide +kernel⟩
private def c_n12w107 : PLift ((go 2 F_n12r38 (pp F_n12r38) (ps F_n12r38) 271 0 I_n12r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n37 : Ext F_n12r38 271 0 2 :=
  (runD V_n12r38.down c_n12w107.down (by decide) (by decide))

private def F_n12r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (269, 3)]
private def I_n12r39 : List (ℕ × ℕ) := [(0, 1), (3, 1218139594332), (1218139594334, 1218139594335), (1220170357665, 1220170357666), (1220170357668, 2438309951997), (2438309951999, 2438309952000)]
private def V_n12r39 : PLift (RootOK F_n12r39 I_n12r39 = true) := ⟨by decide +kernel⟩
private def c_n12w108 : PLift ((go 2 F_n12r39 (pp F_n12r39) (ps F_n12r39) 271 0 I_n12r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n38 : Ext F_n12r39 271 0 2 :=
  (runD V_n12r39.down c_n12w108.down (by decide) (by decide))

private def F_n12r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (269, 4)]
private def I_n12r40 : List (ℕ × ℕ) := [(0, 1), (3, 327679551000912), (327679551000914, 327679551000915), (328225826211885, 328225826211886), (328225826211888, 655905377212797), (655905377212799, 655905377212800)]
private def V_n12r40 : PLift (RootOK F_n12r40 I_n12r40 = true) := ⟨by decide +kernel⟩
private def c_n12w109 : PLift ((go 2 F_n12r40 (pp F_n12r40) (ps F_n12r40) 271 0 I_n12r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n39 : Ext F_n12r40 271 0 2 :=
  (runD V_n12r40.down c_n12w109.down (by decide) (by decide))

private def F_n12r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (271, 1)]
private def I_n12r41 : List (ℕ × ℕ) := [(0, 1), (3, 16957962), (16957964, 16957965), (16987635, 16987636), (16987638, 33945597), (33945599, 33945600)]
private def V_n12r41 : PLift (RootOK F_n12r41 I_n12r41 = true) := ⟨by decide +kernel⟩
private def c_n12w110 : PLift ((go 2 F_n12r41 (pp F_n12r41) (ps F_n12r41) 273 2161 I_n12r41 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w111 : PLift ((go 2 F_n12r41 (pp F_n12r41) (ps F_n12r41) 2161 0 I_n12r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n40 : Ext F_n12r41 273 0 2 :=
  (ext_split (runD V_n12r41.down c_n12w110.down (by decide) (by decide)) (runD V_n12r41.down c_n12w111.down (by decide) (by decide)))

private def F_n12r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (271, 2)]
private def I_n12r42 : List (ℕ × ℕ) := [(0, 1), (3, 4595733312), (4595733314, 4595733315), (4603649085, 4603649086), (4603649088, 9199382397), (9199382399, 9199382400)]
private def V_n12r42 : PLift (RootOK F_n12r42 I_n12r42 = true) := ⟨by decide +kernel⟩
private def c_n12w112 : PLift ((go 2 F_n12r42 (pp F_n12r42) (ps F_n12r42) 273 0 I_n12r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n41 : Ext F_n12r42 273 0 2 :=
  (runD V_n12r42.down c_n12w112.down (by decide) (by decide))

private def F_n12r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (271, 3)]
private def I_n12r43 : List (ℕ × ℕ) := [(0, 1), (3, 1245443853162), (1245443853164, 1245443853165), (1247588902035, 1247588902036), (1247588902038, 2493032755197), (2493032755199, 2493032755200)]
private def V_n12r43 : PLift (RootOK F_n12r43 I_n12r43 = true) := ⟨by decide +kernel⟩
private def c_n12w113 : PLift ((go 2 F_n12r43 (pp F_n12r43) (ps F_n12r43) 273 0 I_n12r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n42 : Ext F_n12r43 273 0 2 :=
  (runD V_n12r43.down c_n12w113.down (by decide) (by decide))

private def F_n12r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (271, 4)]
private def I_n12r44 : List (ℕ × ℕ) := [(0, 1), (3, 337515284332512), (337515284332514, 337515284332515), (338096592451485, 338096592451486), (338096592451488, 675611876783997), (675611876783999, 675611876784000)]
private def V_n12r44 : PLift (RootOK F_n12r44 I_n12r44 = true) := ⟨by decide +kernel⟩
private def c_n12w114 : PLift ((go 2 F_n12r44 (pp F_n12r44) (ps F_n12r44) 273 0 I_n12r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n43 : Ext F_n12r44 273 0 2 :=
  (runD V_n12r44.down c_n12w114.down (by decide) (by decide))

private def c_n12w115 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 273 277 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (277, 1)]
private def I_n12r45 : List (ℕ × ℕ) := [(0, 1), (3, 17330652), (17330654, 17330655), (17363745, 17363746), (17363748, 34694397), (34694399, 34694400)]
private def V_n12r45 : PLift (RootOK F_n12r45 I_n12r45 = true) := ⟨by decide +kernel⟩
private def c_n12w116 : PLift ((go 2 F_n12r45 (pp F_n12r45) (ps F_n12r45) 279 2047 I_n12r45 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w117 : PLift ((go 2 F_n12r45 (pp F_n12r45) (ps F_n12r45) 2047 0 I_n12r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n44 : Ext F_n12r45 279 0 2 :=
  (ext_split (runD V_n12r45.down c_n12w116.down (by decide) (by decide)) (runD V_n12r45.down c_n12w117.down (by decide) (by decide)))

private def F_n12r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (277, 2)]
private def I_n12r46 : List (ℕ × ℕ) := [(0, 1), (3, 4800716232), (4800716234, 4800716235), (4809757365, 4809757366), (4809757368, 9610473597), (9610473599, 9610473600)]
private def V_n12r46 : PLift (RootOK F_n12r46 I_n12r46 = true) := ⟨by decide +kernel⟩
private def c_n12w118 : PLift ((go 2 F_n12r46 (pp F_n12r46) (ps F_n12r46) 279 0 I_n12r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n45 : Ext F_n12r46 279 0 2 :=
  (runD V_n12r46.down c_n12w118.down (by decide) (by decide))

private def F_n12r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (277, 3)]
private def I_n12r47 : List (ℕ × ℕ) := [(0, 1), (3, 1329798521892), (1329798521894, 1329798521895), (1332302790105, 1332302790106), (1332302790108, 2662101311997), (2662101311999, 2662101312000)]
private def V_n12r47 : PLift (RootOK F_n12r47 I_n12r47 = true) := ⟨by decide +kernel⟩
private def c_n12w119 : PLift ((go 2 F_n12r47 (pp F_n12r47) (ps F_n12r47) 279 0 I_n12r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n46 : Ext F_n12r47 279 0 2 :=
  (runD V_n12r47.down c_n12w119.down (by decide) (by decide))

private def F_n12r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (277, 4)]
private def I_n12r48 : List (ℕ × ℕ) := [(0, 1), (3, 368354190689712), (368354190689714, 368354190689715), (369047872859085, 369047872859086), (369047872859088, 737402063548797), (737402063548799, 737402063548800)]
private def V_n12r48 : PLift (RootOK F_n12r48 I_n12r48 = true) := ⟨by decide +kernel⟩
private def c_n12w120 : PLift ((go 2 F_n12r48 (pp F_n12r48) (ps F_n12r48) 279 0 I_n12r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n47 : Ext F_n12r48 279 0 2 :=
  (runD V_n12r48.down c_n12w120.down (by decide) (by decide))

private def c_n12w121 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 279 281 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (281, 1)]
private def I_n12r49 : List (ℕ × ℕ) := [(0, 1), (3, 17579112), (17579114, 17579115), (17614485, 17614486), (17614488, 35193597), (35193599, 35193600)]
private def V_n12r49 : PLift (RootOK F_n12r49 I_n12r49 = true) := ⟨by decide +kernel⟩
private def c_n12w122 : PLift ((go 2 F_n12r49 (pp F_n12r49) (ps F_n12r49) 283 0 I_n12r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n48 : Ext F_n12r49 283 0 2 :=
  (runD V_n12r49.down c_n12w122.down (by decide) (by decide))

private def F_n12r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (281, 2)]
private def I_n12r50 : List (ℕ × ℕ) := [(0, 1), (3, 4939856112), (4939856114, 4939856115), (4949670285, 4949670286), (4949670288, 9889526397), (9889526399, 9889526400)]
private def V_n12r50 : PLift (RootOK F_n12r50 I_n12r50 = true) := ⟨by decide +kernel⟩
private def c_n12w123 : PLift ((go 2 F_n12r50 (pp F_n12r50) (ps F_n12r50) 283 0 I_n12r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n49 : Ext F_n12r50 283 0 2 :=
  (runD V_n12r50.down c_n12w123.down (by decide) (by decide))

private def F_n12r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (281, 3)]
private def I_n12r51 : List (ℕ × ℕ) := [(0, 1), (3, 1388099693112), (1388099693114, 1388099693115), (1390857350085, 1390857350086), (1390857350088, 2778957043197), (2778957043199, 2778957043200)]
private def V_n12r51 : PLift (RootOK F_n12r51 I_n12r51 = true) := ⟨by decide +kernel⟩
private def c_n12w124 : PLift ((go 2 F_n12r51 (pp F_n12r51) (ps F_n12r51) 283 0 I_n12r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n50 : Ext F_n12r51 283 0 2 :=
  (runD V_n12r51.down c_n12w124.down (by decide) (by decide))

private def F_n12r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (281, 4)]
private def I_n12r52 : List (ℕ × ℕ) := [(0, 1), (3, 390056013890112), (390056013890114, 390056013890115), (390830915373885, 390830915373886), (390830915373888, 780886929263997), (780886929263999, 780886929264000)]
private def V_n12r52 : PLift (RootOK F_n12r52 I_n12r52 = true) := ⟨by decide +kernel⟩
private def c_n12w125 : PLift ((go 2 F_n12r52 (pp F_n12r52) (ps F_n12r52) 283 0 I_n12r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n51 : Ext F_n12r52 283 0 2 :=
  (runD V_n12r52.down c_n12w125.down (by decide) (by decide))

private def F_n12r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (283, 1)]
private def I_n12r53 : List (ℕ × ℕ) := [(0, 1), (3, 17703342), (17703344, 17703345), (17739855, 17739856), (17739858, 35443197), (35443199, 35443200)]
private def V_n12r53 : PLift (RootOK F_n12r53 I_n12r53 = true) := ⟨by decide +kernel⟩
private def c_n12w126 : PLift ((go 2 F_n12r53 (pp F_n12r53) (ps F_n12r53) 285 0 I_n12r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n52 : Ext F_n12r53 285 0 2 :=
  (runD V_n12r53.down c_n12w126.down (by decide) (by decide))

private def F_n12r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (283, 2)]
private def I_n12r54 : List (ℕ × ℕ) := [(0, 1), (3, 5010171432), (5010171434, 5010171435), (5020378965, 5020378966), (5020378968, 10030550397), (10030550399, 10030550400)]
private def V_n12r54 : PLift (RootOK F_n12r54 I_n12r54 = true) := ⟨by decide +kernel⟩
private def c_n12w127 : PLift ((go 2 F_n12r54 (pp F_n12r54) (ps F_n12r54) 285 0 I_n12r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n53 : Ext F_n12r54 285 0 2 :=
  (runD V_n12r54.down c_n12w127.down (by decide) (by decide))

private def F_n12r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (283, 3)]
private def I_n12r55 : List (ℕ × ℕ) := [(0, 1), (3, 1417878640902), (1417878640904, 1417878640905), (1420767247095, 1420767247096), (1420767247098, 2838645887997), (2838645887999, 2838645888000)]
private def V_n12r55 : PLift (RootOK F_n12r55 I_n12r55 = true) := ⟨by decide +kernel⟩
private def c_n12w128 : PLift ((go 2 F_n12r55 (pp F_n12r55) (ps F_n12r55) 285 0 I_n12r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n54 : Ext F_n12r55 285 0 2 :=
  (runD V_n12r55.down c_n12w128.down (by decide) (by decide))

private def F_n12r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (283, 4)]
private def I_n12r56 : List (ℕ × ℕ) := [(0, 1), (3, 401259655500912), (401259655500914, 401259655500915), (402077130927885, 402077130927886), (402077130927888, 803336786428797), (803336786428799, 803336786428800)]
private def V_n12r56 : PLift (RootOK F_n12r56 I_n12r56 = true) := ⟨by decide +kernel⟩
private def c_n12w129 : PLift ((go 2 F_n12r56 (pp F_n12r56) (ps F_n12r56) 285 0 I_n12r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n55 : Ext F_n12r56 285 0 2 :=
  (runD V_n12r56.down c_n12w129.down (by decide) (by decide))

private def c_n12w130 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 285 293 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (293, 1)]
private def I_n12r57 : List (ℕ × ℕ) := [(0, 1), (3, 18324492), (18324494, 18324495), (18366705, 18366706), (18366708, 36691197), (36691199, 36691200)]
private def V_n12r57 : PLift (RootOK F_n12r57 I_n12r57 = true) := ⟨by decide +kernel⟩
private def c_n12w131 : PLift ((go 2 F_n12r57 (pp F_n12r57) (ps F_n12r57) 295 0 I_n12r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n56 : Ext F_n12r57 295 0 2 :=
  (runD V_n12r57.down c_n12w131.down (by decide) (by decide))

private def F_n12r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (293, 2)]
private def I_n12r58 : List (ℕ × ℕ) := [(0, 1), (3, 5369201832), (5369201834, 5369201835), (5381444565, 5381444566), (5381444568, 10750646397), (10750646399, 10750646400)]
private def V_n12r58 : PLift (RootOK F_n12r58 I_n12r58 = true) := ⟨by decide +kernel⟩
private def c_n12w132 : PLift ((go 2 F_n12r58 (pp F_n12r58) (ps F_n12r58) 295 0 I_n12r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n57 : Ext F_n12r58 295 0 2 :=
  (runD V_n12r58.down c_n12w132.down (by decide) (by decide))

private def F_n12r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (293, 3)]
private def I_n12r59 : List (ℕ × ℕ) := [(0, 1), (3, 1573176262452), (1573176262454, 1573176262455), (1576763257545, 1576763257546), (1576763257548, 3149939519997), (3149939519999, 3149939520000)]
private def V_n12r59 : PLift (RootOK F_n12r59 I_n12r59 = true) := ⟨by decide +kernel⟩
private def c_n12w133 : PLift ((go 2 F_n12r59 (pp F_n12r59) (ps F_n12r59) 295 0 I_n12r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n58 : Ext F_n12r59 295 0 2 :=
  (runD V_n12r59.down c_n12w133.down (by decide) (by decide))

private def F_n12r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (293, 4)]
private def I_n12r60 : List (ℕ × ℕ) := [(0, 1), (3, 460940645024112), (460940645024114, 460940645024115), (461991634460685, 461991634460686), (461991634460688, 922932279484797), (922932279484799, 922932279484800)]
private def V_n12r60 : PLift (RootOK F_n12r60 I_n12r60 = true) := ⟨by decide +kernel⟩
private def c_n12w134 : PLift ((go 2 F_n12r60 (pp F_n12r60) (ps F_n12r60) 295 0 I_n12r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n59 : Ext F_n12r60 295 0 2 :=
  (runD V_n12r60.down c_n12w134.down (by decide) (by decide))

private def c_n12w135 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 295 307 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (307, 1)]
private def I_n12r61 : List (ℕ × ℕ) := [(0, 1), (3, 19194102), (19194104, 19194105), (19244295, 19244296), (19244298, 38438397), (38438399, 38438400)]
private def V_n12r61 : PLift (RootOK F_n12r61 I_n12r61 = true) := ⟨by decide +kernel⟩
private def c_n12w136 : PLift ((go 2 F_n12r61 (pp F_n12r61) (ps F_n12r61) 309 0 I_n12r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n60 : Ext F_n12r61 309 0 2 :=
  (runD V_n12r61.down c_n12w136.down (by decide) (by decide))

private def F_n12r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (307, 2)]
private def I_n12r62 : List (ℕ × ℕ) := [(0, 1), (3, 5892715032), (5892715034, 5892715035), (5907998565, 5907998566), (5907998568, 11800713597), (11800713599, 11800713600)]
private def V_n12r62 : PLift (RootOK F_n12r62 I_n12r62 = true) := ⟨by decide +kernel⟩
private def c_n12w137 : PLift ((go 2 F_n12r62 (pp F_n12r62) (ps F_n12r62) 309 0 I_n12r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n61 : Ext F_n12r62 309 0 2 :=
  (runD V_n12r62.down c_n12w137.down (by decide) (by decide))

private def F_n12r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (307, 3)]
private def I_n12r63 : List (ℕ × ℕ) := [(0, 1), (3, 1809063640542), (1809063640544, 1809063640545), (1813755559455, 1813755559456), (1813755559458, 3622819199997), (3622819199999, 3622819200000)]
private def V_n12r63 : PLift (RootOK F_n12r63 I_n12r63 = true) := ⟨by decide +kernel⟩
private def c_n12w138 : PLift ((go 2 F_n12r63 (pp F_n12r63) (ps F_n12r63) 309 0 I_n12r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n62 : Ext F_n12r63 309 0 2 :=
  (runD V_n12r63.down c_n12w138.down (by decide) (by decide))

private def F_n12r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (307, 4)]
private def I_n12r64 : List (ℕ × ℕ) := [(0, 1), (3, 555382537772112), (555382537772114, 555382537772115), (556822956752685, 556822956752686), (556822956752688, 1112205494524797), (1112205494524799, 1112205494524800)]
private def V_n12r64 : PLift (RootOK F_n12r64 I_n12r64 = true) := ⟨by decide +kernel⟩
private def c_n12w139 : PLift ((go 2 F_n12r64 (pp F_n12r64) (ps F_n12r64) 309 0 I_n12r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n63 : Ext F_n12r64 309 0 2 :=
  (runD V_n12r64.down c_n12w139.down (by decide) (by decide))

private def c_n12w140 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 309 311 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (311, 1)]
private def I_n12r65 : List (ℕ × ℕ) := [(0, 1), (3, 19442562), (19442564, 19442565), (19495035, 19495036), (19495038, 38937597), (38937599, 38937600)]
private def V_n12r65 : PLift (RootOK F_n12r65 I_n12r65 = true) := ⟨by decide +kernel⟩
private def c_n12w141 : PLift ((go 2 F_n12r65 (pp F_n12r65) (ps F_n12r65) 313 0 I_n12r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n64 : Ext F_n12r65 313 0 2 :=
  (runD V_n12r65.down c_n12w141.down (by decide) (by decide))

private def F_n12r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (311, 2)]
private def I_n12r66 : List (ℕ × ℕ) := [(0, 1), (3, 6046762512), (6046762514, 6046762515), (6062955885, 6062955886), (6062955888, 12109718397), (12109718399, 12109718400)]
private def V_n12r66 : PLift (RootOK F_n12r66 I_n12r66 = true) := ⟨by decide +kernel⟩
private def c_n12w142 : PLift ((go 2 F_n12r66 (pp F_n12r66) (ps F_n12r66) 313 0 I_n12r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n65 : Ext F_n12r66 313 0 2 :=
  (runD V_n12r66.down c_n12w142.down (by decide) (by decide))

private def F_n12r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (311, 3)]
private def I_n12r67 : List (ℕ × ℕ) := [(0, 1), (3, 1880543266962), (1880543266964, 1880543266965), (1885579280235, 1885579280236), (1885579280238, 3766122547197), (3766122547199, 3766122547200)]
private def V_n12r67 : PLift (RootOK F_n12r67 I_n12r67 = true) := ⟨by decide +kernel⟩
private def c_n12w143 : PLift ((go 2 F_n12r67 (pp F_n12r67) (ps F_n12r67) 313 0 I_n12r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n66 : Ext F_n12r67 313 0 2 :=
  (runD V_n12r67.down c_n12w143.down (by decide) (by decide))

private def F_n12r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (311, 4)]
private def I_n12r68 : List (ℕ × ℕ) := [(0, 1), (3, 584848956150912), (584848956150914, 584848956150915), (586415156153085, 586415156153086), (586415156153088, 1171264112303997), (1171264112303999, 1171264112304000)]
private def V_n12r68 : PLift (RootOK F_n12r68 I_n12r68 = true) := ⟨by decide +kernel⟩
private def c_n12w144 : PLift ((go 2 F_n12r68 (pp F_n12r68) (ps F_n12r68) 313 0 I_n12r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n67 : Ext F_n12r68 313 0 2 :=
  (runD V_n12r68.down c_n12w144.down (by decide) (by decide))

private def F_n12r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (313, 1)]
private def I_n12r69 : List (ℕ × ℕ) := [(0, 1), (3, 19566792), (19566794, 19566795), (19620405, 19620406), (19620408, 39187197), (39187199, 39187200)]
private def V_n12r69 : PLift (RootOK F_n12r69 I_n12r69 = true) := ⟨by decide +kernel⟩
private def c_n12w145 : PLift ((go 2 F_n12r69 (pp F_n12r69) (ps F_n12r69) 315 0 I_n12r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n68 : Ext F_n12r69 315 0 2 :=
  (runD V_n12r69.down c_n12w145.down (by decide) (by decide))

private def F_n12r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (313, 2)]
private def I_n12r70 : List (ℕ × ℕ) := [(0, 1), (3, 6124531632), (6124531634, 6124531635), (6141186765, 6141186766), (6141186768, 12265718397), (12265718399, 12265718400)]
private def V_n12r70 : PLift (RootOK F_n12r70 I_n12r70 = true) := ⟨by decide +kernel⟩
private def c_n12w146 : PLift ((go 2 F_n12r70 (pp F_n12r70) (ps F_n12r70) 315 0 I_n12r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n69 : Ext F_n12r70 315 0 2 :=
  (runD V_n12r70.down c_n12w146.down (by decide) (by decide))

private def F_n12r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (313, 3)]
private def I_n12r71 : List (ℕ × ℕ) := [(0, 1), (3, 1916978526552), (1916978526554, 1916978526555), (1922191457445, 1922191457446), (1922191457448, 3839169983997), (3839169983999, 3839169984000)]
private def V_n12r71 : PLift (RootOK F_n12r71 I_n12r71 = true) := ⟨by decide +kernel⟩
private def c_n12w147 : PLift ((go 2 F_n12r71 (pp F_n12r71) (ps F_n12r71) 315 0 I_n12r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n70 : Ext F_n12r71 315 0 2 :=
  (runD V_n12r71.down c_n12w147.down (by decide) (by decide))

private def F_n12r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (313, 4)]
private def I_n12r72 : List (ℕ × ℕ) := [(0, 1), (3, 600014278936512), (600014278936514, 600014278936515), (601645926180285, 601645926180286), (601645926180288, 1201660205116797), (1201660205116799, 1201660205116800)]
private def V_n12r72 : PLift (RootOK F_n12r72 I_n12r72 = true) := ⟨by decide +kernel⟩
private def c_n12w148 : PLift ((go 2 F_n12r72 (pp F_n12r72) (ps F_n12r72) 315 0 I_n12r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n71 : Ext F_n12r72 315 0 2 :=
  (runD V_n12r72.down c_n12w148.down (by decide) (by decide))

private def c_n12w149 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 315 317 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (317, 1)]
private def I_n12r73 : List (ℕ × ℕ) := [(0, 1), (3, 19815252), (19815254, 19815255), (19871145, 19871146), (19871148, 39686397), (39686399, 39686400)]
private def V_n12r73 : PLift (RootOK F_n12r73 I_n12r73 = true) := ⟨by decide +kernel⟩
private def c_n12w150 : PLift ((go 2 F_n12r73 (pp F_n12r73) (ps F_n12r73) 319 0 I_n12r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n72 : Ext F_n12r73 319 0 2 :=
  (runD V_n12r73.down c_n12w150.down (by decide) (by decide))

private def F_n12r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (317, 2)]
private def I_n12r74 : List (ℕ × ℕ) := [(0, 1), (3, 6281560632), (6281560634, 6281560635), (6299152965, 6299152966), (6299152968, 12580713597), (12580713599, 12580713600)]
private def V_n12r74 : PLift (RootOK F_n12r74 I_n12r74 = true) := ⟨by decide +kernel⟩
private def c_n12w151 : PLift ((go 2 F_n12r74 (pp F_n12r74) (ps F_n12r74) 319 0 I_n12r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n73 : Ext F_n12r74 319 0 2 :=
  (runD V_n12r74.down c_n12w151.down (by decide) (by decide))

private def F_n12r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (317, 3)]
private def I_n12r75 : List (ℕ × ℕ) := [(0, 1), (3, 1991254846092), (1991254846094, 1991254846095), (1996831489905, 1996831489906), (1996831489908, 3988086335997), (3988086335999, 3988086336000)]
private def V_n12r75 : PLift (RootOK F_n12r75 I_n12r75 = true) := ⟨by decide +kernel⟩
private def c_n12w152 : PLift ((go 2 F_n12r75 (pp F_n12r75) (ps F_n12r75) 319 0 I_n12r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n74 : Ext F_n12r75 319 0 2 :=
  (runD V_n12r75.down c_n12w152.down (by decide) (by decide))

private def F_n12r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (317, 4)]
private def I_n12r76 : List (ℕ × ℕ) := [(0, 1), (3, 631227786336912), (631227786336914, 631227786336915), (632995582299885, 632995582299886), (632995582299888, 1264223368636797), (1264223368636799, 1264223368636800)]
private def V_n12r76 : PLift (RootOK F_n12r76 I_n12r76 = true) := ⟨by decide +kernel⟩
private def c_n12w153 : PLift ((go 2 F_n12r76 (pp F_n12r76) (ps F_n12r76) 319 0 I_n12r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n75 : Ext F_n12r76 319 0 2 :=
  (runD V_n12r76.down c_n12w153.down (by decide) (by decide))

private def c_n12w154 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 319 331 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (331, 1)]
private def I_n12r77 : List (ℕ × ℕ) := [(0, 1), (3, 20684862), (20684864, 20684865), (20748735, 20748736), (20748738, 41433597), (41433599, 41433600)]
private def V_n12r77 : PLift (RootOK F_n12r77 I_n12r77 = true) := ⟨by decide +kernel⟩
private def c_n12w155 : PLift ((go 2 F_n12r77 (pp F_n12r77) (ps F_n12r77) 333 0 I_n12r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n76 : Ext F_n12r77 333 0 2 :=
  (runD V_n12r77.down c_n12w155.down (by decide) (by decide))

private def F_n12r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (331, 2)]
private def I_n12r78 : List (ℕ × ℕ) := [(0, 1), (3, 6846815112), (6846815114, 6846815115), (6867831285, 6867831286), (6867831288, 13714646397), (13714646399, 13714646400)]
private def V_n12r78 : PLift (RootOK F_n12r78 I_n12r78 = true) := ⟨by decide +kernel⟩
private def c_n12w156 : PLift ((go 2 F_n12r78 (pp F_n12r78) (ps F_n12r78) 333 0 I_n12r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n77 : Ext F_n12r78 333 0 2 :=
  (runD V_n12r78.down c_n12w156.down (by decide) (by decide))

private def F_n12r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (331, 3)]
private def I_n12r79 : List (ℕ × ℕ) := [(0, 1), (3, 2266295927862), (2266295927864, 2266295927865), (2273252155335, 2273252155336), (2273252155338, 4539548083197), (4539548083199, 4539548083200)]
private def V_n12r79 : PLift (RootOK F_n12r79 I_n12r79 = true) := ⟨by decide +kernel⟩
private def c_n12w157 : PLift ((go 2 F_n12r79 (pp F_n12r79) (ps F_n12r79) 333 0 I_n12r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n78 : Ext F_n12r79 333 0 2 :=
  (runD V_n12r79.down c_n12w157.down (by decide) (by decide))

private def F_n12r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (331, 4)]
private def I_n12r80 : List (ℕ × ℕ) := [(0, 1), (3, 750143952248112), (750143952248114, 750143952248115), (752446463415885, 752446463415886), (752446463415888, 1502590415663997), (1502590415663999, 1502590415664000)]
private def V_n12r80 : PLift (RootOK F_n12r80 I_n12r80 = true) := ⟨by decide +kernel⟩
private def c_n12w158 : PLift ((go 2 F_n12r80 (pp F_n12r80) (ps F_n12r80) 333 0 I_n12r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n79 : Ext F_n12r80 333 0 2 :=
  (runD V_n12r80.down c_n12w158.down (by decide) (by decide))

private def c_n12w159 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 333 337 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (337, 1)]
private def I_n12r81 : List (ℕ × ℕ) := [(0, 1), (3, 21057552), (21057554, 21057555), (21124845, 21124846), (21124848, 42182397), (42182399, 42182400)]
private def V_n12r81 : PLift (RootOK F_n12r81 I_n12r81 = true) := ⟨by decide +kernel⟩
private def c_n12w160 : PLift ((go 2 F_n12r81 (pp F_n12r81) (ps F_n12r81) 339 0 I_n12r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n80 : Ext F_n12r81 339 0 2 :=
  (runD V_n12r81.down c_n12w160.down (by decide) (by decide))

private def F_n12r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (337, 2)]
private def I_n12r82 : List (ℕ × ℕ) := [(0, 1), (3, 7096520832), (7096520834, 7096520835), (7119072765, 7119072766), (7119072768, 14215593597), (14215593599, 14215593600)]
private def V_n12r82 : PLift (RootOK F_n12r82 I_n12r82 = true) := ⟨by decide +kernel⟩
private def c_n12w161 : PLift ((go 2 F_n12r82 (pp F_n12r82) (ps F_n12r82) 339 0 I_n12r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n81 : Ext F_n12r82 339 0 2 :=
  (runD V_n12r82.down c_n12w161.down (by decide) (by decide))

private def F_n12r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (337, 3)]
private def I_n12r83 : List (ℕ × ℕ) := [(0, 1), (3, 2391527646192), (2391527646194, 2391527646195), (2399127521805, 2399127521806), (2399127521808, 4790655167997), (4790655167999, 4790655168000)]
private def V_n12r83 : PLift (RootOK F_n12r83 I_n12r83 = true) := ⟨by decide +kernel⟩
private def c_n12w162 : PLift ((go 2 F_n12r83 (pp F_n12r83) (ps F_n12r83) 339 0 I_n12r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n82 : Ext F_n12r83 339 0 2 :=
  (runD V_n12r83.down c_n12w162.down (by decide) (by decide))

private def F_n12r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (337, 4)]
private def I_n12r84 : List (ℕ × ℕ) := [(0, 1), (3, 805944816892512), (805944816892514, 805944816892515), (808505974848285, 808505974848286), (808505974848288, 1614450791740797), (1614450791740799, 1614450791740800)]
private def V_n12r84 : PLift (RootOK F_n12r84 I_n12r84 = true) := ⟨by decide +kernel⟩
private def c_n12w163 : PLift ((go 2 F_n12r84 (pp F_n12r84) (ps F_n12r84) 339 0 I_n12r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n83 : Ext F_n12r84 339 0 2 :=
  (runD V_n12r84.down c_n12w163.down (by decide) (by decide))

private def c_n12w164 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 339 347 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (347, 1)]
private def I_n12r85 : List (ℕ × ℕ) := [(0, 1), (3, 21678702), (21678704, 21678705), (21751695, 21751696), (21751698, 43430397), (43430399, 43430400)]
private def V_n12r85 : PLift (RootOK F_n12r85 I_n12r85 = true) := ⟨by decide +kernel⟩
private def c_n12w165 : PLift ((go 2 F_n12r85 (pp F_n12r85) (ps F_n12r85) 349 0 I_n12r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n84 : Ext F_n12r85 349 0 2 :=
  (runD V_n12r85.down c_n12w165.down (by decide) (by decide))

private def F_n12r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (347, 2)]
private def I_n12r86 : List (ℕ × ℕ) := [(0, 1), (3, 7522635432), (7522635434, 7522635435), (7547838165, 7547838166), (7547838168, 15070473597), (15070473599, 15070473600)]
private def V_n12r86 : PLift (RootOK F_n12r86 I_n12r86 = true) := ⟨by decide +kernel⟩
private def c_n12w166 : PLift ((go 2 F_n12r86 (pp F_n12r86) (ps F_n12r86) 349 0 I_n12r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n85 : Ext F_n12r86 349 0 2 :=
  (runD V_n12r86.down c_n12w166.down (by decide) (by decide))

private def F_n12r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (347, 3)]
private def I_n12r87 : List (ℕ × ℕ) := [(0, 1), (3, 2610354620742), (2610354620744, 2610354620745), (2619099843255, 2619099843256), (2619099843258, 5229454463997), (5229454463999, 5229454464000)]
private def V_n12r87 : PLift (RootOK F_n12r87 I_n12r87 = true) := ⟨by decide +kernel⟩
private def c_n12w167 : PLift ((go 2 F_n12r87 (pp F_n12r87) (ps F_n12r87) 349 0 I_n12r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n86 : Ext F_n12r87 349 0 2 :=
  (runD V_n12r87.down c_n12w167.down (by decide) (by decide))

private def F_n12r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (347, 4)]
private def I_n12r88 : List (ℕ × ℕ) := [(0, 1), (3, 905793053523312), (905793053523314, 905793053523315), (908827645609485, 908827645609486), (908827645609488, 1814620699132797), (1814620699132799, 1814620699132800)]
private def V_n12r88 : PLift (RootOK F_n12r88 I_n12r88 = true) := ⟨by decide +kernel⟩
private def c_n12w168 : PLift ((go 2 F_n12r88 (pp F_n12r88) (ps F_n12r88) 349 0 I_n12r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n87 : Ext F_n12r88 349 0 2 :=
  (runD V_n12r88.down c_n12w168.down (by decide) (by decide))

private def F_n12r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (349, 1)]
private def I_n12r89 : List (ℕ × ℕ) := [(0, 1), (3, 21802932), (21802934, 21802935), (21877065, 21877066), (21877068, 43679997), (43679999, 43680000)]
private def V_n12r89 : PLift (RootOK F_n12r89 I_n12r89 = true) := ⟨by decide +kernel⟩
private def c_n12w169 : PLift ((go 2 F_n12r89 (pp F_n12r89) (ps F_n12r89) 351 0 I_n12r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n88 : Ext F_n12r89 351 0 2 :=
  (runD V_n12r89.down c_n12w169.down (by decide) (by decide))

private def F_n12r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (349, 2)]
private def I_n12r90 : List (ℕ × ℕ) := [(0, 1), (3, 7609349112), (7609349114, 7609349115), (7635095685, 7635095686), (7635095688, 15244444797), (15244444799, 15244444800)]
private def V_n12r90 : PLift (RootOK F_n12r90 I_n12r90 = true) := ⟨by decide +kernel⟩
private def c_n12w170 : PLift ((go 2 F_n12r90 (pp F_n12r90) (ps F_n12r90) 351 0 I_n12r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n89 : Ext F_n12r90 351 0 2 :=
  (runD V_n12r90.down c_n12w170.down (by decide) (by decide))

private def F_n12r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (349, 3)]
private def I_n12r91 : List (ℕ × ℕ) := [(0, 1), (3, 2655662965932), (2655662965934, 2655662965935), (2664648394065, 2664648394066), (2664648394068, 5320311359997), (5320311359999, 5320311360000)]
private def V_n12r91 : PLift (RootOK F_n12r91 I_n12r91 = true) := ⟨by decide +kernel⟩
private def c_n12w171 : PLift ((go 2 F_n12r91 (pp F_n12r91) (ps F_n12r91) 351 0 I_n12r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n90 : Ext F_n12r91 351 0 2 :=
  (runD V_n12r91.down c_n12w171.down (by decide) (by decide))

private def F_n12r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (349, 4)]
private def I_n12r92 : List (ℕ × ℕ) := [(0, 1), (3, 926826375236112), (926826375236114, 926826375236115), (929962289528685, 929962289528686), (929962289528688, 1856788664764797), (1856788664764799, 1856788664764800)]
private def V_n12r92 : PLift (RootOK F_n12r92 I_n12r92 = true) := ⟨by decide +kernel⟩
private def c_n12w172 : PLift ((go 2 F_n12r92 (pp F_n12r92) (ps F_n12r92) 351 0 I_n12r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n91 : Ext F_n12r92 351 0 2 :=
  (runD V_n12r92.down c_n12w172.down (by decide) (by decide))

private def c_n12w173 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 351 353 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (353, 1)]
private def I_n12r93 : List (ℕ × ℕ) := [(0, 1), (3, 22051392), (22051394, 22051395), (22127805, 22127806), (22127808, 44179197), (44179199, 44179200)]
private def V_n12r93 : PLift (RootOK F_n12r93 I_n12r93 = true) := ⟨by decide +kernel⟩
private def c_n12w174 : PLift ((go 2 F_n12r93 (pp F_n12r93) (ps F_n12r93) 355 0 I_n12r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n92 : Ext F_n12r93 355 0 2 :=
  (runD V_n12r93.down c_n12w174.down (by decide) (by decide))

private def F_n12r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (353, 2)]
private def I_n12r94 : List (ℕ × ℕ) := [(0, 1), (3, 7784267232), (7784267234, 7784267235), (7811115165, 7811115166), (7811115168, 15595382397), (15595382399, 15595382400)]
private def V_n12r94 : PLift (RootOK F_n12r94 I_n12r94 = true) := ⟨by decide +kernel⟩
private def c_n12w175 : PLift ((go 2 F_n12r94 (pp F_n12r94) (ps F_n12r94) 355 0 I_n12r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n93 : Ext F_n12r94 355 0 2 :=
  (runD V_n12r94.down c_n12w175.down (by decide) (by decide))

private def F_n12r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (353, 3)]
private def I_n12r95 : List (ℕ × ℕ) := [(0, 1), (3, 2747846458752), (2747846458754, 2747846458755), (2757323653245, 2757323653246), (2757323653248, 5505170111997), (5505170111999, 5505170112000)]
private def V_n12r95 : PLift (RootOK F_n12r95 I_n12r95 = true) := ⟨by decide +kernel⟩
private def c_n12w176 : PLift ((go 2 F_n12r95 (pp F_n12r95) (ps F_n12r95) 355 0 I_n12r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n94 : Ext F_n12r95 355 0 2 :=
  (runD V_n12r95.down c_n12w176.down (by decide) (by decide))

private def F_n12r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (353, 4)]
private def I_n12r96 : List (ℕ × ℕ) := [(0, 1), (3, 969989800065312), (969989800065314, 969989800065315), (973335249595485, 973335249595486), (973335249595488, 1943325049660797), (1943325049660799, 1943325049660800)]
private def V_n12r96 : PLift (RootOK F_n12r96 I_n12r96 = true) := ⟨by decide +kernel⟩
private def c_n12w177 : PLift ((go 2 F_n12r96 (pp F_n12r96) (ps F_n12r96) 355 0 I_n12r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n95 : Ext F_n12r96 355 0 2 :=
  (runD V_n12r96.down c_n12w177.down (by decide) (by decide))

private def c_n12w178 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 355 359 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (359, 1)]
private def I_n12r97 : List (ℕ × ℕ) := [(0, 1), (3, 22424082), (22424084, 22424085), (22503915, 22503916), (22503918, 44927997), (44927999, 44928000)]
private def V_n12r97 : PLift (RootOK F_n12r97 I_n12r97 = true) := ⟨by decide +kernel⟩
private def c_n12w179 : PLift ((go 2 F_n12r97 (pp F_n12r97) (ps F_n12r97) 361 0 I_n12r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n96 : Ext F_n12r97 361 0 2 :=
  (runD V_n12r97.down c_n12w179.down (by decide) (by decide))

private def F_n12r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (359, 2)]
private def I_n12r98 : List (ℕ × ℕ) := [(0, 1), (3, 8050371312), (8050371314, 8050371315), (8078905485, 8078905486), (8078905488, 16129276797), (16129276799, 16129276800)]
private def V_n12r98 : PLift (RootOK F_n12r98 I_n12r98 = true) := ⟨by decide +kernel⟩
private def c_n12w180 : PLift ((go 2 F_n12r98 (pp F_n12r98) (ps F_n12r98) 361 0 I_n12r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n97 : Ext F_n12r98 361 0 2 :=
  (runD V_n12r98.down c_n12w180.down (by decide) (by decide))

private def F_n12r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (359, 3)]
private def I_n12r99 : List (ℕ × ℕ) := [(0, 1), (3, 2890083426882), (2890083426884, 2890083426885), (2900327069115, 2900327069116), (2900327069118, 5790410495997), (5790410495999, 5790410496000)]
private def V_n12r99 : PLift (RootOK F_n12r99 I_n12r99 = true) := ⟨by decide +kernel⟩
private def c_n12w181 : PLift ((go 2 F_n12r99 (pp F_n12r99) (ps F_n12r99) 361 0 I_n12r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n98 : Ext F_n12r99 361 0 2 :=
  (runD V_n12r99.down c_n12w181.down (by decide) (by decide))

private def F_n12r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (359, 4)]
private def I_n12r100 : List (ℕ × ℕ) := [(0, 1), (3, 1037539950376512), (1037539950376514, 1037539950376515), (1041217417812285, 1041217417812286), (1041217417812288, 2078757368188797), (2078757368188799, 2078757368188800)]
private def V_n12r100 : PLift (RootOK F_n12r100 I_n12r100 = true) := ⟨by decide +kernel⟩
private def c_n12w182 : PLift ((go 2 F_n12r100 (pp F_n12r100) (ps F_n12r100) 361 0 I_n12r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n99 : Ext F_n12r100 361 0 2 :=
  (runD V_n12r100.down c_n12w182.down (by decide) (by decide))

private def c_n12w183 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 361 367 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (367, 1)]
private def I_n12r101 : List (ℕ × ℕ) := [(0, 1), (3, 22921002), (22921004, 22921005), (23005395, 23005396), (23005398, 45926397), (45926399, 45926400)]
private def V_n12r101 : PLift (RootOK F_n12r101 I_n12r101 = true) := ⟨by decide +kernel⟩
private def c_n12w184 : PLift ((go 2 F_n12r101 (pp F_n12r101) (ps F_n12r101) 369 0 I_n12r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n100 : Ext F_n12r101 369 0 2 :=
  (runD V_n12r101.down c_n12w184.down (by decide) (by decide))

private def F_n12r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (367, 2)]
private def I_n12r102 : List (ℕ × ℕ) := [(0, 1), (3, 8412133632), (8412133634, 8412133635), (8442979965, 8442979966), (8442979968, 16855113597), (16855113599, 16855113600)]
private def V_n12r102 : PLift (RootOK F_n12r102 I_n12r102 = true) := ⟨by decide +kernel⟩
private def c_n12w185 : PLift ((go 2 F_n12r102 (pp F_n12r102) (ps F_n12r102) 369 0 I_n12r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n101 : Ext F_n12r102 369 0 2 :=
  (runD V_n12r102.down c_n12w185.down (by decide) (by decide))

private def F_n12r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (367, 3)]
private def I_n12r103 : List (ℕ × ℕ) := [(0, 1), (3, 3087253168842), (3087253168844, 3087253168845), (3098573647155, 3098573647156), (3098573647158, 6185826815997), (6185826815999, 6185826816000)]
private def V_n12r103 : PLift (RootOK F_n12r103 I_n12r103 = true) := ⟨by decide +kernel⟩
private def c_n12w186 : PLift ((go 2 F_n12r103 (pp F_n12r103) (ps F_n12r103) 369 0 I_n12r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n102 : Ext F_n12r103 369 0 2 :=
  (runD V_n12r103.down c_n12w186.down (by decide) (by decide))

private def F_n12r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (367, 4)]
private def I_n12r104 : List (ℕ × ℕ) := [(0, 1), (3, 1133021913090912), (1133021913090914, 1133021913090915), (1137176528505885, 1137176528505886), (1137176528505888, 2270198441596797), (2270198441596799, 2270198441596800)]
private def V_n12r104 : PLift (RootOK F_n12r104 I_n12r104 = true) := ⟨by decide +kernel⟩
private def c_n12w187 : PLift ((go 2 F_n12r104 (pp F_n12r104) (ps F_n12r104) 369 0 I_n12r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n103 : Ext F_n12r104 369 0 2 :=
  (runD V_n12r104.down c_n12w187.down (by decide) (by decide))

private def c_n12w188 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 369 373 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (373, 1)]
private def I_n12r105 : List (ℕ × ℕ) := [(0, 1), (3, 23293692), (23293694, 23293695), (23381505, 23381506), (23381508, 46675197), (46675199, 46675200)]
private def V_n12r105 : PLift (RootOK F_n12r105 I_n12r105 = true) := ⟨by decide +kernel⟩
private def c_n12w189 : PLift ((go 2 F_n12r105 (pp F_n12r105) (ps F_n12r105) 375 0 I_n12r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n104 : Ext F_n12r105 375 0 2 :=
  (runD V_n12r105.down c_n12w189.down (by decide) (by decide))

private def F_n12r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (373, 2)]
private def I_n12r106 : List (ℕ × ℕ) := [(0, 1), (3, 8688673032), (8688673034, 8688673035), (8721301365, 8721301366), (8721301368, 17409974397), (17409974399, 17409974400)]
private def V_n12r106 : PLift (RootOK F_n12r106 I_n12r106 = true) := ⟨by decide +kernel⟩
private def c_n12w190 : PLift ((go 2 F_n12r106 (pp F_n12r106) (ps F_n12r106) 375 0 I_n12r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n105 : Ext F_n12r106 375 0 2 :=
  (runD V_n12r106.down c_n12w190.down (by decide) (by decide))

private def F_n12r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (373, 3)]
private def I_n12r107 : List (ℕ × ℕ) := [(0, 1), (3, 3240875166852), (3240875166854, 3240875166855), (3253045409145, 3253045409146), (3253045409148, 6493920575997), (6493920575999, 6493920576000)]
private def V_n12r107 : PLift (RootOK F_n12r107 I_n12r107 = true) := ⟨by decide +kernel⟩
private def c_n12w191 : PLift ((go 2 F_n12r107 (pp F_n12r107) (ps F_n12r107) 375 0 I_n12r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n106 : Ext F_n12r107 375 0 2 :=
  (runD V_n12r107.down c_n12w191.down (by decide) (by decide))

private def F_n12r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (373, 4)]
private def I_n12r108 : List (ℕ × ℕ) := [(0, 1), (3, 1208846437361712), (1208846437361714, 1208846437361715), (1213385937611085, 1213385937611086), (1213385937611088, 2422232374972797), (2422232374972799, 2422232374972800)]
private def V_n12r108 : PLift (RootOK F_n12r108 I_n12r108 = true) := ⟨by decide +kernel⟩
private def c_n12w192 : PLift ((go 2 F_n12r108 (pp F_n12r108) (ps F_n12r108) 375 0 I_n12r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n107 : Ext F_n12r108 375 0 2 :=
  (runD V_n12r108.down c_n12w192.down (by decide) (by decide))

private def c_n12w193 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 375 379 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (379, 1)]
private def I_n12r109 : List (ℕ × ℕ) := [(0, 1), (3, 23666382), (23666384, 23666385), (23757615, 23757616), (23757618, 47423997), (47423999, 47424000)]
private def V_n12r109 : PLift (RootOK F_n12r109 I_n12r109 = true) := ⟨by decide +kernel⟩
private def c_n12w194 : PLift ((go 2 F_n12r109 (pp F_n12r109) (ps F_n12r109) 381 0 I_n12r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n108 : Ext F_n12r109 381 0 2 :=
  (runD V_n12r109.down c_n12w194.down (by decide) (by decide))

private def F_n12r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (379, 2)]
private def I_n12r110 : List (ℕ × ℕ) := [(0, 1), (3, 8969684712), (8969684714, 8969684715), (9004136085, 9004136086), (9004136088, 17973820797), (17973820799, 17973820800)]
private def V_n12r110 : PLift (RootOK F_n12r110 I_n12r110 = true) := ⟨by decide +kernel⟩
private def c_n12w195 : PLift ((go 2 F_n12r110 (pp F_n12r110) (ps F_n12r110) 381 0 I_n12r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n109 : Ext F_n12r110 381 0 2 :=
  (runD V_n12r110.down c_n12w195.down (by decide) (by decide))

private def F_n12r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (379, 3)]
private def I_n12r111 : List (ℕ × ℕ) := [(0, 1), (3, 3399510631782), (3399510631784, 3399510631785), (3412567576215, 3412567576216), (3412567576218, 6812078207997), (6812078207999, 6812078208000)]
private def V_n12r111 : PLift (RootOK F_n12r111 I_n12r111 = true) := ⟨by decide +kernel⟩
private def c_n12w196 : PLift ((go 2 F_n12r111 (pp F_n12r111) (ps F_n12r111) 381 0 I_n12r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n110 : Ext F_n12r111 381 0 2 :=
  (runD V_n12r111.down c_n12w196.down (by decide) (by decide))

private def F_n12r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (379, 4)]
private def I_n12r112 : List (ℕ × ℕ) := [(0, 1), (3, 1288414529571312), (1288414529571314, 1288414529571315), (1293363111385485, 1293363111385486), (1293363111385488, 2581777640956797), (2581777640956799, 2581777640956800)]
private def V_n12r112 : PLift (RootOK F_n12r112 I_n12r112 = true) := ⟨by decide +kernel⟩
private def c_n12w197 : PLift ((go 2 F_n12r112 (pp F_n12r112) (ps F_n12r112) 381 0 I_n12r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n111 : Ext F_n12r112 381 0 2 :=
  (runD V_n12r112.down c_n12w197.down (by decide) (by decide))

private def c_n12w198 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 381 383 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (383, 1)]
private def I_n12r113 : List (ℕ × ℕ) := [(0, 1), (3, 23914842), (23914844, 23914845), (24008355, 24008356), (24008358, 47923197), (47923199, 47923200)]
private def V_n12r113 : PLift (RootOK F_n12r113 I_n12r113 = true) := ⟨by decide +kernel⟩
private def c_n12w199 : PLift ((go 2 F_n12r113 (pp F_n12r113) (ps F_n12r113) 385 0 I_n12r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n112 : Ext F_n12r113 385 0 2 :=
  (runD V_n12r113.down c_n12w199.down (by decide) (by decide))

private def F_n12r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (383, 2)]
private def I_n12r114 : List (ℕ × ℕ) := [(0, 1), (3, 9159510432), (9159510434, 9159510435), (9195199965, 9195199966), (9195199968, 18354710397), (18354710399, 18354710400)]
private def V_n12r114 : PLift (RootOK F_n12r114 I_n12r114 = true) := ⟨by decide +kernel⟩
private def c_n12w200 : PLift ((go 2 F_n12r114 (pp F_n12r114) (ps F_n12r114) 385 0 I_n12r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n113 : Ext F_n12r114 385 0 2 :=
  (runD V_n12r114.down c_n12w200.down (by decide) (by decide))

private def F_n12r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (383, 3)]
private def I_n12r115 : List (ℕ × ℕ) := [(0, 1), (3, 3508092621402), (3508092621404, 3508092621405), (3521761586595, 3521761586596), (3521761586598, 7029854207997), (7029854207999, 7029854208000)]
private def V_n12r115 : PLift (RootOK F_n12r115 I_n12r115 = true) := ⟨by decide +kernel⟩
private def c_n12w201 : PLift ((go 2 F_n12r115 (pp F_n12r115) (ps F_n12r115) 385 0 I_n12r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n114 : Ext F_n12r115 385 0 2 :=
  (runD V_n12r115.down c_n12w201.down (by decide) (by decide))

private def F_n12r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (383, 4)]
private def I_n12r116 : List (ℕ × ℕ) := [(0, 1), (3, 1343599474122912), (1343599474122914, 1343599474122915), (1348834687665885, 1348834687665886), (1348834687665888, 2692434161788797), (2692434161788799, 2692434161788800)]
private def V_n12r116 : PLift (RootOK F_n12r116 I_n12r116 = true) := ⟨by decide +kernel⟩
private def c_n12w202 : PLift ((go 2 F_n12r116 (pp F_n12r116) (ps F_n12r116) 385 0 I_n12r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n115 : Ext F_n12r116 385 0 2 :=
  (runD V_n12r116.down c_n12w202.down (by decide) (by decide))

private def c_n12w203 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 385 389 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (389, 1)]
private def I_n12r117 : List (ℕ × ℕ) := [(0, 1), (3, 24287532), (24287534, 24287535), (24384465, 24384466), (24384468, 48671997), (48671999, 48672000)]
private def V_n12r117 : PLift (RootOK F_n12r117 I_n12r117 = true) := ⟨by decide +kernel⟩
private def c_n12w204 : PLift ((go 2 F_n12r117 (pp F_n12r117) (ps F_n12r117) 391 0 I_n12r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n116 : Ext F_n12r117 391 0 2 :=
  (runD V_n12r117.down c_n12w204.down (by decide) (by decide))

private def F_n12r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (389, 2)]
private def I_n12r118 : List (ℕ × ℕ) := [(0, 1), (3, 9447975912), (9447975914, 9447975915), (9485556885, 9485556886), (9485556888, 18933532797), (18933532799, 18933532800)]
private def V_n12r118 : PLift (RootOK F_n12r118 I_n12r118 = true) := ⟨by decide +kernel⟩
private def c_n12w205 : PLift ((go 2 F_n12r118 (pp F_n12r118) (ps F_n12r118) 391 0 I_n12r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n117 : Ext F_n12r118 391 0 2 :=
  (runD V_n12r118.down c_n12w205.down (by decide) (by decide))

private def F_n12r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (389, 3)]
private def I_n12r119 : List (ℕ × ℕ) := [(0, 1), (3, 3675262755732), (3675262755734, 3675262755735), (3689881628265, 3689881628266), (3689881628268, 7365144383997), (7365144383999, 7365144384000)]
private def V_n12r119 : PLift (RootOK F_n12r119 I_n12r119 = true) := ⟨by decide +kernel⟩
private def c_n12w206 : PLift ((go 2 F_n12r119 (pp F_n12r119) (ps F_n12r119) 391 0 I_n12r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n118 : Ext F_n12r119 391 0 2 :=
  (runD V_n12r119.down c_n12w206.down (by decide) (by decide))

private def F_n12r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (389, 4)]
private def I_n12r120 : List (ℕ × ℕ) := [(0, 1), (3, 1429677212105712), (1429677212105714, 1429677212105715), (1435363953395085, 1435363953395086), (1435363953395088, 2865041165500797), (2865041165500799, 2865041165500800)]
private def V_n12r120 : PLift (RootOK F_n12r120 I_n12r120 = true) := ⟨by decide +kernel⟩
private def c_n12w207 : PLift ((go 2 F_n12r120 (pp F_n12r120) (ps F_n12r120) 391 0 I_n12r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n119 : Ext F_n12r120 391 0 2 :=
  (runD V_n12r120.down c_n12w207.down (by decide) (by decide))

private def c_n12w208 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 391 397 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (397, 1)]
private def I_n12r121 : List (ℕ × ℕ) := [(0, 1), (3, 24784452), (24784454, 24784455), (24885945, 24885946), (24885948, 49670397), (49670399, 49670400)]
private def V_n12r121 : PLift (RootOK F_n12r121 I_n12r121 = true) := ⟨by decide +kernel⟩
private def c_n12w209 : PLift ((go 2 F_n12r121 (pp F_n12r121) (ps F_n12r121) 399 0 I_n12r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n120 : Ext F_n12r121 399 0 2 :=
  (runD V_n12r121.down c_n12w209.down (by decide) (by decide))

private def F_n12r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (397, 2)]
private def I_n12r122 : List (ℕ × ℕ) := [(0, 1), (3, 9839553432), (9839553434, 9839553435), (9879720165, 9879720166), (9879720168, 19719273597), (19719273599, 19719273600)]
private def V_n12r122 : PLift (RootOK F_n12r122 I_n12r122 = true) := ⟨by decide +kernel⟩
private def c_n12w210 : PLift ((go 2 F_n12r122 (pp F_n12r122) (ps F_n12r122) 399 0 I_n12r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n121 : Ext F_n12r122 399 0 2 :=
  (runD V_n12r122.down c_n12w210.down (by decide) (by decide))

private def F_n12r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (397, 3)]
private def I_n12r123 : List (ℕ × ℕ) := [(0, 1), (3, 3906302838492), (3906302838494, 3906302838495), (3922248905505, 3922248905506), (3922248905508, 7828551743997), (7828551743999, 7828551744000)]
private def V_n12r123 : PLift (RootOK F_n12r123 I_n12r123 = true) := ⟨by decide +kernel⟩
private def c_n12w211 : PLift ((go 2 F_n12r123 (pp F_n12r123) (ps F_n12r123) 399 0 I_n12r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n122 : Ext F_n12r123 399 0 2 :=
  (runD V_n12r123.down c_n12w211.down (by decide) (by decide))

private def F_n12r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (397, 4)]
private def I_n12r124 : List (ℕ × ℕ) := [(0, 1), (3, 1550802227007312), (1550802227007314, 1550802227007315), (1557132815485485, 1557132815485486), (1557132815485488, 3107935042492797), (3107935042492799, 3107935042492800)]
private def V_n12r124 : PLift (RootOK F_n12r124 I_n12r124 = true) := ⟨by decide +kernel⟩
private def c_n12w212 : PLift ((go 2 F_n12r124 (pp F_n12r124) (ps F_n12r124) 399 0 I_n12r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n123 : Ext F_n12r124 399 0 2 :=
  (runD V_n12r124.down c_n12w212.down (by decide) (by decide))

private def c_n12w213 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 399 401 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (401, 1)]
private def I_n12r125 : List (ℕ × ℕ) := [(0, 1), (3, 25032912), (25032914, 25032915), (25136685, 25136686), (25136688, 50169597), (50169599, 50169600)]
private def V_n12r125 : PLift (RootOK F_n12r125 I_n12r125 = true) := ⟨by decide +kernel⟩
private def c_n12w214 : PLift ((go 2 F_n12r125 (pp F_n12r125) (ps F_n12r125) 403 0 I_n12r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n124 : Ext F_n12r125 403 0 2 :=
  (runD V_n12r125.down c_n12w214.down (by decide) (by decide))

private def F_n12r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (401, 2)]
private def I_n12r126 : List (ℕ × ℕ) := [(0, 1), (3, 10038323712), (10038323714, 10038323715), (10079810685, 10079810686), (10079810688, 20118134397), (20118134399, 20118134400)]
private def V_n12r126 : PLift (RootOK F_n12r126 I_n12r126 = true) := ⟨by decide +kernel⟩
private def c_n12w215 : PLift ((go 2 F_n12r126 (pp F_n12r126) (ps F_n12r126) 403 0 I_n12r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n125 : Ext F_n12r126 403 0 2 :=
  (runD V_n12r126.down c_n12w215.down (by decide) (by decide))

private def F_n12r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (401, 3)]
private def I_n12r127 : List (ℕ × ℕ) := [(0, 1), (3, 4025367934512), (4025367934514, 4025367934515), (4042004084685, 4042004084686), (4042004084688, 8067372019197), (8067372019199, 8067372019200)]
private def V_n12r127 : PLift (RootOK F_n12r127 I_n12r127 = true) := ⟨by decide +kernel⟩
private def c_n12w216 : PLift ((go 2 F_n12r127 (pp F_n12r127) (ps F_n12r127) 403 0 I_n12r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n126 : Ext F_n12r127 403 0 2 :=
  (runD V_n12r127.down c_n12w216.down (by decide) (by decide))

private def F_n12r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (401, 4)]
private def I_n12r128 : List (ℕ × ℕ) := [(0, 1), (3, 1614172541865312), (1614172541865314, 1614172541865315), (1620843637958685, 1620843637958686), (1620843637958688, 3235016179823997), (3235016179823999, 3235016179824000)]
private def V_n12r128 : PLift (RootOK F_n12r128 I_n12r128 = true) := ⟨by decide +kernel⟩
private def c_n12w217 : PLift ((go 2 F_n12r128 (pp F_n12r128) (ps F_n12r128) 403 0 I_n12r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n127 : Ext F_n12r128 403 0 2 :=
  (runD V_n12r128.down c_n12w217.down (by decide) (by decide))

private def c_n12w218 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 403 409 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (409, 1)]
private def I_n12r129 : List (ℕ × ℕ) := [(0, 1), (3, 25529832), (25529834, 25529835), (25638165, 25638166), (25638168, 51167997), (51167999, 51168000)]
private def V_n12r129 : PLift (RootOK F_n12r129 I_n12r129 = true) := ⟨by decide +kernel⟩
private def c_n12w219 : PLift ((go 2 F_n12r129 (pp F_n12r129) (ps F_n12r129) 411 0 I_n12r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n128 : Ext F_n12r129 411 0 2 :=
  (runD V_n12r129.down c_n12w219.down (by decide) (by decide))

private def F_n12r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (409, 2)]
private def I_n12r130 : List (ℕ × ℕ) := [(0, 1), (3, 10441827312), (10441827314, 10441827315), (10486009485, 10486009486), (10486009488, 20927836797), (20927836799, 20927836800)]
private def V_n12r130 : PLift (RootOK F_n12r130 I_n12r130 = true) := ⟨by decide +kernel⟩
private def c_n12w220 : PLift ((go 2 F_n12r130 (pp F_n12r130) (ps F_n12r130) 411 0 I_n12r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n129 : Ext F_n12r130 411 0 2 :=
  (runD V_n12r130.down c_n12w220.down (by decide) (by decide))

private def F_n12r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (409, 3)]
private def I_n12r131 : List (ℕ × ℕ) := [(0, 1), (3, 4270707496632), (4270707496634, 4270707496635), (4288777879365, 4288777879366), (4288777879368, 8559485375997), (8559485375999, 8559485376000)]
private def V_n12r131 : PLift (RootOK F_n12r131 I_n12r131 = true) := ⟨by decide +kernel⟩
private def c_n12w221 : PLift ((go 2 F_n12r131 (pp F_n12r131) (ps F_n12r131) 411 0 I_n12r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n130 : Ext F_n12r131 411 0 2 :=
  (runD V_n12r131.down c_n12w221.down (by decide) (by decide))

private def F_n12r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (409, 4)]
private def I_n12r132 : List (ℕ × ℕ) := [(0, 1), (3, 1746719366248512), (1746719366248514, 1746719366248515), (1754110152660285, 1754110152660286), (1754110152660288, 3500829518908797), (3500829518908799, 3500829518908800)]
private def V_n12r132 : PLift (RootOK F_n12r132 I_n12r132 = true) := ⟨by decide +kernel⟩
private def c_n12w222 : PLift ((go 2 F_n12r132 (pp F_n12r132) (ps F_n12r132) 411 0 I_n12r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n131 : Ext F_n12r132 411 0 2 :=
  (runD V_n12r132.down c_n12w222.down (by decide) (by decide))

private def c_n12w223 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 411 419 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (419, 1)]
private def I_n12r133 : List (ℕ × ℕ) := [(0, 1), (3, 26150982), (26150984, 26150985), (26265015, 26265016), (26265018, 52415997), (52415999, 52416000)]
private def V_n12r133 : PLift (RootOK F_n12r133 I_n12r133 = true) := ⟨by decide +kernel⟩
private def c_n12w224 : PLift ((go 2 F_n12r133 (pp F_n12r133) (ps F_n12r133) 421 0 I_n12r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n132 : Ext F_n12r133 421 0 2 :=
  (runD V_n12r133.down c_n12w224.down (by decide) (by decide))

private def F_n12r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (419, 2)]
private def I_n12r134 : List (ℕ × ℕ) := [(0, 1), (3, 10957387512), (10957387514, 10957387515), (11005041285, 11005041286), (11005041288, 21962428797), (21962428799, 21962428800)]
private def V_n12r134 : PLift (RootOK F_n12r134 I_n12r134 = true) := ⟨by decide +kernel⟩
private def c_n12w225 : PLift ((go 2 F_n12r134 (pp F_n12r134) (ps F_n12r134) 421 0 I_n12r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n133 : Ext F_n12r134 421 0 2 :=
  (runD V_n12r134.down c_n12w225.down (by decide) (by decide))

private def F_n12r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (419, 3)]
private def I_n12r135 : List (ℕ × ℕ) := [(0, 1), (3, 4591145493582), (4591145493584, 4591145493585), (4611112298415, 4611112298416), (4611112298418, 9202257791997), (9202257791999, 9202257792000)]
private def V_n12r135 : PLift (RootOK F_n12r135 I_n12r135 = true) := ⟨by decide +kernel⟩
private def c_n12w226 : PLift ((go 2 F_n12r135 (pp F_n12r135) (ps F_n12r135) 421 0 I_n12r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n134 : Ext F_n12r135 421 0 2 :=
  (runD V_n12r135.down c_n12w226.down (by decide) (by decide))

private def F_n12r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (419, 4)]
private def I_n12r136 : List (ℕ × ℕ) := [(0, 1), (3, 1923689961936912), (1923689961936914, 1923689961936915), (1932056053035885, 1932056053035886), (1932056053035888, 3855746014972797), (3855746014972799, 3855746014972800)]
private def V_n12r136 : PLift (RootOK F_n12r136 I_n12r136 = true) := ⟨by decide +kernel⟩
private def c_n12w227 : PLift ((go 2 F_n12r136 (pp F_n12r136) (ps F_n12r136) 421 0 I_n12r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n135 : Ext F_n12r136 421 0 2 :=
  (runD V_n12r136.down c_n12w227.down (by decide) (by decide))

private def F_n12r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (421, 1)]
private def I_n12r137 : List (ℕ × ℕ) := [(0, 1), (3, 26275212), (26275214, 26275215), (26390385, 26390386), (26390388, 52665597), (52665599, 52665600)]
private def V_n12r137 : PLift (RootOK F_n12r137 I_n12r137 = true) := ⟨by decide +kernel⟩
private def c_n12w228 : PLift ((go 2 F_n12r137 (pp F_n12r137) (ps F_n12r137) 423 0 I_n12r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n136 : Ext F_n12r137 423 0 2 :=
  (runD V_n12r137.down c_n12w228.down (by decide) (by decide))

private def F_n12r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (421, 2)]
private def I_n12r138 : List (ℕ × ℕ) := [(0, 1), (3, 11061990312), (11061990314, 11061990315), (11110352085, 11110352086), (11110352088, 22172342397), (22172342399, 22172342400)]
private def V_n12r138 : PLift (RootOK F_n12r138 I_n12r138 = true) := ⟨by decide +kernel⟩
private def c_n12w229 : PLift ((go 2 F_n12r138 (pp F_n12r138) (ps F_n12r138) 423 0 I_n12r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n137 : Ext F_n12r138 423 0 2 :=
  (runD V_n12r138.down c_n12w229.down (by decide) (by decide))

private def F_n12r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (421, 3)]
private def I_n12r139 : List (ℕ × ℕ) := [(0, 1), (3, 4657098047412), (4657098047414, 4657098047415), (4677458227785, 4677458227786), (4677458227788, 9334556275197), (9334556275199, 9334556275200)]
private def V_n12r139 : PLift (RootOK F_n12r139 I_n12r139 = true) := ⟨by decide +kernel⟩
private def c_n12w230 : PLift ((go 2 F_n12r139 (pp F_n12r139) (ps F_n12r139) 423 0 I_n12r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n138 : Ext F_n12r139 423 0 2 :=
  (runD V_n12r139.down c_n12w230.down (by decide) (by decide))

private def F_n12r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (421, 4)]
private def I_n12r140 : List (ℕ × ℕ) := [(0, 1), (3, 1960638278086512), (1960638278086514, 1960638278086515), (1969209913897485, 1969209913897486), (1969209913897488, 3929848191983997), (3929848191983999, 3929848191984000)]
private def V_n12r140 : PLift (RootOK F_n12r140 I_n12r140 = true) := ⟨by decide +kernel⟩
private def c_n12w231 : PLift ((go 2 F_n12r140 (pp F_n12r140) (ps F_n12r140) 423 0 I_n12r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n139 : Ext F_n12r140 423 0 2 :=
  (runD V_n12r140.down c_n12w231.down (by decide) (by decide))

private def c_n12w232 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 423 431 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (431, 1)]
private def I_n12r141 : List (ℕ × ℕ) := [(0, 1), (3, 26896362), (26896364, 26896365), (27017235, 27017236), (27017238, 53913597), (53913599, 53913600)]
private def V_n12r141 : PLift (RootOK F_n12r141 I_n12r141 = true) := ⟨by decide +kernel⟩
private def c_n12w233 : PLift ((go 2 F_n12r141 (pp F_n12r141) (ps F_n12r141) 433 0 I_n12r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n140 : Ext F_n12r141 433 0 2 :=
  (runD V_n12r141.down c_n12w233.down (by decide) (by decide))

private def F_n12r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (431, 2)]
private def I_n12r142 : List (ℕ × ℕ) := [(0, 1), (3, 11592458112), (11592458114, 11592458115), (11644428285, 11644428286), (11644428288, 23236886397), (23236886399, 23236886400)]
private def V_n12r142 : PLift (RootOK F_n12r142 I_n12r142 = true) := ⟨by decide +kernel⟩
private def c_n12w234 : PLift ((go 2 F_n12r142 (pp F_n12r142) (ps F_n12r142) 433 0 I_n12r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n141 : Ext F_n12r142 433 0 2 :=
  (runD V_n12r142.down c_n12w234.down (by decide) (by decide))

private def F_n12r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (431, 3)]
private def I_n12r143 : List (ℕ × ℕ) := [(0, 1), (3, 4996349572362), (4996349572364, 4996349572365), (5018748590835, 5018748590836), (5018748590838, 10015098163197), (10015098163199, 10015098163200)]
private def V_n12r143 : PLift (RootOK F_n12r143 I_n12r143 = true) := ⟨by decide +kernel⟩
private def c_n12w235 : PLift ((go 2 F_n12r143 (pp F_n12r143) (ps F_n12r143) 433 0 I_n12r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n142 : Ext F_n12r143 433 0 2 :=
  (runD V_n12r143.down c_n12w235.down (by decide) (by decide))

private def F_n12r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (431, 4)]
private def I_n12r144 : List (ℕ × ℕ) := [(0, 1), (3, 2153426665814112), (2153426665814114, 2153426665814115), (2163080642649885, 2163080642649886), (2163080642649888, 4316507308463997), (4316507308463999, 4316507308464000)]
private def V_n12r144 : PLift (RootOK F_n12r144 I_n12r144 = true) := ⟨by decide +kernel⟩
private def c_n12w236 : PLift ((go 2 F_n12r144 (pp F_n12r144) (ps F_n12r144) 433 0 I_n12r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n143 : Ext F_n12r144 433 0 2 :=
  (runD V_n12r144.down c_n12w236.down (by decide) (by decide))

private def F_n12r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (433, 1)]
private def I_n12r145 : List (ℕ × ℕ) := [(0, 1), (3, 27020592), (27020594, 27020595), (27142605, 27142606), (27142608, 54163197), (54163199, 54163200)]
private def V_n12r145 : PLift (RootOK F_n12r145 I_n12r145 = true) := ⟨by decide +kernel⟩
private def c_n12w237 : PLift ((go 2 F_n12r145 (pp F_n12r145) (ps F_n12r145) 435 0 I_n12r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n144 : Ext F_n12r145 435 0 2 :=
  (runD V_n12r145.down c_n12w237.down (by decide) (by decide))

private def F_n12r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (433, 2)]
private def I_n12r146 : List (ℕ × ℕ) := [(0, 1), (3, 11700042432), (11700042434, 11700042435), (11752747965, 11752747966), (11752747968, 23452790397), (23452790399, 23452790400)]
private def V_n12r146 : PLift (RootOK F_n12r146 I_n12r146 = true) := ⟨by decide +kernel⟩
private def c_n12w238 : PLift ((go 2 F_n12r146 (pp F_n12r146) (ps F_n12r146) 435 0 I_n12r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n145 : Ext F_n12r146 435 0 2 :=
  (runD V_n12r146.down c_n12w238.down (by decide) (by decide))

private def F_n12r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (433, 3)]
private def I_n12r147 : List (ℕ × ℕ) := [(0, 1), (3, 5066118499152), (5066118499154, 5066118499155), (5088939868845, 5088939868846), (5088939868848, 10155058367997), (10155058367999, 10155058368000)]
private def V_n12r147 : PLift (RootOK F_n12r147 I_n12r147 = true) := ⟨by decide +kernel⟩
private def c_n12w239 : PLift ((go 2 F_n12r147 (pp F_n12r147) (ps F_n12r147) 435 0 I_n12r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n146 : Ext F_n12r147 435 0 2 :=
  (runD V_n12r147.down c_n12w239.down (by decide) (by decide))

private def F_n12r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (433, 4)]
private def I_n12r148 : List (ℕ × ℕ) := [(0, 1), (3, 2193629310258912), (2193629310258914, 2193629310258915), (2203510963209885, 2203510963209886), (2203510963209888, 4397140273468797), (4397140273468799, 4397140273468800)]
private def V_n12r148 : PLift (RootOK F_n12r148 I_n12r148 = true) := ⟨by decide +kernel⟩
private def c_n12w240 : PLift ((go 2 F_n12r148 (pp F_n12r148) (ps F_n12r148) 435 0 I_n12r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n147 : Ext F_n12r148 435 0 2 :=
  (runD V_n12r148.down c_n12w240.down (by decide) (by decide))

private def c_n12w241 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 435 439 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (439, 1)]
private def I_n12r149 : List (ℕ × ℕ) := [(0, 1), (3, 27393282), (27393284, 27393285), (27518715, 27518716), (27518718, 54911997), (54911999, 54912000)]
private def V_n12r149 : PLift (RootOK F_n12r149 I_n12r149 = true) := ⟨by decide +kernel⟩
private def c_n12w242 : PLift ((go 2 F_n12r149 (pp F_n12r149) (ps F_n12r149) 441 0 I_n12r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n148 : Ext F_n12r149 441 0 2 :=
  (runD V_n12r149.down c_n12w242.down (by decide) (by decide))

private def F_n12r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (439, 2)]
private def I_n12r150 : List (ℕ × ℕ) := [(0, 1), (3, 12025776912), (12025776914, 12025776915), (12080715885, 12080715886), (12080715888, 24106492797), (24106492799, 24106492800)]
private def V_n12r150 : PLift (RootOK F_n12r150 I_n12r150 = true) := ⟨by decide +kernel⟩
private def c_n12w243 : PLift ((go 2 F_n12r150 (pp F_n12r150) (ps F_n12r150) 441 0 I_n12r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n149 : Ext F_n12r150 441 0 2 :=
  (runD V_n12r150.down c_n12w243.down (by decide) (by decide))

private def F_n12r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (439, 3)]
private def I_n12r151 : List (ℕ × ℕ) := [(0, 1), (3, 5279316190482), (5279316190484, 5279316190485), (5303434273515, 5303434273516), (5303434273518, 10582750463997), (10582750463999, 10582750464000)]
private def V_n12r151 : PLift (RootOK F_n12r151 I_n12r151 = true) := ⟨by decide +kernel⟩
private def c_n12w244 : PLift ((go 2 F_n12r151 (pp F_n12r151) (ps F_n12r151) 441 0 I_n12r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n150 : Ext F_n12r151 441 0 2 :=
  (runD V_n12r151.down c_n12w244.down (by decide) (by decide))

private def F_n12r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (439, 4)]
private def I_n12r152 : List (ℕ × ℕ) := [(0, 1), (3, 2317619807747712), (2317619807747714, 2317619807747715), (2328207646073085, 2328207646073086), (2328207646073088, 4645827453820797), (4645827453820799, 4645827453820800)]
private def V_n12r152 : PLift (RootOK F_n12r152 I_n12r152 = true) := ⟨by decide +kernel⟩
private def c_n12w245 : PLift ((go 2 F_n12r152 (pp F_n12r152) (ps F_n12r152) 441 0 I_n12r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n151 : Ext F_n12r152 441 0 2 :=
  (runD V_n12r152.down c_n12w245.down (by decide) (by decide))

private def c_n12w246 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 441 443 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (443, 1)]
private def I_n12r153 : List (ℕ × ℕ) := [(0, 1), (3, 27641742), (27641744, 27641745), (27769455, 27769456), (27769458, 55411197), (55411199, 55411200)]
private def V_n12r153 : PLift (RootOK F_n12r153 I_n12r153 = true) := ⟨by decide +kernel⟩
private def c_n12w247 : PLift ((go 2 F_n12r153 (pp F_n12r153) (ps F_n12r153) 445 0 I_n12r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n152 : Ext F_n12r153 445 0 2 :=
  (runD V_n12r153.down c_n12w247.down (by decide) (by decide))

private def F_n12r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (443, 2)]
private def I_n12r154 : List (ℕ × ℕ) := [(0, 1), (3, 12245417832), (12245417834, 12245417835), (12301868565, 12301868566), (12301868568, 24547286397), (24547286399, 24547286400)]
private def V_n12r154 : PLift (RootOK F_n12r154 I_n12r154 = true) := ⟨by decide +kernel⟩
private def c_n12w248 : PLift ((go 2 F_n12r154 (pp F_n12r154) (ps F_n12r154) 445 0 I_n12r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n153 : Ext F_n12r154 445 0 2 :=
  (runD V_n12r154.down c_n12w248.down (by decide) (by decide))

private def F_n12r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (443, 3)]
private def I_n12r155 : List (ℕ × ℕ) := [(0, 1), (3, 5424720225702), (5424720225704, 5424720225705), (5449727774295, 5449727774296), (5449727774298, 10874447999997), (10874447999999, 10874448000000)]
private def V_n12r155 : PLift (RootOK F_n12r155 I_n12r155 = true) := ⟨by decide +kernel⟩
private def c_n12w249 : PLift ((go 2 F_n12r155 (pp F_n12r155) (ps F_n12r155) 445 0 I_n12r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n154 : Ext F_n12r155 445 0 2 :=
  (runD V_n12r155.down c_n12w249.down (by decide) (by decide))

private def F_n12r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (443, 4)]
private def I_n12r156 : List (ℕ × ℕ) := [(0, 1), (3, 2403151060112112), (2403151060112114, 2403151060112115), (2414229404012685, 2414229404012686), (2414229404012688, 4817380464124797), (4817380464124799, 4817380464124800)]
private def V_n12r156 : PLift (RootOK F_n12r156 I_n12r156 = true) := ⟨by decide +kernel⟩
private def c_n12w250 : PLift ((go 2 F_n12r156 (pp F_n12r156) (ps F_n12r156) 445 0 I_n12r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n155 : Ext F_n12r156 445 0 2 :=
  (runD V_n12r156.down c_n12w250.down (by decide) (by decide))

private def c_n12w251 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 445 449 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (449, 1)]
private def I_n12r157 : List (ℕ × ℕ) := [(0, 1), (3, 28014432), (28014434, 28014435), (28145565, 28145566), (28145568, 56159997), (56159999, 56160000)]
private def V_n12r157 : PLift (RootOK F_n12r157 I_n12r157 = true) := ⟨by decide +kernel⟩
private def c_n12w252 : PLift ((go 2 F_n12r157 (pp F_n12r157) (ps F_n12r157) 451 0 I_n12r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n156 : Ext F_n12r157 451 0 2 :=
  (runD V_n12r157.down c_n12w252.down (by decide) (by decide))

private def F_n12r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (449, 2)]
private def I_n12r158 : List (ℕ × ℕ) := [(0, 1), (3, 12578606112), (12578606114, 12578606115), (12637358685, 12637358686), (12637358688, 25215964797), (25215964799, 25215964800)]
private def V_n12r158 : PLift (RootOK F_n12r158 I_n12r158 = true) := ⟨by decide +kernel⟩
private def c_n12w253 : PLift ((go 2 F_n12r158 (pp F_n12r158) (ps F_n12r158) 451 0 I_n12r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n157 : Ext F_n12r158 451 0 2 :=
  (runD V_n12r158.down c_n12w253.down (by decide) (by decide))

private def F_n12r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (449, 3)]
private def I_n12r159 : List (ℕ × ℕ) := [(0, 1), (3, 5647794270432), (5647794270434, 5647794270435), (5674174049565, 5674174049566), (5674174049568, 11321968319997), (11321968319999, 11321968320000)]
private def V_n12r159 : PLift (RootOK F_n12r159 I_n12r159 = true) := ⟨by decide +kernel⟩
private def c_n12w254 : PLift ((go 2 F_n12r159 (pp F_n12r159) (ps F_n12r159) 451 0 I_n12r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n158 : Ext F_n12r159 451 0 2 :=
  (runD V_n12r159.down c_n12w254.down (by decide) (by decide))

private def F_n12r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (449, 4)]
private def I_n12r160 : List (ℕ × ℕ) := [(0, 1), (3, 2535859627550112), (2535859627550114, 2535859627550115), (2547704148254685, 2547704148254686), (2547704148254688, 5083563775804797), (5083563775804799, 5083563775804800)]
private def V_n12r160 : PLift (RootOK F_n12r160 I_n12r160 = true) := ⟨by decide +kernel⟩
private def c_n12w255 : PLift ((go 2 F_n12r160 (pp F_n12r160) (ps F_n12r160) 451 0 I_n12r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n159 : Ext F_n12r160 451 0 2 :=
  (runD V_n12r160.down c_n12w255.down (by decide) (by decide))

private def c_n12w256 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 451 457 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (457, 1)]
private def I_n12r161 : List (ℕ × ℕ) := [(0, 1), (3, 28511352), (28511354, 28511355), (28647045, 28647046), (28647048, 57158397), (57158399, 57158400)]
private def V_n12r161 : PLift (RootOK F_n12r161 I_n12r161 = true) := ⟨by decide +kernel⟩
private def c_n12w257 : PLift ((go 2 F_n12r161 (pp F_n12r161) (ps F_n12r161) 459 0 I_n12r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n160 : Ext F_n12r161 459 0 2 :=
  (runD V_n12r161.down c_n12w257.down (by decide) (by decide))

private def F_n12r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (457, 2)]
private def I_n12r162 : List (ℕ × ℕ) := [(0, 1), (3, 13029814032), (13029814034, 13029814035), (13091699565, 13091699566), (13091699568, 26121513597), (26121513599, 26121513600)]
private def V_n12r162 : PLift (RootOK F_n12r162 I_n12r162 = true) := ⟨by decide +kernel⟩
private def c_n12w258 : PLift ((go 2 F_n12r162 (pp F_n12r162) (ps F_n12r162) 459 0 I_n12r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n161 : Ext F_n12r162 459 0 2 :=
  (runD V_n12r162.down c_n12w258.down (by decide) (by decide))

private def F_n12r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (457, 3)]
private def I_n12r163 : List (ℕ × ℕ) := [(0, 1), (3, 5954625138792), (5954625138794, 5954625138795), (5982906701205, 5982906701206), (5982906701208, 11937531839997), (11937531839999, 11937531840000)]
private def V_n12r163 : PLift (RootOK F_n12r163 I_n12r163 = true) := ⟨by decide +kernel⟩
private def c_n12w259 : PLift ((go 2 F_n12r163 (pp F_n12r163) (ps F_n12r163) 459 0 I_n12r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n162 : Ext F_n12r163 459 0 2 :=
  (runD V_n12r163.down c_n12w259.down (by decide) (by decide))

private def F_n12r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (457, 4)]
private def I_n12r164 : List (ℕ × ℕ) := [(0, 1), (3, 2721263688554112), (2721263688554114, 2721263688554115), (2734188362450685, 2734188362450686), (2734188362450688, 5455452051004797), (5455452051004799, 5455452051004800)]
private def V_n12r164 : PLift (RootOK F_n12r164 I_n12r164 = true) := ⟨by decide +kernel⟩
private def c_n12w260 : PLift ((go 2 F_n12r164 (pp F_n12r164) (ps F_n12r164) 459 0 I_n12r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n163 : Ext F_n12r164 459 0 2 :=
  (runD V_n12r164.down c_n12w260.down (by decide) (by decide))

private def c_n12w261 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 459 461 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (461, 1)]
private def I_n12r165 : List (ℕ × ℕ) := [(0, 1), (3, 28759812), (28759814, 28759815), (28897785, 28897786), (28897788, 57657597), (57657599, 57657600)]
private def V_n12r165 : PLift (RootOK F_n12r165 I_n12r165 = true) := ⟨by decide +kernel⟩
private def c_n12w262 : PLift ((go 2 F_n12r165 (pp F_n12r165) (ps F_n12r165) 463 0 I_n12r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n164 : Ext F_n12r165 463 0 2 :=
  (runD V_n12r165.down c_n12w262.down (by decide) (by decide))

private def F_n12r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (461, 2)]
private def I_n12r166 : List (ℕ × ℕ) := [(0, 1), (3, 13258399512), (13258399514, 13258399515), (13321878885, 13321878886), (13321878888, 26580278397), (26580278399, 26580278400)]
private def V_n12r166 : PLift (RootOK F_n12r166 I_n12r166 = true) := ⟨by decide +kernel⟩
private def c_n12w263 : PLift ((go 2 F_n12r166 (pp F_n12r166) (ps F_n12r166) 463 0 I_n12r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n165 : Ext F_n12r166 463 0 2 :=
  (runD V_n12r166.down c_n12w263.down (by decide) (by decide))

private def F_n12r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (461, 3)]
private def I_n12r167 : List (ℕ × ℕ) := [(0, 1), (3, 6112122301212), (6112122301214, 6112122301215), (6141386165985, 6141386165986), (6141386165988, 12253508467197), (12253508467199, 12253508467200)]
private def V_n12r167 : PLift (RootOK F_n12r167 I_n12r167 = true) := ⟨by decide +kernel⟩
private def c_n12w264 : PLift ((go 2 F_n12r167 (pp F_n12r167) (ps F_n12r167) 463 0 I_n12r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n166 : Ext F_n12r167 463 0 2 :=
  (runD V_n12r167.down c_n12w264.down (by decide) (by decide))

private def F_n12r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (461, 4)]
private def I_n12r168 : List (ℕ × ℕ) := [(0, 1), (3, 2817688380984912), (2817688380984914, 2817688380984915), (2831179022519085, 2831179022519086), (2831179022519088, 5648867403503997), (5648867403503999, 5648867403504000)]
private def V_n12r168 : PLift (RootOK F_n12r168 I_n12r168 = true) := ⟨by decide +kernel⟩
private def c_n12w265 : PLift ((go 2 F_n12r168 (pp F_n12r168) (ps F_n12r168) 463 0 I_n12r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n167 : Ext F_n12r168 463 0 2 :=
  (runD V_n12r168.down c_n12w265.down (by decide) (by decide))

private def F_n12r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (463, 1)]
private def I_n12r169 : List (ℕ × ℕ) := [(0, 1), (3, 28884042), (28884044, 28884045), (29023155, 29023156), (29023158, 57907197), (57907199, 57907200)]
private def V_n12r169 : PLift (RootOK F_n12r169 I_n12r169 = true) := ⟨by decide +kernel⟩
private def c_n12w266 : PLift ((go 2 F_n12r169 (pp F_n12r169) (ps F_n12r169) 465 0 I_n12r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n168 : Ext F_n12r169 465 0 2 :=
  (runD V_n12r169.down c_n12w266.down (by decide) (by decide))

private def F_n12r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (463, 2)]
private def I_n12r170 : List (ℕ × ℕ) := [(0, 1), (3, 13373437632), (13373437634, 13373437635), (13437720765, 13437720766), (13437720768, 26811158397), (26811158399, 26811158400)]
private def V_n12r170 : PLift (RootOK F_n12r170 I_n12r170 = true) := ⟨by decide +kernel⟩
private def c_n12w267 : PLift ((go 2 F_n12r170 (pp F_n12r170) (ps F_n12r170) 465 0 I_n12r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n169 : Ext F_n12r170 465 0 2 :=
  (runD V_n12r170.down c_n12w267.down (by decide) (by decide))

private def F_n12r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (463, 3)]
private def I_n12r171 : List (ℕ × ℕ) := [(0, 1), (3, 6191901749802), (6191901749804, 6191901749805), (6221664714195, 6221664714196), (6221664714198, 12413566463997), (12413566463999, 12413566464000)]
private def V_n12r171 : PLift (RootOK F_n12r171 I_n12r171 = true) := ⟨by decide +kernel⟩
private def c_n12w268 : PLift ((go 2 F_n12r171 (pp F_n12r171) (ps F_n12r171) 465 0 I_n12r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n170 : Ext F_n12r171 465 0 2 :=
  (runD V_n12r171.down c_n12w268.down (by decide) (by decide))

private def F_n12r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (463, 4)]
private def I_n12r172 : List (ℕ × ℕ) := [(0, 1), (3, 2866850510284512), (2866850510284514, 2866850510284515), (2880630762672285, 2880630762672286), (2880630762672288, 5747481272956797), (5747481272956799, 5747481272956800)]
private def V_n12r172 : PLift (RootOK F_n12r172 I_n12r172 = true) := ⟨by decide +kernel⟩
private def c_n12w269 : PLift ((go 2 F_n12r172 (pp F_n12r172) (ps F_n12r172) 465 0 I_n12r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n171 : Ext F_n12r172 465 0 2 :=
  (runD V_n12r172.down c_n12w269.down (by decide) (by decide))

private def c_n12w270 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 465 467 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (467, 1)]
private def I_n12r173 : List (ℕ × ℕ) := [(0, 1), (3, 29132502), (29132504, 29132505), (29273895, 29273896), (29273898, 58406397), (58406399, 58406400)]
private def V_n12r173 : PLift (RootOK F_n12r173 I_n12r173 = true) := ⟨by decide +kernel⟩
private def c_n12w271 : PLift ((go 2 F_n12r173 (pp F_n12r173) (ps F_n12r173) 469 0 I_n12r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n172 : Ext F_n12r173 469 0 2 :=
  (runD V_n12r173.down c_n12w271.down (by decide) (by decide))

private def F_n12r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (467, 2)]
private def I_n12r174 : List (ℕ × ℕ) := [(0, 1), (3, 13605004632), (13605004634, 13605004635), (13670908965, 13670908966), (13670908968, 27275913597), (27275913599, 27275913600)]
private def V_n12r174 : PLift (RootOK F_n12r174 I_n12r174 = true) := ⟨by decide +kernel⟩
private def c_n12w272 : PLift ((go 2 F_n12r174 (pp F_n12r174) (ps F_n12r174) 469 0 I_n12r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n173 : Ext F_n12r174 469 0 2 :=
  (runD V_n12r174.down c_n12w272.down (by decide) (by decide))

private def F_n12r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (467, 3)]
private def I_n12r175 : List (ℕ × ℕ) := [(0, 1), (3, 6353537289342), (6353537289344, 6353537289345), (6384314486655, 6384314486656), (6384314486658, 12737851775997), (12737851775999, 12737851776000)]
private def V_n12r175 : PLift (RootOK F_n12r175 I_n12r175 = true) := ⟨by decide +kernel⟩
private def c_n12w273 : PLift ((go 2 F_n12r175 (pp F_n12r175) (ps F_n12r175) 469 0 I_n12r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n174 : Ext F_n12r175 469 0 2 :=
  (runD V_n12r175.down c_n12w273.down (by decide) (by decide))

private def F_n12r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (467, 4)]
private def I_n12r176 : List (ℕ × ℕ) := [(0, 1), (3, 2967101914248912), (2967101914248914, 2967101914248915), (2981474865267885, 2981474865267886), (2981474865267888, 5948576779516797), (5948576779516799, 5948576779516800)]
private def V_n12r176 : PLift (RootOK F_n12r176 I_n12r176 = true) := ⟨by decide +kernel⟩
private def c_n12w274 : PLift ((go 2 F_n12r176 (pp F_n12r176) (ps F_n12r176) 469 0 I_n12r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n175 : Ext F_n12r176 469 0 2 :=
  (runD V_n12r176.down c_n12w274.down (by decide) (by decide))

private def c_n12w275 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 469 479 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (479, 1)]
private def I_n12r177 : List (ℕ × ℕ) := [(0, 1), (3, 29877882), (29877884, 29877885), (30026115, 30026116), (30026118, 59903997), (59903999, 59904000)]
private def V_n12r177 : PLift (RootOK F_n12r177 I_n12r177 = true) := ⟨by decide +kernel⟩
private def c_n12w276 : PLift ((go 2 F_n12r177 (pp F_n12r177) (ps F_n12r177) 481 0 I_n12r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n176 : Ext F_n12r177 481 0 2 :=
  (runD V_n12r177.down c_n12w276.down (by decide) (by decide))

private def F_n12r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (479, 2)]
private def I_n12r178 : List (ℕ × ℕ) := [(0, 1), (3, 14311631712), (14311631714, 14311631715), (14382509085, 14382509086), (14382509088, 28694140797), (28694140799, 28694140800)]
private def V_n12r178 : PLift (RootOK F_n12r178 I_n12r178 = true) := ⟨by decide +kernel⟩
private def c_n12w277 : PLift ((go 2 F_n12r178 (pp F_n12r178) (ps F_n12r178) 481 0 I_n12r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n177 : Ext F_n12r178 481 0 2 :=
  (runD V_n12r178.down c_n12w277.down (by decide) (by decide))

private def F_n12r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (479, 3)]
private def I_n12r179 : List (ℕ × ℕ) := [(0, 1), (3, 6855271716282), (6855271716284, 6855271716285), (6889221851715, 6889221851716), (6889221851718, 13744493567997), (13744493567999, 13744493568000)]
private def V_n12r179 : PLift (RootOK F_n12r179 I_n12r179 = true) := ⟨by decide +kernel⟩
private def c_n12w278 : PLift ((go 2 F_n12r179 (pp F_n12r179) (ps F_n12r179) 481 0 I_n12r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n178 : Ext F_n12r179 481 0 2 :=
  (runD V_n12r179.down c_n12w278.down (by decide) (by decide))

private def F_n12r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (479, 4)]
private def I_n12r180 : List (ℕ × ℕ) := [(0, 1), (3, 3283675152225312), (3283675152225314, 3283675152225315), (3299937266971485, 3299937266971486), (3299937266971488, 6583612419196797), (6583612419196799, 6583612419196800)]
private def V_n12r180 : PLift (RootOK F_n12r180 I_n12r180 = true) := ⟨by decide +kernel⟩
private def c_n12w279 : PLift ((go 2 F_n12r180 (pp F_n12r180) (ps F_n12r180) 481 0 I_n12r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n179 : Ext F_n12r180 481 0 2 :=
  (runD V_n12r180.down c_n12w279.down (by decide) (by decide))

private def c_n12w280 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 481 487 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (487, 1)]
private def I_n12r181 : List (ℕ × ℕ) := [(0, 1), (3, 30374802), (30374804, 30374805), (30527595, 30527596), (30527598, 60902397), (60902399, 60902400)]
private def V_n12r181 : PLift (RootOK F_n12r181 I_n12r181 = true) := ⟨by decide +kernel⟩
private def c_n12w281 : PLift ((go 2 F_n12r181 (pp F_n12r181) (ps F_n12r181) 489 0 I_n12r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n180 : Ext F_n12r181 489 0 2 :=
  (runD V_n12r181.down c_n12w281.down (by decide) (by decide))

private def F_n12r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (487, 2)]
private def I_n12r182 : List (ℕ × ℕ) := [(0, 1), (3, 14792654832), (14792654834, 14792654835), (14866938765, 14866938766), (14866938768, 29659593597), (29659593599, 29659593600)]
private def V_n12r182 : PLift (RootOK F_n12r182 I_n12r182 = true) := ⟨by decide +kernel⟩
private def c_n12w282 : PLift ((go 2 F_n12r182 (pp F_n12r182) (ps F_n12r182) 489 0 I_n12r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n181 : Ext F_n12r182 489 0 2 :=
  (runD V_n12r182.down c_n12w282.down (by decide) (by decide))

private def F_n12r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (487, 3)]
private def I_n12r183 : List (ℕ × ℕ) := [(0, 1), (3, 7204023029442), (7204023029444, 7204023029445), (7240199178555, 7240199178556), (7240199178558, 14444222207997), (14444222207999, 14444222208000)]
private def V_n12r183 : PLift (RootOK F_n12r183 I_n12r183 = true) := ⟨by decide +kernel⟩
private def c_n12w283 : PLift ((go 2 F_n12r183 (pp F_n12r183) (ps F_n12r183) 489 0 I_n12r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n182 : Ext F_n12r183 489 0 2 :=
  (runD V_n12r183.down c_n12w283.down (by decide) (by decide))

private def F_n12r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (487, 4)]
private def I_n12r184 : List (ℕ × ℕ) := [(0, 1), (3, 3508359215464512), (3508359215464514, 3508359215464515), (3525976999956285, 3525976999956286), (3525976999956288, 7034336215420797), (7034336215420799, 7034336215420800)]
private def V_n12r184 : PLift (RootOK F_n12r184 I_n12r184 = true) := ⟨by decide +kernel⟩
private def c_n12w284 : PLift ((go 2 F_n12r184 (pp F_n12r184) (ps F_n12r184) 489 0 I_n12r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n183 : Ext F_n12r184 489 0 2 :=
  (runD V_n12r184.down c_n12w284.down (by decide) (by decide))

private def c_n12w285 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 489 491 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (491, 1)]
private def I_n12r185 : List (ℕ × ℕ) := [(0, 1), (3, 30623262), (30623264, 30623265), (30778335, 30778336), (30778338, 61401597), (61401599, 61401600)]
private def V_n12r185 : PLift (RootOK F_n12r185 I_n12r185 = true) := ⟨by decide +kernel⟩
private def c_n12w286 : PLift ((go 2 F_n12r185 (pp F_n12r185) (ps F_n12r185) 493 0 I_n12r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n184 : Ext F_n12r185 493 0 2 :=
  (runD V_n12r185.down c_n12w286.down (by decide) (by decide))

private def F_n12r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (491, 2)]
private def I_n12r186 : List (ℕ × ℕ) := [(0, 1), (3, 15036147912), (15036147914, 15036147915), (15112162485, 15112162486), (15112162488, 30148310397), (30148310399, 30148310400)]
private def V_n12r186 : PLift (RootOK F_n12r186 I_n12r186 = true) := ⟨by decide +kernel⟩
private def c_n12w287 : PLift ((go 2 F_n12r186 (pp F_n12r186) (ps F_n12r186) 493 0 I_n12r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n185 : Ext F_n12r186 493 0 2 :=
  (runD V_n12r186.down c_n12w287.down (by decide) (by decide))

private def F_n12r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (491, 3)]
private def I_n12r187 : List (ℕ × ℕ) := [(0, 1), (3, 7382748751062), (7382748751064, 7382748751065), (7420071780135, 7420071780136), (7420071780138, 14802820531197), (14802820531199, 14802820531200)]
private def V_n12r187 : PLift (RootOK F_n12r187 I_n12r187 = true) := ⟨by decide +kernel⟩
private def c_n12w288 : PLift ((go 2 F_n12r187 (pp F_n12r187) (ps F_n12r187) 493 0 I_n12r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n186 : Ext F_n12r187 493 0 2 :=
  (runD V_n12r187.down c_n12w288.down (by decide) (by decide))

private def F_n12r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (491, 4)]
private def I_n12r188 : List (ℕ × ℕ) := [(0, 1), (3, 3624929636897712), (3624929636897714, 3624929636897715), (3643255244046285, 3643255244046286), (3643255244046288, 7268184880943997), (7268184880943999, 7268184880944000)]
private def V_n12r188 : PLift (RootOK F_n12r188 I_n12r188 = true) := ⟨by decide +kernel⟩
private def c_n12w289 : PLift ((go 2 F_n12r188 (pp F_n12r188) (ps F_n12r188) 493 0 I_n12r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n187 : Ext F_n12r188 493 0 2 :=
  (runD V_n12r188.down c_n12w289.down (by decide) (by decide))

private def c_n12w290 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 493 499 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (499, 1)]
private def I_n12r189 : List (ℕ × ℕ) := [(0, 1), (3, 31120182), (31120184, 31120185), (31279815, 31279816), (31279818, 62399997), (62399999, 62400000)]
private def V_n12r189 : PLift (RootOK F_n12r189 I_n12r189 = true) := ⟨by decide +kernel⟩
private def c_n12w291 : PLift ((go 2 F_n12r189 (pp F_n12r189) (ps F_n12r189) 501 0 I_n12r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n188 : Ext F_n12r189 501 0 2 :=
  (runD V_n12r189.down c_n12w291.down (by decide) (by decide))

private def F_n12r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (499, 2)]
private def I_n12r190 : List (ℕ × ℕ) := [(0, 1), (3, 15529097112), (15529097114, 15529097115), (15608627685, 15608627686), (15608627688, 31137724797), (31137724799, 31137724800)]
private def V_n12r190 : PLift (RootOK F_n12r190 I_n12r190 = true) := ⟨by decide +kernel⟩
private def c_n12w292 : PLift ((go 2 F_n12r190 (pp F_n12r190) (ps F_n12r190) 501 0 I_n12r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n189 : Ext F_n12r190 501 0 2 :=
  (runD V_n12r190.down c_n12w292.down (by decide) (by decide))

private def F_n12r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (499, 3)]
private def I_n12r191 : List (ℕ × ℕ) := [(0, 1), (3, 7749019585182), (7749019585184, 7749019585185), (7788705214815, 7788705214816), (7788705214818, 15537724799997), (15537724799999, 15537724800000)]
private def V_n12r191 : PLift (RootOK F_n12r191 I_n12r191 = true) := ⟨by decide +kernel⟩
private def c_n12w293 : PLift ((go 2 F_n12r191 (pp F_n12r191) (ps F_n12r191) 501 0 I_n12r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n190 : Ext F_n12r191 501 0 2 :=
  (runD V_n12r191.down c_n12w293.down (by decide) (by decide))

private def F_n12r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (499, 4)]
private def I_n12r192 : List (ℕ × ℕ) := [(0, 1), (3, 3866760773132112), (3866760773132114, 3866760773132115), (3886563902192685, 3886563902192686), (3886563902192688, 7753324675324797), (7753324675324799, 7753324675324800)]
private def V_n12r192 : PLift (RootOK F_n12r192 I_n12r192 = true) := ⟨by decide +kernel⟩
private def c_n12w294 : PLift ((go 2 F_n12r192 (pp F_n12r192) (ps F_n12r192) 501 0 I_n12r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n191 : Ext F_n12r192 501 0 2 :=
  (runD V_n12r192.down c_n12w294.down (by decide) (by decide))

private def c_n12w295 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 501 503 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (503, 1)]
private def I_n12r193 : List (ℕ × ℕ) := [(0, 1), (3, 31368642), (31368644, 31368645), (31530555, 31530556), (31530558, 62899197), (62899199, 62899200)]
private def V_n12r193 : PLift (RootOK F_n12r193 I_n12r193 = true) := ⟨by decide +kernel⟩
private def c_n12w296 : PLift ((go 2 F_n12r193 (pp F_n12r193) (ps F_n12r193) 505 0 I_n12r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n192 : Ext F_n12r193 505 0 2 :=
  (runD V_n12r193.down c_n12w296.down (by decide) (by decide))

private def F_n12r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (503, 2)]
private def I_n12r194 : List (ℕ × ℕ) := [(0, 1), (3, 15778553232), (15778553234, 15778553235), (15859869165, 15859869166), (15859869168, 31638422397), (31638422399, 31638422400)]
private def V_n12r194 : PLift (RootOK F_n12r194 I_n12r194 = true) := ⟨by decide +kernel⟩
private def c_n12w297 : PLift ((go 2 F_n12r194 (pp F_n12r194) (ps F_n12r194) 505 0 I_n12r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n193 : Ext F_n12r194 505 0 2 :=
  (runD V_n12r194.down c_n12w297.down (by decide) (by decide))

private def F_n12r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (503, 3)]
private def I_n12r195 : List (ℕ × ℕ) := [(0, 1), (3, 7936612402002), (7936612402004, 7936612402005), (7977514189995, 7977514189996), (7977514189998, 15914126591997), (15914126591999, 15914126592000)]
private def V_n12r195 : PLift (RootOK F_n12r195 I_n12r195 = true) := ⟨by decide +kernel⟩
private def c_n12w298 : PLift ((go 2 F_n12r195 (pp F_n12r195) (ps F_n12r195) 505 0 I_n12r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n194 : Ext F_n12r195 505 0 2 :=
  (runD V_n12r195.down c_n12w298.down (by decide) (by decide))

private def c_n12w299 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 505 509 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (509, 1)]
private def I_n12r196 : List (ℕ × ℕ) := [(0, 1), (3, 31741332), (31741334, 31741335), (31906665, 31906666), (31906668, 63647997), (63647999, 63648000)]
private def V_n12r196 : PLift (RootOK F_n12r196 I_n12r196 = true) := ⟨by decide +kernel⟩
private def c_n12w300 : PLift ((go 2 F_n12r196 (pp F_n12r196) (ps F_n12r196) 511 0 I_n12r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n195 : Ext F_n12r196 511 0 2 :=
  (runD V_n12r196.down c_n12w300.down (by decide) (by decide))

private def F_n12r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (509, 2)]
private def I_n12r197 : List (ℕ × ℕ) := [(0, 1), (3, 16156464312), (16156464314, 16156464315), (16240492485, 16240492486), (16240492488, 32396956797), (32396956799, 32396956800)]
private def V_n12r197 : PLift (RootOK F_n12r197 I_n12r197 = true) := ⟨by decide +kernel⟩
private def c_n12w301 : PLift ((go 2 F_n12r197 (pp F_n12r197) (ps F_n12r197) 511 0 I_n12r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n196 : Ext F_n12r197 511 0 2 :=
  (runD V_n12r197.down c_n12w301.down (by decide) (by decide))

private def F_n12r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (509, 3)]
private def I_n12r198 : List (ℕ × ℕ) := [(0, 1), (3, 8223640461132), (8223640461134, 8223640461135), (8266410674865, 8266410674866), (8266410674868, 16490051135997), (16490051135999, 16490051136000)]
private def V_n12r198 : PLift (RootOK F_n12r198 I_n12r198 = true) := ⟨by decide +kernel⟩
private def c_n12w302 : PLift ((go 2 F_n12r198 (pp F_n12r198) (ps F_n12r198) 511 0 I_n12r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n197 : Ext F_n12r198 511 0 2 :=
  (runD V_n12r198.down c_n12w302.down (by decide) (by decide))

private def c_n12w303 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 511 521 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (521, 1)]
private def I_n12r199 : List (ℕ × ℕ) := [(0, 1), (3, 32486712), (32486714, 32486715), (32658885, 32658886), (32658888, 65145597), (65145599, 65145600)]
private def V_n12r199 : PLift (RootOK F_n12r199 I_n12r199 = true) := ⟨by decide +kernel⟩
private def c_n12w304 : PLift ((go 2 F_n12r199 (pp F_n12r199) (ps F_n12r199) 523 0 I_n12r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n198 : Ext F_n12r199 523 0 2 :=
  (runD V_n12r199.down c_n12w304.down (by decide) (by decide))

private def F_n12r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (521, 2)]
private def I_n12r200 : List (ℕ × ℕ) := [(0, 1), (3, 16925703312), (16925703314, 16925703315), (17015279085, 17015279086), (17015279088, 33940982397), (33940982399, 33940982400)]
private def V_n12r200 : PLift (RootOK F_n12r200 I_n12r200 = true) := ⟨by decide +kernel⟩
private def c_n12w305 : PLift ((go 2 F_n12r200 (pp F_n12r200) (ps F_n12r200) 523 0 I_n12r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n199 : Ext F_n12r200 523 0 2 :=
  (runD V_n12r200.down c_n12w305.down (by decide) (by decide))

private def F_n12r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (521, 3)]
private def I_n12r201 : List (ℕ × ℕ) := [(0, 1), (3, 8818291551912), (8818291551914, 8818291551915), (8864960403285, 8864960403286), (8864960403288, 17683251955197), (17683251955199, 17683251955200)]
private def V_n12r201 : PLift (RootOK F_n12r201 I_n12r201 = true) := ⟨by decide +kernel⟩
private def c_n12w306 : PLift ((go 2 F_n12r201 (pp F_n12r201) (ps F_n12r201) 523 0 I_n12r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n200 : Ext F_n12r201 523 0 2 :=
  (runD V_n12r201.down c_n12w306.down (by decide) (by decide))

private def F_n12r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (523, 1)]
private def I_n12r202 : List (ℕ × ℕ) := [(0, 1), (3, 32610942), (32610944, 32610945), (32784255, 32784256), (32784258, 65395197), (65395199, 65395200)]
private def V_n12r202 : PLift (RootOK F_n12r202 I_n12r202 = true) := ⟨by decide +kernel⟩
private def c_n12w307 : PLift ((go 2 F_n12r202 (pp F_n12r202) (ps F_n12r202) 525 0 I_n12r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n201 : Ext F_n12r202 525 0 2 :=
  (runD V_n12r202.down c_n12w307.down (by decide) (by decide))

private def F_n12r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (523, 2)]
private def I_n12r203 : List (ℕ × ℕ) := [(0, 1), (3, 17055649032), (17055649034, 17055649035), (17146165365, 17146165366), (17146165368, 34201814397), (34201814399, 34201814400)]
private def V_n12r203 : PLift (RootOK F_n12r203 I_n12r203 = true) := ⟨by decide +kernel⟩
private def c_n12w308 : PLift ((go 2 F_n12r203 (pp F_n12r203) (ps F_n12r203) 525 0 I_n12r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n202 : Ext F_n12r203 525 0 2 :=
  (runD V_n12r203.down c_n12w308.down (by decide) (by decide))

private def F_n12r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (199, 1), (523, 3)]
private def I_n12r204 : List (ℕ × ℕ) := [(0, 1), (3, 8920104570102), (8920104570104, 8920104570105), (8967444485895, 8967444485896), (8967444485898, 17887549055997), (17887549055999, 17887549056000)]
private def V_n12r204 : PLift (RootOK F_n12r204 I_n12r204 = true) := ⟨by decide +kernel⟩
private def c_n12w309 : PLift ((go 2 F_n12r204 (pp F_n12r204) (ps F_n12r204) 525 0 I_n12r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n203 : Ext F_n12r204 525 0 2 :=
  (runD V_n12r204.down c_n12w309.down (by decide) (by decide))

private def c_n12w310 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 525 547 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w311 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 547 557 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w312 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 557 563 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w313 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 563 569 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w314 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 569 571 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w315 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 571 577 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w316 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 577 587 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w317 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 587 593 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w318 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 593 599 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w319 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 599 607 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w320 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 607 617 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w321 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 617 641 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w322 : PLift ((go 3 F_n12r0 (pp F_n12r0) (ps F_n12r0) 641 0 I_n12r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n204 : Ext F_n12r0 201 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n12r0.down c_n12w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 223) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n0, n12n1, n12n2, n12n3]) (by decide)) (runD V_n12r0.down c_n12w28.down (by decide) (by decide)))) (ext_split (ext_peel (p := 227) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n4, n12n5, n12n6, n12n7]) (by decide)) (ext_split (ext_peel (p := 229) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n8, n12n9, n12n10, n12n11]) (by decide)) (runD V_n12r0.down c_n12w55.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 233) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n12, n12n13, n12n14, n12n15]) (by decide)) (ext_split (runD V_n12r0.down c_n12w66.down (by decide) (by decide)) (ext_peel (p := 239) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n16, n12n17, n12n18, n12n19]) (by decide)))) (ext_split (ext_split (ext_peel (p := 241) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n20, n12n21, n12n22, n12n23]) (by decide)) (runD V_n12r0.down c_n12w82.down (by decide) (by decide))) (ext_split (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n24, n12n25, n12n26, n12n27]) (by decide)) (runD V_n12r0.down c_n12w90.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n28, n12n29, n12n30, n12n31]) (by decide)) (ext_split (runD V_n12r0.down c_n12w97.down (by decide) (by decide)) (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n32, n12n33, n12n34, n12n35]) (by decide)))) (ext_split (runD V_n12r0.down c_n12w104.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n36, n12n37, n12n38, n12n39]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n40, n12n41, n12n42, n12n43]) (by decide))))) (ext_split (ext_split (runD V_n12r0.down c_n12w115.down (by decide) (by decide)) (ext_split (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n44, n12n45, n12n46, n12n47]) (by decide)) (runD V_n12r0.down c_n12w121.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n48, n12n49, n12n50, n12n51]) (by decide)) (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n52, n12n53, n12n54, n12n55]) (by decide))) (ext_split (runD V_n12r0.down c_n12w130.down (by decide) (by decide)) (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n56, n12n57, n12n58, n12n59]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n12r0.down c_n12w135.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n60, n12n61, n12n62, n12n63]) (by decide)) (runD V_n12r0.down c_n12w140.down (by decide) (by decide)))) (ext_split (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n64, n12n65, n12n66, n12n67]) (by decide)) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n68, n12n69, n12n70, n12n71]) (by decide)) (runD V_n12r0.down c_n12w149.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n72, n12n73, n12n74, n12n75]) (by decide)) (ext_split (runD V_n12r0.down c_n12w154.down (by decide) (by decide)) (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n76, n12n77, n12n78, n12n79]) (by decide)))) (ext_split (ext_split (runD V_n12r0.down c_n12w159.down (by decide) (by decide)) (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n80, n12n81, n12n82, n12n83]) (by decide))) (ext_split (runD V_n12r0.down c_n12w164.down (by decide) (by decide)) (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n84, n12n85, n12n86, n12n87]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n88, n12n89, n12n90, n12n91]) (by decide)) (ext_split (runD V_n12r0.down c_n12w173.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n92, n12n93, n12n94, n12n95]) (by decide)))) (ext_split (ext_split (runD V_n12r0.down c_n12w178.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n96, n12n97, n12n98, n12n99]) (by decide))) (ext_split (runD V_n12r0.down c_n12w183.down (by decide) (by decide)) (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n100, n12n101, n12n102, n12n103]) (by decide))))) (ext_split (ext_split (runD V_n12r0.down c_n12w188.down (by decide) (by decide)) (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n104, n12n105, n12n106, n12n107]) (by decide)) (runD V_n12r0.down c_n12w193.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n108, n12n109, n12n110, n12n111]) (by decide)) (runD V_n12r0.down c_n12w198.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n112, n12n113, n12n114, n12n115]) (by decide)) (runD V_n12r0.down c_n12w203.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n116, n12n117, n12n118, n12n119]) (by decide)) (ext_split (runD V_n12r0.down c_n12w208.down (by decide) (by decide)) (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n120, n12n121, n12n122, n12n123]) (by decide)))) (ext_split (runD V_n12r0.down c_n12w213.down (by decide) (by decide)) (ext_split (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n124, n12n125, n12n126, n12n127]) (by decide)) (runD V_n12r0.down c_n12w218.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n128, n12n129, n12n130, n12n131]) (by decide)) (ext_split (runD V_n12r0.down c_n12w223.down (by decide) (by decide)) (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n132, n12n133, n12n134, n12n135]) (by decide)))) (ext_split (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n136, n12n137, n12n138, n12n139]) (by decide)) (runD V_n12r0.down c_n12w232.down (by decide) (by decide))) (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n140, n12n141, n12n142, n12n143]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n144, n12n145, n12n146, n12n147]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n12r0.down c_n12w241.down (by decide) (by decide)) (ext_split (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n148, n12n149, n12n150, n12n151]) (by decide)) (runD V_n12r0.down c_n12w246.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n152, n12n153, n12n154, n12n155]) (by decide)) (runD V_n12r0.down c_n12w251.down (by decide) (by decide))) (ext_split (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n156, n12n157, n12n158, n12n159]) (by decide)) (runD V_n12r0.down c_n12w256.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 457) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n160, n12n161, n12n162, n12n163]) (by decide)) (ext_split (runD V_n12r0.down c_n12w261.down (by decide) (by decide)) (ext_peel (p := 461) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n164, n12n165, n12n166, n12n167]) (by decide)))) (ext_split (ext_split (ext_peel (p := 463) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n168, n12n169, n12n170, n12n171]) (by decide)) (runD V_n12r0.down c_n12w270.down (by decide) (by decide))) (ext_split (ext_peel (p := 467) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n172, n12n173, n12n174, n12n175]) (by decide)) (runD V_n12r0.down c_n12w275.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n176, n12n177, n12n178, n12n179]) (by decide)) (ext_split (runD V_n12r0.down c_n12w280.down (by decide) (by decide)) (ext_peel (p := 487) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n180, n12n181, n12n182, n12n183]) (by decide)))) (ext_split (runD V_n12r0.down c_n12w285.down (by decide) (by decide)) (ext_split (ext_peel (p := 491) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n184, n12n185, n12n186, n12n187]) (by decide)) (runD V_n12r0.down c_n12w290.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 499) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n188, n12n189, n12n190, n12n191]) (by decide)) (ext_split (runD V_n12r0.down c_n12w295.down (by decide) (by decide)) (ext_peel (p := 503) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n192, n12n193, n12n194]) (by decide)))) (ext_split (ext_split (runD V_n12r0.down c_n12w299.down (by decide) (by decide)) (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n195, n12n196, n12n197]) (by decide))) (ext_split (runD V_n12r0.down c_n12w303.down (by decide) (by decide)) (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n198, n12n199, n12n200]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n201, n12n202, n12n203]) (by decide)) (ext_split (runD V_n12r0.down c_n12w310.down (by decide) (by decide)) (runD V_n12r0.down c_n12w311.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r0.down c_n12w312.down (by decide) (by decide)) (runD V_n12r0.down c_n12w313.down (by decide) (by decide))) (ext_split (runD V_n12r0.down c_n12w314.down (by decide) (by decide)) (runD V_n12r0.down c_n12w315.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n12r0.down c_n12w316.down (by decide) (by decide)) (ext_split (runD V_n12r0.down c_n12w317.down (by decide) (by decide)) (runD V_n12r0.down c_n12w318.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r0.down c_n12w319.down (by decide) (by decide)) (runD V_n12r0.down c_n12w320.down (by decide) (by decide))) (ext_split (runD V_n12r0.down c_n12w321.down (by decide) (by decide)) (runD V_n12r0.down c_n12w322.down (by decide) (by decide)))))))))

private def F_n12r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1)]
private def I_n12r205 : List (ℕ × ℕ) := [(0, 1), (3, 80034), (80036, 80037), (80955, 80956), (80958, 160989), (160991, 160992)]
private def V_n12r205 : PLift (RootOK F_n12r205 I_n12r205 = true) := ⟨by decide +kernel⟩
private def c_n12w323 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 259 263 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (263, 1)]
private def I_n12r206 : List (ℕ × ℕ) := [(0, 1), (3, 21210720), (21210722, 21210723), (21291165, 21291166), (21291168, 42501885), (42501887, 42501888)]
private def V_n12r206 : PLift (RootOK F_n12r206 I_n12r206 = true) := ⟨by decide +kernel⟩
private def c_n12w324 : PLift ((go 2 F_n12r206 (pp F_n12r206) (ps F_n12r206) 265 0 I_n12r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n205 : Ext F_n12r206 265 0 2 :=
  (runD V_n12r206.down c_n12w324.down (by decide) (by decide))

private def F_n12r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (263, 2)]
private def I_n12r207 : List (ℕ × ℕ) := [(0, 1), (3, 5578581138), (5578581140, 5578581141), (5599576395, 5599576396), (5599576398, 11178157533), (11178157535, 11178157536)]
private def V_n12r207 : PLift (RootOK F_n12r207 I_n12r207 = true) := ⟨by decide +kernel⟩
private def c_n12w325 : PLift ((go 2 F_n12r207 (pp F_n12r207) (ps F_n12r207) 265 0 I_n12r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n206 : Ext F_n12r207 265 0 2 :=
  (runD V_n12r207.down c_n12w325.down (by decide) (by decide))

private def F_n12r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (263, 3)]
private def I_n12r208 : List (ℕ × ℕ) := [(0, 1), (3, 1467167001072), (1467167001074, 1467167001075), (1472688591885, 1472688591886), (1472688591888, 2939855592957), (2939855592959, 2939855592960)]
private def V_n12r208 : PLift (RootOK F_n12r208 I_n12r208 = true) := ⟨by decide +kernel⟩
private def c_n12w326 : PLift ((go 2 F_n12r208 (pp F_n12r208) (ps F_n12r208) 265 0 I_n12r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n207 : Ext F_n12r208 265 0 2 :=
  (runD V_n12r208.down c_n12w326.down (by decide) (by decide))

private def F_n12r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (263, 4)]
private def I_n12r209 : List (ℕ × ℕ) := [(0, 1), (3, 385864921443714), (385864921443716, 385864921443717), (387317099665755, 387317099665756), (387317099665758, 773182021109469), (773182021109471, 773182021109472)]
private def V_n12r209 : PLift (RootOK F_n12r209 I_n12r209 = true) := ⟨by decide +kernel⟩
private def c_n12w327 : PLift ((go 2 F_n12r209 (pp F_n12r209) (ps F_n12r209) 265 0 I_n12r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n208 : Ext F_n12r209 265 0 2 :=
  (runD V_n12r209.down c_n12w327.down (by decide) (by decide))

private def c_n12w328 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 265 269 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (269, 1)]
private def I_n12r210 : List (ℕ × ℕ) := [(0, 1), (3, 21690942), (21690944, 21690945), (21776895, 21776896), (21776898, 43467837), (43467839, 43467840)]
private def V_n12r210 : PLift (RootOK F_n12r210 I_n12r210 = true) := ⟨by decide +kernel⟩
private def c_n12w329 : PLift ((go 2 F_n12r210 (pp F_n12r210) (ps F_n12r210) 271 0 I_n12r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n209 : Ext F_n12r210 271 0 2 :=
  (runD V_n12r210.down c_n12w329.down (by decide) (by decide))

private def F_n12r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (269, 2)]
private def I_n12r211 : List (ℕ × ℕ) := [(0, 1), (3, 5835025194), (5835025196, 5835025197), (5857984755, 5857984756), (5857984758, 11693009949), (11693009951, 11693009952)]
private def V_n12r211 : PLift (RootOK F_n12r211 I_n12r211 = true) := ⟨by decide +kernel⟩
private def c_n12w330 : PLift ((go 2 F_n12r211 (pp F_n12r211) (ps F_n12r211) 271 0 I_n12r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n210 : Ext F_n12r211 271 0 2 :=
  (runD V_n12r211.down c_n12w330.down (by decide) (by decide))

private def F_n12r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (269, 3)]
private def I_n12r212 : List (ℕ × ℕ) := [(0, 1), (3, 1569621938982), (1569621938984, 1569621938985), (1575797899095, 1575797899096), (1575797899098, 3145419838077), (3145419838079, 3145419838080)]
private def V_n12r212 : PLift (RootOK F_n12r212 I_n12r212 = true) := ⟨by decide +kernel⟩
private def c_n12w331 : PLift ((go 2 F_n12r212 (pp F_n12r212) (ps F_n12r212) 271 0 I_n12r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n211 : Ext F_n12r212 271 0 2 :=
  (runD V_n12r212.down c_n12w331.down (by decide) (by decide))

private def F_n12r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (269, 4)]
private def I_n12r213 : List (ℕ × ℕ) := [(0, 1), (3, 422228301747954), (422228301747956, 422228301747957), (423889634856555, 423889634856556), (423889634856558, 846117936604509), (846117936604511, 846117936604512)]
private def V_n12r213 : PLift (RootOK F_n12r213 I_n12r213 = true) := ⟨by decide +kernel⟩
private def c_n12w332 : PLift ((go 2 F_n12r213 (pp F_n12r213) (ps F_n12r213) 271 0 I_n12r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n212 : Ext F_n12r213 271 0 2 :=
  (runD V_n12r213.down c_n12w332.down (by decide) (by decide))

private def F_n12r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (271, 1)]
private def I_n12r214 : List (ℕ × ℕ) := [(0, 1), (3, 21851016), (21851018, 21851019), (21938805, 21938806), (21938808, 43789821), (43789823, 43789824)]
private def V_n12r214 : PLift (RootOK F_n12r214 I_n12r214 = true) := ⟨by decide +kernel⟩
private def c_n12w333 : PLift ((go 2 F_n12r214 (pp F_n12r214) (ps F_n12r214) 273 0 I_n12r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n213 : Ext F_n12r214 273 0 2 :=
  (runD V_n12r214.down c_n12w333.down (by decide) (by decide))

private def F_n12r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (271, 2)]
private def I_n12r215 : List (ℕ × ℕ) := [(0, 1), (3, 5921787138), (5921787140, 5921787141), (5945416155, 5945416156), (5945416158, 11867203293), (11867203295, 11867203296)]
private def V_n12r215 : PLift (RootOK F_n12r215 I_n12r215 = true) := ⟨by decide +kernel⟩
private def c_n12w334 : PLift ((go 2 F_n12r215 (pp F_n12r215) (ps F_n12r215) 273 0 I_n12r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n214 : Ext F_n12r215 273 0 2 :=
  (runD V_n12r215.down c_n12w334.down (by decide) (by decide))

private def F_n12r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (271, 3)]
private def I_n12r216 : List (ℕ × ℕ) := [(0, 1), (3, 1604804476200), (1604804476202, 1604804476203), (1611207778005, 1611207778006), (1611207778008, 3216012254205), (3216012254207, 3216012254208)]
private def V_n12r216 : PLift (RootOK F_n12r216 I_n12r216 = true) := ⟨by decide +kernel⟩
private def c_n12w335 : PLift ((go 2 F_n12r216 (pp F_n12r216) (ps F_n12r216) 273 0 I_n12r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n215 : Ext F_n12r216 273 0 2 :=
  (runD V_n12r216.down c_n12w335.down (by decide) (by decide))

private def F_n12r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (271, 4)]
private def I_n12r217 : List (ℕ × ℕ) := [(0, 1), (3, 434902013212002), (434902013212004, 434902013212005), (436637307839355, 436637307839356), (436637307839358, 871539321051357), (871539321051359, 871539321051360)]
private def V_n12r217 : PLift (RootOK F_n12r217 I_n12r217 = true) := ⟨by decide +kernel⟩
private def c_n12w336 : PLift ((go 2 F_n12r217 (pp F_n12r217) (ps F_n12r217) 273 0 I_n12r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n216 : Ext F_n12r217 273 0 2 :=
  (runD V_n12r217.down c_n12w336.down (by decide) (by decide))

private def c_n12w337 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 273 277 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (277, 1)]
private def I_n12r218 : List (ℕ × ℕ) := [(0, 1), (3, 22331238), (22331240, 22331241), (22424535, 22424536), (22424538, 44755773), (44755775, 44755776)]
private def V_n12r218 : PLift (RootOK F_n12r218 I_n12r218 = true) := ⟨by decide +kernel⟩
private def c_n12w338 : PLift ((go 2 F_n12r218 (pp F_n12r218) (ps F_n12r218) 279 0 I_n12r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n217 : Ext F_n12r218 279 0 2 :=
  (runD V_n12r218.down c_n12w338.down (by decide) (by decide))

private def F_n12r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (277, 2)]
private def I_n12r219 : List (ℕ × ℕ) := [(0, 1), (3, 6185914746), (6185914748, 6185914749), (6211596195, 6211596196), (6211596198, 12397510941), (12397510943, 12397510944)]
private def V_n12r219 : PLift (RootOK F_n12r219 I_n12r219 = true) := ⟨by decide +kernel⟩
private def c_n12w339 : PLift ((go 2 F_n12r219 (pp F_n12r219) (ps F_n12r219) 279 0 I_n12r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n218 : Ext F_n12r219 279 0 2 :=
  (runD V_n12r219.down c_n12w339.down (by decide) (by decide))

private def F_n12r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (277, 3)]
private def I_n12r220 : List (ℕ × ℕ) := [(0, 1), (3, 1713498546462), (1713498546464, 1713498546465), (1720612146015, 1720612146016), (1720612146018, 3434110692477), (3434110692479, 3434110692480)]
private def V_n12r220 : PLift (RootOK F_n12r220 I_n12r220 = true) := ⟨by decide +kernel⟩
private def c_n12w340 : PLift ((go 2 F_n12r220 (pp F_n12r220) (ps F_n12r220) 279 0 I_n12r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n219 : Ext F_n12r220 279 0 2 :=
  (runD V_n12r220.down c_n12w340.down (by decide) (by decide))

private def F_n12r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (277, 4)]
private def I_n12r221 : List (ℕ × ℕ) := [(0, 1), (3, 474639097531794), (474639097531796, 474639097531797), (476609564446155, 476609564446156), (476609564446158, 951248661977949), (951248661977951, 951248661977952)]
private def V_n12r221 : PLift (RootOK F_n12r221 I_n12r221 = true) := ⟨by decide +kernel⟩
private def c_n12w341 : PLift ((go 2 F_n12r221 (pp F_n12r221) (ps F_n12r221) 279 0 I_n12r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n220 : Ext F_n12r221 279 0 2 :=
  (runD V_n12r221.down c_n12w341.down (by decide) (by decide))

private def c_n12w342 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 279 281 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (281, 1)]
private def I_n12r222 : List (ℕ × ℕ) := [(0, 1), (3, 22651386), (22651388, 22651389), (22748355, 22748356), (22748358, 45399741), (45399743, 45399744)]
private def V_n12r222 : PLift (RootOK F_n12r222 I_n12r222 = true) := ⟨by decide +kernel⟩
private def c_n12w343 : PLift ((go 2 F_n12r222 (pp F_n12r222) (ps F_n12r222) 283 0 I_n12r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n221 : Ext F_n12r222 283 0 2 :=
  (runD V_n12r222.down c_n12w343.down (by decide) (by decide))

private def F_n12r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (281, 2)]
private def I_n12r223 : List (ℕ × ℕ) := [(0, 1), (3, 6365201298), (6365201300, 6365201301), (6392287755, 6392287756), (6392287758, 12757489053), (12757489055, 12757489056)]
private def V_n12r223 : PLift (RootOK F_n12r223 I_n12r223 = true) := ⟨by decide +kernel⟩
private def c_n12w344 : PLift ((go 2 F_n12r223 (pp F_n12r223) (ps F_n12r223) 283 0 I_n12r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n222 : Ext F_n12r223 283 0 2 :=
  (runD V_n12r223.down c_n12w344.down (by decide) (by decide))

private def F_n12r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (281, 3)]
private def I_n12r224 : List (ℕ × ℕ) := [(0, 1), (3, 1788621726570), (1788621726572, 1788621726573), (1796232859155, 1796232859156), (1796232859158, 3584854585725), (3584854585727, 3584854585728)]
private def V_n12r224 : PLift (RootOK F_n12r224 I_n12r224 = true) := ⟨by decide +kernel⟩
private def c_n12w345 : PLift ((go 2 F_n12r224 (pp F_n12r224) (ps F_n12r224) 283 0 I_n12r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n223 : Ext F_n12r224 283 0 2 :=
  (runD V_n12r224.down c_n12w345.down (by decide) (by decide))

private def F_n12r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (281, 4)]
private def I_n12r225 : List (ℕ × ℕ) := [(0, 1), (3, 502602705328002), (502602705328004, 502602705328005), (504741433422555, 504741433422556), (504741433422558, 1007344138750557), (1007344138750559, 1007344138750560)]
private def V_n12r225 : PLift (RootOK F_n12r225 I_n12r225 = true) := ⟨by decide +kernel⟩
private def c_n12w346 : PLift ((go 2 F_n12r225 (pp F_n12r225) (ps F_n12r225) 283 0 I_n12r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n224 : Ext F_n12r225 283 0 2 :=
  (runD V_n12r225.down c_n12w346.down (by decide) (by decide))

private def F_n12r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (283, 1)]
private def I_n12r226 : List (ℕ × ℕ) := [(0, 1), (3, 22811460), (22811462, 22811463), (22910265, 22910266), (22910268, 45721725), (45721727, 45721728)]
private def V_n12r226 : PLift (RootOK F_n12r226 I_n12r226 = true) := ⟨by decide +kernel⟩
private def c_n12w347 : PLift ((go 2 F_n12r226 (pp F_n12r226) (ps F_n12r226) 285 0 I_n12r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n225 : Ext F_n12r226 285 0 2 :=
  (runD V_n12r226.down c_n12w347.down (by decide) (by decide))

private def F_n12r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (283, 2)]
private def I_n12r227 : List (ℕ × ℕ) := [(0, 1), (3, 6455805018), (6455805020, 6455805021), (6483604995, 6483604996), (6483604998, 12939410013), (12939410015, 12939410016)]
private def V_n12r227 : PLift (RootOK F_n12r227 I_n12r227 = true) := ⟨by decide +kernel⟩
private def c_n12w348 : PLift ((go 2 F_n12r227 (pp F_n12r227) (ps F_n12r227) 285 0 I_n12r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n226 : Ext F_n12r227 285 0 2 :=
  (runD V_n12r227.down c_n12w348.down (by decide) (by decide))

private def F_n12r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (283, 3)]
private def I_n12r228 : List (ℕ × ℕ) := [(0, 1), (3, 1826992981932), (1826992981934, 1826992981935), (1834860213585, 1834860213586), (1834860213588, 3661853195517), (3661853195519, 3661853195520)]
private def V_n12r228 : PLift (RootOK F_n12r228 I_n12r228 = true) := ⟨by decide +kernel⟩
private def c_n12w349 : PLift ((go 2 F_n12r228 (pp F_n12r228) (ps F_n12r228) 285 0 I_n12r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n227 : Ext F_n12r228 285 0 2 :=
  (runD V_n12r228.down c_n12w349.down (by decide) (by decide))

private def F_n12r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (283, 4)]
private def I_n12r229 : List (ℕ × ℕ) := [(0, 1), (3, 517039014048594), (517039014048596, 517039014048597), (519265440444555, 519265440444556), (519265440444558, 1036304454493149), (1036304454493151, 1036304454493152)]
private def V_n12r229 : PLift (RootOK F_n12r229 I_n12r229 = true) := ⟨by decide +kernel⟩
private def c_n12w350 : PLift ((go 2 F_n12r229 (pp F_n12r229) (ps F_n12r229) 285 0 I_n12r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n228 : Ext F_n12r229 285 0 2 :=
  (runD V_n12r229.down c_n12w350.down (by decide) (by decide))

private def c_n12w351 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 285 293 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (293, 1)]
private def I_n12r230 : List (ℕ × ℕ) := [(0, 1), (3, 23611830), (23611832, 23611833), (23719815, 23719816), (23719818, 47331645), (47331647, 47331648)]
private def V_n12r230 : PLift (RootOK F_n12r230 I_n12r230 = true) := ⟨by decide +kernel⟩
private def c_n12w352 : PLift ((go 2 F_n12r230 (pp F_n12r230) (ps F_n12r230) 295 0 I_n12r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n229 : Ext F_n12r230 295 0 2 :=
  (runD V_n12r230.down c_n12w352.down (by decide) (by decide))

private def F_n12r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (293, 2)]
private def I_n12r231 : List (ℕ × ℕ) := [(0, 1), (3, 6918428058), (6918428060, 6918428061), (6949905795, 6949905796), (6949905798, 13868333853), (13868333855, 13868333856)]
private def V_n12r231 : PLift (RootOK F_n12r231 I_n12r231 = true) := ⟨by decide +kernel⟩
private def c_n12w353 : PLift ((go 2 F_n12r231 (pp F_n12r231) (ps F_n12r231) 295 0 I_n12r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n230 : Ext F_n12r231 295 0 2 :=
  (runD V_n12r231.down c_n12w353.down (by decide) (by decide))

private def F_n12r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (293, 3)]
private def I_n12r232 : List (ℕ × ℕ) := [(0, 1), (3, 2027099582862), (2027099582864, 2027099582865), (2036322397935, 2036322397936), (2036322397938, 4063421980797), (4063421980799, 4063421980800)]
private def V_n12r232 : PLift (RootOK F_n12r232 I_n12r232 = true) := ⟨by decide +kernel⟩
private def c_n12w354 : PLift ((go 2 F_n12r232 (pp F_n12r232) (ps F_n12r232) 295 0 I_n12r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n231 : Ext F_n12r232 295 0 2 :=
  (runD V_n12r232.down c_n12w354.down (by decide) (by decide))

private def F_n12r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (293, 4)]
private def I_n12r233 : List (ℕ × ℕ) := [(0, 1), (3, 593940177940434), (593940177940436, 593940177940437), (596642462594955, 596642462594956), (596642462594958, 1190582640535389), (1190582640535391, 1190582640535392)]
private def V_n12r233 : PLift (RootOK F_n12r233 I_n12r233 = true) := ⟨by decide +kernel⟩
private def c_n12w355 : PLift ((go 2 F_n12r233 (pp F_n12r233) (ps F_n12r233) 295 0 I_n12r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n232 : Ext F_n12r233 295 0 2 :=
  (runD V_n12r233.down c_n12w355.down (by decide) (by decide))

private def c_n12w356 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 295 307 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (307, 1)]
private def I_n12r234 : List (ℕ × ℕ) := [(0, 1), (3, 24732348), (24732350, 24732351), (24853185, 24853186), (24853188, 49585533), (49585535, 49585536)]
private def V_n12r234 : PLift (RootOK F_n12r234 I_n12r234 = true) := ⟨by decide +kernel⟩
private def c_n12w357 : PLift ((go 2 F_n12r234 (pp F_n12r234) (ps F_n12r234) 309 0 I_n12r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n233 : Ext F_n12r234 309 0 2 :=
  (runD V_n12r234.down c_n12w357.down (by decide) (by decide))

private def F_n12r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (307, 2)]
private def I_n12r235 : List (ℕ × ℕ) := [(0, 1), (3, 7592992746), (7592992748, 7592992749), (7629927795, 7629927796), (7629927798, 15222920541), (15222920543, 15222920544)]
private def V_n12r235 : PLift (RootOK F_n12r235 I_n12r235 = true) := ⟨by decide +kernel⟩
private def c_n12w358 : PLift ((go 2 F_n12r235 (pp F_n12r235) (ps F_n12r235) 309 0 I_n12r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n234 : Ext F_n12r235 309 0 2 :=
  (runD V_n12r235.down c_n12w358.down (by decide) (by decide))

private def F_n12r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (307, 3)]
private def I_n12r236 : List (ℕ × ℕ) := [(0, 1), (3, 2331048934932), (2331048934934, 2331048934935), (2342387833065, 2342387833066), (2342387833068, 4673436767997), (4673436767999, 4673436768000)]
private def V_n12r236 : PLift (RootOK F_n12r236 I_n12r236 = true) := ⟨by decide +kernel⟩
private def c_n12w359 : PLift ((go 2 F_n12r236 (pp F_n12r236) (ps F_n12r236) 309 0 I_n12r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n235 : Ext F_n12r236 309 0 2 :=
  (runD V_n12r236.down c_n12w359.down (by decide) (by decide))

private def F_n12r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (307, 4)]
private def I_n12r237 : List (ℕ × ℕ) := [(0, 1), (3, 715632023186034), (715632023186036, 715632023186037), (719113064750955, 719113064750956), (719113064750958, 1434745087936989), (1434745087936991, 1434745087936992)]
private def V_n12r237 : PLift (RootOK F_n12r237 I_n12r237 = true) := ⟨by decide +kernel⟩
private def c_n12w360 : PLift ((go 2 F_n12r237 (pp F_n12r237) (ps F_n12r237) 309 0 I_n12r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n236 : Ext F_n12r237 309 0 2 :=
  (runD V_n12r237.down c_n12w360.down (by decide) (by decide))

private def c_n12w361 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 309 311 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (311, 1)]
private def I_n12r238 : List (ℕ × ℕ) := [(0, 1), (3, 25052496), (25052498, 25052499), (25177005, 25177006), (25177008, 50229501), (50229503, 50229504)]
private def V_n12r238 : PLift (RootOK F_n12r238 I_n12r238 = true) := ⟨by decide +kernel⟩
private def c_n12w362 : PLift ((go 2 F_n12r238 (pp F_n12r238) (ps F_n12r238) 313 0 I_n12r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n237 : Ext F_n12r238 313 0 2 :=
  (runD V_n12r238.down c_n12w362.down (by decide) (by decide))

private def F_n12r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (311, 2)]
private def I_n12r239 : List (ℕ × ℕ) := [(0, 1), (3, 7791488178), (7791488180, 7791488181), (7830048555, 7830048556), (7830048558, 15621536733), (15621536735, 15621536736)]
private def V_n12r239 : PLift (RootOK F_n12r239 I_n12r239 = true) := ⟨by decide +kernel⟩
private def c_n12w363 : PLift ((go 2 F_n12r239 (pp F_n12r239) (ps F_n12r239) 313 0 I_n12r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n238 : Ext F_n12r239 313 0 2 :=
  (runD V_n12r239.down c_n12w363.down (by decide) (by decide))

private def F_n12r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (311, 3)]
private def I_n12r240 : List (ℕ × ℕ) := [(0, 1), (3, 2423152985280), (2423152985282, 2423152985283), (2435145100605, 2435145100606), (2435145100608, 4858298085885), (4858298085887, 4858298085888)]
private def V_n12r240 : PLift (RootOK F_n12r240 I_n12r240 = true) := ⟨by decide +kernel⟩
private def c_n12w364 : PLift ((go 2 F_n12r240 (pp F_n12r240) (ps F_n12r240) 313 0 I_n12r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n239 : Ext F_n12r240 313 0 2 :=
  (runD V_n12r240.down c_n12w364.down (by decide) (by decide))

private def F_n12r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (311, 4)]
private def I_n12r241 : List (ℕ × ℕ) := [(0, 1), (3, 753600578584002), (753600578584004, 753600578584005), (757330126288155, 757330126288156), (757330126288158, 1510930704872157), (1510930704872159, 1510930704872160)]
private def V_n12r241 : PLift (RootOK F_n12r241 I_n12r241 = true) := ⟨by decide +kernel⟩
private def c_n12w365 : PLift ((go 2 F_n12r241 (pp F_n12r241) (ps F_n12r241) 313 0 I_n12r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n240 : Ext F_n12r241 313 0 2 :=
  (runD V_n12r241.down c_n12w365.down (by decide) (by decide))

private def F_n12r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (313, 1)]
private def I_n12r242 : List (ℕ × ℕ) := [(0, 1), (3, 25212570), (25212572, 25212573), (25338915, 25338916), (25338918, 50551485), (50551487, 50551488)]
private def V_n12r242 : PLift (RootOK F_n12r242 I_n12r242 = true) := ⟨by decide +kernel⟩
private def c_n12w366 : PLift ((go 2 F_n12r242 (pp F_n12r242) (ps F_n12r242) 315 0 I_n12r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n241 : Ext F_n12r242 315 0 2 :=
  (runD V_n12r242.down c_n12w366.down (by decide) (by decide))

private def F_n12r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (313, 2)]
private def I_n12r243 : List (ℕ × ℕ) := [(0, 1), (3, 7891696338), (7891696340, 7891696341), (7931080395, 7931080396), (7931080398, 15822776733), (15822776735, 15822776736)]
private def V_n12r243 : PLift (RootOK F_n12r243 I_n12r243 = true) := ⟨by decide +kernel⟩
private def c_n12w367 : PLift ((go 2 F_n12r243 (pp F_n12r243) (ps F_n12r243) 315 0 I_n12r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n242 : Ext F_n12r243 315 0 2 :=
  (runD V_n12r243.down c_n12w367.down (by decide) (by decide))

private def F_n12r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (313, 3)]
private def I_n12r244 : List (ℕ × ℕ) := [(0, 1), (3, 2470101115722), (2470101115724, 2470101115725), (2482428163635, 2482428163636), (2482428163638, 4952529279357), (4952529279359, 4952529279360)]
private def V_n12r244 : PLift (RootOK F_n12r244 I_n12r244 = true) := ⟨by decide +kernel⟩
private def c_n12w368 : PLift ((go 2 F_n12r244 (pp F_n12r244) (ps F_n12r244) 315 0 I_n12r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n243 : Ext F_n12r244 315 0 2 :=
  (runD V_n12r244.down c_n12w368.down (by decide) (by decide))

private def F_n12r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (313, 4)]
private def I_n12r245 : List (ℕ × ℕ) := [(0, 1), (3, 773141649382914), (773141649382916, 773141649382917), (777000015217755, 777000015217756), (777000015217758, 1550141664600669), (1550141664600671, 1550141664600672)]
private def V_n12r245 : PLift (RootOK F_n12r245 I_n12r245 = true) := ⟨by decide +kernel⟩
private def c_n12w369 : PLift ((go 2 F_n12r245 (pp F_n12r245) (ps F_n12r245) 315 0 I_n12r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n244 : Ext F_n12r245 315 0 2 :=
  (runD V_n12r245.down c_n12w369.down (by decide) (by decide))

private def c_n12w370 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 315 317 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (317, 1)]
private def I_n12r246 : List (ℕ × ℕ) := [(0, 1), (3, 25532718), (25532720, 25532721), (25662735, 25662736), (25662738, 51195453), (51195455, 51195456)]
private def V_n12r246 : PLift (RootOK F_n12r246 I_n12r246 = true) := ⟨by decide +kernel⟩
private def c_n12w371 : PLift ((go 2 F_n12r246 (pp F_n12r246) (ps F_n12r246) 319 0 I_n12r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n245 : Ext F_n12r246 319 0 2 :=
  (runD V_n12r246.down c_n12w371.down (by decide) (by decide))

private def F_n12r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (317, 2)]
private def I_n12r247 : List (ℕ × ℕ) := [(0, 1), (3, 8094033546), (8094033548, 8094033549), (8135086995, 8135086996), (8135086998, 16229120541), (16229120543, 16229120544)]
private def V_n12r247 : PLift (RootOK F_n12r247 I_n12r247 = true) := ⟨by decide +kernel⟩
private def c_n12w372 : PLift ((go 2 F_n12r247 (pp F_n12r247) (ps F_n12r247) 319 0 I_n12r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n246 : Ext F_n12r247 319 0 2 :=
  (runD V_n12r247.down c_n12w372.down (by decide) (by decide))

private def F_n12r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (317, 3)]
private def I_n12r248 : List (ℕ × ℕ) := [(0, 1), (3, 2565808796022), (2565808796024, 2565808796025), (2578822577415, 2578822577416), (2578822577418, 5144631373437), (5144631373439, 5144631373440)]
private def V_n12r248 : PLift (RootOK F_n12r248 I_n12r248 = true) := ⟨by decide +kernel⟩
private def c_n12w373 : PLift ((go 2 F_n12r248 (pp F_n12r248) (ps F_n12r248) 319 0 I_n12r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n247 : Ext F_n12r248 319 0 2 :=
  (runD V_n12r248.down c_n12w373.down (by decide) (by decide))

private def F_n12r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (317, 4)]
private def I_n12r249 : List (ℕ × ℕ) := [(0, 1), (3, 813361388500914), (813361388500916, 813361388500917), (817486757040555, 817486757040556), (817486757040558, 1630848145541469), (1630848145541471, 1630848145541472)]
private def V_n12r249 : PLift (RootOK F_n12r249 I_n12r249 = true) := ⟨by decide +kernel⟩
private def c_n12w374 : PLift ((go 2 F_n12r249 (pp F_n12r249) (ps F_n12r249) 319 0 I_n12r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n248 : Ext F_n12r249 319 0 2 :=
  (runD V_n12r249.down c_n12w374.down (by decide) (by decide))

private def c_n12w375 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 319 331 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (331, 1)]
private def I_n12r250 : List (ℕ × ℕ) := [(0, 1), (3, 26653236), (26653238, 26653239), (26796105, 26796106), (26796108, 53449341), (53449343, 53449344)]
private def V_n12r250 : PLift (RootOK F_n12r250 I_n12r250 = true) := ⟨by decide +kernel⟩
private def c_n12w376 : PLift ((go 2 F_n12r250 (pp F_n12r250) (ps F_n12r250) 333 0 I_n12r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n249 : Ext F_n12r250 333 0 2 :=
  (runD V_n12r250.down c_n12w376.down (by decide) (by decide))

private def F_n12r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (331, 2)]
private def I_n12r251 : List (ℕ × ℕ) := [(0, 1), (3, 8822383098), (8822383100, 8822383101), (8869510755, 8869510756), (8869510758, 17691893853), (17691893855, 17691893856)]
private def V_n12r251 : PLift (RootOK F_n12r251 I_n12r251 = true) := ⟨by decide +kernel⟩
private def c_n12w377 : PLift ((go 2 F_n12r251 (pp F_n12r251) (ps F_n12r251) 333 0 I_n12r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n250 : Ext F_n12r251 333 0 2 :=
  (runD V_n12r251.down c_n12w377.down (by decide) (by decide))

private def F_n12r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (331, 3)]
private def I_n12r252 : List (ℕ × ℕ) := [(0, 1), (3, 2920208967420), (2920208967422, 2920208967423), (2935808059905, 2935808059906), (2935808059908, 5856017027325), (5856017027327, 5856017027328)]
private def V_n12r252 : PLift (RootOK F_n12r252 I_n12r252 = true) := ⟨by decide +kernel⟩
private def c_n12w378 : PLift ((go 2 F_n12r252 (pp F_n12r252) (ps F_n12r252) 333 0 I_n12r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n251 : Ext F_n12r252 333 0 2 :=
  (runD V_n12r252.down c_n12w378.down (by decide) (by decide))

private def F_n12r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (331, 4)]
private def I_n12r253 : List (ℕ × ℕ) := [(0, 1), (3, 966589168378002), (966589168378004, 966589168378005), (971752467828555, 971752467828556), (971752467828558, 1938341636206557), (1938341636206559, 1938341636206560)]
private def V_n12r253 : PLift (RootOK F_n12r253 I_n12r253 = true) := ⟨by decide +kernel⟩
private def c_n12w379 : PLift ((go 2 F_n12r253 (pp F_n12r253) (ps F_n12r253) 333 0 I_n12r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n252 : Ext F_n12r253 333 0 2 :=
  (runD V_n12r253.down c_n12w379.down (by decide) (by decide))

private def c_n12w380 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 333 337 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (337, 1)]
private def I_n12r254 : List (ℕ × ℕ) := [(0, 1), (3, 27133458), (27133460, 27133461), (27281835, 27281836), (27281838, 54415293), (54415295, 54415296)]
private def V_n12r254 : PLift (RootOK F_n12r254 I_n12r254 = true) := ⟨by decide +kernel⟩
private def c_n12w381 : PLift ((go 2 F_n12r254 (pp F_n12r254) (ps F_n12r254) 339 0 I_n12r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n253 : Ext F_n12r254 339 0 2 :=
  (runD V_n12r254.down c_n12w381.down (by decide) (by decide))

private def F_n12r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (337, 2)]
private def I_n12r255 : List (ℕ × ℕ) := [(0, 1), (3, 9144137346), (9144137348, 9144137349), (9193978395, 9193978396), (9193978398, 18338115741), (18338115743, 18338115744)]
private def V_n12r255 : PLift (RootOK F_n12r255 I_n12r255 = true) := ⟨by decide +kernel⟩
private def c_n12w382 : PLift ((go 2 F_n12r255 (pp F_n12r255) (ps F_n12r255) 339 0 I_n12r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n254 : Ext F_n12r255 339 0 2 :=
  (runD V_n12r255.down c_n12w382.down (by decide) (by decide))

private def F_n12r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (337, 3)]
private def I_n12r256 : List (ℕ × ℕ) := [(0, 1), (3, 3081574447602), (3081574447604, 3081574447605), (3098370719115, 3098370719116), (3098370719118, 6179945166717), (6179945166719, 6179945166720)]
private def V_n12r256 : PLift (RootOK F_n12r256 I_n12r256 = true) := ⟨by decide +kernel⟩
private def c_n12w383 : PLift ((go 2 F_n12r256 (pp F_n12r256) (ps F_n12r256) 339 0 I_n12r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n255 : Ext F_n12r256 339 0 2 :=
  (runD V_n12r256.down c_n12w383.down (by decide) (by decide))

private def F_n12r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (337, 4)]
private def I_n12r257 : List (ℕ × ℕ) := [(0, 1), (3, 1038490589003874), (1038490589003876, 1038490589003877), (1044150932341755, 1044150932341756), (1044150932341758, 2082641521345629), (2082641521345631, 2082641521345632)]
private def V_n12r257 : PLift (RootOK F_n12r257 I_n12r257 = true) := ⟨by decide +kernel⟩
private def c_n12w384 : PLift ((go 2 F_n12r257 (pp F_n12r257) (ps F_n12r257) 339 0 I_n12r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n256 : Ext F_n12r257 339 0 2 :=
  (runD V_n12r257.down c_n12w384.down (by decide) (by decide))

private def c_n12w385 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 339 347 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (347, 1)]
private def I_n12r258 : List (ℕ × ℕ) := [(0, 1), (3, 27933828), (27933830, 27933831), (28091385, 28091386), (28091388, 56025213), (56025215, 56025216)]
private def V_n12r258 : PLift (RootOK F_n12r258 I_n12r258 = true) := ⟨by decide +kernel⟩
private def c_n12w386 : PLift ((go 2 F_n12r258 (pp F_n12r258) (ps F_n12r258) 349 0 I_n12r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n257 : Ext F_n12r258 349 0 2 :=
  (runD V_n12r258.down c_n12w386.down (by decide) (by decide))

private def F_n12r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (347, 2)]
private def I_n12r259 : List (ℕ × ℕ) := [(0, 1), (3, 9693200346), (9693200348, 9693200349), (9747710595, 9747710596), (9747710598, 19440910941), (19440910943, 19440910944)]
private def V_n12r259 : PLift (RootOK F_n12r259 I_n12r259 = true) := ⟨by decide +kernel⟩
private def c_n12w387 : PLift ((go 2 F_n12r259 (pp F_n12r259) (ps F_n12r259) 349 0 I_n12r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n258 : Ext F_n12r259 349 0 2 :=
  (runD V_n12r259.down c_n12w387.down (by decide) (by decide))

private def F_n12r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (347, 3)]
private def I_n12r260 : List (ℕ × ℕ) := [(0, 1), (3, 3363540682092), (3363540682094, 3363540682095), (3382455576465, 3382455576466), (3382455576468, 6745996258557), (6745996258559, 6745996258560)]
private def V_n12r260 : PLift (RootOK F_n12r260 I_n12r260 = true) := ⟨by decide +kernel⟩
private def c_n12w388 : PLift ((go 2 F_n12r260 (pp F_n12r260) (ps F_n12r260) 349 0 I_n12r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n259 : Ext F_n12r260 349 0 2 :=
  (runD V_n12r260.down c_n12w388.down (by decide) (by decide))

private def F_n12r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (347, 4)]
private def I_n12r261 : List (ℕ × ℕ) := [(0, 1), (3, 1167148616847954), (1167148616847956, 1167148616847957), (1173712085033355, 1173712085033356), (1173712085033358, 2340860701881309), (2340860701881311, 2340860701881312)]
private def V_n12r261 : PLift (RootOK F_n12r261 I_n12r261 = true) := ⟨by decide +kernel⟩
private def c_n12w389 : PLift ((go 2 F_n12r261 (pp F_n12r261) (ps F_n12r261) 349 0 I_n12r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n260 : Ext F_n12r261 349 0 2 :=
  (runD V_n12r261.down c_n12w389.down (by decide) (by decide))

private def F_n12r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (349, 1)]
private def I_n12r262 : List (ℕ × ℕ) := [(0, 1), (3, 28093902), (28093904, 28093905), (28253295, 28253296), (28253298, 56347197), (56347199, 56347200)]
private def V_n12r262 : PLift (RootOK F_n12r262 I_n12r262 = true) := ⟨by decide +kernel⟩
private def c_n12w390 : PLift ((go 2 F_n12r262 (pp F_n12r262) (ps F_n12r262) 351 0 I_n12r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n261 : Ext F_n12r262 351 0 2 :=
  (runD V_n12r262.down c_n12w390.down (by decide) (by decide))

private def F_n12r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (349, 2)]
private def I_n12r263 : List (ℕ × ℕ) := [(0, 1), (3, 9804933834), (9804933836, 9804933837), (9860399955, 9860399956), (9860399958, 19665333789), (19665333791, 19665333792)]
private def V_n12r263 : PLift (RootOK F_n12r263 I_n12r263 = true) := ⟨by decide +kernel⟩
private def c_n12w391 : PLift ((go 2 F_n12r263 (pp F_n12r263) (ps F_n12r263) 351 0 I_n12r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n262 : Ext F_n12r263 351 0 2 :=
  (runD V_n12r263.down c_n12w391.down (by decide) (by decide))

private def F_n12r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (349, 3)]
private def I_n12r264 : List (ℕ × ℕ) := [(0, 1), (3, 3421922070102), (3421922070104, 3421922070105), (3441279584295, 3441279584296), (3441279584298, 6863201654397), (6863201654399, 6863201654400)]
private def V_n12r264 : PLift (RootOK F_n12r264 I_n12r264 = true) := ⟨by decide +kernel⟩
private def c_n12w392 : PLift ((go 2 F_n12r264 (pp F_n12r264) (ps F_n12r264) 351 0 I_n12r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n263 : Ext F_n12r264 351 0 2 :=
  (runD V_n12r264.down c_n12w392.down (by decide) (by decide))

private def F_n12r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (349, 4)]
private def I_n12r265 : List (ℕ × ℕ) := [(0, 1), (3, 1194250802627634), (1194250802627636, 1194250802627637), (1201006574918955, 1201006574918956), (1201006574918958, 2395257377546589), (2395257377546591, 2395257377546592)]
private def V_n12r265 : PLift (RootOK F_n12r265 I_n12r265 = true) := ⟨by decide +kernel⟩
private def c_n12w393 : PLift ((go 2 F_n12r265 (pp F_n12r265) (ps F_n12r265) 351 0 I_n12r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n264 : Ext F_n12r265 351 0 2 :=
  (runD V_n12r265.down c_n12w393.down (by decide) (by decide))

private def c_n12w394 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 351 353 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (353, 1)]
private def I_n12r266 : List (ℕ × ℕ) := [(0, 1), (3, 28414050), (28414052, 28414053), (28577115, 28577116), (28577118, 56991165), (56991167, 56991168)]
private def V_n12r266 : PLift (RootOK F_n12r266 I_n12r266 = true) := ⟨by decide +kernel⟩
private def c_n12w395 : PLift ((go 2 F_n12r266 (pp F_n12r266) (ps F_n12r266) 355 0 I_n12r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n265 : Ext F_n12r266 355 0 2 :=
  (runD V_n12r266.down c_n12w395.down (by decide) (by decide))

private def F_n12r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (353, 2)]
private def I_n12r267 : List (ℕ × ℕ) := [(0, 1), (3, 10030321698), (10030321700, 10030321701), (10087721595, 10087721596), (10087721598, 20118043293), (20118043295, 20118043296)]
private def V_n12r267 : PLift (RootOK F_n12r267 I_n12r267 = true) := ⟨by decide +kernel⟩
private def c_n12w396 : PLift ((go 2 F_n12r267 (pp F_n12r267) (ps F_n12r267) 355 0 I_n12r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n266 : Ext F_n12r267 355 0 2 :=
  (runD V_n12r267.down c_n12w396.down (by decide) (by decide))

private def F_n12r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (353, 3)]
private def I_n12r268 : List (ℕ × ℕ) := [(0, 1), (3, 3540703721442), (3540703721444, 3540703721445), (3560965723035, 3560965723036), (3560965723038, 7101669444477), (7101669444479, 7101669444480)]
private def V_n12r268 : PLift (RootOK F_n12r268 I_n12r268 = true) := ⟨by decide +kernel⟩
private def c_n12w397 : PLift ((go 2 F_n12r268 (pp F_n12r268) (ps F_n12r268) 355 0 I_n12r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n267 : Ext F_n12r268 355 0 2 :=
  (runD V_n12r268.down c_n12w397.down (by decide) (by decide))

private def F_n12r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (353, 4)]
private def I_n12r269 : List (ℕ × ℕ) := [(0, 1), (3, 1249868413831074), (1249868413831076, 1249868413831077), (1257020900231355, 1257020900231356), (1257020900231358, 2506889314062429), (2506889314062431, 2506889314062432)]
private def V_n12r269 : PLift (RootOK F_n12r269 I_n12r269 = true) := ⟨by decide +kernel⟩
private def c_n12w398 : PLift ((go 2 F_n12r269 (pp F_n12r269) (ps F_n12r269) 355 0 I_n12r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n268 : Ext F_n12r269 355 0 2 :=
  (runD V_n12r269.down c_n12w398.down (by decide) (by decide))

private def c_n12w399 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 355 359 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (359, 1)]
private def I_n12r270 : List (ℕ × ℕ) := [(0, 1), (3, 28894272), (28894274, 28894275), (29062845, 29062846), (29062848, 57957117), (57957119, 57957120)]
private def V_n12r270 : PLift (RootOK F_n12r270 I_n12r270 = true) := ⟨by decide +kernel⟩
private def c_n12w400 : PLift ((go 2 F_n12r270 (pp F_n12r270) (ps F_n12r270) 361 0 I_n12r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n269 : Ext F_n12r270 361 0 2 :=
  (runD V_n12r270.down c_n12w400.down (by decide) (by decide))

private def F_n12r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (359, 2)]
private def I_n12r271 : List (ℕ × ℕ) := [(0, 1), (3, 10373205714), (10373205716, 10373205717), (10433561355, 10433561356), (10433561358, 20806767069), (20806767071, 20806767072)]
private def V_n12r271 : PLift (RootOK F_n12r271 I_n12r271 = true) := ⟨by decide +kernel⟩
private def c_n12w401 : PLift ((go 2 F_n12r271 (pp F_n12r271) (ps F_n12r271) 361 0 I_n12r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n270 : Ext F_n12r271 361 0 2 :=
  (runD V_n12r271.down c_n12w401.down (by decide) (by decide))

private def F_n12r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (359, 3)]
private def I_n12r272 : List (ℕ × ℕ) := [(0, 1), (3, 3723981013392), (3723981013394, 3723981013395), (3745648526445, 3745648526446), (3745648526448, 7469629539837), (7469629539839, 7469629539840)]
private def V_n12r272 : PLift (RootOK F_n12r272 I_n12r272 = true) := ⟨by decide +kernel⟩
private def c_n12w402 : PLift ((go 2 F_n12r272 (pp F_n12r272) (ps F_n12r272) 361 0 I_n12r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n271 : Ext F_n12r272 361 0 2 :=
  (runD V_n12r272.down c_n12w402.down (by decide) (by decide))

private def F_n12r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (359, 4)]
private def I_n12r273 : List (ℕ × ℕ) := [(0, 1), (3, 1336909183969794), (1336909183969796, 1336909183969797), (1344687820993755, 1344687820993756), (1344687820993758, 2681597004963549), (2681597004963551, 2681597004963552)]
private def V_n12r273 : PLift (RootOK F_n12r273 I_n12r273 = true) := ⟨by decide +kernel⟩
private def c_n12w403 : PLift ((go 2 F_n12r273 (pp F_n12r273) (ps F_n12r273) 361 0 I_n12r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n272 : Ext F_n12r273 361 0 2 :=
  (runD V_n12r273.down c_n12w403.down (by decide) (by decide))

private def c_n12w404 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 361 367 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (367, 1)]
private def I_n12r274 : List (ℕ × ℕ) := [(0, 1), (3, 29534568), (29534570, 29534571), (29710485, 29710486), (29710488, 59245053), (59245055, 59245056)]
private def V_n12r274 : PLift (RootOK F_n12r274 I_n12r274 = true) := ⟨by decide +kernel⟩
private def c_n12w405 : PLift ((go 2 F_n12r274 (pp F_n12r274) (ps F_n12r274) 369 0 I_n12r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n273 : Ext F_n12r274 369 0 2 :=
  (runD V_n12r274.down c_n12w405.down (by decide) (by decide))

private def F_n12r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (367, 2)]
private def I_n12r275 : List (ℕ × ℕ) := [(0, 1), (3, 10839348546), (10839348548, 10839348549), (10903747995, 10903747996), (10903747998, 21743096541), (21743096543, 21743096544)]
private def V_n12r275 : PLift (RootOK F_n12r275 I_n12r275 = true) := ⟨by decide +kernel⟩
private def c_n12w406 : PLift ((go 2 F_n12r275 (pp F_n12r275) (ps F_n12r275) 369 0 I_n12r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n274 : Ext F_n12r275 369 0 2 :=
  (runD V_n12r275.down c_n12w406.down (by decide) (by decide))

private def F_n12r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (367, 3)]
private def I_n12r276 : List (ℕ × ℕ) := [(0, 1), (3, 3978041078472), (3978041078474, 3978041078475), (4001675514165, 4001675514166), (4001675514168, 7979716592637), (7979716592639, 7979716592640)]
private def V_n12r276 : PLift (RootOK F_n12r276 I_n12r276 = true) := ⟨by decide +kernel⟩
private def c_n12w407 : PLift ((go 2 F_n12r276 (pp F_n12r276) (ps F_n12r276) 369 0 I_n12r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n275 : Ext F_n12r276 369 0 2 :=
  (runD V_n12r276.down c_n12w407.down (by decide) (by decide))

private def F_n12r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (367, 4)]
private def I_n12r277 : List (ℕ × ℕ) := [(0, 1), (3, 1459941075961314), (1459941075961316, 1459941075961317), (1468614913698555, 1468614913698556), (1468614913698558, 2928555989659869), (2928555989659871, 2928555989659872)]
private def V_n12r277 : PLift (RootOK F_n12r277 I_n12r277 = true) := ⟨by decide +kernel⟩
private def c_n12w408 : PLift ((go 2 F_n12r277 (pp F_n12r277) (ps F_n12r277) 369 0 I_n12r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n276 : Ext F_n12r277 369 0 2 :=
  (runD V_n12r277.down c_n12w408.down (by decide) (by decide))

private def c_n12w409 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 369 373 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (373, 1)]
private def I_n12r278 : List (ℕ × ℕ) := [(0, 1), (3, 30014790), (30014792, 30014793), (30196215, 30196216), (30196218, 60211005), (60211007, 60211008)]
private def V_n12r278 : PLift (RootOK F_n12r278 I_n12r278 = true) := ⟨by decide +kernel⟩
private def c_n12w410 : PLift ((go 2 F_n12r278 (pp F_n12r278) (ps F_n12r278) 375 0 I_n12r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n277 : Ext F_n12r278 375 0 2 :=
  (runD V_n12r278.down c_n12w410.down (by decide) (by decide))

private def F_n12r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (373, 2)]
private def I_n12r279 : List (ℕ × ℕ) := [(0, 1), (3, 11195678778), (11195678780, 11195678781), (11263188195, 11263188196), (11263188198, 22458866973), (22458866975, 22458866976)]
private def V_n12r279 : PLift (RootOK F_n12r279 I_n12r279 = true) := ⟨by decide +kernel⟩
private def c_n12w411 : PLift ((go 2 F_n12r279 (pp F_n12r279) (ps F_n12r279) 375 0 I_n12r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n278 : Ext F_n12r279 375 0 2 :=
  (runD V_n12r279.down c_n12w411.down (by decide) (by decide))

private def F_n12r280 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (373, 3)]
private def I_n12r280 : List (ℕ × ℕ) := [(0, 1), (3, 4175988346302), (4175988346304, 4175988346305), (4201169196735, 4201169196736), (4201169196738, 8377157543037), (8377157543039, 8377157543040)]
private def V_n12r280 : PLift (RootOK F_n12r280 I_n12r280 = true) := ⟨by decide +kernel⟩
private def c_n12w412 : PLift ((go 2 F_n12r280 (pp F_n12r280) (ps F_n12r280) 375 0 I_n12r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n279 : Ext F_n12r280 375 0 2 :=
  (runD V_n12r280.down c_n12w412.down (by decide) (by decide))

private def F_n12r281 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (373, 4)]
private def I_n12r281 : List (ℕ × ℕ) := [(0, 1), (3, 1557643653332754), (1557643653332756, 1557643653332757), (1567036110382155, 1567036110382156), (1567036110382158, 3124679763714909), (3124679763714911, 3124679763714912)]
private def V_n12r281 : PLift (RootOK F_n12r281 I_n12r281 = true) := ⟨by decide +kernel⟩
private def c_n12w413 : PLift ((go 2 F_n12r281 (pp F_n12r281) (ps F_n12r281) 375 0 I_n12r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n280 : Ext F_n12r281 375 0 2 :=
  (runD V_n12r281.down c_n12w413.down (by decide) (by decide))

private def c_n12w414 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 375 379 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r282 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (379, 1)]
private def I_n12r282 : List (ℕ × ℕ) := [(0, 1), (3, 30495012), (30495014, 30495015), (30681945, 30681946), (30681948, 61176957), (61176959, 61176960)]
private def V_n12r282 : PLift (RootOK F_n12r282 I_n12r282 = true) := ⟨by decide +kernel⟩
private def c_n12w415 : PLift ((go 2 F_n12r282 (pp F_n12r282) (ps F_n12r282) 381 0 I_n12r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n281 : Ext F_n12r282 381 0 2 :=
  (runD V_n12r282.down c_n12w415.down (by decide) (by decide))

private def F_n12r283 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (379, 2)]
private def I_n12r283 : List (ℕ × ℕ) := [(0, 1), (3, 11557771674), (11557771676, 11557771677), (11628457155, 11628457156), (11628457158, 23186228829), (23186228831, 23186228832)]
private def V_n12r283 : PLift (RootOK F_n12r283 I_n12r283 = true) := ⟨by decide +kernel⟩
private def c_n12w416 : PLift ((go 2 F_n12r283 (pp F_n12r283) (ps F_n12r283) 381 0 I_n12r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n282 : Ext F_n12r283 381 0 2 :=
  (runD V_n12r283.down c_n12w416.down (by decide) (by decide))

private def F_n12r284 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (379, 3)]
private def I_n12r284 : List (ℕ × ℕ) := [(0, 1), (3, 4380395626572), (4380395626574, 4380395626575), (4407185261745, 4407185261746), (4407185261748, 8787580888317), (8787580888319, 8787580888320)]
private def V_n12r284 : PLift (RootOK F_n12r284 I_n12r284 = true) := ⟨by decide +kernel⟩
private def c_n12w417 : PLift ((go 2 F_n12r284 (pp F_n12r284) (ps F_n12r284) 381 0 I_n12r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n283 : Ext F_n12r284 381 0 2 :=
  (runD V_n12r284.down c_n12w417.down (by decide) (by decide))

private def F_n12r285 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (379, 4)]
private def I_n12r285 : List (ℕ × ℕ) := [(0, 1), (3, 1660169942632914), (1660169942632916, 1660169942632917), (1670323214201355, 1670323214201356), (1670323214201358, 3330493156834269), (3330493156834271, 3330493156834272)]
private def V_n12r285 : PLift (RootOK F_n12r285 I_n12r285 = true) := ⟨by decide +kernel⟩
private def c_n12w418 : PLift ((go 2 F_n12r285 (pp F_n12r285) (ps F_n12r285) 381 0 I_n12r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n284 : Ext F_n12r285 381 0 2 :=
  (runD V_n12r285.down c_n12w418.down (by decide) (by decide))

private def c_n12w419 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 381 383 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r286 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (383, 1)]
private def I_n12r286 : List (ℕ × ℕ) := [(0, 1), (3, 30815160), (30815162, 30815163), (31005765, 31005766), (31005768, 61820925), (61820927, 61820928)]
private def V_n12r286 : PLift (RootOK F_n12r286 I_n12r286 = true) := ⟨by decide +kernel⟩
private def c_n12w420 : PLift ((go 2 F_n12r286 (pp F_n12r286) (ps F_n12r286) 385 0 I_n12r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n285 : Ext F_n12r286 385 0 2 :=
  (runD V_n12r286.down c_n12w420.down (by decide) (by decide))

private def F_n12r287 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (383, 2)]
private def I_n12r287 : List (ℕ × ℕ) := [(0, 1), (3, 11802368418), (11802368420, 11802368421), (11875207995, 11875207996), (11875207998, 23677576413), (23677576415, 23677576416)]
private def V_n12r287 : PLift (RootOK F_n12r287 I_n12r287 = true) := ⟨by decide +kernel⟩
private def c_n12w421 : PLift ((go 2 F_n12r287 (pp F_n12r287) (ps F_n12r287) 385 0 I_n12r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n286 : Ext F_n12r287 385 0 2 :=
  (runD V_n12r287.down c_n12w421.down (by decide) (by decide))

private def F_n12r288 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (383, 3)]
private def I_n12r288 : List (ℕ × ℕ) := [(0, 1), (3, 4520307266232), (4520307266234, 4520307266235), (4548204662085, 4548204662086), (4548204662088, 9068511928317), (9068511928319, 9068511928320)]
private def V_n12r288 : PLift (RootOK F_n12r288 I_n12r288 = true) := ⟨by decide +kernel⟩
private def c_n12w422 : PLift ((go 2 F_n12r288 (pp F_n12r288) (ps F_n12r288) 385 0 I_n12r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n287 : Ext F_n12r288 385 0 2 :=
  (runD V_n12r288.down c_n12w422.down (by decide) (by decide))

private def F_n12r289 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (383, 4)]
private def I_n12r289 : List (ℕ × ℕ) := [(0, 1), (3, 1731277683128994), (1731277683128996, 1731277683128997), (1741962385578555, 1741962385578556), (1741962385578558, 3473240068707549), (3473240068707551, 3473240068707552)]
private def V_n12r289 : PLift (RootOK F_n12r289 I_n12r289 = true) := ⟨by decide +kernel⟩
private def c_n12w423 : PLift ((go 2 F_n12r289 (pp F_n12r289) (ps F_n12r289) 385 0 I_n12r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n288 : Ext F_n12r289 385 0 2 :=
  (runD V_n12r289.down c_n12w423.down (by decide) (by decide))

private def c_n12w424 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 385 389 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r290 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (389, 1)]
private def I_n12r290 : List (ℕ × ℕ) := [(0, 1), (3, 31295382), (31295384, 31295385), (31491495, 31491496), (31491498, 62786877), (62786879, 62786880)]
private def V_n12r290 : PLift (RootOK F_n12r290 I_n12r290 = true) := ⟨by decide +kernel⟩
private def c_n12w425 : PLift ((go 2 F_n12r290 (pp F_n12r290) (ps F_n12r290) 391 0 I_n12r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n289 : Ext F_n12r290 391 0 2 :=
  (runD V_n12r290.down c_n12w425.down (by decide) (by decide))

private def F_n12r291 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (389, 2)]
private def I_n12r291 : List (ℕ × ℕ) := [(0, 1), (3, 12174065754), (12174065756, 12174065757), (12250191555, 12250191556), (12250191558, 24424257309), (24424257311, 24424257312)]
private def V_n12r291 : PLift (RootOK F_n12r291 I_n12r291 = true) := ⟨by decide +kernel⟩
private def c_n12w426 : PLift ((go 2 F_n12r291 (pp F_n12r291) (ps F_n12r291) 391 0 I_n12r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n290 : Ext F_n12r291 391 0 2 :=
  (runD V_n12r291.down c_n12w426.down (by decide) (by decide))

private def F_n12r292 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (389, 3)]
private def I_n12r292 : List (ℕ × ℕ) := [(0, 1), (3, 4735711740462), (4735711740464, 4735711740465), (4765324514895, 4765324514896), (4765324514898, 9501036255357), (9501036255359, 9501036255360)]
private def V_n12r292 : PLift (RootOK F_n12r292 I_n12r292 = true) := ⟨by decide +kernel⟩
private def c_n12w427 : PLift ((go 2 F_n12r292 (pp F_n12r292) (ps F_n12r292) 391 0 I_n12r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n291 : Ext F_n12r292 391 0 2 :=
  (runD V_n12r292.down c_n12w427.down (by decide) (by decide))

private def F_n12r293 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (389, 4)]
private def I_n12r293 : List (ℕ × ℕ) := [(0, 1), (3, 1842191867201874), (1842191867201876, 1842191867201877), (1853711236294155, 1853711236294156), (1853711236294158, 3695903103496029), (3695903103496031, 3695903103496032)]
private def V_n12r293 : PLift (RootOK F_n12r293 I_n12r293 = true) := ⟨by decide +kernel⟩
private def c_n12w428 : PLift ((go 2 F_n12r293 (pp F_n12r293) (ps F_n12r293) 391 0 I_n12r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n292 : Ext F_n12r293 391 0 2 :=
  (runD V_n12r293.down c_n12w428.down (by decide) (by decide))

private def c_n12w429 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 391 397 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r294 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (397, 1)]
private def I_n12r294 : List (ℕ × ℕ) := [(0, 1), (3, 31935678), (31935680, 31935681), (32139135, 32139136), (32139138, 64074813), (64074815, 64074816)]
private def V_n12r294 : PLift (RootOK F_n12r294 I_n12r294 = true) := ⟨by decide +kernel⟩
private def c_n12w430 : PLift ((go 2 F_n12r294 (pp F_n12r294) (ps F_n12r294) 399 0 I_n12r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n293 : Ext F_n12r294 399 0 2 :=
  (runD V_n12r294.down c_n12w430.down (by decide) (by decide))

private def F_n12r295 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (397, 2)]
private def I_n12r295 : List (ℕ × ℕ) := [(0, 1), (3, 12678626346), (12678626348, 12678626349), (12759236595, 12759236596), (12759236598, 25437862941), (25437862943, 25437862944)]
private def V_n12r295 : PLift (RootOK F_n12r295 I_n12r295 = true) := ⟨by decide +kernel⟩
private def c_n12w431 : PLift ((go 2 F_n12r295 (pp F_n12r295) (ps F_n12r295) 399 0 I_n12r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n294 : Ext F_n12r295 399 0 2 :=
  (runD V_n12r295.down c_n12w431.down (by decide) (by decide))

private def F_n12r296 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (397, 3)]
private def I_n12r296 : List (ℕ × ℕ) := [(0, 1), (3, 5033414821542), (5033414821544, 5033414821545), (5065416928215, 5065416928216), (5065416928218, 10098831749757), (10098831749759, 10098831749760)]
private def V_n12r296 : PLift (RootOK F_n12r296 I_n12r296 = true) := ⟨by decide +kernel⟩
private def c_n12w432 : PLift ((go 2 F_n12r296 (pp F_n12r296) (ps F_n12r296) 399 0 I_n12r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n295 : Ext F_n12r296 399 0 2 :=
  (runD V_n12r296.down c_n12w432.down (by decide) (by decide))

private def F_n12r297 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (397, 4)]
private def I_n12r297 : List (ℕ × ℕ) := [(0, 1), (3, 1998265684314354), (1998265684314356, 1998265684314357), (2010970520501355, 2010970520501356), (2010970520501358, 4009236204815709), (4009236204815711, 4009236204815712)]
private def V_n12r297 : PLift (RootOK F_n12r297 I_n12r297 = true) := ⟨by decide +kernel⟩
private def c_n12w433 : PLift ((go 2 F_n12r297 (pp F_n12r297) (ps F_n12r297) 399 0 I_n12r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n296 : Ext F_n12r297 399 0 2 :=
  (runD V_n12r297.down c_n12w433.down (by decide) (by decide))

private def c_n12w434 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 399 401 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r298 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (401, 1)]
private def I_n12r298 : List (ℕ × ℕ) := [(0, 1), (3, 32255826), (32255828, 32255829), (32462955, 32462956), (32462958, 64718781), (64718783, 64718784)]
private def V_n12r298 : PLift (RootOK F_n12r298 I_n12r298 = true) := ⟨by decide +kernel⟩
private def c_n12w435 : PLift ((go 2 F_n12r298 (pp F_n12r298) (ps F_n12r298) 403 0 I_n12r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n297 : Ext F_n12r298 403 0 2 :=
  (runD V_n12r298.down c_n12w435.down (by decide) (by decide))

private def F_n12r299 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (401, 2)]
private def I_n12r299 : List (ℕ × ℕ) := [(0, 1), (3, 12934748418), (12934748420, 12934748421), (13017644955, 13017644956), (13017644958, 25952393373), (25952393375, 25952393376)]
private def V_n12r299 : PLift (RootOK F_n12r299 I_n12r299 = true) := ⟨by decide +kernel⟩
private def c_n12w436 : PLift ((go 2 F_n12r299 (pp F_n12r299) (ps F_n12r299) 403 0 I_n12r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n298 : Ext F_n12r299 403 0 2 :=
  (runD V_n12r299.down c_n12w436.down (by decide) (by decide))

private def F_n12r300 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (401, 3)]
private def I_n12r300 : List (ℕ × ℕ) := [(0, 1), (3, 5186834277810), (5186834277812, 5186834277813), (5220075626955, 5220075626956), (5220075626958, 10406909904765), (10406909904767, 10406909904768)]
private def V_n12r300 : PLift (RootOK F_n12r300 I_n12r300 = true) := ⟨by decide +kernel⟩
private def c_n12w437 : PLift ((go 2 F_n12r300 (pp F_n12r300) (ps F_n12r300) 403 0 I_n12r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n299 : Ext F_n12r300 403 0 2 :=
  (runD V_n12r300.down c_n12w437.down (by decide) (by decide))

private def F_n12r301 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (401, 4)]
private def I_n12r301 : List (ℕ × ℕ) := [(0, 1), (3, 2079920545564002), (2079920545564004, 2079920545564005), (2093250326408955, 2093250326408956), (2093250326408958, 4173170871972957), (4173170871972959, 4173170871972960)]
private def V_n12r301 : PLift (RootOK F_n12r301 I_n12r301 = true) := ⟨by decide +kernel⟩
private def c_n12w438 : PLift ((go 2 F_n12r301 (pp F_n12r301) (ps F_n12r301) 403 0 I_n12r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n300 : Ext F_n12r301 403 0 2 :=
  (runD V_n12r301.down c_n12w438.down (by decide) (by decide))

private def c_n12w439 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 403 409 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r302 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (409, 1)]
private def I_n12r302 : List (ℕ × ℕ) := [(0, 1), (3, 32896122), (32896124, 32896125), (33110595, 33110596), (33110598, 66006717), (66006719, 66006720)]
private def V_n12r302 : PLift (RootOK F_n12r302 I_n12r302 = true) := ⟨by decide +kernel⟩
private def c_n12w440 : PLift ((go 2 F_n12r302 (pp F_n12r302) (ps F_n12r302) 411 0 I_n12r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n301 : Ext F_n12r302 411 0 2 :=
  (runD V_n12r302.down c_n12w440.down (by decide) (by decide))

private def F_n12r303 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (409, 2)]
private def I_n12r303 : List (ℕ × ℕ) := [(0, 1), (3, 13454676114), (13454676116, 13454676117), (13542233355, 13542233356), (13542233358, 26996909469), (26996909471, 26996909472)]
private def V_n12r303 : PLift (RootOK F_n12r303 I_n12r303 = true) := ⟨by decide +kernel⟩
private def c_n12w441 : PLift ((go 2 F_n12r303 (pp F_n12r303) (ps F_n12r303) 411 0 I_n12r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n302 : Ext F_n12r303 411 0 2 :=
  (runD V_n12r303.down c_n12w441.down (by decide) (by decide))

private def F_n12r304 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (409, 3)]
private def I_n12r304 : List (ℕ × ℕ) := [(0, 1), (3, 5502962692842), (5502962692844, 5502962692845), (5538773442195, 5538773442196), (5538773442198, 11041736135037), (11041736135039, 11041736135040)]
private def V_n12r304 : PLift (RootOK F_n12r304 I_n12r304 = true) := ⟨by decide +kernel⟩
private def c_n12w442 : PLift ((go 2 F_n12r304 (pp F_n12r304) (ps F_n12r304) 411 0 I_n12r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n303 : Ext F_n12r304 411 0 2 :=
  (runD V_n12r304.down c_n12w442.down (by decide) (by decide))

private def F_n12r305 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (409, 4)]
private def I_n12r305 : List (ℕ × ℕ) := [(0, 1), (3, 2250711741534594), (2250711741534596, 2250711741534597), (2265358337857755, 2265358337857756), (2265358337857758, 4516070079392349), (4516070079392351, 4516070079392352)]
private def V_n12r305 : PLift (RootOK F_n12r305 I_n12r305 = true) := ⟨by decide +kernel⟩
private def c_n12w443 : PLift ((go 2 F_n12r305 (pp F_n12r305) (ps F_n12r305) 411 0 I_n12r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n304 : Ext F_n12r305 411 0 2 :=
  (runD V_n12r305.down c_n12w443.down (by decide) (by decide))

private def c_n12w444 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 411 419 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r306 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (419, 1)]
private def I_n12r306 : List (ℕ × ℕ) := [(0, 1), (3, 33696492), (33696494, 33696495), (33920145, 33920146), (33920148, 67616637), (67616639, 67616640)]
private def V_n12r306 : PLift (RootOK F_n12r306 I_n12r306 = true) := ⟨by decide +kernel⟩
private def c_n12w445 : PLift ((go 2 F_n12r306 (pp F_n12r306) (ps F_n12r306) 421 0 I_n12r306 [[370, 357, 327, 346, 93, 298, 81, 156, 150, 4, 6, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n305 : Ext F_n12r306 421 0 2 :=
  (runD V_n12r306.down c_n12w445.down (by decide) (by decide))

private def F_n12r307 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (419, 2)]
private def I_n12r307 : List (ℕ × ℕ) := [(0, 1), (3, 14118992394), (14118992396, 14118992397), (14212540755, 14212540756), (14212540758, 28331533149), (28331533151, 28331533152)]
private def V_n12r307 : PLift (RootOK F_n12r307 I_n12r307 = true) := ⟨by decide +kernel⟩
private def c_n12w446 : PLift ((go 2 F_n12r307 (pp F_n12r307) (ps F_n12r307) 421 0 I_n12r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n306 : Ext F_n12r307 421 0 2 :=
  (runD V_n12r307.down c_n12w446.down (by decide) (by decide))

private def F_n12r308 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (419, 3)]
private def I_n12r308 : List (ℕ × ℕ) := [(0, 1), (3, 5915857975332), (5915857975334, 5915857975335), (5955054576345, 5955054576346), (5955054576348, 11870912551677), (11870912551679, 11870912551680)]
private def V_n12r308 : PLift (RootOK F_n12r308 I_n12r308 = true) := ⟨by decide +kernel⟩
private def c_n12w447 : PLift ((go 2 F_n12r308 (pp F_n12r308) (ps F_n12r308) 421 0 I_n12r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n307 : Ext F_n12r308 421 0 2 :=
  (runD V_n12r308.down c_n12w447.down (by decide) (by decide))

private def F_n12r309 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (419, 4)]
private def I_n12r309 : List (ℕ × ℕ) := [(0, 1), (3, 2478744491826354), (2478744491826356, 2478744491826357), (2495167867488555, 2495167867488556), (2495167867488558, 4973912359314909), (4973912359314911, 4973912359314912)]
private def V_n12r309 : PLift (RootOK F_n12r309 I_n12r309 = true) := ⟨by decide +kernel⟩
private def c_n12w448 : PLift ((go 2 F_n12r309 (pp F_n12r309) (ps F_n12r309) 421 0 I_n12r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n308 : Ext F_n12r309 421 0 2 :=
  (runD V_n12r309.down c_n12w448.down (by decide) (by decide))

private def F_n12r310 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (421, 1)]
private def I_n12r310 : List (ℕ × ℕ) := [(0, 1), (3, 33856566), (33856568, 33856569), (34082055, 34082056), (34082058, 67938621), (67938623, 67938624)]
private def V_n12r310 : PLift (RootOK F_n12r310 I_n12r310 = true) := ⟨by decide +kernel⟩
private def c_n12w449 : PLift ((go 2 F_n12r310 (pp F_n12r310) (ps F_n12r310) 423 0 I_n12r310 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n309 : Ext F_n12r310 423 0 2 :=
  (runD V_n12r310.down c_n12w449.down (by decide) (by decide))

private def F_n12r311 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (421, 2)]
private def I_n12r311 : List (ℕ × ℕ) := [(0, 1), (3, 14253776538), (14253776540, 14253776541), (14348545155, 14348545156), (14348545158, 28602321693), (28602321695, 28602321696)]
private def V_n12r311 : PLift (RootOK F_n12r311 I_n12r311 = true) := ⟨by decide +kernel⟩
private def c_n12w450 : PLift ((go 2 F_n12r311 (pp F_n12r311) (ps F_n12r311) 423 0 I_n12r311 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n310 : Ext F_n12r311 423 0 2 :=
  (runD V_n12r311.down c_n12w450.down (by decide) (by decide))

private def F_n12r312 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (421, 3)]
private def I_n12r312 : List (ℕ × ℕ) := [(0, 1), (3, 6000840084750), (6000840084752, 6000840084753), (6040737510255, 6040737510256), (6040737510258, 12041577595005), (12041577595007, 12041577595008)]
private def V_n12r312 : PLift (RootOK F_n12r312 I_n12r312 = true) := ⟨by decide +kernel⟩
private def c_n12w451 : PLift ((go 2 F_n12r312 (pp F_n12r312) (ps F_n12r312) 423 0 I_n12r312 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n311 : Ext F_n12r312 423 0 2 :=
  (runD V_n12r312.down c_n12w451.down (by decide) (by decide))

private def F_n12r313 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (421, 4)]
private def I_n12r313 : List (ℕ × ℕ) := [(0, 1), (3, 2526353675842002), (2526353675842004, 2526353675842005), (2543150491817355, 2543150491817356), (2543150491817358, 5069504167659357), (5069504167659359, 5069504167659360)]
private def V_n12r313 : PLift (RootOK F_n12r313 I_n12r313 = true) := ⟨by decide +kernel⟩
private def c_n12w452 : PLift ((go 2 F_n12r313 (pp F_n12r313) (ps F_n12r313) 423 0 I_n12r313 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n312 : Ext F_n12r313 423 0 2 :=
  (runD V_n12r313.down c_n12w452.down (by decide) (by decide))

private def c_n12w453 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 423 431 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n12r314 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (431, 1)]
private def I_n12r314 : List (ℕ × ℕ) := [(0, 1), (3, 34656936), (34656938, 34656939), (34891605, 34891606), (34891608, 69548541), (69548543, 69548544)]
private def V_n12r314 : PLift (RootOK F_n12r314 I_n12r314 = true) := ⟨by decide +kernel⟩
private def c_n12w454 : PLift ((go 2 F_n12r314 (pp F_n12r314) (ps F_n12r314) 433 0 I_n12r314 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n313 : Ext F_n12r314 433 0 2 :=
  (runD V_n12r314.down c_n12w454.down (by decide) (by decide))

private def F_n12r315 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (431, 2)]
private def I_n12r315 : List (ℕ × ℕ) := [(0, 1), (3, 14937301698), (14937301700, 14937301701), (15038281755, 15038281756), (15038281758, 29975583453), (29975583455, 29975583456)]
private def V_n12r315 : PLift (RootOK F_n12r315 I_n12r315 = true) := ⟨by decide +kernel⟩
private def c_n12w455 : PLift ((go 2 F_n12r315 (pp F_n12r315) (ps F_n12r315) 433 0 I_n12r315 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n314 : Ext F_n12r315 433 0 2 :=
  (runD V_n12r315.down c_n12w455.down (by decide) (by decide))

private def F_n12r316 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (431, 3)]
private def I_n12r316 : List (ℕ × ℕ) := [(0, 1), (3, 6437977194120), (6437977194122, 6437977194123), (6481499436405, 6481499436406), (6481499436408, 12919476630525), (12919476630527, 12919476630528)]
private def V_n12r316 : PLift (RootOK F_n12r316 I_n12r316 = true) := ⟨by decide +kernel⟩
private def c_n12w456 : PLift ((go 2 F_n12r316 (pp F_n12r316) (ps F_n12r316) 433 0 I_n12r316 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n315 : Ext F_n12r316 433 0 2 :=
  (runD V_n12r316.down c_n12w456.down (by decide) (by decide))

private def F_n12r317 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (257, 1), (431, 4)]
private def I_n12r317 : List (ℕ × ℕ) := [(0, 1), (3, 2774768170828002), (2774768170828004, 2774768170828005), (2793526257090555, 2793526257090556), (2793526257090558, 5568294427918557), (5568294427918559, 5568294427918560)]
private def V_n12r317 : PLift (RootOK F_n12r317 I_n12r317 = true) := ⟨by decide +kernel⟩
private def c_n12w457 : PLift ((go 2 F_n12r317 (pp F_n12r317) (ps F_n12r317) 433 0 I_n12r317 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n316 : Ext F_n12r317 433 0 2 :=
  (runD V_n12r317.down c_n12w457.down (by decide) (by decide))

private def c_n12w458 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 433 439 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w459 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 439 443 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w460 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 443 449 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w461 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 449 457 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w462 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 457 461 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w463 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 461 463 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w464 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 463 467 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w465 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 467 487 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w466 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 487 521 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n12w467 : PLift ((go 3 F_n12r205 (pp F_n12r205) (ps F_n12r205) 521 0 I_n12r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n12n317 : Ext F_n12r205 259 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n12r205.down c_n12w323.down (by decide) (by decide)) (ext_split (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n205, n12n206, n12n207, n12n208]) (by decide)) (runD V_n12r205.down c_n12w328.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n209, n12n210, n12n211, n12n212]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n213, n12n214, n12n215, n12n216]) (by decide))) (ext_split (runD V_n12r205.down c_n12w337.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n217, n12n218, n12n219, n12n220]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n12r205.down c_n12w342.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n221, n12n222, n12n223, n12n224]) (by decide))) (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n225, n12n226, n12n227, n12n228]) (by decide)) (runD V_n12r205.down c_n12w351.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n229, n12n230, n12n231, n12n232]) (by decide)) (runD V_n12r205.down c_n12w356.down (by decide) (by decide))) (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n233, n12n234, n12n235, n12n236]) (by decide)) (runD V_n12r205.down c_n12w361.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n237, n12n238, n12n239, n12n240]) (by decide)) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n241, n12n242, n12n243, n12n244]) (by decide)) (runD V_n12r205.down c_n12w370.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n245, n12n246, n12n247, n12n248]) (by decide)) (runD V_n12r205.down c_n12w375.down (by decide) (by decide))) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n249, n12n250, n12n251, n12n252]) (by decide)) (runD V_n12r205.down c_n12w380.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n253, n12n254, n12n255, n12n256]) (by decide)) (runD V_n12r205.down c_n12w385.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n257, n12n258, n12n259, n12n260]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n261, n12n262, n12n263, n12n264]) (by decide)))) (ext_split (ext_split (runD V_n12r205.down c_n12w394.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n265, n12n266, n12n267, n12n268]) (by decide))) (ext_split (runD V_n12r205.down c_n12w399.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n269, n12n270, n12n271, n12n272]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n12r205.down c_n12w404.down (by decide) (by decide)) (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n273, n12n274, n12n275, n12n276]) (by decide)) (runD V_n12r205.down c_n12w409.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n277, n12n278, n12n279, n12n280]) (by decide)) (runD V_n12r205.down c_n12w414.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n281, n12n282, n12n283, n12n284]) (by decide)) (runD V_n12r205.down c_n12w419.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n285, n12n286, n12n287, n12n288]) (by decide)) (runD V_n12r205.down c_n12w424.down (by decide) (by decide))) (ext_split (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n289, n12n290, n12n291, n12n292]) (by decide)) (runD V_n12r205.down c_n12w429.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n293, n12n294, n12n295, n12n296]) (by decide)) (runD V_n12r205.down c_n12w434.down (by decide) (by decide))) (ext_split (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n297, n12n298, n12n299, n12n300]) (by decide)) (runD V_n12r205.down c_n12w439.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n301, n12n302, n12n303, n12n304]) (by decide)) (runD V_n12r205.down c_n12w444.down (by decide) (by decide))) (ext_split (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n305, n12n306, n12n307, n12n308]) (by decide)) (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n309, n12n310, n12n311, n12n312]) (by decide)))) (ext_split (ext_split (runD V_n12r205.down c_n12w453.down (by decide) (by decide)) (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n12n313, n12n314, n12n315, n12n316]) (by decide))) (ext_split (runD V_n12r205.down c_n12w458.down (by decide) (by decide)) (runD V_n12r205.down c_n12w459.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n12r205.down c_n12w460.down (by decide) (by decide)) (runD V_n12r205.down c_n12w461.down (by decide) (by decide))) (ext_split (runD V_n12r205.down c_n12w462.down (by decide) (by decide)) (runD V_n12r205.down c_n12w463.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n12r205.down c_n12w464.down (by decide) (by decide)) (runD V_n12r205.down c_n12w465.down (by decide) (by decide))) (ext_split (runD V_n12r205.down c_n12w466.down (by decide) (by decide)) (runD V_n12r205.down c_n12w467.down (by decide) (by decide))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (199, 1, true)] 201 0 3 (10 ^ 21) :=
  linkI (p := 199) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n12n204)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (257, 1, true)] 259 0 3 (10 ^ 21) :=
  linkI (p := 257) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n12n317)

end Erdos470S173Ln12

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H3_R1.H1]
  exact ⟨Erdos470S173Ln12.k_0, Erdos470S173Ln12.k_1⟩

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4.R1.H1: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln18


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

private def F_n18r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1)]
private def I_n18r0 : List (ℕ × ℕ) := [(0, 1), (3, 60258), (60260, 60261), (60795, 60796), (60798, 121053), (121055, 121056)]
private def V_n18r0 : PLift (RootOK F_n18r0 I_n18r0 = true) := ⟨by decide +kernel⟩
private def c_n18w0 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 195 227 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (227, 1)]
private def I_n18r1 : List (ℕ × ℕ) := [(0, 1), (3, 13800300), (13800302, 13800303), (13800465, 13800466), (13800468, 27600765), (27600767, 27600768)]
private def V_n18r1 : PLift (RootOK F_n18r1 I_n18r1 = true) := ⟨by decide +kernel⟩
private def c_n18w1 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 229 172331 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w2 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 172331 174285 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w3 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 174285 176241 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w4 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 176241 178175 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w5 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 178175 180027 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w6 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 180027 182049 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w7 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 182049 183973 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w8 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 183973 185899 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w9 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 185899 187875 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w10 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 187875 189851 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w11 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 189851 191831 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w12 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 191831 193795 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w13 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 193795 195817 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w14 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 195817 197813 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w15 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 197813 199823 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w16 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 199823 201875 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w17 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 201875 203937 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w18 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 203937 205981 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w19 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 205981 207985 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w20 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 207985 210007 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w21 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 210007 212021 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w22 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 212021 214101 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w23 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 214101 216173 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w24 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 216173 218255 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w25 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 218255 220291 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w26 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 220291 222329 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w27 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 222329 224365 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w28 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 224365 226431 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w29 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 226431 228497 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w30 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 228497 230485 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w31 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 230485 232579 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w32 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 232579 234679 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w33 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 234679 236773 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w34 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 236773 238853 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w35 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 238853 240947 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w36 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 240947 242991 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w37 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 242991 245053 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w38 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 245053 247099 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w39 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 247099 249131 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w40 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 249131 251219 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w41 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 251219 253333 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w42 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 253333 255359 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w43 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 255359 257437 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w44 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 257437 259531 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w45 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 259531 261619 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w46 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 261619 263713 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w47 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 263713 265789 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w48 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 265789 267799 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w49 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 267799 269887 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w50 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 269887 271973 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w51 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 271973 274081 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w52 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 274081 276133 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w53 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 276133 278237 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w54 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 278237 280343 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w55 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 280343 282399 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w56 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 282399 284489 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w57 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 284489 286553 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w58 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 286553 288703 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w59 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 288703 290763 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w60 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 290763 292837 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w61 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 292837 294949 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w62 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 294949 297037 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w63 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 297037 299171 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w64 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 299171 301241 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w65 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 301241 303335 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w66 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 303335 305363 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w67 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 305363 307423 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w68 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 307423 309541 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w69 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 309541 311669 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w70 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 311669 313721 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w71 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 313721 315803 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w72 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 315803 317855 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w73 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 317855 319919 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w74 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 319919 321995 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w75 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 321995 324089 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w76 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 324089 326101 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w77 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 326101 328197 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w78 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 328197 330291 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w79 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 330291 332369 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w80 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 332369 334501 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w81 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 334501 336605 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w82 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 336605 338675 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w83 : PLift ((go 2 F_n18r1 (pp F_n18r1) (ps F_n18r1) 338675 0 I_n18r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n0 : Ext F_n18r1 229 0 2 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w1.down (by decide) (by decide)) (runD V_n18r1.down c_n18w2.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w3.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w4.down (by decide) (by decide)) (runD V_n18r1.down c_n18w5.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w6.down (by decide) (by decide)) (runD V_n18r1.down c_n18w7.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w8.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w9.down (by decide) (by decide)) (runD V_n18r1.down c_n18w10.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w11.down (by decide) (by decide)) (runD V_n18r1.down c_n18w12.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w13.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w14.down (by decide) (by decide)) (runD V_n18r1.down c_n18w15.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w16.down (by decide) (by decide)) (runD V_n18r1.down c_n18w17.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w18.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w19.down (by decide) (by decide)) (runD V_n18r1.down c_n18w20.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w21.down (by decide) (by decide)) (runD V_n18r1.down c_n18w22.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w23.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w24.down (by decide) (by decide)) (runD V_n18r1.down c_n18w25.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w26.down (by decide) (by decide)) (runD V_n18r1.down c_n18w27.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w28.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w29.down (by decide) (by decide)) (runD V_n18r1.down c_n18w30.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w31.down (by decide) (by decide)) (runD V_n18r1.down c_n18w32.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w33.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w34.down (by decide) (by decide)) (runD V_n18r1.down c_n18w35.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w36.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w37.down (by decide) (by decide)) (runD V_n18r1.down c_n18w38.down (by decide) (by decide)))) (ext_split (runD V_n18r1.down c_n18w39.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w40.down (by decide) (by decide)) (runD V_n18r1.down c_n18w41.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w42.down (by decide) (by decide)) (runD V_n18r1.down c_n18w43.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w44.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w45.down (by decide) (by decide)) (runD V_n18r1.down c_n18w46.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w47.down (by decide) (by decide)) (runD V_n18r1.down c_n18w48.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w49.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w50.down (by decide) (by decide)) (runD V_n18r1.down c_n18w51.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w52.down (by decide) (by decide)) (runD V_n18r1.down c_n18w53.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w54.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w55.down (by decide) (by decide)) (runD V_n18r1.down c_n18w56.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w57.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w58.down (by decide) (by decide)) (runD V_n18r1.down c_n18w59.down (by decide) (by decide)))) (ext_split (runD V_n18r1.down c_n18w60.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w61.down (by decide) (by decide)) (runD V_n18r1.down c_n18w62.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w63.down (by decide) (by decide)) (runD V_n18r1.down c_n18w64.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w65.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w66.down (by decide) (by decide)) (runD V_n18r1.down c_n18w67.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w68.down (by decide) (by decide)) (runD V_n18r1.down c_n18w69.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w70.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w71.down (by decide) (by decide)) (runD V_n18r1.down c_n18w72.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r1.down c_n18w73.down (by decide) (by decide)) (runD V_n18r1.down c_n18w74.down (by decide) (by decide))) (ext_split (runD V_n18r1.down c_n18w75.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w76.down (by decide) (by decide)) (runD V_n18r1.down c_n18w77.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r1.down c_n18w78.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w79.down (by decide) (by decide)) (runD V_n18r1.down c_n18w80.down (by decide) (by decide)))) (ext_split (runD V_n18r1.down c_n18w81.down (by decide) (by decide)) (ext_split (runD V_n18r1.down c_n18w82.down (by decide) (by decide)) (runD V_n18r1.down c_n18w83.down (by decide) (by decide)))))))))

private def F_n18r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (227, 2)]
private def I_n18r2 : List (ℕ × ℕ) := [(0, 1), (3, 6265495389), (6265495391, 6265495392)]
private def V_n18r2 : PLift (RootOK F_n18r2 I_n18r2 = true) := ⟨by decide +kernel⟩
private def c_n18w84 : PLift ((go 2 F_n18r2 (pp F_n18r2) (ps F_n18r2) 229 0 I_n18r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n1 : Ext F_n18r2 229 0 2 :=
  (runD V_n18r2.down c_n18w84.down (by decide) (by decide))

private def F_n18r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (227, 3)]
private def I_n18r3 : List (ℕ × ℕ) := [(0, 1), (3, 1422267575037), (1422267575039, 1422267575040)]
private def V_n18r3 : PLift (RootOK F_n18r3 I_n18r3 = true) := ⟨by decide +kernel⟩
private def c_n18w85 : PLift ((go 2 F_n18r3 (pp F_n18r3) (ps F_n18r3) 229 0 I_n18r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n2 : Ext F_n18r3 229 0 2 :=
  (runD V_n18r3.down c_n18w85.down (by decide) (by decide))

private def F_n18r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (227, 4)]
private def I_n18r4 : List (ℕ × ℕ) := [(0, 1), (3, 322854739655133), (322854739655135, 322854739655136)]
private def V_n18r4 : PLift (RootOK F_n18r4 I_n18r4 = true) := ⟨by decide +kernel⟩
private def c_n18w86 : PLift ((go 2 F_n18r4 (pp F_n18r4) (ps F_n18r4) 229 0 I_n18r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n3 : Ext F_n18r4 229 0 2 :=
  (runD V_n18r4.down c_n18w86.down (by decide) (by decide))

private def F_n18r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (229, 1)]
private def I_n18r5 : List (ℕ × ℕ) := [(0, 1), (3, 13920822), (13920824, 13920825), (13922055, 13922056), (13922058, 27842877), (27842879, 27842880)]
private def V_n18r5 : PLift (RootOK F_n18r5 I_n18r5 = true) := ⟨by decide +kernel⟩
private def c_n18w87 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 231 24149 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w88 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 24149 25823 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w89 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 25823 27467 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w90 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 27467 29103 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w91 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 29103 30763 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w92 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 30763 32401 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w93 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 32401 34031 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w94 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 34031 35681 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w95 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 35681 37359 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w96 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 37359 39043 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w97 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 39043 40739 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w98 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 40739 42491 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w99 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 42491 44503 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w100 : PLift ((go 2 F_n18r5 (pp F_n18r5) (ps F_n18r5) 44503 0 I_n18r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n4 : Ext F_n18r5 231 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n18r5.down c_n18w87.down (by decide) (by decide)) (ext_split (runD V_n18r5.down c_n18w88.down (by decide) (by decide)) (runD V_n18r5.down c_n18w89.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n18r5.down c_n18w90.down (by decide) (by decide)) (runD V_n18r5.down c_n18w91.down (by decide) (by decide))) (ext_split (runD V_n18r5.down c_n18w92.down (by decide) (by decide)) (runD V_n18r5.down c_n18w93.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r5.down c_n18w94.down (by decide) (by decide)) (ext_split (runD V_n18r5.down c_n18w95.down (by decide) (by decide)) (runD V_n18r5.down c_n18w96.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n18r5.down c_n18w97.down (by decide) (by decide)) (runD V_n18r5.down c_n18w98.down (by decide) (by decide))) (ext_split (runD V_n18r5.down c_n18w99.down (by decide) (by decide)) (runD V_n18r5.down c_n18w100.down (by decide) (by decide))))))

private def F_n18r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (229, 2)]
private def I_n18r6 : List (ℕ × ℕ) := [(0, 1), (3, 3187989978), (3187989980, 3187989981), (3188150595, 3188150596), (3188150598, 6376140573), (6376140575, 6376140576)]
private def V_n18r6 : PLift (RootOK F_n18r6 I_n18r6 = true) := ⟨by decide +kernel⟩
private def c_n18w101 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 231 41687 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w102 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 41687 43649 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w103 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 43649 45627 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w104 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 45627 47639 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w105 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 47639 49605 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w106 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 49605 51581 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w107 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 51581 53593 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w108 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 53593 55615 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w109 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 55615 57587 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w110 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 57587 59539 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w111 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 59539 61561 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w112 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 61561 63585 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w113 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 63585 65603 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w114 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 65603 67589 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w115 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 67589 69653 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w116 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 69653 71635 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w117 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 71635 73655 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w118 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 73655 75661 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w119 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 75661 77675 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w120 : PLift ((go 2 F_n18r6 (pp F_n18r6) (ps F_n18r6) 77675 0 I_n18r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n5 : Ext F_n18r6 231 0 2 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n18r6.down c_n18w101.down (by decide) (by decide)) (runD V_n18r6.down c_n18w102.down (by decide) (by decide))) (ext_split (runD V_n18r6.down c_n18w103.down (by decide) (by decide)) (ext_split (runD V_n18r6.down c_n18w104.down (by decide) (by decide)) (runD V_n18r6.down c_n18w105.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r6.down c_n18w106.down (by decide) (by decide)) (runD V_n18r6.down c_n18w107.down (by decide) (by decide))) (ext_split (runD V_n18r6.down c_n18w108.down (by decide) (by decide)) (ext_split (runD V_n18r6.down c_n18w109.down (by decide) (by decide)) (runD V_n18r6.down c_n18w110.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r6.down c_n18w111.down (by decide) (by decide)) (runD V_n18r6.down c_n18w112.down (by decide) (by decide))) (ext_split (runD V_n18r6.down c_n18w113.down (by decide) (by decide)) (ext_split (runD V_n18r6.down c_n18w114.down (by decide) (by decide)) (runD V_n18r6.down c_n18w115.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n18r6.down c_n18w116.down (by decide) (by decide)) (runD V_n18r6.down c_n18w117.down (by decide) (by decide))) (ext_split (runD V_n18r6.down c_n18w118.down (by decide) (by decide)) (ext_split (runD V_n18r6.down c_n18w119.down (by decide) (by decide)) (runD V_n18r6.down c_n18w120.down (by decide) (by decide)))))))

private def F_n18r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (229, 3)]
private def I_n18r7 : List (ℕ × ℕ) := [(0, 1), (3, 730049826702), (730049826704, 730049826705), (730086486255, 730086486256), (730086486258, 1460136312957), (1460136312959, 1460136312960)]
private def V_n18r7 : PLift (RootOK F_n18r7 I_n18r7 = true) := ⟨by decide +kernel⟩
private def c_n18w121 : PLift ((go 2 F_n18r7 (pp F_n18r7) (ps F_n18r7) 231 0 I_n18r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n6 : Ext F_n18r7 231 0 2 :=
  (runD V_n18r7.down c_n18w121.down (by decide) (by decide))

private def F_n18r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (229, 4)]
private def I_n18r8 : List (ℕ × ℕ) := [(0, 1), (3, 167181410436498), (167181410436500, 167181410436501), (167189805352395, 167189805352396), (167189805352398, 334371215788893), (334371215788895, 334371215788896)]
private def V_n18r8 : PLift (RootOK F_n18r8 I_n18r8 = true) := ⟨by decide +kernel⟩
private def c_n18w122 : PLift ((go 2 F_n18r8 (pp F_n18r8) (ps F_n18r8) 231 0 I_n18r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n7 : Ext F_n18r8 231 0 2 :=
  (runD V_n18r8.down c_n18w122.down (by decide) (by decide))

private def c_n18w123 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 231 233 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (233, 1)]
private def I_n18r9 : List (ℕ × ℕ) := [(0, 1), (3, 14161866), (14161868, 14161869), (14165235, 14165236), (14165238, 28327101), (28327103, 28327104)]
private def V_n18r9 : PLift (RootOK F_n18r9 I_n18r9 = true) := ⟨by decide +kernel⟩
private def c_n18w124 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 235 9793 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w125 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 9793 11253 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w126 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 11253 12699 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w127 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 12699 14177 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w128 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 14177 15637 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w129 : PLift ((go 2 F_n18r9 (pp F_n18r9) (ps F_n18r9) 15637 0 I_n18r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n8 : Ext F_n18r9 235 0 2 :=
  (ext_split (ext_split (runD V_n18r9.down c_n18w124.down (by decide) (by decide)) (ext_split (runD V_n18r9.down c_n18w125.down (by decide) (by decide)) (runD V_n18r9.down c_n18w126.down (by decide) (by decide)))) (ext_split (runD V_n18r9.down c_n18w127.down (by decide) (by decide)) (ext_split (runD V_n18r9.down c_n18w128.down (by decide) (by decide)) (runD V_n18r9.down c_n18w129.down (by decide) (by decide)))))

private def F_n18r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (233, 2)]
private def I_n18r10 : List (ℕ × ℕ) := [(0, 1), (3, 3299836530), (3299836532, 3299836533), (3300499755, 3300499756), (3300499758, 6600336285), (6600336287, 6600336288)]
private def V_n18r10 : PLift (RootOK F_n18r10 I_n18r10 = true) := ⟨by decide +kernel⟩
private def c_n18w130 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 235 11881 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w131 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 11881 13763 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w132 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 13763 15667 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w133 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 15667 17589 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w134 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 17589 19509 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w135 : PLift ((go 2 F_n18r10 (pp F_n18r10) (ps F_n18r10) 19509 0 I_n18r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n9 : Ext F_n18r10 235 0 2 :=
  (ext_split (ext_split (runD V_n18r10.down c_n18w130.down (by decide) (by decide)) (ext_split (runD V_n18r10.down c_n18w131.down (by decide) (by decide)) (runD V_n18r10.down c_n18w132.down (by decide) (by decide)))) (ext_split (runD V_n18r10.down c_n18w133.down (by decide) (by decide)) (ext_split (runD V_n18r10.down c_n18w134.down (by decide) (by decide)) (runD V_n18r10.down c_n18w135.down (by decide) (by decide)))))

private def F_n18r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (233, 3)]
private def I_n18r11 : List (ℕ × ℕ) := [(0, 1), (3, 768862033242), (768862033244, 768862033245), (769016442915, 769016442916), (769016442918, 1537878476157), (1537878476159, 1537878476160)]
private def V_n18r11 : PLift (RootOK F_n18r11 I_n18r11 = true) := ⟨by decide +kernel⟩
private def c_n18w136 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 235 11955 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w137 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 11955 13851 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w138 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 13851 15763 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w139 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 15763 17701 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w140 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 17701 19641 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w141 : PLift ((go 2 F_n18r11 (pp F_n18r11) (ps F_n18r11) 19641 0 I_n18r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n10 : Ext F_n18r11 235 0 2 :=
  (ext_split (ext_split (runD V_n18r11.down c_n18w136.down (by decide) (by decide)) (ext_split (runD V_n18r11.down c_n18w137.down (by decide) (by decide)) (runD V_n18r11.down c_n18w138.down (by decide) (by decide)))) (ext_split (runD V_n18r11.down c_n18w139.down (by decide) (by decide)) (ext_split (runD V_n18r11.down c_n18w140.down (by decide) (by decide)) (runD V_n18r11.down c_n18w141.down (by decide) (by decide)))))

private def F_n18r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (233, 4)]
private def I_n18r12 : List (ℕ × ℕ) := [(0, 1), (3, 179144853867138), (179144853867140, 179144853867141), (179180831199195, 179180831199196), (179180831199198, 358325685066333), (358325685066335, 358325685066336)]
private def V_n18r12 : PLift (RootOK F_n18r12 I_n18r12 = true) := ⟨by decide +kernel⟩
private def c_n18w142 : PLift ((go 2 F_n18r12 (pp F_n18r12) (ps F_n18r12) 235 0 I_n18r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n11 : Ext F_n18r12 235 0 2 :=
  (runD V_n18r12.down c_n18w142.down (by decide) (by decide))

private def c_n18w143 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 235 239 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (239, 1)]
private def I_n18r13 : List (ℕ × ℕ) := [(0, 1), (3, 14523432), (14523434, 14523435), (14530005, 14530006), (14530008, 29053437), (29053439, 29053440)]
private def V_n18r13 : PLift (RootOK F_n18r13 I_n18r13 = true) := ⟨by decide +kernel⟩
private def c_n18w144 : PLift ((go 2 F_n18r13 (pp F_n18r13) (ps F_n18r13) 241 5815 I_n18r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w145 : PLift ((go 2 F_n18r13 (pp F_n18r13) (ps F_n18r13) 5815 7215 I_n18r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w146 : PLift ((go 2 F_n18r13 (pp F_n18r13) (ps F_n18r13) 7215 8677 I_n18r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w147 : PLift ((go 2 F_n18r13 (pp F_n18r13) (ps F_n18r13) 8677 0 I_n18r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n12 : Ext F_n18r13 241 0 2 :=
  (ext_split (ext_split (runD V_n18r13.down c_n18w144.down (by decide) (by decide)) (runD V_n18r13.down c_n18w145.down (by decide) (by decide))) (ext_split (runD V_n18r13.down c_n18w146.down (by decide) (by decide)) (runD V_n18r13.down c_n18w147.down (by decide) (by decide))))

private def F_n18r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (239, 2)]
private def I_n18r14 : List (ℕ × ℕ) := [(0, 1), (3, 3471222018), (3471222020, 3471222021), (3472671195, 3472671196), (3472671198, 6943893213), (6943893215, 6943893216)]
private def V_n18r14 : PLift (RootOK F_n18r14 I_n18r14 = true) := ⟨by decide +kernel⟩
private def c_n18w148 : PLift ((go 2 F_n18r14 (pp F_n18r14) (ps F_n18r14) 241 6299 I_n18r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w149 : PLift ((go 2 F_n18r14 (pp F_n18r14) (ps F_n18r14) 6299 8087 I_n18r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w150 : PLift ((go 2 F_n18r14 (pp F_n18r14) (ps F_n18r14) 8087 0 I_n18r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n13 : Ext F_n18r14 241 0 2 :=
  (ext_split (runD V_n18r14.down c_n18w148.down (by decide) (by decide)) (ext_split (runD V_n18r14.down c_n18w149.down (by decide) (by decide)) (runD V_n18r14.down c_n18w150.down (by decide) (by decide))))

private def F_n18r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (239, 3)]
private def I_n18r15 : List (ℕ × ℕ) := [(0, 1), (3, 829622184072), (829622184074, 829622184075), (829968415605, 829968415606), (829968415608, 1659590599677), (1659590599679, 1659590599680)]
private def V_n18r15 : PLift (RootOK F_n18r15 I_n18r15 = true) := ⟨by decide +kernel⟩
private def c_n18w151 : PLift ((go 2 F_n18r15 (pp F_n18r15) (ps F_n18r15) 241 6637 I_n18r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w152 : PLift ((go 2 F_n18r15 (pp F_n18r15) (ps F_n18r15) 6637 8487 I_n18r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w153 : PLift ((go 2 F_n18r15 (pp F_n18r15) (ps F_n18r15) 8487 0 I_n18r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n14 : Ext F_n18r15 241 0 2 :=
  (ext_split (runD V_n18r15.down c_n18w151.down (by decide) (by decide)) (ext_split (runD V_n18r15.down c_n18w152.down (by decide) (by decide)) (runD V_n18r15.down c_n18w153.down (by decide) (by decide))))

private def F_n18r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (239, 4)]
private def I_n18r16 : List (ℕ × ℕ) := [(0, 1), (3, 198279702114978), (198279702114980, 198279702114981), (198362451329595, 198362451329596), (198362451329598, 396642153444573), (396642153444575, 396642153444576)]
private def V_n18r16 : PLift (RootOK F_n18r16 I_n18r16 = true) := ⟨by decide +kernel⟩
private def c_n18w154 : PLift ((go 2 F_n18r16 (pp F_n18r16) (ps F_n18r16) 241 0 I_n18r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n15 : Ext F_n18r16 241 0 2 :=
  (runD V_n18r16.down c_n18w154.down (by decide) (by decide))

private def F_n18r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (241, 1)]
private def I_n18r17 : List (ℕ × ℕ) := [(0, 1), (3, 14643954), (14643956, 14643957), (14651595, 14651596), (14651598, 29295549), (29295551, 29295552)]
private def V_n18r17 : PLift (RootOK F_n18r17 I_n18r17 = true) := ⟨by decide +kernel⟩
private def c_n18w155 : PLift ((go 2 F_n18r17 (pp F_n18r17) (ps F_n18r17) 243 5233 I_n18r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w156 : PLift ((go 2 F_n18r17 (pp F_n18r17) (ps F_n18r17) 5233 6609 I_n18r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w157 : PLift ((go 2 F_n18r17 (pp F_n18r17) (ps F_n18r17) 6609 0 I_n18r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n16 : Ext F_n18r17 243 0 2 :=
  (ext_split (runD V_n18r17.down c_n18w155.down (by decide) (by decide)) (ext_split (runD V_n18r17.down c_n18w156.down (by decide) (by decide)) (runD V_n18r17.down c_n18w157.down (by decide) (by decide))))

private def F_n18r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (241, 2)]
private def I_n18r18 : List (ℕ × ℕ) := [(0, 1), (3, 3529314690), (3529314692, 3529314693), (3531034395, 3531034396), (3531034398, 7060349085), (7060349087, 7060349088)]
private def V_n18r18 : PLift (RootOK F_n18r18 I_n18r18 = true) := ⟨by decide +kernel⟩
private def c_n18w158 : PLift ((go 2 F_n18r18 (pp F_n18r18) (ps F_n18r18) 243 5623 I_n18r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w159 : PLift ((go 2 F_n18r18 (pp F_n18r18) (ps F_n18r18) 5623 7265 I_n18r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w160 : PLift ((go 2 F_n18r18 (pp F_n18r18) (ps F_n18r18) 7265 0 I_n18r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n17 : Ext F_n18r18 243 0 2 :=
  (ext_split (runD V_n18r18.down c_n18w158.down (by decide) (by decide)) (ext_split (runD V_n18r18.down c_n18w159.down (by decide) (by decide)) (runD V_n18r18.down c_n18w160.down (by decide) (by decide))))

private def F_n18r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (241, 3)]
private def I_n18r19 : List (ℕ × ℕ) := [(0, 1), (3, 850564962066), (850564962068, 850564962069), (850979289195, 850979289196), (850979289198, 1701544251261), (1701544251263, 1701544251264)]
private def V_n18r19 : PLift (RootOK F_n18r19 I_n18r19 = true) := ⟨by decide +kernel⟩
private def c_n18w161 : PLift ((go 2 F_n18r19 (pp F_n18r19) (ps F_n18r19) 243 5939 I_n18r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w162 : PLift ((go 2 F_n18r19 (pp F_n18r19) (ps F_n18r19) 5939 7781 I_n18r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w163 : PLift ((go 2 F_n18r19 (pp F_n18r19) (ps F_n18r19) 7781 0 I_n18r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n18 : Ext F_n18r19 243 0 2 :=
  (ext_split (runD V_n18r19.down c_n18w161.down (by decide) (by decide)) (ext_split (runD V_n18r19.down c_n18w162.down (by decide) (by decide)) (runD V_n18r19.down c_n18w163.down (by decide) (by decide))))

private def F_n18r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (241, 4)]
private def I_n18r20 : List (ℕ × ℕ) := [(0, 1), (3, 204986155979682), (204986155979684, 204986155979685), (205086008695995, 205086008695996), (205086008695998, 410072164675677), (410072164675679, 410072164675680)]
private def V_n18r20 : PLift (RootOK F_n18r20 I_n18r20 = true) := ⟨by decide +kernel⟩
private def c_n18w164 : PLift ((go 2 F_n18r20 (pp F_n18r20) (ps F_n18r20) 243 0 I_n18r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n19 : Ext F_n18r20 243 0 2 :=
  (runD V_n18r20.down c_n18w164.down (by decide) (by decide))

private def c_n18w165 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 243 251 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (251, 1)]
private def I_n18r21 : List (ℕ × ℕ) := [(0, 1), (3, 15246564), (15246566, 15246567), (15259545, 15259546), (15259548, 30506109), (30506111, 30506112)]
private def V_n18r21 : PLift (RootOK F_n18r21 I_n18r21 = true) := ⟨by decide +kernel⟩
private def c_n18w166 : PLift ((go 2 F_n18r21 (pp F_n18r21) (ps F_n18r21) 253 3617 I_n18r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w167 : PLift ((go 2 F_n18r21 (pp F_n18r21) (ps F_n18r21) 3617 0 I_n18r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n20 : Ext F_n18r21 253 0 2 :=
  (ext_split (runD V_n18r21.down c_n18w166.down (by decide) (by decide)) (runD V_n18r21.down c_n18w167.down (by decide) (by decide)))

private def F_n18r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (251, 2)]
private def I_n18r22 : List (ℕ × ℕ) := [(0, 1), (3, 3827009370), (3827009372, 3827009373), (3830145795, 3830145796), (3830145798, 7657155165), (7657155167, 7657155168)]
private def V_n18r22 : PLift (RootOK F_n18r22 I_n18r22 = true) := ⟨by decide +kernel⟩
private def c_n18w168 : PLift ((go 2 F_n18r22 (pp F_n18r22) (ps F_n18r22) 253 3803 I_n18r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w169 : PLift ((go 2 F_n18r22 (pp F_n18r22) (ps F_n18r22) 3803 0 I_n18r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n21 : Ext F_n18r22 253 0 2 :=
  (ext_split (runD V_n18r22.down c_n18w168.down (by decide) (by decide)) (runD V_n18r22.down c_n18w169.down (by decide) (by decide)))

private def F_n18r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (251, 3)]
private def I_n18r23 : List (ℕ × ℕ) := [(0, 1), (3, 960579473676), (960579473678, 960579473679), (961366594545, 961366594546), (961366594548, 1921946068221), (1921946068223, 1921946068224)]
private def V_n18r23 : PLift (RootOK F_n18r23 I_n18r23 = true) := ⟨by decide +kernel⟩
private def c_n18w170 : PLift ((go 2 F_n18r23 (pp F_n18r23) (ps F_n18r23) 253 4223 I_n18r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w171 : PLift ((go 2 F_n18r23 (pp F_n18r23) (ps F_n18r23) 4223 0 I_n18r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n22 : Ext F_n18r23 253 0 2 :=
  (ext_split (runD V_n18r23.down c_n18w170.down (by decide) (by decide)) (runD V_n18r23.down c_n18w171.down (by decide) (by decide)))

private def F_n18r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (251, 4)]
private def I_n18r24 : List (ℕ × ℕ) := [(0, 1), (3, 241105448014482), (241105448014484, 241105448014485), (241303015230795, 241303015230796), (241303015230798, 482408463245277), (482408463245279, 482408463245280)]
private def V_n18r24 : PLift (RootOK F_n18r24 I_n18r24 = true) := ⟨by decide +kernel⟩
private def c_n18w172 : PLift ((go 2 F_n18r24 (pp F_n18r24) (ps F_n18r24) 253 0 I_n18r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n23 : Ext F_n18r24 253 0 2 :=
  (runD V_n18r24.down c_n18w172.down (by decide) (by decide))

private def c_n18w173 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 253 257 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (257, 1)]
private def I_n18r25 : List (ℕ × ℕ) := [(0, 1), (3, 15608130), (15608132, 15608133), (15624315, 15624316), (15624318, 31232445), (31232447, 31232448)]
private def V_n18r25 : PLift (RootOK F_n18r25 I_n18r25 = true) := ⟨by decide +kernel⟩
private def c_n18w174 : PLift ((go 2 F_n18r25 (pp F_n18r25) (ps F_n18r25) 259 3079 I_n18r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w175 : PLift ((go 2 F_n18r25 (pp F_n18r25) (ps F_n18r25) 3079 0 I_n18r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n24 : Ext F_n18r25 259 0 2 :=
  (ext_split (runD V_n18r25.down c_n18w174.down (by decide) (by decide)) (runD V_n18r25.down c_n18w175.down (by decide) (by decide)))

private def F_n18r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (257, 2)]
private def I_n18r26 : List (ℕ × ℕ) := [(0, 1), (3, 4011411234), (4011411236, 4011411237), (4015448955, 4015448956), (4015448958, 8026860189), (8026860191, 8026860192)]
private def V_n18r26 : PLift (RootOK F_n18r26 I_n18r26 = true) := ⟨by decide +kernel⟩
private def c_n18w176 : PLift ((go 2 F_n18r26 (pp F_n18r26) (ps F_n18r26) 259 3323 I_n18r26 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w177 : PLift ((go 2 F_n18r26 (pp F_n18r26) (ps F_n18r26) 3323 0 I_n18r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n25 : Ext F_n18r26 259 0 2 :=
  (ext_split (runD V_n18r26.down c_n18w176.down (by decide) (by decide)) (runD V_n18r26.down c_n18w177.down (by decide) (by decide)))

private def F_n18r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (257, 3)]
private def I_n18r27 : List (ℕ × ℕ) := [(0, 1), (3, 1030932808962), (1030932808964, 1030932808965), (1031970381435, 1031970381436), (1031970381438, 2062903190397), (2062903190399, 2062903190400)]
private def V_n18r27 : PLift (RootOK F_n18r27 I_n18r27 = true) := ⟨by decide +kernel⟩
private def c_n18w178 : PLift ((go 2 F_n18r27 (pp F_n18r27) (ps F_n18r27) 259 3755 I_n18r27 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w179 : PLift ((go 2 F_n18r27 (pp F_n18r27) (ps F_n18r27) 3755 0 I_n18r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n26 : Ext F_n18r27 259 0 2 :=
  (ext_split (runD V_n18r27.down c_n18w178.down (by decide) (by decide)) (runD V_n18r27.down c_n18w179.down (by decide) (by decide)))

private def F_n18r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (257, 4)]
private def I_n18r28 : List (ℕ × ℕ) := [(0, 1), (3, 264949732025058), (264949732025060, 264949732025061), (265216388028795, 265216388028796), (265216388028798, 530166120053853), (530166120053855, 530166120053856)]
private def V_n18r28 : PLift (RootOK F_n18r28 I_n18r28 = true) := ⟨by decide +kernel⟩
private def c_n18w180 : PLift ((go 2 F_n18r28 (pp F_n18r28) (ps F_n18r28) 259 0 I_n18r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n27 : Ext F_n18r28 259 0 2 :=
  (runD V_n18r28.down c_n18w180.down (by decide) (by decide))

private def c_n18w181 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 259 263 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (263, 1)]
private def I_n18r29 : List (ℕ × ℕ) := [(0, 1), (3, 15969696), (15969698, 15969699), (15989085, 15989086), (15989088, 31958781), (31958783, 31958784)]
private def V_n18r29 : PLift (RootOK F_n18r29 I_n18r29 = true) := ⟨by decide +kernel⟩
private def c_n18w182 : PLift ((go 2 F_n18r29 (pp F_n18r29) (ps F_n18r29) 265 2777 I_n18r29 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w183 : PLift ((go 2 F_n18r29 (pp F_n18r29) (ps F_n18r29) 2777 0 I_n18r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n28 : Ext F_n18r29 265 0 2 :=
  (ext_split (runD V_n18r29.down c_n18w182.down (by decide) (by decide)) (runD V_n18r29.down c_n18w183.down (by decide) (by decide)))

private def F_n18r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (263, 2)]
private def I_n18r30 : List (ℕ × ℕ) := [(0, 1), (3, 4200151890), (4200151892, 4200151893), (4205129355, 4205129356), (4205129358, 8405281245), (8405281247, 8405281248)]
private def V_n18r30 : PLift (RootOK F_n18r30 I_n18r30 = true) := ⟨by decide +kernel⟩
private def c_n18w184 : PLift ((go 2 F_n18r30 (pp F_n18r30) (ps F_n18r30) 265 3001 I_n18r30 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w185 : PLift ((go 2 F_n18r30 (pp F_n18r30) (ps F_n18r30) 3001 0 I_n18r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n29 : Ext F_n18r30 265 0 2 :=
  (ext_split (runD V_n18r30.down c_n18w184.down (by decide) (by decide)) (runD V_n18r30.down c_n18w185.down (by decide) (by decide)))

private def F_n18r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (263, 3)]
private def I_n18r31 : List (ℕ × ℕ) := [(0, 1), (3, 1104640068912), (1104640068914, 1104640068915), (1105949020365, 1105949020366), (1105949020368, 2210589089277), (2210589089279, 2210589089280)]
private def V_n18r31 : PLift (RootOK F_n18r31 I_n18r31 = true) := ⟨by decide +kernel⟩
private def c_n18w186 : PLift ((go 2 F_n18r31 (pp F_n18r31) (ps F_n18r31) 265 0 I_n18r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n30 : Ext F_n18r31 265 0 2 :=
  (runD V_n18r31.down c_n18w186.down (by decide) (by decide))

private def F_n18r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (263, 4)]
private def I_n18r32 : List (ℕ × ℕ) := [(0, 1), (3, 290520338245698), (290520338245700, 290520338245701), (290864592355995, 290864592355996), (290864592355998, 581384930601693), (581384930601695, 581384930601696)]
private def V_n18r32 : PLift (RootOK F_n18r32 I_n18r32 = true) := ⟨by decide +kernel⟩
private def c_n18w187 : PLift ((go 2 F_n18r32 (pp F_n18r32) (ps F_n18r32) 265 0 I_n18r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n31 : Ext F_n18r32 265 0 2 :=
  (runD V_n18r32.down c_n18w187.down (by decide) (by decide))

private def c_n18w188 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 265 269 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (269, 1)]
private def I_n18r33 : List (ℕ × ℕ) := [(0, 1), (3, 16331262), (16331264, 16331265), (16353855, 16353856), (16353858, 32685117), (32685119, 32685120)]
private def V_n18r33 : PLift (RootOK F_n18r33 I_n18r33 = true) := ⟨by decide +kernel⟩
private def c_n18w189 : PLift ((go 2 F_n18r33 (pp F_n18r33) (ps F_n18r33) 271 2463 I_n18r33 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w190 : PLift ((go 2 F_n18r33 (pp F_n18r33) (ps F_n18r33) 2463 0 I_n18r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n32 : Ext F_n18r33 271 0 2 :=
  (ext_split (runD V_n18r33.down c_n18w189.down (by decide) (by decide)) (runD V_n18r33.down c_n18w190.down (by decide) (by decide)))

private def F_n18r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (269, 2)]
private def I_n18r34 : List (ℕ × ℕ) := [(0, 1), (3, 4393231338), (4393231340, 4393231341), (4399186995, 4399186996), (4399186998, 8792418333), (8792418335, 8792418336)]
private def V_n18r34 : PLift (RootOK F_n18r34 I_n18r34 = true) := ⟨by decide +kernel⟩
private def c_n18w191 : PLift ((go 2 F_n18r34 (pp F_n18r34) (ps F_n18r34) 271 2783 I_n18r34 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w192 : PLift ((go 2 F_n18r34 (pp F_n18r34) (ps F_n18r34) 2783 0 I_n18r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n33 : Ext F_n18r34 271 0 2 :=
  (ext_split (runD V_n18r34.down c_n18w191.down (by decide) (by decide)) (runD V_n18r34.down c_n18w192.down (by decide) (by decide)))

private def F_n18r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (269, 3)]
private def I_n18r35 : List (ℕ × ℕ) := [(0, 1), (3, 1181779351782), (1181779351784, 1181779351785), (1183381301655, 1183381301656), (1183381301658, 2365160653437), (2365160653439, 2365160653440)]
private def V_n18r35 : PLift (RootOK F_n18r35 I_n18r35 = true) := ⟨by decide +kernel⟩
private def c_n18w193 : PLift ((go 2 F_n18r35 (pp F_n18r35) (ps F_n18r35) 271 0 I_n18r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n34 : Ext F_n18r35 271 0 2 :=
  (runD V_n18r35.down c_n18w193.down (by decide) (by decide))

private def F_n18r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (269, 4)]
private def I_n18r36 : List (ℕ × ℕ) := [(0, 1), (3, 317898645751218), (317898645751220, 317898645751221), (318329570145195, 318329570145196), (318329570145198, 636228215896413), (636228215896415, 636228215896416)]
private def V_n18r36 : PLift (RootOK F_n18r36 I_n18r36 = true) := ⟨by decide +kernel⟩
private def c_n18w194 : PLift ((go 2 F_n18r36 (pp F_n18r36) (ps F_n18r36) 271 0 I_n18r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n35 : Ext F_n18r36 271 0 2 :=
  (runD V_n18r36.down c_n18w194.down (by decide) (by decide))

private def F_n18r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (271, 1)]
private def I_n18r37 : List (ℕ × ℕ) := [(0, 1), (3, 16451784), (16451786, 16451787), (16475445, 16475446), (16475448, 32927229), (32927231, 32927232)]
private def V_n18r37 : PLift (RootOK F_n18r37 I_n18r37 = true) := ⟨by decide +kernel⟩
private def c_n18w195 : PLift ((go 2 F_n18r37 (pp F_n18r37) (ps F_n18r37) 273 2421 I_n18r37 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w196 : PLift ((go 2 F_n18r37 (pp F_n18r37) (ps F_n18r37) 2421 0 I_n18r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n36 : Ext F_n18r37 273 0 2 :=
  (ext_split (runD V_n18r37.down c_n18w195.down (by decide) (by decide)) (runD V_n18r37.down c_n18w196.down (by decide) (by decide)))

private def F_n18r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (271, 2)]
private def I_n18r38 : List (ℕ × ℕ) := [(0, 1), (3, 4458555330), (4458555332, 4458555333), (4464845595, 4464845596), (4464845598, 8923400925), (8923400927, 8923400928)]
private def V_n18r38 : PLift (RootOK F_n18r38 I_n18r38 = true) := ⟨by decide +kernel⟩
private def c_n18w197 : PLift ((go 2 F_n18r38 (pp F_n18r38) (ps F_n18r38) 273 2699 I_n18r38 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w198 : PLift ((go 2 F_n18r38 (pp F_n18r38) (ps F_n18r38) 2699 0 I_n18r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n37 : Ext F_n18r38 273 0 2 :=
  (ext_split (runD V_n18r38.down c_n18w197.down (by decide) (by decide)) (runD V_n18r38.down c_n18w198.down (by decide) (by decide)))

private def F_n18r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (271, 3)]
private def I_n18r39 : List (ℕ × ℕ) := [(0, 1), (3, 1208268616296), (1208268616298, 1208268616299), (1209973156245, 1209973156246), (1209973156248, 2418241772541), (2418241772543, 2418241772544)]
private def V_n18r39 : PLift (RootOK F_n18r39 I_n18r39 = true) := ⟨by decide +kernel⟩
private def c_n18w199 : PLift ((go 2 F_n18r39 (pp F_n18r39) (ps F_n18r39) 273 0 I_n18r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n38 : Ext F_n18r39 273 0 2 :=
  (runD V_n18r39.down c_n18w199.down (by decide) (by decide))

private def F_n18r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (271, 4)]
private def I_n18r40 : List (ℕ × ℕ) := [(0, 1), (3, 327440795138082), (327440795138084, 327440795138085), (327902725342395, 327902725342396), (327902725342398, 655343520480477), (655343520480479, 655343520480480)]
private def V_n18r40 : PLift (RootOK F_n18r40 I_n18r40 = true) := ⟨by decide +kernel⟩
private def c_n18w200 : PLift ((go 2 F_n18r40 (pp F_n18r40) (ps F_n18r40) 273 0 I_n18r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n39 : Ext F_n18r40 273 0 2 :=
  (runD V_n18r40.down c_n18w200.down (by decide) (by decide))

private def c_n18w201 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 273 277 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (277, 1)]
private def I_n18r41 : List (ℕ × ℕ) := [(0, 1), (3, 16813350), (16813352, 16813353), (16840215, 16840216), (16840218, 33653565), (33653567, 33653568)]
private def V_n18r41 : PLift (RootOK F_n18r41 I_n18r41 = true) := ⟨by decide +kernel⟩
private def c_n18w202 : PLift ((go 2 F_n18r41 (pp F_n18r41) (ps F_n18r41) 279 2309 I_n18r41 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w203 : PLift ((go 2 F_n18r41 (pp F_n18r41) (ps F_n18r41) 2309 0 I_n18r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n40 : Ext F_n18r41 279 0 2 :=
  (ext_split (runD V_n18r41.down c_n18w202.down (by decide) (by decide)) (runD V_n18r41.down c_n18w203.down (by decide) (by decide)))

private def F_n18r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (277, 2)]
private def I_n18r42 : List (ℕ × ℕ) := [(0, 1), (3, 4657419834), (4657419836, 4657419837), (4664739555, 4664739556), (4664739558, 9322159389), (9322159391, 9322159392)]
private def V_n18r42 : PLift (RootOK F_n18r42 I_n18r42 = true) := ⟨by decide +kernel⟩
private def c_n18w204 : PLift ((go 2 F_n18r42 (pp F_n18r42) (ps F_n18r42) 279 0 I_n18r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n41 : Ext F_n18r42 279 0 2 :=
  (runD V_n18r42.down c_n18w204.down (by decide) (by decide))

private def F_n18r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (277, 3)]
private def I_n18r43 : List (ℕ × ℕ) := [(0, 1), (3, 1290105415902), (1290105415904, 1290105415905), (1292132856735, 1292132856736), (1292132856738, 2582238272637), (2582238272639, 2582238272640)]
private def V_n18r43 : PLift (RootOK F_n18r43 I_n18r43 = true) := ⟨by decide +kernel⟩
private def c_n18w205 : PLift ((go 2 F_n18r43 (pp F_n18r43) (ps F_n18r43) 279 0 I_n18r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n42 : Ext F_n18r43 279 0 2 :=
  (runD V_n18r43.down c_n18w205.down (by decide) (by decide))

private def F_n18r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (277, 4)]
private def I_n18r44 : List (ℕ × ℕ) := [(0, 1), (3, 357359200326738), (357359200326740, 357359200326741), (357920801315595, 357920801315596), (357920801315598, 715280001642333), (715280001642335, 715280001642336)]
private def V_n18r44 : PLift (RootOK F_n18r44 I_n18r44 = true) := ⟨by decide +kernel⟩
private def c_n18w206 : PLift ((go 2 F_n18r44 (pp F_n18r44) (ps F_n18r44) 279 0 I_n18r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n43 : Ext F_n18r44 279 0 2 :=
  (runD V_n18r44.down c_n18w206.down (by decide) (by decide))

private def c_n18w207 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 279 281 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (281, 1)]
private def I_n18r45 : List (ℕ × ℕ) := [(0, 1), (3, 17054394), (17054396, 17054397), (17083395, 17083396), (17083398, 34137789), (34137791, 34137792)]
private def V_n18r45 : PLift (RootOK F_n18r45 I_n18r45 = true) := ⟨by decide +kernel⟩
private def c_n18w208 : PLift ((go 2 F_n18r45 (pp F_n18r45) (ps F_n18r45) 283 2207 I_n18r45 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w209 : PLift ((go 2 F_n18r45 (pp F_n18r45) (ps F_n18r45) 2207 0 I_n18r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n44 : Ext F_n18r45 283 0 2 :=
  (ext_split (runD V_n18r45.down c_n18w208.down (by decide) (by decide)) (runD V_n18r45.down c_n18w209.down (by decide) (by decide)))

private def F_n18r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (281, 2)]
private def I_n18r46 : List (ℕ × ℕ) := [(0, 1), (3, 4792406610), (4792406612, 4792406613), (4800433995, 4800433996), (4800433998, 9592840605), (9592840607, 9592840608)]
private def V_n18r46 : PLift (RootOK F_n18r46 I_n18r46 = true) := ⟨by decide +kernel⟩
private def c_n18w210 : PLift ((go 2 F_n18r46 (pp F_n18r46) (ps F_n18r46) 283 0 I_n18r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n45 : Ext F_n18r46 283 0 2 :=
  (runD V_n18r46.down c_n18w210.down (by decide) (by decide))

private def F_n18r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (281, 3)]
private def I_n18r47 : List (ℕ × ℕ) := [(0, 1), (3, 1346666379306), (1346666379308, 1346666379309), (1348921952595, 1348921952596), (1348921952598, 2695588331901), (2695588331903, 2695588331904)]
private def V_n18r47 : PLift (RootOK F_n18r47 I_n18r47 = true) := ⟨by decide +kernel⟩
private def c_n18w211 : PLift ((go 2 F_n18r47 (pp F_n18r47) (ps F_n18r47) 283 0 I_n18r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n46 : Ext F_n18r47 283 0 2 :=
  (runD V_n18r47.down c_n18w211.down (by decide) (by decide))

private def F_n18r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (281, 4)]
private def I_n18r48 : List (ℕ × ℕ) := [(0, 1), (3, 378413252706882), (378413252706884, 378413252706885), (379047068679195, 379047068679196), (379047068679198, 757460321386077), (757460321386079, 757460321386080)]
private def V_n18r48 : PLift (RootOK F_n18r48 I_n18r48 = true) := ⟨by decide +kernel⟩
private def c_n18w212 : PLift ((go 2 F_n18r48 (pp F_n18r48) (ps F_n18r48) 283 0 I_n18r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n47 : Ext F_n18r48 283 0 2 :=
  (runD V_n18r48.down c_n18w212.down (by decide) (by decide))

private def F_n18r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (283, 1)]
private def I_n18r49 : List (ℕ × ℕ) := [(0, 1), (3, 17174916), (17174918, 17174919), (17204985, 17204986), (17204988, 34379901), (34379903, 34379904)]
private def V_n18r49 : PLift (RootOK F_n18r49 I_n18r49 = true) := ⟨by decide +kernel⟩
private def c_n18w213 : PLift ((go 2 F_n18r49 (pp F_n18r49) (ps F_n18r49) 285 2185 I_n18r49 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w214 : PLift ((go 2 F_n18r49 (pp F_n18r49) (ps F_n18r49) 2185 0 I_n18r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n48 : Ext F_n18r49 285 0 2 :=
  (ext_split (runD V_n18r49.down c_n18w213.down (by decide) (by decide)) (runD V_n18r49.down c_n18w214.down (by decide) (by decide)))

private def F_n18r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (283, 2)]
private def I_n18r50 : List (ℕ × ℕ) := [(0, 1), (3, 4860623130), (4860623132, 4860623133), (4869010755, 4869010756), (4869010758, 9729633885), (9729633887, 9729633888)]
private def V_n18r50 : PLift (RootOK F_n18r50 I_n18r50 = true) := ⟨by decide +kernel⟩
private def c_n18w215 : PLift ((go 2 F_n18r50 (pp F_n18r50) (ps F_n18r50) 285 0 I_n18r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n49 : Ext F_n18r50 285 0 2 :=
  (runD V_n18r50.down c_n18w215.down (by decide) (by decide))

private def F_n18r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (283, 3)]
private def I_n18r51 : List (ℕ × ℕ) := [(0, 1), (3, 1375556467692), (1375556467694, 1375556467695), (1377930043665, 1377930043666), (1377930043668, 2753486511357), (2753486511359, 2753486511360)]
private def V_n18r51 : PLift (RootOK F_n18r51 I_n18r51 = true) := ⟨by decide +kernel⟩
private def c_n18w216 : PLift ((go 2 F_n18r51 (pp F_n18r51) (ps F_n18r51) 285 0 I_n18r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n50 : Ext F_n18r51 285 0 2 :=
  (runD V_n18r51.down c_n18w216.down (by decide) (by decide))

private def F_n18r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (283, 4)]
private def I_n18r52 : List (ℕ × ℕ) := [(0, 1), (3, 389282480478738), (389282480478740, 389282480478741), (389954202357195, 389954202357196), (389954202357198, 779236682835933), (779236682835935, 779236682835936)]
private def V_n18r52 : PLift (RootOK F_n18r52 I_n18r52 = true) := ⟨by decide +kernel⟩
private def c_n18w217 : PLift ((go 2 F_n18r52 (pp F_n18r52) (ps F_n18r52) 285 0 I_n18r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n51 : Ext F_n18r52 285 0 2 :=
  (runD V_n18r52.down c_n18w217.down (by decide) (by decide))

private def c_n18w218 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 285 293 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (293, 1)]
private def I_n18r53 : List (ℕ × ℕ) := [(0, 1), (3, 17777526), (17777528, 17777529), (17812935, 17812936), (17812938, 35590461), (35590463, 35590464)]
private def V_n18r53 : PLift (RootOK F_n18r53 I_n18r53 = true) := ⟨by decide +kernel⟩
private def c_n18w219 : PLift ((go 2 F_n18r53 (pp F_n18r53) (ps F_n18r53) 295 2003 I_n18r53 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w220 : PLift ((go 2 F_n18r53 (pp F_n18r53) (ps F_n18r53) 2003 0 I_n18r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n52 : Ext F_n18r53 295 0 2 :=
  (ext_split (runD V_n18r53.down c_n18w219.down (by decide) (by decide)) (runD V_n18r53.down c_n18w220.down (by decide) (by decide)))

private def F_n18r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (293, 2)]
private def I_n18r54 : List (ℕ × ℕ) := [(0, 1), (3, 5208937050), (5208937052, 5208937053), (5219189955, 5219189956), (5219189958, 10428127005), (10428127007, 10428127008)]
private def V_n18r54 : PLift (RootOK F_n18r54 I_n18r54 = true) := ⟨by decide +kernel⟩
private def c_n18w221 : PLift ((go 2 F_n18r54 (pp F_n18r54) (ps F_n18r54) 295 0 I_n18r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n53 : Ext F_n18r54 295 0 2 :=
  (runD V_n18r54.down c_n18w221.down (by decide) (by decide))

private def F_n18r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (293, 3)]
private def I_n18r55 : List (ℕ × ℕ) := [(0, 1), (3, 1526218677582), (1526218677584, 1526218677585), (1529222656815, 1529222656816), (1529222656818, 3055441334397), (3055441334399, 3055441334400)]
private def V_n18r55 : PLift (RootOK F_n18r55 I_n18r55 = true) := ⟨by decide +kernel⟩
private def c_n18w222 : PLift ((go 2 F_n18r55 (pp F_n18r55) (ps F_n18r55) 295 0 I_n18r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n54 : Ext F_n18r55 295 0 2 :=
  (runD V_n18r55.down c_n18w222.down (by decide) (by decide))

private def F_n18r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (293, 4)]
private def I_n18r56 : List (ℕ × ℕ) := [(0, 1), (3, 447182072653458), (447182072653460, 447182072653461), (448062238446795, 448062238446796), (448062238446798, 895244311100253), (895244311100255, 895244311100256)]
private def V_n18r56 : PLift (RootOK F_n18r56 I_n18r56 = true) := ⟨by decide +kernel⟩
private def c_n18w223 : PLift ((go 2 F_n18r56 (pp F_n18r56) (ps F_n18r56) 295 0 I_n18r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n55 : Ext F_n18r56 295 0 2 :=
  (runD V_n18r56.down c_n18w223.down (by decide) (by decide))

private def c_n18w224 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 295 307 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (307, 1)]
private def I_n18r57 : List (ℕ × ℕ) := [(0, 1), (3, 18621180), (18621182, 18621183), (18664065, 18664066), (18664068, 37285245), (37285247, 37285248)]
private def V_n18r57 : PLift (RootOK F_n18r57 I_n18r57 = true) := ⟨by decide +kernel⟩
private def c_n18w225 : PLift ((go 2 F_n18r57 (pp F_n18r57) (ps F_n18r57) 309 0 I_n18r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n56 : Ext F_n18r57 309 0 2 :=
  (runD V_n18r57.down c_n18w225.down (by decide) (by decide))

private def F_n18r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (307, 2)]
private def I_n18r58 : List (ℕ × ℕ) := [(0, 1), (3, 5716824234), (5716824236, 5716824237), (5729867955, 5729867956), (5729867958, 11446692189), (11446692191, 11446692192)]
private def V_n18r58 : PLift (RootOK F_n18r58 I_n18r58 = true) := ⟨by decide +kernel⟩
private def c_n18w226 : PLift ((go 2 F_n18r58 (pp F_n18r58) (ps F_n18r58) 309 0 I_n18r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n57 : Ext F_n18r58 309 0 2 :=
  (runD V_n18r58.down c_n18w226.down (by decide) (by decide))

private def F_n18r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (307, 3)]
private def I_n18r59 : List (ℕ × ℕ) := [(0, 1), (3, 1755065161812), (1755065161814, 1755065161815), (1759069462185, 1759069462186), (1759069462188, 3514134623997), (3514134623999, 3514134624000)]
private def V_n18r59 : PLift (RootOK F_n18r59 I_n18r59 = true) := ⟨by decide +kernel⟩
private def c_n18w227 : PLift ((go 2 F_n18r59 (pp F_n18r59) (ps F_n18r59) 309 0 I_n18r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n58 : Ext F_n18r59 309 0 2 :=
  (runD V_n18r59.down c_n18w227.down (by decide) (by decide))

private def F_n18r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (307, 4)]
private def I_n18r60 : List (ℕ × ℕ) := [(0, 1), (3, 538805004798258), (538805004798260, 538805004798261), (540034324890795, 540034324890796), (540034324890798, 1078839329689053), (1078839329689055, 1078839329689056)]
private def V_n18r60 : PLift (RootOK F_n18r60 I_n18r60 = true) := ⟨by decide +kernel⟩
private def c_n18w228 : PLift ((go 2 F_n18r60 (pp F_n18r60) (ps F_n18r60) 309 0 I_n18r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n59 : Ext F_n18r60 309 0 2 :=
  (runD V_n18r60.down c_n18w228.down (by decide) (by decide))

private def c_n18w229 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 309 311 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (311, 1)]
private def I_n18r61 : List (ℕ × ℕ) := [(0, 1), (3, 18862224), (18862226, 18862227), (18907245, 18907246), (18907248, 37769469), (37769471, 37769472)]
private def V_n18r61 : PLift (RootOK F_n18r61 I_n18r61 = true) := ⟨by decide +kernel⟩
private def c_n18w230 : PLift ((go 2 F_n18r61 (pp F_n18r61) (ps F_n18r61) 313 0 I_n18r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n60 : Ext F_n18r61 313 0 2 :=
  (runD V_n18r61.down c_n18w230.down (by decide) (by decide))

private def F_n18r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (311, 2)]
private def I_n18r62 : List (ℕ × ℕ) := [(0, 1), (3, 5866273650), (5866273652, 5866273653), (5880153195, 5880153196), (5880153198, 11746426845), (11746426847, 11746426848)]
private def V_n18r62 : PLift (RootOK F_n18r62 I_n18r62 = true) := ⟨by decide +kernel⟩
private def c_n18w231 : PLift ((go 2 F_n18r62 (pp F_n18r62) (ps F_n18r62) 313 0 I_n18r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n61 : Ext F_n18r62 313 0 2 :=
  (runD V_n18r62.down c_n18w231.down (by decide) (by decide))

private def F_n18r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (311, 3)]
private def I_n18r63 : List (ℕ × ℕ) := [(0, 1), (3, 1824411227136), (1824411227138, 1824411227139), (1828727643645, 1828727643646), (1828727643648, 3653138870781), (3653138870783, 3653138870784)]
private def V_n18r63 : PLift (RootOK F_n18r63 I_n18r63 = true) := ⟨by decide +kernel⟩
private def c_n18w232 : PLift ((go 2 F_n18r63 (pp F_n18r63) (ps F_n18r63) 313 0 I_n18r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n62 : Ext F_n18r63 313 0 2 :=
  (runD V_n18r63.down c_n18w232.down (by decide) (by decide))

private def F_n18r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (311, 4)]
private def I_n18r64 : List (ℕ × ℕ) := [(0, 1), (3, 567391891761282), (567391891761284, 567391891761285), (568734297173595, 568734297173596), (568734297173598, 1136126188934877), (1136126188934879, 1136126188934880)]
private def V_n18r64 : PLift (RootOK F_n18r64 I_n18r64 = true) := ⟨by decide +kernel⟩
private def c_n18w233 : PLift ((go 2 F_n18r64 (pp F_n18r64) (ps F_n18r64) 313 0 I_n18r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n63 : Ext F_n18r64 313 0 2 :=
  (runD V_n18r64.down c_n18w233.down (by decide) (by decide))

private def F_n18r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (313, 1)]
private def I_n18r65 : List (ℕ × ℕ) := [(0, 1), (3, 18982746), (18982748, 18982749), (19028835, 19028836), (19028838, 38011581), (38011583, 38011584)]
private def V_n18r65 : PLift (RootOK F_n18r65 I_n18r65 = true) := ⟨by decide +kernel⟩
private def c_n18w234 : PLift ((go 2 F_n18r65 (pp F_n18r65) (ps F_n18r65) 315 0 I_n18r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n64 : Ext F_n18r65 315 0 2 :=
  (runD V_n18r65.down c_n18w234.down (by decide) (by decide))

private def F_n18r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (313, 2)]
private def I_n18r66 : List (ℕ × ℕ) := [(0, 1), (3, 5941721490), (5941721492, 5941721493), (5956025355, 5956025356), (5956025358, 11897746845), (11897746847, 11897746848)]
private def V_n18r66 : PLift (RootOK F_n18r66 I_n18r66 = true) := ⟨by decide +kernel⟩
private def c_n18w235 : PLift ((go 2 F_n18r66 (pp F_n18r66) (ps F_n18r66) 315 0 I_n18r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n65 : Ext F_n18r66 315 0 2 :=
  (runD V_n18r66.down c_n18w235.down (by decide) (by decide))

private def F_n18r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (313, 3)]
private def I_n18r67 : List (ℕ × ℕ) := [(0, 1), (3, 1859758948362), (1859758948364, 1859758948365), (1864235936115, 1864235936116), (1864235936118, 3723994884477), (3723994884479, 3723994884480)]
private def V_n18r67 : PLift (RootOK F_n18r67 I_n18r67 = true) := ⟨by decide +kernel⟩
private def c_n18w236 : PLift ((go 2 F_n18r67 (pp F_n18r67) (ps F_n18r67) 315 0 I_n18r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n66 : Ext F_n18r67 315 0 2 :=
  (runD V_n18r67.down c_n18w236.down (by decide) (by decide))

private def F_n18r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (313, 4)]
private def I_n18r68 : List (ℕ × ℕ) := [(0, 1), (3, 582104550959298), (582104550959300, 582104550959301), (583505848003995, 583505848003996), (583505848003998, 1165610398963293), (1165610398963295, 1165610398963296)]
private def V_n18r68 : PLift (RootOK F_n18r68 I_n18r68 = true) := ⟨by decide +kernel⟩
private def c_n18w237 : PLift ((go 2 F_n18r68 (pp F_n18r68) (ps F_n18r68) 315 0 I_n18r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n67 : Ext F_n18r68 315 0 2 :=
  (runD V_n18r68.down c_n18w237.down (by decide) (by decide))

private def c_n18w238 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 315 317 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (317, 1)]
private def I_n18r69 : List (ℕ × ℕ) := [(0, 1), (3, 19223790), (19223792, 19223793), (19272015, 19272016), (19272018, 38495805), (38495807, 38495808)]
private def V_n18r69 : PLift (RootOK F_n18r69 I_n18r69 = true) := ⟨by decide +kernel⟩
private def c_n18w239 : PLift ((go 2 F_n18r69 (pp F_n18r69) (ps F_n18r69) 319 1579 I_n18r69 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w240 : PLift ((go 2 F_n18r69 (pp F_n18r69) (ps F_n18r69) 1579 0 I_n18r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n68 : Ext F_n18r69 319 0 2 :=
  (ext_split (runD V_n18r69.down c_n18w239.down (by decide) (by decide)) (runD V_n18r69.down c_n18w240.down (by decide) (by decide)))

private def F_n18r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (317, 2)]
private def I_n18r70 : List (ℕ × ℕ) := [(0, 1), (3, 6094063434), (6094063436, 6094063437), (6109228755, 6109228756), (6109228758, 12203292189), (12203292191, 12203292192)]
private def V_n18r70 : PLift (RootOK F_n18r70 I_n18r70 = true) := ⟨by decide +kernel⟩
private def c_n18w241 : PLift ((go 2 F_n18r70 (pp F_n18r70) (ps F_n18r70) 319 0 I_n18r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n69 : Ext F_n18r70 319 0 2 :=
  (runD V_n18r70.down c_n18w241.down (by decide) (by decide))

private def F_n18r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (317, 3)]
private def I_n18r71 : List (ℕ × ℕ) := [(0, 1), (3, 1931818230582), (1931818230584, 1931818230585), (1936625515335, 1936625515336), (1936625515338, 3868443745917), (3868443745919, 3868443745920)]
private def V_n18r71 : PLift (RootOK F_n18r71 I_n18r71 = true) := ⟨by decide +kernel⟩
private def c_n18w242 : PLift ((go 2 F_n18r71 (pp F_n18r71) (ps F_n18r71) 319 0 I_n18r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n70 : Ext F_n18r71 319 0 2 :=
  (runD V_n18r71.down c_n18w242.down (by decide) (by decide))

private def F_n18r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (317, 4)]
private def I_n18r72 : List (ℕ × ℕ) := [(0, 1), (3, 612386379216498), (612386379216500, 612386379216501), (613910288361195, 613910288361196), (613910288361198, 1226296667577693), (1226296667577695, 1226296667577696)]
private def V_n18r72 : PLift (RootOK F_n18r72 I_n18r72 = true) := ⟨by decide +kernel⟩
private def c_n18w243 : PLift ((go 2 F_n18r72 (pp F_n18r72) (ps F_n18r72) 319 0 I_n18r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n71 : Ext F_n18r72 319 0 2 :=
  (runD V_n18r72.down c_n18w243.down (by decide) (by decide))

private def c_n18w244 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 319 331 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (331, 1)]
private def I_n18r73 : List (ℕ × ℕ) := [(0, 1), (3, 20067444), (20067446, 20067447), (20123145, 20123146), (20123148, 40190589), (40190591, 40190592)]
private def V_n18r73 : PLift (RootOK F_n18r73 I_n18r73 = true) := ⟨by decide +kernel⟩
private def c_n18w245 : PLift ((go 2 F_n18r73 (pp F_n18r73) (ps F_n18r73) 333 0 I_n18r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n72 : Ext F_n18r73 333 0 2 :=
  (runD V_n18r73.down c_n18w245.down (by decide) (by decide))

private def F_n18r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (331, 2)]
private def I_n18r74 : List (ℕ × ℕ) := [(0, 1), (3, 6642446010), (6642446012, 6642446013), (6660760995, 6660760996), (6660760998, 13303207005), (13303207007, 13303207008)]
private def V_n18r74 : PLift (RootOK F_n18r74 I_n18r74 = true) := ⟨by decide +kernel⟩
private def c_n18w246 : PLift ((go 2 F_n18r74 (pp F_n18r74) (ps F_n18r74) 333 0 I_n18r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n73 : Ext F_n18r74 333 0 2 :=
  (runD V_n18r74.down c_n18w246.down (by decide) (by decide))

private def F_n18r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (331, 3)]
private def I_n18r75 : List (ℕ × ℕ) := [(0, 1), (3, 2198649751356), (2198649751358, 2198649751359), (2204711889345, 2204711889346), (2204711889348, 4403361640701), (4403361640703, 4403361640704)]
private def V_n18r75 : PLift (RootOK F_n18r75 I_n18r75 = true) := ⟨by decide +kernel⟩
private def c_n18w247 : PLift ((go 2 F_n18r75 (pp F_n18r75) (ps F_n18r75) 333 0 I_n18r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n74 : Ext F_n18r75 333 0 2 :=
  (runD V_n18r75.down c_n18w247.down (by decide) (by decide))

private def F_n18r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (331, 4)]
private def I_n18r76 : List (ℕ × ℕ) := [(0, 1), (3, 727753067820882), (727753067820884, 727753067820885), (729759635373195, 729759635373196), (729759635373198, 1457512703194077), (1457512703194079, 1457512703194080)]
private def V_n18r76 : PLift (RootOK F_n18r76 I_n18r76 = true) := ⟨by decide +kernel⟩
private def c_n18w248 : PLift ((go 2 F_n18r76 (pp F_n18r76) (ps F_n18r76) 333 0 I_n18r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n75 : Ext F_n18r76 333 0 2 :=
  (runD V_n18r76.down c_n18w248.down (by decide) (by decide))

private def c_n18w249 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 333 337 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (337, 1)]
private def I_n18r77 : List (ℕ × ℕ) := [(0, 1), (3, 20429010), (20429012, 20429013), (20487915, 20487916), (20487918, 40916925), (40916927, 40916928)]
private def V_n18r77 : PLift (RootOK F_n18r77 I_n18r77 = true) := ⟨by decide +kernel⟩
private def c_n18w250 : PLift ((go 2 F_n18r77 (pp F_n18r77) (ps F_n18r77) 339 0 I_n18r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n76 : Ext F_n18r77 339 0 2 :=
  (runD V_n18r77.down c_n18w250.down (by decide) (by decide))

private def F_n18r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (337, 2)]
private def I_n18r78 : List (ℕ × ℕ) := [(0, 1), (3, 6884698434), (6884698436, 6884698437), (6904427355, 6904427356), (6904427358, 13789125789), (13789125791, 13789125792)]
private def V_n18r78 : PLift (RootOK F_n18r78 I_n18r78 = true) := ⟨by decide +kernel⟩
private def c_n18w251 : PLift ((go 2 F_n18r78 (pp F_n18r78) (ps F_n18r78) 339 0 I_n18r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n77 : Ext F_n18r78 339 0 2 :=
  (runD V_n18r78.down c_n18w251.down (by decide) (by decide))

private def F_n18r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (337, 3)]
private def I_n18r79 : List (ℕ × ℕ) := [(0, 1), (3, 2320143494322), (2320143494324, 2320143494325), (2326792018635, 2326792018636), (2326792018638, 4646935512957), (4646935512959, 4646935512960)]
private def V_n18r79 : PLift (RootOK F_n18r79 I_n18r79 = true) := ⟨by decide +kernel⟩
private def c_n18w252 : PLift ((go 2 F_n18r79 (pp F_n18r79) (ps F_n18r79) 339 0 I_n18r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n78 : Ext F_n18r79 339 0 2 :=
  (runD V_n18r79.down c_n18w252.down (by decide) (by decide))

private def F_n18r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (337, 4)]
private def I_n18r80 : List (ℕ × ℕ) := [(0, 1), (3, 781888357708578), (781888357708580, 781888357708581), (784128910279995, 784128910279996), (784128910279998, 1566017267988573), (1566017267988575, 1566017267988576)]
private def V_n18r80 : PLift (RootOK F_n18r80 I_n18r80 = true) := ⟨by decide +kernel⟩
private def c_n18w253 : PLift ((go 2 F_n18r80 (pp F_n18r80) (ps F_n18r80) 339 0 I_n18r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n79 : Ext F_n18r80 339 0 2 :=
  (runD V_n18r80.down c_n18w253.down (by decide) (by decide))

private def c_n18w254 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 339 347 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (347, 1)]
private def I_n18r81 : List (ℕ × ℕ) := [(0, 1), (3, 21031620), (21031622, 21031623), (21095865, 21095866), (21095868, 42127485), (42127487, 42127488)]
private def V_n18r81 : PLift (RootOK F_n18r81 I_n18r81 = true) := ⟨by decide +kernel⟩
private def c_n18w255 : PLift ((go 2 F_n18r81 (pp F_n18r81) (ps F_n18r81) 349 0 I_n18r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n80 : Ext F_n18r81 349 0 2 :=
  (runD V_n18r81.down c_n18w255.down (by decide) (by decide))

private def F_n18r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (347, 2)]
private def I_n18r82 : List (ℕ × ℕ) := [(0, 1), (3, 7298094234), (7298094236, 7298094237), (7320265155, 7320265156), (7320265158, 14618359389), (14618359391, 14618359392)]
private def V_n18r82 : PLift (RootOK F_n18r82 I_n18r82 = true) := ⟨by decide +kernel⟩
private def c_n18w256 : PLift ((go 2 F_n18r82 (pp F_n18r82) (ps F_n18r82) 349 0 I_n18r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n81 : Ext F_n18r82 349 0 2 :=
  (runD V_n18r82.down c_n18w256.down (by decide) (by decide))

private def F_n18r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (347, 3)]
private def I_n18r83 : List (ℕ × ℕ) := [(0, 1), (3, 2532438821292), (2532438821294, 2532438821295), (2540132008785, 2540132008786), (2540132008788, 5072570830077), (5072570830079, 5072570830080)]
private def V_n18r83 : PLift (RootOK F_n18r83 I_n18r83 = true) := ⟨by decide +kernel⟩
private def c_n18w257 : PLift ((go 2 F_n18r83 (pp F_n18r83) (ps F_n18r83) 349 0 I_n18r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n82 : Ext F_n18r83 349 0 2 :=
  (runD V_n18r83.down c_n18w257.down (by decide) (by decide))

private def F_n18r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (347, 4)]
private def I_n18r84 : List (ℕ × ℕ) := [(0, 1), (3, 878756271110418), (878756271110420, 878756271110421), (881425807048395, 881425807048396), (881425807048398, 1760182078158813), (1760182078158815, 1760182078158816)]
private def V_n18r84 : PLift (RootOK F_n18r84 I_n18r84 = true) := ⟨by decide +kernel⟩
private def c_n18w258 : PLift ((go 2 F_n18r84 (pp F_n18r84) (ps F_n18r84) 349 0 I_n18r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n83 : Ext F_n18r84 349 0 2 :=
  (runD V_n18r84.down c_n18w258.down (by decide) (by decide))

private def F_n18r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (349, 1)]
private def I_n18r85 : List (ℕ × ℕ) := [(0, 1), (3, 21152142), (21152144, 21152145), (21217455, 21217456), (21217458, 42369597), (42369599, 42369600)]
private def V_n18r85 : PLift (RootOK F_n18r85 I_n18r85 = true) := ⟨by decide +kernel⟩
private def c_n18w259 : PLift ((go 2 F_n18r85 (pp F_n18r85) (ps F_n18r85) 351 0 I_n18r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n84 : Ext F_n18r85 351 0 2 :=
  (runD V_n18r85.down c_n18w259.down (by decide) (by decide))

private def F_n18r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (349, 2)]
private def I_n18r86 : List (ℕ × ℕ) := [(0, 1), (3, 7382219658), (7382219660, 7382219661), (7404891795, 7404891796), (7404891798, 14787111453), (14787111455, 14787111456)]
private def V_n18r86 : PLift (RootOK F_n18r86 I_n18r86 = true) := ⟨by decide +kernel⟩
private def c_n18w260 : PLift ((go 2 F_n18r86 (pp F_n18r86) (ps F_n18r86) 351 0 I_n18r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n85 : Ext F_n18r86 351 0 2 :=
  (runD V_n18r86.down c_n18w260.down (by decide) (by decide))

private def F_n18r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (349, 3)]
private def I_n18r87 : List (ℕ × ℕ) := [(0, 1), (3, 2576394782742), (2576394782744, 2576394782745), (2584307236455, 2584307236456), (2584307236458, 5160702019197), (5160702019199, 5160702019200)]
private def V_n18r87 : PLift (RootOK F_n18r87 I_n18r87 = true) := ⟨by decide +kernel⟩
private def c_n18w261 : PLift ((go 2 F_n18r87 (pp F_n18r87) (ps F_n18r87) 351 0 I_n18r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n86 : Ext F_n18r87 351 0 2 :=
  (runD V_n18r87.down c_n18w261.down (by decide) (by decide))

private def F_n18r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (349, 4)]
private def I_n18r88 : List (ℕ × ℕ) := [(0, 1), (3, 899161779299058), (899161779299060, 899161779299061), (901923225522795, 901923225522796), (901923225522798, 1801085004821853), (1801085004821855, 1801085004821856)]
private def V_n18r88 : PLift (RootOK F_n18r88 I_n18r88 = true) := ⟨by decide +kernel⟩
private def c_n18w262 : PLift ((go 2 F_n18r88 (pp F_n18r88) (ps F_n18r88) 351 0 I_n18r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n87 : Ext F_n18r88 351 0 2 :=
  (runD V_n18r88.down c_n18w262.down (by decide) (by decide))

private def c_n18w263 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 351 353 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (353, 1)]
private def I_n18r89 : List (ℕ × ℕ) := [(0, 1), (3, 21393186), (21393188, 21393189), (21460635, 21460636), (21460638, 42853821), (42853823, 42853824)]
private def V_n18r89 : PLift (RootOK F_n18r89 I_n18r89 = true) := ⟨by decide +kernel⟩
private def c_n18w264 : PLift ((go 2 F_n18r89 (pp F_n18r89) (ps F_n18r89) 355 0 I_n18r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n88 : Ext F_n18r89 355 0 2 :=
  (runD V_n18r89.down c_n18w264.down (by decide) (by decide))

private def F_n18r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (353, 2)]
private def I_n18r90 : List (ℕ × ℕ) := [(0, 1), (3, 7551916770), (7551916772, 7551916773), (7575604155, 7575604156), (7575604158, 15127520925), (15127520927, 15127520928)]
private def V_n18r90 : PLift (RootOK F_n18r90 I_n18r90 = true) := ⟨by decide +kernel⟩
private def c_n18w265 : PLift ((go 2 F_n18r90 (pp F_n18r90) (ps F_n18r90) 355 0 I_n18r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n89 : Ext F_n18r90 355 0 2 :=
  (runD V_n18r90.down c_n18w265.down (by decide) (by decide))

private def F_n18r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (353, 3)]
private def I_n18r91 : List (ℕ × ℕ) := [(0, 1), (3, 2665826741922), (2665826741924, 2665826741925), (2674188266715, 2674188266716), (2674188266718, 5340015008637), (5340015008639, 5340015008640)]
private def V_n18r91 : PLift (RootOK F_n18r91 I_n18r91 = true) := ⟨by decide +kernel⟩
private def c_n18w266 : PLift ((go 2 F_n18r91 (pp F_n18r91) (ps F_n18r91) 355 0 I_n18r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n90 : Ext F_n18r91 355 0 2 :=
  (runD V_n18r91.down c_n18w266.down (by decide) (by decide))

private def F_n18r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (353, 4)]
private def I_n18r92 : List (ℕ × ℕ) := [(0, 1), (3, 941036840020578), (941036840020580, 941036840020581), (943988458150395, 943988458150396), (943988458150398, 1885025298170973), (1885025298170975, 1885025298170976)]
private def V_n18r92 : PLift (RootOK F_n18r92 I_n18r92 = true) := ⟨by decide +kernel⟩
private def c_n18w267 : PLift ((go 2 F_n18r92 (pp F_n18r92) (ps F_n18r92) 355 0 I_n18r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n91 : Ext F_n18r92 355 0 2 :=
  (runD V_n18r92.down c_n18w267.down (by decide) (by decide))

private def c_n18w268 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 355 359 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (359, 1)]
private def I_n18r93 : List (ℕ × ℕ) := [(0, 1), (3, 21754752), (21754754, 21754755), (21825405, 21825406), (21825408, 43580157), (43580159, 43580160)]
private def V_n18r93 : PLift (RootOK F_n18r93 I_n18r93 = true) := ⟨by decide +kernel⟩
private def c_n18w269 : PLift ((go 2 F_n18r93 (pp F_n18r93) (ps F_n18r93) 361 0 I_n18r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n92 : Ext F_n18r93 361 0 2 :=
  (runD V_n18r93.down c_n18w269.down (by decide) (by decide))

private def F_n18r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (359, 2)]
private def I_n18r94 : List (ℕ × ℕ) := [(0, 1), (3, 7810078098), (7810078100, 7810078101), (7835320395, 7835320396), (7835320398, 15645398493), (15645398495, 15645398496)]
private def V_n18r94 : PLift (RootOK F_n18r94 I_n18r94 = true) := ⟨by decide +kernel⟩
private def c_n18w270 : PLift ((go 2 F_n18r94 (pp F_n18r94) (ps F_n18r94) 361 0 I_n18r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n93 : Ext F_n18r94 361 0 2 :=
  (runD V_n18r94.down c_n18w270.down (by decide) (by decide))

private def F_n18r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (359, 3)]
private def I_n18r95 : List (ℕ × ℕ) := [(0, 1), (3, 2803818159312), (2803818159314, 2803818159315), (2812880021805, 2812880021806), (2812880021808, 5616698181117), (5616698181119, 5616698181120)]
private def V_n18r95 : PLift (RootOK F_n18r95 I_n18r95 = true) := ⟨by decide +kernel⟩
private def c_n18w271 : PLift ((go 2 F_n18r95 (pp F_n18r95) (ps F_n18r95) 361 0 I_n18r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n94 : Ext F_n18r95 361 0 2 :=
  (runD V_n18r95.down c_n18w271.down (by decide) (by decide))

private def F_n18r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (359, 4)]
private def I_n18r96 : List (ℕ × ℕ) := [(0, 1), (3, 1006570719315138), (1006570719315140, 1006570719315141), (1009823927827995, 1009823927827996), (1009823927827998, 2016394647143133), (2016394647143135, 2016394647143136)]
private def V_n18r96 : PLift (RootOK F_n18r96 I_n18r96 = true) := ⟨by decide +kernel⟩
private def c_n18w272 : PLift ((go 2 F_n18r96 (pp F_n18r96) (ps F_n18r96) 361 0 I_n18r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n95 : Ext F_n18r96 361 0 2 :=
  (runD V_n18r96.down c_n18w272.down (by decide) (by decide))

private def c_n18w273 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 361 367 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (367, 1)]
private def I_n18r97 : List (ℕ × ℕ) := [(0, 1), (3, 22236840), (22236842, 22236843), (22311765, 22311766), (22311768, 44548605), (44548607, 44548608)]
private def V_n18r97 : PLift (RootOK F_n18r97 I_n18r97 = true) := ⟨by decide +kernel⟩
private def c_n18w274 : PLift ((go 2 F_n18r97 (pp F_n18r97) (ps F_n18r97) 369 0 I_n18r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n96 : Ext F_n18r97 369 0 2 :=
  (runD V_n18r97.down c_n18w274.down (by decide) (by decide))

private def F_n18r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (367, 2)]
private def I_n18r98 : List (ℕ × ℕ) := [(0, 1), (3, 8161042434), (8161042436, 8161042437), (8188417755, 8188417756), (8188417758, 16349460189), (16349460191, 16349460192)]
private def V_n18r98 : PLift (RootOK F_n18r98 I_n18r98 = true) := ⟨by decide +kernel⟩
private def c_n18w275 : PLift ((go 2 F_n18r98 (pp F_n18r98) (ps F_n18r98) 369 0 I_n18r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n97 : Ext F_n18r98 369 0 2 :=
  (runD V_n18r98.down c_n18w275.down (by decide) (by decide))

private def F_n18r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (367, 3)]
private def I_n18r99 : List (ℕ × ℕ) := [(0, 1), (3, 2995102695432), (2995102695434, 2995102695435), (3005149316085, 3005149316086), (3005149316088, 6000252011517), (6000252011519, 6000252011520)]
private def V_n18r99 : PLift (RootOK F_n18r99 I_n18r99 = true) := ⟨by decide +kernel⟩
private def c_n18w276 : PLift ((go 2 F_n18r99 (pp F_n18r99) (ps F_n18r99) 369 0 I_n18r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n98 : Ext F_n18r99 369 0 2 :=
  (runD V_n18r99.down c_n18w276.down (by decide) (by decide))

private def F_n18r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (367, 4)]
private def I_n18r100 : List (ℕ × ℕ) := [(0, 1), (3, 1099202689345698), (1099202689345700, 1099202689345701), (1102889799003195, 1102889799003196), (1102889799003198, 2202092488348893), (2202092488348895, 2202092488348896)]
private def V_n18r100 : PLift (RootOK F_n18r100 I_n18r100 = true) := ⟨by decide +kernel⟩
private def c_n18w277 : PLift ((go 2 F_n18r100 (pp F_n18r100) (ps F_n18r100) 369 0 I_n18r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n99 : Ext F_n18r100 369 0 2 :=
  (runD V_n18r100.down c_n18w277.down (by decide) (by decide))

private def c_n18w278 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 369 373 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (373, 1)]
private def I_n18r101 : List (ℕ × ℕ) := [(0, 1), (3, 22598406), (22598408, 22598409), (22676535, 22676536), (22676538, 45274941), (45274943, 45274944)]
private def V_n18r101 : PLift (RootOK F_n18r101 I_n18r101 = true) := ⟨by decide +kernel⟩
private def c_n18w279 : PLift ((go 2 F_n18r101 (pp F_n18r101) (ps F_n18r101) 375 0 I_n18r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n100 : Ext F_n18r101 375 0 2 :=
  (runD V_n18r101.down c_n18w279.down (by decide) (by decide))

private def F_n18r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (373, 2)]
private def I_n18r102 : List (ℕ × ℕ) := [(0, 1), (3, 8429327610), (8429327612, 8429327613), (8458347555, 8458347556), (8458347558, 16887675165), (16887675167, 16887675168)]
private def V_n18r102 : PLift (RootOK F_n18r102 I_n18r102 = true) := ⟨by decide +kernel⟩
private def c_n18w280 : PLift ((go 2 F_n18r102 (pp F_n18r102) (ps F_n18r102) 375 0 I_n18r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n101 : Ext F_n18r102 375 0 2 :=
  (runD V_n18r102.down c_n18w280.down (by decide) (by decide))

private def F_n18r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (373, 3)]
private def I_n18r103 : List (ℕ × ℕ) := [(0, 1), (3, 3144139320702), (3144139320704, 3144139320705), (3154963638015, 3154963638016), (3154963638018, 6299102958717), (6299102958719, 6299102958720)]
private def V_n18r103 : PLift (RootOK F_n18r103 I_n18r103 = true) := ⟨by decide +kernel⟩
private def c_n18w281 : PLift ((go 2 F_n18r103 (pp F_n18r103) (ps F_n18r103) 375 0 I_n18r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n102 : Ext F_n18r103 375 0 2 :=
  (runD V_n18r103.down c_n18w281.down (by decide) (by decide))

private def F_n18r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (373, 4)]
private def I_n18r104 : List (ℕ × ℕ) := [(0, 1), (3, 1172763966744018), (1172763966744020, 1172763966744021), (1176801436979595, 1176801436979596), (1176801436979598, 2349565403723613), (2349565403723615, 2349565403723616)]
private def V_n18r104 : PLift (RootOK F_n18r104 I_n18r104 = true) := ⟨by decide +kernel⟩
private def c_n18w282 : PLift ((go 2 F_n18r104 (pp F_n18r104) (ps F_n18r104) 375 0 I_n18r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n103 : Ext F_n18r104 375 0 2 :=
  (runD V_n18r104.down c_n18w282.down (by decide) (by decide))

private def c_n18w283 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 375 379 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (379, 1)]
private def I_n18r105 : List (ℕ × ℕ) := [(0, 1), (3, 22959972), (22959974, 22959975), (23041305, 23041306), (23041308, 46001277), (46001279, 46001280)]
private def V_n18r105 : PLift (RootOK F_n18r105 I_n18r105 = true) := ⟨by decide +kernel⟩
private def c_n18w284 : PLift ((go 2 F_n18r105 (pp F_n18r105) (ps F_n18r105) 381 0 I_n18r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n104 : Ext F_n18r105 381 0 2 :=
  (runD V_n18r105.down c_n18w284.down (by decide) (by decide))

private def F_n18r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (379, 2)]
private def I_n18r106 : List (ℕ × ℕ) := [(0, 1), (3, 8701951578), (8701951580, 8701951581), (8732654595, 8732654596), (8732654598, 17434606173), (17434606175, 17434606176)]
private def V_n18r106 : PLift (RootOK F_n18r106 I_n18r106 = true) := ⟨by decide +kernel⟩
private def c_n18w285 : PLift ((go 2 F_n18r106 (pp F_n18r106) (ps F_n18r106) 381 0 I_n18r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n105 : Ext F_n18r106 381 0 2 :=
  (runD V_n18r106.down c_n18w285.down (by decide) (by decide))

private def F_n18r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (379, 3)]
private def I_n18r107 : List (ℕ × ℕ) := [(0, 1), (3, 3298039770252), (3298039770254, 3298039770255), (3309676091505, 3309676091506), (3309676091508, 6607715861757), (6607715861759, 6607715861760)]
private def V_n18r107 : PLift (RootOK F_n18r107 I_n18r107 = true) := ⟨by decide +kernel⟩
private def c_n18w286 : PLift ((go 2 F_n18r107 (pp F_n18r107) (ps F_n18r107) 381 0 I_n18r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n106 : Ext F_n18r107 381 0 2 :=
  (runD V_n18r107.down c_n18w286.down (by decide) (by decide))

private def F_n18r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (379, 4)]
private def I_n18r108 : List (ℕ × ℕ) := [(0, 1), (3, 1249957073047698), (1249957073047700, 1249957073047701), (1254367238680395, 1254367238680396), (1254367238680398, 2504324311728093), (2504324311728095, 2504324311728096)]
private def V_n18r108 : PLift (RootOK F_n18r108 I_n18r108 = true) := ⟨by decide +kernel⟩
private def c_n18w287 : PLift ((go 2 F_n18r108 (pp F_n18r108) (ps F_n18r108) 381 0 I_n18r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n107 : Ext F_n18r108 381 0 2 :=
  (runD V_n18r108.down c_n18w287.down (by decide) (by decide))

private def c_n18w288 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 381 383 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (383, 1)]
private def I_n18r109 : List (ℕ × ℕ) := [(0, 1), (3, 23201016), (23201018, 23201019), (23284485, 23284486), (23284488, 46485501), (46485503, 46485504)]
private def V_n18r109 : PLift (RootOK F_n18r109 I_n18r109 = true) := ⟨by decide +kernel⟩
private def c_n18w289 : PLift ((go 2 F_n18r109 (pp F_n18r109) (ps F_n18r109) 385 0 I_n18r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n108 : Ext F_n18r109 385 0 2 :=
  (runD V_n18r109.down c_n18w289.down (by decide) (by decide))

private def F_n18r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (383, 2)]
private def I_n18r110 : List (ℕ × ℕ) := [(0, 1), (3, 8886111330), (8886111332, 8886111333), (8917957755, 8917957756), (8917957758, 17804069085), (17804069087, 17804069088)]
private def V_n18r110 : PLift (RootOK F_n18r110 I_n18r110 = true) := ⟨by decide +kernel⟩
private def c_n18w290 : PLift ((go 2 F_n18r110 (pp F_n18r110) (ps F_n18r110) 385 0 I_n18r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n109 : Ext F_n18r110 385 0 2 :=
  (runD V_n18r110.down c_n18w290.down (by decide) (by decide))

private def F_n18r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (383, 3)]
private def I_n18r111 : List (ℕ × ℕ) := [(0, 1), (3, 3403380761592), (3403380761594, 3403380761595), (3415577820165, 3415577820166), (3415577820168, 6818958581757), (6818958581759, 6818958581760)]
private def V_n18r111 : PLift (RootOK F_n18r111 I_n18r111 = true) := ⟨by decide +kernel⟩
private def c_n18w291 : PLift ((go 2 F_n18r111 (pp F_n18r111) (ps F_n18r111) 385 0 I_n18r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n110 : Ext F_n18r111 385 0 2 :=
  (runD V_n18r111.down c_n18w291.down (by decide) (by decide))

private def F_n18r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (383, 4)]
private def I_n18r112 : List (ℕ × ℕ) := [(0, 1), (3, 1303494831811938), (1303494831811940, 1303494831811941), (1308166305123195, 1308166305123196), (1308166305123198, 2611661136935133), (2611661136935135, 2611661136935136)]
private def V_n18r112 : PLift (RootOK F_n18r112 I_n18r112 = true) := ⟨by decide +kernel⟩
private def c_n18w292 : PLift ((go 2 F_n18r112 (pp F_n18r112) (ps F_n18r112) 385 0 I_n18r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n111 : Ext F_n18r112 385 0 2 :=
  (runD V_n18r112.down c_n18w292.down (by decide) (by decide))

private def c_n18w293 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 385 389 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (389, 1)]
private def I_n18r113 : List (ℕ × ℕ) := [(0, 1), (3, 23562582), (23562584, 23562585), (23649255, 23649256), (23649258, 47211837), (47211839, 47211840)]
private def V_n18r113 : PLift (RootOK F_n18r113 I_n18r113 = true) := ⟨by decide +kernel⟩
private def c_n18w294 : PLift ((go 2 F_n18r113 (pp F_n18r113) (ps F_n18r113) 391 0 I_n18r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n112 : Ext F_n18r113 391 0 2 :=
  (runD V_n18r113.down c_n18w294.down (by decide) (by decide))

private def F_n18r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (389, 2)]
private def I_n18r114 : List (ℕ × ℕ) := [(0, 1), (3, 9165966618), (9165966620, 9165966621), (9199560195, 9199560196), (9199560198, 18365526813), (18365526815, 18365526816)]
private def V_n18r114 : PLift (RootOK F_n18r114 I_n18r114 = true) := ⟨by decide +kernel⟩
private def c_n18w295 : PLift ((go 2 F_n18r114 (pp F_n18r114) (ps F_n18r114) 391 0 I_n18r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n113 : Ext F_n18r114 391 0 2 :=
  (runD V_n18r114.down c_n18w295.down (by decide) (by decide))

private def F_n18r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (389, 3)]
private def I_n18r115 : List (ℕ × ℕ) := [(0, 1), (3, 3565561136622), (3565561136624, 3565561136625), (3578628915855, 3578628915856), (3578628915858, 7144190052477), (7144190052479, 7144190052480)]
private def V_n18r115 : PLift (RootOK F_n18r115 I_n18r115 = true) := ⟨by decide +kernel⟩
private def c_n18w296 : PLift ((go 2 F_n18r115 (pp F_n18r115) (ps F_n18r115) 391 0 I_n18r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n114 : Ext F_n18r115 391 0 2 :=
  (runD V_n18r115.down c_n18w296.down (by decide) (by decide))

private def F_n18r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (389, 4)]
private def I_n18r116 : List (ℕ × ℕ) := [(0, 1), (3, 1387003282268178), (1387003282268180, 1387003282268181), (1392086648267595, 1392086648267596), (1392086648267598, 2779089930535773), (2779089930535775, 2779089930535776)]
private def V_n18r116 : PLift (RootOK F_n18r116 I_n18r116 = true) := ⟨by decide +kernel⟩
private def c_n18w297 : PLift ((go 2 F_n18r116 (pp F_n18r116) (ps F_n18r116) 391 0 I_n18r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n115 : Ext F_n18r116 391 0 2 :=
  (runD V_n18r116.down c_n18w297.down (by decide) (by decide))

private def c_n18w298 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 391 397 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (397, 1)]
private def I_n18r117 : List (ℕ × ℕ) := [(0, 1), (3, 24044670), (24044672, 24044673), (24135615, 24135616), (24135618, 48180285), (48180287, 48180288)]
private def V_n18r117 : PLift (RootOK F_n18r117 I_n18r117 = true) := ⟨by decide +kernel⟩
private def c_n18w299 : PLift ((go 2 F_n18r117 (pp F_n18r117) (ps F_n18r117) 399 0 I_n18r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n116 : Ext F_n18r117 399 0 2 :=
  (runD V_n18r117.down c_n18w299.down (by decide) (by decide))

private def F_n18r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (397, 2)]
private def I_n18r118 : List (ℕ × ℕ) := [(0, 1), (3, 9545856234), (9545856236, 9545856237), (9581839155, 9581839156), (9581839158, 19127695389), (19127695391, 19127695392)]
private def V_n18r118 : PLift (RootOK F_n18r118 I_n18r118 = true) := ⟨by decide +kernel⟩
private def c_n18w300 : PLift ((go 2 F_n18r118 (pp F_n18r118) (ps F_n18r118) 399 0 I_n18r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n117 : Ext F_n18r118 399 0 2 :=
  (runD V_n18r118.down c_n18w300.down (by decide) (by decide))

private def F_n18r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (397, 3)]
private def I_n18r119 : List (ℕ × ℕ) := [(0, 1), (3, 3789705047142), (3789705047144, 3789705047145), (3803990144535, 3803990144536), (3803990144538, 7593695191677), (7593695191679, 7593695191680)]
private def V_n18r119 : PLift (RootOK F_n18r119 I_n18r119 = true) := ⟨by decide +kernel⟩
private def c_n18w301 : PLift ((go 2 F_n18r119 (pp F_n18r119) (ps F_n18r119) 399 0 I_n18r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n118 : Ext F_n18r119 399 0 2 :=
  (runD V_n18r119.down c_n18w301.down (by decide) (by decide))

private def F_n18r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (397, 4)]
private def I_n18r120 : List (ℕ × ℕ) := [(0, 1), (3, 1504512903837618), (1504512903837620, 1504512903837621), (1510184087380395, 1510184087380396), (1510184087380398, 3014696991218013), (3014696991218015, 3014696991218016)]
private def V_n18r120 : PLift (RootOK F_n18r120 I_n18r120 = true) := ⟨by decide +kernel⟩
private def c_n18w302 : PLift ((go 2 F_n18r120 (pp F_n18r120) (ps F_n18r120) 399 0 I_n18r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n119 : Ext F_n18r120 399 0 2 :=
  (runD V_n18r120.down c_n18w302.down (by decide) (by decide))

private def c_n18w303 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 399 401 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (401, 1)]
private def I_n18r121 : List (ℕ × ℕ) := [(0, 1), (3, 24285714), (24285716, 24285717), (24378795, 24378796), (24378798, 48664509), (48664511, 48664512)]
private def V_n18r121 : PLift (RootOK F_n18r121 I_n18r121 = true) := ⟨by decide +kernel⟩
private def c_n18w304 : PLift ((go 2 F_n18r121 (pp F_n18r121) (ps F_n18r121) 403 0 I_n18r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n120 : Ext F_n18r121 403 0 2 :=
  (runD V_n18r121.down c_n18w304.down (by decide) (by decide))

private def F_n18r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (401, 2)]
private def I_n18r122 : List (ℕ × ℕ) := [(0, 1), (3, 9738693570), (9738693572, 9738693573), (9775896795, 9775896796), (9775896798, 19514590365), (19514590367, 19514590368)]
private def V_n18r122 : PLift (RootOK F_n18r122 I_n18r122 = true) := ⟨by decide +kernel⟩
private def c_n18w305 : PLift ((go 2 F_n18r122 (pp F_n18r122) (ps F_n18r122) 403 0 I_n18r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n121 : Ext F_n18r122 403 0 2 :=
  (runD V_n18r122.down c_n18w305.down (by decide) (by decide))

private def F_n18r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (401, 3)]
private def I_n18r123 : List (ℕ × ℕ) := [(0, 1), (3, 3905216243826), (3905216243828, 3905216243829), (3920134614795, 3920134614796), (3920134614798, 7825350858621), (7825350858623, 7825350858624)]
private def V_n18r123 : PLift (RootOK F_n18r123 I_n18r123 = true) := ⟨by decide +kernel⟩
private def c_n18w306 : PLift ((go 2 F_n18r123 (pp F_n18r123) (ps F_n18r123) 403 0 I_n18r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n122 : Ext F_n18r123 403 0 2 :=
  (runD V_n18r123.down c_n18w306.down (by decide) (by decide))

private def F_n18r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (401, 4)]
private def I_n18r124 : List (ℕ × ℕ) := [(0, 1), (3, 1565991713896482), (1565991713896484, 1565991713896485), (1571973980532795, 1571973980532796), (1571973980532798, 3137965694429277), (3137965694429279, 3137965694429280)]
private def V_n18r124 : PLift (RootOK F_n18r124 I_n18r124 = true) := ⟨by decide +kernel⟩
private def c_n18w307 : PLift ((go 2 F_n18r124 (pp F_n18r124) (ps F_n18r124) 403 0 I_n18r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n123 : Ext F_n18r124 403 0 2 :=
  (runD V_n18r124.down c_n18w307.down (by decide) (by decide))

private def c_n18w308 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 403 409 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (409, 1)]
private def I_n18r125 : List (ℕ × ℕ) := [(0, 1), (3, 24767802), (24767804, 24767805), (24865155, 24865156), (24865158, 49632957), (49632959, 49632960)]
private def V_n18r125 : PLift (RootOK F_n18r125 I_n18r125 = true) := ⟨by decide +kernel⟩
private def c_n18w309 : PLift ((go 2 F_n18r125 (pp F_n18r125) (ps F_n18r125) 411 0 I_n18r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n124 : Ext F_n18r125 411 0 2 :=
  (runD V_n18r125.down c_n18w309.down (by decide) (by decide))

private def F_n18r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (409, 2)]
private def I_n18r126 : List (ℕ × ℕ) := [(0, 1), (3, 10130153298), (10130153300, 10130153301), (10169848395, 10169848396), (10169848398, 20300001693), (20300001695, 20300001696)]
private def V_n18r126 : PLift (RootOK F_n18r126 I_n18r126 = true) := ⟨by decide +kernel⟩
private def c_n18w310 : PLift ((go 2 F_n18r126 (pp F_n18r126) (ps F_n18r126) 411 0 I_n18r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n125 : Ext F_n18r126 411 0 2 :=
  (runD V_n18r126.down c_n18w310.down (by decide) (by decide))

private def F_n18r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (409, 3)]
private def I_n18r127 : List (ℕ × ℕ) := [(0, 1), (3, 4143232821162), (4143232821164, 4143232821165), (4159467993555, 4159467993556), (4159467993558, 8302700814717), (8302700814719, 8302700814720)]
private def V_n18r127 : PLift (RootOK F_n18r127 I_n18r127 = true) := ⟨by decide +kernel⟩
private def c_n18w311 : PLift ((go 2 F_n18r127 (pp F_n18r127) (ps F_n18r127) 411 0 I_n18r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n126 : Ext F_n18r127 411 0 2 :=
  (runD V_n18r127.down c_n18w311.down (by decide) (by decide))

private def F_n18r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (409, 4)]
private def I_n18r128 : List (ℕ × ℕ) := [(0, 1), (3, 1694582223977538), (1694582223977540, 1694582223977541), (1701222409363995, 1701222409363996), (1701222409363998, 3395804633341533), (3395804633341535, 3395804633341536)]
private def V_n18r128 : PLift (RootOK F_n18r128 I_n18r128 = true) := ⟨by decide +kernel⟩
private def c_n18w312 : PLift ((go 2 F_n18r128 (pp F_n18r128) (ps F_n18r128) 411 0 I_n18r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n127 : Ext F_n18r128 411 0 2 :=
  (runD V_n18r128.down c_n18w312.down (by decide) (by decide))

private def c_n18w313 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 411 419 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (419, 1)]
private def I_n18r129 : List (ℕ × ℕ) := [(0, 1), (3, 25370412), (25370414, 25370415), (25473105, 25473106), (25473108, 50843517), (50843519, 50843520)]
private def V_n18r129 : PLift (RootOK F_n18r129 I_n18r129 = true) := ⟨by decide +kernel⟩
private def c_n18w314 : PLift ((go 2 F_n18r129 (pp F_n18r129) (ps F_n18r129) 421 0 I_n18r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n128 : Ext F_n18r129 421 0 2 :=
  (runD V_n18r129.down c_n18w314.down (by decide) (by decide))

private def F_n18r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (419, 2)]
private def I_n18r130 : List (ℕ × ℕ) := [(0, 1), (3, 10630324938), (10630324940, 10630324941), (10673230995, 10673230996), (10673230998, 21303555933), (21303555935, 21303555936)]
private def V_n18r130 : PLift (RootOK F_n18r130 I_n18r130 = true) := ⟨by decide +kernel⟩
private def c_n18w315 : PLift ((go 2 F_n18r130 (pp F_n18r130) (ps F_n18r130) 421 0 I_n18r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n129 : Ext F_n18r130 421 0 2 :=
  (runD V_n18r130.down c_n18w315.down (by decide) (by decide))

private def F_n18r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (419, 3)]
private def I_n18r131 : List (ℕ × ℕ) := [(0, 1), (3, 4454106271332), (4454106271334, 4454106271335), (4472083786905, 4472083786906), (4472083786908, 8926190058237), (8926190058239, 8926190058240)]
private def V_n18r131 : PLift (RootOK F_n18r131 I_n18r131 = true) := ⟨by decide +kernel⟩
private def c_n18w316 : PLift ((go 2 F_n18r131 (pp F_n18r131) (ps F_n18r131) 421 0 I_n18r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n130 : Ext F_n18r131 421 0 2 :=
  (runD V_n18r131.down c_n18w316.down (by decide) (by decide))

private def F_n18r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (419, 4)]
private def I_n18r132 : List (ℕ × ℕ) := [(0, 1), (3, 1866270527810418), (1866270527810420, 1866270527810421), (1873803106713195, 1873803106713196), (1873803106713198, 3740073634523613), (3740073634523615, 3740073634523616)]
private def V_n18r132 : PLift (RootOK F_n18r132 I_n18r132 = true) := ⟨by decide +kernel⟩
private def c_n18w317 : PLift ((go 2 F_n18r132 (pp F_n18r132) (ps F_n18r132) 421 0 I_n18r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n131 : Ext F_n18r132 421 0 2 :=
  (runD V_n18r132.down c_n18w317.down (by decide) (by decide))

private def F_n18r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (421, 1)]
private def I_n18r133 : List (ℕ × ℕ) := [(0, 1), (3, 25490934), (25490936, 25490937), (25594695, 25594696), (25594698, 51085629), (51085631, 51085632)]
private def V_n18r133 : PLift (RootOK F_n18r133 I_n18r133 = true) := ⟨by decide +kernel⟩
private def c_n18w318 : PLift ((go 2 F_n18r133 (pp F_n18r133) (ps F_n18r133) 423 0 I_n18r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n132 : Ext F_n18r133 423 0 2 :=
  (runD V_n18r133.down c_n18w318.down (by decide) (by decide))

private def F_n18r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (421, 2)]
private def I_n18r134 : List (ℕ × ℕ) := [(0, 1), (3, 10731805530), (10731805532, 10731805533), (10775366595, 10775366596), (10775366598, 21507172125), (21507172127, 21507172128)]
private def V_n18r134 : PLift (RootOK F_n18r134 I_n18r134 = true) := ⟨by decide +kernel⟩
private def c_n18w319 : PLift ((go 2 F_n18r134 (pp F_n18r134) (ps F_n18r134) 423 0 I_n18r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n133 : Ext F_n18r134 423 0 2 :=
  (runD V_n18r134.down c_n18w319.down (by decide) (by decide))

private def F_n18r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (421, 3)]
private def I_n18r135 : List (ℕ × ℕ) := [(0, 1), (3, 4518090250446), (4518090250448, 4518090250449), (4536429336495, 4536429336496), (4536429336498, 9054519586941), (9054519586943, 9054519586944)]
private def V_n18r135 : PLift (RootOK F_n18r135 I_n18r135 = true) := ⟨by decide +kernel⟩
private def c_n18w320 : PLift ((go 2 F_n18r135 (pp F_n18r135) (ps F_n18r135) 423 0 I_n18r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n134 : Ext F_n18r135 423 0 2 :=
  (runD V_n18r135.down c_n18w320.down (by decide) (by decide))

private def F_n18r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (421, 4)]
private def I_n18r136 : List (ℕ × ℕ) := [(0, 1), (3, 1902115995560082), (1902115995560084, 1902115995560085), (1909836750664395, 1909836750664396), (1909836750664398, 3811952746224477), (3811952746224479, 3811952746224480)]
private def V_n18r136 : PLift (RootOK F_n18r136 I_n18r136 = true) := ⟨by decide +kernel⟩
private def c_n18w321 : PLift ((go 2 F_n18r136 (pp F_n18r136) (ps F_n18r136) 423 0 I_n18r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n135 : Ext F_n18r136 423 0 2 :=
  (runD V_n18r136.down c_n18w321.down (by decide) (by decide))

private def c_n18w322 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 423 431 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (431, 1)]
private def I_n18r137 : List (ℕ × ℕ) := [(0, 1), (3, 26093544), (26093546, 26093547), (26202645, 26202646), (26202648, 52296189), (52296191, 52296192)]
private def V_n18r137 : PLift (RootOK F_n18r137 I_n18r137 = true) := ⟨by decide +kernel⟩
private def c_n18w323 : PLift ((go 2 F_n18r137 (pp F_n18r137) (ps F_n18r137) 433 0 I_n18r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n136 : Ext F_n18r137 433 0 2 :=
  (runD V_n18r137.down c_n18w323.down (by decide) (by decide))

private def F_n18r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (431, 2)]
private def I_n18r138 : List (ℕ × ℕ) := [(0, 1), (3, 11246439810), (11246439812, 11246439813), (11293339995, 11293339996), (11293339998, 22539779805), (22539779807, 22539779808)]
private def V_n18r138 : PLift (RootOK F_n18r138 I_n18r138 = true) := ⟨by decide +kernel⟩
private def c_n18w324 : PLift ((go 2 F_n18r138 (pp F_n18r138) (ps F_n18r138) 433 0 I_n18r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n137 : Ext F_n18r138 433 0 2 :=
  (runD V_n18r138.down c_n18w324.down (by decide) (by decide))

private def F_n18r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (431, 3)]
private def I_n18r139 : List (ℕ × ℕ) := [(0, 1), (3, 4847215680456), (4847215680458, 4847215680459), (4867429537845, 4867429537846), (4867429537848, 9714645218301), (9714645218303, 9714645218304)]
private def V_n18r139 : PLift (RootOK F_n18r139 I_n18r139 = true) := ⟨by decide +kernel⟩
private def c_n18w325 : PLift ((go 2 F_n18r139 (pp F_n18r139) (ps F_n18r139) 433 0 I_n18r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n138 : Ext F_n18r139 433 0 2 :=
  (runD V_n18r139.down c_n18w325.down (by decide) (by decide))

private def F_n18r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (431, 4)]
private def I_n18r140 : List (ℕ × ℕ) := [(0, 1), (3, 2089149958398882), (2089149958398884, 2089149958398885), (2097862130811195, 2097862130811196), (2097862130811198, 4187012089210077), (4187012089210079, 4187012089210080)]
private def V_n18r140 : PLift (RootOK F_n18r140 I_n18r140 = true) := ⟨by decide +kernel⟩
private def c_n18w326 : PLift ((go 2 F_n18r140 (pp F_n18r140) (ps F_n18r140) 433 0 I_n18r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n139 : Ext F_n18r140 433 0 2 :=
  (runD V_n18r140.down c_n18w326.down (by decide) (by decide))

private def F_n18r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (433, 1)]
private def I_n18r141 : List (ℕ × ℕ) := [(0, 1), (3, 26214066), (26214068, 26214069), (26324235, 26324236), (26324238, 52538301), (52538303, 52538304)]
private def V_n18r141 : PLift (RootOK F_n18r141 I_n18r141 = true) := ⟨by decide +kernel⟩
private def c_n18w327 : PLift ((go 2 F_n18r141 (pp F_n18r141) (ps F_n18r141) 435 0 I_n18r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n140 : Ext F_n18r141 435 0 2 :=
  (runD V_n18r141.down c_n18w327.down (by decide) (by decide))

private def F_n18r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (433, 2)]
private def I_n18r142 : List (ℕ × ℕ) := [(0, 1), (3, 11350812930), (11350812932, 11350812933), (11398393755, 11398393756), (11398393758, 22749206685), (22749206687, 22749206688)]
private def V_n18r142 : PLift (RootOK F_n18r142 I_n18r142 = true) := ⟨by decide +kernel⟩
private def c_n18w328 : PLift ((go 2 F_n18r142 (pp F_n18r142) (ps F_n18r142) 435 0 I_n18r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n141 : Ext F_n18r142 435 0 2 :=
  (runD V_n18r142.down c_n18w328.down (by decide) (by decide))

private def F_n18r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (433, 3)]
private def I_n18r143 : List (ℕ × ℕ) := [(0, 1), (3, 4914902121042), (4914902121044, 4914902121045), (4935504495915, 4935504495916), (4935504495918, 9850406616957), (9850406616959, 9850406616960)]
private def V_n18r143 : PLift (RootOK F_n18r143 I_n18r143 = true) := ⟨by decide +kernel⟩
private def c_n18w329 : PLift ((go 2 F_n18r143 (pp F_n18r143) (ps F_n18r143) 435 0 I_n18r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n142 : Ext F_n18r143 435 0 2 :=
  (runD V_n18r143.down c_n18w329.down (by decide) (by decide))

private def F_n18r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (433, 4)]
private def I_n18r144 : List (ℕ × ℕ) := [(0, 1), (3, 2128152618533538), (2128152618533540, 2128152618533541), (2137073446731195, 2137073446731196), (2137073446731198, 4265226065264733), (4265226065264735, 4265226065264736)]
private def V_n18r144 : PLift (RootOK F_n18r144 I_n18r144 = true) := ⟨by decide +kernel⟩
private def c_n18w330 : PLift ((go 2 F_n18r144 (pp F_n18r144) (ps F_n18r144) 435 0 I_n18r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n143 : Ext F_n18r144 435 0 2 :=
  (runD V_n18r144.down c_n18w330.down (by decide) (by decide))

private def c_n18w331 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 435 439 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (439, 1)]
private def I_n18r145 : List (ℕ × ℕ) := [(0, 1), (3, 26575632), (26575634, 26575635), (26689005, 26689006), (26689008, 53264637), (53264639, 53264640)]
private def V_n18r145 : PLift (RootOK F_n18r145 I_n18r145 = true) := ⟨by decide +kernel⟩
private def c_n18w332 : PLift ((go 2 F_n18r145 (pp F_n18r145) (ps F_n18r145) 441 0 I_n18r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n144 : Ext F_n18r145 441 0 2 :=
  (runD V_n18r145.down c_n18w332.down (by decide) (by decide))

private def F_n18r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (439, 2)]
private def I_n18r146 : List (ℕ × ℕ) := [(0, 1), (3, 11666824818), (11666824820, 11666824821), (11716473195, 11716473196), (11716473198, 23383298013), (23383298015, 23383298016)]
private def V_n18r146 : PLift (RootOK F_n18r146 I_n18r146 = true) := ⟨by decide +kernel⟩
private def c_n18w333 : PLift ((go 2 F_n18r146 (pp F_n18r146) (ps F_n18r146) 441 0 I_n18r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n145 : Ext F_n18r146 441 0 2 :=
  (runD V_n18r146.down c_n18w333.down (by decide) (by decide))

private def F_n18r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (439, 3)]
private def I_n18r147 : List (ℕ × ℕ) := [(0, 1), (3, 5121736217472), (5121736217474, 5121736217475), (5143531732605, 5143531732606), (5143531732608, 10265267950077), (10265267950079, 10265267950080)]
private def V_n18r147 : PLift (RootOK F_n18r147 I_n18r147 = true) := ⟨by decide +kernel⟩
private def c_n18w334 : PLift ((go 2 F_n18r147 (pp F_n18r147) (ps F_n18r147) 441 0 I_n18r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n146 : Ext F_n18r147 441 0 2 :=
  (runD V_n18r147.down c_n18w334.down (by decide) (by decide))

private def F_n18r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (439, 4)]
private def I_n18r148 : List (ℕ × ℕ) := [(0, 1), (3, 2248442199592578), (2248442199592580, 2248442199592581), (2258010430613595, 2258010430613596), (2258010430613598, 4506452630206173), (4506452630206175, 4506452630206176)]
private def V_n18r148 : PLift (RootOK F_n18r148 I_n18r148 = true) := ⟨by decide +kernel⟩
private def c_n18w335 : PLift ((go 2 F_n18r148 (pp F_n18r148) (ps F_n18r148) 441 0 I_n18r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n147 : Ext F_n18r148 441 0 2 :=
  (runD V_n18r148.down c_n18w335.down (by decide) (by decide))

private def c_n18w336 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 441 443 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (443, 1)]
private def I_n18r149 : List (ℕ × ℕ) := [(0, 1), (3, 26816676), (26816678, 26816679), (26932185, 26932186), (26932188, 53748861), (53748863, 53748864)]
private def V_n18r149 : PLift (RootOK F_n18r149 I_n18r149 = true) := ⟨by decide +kernel⟩
private def c_n18w337 : PLift ((go 2 F_n18r149 (pp F_n18r149) (ps F_n18r149) 445 0 I_n18r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n148 : Ext F_n18r149 445 0 2 :=
  (runD V_n18r149.down c_n18w337.down (by decide) (by decide))

private def F_n18r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (443, 2)]
private def I_n18r150 : List (ℕ × ℕ) := [(0, 1), (3, 11879909850), (11879909852, 11879909853), (11930957955, 11930957956), (11930957958, 23810867805), (23810867807, 23810867808)]
private def V_n18r150 : PLift (RootOK F_n18r150 I_n18r150 = true) := ⟨by decide +kernel⟩
private def c_n18w338 : PLift ((go 2 F_n18r150 (pp F_n18r150) (ps F_n18r150) 445 0 I_n18r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n149 : Ext F_n18r150 445 0 2 :=
  (runD V_n18r150.down c_n18w338.down (by decide) (by decide))

private def F_n18r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (443, 3)]
private def I_n18r151 : List (ℕ × ℕ) := [(0, 1), (3, 5262800185932), (5262800185934, 5262800185935), (5285414374065, 5285414374066), (5285414374068, 10548214559997), (10548214559999, 10548214560000)]
private def V_n18r151 : PLift (RootOK F_n18r151 I_n18r151 = true) := ⟨by decide +kernel⟩
private def c_n18w339 : PLift ((go 2 F_n18r151 (pp F_n18r151) (ps F_n18r151) 445 0 I_n18r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n150 : Ext F_n18r151 445 0 2 :=
  (runD V_n18r151.down c_n18w339.down (by decide) (by decide))

private def F_n18r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (443, 4)]
private def I_n18r152 : List (ℕ × ℕ) := [(0, 1), (3, 2331420482490258), (2331420482490260, 2331420482490261), (2341438567710795, 2341438567710796), (2341438567710798, 4672859050201053), (4672859050201055, 4672859050201056)]
private def V_n18r152 : PLift (RootOK F_n18r152 I_n18r152 = true) := ⟨by decide +kernel⟩
private def c_n18w340 : PLift ((go 2 F_n18r152 (pp F_n18r152) (ps F_n18r152) 445 0 I_n18r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n151 : Ext F_n18r152 445 0 2 :=
  (runD V_n18r152.down c_n18w340.down (by decide) (by decide))

private def c_n18w341 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 445 449 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (449, 1)]
private def I_n18r153 : List (ℕ × ℕ) := [(0, 1), (3, 27178242), (27178244, 27178245), (27296955, 27296956), (27296958, 54475197), (54475199, 54475200)]
private def V_n18r153 : PLift (RootOK F_n18r153 I_n18r153 = true) := ⟨by decide +kernel⟩
private def c_n18w342 : PLift ((go 2 F_n18r153 (pp F_n18r153) (ps F_n18r153) 451 0 I_n18r153 [[209, 203, 200, 195, 72, 36, 15, 12, 2, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n152 : Ext F_n18r153 451 0 2 :=
  (runD V_n18r153.down c_n18w342.down (by decide) (by decide))

private def F_n18r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (449, 2)]
private def I_n18r154 : List (ℕ × ℕ) := [(0, 1), (3, 12203153058), (12203153060, 12203153061), (12256332795, 12256332796), (12256332798, 24459485853), (24459485855, 24459485856)]
private def V_n18r154 : PLift (RootOK F_n18r154 I_n18r154 = true) := ⟨by decide +kernel⟩
private def c_n18w343 : PLift ((go 2 F_n18r154 (pp F_n18r154) (ps F_n18r154) 451 0 I_n18r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n153 : Ext F_n18r154 451 0 2 :=
  (runD V_n18r154.down c_n18w343.down (by decide) (by decide))

private def F_n18r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (449, 3)]
private def I_n18r155 : List (ℕ × ℕ) := [(0, 1), (3, 5479215845442), (5479215845444, 5479215845445), (5503093424955, 5503093424956), (5503093424958, 10982309270397), (10982309270399, 10982309270400)]
private def V_n18r155 : PLift (RootOK F_n18r155 I_n18r155 = true) := ⟨by decide +kernel⟩
private def c_n18w344 : PLift ((go 2 F_n18r155 (pp F_n18r155) (ps F_n18r155) 451 0 I_n18r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n154 : Ext F_n18r155 451 0 2 :=
  (runD V_n18r155.down c_n18w344.down (by decide) (by decide))

private def F_n18r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (449, 4)]
private def I_n18r156 : List (ℕ × ℕ) := [(0, 1), (3, 2460167914725858), (2460167914725860, 2460167914725861), (2470888947804795, 2470888947804796), (2470888947804798, 4931056862530653), (4931056862530655, 4931056862530656)]
private def V_n18r156 : PLift (RootOK F_n18r156 I_n18r156 = true) := ⟨by decide +kernel⟩
private def c_n18w345 : PLift ((go 2 F_n18r156 (pp F_n18r156) (ps F_n18r156) 451 0 I_n18r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n155 : Ext F_n18r156 451 0 2 :=
  (runD V_n18r156.down c_n18w345.down (by decide) (by decide))

private def c_n18w346 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 451 457 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (457, 1)]
private def I_n18r157 : List (ℕ × ℕ) := [(0, 1), (3, 27660330), (27660332, 27660333), (27783315, 27783316), (27783318, 55443645), (55443647, 55443648)]
private def V_n18r157 : PLift (RootOK F_n18r157 I_n18r157 = true) := ⟨by decide +kernel⟩
private def c_n18w347 : PLift ((go 2 F_n18r157 (pp F_n18r157) (ps F_n18r157) 459 0 I_n18r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n156 : Ext F_n18r157 459 0 2 :=
  (runD V_n18r157.down c_n18w347.down (by decide) (by decide))

private def F_n18r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (457, 2)]
private def I_n18r158 : List (ℕ × ℕ) := [(0, 1), (3, 12640893234), (12640893236, 12640893237), (12696974955, 12696974956), (12696974958, 25337868189), (25337868191, 25337868192)]
private def V_n18r158 : PLift (RootOK F_n18r158 I_n18r158 = true) := ⟨by decide +kernel⟩
private def c_n18w348 : PLift ((go 2 F_n18r158 (pp F_n18r158) (ps F_n18r158) 459 0 I_n18r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n157 : Ext F_n18r158 459 0 2 :=
  (runD V_n18r158.down c_n18w348.down (by decide) (by decide))

private def F_n18r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (457, 3)]
private def I_n18r159 : List (ℕ × ℕ) := [(0, 1), (3, 5776888330362), (5776888330364, 5776888330365), (5802517554435, 5802517554436), (5802517554438, 11579405884797), (11579405884799, 11579405884800)]
private def V_n18r159 : PLift (RootOK F_n18r159 I_n18r159 = true) := ⟨by decide +kernel⟩
private def c_n18w349 : PLift ((go 2 F_n18r159 (pp F_n18r159) (ps F_n18r159) 459 0 I_n18r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n158 : Ext F_n18r159 459 0 2 :=
  (runD V_n18r159.down c_n18w349.down (by decide) (by decide))

private def F_n18r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (457, 4)]
private def I_n18r160 : List (ℕ × ℕ) := [(0, 1), (3, 2640037967097858), (2640037967097860, 2640037967097861), (2651750522376795, 2651750522376796), (2651750522376798, 5291788489474653), (5291788489474655, 5291788489474656)]
private def V_n18r160 : PLift (RootOK F_n18r160 I_n18r160 = true) := ⟨by decide +kernel⟩
private def c_n18w350 : PLift ((go 2 F_n18r160 (pp F_n18r160) (ps F_n18r160) 459 0 I_n18r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n159 : Ext F_n18r160 459 0 2 :=
  (runD V_n18r160.down c_n18w350.down (by decide) (by decide))

private def c_n18w351 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 459 461 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (461, 1)]
private def I_n18r161 : List (ℕ × ℕ) := [(0, 1), (3, 27901374), (27901376, 27901377), (28026495, 28026496), (28026498, 55927869), (55927871, 55927872)]
private def V_n18r161 : PLift (RootOK F_n18r161 I_n18r161 = true) := ⟨by decide +kernel⟩
private def c_n18w352 : PLift ((go 2 F_n18r161 (pp F_n18r161) (ps F_n18r161) 463 0 I_n18r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n160 : Ext F_n18r161 463 0 2 :=
  (runD V_n18r161.down c_n18w352.down (by decide) (by decide))

private def F_n18r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (461, 2)]
private def I_n18r162 : List (ℕ × ℕ) := [(0, 1), (3, 12862655850), (12862655852, 12862655853), (12920214195, 12920214196), (12920214198, 25782870045), (25782870047, 25782870048)]
private def V_n18r162 : PLift (RootOK F_n18r162 I_n18r162 = true) := ⟨by decide +kernel⟩
private def c_n18w353 : PLift ((go 2 F_n18r162 (pp F_n18r162) (ps F_n18r162) 463 0 I_n18r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n161 : Ext F_n18r162 463 0 2 :=
  (runD V_n18r162.down c_n18w353.down (by decide) (by decide))

private def F_n18r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (461, 3)]
private def I_n18r163 : List (ℕ × ℕ) := [(0, 1), (3, 5929684469286), (5929684469288, 5929684469289), (5956218743895, 5956218743896), (5956218743898, 11885903213181), (11885903213183, 11885903213184)]
private def V_n18r163 : PLift (RootOK F_n18r163 I_n18r163 = true) := ⟨by decide +kernel⟩
private def c_n18w354 : PLift ((go 2 F_n18r163 (pp F_n18r163) (ps F_n18r163) 463 0 I_n18r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n162 : Ext F_n18r163 463 0 2 :=
  (runD V_n18r163.down c_n18w354.down (by decide) (by decide))

private def F_n18r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (461, 4)]
private def I_n18r164 : List (ℕ × ℕ) := [(0, 1), (3, 2733584540463282), (2733584540463284, 2733584540463285), (2745816840935595, 2745816840935596), (2745816840935598, 5479401381398877), (5479401381398879, 5479401381398880)]
private def V_n18r164 : PLift (RootOK F_n18r164 I_n18r164 = true) := ⟨by decide +kernel⟩
private def c_n18w355 : PLift ((go 2 F_n18r164 (pp F_n18r164) (ps F_n18r164) 463 0 I_n18r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n163 : Ext F_n18r164 463 0 2 :=
  (runD V_n18r164.down c_n18w355.down (by decide) (by decide))

private def F_n18r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (463, 1)]
private def I_n18r165 : List (ℕ × ℕ) := [(0, 1), (3, 28021896), (28021898, 28021899), (28148085, 28148086), (28148088, 56169981), (56169983, 56169984)]
private def V_n18r165 : PLift (RootOK F_n18r165 I_n18r165 = true) := ⟨by decide +kernel⟩
private def c_n18w356 : PLift ((go 2 F_n18r165 (pp F_n18r165) (ps F_n18r165) 465 0 I_n18r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n164 : Ext F_n18r165 465 0 2 :=
  (runD V_n18r165.down c_n18w356.down (by decide) (by decide))

private def F_n18r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (463, 2)]
private def I_n18r166 : List (ℕ × ℕ) := [(0, 1), (3, 12974260290), (12974260292, 12974260293), (13032563355, 13032563356), (13032563358, 26006823645), (26006823647, 26006823648)]
private def V_n18r166 : PLift (RootOK F_n18r166 I_n18r166 = true) := ⟨by decide +kernel⟩
private def c_n18w357 : PLift ((go 2 F_n18r166 (pp F_n18r166) (ps F_n18r166) 465 0 I_n18r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n165 : Ext F_n18r166 465 0 2 :=
  (runD V_n18r166.down c_n18w357.down (by decide) (by decide))

private def F_n18r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (463, 3)]
private def I_n18r167 : List (ℕ × ℕ) := [(0, 1), (3, 6007082636712), (6007082636714, 6007082636715), (6034076833365, 6034076833366), (6034076833368, 12041159470077), (12041159470079, 12041159470080)]
private def V_n18r167 : PLift (RootOK F_n18r167 I_n18r167 = true) := ⟨by decide +kernel⟩
private def c_n18w358 : PLift ((go 2 F_n18r167 (pp F_n18r167) (ps F_n18r167) 465 0 I_n18r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n166 : Ext F_n18r167 465 0 2 :=
  (runD V_n18r167.down c_n18w358.down (by decide) (by decide))

private def F_n18r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (463, 4)]
private def I_n18r168 : List (ℕ × ℕ) := [(0, 1), (3, 2781279260920098), (2781279260920100, 2781279260920101), (2793777573847995, 2793777573847996), (2793777573847998, 5575056834768093), (5575056834768095, 5575056834768096)]
private def V_n18r168 : PLift (RootOK F_n18r168 I_n18r168 = true) := ⟨by decide +kernel⟩
private def c_n18w359 : PLift ((go 2 F_n18r168 (pp F_n18r168) (ps F_n18r168) 465 0 I_n18r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n167 : Ext F_n18r168 465 0 2 :=
  (runD V_n18r168.down c_n18w359.down (by decide) (by decide))

private def c_n18w360 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 465 467 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (467, 1)]
private def I_n18r169 : List (ℕ × ℕ) := [(0, 1), (3, 28262940), (28262942, 28262943), (28391265, 28391266), (28391268, 56654205), (56654207, 56654208)]
private def V_n18r169 : PLift (RootOK F_n18r169 I_n18r169 = true) := ⟨by decide +kernel⟩
private def c_n18w361 : PLift ((go 2 F_n18r169 (pp F_n18r169) (ps F_n18r169) 469 0 I_n18r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n168 : Ext F_n18r169 469 0 2 :=
  (runD V_n18r169.down c_n18w361.down (by decide) (by decide))

private def F_n18r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (467, 2)]
private def I_n18r170 : List (ℕ × ℕ) := [(0, 1), (3, 13198915434), (13198915436, 13198915437), (13258720755, 13258720756), (13258720758, 26457636189), (26457636191, 26457636192)]
private def V_n18r170 : PLift (RootOK F_n18r170 I_n18r170 = true) := ⟨by decide +kernel⟩
private def c_n18w362 : PLift ((go 2 F_n18r170 (pp F_n18r170) (ps F_n18r170) 469 0 I_n18r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n169 : Ext F_n18r170 469 0 2 :=
  (runD V_n18r170.down c_n18w362.down (by decide) (by decide))

private def F_n18r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (467, 3)]
private def I_n18r171 : List (ℕ × ℕ) := [(0, 1), (3, 6163893630132), (6163893630134, 6163893630135), (6191822592585, 6191822592586), (6191822592588, 12355716222717), (12355716222719, 12355716222720)]
private def V_n18r171 : PLift (RootOK F_n18r171 I_n18r171 = true) := ⟨by decide +kernel⟩
private def c_n18w363 : PLift ((go 2 F_n18r171 (pp F_n18r171) (ps F_n18r171) 469 0 I_n18r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n170 : Ext F_n18r171 469 0 2 :=
  (runD V_n18r171.down c_n18w363.down (by decide) (by decide))

private def F_n18r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (467, 4)]
private def I_n18r172 : List (ℕ × ℕ) := [(0, 1), (3, 2878538325394098), (2878538325394100, 2878538325394101), (2891581150737195, 2891581150737196), (2891581150737198, 5770119476131293), (5770119476131295, 5770119476131296)]
private def V_n18r172 : PLift (RootOK F_n18r172 I_n18r172 = true) := ⟨by decide +kernel⟩
private def c_n18w364 : PLift ((go 2 F_n18r172 (pp F_n18r172) (ps F_n18r172) 469 0 I_n18r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n171 : Ext F_n18r172 469 0 2 :=
  (runD V_n18r172.down c_n18w364.down (by decide) (by decide))

private def c_n18w365 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 469 479 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (479, 1)]
private def I_n18r173 : List (ℕ × ℕ) := [(0, 1), (3, 28986072), (28986074, 28986075), (29120805, 29120806), (29120808, 58106877), (58106879, 58106880)]
private def V_n18r173 : PLift (RootOK F_n18r173 I_n18r173 = true) := ⟨by decide +kernel⟩
private def c_n18w366 : PLift ((go 2 F_n18r173 (pp F_n18r173) (ps F_n18r173) 481 0 I_n18r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n172 : Ext F_n18r173 481 0 2 :=
  (runD V_n18r173.down c_n18w366.down (by decide) (by decide))

private def F_n18r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (479, 2)]
private def I_n18r174 : List (ℕ × ℕ) := [(0, 1), (3, 13884450978), (13884450980, 13884450981), (13948865595, 13948865596), (13948865598, 27833316573), (27833316575, 27833316576)]
private def V_n18r174 : PLift (RootOK F_n18r174 I_n18r174 = true) := ⟨by decide +kernel⟩
private def c_n18w367 : PLift ((go 2 F_n18r174 (pp F_n18r174) (ps F_n18r174) 481 0 I_n18r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n173 : Ext F_n18r174 481 0 2 :=
  (runD V_n18r174.down c_n18w367.down (by decide) (by decide))

private def F_n18r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (479, 3)]
private def I_n18r175 : List (ℕ × ℕ) := [(0, 1), (3, 6650652140952), (6650652140954, 6650652140955), (6681506620005, 6681506620006), (6681506620008, 13332158760957), (13332158760959, 13332158760960)]
private def V_n18r175 : PLift (RootOK F_n18r175 I_n18r175 = true) := ⟨by decide +kernel⟩
private def c_n18w368 : PLift ((go 2 F_n18r175 (pp F_n18r175) (ps F_n18r175) 481 0 I_n18r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n174 : Ext F_n18r175 481 0 2 :=
  (runD V_n18r175.down c_n18w368.down (by decide) (by decide))

private def F_n18r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (479, 4)]
private def I_n18r176 : List (ℕ × ℕ) := [(0, 1), (3, 3185662375638498), (3185662375638500, 3185662375638501), (3200441670982395, 3200441670982396), (3200441670982398, 6386104046620893), (6386104046620895, 6386104046620896)]
private def V_n18r176 : PLift (RootOK F_n18r176 I_n18r176 = true) := ⟨by decide +kernel⟩
private def c_n18w369 : PLift ((go 2 F_n18r176 (pp F_n18r176) (ps F_n18r176) 481 0 I_n18r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n175 : Ext F_n18r176 481 0 2 :=
  (runD V_n18r176.down c_n18w369.down (by decide) (by decide))

private def c_n18w370 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 481 487 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (487, 1)]
private def I_n18r177 : List (ℕ × ℕ) := [(0, 1), (3, 29468160), (29468162, 29468163), (29607165, 29607166), (29607168, 59075325), (59075327, 59075328)]
private def V_n18r177 : PLift (RootOK F_n18r177 I_n18r177 = true) := ⟨by decide +kernel⟩
private def c_n18w371 : PLift ((go 2 F_n18r177 (pp F_n18r177) (ps F_n18r177) 489 0 I_n18r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n176 : Ext F_n18r177 489 0 2 :=
  (runD V_n18r177.down c_n18w371.down (by decide) (by decide))

private def F_n18r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (487, 2)]
private def I_n18r178 : List (ℕ × ℕ) := [(0, 1), (3, 14351116434), (14351116436, 14351116437), (14418689355, 14418689356), (14418689358, 28769805789), (28769805791, 28769805792)]
private def V_n18r178 : PLift (RootOK F_n18r178 I_n18r178 = true) := ⟨by decide +kernel⟩
private def c_n18w372 : PLift ((go 2 F_n18r178 (pp F_n18r178) (ps F_n18r178) 489 0 I_n18r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n177 : Ext F_n18r178 489 0 2 :=
  (runD V_n18r178.down c_n18w372.down (by decide) (by decide))

private def F_n18r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (487, 3)]
private def I_n18r179 : List (ℕ × ℕ) := [(0, 1), (3, 6988993825872), (6988993825874, 6988993825875), (7021901715885, 7021901715886), (7021901715888, 14010895541757), (14010895541759, 14010895541760)]
private def V_n18r179 : PLift (RootOK F_n18r179 I_n18r179 = true) := ⟨by decide +kernel⟩
private def c_n18w373 : PLift ((go 2 F_n18r179 (pp F_n18r179) (ps F_n18r179) 489 0 I_n18r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n178 : Ext F_n18r179 489 0 2 :=
  (runD V_n18r179.down c_n18w373.down (by decide) (by decide))

private def F_n18r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (487, 4)]
private def I_n18r180 : List (ℕ × ℕ) := [(0, 1), (3, 3403639993322178), (3403639993322180, 3403639993322181), (3419666135635995, 3419666135635996), (3419666135635998, 6823306128958173), (6823306128958175, 6823306128958176)]
private def V_n18r180 : PLift (RootOK F_n18r180 I_n18r180 = true) := ⟨by decide +kernel⟩
private def c_n18w374 : PLift ((go 2 F_n18r180 (pp F_n18r180) (ps F_n18r180) 489 0 I_n18r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n179 : Ext F_n18r180 489 0 2 :=
  (runD V_n18r180.down c_n18w374.down (by decide) (by decide))

private def c_n18w375 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 489 491 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (491, 1)]
private def I_n18r181 : List (ℕ × ℕ) := [(0, 1), (3, 29709204), (29709206, 29709207), (29850345, 29850346), (29850348, 59559549), (59559551, 59559552)]
private def V_n18r181 : PLift (RootOK F_n18r181 I_n18r181 = true) := ⟨by decide +kernel⟩
private def c_n18w376 : PLift ((go 2 F_n18r181 (pp F_n18r181) (ps F_n18r181) 493 0 I_n18r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n180 : Ext F_n18r181 493 0 2 :=
  (runD V_n18r181.down c_n18w376.down (by decide) (by decide))

private def F_n18r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (491, 2)]
private def I_n18r182 : List (ℕ × ℕ) := [(0, 1), (3, 14587341690), (14587341692, 14587341693), (14656519395, 14656519396), (14656519398, 29243861085), (29243861087, 29243861088)]
private def V_n18r182 : PLift (RootOK F_n18r182 I_n18r182 = true) := ⟨by decide +kernel⟩
private def c_n18w377 : PLift ((go 2 F_n18r182 (pp F_n18r182) (ps F_n18r182) 493 0 I_n18r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n181 : Ext F_n18r182 493 0 2 :=
  (runD V_n18r182.down c_n18w377.down (by decide) (by decide))

private def F_n18r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (491, 3)]
private def I_n18r183 : List (ℕ × ℕ) := [(0, 1), (3, 7162384892316), (7162384892318, 7162384892319), (7196351022945, 7196351022946), (7196351022948, 14358735915261), (14358735915263, 14358735915264)]
private def V_n18r183 : PLift (RootOK F_n18r183 I_n18r183 = true) := ⟨by decide +kernel⟩
private def c_n18w378 : PLift ((go 2 F_n18r183 (pp F_n18r183) (ps F_n18r183) 493 0 I_n18r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n182 : Ext F_n18r183 493 0 2 :=
  (runD V_n18r183.down c_n18w378.down (by decide) (by decide))

private def F_n18r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (491, 4)]
private def I_n18r184 : List (ℕ × ℕ) := [(0, 1), (3, 3516730982249682), (3516730982249684, 3516730982249685), (3533408352265995, 3533408352265996), (3533408352265998, 7050139334515677), (7050139334515679, 7050139334515680)]
private def V_n18r184 : PLift (RootOK F_n18r184 I_n18r184 = true) := ⟨by decide +kernel⟩
private def c_n18w379 : PLift ((go 2 F_n18r184 (pp F_n18r184) (ps F_n18r184) 493 0 I_n18r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n183 : Ext F_n18r184 493 0 2 :=
  (runD V_n18r184.down c_n18w379.down (by decide) (by decide))

private def c_n18w380 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 493 499 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (499, 1)]
private def I_n18r185 : List (ℕ × ℕ) := [(0, 1), (3, 30191292), (30191294, 30191295), (30336705, 30336706), (30336708, 60527997), (60527999, 60528000)]
private def V_n18r185 : PLift (RootOK F_n18r185 I_n18r185 = true) := ⟨by decide +kernel⟩
private def c_n18w381 : PLift ((go 2 F_n18r185 (pp F_n18r185) (ps F_n18r185) 501 0 I_n18r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n184 : Ext F_n18r185 501 0 2 :=
  (runD V_n18r185.down c_n18w381.down (by decide) (by decide))

private def F_n18r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (499, 2)]
private def I_n18r186 : List (ℕ × ℕ) := [(0, 1), (3, 15065577258), (15065577260, 15065577261), (15138015795, 15138015796), (15138015798, 30203593053), (30203593055, 30203593056)]
private def V_n18r186 : PLift (RootOK F_n18r186 I_n18r186 = true) := ⟨by decide +kernel⟩
private def c_n18w382 : PLift ((go 2 F_n18r186 (pp F_n18r186) (ps F_n18r186) 501 0 I_n18r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n185 : Ext F_n18r186 501 0 2 :=
  (runD V_n18r186.down c_n18w382.down (by decide) (by decide))

private def F_n18r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (499, 3)]
private def I_n18r187 : List (ℕ × ℕ) := [(0, 1), (3, 7517723174292), (7517723174294, 7517723174295), (7553869881705, 7553869881706), (7553869881708, 15071593055997), (15071593055999, 15071593056000)]
private def V_n18r187 : PLift (RootOK F_n18r187 I_n18r187 = true) := ⟨by decide +kernel⟩
private def c_n18w383 : PLift ((go 2 F_n18r187 (pp F_n18r187) (ps F_n18r187) 501 0 I_n18r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n186 : Ext F_n18r187 501 0 2 :=
  (runD V_n18r187.down c_n18w383.down (by decide) (by decide))

private def F_n18r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (499, 4)]
private def I_n18r188 : List (ℕ × ℕ) := [(0, 1), (3, 3751343864094258), (3751343864094260, 3751343864094261), (3769381070970795, 3769381070970796), (3769381070970798, 7520724935065053), (7520724935065055, 7520724935065056)]
private def V_n18r188 : PLift (RootOK F_n18r188 I_n18r188 = true) := ⟨by decide +kernel⟩
private def c_n18w384 : PLift ((go 2 F_n18r188 (pp F_n18r188) (ps F_n18r188) 501 0 I_n18r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n187 : Ext F_n18r188 501 0 2 :=
  (runD V_n18r188.down c_n18w384.down (by decide) (by decide))

private def c_n18w385 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 501 503 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (503, 1)]
private def I_n18r189 : List (ℕ × ℕ) := [(0, 1), (3, 30432336), (30432338, 30432339), (30579885, 30579886), (30579888, 61012221), (61012223, 61012224)]
private def V_n18r189 : PLift (RootOK F_n18r189 I_n18r189 = true) := ⟨by decide +kernel⟩
private def c_n18w386 : PLift ((go 2 F_n18r189 (pp F_n18r189) (ps F_n18r189) 505 0 I_n18r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n188 : Ext F_n18r189 505 0 2 :=
  (runD V_n18r189.down c_n18w386.down (by decide) (by decide))

private def F_n18r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (503, 2)]
private def I_n18r190 : List (ℕ × ℕ) := [(0, 1), (3, 15307587570), (15307587572, 15307587573), (15381682155, 15381682156), (15381682158, 30689269725), (30689269727, 30689269728)]
private def V_n18r190 : PLift (RootOK F_n18r190 I_n18r190 = true) := ⟨by decide +kernel⟩
private def c_n18w387 : PLift ((go 2 F_n18r190 (pp F_n18r190) (ps F_n18r190) 505 0 I_n18r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n189 : Ext F_n18r190 505 0 2 :=
  (runD V_n18r190.down c_n18w387.down (by decide) (by decide))

private def F_n18r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (503, 3)]
private def I_n18r191 : List (ℕ × ℕ) := [(0, 1), (3, 7699716670272), (7699716670274, 7699716670275), (7736986123965, 7736986123966), (7736986123968, 15436702794237), (15436702794239, 15436702794240)]
private def V_n18r191 : PLift (RootOK F_n18r191 I_n18r191 = true) := ⟨by decide +kernel⟩
private def c_n18w388 : PLift ((go 2 F_n18r191 (pp F_n18r191) (ps F_n18r191) 505 0 I_n18r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n190 : Ext F_n18r191 505 0 2 :=
  (runD V_n18r191.down c_n18w388.down (by decide) (by decide))

private def F_n18r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (503, 4)]
private def I_n18r192 : List (ℕ × ℕ) := [(0, 1), (3, 3872957485269378), (3872957485269380, 3872957485269381), (3891704020354395, 3891704020354396), (3891704020354398, 7764661505623773), (7764661505623775, 7764661505623776)]
private def V_n18r192 : PLift (RootOK F_n18r192 I_n18r192 = true) := ⟨by decide +kernel⟩
private def c_n18w389 : PLift ((go 2 F_n18r192 (pp F_n18r192) (ps F_n18r192) 505 0 I_n18r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n191 : Ext F_n18r192 505 0 2 :=
  (runD V_n18r192.down c_n18w389.down (by decide) (by decide))

private def c_n18w390 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 505 509 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (509, 1)]
private def I_n18r193 : List (ℕ × ℕ) := [(0, 1), (3, 30793902), (30793904, 30793905), (30944655, 30944656), (30944658, 61738557), (61738559, 61738560)]
private def V_n18r193 : PLift (RootOK F_n18r193 I_n18r193 = true) := ⟨by decide +kernel⟩
private def c_n18w391 : PLift ((go 2 F_n18r193 (pp F_n18r193) (ps F_n18r193) 511 0 I_n18r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n192 : Ext F_n18r193 511 0 2 :=
  (runD V_n18r193.down c_n18w391.down (by decide) (by decide))

private def F_n18r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (509, 2)]
private def I_n18r194 : List (ℕ × ℕ) := [(0, 1), (3, 15674218698), (15674218700, 15674218701), (15750829395, 15750829396), (15750829398, 31425048093), (31425048095, 31425048096)]
private def V_n18r194 : PLift (RootOK F_n18r194 I_n18r194 = true) := ⟨by decide +kernel⟩
private def c_n18w392 : PLift ((go 2 F_n18r194 (pp F_n18r194) (ps F_n18r194) 511 0 I_n18r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n193 : Ext F_n18r194 511 0 2 :=
  (runD V_n18r194.down c_n18w392.down (by decide) (by decide))

private def F_n18r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (509, 3)]
private def I_n18r195 : List (ℕ × ℕ) := [(0, 1), (3, 7978177439862), (7978177439864, 7978177439865), (8017172162055, 8017172162056), (8017172162058, 15995349601917), (15995349601919, 15995349601920)]
private def V_n18r195 : PLift (RootOK F_n18r195 I_n18r195 = true) := ⟨by decide +kernel⟩
private def c_n18w393 : PLift ((go 2 F_n18r195 (pp F_n18r195) (ps F_n18r195) 511 0 I_n18r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n194 : Ext F_n18r195 511 0 2 :=
  (runD V_n18r195.down c_n18w393.down (by decide) (by decide))

private def c_n18w394 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 511 521 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (521, 1)]
private def I_n18r196 : List (ℕ × ℕ) := [(0, 1), (3, 31517034), (31517036, 31517037), (31674195, 31674196), (31674198, 63191229), (63191231, 63191232)]
private def V_n18r196 : PLift (RootOK F_n18r196 I_n18r196 = true) := ⟨by decide +kernel⟩
private def c_n18w395 : PLift ((go 2 F_n18r196 (pp F_n18r196) (ps F_n18r196) 523 0 I_n18r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n195 : Ext F_n18r196 523 0 2 :=
  (runD V_n18r196.down c_n18w395.down (by decide) (by decide))

private def F_n18r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (521, 2)]
private def I_n18r197 : List (ℕ × ℕ) := [(0, 1), (3, 16420497330), (16420497332, 16420497333), (16502255595, 16502255596), (16502255598, 32922752925), (32922752927, 32922752928)]
private def V_n18r197 : PLift (RootOK F_n18r197 I_n18r197 = true) := ⟨by decide +kernel⟩
private def c_n18w396 : PLift ((go 2 F_n18r197 (pp F_n18r197) (ps F_n18r197) 523 0 I_n18r197 [[334, 259, 133, 110, 53, 96, 79, 145, 5, 6]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n196 : Ext F_n18r197 523 0 2 :=
  (runD V_n18r197.down c_n18w396.down (by decide) (by decide))

private def F_n18r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (521, 3)]
private def I_n18r198 : List (ℕ × ℕ) := [(0, 1), (3, 8555079231546), (8555079231548, 8555079231549), (8597675164995, 8597675164996), (8597675164998, 17152754396541), (17152754396543, 17152754396544)]
private def V_n18r198 : PLift (RootOK F_n18r198 I_n18r198 = true) := ⟨by decide +kernel⟩
private def c_n18w397 : PLift ((go 2 F_n18r198 (pp F_n18r198) (ps F_n18r198) 523 0 I_n18r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n197 : Ext F_n18r198 523 0 2 :=
  (runD V_n18r198.down c_n18w397.down (by decide) (by decide))

private def F_n18r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (523, 1)]
private def I_n18r199 : List (ℕ × ℕ) := [(0, 1), (3, 31637556), (31637558, 31637559), (31795785, 31795786), (31795788, 63433341), (63433343, 63433344)]
private def V_n18r199 : PLift (RootOK F_n18r199 I_n18r199 = true) := ⟨by decide +kernel⟩
private def c_n18w398 : PLift ((go 2 F_n18r199 (pp F_n18r199) (ps F_n18r199) 525 0 I_n18r199 [[391, 139, 319, 216, 173, 58, 144, 5, 6, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n198 : Ext F_n18r199 525 0 2 :=
  (runD V_n18r199.down c_n18w398.down (by decide) (by decide))

private def F_n18r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (523, 2)]
private def I_n18r200 : List (ℕ × ℕ) := [(0, 1), (3, 16546564410), (16546564412, 16546564413), (16629195555, 16629195556), (16629195558, 33175759965), (33175759967, 33175759968)]
private def V_n18r200 : PLift (RootOK F_n18r200 I_n18r200 = true) := ⟨by decide +kernel⟩
private def c_n18w399 : PLift ((go 2 F_n18r200 (pp F_n18r200) (ps F_n18r200) 525 0 I_n18r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n199 : Ext F_n18r200 525 0 2 :=
  (runD V_n18r200.down c_n18w399.down (by decide) (by decide))

private def F_n18r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (523, 3)]
private def I_n18r201 : List (ℕ × ℕ) := [(0, 1), (3, 8653853309052), (8653853309054, 8653853309055), (8697069275265, 8697069275266), (8697069275268, 17350922584317), (17350922584319, 17350922584320)]
private def V_n18r201 : PLift (RootOK F_n18r201 I_n18r201 = true) := ⟨by decide +kernel⟩
private def c_n18w400 : PLift ((go 2 F_n18r201 (pp F_n18r201) (ps F_n18r201) 525 0 I_n18r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n200 : Ext F_n18r201 525 0 2 :=
  (runD V_n18r201.down c_n18w400.down (by decide) (by decide))

private def c_n18w401 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 525 541 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (541, 1)]
private def I_n18r202 : List (ℕ × ℕ) := [(0, 1), (3, 32722254), (32722256, 32722257), (32890095, 32890096), (32890098, 65612349), (65612351, 65612352)]
private def V_n18r202 : PLift (RootOK F_n18r202 I_n18r202 = true) := ⟨by decide +kernel⟩
private def c_n18w402 : PLift ((go 2 F_n18r202 (pp F_n18r202) (ps F_n18r202) 543 0 I_n18r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n201 : Ext F_n18r202 543 0 2 :=
  (runD V_n18r202.down c_n18w402.down (by decide) (by decide))

private def F_n18r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (541, 2)]
private def I_n18r203 : List (ℕ × ℕ) := [(0, 1), (3, 17702862090), (17702862092, 17702862093), (17793541395, 17793541396), (17793541398, 35496403485), (35496403487, 35496403488)]
private def V_n18r203 : PLift (RootOK F_n18r203 I_n18r203 = true) := ⟨by decide +kernel⟩
private def c_n18w403 : PLift ((go 2 F_n18r203 (pp F_n18r203) (ps F_n18r203) 543 0 I_n18r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n202 : Ext F_n18r203 543 0 2 :=
  (runD V_n18r203.down c_n18w403.down (by decide) (by decide))

private def F_n18r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (541, 3)]
private def I_n18r204 : List (ℕ × ℕ) := [(0, 1), (3, 9577248513366), (9577248513368, 9577248513369), (9626305894695, 9626305894696), (9626305894698, 19203554408061), (19203554408063, 19203554408064)]
private def V_n18r204 : PLift (RootOK F_n18r204 I_n18r204 = true) := ⟨by decide +kernel⟩
private def c_n18w404 : PLift ((go 2 F_n18r204 (pp F_n18r204) (ps F_n18r204) 543 0 I_n18r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n203 : Ext F_n18r204 543 0 2 :=
  (runD V_n18r204.down c_n18w404.down (by decide) (by decide))

private def c_n18w405 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 543 547 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (547, 1)]
private def I_n18r205 : List (ℕ × ℕ) := [(0, 1), (3, 33083820), (33083822, 33083823), (33254865, 33254866), (33254868, 66338685), (66338687, 66338688)]
private def V_n18r205 : PLift (RootOK F_n18r205 I_n18r205 = true) := ⟨by decide +kernel⟩
private def c_n18w406 : PLift ((go 2 F_n18r205 (pp F_n18r205) (ps F_n18r205) 549 0 I_n18r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n204 : Ext F_n18r205 549 0 2 :=
  (runD V_n18r205.down c_n18w406.down (by decide) (by decide))

private def F_n18r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (547, 2)]
private def I_n18r206 : List (ℕ × ℕ) := [(0, 1), (3, 18096972234), (18096972236, 18096972237), (18190411155, 18190411156), (18190411158, 36287383389), (36287383391, 36287383392)]
private def V_n18r206 : PLift (RootOK F_n18r206 I_n18r206 = true) := ⟨by decide +kernel⟩
private def c_n18w407 : PLift ((go 2 F_n18r206 (pp F_n18r206) (ps F_n18r206) 549 0 I_n18r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n205 : Ext F_n18r206 549 0 2 :=
  (runD V_n18r206.down c_n18w407.down (by decide) (by decide))

private def F_n18r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (547, 3)]
private def I_n18r207 : List (ℕ × ℕ) := [(0, 1), (3, 9899043934692), (9899043934694, 9899043934695), (9950154901785, 9950154901786), (9950154901788, 19849198836477), (19849198836479, 19849198836480)]
private def V_n18r207 : PLift (RootOK F_n18r207 I_n18r207 = true) := ⟨by decide +kernel⟩
private def c_n18w408 : PLift ((go 2 F_n18r207 (pp F_n18r207) (ps F_n18r207) 549 0 I_n18r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n206 : Ext F_n18r207 549 0 2 :=
  (runD V_n18r207.down c_n18w408.down (by decide) (by decide))

private def c_n18w409 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 549 557 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (557, 1)]
private def I_n18r208 : List (ℕ × ℕ) := [(0, 1), (3, 33686430), (33686432, 33686433), (33862815, 33862816), (33862818, 67549245), (67549247, 67549248)]
private def V_n18r208 : PLift (RootOK F_n18r208 I_n18r208 = true) := ⟨by decide +kernel⟩
private def c_n18w410 : PLift ((go 2 F_n18r208 (pp F_n18r208) (ps F_n18r208) 559 0 I_n18r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n207 : Ext F_n18r208 559 0 2 :=
  (runD V_n18r208.down c_n18w410.down (by decide) (by decide))

private def F_n18r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (557, 2)]
private def I_n18r209 : List (ℕ × ℕ) := [(0, 1), (3, 18763464234), (18763464236, 18763464237), (18861587955, 18861587956), (18861587958, 37625052189), (37625052191, 37625052192)]
private def V_n18r209 : PLift (RootOK F_n18r209 I_n18r209 = true) := ⟨by decide +kernel⟩
private def c_n18w411 : PLift ((go 2 F_n18r209 (pp F_n18r209) (ps F_n18r209) 559 0 I_n18r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n208 : Ext F_n18r209 559 0 2 :=
  (runD V_n18r209.down c_n18w411.down (by decide) (by decide))

private def F_n18r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (557, 3)]
private def I_n18r210 : List (ℕ × ℕ) := [(0, 1), (3, 10451249701062), (10451249701064, 10451249701065), (10505904490935, 10505904490936), (10505904490938, 20957154191997), (20957154191999, 20957154192000)]
private def V_n18r210 : PLift (RootOK F_n18r210 I_n18r210 = true) := ⟨by decide +kernel⟩
private def c_n18w412 : PLift ((go 2 F_n18r210 (pp F_n18r210) (ps F_n18r210) 559 0 I_n18r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n209 : Ext F_n18r210 559 0 2 :=
  (runD V_n18r210.down c_n18w412.down (by decide) (by decide))

private def c_n18w413 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 559 563 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n18r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (563, 1)]
private def I_n18r211 : List (ℕ × ℕ) := [(0, 1), (3, 34047996), (34047998, 34047999), (34227585, 34227586), (34227588, 68275581), (68275583, 68275584)]
private def V_n18r211 : PLift (RootOK F_n18r211 I_n18r211 = true) := ⟨by decide +kernel⟩
private def c_n18w414 : PLift ((go 2 F_n18r211 (pp F_n18r211) (ps F_n18r211) 565 0 I_n18r211 [[173, 170, 132, 66, 21, 11, 10, 7, 2, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n210 : Ext F_n18r211 565 0 2 :=
  (runD V_n18r211.down c_n18w414.down (by decide) (by decide))

private def F_n18r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (563, 2)]
private def I_n18r212 : List (ℕ × ℕ) := [(0, 1), (3, 19169144490), (19169144492, 19169144493), (19270130355, 19270130356), (19270130358, 38439274845), (38439274847, 38439274848)]
private def V_n18r212 : PLift (RootOK F_n18r212 I_n18r212 = true) := ⟨by decide +kernel⟩
private def c_n18w415 : PLift ((go 2 F_n18r212 (pp F_n18r212) (ps F_n18r212) 565 0 I_n18r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n211 : Ext F_n18r212 565 0 2 :=
  (runD V_n18r212.down c_n18w415.down (by decide) (by decide))

private def F_n18r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (193, 1), (563, 3)]
private def I_n18r213 : List (ℕ × ℕ) := [(0, 1), (3, 10792228470612), (10792228470614, 10792228470615), (10849083389865, 10849083389866), (10849083389868, 21641311860477), (21641311860479, 21641311860480)]
private def V_n18r213 : PLift (RootOK F_n18r213 I_n18r213 = true) := ⟨by decide +kernel⟩
private def c_n18w416 : PLift ((go 2 F_n18r213 (pp F_n18r213) (ps F_n18r213) 565 0 I_n18r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n212 : Ext F_n18r213 565 0 2 :=
  (runD V_n18r213.down c_n18w416.down (by decide) (by decide))

private def c_n18w417 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 565 571 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w418 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 571 577 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w419 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 577 587 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w420 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 587 593 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w421 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 593 599 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w422 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 599 601 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w423 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 601 607 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w424 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 607 613 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w425 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 613 617 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w426 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 617 631 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w427 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 631 643 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w428 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 643 661 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n18w429 : PLift ((go 3 F_n18r0 (pp F_n18r0) (ps F_n18r0) 661 0 I_n18r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n18n213 : Ext F_n18r0 195 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 227) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n0, n18n1, n18n2, n18n3]) (by decide)) (ext_peel (p := 229) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n4, n18n5, n18n6, n18n7]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w123.down (by decide) (by decide)) (ext_peel (p := 233) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n8, n18n9, n18n10, n18n11]) (by decide))) (ext_split (runD V_n18r0.down c_n18w143.down (by decide) (by decide)) (ext_peel (p := 239) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n12, n18n13, n18n14, n18n15]) (by decide))))) (ext_split (ext_split (ext_peel (p := 241) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n16, n18n17, n18n18, n18n19]) (by decide)) (ext_split (runD V_n18r0.down c_n18w165.down (by decide) (by decide)) (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n20, n18n21, n18n22, n18n23]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w173.down (by decide) (by decide)) (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n24, n18n25, n18n26, n18n27]) (by decide))) (ext_split (runD V_n18r0.down c_n18w181.down (by decide) (by decide)) (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n28, n18n29, n18n30, n18n31]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w188.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n32, n18n33, n18n34, n18n35]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n36, n18n37, n18n38, n18n39]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w201.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n40, n18n41, n18n42, n18n43]) (by decide))) (ext_split (runD V_n18r0.down c_n18w207.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n44, n18n45, n18n46, n18n47]) (by decide))))) (ext_split (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n48, n18n49, n18n50, n18n51]) (by decide)) (ext_split (runD V_n18r0.down c_n18w218.down (by decide) (by decide)) (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n52, n18n53, n18n54, n18n55]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w224.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n56, n18n57, n18n58, n18n59]) (by decide))) (ext_split (runD V_n18r0.down c_n18w229.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n60, n18n61, n18n62, n18n63]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n64, n18n65, n18n66, n18n67]) (by decide)) (ext_split (runD V_n18r0.down c_n18w238.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n68, n18n69, n18n70, n18n71]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w244.down (by decide) (by decide)) (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n72, n18n73, n18n74, n18n75]) (by decide))) (ext_split (runD V_n18r0.down c_n18w249.down (by decide) (by decide)) (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n76, n18n77, n18n78, n18n79]) (by decide))))) (ext_split (ext_split (runD V_n18r0.down c_n18w254.down (by decide) (by decide)) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n80, n18n81, n18n82, n18n83]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n84, n18n85, n18n86, n18n87]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w263.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n88, n18n89, n18n90, n18n91]) (by decide))) (ext_split (runD V_n18r0.down c_n18w268.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n92, n18n93, n18n94, n18n95]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w273.down (by decide) (by decide)) (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n96, n18n97, n18n98, n18n99]) (by decide)) (runD V_n18r0.down c_n18w278.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n100, n18n101, n18n102, n18n103]) (by decide)) (runD V_n18r0.down c_n18w283.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n104, n18n105, n18n106, n18n107]) (by decide)) (runD V_n18r0.down c_n18w288.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n108, n18n109, n18n110, n18n111]) (by decide)) (ext_split (runD V_n18r0.down c_n18w293.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n112, n18n113, n18n114, n18n115]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w298.down (by decide) (by decide)) (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n116, n18n117, n18n118, n18n119]) (by decide))) (ext_split (runD V_n18r0.down c_n18w303.down (by decide) (by decide)) (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n120, n18n121, n18n122, n18n123]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w308.down (by decide) (by decide)) (ext_split (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n124, n18n125, n18n126, n18n127]) (by decide)) (runD V_n18r0.down c_n18w313.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n128, n18n129, n18n130, n18n131]) (by decide)) (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n132, n18n133, n18n134, n18n135]) (by decide))) (ext_split (runD V_n18r0.down c_n18w322.down (by decide) (by decide)) (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n136, n18n137, n18n138, n18n139]) (by decide))))) (ext_split (ext_split (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n140, n18n141, n18n142, n18n143]) (by decide)) (ext_split (runD V_n18r0.down c_n18w331.down (by decide) (by decide)) (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n144, n18n145, n18n146, n18n147]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w336.down (by decide) (by decide)) (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n148, n18n149, n18n150, n18n151]) (by decide))) (ext_split (runD V_n18r0.down c_n18w341.down (by decide) (by decide)) (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n152, n18n153, n18n154, n18n155]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w346.down (by decide) (by decide)) (ext_split (ext_peel (p := 457) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n156, n18n157, n18n158, n18n159]) (by decide)) (runD V_n18r0.down c_n18w351.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 461) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n160, n18n161, n18n162, n18n163]) (by decide)) (ext_peel (p := 463) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n164, n18n165, n18n166, n18n167]) (by decide))) (ext_split (runD V_n18r0.down c_n18w360.down (by decide) (by decide)) (ext_peel (p := 467) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n168, n18n169, n18n170, n18n171]) (by decide))))) (ext_split (ext_split (runD V_n18r0.down c_n18w365.down (by decide) (by decide)) (ext_split (ext_peel (p := 479) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n172, n18n173, n18n174, n18n175]) (by decide)) (runD V_n18r0.down c_n18w370.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 487) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n176, n18n177, n18n178, n18n179]) (by decide)) (runD V_n18r0.down c_n18w375.down (by decide) (by decide))) (ext_split (ext_peel (p := 491) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n180, n18n181, n18n182, n18n183]) (by decide)) (runD V_n18r0.down c_n18w380.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 499) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n184, n18n185, n18n186, n18n187]) (by decide)) (ext_split (runD V_n18r0.down c_n18w385.down (by decide) (by decide)) (ext_peel (p := 503) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n188, n18n189, n18n190, n18n191]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w390.down (by decide) (by decide)) (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n192, n18n193, n18n194]) (by decide))) (ext_split (runD V_n18r0.down c_n18w394.down (by decide) (by decide)) (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n195, n18n196, n18n197]) (by decide))))) (ext_split (ext_split (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n198, n18n199, n18n200]) (by decide)) (ext_split (runD V_n18r0.down c_n18w401.down (by decide) (by decide)) (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n201, n18n202, n18n203]) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w405.down (by decide) (by decide)) (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n204, n18n205, n18n206]) (by decide))) (ext_split (runD V_n18r0.down c_n18w409.down (by decide) (by decide)) (ext_peel (p := 557) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n207, n18n208, n18n209]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w413.down (by decide) (by decide)) (ext_split (ext_peel (p := 563) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n18n210, n18n211, n18n212]) (by decide)) (runD V_n18r0.down c_n18w417.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w418.down (by decide) (by decide)) (runD V_n18r0.down c_n18w419.down (by decide) (by decide))) (ext_split (runD V_n18r0.down c_n18w420.down (by decide) (by decide)) (runD V_n18r0.down c_n18w421.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n18r0.down c_n18w422.down (by decide) (by decide)) (runD V_n18r0.down c_n18w423.down (by decide) (by decide))) (ext_split (runD V_n18r0.down c_n18w424.down (by decide) (by decide)) (runD V_n18r0.down c_n18w425.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n18r0.down c_n18w426.down (by decide) (by decide)) (runD V_n18r0.down c_n18w427.down (by decide) (by decide))) (ext_split (runD V_n18r0.down c_n18w428.down (by decide) (by decide)) (runD V_n18r0.down c_n18w429.down (by decide) (by decide)))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (193, 1, true)] 195 0 3 (10 ^ 21) :=
  linkI (p := 193) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n18n213)

end Erdos470S173Ln18

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1]
  exact Erdos470S173Ln18.k_0

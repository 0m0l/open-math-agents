import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln07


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

private def F_n07r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1)]
private def I_n07r0 : List (ℕ × ℕ) := [(0, 1), (3, 56550), (56552, 56553), (57015, 57016), (57018, 113565), (113567, 113568)]
private def V_n07r0 : PLift (RootOK F_n07r0 I_n07r0 = true) := ⟨by decide +kernel⟩
private def c_n07w0 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 183 251 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (251, 1)]
private def I_n07r1 : List (ℕ × ℕ) := [(0, 1), (3, 14308368), (14308370, 14308371), (14310765, 14310766), (14310768, 28619133), (28619135, 28619136)]
private def V_n07r1 : PLift (RootOK F_n07r1 I_n07r1 = true) := ⟨by decide +kernel⟩
private def c_n07w1 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 253 13399 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w2 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 13399 14857 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w3 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 14857 16319 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w4 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 16319 17827 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w5 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 17827 19327 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w6 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 19327 20829 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w7 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 20829 22279 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w8 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 22279 23793 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w9 : PLift ((go 2 F_n07r1 (pp F_n07r1) (ps F_n07r1) 23793 0 I_n07r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n0 : Ext F_n07r1 253 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n07r1.down c_n07w1.down (by decide) (by decide)) (runD V_n07r1.down c_n07w2.down (by decide) (by decide))) (ext_split (runD V_n07r1.down c_n07w3.down (by decide) (by decide)) (runD V_n07r1.down c_n07w4.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r1.down c_n07w5.down (by decide) (by decide)) (runD V_n07r1.down c_n07w6.down (by decide) (by decide))) (ext_split (runD V_n07r1.down c_n07w7.down (by decide) (by decide)) (ext_split (runD V_n07r1.down c_n07w8.down (by decide) (by decide)) (runD V_n07r1.down c_n07w9.down (by decide) (by decide))))))

private def F_n07r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (251, 2)]
private def I_n07r2 : List (ℕ × ℕ) := [(0, 1), (3, 3591514686), (3591514688, 3591514689), (3592002015, 3592002016), (3592002018, 7183516701), (7183516703, 7183516704)]
private def V_n07r2 : PLift (RootOK F_n07r2 I_n07r2 = true) := ⟨by decide +kernel⟩
private def c_n07w10 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 253 16647 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w11 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 16647 18543 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w12 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 18543 20507 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w13 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 20507 22447 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w14 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 22447 24367 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w15 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 24367 26321 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w16 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 26321 28283 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w17 : PLift ((go 2 F_n07r2 (pp F_n07r2) (ps F_n07r2) 28283 0 I_n07r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n1 : Ext F_n07r2 253 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n07r2.down c_n07w10.down (by decide) (by decide)) (runD V_n07r2.down c_n07w11.down (by decide) (by decide))) (ext_split (runD V_n07r2.down c_n07w12.down (by decide) (by decide)) (runD V_n07r2.down c_n07w13.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r2.down c_n07w14.down (by decide) (by decide)) (runD V_n07r2.down c_n07w15.down (by decide) (by decide))) (ext_split (runD V_n07r2.down c_n07w16.down (by decide) (by decide)) (runD V_n07r2.down c_n07w17.down (by decide) (by decide)))))

private def F_n07r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (251, 3)]
private def I_n07r3 : List (ℕ × ℕ) := [(0, 1), (3, 901470300504), (901470300506, 901470300507), (901592505765, 901592505766), (901592505768, 1803062806269), (1803062806271, 1803062806272)]
private def V_n07r3 : PLift (RootOK F_n07r3 I_n07r3 = true) := ⟨by decide +kernel⟩
private def c_n07w18 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 253 16881 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w19 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 16881 19021 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w20 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 19021 21067 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w21 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 21067 23011 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w22 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 23011 24953 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w23 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 24953 26879 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w24 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 26879 28829 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w25 : PLift ((go 2 F_n07r3 (pp F_n07r3) (ps F_n07r3) 28829 0 I_n07r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n2 : Ext F_n07r3 253 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n07r3.down c_n07w18.down (by decide) (by decide)) (runD V_n07r3.down c_n07w19.down (by decide) (by decide))) (ext_split (runD V_n07r3.down c_n07w20.down (by decide) (by decide)) (runD V_n07r3.down c_n07w21.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r3.down c_n07w22.down (by decide) (by decide)) (runD V_n07r3.down c_n07w23.down (by decide) (by decide))) (ext_split (runD V_n07r3.down c_n07w24.down (by decide) (by decide)) (runD V_n07r3.down c_n07w25.down (by decide) (by decide)))))

private def F_n07r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (251, 4)]
private def I_n07r4 : List (ℕ × ℕ) := [(0, 1), (3, 226269045540822), (226269045540824, 226269045540825), (226299718947015, 226299718947016), (226299718947018, 452568764487837), (452568764487839, 452568764487840)]
private def V_n07r4 : PLift (RootOK F_n07r4 I_n07r4 = true) := ⟨by decide +kernel⟩
private def c_n07w26 : PLift ((go 2 F_n07r4 (pp F_n07r4) (ps F_n07r4) 253 0 I_n07r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n3 : Ext F_n07r4 253 0 2 :=
  (runD V_n07r4.down c_n07w26.down (by decide) (by decide))

private def c_n07w27 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 253 257 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (257, 1)]
private def I_n07r5 : List (ℕ × ℕ) := [(0, 1), (3, 14647686), (14647688, 14647689), (14652855, 14652856), (14652858, 29300541), (29300543, 29300544)]
private def V_n07r5 : PLift (RootOK F_n07r5 I_n07r5 = true) := ⟨by decide +kernel⟩
private def c_n07w28 : PLift ((go 2 F_n07r5 (pp F_n07r5) (ps F_n07r5) 259 7057 I_n07r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w29 : PLift ((go 2 F_n07r5 (pp F_n07r5) (ps F_n07r5) 7057 8519 I_n07r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w30 : PLift ((go 2 F_n07r5 (pp F_n07r5) (ps F_n07r5) 8519 9917 I_n07r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w31 : PLift ((go 2 F_n07r5 (pp F_n07r5) (ps F_n07r5) 9917 0 I_n07r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n4 : Ext F_n07r5 259 0 2 :=
  (ext_split (ext_split (runD V_n07r5.down c_n07w28.down (by decide) (by decide)) (runD V_n07r5.down c_n07w29.down (by decide) (by decide))) (ext_split (runD V_n07r5.down c_n07w30.down (by decide) (by decide)) (runD V_n07r5.down c_n07w31.down (by decide) (by decide))))

private def F_n07r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (257, 2)]
private def I_n07r6 : List (ℕ × ℕ) := [(0, 1), (3, 3764569638), (3764569640, 3764569641), (3765783735, 3765783736), (3765783738, 7530353373), (7530353375, 7530353376)]
private def V_n07r6 : PLift (RootOK F_n07r6 I_n07r6 = true) := ⟨by decide +kernel⟩
private def c_n07w32 : PLift ((go 2 F_n07r6 (pp F_n07r6) (ps F_n07r6) 259 8011 I_n07r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w33 : PLift ((go 2 F_n07r6 (pp F_n07r6) (ps F_n07r6) 8011 9859 I_n07r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w34 : PLift ((go 2 F_n07r6 (pp F_n07r6) (ps F_n07r6) 9859 11789 I_n07r6 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w35 : PLift ((go 2 F_n07r6 (pp F_n07r6) (ps F_n07r6) 11789 0 I_n07r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n5 : Ext F_n07r6 259 0 2 :=
  (ext_split (ext_split (runD V_n07r6.down c_n07w32.down (by decide) (by decide)) (runD V_n07r6.down c_n07w33.down (by decide) (by decide))) (ext_split (runD V_n07r6.down c_n07w34.down (by decide) (by decide)) (runD V_n07r6.down c_n07w35.down (by decide) (by decide))))

private def F_n07r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (257, 3)]
private def I_n07r7 : List (ℕ × ℕ) := [(0, 1), (3, 967494511302), (967494511304, 967494511305), (967806419895, 967806419896), (967806419898, 1935300931197), (1935300931199, 1935300931200)]
private def V_n07r7 : PLift (RootOK F_n07r7 I_n07r7 = true) := ⟨by decide +kernel⟩
private def c_n07w36 : PLift ((go 2 F_n07r7 (pp F_n07r7) (ps F_n07r7) 259 8103 I_n07r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w37 : PLift ((go 2 F_n07r7 (pp F_n07r7) (ps F_n07r7) 8103 9989 I_n07r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w38 : PLift ((go 2 F_n07r7 (pp F_n07r7) (ps F_n07r7) 9989 11923 I_n07r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w39 : PLift ((go 2 F_n07r7 (pp F_n07r7) (ps F_n07r7) 11923 0 I_n07r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n6 : Ext F_n07r7 259 0 2 :=
  (ext_split (ext_split (runD V_n07r7.down c_n07w36.down (by decide) (by decide)) (runD V_n07r7.down c_n07w37.down (by decide) (by decide))) (ext_split (runD V_n07r7.down c_n07w38.down (by decide) (by decide)) (runD V_n07r7.down c_n07w39.down (by decide) (by decide))))

private def F_n07r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (257, 4)]
private def I_n07r8 : List (ℕ × ℕ) := [(0, 1), (3, 248646089518950), (248646089518952, 248646089518953), (248726249913015, 248726249913016), (248726249913018, 497372339431965), (497372339431967, 497372339431968)]
private def V_n07r8 : PLift (RootOK F_n07r8 I_n07r8 = true) := ⟨by decide +kernel⟩
private def c_n07w40 : PLift ((go 2 F_n07r8 (pp F_n07r8) (ps F_n07r8) 259 0 I_n07r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n7 : Ext F_n07r8 259 0 2 :=
  (runD V_n07r8.down c_n07w40.down (by decide) (by decide))

private def c_n07w41 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 259 263 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (263, 1)]
private def I_n07r9 : List (ℕ × ℕ) := [(0, 1), (3, 14987004), (14987006, 14987007), (14994945, 14994946), (14994948, 29981949), (29981951, 29981952)]
private def V_n07r9 : PLift (RootOK F_n07r9 I_n07r9 = true) := ⟨by decide +kernel⟩
private def c_n07w42 : PLift ((go 2 F_n07r9 (pp F_n07r9) (ps F_n07r9) 265 5167 I_n07r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w43 : PLift ((go 2 F_n07r9 (pp F_n07r9) (ps F_n07r9) 5167 6577 I_n07r9 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w44 : PLift ((go 2 F_n07r9 (pp F_n07r9) (ps F_n07r9) 6577 0 I_n07r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n8 : Ext F_n07r9 265 0 2 :=
  (ext_split (runD V_n07r9.down c_n07w42.down (by decide) (by decide)) (ext_split (runD V_n07r9.down c_n07w43.down (by decide) (by decide)) (runD V_n07r9.down c_n07w44.down (by decide) (by decide))))

private def F_n07r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (263, 2)]
private def I_n07r10 : List (ℕ × ℕ) := [(0, 1), (3, 3941696406), (3941696408, 3941696409), (3943670535, 3943670536), (3943670538, 7885366941), (7885366943, 7885366944)]
private def V_n07r10 : PLift (RootOK F_n07r10 I_n07r10 = true) := ⟨by decide +kernel⟩
private def c_n07w45 : PLift ((go 2 F_n07r10 (pp F_n07r10) (ps F_n07r10) 265 5501 I_n07r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w46 : PLift ((go 2 F_n07r10 (pp F_n07r10) (ps F_n07r10) 5501 7161 I_n07r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w47 : PLift ((go 2 F_n07r10 (pp F_n07r10) (ps F_n07r10) 7161 0 I_n07r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n9 : Ext F_n07r10 265 0 2 :=
  (ext_split (runD V_n07r10.down c_n07w45.down (by decide) (by decide)) (ext_split (runD V_n07r10.down c_n07w46.down (by decide) (by decide)) (runD V_n07r10.down c_n07w47.down (by decide) (by decide))))

private def F_n07r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (263, 3)]
private def I_n07r11 : List (ℕ × ℕ) := [(0, 1), (3, 1036666269132), (1036666269134, 1036666269135), (1037185350705, 1037185350706), (1037185350708, 2073851619837), (2073851619839, 2073851619840)]
private def V_n07r11 : PLift (RootOK F_n07r11 I_n07r11 = true) := ⟨by decide +kernel⟩
private def c_n07w48 : PLift ((go 2 F_n07r11 (pp F_n07r11) (ps F_n07r11) 265 5817 I_n07r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w49 : PLift ((go 2 F_n07r11 (pp F_n07r11) (ps F_n07r11) 5817 7673 I_n07r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w50 : PLift ((go 2 F_n07r11 (pp F_n07r11) (ps F_n07r11) 7673 0 I_n07r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n10 : Ext F_n07r11 265 0 2 :=
  (ext_split (runD V_n07r11.down c_n07w48.down (by decide) (by decide)) (ext_split (runD V_n07r11.down c_n07w49.down (by decide) (by decide)) (runD V_n07r11.down c_n07w50.down (by decide) (by decide))))

private def F_n07r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (263, 4)]
private def I_n07r12 : List (ℕ × ℕ) := [(0, 1), (3, 272643228896070), (272643228896072, 272643228896073), (272779747235415, 272779747235416), (272779747235418, 545422976131485), (545422976131487, 545422976131488)]
private def V_n07r12 : PLift (RootOK F_n07r12 I_n07r12 = true) := ⟨by decide +kernel⟩
private def c_n07w51 : PLift ((go 2 F_n07r12 (pp F_n07r12) (ps F_n07r12) 265 0 I_n07r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n11 : Ext F_n07r12 265 0 2 :=
  (runD V_n07r12.down c_n07w51.down (by decide) (by decide))

private def c_n07w52 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 265 269 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (269, 1)]
private def I_n07r13 : List (ℕ × ℕ) := [(0, 1), (3, 15326322), (15326324, 15326325), (15337035, 15337036), (15337038, 30663357), (30663359, 30663360)]
private def V_n07r13 : PLift (RootOK F_n07r13 I_n07r13 = true) := ⟨by decide +kernel⟩
private def c_n07w53 : PLift ((go 2 F_n07r13 (pp F_n07r13) (ps F_n07r13) 271 4229 I_n07r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w54 : PLift ((go 2 F_n07r13 (pp F_n07r13) (ps F_n07r13) 4229 5595 I_n07r13 [[222, 200, 193, 64, 39, 54, 28, 15, 8, 9]]).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w55 : PLift ((go 2 F_n07r13 (pp F_n07r13) (ps F_n07r13) 5595 0 I_n07r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n12 : Ext F_n07r13 271 0 2 :=
  (ext_split (runD V_n07r13.down c_n07w53.down (by decide) (by decide)) (ext_split (runD V_n07r13.down c_n07w54.down (by decide) (by decide)) (runD V_n07r13.down c_n07w55.down (by decide) (by decide))))

private def F_n07r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (269, 2)]
private def I_n07r14 : List (ℕ × ℕ) := [(0, 1), (3, 4122894990), (4122894992, 4122894993), (4125662415, 4125662416), (4125662418, 8248557405), (8248557407, 8248557408)]
private def V_n07r14 : PLift (RootOK F_n07r14 I_n07r14 = true) := ⟨by decide +kernel⟩
private def c_n07w56 : PLift ((go 2 F_n07r14 (pp F_n07r14) (ps F_n07r14) 271 4377 I_n07r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w57 : PLift ((go 2 F_n07r14 (pp F_n07r14) (ps F_n07r14) 4377 5795 I_n07r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w58 : PLift ((go 2 F_n07r14 (pp F_n07r14) (ps F_n07r14) 5795 0 I_n07r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n13 : Ext F_n07r14 271 0 2 :=
  (ext_split (runD V_n07r14.down c_n07w56.down (by decide) (by decide)) (ext_split (runD V_n07r14.down c_n07w57.down (by decide) (by decide)) (runD V_n07r14.down c_n07w58.down (by decide) (by decide))))

private def F_n07r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (269, 3)]
private def I_n07r15 : List (ℕ × ℕ) := [(0, 1), (3, 1109058866682), (1109058866684, 1109058866685), (1109803189635, 1109803189636), (1109803189638, 2218862056317), (2218862056319, 2218862056320)]
private def V_n07r15 : PLift (RootOK F_n07r15 I_n07r15 = true) := ⟨by decide +kernel⟩
private def c_n07w59 : PLift ((go 2 F_n07r15 (pp F_n07r15) (ps F_n07r15) 271 4801 I_n07r15 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w60 : PLift ((go 2 F_n07r15 (pp F_n07r15) (ps F_n07r15) 4801 0 I_n07r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n14 : Ext F_n07r15 271 0 2 :=
  (ext_split (runD V_n07r15.down c_n07w59.down (by decide) (by decide)) (runD V_n07r15.down c_n07w60.down (by decide) (by decide)))

private def F_n07r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (269, 4)]
private def I_n07r16 : List (ℕ × ℕ) := [(0, 1), (3, 298336835251830), (298336835251832, 298336835251833), (298537058011815, 298537058011816), (298537058011818, 596873893263645), (596873893263647, 596873893263648)]
private def V_n07r16 : PLift (RootOK F_n07r16 I_n07r16 = true) := ⟨by decide +kernel⟩
private def c_n07w61 : PLift ((go 2 F_n07r16 (pp F_n07r16) (ps F_n07r16) 271 0 I_n07r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n15 : Ext F_n07r16 271 0 2 :=
  (runD V_n07r16.down c_n07w61.down (by decide) (by decide))

private def F_n07r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (271, 1)]
private def I_n07r17 : List (ℕ × ℕ) := [(0, 1), (3, 15439428), (15439430, 15439431), (15451065, 15451066), (15451068, 30890493), (30890495, 30890496)]
private def V_n07r17 : PLift (RootOK F_n07r17 I_n07r17 = true) := ⟨by decide +kernel⟩
private def c_n07w62 : PLift ((go 2 F_n07r17 (pp F_n07r17) (ps F_n07r17) 273 3929 I_n07r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w63 : PLift ((go 2 F_n07r17 (pp F_n07r17) (ps F_n07r17) 3929 0 I_n07r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n16 : Ext F_n07r17 273 0 2 :=
  (ext_split (runD V_n07r17.down c_n07w62.down (by decide) (by decide)) (runD V_n07r17.down c_n07w63.down (by decide) (by decide)))

private def F_n07r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (271, 2)]
private def I_n07r18 : List (ℕ × ℕ) := [(0, 1), (3, 4184199366), (4184199368, 4184199369), (4187238615, 4187238616), (4187238618, 8371437981), (8371437983, 8371437984)]
private def V_n07r18 : PLift (RootOK F_n07r18 I_n07r18 = true) := ⟨by decide +kernel⟩
private def c_n07w64 : PLift ((go 2 F_n07r18 (pp F_n07r18) (ps F_n07r18) 273 4139 I_n07r18 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w65 : PLift ((go 2 F_n07r18 (pp F_n07r18) (ps F_n07r18) 4139 0 I_n07r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n17 : Ext F_n07r18 273 0 2 :=
  (ext_split (runD V_n07r18.down c_n07w64.down (by decide) (by decide)) (runD V_n07r18.down c_n07w65.down (by decide) (by decide)))

private def F_n07r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (271, 3)]
private def I_n07r19 : List (ℕ × ℕ) := [(0, 1), (3, 1133918142564), (1133918142566, 1133918142567), (1134741664665, 1134741664666), (1134741664668, 2268659807229), (2268659807231, 2268659807232)]
private def V_n07r19 : PLift (RootOK F_n07r19 I_n07r19 = true) := ⟨by decide +kernel⟩
private def c_n07w66 : PLift ((go 2 F_n07r19 (pp F_n07r19) (ps F_n07r19) 273 4563 I_n07r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w67 : PLift ((go 2 F_n07r19 (pp F_n07r19) (ps F_n07r19) 4563 0 I_n07r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n18 : Ext F_n07r19 273 0 2 :=
  (ext_split (runD V_n07r19.down c_n07w66.down (by decide) (by decide)) (runD V_n07r19.down c_n07w67.down (by decide) (by decide)))

private def F_n07r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (271, 4)]
private def I_n07r20 : List (ℕ × ℕ) := [(0, 1), (3, 307291816749222), (307291816749224, 307291816749225), (307514991124215, 307514991124216), (307514991124218, 614806807873437), (614806807873439, 614806807873440)]
private def V_n07r20 : PLift (RootOK F_n07r20 I_n07r20 = true) := ⟨by decide +kernel⟩
private def c_n07w68 : PLift ((go 2 F_n07r20 (pp F_n07r20) (ps F_n07r20) 273 0 I_n07r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n19 : Ext F_n07r20 273 0 2 :=
  (runD V_n07r20.down c_n07w68.down (by decide) (by decide))

private def c_n07w69 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 273 277 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (277, 1)]
private def I_n07r21 : List (ℕ × ℕ) := [(0, 1), (3, 15778746), (15778748, 15778749), (15793155, 15793156), (15793158, 31571901), (31571903, 31571904)]
private def V_n07r21 : PLift (RootOK F_n07r21 I_n07r21 = true) := ⟨by decide +kernel⟩
private def c_n07w70 : PLift ((go 2 F_n07r21 (pp F_n07r21) (ps F_n07r21) 279 3403 I_n07r21 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w71 : PLift ((go 2 F_n07r21 (pp F_n07r21) (ps F_n07r21) 3403 0 I_n07r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n20 : Ext F_n07r21 279 0 2 :=
  (ext_split (runD V_n07r21.down c_n07w70.down (by decide) (by decide)) (runD V_n07r21.down c_n07w71.down (by decide) (by decide)))

private def F_n07r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (277, 2)]
private def I_n07r22 : List (ℕ × ℕ) := [(0, 1), (3, 4370827038), (4370827040, 4370827041), (4374703935, 4374703936), (4374703938, 8745530973), (8745530975, 8745530976)]
private def V_n07r22 : PLift (RootOK F_n07r22 I_n07r22 = true) := ⟨by decide +kernel⟩
private def c_n07w72 : PLift ((go 2 F_n07r22 (pp F_n07r22) (ps F_n07r22) 279 3583 I_n07r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w73 : PLift ((go 2 F_n07r22 (pp F_n07r22) (ps F_n07r22) 3583 0 I_n07r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n21 : Ext F_n07r22 279 0 2 :=
  (ext_split (runD V_n07r22.down c_n07w72.down (by decide) (by decide)) (runD V_n07r22.down c_n07w73.down (by decide) (by decide)))

private def F_n07r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (277, 3)]
private def I_n07r23 : List (ℕ × ℕ) := [(0, 1), (3, 1210719203922), (1210719203924, 1210719203925), (1211792989995, 1211792989996), (1211792989998, 2422512193917), (2422512193919, 2422512193920)]
private def V_n07r23 : PLift (RootOK F_n07r23 I_n07r23 = true) := ⟨by decide +kernel⟩
private def c_n07w74 : PLift ((go 2 F_n07r23 (pp F_n07r23) (ps F_n07r23) 279 4049 I_n07r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w75 : PLift ((go 2 F_n07r23 (pp F_n07r23) (ps F_n07r23) 4049 0 I_n07r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n22 : Ext F_n07r23 279 0 2 :=
  (ext_split (runD V_n07r23.down c_n07w74.down (by decide) (by decide)) (runD V_n07r23.down c_n07w75.down (by decide) (by decide)))

private def F_n07r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (277, 4)]
private def I_n07r24 : List (ℕ × ℕ) := [(0, 1), (3, 335369219600790), (335369219600792, 335369219600793), (335666658228615, 335666658228616), (335666658228618, 671035877829405), (671035877829407, 671035877829408)]
private def V_n07r24 : PLift (RootOK F_n07r24 I_n07r24 = true) := ⟨by decide +kernel⟩
private def c_n07w76 : PLift ((go 2 F_n07r24 (pp F_n07r24) (ps F_n07r24) 279 0 I_n07r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n23 : Ext F_n07r24 279 0 2 :=
  (runD V_n07r24.down c_n07w76.down (by decide) (by decide))

private def c_n07w77 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 279 281 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (281, 1)]
private def I_n07r25 : List (ℕ × ℕ) := [(0, 1), (3, 16004958), (16004960, 16004961), (16021215, 16021216), (16021218, 32026173), (32026175, 32026176)]
private def V_n07r25 : PLift (RootOK F_n07r25 I_n07r25 = true) := ⟨by decide +kernel⟩
private def c_n07w78 : PLift ((go 2 F_n07r25 (pp F_n07r25) (ps F_n07r25) 283 3125 I_n07r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w79 : PLift ((go 2 F_n07r25 (pp F_n07r25) (ps F_n07r25) 3125 0 I_n07r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n24 : Ext F_n07r25 283 0 2 :=
  (ext_split (runD V_n07r25.down c_n07w78.down (by decide) (by decide)) (runD V_n07r25.down c_n07w79.down (by decide) (by decide)))

private def F_n07r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (281, 2)]
private def I_n07r26 : List (ℕ × ℕ) := [(0, 1), (3, 4497507606), (4497507608, 4497507609), (4501961415, 4501961416), (4501961418, 8999469021), (8999469023, 8999469024)]
private def V_n07r26 : PLift (RootOK F_n07r26 I_n07r26 = true) := ⟨by decide +kernel⟩
private def c_n07w80 : PLift ((go 2 F_n07r26 (pp F_n07r26) (ps F_n07r26) 283 3399 I_n07r26 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w81 : PLift ((go 2 F_n07r26 (pp F_n07r26) (ps F_n07r26) 3399 0 I_n07r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n25 : Ext F_n07r26 283 0 2 :=
  (ext_split (runD V_n07r26.down c_n07w80.down (by decide) (by decide)) (runD V_n07r26.down c_n07w81.down (by decide) (by decide)))

private def F_n07r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (281, 3)]
private def I_n07r27 : List (ℕ × ℕ) := [(0, 1), (3, 1263799751694), (1263799751696, 1263799751697), (1265051157615, 1265051157616), (1265051157618, 2528850909309), (2528850909311, 2528850909312)]
private def V_n07r27 : PLift (RootOK F_n07r27 I_n07r27 = true) := ⟨by decide +kernel⟩
private def c_n07w82 : PLift ((go 2 F_n07r27 (pp F_n07r27) (ps F_n07r27) 283 3815 I_n07r27 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w83 : PLift ((go 2 F_n07r27 (pp F_n07r27) (ps F_n07r27) 3815 0 I_n07r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n26 : Ext F_n07r27 283 0 2 :=
  (ext_split (runD V_n07r27.down c_n07w82.down (by decide) (by decide)) (runD V_n07r27.down c_n07w83.down (by decide) (by decide)))

private def F_n07r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (281, 4)]
private def I_n07r28 : List (ℕ × ℕ) := [(0, 1), (3, 355127730340422), (355127730340424, 355127730340425), (355479375289815, 355479375289816), (355479375289818, 710607105630237), (710607105630239, 710607105630240)]
private def V_n07r28 : PLift (RootOK F_n07r28 I_n07r28 = true) := ⟨by decide +kernel⟩
private def c_n07w84 : PLift ((go 2 F_n07r28 (pp F_n07r28) (ps F_n07r28) 283 0 I_n07r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n27 : Ext F_n07r28 283 0 2 :=
  (runD V_n07r28.down c_n07w84.down (by decide) (by decide))

private def F_n07r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (283, 1)]
private def I_n07r29 : List (ℕ × ℕ) := [(0, 1), (3, 16118064), (16118066, 16118067), (16135245, 16135246), (16135248, 32253309), (32253311, 32253312)]
private def V_n07r29 : PLift (RootOK F_n07r29 I_n07r29 = true) := ⟨by decide +kernel⟩
private def c_n07w85 : PLift ((go 2 F_n07r29 (pp F_n07r29) (ps F_n07r29) 285 3037 I_n07r29 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w86 : PLift ((go 2 F_n07r29 (pp F_n07r29) (ps F_n07r29) 3037 0 I_n07r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n28 : Ext F_n07r29 285 0 2 :=
  (ext_split (runD V_n07r29.down c_n07w85.down (by decide) (by decide)) (runD V_n07r29.down c_n07w86.down (by decide) (by decide)))

private def F_n07r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (283, 2)]
private def I_n07r30 : List (ℕ × ℕ) := [(0, 1), (3, 4561526526), (4561526528, 4561526529), (4566274335, 4566274336), (4566274338, 9127800861), (9127800863, 9127800864)]
private def V_n07r30 : PLift (RootOK F_n07r30 I_n07r30 = true) := ⟨by decide +kernel⟩
private def c_n07w87 : PLift ((go 2 F_n07r30 (pp F_n07r30) (ps F_n07r30) 285 3251 I_n07r30 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w88 : PLift ((go 2 F_n07r30 (pp F_n07r30) (ps F_n07r30) 3251 0 I_n07r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n29 : Ext F_n07r30 285 0 2 :=
  (ext_split (runD V_n07r30.down c_n07w87.down (by decide) (by decide)) (runD V_n07r30.down c_n07w88.down (by decide) (by decide)))

private def F_n07r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (283, 3)]
private def I_n07r31 : List (ℕ × ℕ) := [(0, 1), (3, 1290912121272), (1290912121274, 1290912121275), (1292255636805, 1292255636806), (1292255636808, 2583167758077), (2583167758079, 2583167758080)]
private def V_n07r31 : PLift (RootOK F_n07r31 I_n07r31 = true) := ⟨by decide +kernel⟩
private def c_n07w89 : PLift ((go 2 F_n07r31 (pp F_n07r31) (ps F_n07r31) 285 3701 I_n07r31 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w90 : PLift ((go 2 F_n07r31 (pp F_n07r31) (ps F_n07r31) 3701 0 I_n07r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n30 : Ext F_n07r31 285 0 2 :=
  (ext_split (runD V_n07r31.down c_n07w89.down (by decide) (by decide)) (runD V_n07r31.down c_n07w90.down (by decide) (by decide)))

private def F_n07r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (283, 4)]
private def I_n07r32 : List (ℕ × ℕ) := [(0, 1), (3, 365328130434390), (365328130434392, 365328130434393), (365708345215815, 365708345215816), (365708345215818, 731036475650205), (731036475650207, 731036475650208)]
private def V_n07r32 : PLift (RootOK F_n07r32 I_n07r32 = true) := ⟨by decide +kernel⟩
private def c_n07w91 : PLift ((go 2 F_n07r32 (pp F_n07r32) (ps F_n07r32) 285 0 I_n07r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n31 : Ext F_n07r32 285 0 2 :=
  (runD V_n07r32.down c_n07w91.down (by decide) (by decide))

private def c_n07w92 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 285 293 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (293, 1)]
private def I_n07r33 : List (ℕ × ℕ) := [(0, 1), (3, 16683594), (16683596, 16683597), (16705395, 16705396), (16705398, 33388989), (33388991, 33388992)]
private def V_n07r33 : PLift (RootOK F_n07r33 I_n07r33 = true) := ⟨by decide +kernel⟩
private def c_n07w93 : PLift ((go 2 F_n07r33 (pp F_n07r33) (ps F_n07r33) 295 2621 I_n07r33 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w94 : PLift ((go 2 F_n07r33 (pp F_n07r33) (ps F_n07r33) 2621 0 I_n07r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n32 : Ext F_n07r33 295 0 2 :=
  (ext_split (runD V_n07r33.down c_n07w93.down (by decide) (by decide)) (runD V_n07r33.down c_n07w94.down (by decide) (by decide)))

private def F_n07r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (293, 2)]
private def I_n07r34 : List (ℕ × ℕ) := [(0, 1), (3, 4888407486), (4888407488, 4888407489), (4894680735, 4894680736), (4894680738, 9783088221), (9783088223, 9783088224)]
private def V_n07r34 : PLift (RootOK F_n07r34 I_n07r34 = true) := ⟨by decide +kernel⟩
private def c_n07w95 : PLift ((go 2 F_n07r34 (pp F_n07r34) (ps F_n07r34) 295 2861 I_n07r34 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w96 : PLift ((go 2 F_n07r34 (pp F_n07r34) (ps F_n07r34) 2861 0 I_n07r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n33 : Ext F_n07r34 295 0 2 :=
  (ext_split (runD V_n07r34.down c_n07w95.down (by decide) (by decide)) (runD V_n07r34.down c_n07w96.down (by decide) (by decide)))

private def F_n07r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (293, 3)]
private def I_n07r35 : List (ℕ × ℕ) := [(0, 1), (3, 1432303507842), (1432303507844, 1432303507845), (1434141455355, 1434141455356), (1434141455358, 2866444963197), (2866444963199, 2866444963200)]
private def V_n07r35 : PLift (RootOK F_n07r35 I_n07r35 = true) := ⟨by decide +kernel⟩
private def c_n07w97 : PLift ((go 2 F_n07r35 (pp F_n07r35) (ps F_n07r35) 295 0 I_n07r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n34 : Ext F_n07r35 295 0 2 :=
  (runD V_n07r35.down c_n07w97.down (by decide) (by decide))

private def F_n07r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (293, 4)]
private def I_n07r36 : List (ℕ × ℕ) := [(0, 1), (3, 419664927912150), (419664927912152, 419664927912153), (420203446419015, 420203446419016), (420203446419018, 839868374331165), (839868374331167, 839868374331168)]
private def V_n07r36 : PLift (RootOK F_n07r36 I_n07r36 = true) := ⟨by decide +kernel⟩
private def c_n07w98 : PLift ((go 2 F_n07r36 (pp F_n07r36) (ps F_n07r36) 295 0 I_n07r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n35 : Ext F_n07r36 295 0 2 :=
  (runD V_n07r36.down c_n07w98.down (by decide) (by decide))

private def c_n07w99 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 295 307 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (307, 1)]
private def I_n07r37 : List (ℕ × ℕ) := [(0, 1), (3, 17475336), (17475338, 17475339), (17503605, 17503606), (17503608, 34978941), (34978943, 34978944)]
private def V_n07r37 : PLift (RootOK F_n07r37 I_n07r37 = true) := ⟨by decide +kernel⟩
private def c_n07w100 : PLift ((go 2 F_n07r37 (pp F_n07r37) (ps F_n07r37) 309 2273 I_n07r37 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w101 : PLift ((go 2 F_n07r37 (pp F_n07r37) (ps F_n07r37) 2273 0 I_n07r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n36 : Ext F_n07r37 309 0 2 :=
  (ext_split (runD V_n07r37.down c_n07w100.down (by decide) (by decide)) (runD V_n07r37.down c_n07w101.down (by decide) (by decide)))

private def F_n07r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (307, 2)]
private def I_n07r38 : List (ℕ × ℕ) := [(0, 1), (3, 5365042638), (5365042640, 5365042641), (5373606735, 5373606736), (5373606738, 10738649373), (10738649375, 10738649376)]
private def V_n07r38 : PLift (RootOK F_n07r38 I_n07r38 = true) := ⟨by decide +kernel⟩
private def c_n07w102 : PLift ((go 2 F_n07r38 (pp F_n07r38) (ps F_n07r38) 309 0 I_n07r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n37 : Ext F_n07r38 309 0 2 :=
  (runD V_n07r38.down c_n07w102.down (by decide) (by decide))

private def F_n07r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (307, 3)]
private def I_n07r39 : List (ℕ × ℕ) := [(0, 1), (3, 1647068204352), (1647068204354, 1647068204355), (1649697267645, 1649697267646), (1649697267648, 3296765471997), (3296765471999, 3296765472000)]
private def V_n07r39 : PLift (RootOK F_n07r39 I_n07r39 = true) := ⟨by decide +kernel⟩
private def c_n07w103 : PLift ((go 2 F_n07r39 (pp F_n07r39) (ps F_n07r39) 309 0 I_n07r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n38 : Ext F_n07r39 309 0 2 :=
  (runD V_n07r39.down c_n07w103.down (by decide) (by decide))

private def F_n07r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (307, 4)]
private def I_n07r40 : List (ℕ × ℕ) := [(0, 1), (3, 505649938850550), (505649938850552, 505649938850553), (506457061167015, 506457061167016), (506457061167018, 1012107000017565), (1012107000017567, 1012107000017568)]
private def V_n07r40 : PLift (RootOK F_n07r40 I_n07r40 = true) := ⟨by decide +kernel⟩
private def c_n07w104 : PLift ((go 2 F_n07r40 (pp F_n07r40) (ps F_n07r40) 309 0 I_n07r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n39 : Ext F_n07r40 309 0 2 :=
  (runD V_n07r40.down c_n07w104.down (by decide) (by decide))

private def c_n07w105 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 309 311 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (311, 1)]
private def I_n07r41 : List (ℕ × ℕ) := [(0, 1), (3, 17701548), (17701550, 17701551), (17731665, 17731666), (17731668, 35433213), (35433215, 35433216)]
private def V_n07r41 : PLift (RootOK F_n07r41 I_n07r41 = true) := ⟨by decide +kernel⟩
private def c_n07w106 : PLift ((go 2 F_n07r41 (pp F_n07r41) (ps F_n07r41) 313 2213 I_n07r41 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w107 : PLift ((go 2 F_n07r41 (pp F_n07r41) (ps F_n07r41) 2213 0 I_n07r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n40 : Ext F_n07r41 313 0 2 :=
  (ext_split (runD V_n07r41.down c_n07w106.down (by decide) (by decide)) (runD V_n07r41.down c_n07w107.down (by decide) (by decide)))

private def F_n07r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (311, 2)]
private def I_n07r42 : List (ℕ × ℕ) := [(0, 1), (3, 5505295926), (5505295928, 5505295929), (5514547815, 5514547816), (5514547818, 11019843741), (11019843743, 11019843744)]
private def V_n07r42 : PLift (RootOK F_n07r42 I_n07r42 = true) := ⟨by decide +kernel⟩
private def c_n07w108 : PLift ((go 2 F_n07r42 (pp F_n07r42) (ps F_n07r42) 313 0 I_n07r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n41 : Ext F_n07r42 313 0 2 :=
  (runD V_n07r42.down c_n07w108.down (by decide) (by decide))

private def F_n07r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (311, 3)]
private def I_n07r43 : List (ℕ × ℕ) := [(0, 1), (3, 1712147147484), (1712147147486, 1712147147487), (1715024370465, 1715024370466), (1715024370468, 3427171517949), (3427171517951, 3427171517952)]
private def V_n07r43 : PLift (RootOK F_n07r43 I_n07r43 = true) := ⟨by decide +kernel⟩
private def c_n07w109 : PLift ((go 2 F_n07r43 (pp F_n07r43) (ps F_n07r43) 313 0 I_n07r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n42 : Ext F_n07r43 313 0 2 :=
  (runD V_n07r43.down c_n07w109.down (by decide) (by decide))

private def F_n07r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (311, 4)]
private def I_n07r44 : List (ℕ × ℕ) := [(0, 1), (3, 532477762982022), (532477762982024, 532477762982025), (533372579214615, 533372579214616), (533372579214618, 1065850342196637), (1065850342196639, 1065850342196640)]
private def V_n07r44 : PLift (RootOK F_n07r44 I_n07r44 = true) := ⟨by decide +kernel⟩
private def c_n07w110 : PLift ((go 2 F_n07r44 (pp F_n07r44) (ps F_n07r44) 313 0 I_n07r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n43 : Ext F_n07r44 313 0 2 :=
  (runD V_n07r44.down c_n07w110.down (by decide) (by decide))

private def F_n07r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (313, 1)]
private def I_n07r45 : List (ℕ × ℕ) := [(0, 1), (3, 17814654), (17814656, 17814657), (17845695, 17845696), (17845698, 35660349), (35660351, 35660352)]
private def V_n07r45 : PLift (RootOK F_n07r45 I_n07r45 = true) := ⟨by decide +kernel⟩
private def c_n07w111 : PLift ((go 2 F_n07r45 (pp F_n07r45) (ps F_n07r45) 315 2153 I_n07r45 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w112 : PLift ((go 2 F_n07r45 (pp F_n07r45) (ps F_n07r45) 2153 0 I_n07r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n44 : Ext F_n07r45 315 0 2 :=
  (ext_split (runD V_n07r45.down c_n07w111.down (by decide) (by decide)) (runD V_n07r45.down c_n07w112.down (by decide) (by decide)))

private def F_n07r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (313, 2)]
private def I_n07r46 : List (ℕ × ℕ) := [(0, 1), (3, 5576101206), (5576101208, 5576101209), (5585702535, 5585702536), (5585702538, 11161803741), (11161803743, 11161803744)]
private def V_n07r46 : PLift (RootOK F_n07r46 I_n07r46 = true) := ⟨by decide +kernel⟩
private def c_n07w113 : PLift ((go 2 F_n07r46 (pp F_n07r46) (ps F_n07r46) 315 0 I_n07r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n45 : Ext F_n07r46 315 0 2 :=
  (runD V_n07r46.down c_n07w113.down (by decide) (by decide))

private def F_n07r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (313, 3)]
private def I_n07r47 : List (ℕ × ℕ) := [(0, 1), (3, 1745319791982), (1745319791984, 1745319791985), (1748324893455, 1748324893456), (1748324893458, 3493644685437), (3493644685439, 3493644685440)]
private def V_n07r47 : PLift (RootOK F_n07r47 I_n07r47 = true) := ⟨by decide +kernel⟩
private def c_n07w114 : PLift ((go 2 F_n07r47 (pp F_n07r47) (ps F_n07r47) 315 0 I_n07r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n46 : Ext F_n07r47 315 0 2 :=
  (runD V_n07r47.down c_n07w114.down (by decide) (by decide))

private def F_n07r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (313, 4)]
private def I_n07r48 : List (ℕ × ℕ) := [(0, 1), (3, 546285095004870), (546285095004872, 546285095004873), (547225691651415, 547225691651416), (547225691651418, 1093510786656285), (1093510786656287, 1093510786656288)]
private def V_n07r48 : PLift (RootOK F_n07r48 I_n07r48 = true) := ⟨by decide +kernel⟩
private def c_n07w115 : PLift ((go 2 F_n07r48 (pp F_n07r48) (ps F_n07r48) 315 0 I_n07r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n47 : Ext F_n07r48 315 0 2 :=
  (runD V_n07r48.down c_n07w115.down (by decide) (by decide))

private def c_n07w116 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 315 317 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (317, 1)]
private def I_n07r49 : List (ℕ × ℕ) := [(0, 1), (3, 18040866), (18040868, 18040869), (18073755, 18073756), (18073758, 36114621), (36114623, 36114624)]
private def V_n07r49 : PLift (RootOK F_n07r49 I_n07r49 = true) := ⟨by decide +kernel⟩
private def c_n07w117 : PLift ((go 2 F_n07r49 (pp F_n07r49) (ps F_n07r49) 319 2129 I_n07r49 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w118 : PLift ((go 2 F_n07r49 (pp F_n07r49) (ps F_n07r49) 2129 0 I_n07r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n48 : Ext F_n07r49 319 0 2 :=
  (ext_split (runD V_n07r49.down c_n07w117.down (by decide) (by decide)) (runD V_n07r49.down c_n07w118.down (by decide) (by decide)))

private def F_n07r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (317, 2)]
private def I_n07r50 : List (ℕ × ℕ) := [(0, 1), (3, 5719069038), (5719069040, 5719069041), (5729380335, 5729380336), (5729380338, 11448449373), (11448449375, 11448449376)]
private def V_n07r50 : PLift (RootOK F_n07r50 I_n07r50 = true) := ⟨by decide +kernel⟩
private def c_n07w119 : PLift ((go 2 F_n07r50 (pp F_n07r50) (ps F_n07r50) 319 0 I_n07r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n49 : Ext F_n07r50 319 0 2 :=
  (runD V_n07r50.down c_n07w119.down (by decide) (by decide))

private def F_n07r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (317, 3)]
private def I_n07r51 : List (ℕ × ℕ) := [(0, 1), (3, 1812944999562), (1812944999564, 1812944999565), (1816213566195, 1816213566196), (1816213566198, 3629158565757), (3629158565759, 3629158565760)]
private def V_n07r51 : PLift (RootOK F_n07r51 I_n07r51 = true) := ⟨by decide +kernel⟩
private def c_n07w120 : PLift ((go 2 F_n07r51 (pp F_n07r51) (ps F_n07r51) 319 0 I_n07r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n50 : Ext F_n07r51 319 0 2 :=
  (runD V_n07r51.down c_n07w120.down (by decide) (by decide))

private def F_n07r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (317, 4)]
private def I_n07r52 : List (ℕ × ℕ) := [(0, 1), (3, 574703564975670), (574703564975672, 574703564975673), (575739700483815, 575739700483816), (575739700483818, 1150443265459485), (1150443265459487, 1150443265459488)]
private def V_n07r52 : PLift (RootOK F_n07r52 I_n07r52 = true) := ⟨by decide +kernel⟩
private def c_n07w121 : PLift ((go 2 F_n07r52 (pp F_n07r52) (ps F_n07r52) 319 0 I_n07r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n51 : Ext F_n07r52 319 0 2 :=
  (runD V_n07r52.down c_n07w121.down (by decide) (by decide))

private def c_n07w122 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 319 331 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (331, 1)]
private def I_n07r53 : List (ℕ × ℕ) := [(0, 1), (3, 18832608), (18832610, 18832611), (18871965, 18871966), (18871968, 37704573), (37704575, 37704576)]
private def V_n07r53 : PLift (RootOK F_n07r53 I_n07r53 = true) := ⟨by decide +kernel⟩
private def c_n07w123 : PLift ((go 2 F_n07r53 (pp F_n07r53) (ps F_n07r53) 333 0 I_n07r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n52 : Ext F_n07r53 333 0 2 :=
  (runD V_n07r53.down c_n07w123.down (by decide) (by decide))

private def F_n07r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (331, 2)]
private def I_n07r54 : List (ℕ × ℕ) := [(0, 1), (3, 6233707806), (6233707808, 6233707809), (6246620415, 6246620416), (6246620418, 12480328221), (12480328223, 12480328224)]
private def V_n07r54 : PLift (RootOK F_n07r54 I_n07r54 = true) := ⟨by decide +kernel⟩
private def c_n07w124 : PLift ((go 2 F_n07r54 (pp F_n07r54) (ps F_n07r54) 333 0 I_n07r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n53 : Ext F_n07r54 333 0 2 :=
  (runD V_n07r54.down c_n07w124.down (by decide) (by decide))

private def F_n07r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (331, 3)]
private def I_n07r55 : List (ℕ × ℕ) := [(0, 1), (3, 2063357398344), (2063357398346, 2063357398347), (2067631357365, 2067631357366), (2067631357368, 4130988755709), (4130988755711, 4130988755712)]
private def V_n07r55 : PLift (RootOK F_n07r55 I_n07r55 = true) := ⟨by decide +kernel⟩
private def c_n07w125 : PLift ((go 2 F_n07r55 (pp F_n07r55) (ps F_n07r55) 333 0 I_n07r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n54 : Ext F_n07r55 333 0 2 :=
  (runD V_n07r55.down c_n07w125.down (by decide) (by decide))

private def F_n07r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (331, 4)]
private def I_n07r56 : List (ℕ × ℕ) := [(0, 1), (3, 682971298966422), (682971298966424, 682971298966425), (684385979287815, 684385979287816), (684385979287818, 1367357278254237), (1367357278254239, 1367357278254240)]
private def V_n07r56 : PLift (RootOK F_n07r56 I_n07r56 = true) := ⟨by decide +kernel⟩
private def c_n07w126 : PLift ((go 2 F_n07r56 (pp F_n07r56) (ps F_n07r56) 333 0 I_n07r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n55 : Ext F_n07r56 333 0 2 :=
  (runD V_n07r56.down c_n07w126.down (by decide) (by decide))

private def c_n07w127 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 333 337 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (337, 1)]
private def I_n07r57 : List (ℕ × ℕ) := [(0, 1), (3, 19171926), (19171928, 19171929), (19214055, 19214056), (19214058, 38385981), (38385983, 38385984)]
private def V_n07r57 : PLift (RootOK F_n07r57 I_n07r57 = true) := ⟨by decide +kernel⟩
private def c_n07w128 : PLift ((go 2 F_n07r57 (pp F_n07r57) (ps F_n07r57) 339 0 I_n07r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n56 : Ext F_n07r57 339 0 2 :=
  (runD V_n07r57.down c_n07w128.down (by decide) (by decide))

private def F_n07r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (337, 2)]
private def I_n07r58 : List (ℕ × ℕ) := [(0, 1), (3, 6461053638), (6461053640, 6461053641), (6475136535, 6475136536), (6475136538, 12936190173), (12936190175, 12936190176)]
private def V_n07r58 : PLift (RootOK F_n07r58 I_n07r58 = true) := ⟨by decide +kernel⟩
private def c_n07w129 : PLift ((go 2 F_n07r58 (pp F_n07r58) (ps F_n07r58) 339 0 I_n07r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n57 : Ext F_n07r58 339 0 2 :=
  (runD V_n07r58.down c_n07w129.down (by decide) (by decide))

private def F_n07r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (337, 3)]
private def I_n07r59 : List (ℕ × ℕ) := [(0, 1), (3, 2177375190582), (2177375190584, 2177375190585), (2182121012295, 2182121012296), (2182121012298, 4359496202877), (4359496202879, 4359496202880)]
private def V_n07r59 : PLift (RootOK F_n07r59 I_n07r59 = true) := ⟨by decide +kernel⟩
private def c_n07w130 : PLift ((go 2 F_n07r59 (pp F_n07r59) (ps F_n07r59) 339 0 I_n07r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n58 : Ext F_n07r59 339 0 2 :=
  (runD V_n07r59.down c_n07w130.down (by decide) (by decide))

private def F_n07r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (337, 4)]
private def I_n07r60 : List (ℕ × ℕ) := [(0, 1), (3, 733775439340710), (733775439340712, 733775439340713), (735374781143415, 735374781143416), (735374781143418, 1469150220484125), (1469150220484127, 1469150220484128)]
private def V_n07r60 : PLift (RootOK F_n07r60 I_n07r60 = true) := ⟨by decide +kernel⟩
private def c_n07w131 : PLift ((go 2 F_n07r60 (pp F_n07r60) (ps F_n07r60) 339 0 I_n07r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n59 : Ext F_n07r60 339 0 2 :=
  (runD V_n07r60.down c_n07w131.down (by decide) (by decide))

private def c_n07w132 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 339 347 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (347, 1)]
private def I_n07r61 : List (ℕ × ℕ) := [(0, 1), (3, 19737456), (19737458, 19737459), (19784205, 19784206), (19784208, 39521661), (39521663, 39521664)]
private def V_n07r61 : PLift (RootOK F_n07r61 I_n07r61 = true) := ⟨by decide +kernel⟩
private def c_n07w133 : PLift ((go 2 F_n07r61 (pp F_n07r61) (ps F_n07r61) 349 0 I_n07r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n60 : Ext F_n07r61 349 0 2 :=
  (runD V_n07r61.down c_n07w133.down (by decide) (by decide))

private def F_n07r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (347, 2)]
private def I_n07r62 : List (ℕ × ℕ) := [(0, 1), (3, 6849011838), (6849011840, 6849011841), (6865119135, 6865119136), (6865119138, 13714130973), (13714130975, 13714130976)]
private def V_n07r62 : PLift (RootOK F_n07r62 I_n07r62 = true) := ⟨by decide +kernel⟩
private def c_n07w134 : PLift ((go 2 F_n07r62 (pp F_n07r62) (ps F_n07r62) 349 0 I_n07r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n61 : Ext F_n07r62 349 0 2 :=
  (runD V_n07r62.down c_n07w134.down (by decide) (by decide))

private def F_n07r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (347, 3)]
private def I_n07r63 : List (ℕ × ℕ) := [(0, 1), (3, 2376607222392), (2376607222394, 2376607222395), (2382196339845, 2382196339846), (2382196339848, 4758803562237), (4758803562239, 4758803562240)]
private def V_n07r63 : PLift (RootOK F_n07r63 I_n07r63 = true) := ⟨by decide +kernel⟩
private def c_n07w135 : PLift ((go 2 F_n07r63 (pp F_n07r63) (ps F_n07r63) 349 0 I_n07r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n62 : Ext F_n07r63 349 0 2 :=
  (runD V_n07r63.down c_n07w135.down (by decide) (by decide))

private def F_n07r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (347, 4)]
private def I_n07r64 : List (ℕ × ℕ) := [(0, 1), (3, 824682706284630), (824682706284632, 824682706284633), (826622129926215, 826622129926216), (826622129926218, 1651304836210845), (1651304836210847, 1651304836210848)]
private def V_n07r64 : PLift (RootOK F_n07r64 I_n07r64 = true) := ⟨by decide +kernel⟩
private def c_n07w136 : PLift ((go 2 F_n07r64 (pp F_n07r64) (ps F_n07r64) 349 0 I_n07r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n63 : Ext F_n07r64 349 0 2 :=
  (runD V_n07r64.down c_n07w136.down (by decide) (by decide))

private def F_n07r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (349, 1)]
private def I_n07r65 : List (ℕ × ℕ) := [(0, 1), (3, 19850562), (19850564, 19850565), (19898235, 19898236), (19898238, 39748797), (39748799, 39748800)]
private def V_n07r65 : PLift (RootOK F_n07r65 I_n07r65 = true) := ⟨by decide +kernel⟩
private def c_n07w137 : PLift ((go 2 F_n07r65 (pp F_n07r65) (ps F_n07r65) 351 0 I_n07r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n64 : Ext F_n07r65 351 0 2 :=
  (runD V_n07r65.down c_n07w137.down (by decide) (by decide))

private def F_n07r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (349, 2)]
private def I_n07r66 : List (ℕ × ℕ) := [(0, 1), (3, 6927960750), (6927960752, 6927960753), (6944484015, 6944484016), (6944484018, 13872444765), (13872444767, 13872444768)]
private def V_n07r66 : PLift (RootOK F_n07r66 I_n07r66 = true) := ⟨by decide +kernel⟩
private def c_n07w138 : PLift ((go 2 F_n07r66 (pp F_n07r66) (ps F_n07r66) 351 0 I_n07r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n65 : Ext F_n07r66 351 0 2 :=
  (runD V_n07r66.down c_n07w138.down (by decide) (by decide))

private def F_n07r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (349, 3)]
private def I_n07r67 : List (ℕ × ℕ) := [(0, 1), (3, 2417858416362), (2417858416364, 2417858416365), (2423624921235, 2423624921236), (2423624921238, 4841483337597), (4841483337599, 4841483337600)]
private def V_n07r67 : PLift (RootOK F_n07r67 I_n07r67 = true) := ⟨by decide +kernel⟩
private def c_n07w139 : PLift ((go 2 F_n07r67 (pp F_n07r67) (ps F_n07r67) 351 0 I_n07r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n66 : Ext F_n07r67 351 0 2 :=
  (runD V_n07r67.down c_n07w139.down (by decide) (by decide))

private def F_n07r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (349, 4)]
private def I_n07r68 : List (ℕ × ℕ) := [(0, 1), (3, 843832587424950), (843832587424952, 843832587424953), (845845097511015, 845845097511016), (845845097511018, 1689677684935965), (1689677684935967, 1689677684935968)]
private def V_n07r68 : PLift (RootOK F_n07r68 I_n07r68 = true) := ⟨by decide +kernel⟩
private def c_n07w140 : PLift ((go 2 F_n07r68 (pp F_n07r68) (ps F_n07r68) 351 0 I_n07r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n67 : Ext F_n07r68 351 0 2 :=
  (runD V_n07r68.down c_n07w140.down (by decide) (by decide))

private def c_n07w141 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 351 353 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (353, 1)]
private def I_n07r69 : List (ℕ × ℕ) := [(0, 1), (3, 20076774), (20076776, 20076777), (20126295, 20126296), (20126298, 40203069), (40203071, 40203072)]
private def V_n07r69 : PLift (RootOK F_n07r69 I_n07r69 = true) := ⟨by decide +kernel⟩
private def c_n07w142 : PLift ((go 2 F_n07r69 (pp F_n07r69) (ps F_n07r69) 355 0 I_n07r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n68 : Ext F_n07r69 355 0 2 :=
  (runD V_n07r69.down c_n07w142.down (by decide) (by decide))

private def F_n07r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (353, 2)]
private def I_n07r70 : List (ℕ × ℕ) := [(0, 1), (3, 7087215846), (7087215848, 7087215849), (7104582135, 7104582136), (7104582138, 14191797981), (14191797983, 14191797984)]
private def V_n07r70 : PLift (RootOK F_n07r70 I_n07r70 = true) := ⟨by decide +kernel⟩
private def c_n07w143 : PLift ((go 2 F_n07r70 (pp F_n07r70) (ps F_n07r70) 355 0 I_n07r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n69 : Ext F_n07r70 355 0 2 :=
  (runD V_n07r70.down c_n07w143.down (by decide) (by decide))

private def F_n07r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (353, 3)]
private def I_n07r71 : List (ℕ × ℕ) := [(0, 1), (3, 2501787308262), (2501787308264, 2501787308265), (2507917493655, 2507917493656), (2507917493658, 5009704801917), (5009704801919, 5009704801920)]
private def V_n07r71 : PLift (RootOK F_n07r71 I_n07r71 = true) := ⟨by decide +kernel⟩
private def c_n07w144 : PLift ((go 2 F_n07r71 (pp F_n07r71) (ps F_n07r71) 355 0 I_n07r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n70 : Ext F_n07r71 355 0 2 :=
  (runD V_n07r71.down c_n07w144.down (by decide) (by decide))

private def F_n07r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (353, 4)]
private def I_n07r72 : List (ℕ × ℕ) := [(0, 1), (3, 883130919931110), (883130919931112, 883130919931113), (885294875260215, 885294875260216), (885294875260218, 1768425795191325), (1768425795191327, 1768425795191328)]
private def V_n07r72 : PLift (RootOK F_n07r72 I_n07r72 = true) := ⟨by decide +kernel⟩
private def c_n07w145 : PLift ((go 2 F_n07r72 (pp F_n07r72) (ps F_n07r72) 355 0 I_n07r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n71 : Ext F_n07r72 355 0 2 :=
  (runD V_n07r72.down c_n07w145.down (by decide) (by decide))

private def c_n07w146 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 355 359 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (359, 1)]
private def I_n07r73 : List (ℕ × ℕ) := [(0, 1), (3, 20416092), (20416094, 20416095), (20468385, 20468386), (20468388, 40884477), (40884479, 40884480)]
private def V_n07r73 : PLift (RootOK F_n07r73 I_n07r73 = true) := ⟨by decide +kernel⟩
private def c_n07w147 : PLift ((go 2 F_n07r73 (pp F_n07r73) (ps F_n07r73) 361 0 I_n07r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n72 : Ext F_n07r73 361 0 2 :=
  (runD V_n07r73.down c_n07w147.down (by decide) (by decide))

private def F_n07r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (359, 2)]
private def I_n07r74 : List (ℕ × ℕ) := [(0, 1), (3, 7329491670), (7329491672, 7329491673), (7348150215, 7348150216), (7348150218, 14677641885), (14677641887, 14677641888)]
private def V_n07r74 : PLift (RootOK F_n07r74 I_n07r74 = true) := ⟨by decide +kernel⟩
private def c_n07w148 : PLift ((go 2 F_n07r74 (pp F_n07r74) (ps F_n07r74) 361 0 I_n07r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n73 : Ext F_n07r74 361 0 2 :=
  (runD V_n07r74.down c_n07w148.down (by decide) (by decide))

private def F_n07r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (359, 3)]
private def I_n07r75 : List (ℕ × ℕ) := [(0, 1), (3, 2631287624172), (2631287624174, 2631287624175), (2637985927185, 2637985927186), (2637985927188, 5269273551357), (5269273551359, 5269273551360)]
private def V_n07r75 : PLift (RootOK F_n07r75 I_n07r75 = true) := ⟨by decide +kernel⟩
private def c_n07w149 : PLift ((go 2 F_n07r75 (pp F_n07r75) (ps F_n07r75) 361 0 I_n07r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n74 : Ext F_n07r75 361 0 2 :=
  (runD V_n07r75.down c_n07w149.down (by decide) (by decide))

private def F_n07r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (359, 4)]
private def I_n07r76 : List (ℕ × ℕ) := [(0, 1), (3, 944632257192390), (944632257192392, 944632257192393), (947036947859415, 947036947859416), (947036947859418, 1891669205051805), (1891669205051807, 1891669205051808)]
private def V_n07r76 : PLift (RootOK F_n07r76 I_n07r76 = true) := ⟨by decide +kernel⟩
private def c_n07w150 : PLift ((go 2 F_n07r76 (pp F_n07r76) (ps F_n07r76) 361 0 I_n07r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n75 : Ext F_n07r76 361 0 2 :=
  (runD V_n07r76.down c_n07w150.down (by decide) (by decide))

private def c_n07w151 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 361 367 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (367, 1)]
private def I_n07r77 : List (ℕ × ℕ) := [(0, 1), (3, 20868516), (20868518, 20868519), (20924505, 20924506), (20924508, 41793021), (41793023, 41793024)]
private def V_n07r77 : PLift (RootOK F_n07r77 I_n07r77 = true) := ⟨by decide +kernel⟩
private def c_n07w152 : PLift ((go 2 F_n07r77 (pp F_n07r77) (ps F_n07r77) 369 1489 I_n07r77 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w153 : PLift ((go 2 F_n07r77 (pp F_n07r77) (ps F_n07r77) 1489 0 I_n07r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n76 : Ext F_n07r77 369 0 2 :=
  (ext_split (runD V_n07r77.down c_n07w152.down (by decide) (by decide)) (runD V_n07r77.down c_n07w153.down (by decide) (by decide)))

private def F_n07r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (367, 2)]
private def I_n07r78 : List (ℕ × ℕ) := [(0, 1), (3, 7658860038), (7658860040, 7658860041), (7679293335, 7679293336), (7679293338, 15338153373), (15338153375, 15338153376)]
private def V_n07r78 : PLift (RootOK F_n07r78 I_n07r78 = true) := ⟨by decide +kernel⟩
private def c_n07w154 : PLift ((go 2 F_n07r78 (pp F_n07r78) (ps F_n07r78) 369 0 I_n07r78 [[329, 245, 123, 293, 85, 148, 147, 13, 9, 3]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n77 : Ext F_n07r78 369 0 2 :=
  (runD V_n07r78.down c_n07w154.down (by decide) (by decide))

private def F_n07r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (367, 3)]
private def I_n07r79 : List (ℕ × ℕ) := [(0, 1), (3, 2810801748612), (2810801748614, 2810801748615), (2818300653945, 2818300653946), (2818300653948, 5629102402557), (5629102402559, 5629102402560)]
private def V_n07r79 : PLift (RootOK F_n07r79 I_n07r79 = true) := ⟨by decide +kernel⟩
private def c_n07w155 : PLift ((go 2 F_n07r79 (pp F_n07r79) (ps F_n07r79) 369 0 I_n07r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n78 : Ext F_n07r79 369 0 2 :=
  (runD V_n07r79.down c_n07w155.down (by decide) (by decide))

private def F_n07r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (367, 4)]
private def I_n07r80 : List (ℕ × ℕ) := [(0, 1), (3, 1031564241855270), (1031564241855272, 1031564241855273), (1034316339997815, 1034316339997816), (1034316339997818, 2065880581853085), (2065880581853087, 2065880581853088)]
private def V_n07r80 : PLift (RootOK F_n07r80 I_n07r80 = true) := ⟨by decide +kernel⟩
private def c_n07w156 : PLift ((go 2 F_n07r80 (pp F_n07r80) (ps F_n07r80) 369 0 I_n07r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n79 : Ext F_n07r80 369 0 2 :=
  (runD V_n07r80.down c_n07w156.down (by decide) (by decide))

private def c_n07w157 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 369 373 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (373, 1)]
private def I_n07r81 : List (ℕ × ℕ) := [(0, 1), (3, 21207834), (21207836, 21207837), (21266595, 21266596), (21266598, 42474429), (42474431, 42474432)]
private def V_n07r81 : PLift (RootOK F_n07r81 I_n07r81 = true) := ⟨by decide +kernel⟩
private def c_n07w158 : PLift ((go 2 F_n07r81 (pp F_n07r81) (ps F_n07r81) 375 0 I_n07r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n80 : Ext F_n07r81 375 0 2 :=
  (runD V_n07r81.down c_n07w158.down (by decide) (by decide))

private def F_n07r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (373, 2)]
private def I_n07r82 : List (ℕ × ℕ) := [(0, 1), (3, 7910636766), (7910636768, 7910636769), (7932439935, 7932439936), (7932439938, 15843076701), (15843076703, 15843076704)]
private def V_n07r82 : PLift (RootOK F_n07r82 I_n07r82 = true) := ⟨by decide +kernel⟩
private def c_n07w159 : PLift ((go 2 F_n07r82 (pp F_n07r82) (ps F_n07r82) 375 0 I_n07r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n81 : Ext F_n07r82 375 0 2 :=
  (runD V_n07r82.down c_n07w159.down (by decide) (by decide))

private def F_n07r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (373, 3)]
private def I_n07r83 : List (ℕ × ℕ) := [(0, 1), (3, 2950667628402), (2950667628404, 2950667628405), (2958800095755, 2958800095756), (2958800095758, 5909467724157), (5909467724159, 5909467724160)]
private def V_n07r83 : PLift (RootOK F_n07r83 I_n07r83 = true) := ⟨by decide +kernel⟩
private def c_n07w160 : PLift ((go 2 F_n07r83 (pp F_n07r83) (ps F_n07r83) 375 0 I_n07r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n82 : Ext F_n07r83 375 0 2 :=
  (runD V_n07r83.down c_n07w160.down (by decide) (by decide))

private def F_n07r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (373, 4)]
private def I_n07r84 : List (ℕ × ℕ) := [(0, 1), (3, 1100599025508630), (1100599025508632, 1100599025508633), (1103632435716615, 1103632435716616), (1103632435716618, 2204231461225245), (2204231461225247, 2204231461225248)]
private def V_n07r84 : PLift (RootOK F_n07r84 I_n07r84 = true) := ⟨by decide +kernel⟩
private def c_n07w161 : PLift ((go 2 F_n07r84 (pp F_n07r84) (ps F_n07r84) 375 0 I_n07r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n83 : Ext F_n07r84 375 0 2 :=
  (runD V_n07r84.down c_n07w161.down (by decide) (by decide))

private def c_n07w162 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 375 379 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (379, 1)]
private def I_n07r85 : List (ℕ × ℕ) := [(0, 1), (3, 21547152), (21547154, 21547155), (21608685, 21608686), (21608688, 43155837), (43155839, 43155840)]
private def V_n07r85 : PLift (RootOK F_n07r85 I_n07r85 = true) := ⟨by decide +kernel⟩
private def c_n07w163 : PLift ((go 2 F_n07r85 (pp F_n07r85) (ps F_n07r85) 381 0 I_n07r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n84 : Ext F_n07r85 381 0 2 :=
  (runD V_n07r85.down c_n07w163.down (by decide) (by decide))

private def F_n07r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (379, 2)]
private def I_n07r86 : List (ℕ × ℕ) := [(0, 1), (3, 8166485310), (8166485312, 8166485313), (8189691615, 8189691616), (8189691618, 16356176925), (16356176927, 16356176928)]
private def V_n07r86 : PLift (RootOK F_n07r86 I_n07r86 = true) := ⟨by decide +kernel⟩
private def c_n07w164 : PLift ((go 2 F_n07r86 (pp F_n07r86) (ps F_n07r86) 381 0 I_n07r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n85 : Ext F_n07r86 381 0 2 :=
  (runD V_n07r86.down c_n07w164.down (by decide) (by decide))

private def F_n07r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (379, 3)]
private def I_n07r87 : List (ℕ × ℕ) := [(0, 1), (3, 3095098047192), (3095098047194, 3095098047195), (3103893122085, 3103893122086), (3103893122088, 6198991169277), (6198991169279, 6198991169280)]
private def V_n07r87 : PLift (RootOK F_n07r87 I_n07r87 = true) := ⟨by decide +kernel⟩
private def c_n07w165 : PLift ((go 2 F_n07r87 (pp F_n07r87) (ps F_n07r87) 381 0 I_n07r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n86 : Ext F_n07r87 381 0 2 :=
  (runD V_n07r87.down c_n07w165.down (by decide) (by decide))

private def F_n07r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (379, 4)]
private def I_n07r88 : List (ℕ × ℕ) := [(0, 1), (3, 1173042160000470), (1173042160000472, 1173042160000473), (1176375493270215, 1176375493270216), (1176375493270218, 2349417653270685), (2349417653270687, 2349417653270688)]
private def V_n07r88 : PLift (RootOK F_n07r88 I_n07r88 = true) := ⟨by decide +kernel⟩
private def c_n07w166 : PLift ((go 2 F_n07r88 (pp F_n07r88) (ps F_n07r88) 381 0 I_n07r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n87 : Ext F_n07r88 381 0 2 :=
  (runD V_n07r88.down c_n07w166.down (by decide) (by decide))

private def c_n07w167 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 381 383 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (383, 1)]
private def I_n07r89 : List (ℕ × ℕ) := [(0, 1), (3, 21773364), (21773366, 21773367), (21836745, 21836746), (21836748, 43610109), (43610111, 43610112)]
private def V_n07r89 : PLift (RootOK F_n07r89 I_n07r89 = true) := ⟨by decide +kernel⟩
private def c_n07w168 : PLift ((go 2 F_n07r89 (pp F_n07r89) (ps F_n07r89) 385 0 I_n07r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n88 : Ext F_n07r89 385 0 2 :=
  (runD V_n07r89.down c_n07w168.down (by decide) (by decide))

private def F_n07r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (383, 2)]
private def I_n07r90 : List (ℕ × ℕ) := [(0, 1), (3, 8339313126), (8339313128, 8339313129), (8363473335, 8363473336), (8363473338, 16702786461), (16702786463, 16702786464)]
private def V_n07r90 : PLift (RootOK F_n07r90 I_n07r90 = true) := ⟨by decide +kernel⟩
private def c_n07w169 : PLift ((go 2 F_n07r90 (pp F_n07r90) (ps F_n07r90) 385 0 I_n07r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n89 : Ext F_n07r90 385 0 2 :=
  (runD V_n07r90.down c_n07w169.down (by decide) (by decide))

private def F_n07r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (383, 3)]
private def I_n07r91 : List (ℕ × ℕ) := [(0, 1), (3, 3193957041972), (3193957041974, 3193957041975), (3203210287305, 3203210287306), (3203210287308, 6397167329277), (6397167329279, 6397167329280)]
private def V_n07r91 : PLift (RootOK F_n07r91 I_n07r91 = true) := ⟨by decide +kernel⟩
private def c_n07w170 : PLift ((go 2 F_n07r91 (pp F_n07r91) (ps F_n07r91) 385 0 I_n07r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n90 : Ext F_n07r91 385 0 2 :=
  (runD V_n07r91.down c_n07w170.down (by decide) (by decide))

private def F_n07r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (383, 4)]
private def I_n07r92 : List (ℕ × ℕ) := [(0, 1), (3, 1223285547189990), (1223285547189992, 1223285547189993), (1226829540037815, 1226829540037816), (1226829540037818, 2450115087227805), (2450115087227807, 2450115087227808)]
private def V_n07r92 : PLift (RootOK F_n07r92 I_n07r92 = true) := ⟨by decide +kernel⟩
private def c_n07w171 : PLift ((go 2 F_n07r92 (pp F_n07r92) (ps F_n07r92) 385 0 I_n07r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n91 : Ext F_n07r92 385 0 2 :=
  (runD V_n07r92.down c_n07w171.down (by decide) (by decide))

private def c_n07w172 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 385 389 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (389, 1)]
private def I_n07r93 : List (ℕ × ℕ) := [(0, 1), (3, 22112682), (22112684, 22112685), (22178835, 22178836), (22178838, 44291517), (44291519, 44291520)]
private def V_n07r93 : PLift (RootOK F_n07r93 I_n07r93 = true) := ⟨by decide +kernel⟩
private def c_n07w173 : PLift ((go 2 F_n07r93 (pp F_n07r93) (ps F_n07r93) 391 0 I_n07r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n92 : Ext F_n07r93 391 0 2 :=
  (runD V_n07r93.down c_n07w173.down (by decide) (by decide))

private def F_n07r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (389, 2)]
private def I_n07r94 : List (ℕ × ℕ) := [(0, 1), (3, 8601948030), (8601948032, 8601948033), (8627566815, 8627566816), (8627566818, 17229514845), (17229514847, 17229514848)]
private def V_n07r94 : PLift (RootOK F_n07r94 I_n07r94 = true) := ⟨by decide +kernel⟩
private def c_n07w174 : PLift ((go 2 F_n07r94 (pp F_n07r94) (ps F_n07r94) 391 0 I_n07r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n93 : Ext F_n07r94 391 0 2 :=
  (runD V_n07r94.down c_n07w174.down (by decide) (by decide))

private def F_n07r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (389, 3)]
private def I_n07r95 : List (ℕ × ℕ) := [(0, 1), (3, 3346157898402), (3346157898404, 3346157898405), (3356123491035, 3356123491036), (3356123491038, 6702281389437), (6702281389439, 6702281389440)]
private def V_n07r95 : PLift (RootOK F_n07r95 I_n07r95 = true) := ⟨by decide +kernel⟩
private def c_n07w175 : PLift ((go 2 F_n07r95 (pp F_n07r95) (ps F_n07r95) 391 0 I_n07r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n94 : Ext F_n07r95 391 0 2 :=
  (runD V_n07r95.down c_n07w175.down (by decide) (by decide))

private def F_n07r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (389, 4)]
private def I_n07r96 : List (ℕ × ℕ) := [(0, 1), (3, 1301655422593110), (1301655422593112, 1301655422593113), (1305532038012615, 1305532038012616), (1305532038012618, 2607187460605725), (2607187460605727, 2607187460605728)]
private def V_n07r96 : PLift (RootOK F_n07r96 I_n07r96 = true) := ⟨by decide +kernel⟩
private def c_n07w176 : PLift ((go 2 F_n07r96 (pp F_n07r96) (ps F_n07r96) 391 0 I_n07r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n95 : Ext F_n07r96 391 0 2 :=
  (runD V_n07r96.down c_n07w176.down (by decide) (by decide))

private def c_n07w177 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 391 397 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (397, 1)]
private def I_n07r97 : List (ℕ × ℕ) := [(0, 1), (3, 22565106), (22565108, 22565109), (22634955, 22634956), (22634958, 45200061), (45200063, 45200064)]
private def V_n07r97 : PLift (RootOK F_n07r97 I_n07r97 = true) := ⟨by decide +kernel⟩
private def c_n07w178 : PLift ((go 2 F_n07r97 (pp F_n07r97) (ps F_n07r97) 399 0 I_n07r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n96 : Ext F_n07r97 399 0 2 :=
  (runD V_n07r97.down c_n07w178.down (by decide) (by decide))

private def F_n07r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (397, 2)]
private def I_n07r98 : List (ℕ × ℕ) := [(0, 1), (3, 8958461838), (8958461840, 8958461841), (8986077135, 8986077136), (8986077138, 17944538973), (17944538975, 17944538976)]
private def V_n07r98 : PLift (RootOK F_n07r98 I_n07r98 = true) := ⟨by decide +kernel⟩
private def c_n07w179 : PLift ((go 2 F_n07r98 (pp F_n07r98) (ps F_n07r98) 399 0 I_n07r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n97 : Ext F_n07r98 399 0 2 :=
  (runD V_n07r98.down c_n07w179.down (by decide) (by decide))

private def F_n07r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (397, 3)]
private def I_n07r99 : List (ℕ × ℕ) := [(0, 1), (3, 3556509464442), (3556509464444, 3556509464445), (3567472622595, 3567472622596), (3567472622598, 7123982087037), (7123982087039, 7123982087040)]
private def V_n07r99 : PLift (RootOK F_n07r99 I_n07r99 = true) := ⟨by decide +kernel⟩
private def c_n07w180 : PLift ((go 2 F_n07r99 (pp F_n07r99) (ps F_n07r99) 399 0 I_n07r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n98 : Ext F_n07r99 399 0 2 :=
  (runD V_n07r99.down c_n07w180.down (by decide) (by decide))

private def F_n07r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (397, 4)]
private def I_n07r100 : List (ℕ × ℕ) := [(0, 1), (3, 1411934257498230), (1411934257498232, 1411934257498233), (1416286631170215, 1416286631170216), (1416286631170218, 2828220888668445), (2828220888668447, 2828220888668448)]
private def V_n07r100 : PLift (RootOK F_n07r100 I_n07r100 = true) := ⟨by decide +kernel⟩
private def c_n07w181 : PLift ((go 2 F_n07r100 (pp F_n07r100) (ps F_n07r100) 399 0 I_n07r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n99 : Ext F_n07r100 399 0 2 :=
  (runD V_n07r100.down c_n07w181.down (by decide) (by decide))

private def c_n07w182 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 399 401 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (401, 1)]
private def I_n07r101 : List (ℕ × ℕ) := [(0, 1), (3, 22791318), (22791320, 22791321), (22863015, 22863016), (22863018, 45654333), (45654335, 45654336)]
private def V_n07r101 : PLift (RootOK F_n07r101 I_n07r101 = true) := ⟨by decide +kernel⟩
private def c_n07w183 : PLift ((go 2 F_n07r101 (pp F_n07r101) (ps F_n07r101) 403 0 I_n07r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n100 : Ext F_n07r101 403 0 2 :=
  (runD V_n07r101.down c_n07w183.down (by decide) (by decide))

private def F_n07r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (401, 2)]
private def I_n07r102 : List (ℕ × ℕ) := [(0, 1), (3, 9139433286), (9139433288, 9139433289), (9168069015, 9168069016), (9168069018, 18307502301), (18307502303, 18307502304)]
private def V_n07r102 : PLift (RootOK F_n07r102 I_n07r102 = true) := ⟨by decide +kernel⟩
private def c_n07w184 : PLift ((go 2 F_n07r102 (pp F_n07r102) (ps F_n07r102) 403 0 I_n07r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n101 : Ext F_n07r102 403 0 2 :=
  (runD V_n07r102.down c_n07w184.down (by decide) (by decide))

private def F_n07r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (401, 3)]
private def I_n07r103 : List (ℕ × ℕ) := [(0, 1), (3, 3664912862454), (3664912862456, 3664912862457), (3676395675015, 3676395675016), (3676395675018, 7341308537469), (7341308537471, 7341308537472)]
private def V_n07r103 : PLift (RootOK F_n07r103 I_n07r103 = true) := ⟨by decide +kernel⟩
private def c_n07w185 : PLift ((go 2 F_n07r103 (pp F_n07r103) (ps F_n07r103) 403 0 I_n07r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n102 : Ext F_n07r103 403 0 2 :=
  (runD V_n07r103.down c_n07w185.down (by decide) (by decide))

private def F_n07r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (401, 4)]
private def I_n07r104 : List (ℕ × ℕ) := [(0, 1), (3, 1469630057958822), (1469630057958824, 1469630057958825), (1474234665681015, 1474234665681016), (1474234665681018, 2943864723639837), (2943864723639839, 2943864723639840)]
private def V_n07r104 : PLift (RootOK F_n07r104 I_n07r104 = true) := ⟨by decide +kernel⟩
private def c_n07w186 : PLift ((go 2 F_n07r104 (pp F_n07r104) (ps F_n07r104) 403 0 I_n07r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n103 : Ext F_n07r104 403 0 2 :=
  (runD V_n07r104.down c_n07w186.down (by decide) (by decide))

private def c_n07w187 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 403 409 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (409, 1)]
private def I_n07r105 : List (ℕ × ℕ) := [(0, 1), (3, 23243742), (23243744, 23243745), (23319135, 23319136), (23319138, 46562877), (46562879, 46562880)]
private def V_n07r105 : PLift (RootOK F_n07r105 I_n07r105 = true) := ⟨by decide +kernel⟩
private def c_n07w188 : PLift ((go 2 F_n07r105 (pp F_n07r105) (ps F_n07r105) 411 0 I_n07r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n104 : Ext F_n07r105 411 0 2 :=
  (runD V_n07r105.down c_n07w188.down (by decide) (by decide))

private def F_n07r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (409, 2)]
private def I_n07r106 : List (ℕ × ℕ) := [(0, 1), (3, 9506805270), (9506805272, 9506805273), (9537526215, 9537526216), (9537526218, 19044331485), (19044331487, 19044331488)]
private def V_n07r106 : PLift (RootOK F_n07r106 I_n07r106 = true) := ⟨by decide +kernel⟩
private def c_n07w189 : PLift ((go 2 F_n07r106 (pp F_n07r106) (ps F_n07r106) 411 0 I_n07r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n105 : Ext F_n07r106 411 0 2 :=
  (runD V_n07r106.down c_n07w189.down (by decide) (by decide))

private def F_n07r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (409, 3)]
private def I_n07r107 : List (ℕ × ℕ) := [(0, 1), (3, 3888283470222), (3888283470224, 3888283470225), (3900848221935, 3900848221936), (3900848221938, 7789131692157), (7789131692159, 7789131692160)]
private def V_n07r107 : PLift (RootOK F_n07r107 I_n07r107 = true) := ⟨by decide +kernel⟩
private def c_n07w190 : PLift ((go 2 F_n07r107 (pp F_n07r107) (ps F_n07r107) 411 0 I_n07r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n106 : Ext F_n07r107 411 0 2 :=
  (runD V_n07r107.down c_n07w190.down (by decide) (by decide))

private def F_n07r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (409, 4)]
private def I_n07r108 : List (ℕ × ℕ) := [(0, 1), (3, 1590307939435590), (1590307939435592, 1590307939435593), (1595446922771415, 1595446922771416), (1595446922771418, 3185754862207005), (3185754862207007, 3185754862207008)]
private def V_n07r108 : PLift (RootOK F_n07r108 I_n07r108 = true) := ⟨by decide +kernel⟩
private def c_n07w191 : PLift ((go 2 F_n07r108 (pp F_n07r108) (ps F_n07r108) 411 0 I_n07r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n107 : Ext F_n07r108 411 0 2 :=
  (runD V_n07r108.down c_n07w191.down (by decide) (by decide))

private def c_n07w192 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 411 419 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (419, 1)]
private def I_n07r109 : List (ℕ × ℕ) := [(0, 1), (3, 23809272), (23809274, 23809275), (23889285, 23889286), (23889288, 47698557), (47698559, 47698560)]
private def V_n07r109 : PLift (RootOK F_n07r109 I_n07r109 = true) := ⟨by decide +kernel⟩
private def c_n07w193 : PLift ((go 2 F_n07r109 (pp F_n07r109) (ps F_n07r109) 421 0 I_n07r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n108 : Ext F_n07r109 421 0 2 :=
  (runD V_n07r109.down c_n07w193.down (by decide) (by decide))

private def F_n07r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (419, 2)]
private def I_n07r110 : List (ℕ × ℕ) := [(0, 1), (3, 9976199790), (9976199792, 9976199793), (10009610415, 10009610416), (10009610418, 19985810205), (19985810207, 19985810208)]
private def V_n07r110 : PLift (RootOK F_n07r110 I_n07r110 = true) := ⟨by decide +kernel⟩
private def c_n07w194 : PLift ((go 2 F_n07r110 (pp F_n07r110) (ps F_n07r110) 421 0 I_n07r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n109 : Ext F_n07r110 421 0 2 :=
  (runD V_n07r110.down c_n07w194.down (by decide) (by decide))

private def F_n07r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (419, 3)]
private def I_n07r111 : List (ℕ × ℕ) := [(0, 1), (3, 4180027826832), (4180027826834, 4180027826835), (4194026763885, 4194026763886), (4194026763888, 8374054590717), (8374054590719, 8374054590720)]
private def V_n07r111 : PLift (RootOK F_n07r111 I_n07r111 = true) := ⟨by decide +kernel⟩
private def c_n07w195 : PLift ((go 2 F_n07r111 (pp F_n07r111) (ps F_n07r111) 421 0 I_n07r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n110 : Ext F_n07r111 421 0 2 :=
  (runD V_n07r111.down c_n07w195.down (by decide) (by decide))

private def F_n07r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (419, 4)]
private def I_n07r112 : List (ℕ × ℕ) := [(0, 1), (3, 1751431659557430), (1751431659557432, 1751431659557433), (1757297214067815, 1757297214067816), (1757297214067818, 3508728873625245), (3508728873625247, 3508728873625248)]
private def V_n07r112 : PLift (RootOK F_n07r112 I_n07r112 = true) := ⟨by decide +kernel⟩
private def c_n07w196 : PLift ((go 2 F_n07r112 (pp F_n07r112) (ps F_n07r112) 421 0 I_n07r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n111 : Ext F_n07r112 421 0 2 :=
  (runD V_n07r112.down c_n07w196.down (by decide) (by decide))

private def F_n07r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (421, 1)]
private def I_n07r113 : List (ℕ × ℕ) := [(0, 1), (3, 23922378), (23922380, 23922381), (24003315, 24003316), (24003318, 47925693), (47925695, 47925696)]
private def V_n07r113 : PLift (RootOK F_n07r113 I_n07r113 = true) := ⟨by decide +kernel⟩
private def c_n07w197 : PLift ((go 2 F_n07r113 (pp F_n07r113) (ps F_n07r113) 423 0 I_n07r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n112 : Ext F_n07r113 423 0 2 :=
  (runD V_n07r113.down c_n07w197.down (by decide) (by decide))

private def F_n07r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (421, 2)]
private def I_n07r114 : List (ℕ × ℕ) := [(0, 1), (3, 10071435966), (10071435968, 10071435969), (10105395615, 10105395616), (10105395618, 20176831581), (20176831583, 20176831584)]
private def V_n07r114 : PLift (RootOK F_n07r114 I_n07r114 = true) := ⟨by decide +kernel⟩
private def c_n07w198 : PLift ((go 2 F_n07r114 (pp F_n07r114) (ps F_n07r114) 423 0 I_n07r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n113 : Ext F_n07r114 423 0 2 :=
  (runD V_n07r114.down c_n07w198.down (by decide) (by decide))

private def F_n07r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (421, 3)]
private def I_n07r115 : List (ℕ × ℕ) := [(0, 1), (3, 4240074656514), (4240074656516, 4240074656517), (4254371553915, 4254371553916), (4254371553918, 8494446210429), (8494446210431, 8494446210432)]
private def V_n07r115 : PLift (RootOK F_n07r115 I_n07r115 = true) := ⟨by decide +kernel⟩
private def c_n07w199 : PLift ((go 2 F_n07r115 (pp F_n07r115) (ps F_n07r115) 423 0 I_n07r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n114 : Ext F_n07r115 423 0 2 :=
  (runD V_n07r115.down c_n07w199.down (by decide) (by decide))

private def F_n07r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (421, 4)]
private def I_n07r116 : List (ℕ × ℕ) := [(0, 1), (3, 1785071430507222), (1785071430507224, 1785071430507225), (1791090424198215, 1791090424198216), (1791090424198218, 3576161854705437), (3576161854705439, 3576161854705440)]
private def V_n07r116 : PLift (RootOK F_n07r116 I_n07r116 = true) := ⟨by decide +kernel⟩
private def c_n07w200 : PLift ((go 2 F_n07r116 (pp F_n07r116) (ps F_n07r116) 423 0 I_n07r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n115 : Ext F_n07r116 423 0 2 :=
  (runD V_n07r116.down c_n07w200.down (by decide) (by decide))

private def c_n07w201 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 423 431 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (431, 1)]
private def I_n07r117 : List (ℕ × ℕ) := [(0, 1), (3, 24487908), (24487910, 24487911), (24573465, 24573466), (24573468, 49061373), (49061375, 49061376)]
private def V_n07r117 : PLift (RootOK F_n07r117 I_n07r117 = true) := ⟨by decide +kernel⟩
private def c_n07w202 : PLift ((go 2 F_n07r117 (pp F_n07r117) (ps F_n07r117) 433 0 I_n07r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n116 : Ext F_n07r117 433 0 2 :=
  (runD V_n07r117.down c_n07w202.down (by decide) (by decide))

private def F_n07r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (431, 2)]
private def I_n07r118 : List (ℕ × ℕ) := [(0, 1), (3, 10554403206), (10554403208, 10554403209), (10591163415, 10591163416), (10591163418, 21145566621), (21145566623, 21145566624)]
private def V_n07r118 : PLift (RootOK F_n07r118 I_n07r118 = true) := ⟨by decide +kernel⟩
private def c_n07w203 : PLift ((go 2 F_n07r118 (pp F_n07r118) (ps F_n07r118) 433 0 I_n07r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n117 : Ext F_n07r118 433 0 2 :=
  (runD V_n07r118.down c_n07w203.down (by decide) (by decide))

private def F_n07r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (431, 3)]
private def I_n07r119 : List (ℕ × ℕ) := [(0, 1), (3, 4548947896644), (4548947896646, 4548947896647), (4564791431865, 4564791431866), (4564791431868, 9113739328509), (9113739328511, 9113739328512)]
private def V_n07r119 : PLift (RootOK F_n07r119 I_n07r119 = true) := ⟨by decide +kernel⟩
private def c_n07w204 : PLift ((go 2 F_n07r119 (pp F_n07r119) (ps F_n07r119) 433 0 I_n07r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n118 : Ext F_n07r119 433 0 2 :=
  (runD V_n07r119.down c_n07w204.down (by decide) (by decide))

private def F_n07r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (431, 4)]
private def I_n07r120 : List (ℕ × ℕ) := [(0, 1), (3, 1960596543568422), (1960596543568424, 1960596543568425), (1967425107133815, 1967425107133816), (1967425107133818, 3928021650702237), (3928021650702239, 3928021650702240)]
private def V_n07r120 : PLift (RootOK F_n07r120 I_n07r120 = true) := ⟨by decide +kernel⟩
private def c_n07w205 : PLift ((go 2 F_n07r120 (pp F_n07r120) (ps F_n07r120) 433 0 I_n07r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n119 : Ext F_n07r120 433 0 2 :=
  (runD V_n07r120.down c_n07w205.down (by decide) (by decide))

private def F_n07r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (433, 1)]
private def I_n07r121 : List (ℕ × ℕ) := [(0, 1), (3, 24601014), (24601016, 24601017), (24687495, 24687496), (24687498, 49288509), (49288511, 49288512)]
private def V_n07r121 : PLift (RootOK F_n07r121 I_n07r121 = true) := ⟨by decide +kernel⟩
private def c_n07w206 : PLift ((go 2 F_n07r121 (pp F_n07r121) (ps F_n07r121) 435 0 I_n07r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n120 : Ext F_n07r121 435 0 2 :=
  (runD V_n07r121.down c_n07w206.down (by decide) (by decide))

private def F_n07r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (433, 2)]
private def I_n07r122 : List (ℕ × ℕ) := [(0, 1), (3, 10652353926), (10652353928, 10652353929), (10689685335, 10689685336), (10689685338, 21342039261), (21342039263, 21342039264)]
private def V_n07r122 : PLift (RootOK F_n07r122 I_n07r122 = true) := ⟨by decide +kernel⟩
private def c_n07w207 : PLift ((go 2 F_n07r122 (pp F_n07r122) (ps F_n07r122) 435 0 I_n07r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n121 : Ext F_n07r122 435 0 2 :=
  (runD V_n07r122.down c_n07w207.down (by decide) (by decide))

private def F_n07r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (433, 3)]
private def I_n07r123 : List (ℕ × ℕ) := [(0, 1), (3, 4612469364822), (4612469364824, 4612469364825), (4628633750055, 4628633750056), (4628633750058, 9241103114877), (9241103114879, 9241103114880)]
private def V_n07r123 : PLift (RootOK F_n07r123 I_n07r123 = true) := ⟨by decide +kernel⟩
private def c_n07w208 : PLift ((go 2 F_n07r123 (pp F_n07r123) (ps F_n07r123) 435 0 I_n07r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n122 : Ext F_n07r123 435 0 2 :=
  (runD V_n07r123.down c_n07w208.down (by decide) (by decide))

private def F_n07r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (433, 4)]
private def I_n07r124 : List (ℕ × ℕ) := [(0, 1), (3, 1997199235082790), (1997199235082792, 1997199235082793), (2004198413773815, 2004198413773816), (2004198413773818, 4001397648856605), (4001397648856607, 4001397648856608)]
private def V_n07r124 : PLift (RootOK F_n07r124 I_n07r124 = true) := ⟨by decide +kernel⟩
private def c_n07w209 : PLift ((go 2 F_n07r124 (pp F_n07r124) (ps F_n07r124) 435 0 I_n07r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n123 : Ext F_n07r124 435 0 2 :=
  (runD V_n07r124.down c_n07w209.down (by decide) (by decide))

private def c_n07w210 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 435 439 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (439, 1)]
private def I_n07r125 : List (ℕ × ℕ) := [(0, 1), (3, 24940332), (24940334, 24940335), (25029585, 25029586), (25029588, 49969917), (49969919, 49969920)]
private def V_n07r125 : PLift (RootOK F_n07r125 I_n07r125 = true) := ⟨by decide +kernel⟩
private def c_n07w211 : PLift ((go 2 F_n07r125 (pp F_n07r125) (ps F_n07r125) 441 0 I_n07r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n124 : Ext F_n07r125 441 0 2 :=
  (runD V_n07r125.down c_n07w211.down (by decide) (by decide))

private def F_n07r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (439, 2)]
private def I_n07r126 : List (ℕ × ℕ) := [(0, 1), (3, 10948920630), (10948920632, 10948920633), (10987987815, 10987987816), (10987987818, 21936908445), (21936908447, 21936908448)]
private def V_n07r126 : PLift (RootOK F_n07r126 I_n07r126 = true) := ⟨by decide +kernel⟩
private def c_n07w212 : PLift ((go 2 F_n07r126 (pp F_n07r126) (ps F_n07r126) 441 0 I_n07r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n125 : Ext F_n07r126 441 0 2 :=
  (runD V_n07r126.down c_n07w212.down (by decide) (by decide))

private def F_n07r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (439, 3)]
private def I_n07r127 : List (ℕ × ℕ) := [(0, 1), (3, 4806576271452), (4806576271454, 4806576271455), (4823726650785, 4823726650786), (4823726650788, 9630302922237), (9630302922239, 9630302922240)]
private def V_n07r127 : PLift (RootOK F_n07r127 I_n07r127 = true) := ⟨by decide +kernel⟩
private def c_n07w213 : PLift ((go 2 F_n07r127 (pp F_n07r127) (ps F_n07r127) 441 0 I_n07r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n126 : Ext F_n07r127 441 0 2 :=
  (runD V_n07r127.down c_n07w213.down (by decide) (by decide))

private def F_n07r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (439, 4)]
private def I_n07r128 : List (ℕ × ℕ) := [(0, 1), (3, 2110086983282310), (2110086983282312, 2110086983282313), (2117615999694615, 2117615999694616), (2117615999694618, 4227702982976925), (4227702982976927, 4227702982976928)]
private def V_n07r128 : PLift (RootOK F_n07r128 I_n07r128 = true) := ⟨by decide +kernel⟩
private def c_n07w214 : PLift ((go 2 F_n07r128 (pp F_n07r128) (ps F_n07r128) 441 0 I_n07r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n127 : Ext F_n07r128 441 0 2 :=
  (runD V_n07r128.down c_n07w214.down (by decide) (by decide))

private def c_n07w215 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 441 443 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (443, 1)]
private def I_n07r129 : List (ℕ × ℕ) := [(0, 1), (3, 25166544), (25166546, 25166547), (25257645, 25257646), (25257648, 50424189), (50424191, 50424192)]
private def V_n07r129 : PLift (RootOK F_n07r129 I_n07r129 = true) := ⟨by decide +kernel⟩
private def c_n07w216 : PLift ((go 2 F_n07r129 (pp F_n07r129) (ps F_n07r129) 445 0 I_n07r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n128 : Ext F_n07r129 445 0 2 :=
  (runD V_n07r129.down c_n07w216.down (by decide) (by decide))

private def F_n07r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (443, 2)]
private def I_n07r130 : List (ℕ × ℕ) := [(0, 1), (3, 11148893886), (11148893888, 11148893889), (11189136735, 11189136736), (11189136738, 22338030621), (22338030623, 22338030624)]
private def V_n07r130 : PLift (RootOK F_n07r130 I_n07r130 = true) := ⟨by decide +kernel⟩
private def c_n07w217 : PLift ((go 2 F_n07r130 (pp F_n07r130) (ps F_n07r130) 445 0 I_n07r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n129 : Ext F_n07r130 445 0 2 :=
  (runD V_n07r130.down c_n07w217.down (by decide) (by decide))

private def F_n07r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (443, 3)]
private def I_n07r131 : List (ℕ × ℕ) := [(0, 1), (3, 4938960106392), (4938960106394, 4938960106395), (4956787573605, 4956787573606), (4956787573608, 9895747679997), (9895747679999, 9895747680000)]
private def V_n07r131 : PLift (RootOK F_n07r131 I_n07r131 = true) := ⟨by decide +kernel⟩
private def c_n07w218 : PLift ((go 2 F_n07r131 (pp F_n07r131) (ps F_n07r131) 445 0 I_n07r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n130 : Ext F_n07r131 445 0 2 :=
  (runD V_n07r131.down c_n07w218.down (by decide) (by decide))

private def F_n07r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (443, 4)]
private def I_n07r132 : List (ℕ × ℕ) := [(0, 1), (3, 2187959327246550), (2187959327246552, 2187959327246553), (2195856895107015, 2195856895107016), (2195856895107018, 4383816222353565), (4383816222353567, 4383816222353568)]
private def V_n07r132 : PLift (RootOK F_n07r132 I_n07r132 = true) := ⟨by decide +kernel⟩
private def c_n07w219 : PLift ((go 2 F_n07r132 (pp F_n07r132) (ps F_n07r132) 445 0 I_n07r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n131 : Ext F_n07r132 445 0 2 :=
  (runD V_n07r132.down c_n07w219.down (by decide) (by decide))

private def c_n07w220 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 445 449 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (449, 1)]
private def I_n07r133 : List (ℕ × ℕ) := [(0, 1), (3, 25505862), (25505864, 25505865), (25599735, 25599736), (25599738, 51105597), (51105599, 51105600)]
private def V_n07r133 : PLift (RootOK F_n07r133 I_n07r133 = true) := ⟨by decide +kernel⟩
private def c_n07w221 : PLift ((go 2 F_n07r133 (pp F_n07r133) (ps F_n07r133) 451 0 I_n07r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n132 : Ext F_n07r133 451 0 2 :=
  (runD V_n07r133.down c_n07w221.down (by decide) (by decide))

private def F_n07r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (449, 2)]
private def I_n07r134 : List (ℕ × ℕ) := [(0, 1), (3, 11452246950), (11452246952, 11452246953), (11494281015, 11494281016), (11494281018, 22946527965), (22946527967, 22946527968)]
private def V_n07r134 : PLift (RootOK F_n07r134 I_n07r134 = true) := ⟨by decide +kernel⟩
private def c_n07w222 : PLift ((go 2 F_n07r134 (pp F_n07r134) (ps F_n07r134) 451 0 I_n07r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n133 : Ext F_n07r134 451 0 2 :=
  (runD V_n07r134.down c_n07w222.down (by decide) (by decide))

private def F_n07r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (449, 3)]
private def I_n07r135 : List (ℕ × ℕ) := [(0, 1), (3, 5142058995462), (5142058995464, 5142058995465), (5160932175735, 5160932175736), (5160932175738, 10302991171197), (10302991171199, 10302991171200)]
private def V_n07r135 : PLift (RootOK F_n07r135 I_n07r135 = true) := ⟨by decide +kernel⟩
private def c_n07w223 : PLift ((go 2 F_n07r135 (pp F_n07r135) (ps F_n07r135) 451 0 I_n07r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n134 : Ext F_n07r135 451 0 2 :=
  (runD V_n07r135.down c_n07w223.down (by decide) (by decide))

private def F_n07r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (449, 4)]
private def I_n07r136 : List (ℕ × ℕ) := [(0, 1), (3, 2308784489077350), (2308784489077352, 2308784489077353), (2317258546905015, 2317258546905016), (2317258546905018, 4626043035982365), (4626043035982367, 4626043035982368)]
private def V_n07r136 : PLift (RootOK F_n07r136 I_n07r136 = true) := ⟨by decide +kernel⟩
private def c_n07w224 : PLift ((go 2 F_n07r136 (pp F_n07r136) (ps F_n07r136) 451 0 I_n07r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n135 : Ext F_n07r136 451 0 2 :=
  (runD V_n07r136.down c_n07w224.down (by decide) (by decide))

private def c_n07w225 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 451 457 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (457, 1)]
private def I_n07r137 : List (ℕ × ℕ) := [(0, 1), (3, 25958286), (25958288, 25958289), (26055855, 26055856), (26055858, 52014141), (52014143, 52014144)]
private def V_n07r137 : PLift (RootOK F_n07r137 I_n07r137 = true) := ⟨by decide +kernel⟩
private def c_n07w226 : PLift ((go 2 F_n07r137 (pp F_n07r137) (ps F_n07r137) 459 0 I_n07r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n136 : Ext F_n07r137 459 0 2 :=
  (runD V_n07r137.down c_n07w226.down (by decide) (by decide))

private def F_n07r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (457, 2)]
private def I_n07r138 : List (ℕ × ℕ) := [(0, 1), (3, 11863051638), (11863051640, 11863051641), (11907525735, 11907525736), (11907525738, 23770577373), (23770577375, 23770577376)]
private def V_n07r138 : PLift (RootOK F_n07r138 I_n07r138 = true) := ⟨by decide +kernel⟩
private def c_n07w227 : PLift ((go 2 F_n07r138 (pp F_n07r138) (ps F_n07r138) 459 0 I_n07r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n137 : Ext F_n07r138 459 0 2 :=
  (runD V_n07r138.down c_n07w227.down (by decide) (by decide))

private def F_n07r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (457, 3)]
private def I_n07r139 : List (ℕ × ℕ) := [(0, 1), (3, 5421414713502), (5421414713504, 5421414713505), (5441739260895, 5441739260896), (5441739260898, 10863153974397), (10863153974399, 10863153974400)]
private def V_n07r139 : PLift (RootOK F_n07r139 I_n07r139 = true) := ⟨by decide +kernel⟩
private def c_n07w228 : PLift ((go 2 F_n07r139 (pp F_n07r139) (ps F_n07r139) 459 0 I_n07r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n138 : Ext F_n07r139 459 0 2 :=
  (runD V_n07r139.down c_n07w228.down (by decide) (by decide))

private def F_n07r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (457, 4)]
private def I_n07r140 : List (ℕ × ℕ) := [(0, 1), (3, 2477586524185350), (2477586524185352, 2477586524185353), (2486874842229015, 2486874842229016), (2486874842229018, 4964461366414365), (4964461366414367, 4964461366414368)]
private def V_n07r140 : PLift (RootOK F_n07r140 I_n07r140 = true) := ⟨by decide +kernel⟩
private def c_n07w229 : PLift ((go 2 F_n07r140 (pp F_n07r140) (ps F_n07r140) 459 0 I_n07r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n139 : Ext F_n07r140 459 0 2 :=
  (runD V_n07r140.down c_n07w229.down (by decide) (by decide))

private def c_n07w230 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 459 461 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (461, 1)]
private def I_n07r141 : List (ℕ × ℕ) := [(0, 1), (3, 26184498), (26184500, 26184501), (26283915, 26283916), (26283918, 52468413), (52468415, 52468416)]
private def V_n07r141 : PLift (RootOK F_n07r141 I_n07r141 = true) := ⟨by decide +kernel⟩
private def c_n07w231 : PLift ((go 2 F_n07r141 (pp F_n07r141) (ps F_n07r141) 463 0 I_n07r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n140 : Ext F_n07r141 463 0 2 :=
  (runD V_n07r141.down c_n07w231.down (by decide) (by decide))

private def F_n07r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (461, 2)]
private def I_n07r142 : List (ℕ × ℕ) := [(0, 1), (3, 12071168526), (12071168528, 12071168529), (12116884815, 12116884816), (12116884818, 24188053341), (24188053343, 24188053344)]
private def V_n07r142 : PLift (RootOK F_n07r142 I_n07r142 = true) := ⟨by decide +kernel⟩
private def c_n07w232 : PLift ((go 2 F_n07r142 (pp F_n07r142) (ps F_n07r142) 463 0 I_n07r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n141 : Ext F_n07r142 463 0 2 :=
  (runD V_n07r142.down c_n07w232.down (by decide) (by decide))

private def F_n07r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (461, 3)]
private def I_n07r143 : List (ℕ × ℕ) := [(0, 1), (3, 5564808805434), (5564808805436, 5564808805437), (5585883899715, 5585883899716), (5585883899718, 11150692705149), (11150692705151, 11150692705152)]
private def V_n07r143 : PLift (RootOK F_n07r143 I_n07r143 = true) := ⟨by decide +kernel⟩
private def c_n07w233 : PLift ((go 2 F_n07r143 (pp F_n07r143) (ps F_n07r143) 463 0 I_n07r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n142 : Ext F_n07r143 463 0 2 :=
  (runD V_n07r143.down c_n07w233.down (by decide) (by decide))

private def F_n07r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (461, 4)]
private def I_n07r144 : List (ℕ × ℕ) := [(0, 1), (3, 2565376859420022), (2565376859420024, 2565376859420025), (2575092477768615, 2575092477768616), (2575092477768618, 5140469337188637), (5140469337188639, 5140469337188640)]
private def V_n07r144 : PLift (RootOK F_n07r144 I_n07r144 = true) := ⟨by decide +kernel⟩
private def c_n07w234 : PLift ((go 2 F_n07r144 (pp F_n07r144) (ps F_n07r144) 463 0 I_n07r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n143 : Ext F_n07r144 463 0 2 :=
  (runD V_n07r144.down c_n07w234.down (by decide) (by decide))

private def F_n07r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (463, 1)]
private def I_n07r145 : List (ℕ × ℕ) := [(0, 1), (3, 26297604), (26297606, 26297607), (26397945, 26397946), (26397948, 52695549), (52695551, 52695552)]
private def V_n07r145 : PLift (RootOK F_n07r145 I_n07r145 = true) := ⟨by decide +kernel⟩
private def c_n07w235 : PLift ((go 2 F_n07r145 (pp F_n07r145) (ps F_n07r145) 465 0 I_n07r145 [[142, 135, 46, 61, 96, 2]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n144 : Ext F_n07r145 465 0 2 :=
  (runD V_n07r145.down c_n07w235.down (by decide) (by decide))

private def F_n07r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (463, 2)]
private def I_n07r146 : List (ℕ × ℕ) := [(0, 1), (3, 12175905606), (12175905608, 12175905609), (12222248535, 12222248536), (12222248538, 24398154141), (24398154143, 24398154144)]
private def V_n07r146 : PLift (RootOK F_n07r146 I_n07r146 = true) := ⟨by decide +kernel⟩
private def c_n07w236 : PLift ((go 2 F_n07r146 (pp F_n07r146) (ps F_n07r146) 465 0 I_n07r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n145 : Ext F_n07r146 465 0 2 :=
  (runD V_n07r146.down c_n07w236.down (by decide) (by decide))

private def F_n07r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (463, 3)]
private def I_n07r147 : List (ℕ × ℕ) := [(0, 1), (3, 5637444410532), (5637444410534, 5637444410535), (5658901071705, 5658901071706), (5658901071708, 11296345482237), (11296345482239, 11296345482240)]
private def V_n07r147 : PLift (RootOK F_n07r147 I_n07r147 = true) := ⟨by decide +kernel⟩
private def c_n07w237 : PLift ((go 2 F_n07r147 (pp F_n07r147) (ps F_n07r147) 465 0 I_n07r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n146 : Ext F_n07r147 465 0 2 :=
  (runD V_n07r147.down c_n07w237.down (by decide) (by decide))

private def F_n07r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (463, 4)]
private def I_n07r148 : List (ℕ × ℕ) := [(0, 1), (3, 2610136762191270), (2610136762191272, 2610136762191273), (2620071196199415, 2620071196199416), (2620071196199418, 5230207958390685), (5230207958390687, 5230207958390688)]
private def V_n07r148 : PLift (RootOK F_n07r148 I_n07r148 = true) := ⟨by decide +kernel⟩
private def c_n07w238 : PLift ((go 2 F_n07r148 (pp F_n07r148) (ps F_n07r148) 465 0 I_n07r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n147 : Ext F_n07r148 465 0 2 :=
  (runD V_n07r148.down c_n07w238.down (by decide) (by decide))

private def c_n07w239 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 465 467 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (467, 1)]
private def I_n07r149 : List (ℕ × ℕ) := [(0, 1), (3, 26523816), (26523818, 26523819), (26626005, 26626006), (26626008, 53149821), (53149823, 53149824)]
private def V_n07r149 : PLift (RootOK F_n07r149 I_n07r149 = true) := ⟨by decide +kernel⟩
private def c_n07w240 : PLift ((go 2 F_n07r149 (pp F_n07r149) (ps F_n07r149) 469 0 I_n07r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n148 : Ext F_n07r149 469 0 2 :=
  (runD V_n07r149.down c_n07w240.down (by decide) (by decide))

private def F_n07r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (467, 2)]
private def I_n07r150 : List (ℕ × ℕ) := [(0, 1), (3, 12386737038), (12386737040, 12386737041), (12434344335, 12434344336), (12434344338, 24821081373), (24821081375, 24821081376)]
private def V_n07r150 : PLift (RootOK F_n07r150 I_n07r150 = true) := ⟨by decide +kernel⟩
private def c_n07w241 : PLift ((go 2 F_n07r150 (pp F_n07r150) (ps F_n07r150) 469 0 I_n07r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n149 : Ext F_n07r150 469 0 2 :=
  (runD V_n07r150.down c_n07w241.down (by decide) (by decide))

private def F_n07r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (467, 3)]
private def I_n07r151 : List (ℕ × ℕ) := [(0, 1), (3, 5784606311712), (5784606311714, 5784606311715), (5806838804445, 5806838804446), (5806838804448, 11591445116157), (11591445116159, 11591445116160)]
private def V_n07r151 : PLift (RootOK F_n07r151 I_n07r151 = true) := ⟨by decide +kernel⟩
private def c_n07w242 : PLift ((go 2 F_n07r151 (pp F_n07r151) (ps F_n07r151) 469 0 I_n07r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n150 : Ext F_n07r151 469 0 2 :=
  (runD V_n07r151.down c_n07w242.down (by decide) (by decide))

private def F_n07r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (467, 4)]
private def I_n07r152 : List (ℕ × ℕ) := [(0, 1), (3, 2701411147684470), (2701411147684472, 2701411147684473), (2711793721675815, 2711793721675816), (2711793721675818, 5413204869360285), (5413204869360287, 5413204869360288)]
private def V_n07r152 : PLift (RootOK F_n07r152 I_n07r152 = true) := ⟨by decide +kernel⟩
private def c_n07w243 : PLift ((go 2 F_n07r152 (pp F_n07r152) (ps F_n07r152) 469 0 I_n07r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n151 : Ext F_n07r152 469 0 2 :=
  (runD V_n07r152.down c_n07w243.down (by decide) (by decide))

private def c_n07w244 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 469 479 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (479, 1)]
private def I_n07r153 : List (ℕ × ℕ) := [(0, 1), (3, 27202452), (27202454, 27202455), (27310185, 27310186), (27310188, 54512637), (54512639, 54512640)]
private def V_n07r153 : PLift (RootOK F_n07r153 I_n07r153 = true) := ⟨by decide +kernel⟩
private def c_n07w245 : PLift ((go 2 F_n07r153 (pp F_n07r153) (ps F_n07r153) 481 0 I_n07r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n152 : Ext F_n07r153 481 0 2 :=
  (runD V_n07r153.down c_n07w245.down (by decide) (by decide))

private def F_n07r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (479, 2)]
private def I_n07r154 : List (ℕ × ℕ) := [(0, 1), (3, 13030089510), (13030089512, 13030089513), (13081578615, 13081578616), (13081578618, 26111668125), (26111668127, 26111668128)]
private def V_n07r154 : PLift (RootOK F_n07r154 I_n07r154 = true) := ⟨by decide +kernel⟩
private def c_n07w246 : PLift ((go 2 F_n07r154 (pp F_n07r154) (ps F_n07r154) 481 0 I_n07r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n153 : Ext F_n07r154 481 0 2 :=
  (runD V_n07r154.down c_n07w246.down (by decide) (by decide))

private def F_n07r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (479, 3)]
private def I_n07r155 : List (ℕ × ℕ) := [(0, 1), (3, 6241412990292), (6241412990294, 6241412990295), (6266076156585, 6266076156586), (6266076156588, 12507489146877), (12507489146879, 12507489146880)]
private def V_n07r155 : PLift (RootOK F_n07r155 I_n07r155 = true) := ⟨by decide +kernel⟩
private def c_n07w247 : PLift ((go 2 F_n07r155 (pp F_n07r155) (ps F_n07r155) 481 0 I_n07r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n154 : Ext F_n07r155 481 0 2 :=
  (runD V_n07r155.down c_n07w247.down (by decide) (by decide))

private def F_n07r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (479, 4)]
private def I_n07r156 : List (ℕ × ℕ) := [(0, 1), (3, 2989636822464870), (2989636822464872, 2989636822464873), (3001450479004215, 3001450479004216), (3001450479004218, 5991087301469085), (5991087301469087, 5991087301469088)]
private def V_n07r156 : PLift (RootOK F_n07r156 I_n07r156 = true) := ⟨by decide +kernel⟩
private def c_n07w248 : PLift ((go 2 F_n07r156 (pp F_n07r156) (ps F_n07r156) 481 0 I_n07r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n155 : Ext F_n07r156 481 0 2 :=
  (runD V_n07r156.down c_n07w248.down (by decide) (by decide))

private def c_n07w249 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 481 487 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (487, 1)]
private def I_n07r157 : List (ℕ × ℕ) := [(0, 1), (3, 27654876), (27654878, 27654879), (27766305, 27766306), (27766308, 55421181), (55421183, 55421184)]
private def V_n07r157 : PLift (RootOK F_n07r157 I_n07r157 = true) := ⟨by decide +kernel⟩
private def c_n07w250 : PLift ((go 2 F_n07r157 (pp F_n07r157) (ps F_n07r157) 489 0 I_n07r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n156 : Ext F_n07r157 489 0 2 :=
  (runD V_n07r157.down c_n07w250.down (by decide) (by decide))

private def F_n07r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (487, 2)]
private def I_n07r158 : List (ℕ × ℕ) := [(0, 1), (3, 13468039638), (13468039640, 13468039641), (13522190535, 13522190536), (13522190538, 26990230173), (26990230175, 26990230176)]
private def V_n07r158 : PLift (RootOK F_n07r158 I_n07r158 = true) := ⟨by decide +kernel⟩
private def c_n07w251 : PLift ((go 2 F_n07r158 (pp F_n07r158) (ps F_n07r158) 489 0 I_n07r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n157 : Ext F_n07r158 489 0 2 :=
  (runD V_n07r158.down c_n07w251.down (by decide) (by decide))

private def F_n07r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (487, 3)]
private def I_n07r159 : List (ℕ × ℕ) := [(0, 1), (3, 6558935418732), (6558935418734, 6558935418735), (6585306790545, 6585306790546), (6585306790548, 13144242209277), (13144242209279, 13144242209280)]
private def V_n07r159 : PLift (RootOK F_n07r159 I_n07r159 = true) := ⟨by decide +kernel⟩
private def c_n07w252 : PLift ((go 2 F_n07r159 (pp F_n07r159) (ps F_n07r159) 489 0 I_n07r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n158 : Ext F_n07r159 489 0 2 :=
  (runD V_n07r159.down c_n07w252.down (by decide) (by decide))

private def F_n07r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (487, 4)]
private def I_n07r160 : List (ℕ × ℕ) := [(0, 1), (3, 3194201549037510), (3194201549037512, 3194201549037513), (3207044406995415, 3207044406995416), (3207044406995418, 6401245956032925), (6401245956032927, 6401245956032928)]
private def V_n07r160 : PLift (RootOK F_n07r160 I_n07r160 = true) := ⟨by decide +kernel⟩
private def c_n07w253 : PLift ((go 2 F_n07r160 (pp F_n07r160) (ps F_n07r160) 489 0 I_n07r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n159 : Ext F_n07r160 489 0 2 :=
  (runD V_n07r160.down c_n07w253.down (by decide) (by decide))

private def c_n07w254 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 489 491 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (491, 1)]
private def I_n07r161 : List (ℕ × ℕ) := [(0, 1), (3, 27881088), (27881090, 27881091), (27994365, 27994366), (27994368, 55875453), (55875455, 55875456)]
private def V_n07r161 : PLift (RootOK F_n07r161 I_n07r161 = true) := ⟨by decide +kernel⟩
private def c_n07w255 : PLift ((go 2 F_n07r161 (pp F_n07r161) (ps F_n07r161) 493 0 I_n07r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n160 : Ext F_n07r161 493 0 2 :=
  (runD V_n07r161.down c_n07w255.down (by decide) (by decide))

private def F_n07r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (491, 2)]
private def I_n07r162 : List (ℕ × ℕ) := [(0, 1), (3, 13689729246), (13689729248, 13689729249), (13745233215, 13745233216), (13745233218, 27434962461), (27434962463, 27434962464)]
private def V_n07r162 : PLift (RootOK F_n07r162 I_n07r162 = true) := ⟨by decide +kernel⟩
private def c_n07w256 : PLift ((go 2 F_n07r162 (pp F_n07r162) (ps F_n07r162) 493 0 I_n07r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n161 : Ext F_n07r162 493 0 2 :=
  (runD V_n07r162.down c_n07w256.down (by decide) (by decide))

private def F_n07r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (491, 3)]
private def I_n07r163 : List (ℕ × ℕ) := [(0, 1), (3, 6721657174824), (6721657174826, 6721657174827), (6748909508565, 6748909508566), (6748909508568, 13470566683389), (13470566683391, 13470566683392)]
private def V_n07r163 : PLift (RootOK F_n07r163 I_n07r163 = true) := ⟨by decide +kernel⟩
private def c_n07w257 : PLift ((go 2 F_n07r163 (pp F_n07r163) (ps F_n07r163) 493 0 I_n07r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n162 : Ext F_n07r163 493 0 2 :=
  (runD V_n07r163.down c_n07w257.down (by decide) (by decide))

private def F_n07r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (491, 4)]
private def I_n07r164 : List (ℕ × ℕ) := [(0, 1), (3, 3300333672953622), (3300333672953624, 3300333672953625), (3313714568705415, 3313714568705416), (3313714568705418, 6614048241659037), (6614048241659039, 6614048241659040)]
private def V_n07r164 : PLift (RootOK F_n07r164 I_n07r164 = true) := ⟨by decide +kernel⟩
private def c_n07w258 : PLift ((go 2 F_n07r164 (pp F_n07r164) (ps F_n07r164) 493 0 I_n07r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n163 : Ext F_n07r164 493 0 2 :=
  (runD V_n07r164.down c_n07w258.down (by decide) (by decide))

private def c_n07w259 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 493 499 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (499, 1)]
private def I_n07r165 : List (ℕ × ℕ) := [(0, 1), (3, 28333512), (28333514, 28333515), (28450485, 28450486), (28450488, 56783997), (56783999, 56784000)]
private def V_n07r165 : PLift (RootOK F_n07r165 I_n07r165 = true) := ⟨by decide +kernel⟩
private def c_n07w260 : PLift ((go 2 F_n07r165 (pp F_n07r165) (ps F_n07r165) 501 0 I_n07r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n164 : Ext F_n07r165 501 0 2 :=
  (runD V_n07r165.down c_n07w260.down (by decide) (by decide))

private def F_n07r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (499, 2)]
private def I_n07r166 : List (ℕ × ℕ) := [(0, 1), (3, 14138537550), (14138537552, 14138537553), (14196792015, 14196792016), (14196792018, 28335329565), (28335329567, 28335329568)]
private def V_n07r166 : PLift (RootOK F_n07r166 I_n07r166 = true) := ⟨by decide +kernel⟩
private def c_n07w261 : PLift ((go 2 F_n07r166 (pp F_n07r166) (ps F_n07r166) 501 0 I_n07r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n165 : Ext F_n07r166 501 0 2 :=
  (runD V_n07r166.down c_n07w261.down (by decide) (by decide))

private def F_n07r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (499, 3)]
private def I_n07r167 : List (ℕ × ℕ) := [(0, 1), (3, 7055130352512), (7055130352514, 7055130352515), (7084199215485, 7084199215486), (7084199215488, 14139329567997), (14139329567999, 14139329568000)]
private def V_n07r167 : PLift (RootOK F_n07r167 I_n07r167 = true) := ⟨by decide +kernel⟩
private def c_n07w262 : PLift ((go 2 F_n07r167 (pp F_n07r167) (ps F_n07r167) 501 0 I_n07r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n166 : Ext F_n07r167 501 0 2 :=
  (runD V_n07r167.down c_n07w262.down (by decide) (by decide))

private def F_n07r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (499, 4)]
private def I_n07r168 : List (ℕ × ℕ) := [(0, 1), (3, 3520510046018550), (3520510046018552, 3520510046018553), (3535015408527015, 3535015408527016), (3535015408527018, 7055525454545565), (7055525454545567, 7055525454545568)]
private def V_n07r168 : PLift (RootOK F_n07r168 I_n07r168 = true) := ⟨by decide +kernel⟩
private def c_n07w263 : PLift ((go 2 F_n07r168 (pp F_n07r168) (ps F_n07r168) 501 0 I_n07r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n167 : Ext F_n07r168 501 0 2 :=
  (runD V_n07r168.down c_n07w263.down (by decide) (by decide))

private def c_n07w264 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 501 503 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (503, 1)]
private def I_n07r169 : List (ℕ × ℕ) := [(0, 1), (3, 28559724), (28559726, 28559727), (28678545, 28678546), (28678548, 57238269), (57238271, 57238272)]
private def V_n07r169 : PLift (RootOK F_n07r169 I_n07r169 = true) := ⟨by decide +kernel⟩
private def c_n07w265 : PLift ((go 2 F_n07r169 (pp F_n07r169) (ps F_n07r169) 505 0 I_n07r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n168 : Ext F_n07r169 505 0 2 :=
  (runD V_n07r169.down c_n07w265.down (by decide) (by decide))

private def F_n07r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (503, 2)]
private def I_n07r170 : List (ℕ × ℕ) := [(0, 1), (3, 14365656246), (14365656248, 14365656249), (14425308135, 14425308136), (14425308138, 28790964381), (28790964383, 28790964384)]
private def V_n07r170 : PLift (RootOK F_n07r170 I_n07r170 = true) := ⟨by decide +kernel⟩
private def c_n07w266 : PLift ((go 2 F_n07r170 (pp F_n07r170) (ps F_n07r170) 505 0 I_n07r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n169 : Ext F_n07r170 505 0 2 :=
  (runD V_n07r170.down c_n07w266.down (by decide) (by decide))

private def F_n07r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (503, 3)]
private def I_n07r171 : List (ℕ × ℕ) := [(0, 1), (3, 7225925206812), (7225925206814, 7225925206815), (7255929991905, 7255929991906), (7255929991908, 14481855198717), (14481855198719, 14481855198720)]
private def V_n07r171 : PLift (RootOK F_n07r171 I_n07r171 = true) := ⟨by decide +kernel⟩
private def c_n07w267 : PLift ((go 2 F_n07r171 (pp F_n07r171) (ps F_n07r171) 505 0 I_n07r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n170 : Ext F_n07r171 505 0 2 :=
  (runD V_n07r171.down c_n07w267.down (by decide) (by decide))

private def F_n07r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (503, 4)]
private def I_n07r172 : List (ℕ × ℕ) := [(0, 1), (3, 3634640379141510), (3634640379141512, 3634640379141513), (3649732785928215, 3649732785928216), (3649732785928218, 7284373165069725), (7284373165069727, 7284373165069728)]
private def V_n07r172 : PLift (RootOK F_n07r172 I_n07r172 = true) := ⟨by decide +kernel⟩
private def c_n07w268 : PLift ((go 2 F_n07r172 (pp F_n07r172) (ps F_n07r172) 505 0 I_n07r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n171 : Ext F_n07r172 505 0 2 :=
  (runD V_n07r172.down c_n07w268.down (by decide) (by decide))

private def c_n07w269 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 505 509 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (509, 1)]
private def I_n07r173 : List (ℕ × ℕ) := [(0, 1), (3, 28899042), (28899044, 28899045), (29020635, 29020636), (29020638, 57919677), (57919679, 57919680)]
private def V_n07r173 : PLift (RootOK F_n07r173 I_n07r173 = true) := ⟨by decide +kernel⟩
private def c_n07w270 : PLift ((go 2 F_n07r173 (pp F_n07r173) (ps F_n07r173) 511 0 I_n07r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n172 : Ext F_n07r173 511 0 2 :=
  (runD V_n07r173.down c_n07w270.down (by decide) (by decide))

private def F_n07r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (509, 2)]
private def I_n07r174 : List (ℕ × ℕ) := [(0, 1), (3, 14709727470), (14709727472, 14709727473), (14771503215, 14771503216), (14771503218, 29481230685), (29481230687, 29481230688)]
private def V_n07r174 : PLift (RootOK F_n07r174 I_n07r174 = true) := ⟨by decide +kernel⟩
private def c_n07w271 : PLift ((go 2 F_n07r174 (pp F_n07r174) (ps F_n07r174) 511 0 I_n07r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n173 : Ext F_n07r174 511 0 2 :=
  (runD V_n07r174.down c_n07w271.down (by decide) (by decide))

private def F_n07r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (509, 3)]
private def I_n07r175 : List (ℕ × ℕ) := [(0, 1), (3, 7487251397322), (7487251397324, 7487251397325), (7518695136435, 7518695136436), (7518695136438, 15005946533757), (15005946533759, 15005946533760)]
private def V_n07r175 : PLift (RootOK F_n07r175 I_n07r175 = true) := ⟨by decide +kernel⟩
private def c_n07w272 : PLift ((go 2 F_n07r175 (pp F_n07r175) (ps F_n07r175) 511 0 I_n07r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n174 : Ext F_n07r175 511 0 2 :=
  (runD V_n07r175.down c_n07w272.down (by decide) (by decide))

private def F_n07r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (509, 4)]
private def I_n07r176 : List (ℕ × ℕ) := [(0, 1), (3, 3811010961351990), (3811010961351992, 3811010961351993), (3827015824445415, 3827015824445416), (3827015824445418, 7638026785797405), (7638026785797407, 7638026785797408)]
private def V_n07r176 : PLift (RootOK F_n07r176 I_n07r176 = true) := ⟨by decide +kernel⟩
private def c_n07w273 : PLift ((go 2 F_n07r176 (pp F_n07r176) (ps F_n07r176) 511 0 I_n07r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n175 : Ext F_n07r176 511 0 2 :=
  (runD V_n07r176.down c_n07w273.down (by decide) (by decide))

private def c_n07w274 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 511 521 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (521, 1)]
private def I_n07r177 : List (ℕ × ℕ) := [(0, 1), (3, 29577678), (29577680, 29577681), (29704815, 29704816), (29704818, 59282493), (59282495, 59282496)]
private def V_n07r177 : PLift (RootOK F_n07r177 I_n07r177 = true) := ⟨by decide +kernel⟩
private def c_n07w275 : PLift ((go 2 F_n07r177 (pp F_n07r177) (ps F_n07r177) 523 0 I_n07r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n176 : Ext F_n07r177 523 0 2 :=
  (runD V_n07r177.down c_n07w275.down (by decide) (by decide))

private def F_n07r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (521, 2)]
private def I_n07r178 : List (ℕ × ℕ) := [(0, 1), (3, 15410085366), (15410085368, 15410085369), (15476208615, 15476208616), (15476208618, 30886293981), (30886293983, 30886293984)]
private def V_n07r178 : PLift (RootOK F_n07r178 I_n07r178 = true) := ⟨by decide +kernel⟩
private def c_n07w276 : PLift ((go 2 F_n07r178 (pp F_n07r178) (ps F_n07r178) 523 0 I_n07r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n177 : Ext F_n07r178 523 0 2 :=
  (runD V_n07r178.down c_n07w276.down (by decide) (by decide))

private def F_n07r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (521, 3)]
private def I_n07r179 : List (ℕ × ℕ) := [(0, 1), (3, 8028654590814), (8028654590816, 8028654590817), (8063104688415, 8063104688416), (8063104688418, 16091759279229), (16091759279231, 16091759279232)]
private def V_n07r179 : PLift (RootOK F_n07r179 I_n07r179 = true) := ⟨by decide +kernel⟩
private def c_n07w277 : PLift ((go 2 F_n07r179 (pp F_n07r179) (ps F_n07r179) 523 0 I_n07r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n178 : Ext F_n07r179 523 0 2 :=
  (runD V_n07r179.down c_n07w277.down (by decide) (by decide))

private def F_n07r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (523, 1)]
private def I_n07r180 : List (ℕ × ℕ) := [(0, 1), (3, 29690784), (29690786, 29690787), (29818845, 29818846), (29818848, 59509629), (59509631, 59509632)]
private def V_n07r180 : PLift (RootOK F_n07r180 I_n07r180 = true) := ⟨by decide +kernel⟩
private def c_n07w278 : PLift ((go 2 F_n07r180 (pp F_n07r180) (ps F_n07r180) 525 0 I_n07r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n179 : Ext F_n07r180 525 0 2 :=
  (runD V_n07r180.down c_n07w278.down (by decide) (by decide))

private def F_n07r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (523, 2)]
private def I_n07r181 : List (ℕ × ℕ) := [(0, 1), (3, 15528395166), (15528395168, 15528395169), (15595255935, 15595255936), (15595255938, 31123651101), (31123651103, 31123651104)]
private def V_n07r181 : PLift (RootOK F_n07r181 I_n07r181 = true) := ⟨by decide +kernel⟩
private def c_n07w279 : PLift ((go 2 F_n07r181 (pp F_n07r181) (ps F_n07r181) 525 0 I_n07r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n180 : Ext F_n07r181 525 0 2 :=
  (runD V_n07r181.down c_n07w279.down (by decide) (by decide))

private def F_n07r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (523, 3)]
private def I_n07r182 : List (ℕ × ℕ) := [(0, 1), (3, 8121350786952), (8121350786954, 8121350786955), (8156318854005, 8156318854006), (8156318854008, 16277669640957), (16277669640959, 16277669640960)]
private def V_n07r182 : PLift (RootOK F_n07r182 I_n07r182 = true) := ⟨by decide +kernel⟩
private def c_n07w280 : PLift ((go 2 F_n07r182 (pp F_n07r182) (ps F_n07r182) 525 0 I_n07r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n181 : Ext F_n07r182 525 0 2 :=
  (runD V_n07r182.down c_n07w280.down (by decide) (by decide))

private def c_n07w281 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 525 541 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (541, 1)]
private def I_n07r183 : List (ℕ × ℕ) := [(0, 1), (3, 30708738), (30708740, 30708741), (30845115, 30845116), (30845118, 61553853), (61553855, 61553856)]
private def V_n07r183 : PLift (RootOK F_n07r183 I_n07r183 = true) := ⟨by decide +kernel⟩
private def c_n07w282 : PLift ((go 2 F_n07r183 (pp F_n07r183) (ps F_n07r183) 543 0 I_n07r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n182 : Ext F_n07r183 543 0 2 :=
  (runD V_n07r183.down c_n07w282.down (by decide) (by decide))

private def F_n07r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (541, 2)]
private def I_n07r184 : List (ℕ × ℕ) := [(0, 1), (3, 16613542446), (16613542448, 16613542449), (16687207215, 16687207216), (16687207218, 33300749661), (33300749663, 33300749664)]
private def V_n07r184 : PLift (RootOK F_n07r184 I_n07r184 = true) := ⟨by decide +kernel⟩
private def c_n07w283 : PLift ((go 2 F_n07r184 (pp F_n07r184) (ps F_n07r184) 543 0 I_n07r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n183 : Ext F_n07r184 543 0 2 :=
  (runD V_n07r184.down c_n07w283.down (by decide) (by decide))

private def F_n07r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (541, 3)]
private def I_n07r185 : List (ℕ × ℕ) := [(0, 1), (3, 8987926578474), (8987926578476, 8987926578477), (9027779103315, 9027779103316), (9027779103318, 18015705681789), (18015705681791, 18015705681792)]
private def V_n07r185 : PLift (RootOK F_n07r185 I_n07r185 = true) := ⟨by decide +kernel⟩
private def c_n07w284 : PLift ((go 2 F_n07r185 (pp F_n07r185) (ps F_n07r185) 543 0 I_n07r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n184 : Ext F_n07r185 543 0 2 :=
  (runD V_n07r185.down c_n07w284.down (by decide) (by decide))

private def c_n07w285 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 543 547 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (547, 1)]
private def I_n07r186 : List (ℕ × ℕ) := [(0, 1), (3, 31048056), (31048058, 31048059), (31187205, 31187206), (31187208, 62235261), (62235263, 62235264)]
private def V_n07r186 : PLift (RootOK F_n07r186 I_n07r186 = true) := ⟨by decide +kernel⟩
private def c_n07w286 : PLift ((go 2 F_n07r186 (pp F_n07r186) (ps F_n07r186) 549 0 I_n07r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n185 : Ext F_n07r186 549 0 2 :=
  (runD V_n07r186.down c_n07w286.down (by decide) (by decide))

private def F_n07r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (547, 2)]
private def I_n07r187 : List (ℕ × ℕ) := [(0, 1), (3, 16983401838), (16983401840, 16983401841), (17059401135, 17059401136), (17059401138, 34042802973), (34042802975, 34042802976)]
private def V_n07r187 : PLift (RootOK F_n07r187 I_n07r187 = true) := ⟨by decide +kernel⟩
private def c_n07w287 : PLift ((go 2 F_n07r187 (pp F_n07r187) (ps F_n07r187) 549 0 I_n07r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n186 : Ext F_n07r187 549 0 2 :=
  (runD V_n07r187.down c_n07w287.down (by decide) (by decide))

private def F_n07r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (547, 3)]
private def I_n07r188 : List (ℕ × ℕ) := [(0, 1), (3, 9289920920592), (9289920920594, 9289920920595), (9331492420845, 9331492420846), (9331492420848, 18621413341437), (18621413341439, 18621413341440)]
private def V_n07r188 : PLift (RootOK F_n07r188 I_n07r188 = true) := ⟨by decide +kernel⟩
private def c_n07w288 : PLift ((go 2 F_n07r188 (pp F_n07r188) (ps F_n07r188) 549 0 I_n07r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n187 : Ext F_n07r188 549 0 2 :=
  (runD V_n07r188.down c_n07w288.down (by decide) (by decide))

private def c_n07w289 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 549 557 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (557, 1)]
private def I_n07r189 : List (ℕ × ℕ) := [(0, 1), (3, 31613586), (31613588, 31613589), (31757355, 31757356), (31757358, 63370941), (63370943, 63370944)]
private def V_n07r189 : PLift (RootOK F_n07r189 I_n07r189 = true) := ⟨by decide +kernel⟩
private def c_n07w290 : PLift ((go 2 F_n07r189 (pp F_n07r189) (ps F_n07r189) 559 0 I_n07r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n188 : Ext F_n07r189 559 0 2 :=
  (runD V_n07r189.down c_n07w290.down (by decide) (by decide))

private def F_n07r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (557, 2)]
private def I_n07r190 : List (ℕ × ℕ) := [(0, 1), (3, 17608882638), (17608882640, 17608882641), (17688846735, 17688846736), (17688846738, 35297729373), (35297729375, 35297729376)]
private def V_n07r190 : PLift (RootOK F_n07r190 I_n07r190 = true) := ⟨by decide +kernel⟩
private def c_n07w291 : PLift ((go 2 F_n07r190 (pp F_n07r190) (ps F_n07r190) 559 0 I_n07r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n189 : Ext F_n07r190 559 0 2 :=
  (runD V_n07r190.down c_n07w291.down (by decide) (by decide))

private def F_n07r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (557, 3)]
private def I_n07r191 : List (ℕ × ℕ) := [(0, 1), (3, 9808147744602), (9808147744604, 9808147744605), (9852687631395, 9852687631396), (9852687631398, 19660835375997), (19660835375999, 19660835376000)]
private def V_n07r191 : PLift (RootOK F_n07r191 I_n07r191 = true) := ⟨by decide +kernel⟩
private def c_n07w292 : PLift ((go 2 F_n07r191 (pp F_n07r191) (ps F_n07r191) 559 0 I_n07r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n190 : Ext F_n07r191 559 0 2 :=
  (runD V_n07r191.down c_n07w292.down (by decide) (by decide))

private def c_n07w293 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 559 563 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (563, 1)]
private def I_n07r192 : List (ℕ × ℕ) := [(0, 1), (3, 31952904), (31952906, 31952907), (32099445, 32099446), (32099448, 64052349), (64052351, 64052352)]
private def V_n07r192 : PLift (RootOK F_n07r192 I_n07r192 = true) := ⟨by decide +kernel⟩
private def c_n07w294 : PLift ((go 2 F_n07r192 (pp F_n07r192) (ps F_n07r192) 565 0 I_n07r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n191 : Ext F_n07r192 565 0 2 :=
  (runD V_n07r192.down c_n07w294.down (by decide) (by decide))

private def F_n07r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (563, 2)]
private def I_n07r193 : List (ℕ × ℕ) := [(0, 1), (3, 17989600206), (17989600208, 17989600209), (18071987535, 18071987536), (18071987538, 36061587741), (36061587743, 36061587744)]
private def V_n07r193 : PLift (RootOK F_n07r193 I_n07r193 = true) := ⟨by decide +kernel⟩
private def c_n07w295 : PLift ((go 2 F_n07r193 (pp F_n07r193) (ps F_n07r193) 565 0 I_n07r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n192 : Ext F_n07r193 565 0 2 :=
  (runD V_n07r193.down c_n07w295.down (by decide) (by decide))

private def F_n07r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (563, 3)]
private def I_n07r194 : List (ℕ × ℕ) := [(0, 1), (3, 10128145031232), (10128145031234, 10128145031235), (10174528982205, 10174528982206), (10174528982208, 20302674013437), (20302674013439, 20302674013440)]
private def V_n07r194 : PLift (RootOK F_n07r194 I_n07r194 = true) := ⟨by decide +kernel⟩
private def c_n07w296 : PLift ((go 2 F_n07r194 (pp F_n07r194) (ps F_n07r194) 565 0 I_n07r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n193 : Ext F_n07r194 565 0 2 :=
  (runD V_n07r194.down c_n07w296.down (by decide) (by decide))

private def c_n07w297 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 565 569 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (569, 1)]
private def I_n07r195 : List (ℕ × ℕ) := [(0, 1), (3, 32292222), (32292224, 32292225), (32441535, 32441536), (32441538, 64733757), (64733759, 64733760)]
private def V_n07r195 : PLift (RootOK F_n07r195 I_n07r195 = true) := ⟨by decide +kernel⟩
private def c_n07w298 : PLift ((go 2 F_n07r195 (pp F_n07r195) (ps F_n07r195) 571 0 I_n07r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n194 : Ext F_n07r195 571 0 2 :=
  (runD V_n07r195.down c_n07w298.down (by decide) (by decide))

private def F_n07r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (569, 2)]
private def I_n07r196 : List (ℕ × ℕ) := [(0, 1), (3, 18374389590), (18374389592, 18374389593), (18459233415, 18459233416), (18459233418, 36833623005), (36833623007, 36833623008)]
private def V_n07r196 : PLift (RootOK F_n07r196 I_n07r196 = true) := ⟨by decide +kernel⟩
private def c_n07w299 : PLift ((go 2 F_n07r196 (pp F_n07r196) (ps F_n07r196) 571 0 I_n07r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n195 : Ext F_n07r196 571 0 2 :=
  (runD V_n07r196.down c_n07w299.down (by decide) (by decide))

private def F_n07r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (569, 3)]
private def I_n07r197 : List (ℕ × ℕ) := [(0, 1), (3, 10455027791982), (10455027791984, 10455027791985), (10503303813135, 10503303813136), (10503303813138, 20958331605117), (20958331605119, 20958331605120)]
private def V_n07r197 : PLift (RootOK F_n07r197 I_n07r197 = true) := ⟨by decide +kernel⟩
private def c_n07w300 : PLift ((go 2 F_n07r197 (pp F_n07r197) (ps F_n07r197) 571 0 I_n07r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n196 : Ext F_n07r197 571 0 2 :=
  (runD V_n07r197.down c_n07w300.down (by decide) (by decide))

private def F_n07r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (571, 1)]
private def I_n07r198 : List (ℕ × ℕ) := [(0, 1), (3, 32405328), (32405330, 32405331), (32555565, 32555566), (32555568, 64960893), (64960895, 64960896)]
private def V_n07r198 : PLift (RootOK F_n07r198 I_n07r198 = true) := ⟨by decide +kernel⟩
private def c_n07w301 : PLift ((go 2 F_n07r198 (pp F_n07r198) (ps F_n07r198) 573 0 I_n07r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n197 : Ext F_n07r198 573 0 2 :=
  (runD V_n07r198.down c_n07w301.down (by decide) (by decide))

private def F_n07r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (571, 2)]
private def I_n07r199 : List (ℕ × ℕ) := [(0, 1), (3, 18503557566), (18503557568, 18503557569), (18589227615, 18589227616), (18589227618, 37092785181), (37092785183, 37092785184)]
private def V_n07r199 : PLift (RootOK F_n07r199 I_n07r199 = true) := ⟨by decide +kernel⟩
private def c_n07w302 : PLift ((go 2 F_n07r199 (pp F_n07r199) (ps F_n07r199) 573 0 I_n07r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n198 : Ext F_n07r199 573 0 2 :=
  (runD V_n07r199.down c_n07w302.down (by decide) (by decide))

private def F_n07r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (571, 3)]
private def I_n07r200 : List (ℕ × ℕ) := [(0, 1), (3, 10565531485464), (10565531485466, 10565531485467), (10614448968165, 10614448968166), (10614448968168, 21179980453629), (21179980453631, 21179980453632)]
private def V_n07r200 : PLift (RootOK F_n07r200 I_n07r200 = true) := ⟨by decide +kernel⟩
private def c_n07w303 : PLift ((go 2 F_n07r200 (pp F_n07r200) (ps F_n07r200) 573 0 I_n07r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n199 : Ext F_n07r200 573 0 2 :=
  (runD V_n07r200.down c_n07w303.down (by decide) (by decide))

private def c_n07w304 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 573 577 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (577, 1)]
private def I_n07r201 : List (ℕ × ℕ) := [(0, 1), (3, 32744646), (32744648, 32744649), (32897655, 32897656), (32897658, 65642301), (65642303, 65642304)]
private def V_n07r201 : PLift (RootOK F_n07r201 I_n07r201 = true) := ⟨by decide +kernel⟩
private def c_n07w305 : PLift ((go 2 F_n07r201 (pp F_n07r201) (ps F_n07r201) 579 0 I_n07r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n200 : Ext F_n07r201 579 0 2 :=
  (runD V_n07r201.down c_n07w305.down (by decide) (by decide))

private def F_n07r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (577, 2)]
private def I_n07r202 : List (ℕ × ℕ) := [(0, 1), (3, 18893776038), (18893776040, 18893776041), (18981946935, 18981946936), (18981946938, 37875722973), (37875722975, 37875722976)]
private def V_n07r202 : PLift (RootOK F_n07r202 I_n07r202 = true) := ⟨by decide +kernel⟩
private def c_n07w306 : PLift ((go 2 F_n07r202 (pp F_n07r202) (ps F_n07r202) 579 0 I_n07r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n201 : Ext F_n07r202 579 0 2 :=
  (runD V_n07r202.down c_n07w306.down (by decide) (by decide))

private def F_n07r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (577, 3)]
private def I_n07r203 : List (ℕ × ℕ) := [(0, 1), (3, 10901708889222), (10901708889224, 10901708889225), (10952583381495, 10952583381496), (10952583381498, 21854292270717), (21854292270719, 21854292270720)]
private def V_n07r203 : PLift (RootOK F_n07r203 I_n07r203 = true) := ⟨by decide +kernel⟩
private def c_n07w307 : PLift ((go 2 F_n07r203 (pp F_n07r203) (ps F_n07r203) 579 0 I_n07r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n202 : Ext F_n07r203 579 0 2 :=
  (runD V_n07r203.down c_n07w307.down (by decide) (by decide))

private def c_n07w308 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 579 587 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (587, 1)]
private def I_n07r204 : List (ℕ × ℕ) := [(0, 1), (3, 33310176), (33310178, 33310179), (33467805, 33467806), (33467808, 66777981), (66777983, 66777984)]
private def V_n07r204 : PLift (RootOK F_n07r204 I_n07r204 = true) := ⟨by decide +kernel⟩
private def c_n07w309 : PLift ((go 2 F_n07r204 (pp F_n07r204) (ps F_n07r204) 589 0 I_n07r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n203 : Ext F_n07r204 589 0 2 :=
  (runD V_n07r204.down c_n07w309.down (by decide) (by decide))

private def F_n07r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (587, 2)]
private def I_n07r205 : List (ℕ × ℕ) := [(0, 1), (3, 19553188638), (19553188640, 19553188641), (19645601535, 19645601536), (19645601538, 39198790173), (39198790175, 39198790176)]
private def V_n07r205 : PLift (RootOK F_n07r205 I_n07r205 = true) := ⟨by decide +kernel⟩
private def c_n07w310 : PLift ((go 2 F_n07r205 (pp F_n07r205) (ps F_n07r205) 589 0 I_n07r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n204 : Ext F_n07r205 589 0 2 :=
  (runD V_n07r205.down c_n07w310.down (by decide) (by decide))

private def F_n07r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (587, 3)]
private def I_n07r206 : List (ℕ × ℕ) := [(0, 1), (3, 11477721845832), (11477721845834, 11477721845835), (11531968101045, 11531968101046), (11531968101048, 23009689946877), (23009689946879, 23009689946880)]
private def V_n07r206 : PLift (RootOK F_n07r206 I_n07r206 = true) := ⟨by decide +kernel⟩
private def c_n07w311 : PLift ((go 2 F_n07r206 (pp F_n07r206) (ps F_n07r206) 589 0 I_n07r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n205 : Ext F_n07r206 589 0 2 :=
  (runD V_n07r206.down c_n07w311.down (by decide) (by decide))

private def c_n07w312 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 589 593 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (593, 1)]
private def I_n07r207 : List (ℕ × ℕ) := [(0, 1), (3, 33649494), (33649496, 33649497), (33809895, 33809896), (33809898, 67459389), (67459391, 67459392)]
private def V_n07r207 : PLift (RootOK F_n07r207 I_n07r207 = true) := ⟨by decide +kernel⟩
private def c_n07w313 : PLift ((go 2 F_n07r207 (pp F_n07r207) (ps F_n07r207) 595 0 I_n07r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n206 : Ext F_n07r207 595 0 2 :=
  (runD V_n07r207.down c_n07w313.down (by decide) (by decide))

private def F_n07r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (593, 2)]
private def I_n07r208 : List (ℕ × ℕ) := [(0, 1), (3, 19954265286), (19954265288, 19954265289), (20049267735, 20049267736), (20049267738, 40003533021), (40003533023, 40003533024)]
private def V_n07r208 : PLift (RootOK F_n07r208 I_n07r208 = true) := ⟨by decide +kernel⟩
private def c_n07w314 : PLift ((go 2 F_n07r208 (pp F_n07r208) (ps F_n07r208) 595 0 I_n07r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n207 : Ext F_n07r208 595 0 2 :=
  (runD V_n07r208.down c_n07w314.down (by decide) (by decide))

private def F_n07r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (593, 3)]
private def I_n07r209 : List (ℕ × ℕ) := [(0, 1), (3, 11832879429942), (11832879429944, 11832879429945), (11889215766855, 11889215766856), (11889215766858, 23722095196797), (23722095196799, 23722095196800)]
private def V_n07r209 : PLift (RootOK F_n07r209 I_n07r209 = true) := ⟨by decide +kernel⟩
private def c_n07w315 : PLift ((go 2 F_n07r209 (pp F_n07r209) (ps F_n07r209) 595 0 I_n07r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n208 : Ext F_n07r209 595 0 2 :=
  (runD V_n07r209.down c_n07w315.down (by decide) (by decide))

private def c_n07w316 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 595 599 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (599, 1)]
private def I_n07r210 : List (ℕ × ℕ) := [(0, 1), (3, 33988812), (33988814, 33988815), (34151985, 34151986), (34151988, 68140797), (68140799, 68140800)]
private def V_n07r210 : PLift (RootOK F_n07r210 I_n07r210 = true) := ⟨by decide +kernel⟩
private def c_n07w317 : PLift ((go 2 F_n07r210 (pp F_n07r210) (ps F_n07r210) 601 0 I_n07r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n209 : Ext F_n07r210 601 0 2 :=
  (runD V_n07r210.down c_n07w317.down (by decide) (by decide))

private def F_n07r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (599, 2)]
private def I_n07r211 : List (ℕ × ℕ) := [(0, 1), (3, 20359413750), (20359413752, 20359413753), (20457039015, 20457039016), (20457039018, 40816452765), (40816452767, 40816452768)]
private def V_n07r211 : PLift (RootOK F_n07r211 I_n07r211 = true) := ⟨by decide +kernel⟩
private def c_n07w318 : PLift ((go 2 F_n07r211 (pp F_n07r211) (ps F_n07r211) 601 0 I_n07r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n210 : Ext F_n07r211 601 0 2 :=
  (runD V_n07r211.down c_n07w318.down (by decide) (by decide))

private def F_n07r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (599, 3)]
private def I_n07r212 : List (ℕ × ℕ) := [(0, 1), (3, 12195288951612), (12195288951614, 12195288951615), (12253766369985, 12253766369986), (12253766369988, 24449055321597), (24449055321599, 24449055321600)]
private def V_n07r212 : PLift (RootOK F_n07r212 I_n07r212 = true) := ⟨by decide +kernel⟩
private def c_n07w319 : PLift ((go 2 F_n07r212 (pp F_n07r212) (ps F_n07r212) 601 0 I_n07r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n211 : Ext F_n07r212 601 0 2 :=
  (runD V_n07r212.down c_n07w319.down (by decide) (by decide))

private def F_n07r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (601, 1)]
private def I_n07r213 : List (ℕ × ℕ) := [(0, 1), (3, 34101918), (34101920, 34101921), (34266015, 34266016), (34266018, 68367933), (68367935, 68367936)]
private def V_n07r213 : PLift (RootOK F_n07r213 I_n07r213 = true) := ⟨by decide +kernel⟩
private def c_n07w320 : PLift ((go 2 F_n07r213 (pp F_n07r213) (ps F_n07r213) 603 0 I_n07r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n212 : Ext F_n07r213 603 0 2 :=
  (runD V_n07r213.down c_n07w320.down (by decide) (by decide))

private def F_n07r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (601, 2)]
private def I_n07r214 : List (ℕ × ℕ) := [(0, 1), (3, 20495368086), (20495368088, 20495368089), (20593875015, 20593875016), (20593875018, 41089243101), (41089243103, 41089243104)]
private def V_n07r214 : PLift (RootOK F_n07r214 I_n07r214 = true) := ⟨by decide +kernel⟩
private def c_n07w321 : PLift ((go 2 F_n07r214 (pp F_n07r214) (ps F_n07r214) 603 0 I_n07r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n213 : Ext F_n07r214 603 0 2 :=
  (runD V_n07r214.down c_n07w321.down (by decide) (by decide))

private def F_n07r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (601, 3)]
private def I_n07r215 : List (ℕ × ℕ) := [(0, 1), (3, 12317716335054), (12317716335056, 12317716335057), (12376918884015, 12376918884016), (12376918884018, 24694635219069), (24694635219071, 24694635219072)]
private def V_n07r215 : PLift (RootOK F_n07r215 I_n07r215 = true) := ⟨by decide +kernel⟩
private def c_n07w322 : PLift ((go 2 F_n07r215 (pp F_n07r215) (ps F_n07r215) 603 0 I_n07r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n214 : Ext F_n07r215 603 0 2 :=
  (runD V_n07r215.down c_n07w322.down (by decide) (by decide))

private def c_n07w323 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 603 607 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (607, 1)]
private def I_n07r216 : List (ℕ × ℕ) := [(0, 1), (3, 34441236), (34441238, 34441239), (34608105, 34608106), (34608108, 69049341), (69049343, 69049344)]
private def V_n07r216 : PLift (RootOK F_n07r216 I_n07r216 = true) := ⟨by decide +kernel⟩
private def c_n07w324 : PLift ((go 2 F_n07r216 (pp F_n07r216) (ps F_n07r216) 609 0 I_n07r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n215 : Ext F_n07r216 609 0 2 :=
  (runD V_n07r216.down c_n07w324.down (by decide) (by decide))

private def F_n07r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (607, 2)]
private def I_n07r217 : List (ℕ × ℕ) := [(0, 1), (3, 20905945638), (20905945640, 20905945641), (21007119735, 21007119736), (21007119738, 41913065373), (41913065375, 41913065376)]
private def V_n07r217 : PLift (RootOK F_n07r217 I_n07r217 = true) := ⟨by decide +kernel⟩
private def c_n07w325 : PLift ((go 2 F_n07r217 (pp F_n07r217) (ps F_n07r217) 609 0 I_n07r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n216 : Ext F_n07r217 609 0 2 :=
  (runD V_n07r217.down c_n07w325.down (by decide) (by decide))

private def F_n07r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (607, 3)]
private def I_n07r218 : List (ℕ × ℕ) := [(0, 1), (3, 12689909117652), (12689909117654, 12689909117655), (12751321679145, 12751321679146), (12751321679148, 25441230796797), (25441230796799, 25441230796800)]
private def V_n07r218 : PLift (RootOK F_n07r218 I_n07r218 = true) := ⟨by decide +kernel⟩
private def c_n07w326 : PLift ((go 2 F_n07r218 (pp F_n07r218) (ps F_n07r218) 609 0 I_n07r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n217 : Ext F_n07r218 609 0 2 :=
  (runD V_n07r218.down c_n07w326.down (by decide) (by decide))

private def c_n07w327 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 609 613 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (613, 1)]
private def I_n07r219 : List (ℕ × ℕ) := [(0, 1), (3, 34780554), (34780556, 34780557), (34950195, 34950196), (34950198, 69730749), (69730751, 69730752)]
private def V_n07r219 : PLift (RootOK F_n07r219 I_n07r219 = true) := ⟨by decide +kernel⟩
private def c_n07w328 : PLift ((go 2 F_n07r219 (pp F_n07r219) (ps F_n07r219) 615 0 I_n07r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n218 : Ext F_n07r219 615 0 2 :=
  (runD V_n07r219.down c_n07w328.down (by decide) (by decide))

private def F_n07r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (613, 2)]
private def I_n07r220 : List (ℕ × ℕ) := [(0, 1), (3, 21320595006), (21320595008, 21320595009), (21424469535, 21424469536), (21424469538, 42745064541), (42745064543, 42745064544)]
private def V_n07r220 : PLift (RootOK F_n07r220 I_n07r220 = true) := ⟨by decide +kernel⟩
private def c_n07w329 : PLift ((go 2 F_n07r220 (pp F_n07r220) (ps F_n07r220) 615 0 I_n07r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n219 : Ext F_n07r220 615 0 2 :=
  (runD V_n07r220.down c_n07w329.down (by decide) (by decide))

private def F_n07r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 1), (613, 3)]
private def I_n07r221 : List (ℕ × ℕ) := [(0, 1), (3, 13069524854082), (13069524854084, 13069524854085), (13133199824955, 13133199824956), (13133199824958, 26202724679037), (26202724679039, 26202724679040)]
private def V_n07r221 : PLift (RootOK F_n07r221 I_n07r221 = true) := ⟨by decide +kernel⟩
private def c_n07w330 : PLift ((go 2 F_n07r221 (pp F_n07r221) (ps F_n07r221) 615 0 I_n07r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n220 : Ext F_n07r221 615 0 2 :=
  (runD V_n07r221.down c_n07w330.down (by decide) (by decide))

private def c_n07w331 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 615 619 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w332 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 619 631 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w333 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 631 641 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w334 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 641 643 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w335 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 643 647 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w336 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 647 653 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w337 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 653 659 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w338 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 659 661 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w339 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 661 673 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w340 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 673 677 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w341 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 677 691 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w342 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 691 719 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w343 : PLift ((go 3 F_n07r0 (pp F_n07r0) (ps F_n07r0) 719 0 I_n07r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n221 : Ext F_n07r0 183 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n0, n07n1, n07n2, n07n3]) (by decide)) (runD V_n07r0.down c_n07w27.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n4, n07n5, n07n6, n07n7]) (by decide)) (runD V_n07r0.down c_n07w41.down (by decide) (by decide))) (ext_split (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n8, n07n9, n07n10, n07n11]) (by decide)) (runD V_n07r0.down c_n07w52.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n12, n07n13, n07n14, n07n15]) (by decide)) (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n16, n07n17, n07n18, n07n19]) (by decide))) (ext_split (runD V_n07r0.down c_n07w69.down (by decide) (by decide)) (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n20, n07n21, n07n22, n07n23]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w77.down (by decide) (by decide)) (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n24, n07n25, n07n26, n07n27]) (by decide))) (ext_split (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n28, n07n29, n07n30, n07n31]) (by decide)) (runD V_n07r0.down c_n07w92.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n32, n07n33, n07n34, n07n35]) (by decide)) (ext_split (runD V_n07r0.down c_n07w99.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n36, n07n37, n07n38, n07n39]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w105.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n40, n07n41, n07n42, n07n43]) (by decide))) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n44, n07n45, n07n46, n07n47]) (by decide)) (runD V_n07r0.down c_n07w116.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n48, n07n49, n07n50, n07n51]) (by decide)) (runD V_n07r0.down c_n07w122.down (by decide) (by decide))) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n52, n07n53, n07n54, n07n55]) (by decide)) (runD V_n07r0.down c_n07w127.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n56, n07n57, n07n58, n07n59]) (by decide)) (runD V_n07r0.down c_n07w132.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n60, n07n61, n07n62, n07n63]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n64, n07n65, n07n66, n07n67]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w141.down (by decide) (by decide)) (ext_split (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n68, n07n69, n07n70, n07n71]) (by decide)) (runD V_n07r0.down c_n07w146.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n72, n07n73, n07n74, n07n75]) (by decide)) (runD V_n07r0.down c_n07w151.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n76, n07n77, n07n78, n07n79]) (by decide)) (runD V_n07r0.down c_n07w157.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n80, n07n81, n07n82, n07n83]) (by decide)) (runD V_n07r0.down c_n07w162.down (by decide) (by decide))) (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n84, n07n85, n07n86, n07n87]) (by decide)) (runD V_n07r0.down c_n07w167.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n88, n07n89, n07n90, n07n91]) (by decide)) (runD V_n07r0.down c_n07w172.down (by decide) (by decide))) (ext_split (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n92, n07n93, n07n94, n07n95]) (by decide)) (runD V_n07r0.down c_n07w177.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n96, n07n97, n07n98, n07n99]) (by decide)) (ext_split (runD V_n07r0.down c_n07w182.down (by decide) (by decide)) (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n100, n07n101, n07n102, n07n103]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w187.down (by decide) (by decide)) (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n104, n07n105, n07n106, n07n107]) (by decide))) (ext_split (runD V_n07r0.down c_n07w192.down (by decide) (by decide)) (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n108, n07n109, n07n110, n07n111]) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n112, n07n113, n07n114, n07n115]) (by decide)) (runD V_n07r0.down c_n07w201.down (by decide) (by decide))) (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n116, n07n117, n07n118, n07n119]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n120, n07n121, n07n122, n07n123]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w210.down (by decide) (by decide)) (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n124, n07n125, n07n126, n07n127]) (by decide))) (ext_split (runD V_n07r0.down c_n07w215.down (by decide) (by decide)) (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n128, n07n129, n07n130, n07n131]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w220.down (by decide) (by decide)) (ext_split (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n132, n07n133, n07n134, n07n135]) (by decide)) (runD V_n07r0.down c_n07w225.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 457) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n136, n07n137, n07n138, n07n139]) (by decide)) (runD V_n07r0.down c_n07w230.down (by decide) (by decide))) (ext_split (ext_peel (p := 461) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n140, n07n141, n07n142, n07n143]) (by decide)) (ext_peel (p := 463) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n144, n07n145, n07n146, n07n147]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w239.down (by decide) (by decide)) (ext_peel (p := 467) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n148, n07n149, n07n150, n07n151]) (by decide))) (ext_split (runD V_n07r0.down c_n07w244.down (by decide) (by decide)) (ext_peel (p := 479) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n152, n07n153, n07n154, n07n155]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w249.down (by decide) (by decide)) (ext_peel (p := 487) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n156, n07n157, n07n158, n07n159]) (by decide))) (ext_split (runD V_n07r0.down c_n07w254.down (by decide) (by decide)) (ext_peel (p := 491) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n160, n07n161, n07n162, n07n163]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w259.down (by decide) (by decide)) (ext_split (ext_peel (p := 499) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n164, n07n165, n07n166, n07n167]) (by decide)) (runD V_n07r0.down c_n07w264.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 503) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n168, n07n169, n07n170, n07n171]) (by decide)) (runD V_n07r0.down c_n07w269.down (by decide) (by decide))) (ext_split (ext_peel (p := 509) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n172, n07n173, n07n174, n07n175]) (by decide)) (runD V_n07r0.down c_n07w274.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n176, n07n177, n07n178]) (by decide)) (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n179, n07n180, n07n181]) (by decide))) (ext_split (runD V_n07r0.down c_n07w281.down (by decide) (by decide)) (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n182, n07n183, n07n184]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w285.down (by decide) (by decide)) (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n185, n07n186, n07n187]) (by decide))) (ext_split (runD V_n07r0.down c_n07w289.down (by decide) (by decide)) (ext_peel (p := 557) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n188, n07n189, n07n190]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w293.down (by decide) (by decide)) (ext_split (ext_peel (p := 563) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n191, n07n192, n07n193]) (by decide)) (runD V_n07r0.down c_n07w297.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 569) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n194, n07n195, n07n196]) (by decide)) (ext_peel (p := 571) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n197, n07n198, n07n199]) (by decide))) (ext_split (runD V_n07r0.down c_n07w304.down (by decide) (by decide)) (ext_peel (p := 577) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n200, n07n201, n07n202]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w308.down (by decide) (by decide)) (ext_peel (p := 587) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n203, n07n204, n07n205]) (by decide))) (ext_split (runD V_n07r0.down c_n07w312.down (by decide) (by decide)) (ext_peel (p := 593) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n206, n07n207, n07n208]) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w316.down (by decide) (by decide)) (ext_peel (p := 599) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n209, n07n210, n07n211]) (by decide))) (ext_split (ext_peel (p := 601) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n212, n07n213, n07n214]) (by decide)) (runD V_n07r0.down c_n07w323.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 607) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n215, n07n216, n07n217]) (by decide)) (runD V_n07r0.down c_n07w327.down (by decide) (by decide))) (ext_split (ext_peel (p := 613) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n218, n07n219, n07n220]) (by decide)) (runD V_n07r0.down c_n07w331.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w332.down (by decide) (by decide)) (runD V_n07r0.down c_n07w333.down (by decide) (by decide))) (ext_split (runD V_n07r0.down c_n07w334.down (by decide) (by decide)) (runD V_n07r0.down c_n07w335.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n07r0.down c_n07w336.down (by decide) (by decide)) (runD V_n07r0.down c_n07w337.down (by decide) (by decide))) (ext_split (runD V_n07r0.down c_n07w338.down (by decide) (by decide)) (runD V_n07r0.down c_n07w339.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r0.down c_n07w340.down (by decide) (by decide)) (runD V_n07r0.down c_n07w341.down (by decide) (by decide))) (ext_split (runD V_n07r0.down c_n07w342.down (by decide) (by decide)) (runD V_n07r0.down c_n07w343.down (by decide) (by decide)))))))))

private def F_n07r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1)]
private def I_n07r222 : List (ℕ × ℕ) := [(0, 1), (3, 78180), (78182, 78183), (79065, 79066), (79068, 157245), (157247, 157248)]
private def V_n07r222 : PLift (RootOK F_n07r222 I_n07r222 = true) := ⟨by decide +kernel⟩
private def c_n07w344 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 253 257 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (257, 1)]
private def I_n07r223 : List (ℕ × ℕ) := [(0, 1), (3, 20250276), (20250278, 20250279), (20319705, 20319706), (20319708, 40569981), (40569983, 40569984)]
private def V_n07r223 : PLift (RootOK F_n07r223 I_n07r223 = true) := ⟨by decide +kernel⟩
private def c_n07w345 : PLift ((go 2 F_n07r223 (pp F_n07r223) (ps F_n07r223) 259 0 I_n07r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n222 : Ext F_n07r223 259 0 2 :=
  (runD V_n07r223.down c_n07w345.down (by decide) (by decide))

private def F_n07r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (257, 2)]
private def I_n07r224 : List (ℕ × ℕ) := [(0, 1), (3, 5204478948), (5204478950, 5204478951), (5222164185, 5222164186), (5222164188, 10426643133), (10426643135, 10426643136)]
private def V_n07r224 : PLift (RootOK F_n07r224 I_n07r224 = true) := ⟨by decide +kernel⟩
private def c_n07w346 : PLift ((go 2 F_n07r224 (pp F_n07r224) (ps F_n07r224) 259 0 I_n07r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n223 : Ext F_n07r224 259 0 2 :=
  (runD V_n07r224.down c_n07w346.down (by decide) (by decide))

private def F_n07r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (257, 3)]
private def I_n07r225 : List (ℕ × ℕ) := [(0, 1), (3, 1337551247652), (1337551247654, 1337551247655), (1342096195545, 1342096195546), (1342096195548, 2679647443197), (2679647443199, 2679647443200)]
private def V_n07r225 : PLift (RootOK F_n07r225 I_n07r225 = true) := ⟨by decide +kernel⟩
private def c_n07w347 : PLift ((go 2 F_n07r225 (pp F_n07r225) (ps F_n07r225) 259 0 I_n07r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n224 : Ext F_n07r225 259 0 2 :=
  (runD V_n07r225.down c_n07w347.down (by decide) (by decide))

private def F_n07r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (257, 4)]
private def I_n07r226 : List (ℕ × ℕ) := [(0, 1), (3, 343750670804580), (343750670804582, 343750670804583), (344918722255065, 344918722255066), (344918722255068, 688669393059645), (688669393059647, 688669393059648)]
private def V_n07r226 : PLift (RootOK F_n07r226 I_n07r226 = true) := ⟨by decide +kernel⟩
private def c_n07w348 : PLift ((go 2 F_n07r226 (pp F_n07r226) (ps F_n07r226) 259 0 I_n07r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n225 : Ext F_n07r226 259 0 2 :=
  (runD V_n07r226.down c_n07w348.down (by decide) (by decide))

private def c_n07w349 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 259 263 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (263, 1)]
private def I_n07r227 : List (ℕ × ℕ) := [(0, 1), (3, 20719374), (20719376, 20719377), (20794095, 20794096), (20794098, 41513469), (41513471, 41513472)]
private def V_n07r227 : PLift (RootOK F_n07r227 I_n07r227 = true) := ⟨by decide +kernel⟩
private def c_n07w350 : PLift ((go 2 F_n07r227 (pp F_n07r227) (ps F_n07r227) 265 0 I_n07r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n226 : Ext F_n07r227 265 0 2 :=
  (runD V_n07r227.down c_n07w350.down (by decide) (by decide))

private def F_n07r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (263, 2)]
private def I_n07r228 : List (ℕ × ℕ) := [(0, 1), (3, 5449353396), (5449353398, 5449353399), (5468846985, 5468846986), (5468846988, 10918200381), (10918200383, 10918200384)]
private def V_n07r228 : PLift (RootOK F_n07r228 I_n07r228 = true) := ⟨by decide +kernel⟩
private def c_n07w351 : PLift ((go 2 F_n07r228 (pp F_n07r228) (ps F_n07r228) 265 0 I_n07r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n227 : Ext F_n07r228 265 0 2 :=
  (runD V_n07r228.down c_n07w351.down (by decide) (by decide))

private def F_n07r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (263, 3)]
private def I_n07r229 : List (ℕ × ℕ) := [(0, 1), (3, 1433180101182), (1433180101184, 1433180101185), (1438306757055, 1438306757056), (1438306757058, 2871486858237), (2871486858239, 2871486858240)]
private def V_n07r229 : PLift (RootOK F_n07r229 I_n07r229 = true) := ⟨by decide +kernel⟩
private def c_n07w352 : PLift ((go 2 F_n07r229 (pp F_n07r229) (ps F_n07r229) 265 0 I_n07r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n228 : Ext F_n07r229 265 0 2 :=
  (runD V_n07r229.down c_n07w352.down (by decide) (by decide))

private def F_n07r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (263, 4)]
private def I_n07r230 : List (ℕ × ℕ) := [(0, 1), (3, 376926366768900), (376926366768902, 376926366768903), (378274677105465, 378274677105466), (378274677105468, 755201043874365), (755201043874367, 755201043874368)]
private def V_n07r230 : PLift (RootOK F_n07r230 I_n07r230 = true) := ⟨by decide +kernel⟩
private def c_n07w353 : PLift ((go 2 F_n07r230 (pp F_n07r230) (ps F_n07r230) 265 0 I_n07r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n229 : Ext F_n07r230 265 0 2 :=
  (runD V_n07r230.down c_n07w353.down (by decide) (by decide))

private def c_n07w354 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 265 269 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (269, 1)]
private def I_n07r231 : List (ℕ × ℕ) := [(0, 1), (3, 21188472), (21188474, 21188475), (21268485, 21268486), (21268488, 42456957), (42456959, 42456960)]
private def V_n07r231 : PLift (RootOK F_n07r231 I_n07r231 = true) := ⟨by decide +kernel⟩
private def c_n07w355 : PLift ((go 2 F_n07r231 (pp F_n07r231) (ps F_n07r231) 271 0 I_n07r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n230 : Ext F_n07r231 271 0 2 :=
  (runD V_n07r231.down c_n07w355.down (by decide) (by decide))

private def F_n07r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (269, 2)]
private def I_n07r232 : List (ℕ × ℕ) := [(0, 1), (3, 5699857020), (5699857022, 5699857023), (5721222465, 5721222466), (5721222468, 11421079485), (11421079487, 11421079488)]
private def V_n07r232 : PLift (RootOK F_n07r232 I_n07r232 = true) := ⟨by decide +kernel⟩
private def c_n07w356 : PLift ((go 2 F_n07r232 (pp F_n07r232) (ps F_n07r232) 271 0 I_n07r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n231 : Ext F_n07r232 271 0 2 :=
  (runD V_n07r232.down c_n07w356.down (by decide) (by decide))

private def F_n07r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (269, 3)]
private def I_n07r233 : List (ℕ × ℕ) := [(0, 1), (3, 1533261696432), (1533261696434, 1533261696435), (1539008843085, 1539008843086), (1539008843088, 3072270539517), (3072270539519, 3072270539520)]
private def V_n07r233 : PLift (RootOK F_n07r233 I_n07r233 = true) := ⟨by decide +kernel⟩
private def c_n07w357 : PLift ((go 2 F_n07r233 (pp F_n07r233) (ps F_n07r233) 271 0 I_n07r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n232 : Ext F_n07r233 271 0 2 :=
  (runD V_n07r233.down c_n07w357.down (by decide) (by decide))

private def F_n07r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (269, 4)]
private def I_n07r234 : List (ℕ × ℕ) := [(0, 1), (3, 412447396498260), (412447396498262, 412447396498263), (413993378789865, 413993378789866), (413993378789868, 826440775288125), (826440775288127, 826440775288128)]
private def V_n07r234 : PLift (RootOK F_n07r234 I_n07r234 = true) := ⟨by decide +kernel⟩
private def c_n07w358 : PLift ((go 2 F_n07r234 (pp F_n07r234) (ps F_n07r234) 271 0 I_n07r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n233 : Ext F_n07r234 271 0 2 :=
  (runD V_n07r234.down c_n07w358.down (by decide) (by decide))

private def F_n07r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (271, 1)]
private def I_n07r235 : List (ℕ × ℕ) := [(0, 1), (3, 21344838), (21344840, 21344841), (21426615, 21426616), (21426618, 42771453), (42771455, 42771456)]
private def V_n07r235 : PLift (RootOK F_n07r235 I_n07r235 = true) := ⟨by decide +kernel⟩
private def c_n07w359 : PLift ((go 2 F_n07r235 (pp F_n07r235) (ps F_n07r235) 273 0 I_n07r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n234 : Ext F_n07r235 273 0 2 :=
  (runD V_n07r235.down c_n07w359.down (by decide) (by decide))

private def F_n07r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (271, 2)]
private def I_n07r236 : List (ℕ × ℕ) := [(0, 1), (3, 5784609156), (5784609158, 5784609159), (5806612665, 5806612666), (5806612668, 11591221821), (11591221823, 11591221824)]
private def V_n07r236 : PLift (RootOK F_n07r236 I_n07r236 = true) := ⟨by decide +kernel⟩
private def c_n07w360 : PLift ((go 2 F_n07r236 (pp F_n07r236) (ps F_n07r236) 273 0 I_n07r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n235 : Ext F_n07r236 273 0 2 :=
  (runD V_n07r236.down c_n07w360.down (by decide) (by decide))

private def F_n07r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (271, 3)]
private def I_n07r237 : List (ℕ × ℕ) := [(0, 1), (3, 1567629239334), (1567629239336, 1567629239337), (1573592032215, 1573592032216), (1573592032218, 3141221271549), (3141221271551, 3141221271552)]
private def V_n07r237 : PLift (RootOK F_n07r237 I_n07r237 = true) := ⟨by decide +kernel⟩
private def c_n07w361 : PLift ((go 2 F_n07r237 (pp F_n07r237) (ps F_n07r237) 273 0 I_n07r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n236 : Ext F_n07r237 273 0 2 :=
  (runD V_n07r237.down c_n07w361.down (by decide) (by decide))

private def F_n07r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (271, 4)]
private def I_n07r238 : List (ℕ × ℕ) := [(0, 1), (3, 424827524017572), (424827524017574, 424827524017575), (426443440730265, 426443440730266), (426443440730268, 851270964747837), (851270964747839, 851270964747840)]
private def V_n07r238 : PLift (RootOK F_n07r238 I_n07r238 = true) := ⟨by decide +kernel⟩
private def c_n07w362 : PLift ((go 2 F_n07r238 (pp F_n07r238) (ps F_n07r238) 273 0 I_n07r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n237 : Ext F_n07r238 273 0 2 :=
  (runD V_n07r238.down c_n07w362.down (by decide) (by decide))

private def c_n07w363 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 273 277 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (277, 1)]
private def I_n07r239 : List (ℕ × ℕ) := [(0, 1), (3, 21813936), (21813938, 21813939), (21901005, 21901006), (21901008, 43714941), (43714943, 43714944)]
private def V_n07r239 : PLift (RootOK F_n07r239 I_n07r239 = true) := ⟨by decide +kernel⟩
private def c_n07w364 : PLift ((go 2 F_n07r239 (pp F_n07r239) (ps F_n07r239) 279 0 I_n07r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n238 : Ext F_n07r239 279 0 2 :=
  (runD V_n07r239.down c_n07w364.down (by decide) (by decide))

private def F_n07r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (277, 2)]
private def I_n07r240 : List (ℕ × ℕ) := [(0, 1), (3, 6042618348), (6042618350, 6042618351), (6066578385, 6066578386), (6066578388, 12109196733), (12109196735, 12109196736)]
private def V_n07r240 : PLift (RootOK F_n07r240 I_n07r240 = true) := ⟨by decide +kernel⟩
private def c_n07w365 : PLift ((go 2 F_n07r240 (pp F_n07r240) (ps F_n07r240) 279 0 I_n07r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n239 : Ext F_n07r240 279 0 2 :=
  (runD V_n07r240.down c_n07w365.down (by decide) (by decide))

private def F_n07r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (277, 3)]
private def I_n07r241 : List (ℕ × ℕ) := [(0, 1), (3, 1673805440472), (1673805440474, 1673805440475), (1680442212645, 1680442212646), (1680442212648, 3354247653117), (3354247653119, 3354247653120)]
private def V_n07r241 : PLift (RootOK F_n07r241 I_n07r241 = true) := ⟨by decide +kernel⟩
private def c_n07w366 : PLift ((go 2 F_n07r241 (pp F_n07r241) (ps F_n07r241) 279 0 I_n07r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n240 : Ext F_n07r241 279 0 2 :=
  (runD V_n07r241.down c_n07w366.down (by decide) (by decide))

private def F_n07r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (277, 4)]
private def I_n07r242 : List (ℕ × ℕ) := [(0, 1), (3, 463644107168820), (463644107168822, 463644107168823), (465482492902665, 465482492902666), (465482492902668, 929126600071485), (929126600071487, 929126600071488)]
private def V_n07r242 : PLift (RootOK F_n07r242 I_n07r242 = true) := ⟨by decide +kernel⟩
private def c_n07w367 : PLift ((go 2 F_n07r242 (pp F_n07r242) (ps F_n07r242) 279 0 I_n07r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n241 : Ext F_n07r242 279 0 2 :=
  (runD V_n07r242.down c_n07w367.down (by decide) (by decide))

private def c_n07w368 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 279 281 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (281, 1)]
private def I_n07r243 : List (ℕ × ℕ) := [(0, 1), (3, 22126668), (22126670, 22126671), (22217265, 22217266), (22217268, 44343933), (44343935, 44343936)]
private def V_n07r243 : PLift (RootOK F_n07r243 I_n07r243 = true) := ⟨by decide +kernel⟩
private def c_n07w369 : PLift ((go 2 F_n07r243 (pp F_n07r243) (ps F_n07r243) 283 0 I_n07r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n242 : Ext F_n07r243 283 0 2 :=
  (runD V_n07r243.down c_n07w369.down (by decide) (by decide))

private def F_n07r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (281, 2)]
private def I_n07r244 : List (ℕ × ℕ) := [(0, 1), (3, 6217751796), (6217751798, 6217751799), (6243051465, 6243051466), (6243051468, 12460803261), (12460803263, 12460803264)]
private def V_n07r244 : PLift (RootOK F_n07r244 I_n07r244 = true) := ⟨by decide +kernel⟩
private def c_n07w370 : PLift ((go 2 F_n07r244 (pp F_n07r244) (ps F_n07r244) 283 0 I_n07r244 [[344, 207, 189, 108, 291, 54, 81, 145, 11, 8, 7, 2]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n243 : Ext F_n07r244 283 0 2 :=
  (runD V_n07r244.down c_n07w370.down (by decide) (by decide))

private def F_n07r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (281, 3)]
private def I_n07r245 : List (ℕ × ℕ) := [(0, 1), (3, 1747188412764), (1747188412766, 1747188412767), (1754297461665, 1754297461666), (1754297461668, 3501485874429), (3501485874431, 3501485874432)]
private def V_n07r245 : PLift (RootOK F_n07r245 I_n07r245 = true) := ⟨by decide +kernel⟩
private def c_n07w371 : PLift ((go 2 F_n07r245 (pp F_n07r245) (ps F_n07r245) 283 0 I_n07r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n244 : Ext F_n07r245 283 0 2 :=
  (runD V_n07r245.down c_n07w371.down (by decide) (by decide))

private def F_n07r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (281, 4)]
private def I_n07r246 : List (ℕ × ℕ) := [(0, 1), (3, 490959944144772), (490959944144774, 490959944144775), (492957586727865, 492957586727866), (492957586727868, 983917530872637), (983917530872639, 983917530872640)]
private def V_n07r246 : PLift (RootOK F_n07r246 I_n07r246 = true) := ⟨by decide +kernel⟩
private def c_n07w372 : PLift ((go 2 F_n07r246 (pp F_n07r246) (ps F_n07r246) 283 0 I_n07r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n245 : Ext F_n07r246 283 0 2 :=
  (runD V_n07r246.down c_n07w372.down (by decide) (by decide))

private def F_n07r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (283, 1)]
private def I_n07r247 : List (ℕ × ℕ) := [(0, 1), (3, 22283034), (22283036, 22283037), (22375395, 22375396), (22375398, 44658429), (44658431, 44658432)]
private def V_n07r247 : PLift (RootOK F_n07r247 I_n07r247 = true) := ⟨by decide +kernel⟩
private def c_n07w373 : PLift ((go 2 F_n07r247 (pp F_n07r247) (ps F_n07r247) 285 0 I_n07r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n246 : Ext F_n07r247 285 0 2 :=
  (runD V_n07r247.down c_n07w373.down (by decide) (by decide))

private def F_n07r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (283, 2)]
private def I_n07r248 : List (ℕ × ℕ) := [(0, 1), (3, 6306256716), (6306256718, 6306256719), (6332236785, 6332236786), (6332236788, 12638493501), (12638493503, 12638493504)]
private def V_n07r248 : PLift (RootOK F_n07r248 I_n07r248 = true) := ⟨by decide +kernel⟩
private def c_n07w374 : PLift ((go 2 F_n07r248 (pp F_n07r248) (ps F_n07r248) 285 0 I_n07r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n247 : Ext F_n07r248 285 0 2 :=
  (runD V_n07r248.down c_n07w374.down (by decide) (by decide))

private def F_n07r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (283, 3)]
private def I_n07r249 : List (ℕ × ℕ) := [(0, 1), (3, 1784670808722), (1784670808724, 1784670808725), (1792023010155, 1792023010156), (1792023010158, 3576693818877), (3576693818879, 3576693818880)]
private def V_n07r249 : PLift (RootOK F_n07r249 I_n07r249 = true) := ⟨by decide +kernel⟩
private def c_n07w375 : PLift ((go 2 F_n07r249 (pp F_n07r249) (ps F_n07r249) 285 0 I_n07r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n248 : Ext F_n07r249 285 0 2 :=
  (runD V_n07r249.down c_n07w375.down (by decide) (by decide))

private def F_n07r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (283, 4)]
private def I_n07r250 : List (ℕ × ℕ) := [(0, 1), (3, 505061839026420), (505061839026422, 505061839026423), (507142511873865, 507142511873866), (507142511873868, 1012204350900285), (1012204350900287, 1012204350900288)]
private def V_n07r250 : PLift (RootOK F_n07r250 I_n07r250 = true) := ⟨by decide +kernel⟩
private def c_n07w376 : PLift ((go 2 F_n07r250 (pp F_n07r250) (ps F_n07r250) 285 0 I_n07r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n249 : Ext F_n07r250 285 0 2 :=
  (runD V_n07r250.down c_n07w376.down (by decide) (by decide))

private def c_n07w377 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 285 293 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (293, 1)]
private def I_n07r251 : List (ℕ × ℕ) := [(0, 1), (3, 23064864), (23064866, 23064867), (23166045, 23166046), (23166048, 46230909), (46230911, 46230912)]
private def V_n07r251 : PLift (RootOK F_n07r251 I_n07r251 = true) := ⟨by decide +kernel⟩
private def c_n07w378 : PLift ((go 2 F_n07r251 (pp F_n07r251) (ps F_n07r251) 295 0 I_n07r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n250 : Ext F_n07r251 295 0 2 :=
  (runD V_n07r251.down c_n07w378.down (by decide) (by decide))

private def F_n07r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (293, 2)]
private def I_n07r252 : List (ℕ × ℕ) := [(0, 1), (3, 6758163276), (6758163278, 6758163279), (6787651185, 6787651186), (6787651188, 13545814461), (13545814463, 13545814464)]
private def V_n07r252 : PLift (RootOK F_n07r252 I_n07r252 = true) := ⟨by decide +kernel⟩
private def c_n07w379 : PLift ((go 2 F_n07r252 (pp F_n07r252) (ps F_n07r252) 295 0 I_n07r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n251 : Ext F_n07r252 295 0 2 :=
  (runD V_n07r252.down c_n07w379.down (by decide) (by decide))

private def F_n07r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (293, 3)]
private def I_n07r253 : List (ℕ × ℕ) := [(0, 1), (3, 1980141997992), (1980141997994, 1980141997995), (1988781797205, 1988781797206), (1988781797208, 3968923795197), (3968923795199, 3968923795200)]
private def V_n07r253 : PLift (RootOK F_n07r253 I_n07r253 = true) := ⟨by decide +kernel⟩
private def c_n07w380 : PLift ((go 2 F_n07r253 (pp F_n07r253) (ps F_n07r253) 295 0 I_n07r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n252 : Ext F_n07r253 295 0 2 :=
  (runD V_n07r253.down c_n07w380.down (by decide) (by decide))

private def F_n07r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (293, 4)]
private def I_n07r254 : List (ℕ × ℕ) := [(0, 1), (3, 580181605569780), (580181605569782, 580181605569783), (582713066581065, 582713066581066), (582713066581068, 1162894672150845), (1162894672150847, 1162894672150848)]
private def V_n07r254 : PLift (RootOK F_n07r254 I_n07r254 = true) := ⟨by decide +kernel⟩
private def c_n07w381 : PLift ((go 2 F_n07r254 (pp F_n07r254) (ps F_n07r254) 295 0 I_n07r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n253 : Ext F_n07r254 295 0 2 :=
  (runD V_n07r254.down c_n07w381.down (by decide) (by decide))

private def c_n07w382 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 295 307 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (307, 1)]
private def I_n07r255 : List (ℕ × ℕ) := [(0, 1), (3, 24159426), (24159428, 24159429), (24272955, 24272956), (24272958, 48432381), (48432383, 48432384)]
private def V_n07r255 : PLift (RootOK F_n07r255 I_n07r255 = true) := ⟨by decide +kernel⟩
private def c_n07w383 : PLift ((go 2 F_n07r255 (pp F_n07r255) (ps F_n07r255) 309 0 I_n07r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n254 : Ext F_n07r255 309 0 2 :=
  (runD V_n07r255.down c_n07w383.down (by decide) (by decide))

private def F_n07r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (307, 2)]
private def I_n07r256 : List (ℕ × ℕ) := [(0, 1), (3, 7417101948), (7417101950, 7417101951), (7451797185, 7451797186), (7451797188, 14868899133), (14868899135, 14868899136)]
private def V_n07r256 : PLift (RootOK F_n07r256 I_n07r256 = true) := ⟨by decide +kernel⟩
private def c_n07w384 : PLift ((go 2 F_n07r256 (pp F_n07r256) (ps F_n07r256) 309 0 I_n07r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n255 : Ext F_n07r256 309 0 2 :=
  (runD V_n07r256.down c_n07w384.down (by decide) (by decide))

private def F_n07r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (307, 3)]
private def I_n07r257 : List (ℕ × ℕ) := [(0, 1), (3, 2277050456202), (2277050456204, 2277050456205), (2287701735795, 2287701735796), (2287701735798, 4564752191997), (4564752191999, 4564752192000)]
private def V_n07r257 : PLift (RootOK F_n07r257 I_n07r257 = true) := ⟨by decide +kernel⟩
private def c_n07w385 : PLift ((go 2 F_n07r257 (pp F_n07r257) (ps F_n07r257) 309 0 I_n07r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n256 : Ext F_n07r257 309 0 2 :=
  (runD V_n07r257.down c_n07w385.down (by decide) (by decide))

private def F_n07r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (307, 4)]
private def I_n07r258 : List (ℕ × ℕ) := [(0, 1), (3, 699054490212180), (699054490212182, 699054490212183), (702324432889065, 702324432889066), (702324432889068, 1401378923101245), (1401378923101247, 1401378923101248)]
private def V_n07r258 : PLift (RootOK F_n07r258 I_n07r258 = true) := ⟨by decide +kernel⟩
private def c_n07w386 : PLift ((go 2 F_n07r258 (pp F_n07r258) (ps F_n07r258) 309 0 I_n07r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n257 : Ext F_n07r258 309 0 2 :=
  (runD V_n07r258.down c_n07w386.down (by decide) (by decide))

private def c_n07w387 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 309 311 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (311, 1)]
private def I_n07r259 : List (ℕ × ℕ) := [(0, 1), (3, 24472158), (24472160, 24472161), (24589215, 24589216), (24589218, 49061373), (49061375, 49061376)]
private def V_n07r259 : PLift (RootOK F_n07r259 I_n07r259 = true) := ⟨by decide +kernel⟩
private def c_n07w388 : PLift ((go 2 F_n07r259 (pp F_n07r259) (ps F_n07r259) 313 0 I_n07r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n258 : Ext F_n07r259 313 0 2 :=
  (runD V_n07r259.down c_n07w388.down (by decide) (by decide))

private def F_n07r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (311, 2)]
private def I_n07r260 : List (ℕ × ℕ) := [(0, 1), (3, 7610999316), (7610999318, 7610999319), (7647245865, 7647245866), (7647245868, 15258245181), (15258245183, 15258245184)]
private def V_n07r260 : PLift (RootOK F_n07r260 I_n07r260 = true) := ⟨by decide +kernel⟩
private def c_n07w389 : PLift ((go 2 F_n07r260 (pp F_n07r260) (ps F_n07r260) 313 0 I_n07r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n259 : Ext F_n07r260 313 0 2 :=
  (runD V_n07r260.down c_n07w389.down (by decide) (by decide))

private def F_n07r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (311, 3)]
private def I_n07r261 : List (ℕ × ℕ) := [(0, 1), (3, 2367020945454), (2367020945456, 2367020945457), (2378293464015, 2378293464016), (2378293464018, 4745314409469), (4745314409471, 4745314409472)]
private def V_n07r261 : PLift (RootOK F_n07r261 I_n07r261 = true) := ⟨by decide +kernel⟩
private def c_n07w390 : PLift ((go 2 F_n07r261 (pp F_n07r261) (ps F_n07r261) 313 0 I_n07r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n260 : Ext F_n07r261 313 0 2 :=
  (runD V_n07r261.down c_n07w390.down (by decide) (by decide))

private def F_n07r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (311, 4)]
private def I_n07r262 : List (ℕ × ℕ) := [(0, 1), (3, 736143514194372), (736143514194374, 736143514194375), (739649267308665, 739649267308666), (739649267308668, 1475792781503037), (1475792781503039, 1475792781503040)]
private def V_n07r262 : PLift (RootOK F_n07r262 I_n07r262 = true) := ⟨by decide +kernel⟩
private def c_n07w391 : PLift ((go 2 F_n07r262 (pp F_n07r262) (ps F_n07r262) 313 0 I_n07r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n261 : Ext F_n07r262 313 0 2 :=
  (runD V_n07r262.down c_n07w391.down (by decide) (by decide))

private def F_n07r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (313, 1)]
private def I_n07r263 : List (ℕ × ℕ) := [(0, 1), (3, 24628524), (24628526, 24628527), (24747345, 24747346), (24747348, 49375869), (49375871, 49375872)]
private def V_n07r263 : PLift (RootOK F_n07r263 I_n07r263 = true) := ⟨by decide +kernel⟩
private def c_n07w392 : PLift ((go 2 F_n07r263 (pp F_n07r263) (ps F_n07r263) 315 0 I_n07r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n262 : Ext F_n07r263 315 0 2 :=
  (runD V_n07r263.down c_n07w392.down (by decide) (by decide))

private def F_n07r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (313, 2)]
private def I_n07r264 : List (ℕ × ℕ) := [(0, 1), (3, 7708886196), (7708886198, 7708886199), (7745918985, 7745918986), (7745918988, 15454805181), (15454805183, 15454805184)]
private def V_n07r264 : PLift (RootOK F_n07r264 I_n07r264 = true) := ⟨by decide +kernel⟩
private def c_n07w393 : PLift ((go 2 F_n07r264 (pp F_n07r264) (ps F_n07r264) 315 0 I_n07r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n263 : Ext F_n07r264 315 0 2 :=
  (runD V_n07r264.down c_n07w393.down (by decide) (by decide))

private def F_n07r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (313, 3)]
private def I_n07r265 : List (ℕ × ℕ) := [(0, 1), (3, 2412881537532), (2412881537534, 2412881537535), (2424472642305, 2424472642306), (2424472642308, 4837354179837), (4837354179839, 4837354179840)]
private def V_n07r265 : PLift (RootOK F_n07r265 I_n07r265 = true) := ⟨by decide +kernel⟩
private def c_n07w394 : PLift ((go 2 F_n07r265 (pp F_n07r265) (ps F_n07r265) 315 0 I_n07r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n264 : Ext F_n07r265 315 0 2 :=
  (runD V_n07r265.down c_n07w394.down (by decide) (by decide))

private def F_n07r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (313, 4)]
private def I_n07r266 : List (ℕ × ℕ) := [(0, 1), (3, 755231921405700), (755231921405702, 755231921405703), (758859937041465, 758859937041466), (758859937041468, 1514091858447165), (1514091858447167, 1514091858447168)]
private def V_n07r266 : PLift (RootOK F_n07r266 I_n07r266 = true) := ⟨by decide +kernel⟩
private def c_n07w395 : PLift ((go 2 F_n07r266 (pp F_n07r266) (ps F_n07r266) 315 0 I_n07r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n265 : Ext F_n07r266 315 0 2 :=
  (runD V_n07r266.down c_n07w395.down (by decide) (by decide))

private def c_n07w396 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 315 317 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (317, 1)]
private def I_n07r267 : List (ℕ × ℕ) := [(0, 1), (3, 24941256), (24941258, 24941259), (25063605, 25063606), (25063608, 50004861), (50004863, 50004864)]
private def V_n07r267 : PLift (RootOK F_n07r267 I_n07r267 = true) := ⟨by decide +kernel⟩
private def c_n07w397 : PLift ((go 2 F_n07r267 (pp F_n07r267) (ps F_n07r267) 319 0 I_n07r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n266 : Ext F_n07r267 319 0 2 :=
  (runD V_n07r267.down c_n07w397.down (by decide) (by decide))

private def F_n07r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (317, 2)]
private def I_n07r268 : List (ℕ × ℕ) := [(0, 1), (3, 7906536348), (7906536350, 7906536351), (7945162785, 7945162786), (7945162788, 15851699133), (15851699135, 15851699136)]
private def V_n07r268 : PLift (RootOK F_n07r268 I_n07r268 = true) := ⟨by decide +kernel⟩
private def c_n07w398 : PLift ((go 2 F_n07r268 (pp F_n07r268) (ps F_n07r268) 319 0 I_n07r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n267 : Ext F_n07r268 319 0 2 :=
  (runD V_n07r268.down c_n07w398.down (by decide) (by decide))

private def F_n07r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (317, 3)]
private def I_n07r269 : List (ℕ × ℕ) := [(0, 1), (3, 2506372180512), (2506372180514, 2506372180515), (2518616602845, 2518616602846), (2518616602848, 5024988783357), (5024988783359, 5024988783360)]
private def V_n07r269 : PLift (RootOK F_n07r269 I_n07r269 = true) := ⟨by decide +kernel⟩
private def c_n07w399 : PLift ((go 2 F_n07r269 (pp F_n07r269) (ps F_n07r269) 319 0 I_n07r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n268 : Ext F_n07r269 319 0 2 :=
  (runD V_n07r269.down c_n07w399.down (by decide) (by decide))

private def F_n07r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (317, 4)]
private def I_n07r270 : List (ℕ × ℕ) := [(0, 1), (3, 794519981380500), (794519981380502, 794519981380503), (798401463101865, 798401463101866), (798401463101868, 1592921444482365), (1592921444482367, 1592921444482368)]
private def V_n07r270 : PLift (RootOK F_n07r270 I_n07r270 = true) := ⟨by decide +kernel⟩
private def c_n07w400 : PLift ((go 2 F_n07r270 (pp F_n07r270) (ps F_n07r270) 319 0 I_n07r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n269 : Ext F_n07r270 319 0 2 :=
  (runD V_n07r270.down c_n07w400.down (by decide) (by decide))

private def c_n07w401 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 319 331 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (331, 1)]
private def I_n07r271 : List (ℕ × ℕ) := [(0, 1), (3, 26035818), (26035820, 26035821), (26170515, 26170516), (26170518, 52206333), (52206335, 52206336)]
private def V_n07r271 : PLift (RootOK F_n07r271 I_n07r271 = true) := ⟨by decide +kernel⟩
private def c_n07w402 : PLift ((go 2 F_n07r271 (pp F_n07r271) (ps F_n07r271) 333 0 I_n07r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n270 : Ext F_n07r271 333 0 2 :=
  (runD V_n07r271.down c_n07w402.down (by decide) (by decide))

private def F_n07r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (331, 2)]
private def I_n07r272 : List (ℕ × ℕ) := [(0, 1), (3, 8618013996), (8618013998, 8618013999), (8662440465, 8662440466), (8662440468, 17280454461), (17280454463, 17280454464)]
private def V_n07r272 : PLift (RootOK F_n07r272 I_n07r272 = true) := ⟨by decide +kernel⟩
private def c_n07w403 : PLift ((go 2 F_n07r272 (pp F_n07r272) (ps F_n07r272) 333 0 I_n07r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n271 : Ext F_n07r272 333 0 2 :=
  (runD V_n07r272.down c_n07w403.down (by decide) (by decide))

private def F_n07r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (331, 3)]
private def I_n07r273 : List (ℕ × ℕ) := [(0, 1), (3, 2852562790914), (2852562790916, 2852562790917), (2867267793915, 2867267793916), (2867267793918, 5719830584829), (5719830584831, 5719830584832)]
private def V_n07r273 : PLift (RootOK F_n07r273 I_n07r273 = true) := ⟨by decide +kernel⟩
private def c_n07w404 : PLift ((go 2 F_n07r273 (pp F_n07r273) (ps F_n07r273) 333 0 I_n07r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n272 : Ext F_n07r273 333 0 2 :=
  (runD V_n07r273.down c_n07w404.down (by decide) (by decide))

private def F_n07r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (331, 4)]
private def I_n07r274 : List (ℕ × ℕ) := [(0, 1), (3, 944198283950772), (944198283950774, 944198283950775), (949065639785865, 949065639785866), (949065639785868, 1893263923736637), (1893263923736639, 1893263923736640)]
private def V_n07r274 : PLift (RootOK F_n07r274 I_n07r274 = true) := ⟨by decide +kernel⟩
private def c_n07w405 : PLift ((go 2 F_n07r274 (pp F_n07r274) (ps F_n07r274) 333 0 I_n07r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n273 : Ext F_n07r274 333 0 2 :=
  (runD V_n07r274.down c_n07w405.down (by decide) (by decide))

private def c_n07w406 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 333 337 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (337, 1)]
private def I_n07r275 : List (ℕ × ℕ) := [(0, 1), (3, 26504916), (26504918, 26504919), (26644905, 26644906), (26644908, 53149821), (53149823, 53149824)]
private def V_n07r275 : PLift (RootOK F_n07r275 I_n07r275 = true) := ⟨by decide +kernel⟩
private def c_n07w407 : PLift ((go 2 F_n07r275 (pp F_n07r275) (ps F_n07r275) 339 0 I_n07r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n274 : Ext F_n07r275 339 0 2 :=
  (runD V_n07r275.down c_n07w407.down (by decide) (by decide))

private def F_n07r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (337, 2)]
private def I_n07r276 : List (ℕ × ℕ) := [(0, 1), (3, 8932314948), (8932314950, 8932314951), (8979332985, 8979332986), (8979332988, 17911647933), (17911647935, 17911647936)]
private def V_n07r276 : PLift (RootOK F_n07r276 I_n07r276 = true) := ⟨by decide +kernel⟩
private def c_n07w408 : PLift ((go 2 F_n07r276 (pp F_n07r276) (ps F_n07r276) 339 0 I_n07r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n275 : Ext F_n07r276 339 0 2 :=
  (runD V_n07r276.down c_n07w408.down (by decide) (by decide))

private def F_n07r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (337, 3)]
private def I_n07r277 : List (ℕ × ℕ) := [(0, 1), (3, 3010190295732), (3010190295734, 3010190295735), (3026035215945, 3026035215946), (3026035215948, 6036225511677), (6036225511679, 6036225511680)]
private def V_n07r277 : PLift (RootOK F_n07r277 I_n07r277 = true) := ⟨by decide +kernel⟩
private def c_n07w409 : PLift ((go 2 F_n07r277 (pp F_n07r277) (ps F_n07r277) 339 0 I_n07r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n276 : Ext F_n07r277 339 0 2 :=
  (runD V_n07r277.down c_n07w409.down (by decide) (by decide))

private def F_n07r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (337, 4)]
private def I_n07r278 : List (ℕ × ℕ) := [(0, 1), (3, 1014434129819940), (1014434129819942, 1014434129819943), (1019773867773465, 1019773867773466), (1019773867773468, 2034207997593405), (2034207997593407, 2034207997593408)]
private def V_n07r278 : PLift (RootOK F_n07r278 I_n07r278 = true) := ⟨by decide +kernel⟩
private def c_n07w410 : PLift ((go 2 F_n07r278 (pp F_n07r278) (ps F_n07r278) 339 0 I_n07r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n277 : Ext F_n07r278 339 0 2 :=
  (runD V_n07r278.down c_n07w410.down (by decide) (by decide))

private def c_n07w411 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 339 347 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (347, 1)]
private def I_n07r279 : List (ℕ × ℕ) := [(0, 1), (3, 27286746), (27286748, 27286749), (27435555, 27435556), (27435558, 54722301), (54722303, 54722304)]
private def V_n07r279 : PLift (RootOK F_n07r279 I_n07r279 = true) := ⟨by decide +kernel⟩
private def c_n07w412 : PLift ((go 2 F_n07r279 (pp F_n07r279) (ps F_n07r279) 349 0 I_n07r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n278 : Ext F_n07r279 349 0 2 :=
  (runD V_n07r279.down c_n07w412.down (by decide) (by decide))

private def F_n07r280 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (347, 2)]
private def I_n07r280 : List (ℕ × ℕ) := [(0, 1), (3, 9468659148), (9468659150, 9468659151), (9520137585, 9520137586), (9520137588, 18988796733), (18988796735, 18988796736)]
private def V_n07r280 : PLift (RootOK F_n07r280 I_n07r280 = true) := ⟨by decide +kernel⟩
private def c_n07w413 : PLift ((go 2 F_n07r280 (pp F_n07r280) (ps F_n07r280) 349 0 I_n07r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n279 : Ext F_n07r280 349 0 2 :=
  (runD V_n07r280.down c_n07w413.down (by decide) (by decide))

private def F_n07r281 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (347, 3)]
private def I_n07r281 : List (ℕ × ℕ) := [(0, 1), (3, 3285624882642), (3285624882644, 3285624882645), (3303487741995, 3303487741996), (3303487741998, 6589112624637), (6589112624639, 6589112624640)]
private def V_n07r281 : PLift (RootOK F_n07r281 I_n07r281 = true) := ⟨by decide +kernel⟩
private def c_n07w414 : PLift ((go 2 F_n07r281 (pp F_n07r281) (ps F_n07r281) 349 0 I_n07r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n280 : Ext F_n07r281 349 0 2 :=
  (runD V_n07r281.down c_n07w414.down (by decide) (by decide))

private def F_n07r282 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (347, 4)]
private def I_n07r282 : List (ℕ × ℕ) := [(0, 1), (3, 1140111834435060), (1140111834435062, 1140111834435063), (1146310246472265, 1146310246472266), (1146310246472268, 2286422080907325), (2286422080907327, 2286422080907328)]
private def V_n07r282 : PLift (RootOK F_n07r282 I_n07r282 = true) := ⟨by decide +kernel⟩
private def c_n07w415 : PLift ((go 2 F_n07r282 (pp F_n07r282) (ps F_n07r282) 349 0 I_n07r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n281 : Ext F_n07r282 349 0 2 :=
  (runD V_n07r282.down c_n07w415.down (by decide) (by decide))

private def F_n07r283 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (349, 1)]
private def I_n07r283 : List (ℕ × ℕ) := [(0, 1), (3, 27443112), (27443114, 27443115), (27593685, 27593686), (27593688, 55036797), (55036799, 55036800)]
private def V_n07r283 : PLift (RootOK F_n07r283 I_n07r283 = true) := ⟨by decide +kernel⟩
private def c_n07w416 : PLift ((go 2 F_n07r283 (pp F_n07r283) (ps F_n07r283) 351 0 I_n07r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n282 : Ext F_n07r283 351 0 2 :=
  (runD V_n07r283.down c_n07w416.down (by decide) (by decide))

private def F_n07r284 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (349, 2)]
private def I_n07r284 : List (ℕ × ℕ) := [(0, 1), (3, 9577804380), (9577804382, 9577804383), (9630196065, 9630196066), (9630196068, 19208000445), (19208000447, 19208000448)]
private def V_n07r284 : PLift (RootOK F_n07r284 I_n07r284 = true) := ⟨by decide +kernel⟩
private def c_n07w417 : PLift ((go 2 F_n07r284 (pp F_n07r284) (ps F_n07r284) 351 0 I_n07r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n283 : Ext F_n07r284 351 0 2 :=
  (runD V_n07r284.down c_n07w417.down (by decide) (by decide))

private def F_n07r285 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (349, 3)]
private def I_n07r285 : List (ℕ × ℕ) := [(0, 1), (3, 3342653886912), (3342653886914, 3342653886915), (3360938426685, 3360938426686), (3360938426688, 6703592313597), (6703592313599, 6703592313600)]
private def V_n07r285 : PLift (RootOK F_n07r285 I_n07r285 = true) := ⟨by decide +kernel⟩
private def c_n07w418 : PLift ((go 2 F_n07r285 (pp F_n07r285) (ps F_n07r285) 351 0 I_n07r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n284 : Ext F_n07r285 351 0 2 :=
  (runD V_n07r285.down c_n07w418.down (by decide) (by decide))

private def F_n07r286 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (349, 4)]
private def I_n07r286 : List (ℕ × ℕ) := [(0, 1), (3, 1166586206690580), (1166586206690582, 1166586206690583), (1172967510913065, 1172967510913066), (1172967510913068, 2339553717603645), (2339553717603647, 2339553717603648)]
private def V_n07r286 : PLift (RootOK F_n07r286 I_n07r286 = true) := ⟨by decide +kernel⟩
private def c_n07w419 : PLift ((go 2 F_n07r286 (pp F_n07r286) (ps F_n07r286) 351 0 I_n07r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n285 : Ext F_n07r286 351 0 2 :=
  (runD V_n07r286.down c_n07w419.down (by decide) (by decide))

private def c_n07w420 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 351 353 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r287 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (353, 1)]
private def I_n07r287 : List (ℕ × ℕ) := [(0, 1), (3, 27755844), (27755846, 27755847), (27909945, 27909946), (27909948, 55665789), (55665791, 55665792)]
private def V_n07r287 : PLift (RootOK F_n07r287 I_n07r287 = true) := ⟨by decide +kernel⟩
private def c_n07w421 : PLift ((go 2 F_n07r287 (pp F_n07r287) (ps F_n07r287) 355 0 I_n07r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n286 : Ext F_n07r287 355 0 2 :=
  (runD V_n07r287.down c_n07w421.down (by decide) (by decide))

private def F_n07r288 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (353, 2)]
private def I_n07r288 : List (ℕ × ℕ) := [(0, 1), (3, 9797971236), (9797971238, 9797971239), (9852210585, 9852210586), (9852210588, 19650181821), (19650181823, 19650181824)]
private def V_n07r288 : PLift (RootOK F_n07r288 I_n07r288 = true) := ⟨by decide +kernel⟩
private def c_n07w422 : PLift ((go 2 F_n07r288 (pp F_n07r288) (ps F_n07r288) 355 0 I_n07r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n287 : Ext F_n07r288 355 0 2 :=
  (runD V_n07r288.down c_n07w422.down (by decide) (by decide))

private def F_n07r289 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (353, 3)]
private def I_n07r289 : List (ℕ × ℕ) := [(0, 1), (3, 3458684004612), (3458684004614, 3458684004615), (3477830336505, 3477830336506), (3477830336508, 6936514341117), (6936514341119, 6936514341120)]
private def V_n07r289 : PLift (RootOK F_n07r289 I_n07r289 = true) := ⟨by decide +kernel⟩
private def c_n07w423 : PLift ((go 2 F_n07r289 (pp F_n07r289) (ps F_n07r289) 355 0 I_n07r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n288 : Ext F_n07r289 355 0 2 :=
  (runD V_n07r289.down c_n07w423.down (by decide) (by decide))

private def F_n07r290 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (353, 4)]
private def I_n07r290 : List (ℕ × ℕ) := [(0, 1), (3, 1220915453786340), (1220915453786342, 1220915453786343), (1227674108786265, 1227674108786266), (1227674108786268, 2448589562572605), (2448589562572607, 2448589562572608)]
private def V_n07r290 : PLift (RootOK F_n07r290 I_n07r290 = true) := ⟨by decide +kernel⟩
private def c_n07w424 : PLift ((go 2 F_n07r290 (pp F_n07r290) (ps F_n07r290) 355 0 I_n07r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n289 : Ext F_n07r290 355 0 2 :=
  (runD V_n07r290.down c_n07w424.down (by decide) (by decide))

private def c_n07w425 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 355 359 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r291 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (359, 1)]
private def I_n07r291 : List (ℕ × ℕ) := [(0, 1), (3, 28224942), (28224944, 28224945), (28384335, 28384336), (28384338, 56609277), (56609279, 56609280)]
private def V_n07r291 : PLift (RootOK F_n07r291 I_n07r291 = true) := ⟨by decide +kernel⟩
private def c_n07w426 : PLift ((go 2 F_n07r291 (pp F_n07r291) (ps F_n07r291) 361 0 I_n07r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n290 : Ext F_n07r291 361 0 2 :=
  (runD V_n07r291.down c_n07w426.down (by decide) (by decide))

private def F_n07r292 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (359, 2)]
private def I_n07r292 : List (ℕ × ℕ) := [(0, 1), (3, 10132912500), (10132912502, 10132912503), (10189976265, 10189976266), (10189976268, 20322888765), (20322888767, 20322888768)]
private def V_n07r292 : PLift (RootOK F_n07r292 I_n07r292 = true) := ⟨by decide +kernel⟩
private def c_n07w427 : PLift ((go 2 F_n07r292 (pp F_n07r292) (ps F_n07r292) 361 0 I_n07r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n291 : Ext F_n07r292 361 0 2 :=
  (runD V_n07r292.down c_n07w427.down (by decide) (by decide))

private def F_n07r293 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (359, 3)]
private def I_n07r293 : List (ℕ × ℕ) := [(0, 1), (3, 3637715745822), (3637715745824, 3637715745825), (3658201479135, 3658201479136), (3658201479138, 7295917224957), (7295917224959, 7295917224960)]
private def V_n07r293 : PLift (RootOK F_n07r293 I_n07r293 = true) := ⟨by decide +kernel⟩
private def c_n07w428 : PLift ((go 2 F_n07r293 (pp F_n07r293) (ps F_n07r293) 361 0 I_n07r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n292 : Ext F_n07r293 361 0 2 :=
  (runD V_n07r293.down c_n07w428.down (by decide) (by decide))

private def F_n07r294 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (359, 4)]
private def I_n07r294 : List (ℕ × ℕ) := [(0, 1), (3, 1305939952908420), (1305939952908422, 1305939952908423), (1313294331009465, 1313294331009466), (1313294331009468, 2619234283917885), (2619234283917887, 2619234283917888)]
private def V_n07r294 : PLift (RootOK F_n07r294 I_n07r294 = true) := ⟨by decide +kernel⟩
private def c_n07w429 : PLift ((go 2 F_n07r294 (pp F_n07r294) (ps F_n07r294) 361 0 I_n07r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n293 : Ext F_n07r294 361 0 2 :=
  (runD V_n07r294.down c_n07w429.down (by decide) (by decide))

private def c_n07w430 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 361 367 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r295 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (367, 1)]
private def I_n07r295 : List (ℕ × ℕ) := [(0, 1), (3, 28850406), (28850408, 28850409), (29016855, 29016856), (29016858, 57867261), (57867263, 57867264)]
private def V_n07r295 : PLift (RootOK F_n07r295 I_n07r295 = true) := ⟨by decide +kernel⟩
private def c_n07w431 : PLift ((go 2 F_n07r295 (pp F_n07r295) (ps F_n07r295) 369 0 I_n07r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n294 : Ext F_n07r295 369 0 2 :=
  (runD V_n07r295.down c_n07w431.down (by decide) (by decide))

private def F_n07r296 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (367, 2)]
private def I_n07r296 : List (ℕ × ℕ) := [(0, 1), (3, 10588257348), (10588257350, 10588257351), (10649185785, 10649185786), (10649185788, 21237443133), (21237443135, 21237443136)]
private def V_n07r296 : PLift (RootOK F_n07r296 I_n07r296 = true) := ⟨by decide +kernel⟩
private def c_n07w432 : PLift ((go 2 F_n07r296 (pp F_n07r296) (ps F_n07r296) 369 0 I_n07r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n295 : Ext F_n07r296 369 0 2 :=
  (runD V_n07r296.down c_n07w432.down (by decide) (by decide))

private def F_n07r297 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (367, 3)]
private def I_n07r297 : List (ℕ × ℕ) := [(0, 1), (3, 3885890605062), (3885890605064, 3885890605065), (3908251183095, 3908251183096), (3908251183098, 7794141788157), (7794141788159, 7794141788160)]
private def V_n07r297 : PLift (RootOK F_n07r297 I_n07r297 = true) := ⟨by decide +kernel⟩
private def c_n07w433 : PLift ((go 2 F_n07r297 (pp F_n07r297) (ps F_n07r297) 369 0 I_n07r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n296 : Ext F_n07r297 369 0 2 :=
  (runD V_n07r297.down c_n07w433.down (by decide) (by decide))

private def F_n07r298 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (367, 4)]
private def I_n07r298 : List (ℕ × ℕ) := [(0, 1), (3, 1426121852216100), (1426121852216102, 1426121852216103), (1434328184195865, 1434328184195866), (1434328184195868, 2860450036411965), (2860450036411967, 2860450036411968)]
private def V_n07r298 : PLift (RootOK F_n07r298 I_n07r298 = true) := ⟨by decide +kernel⟩
private def c_n07w434 : PLift ((go 2 F_n07r298 (pp F_n07r298) (ps F_n07r298) 369 0 I_n07r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n297 : Ext F_n07r298 369 0 2 :=
  (runD V_n07r298.down c_n07w434.down (by decide) (by decide))

private def c_n07w435 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 369 373 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r299 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (373, 1)]
private def I_n07r299 : List (ℕ × ℕ) := [(0, 1), (3, 29319504), (29319506, 29319507), (29491245, 29491246), (29491248, 58810749), (58810751, 58810752)]
private def V_n07r299 : PLift (RootOK F_n07r299 I_n07r299 = true) := ⟨by decide +kernel⟩
private def c_n07w436 : PLift ((go 2 F_n07r299 (pp F_n07r299) (ps F_n07r299) 375 0 I_n07r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n298 : Ext F_n07r299 375 0 2 :=
  (runD V_n07r299.down c_n07w436.down (by decide) (by decide))

private def F_n07r300 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (373, 2)]
private def I_n07r300 : List (ℕ × ℕ) := [(0, 1), (3, 10936333356), (10936333358, 10936333359), (11000234385, 11000234386), (11000234388, 21936567741), (21936567743, 21936567744)]
private def V_n07r300 : PLift (RootOK F_n07r300 I_n07r300 = true) := ⟨by decide +kernel⟩
private def c_n07w437 : PLift ((go 2 F_n07r300 (pp F_n07r300) (ps F_n07r300) 375 0 I_n07r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n299 : Ext F_n07r300 375 0 2 :=
  (runD V_n07r300.down c_n07w437.down (by decide) (by decide))

private def F_n07r301 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (373, 3)]
private def I_n07r301 : List (ℕ × ℕ) := [(0, 1), (3, 4079252500152), (4079252500154, 4079252500155), (4103087425605, 4103087425606), (4103087425608, 8182339925757), (8182339925759, 8182339925760)]
private def V_n07r301 : PLift (RootOK F_n07r301 I_n07r301 = true) := ⟨by decide +kernel⟩
private def c_n07w438 : PLift ((go 2 F_n07r301 (pp F_n07r301) (ps F_n07r301) 375 0 I_n07r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n300 : Ext F_n07r301 375 0 2 :=
  (runD V_n07r301.down c_n07w438.down (by decide) (by decide))

private def F_n07r302 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (373, 4)]
private def I_n07r302 : List (ℕ × ℕ) := [(0, 1), (3, 1521561182715060), (1521561182715062, 1521561182715063), (1530451609750665, 1530451609750666), (1530451609750668, 3052012792465725), (3052012792465727, 3052012792465728)]
private def V_n07r302 : PLift (RootOK F_n07r302 I_n07r302 = true) := ⟨by decide +kernel⟩
private def c_n07w439 : PLift ((go 2 F_n07r302 (pp F_n07r302) (ps F_n07r302) 375 0 I_n07r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n301 : Ext F_n07r302 375 0 2 :=
  (runD V_n07r302.down c_n07w439.down (by decide) (by decide))

private def c_n07w440 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 375 379 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r303 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (379, 1)]
private def I_n07r303 : List (ℕ × ℕ) := [(0, 1), (3, 29788602), (29788604, 29788605), (29965635, 29965636), (29965638, 59754237), (59754239, 59754240)]
private def V_n07r303 : PLift (RootOK F_n07r303 I_n07r303 = true) := ⟨by decide +kernel⟩
private def c_n07w441 : PLift ((go 2 F_n07r303 (pp F_n07r303) (ps F_n07r303) 381 0 I_n07r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n302 : Ext F_n07r303 381 0 2 :=
  (runD V_n07r303.down c_n07w441.down (by decide) (by decide))

private def F_n07r304 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (379, 2)]
private def I_n07r304 : List (ℕ × ℕ) := [(0, 1), (3, 11290038540), (11290038542, 11290038543), (11356975665, 11356975666), (11356975668, 22647014205), (22647014207, 22647014208)]
private def V_n07r304 : PLift (RootOK F_n07r304 I_n07r304 = true) := ⟨by decide +kernel⟩
private def c_n07w442 : PLift ((go 2 F_n07r304 (pp F_n07r304) (ps F_n07r304) 381 0 I_n07r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n303 : Ext F_n07r304 381 0 2 :=
  (runD V_n07r304.down c_n07w442.down (by decide) (by decide))

private def F_n07r305 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (379, 3)]
private def I_n07r305 : List (ℕ × ℕ) := [(0, 1), (3, 4278924765042), (4278924765044, 4278924765045), (4304293777035, 4304293777036), (4304293777038, 8583218542077), (8583218542079, 8583218542080)]
private def V_n07r305 : PLift (RootOK F_n07r305 I_n07r305 = true) := ⟨by decide +kernel⟩
private def c_n07w443 : PLift ((go 2 F_n07r305 (pp F_n07r305) (ps F_n07r305) 381 0 I_n07r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n304 : Ext F_n07r305 381 0 2 :=
  (runD V_n07r305.down c_n07w443.down (by decide) (by decide))

private def F_n07r306 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (379, 4)]
private def I_n07r306 : List (ℕ × ℕ) := [(0, 1), (3, 1621712486109300), (1621712486109302, 1621712486109303), (1631327341496265, 1631327341496266), (1631327341496268, 3253039827605565), (3253039827605567, 3253039827605568)]
private def V_n07r306 : PLift (RootOK F_n07r306 I_n07r306 = true) := ⟨by decide +kernel⟩
private def c_n07w444 : PLift ((go 2 F_n07r306 (pp F_n07r306) (ps F_n07r306) 381 0 I_n07r306 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n305 : Ext F_n07r306 381 0 2 :=
  (runD V_n07r306.down c_n07w444.down (by decide) (by decide))

private def c_n07w445 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 381 383 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r307 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (383, 1)]
private def I_n07r307 : List (ℕ × ℕ) := [(0, 1), (3, 30101334), (30101336, 30101337), (30281895, 30281896), (30281898, 60383229), (60383231, 60383232)]
private def V_n07r307 : PLift (RootOK F_n07r307 I_n07r307 = true) := ⟨by decide +kernel⟩
private def c_n07w446 : PLift ((go 2 F_n07r307 (pp F_n07r307) (ps F_n07r307) 385 0 I_n07r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n306 : Ext F_n07r307 385 0 2 :=
  (runD V_n07r307.down c_n07w446.down (by decide) (by decide))

private def F_n07r308 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (383, 2)]
private def I_n07r308 : List (ℕ × ℕ) := [(0, 1), (3, 11528969316), (11528969318, 11528969319), (11597965785, 11597965786), (11597965788, 23126935101), (23126935103, 23126935104)]
private def V_n07r308 : PLift (RootOK F_n07r308 I_n07r308 = true) := ⟨by decide +kernel⟩
private def c_n07w447 : PLift ((go 2 F_n07r308 (pp F_n07r308) (ps F_n07r308) 385 0 I_n07r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n307 : Ext F_n07r308 385 0 2 :=
  (runD V_n07r308.down c_n07w447.down (by decide) (by decide))

private def F_n07r309 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (383, 3)]
private def I_n07r309 : List (ℕ × ℕ) := [(0, 1), (3, 4415595406422), (4415595406424, 4415595406425), (4442020895655, 4442020895656), (4442020895658, 8857616302077), (8857616302079, 8857616302080)]
private def V_n07r309 : PLift (RootOK F_n07r309 I_n07r309 = true) := ⟨by decide +kernel⟩
private def c_n07w448 : PLift ((go 2 F_n07r309 (pp F_n07r309) (ps F_n07r309) 385 0 I_n07r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n308 : Ext F_n07r309 385 0 2 :=
  (runD V_n07r309.down c_n07w448.down (by decide) (by decide))

private def F_n07r310 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (383, 4)]
private def I_n07r310 : List (ℕ × ℕ) := [(0, 1), (3, 1691173040818020), (1691173040818022, 1691173040818023), (1701294003035865, 1701294003035866), (1701294003035868, 3392467043853885), (3392467043853887, 3392467043853888)]
private def V_n07r310 : PLift (RootOK F_n07r310 I_n07r310 = true) := ⟨by decide +kernel⟩
private def c_n07w449 : PLift ((go 2 F_n07r310 (pp F_n07r310) (ps F_n07r310) 385 0 I_n07r310 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n309 : Ext F_n07r310 385 0 2 :=
  (runD V_n07r310.down c_n07w449.down (by decide) (by decide))

private def c_n07w450 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 385 389 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r311 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (389, 1)]
private def I_n07r311 : List (ℕ × ℕ) := [(0, 1), (3, 30570432), (30570434, 30570435), (30756285, 30756286), (30756288, 61326717), (61326719, 61326720)]
private def V_n07r311 : PLift (RootOK F_n07r311 I_n07r311 = true) := ⟨by decide +kernel⟩
private def c_n07w451 : PLift ((go 2 F_n07r311 (pp F_n07r311) (ps F_n07r311) 391 0 I_n07r311 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n310 : Ext F_n07r311 391 0 2 :=
  (runD V_n07r311.down c_n07w451.down (by decide) (by decide))

private def F_n07r312 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (389, 2)]
private def I_n07r312 : List (ℕ × ℕ) := [(0, 1), (3, 11892056460), (11892056462, 11892056463), (11964194865, 11964194866), (11964194868, 23856251325), (23856251327, 23856251328)]
private def V_n07r312 : PLift (RootOK F_n07r312 I_n07r312 = true) := ⟨by decide +kernel⟩
private def c_n07w452 : PLift ((go 2 F_n07r312 (pp F_n07r312) (ps F_n07r312) 391 0 I_n07r312 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n311 : Ext F_n07r312 391 0 2 :=
  (runD V_n07r312.down c_n07w452.down (by decide) (by decide))

private def F_n07r313 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (389, 3)]
private def I_n07r313 : List (ℕ × ℕ) := [(0, 1), (3, 4626010121352), (4626010121354, 4626010121355), (4654071802485, 4654071802486), (4654071802488, 9280081923837), (9280081923839, 9280081923840)]
private def V_n07r313 : PLift (RootOK F_n07r313 I_n07r313 = true) := ⟨by decide +kernel⟩
private def c_n07w453 : PLift ((go 2 F_n07r313 (pp F_n07r313) (ps F_n07r313) 391 0 I_n07r313 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n312 : Ext F_n07r313 391 0 2 :=
  (runD V_n07r313.down c_n07w453.down (by decide) (by decide))

private def F_n07r314 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (389, 4)]
private def I_n07r314 : List (ℕ × ℕ) := [(0, 1), (3, 1799517937364340), (1799517937364342, 1799517937364343), (1810433931166665, 1810433931166666), (1810433931166668, 3609951868531005), (3609951868531007, 3609951868531008)]
private def V_n07r314 : PLift (RootOK F_n07r314 I_n07r314 = true) := ⟨by decide +kernel⟩
private def c_n07w454 : PLift ((go 2 F_n07r314 (pp F_n07r314) (ps F_n07r314) 391 0 I_n07r314 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n313 : Ext F_n07r314 391 0 2 :=
  (runD V_n07r314.down c_n07w454.down (by decide) (by decide))

private def c_n07w455 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 391 397 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r315 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (397, 1)]
private def I_n07r315 : List (ℕ × ℕ) := [(0, 1), (3, 31195896), (31195898, 31195899), (31388805, 31388806), (31388808, 62584701), (62584703, 62584704)]
private def V_n07r315 : PLift (RootOK F_n07r315 I_n07r315 = true) := ⟨by decide +kernel⟩
private def c_n07w456 : PLift ((go 2 F_n07r315 (pp F_n07r315) (ps F_n07r315) 399 0 I_n07r315 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n314 : Ext F_n07r315 399 0 2 :=
  (runD V_n07r315.down c_n07w456.down (by decide) (by decide))

private def F_n07r316 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (397, 2)]
private def I_n07r316 : List (ℕ × ℕ) := [(0, 1), (3, 12384929148), (12384929150, 12384929151), (12461355585, 12461355586), (12461355588, 24846284733), (24846284735, 24846284736)]
private def V_n07r316 : PLift (RootOK F_n07r316 I_n07r316 = true) := ⟨by decide +kernel⟩
private def c_n07w457 : PLift ((go 2 F_n07r316 (pp F_n07r316) (ps F_n07r316) 399 0 I_n07r316 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n315 : Ext F_n07r316 399 0 2 :=
  (runD V_n07r316.down c_n07w457.down (by decide) (by decide))

private def F_n07r317 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (397, 3)]
private def I_n07r317 : List (ℕ × ℕ) := [(0, 1), (3, 4916817030192), (4916817030194, 4916817030195), (4947158167245, 4947158167246), (4947158167248, 9863975197437), (9863975197439, 9863975197440)]
private def V_n07r317 : PLift (RootOK F_n07r317 I_n07r317 = true) := ⟨by decide +kernel⟩
private def c_n07w458 : PLift ((go 2 F_n07r317 (pp F_n07r317) (ps F_n07r317) 399 0 I_n07r317 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n316 : Ext F_n07r317 399 0 2 :=
  (runD V_n07r317.down c_n07w458.down (by decide) (by decide))

private def F_n07r318 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (397, 4)]
private def I_n07r318 : List (ℕ × ℕ) := [(0, 1), (3, 1951976361144660), (1951976361144662, 1951976361144663), (1964021792396265, 1964021792396266), (1964021792396268, 3915998153540925), (3915998153540927, 3915998153540928)]
private def V_n07r318 : PLift (RootOK F_n07r318 I_n07r318 = true) := ⟨by decide +kernel⟩
private def c_n07w459 : PLift ((go 2 F_n07r318 (pp F_n07r318) (ps F_n07r318) 399 0 I_n07r318 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n317 : Ext F_n07r318 399 0 2 :=
  (runD V_n07r318.down c_n07w459.down (by decide) (by decide))

private def c_n07w460 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 399 401 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r319 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (401, 1)]
private def I_n07r319 : List (ℕ × ℕ) := [(0, 1), (3, 31508628), (31508630, 31508631), (31705065, 31705066), (31705068, 63213693), (63213695, 63213696)]
private def V_n07r319 : PLift (RootOK F_n07r319 I_n07r319 = true) := ⟨by decide +kernel⟩
private def c_n07w461 : PLift ((go 2 F_n07r319 (pp F_n07r319) (ps F_n07r319) 403 0 I_n07r319 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n318 : Ext F_n07r319 403 0 2 :=
  (runD V_n07r319.down c_n07w461.down (by decide) (by decide))

private def F_n07r320 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (401, 2)]
private def I_n07r320 : List (ℕ × ℕ) := [(0, 1), (3, 12635118276), (12635118278, 12635118279), (12713731065, 12713731066), (12713731068, 25348849341), (25348849343, 25348849344)]
private def V_n07r320 : PLift (RootOK F_n07r320 I_n07r320 = true) := ⟨by decide +kernel⟩
private def c_n07w462 : PLift ((go 2 F_n07r320 (pp F_n07r320) (ps F_n07r320) 403 0 I_n07r320 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n319 : Ext F_n07r320 403 0 2 :=
  (runD V_n07r320.down c_n07w462.down (by decide) (by decide))

private def F_n07r321 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (401, 3)]
private def I_n07r321 : List (ℕ × ℕ) := [(0, 1), (3, 5066682587124), (5066682587126, 5066682587127), (5098206157065, 5098206157066), (5098206157068, 10164888744189), (10164888744191, 10164888744192)]
private def V_n07r321 : PLift (RootOK F_n07r321 I_n07r321 = true) := ⟨by decide +kernel⟩
private def c_n07w463 : PLift ((go 2 F_n07r321 (pp F_n07r321) (ps F_n07r321) 403 0 I_n07r321 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n320 : Ext F_n07r321 403 0 2 :=
  (runD V_n07r321.down c_n07w463.down (by decide) (by decide))

private def F_n07r322 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (401, 4)]
private def I_n07r322 : List (ℕ × ℕ) := [(0, 1), (3, 2031739717595172), (2031739717595174, 2031739717595175), (2044380668983065, 2044380668983066), (2044380668983068, 4076120386578237), (4076120386578239, 4076120386578240)]
private def V_n07r322 : PLift (RootOK F_n07r322 I_n07r322 = true) := ⟨by decide +kernel⟩
private def c_n07w464 : PLift ((go 2 F_n07r322 (pp F_n07r322) (ps F_n07r322) 403 0 I_n07r322 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n321 : Ext F_n07r322 403 0 2 :=
  (runD V_n07r322.down c_n07w464.down (by decide) (by decide))

private def c_n07w465 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 403 409 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r323 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (409, 1)]
private def I_n07r323 : List (ℕ × ℕ) := [(0, 1), (3, 32134092), (32134094, 32134095), (32337585, 32337586), (32337588, 64471677), (64471679, 64471680)]
private def V_n07r323 : PLift (RootOK F_n07r323 I_n07r323 = true) := ⟨by decide +kernel⟩
private def c_n07w466 : PLift ((go 2 F_n07r323 (pp F_n07r323) (ps F_n07r323) 411 0 I_n07r323 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n322 : Ext F_n07r323 411 0 2 :=
  (runD V_n07r323.down c_n07w466.down (by decide) (by decide))

private def F_n07r324 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (409, 2)]
private def I_n07r324 : List (ℕ × ℕ) := [(0, 1), (3, 13143002100), (13143002102, 13143002103), (13226072265, 13226072266), (13226072268, 26369074365), (26369074367, 26369074368)]
private def V_n07r324 : PLift (RootOK F_n07r324 I_n07r324 = true) := ⟨by decide +kernel⟩
private def c_n07w467 : PLift ((go 2 F_n07r324 (pp F_n07r324) (ps F_n07r324) 411 0 I_n07r324 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n323 : Ext F_n07r324 411 0 2 :=
  (runD V_n07r324.down c_n07w467.down (by decide) (by decide))

private def F_n07r325 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (409, 3)]
private def I_n07r325 : List (ℕ × ℕ) := [(0, 1), (3, 5375488017372), (5375488017374, 5375488017375), (5409463556385, 5409463556386), (5409463556388, 10784951573757), (10784951573759, 10784951573760)]
private def V_n07r325 : PLift (RootOK F_n07r325 I_n07r325 = true) := ⟨by decide +kernel⟩
private def c_n07w468 : PLift ((go 2 F_n07r325 (pp F_n07r325) (ps F_n07r325) 411 0 I_n07r325 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n324 : Ext F_n07r325 411 0 2 :=
  (runD V_n07r325.down c_n07w468.down (by decide) (by decide))

private def F_n07r326 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (409, 4)]
private def I_n07r326 : List (ℕ × ℕ) := [(0, 1), (3, 2198574599263620), (2198574599263622, 2198574599263623), (2212470594561465, 2212470594561466), (2212470594561468, 4411045193825085), (4411045193825087, 4411045193825088)]
private def V_n07r326 : PLift (RootOK F_n07r326 I_n07r326 = true) := ⟨by decide +kernel⟩
private def c_n07w469 : PLift ((go 2 F_n07r326 (pp F_n07r326) (ps F_n07r326) 411 0 I_n07r326 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n325 : Ext F_n07r326 411 0 2 :=
  (runD V_n07r326.down c_n07w469.down (by decide) (by decide))

private def c_n07w470 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 411 419 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r327 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (419, 1)]
private def I_n07r327 : List (ℕ × ℕ) := [(0, 1), (3, 32915922), (32915924, 32915925), (33128235, 33128236), (33128238, 66044157), (66044159, 66044160)]
private def V_n07r327 : PLift (RootOK F_n07r327 I_n07r327 = true) := ⟨by decide +kernel⟩
private def c_n07w471 : PLift ((go 2 F_n07r327 (pp F_n07r327) (ps F_n07r327) 421 0 I_n07r327 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n326 : Ext F_n07r327 421 0 2 :=
  (runD V_n07r327.down c_n07w471.down (by decide) (by decide))

private def F_n07r328 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (419, 2)]
private def I_n07r328 : List (ℕ × ℕ) := [(0, 1), (3, 13791929820), (13791929822, 13791929823), (13880730465, 13880730466), (13880730468, 27672660285), (27672660287, 27672660288)]
private def V_n07r328 : PLift (RootOK F_n07r328 I_n07r328 = true) := ⟨by decide +kernel⟩
private def c_n07w472 : PLift ((go 2 F_n07r328 (pp F_n07r328) (ps F_n07r328) 421 0 I_n07r328 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n327 : Ext F_n07r328 421 0 2 :=
  (runD V_n07r328.down c_n07w472.down (by decide) (by decide))

private def F_n07r329 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (419, 3)]
private def I_n07r329 : List (ℕ × ℕ) := [(0, 1), (3, 5778818753082), (5778818753084, 5778818753085), (5816026064835, 5816026064836), (5816026064838, 11594844817917), (11594844817919, 11594844817920)]
private def V_n07r329 : PLift (RootOK F_n07r329 I_n07r329 = true) := ⟨by decide +kernel⟩
private def c_n07w473 : PLift ((go 2 F_n07r329 (pp F_n07r329) (ps F_n07r329) 421 0 I_n07r329 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n328 : Ext F_n07r329 421 0 2 :=
  (runD V_n07r329.down c_n07w473.down (by decide) (by decide))

private def F_n07r330 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (419, 4)]
private def I_n07r330 : List (ℕ × ℕ) := [(0, 1), (3, 2421325057699860), (2421325057699862, 2421325057699863), (2436914921165865, 2436914921165866), (2436914921165868, 4858239978865725), (4858239978865727, 4858239978865728)]
private def V_n07r330 : PLift (RootOK F_n07r330 I_n07r330 = true) := ⟨by decide +kernel⟩
private def c_n07w474 : PLift ((go 2 F_n07r330 (pp F_n07r330) (ps F_n07r330) 421 0 I_n07r330 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n329 : Ext F_n07r330 421 0 2 :=
  (runD V_n07r330.down c_n07w474.down (by decide) (by decide))

private def F_n07r331 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (421, 1)]
private def I_n07r331 : List (ℕ × ℕ) := [(0, 1), (3, 33072288), (33072290, 33072291), (33286365, 33286366), (33286368, 66358653), (66358655, 66358656)]
private def V_n07r331 : PLift (RootOK F_n07r331 I_n07r331 = true) := ⟨by decide +kernel⟩
private def c_n07w475 : PLift ((go 2 F_n07r331 (pp F_n07r331) (ps F_n07r331) 423 0 I_n07r331 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n330 : Ext F_n07r331 423 0 2 :=
  (runD V_n07r331.down c_n07w475.down (by decide) (by decide))

private def F_n07r332 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (421, 2)]
private def I_n07r332 : List (ℕ × ℕ) := [(0, 1), (3, 13923591756), (13923591758, 13923591759), (14013559665, 14013559666), (14013559668, 27937151421), (27937151423, 27937151424)]
private def V_n07r332 : PLift (RootOK F_n07r332 I_n07r332 = true) := ⟨by decide +kernel⟩
private def c_n07w476 : PLift ((go 2 F_n07r332 (pp F_n07r332) (ps F_n07r332) 423 0 I_n07r332 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n331 : Ext F_n07r332 423 0 2 :=
  (runD V_n07r332.down c_n07w476.down (by decide) (by decide))

private def F_n07r333 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (421, 3)]
private def I_n07r333 : List (ℕ × ℕ) := [(0, 1), (3, 5861832287784), (5861832287786, 5861832287787), (5899708618965, 5899708618966), (5899708618968, 11761540906749), (11761540906751, 11761540906752)]
private def V_n07r333 : PLift (RootOK F_n07r333 I_n07r333 = true) := ⟨by decide +kernel⟩
private def c_n07w477 : PLift ((go 2 F_n07r333 (pp F_n07r333) (ps F_n07r333) 423 0 I_n07r333 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n332 : Ext F_n07r333 423 0 2 :=
  (runD V_n07r333.down c_n07w477.down (by decide) (by decide))

private def F_n07r334 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (421, 4)]
private def I_n07r334 : List (ℕ × ℕ) := [(0, 1), (3, 2467831393315572), (2467831393315574, 2467831393315575), (2483777328584265, 2483777328584266), (2483777328584268, 4951608721899837), (4951608721899839, 4951608721899840)]
private def V_n07r334 : PLift (RootOK F_n07r334 I_n07r334 = true) := ⟨by decide +kernel⟩
private def c_n07w478 : PLift ((go 2 F_n07r334 (pp F_n07r334) (ps F_n07r334) 423 0 I_n07r334 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n333 : Ext F_n07r334 423 0 2 :=
  (runD V_n07r334.down c_n07w478.down (by decide) (by decide))

private def c_n07w479 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 423 431 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n07r335 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (431, 1)]
private def I_n07r335 : List (ℕ × ℕ) := [(0, 1), (3, 33854118), (33854120, 33854121), (34077015, 34077016), (34077018, 67931133), (67931135, 67931136)]
private def V_n07r335 : PLift (RootOK F_n07r335 I_n07r335 = true) := ⟨by decide +kernel⟩
private def c_n07w480 : PLift ((go 2 F_n07r335 (pp F_n07r335) (ps F_n07r335) 433 0 I_n07r335 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n334 : Ext F_n07r335 433 0 2 :=
  (runD V_n07r335.down c_n07w480.down (by decide) (by decide))

private def F_n07r336 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (431, 2)]
private def I_n07r336 : List (ℕ × ℕ) := [(0, 1), (3, 14591283396), (14591283398, 14591283399), (14687193465, 14687193466), (14687193468, 29278476861), (29278476863, 29278476864)]
private def V_n07r336 : PLift (RootOK F_n07r336 I_n07r336 = true) := ⟨by decide +kernel⟩
private def c_n07w481 : PLift ((go 2 F_n07r336 (pp F_n07r336) (ps F_n07r336) 433 0 I_n07r336 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n335 : Ext F_n07r336 433 0 2 :=
  (runD V_n07r336.down c_n07w481.down (by decide) (by decide))

private def F_n07r337 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (431, 3)]
private def I_n07r337 : List (ℕ × ℕ) := [(0, 1), (3, 6288843302214), (6288843302216, 6288843302217), (6330180383415, 6330180383416), (6330180383418, 12619023685629), (12619023685631, 12619023685632)]
private def V_n07r337 : PLift (RootOK F_n07r337 I_n07r337 = true) := ⟨by decide +kernel⟩
private def c_n07w482 : PLift ((go 2 F_n07r337 (pp F_n07r337) (ps F_n07r337) 433 0 I_n07r337 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n336 : Ext F_n07r337 433 0 2 :=
  (runD V_n07r337.down c_n07w482.down (by decide) (by decide))

private def F_n07r338 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (431, 4)]
private def I_n07r338 : List (ℕ × ℕ) := [(0, 1), (3, 2710491463412772), (2710491463412774, 2710491463412775), (2728307745251865, 2728307745251866), (2728307745251868, 5438799208664637), (5438799208664639, 5438799208664640)]
private def V_n07r338 : PLift (RootOK F_n07r338 I_n07r338 = true) := ⟨by decide +kernel⟩
private def c_n07w483 : PLift ((go 2 F_n07r338 (pp F_n07r338) (ps F_n07r338) 433 0 I_n07r338 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n337 : Ext F_n07r338 433 0 2 :=
  (runD V_n07r338.down c_n07w483.down (by decide) (by decide))

private def F_n07r339 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (433, 1)]
private def I_n07r339 : List (ℕ × ℕ) := [(0, 1), (3, 34010484), (34010486, 34010487), (34235145, 34235146), (34235148, 68245629), (68245631, 68245632)]
private def V_n07r339 : PLift (RootOK F_n07r339 I_n07r339 = true) := ⟨by decide +kernel⟩
private def c_n07w484 : PLift ((go 2 F_n07r339 (pp F_n07r339) (ps F_n07r339) 435 0 I_n07r339 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n338 : Ext F_n07r339 435 0 2 :=
  (runD V_n07r339.down c_n07w484.down (by decide) (by decide))

private def F_n07r340 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (433, 2)]
private def I_n07r340 : List (ℕ × ℕ) := [(0, 1), (3, 14726698116), (14726698118, 14726698119), (14823817785, 14823817786), (14823817788, 29550515901), (29550515903, 29550515904)]
private def V_n07r340 : PLift (RootOK F_n07r340 I_n07r340 = true) := ⟨by decide +kernel⟩
private def c_n07w485 : PLift ((go 2 F_n07r340 (pp F_n07r340) (ps F_n07r340) 435 0 I_n07r340 [[346, 251, 189, 60, 102, 20, 10, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n339 : Ext F_n07r340 435 0 2 :=
  (runD V_n07r340.down c_n07w485.down (by decide) (by decide))

private def F_n07r341 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (433, 3)]
private def I_n07r341 : List (ℕ × ℕ) := [(0, 1), (3, 6376660442772), (6376660442774, 6376660442775), (6418713100905, 6418713100906), (6418713100908, 12795373543677), (12795373543679, 12795373543680)]
private def V_n07r341 : PLift (RootOK F_n07r341 I_n07r341 = true) := ⟨by decide +kernel⟩
private def c_n07w486 : PLift ((go 2 F_n07r341 (pp F_n07r341) (ps F_n07r341) 435 0 I_n07r341 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n340 : Ext F_n07r341 435 0 2 :=
  (runD V_n07r341.down c_n07w486.down (by decide) (by decide))

private def F_n07r342 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 1), (433, 4)]
private def I_n07r342 : List (ℕ × ℕ) := [(0, 1), (3, 2761093971878820), (2761093971878822, 2761093971878823), (2779302772691865, 2779302772691866), (2779302772691868, 5540396744570685), (5540396744570687, 5540396744570688)]
private def V_n07r342 : PLift (RootOK F_n07r342 I_n07r342 = true) := ⟨by decide +kernel⟩
private def c_n07w487 : PLift ((go 2 F_n07r342 (pp F_n07r342) (ps F_n07r342) 435 0 I_n07r342 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n341 : Ext F_n07r342 435 0 2 :=
  (runD V_n07r342.down c_n07w487.down (by decide) (by decide))

private def c_n07w488 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 435 443 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w489 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 443 449 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w490 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 449 457 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w491 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 457 461 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w492 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 461 463 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w493 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 463 467 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w494 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 467 479 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w495 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 479 491 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w496 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 491 521 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n07w497 : PLift ((go 3 F_n07r222 (pp F_n07r222) (ps F_n07r222) 521 0 I_n07r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n07n342 : Ext F_n07r222 253 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w344.down (by decide) (by decide)) (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n222, n07n223, n07n224, n07n225]) (by decide))) (ext_split (runD V_n07r222.down c_n07w349.down (by decide) (by decide)) (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n226, n07n227, n07n228, n07n229]) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w354.down (by decide) (by decide)) (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n230, n07n231, n07n232, n07n233]) (by decide))) (ext_split (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n234, n07n235, n07n236, n07n237]) (by decide)) (runD V_n07r222.down c_n07w363.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n238, n07n239, n07n240, n07n241]) (by decide)) (runD V_n07r222.down c_n07w368.down (by decide) (by decide))) (ext_split (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n242, n07n243, n07n244, n07n245]) (by decide)) (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n246, n07n247, n07n248, n07n249]) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w377.down (by decide) (by decide)) (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n250, n07n251, n07n252, n07n253]) (by decide))) (ext_split (runD V_n07r222.down c_n07w382.down (by decide) (by decide)) (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n254, n07n255, n07n256, n07n257]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w387.down (by decide) (by decide)) (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n258, n07n259, n07n260, n07n261]) (by decide))) (ext_split (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n262, n07n263, n07n264, n07n265]) (by decide)) (runD V_n07r222.down c_n07w396.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n266, n07n267, n07n268, n07n269]) (by decide)) (runD V_n07r222.down c_n07w401.down (by decide) (by decide))) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n270, n07n271, n07n272, n07n273]) (by decide)) (runD V_n07r222.down c_n07w406.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n274, n07n275, n07n276, n07n277]) (by decide)) (runD V_n07r222.down c_n07w411.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n278, n07n279, n07n280, n07n281]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n282, n07n283, n07n284, n07n285]) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w420.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n286, n07n287, n07n288, n07n289]) (by decide))) (ext_split (runD V_n07r222.down c_n07w425.down (by decide) (by decide)) (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n290, n07n291, n07n292, n07n293]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w430.down (by decide) (by decide)) (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n294, n07n295, n07n296, n07n297]) (by decide))) (ext_split (runD V_n07r222.down c_n07w435.down (by decide) (by decide)) (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n298, n07n299, n07n300, n07n301]) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w440.down (by decide) (by decide)) (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n302, n07n303, n07n304, n07n305]) (by decide))) (ext_split (runD V_n07r222.down c_n07w445.down (by decide) (by decide)) (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n306, n07n307, n07n308, n07n309]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w450.down (by decide) (by decide)) (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n310, n07n311, n07n312, n07n313]) (by decide))) (ext_split (runD V_n07r222.down c_n07w455.down (by decide) (by decide)) (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n314, n07n315, n07n316, n07n317]) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w460.down (by decide) (by decide)) (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n318, n07n319, n07n320, n07n321]) (by decide))) (ext_split (runD V_n07r222.down c_n07w465.down (by decide) (by decide)) (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n322, n07n323, n07n324, n07n325]) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w470.down (by decide) (by decide)) (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n326, n07n327, n07n328, n07n329]) (by decide))) (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n330, n07n331, n07n332, n07n333]) (by decide)) (runD V_n07r222.down c_n07w479.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n334, n07n335, n07n336, n07n337]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n07n338, n07n339, n07n340, n07n341]) (by decide))) (ext_split (runD V_n07r222.down c_n07w488.down (by decide) (by decide)) (runD V_n07r222.down c_n07w489.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n07r222.down c_n07w490.down (by decide) (by decide)) (runD V_n07r222.down c_n07w491.down (by decide) (by decide))) (ext_split (runD V_n07r222.down c_n07w492.down (by decide) (by decide)) (runD V_n07r222.down c_n07w493.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n07r222.down c_n07w494.down (by decide) (by decide)) (runD V_n07r222.down c_n07w495.down (by decide) (by decide))) (ext_split (runD V_n07r222.down c_n07w496.down (by decide) (by decide)) (runD V_n07r222.down c_n07w497.down (by decide) (by decide))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (181, 1, true)] 183 0 3 (10 ^ 21) :=
  linkI (p := 181) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n07n221)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (251, 1, true)] 253 0 3 (10 ^ 21) :=
  linkI (p := 251) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n07n342)

end Erdos470S173Ln07

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2]
  exact ⟨Erdos470S173Ln07.k_0, Erdos470S173Ln07.k_1⟩

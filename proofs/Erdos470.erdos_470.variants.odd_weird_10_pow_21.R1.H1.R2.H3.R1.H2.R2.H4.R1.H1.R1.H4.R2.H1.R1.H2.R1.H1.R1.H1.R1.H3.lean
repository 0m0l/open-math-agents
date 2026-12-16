import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H1.R1.H3: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln02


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

private def F_n02r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2)]
private def I_n02r0 : List (ℕ × ℕ) := [(0, 1), (3, 10236714), (10236716, 10236717), (10319715, 10319716), (10319718, 20556429), (20556431, 20556432)]
private def V_n02r0 : PLift (RootOK F_n02r0 I_n02r0 = true) := ⟨by decide +kernel⟩
private def c_n02w0 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 183 251 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (251, 1)]
private def I_n02r1 : List (ℕ × ℕ) := [(0, 1), (3, 2589972396), (2589972398, 2589972399), (2590248465, 2590248466), (2590248468, 5180220861), (5180220863, 5180220864)]
private def V_n02r1 : PLift (RootOK F_n02r1 I_n02r1 = true) := ⟨by decide +kernel⟩
private def c_n02w1 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 253 20701 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w2 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 20701 22613 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w3 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 22613 24511 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w4 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 24511 26459 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w5 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 26459 28415 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w6 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 28415 30395 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w7 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 30395 32369 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w8 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 32369 34323 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w9 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 34323 36277 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w10 : PLift ((go 2 F_n02r1 (pp F_n02r1) (ps F_n02r1) 36277 0 I_n02r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n0 : Ext F_n02r1 253 0 2 :=
  (ext_split (ext_split (ext_split (runD V_n02r1.down c_n02w1.down (by decide) (by decide)) (runD V_n02r1.down c_n02w2.down (by decide) (by decide))) (ext_split (runD V_n02r1.down c_n02w3.down (by decide) (by decide)) (ext_split (runD V_n02r1.down c_n02w4.down (by decide) (by decide)) (runD V_n02r1.down c_n02w5.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n02r1.down c_n02w6.down (by decide) (by decide)) (runD V_n02r1.down c_n02w7.down (by decide) (by decide))) (ext_split (runD V_n02r1.down c_n02w8.down (by decide) (by decide)) (ext_split (runD V_n02r1.down c_n02w9.down (by decide) (by decide)) (runD V_n02r1.down c_n02w10.down (by decide) (by decide))))))

private def F_n02r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (251, 2)]
private def I_n02r2 : List (ℕ × ℕ) := [(0, 1), (3, 650103628578), (650103628580, 650103628581), (650152364715, 650152364716), (650152364718, 1300255993293), (1300255993295, 1300255993296)]
private def V_n02r2 : PLift (RootOK F_n02r2 I_n02r2 = true) := ⟨by decide +kernel⟩
private def c_n02w11 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 253 28817 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w12 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 28817 31009 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w13 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 31009 33157 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w14 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 33157 35321 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w15 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 35321 37497 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w16 : PLift ((go 2 F_n02r2 (pp F_n02r2) (ps F_n02r2) 37497 0 I_n02r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n1 : Ext F_n02r2 253 0 2 :=
  (ext_split (ext_split (runD V_n02r2.down c_n02w11.down (by decide) (by decide)) (ext_split (runD V_n02r2.down c_n02w12.down (by decide) (by decide)) (runD V_n02r2.down c_n02w13.down (by decide) (by decide)))) (ext_split (runD V_n02r2.down c_n02w14.down (by decide) (by decide)) (ext_split (runD V_n02r2.down c_n02w15.down (by decide) (by decide)) (runD V_n02r2.down c_n02w16.down (by decide) (by decide)))))

private def F_n02r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (251, 3)]
private def I_n02r3 : List (ℕ × ℕ) := [(0, 1), (3, 163176031330260), (163176031330262, 163176031330263), (163188243543465, 163188243543466), (163188243543468, 326364274873725), (326364274873727, 326364274873728)]
private def V_n02r3 : PLift (RootOK F_n02r3 I_n02r3 = true) := ⟨by decide +kernel⟩
private def c_n02w17 : PLift ((go 2 F_n02r3 (pp F_n02r3) (ps F_n02r3) 253 0 I_n02r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n2 : Ext F_n02r3 253 0 2 :=
  (runD V_n02r3.down c_n02w17.down (by decide) (by decide))

private def c_n02w18 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 253 257 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (257, 1)]
private def I_n02r4 : List (ℕ × ℕ) := [(0, 1), (3, 2651392698), (2651392700, 2651392701), (2652166755, 2652166756), (2652166758, 5303559453), (5303559455, 5303559456)]
private def V_n02r4 : PLift (RootOK F_n02r4 I_n02r4 = true) := ⟨by decide +kernel⟩
private def c_n02w19 : PLift ((go 2 F_n02r4 (pp F_n02r4) (ps F_n02r4) 259 8673 I_n02r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w20 : PLift ((go 2 F_n02r4 (pp F_n02r4) (ps F_n02r4) 8673 10531 I_n02r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w21 : PLift ((go 2 F_n02r4 (pp F_n02r4) (ps F_n02r4) 10531 12439 I_n02r4 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w22 : PLift ((go 2 F_n02r4 (pp F_n02r4) (ps F_n02r4) 12439 0 I_n02r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n3 : Ext F_n02r4 259 0 2 :=
  (ext_split (ext_split (runD V_n02r4.down c_n02w19.down (by decide) (by decide)) (runD V_n02r4.down c_n02w20.down (by decide) (by decide))) (ext_split (runD V_n02r4.down c_n02w21.down (by decide) (by decide)) (runD V_n02r4.down c_n02w22.down (by decide) (by decide))))

private def F_n02r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (257, 2)]
private def I_n02r5 : List (ℕ × ℕ) := [(0, 1), (3, 681428480586), (681428480588, 681428480589), (681606856035, 681606856036), (681606856038, 1363035336621), (1363035336623, 1363035336624)]
private def V_n02r5 : PLift (RootOK F_n02r5 I_n02r5 = true) := ⟨by decide +kernel⟩
private def c_n02w23 : PLift ((go 2 F_n02r5 (pp F_n02r5) (ps F_n02r5) 259 9521 I_n02r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w24 : PLift ((go 2 F_n02r5 (pp F_n02r5) (ps F_n02r5) 9521 11445 I_n02r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w25 : PLift ((go 2 F_n02r5 (pp F_n02r5) (ps F_n02r5) 11445 13325 I_n02r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w26 : PLift ((go 2 F_n02r5 (pp F_n02r5) (ps F_n02r5) 13325 15237 I_n02r5 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w27 : PLift ((go 2 F_n02r5 (pp F_n02r5) (ps F_n02r5) 15237 0 I_n02r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n4 : Ext F_n02r5 259 0 2 :=
  (ext_split (ext_split (runD V_n02r5.down c_n02w23.down (by decide) (by decide)) (runD V_n02r5.down c_n02w24.down (by decide) (by decide))) (ext_split (runD V_n02r5.down c_n02w25.down (by decide) (by decide)) (ext_split (runD V_n02r5.down c_n02w26.down (by decide) (by decide)) (runD V_n02r5.down c_n02w27.down (by decide) (by decide)))))

private def F_n02r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (257, 3)]
private def I_n02r6 : List (ℕ × ℕ) := [(0, 1), (3, 175127140067802), (175127140067804, 175127140067805), (175172962000995, 175172962000996), (175172962000998, 350300102068797), (350300102068799, 350300102068800)]
private def V_n02r6 : PLift (RootOK F_n02r6 I_n02r6 = true) := ⟨by decide +kernel⟩
private def c_n02w28 : PLift ((go 2 F_n02r6 (pp F_n02r6) (ps F_n02r6) 259 0 I_n02r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n5 : Ext F_n02r6 259 0 2 :=
  (runD V_n02r6.down c_n02w28.down (by decide) (by decide))

private def c_n02w29 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 259 263 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (263, 1)]
private def I_n02r7 : List (ℕ × ℕ) := [(0, 1), (3, 2712813000), (2712813002, 2712813003), (2714085045, 2714085046), (2714085048, 5426898045), (5426898047, 5426898048)]
private def V_n02r7 : PLift (RootOK F_n02r7 I_n02r7 = true) := ⟨by decide +kernel⟩
private def c_n02w30 : PLift ((go 2 F_n02r7 (pp F_n02r7) (ps F_n02r7) 265 5783 I_n02r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w31 : PLift ((go 2 F_n02r7 (pp F_n02r7) (ps F_n02r7) 5783 7349 I_n02r7 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w32 : PLift ((go 2 F_n02r7 (pp F_n02r7) (ps F_n02r7) 7349 0 I_n02r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n6 : Ext F_n02r7 265 0 2 :=
  (ext_split (runD V_n02r7.down c_n02w30.down (by decide) (by decide)) (ext_split (runD V_n02r7.down c_n02w31.down (by decide) (by decide)) (runD V_n02r7.down c_n02w32.down (by decide) (by decide))))

private def F_n02r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (263, 2)]
private def I_n02r8 : List (ℕ × ℕ) := [(0, 1), (3, 713490376218), (713490376220, 713490376221), (713804366835, 713804366836), (713804366838, 1427294743053), (1427294743055, 1427294743056)]
private def V_n02r8 : PLift (RootOK F_n02r8 I_n02r8 = true) := ⟨by decide +kernel⟩
private def c_n02w33 : PLift ((go 2 F_n02r8 (pp F_n02r8) (ps F_n02r8) 265 6371 I_n02r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w34 : PLift ((go 2 F_n02r8 (pp F_n02r8) (ps F_n02r8) 6371 8251 I_n02r8 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w35 : PLift ((go 2 F_n02r8 (pp F_n02r8) (ps F_n02r8) 8251 0 I_n02r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n7 : Ext F_n02r8 265 0 2 :=
  (ext_split (runD V_n02r8.down c_n02w33.down (by decide) (by decide)) (ext_split (runD V_n02r8.down c_n02w34.down (by decide) (by decide)) (runD V_n02r8.down c_n02w35.down (by decide) (by decide))))

private def F_n02r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (263, 3)]
private def I_n02r9 : List (ℕ × ℕ) := [(0, 1), (3, 187647989502552), (187647989502554, 187647989502555), (187730548477605, 187730548477606), (187730548477608, 375378537980157), (375378537980159, 375378537980160)]
private def V_n02r9 : PLift (RootOK F_n02r9 I_n02r9 = true) := ⟨by decide +kernel⟩
private def c_n02w36 : PLift ((go 2 F_n02r9 (pp F_n02r9) (ps F_n02r9) 265 0 I_n02r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n8 : Ext F_n02r9 265 0 2 :=
  (runD V_n02r9.down c_n02w36.down (by decide) (by decide))

private def c_n02w37 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 265 269 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (269, 1)]
private def I_n02r10 : List (ℕ × ℕ) := [(0, 1), (3, 2774233302), (2774233304, 2774233305), (2776003335, 2776003336), (2776003338, 5550236637), (5550236639, 5550236640)]
private def V_n02r10 : PLift (RootOK F_n02r10 I_n02r10 = true) := ⟨by decide +kernel⟩
private def c_n02w38 : PLift ((go 2 F_n02r10 (pp F_n02r10) (ps F_n02r10) 271 4527 I_n02r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w39 : PLift ((go 2 F_n02r10 (pp F_n02r10) (ps F_n02r10) 4527 5927 I_n02r10 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w40 : PLift ((go 2 F_n02r10 (pp F_n02r10) (ps F_n02r10) 5927 0 I_n02r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n9 : Ext F_n02r10 271 0 2 :=
  (ext_split (runD V_n02r10.down c_n02w38.down (by decide) (by decide)) (ext_split (runD V_n02r10.down c_n02w39.down (by decide) (by decide)) (runD V_n02r10.down c_n02w40.down (by decide) (by decide))))

private def F_n02r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (269, 2)]
private def I_n02r11 : List (ℕ × ℕ) := [(0, 1), (3, 746289315474), (746289315476, 746289315477), (746744897115, 746744897116), (746744897118, 1493034212589), (1493034212591, 1493034212592)]
private def V_n02r11 : PLift (RootOK F_n02r11 I_n02r11 = true) := ⟨by decide +kernel⟩
private def c_n02w41 : PLift ((go 2 F_n02r11 (pp F_n02r11) (ps F_n02r11) 271 5087 I_n02r11 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w42 : PLift ((go 2 F_n02r11 (pp F_n02r11) (ps F_n02r11) 5087 0 I_n02r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n10 : Ext F_n02r11 271 0 2 :=
  (ext_split (runD V_n02r11.down c_n02w41.down (by decide) (by decide)) (runD V_n02r11.down c_n02w42.down (by decide) (by decide)))

private def F_n02r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (269, 3)]
private def I_n02r12 : List (ℕ × ℕ) := [(0, 1), (3, 200751846419742), (200751846419744, 200751846419745), (200874377323935, 200874377323936), (200874377323938, 401626223743677), (401626223743679, 401626223743680)]
private def V_n02r12 : PLift (RootOK F_n02r12 I_n02r12 = true) := ⟨by decide +kernel⟩
private def c_n02w43 : PLift ((go 2 F_n02r12 (pp F_n02r12) (ps F_n02r12) 271 0 I_n02r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n11 : Ext F_n02r12 271 0 2 :=
  (runD V_n02r12.down c_n02w43.down (by decide) (by decide))

private def F_n02r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (271, 1)]
private def I_n02r13 : List (ℕ × ℕ) := [(0, 1), (3, 2794706736), (2794706738, 2794706739), (2796642765, 2796642766), (2796642768, 5591349501), (5591349503, 5591349504)]
private def V_n02r13 : PLift (RootOK F_n02r13 I_n02r13 = true) := ⟨by decide +kernel⟩
private def c_n02w44 : PLift ((go 2 F_n02r13 (pp F_n02r13) (ps F_n02r13) 273 4279 I_n02r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w45 : PLift ((go 2 F_n02r13 (pp F_n02r13) (ps F_n02r13) 4279 5669 I_n02r13 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w46 : PLift ((go 2 F_n02r13 (pp F_n02r13) (ps F_n02r13) 5669 0 I_n02r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n12 : Ext F_n02r13 273 0 2 :=
  (ext_split (runD V_n02r13.down c_n02w44.down (by decide) (by decide)) (ext_split (runD V_n02r13.down c_n02w45.down (by decide) (by decide)) (runD V_n02r13.down c_n02w46.down (by decide) (by decide))))

private def F_n02r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (271, 2)]
private def I_n02r14 : List (ℕ × ℕ) := [(0, 1), (3, 757386082698), (757386082700, 757386082701), (757890189315, 757890189316), (757890189318, 1515276272013), (1515276272015, 1515276272016)]
private def V_n02r14 : PLift (RootOK F_n02r14 I_n02r14 = true) := ⟨by decide +kernel⟩
private def c_n02w47 : PLift ((go 2 F_n02r14 (pp F_n02r14) (ps F_n02r14) 273 4825 I_n02r14 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w48 : PLift ((go 2 F_n02r14 (pp F_n02r14) (ps F_n02r14) 4825 0 I_n02r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n13 : Ext F_n02r14 273 0 2 :=
  (ext_split (runD V_n02r14.down c_n02w47.down (by decide) (by decide)) (runD V_n02r14.down c_n02w48.down (by decide) (by decide)))

private def F_n02r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (271, 3)]
private def I_n02r15 : List (ℕ × ℕ) := [(0, 1), (3, 205251648968400), (205251648968402, 205251648968403), (205388241304365, 205388241304366), (205388241304368, 410639890272765), (410639890272767, 410639890272768)]
private def V_n02r15 : PLift (RootOK F_n02r15 I_n02r15 = true) := ⟨by decide +kernel⟩
private def c_n02w49 : PLift ((go 2 F_n02r15 (pp F_n02r15) (ps F_n02r15) 273 0 I_n02r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n14 : Ext F_n02r15 273 0 2 :=
  (runD V_n02r15.down c_n02w49.down (by decide) (by decide))

private def c_n02w50 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 273 277 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (277, 1)]
private def I_n02r16 : List (ℕ × ℕ) := [(0, 1), (3, 2856127038), (2856127040, 2856127041), (2858561055, 2858561056), (2858561058, 5714688093), (5714688095, 5714688096)]
private def V_n02r16 : PLift (RootOK F_n02r16 I_n02r16 = true) := ⟨by decide +kernel⟩
private def c_n02w51 : PLift ((go 2 F_n02r16 (pp F_n02r16) (ps F_n02r16) 279 3691 I_n02r16 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w52 : PLift ((go 2 F_n02r16 (pp F_n02r16) (ps F_n02r16) 3691 0 I_n02r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n15 : Ext F_n02r16 279 0 2 :=
  (ext_split (runD V_n02r16.down c_n02w51.down (by decide) (by decide)) (runD V_n02r16.down c_n02w52.down (by decide) (by decide)))

private def F_n02r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (277, 2)]
private def I_n02r17 : List (ℕ × ℕ) := [(0, 1), (3, 791167746786), (791167746788, 791167746789), (791821412235, 791821412236), (791821412238, 1582989159021), (1582989159023, 1582989159024)]
private def V_n02r17 : PLift (RootOK F_n02r17 I_n02r17 = true) := ⟨by decide +kernel⟩
private def c_n02w53 : PLift ((go 2 F_n02r17 (pp F_n02r17) (ps F_n02r17) 279 4207 I_n02r17 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w54 : PLift ((go 2 F_n02r17 (pp F_n02r17) (ps F_n02r17) 4207 0 I_n02r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n16 : Ext F_n02r17 279 0 2 :=
  (ext_split (runD V_n02r17.down c_n02w53.down (by decide) (by decide)) (runD V_n02r17.down c_n02w54.down (by decide) (by decide)))

private def F_n02r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (277, 3)]
private def I_n02r18 : List (ℕ × ℕ) := [(0, 1), (3, 219153486416982), (219153486416984, 219153486416985), (219334531189095, 219334531189096), (219334531189098, 438488017606077), (438488017606079, 438488017606080)]
private def V_n02r18 : PLift (RootOK F_n02r18 I_n02r18 = true) := ⟨by decide +kernel⟩
private def c_n02w55 : PLift ((go 2 F_n02r18 (pp F_n02r18) (ps F_n02r18) 279 0 I_n02r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n17 : Ext F_n02r18 279 0 2 :=
  (runD V_n02r18.down c_n02w55.down (by decide) (by decide))

private def c_n02w56 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 279 281 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (281, 1)]
private def I_n02r19 : List (ℕ × ℕ) := [(0, 1), (3, 2897073906), (2897073908, 2897073909), (2899839915, 2899839916), (2899839918, 5796913821), (5796913823, 5796913824)]
private def V_n02r19 : PLift (RootOK F_n02r19 I_n02r19 = true) := ⟨by decide +kernel⟩
private def c_n02w57 : PLift ((go 2 F_n02r19 (pp F_n02r19) (ps F_n02r19) 283 3419 I_n02r19 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w58 : PLift ((go 2 F_n02r19 (pp F_n02r19) (ps F_n02r19) 3419 0 I_n02r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n18 : Ext F_n02r19 283 0 2 :=
  (ext_split (runD V_n02r19.down c_n02w57.down (by decide) (by decide)) (runD V_n02r19.down c_n02w58.down (by decide) (by decide)))

private def F_n02r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (281, 2)]
private def I_n02r20 : List (ℕ × ℕ) := [(0, 1), (3, 814098324858), (814098324860, 814098324861), (814855016115, 814855016116), (814855016118, 1628953340973), (1628953340975, 1628953340976)]
private def V_n02r20 : PLift (RootOK F_n02r20 I_n02r20 = true) := ⟨by decide +kernel⟩
private def c_n02w59 : PLift ((go 2 F_n02r20 (pp F_n02r20) (ps F_n02r20) 283 3929 I_n02r20 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w60 : PLift ((go 2 F_n02r20 (pp F_n02r20) (ps F_n02r20) 3929 0 I_n02r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n19 : Ext F_n02r20 283 0 2 :=
  (ext_split (runD V_n02r20.down c_n02w59.down (by decide) (by decide)) (runD V_n02r20.down c_n02w60.down (by decide) (by decide)))

private def F_n02r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (281, 3)]
private def I_n02r21 : List (ℕ × ℕ) := [(0, 1), (3, 228761649842370), (228761649842372, 228761649842373), (228974259528315, 228974259528316), (228974259528318, 457735909370685), (457735909370687, 457735909370688)]
private def V_n02r21 : PLift (RootOK F_n02r21 I_n02r21 = true) := ⟨by decide +kernel⟩
private def c_n02w61 : PLift ((go 2 F_n02r21 (pp F_n02r21) (ps F_n02r21) 283 0 I_n02r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n20 : Ext F_n02r21 283 0 2 :=
  (runD V_n02r21.down c_n02w61.down (by decide) (by decide))

private def F_n02r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (283, 1)]
private def I_n02r22 : List (ℕ × ℕ) := [(0, 1), (3, 2917547340), (2917547342, 2917547343), (2920479345, 2920479346), (2920479348, 5838026685), (5838026687, 5838026688)]
private def V_n02r22 : PLift (RootOK F_n02r22 I_n02r22 = true) := ⟨by decide +kernel⟩
private def c_n02w62 : PLift ((go 2 F_n02r22 (pp F_n02r22) (ps F_n02r22) 285 3323 I_n02r22 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w63 : PLift ((go 2 F_n02r22 (pp F_n02r22) (ps F_n02r22) 3323 0 I_n02r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n21 : Ext F_n02r22 285 0 2 :=
  (ext_split (runD V_n02r22.down c_n02w62.down (by decide) (by decide)) (runD V_n02r22.down c_n02w63.down (by decide) (by decide)))

private def F_n02r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (283, 2)]
private def I_n02r23 : List (ℕ × ℕ) := [(0, 1), (3, 825686454498), (825686454500, 825686454501), (826495654635, 826495654636), (826495654638, 1652182109133), (1652182109135, 1652182109136)]
private def V_n02r23 : PLift (RootOK F_n02r23 I_n02r23 = true) := ⟨by decide +kernel⟩
private def c_n02w64 : PLift ((go 2 F_n02r23 (pp F_n02r23) (ps F_n02r23) 285 3823 I_n02r23 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w65 : PLift ((go 2 F_n02r23 (pp F_n02r23) (ps F_n02r23) 3823 0 I_n02r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n22 : Ext F_n02r23 285 0 2 :=
  (ext_split (runD V_n02r23.down c_n02w64.down (by decide) (by decide)) (runD V_n02r23.down c_n02w65.down (by decide) (by decide)))

private def F_n02r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (283, 3)]
private def I_n02r24 : List (ℕ × ℕ) := [(0, 1), (3, 233669287180212), (233669287180214, 233669287180215), (233898270261705, 233898270261706), (233898270261708, 467567557441917), (467567557441919, 467567557441920)]
private def V_n02r24 : PLift (RootOK F_n02r24 I_n02r24 = true) := ⟨by decide +kernel⟩
private def c_n02w66 : PLift ((go 2 F_n02r24 (pp F_n02r24) (ps F_n02r24) 285 0 I_n02r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n23 : Ext F_n02r24 285 0 2 :=
  (runD V_n02r24.down c_n02w66.down (by decide) (by decide))

private def c_n02w67 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 285 293 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (293, 1)]
private def I_n02r25 : List (ℕ × ℕ) := [(0, 1), (3, 3019914510), (3019914512, 3019914513), (3023676495, 3023676496), (3023676498, 6043591005), (6043591007, 6043591008)]
private def V_n02r25 : PLift (RootOK F_n02r25 I_n02r25 = true) := ⟨by decide +kernel⟩
private def c_n02w68 : PLift ((go 2 F_n02r25 (pp F_n02r25) (ps F_n02r25) 295 2917 I_n02r25 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w69 : PLift ((go 2 F_n02r25 (pp F_n02r25) (ps F_n02r25) 2917 0 I_n02r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n24 : Ext F_n02r25 295 0 2 :=
  (ext_split (runD V_n02r25.down c_n02w68.down (by decide) (by decide)) (runD V_n02r25.down c_n02w69.down (by decide) (by decide)))

private def F_n02r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (293, 2)]
private def I_n02r26 : List (ℕ × ℕ) := [(0, 1), (3, 884855508738), (884855508740, 884855508741), (885937213035, 885937213036), (885937213038, 1770792721773), (1770792721775, 1770792721776)]
private def V_n02r26 : PLift (RootOK F_n02r26 I_n02r26 = true) := ⟨by decide +kernel⟩
private def c_n02w70 : PLift ((go 2 F_n02r26 (pp F_n02r26) (ps F_n02r26) 295 0 I_n02r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n25 : Ext F_n02r26 295 0 2 :=
  (runD V_n02r26.down c_n02w70.down (by decide) (by decide))

private def F_n02r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (293, 3)]
private def I_n02r27 : List (ℕ × ℕ) := [(0, 1), (3, 259262684617542), (259262684617544, 259262684617545), (259579603419255, 259579603419256), (259579603419258, 518842288036797), (518842288036799, 518842288036800)]
private def V_n02r27 : PLift (RootOK F_n02r27 I_n02r27 = true) := ⟨by decide +kernel⟩
private def c_n02w71 : PLift ((go 2 F_n02r27 (pp F_n02r27) (ps F_n02r27) 295 0 I_n02r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n26 : Ext F_n02r27 295 0 2 :=
  (runD V_n02r27.down c_n02w71.down (by decide) (by decide))

private def c_n02w72 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 295 307 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (307, 1)]
private def I_n02r28 : List (ℕ × ℕ) := [(0, 1), (3, 3163228548), (3163228550, 3163228551), (3168152505, 3168152506), (3168152508, 6331381053), (6331381055, 6331381056)]
private def V_n02r28 : PLift (RootOK F_n02r28 I_n02r28 = true) := ⟨by decide +kernel⟩
private def c_n02w73 : PLift ((go 2 F_n02r28 (pp F_n02r28) (ps F_n02r28) 309 0 I_n02r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n27 : Ext F_n02r28 309 0 2 :=
  (runD V_n02r28.down c_n02w73.down (by decide) (by decide))

private def F_n02r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (307, 2)]
private def I_n02r29 : List (ℕ × ℕ) := [(0, 1), (3, 971131721586), (971131721588, 971131721589), (972622819035, 972622819036), (972622819038, 1943754540621), (1943754540623, 1943754540624)]
private def V_n02r29 : PLift (RootOK F_n02r29 I_n02r29 = true) := ⟨by decide +kernel⟩
private def c_n02w74 : PLift ((go 2 F_n02r29 (pp F_n02r29) (ps F_n02r29) 309 0 I_n02r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n28 : Ext F_n02r29 309 0 2 :=
  (runD V_n02r29.down c_n02w74.down (by decide) (by decide))

private def F_n02r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (307, 3)]
private def I_n02r30 : List (ℕ × ℕ) := [(0, 1), (3, 298137459084252), (298137459084254, 298137459084255), (298595205443745, 298595205443746), (298595205443748, 596732664527997), (596732664527999, 596732664528000)]
private def V_n02r30 : PLift (RootOK F_n02r30 I_n02r30 = true) := ⟨by decide +kernel⟩
private def c_n02w75 : PLift ((go 2 F_n02r30 (pp F_n02r30) (ps F_n02r30) 309 0 I_n02r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n29 : Ext F_n02r30 309 0 2 :=
  (runD V_n02r30.down c_n02w75.down (by decide) (by decide))

private def c_n02w76 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 309 311 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (311, 1)]
private def I_n02r31 : List (ℕ × ℕ) := [(0, 1), (3, 3204175416), (3204175418, 3204175419), (3209431365, 3209431366), (3209431368, 6413606781), (6413606783, 6413606784)]
private def V_n02r31 : PLift (RootOK F_n02r31 I_n02r31 = true) := ⟨by decide +kernel⟩
private def c_n02w77 : PLift ((go 2 F_n02r31 (pp F_n02r31) (ps F_n02r31) 313 0 I_n02r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n30 : Ext F_n02r31 313 0 2 :=
  (runD V_n02r31.down c_n02w77.down (by decide) (by decide))

private def F_n02r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (311, 2)]
private def I_n02r32 : List (ℕ × ℕ) := [(0, 1), (3, 996519111738), (996519111740, 996519111741), (998133154515, 998133154516), (998133154518, 1994652266253), (1994652266255, 1994652266256)]
private def V_n02r32 : PLift (RootOK F_n02r32 I_n02r32 = true) := ⟨by decide +kernel⟩
private def c_n02w78 : PLift ((go 2 F_n02r32 (pp F_n02r32) (ps F_n02r32) 313 0 I_n02r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n31 : Ext F_n02r32 313 0 2 :=
  (runD V_n02r32.down c_n02w78.down (by decide) (by decide))

private def F_n02r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (311, 3)]
private def I_n02r33 : List (ℕ × ℕ) := [(0, 1), (3, 309917464307880), (309917464307882, 309917464307883), (310419411054165, 310419411054166), (310419411054168, 620336875362045), (620336875362047, 620336875362048)]
private def V_n02r33 : PLift (RootOK F_n02r33 I_n02r33 = true) := ⟨by decide +kernel⟩
private def c_n02w79 : PLift ((go 2 F_n02r33 (pp F_n02r33) (ps F_n02r33) 313 0 I_n02r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n32 : Ext F_n02r33 313 0 2 :=
  (runD V_n02r33.down c_n02w79.down (by decide) (by decide))

private def F_n02r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (313, 1)]
private def I_n02r34 : List (ℕ × ℕ) := [(0, 1), (3, 3224648850), (3224648852, 3224648853), (3230070795, 3230070796), (3230070798, 6454719645), (6454719647, 6454719648)]
private def V_n02r34 : PLift (RootOK F_n02r34 I_n02r34 = true) := ⟨by decide +kernel⟩
private def c_n02w80 : PLift ((go 2 F_n02r34 (pp F_n02r34) (ps F_n02r34) 315 0 I_n02r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n33 : Ext F_n02r34 315 0 2 :=
  (runD V_n02r34.down c_n02w80.down (by decide) (by decide))

private def F_n02r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (313, 2)]
private def I_n02r35 : List (ℕ × ℕ) := [(0, 1), (3, 1009335647418), (1009335647420, 1009335647421), (1011012158835, 1011012158836), (1011012158838, 2020347806253), (2020347806255, 2020347806256)]
private def V_n02r35 : PLift (RootOK F_n02r35 I_n02r35 = true) := ⟨by decide +kernel⟩
private def c_n02w81 : PLift ((go 2 F_n02r35 (pp F_n02r35) (ps F_n02r35) 315 0 I_n02r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n34 : Ext F_n02r35 315 0 2 :=
  (runD V_n02r35.down c_n02w81.down (by decide) (by decide))

private def F_n02r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (313, 3)]
private def I_n02r36 : List (ℕ × ℕ) := [(0, 1), (3, 315922078199202), (315922078199204, 315922078199205), (316446805715355, 316446805715356), (316446805715358, 632368883914557), (632368883914559, 632368883914560)]
private def V_n02r36 : PLift (RootOK F_n02r36 I_n02r36 = true) := ⟨by decide +kernel⟩
private def c_n02w82 : PLift ((go 2 F_n02r36 (pp F_n02r36) (ps F_n02r36) 315 0 I_n02r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n35 : Ext F_n02r36 315 0 2 :=
  (runD V_n02r36.down c_n02w82.down (by decide) (by decide))

private def c_n02w83 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 315 317 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (317, 1)]
private def I_n02r37 : List (ℕ × ℕ) := [(0, 1), (3, 3265595718), (3265595720, 3265595721), (3271349655, 3271349656), (3271349658, 6536945373), (6536945375, 6536945376)]
private def V_n02r37 : PLift (RootOK F_n02r37 I_n02r37 = true) := ⟨by decide +kernel⟩
private def c_n02w84 : PLift ((go 2 F_n02r37 (pp F_n02r37) (ps F_n02r37) 319 0 I_n02r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n36 : Ext F_n02r37 319 0 2 :=
  (runD V_n02r37.down c_n02w84.down (by decide) (by decide))

private def F_n02r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (317, 2)]
private def I_n02r38 : List (ℕ × ℕ) := [(0, 1), (3, 1035214399986), (1035214399988, 1035214399989), (1037017840635, 1037017840636), (1037017840638, 2072232240621), (2072232240623, 2072232240624)]
private def V_n02r38 : PLift (RootOK F_n02r38 I_n02r38 = true) := ⟨by decide +kernel⟩
private def c_n02w85 : PLift ((go 2 F_n02r38 (pp F_n02r38) (ps F_n02r38) 319 0 I_n02r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n37 : Ext F_n02r38 319 0 2 :=
  (runD V_n02r38.down c_n02w85.down (by decide) (by decide))

private def F_n02r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (317, 3)]
private def I_n02r39 : List (ℕ × ℕ) := [(0, 1), (3, 328162985352942), (328162985352944, 328162985352945), (328734655481295, 328734655481296), (328734655481298, 656897640834237), (656897640834239, 656897640834240)]
private def V_n02r39 : PLift (RootOK F_n02r39 I_n02r39 = true) := ⟨by decide +kernel⟩
private def c_n02w86 : PLift ((go 2 F_n02r39 (pp F_n02r39) (ps F_n02r39) 319 0 I_n02r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n38 : Ext F_n02r39 319 0 2 :=
  (runD V_n02r39.down c_n02w86.down (by decide) (by decide))

private def c_n02w87 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 319 331 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (331, 1)]
private def I_n02r40 : List (ℕ × ℕ) := [(0, 1), (3, 3408909756), (3408909758, 3408909759), (3415825665, 3415825666), (3415825668, 6824735421), (6824735423, 6824735424)]
private def V_n02r40 : PLift (RootOK F_n02r40 I_n02r40 = true) := ⟨by decide +kernel⟩
private def c_n02w88 : PLift ((go 2 F_n02r40 (pp F_n02r40) (ps F_n02r40) 333 0 I_n02r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n39 : Ext F_n02r40 333 0 2 :=
  (runD V_n02r40.down c_n02w88.down (by decide) (by decide))

private def F_n02r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (331, 2)]
private def I_n02r41 : List (ℕ × ℕ) := [(0, 1), (3, 1128369686658), (1128369686660, 1128369686661), (1130638295115, 1130638295116), (1130638295118, 2259007981773), (2259007981775, 2259007981776)]
private def V_n02r41 : PLift (RootOK F_n02r41 I_n02r41 = true) := ⟨by decide +kernel⟩
private def c_n02w89 : PLift ((go 2 F_n02r41 (pp F_n02r41) (ps F_n02r41) 333 0 I_n02r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n40 : Ext F_n02r41 333 0 2 :=
  (runD V_n02r41.down c_n02w89.down (by decide) (by decide))

private def F_n02r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (331, 3)]
private def I_n02r42 : List (ℕ × ℕ) := [(0, 1), (3, 373490386841220), (373490386841222, 373490386841223), (374241275683065, 374241275683066), (374241275683068, 747731662524285), (747731662524287, 747731662524288)]
private def V_n02r42 : PLift (RootOK F_n02r42 I_n02r42 = true) := ⟨by decide +kernel⟩
private def c_n02w90 : PLift ((go 2 F_n02r42 (pp F_n02r42) (ps F_n02r42) 333 0 I_n02r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n41 : Ext F_n02r42 333 0 2 :=
  (runD V_n02r42.down c_n02w90.down (by decide) (by decide))

private def c_n02w91 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 333 337 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (337, 1)]
private def I_n02r43 : List (ℕ × ℕ) := [(0, 1), (3, 3470330058), (3470330060, 3470330061), (3477743955, 3477743956), (3477743958, 6948074013), (6948074015, 6948074016)]
private def V_n02r43 : PLift (RootOK F_n02r43 I_n02r43 = true) := ⟨by decide +kernel⟩
private def c_n02w92 : PLift ((go 2 F_n02r43 (pp F_n02r43) (ps F_n02r43) 339 0 I_n02r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n42 : Ext F_n02r43 339 0 2 :=
  (runD V_n02r43.down c_n02w92.down (by decide) (by decide))

private def F_n02r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (337, 2)]
private def I_n02r44 : List (ℕ × ℕ) := [(0, 1), (3, 1169521786986), (1169521786988, 1169521786989), (1171999712835, 1171999712836), (1171999712838, 2341521499821), (2341521499823, 2341521499824)]
private def V_n02r44 : PLift (RootOK F_n02r44 I_n02r44 = true) := ⟨by decide +kernel⟩
private def c_n02w93 : PLift ((go 2 F_n02r44 (pp F_n02r44) (ps F_n02r44) 339 0 I_n02r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n43 : Ext F_n02r44 339 0 2 :=
  (runD V_n02r44.down c_n02w93.down (by decide) (by decide))

private def F_n02r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (337, 3)]
private def I_n02r45 : List (ℕ × ℕ) := [(0, 1), (3, 394128862771722), (394128862771724, 394128862771725), (394963903225395, 394963903225396), (394963903225398, 789092765997117), (789092765997119, 789092765997120)]
private def V_n02r45 : PLift (RootOK F_n02r45 I_n02r45 = true) := ⟨by decide +kernel⟩
private def c_n02w94 : PLift ((go 2 F_n02r45 (pp F_n02r45) (ps F_n02r45) 339 0 I_n02r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n44 : Ext F_n02r45 339 0 2 :=
  (runD V_n02r45.down c_n02w94.down (by decide) (by decide))

private def c_n02w95 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 339 347 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (347, 1)]
private def I_n02r46 : List (ℕ × ℕ) := [(0, 1), (3, 3572697228), (3572697230, 3572697231), (3580941105, 3580941106), (3580941108, 7153638333), (7153638335, 7153638336)]
private def V_n02r46 : PLift (RootOK F_n02r46 I_n02r46 = true) := ⟨by decide +kernel⟩
private def c_n02w96 : PLift ((go 2 F_n02r46 (pp F_n02r46) (ps F_n02r46) 349 0 I_n02r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n45 : Ext F_n02r46 349 0 2 :=
  (runD V_n02r46.down c_n02w96.down (by decide) (by decide))

private def F_n02r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (347, 2)]
private def I_n02r47 : List (ℕ × ℕ) := [(0, 1), (3, 1239746495586), (1239746495588, 1239746495589), (1242586563435, 1242586563436), (1242586563438, 2482333059021), (2482333059023, 2482333059024)]
private def V_n02r47 : PLift (RootOK F_n02r47 I_n02r47 = true) := ⟨by decide +kernel⟩
private def c_n02w97 : PLift ((go 2 F_n02r47 (pp F_n02r47) (ps F_n02r47) 349 0 I_n02r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n46 : Ext F_n02r47 349 0 2 :=
  (runD V_n02r47.down c_n02w97.down (by decide) (by decide))

private def F_n02r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (347, 3)]
private def I_n02r48 : List (ℕ × ℕ) := [(0, 1), (3, 430192054525812), (430192054525814, 430192054525815), (431177537511945, 431177537511946), (431177537511948, 861369592037757), (861369592037759, 861369592037760)]
private def V_n02r48 : PLift (RootOK F_n02r48 I_n02r48 = true) := ⟨by decide +kernel⟩
private def c_n02w98 : PLift ((go 2 F_n02r48 (pp F_n02r48) (ps F_n02r48) 349 0 I_n02r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n47 : Ext F_n02r48 349 0 2 :=
  (runD V_n02r48.down c_n02w98.down (by decide) (by decide))

private def F_n02r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (349, 1)]
private def I_n02r49 : List (ℕ × ℕ) := [(0, 1), (3, 3593170662), (3593170664, 3593170665), (3601580535, 3601580536), (3601580538, 7194751197), (7194751199, 7194751200)]
private def V_n02r49 : PLift (RootOK F_n02r49 I_n02r49 = true) := ⟨by decide +kernel⟩
private def c_n02w99 : PLift ((go 2 F_n02r49 (pp F_n02r49) (ps F_n02r49) 351 0 I_n02r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n48 : Ext F_n02r49 351 0 2 :=
  (runD V_n02r49.down c_n02w99.down (by decide) (by decide))

private def F_n02r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (349, 2)]
private def I_n02r50 : List (ℕ × ℕ) := [(0, 1), (3, 1254037118514), (1254037118516, 1254037118517), (1256951606715, 1256951606716), (1256951606718, 2510988725229), (2510988725231, 2510988725232)]
private def V_n02r50 : PLift (RootOK F_n02r50 I_n02r50 = true) := ⟨by decide +kernel⟩
private def c_n02w100 : PLift ((go 2 F_n02r50 (pp F_n02r50) (ps F_n02r50) 351 0 I_n02r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n49 : Ext F_n02r50 351 0 2 :=
  (runD V_n02r50.down c_n02w100.down (by decide) (by decide))

private def F_n02r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (349, 3)]
private def I_n02r51 : List (ℕ × ℕ) := [(0, 1), (3, 437658974918862), (437658974918864, 437658974918865), (438676110743535, 438676110743536), (438676110743538, 876335085662397), (876335085662399, 876335085662400)]
private def V_n02r51 : PLift (RootOK F_n02r51 I_n02r51 = true) := ⟨by decide +kernel⟩
private def c_n02w101 : PLift ((go 2 F_n02r51 (pp F_n02r51) (ps F_n02r51) 351 0 I_n02r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n50 : Ext F_n02r51 351 0 2 :=
  (runD V_n02r51.down c_n02w101.down (by decide) (by decide))

private def c_n02w102 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 351 353 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (353, 1)]
private def I_n02r52 : List (ℕ × ℕ) := [(0, 1), (3, 3634117530), (3634117532, 3634117533), (3642859395, 3642859396), (3642859398, 7276976925), (7276976927, 7276976928)]
private def V_n02r52 : PLift (RootOK F_n02r52 I_n02r52 = true) := ⟨by decide +kernel⟩
private def c_n02w103 : PLift ((go 2 F_n02r52 (pp F_n02r52) (ps F_n02r52) 355 0 I_n02r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n51 : Ext F_n02r52 355 0 2 :=
  (runD V_n02r52.down c_n02w103.down (by decide) (by decide))

private def F_n02r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (353, 2)]
private def I_n02r53 : List (ℕ × ℕ) := [(0, 1), (3, 1282864045578), (1282864045580, 1282864045581), (1285929366435, 1285929366436), (1285929366438, 2568793412013), (2568793412015, 2568793412016)]
private def V_n02r53 : PLift (RootOK F_n02r53 I_n02r53 = true) := ⟨by decide +kernel⟩
private def c_n02w104 : PLift ((go 2 F_n02r53 (pp F_n02r53) (ps F_n02r53) 355 0 I_n02r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n52 : Ext F_n02r53 355 0 2 :=
  (runD V_n02r53.down c_n02w104.down (by decide) (by decide))

private def F_n02r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (353, 3)]
private def I_n02r54 : List (ℕ × ℕ) := [(0, 1), (3, 452851028646522), (452851028646524, 452851028646525), (453933066351555, 453933066351556), (453933066351558, 906784094998077), (906784094998079, 906784094998080)]
private def V_n02r54 : PLift (RootOK F_n02r54 I_n02r54 = true) := ⟨by decide +kernel⟩
private def c_n02w105 : PLift ((go 2 F_n02r54 (pp F_n02r54) (ps F_n02r54) 355 0 I_n02r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n53 : Ext F_n02r54 355 0 2 :=
  (runD V_n02r54.down c_n02w105.down (by decide) (by decide))

private def c_n02w106 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 355 359 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (359, 1)]
private def I_n02r55 : List (ℕ × ℕ) := [(0, 1), (3, 3695537832), (3695537834, 3695537835), (3704777685, 3704777686), (3704777688, 7400315517), (7400315519, 7400315520)]
private def V_n02r55 : PLift (RootOK F_n02r55 I_n02r55 = true) := ⟨by decide +kernel⟩
private def c_n02w107 : PLift ((go 2 F_n02r55 (pp F_n02r55) (ps F_n02r55) 361 0 I_n02r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n54 : Ext F_n02r55 361 0 2 :=
  (runD V_n02r55.down c_n02w107.down (by decide) (by decide))

private def F_n02r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (359, 2)]
private def I_n02r56 : List (ℕ × ℕ) := [(0, 1), (3, 1326718639194), (1326718639196, 1326718639197), (1330015188915, 1330015188916), (1330015188918, 2656733828109), (2656733828111, 2656733828112)]
private def V_n02r56 : PLift (RootOK F_n02r56 I_n02r56 = true) := ⟨by decide +kernel⟩
private def c_n02w108 : PLift ((go 2 F_n02r56 (pp F_n02r56) (ps F_n02r56) 361 0 I_n02r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n55 : Ext F_n02r56 361 0 2 :=
  (runD V_n02r56.down c_n02w108.down (by decide) (by decide))

private def F_n02r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (359, 3)]
private def I_n02r57 : List (ℕ × ℕ) := [(0, 1), (3, 476292012028152), (476292012028154, 476292012028155), (477475452820485, 477475452820486), (477475452820488, 953767464848637), (953767464848639, 953767464848640)]
private def V_n02r57 : PLift (RootOK F_n02r57 I_n02r57 = true) := ⟨by decide +kernel⟩
private def c_n02w109 : PLift ((go 2 F_n02r57 (pp F_n02r57) (ps F_n02r57) 361 0 I_n02r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n56 : Ext F_n02r57 361 0 2 :=
  (runD V_n02r57.down c_n02w109.down (by decide) (by decide))

private def c_n02w110 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 361 367 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (367, 1)]
private def I_n02r58 : List (ℕ × ℕ) := [(0, 1), (3, 3777431568), (3777431570, 3777431571), (3787335405, 3787335406), (3787335408, 7564766973), (7564766975, 7564766976)]
private def V_n02r58 : PLift (RootOK F_n02r58 I_n02r58 = true) := ⟨by decide +kernel⟩
private def c_n02w111 : PLift ((go 2 F_n02r58 (pp F_n02r58) (ps F_n02r58) 369 0 I_n02r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n57 : Ext F_n02r58 369 0 2 :=
  (runD V_n02r58.down c_n02w111.down (by decide) (by decide))

private def F_n02r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (367, 2)]
private def I_n02r59 : List (ℕ × ℕ) := [(0, 1), (3, 1386337942986), (1386337942988, 1386337942989), (1389952093635, 1389952093636), (1389952093638, 2776290036621), (2776290036623, 2776290036624)]
private def V_n02r59 : PLift (RootOK F_n02r59 I_n02r59 = true) := ⟨by decide +kernel⟩
private def c_n02w112 : PLift ((go 2 F_n02r59 (pp F_n02r59) (ps F_n02r59) 369 0 I_n02r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n58 : Ext F_n02r59 369 0 2 :=
  (runD V_n02r59.down c_n02w112.down (by decide) (by decide))

private def F_n02r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (367, 3)]
private def I_n02r60 : List (ℕ × ℕ) := [(0, 1), (3, 508786045633392), (508786045633394, 508786045633395), (510112418364045, 510112418364046), (510112418364048, 1018898463997437), (1018898463997439, 1018898463997440)]
private def V_n02r60 : PLift (RootOK F_n02r60 I_n02r60 = true) := ⟨by decide +kernel⟩
private def c_n02w113 : PLift ((go 2 F_n02r60 (pp F_n02r60) (ps F_n02r60) 369 0 I_n02r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n59 : Ext F_n02r60 369 0 2 :=
  (runD V_n02r60.down c_n02w113.down (by decide) (by decide))

private def c_n02w114 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 369 373 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (373, 1)]
private def I_n02r61 : List (ℕ × ℕ) := [(0, 1), (3, 3838851870), (3838851872, 3838851873), (3849253695, 3849253696), (3849253698, 7688105565), (7688105567, 7688105568)]
private def V_n02r61 : PLift (RootOK F_n02r61 I_n02r61 = true) := ⟨by decide +kernel⟩
private def c_n02w115 : PLift ((go 2 F_n02r61 (pp F_n02r61) (ps F_n02r61) 375 0 I_n02r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n60 : Ext F_n02r61 375 0 2 :=
  (runD V_n02r61.down c_n02w115.down (by decide) (by decide))

private def F_n02r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (373, 2)]
private def I_n02r62 : List (ℕ × ℕ) := [(0, 1), (3, 1431912305058), (1431912305060, 1431912305061), (1435771628235, 1435771628236), (1435771628238, 2867683933293), (2867683933295, 2867683933296)]
private def V_n02r62 : PLift (RootOK F_n02r62 I_n02r62 = true) := ⟨by decide +kernel⟩
private def c_n02w116 : PLift ((go 2 F_n02r62 (pp F_n02r62) (ps F_n02r62) 375 0 I_n02r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n61 : Ext F_n02r62 375 0 2 :=
  (runD V_n02r62.down c_n02w116.down (by decide) (by decide))

private def F_n02r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (373, 3)]
private def I_n02r63 : List (ℕ × ℕ) := [(0, 1), (3, 534103310344182), (534103310344184, 534103310344185), (535542817331655, 535542817331656), (535542817331658, 1069646127675837), (1069646127675839, 1069646127675840)]
private def V_n02r63 : PLift (RootOK F_n02r63 I_n02r63 = true) := ⟨by decide +kernel⟩
private def c_n02w117 : PLift ((go 2 F_n02r63 (pp F_n02r63) (ps F_n02r63) 375 0 I_n02r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n62 : Ext F_n02r63 375 0 2 :=
  (runD V_n02r63.down c_n02w117.down (by decide) (by decide))

private def c_n02w118 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 375 379 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (379, 1)]
private def I_n02r64 : List (ℕ × ℕ) := [(0, 1), (3, 3900272172), (3900272174, 3900272175), (3911171985, 3911171986), (3911171988, 7811444157), (7811444159, 7811444160)]
private def V_n02r64 : PLift (RootOK F_n02r64 I_n02r64 = true) := ⟨by decide +kernel⟩
private def c_n02w119 : PLift ((go 2 F_n02r64 (pp F_n02r64) (ps F_n02r64) 381 0 I_n02r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n63 : Ext F_n02r64 381 0 2 :=
  (runD V_n02r64.down c_n02w119.down (by decide) (by decide))

private def F_n02r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (379, 2)]
private def I_n02r65 : List (ℕ × ℕ) := [(0, 1), (3, 1478223710754), (1478223710756, 1478223710757), (1482334182315, 1482334182316), (1482334182318, 2960557893069), (2960557893071, 2960557893072)]
private def V_n02r65 : PLift (RootOK F_n02r65 I_n02r65 = true) := ⟨by decide +kernel⟩
private def c_n02w120 : PLift ((go 2 F_n02r65 (pp F_n02r65) (ps F_n02r65) 381 0 I_n02r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n64 : Ext F_n02r65 381 0 2 :=
  (runD V_n02r65.down c_n02w120.down (by decide) (by decide))

private def F_n02r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (379, 3)]
private def I_n02r66 : List (ℕ × ℕ) := [(0, 1), (3, 560246806933332), (560246806933334, 560246806933335), (561804655097385, 561804655097386), (561804655097388, 1122051462030717), (1122051462030719, 1122051462030720)]
private def V_n02r66 : PLift (RootOK F_n02r66 I_n02r66 = true) := ⟨by decide +kernel⟩
private def c_n02w121 : PLift ((go 2 F_n02r66 (pp F_n02r66) (ps F_n02r66) 381 0 I_n02r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n65 : Ext F_n02r66 381 0 2 :=
  (runD V_n02r66.down c_n02w121.down (by decide) (by decide))

private def c_n02w122 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 381 383 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (383, 1)]
private def I_n02r67 : List (ℕ × ℕ) := [(0, 1), (3, 3941219040), (3941219042, 3941219043), (3952450845, 3952450846), (3952450848, 7893669885), (7893669887, 7893669888)]
private def V_n02r67 : PLift (RootOK F_n02r67 I_n02r67 = true) := ⟨by decide +kernel⟩
private def c_n02w123 : PLift ((go 2 F_n02r67 (pp F_n02r67) (ps F_n02r67) 385 0 I_n02r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n66 : Ext F_n02r67 385 0 2 :=
  (runD V_n02r67.down c_n02w123.down (by decide) (by decide))

private def F_n02r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (383, 2)]
private def I_n02r68 : List (ℕ × ℕ) := [(0, 1), (3, 1509507449898), (1509507449900, 1509507449901), (1513788673635, 1513788673636), (1513788673638, 3023296123533), (3023296123535, 3023296123536)]
private def V_n02r68 : PLift (RootOK F_n02r68 I_n02r68 = true) := ⟨by decide +kernel⟩
private def c_n02w124 : PLift ((go 2 F_n02r68 (pp F_n02r68) (ps F_n02r68) 385 0 I_n02r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n67 : Ext F_n02r68 385 0 2 :=
  (runD V_n02r68.down c_n02w124.down (by decide) (by decide))

private def F_n02r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (383, 3)]
private def I_n02r69 : List (ℕ × ℕ) := [(0, 1), (3, 578141373868512), (578141373868514, 578141373868515), (579781062002205, 579781062002206), (579781062002208, 1157922435870717), (1157922435870719, 1157922435870720)]
private def V_n02r69 : PLift (RootOK F_n02r69 I_n02r69 = true) := ⟨by decide +kernel⟩
private def c_n02w125 : PLift ((go 2 F_n02r69 (pp F_n02r69) (ps F_n02r69) 385 0 I_n02r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n68 : Ext F_n02r69 385 0 2 :=
  (runD V_n02r69.down c_n02w125.down (by decide) (by decide))

private def c_n02w126 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 385 389 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (389, 1)]
private def I_n02r70 : List (ℕ × ℕ) := [(0, 1), (3, 4002639342), (4002639344, 4002639345), (4014369135, 4014369136), (4014369138, 8017008477), (8017008479, 8017008480)]
private def V_n02r70 : PLift (RootOK F_n02r70 I_n02r70 = true) := ⟨by decide +kernel⟩
private def c_n02w127 : PLift ((go 2 F_n02r70 (pp F_n02r70) (ps F_n02r70) 391 0 I_n02r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n69 : Ext F_n02r70 391 0 2 :=
  (runD V_n02r70.down c_n02w127.down (by decide) (by decide))

private def F_n02r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (389, 2)]
private def I_n02r71 : List (ℕ × ℕ) := [(0, 1), (3, 1557047261634), (1557047261636, 1557047261637), (1561589593515, 1561589593516), (1561589593518, 3118636855149), (3118636855151, 3118636855152)]
private def V_n02r71 : PLift (RootOK F_n02r71 I_n02r71 = true) := ⟨by decide +kernel⟩
private def c_n02w128 : PLift ((go 2 F_n02r71 (pp F_n02r71) (ps F_n02r71) 391 0 I_n02r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n70 : Ext F_n02r71 391 0 2 :=
  (runD V_n02r71.down c_n02w128.down (by decide) (by decide))

private def F_n02r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (389, 3)]
private def I_n02r72 : List (ℕ × ℕ) := [(0, 1), (3, 605691405333222), (605691405333224, 605691405333225), (607458351877335, 607458351877336), (607458351877338, 1213149757210557), (1213149757210559, 1213149757210560)]
private def V_n02r72 : PLift (RootOK F_n02r72 I_n02r72 = true) := ⟨by decide +kernel⟩
private def c_n02w129 : PLift ((go 2 F_n02r72 (pp F_n02r72) (ps F_n02r72) 391 0 I_n02r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n71 : Ext F_n02r72 391 0 2 :=
  (runD V_n02r72.down c_n02w129.down (by decide) (by decide))

private def c_n02w130 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 391 397 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (397, 1)]
private def I_n02r73 : List (ℕ × ℕ) := [(0, 1), (3, 4084533078), (4084533080, 4084533081), (4096926855, 4096926856), (4096926858, 8181459933), (8181459935, 8181459936)]
private def V_n02r73 : PLift (RootOK F_n02r73 I_n02r73 = true) := ⟨by decide +kernel⟩
private def c_n02w131 : PLift ((go 2 F_n02r73 (pp F_n02r73) (ps F_n02r73) 399 0 I_n02r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n72 : Ext F_n02r73 399 0 2 :=
  (runD V_n02r73.down c_n02w131.down (by decide) (by decide))

private def F_n02r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (397, 2)]
private def I_n02r74 : List (ℕ × ℕ) := [(0, 1), (3, 1621580189586), (1621580189588, 1621580189589), (1626479961435, 1626479961436), (1626479961438, 3248060151021), (3248060151023, 3248060151024)]
private def V_n02r74 : PLift (RootOK F_n02r74 I_n02r74 = true) := ⟨by decide +kernel⟩
private def c_n02w132 : PLift ((go 2 F_n02r74 (pp F_n02r74) (ps F_n02r74) 399 0 I_n02r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n73 : Ext F_n02r74 399 0 2 :=
  (runD V_n02r74.down c_n02w132.down (by decide) (by decide))

private def F_n02r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (397, 3)]
private def I_n02r75 : List (ℕ × ℕ) := [(0, 1), (3, 643767355823262), (643767355823264, 643767355823265), (645712544689695, 645712544689696), (645712544689698, 1289479900512957), (1289479900512959, 1289479900512960)]
private def V_n02r75 : PLift (RootOK F_n02r75 I_n02r75 = true) := ⟨by decide +kernel⟩
private def c_n02w133 : PLift ((go 2 F_n02r75 (pp F_n02r75) (ps F_n02r75) 399 0 I_n02r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n74 : Ext F_n02r75 399 0 2 :=
  (runD V_n02r75.down c_n02w133.down (by decide) (by decide))

private def c_n02w134 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 399 401 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (401, 1)]
private def I_n02r76 : List (ℕ × ℕ) := [(0, 1), (3, 4125479946), (4125479948, 4125479949), (4138205715, 4138205716), (4138205718, 8263685661), (8263685663, 8263685664)]
private def V_n02r76 : PLift (RootOK F_n02r76 I_n02r76 = true) := ⟨by decide +kernel⟩
private def c_n02w135 : PLift ((go 2 F_n02r76 (pp F_n02r76) (ps F_n02r76) 403 0 I_n02r76 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n75 : Ext F_n02r76 403 0 2 :=
  (runD V_n02r76.down c_n02w135.down (by decide) (by decide))

private def F_n02r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (401, 2)]
private def I_n02r77 : List (ℕ × ℕ) := [(0, 1), (3, 1654338015978), (1654338015980, 1654338015981), (1659420491715, 1659420491716), (1659420491718, 3313758507693), (3313758507695, 3313758507696)]
private def V_n02r77 : PLift (RootOK F_n02r77 I_n02r77 = true) := ⟨by decide +kernel⟩
private def c_n02w136 : PLift ((go 2 F_n02r77 (pp F_n02r77) (ps F_n02r77) 403 0 I_n02r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n76 : Ext F_n02r77 403 0 2 :=
  (runD V_n02r77.down c_n02w136.down (by decide) (by decide))

private def F_n02r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (401, 3)]
private def I_n02r78 : List (ℕ × ℕ) := [(0, 1), (3, 663389564964810), (663389564964812, 663389564964813), (665427617177715, 665427617177716), (665427617177718, 1328817182142525), (1328817182142527, 1328817182142528)]
private def V_n02r78 : PLift (RootOK F_n02r78 I_n02r78 = true) := ⟨by decide +kernel⟩
private def c_n02w137 : PLift ((go 2 F_n02r78 (pp F_n02r78) (ps F_n02r78) 403 0 I_n02r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n77 : Ext F_n02r78 403 0 2 :=
  (runD V_n02r78.down c_n02w137.down (by decide) (by decide))

private def c_n02w138 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 403 409 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (409, 1)]
private def I_n02r79 : List (ℕ × ℕ) := [(0, 1), (3, 4207373682), (4207373684, 4207373685), (4220763435, 4220763436), (4220763438, 8428137117), (8428137119, 8428137120)]
private def V_n02r79 : PLift (RootOK F_n02r79 I_n02r79 = true) := ⟨by decide +kernel⟩
private def c_n02w139 : PLift ((go 2 F_n02r79 (pp F_n02r79) (ps F_n02r79) 411 0 I_n02r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n78 : Ext F_n02r79 411 0 2 :=
  (runD V_n02r79.down c_n02w139.down (by decide) (by decide))

private def F_n02r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (409, 2)]
private def I_n02r80 : List (ℕ × ℕ) := [(0, 1), (3, 1720836393594), (1720836393596, 1720836393597), (1726292244915, 1726292244916), (1726292244918, 3447128638509), (3447128638511, 3447128638512)]
private def V_n02r80 : PLift (RootOK F_n02r80 I_n02r80 = true) := ⟨by decide +kernel⟩
private def c_n02w140 : PLift ((go 2 F_n02r80 (pp F_n02r80) (ps F_n02r80) 411 0 I_n02r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n79 : Ext F_n02r80 411 0 2 :=
  (runD V_n02r80.down c_n02w140.down (by decide) (by decide))

private def F_n02r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (409, 3)]
private def I_n02r81 : List (ℕ × ℕ) := [(0, 1), (3, 703822105537602), (703822105537604, 703822105537605), (706053528170235, 706053528170236), (706053528170238, 1409875633707837), (1409875633707839, 1409875633707840)]
private def V_n02r81 : PLift (RootOK F_n02r81 I_n02r81 = true) := ⟨by decide +kernel⟩
private def c_n02w141 : PLift ((go 2 F_n02r81 (pp F_n02r81) (ps F_n02r81) 411 0 I_n02r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n80 : Ext F_n02r81 411 0 2 :=
  (runD V_n02r81.down c_n02w141.down (by decide) (by decide))

private def c_n02w142 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 411 419 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (419, 1)]
private def I_n02r82 : List (ℕ × ℕ) := [(0, 1), (3, 4309740852), (4309740854, 4309740855), (4323960585, 4323960586), (4323960588, 8633701437), (8633701439, 8633701440)]
private def V_n02r82 : PLift (RootOK F_n02r82 I_n02r82 = true) := ⟨by decide +kernel⟩
private def c_n02w143 : PLift ((go 2 F_n02r82 (pp F_n02r82) (ps F_n02r82) 421 0 I_n02r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n81 : Ext F_n02r82 421 0 2 :=
  (runD V_n02r82.down c_n02w143.down (by decide) (by decide))

private def F_n02r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (419, 2)]
private def I_n02r83 : List (ℕ × ℕ) := [(0, 1), (3, 1805801974674), (1805801974676, 1805801974677), (1811739485115, 1811739485116), (1811739485118, 3617541459789), (3617541459791, 3617541459792)]
private def V_n02r83 : PLift (RootOK F_n02r83 I_n02r83 = true) := ⟨by decide +kernel⟩
private def c_n02w144 : PLift ((go 2 F_n02r83 (pp F_n02r83) (ps F_n02r83) 421 0 I_n02r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n82 : Ext F_n02r83 421 0 2 :=
  (runD V_n02r83.down c_n02w144.down (by decide) (by decide))

private def F_n02r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (419, 3)]
private def I_n02r84 : List (ℕ × ℕ) := [(0, 1), (3, 756631047946092), (756631047946094, 756631047946095), (759118844263185, 759118844263186), (759118844263188, 1515749892209277), (1515749892209279, 1515749892209280)]
private def V_n02r84 : PLift (RootOK F_n02r84 I_n02r84 = true) := ⟨by decide +kernel⟩
private def c_n02w145 : PLift ((go 2 F_n02r84 (pp F_n02r84) (ps F_n02r84) 421 0 I_n02r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n83 : Ext F_n02r84 421 0 2 :=
  (runD V_n02r84.down c_n02w145.down (by decide) (by decide))

private def F_n02r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (421, 1)]
private def I_n02r85 : List (ℕ × ℕ) := [(0, 1), (3, 4330214286), (4330214288, 4330214289), (4344600015, 4344600016), (4344600018, 8674814301), (8674814303, 8674814304)]
private def V_n02r85 : PLift (RootOK F_n02r85 I_n02r85 = true) := ⟨by decide +kernel⟩
private def c_n02w146 : PLift ((go 2 F_n02r85 (pp F_n02r85) (ps F_n02r85) 423 0 I_n02r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n84 : Ext F_n02r85 423 0 2 :=
  (runD V_n02r85.down c_n02w146.down (by decide) (by decide))

private def F_n02r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (421, 2)]
private def I_n02r86 : List (ℕ × ℕ) := [(0, 1), (3, 1823040772098), (1823040772100, 1823040772101), (1829076606315, 1829076606316), (1829076606318, 3652117378413), (3652117378415, 3652117378416)]
private def V_n02r86 : PLift (RootOK F_n02r86 I_n02r86 = true) := ⟨by decide +kernel⟩
private def c_n02w147 : PLift ((go 2 F_n02r86 (pp F_n02r86) (ps F_n02r86) 423 0 I_n02r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n85 : Ext F_n02r86 423 0 2 :=
  (runD V_n02r86.down c_n02w147.down (by decide) (by decide))

private def F_n02r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (421, 3)]
private def I_n02r87 : List (ℕ × ℕ) := [(0, 1), (3, 767500185610950), (767500185610952, 767500185610953), (770041251258615, 770041251258616), (770041251258618, 1537541436869565), (1537541436869567, 1537541436869568)]
private def V_n02r87 : PLift (RootOK F_n02r87 I_n02r87 = true) := ⟨by decide +kernel⟩
private def c_n02w148 : PLift ((go 2 F_n02r87 (pp F_n02r87) (ps F_n02r87) 423 0 I_n02r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n86 : Ext F_n02r87 423 0 2 :=
  (runD V_n02r87.down c_n02w148.down (by decide) (by decide))

private def c_n02w149 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 423 431 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (431, 1)]
private def I_n02r88 : List (ℕ × ℕ) := [(0, 1), (3, 4432581456), (4432581458, 4432581459), (4447797165, 4447797166), (4447797168, 8880378621), (8880378623, 8880378624)]
private def V_n02r88 : PLift (RootOK F_n02r88 I_n02r88 = true) := ⟨by decide +kernel⟩
private def c_n02w150 : PLift ((go 2 F_n02r88 (pp F_n02r88) (ps F_n02r88) 433 0 I_n02r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n87 : Ext F_n02r88 433 0 2 :=
  (runD V_n02r88.down c_n02w150.down (by decide) (by decide))

private def F_n02r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (431, 2)]
private def I_n02r89 : List (ℕ × ℕ) := [(0, 1), (3, 1910463165258), (1910463165260, 1910463165261), (1917000578115, 1917000578116), (1917000578118, 3827463743373), (3827463743375, 3827463743376)]
private def V_n02r89 : PLift (RootOK F_n02r89 I_n02r89 = true) := ⟨by decide +kernel⟩
private def c_n02w151 : PLift ((go 2 F_n02r89 (pp F_n02r89) (ps F_n02r89) 433 0 I_n02r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n88 : Ext F_n02r89 433 0 2 :=
  (runD V_n02r89.down c_n02w151.down (by decide) (by decide))

private def F_n02r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (431, 3)]
private def I_n02r90 : List (ℕ × ℕ) := [(0, 1), (3, 823409644783920), (823409644783922, 823409644783923), (826227249167565, 826227249167566), (826227249167568, 1649636893951485), (1649636893951487, 1649636893951488)]
private def V_n02r90 : PLift (RootOK F_n02r90 I_n02r90 = true) := ⟨by decide +kernel⟩
private def c_n02w152 : PLift ((go 2 F_n02r90 (pp F_n02r90) (ps F_n02r90) 433 0 I_n02r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n89 : Ext F_n02r90 433 0 2 :=
  (runD V_n02r90.down c_n02w152.down (by decide) (by decide))

private def F_n02r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (433, 1)]
private def I_n02r91 : List (ℕ × ℕ) := [(0, 1), (3, 4453054890), (4453054892, 4453054893), (4468436595, 4468436596), (4468436598, 8921491485), (8921491487, 8921491488)]
private def V_n02r91 : PLift (RootOK F_n02r91 I_n02r91 = true) := ⟨by decide +kernel⟩
private def c_n02w153 : PLift ((go 2 F_n02r91 (pp F_n02r91) (ps F_n02r91) 435 0 I_n02r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n90 : Ext F_n02r91 435 0 2 :=
  (runD V_n02r91.down c_n02w153.down (by decide) (by decide))

private def F_n02r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (433, 2)]
private def I_n02r92 : List (ℕ × ℕ) := [(0, 1), (3, 1928193325098), (1928193325100, 1928193325101), (1934833045635, 1934833045636), (1934833045638, 3863026370733), (3863026370735, 3863026370736)]
private def V_n02r92 : PLift (RootOK F_n02r92 I_n02r92 = true) := ⟨by decide +kernel⟩
private def c_n02w154 : PLift ((go 2 F_n02r92 (pp F_n02r92) (ps F_n02r92) 435 0 I_n02r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n91 : Ext F_n02r92 435 0 2 :=
  (runD V_n02r92.down c_n02w154.down (by decide) (by decide))

private def F_n02r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (433, 3)]
private def I_n02r93 : List (ℕ × ℕ) := [(0, 1), (3, 834907730325162), (834907730325164, 834907730325165), (837782708759955, 837782708759956), (837782708759958, 1672690439085117), (1672690439085119, 1672690439085120)]
private def V_n02r93 : PLift (RootOK F_n02r93 I_n02r93 = true) := ⟨by decide +kernel⟩
private def c_n02w155 : PLift ((go 2 F_n02r93 (pp F_n02r93) (ps F_n02r93) 435 0 I_n02r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n92 : Ext F_n02r93 435 0 2 :=
  (runD V_n02r93.down c_n02w155.down (by decide) (by decide))

private def c_n02w156 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 435 439 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (439, 1)]
private def I_n02r94 : List (ℕ × ℕ) := [(0, 1), (3, 4514475192), (4514475194, 4514475195), (4530354885, 4530354886), (4530354888, 9044830077), (9044830079, 9044830080)]
private def V_n02r94 : PLift (RootOK F_n02r94 I_n02r94 = true) := ⟨by decide +kernel⟩
private def c_n02w157 : PLift ((go 2 F_n02r94 (pp F_n02r94) (ps F_n02r94) 441 0 I_n02r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n93 : Ext F_n02r94 441 0 2 :=
  (runD V_n02r94.down c_n02w157.down (by decide) (by decide))

private def F_n02r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (439, 2)]
private def I_n02r95 : List (ℕ × ℕ) := [(0, 1), (3, 1981875167034), (1981875167036, 1981875167037), (1988825794515, 1988825794516), (1988825794518, 3970700961549), (3970700961551, 3970700961552)]
private def V_n02r95 : PLift (RootOK F_n02r95 I_n02r95 = true) := ⟨by decide +kernel⟩
private def c_n02w158 : PLift ((go 2 F_n02r95 (pp F_n02r95) (ps F_n02r95) 441 0 I_n02r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n94 : Ext F_n02r95 441 0 2 :=
  (runD V_n02r95.down c_n02w158.down (by decide) (by decide))

private def F_n02r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (439, 3)]
private def I_n02r96 : List (ℕ × ℕ) := [(0, 1), (3, 870043218885672), (870043218885674, 870043218885675), (873094523792085, 873094523792086), (873094523792088, 1743137742677757), (1743137742677759, 1743137742677760)]
private def V_n02r96 : PLift (RootOK F_n02r96 I_n02r96 = true) := ⟨by decide +kernel⟩
private def c_n02w159 : PLift ((go 2 F_n02r96 (pp F_n02r96) (ps F_n02r96) 441 0 I_n02r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n95 : Ext F_n02r96 441 0 2 :=
  (runD V_n02r96.down c_n02w159.down (by decide) (by decide))

private def c_n02w160 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 441 443 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (443, 1)]
private def I_n02r97 : List (ℕ × ℕ) := [(0, 1), (3, 4555422060), (4555422062, 4555422063), (4571633745, 4571633746), (4571633748, 9127055805), (9127055807, 9127055808)]
private def V_n02r97 : PLift (RootOK F_n02r97 I_n02r97 = true) := ⟨by decide +kernel⟩
private def c_n02w161 : PLift ((go 2 F_n02r97 (pp F_n02r97) (ps F_n02r97) 445 0 I_n02r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n96 : Ext F_n02r97 445 0 2 :=
  (runD V_n02r97.down c_n02w161.down (by decide) (by decide))

private def F_n02r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (443, 2)]
private def I_n02r98 : List (ℕ × ℕ) := [(0, 1), (3, 2018072530338), (2018072530340, 2018072530341), (2025233749035, 2025233749036), (2025233749038, 4043306279373), (4043306279375, 4043306279376)]
private def V_n02r98 : PLift (RootOK F_n02r98 I_n02r98 = true) := ⟨by decide +kernel⟩
private def c_n02w162 : PLift ((go 2 F_n02r98 (pp F_n02r98) (ps F_n02r98) 445 0 I_n02r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n97 : Ext F_n02r98 445 0 2 :=
  (runD V_n02r98.down c_n02w162.down (by decide) (by decide))

private def F_n02r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (443, 3)]
private def I_n02r99 : List (ℕ × ℕ) := [(0, 1), (3, 894006151497492), (894006151497494, 894006151497495), (897178550822505, 897178550822506), (897178550822508, 1791184702319997), (1791184702319999, 1791184702320000)]
private def V_n02r99 : PLift (RootOK F_n02r99 I_n02r99 = true) := ⟨by decide +kernel⟩
private def c_n02w163 : PLift ((go 2 F_n02r99 (pp F_n02r99) (ps F_n02r99) 445 0 I_n02r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n98 : Ext F_n02r99 445 0 2 :=
  (runD V_n02r99.down c_n02w163.down (by decide) (by decide))

private def c_n02w164 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 445 449 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (449, 1)]
private def I_n02r100 : List (ℕ × ℕ) := [(0, 1), (3, 4616842362), (4616842364, 4616842365), (4633552035, 4633552036), (4633552038, 9250394397), (9250394399, 9250394400)]
private def V_n02r100 : PLift (RootOK F_n02r100 I_n02r100 = true) := ⟨by decide +kernel⟩
private def c_n02w165 : PLift ((go 2 F_n02r100 (pp F_n02r100) (ps F_n02r100) 451 0 I_n02r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n99 : Ext F_n02r100 451 0 2 :=
  (runD V_n02r100.down c_n02w165.down (by decide) (by decide))

private def F_n02r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (449, 2)]
private def I_n02r101 : List (ℕ × ℕ) := [(0, 1), (3, 2072982778314), (2072982778316, 2072982778317), (2080464863715, 2080464863716), (2080464863718, 4153447642029), (4153447642031, 4153447642032)]
private def V_n02r101 : PLift (RootOK F_n02r101 I_n02r101 = true) := ⟨by decide +kernel⟩
private def c_n02w166 : PLift ((go 2 F_n02r101 (pp F_n02r101) (ps F_n02r101) 451 0 I_n02r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n100 : Ext F_n02r101 451 0 2 :=
  (runD V_n02r101.down c_n02w166.down (by decide) (by decide))

private def F_n02r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (449, 3)]
private def I_n02r102 : List (ℕ × ℕ) := [(0, 1), (3, 930769288020762), (930769288020764, 930769288020765), (934128723808035, 934128723808036), (934128723808038, 1864898011828797), (1864898011828799, 1864898011828800)]
private def V_n02r102 : PLift (RootOK F_n02r102 I_n02r102 = true) := ⟨by decide +kernel⟩
private def c_n02w167 : PLift ((go 2 F_n02r102 (pp F_n02r102) (ps F_n02r102) 451 0 I_n02r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n101 : Ext F_n02r102 451 0 2 :=
  (runD V_n02r102.down c_n02w167.down (by decide) (by decide))

private def c_n02w168 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 451 457 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (457, 1)]
private def I_n02r103 : List (ℕ × ℕ) := [(0, 1), (3, 4698736098), (4698736100, 4698736101), (4716109755, 4716109756), (4716109758, 9414845853), (9414845855, 9414845856)]
private def V_n02r103 : PLift (RootOK F_n02r103 I_n02r103 = true) := ⟨by decide +kernel⟩
private def c_n02w169 : PLift ((go 2 F_n02r103 (pp F_n02r103) (ps F_n02r103) 459 0 I_n02r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n102 : Ext F_n02r103 459 0 2 :=
  (runD V_n02r103.down c_n02w169.down (by decide) (by decide))

private def F_n02r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (457, 2)]
private def I_n02r104 : List (ℕ × ℕ) := [(0, 1), (3, 2147342954586), (2147342954588, 2147342954589), (2155262158035, 2155262158036), (2155262158038, 4302605112621), (4302605112623, 4302605112624)]
private def V_n02r104 : PLift (RootOK F_n02r104 I_n02r104 = true) := ⟨by decide +kernel⟩
private def c_n02w170 : PLift ((go 2 F_n02r104 (pp F_n02r104) (ps F_n02r104) 459 0 I_n02r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n103 : Ext F_n02r104 459 0 2 :=
  (runD V_n02r104.down c_n02w170.down (by decide) (by decide))

private def F_n02r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (457, 3)]
private def I_n02r105 : List (ℕ × ℕ) := [(0, 1), (3, 981335750803602), (981335750803604, 981335750803605), (984954806221995, 984954806221996), (984954806221998, 1966290557025597), (1966290557025599, 1966290557025600)]
private def V_n02r105 : PLift (RootOK F_n02r105 I_n02r105 = true) := ⟨by decide +kernel⟩
private def c_n02w171 : PLift ((go 2 F_n02r105 (pp F_n02r105) (ps F_n02r105) 459 0 I_n02r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n104 : Ext F_n02r105 459 0 2 :=
  (runD V_n02r105.down c_n02w171.down (by decide) (by decide))

private def c_n02w172 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 459 461 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (461, 1)]
private def I_n02r106 : List (ℕ × ℕ) := [(0, 1), (3, 4739682966), (4739682968, 4739682969), (4757388615, 4757388616), (4757388618, 9497071581), (9497071583, 9497071584)]
private def V_n02r106 : PLift (RootOK F_n02r106 I_n02r106 = true) := ⟨by decide +kernel⟩
private def c_n02w173 : PLift ((go 2 F_n02r106 (pp F_n02r106) (ps F_n02r106) 463 0 I_n02r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n105 : Ext F_n02r106 463 0 2 :=
  (runD V_n02r106.down c_n02w173.down (by decide) (by decide))

private def F_n02r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (461, 2)]
private def I_n02r107 : List (ℕ × ℕ) := [(0, 1), (3, 2185014405138), (2185014405140, 2185014405141), (2193156151515, 2193156151516), (2193156151518, 4378170556653), (4378170556655, 4378170556656)]
private def V_n02r107 : PLift (RootOK F_n02r107 I_n02r107 = true) := ⟨by decide +kernel⟩
private def c_n02w174 : PLift ((go 2 F_n02r107 (pp F_n02r107) (ps F_n02r107) 463 0 I_n02r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n106 : Ext F_n02r107 463 0 2 :=
  (runD V_n02r107.down c_n02w174.down (by decide) (by decide))

private def F_n02r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (461, 3)]
private def I_n02r108 : List (ℕ × ℕ) := [(0, 1), (3, 1007291661326430), (1007291661326432, 1007291661326433), (1011044985848415, 1011044985848416), (1011044985848418, 2018336647174845), (2018336647174847, 2018336647174848)]
private def V_n02r108 : PLift (RootOK F_n02r108 I_n02r108 = true) := ⟨by decide +kernel⟩
private def c_n02w175 : PLift ((go 2 F_n02r108 (pp F_n02r108) (ps F_n02r108) 463 0 I_n02r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n107 : Ext F_n02r108 463 0 2 :=
  (runD V_n02r108.down c_n02w175.down (by decide) (by decide))

private def F_n02r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (463, 1)]
private def I_n02r109 : List (ℕ × ℕ) := [(0, 1), (3, 4760156400), (4760156402, 4760156403), (4778028045, 4778028046), (4778028048, 9538184445), (9538184447, 9538184448)]
private def V_n02r109 : PLift (RootOK F_n02r109 I_n02r109 = true) := ⟨by decide +kernel⟩
private def c_n02w176 : PLift ((go 2 F_n02r109 (pp F_n02r109) (ps F_n02r109) 465 0 I_n02r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n108 : Ext F_n02r109 465 0 2 :=
  (runD V_n02r109.down c_n02w176.down (by decide) (by decide))

private def F_n02r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (463, 2)]
private def I_n02r110 : List (ℕ × ℕ) := [(0, 1), (3, 2203972971018), (2203972971020, 2203972971021), (2212226984835, 2212226984836), (2212226984838, 4416199955853), (4416199955855, 4416199955856)]
private def V_n02r110 : PLift (RootOK F_n02r110 I_n02r110 = true) := ⟨by decide +kernel⟩
private def c_n02w177 : PLift ((go 2 F_n02r110 (pp F_n02r110) (ps F_n02r110) 465 0 I_n02r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n109 : Ext F_n02r110 465 0 2 :=
  (runD V_n02r110.down c_n02w177.down (by decide) (by decide))

private def F_n02r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (463, 3)]
private def I_n02r111 : List (ℕ × ℕ) := [(0, 1), (3, 1020439506139152), (1020439506139154, 1020439506139155), (1024261093978605, 1024261093978606), (1024261093978608, 2044700600117757), (2044700600117759, 2044700600117760)]
private def V_n02r111 : PLift (RootOK F_n02r111 I_n02r111 = true) := ⟨by decide +kernel⟩
private def c_n02w178 : PLift ((go 2 F_n02r111 (pp F_n02r111) (ps F_n02r111) 465 0 I_n02r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n110 : Ext F_n02r111 465 0 2 :=
  (runD V_n02r111.down c_n02w178.down (by decide) (by decide))

private def c_n02w179 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 465 467 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (467, 1)]
private def I_n02r112 : List (ℕ × ℕ) := [(0, 1), (3, 4801103268), (4801103270, 4801103271), (4819306905, 4819306906), (4819306908, 9620410173), (9620410175, 9620410176)]
private def V_n02r112 : PLift (RootOK F_n02r112 I_n02r112 = true) := ⟨by decide +kernel⟩
private def c_n02w180 : PLift ((go 2 F_n02r112 (pp F_n02r112) (ps F_n02r112) 469 0 I_n02r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n111 : Ext F_n02r112 469 0 2 :=
  (runD V_n02r112.down c_n02w180.down (by decide) (by decide))

private def F_n02r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (467, 2)]
private def I_n02r113 : List (ℕ × ℕ) := [(0, 1), (3, 2242135783986), (2242135783988, 2242135783989), (2250616324635, 2250616324636), (2250616324638, 4492752108621), (4492752108623, 4492752108624)]
private def V_n02r113 : PLift (RootOK F_n02r113 I_n02r113 = true) := ⟨by decide +kernel⟩
private def c_n02w181 : PLift ((go 2 F_n02r113 (pp F_n02r113) (ps F_n02r113) 469 0 I_n02r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n112 : Ext F_n02r113 469 0 2 :=
  (runD V_n02r113.down c_n02w181.down (by decide) (by decide))

private def F_n02r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (467, 3)]
private def I_n02r114 : List (ℕ × ℕ) := [(0, 1), (3, 1047077431679292), (1047077431679294, 1047077431679295), (1051037823604545, 1051037823604546), (1051037823604548, 2098115255283837), (2098115255283839, 2098115255283840)]
private def V_n02r114 : PLift (RootOK F_n02r114 I_n02r114 = true) := ⟨by decide +kernel⟩
private def c_n02w182 : PLift ((go 2 F_n02r114 (pp F_n02r114) (ps F_n02r114) 469 0 I_n02r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n113 : Ext F_n02r114 469 0 2 :=
  (runD V_n02r114.down c_n02w182.down (by decide) (by decide))

private def c_n02w183 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 469 479 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (479, 1)]
private def I_n02r115 : List (ℕ × ℕ) := [(0, 1), (3, 4923943872), (4923943874, 4923943875), (4943143485, 4943143486), (4943143488, 9867087357), (9867087359, 9867087360)]
private def V_n02r115 : PLift (RootOK F_n02r115 I_n02r115 = true) := ⟨by decide +kernel⟩
private def c_n02w184 : PLift ((go 2 F_n02r115 (pp F_n02r115) (ps F_n02r115) 481 0 I_n02r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n114 : Ext F_n02r115 481 0 2 :=
  (runD V_n02r115.down c_n02w184.down (by decide) (by decide))

private def F_n02r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (479, 2)]
private def I_n02r116 : List (ℕ × ℕ) := [(0, 1), (3, 2358589672554), (2358589672556, 2358589672557), (2367765729315, 2367765729316), (2367765729318, 4726355401869), (4726355401871, 4726355401872)]
private def V_n02r116 : PLift (RootOK F_n02r116 I_n02r116 = true) := ⟨by decide +kernel⟩
private def c_n02w185 : PLift ((go 2 F_n02r116 (pp F_n02r116) (ps F_n02r116) 481 0 I_n02r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n115 : Ext F_n02r116 481 0 2 :=
  (runD V_n02r116.down c_n02w185.down (by decide) (by decide))

private def F_n02r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (479, 3)]
private def I_n02r117 : List (ℕ × ℕ) := [(0, 1), (3, 1129764473711232), (1129764473711234, 1129764473711235), (1134159784341885, 1134159784341886), (1134159784341888, 2263924258053117), (2263924258053119, 2263924258053120)]
private def V_n02r117 : PLift (RootOK F_n02r117 I_n02r117 = true) := ⟨by decide +kernel⟩
private def c_n02w186 : PLift ((go 2 F_n02r117 (pp F_n02r117) (ps F_n02r117) 481 0 I_n02r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n116 : Ext F_n02r117 481 0 2 :=
  (runD V_n02r117.down c_n02w186.down (by decide) (by decide))

private def c_n02w187 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 481 487 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (487, 1)]
private def I_n02r118 : List (ℕ × ℕ) := [(0, 1), (3, 5005837608), (5005837610, 5005837611), (5025701205, 5025701206), (5025701208, 10031538813), (10031538815, 10031538816)]
private def V_n02r118 : PLift (RootOK F_n02r118 I_n02r118 = true) := ⟨by decide +kernel⟩
private def c_n02w188 : PLift ((go 2 F_n02r118 (pp F_n02r118) (ps F_n02r118) 489 0 I_n02r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n117 : Ext F_n02r118 489 0 2 :=
  (runD V_n02r118.down c_n02w188.down (by decide) (by decide))

private def F_n02r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (487, 2)]
private def I_n02r119 : List (ℕ × ℕ) := [(0, 1), (3, 2437863472986), (2437863472988, 2437863472989), (2447516486835, 2447516486836), (2447516486838, 4885379959821), (4885379959823, 4885379959824)]
private def V_n02r119 : PLift (RootOK F_n02r119 I_n02r119 = true) := ⟨by decide +kernel⟩
private def c_n02w189 : PLift ((go 2 F_n02r119 (pp F_n02r119) (ps F_n02r119) 489 0 I_n02r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n118 : Ext F_n02r119 489 0 2 :=
  (runD V_n02r119.down c_n02w189.down (by decide) (by decide))

private def F_n02r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (487, 3)]
private def I_n02r120 : List (ℕ × ℕ) := [(0, 1), (3, 1187239531902072), (1187239531902074, 1187239531902075), (1191940529088645, 1191940529088646), (1191940529088648, 2379180060990717), (2379180060990719, 2379180060990720)]
private def V_n02r120 : PLift (RootOK F_n02r120 I_n02r120 = true) := ⟨by decide +kernel⟩
private def c_n02w190 : PLift ((go 2 F_n02r120 (pp F_n02r120) (ps F_n02r120) 489 0 I_n02r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n119 : Ext F_n02r120 489 0 2 :=
  (runD V_n02r120.down c_n02w190.down (by decide) (by decide))

private def c_n02w191 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 489 491 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (491, 1)]
private def I_n02r121 : List (ℕ × ℕ) := [(0, 1), (3, 5046784476), (5046784478, 5046784479), (5066980065, 5066980066), (5066980068, 10113764541), (10113764543, 10113764544)]
private def V_n02r121 : PLift (RootOK F_n02r121 I_n02r121 = true) := ⟨by decide +kernel⟩
private def c_n02w192 : PLift ((go 2 F_n02r121 (pp F_n02r121) (ps F_n02r121) 493 0 I_n02r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n120 : Ext F_n02r121 493 0 2 :=
  (runD V_n02r121.down c_n02w192.down (by decide) (by decide))

private def F_n02r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (491, 2)]
private def I_n02r122 : List (ℕ × ℕ) := [(0, 1), (3, 2477991735618), (2477991735620, 2477991735621), (2487887211915, 2487887211916), (2487887211918, 4965878947533), (4965878947535, 4965878947536)]
private def V_n02r122 : PLift (RootOK F_n02r122 I_n02r122 = true) := ⟨by decide +kernel⟩
private def c_n02w193 : PLift ((go 2 F_n02r122 (pp F_n02r122) (ps F_n02r122) 493 0 I_n02r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n121 : Ext F_n02r122 493 0 2 :=
  (runD V_n02r122.down c_n02w193.down (by decide) (by decide))

private def F_n02r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (491, 3)]
private def I_n02r123 : List (ℕ × ℕ) := [(0, 1), (3, 1216693962746340), (1216693962746342, 1216693962746343), (1221552621050265, 1221552621050266), (1221552621050268, 2438246583796605), (2438246583796607, 2438246583796608)]
private def V_n02r123 : PLift (RootOK F_n02r123 I_n02r123 = true) := ⟨by decide +kernel⟩
private def c_n02w194 : PLift ((go 2 F_n02r123 (pp F_n02r123) (ps F_n02r123) 493 0 I_n02r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n122 : Ext F_n02r123 493 0 2 :=
  (runD V_n02r123.down c_n02w194.down (by decide) (by decide))

private def c_n02w195 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 493 499 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (499, 1)]
private def I_n02r124 : List (ℕ × ℕ) := [(0, 1), (3, 5128678212), (5128678214, 5128678215), (5149537785, 5149537786), (5149537788, 10278215997), (10278215999, 10278216000)]
private def V_n02r124 : PLift (RootOK F_n02r124 I_n02r124 = true) := ⟨by decide +kernel⟩
private def c_n02w196 : PLift ((go 2 F_n02r124 (pp F_n02r124) (ps F_n02r124) 501 0 I_n02r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n123 : Ext F_n02r124 501 0 2 :=
  (runD V_n02r124.down c_n02w196.down (by decide) (by decide))

private def F_n02r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (499, 2)]
private def I_n02r125 : List (ℕ × ℕ) := [(0, 1), (3, 2559230985714), (2559230985716, 2559230985717), (2569619354715, 2569619354716), (2569619354718, 5128850340429), (5128850340431, 5128850340432)]
private def V_n02r125 : PLift (RootOK F_n02r125 I_n02r125 = true) := ⟨by decide +kernel⟩
private def c_n02w197 : PLift ((go 2 F_n02r125 (pp F_n02r125) (ps F_n02r125) 501 0 I_n02r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n124 : Ext F_n02r125 501 0 2 :=
  (runD V_n02r125.down c_n02w197.down (by decide) (by decide))

private def F_n02r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (499, 3)]
private def I_n02r126 : List (ℕ × ℕ) := [(0, 1), (3, 1277056282429212), (1277056282429214, 1277056282429215), (1282240058002785, 1282240058002786), (1282240058002788, 2559296340431997), (2559296340431999, 2559296340432000)]
private def V_n02r126 : PLift (RootOK F_n02r126 I_n02r126 = true) := ⟨by decide +kernel⟩
private def c_n02w198 : PLift ((go 2 F_n02r126 (pp F_n02r126) (ps F_n02r126) 501 0 I_n02r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n125 : Ext F_n02r126 501 0 2 :=
  (runD V_n02r126.down c_n02w198.down (by decide) (by decide))

private def c_n02w199 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 501 503 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (503, 1)]
private def I_n02r127 : List (ℕ × ℕ) := [(0, 1), (3, 5169625080), (5169625082, 5169625083), (5190816645, 5190816646), (5190816648, 10360441725), (10360441727, 10360441728)]
private def V_n02r127 : PLift (RootOK F_n02r127 I_n02r127 = true) := ⟨by decide +kernel⟩
private def c_n02w200 : PLift ((go 2 F_n02r127 (pp F_n02r127) (ps F_n02r127) 505 0 I_n02r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n126 : Ext F_n02r127 505 0 2 :=
  (runD V_n02r127.down c_n02w200.down (by decide) (by decide))

private def F_n02r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (503, 2)]
private def I_n02r128 : List (ℕ × ℕ) := [(0, 1), (3, 2600341973178), (2600341973180, 2600341973181), (2610980772435, 2610980772436), (2610980772438, 5211322745613), (5211322745615, 5211322745616)]
private def V_n02r128 : PLift (RootOK F_n02r128 I_n02r128 = true) := ⟨by decide +kernel⟩
private def c_n02w201 : PLift ((go 2 F_n02r128 (pp F_n02r128) (ps F_n02r128) 505 0 I_n02r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n127 : Ext F_n02r128 505 0 2 :=
  (runD V_n02r128.down c_n02w201.down (by decide) (by decide))

private def F_n02r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (503, 3)]
private def I_n02r129 : List (ℕ × ℕ) := [(0, 1), (3, 1307972033066472), (1307972033066474, 1307972033066475), (1313323328534805, 1313323328534806), (1313323328534808, 2621295361601277), (2621295361601279, 2621295361601280)]
private def V_n02r129 : PLift (RootOK F_n02r129 I_n02r129 = true) := ⟨by decide +kernel⟩
private def c_n02w202 : PLift ((go 2 F_n02r129 (pp F_n02r129) (ps F_n02r129) 505 0 I_n02r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n128 : Ext F_n02r129 505 0 2 :=
  (runD V_n02r129.down c_n02w202.down (by decide) (by decide))

private def c_n02w203 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 505 509 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (509, 1)]
private def I_n02r130 : List (ℕ × ℕ) := [(0, 1), (3, 5231045382), (5231045384, 5231045385), (5252734935, 5252734936), (5252734938, 10483780317), (10483780319, 10483780320)]
private def V_n02r130 : PLift (RootOK F_n02r130 I_n02r130 = true) := ⟨by decide +kernel⟩
private def c_n02w204 : PLift ((go 2 F_n02r130 (pp F_n02r130) (ps F_n02r130) 511 0 I_n02r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n129 : Ext F_n02r130 511 0 2 :=
  (runD V_n02r130.down c_n02w204.down (by decide) (by decide))

private def F_n02r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (509, 2)]
private def I_n02r131 : List (ℕ × ℕ) := [(0, 1), (3, 2662622657394), (2662622657396, 2662622657397), (2673642081915, 2673642081916), (2673642081918, 5336264739309), (5336264739311, 5336264739312)]
private def V_n02r131 : PLift (RootOK F_n02r131 I_n02r131 = true) := ⟨by decide +kernel⟩
private def c_n02w205 : PLift ((go 2 F_n02r131 (pp F_n02r131) (ps F_n02r131) 511 0 I_n02r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n130 : Ext F_n02r131 511 0 2 :=
  (runD V_n02r131.down c_n02w205.down (by decide) (by decide))

private def F_n02r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (509, 3)]
private def I_n02r132 : List (ℕ × ℕ) := [(0, 1), (3, 1355274953171502), (1355274953171504, 1355274953171505), (1360883819694735, 1360883819694736), (1360883819694738, 2716158772866237), (2716158772866239, 2716158772866240)]
private def V_n02r132 : PLift (RootOK F_n02r132 I_n02r132 = true) := ⟨by decide +kernel⟩
private def c_n02w206 : PLift ((go 2 F_n02r132 (pp F_n02r132) (ps F_n02r132) 511 0 I_n02r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n131 : Ext F_n02r132 511 0 2 :=
  (runD V_n02r132.down c_n02w206.down (by decide) (by decide))

private def c_n02w207 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 511 521 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (521, 1)]
private def I_n02r133 : List (ℕ × ℕ) := [(0, 1), (3, 5353885986), (5353885988, 5353885989), (5376571515, 5376571516), (5376571518, 10730457501), (10730457503, 10730457504)]
private def V_n02r133 : PLift (RootOK F_n02r133 I_n02r133 = true) := ⟨by decide +kernel⟩
private def c_n02w208 : PLift ((go 2 F_n02r133 (pp F_n02r133) (ps F_n02r133) 523 0 I_n02r133 [[269, 207, 237, 170, 92, 26, 77, 38, 10, 7]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n132 : Ext F_n02r133 523 0 2 :=
  (runD V_n02r133.down c_n02w208.down (by decide) (by decide))

private def F_n02r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (521, 2)]
private def I_n02r134 : List (ℕ × ℕ) := [(0, 1), (3, 2789395156698), (2789395156700, 2789395156701), (2801193759315, 2801193759316), (2801193759318, 5590588916013), (5590588916015, 5590588916016)]
private def V_n02r134 : PLift (RootOK F_n02r134 I_n02r134 = true) := ⟨by decide +kernel⟩
private def c_n02w209 : PLift ((go 2 F_n02r134 (pp F_n02r134) (ps F_n02r134) 523 0 I_n02r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n133 : Ext F_n02r134 523 0 2 :=
  (runD V_n02r134.down c_n02w209.down (by decide) (by decide))

private def F_n02r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (521, 3)]
private def I_n02r135 : List (ℕ × ℕ) := [(0, 1), (3, 1453274897197650), (1453274897197652, 1453274897197653), (1459421948603115, 1459421948603116), (1459421948603118, 2912696845800765), (2912696845800767, 2912696845800768)]
private def V_n02r135 : PLift (RootOK F_n02r135 I_n02r135 = true) := ⟨by decide +kernel⟩
private def c_n02w210 : PLift ((go 2 F_n02r135 (pp F_n02r135) (ps F_n02r135) 523 0 I_n02r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n134 : Ext F_n02r135 523 0 2 :=
  (runD V_n02r135.down c_n02w210.down (by decide) (by decide))

private def F_n02r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (523, 1)]
private def I_n02r136 : List (ℕ × ℕ) := [(0, 1), (3, 5374359420), (5374359422, 5374359423), (5397210945, 5397210946), (5397210948, 10771570365), (10771570367, 10771570368)]
private def V_n02r136 : PLift (RootOK F_n02r136 I_n02r136 = true) := ⟨by decide +kernel⟩
private def c_n02w211 : PLift ((go 2 F_n02r136 (pp F_n02r136) (ps F_n02r136) 525 0 I_n02r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n135 : Ext F_n02r136 525 0 2 :=
  (runD V_n02r136.down c_n02w211.down (by decide) (by decide))

private def F_n02r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (523, 2)]
private def I_n02r137 : List (ℕ × ℕ) := [(0, 1), (3, 2810810534658), (2810810534660, 2810810534661), (2822741324235, 2822741324236), (2822741324238, 5633551858893), (5633551858895, 5633551858896)]
private def V_n02r137 : PLift (RootOK F_n02r137 I_n02r137 = true) := ⟨by decide +kernel⟩
private def c_n02w212 : PLift ((go 2 F_n02r137 (pp F_n02r137) (ps F_n02r137) 525 0 I_n02r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n136 : Ext F_n02r137 525 0 2 :=
  (runD V_n02r137.down c_n02w212.down (by decide) (by decide))

private def F_n02r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (523, 3)]
private def I_n02r138 : List (ℕ × ℕ) := [(0, 1), (3, 1470053930184132), (1470053930184134, 1470053930184135), (1476293712574905, 1476293712574906), (1476293712574908, 2946347642759037), (2946347642759039, 2946347642759040)]
private def V_n02r138 : PLift (RootOK F_n02r138 I_n02r138 = true) := ⟨by decide +kernel⟩
private def c_n02w213 : PLift ((go 2 F_n02r138 (pp F_n02r138) (ps F_n02r138) 525 0 I_n02r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n137 : Ext F_n02r138 525 0 2 :=
  (runD V_n02r138.down c_n02w213.down (by decide) (by decide))

private def c_n02w214 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 525 541 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (541, 1)]
private def I_n02r139 : List (ℕ × ℕ) := [(0, 1), (3, 5558620326), (5558620328, 5558620329), (5582965815, 5582965816), (5582965818, 11141586141), (11141586143, 11141586144)]
private def V_n02r139 : PLift (RootOK F_n02r139 I_n02r139 = true) := ⟨by decide +kernel⟩
private def c_n02w215 : PLift ((go 2 F_n02r139 (pp F_n02r139) (ps F_n02r139) 543 0 I_n02r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n138 : Ext F_n02r139 543 0 2 :=
  (runD V_n02r139.down c_n02w215.down (by decide) (by decide))

private def F_n02r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (541, 2)]
private def I_n02r140 : List (ℕ × ℕ) := [(0, 1), (3, 3007234154418), (3007234154420, 3007234154421), (3020384505915, 3020384505916), (3020384505918, 6027618660333), (6027618660335, 6027618660336)]
private def V_n02r140 : PLift (RootOK F_n02r140 I_n02r140 = true) := ⟨by decide +kernel⟩
private def c_n02w216 : PLift ((go 2 F_n02r140 (pp F_n02r140) (ps F_n02r140) 543 0 I_n02r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n139 : Ext F_n02r140 543 0 2 :=
  (runD V_n02r140.down c_n02w216.down (by decide) (by decide))

private def F_n02r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (541, 3)]
private def I_n02r141 : List (ℕ × ℕ) := [(0, 1), (3, 1626913698098190), (1626913698098192, 1626913698098193), (1634028017700015, 1634028017700016), (1634028017700018, 3260941715798205), (3260941715798207, 3260941715798208)]
private def V_n02r141 : PLift (RootOK F_n02r141 I_n02r141 = true) := ⟨by decide +kernel⟩
private def c_n02w217 : PLift ((go 2 F_n02r141 (pp F_n02r141) (ps F_n02r141) 543 0 I_n02r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n140 : Ext F_n02r141 543 0 2 :=
  (runD V_n02r141.down c_n02w217.down (by decide) (by decide))

private def c_n02w218 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 543 547 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (547, 1)]
private def I_n02r142 : List (ℕ × ℕ) := [(0, 1), (3, 5620040628), (5620040630, 5620040631), (5644884105, 5644884106), (5644884108, 11264924733), (11264924735, 11264924736)]
private def V_n02r142 : PLift (RootOK F_n02r142 I_n02r142 = true) := ⟨by decide +kernel⟩
private def c_n02w219 : PLift ((go 2 F_n02r142 (pp F_n02r142) (ps F_n02r142) 549 0 I_n02r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n141 : Ext F_n02r142 549 0 2 :=
  (runD V_n02r142.down c_n02w219.down (by decide) (by decide))

private def F_n02r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (547, 2)]
private def I_n02r143 : List (ℕ × ℕ) := [(0, 1), (3, 3074182781586), (3074182781588, 3074182781589), (3087751605435, 3087751605436), (3087751605438, 6161934387021), (6161934387023, 6161934387024)]
private def V_n02r143 : PLift (RootOK F_n02r143 I_n02r143 = true) := ⟨by decide +kernel⟩
private def c_n02w220 : PLift ((go 2 F_n02r143 (pp F_n02r143) (ps F_n02r143) 549 0 I_n02r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n142 : Ext F_n02r143 549 0 2 :=
  (runD V_n02r143.down c_n02w220.down (by decide) (by decide))

private def F_n02r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (547, 3)]
private def I_n02r144 : List (ℕ × ℕ) := [(0, 1), (3, 1681578002085612), (1681578002085614, 1681578002085615), (1689000128172945, 1689000128172946), (1689000128172948, 3370578130258557), (3370578130258559, 3370578130258560)]
private def V_n02r144 : PLift (RootOK F_n02r144 I_n02r144 = true) := ⟨by decide +kernel⟩
private def c_n02w221 : PLift ((go 2 F_n02r144 (pp F_n02r144) (ps F_n02r144) 549 0 I_n02r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n143 : Ext F_n02r144 549 0 2 :=
  (runD V_n02r144.down c_n02w221.down (by decide) (by decide))

private def c_n02w222 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 549 557 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (557, 1)]
private def I_n02r145 : List (ℕ × ℕ) := [(0, 1), (3, 5722407798), (5722407800, 5722407801), (5748081255, 5748081256), (5748081258, 11470489053), (11470489055, 11470489056)]
private def V_n02r145 : PLift (RootOK F_n02r145 I_n02r145 = true) := ⟨by decide +kernel⟩
private def c_n02w223 : PLift ((go 2 F_n02r145 (pp F_n02r145) (ps F_n02r145) 559 0 I_n02r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n144 : Ext F_n02r145 559 0 2 :=
  (runD V_n02r145.down c_n02w223.down (by decide) (by decide))

private def F_n02r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (557, 2)]
private def I_n02r146 : List (ℕ × ℕ) := [(0, 1), (3, 3187401701586), (3187401701588, 3187401701589), (3201681259035, 3201681259036), (3201681259038, 6389082960621), (6389082960623, 6389082960624)]
private def V_n02r146 : PLift (RootOK F_n02r146 I_n02r146 = true) := ⟨by decide +kernel⟩
private def c_n02w224 : PLift ((go 2 F_n02r146 (pp F_n02r146) (ps F_n02r146) 559 0 I_n02r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n145 : Ext F_n02r146 559 0 2 :=
  (runD V_n02r146.down c_n02w224.down (by decide) (by decide))

private def F_n02r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (557, 3)]
private def I_n02r147 : List (ℕ × ℕ) := [(0, 1), (3, 1775382768341502), (1775382768341504, 1775382768341505), (1783336461282495, 1783336461282496), (1783336461282498, 3558719229623997), (3558719229623999, 3558719229624000)]
private def V_n02r147 : PLift (RootOK F_n02r147 I_n02r147 = true) := ⟨by decide +kernel⟩
private def c_n02w225 : PLift ((go 2 F_n02r147 (pp F_n02r147) (ps F_n02r147) 559 0 I_n02r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n146 : Ext F_n02r147 559 0 2 :=
  (runD V_n02r147.down c_n02w225.down (by decide) (by decide))

private def c_n02w226 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 559 563 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (563, 1)]
private def I_n02r148 : List (ℕ × ℕ) := [(0, 1), (3, 5783828100), (5783828102, 5783828103), (5809999545, 5809999546), (5809999548, 11593827645), (11593827647, 11593827648)]
private def V_n02r148 : PLift (RootOK F_n02r148 I_n02r148 = true) := ⟨by decide +kernel⟩
private def c_n02w227 : PLift ((go 2 F_n02r148 (pp F_n02r148) (ps F_n02r148) 565 0 I_n02r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n147 : Ext F_n02r148 565 0 2 :=
  (runD V_n02r148.down c_n02w227.down (by decide) (by decide))

private def F_n02r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (563, 2)]
private def I_n02r149 : List (ℕ × ℕ) := [(0, 1), (3, 3256315778418), (3256315778420, 3256315778421), (3271029743835, 3271029743836), (3271029743838, 6527345522253), (6527345522255, 6527345522256)]
private def V_n02r149 : PLift (RootOK F_n02r149 I_n02r149 = true) := ⟨by decide +kernel⟩
private def c_n02w228 : PLift ((go 2 F_n02r149 (pp F_n02r149) (ps F_n02r149) 565 0 I_n02r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n148 : Ext F_n02r149 565 0 2 :=
  (runD V_n02r149.down c_n02w228.down (by decide) (by decide))

private def F_n02r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (563, 3)]
private def I_n02r150 : List (ℕ × ℕ) := [(0, 1), (3, 1833305803807452), (1833305803807454, 1833305803807455), (1841589745779105, 1841589745779106), (1841589745779108, 3674895549586557), (3674895549586559, 3674895549586560)]
private def V_n02r150 : PLift (RootOK F_n02r150 I_n02r150 = true) := ⟨by decide +kernel⟩
private def c_n02w229 : PLift ((go 2 F_n02r150 (pp F_n02r150) (ps F_n02r150) 565 0 I_n02r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n149 : Ext F_n02r150 565 0 2 :=
  (runD V_n02r150.down c_n02w229.down (by decide) (by decide))

private def c_n02w230 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 565 569 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (569, 1)]
private def I_n02r151 : List (ℕ × ℕ) := [(0, 1), (3, 5845248402), (5845248404, 5845248405), (5871917835, 5871917836), (5871917838, 11717166237), (11717166239, 11717166240)]
private def V_n02r151 : PLift (RootOK F_n02r151 I_n02r151 = true) := ⟨by decide +kernel⟩
private def c_n02w231 : PLift ((go 2 F_n02r151 (pp F_n02r151) (ps F_n02r151) 571 0 I_n02r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n150 : Ext F_n02r151 571 0 2 :=
  (runD V_n02r151.down c_n02w231.down (by decide) (by decide))

private def F_n02r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (569, 2)]
private def I_n02r152 : List (ℕ × ℕ) := [(0, 1), (3, 3325966898874), (3325966898876, 3325966898877), (3341121248115, 3341121248116), (3341121248118, 6667088146989), (6667088146991, 6667088146992)]
private def V_n02r152 : PLift (RootOK F_n02r152 I_n02r152 = true) := ⟨by decide +kernel⟩
private def c_n02w232 : PLift ((go 2 F_n02r152 (pp F_n02r152) (ps F_n02r152) 571 0 I_n02r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n151 : Ext F_n02r152 571 0 2 :=
  (runD V_n02r152.down c_n02w232.down (by decide) (by decide))

private def F_n02r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (569, 3)]
private def I_n02r153 : List (ℕ × ℕ) := [(0, 1), (3, 1892475186017442), (1892475186017444, 1892475186017445), (1901097990177435, 1901097990177436), (1901097990177438, 3793573176194877), (3793573176194879, 3793573176194880)]
private def V_n02r153 : PLift (RootOK F_n02r153 I_n02r153 = true) := ⟨by decide +kernel⟩
private def c_n02w233 : PLift ((go 2 F_n02r153 (pp F_n02r153) (ps F_n02r153) 571 0 I_n02r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n152 : Ext F_n02r153 571 0 2 :=
  (runD V_n02r153.down c_n02w233.down (by decide) (by decide))

private def F_n02r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (571, 1)]
private def I_n02r154 : List (ℕ × ℕ) := [(0, 1), (3, 5865721836), (5865721838, 5865721839), (5892557265, 5892557266), (5892557268, 11758279101), (11758279103, 11758279104)]
private def V_n02r154 : PLift (RootOK F_n02r154 I_n02r154 = true) := ⟨by decide +kernel⟩
private def c_n02w234 : PLift ((go 2 F_n02r154 (pp F_n02r154) (ps F_n02r154) 573 0 I_n02r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n153 : Ext F_n02r154 573 0 2 :=
  (runD V_n02r154.down c_n02w234.down (by decide) (by decide))

private def F_n02r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (571, 2)]
private def I_n02r155 : List (ℕ × ℕ) := [(0, 1), (3, 3349347726498), (3349347726500, 3349347726501), (3364650198315, 3364650198316), (3364650198318, 6713997924813), (6713997924815, 6713997924816)]
private def V_n02r155 : PLift (RootOK F_n02r155 I_n02r155 = true) := ⟨by decide +kernel⟩
private def c_n02w235 : PLift ((go 2 F_n02r155 (pp F_n02r155) (ps F_n02r155) 573 0 I_n02r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n154 : Ext F_n02r155 573 0 2 :=
  (runD V_n02r155.down c_n02w235.down (by decide) (by decide))

private def F_n02r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (571, 3)]
private def I_n02r156 : List (ℕ × ℕ) := [(0, 1), (3, 1912477572388500), (1912477572388502, 1912477572388503), (1921215263237865, 1921215263237866), (1921215263237868, 3833692835626365), (3833692835626367, 3833692835626368)]
private def V_n02r156 : PLift (RootOK F_n02r156 I_n02r156 = true) := ⟨by decide +kernel⟩
private def c_n02w236 : PLift ((go 2 F_n02r156 (pp F_n02r156) (ps F_n02r156) 573 0 I_n02r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n155 : Ext F_n02r156 573 0 2 :=
  (runD V_n02r156.down c_n02w236.down (by decide) (by decide))

private def c_n02w237 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 573 577 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (577, 1)]
private def I_n02r157 : List (ℕ × ℕ) := [(0, 1), (3, 5927142138), (5927142140, 5927142141), (5954475555, 5954475556), (5954475558, 11881617693), (11881617695, 11881617696)]
private def V_n02r157 : PLift (RootOK F_n02r157 I_n02r157 = true) := ⟨by decide +kernel⟩
private def c_n02w238 : PLift ((go 2 F_n02r157 (pp F_n02r157) (ps F_n02r157) 579 0 I_n02r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n156 : Ext F_n02r157 579 0 2 :=
  (runD V_n02r157.down c_n02w238.down (by decide) (by decide))

private def F_n02r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (577, 2)]
private def I_n02r158 : List (ℕ × ℕ) := [(0, 1), (3, 3419981571786), (3419981571788, 3419981571789), (3435732395235, 3435732395236), (3435732395238, 6855713967021), (6855713967023, 6855713967024)]
private def V_n02r158 : PLift (RootOK F_n02r158 I_n02r158 = true) := ⟨by decide +kernel⟩
private def c_n02w239 : PLift ((go 2 F_n02r158 (pp F_n02r158) (ps F_n02r158) 579 0 I_n02r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n157 : Ext F_n02r158 579 0 2 :=
  (runD V_n02r158.down c_n02w239.down (by decide) (by decide))

private def F_n02r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (577, 3)]
private def I_n02r159 : List (ℕ × ℕ) := [(0, 1), (3, 1973329387478682), (1973329387478684, 1973329387478685), (1982417592050595, 1982417592050596), (1982417592050598, 3955746979529277), (3955746979529279, 3955746979529280)]
private def V_n02r159 : PLift (RootOK F_n02r159 I_n02r159 = true) := ⟨by decide +kernel⟩
private def c_n02w240 : PLift ((go 2 F_n02r159 (pp F_n02r159) (ps F_n02r159) 579 0 I_n02r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n158 : Ext F_n02r159 579 0 2 :=
  (runD V_n02r159.down c_n02w240.down (by decide) (by decide))

private def c_n02w241 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 579 587 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (587, 1)]
private def I_n02r160 : List (ℕ × ℕ) := [(0, 1), (3, 6029509308), (6029509310, 6029509311), (6057672705, 6057672706), (6057672708, 12087182013), (12087182015, 12087182016)]
private def V_n02r160 : PLift (RootOK F_n02r160 I_n02r160 = true) := ⟨by decide +kernel⟩
private def c_n02w242 : PLift ((go 2 F_n02r160 (pp F_n02r160) (ps F_n02r160) 589 0 I_n02r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n159 : Ext F_n02r160 589 0 2 :=
  (runD V_n02r160.down c_n02w242.down (by decide) (by decide))

private def F_n02r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (587, 2)]
private def I_n02r161 : List (ℕ × ℕ) := [(0, 1), (3, 3539342521986), (3539342521988, 3539342521989), (3555853877835, 3555853877836), (3555853877838, 7095196399821), (7095196399823, 7095196399824)]
private def V_n02r161 : PLift (RootOK F_n02r161 I_n02r161 = true) := ⟨by decide +kernel⟩
private def c_n02w243 : PLift ((go 2 F_n02r161 (pp F_n02r161) (ps F_n02r161) 589 0 I_n02r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n160 : Ext F_n02r161 589 0 2 :=
  (runD V_n02r161.down c_n02w243.down (by decide) (by decide))

private def F_n02r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (181, 2), (587, 3)]
private def I_n02r162 : List (ℕ × ℕ) := [(0, 1), (3, 2077594080963972), (2077594080963974, 2077594080963975), (2087286226289145, 2087286226289146), (2087286226289148, 4164880307253117), (4164880307253119, 4164880307253120)]
private def V_n02r162 : PLift (RootOK F_n02r162 I_n02r162 = true) := ⟨by decide +kernel⟩
private def c_n02w244 : PLift ((go 2 F_n02r162 (pp F_n02r162) (ps F_n02r162) 589 0 I_n02r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n161 : Ext F_n02r162 589 0 2 :=
  (runD V_n02r162.down c_n02w244.down (by decide) (by decide))

private def c_n02w245 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 589 599 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w246 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 599 601 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w247 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 601 607 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w248 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 607 613 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w249 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 613 617 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w250 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 617 619 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w251 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 619 631 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w252 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 631 641 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w253 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 641 643 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w254 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 643 653 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w255 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 653 661 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w256 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 661 677 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w257 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 677 701 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w258 : PLift ((go 3 F_n02r0 (pp F_n02r0) (ps F_n02r0) 701 0 I_n02r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n162 : Ext F_n02r0 183 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w0.down (by decide) (by decide)) (ext_split (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n0, n02n1, n02n2]) (by decide)) (runD V_n02r0.down c_n02w18.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n3, n02n4, n02n5]) (by decide)) (runD V_n02r0.down c_n02w29.down (by decide) (by decide))) (ext_split (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n6, n02n7, n02n8]) (by decide)) (runD V_n02r0.down c_n02w37.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n9, n02n10, n02n11]) (by decide)) (ext_split (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n12, n02n13, n02n14]) (by decide)) (runD V_n02r0.down c_n02w50.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n15, n02n16, n02n17]) (by decide)) (runD V_n02r0.down c_n02w56.down (by decide) (by decide))) (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n18, n02n19, n02n20]) (by decide)) (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n21, n02n22, n02n23]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w67.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n24, n02n25, n02n26]) (by decide)) (runD V_n02r0.down c_n02w72.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n27, n02n28, n02n29]) (by decide)) (runD V_n02r0.down c_n02w76.down (by decide) (by decide))) (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n30, n02n31, n02n32]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n33, n02n34, n02n35]) (by decide))))) (ext_split (ext_split (runD V_n02r0.down c_n02w83.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n36, n02n37, n02n38]) (by decide)) (runD V_n02r0.down c_n02w87.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n39, n02n40, n02n41]) (by decide)) (runD V_n02r0.down c_n02w91.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n42, n02n43, n02n44]) (by decide)) (runD V_n02r0.down c_n02w95.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n45, n02n46, n02n47]) (by decide)) (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n48, n02n49, n02n50]) (by decide)) (runD V_n02r0.down c_n02w102.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n51, n02n52, n02n53]) (by decide)) (runD V_n02r0.down c_n02w106.down (by decide) (by decide))) (ext_split (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n54, n02n55, n02n56]) (by decide)) (runD V_n02r0.down c_n02w110.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n57, n02n58, n02n59]) (by decide)) (ext_split (runD V_n02r0.down c_n02w114.down (by decide) (by decide)) (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n60, n02n61, n02n62]) (by decide)))) (ext_split (ext_split (runD V_n02r0.down c_n02w118.down (by decide) (by decide)) (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n63, n02n64, n02n65]) (by decide))) (ext_split (runD V_n02r0.down c_n02w122.down (by decide) (by decide)) (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n66, n02n67, n02n68]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w126.down (by decide) (by decide)) (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n69, n02n70, n02n71]) (by decide)) (runD V_n02r0.down c_n02w130.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n72, n02n73, n02n74]) (by decide)) (runD V_n02r0.down c_n02w134.down (by decide) (by decide))) (ext_split (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n75, n02n76, n02n77]) (by decide)) (runD V_n02r0.down c_n02w138.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n78, n02n79, n02n80]) (by decide)) (ext_split (runD V_n02r0.down c_n02w142.down (by decide) (by decide)) (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n81, n02n82, n02n83]) (by decide)))) (ext_split (ext_split (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n84, n02n85, n02n86]) (by decide)) (runD V_n02r0.down c_n02w149.down (by decide) (by decide))) (ext_split (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n87, n02n88, n02n89]) (by decide)) (ext_peel (p := 433) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n90, n02n91, n02n92]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w156.down (by decide) (by decide)) (ext_split (ext_peel (p := 439) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n93, n02n94, n02n95]) (by decide)) (runD V_n02r0.down c_n02w160.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 443) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n96, n02n97, n02n98]) (by decide)) (runD V_n02r0.down c_n02w164.down (by decide) (by decide))) (ext_split (ext_peel (p := 449) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n99, n02n100, n02n101]) (by decide)) (runD V_n02r0.down c_n02w168.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 457) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n102, n02n103, n02n104]) (by decide)) (ext_split (runD V_n02r0.down c_n02w172.down (by decide) (by decide)) (ext_peel (p := 461) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n105, n02n106, n02n107]) (by decide)))) (ext_split (ext_split (ext_peel (p := 463) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n108, n02n109, n02n110]) (by decide)) (runD V_n02r0.down c_n02w179.down (by decide) (by decide))) (ext_split (ext_peel (p := 467) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n111, n02n112, n02n113]) (by decide)) (runD V_n02r0.down c_n02w183.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 479) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n114, n02n115, n02n116]) (by decide)) (ext_split (runD V_n02r0.down c_n02w187.down (by decide) (by decide)) (ext_peel (p := 487) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n117, n02n118, n02n119]) (by decide)))) (ext_split (ext_split (runD V_n02r0.down c_n02w191.down (by decide) (by decide)) (ext_peel (p := 491) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n120, n02n121, n02n122]) (by decide))) (ext_split (runD V_n02r0.down c_n02w195.down (by decide) (by decide)) (ext_peel (p := 499) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n123, n02n124, n02n125]) (by decide))))) (ext_split (ext_split (runD V_n02r0.down c_n02w199.down (by decide) (by decide)) (ext_split (ext_peel (p := 503) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n126, n02n127, n02n128]) (by decide)) (runD V_n02r0.down c_n02w203.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 509) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n129, n02n130, n02n131]) (by decide)) (runD V_n02r0.down c_n02w207.down (by decide) (by decide))) (ext_split (ext_peel (p := 521) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n132, n02n133, n02n134]) (by decide)) (ext_peel (p := 523) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n135, n02n136, n02n137]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w214.down (by decide) (by decide)) (ext_split (ext_peel (p := 541) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n138, n02n139, n02n140]) (by decide)) (runD V_n02r0.down c_n02w218.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 547) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n141, n02n142, n02n143]) (by decide)) (runD V_n02r0.down c_n02w222.down (by decide) (by decide))) (ext_split (ext_peel (p := 557) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n144, n02n145, n02n146]) (by decide)) (runD V_n02r0.down c_n02w226.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 563) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n147, n02n148, n02n149]) (by decide)) (ext_split (runD V_n02r0.down c_n02w230.down (by decide) (by decide)) (ext_peel (p := 569) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n150, n02n151, n02n152]) (by decide)))) (ext_split (ext_split (ext_peel (p := 571) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n153, n02n154, n02n155]) (by decide)) (runD V_n02r0.down c_n02w237.down (by decide) (by decide))) (ext_split (ext_peel (p := 577) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n156, n02n157, n02n158]) (by decide)) (runD V_n02r0.down c_n02w241.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 587) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n159, n02n160, n02n161]) (by decide)) (ext_split (runD V_n02r0.down c_n02w245.down (by decide) (by decide)) (runD V_n02r0.down c_n02w246.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n02r0.down c_n02w247.down (by decide) (by decide)) (runD V_n02r0.down c_n02w248.down (by decide) (by decide))) (ext_split (runD V_n02r0.down c_n02w249.down (by decide) (by decide)) (runD V_n02r0.down c_n02w250.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n02r0.down c_n02w251.down (by decide) (by decide)) (runD V_n02r0.down c_n02w252.down (by decide) (by decide))) (ext_split (runD V_n02r0.down c_n02w253.down (by decide) (by decide)) (runD V_n02r0.down c_n02w254.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n02r0.down c_n02w255.down (by decide) (by decide)) (runD V_n02r0.down c_n02w256.down (by decide) (by decide))) (ext_split (runD V_n02r0.down c_n02w257.down (by decide) (by decide)) (runD V_n02r0.down c_n02w258.down (by decide) (by decide)))))))))

private def F_n02r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2)]
private def I_n02r163 : List (ℕ × ℕ) := [(0, 1), (3, 19624554), (19624556, 19624557), (19845315, 19845316), (19845318, 39469869), (39469871, 39469872)]
private def V_n02r163 : PLift (RootOK F_n02r163 I_n02r163 = true) := ⟨by decide +kernel⟩
private def c_n02w259 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 253 257 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (257, 1)]
private def I_n02r164 : List (ℕ × ℕ) := [(0, 1), (3, 5082981018), (5082981020, 5082981021), (5100245955, 5100245956), (5100245958, 10183226973), (10183226975, 10183226976)]
private def V_n02r164 : PLift (RootOK F_n02r164 I_n02r164 = true) := ⟨by decide +kernel⟩
private def c_n02w260 : PLift ((go 2 F_n02r164 (pp F_n02r164) (ps F_n02r164) 259 0 I_n02r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n163 : Ext F_n02r164 259 0 2 :=
  (runD V_n02r164.down c_n02w260.down (by decide) (by decide))

private def F_n02r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (257, 2)]
private def I_n02r165 : List (ℕ × ℕ) := [(0, 1), (3, 1306365592266), (1306365592268, 1306365592269), (1310763210435, 1310763210436), (1310763210438, 2617128802701), (2617128802703, 2617128802704)]
private def V_n02r165 : PLift (RootOK F_n02r165 I_n02r165 = true) := ⟨by decide +kernel⟩
private def c_n02w261 : PLift ((go 2 F_n02r165 (pp F_n02r165) (ps F_n02r165) 259 0 I_n02r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n164 : Ext F_n02r165 259 0 2 :=
  (runD V_n02r165.down c_n02w261.down (by decide) (by decide))

private def F_n02r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (257, 3)]
private def I_n02r166 : List (ℕ × ℕ) := [(0, 1), (3, 335735996683002), (335735996683004, 335735996683005), (336866145081795, 336866145081796), (336866145081798, 672602141764797), (672602141764799, 672602141764800)]
private def V_n02r166 : PLift (RootOK F_n02r166 I_n02r166 = true) := ⟨by decide +kernel⟩
private def c_n02w262 : PLift ((go 2 F_n02r166 (pp F_n02r166) (ps F_n02r166) 259 0 I_n02r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n165 : Ext F_n02r166 259 0 2 :=
  (runD V_n02r166.down c_n02w262.down (by decide) (by decide))

private def c_n02w263 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 259 263 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (263, 1)]
private def I_n02r167 : List (ℕ × ℕ) := [(0, 1), (3, 5200728360), (5200728362, 5200728363), (5219317845, 5219317846), (5219317848, 10420046205), (10420046207, 10420046208)]
private def V_n02r167 : PLift (RootOK F_n02r167 I_n02r167 = true) := ⟨by decide +kernel⟩
private def c_n02w264 : PLift ((go 2 F_n02r167 (pp F_n02r167) (ps F_n02r167) 265 0 I_n02r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n166 : Ext F_n02r167 265 0 2 :=
  (runD V_n02r167.down c_n02w264.down (by decide) (by decide))

private def F_n02r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (263, 2)]
private def I_n02r168 : List (ℕ × ℕ) := [(0, 1), (3, 1367831029338), (1367831029340, 1367831029341), (1372680593235, 1372680593236), (1372680593238, 2740511622573), (2740511622575, 2740511622576)]
private def V_n02r168 : PLift (RootOK F_n02r168 I_n02r168 = true) := ⟨by decide +kernel⟩
private def c_n02w265 : PLift ((go 2 F_n02r168 (pp F_n02r168) (ps F_n02r168) 265 0 I_n02r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n167 : Ext F_n02r168 265 0 2 :=
  (runD V_n02r168.down c_n02w265.down (by decide) (by decide))

private def F_n02r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (263, 3)]
private def I_n02r169 : List (ℕ × ℕ) := [(0, 1), (3, 359739600186552), (359739600186554, 359739600186555), (361014996020805, 361014996020806), (361014996020808, 720754596207357), (720754596207359, 720754596207360)]
private def V_n02r169 : PLift (RootOK F_n02r169 I_n02r169 = true) := ⟨by decide +kernel⟩
private def c_n02w266 : PLift ((go 2 F_n02r169 (pp F_n02r169) (ps F_n02r169) 265 0 I_n02r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n168 : Ext F_n02r169 265 0 2 :=
  (runD V_n02r169.down c_n02w266.down (by decide) (by decide))

private def c_n02w267 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 265 269 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (269, 1)]
private def I_n02r170 : List (ℕ × ℕ) := [(0, 1), (3, 5318475702), (5318475704, 5318475705), (5338389735, 5338389736), (5338389738, 10656865437), (10656865439, 10656865440)]
private def V_n02r170 : PLift (RootOK F_n02r170 I_n02r170 = true) := ⟨by decide +kernel⟩
private def c_n02w268 : PLift ((go 2 F_n02r170 (pp F_n02r170) (ps F_n02r170) 271 0 I_n02r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n169 : Ext F_n02r170 271 0 2 :=
  (runD V_n02r170.down c_n02w268.down (by decide) (by decide))

private def F_n02r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (269, 2)]
private def I_n02r171 : List (ℕ × ℕ) := [(0, 1), (3, 1430709434514), (1430709434516, 1430709434517), (1436026838715, 1436026838716), (1436026838718, 2866736273229), (2866736273231, 2866736273232)]
private def V_n02r171 : PLift (RootOK F_n02r171 I_n02r171 = true) := ⟨by decide +kernel⟩
private def c_n02w269 : PLift ((go 2 F_n02r171 (pp F_n02r171) (ps F_n02r171) 271 0 I_n02r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n170 : Ext F_n02r171 271 0 2 :=
  (runD V_n02r171.down c_n02w269.down (by decide) (by decide))

private def F_n02r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (269, 3)]
private def I_n02r172 : List (ℕ × ℕ) := [(0, 1), (3, 384860877354942), (384860877354944, 384860877354945), (386291219614335, 386291219614336), (386291219614338, 771152096969277), (771152096969279, 771152096969280)]
private def V_n02r172 : PLift (RootOK F_n02r172 I_n02r172 = true) := ⟨by decide +kernel⟩
private def c_n02w270 : PLift ((go 2 F_n02r172 (pp F_n02r172) (ps F_n02r172) 271 0 I_n02r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n171 : Ext F_n02r172 271 0 2 :=
  (runD V_n02r172.down c_n02w270.down (by decide) (by decide))

private def F_n02r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (271, 1)]
private def I_n02r173 : List (ℕ × ℕ) := [(0, 1), (3, 5357724816), (5357724818, 5357724819), (5378080365, 5378080366), (5378080368, 10735805181), (10735805183, 10735805184)]
private def V_n02r173 : PLift (RootOK F_n02r173 I_n02r173 = true) := ⟨by decide +kernel⟩
private def c_n02w271 : PLift ((go 2 F_n02r173 (pp F_n02r173) (ps F_n02r173) 273 0 I_n02r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n172 : Ext F_n02r173 273 0 2 :=
  (runD V_n02r173.down c_n02w271.down (by decide) (by decide))

private def F_n02r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (271, 2)]
private def I_n02r174 : List (ℕ × ℕ) := [(0, 1), (3, 1451982895818), (1451982895820, 1451982895821), (1457459778915, 1457459778916), (1457459778918, 2909442674733), (2909442674735, 2909442674736)]
private def V_n02r174 : PLift (RootOK F_n02r174 I_n02r174 = true) := ⟨by decide +kernel⟩
private def c_n02w272 : PLift ((go 2 F_n02r174 (pp F_n02r174) (ps F_n02r174) 273 0 I_n02r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n173 : Ext F_n02r174 273 0 2 :=
  (runD V_n02r174.down c_n02w272.down (by decide) (by decide))

private def F_n02r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (271, 3)]
private def I_n02r175 : List (ℕ × ℕ) := [(0, 1), (3, 393487404237360), (393487404237362, 393487404237363), (394971600085965, 394971600085966), (394971600085968, 788459004323325), (788459004323327, 788459004323328)]
private def V_n02r175 : PLift (RootOK F_n02r175 I_n02r175 = true) := ⟨by decide +kernel⟩
private def c_n02w273 : PLift ((go 2 F_n02r175 (pp F_n02r175) (ps F_n02r175) 273 0 I_n02r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n174 : Ext F_n02r175 273 0 2 :=
  (runD V_n02r175.down c_n02w273.down (by decide) (by decide))

private def c_n02w274 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 273 277 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (277, 1)]
private def I_n02r176 : List (ℕ × ℕ) := [(0, 1), (3, 5475472158), (5475472160, 5475472161), (5497152255, 5497152256), (5497152258, 10972624413), (10972624415, 10972624416)]
private def V_n02r176 : PLift (RootOK F_n02r176 I_n02r176 = true) := ⟨by decide +kernel⟩
private def c_n02w275 : PLift ((go 2 F_n02r176 (pp F_n02r176) (ps F_n02r176) 279 0 I_n02r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n175 : Ext F_n02r176 279 0 2 :=
  (runD V_n02r176.down c_n02w275.down (by decide) (by decide))

private def F_n02r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (277, 2)]
private def I_n02r177 : List (ℕ × ℕ) := [(0, 1), (3, 1516745258466), (1516745258468, 1516745258469), (1522711174635, 1522711174636), (1522711174638, 3039456433101), (3039456433103, 3039456433104)]
private def V_n02r177 : PLift (RootOK F_n02r177 I_n02r177 = true) := ⟨by decide +kernel⟩
private def c_n02w276 : PLift ((go 2 F_n02r177 (pp F_n02r177) (ps F_n02r177) 279 0 I_n02r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n176 : Ext F_n02r177 279 0 2 :=
  (runD V_n02r177.down c_n02w276.down (by decide) (by decide))

private def F_n02r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (277, 3)]
private def I_n02r178 : List (ℕ × ℕ) := [(0, 1), (3, 420138476065782), (420138476065784, 420138476065785), (421790995373895, 421790995373896), (421790995373898, 841929471439677), (841929471439679, 841929471439680)]
private def V_n02r178 : PLift (RootOK F_n02r178 I_n02r178 = true) := ⟨by decide +kernel⟩
private def c_n02w277 : PLift ((go 2 F_n02r178 (pp F_n02r178) (ps F_n02r178) 279 0 I_n02r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n177 : Ext F_n02r178 279 0 2 :=
  (runD V_n02r178.down c_n02w277.down (by decide) (by decide))

private def c_n02w278 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 279 281 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (281, 1)]
private def I_n02r179 : List (ℕ × ℕ) := [(0, 1), (3, 5553970386), (5553970388, 5553970389), (5576533515, 5576533516), (5576533518, 11130503901), (11130503903, 11130503904)]
private def V_n02r179 : PLift (RootOK F_n02r179 I_n02r179 = true) := ⟨by decide +kernel⟩
private def c_n02w279 : PLift ((go 2 F_n02r179 (pp F_n02r179) (ps F_n02r179) 283 0 I_n02r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n178 : Ext F_n02r179 283 0 2 :=
  (runD V_n02r179.down c_n02w279.down (by decide) (by decide))

private def F_n02r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (281, 2)]
private def I_n02r180 : List (ℕ × ℕ) := [(0, 1), (3, 1560705149178), (1560705149180, 1560705149181), (1567005917715, 1567005917716), (1567005917718, 3127711066893), (3127711066895, 3127711066896)]
private def V_n02r180 : PLift (RootOK F_n02r180 I_n02r180 = true) := ⟨by decide +kernel⟩
private def c_n02w280 : PLift ((go 2 F_n02r180 (pp F_n02r180) (ps F_n02r180) 283 0 I_n02r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n179 : Ext F_n02r180 283 0 2 :=
  (runD V_n02r180.down c_n02w280.down (by decide) (by decide))

private def F_n02r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (281, 3)]
private def I_n02r181 : List (ℕ × ℕ) := [(0, 1), (3, 438558186389730), (438558186389732, 438558186389733), (440328662877915, 440328662877916), (440328662877918, 878886849267645), (878886849267647, 878886849267648)]
private def V_n02r181 : PLift (RootOK F_n02r181 I_n02r181 = true) := ⟨by decide +kernel⟩
private def c_n02w281 : PLift ((go 2 F_n02r181 (pp F_n02r181) (ps F_n02r181) 283 0 I_n02r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n180 : Ext F_n02r181 283 0 2 :=
  (runD V_n02r181.down c_n02w281.down (by decide) (by decide))

private def F_n02r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (283, 1)]
private def I_n02r182 : List (ℕ × ℕ) := [(0, 1), (3, 5593219500), (5593219502, 5593219503), (5616224145, 5616224146), (5616224148, 11209443645), (11209443647, 11209443648)]
private def V_n02r182 : PLift (RootOK F_n02r182 I_n02r182 = true) := ⟨by decide +kernel⟩
private def c_n02w282 : PLift ((go 2 F_n02r182 (pp F_n02r182) (ps F_n02r182) 285 0 I_n02r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n181 : Ext F_n02r182 285 0 2 :=
  (runD V_n02r182.down c_n02w282.down (by decide) (by decide))

private def F_n02r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (283, 2)]
private def I_n02r183 : List (ℕ × ℕ) := [(0, 1), (3, 1582920589218), (1582920589220, 1582920589221), (1589391433035, 1589391433036), (1589391433038, 3172312022253), (3172312022255, 3172312022256)]
private def V_n02r183 : PLift (RootOK F_n02r183 I_n02r183 = true) := ⟨by decide +kernel⟩
private def c_n02w283 : PLift ((go 2 F_n02r183 (pp F_n02r183) (ps F_n02r183) 285 0 I_n02r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n182 : Ext F_n02r183 285 0 2 :=
  (runD V_n02r183.down c_n02w283.down (by decide) (by decide))

private def F_n02r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (283, 3)]
private def I_n02r184 : List (ℕ × ℕ) := [(0, 1), (3, 447966566219412), (447966566219414, 447966566219415), (449797775548905, 449797775548906), (449797775548908, 897764341768317), (897764341768319, 897764341768320)]
private def V_n02r184 : PLift (RootOK F_n02r184 I_n02r184 = true) := ⟨by decide +kernel⟩
private def c_n02w284 : PLift ((go 2 F_n02r184 (pp F_n02r184) (ps F_n02r184) 285 0 I_n02r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n183 : Ext F_n02r184 285 0 2 :=
  (runD V_n02r184.down c_n02w284.down (by decide) (by decide))

private def c_n02w285 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 285 293 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (293, 1)]
private def I_n02r185 : List (ℕ × ℕ) := [(0, 1), (3, 5789465070), (5789465072, 5789465073), (5814677295, 5814677296), (5814677298, 11604142365), (11604142367, 11604142368)]
private def V_n02r185 : PLift (RootOK F_n02r185 I_n02r185 = true) := ⟨by decide +kernel⟩
private def c_n02w286 : PLift ((go 2 F_n02r185 (pp F_n02r185) (ps F_n02r185) 295 0 I_n02r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n184 : Ext F_n02r185 295 0 2 :=
  (runD V_n02r185.down c_n02w286.down (by decide) (by decide))

private def F_n02r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (293, 2)]
private def I_n02r186 : List (ℕ × ℕ) := [(0, 1), (3, 1696352736258), (1696352736260, 1696352736261), (1703700447435, 1703700447436), (1703700447438, 3400053183693), (3400053183695, 3400053183696)]
private def V_n02r186 : PLift (RootOK F_n02r186 I_n02r186 = true) := ⟨by decide +kernel⟩
private def c_n02w287 : PLift ((go 2 F_n02r186 (pp F_n02r186) (ps F_n02r186) 295 0 I_n02r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n185 : Ext F_n02r186 295 0 2 :=
  (runD V_n02r186.down c_n02w287.down (by decide) (by decide))

private def F_n02r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (293, 3)]
private def I_n02r187 : List (ℕ × ℕ) := [(0, 1), (3, 497031391194342), (497031391194344, 497031391194345), (499184231098455, 499184231098456), (499184231098458, 996215622292797), (996215622292799, 996215622292800)]
private def V_n02r187 : PLift (RootOK F_n02r187 I_n02r187 = true) := ⟨by decide +kernel⟩
private def c_n02w288 : PLift ((go 2 F_n02r187 (pp F_n02r187) (ps F_n02r187) 295 0 I_n02r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n186 : Ext F_n02r187 295 0 2 :=
  (runD V_n02r187.down c_n02w288.down (by decide) (by decide))

private def c_n02w289 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 295 307 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (307, 1)]
private def I_n02r188 : List (ℕ × ℕ) := [(0, 1), (3, 6064208868), (6064208870, 6064208871), (6092511705, 6092511706), (6092511708, 12156720573), (12156720575, 12156720576)]
private def V_n02r188 : PLift (RootOK F_n02r188 I_n02r188 = true) := ⟨by decide +kernel⟩
private def c_n02w290 : PLift ((go 2 F_n02r188 (pp F_n02r188) (ps F_n02r188) 309 0 I_n02r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n187 : Ext F_n02r188 309 0 2 :=
  (runD V_n02r188.down c_n02w290.down (by decide) (by decide))

private def F_n02r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (307, 2)]
private def I_n02r189 : List (ℕ × ℕ) := [(0, 1), (3, 1861751593266), (1861751593268, 1861751593269), (1870401093435, 1870401093436), (1870401093438, 3732152686701), (3732152686703, 3732152686704)]
private def V_n02r189 : PLift (RootOK F_n02r189 I_n02r189 = true) := ⟨by decide +kernel⟩
private def c_n02w291 : PLift ((go 2 F_n02r189 (pp F_n02r189) (ps F_n02r189) 309 0 I_n02r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n188 : Ext F_n02r189 309 0 2 :=
  (runD V_n02r189.down c_n02w291.down (by decide) (by decide))

private def F_n02r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (307, 3)]
private def I_n02r190 : List (ℕ × ℕ) := [(0, 1), (3, 571557778603452), (571557778603454, 571557778603455), (574213135684545, 574213135684546), (574213135684548, 1145770914287997), (1145770914287999, 1145770914288000)]
private def V_n02r190 : PLift (RootOK F_n02r190 I_n02r190 = true) := ⟨by decide +kernel⟩
private def c_n02w292 : PLift ((go 2 F_n02r190 (pp F_n02r190) (ps F_n02r190) 309 0 I_n02r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n189 : Ext F_n02r190 309 0 2 :=
  (runD V_n02r190.down c_n02w292.down (by decide) (by decide))

private def c_n02w293 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 309 311 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (311, 1)]
private def I_n02r191 : List (ℕ × ℕ) := [(0, 1), (3, 6142707096), (6142707098, 6142707099), (6171892965, 6171892966), (6171892968, 12314600061), (12314600063, 12314600064)]
private def V_n02r191 : PLift (RootOK F_n02r191 I_n02r191 = true) := ⟨by decide +kernel⟩
private def c_n02w294 : PLift ((go 2 F_n02r191 (pp F_n02r191) (ps F_n02r191) 313 0 I_n02r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n190 : Ext F_n02r191 313 0 2 :=
  (runD V_n02r191.down c_n02w294.down (by decide) (by decide))

private def F_n02r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (311, 2)]
private def I_n02r192 : List (ℕ × ℕ) := [(0, 1), (3, 1910421377658), (1910421377660, 1910421377661), (1919458712115, 1919458712116), (1919458712118, 3829880089773), (3829880089775, 3829880089776)]
private def V_n02r192 : PLift (RootOK F_n02r192 I_n02r192 = true) := ⟨by decide +kernel⟩
private def c_n02w295 : PLift ((go 2 F_n02r192 (pp F_n02r192) (ps F_n02r192) 313 0 I_n02r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n191 : Ext F_n02r192 313 0 2 :=
  (runD V_n02r192.down c_n02w295.down (by decide) (by decide))

private def F_n02r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (311, 3)]
private def I_n02r193 : List (ℕ × ℕ) := [(0, 1), (3, 594141087922440), (594141087922442, 594141087922443), (596951659467765, 596951659467766), (596951659467768, 1191092747390205), (1191092747390207, 1191092747390208)]
private def V_n02r193 : PLift (RootOK F_n02r193 I_n02r193 = true) := ⟨by decide +kernel⟩
private def c_n02w296 : PLift ((go 2 F_n02r193 (pp F_n02r193) (ps F_n02r193) 313 0 I_n02r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n192 : Ext F_n02r193 313 0 2 :=
  (runD V_n02r193.down c_n02w296.down (by decide) (by decide))

private def F_n02r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (313, 1)]
private def I_n02r194 : List (ℕ × ℕ) := [(0, 1), (3, 6181956210), (6181956212, 6181956213), (6211583595, 6211583596), (6211583598, 12393539805), (12393539807, 12393539808)]
private def V_n02r194 : PLift (RootOK F_n02r194 I_n02r194 = true) := ⟨by decide +kernel⟩
private def c_n02w297 : PLift ((go 2 F_n02r194 (pp F_n02r194) (ps F_n02r194) 315 0 I_n02r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n193 : Ext F_n02r194 315 0 2 :=
  (runD V_n02r194.down c_n02w297.down (by decide) (by decide))

private def F_n02r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (313, 2)]
private def I_n02r195 : List (ℕ × ℕ) := [(0, 1), (3, 1934991764538), (1934991764540, 1934991764541), (1944225665235, 1944225665236), (1944225665238, 3879217429773), (3879217429775, 3879217429776)]
private def V_n02r195 : PLift (RootOK F_n02r195 I_n02r195 = true) := ⟨by decide +kernel⟩
private def c_n02w298 : PLift ((go 2 F_n02r195 (pp F_n02r195) (ps F_n02r195) 315 0 I_n02r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n194 : Ext F_n02r195 315 0 2 :=
  (runD V_n02r195.down c_n02w298.down (by decide) (by decide))

private def F_n02r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (313, 3)]
private def I_n02r196 : List (ℕ × ℕ) := [(0, 1), (3, 605652461771202), (605652461771204, 605652461771205), (608542633218555, 608542633218556), (608542633218558, 1214195094989757), (1214195094989759, 1214195094989760)]
private def V_n02r196 : PLift (RootOK F_n02r196 I_n02r196 = true) := ⟨by decide +kernel⟩
private def c_n02w299 : PLift ((go 2 F_n02r196 (pp F_n02r196) (ps F_n02r196) 315 0 I_n02r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n195 : Ext F_n02r196 315 0 2 :=
  (runD V_n02r196.down c_n02w299.down (by decide) (by decide))

private def c_n02w300 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 315 317 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (317, 1)]
private def I_n02r197 : List (ℕ × ℕ) := [(0, 1), (3, 6260454438), (6260454440, 6260454441), (6290964855, 6290964856), (6290964858, 12551419293), (12551419295, 12551419296)]
private def V_n02r197 : PLift (RootOK F_n02r197 I_n02r197 = true) := ⟨by decide +kernel⟩
private def c_n02w301 : PLift ((go 2 F_n02r197 (pp F_n02r197) (ps F_n02r197) 319 0 I_n02r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n196 : Ext F_n02r197 319 0 2 :=
  (runD V_n02r197.down c_n02w301.down (by decide) (by decide))

private def F_n02r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (317, 2)]
private def I_n02r198 : List (ℕ × ℕ) := [(0, 1), (3, 1984603527666), (1984603527668, 1984603527669), (1994235859035, 1994235859036), (1994235859038, 3978839386701), (3978839386703, 3978839386704)]
private def V_n02r198 : PLift (RootOK F_n02r198 I_n02r198 = true) := ⟨by decide +kernel⟩
private def c_n02w302 : PLift ((go 2 F_n02r198 (pp F_n02r198) (ps F_n02r198) 319 0 I_n02r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n197 : Ext F_n02r198 319 0 2 :=
  (runD V_n02r198.down c_n02w302.down (by decide) (by decide))

private def F_n02r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (317, 3)]
private def I_n02r199 : List (ℕ × ℕ) := [(0, 1), (3, 629119357740942), (629119357740944, 629119357740945), (632172767314095, 632172767314096), (632172767314098, 1261292125055037), (1261292125055039, 1261292125055040)]
private def V_n02r199 : PLift (RootOK F_n02r199 I_n02r199 = true) := ⟨by decide +kernel⟩
private def c_n02w303 : PLift ((go 2 F_n02r199 (pp F_n02r199) (ps F_n02r199) 319 0 I_n02r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n198 : Ext F_n02r199 319 0 2 :=
  (runD V_n02r199.down c_n02w303.down (by decide) (by decide))

private def c_n02w304 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 319 331 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (331, 1)]
private def I_n02r200 : List (ℕ × ℕ) := [(0, 1), (3, 6535198236), (6535198238, 6535198239), (6568799265, 6568799266), (6568799268, 13103997501), (13103997503, 13103997504)]
private def V_n02r200 : PLift (RootOK F_n02r200 I_n02r200 = true) := ⟨by decide +kernel⟩
private def c_n02w305 : PLift ((go 2 F_n02r200 (pp F_n02r200) (ps F_n02r200) 333 0 I_n02r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n199 : Ext F_n02r200 333 0 2 :=
  (runD V_n02r200.down c_n02w305.down (by decide) (by decide))

private def F_n02r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (331, 2)]
private def I_n02r201 : List (ℕ × ℕ) := [(0, 1), (3, 2163190086978), (2163190086980, 2163190086981), (2174272556715, 2174272556716), (2174272556718, 4337462643693), (4337462643695, 4337462643696)]
private def V_n02r201 : PLift (RootOK F_n02r201 I_n02r201 = true) := ⟨by decide +kernel⟩
private def c_n02w306 : PLift ((go 2 F_n02r201 (pp F_n02r201) (ps F_n02r201) 333 0 I_n02r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n200 : Ext F_n02r201 333 0 2 :=
  (runD V_n02r201.down c_n02w306.down (by decide) (by decide))

private def F_n02r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (331, 3)]
private def I_n02r202 : List (ℕ × ℕ) := [(0, 1), (3, 716015958260580), (716015958260582, 716015958260583), (719684216272665, 719684216272666), (719684216272668, 1435700174533245), (1435700174533247, 1435700174533248)]
private def V_n02r202 : PLift (RootOK F_n02r202 I_n02r202 = true) := ⟨by decide +kernel⟩
private def c_n02w307 : PLift ((go 2 F_n02r202 (pp F_n02r202) (ps F_n02r202) 333 0 I_n02r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n201 : Ext F_n02r202 333 0 2 :=
  (runD V_n02r202.down c_n02w307.down (by decide) (by decide))

private def c_n02w308 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 333 337 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (337, 1)]
private def I_n02r203 : List (ℕ × ℕ) := [(0, 1), (3, 6652945578), (6652945580, 6652945581), (6687871155, 6687871156), (6687871158, 13340816733), (13340816735, 13340816736)]
private def V_n02r203 : PLift (RootOK F_n02r203 I_n02r203 = true) := ⟨by decide +kernel⟩
private def c_n02w309 : PLift ((go 2 F_n02r203 (pp F_n02r203) (ps F_n02r203) 339 0 I_n02r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n202 : Ext F_n02r203 339 0 2 :=
  (runD V_n02r203.down c_n02w309.down (by decide) (by decide))

private def F_n02r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (337, 2)]
private def I_n02r204 : List (ℕ × ℕ) := [(0, 1), (3, 2242082130666), (2242082130668, 2242082130669), (2253812579235, 2253812579236), (2253812579238, 4495894709901), (4495894709903, 4495894709904)]
private def V_n02r204 : PLift (RootOK F_n02r204 I_n02r204 = true) := ⟨by decide +kernel⟩
private def c_n02w310 : PLift ((go 2 F_n02r204 (pp F_n02r204) (ps F_n02r204) 339 0 I_n02r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n203 : Ext F_n02r204 339 0 2 :=
  (runD V_n02r204.down c_n02w310.down (by decide) (by decide))

private def F_n02r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (337, 3)]
private def I_n02r205 : List (ℕ × ℕ) := [(0, 1), (3, 755581717505322), (755581717505324, 755581717505325), (759534839202195, 759534839202196), (759534839202198, 1515116556707517), (1515116556707519, 1515116556707520)]
private def V_n02r205 : PLift (RootOK F_n02r205 I_n02r205 = true) := ⟨by decide +kernel⟩
private def c_n02w311 : PLift ((go 2 F_n02r205 (pp F_n02r205) (ps F_n02r205) 339 0 I_n02r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n204 : Ext F_n02r205 339 0 2 :=
  (runD V_n02r205.down c_n02w311.down (by decide) (by decide))

private def c_n02w312 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 339 347 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (347, 1)]
private def I_n02r206 : List (ℕ × ℕ) := [(0, 1), (3, 6849191148), (6849191150, 6849191151), (6886324305, 6886324306), (6886324308, 13735515453), (13735515455, 13735515456)]
private def V_n02r206 : PLift (RootOK F_n02r206 I_n02r206 = true) := ⟨by decide +kernel⟩
private def c_n02w313 : PLift ((go 2 F_n02r206 (pp F_n02r206) (ps F_n02r206) 349 0 I_n02r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n205 : Ext F_n02r206 349 0 2 :=
  (runD V_n02r206.down c_n02w313.down (by decide) (by decide))

private def F_n02r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (347, 2)]
private def I_n02r207 : List (ℕ × ℕ) := [(0, 1), (3, 2376708799266), (2376708799268, 2376708799269), (2389554533835, 2389554533836), (2389554533838, 4766263333101), (4766263333103, 4766263333104)]
private def V_n02r207 : PLift (RootOK F_n02r207 I_n02r207 = true) := ⟨by decide +kernel⟩
private def c_n02w314 : PLift ((go 2 F_n02r207 (pp F_n02r207) (ps F_n02r207) 349 0 I_n02r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n206 : Ext F_n02r207 349 0 2 :=
  (runD V_n02r207.down c_n02w314.down (by decide) (by decide))

private def F_n02r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (347, 3)]
private def I_n02r208 : List (ℕ × ℕ) := [(0, 1), (3, 824717992816212), (824717992816214, 824717992816215), (829175423240745, 829175423240746), (829175423240748, 1653893416056957), (1653893416056959, 1653893416056960)]
private def V_n02r208 : PLift (RootOK F_n02r208 I_n02r208 = true) := ⟨by decide +kernel⟩
private def c_n02w315 : PLift ((go 2 F_n02r208 (pp F_n02r208) (ps F_n02r208) 349 0 I_n02r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n207 : Ext F_n02r208 349 0 2 :=
  (runD V_n02r208.down c_n02w315.down (by decide) (by decide))

private def F_n02r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (349, 1)]
private def I_n02r209 : List (ℕ × ℕ) := [(0, 1), (3, 6888440262), (6888440264, 6888440265), (6926014935, 6926014936), (6926014938, 13814455197), (13814455199, 13814455200)]
private def V_n02r209 : PLift (RootOK F_n02r209 I_n02r209 = true) := ⟨by decide +kernel⟩
private def c_n02w316 : PLift ((go 2 F_n02r209 (pp F_n02r209) (ps F_n02r209) 351 0 I_n02r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n208 : Ext F_n02r209 351 0 2 :=
  (runD V_n02r209.down c_n02w316.down (by decide) (by decide))

private def F_n02r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (349, 2)]
private def I_n02r210 : List (ℕ × ℕ) := [(0, 1), (3, 2404105122354), (2404105122356, 2404105122357), (2417179212315, 2417179212316), (2417179212318, 4821284334669), (4821284334671, 4821284334672)]
private def V_n02r210 : PLift (RootOK F_n02r210 I_n02r210 = true) := ⟨by decide +kernel⟩
private def c_n02w317 : PLift ((go 2 F_n02r210 (pp F_n02r210) (ps F_n02r210) 351 0 I_n02r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n209 : Ext F_n02r210 351 0 2 :=
  (runD V_n02r210.down c_n02w317.down (by decide) (by decide))

private def F_n02r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (349, 3)]
private def I_n02r211 : List (ℕ × ℕ) := [(0, 1), (3, 839032727172462), (839032727172464, 839032727172465), (843595545097935, 843595545097936), (843595545097938, 1682628272270397), (1682628272270399, 1682628272270400)]
private def V_n02r211 : PLift (RootOK F_n02r211 I_n02r211 = true) := ⟨by decide +kernel⟩
private def c_n02w318 : PLift ((go 2 F_n02r211 (pp F_n02r211) (ps F_n02r211) 351 0 I_n02r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n210 : Ext F_n02r211 351 0 2 :=
  (runD V_n02r211.down c_n02w318.down (by decide) (by decide))

private def c_n02w319 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 351 353 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (353, 1)]
private def I_n02r212 : List (ℕ × ℕ) := [(0, 1), (3, 6966938490), (6966938492, 6966938493), (7005396195, 7005396196), (7005396198, 13972334685), (13972334687, 13972334688)]
private def V_n02r212 : PLift (RootOK F_n02r212 I_n02r212 = true) := ⟨by decide +kernel⟩
private def c_n02w320 : PLift ((go 2 F_n02r212 (pp F_n02r212) (ps F_n02r212) 355 0 I_n02r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n211 : Ext F_n02r212 355 0 2 :=
  (runD V_n02r212.down c_n02w320.down (by decide) (by decide))

private def F_n02r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (353, 2)]
private def I_n02r213 : List (ℕ × ℕ) := [(0, 1), (3, 2459368757898), (2459368757900, 2459368757901), (2472904856835, 2472904856836), (2472904856838, 4932273614733), (4932273614735, 4932273614736)]
private def V_n02r213 : PLift (RootOK F_n02r213 I_n02r213 = true) := ⟨by decide +kernel⟩
private def c_n02w321 : PLift ((go 2 F_n02r213 (pp F_n02r213) (ps F_n02r213) 355 0 I_n02r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n212 : Ext F_n02r213 355 0 2 :=
  (runD V_n02r213.down c_n02w321.down (by decide) (by decide))

private def F_n02r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (353, 3)]
private def I_n02r214 : List (ℕ × ℕ) := [(0, 1), (3, 868157211008922), (868157211008924, 868157211008925), (872935414462755, 872935414462756), (872935414462758, 1741092625471677), (1741092625471679, 1741092625471680)]
private def V_n02r214 : PLift (RootOK F_n02r214 I_n02r214 = true) := ⟨by decide +kernel⟩
private def c_n02w322 : PLift ((go 2 F_n02r214 (pp F_n02r214) (ps F_n02r214) 355 0 I_n02r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n213 : Ext F_n02r214 355 0 2 :=
  (runD V_n02r214.down c_n02w322.down (by decide) (by decide))

private def c_n02w323 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 355 359 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (359, 1)]
private def I_n02r215 : List (ℕ × ℕ) := [(0, 1), (3, 7084685832), (7084685834, 7084685835), (7124468085, 7124468086), (7124468088, 14209153917), (14209153919, 14209153920)]
private def V_n02r215 : PLift (RootOK F_n02r215 I_n02r215 = true) := ⟨by decide +kernel⟩
private def c_n02w324 : PLift ((go 2 F_n02r215 (pp F_n02r215) (ps F_n02r215) 361 0 I_n02r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n214 : Ext F_n02r215 361 0 2 :=
  (runD V_n02r215.down c_n02w324.down (by decide) (by decide))

private def F_n02r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (359, 2)]
private def I_n02r216 : List (ℕ × ℕ) := [(0, 1), (3, 2543441684634), (2543441684636, 2543441684637), (2557684042515, 2557684042516), (2557684042518, 5101125727149), (5101125727151, 5101125727152)]
private def V_n02r216 : PLift (RootOK F_n02r216 I_n02r216 = true) := ⟨by decide +kernel⟩
private def c_n02w325 : PLift ((go 2 F_n02r216 (pp F_n02r216) (ps F_n02r216) 361 0 I_n02r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n215 : Ext F_n02r216 361 0 2 :=
  (runD V_n02r216.down c_n02w325.down (by decide) (by decide))

private def F_n02r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (359, 3)]
private def I_n02r217 : List (ℕ × ℕ) := [(0, 1), (3, 913095604254552), (913095604254554, 913095604254555), (918208571262885, 918208571262886), (918208571262888, 1831304175517437), (1831304175517439, 1831304175517440)]
private def V_n02r217 : PLift (RootOK F_n02r217 I_n02r217 = true) := ⟨by decide +kernel⟩
private def c_n02w326 : PLift ((go 2 F_n02r217 (pp F_n02r217) (ps F_n02r217) 361 0 I_n02r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n216 : Ext F_n02r217 361 0 2 :=
  (runD V_n02r217.down c_n02w326.down (by decide) (by decide))

private def c_n02w327 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 361 367 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (367, 1)]
private def I_n02r218 : List (ℕ × ℕ) := [(0, 1), (3, 7241682288), (7241682290, 7241682291), (7283230605, 7283230606), (7283230608, 14524912893), (14524912895, 14524912896)]
private def V_n02r218 : PLift (RootOK F_n02r218 I_n02r218 = true) := ⟨by decide +kernel⟩
private def c_n02w328 : PLift ((go 2 F_n02r218 (pp F_n02r218) (ps F_n02r218) 369 0 I_n02r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n217 : Ext F_n02r218 369 0 2 :=
  (runD V_n02r218.down c_n02w328.down (by decide) (by decide))

private def F_n02r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (367, 2)]
private def I_n02r219 : List (ℕ × ℕ) := [(0, 1), (3, 2657736870666), (2657736870668, 2657736870669), (2672945632035, 2672945632036), (2672945632038, 5330682502701), (5330682502703, 5330682502704)]
private def V_n02r219 : PLift (RootOK F_n02r219 I_n02r219 = true) := ⟨by decide +kernel⟩
private def c_n02w329 : PLift ((go 2 F_n02r219 (pp F_n02r219) (ps F_n02r219) 369 0 I_n02r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n218 : Ext F_n02r219 369 0 2 :=
  (runD V_n02r219.down c_n02w329.down (by decide) (by decide))

private def F_n02r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (367, 3)]
private def I_n02r220 : List (ℕ × ℕ) := [(0, 1), (3, 975389471005392), (975389471005394, 975389471005395), (980971046956845, 980971046956846), (980971046956848, 1956360517962237), (1956360517962239, 1956360517962240)]
private def V_n02r220 : PLift (RootOK F_n02r220 I_n02r220 = true) := ⟨by decide +kernel⟩
private def c_n02w330 : PLift ((go 2 F_n02r220 (pp F_n02r220) (ps F_n02r220) 369 0 I_n02r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n219 : Ext F_n02r220 369 0 2 :=
  (runD V_n02r220.down c_n02w330.down (by decide) (by decide))

private def c_n02w331 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 369 373 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (373, 1)]
private def I_n02r221 : List (ℕ × ℕ) := [(0, 1), (3, 7359429630), (7359429632, 7359429633), (7402302495, 7402302496), (7402302498, 14761732125), (14761732127, 14761732128)]
private def V_n02r221 : PLift (RootOK F_n02r221 I_n02r221 = true) := ⟨by decide +kernel⟩
private def c_n02w332 : PLift ((go 2 F_n02r221 (pp F_n02r221) (ps F_n02r221) 375 0 I_n02r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n220 : Ext F_n02r221 375 0 2 :=
  (runD V_n02r221.down c_n02w332.down (by decide) (by decide))

private def F_n02r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (373, 2)]
private def I_n02r222 : List (ℕ × ℕ) := [(0, 1), (3, 2745106722978), (2745106722980, 2745106722981), (2761058830635, 2761058830636), (2761058830638, 5506165553613), (5506165553615, 5506165553616)]
private def V_n02r222 : PLift (RootOK F_n02r222 I_n02r222 = true) := ⟨by decide +kernel⟩
private def c_n02w333 : PLift ((go 2 F_n02r222 (pp F_n02r222) (ps F_n02r222) 375 0 I_n02r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n221 : Ext F_n02r222 375 0 2 :=
  (runD V_n02r222.down c_n02w333.down (by decide) (by decide))

private def F_n02r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (373, 3)]
private def I_n02r223 : List (ℕ × ℕ) := [(0, 1), (3, 1023924847141782), (1023924847141784, 1023924847141785), (1029874943826855, 1029874943826856), (1029874943826858, 2053799790968637), (2053799790968639, 2053799790968640)]
private def V_n02r223 : PLift (RootOK F_n02r223 I_n02r223 = true) := ⟨by decide +kernel⟩
private def c_n02w334 : PLift ((go 2 F_n02r223 (pp F_n02r223) (ps F_n02r223) 375 0 I_n02r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n222 : Ext F_n02r223 375 0 2 :=
  (runD V_n02r223.down c_n02w334.down (by decide) (by decide))

private def c_n02w335 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 375 379 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (379, 1)]
private def I_n02r224 : List (ℕ × ℕ) := [(0, 1), (3, 7477176972), (7477176974, 7477176975), (7521374385, 7521374386), (7521374388, 14998551357), (14998551359, 14998551360)]
private def V_n02r224 : PLift (RootOK F_n02r224 I_n02r224 = true) := ⟨by decide +kernel⟩
private def c_n02w336 : PLift ((go 2 F_n02r224 (pp F_n02r224) (ps F_n02r224) 381 0 I_n02r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n223 : Ext F_n02r224 381 0 2 :=
  (runD V_n02r224.down c_n02w336.down (by decide) (by decide))

private def F_n02r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (379, 2)]
private def I_n02r225 : List (ℕ × ℕ) := [(0, 1), (3, 2833889543394), (2833889543396, 2833889543397), (2850600891915, 2850600891916), (2850600891918, 5684490435309), (5684490435311, 5684490435312)]
private def V_n02r225 : PLift (RootOK F_n02r225 I_n02r225 = true) := ⟨by decide +kernel⟩
private def c_n02w337 : PLift ((go 2 F_n02r225 (pp F_n02r225) (ps F_n02r225) 381 0 I_n02r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n224 : Ext F_n02r225 381 0 2 :=
  (runD V_n02r225.down c_n02w337.down (by decide) (by decide))

private def F_n02r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (379, 3)]
private def I_n02r226 : List (ℕ × ℕ) := [(0, 1), (3, 1074044176417332), (1074044176417334, 1074044176417335), (1080377738035785, 1080377738035786), (1080377738035788, 2154421914453117), (2154421914453119, 2154421914453120)]
private def V_n02r226 : PLift (RootOK F_n02r226 I_n02r226 = true) := ⟨by decide +kernel⟩
private def c_n02w338 : PLift ((go 2 F_n02r226 (pp F_n02r226) (ps F_n02r226) 381 0 I_n02r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n225 : Ext F_n02r226 381 0 2 :=
  (runD V_n02r226.down c_n02w338.down (by decide) (by decide))

private def c_n02w339 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 381 383 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (383, 1)]
private def I_n02r227 : List (ℕ × ℕ) := [(0, 1), (3, 7555675200), (7555675202, 7555675203), (7600755645, 7600755646), (7600755648, 15156430845), (15156430847, 15156430848)]
private def V_n02r227 : PLift (RootOK F_n02r227 I_n02r227 = true) := ⟨by decide +kernel⟩
private def c_n02w340 : PLift ((go 2 F_n02r227 (pp F_n02r227) (ps F_n02r227) 385 0 I_n02r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n226 : Ext F_n02r227 385 0 2 :=
  (runD V_n02r227.down c_n02w340.down (by decide) (by decide))

private def F_n02r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (383, 2)]
private def I_n02r228 : List (ℕ × ℕ) := [(0, 1), (3, 2893863072618), (2893863072620, 2893863072621), (2911089412035, 2911089412036), (2911089412038, 5804952484653), (5804952484655, 5804952484656)]
private def V_n02r228 : PLift (RootOK F_n02r228 I_n02r228 = true) := ⟨by decide +kernel⟩
private def c_n02w341 : PLift ((go 2 F_n02r228 (pp F_n02r228) (ps F_n02r228) 385 0 I_n02r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n227 : Ext F_n02r228 385 0 2 :=
  (runD V_n02r228.down c_n02w341.down (by decide) (by decide))

private def F_n02r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (383, 3)]
private def I_n02r229 : List (ℕ × ℕ) := [(0, 1), (3, 1108349596283712), (1108349596283714, 1108349596283715), (1114947244809405, 1114947244809406), (1114947244809408, 2223296841093117), (2223296841093119, 2223296841093120)]
private def V_n02r229 : PLift (RootOK F_n02r229 I_n02r229 = true) := ⟨by decide +kernel⟩
private def c_n02w342 : PLift ((go 2 F_n02r229 (pp F_n02r229) (ps F_n02r229) 385 0 I_n02r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n228 : Ext F_n02r229 385 0 2 :=
  (runD V_n02r229.down c_n02w342.down (by decide) (by decide))

private def c_n02w343 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 385 389 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (389, 1)]
private def I_n02r230 : List (ℕ × ℕ) := [(0, 1), (3, 7673422542), (7673422544, 7673422545), (7719827535, 7719827536), (7719827538, 15393250077), (15393250079, 15393250080)]
private def V_n02r230 : PLift (RootOK F_n02r230 I_n02r230 = true) := ⟨by decide +kernel⟩
private def c_n02w344 : PLift ((go 2 F_n02r230 (pp F_n02r230) (ps F_n02r230) 391 0 I_n02r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n229 : Ext F_n02r230 391 0 2 :=
  (runD V_n02r230.down c_n02w344.down (by decide) (by decide))

private def F_n02r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (389, 2)]
private def I_n02r231 : List (ℕ × ℕ) := [(0, 1), (3, 2985000839874), (2985000839876, 2985000839877), (3003012911115, 3003012911116), (3003012911118, 5988013750989), (5988013750991, 5988013750992)]
private def V_n02r231 : PLift (RootOK F_n02r231 I_n02r231 = true) := ⟨by decide +kernel⟩
private def c_n02w345 : PLift ((go 2 F_n02r231 (pp F_n02r231) (ps F_n02r231) 391 0 I_n02r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n230 : Ext F_n02r231 391 0 2 :=
  (runD V_n02r231.down c_n02w345.down (by decide) (by decide))

private def F_n02r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (389, 3)]
private def I_n02r232 : List (ℕ × ℕ) := [(0, 1), (3, 1161165366182022), (1161165366182024, 1161165366182025), (1168172022423735, 1168172022423736), (1168172022423738, 2329337388605757), (2329337388605759, 2329337388605760)]
private def V_n02r232 : PLift (RootOK F_n02r232 I_n02r232 = true) := ⟨by decide +kernel⟩
private def c_n02w346 : PLift ((go 2 F_n02r232 (pp F_n02r232) (ps F_n02r232) 391 0 I_n02r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n231 : Ext F_n02r232 391 0 2 :=
  (runD V_n02r232.down c_n02w346.down (by decide) (by decide))

private def c_n02w347 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 391 397 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (397, 1)]
private def I_n02r233 : List (ℕ × ℕ) := [(0, 1), (3, 7830418998), (7830419000, 7830419001), (7878590055, 7878590056), (7878590058, 15709009053), (15709009055, 15709009056)]
private def V_n02r233 : PLift (RootOK F_n02r233 I_n02r233 = true) := ⟨by decide +kernel⟩
private def c_n02w348 : PLift ((go 2 F_n02r233 (pp F_n02r233) (ps F_n02r233) 399 0 I_n02r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n232 : Ext F_n02r233 399 0 2 :=
  (runD V_n02r233.down c_n02w348.down (by decide) (by decide))

private def F_n02r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (397, 2)]
private def I_n02r234 : List (ℕ × ℕ) := [(0, 1), (3, 3108715813266), (3108715813268, 3108715813269), (3127800251835, 3127800251836), (3127800251838, 6236516065101), (6236516065103, 6236516065104)]
private def V_n02r234 : PLift (RootOK F_n02r234 I_n02r234 = true) := ⟨by decide +kernel⟩
private def c_n02w349 : PLift ((go 2 F_n02r234 (pp F_n02r234) (ps F_n02r234) 399 0 I_n02r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n233 : Ext F_n02r234 399 0 2 :=
  (runD V_n02r234.down c_n02w349.down (by decide) (by decide))

private def F_n02r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (397, 3)]
private def I_n02r235 : List (ℕ × ℕ) := [(0, 1), (3, 1234160217337662), (1234160217337664, 1234160217337665), (1241736699978495, 1241736699978496), (1241736699978498, 2475896917316157), (2475896917316159, 2475896917316160)]
private def V_n02r235 : PLift (RootOK F_n02r235 I_n02r235 = true) := ⟨by decide +kernel⟩
private def c_n02w350 : PLift ((go 2 F_n02r235 (pp F_n02r235) (ps F_n02r235) 399 0 I_n02r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n234 : Ext F_n02r235 399 0 2 :=
  (runD V_n02r235.down c_n02w350.down (by decide) (by decide))

private def c_n02w351 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 399 401 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (401, 1)]
private def I_n02r236 : List (ℕ × ℕ) := [(0, 1), (3, 7908917226), (7908917228, 7908917229), (7957971315, 7957971316), (7957971318, 15866888541), (15866888543, 15866888544)]
private def V_n02r236 : PLift (RootOK F_n02r236 I_n02r236 = true) := ⟨by decide +kernel⟩
private def c_n02w352 : PLift ((go 2 F_n02r236 (pp F_n02r236) (ps F_n02r236) 403 0 I_n02r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n235 : Ext F_n02r236 403 0 2 :=
  (runD V_n02r236.down c_n02w352.down (by decide) (by decide))

private def F_n02r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (401, 2)]
private def I_n02r237 : List (ℕ × ℕ) := [(0, 1), (3, 3171515278698), (3171515278700, 3171515278701), (3191146497315, 3191146497316), (3191146497318, 6362661776013), (6362661776015, 6362661776016)]
private def V_n02r237 : PLift (RootOK F_n02r237 I_n02r237 = true) := ⟨by decide +kernel⟩
private def c_n02w353 : PLift ((go 2 F_n02r237 (pp F_n02r237) (ps F_n02r237) 403 0 I_n02r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n236 : Ext F_n02r237 403 0 2 :=
  (runD V_n02r237.down c_n02w353.down (by decide) (by decide))

private def F_n02r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (401, 3)]
private def I_n02r238 : List (ℕ × ℕ) := [(0, 1), (3, 1271777666228970), (1271777666228972, 1271777666228973), (1279649745423315, 1279649745423316), (1279649745423318, 2551427411652285), (2551427411652287, 2551427411652288)]
private def V_n02r238 : PLift (RootOK F_n02r238 I_n02r238 = true) := ⟨by decide +kernel⟩
private def c_n02w354 : PLift ((go 2 F_n02r238 (pp F_n02r238) (ps F_n02r238) 403 0 I_n02r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n237 : Ext F_n02r238 403 0 2 :=
  (runD V_n02r238.down c_n02w354.down (by decide) (by decide))

private def c_n02w355 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 403 409 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (409, 1)]
private def I_n02r239 : List (ℕ × ℕ) := [(0, 1), (3, 8065913682), (8065913684, 8065913685), (8116733835, 8116733836), (8116733838, 16182647517), (16182647519, 16182647520)]
private def V_n02r239 : PLift (RootOK F_n02r239 I_n02r239 = true) := ⟨by decide +kernel⟩
private def c_n02w356 : PLift ((go 2 F_n02r239 (pp F_n02r239) (ps F_n02r239) 411 0 I_n02r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n238 : Ext F_n02r239 411 0 2 :=
  (runD V_n02r239.down c_n02w356.down (by decide) (by decide))

private def F_n02r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (409, 2)]
private def I_n02r240 : List (ℕ × ℕ) := [(0, 1), (3, 3298998167034), (3298998167036, 3298998167037), (3319744138515, 3319744138516), (3319744138518, 6618742305549), (6618742305551, 6618742305552)]
private def V_n02r240 : PLift (RootOK F_n02r240 I_n02r240 = true) := ⟨by decide +kernel⟩
private def c_n02w357 : PLift ((go 2 F_n02r240 (pp F_n02r240) (ps F_n02r240) 411 0 I_n02r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n239 : Ext F_n02r240 411 0 2 :=
  (runD V_n02r240.down c_n02w357.down (by decide) (by decide))

private def F_n02r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 2), (409, 3)]
private def I_n02r241 : List (ℕ × ℕ) := [(0, 1), (3, 1349290289788002), (1349290289788004, 1349290289788005), (1357775352652635, 1357775352652636), (1357775352652638, 2707065642440637), (2707065642440639, 2707065642440640)]
private def V_n02r241 : PLift (RootOK F_n02r241 I_n02r241 = true) := ⟨by decide +kernel⟩
private def c_n02w358 : PLift ((go 2 F_n02r241 (pp F_n02r241) (ps F_n02r241) 411 0 I_n02r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n240 : Ext F_n02r241 411 0 2 :=
  (runD V_n02r241.down c_n02w358.down (by decide) (by decide))

private def c_n02w359 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 411 421 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w360 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 421 431 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w361 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 431 433 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w362 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 433 439 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w363 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 439 443 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w364 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 443 449 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w365 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 449 457 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w366 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 457 461 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w367 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 461 463 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w368 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 463 467 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w369 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 467 487 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w370 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 487 503 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w371 : PLift ((go 3 F_n02r163 (pp F_n02r163) (ps F_n02r163) 503 0 I_n02r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n241 : Ext F_n02r163 253 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n02r163.down c_n02w259.down (by decide) (by decide)) (ext_split (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n163, n02n164, n02n165]) (by decide)) (runD V_n02r163.down c_n02w263.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n166, n02n167, n02n168]) (by decide)) (runD V_n02r163.down c_n02w267.down (by decide) (by decide))) (ext_split (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n169, n02n170, n02n171]) (by decide)) (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n172, n02n173, n02n174]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n02r163.down c_n02w274.down (by decide) (by decide)) (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n175, n02n176, n02n177]) (by decide))) (ext_split (runD V_n02r163.down c_n02w278.down (by decide) (by decide)) (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n178, n02n179, n02n180]) (by decide)))) (ext_split (ext_split (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n181, n02n182, n02n183]) (by decide)) (runD V_n02r163.down c_n02w285.down (by decide) (by decide))) (ext_split (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n184, n02n185, n02n186]) (by decide)) (runD V_n02r163.down c_n02w289.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n187, n02n188, n02n189]) (by decide)) (ext_split (runD V_n02r163.down c_n02w293.down (by decide) (by decide)) (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n190, n02n191, n02n192]) (by decide)))) (ext_split (ext_split (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n193, n02n194, n02n195]) (by decide)) (runD V_n02r163.down c_n02w300.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n196, n02n197, n02n198]) (by decide)) (runD V_n02r163.down c_n02w304.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n199, n02n200, n02n201]) (by decide)) (runD V_n02r163.down c_n02w308.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n202, n02n203, n02n204]) (by decide)) (runD V_n02r163.down c_n02w312.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n205, n02n206, n02n207]) (by decide)) (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n208, n02n209, n02n210]) (by decide))) (ext_split (runD V_n02r163.down c_n02w319.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n211, n02n212, n02n213]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n02r163.down c_n02w323.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n214, n02n215, n02n216]) (by decide)) (runD V_n02r163.down c_n02w327.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n217, n02n218, n02n219]) (by decide)) (runD V_n02r163.down c_n02w331.down (by decide) (by decide))) (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n220, n02n221, n02n222]) (by decide)) (runD V_n02r163.down c_n02w335.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n223, n02n224, n02n225]) (by decide)) (runD V_n02r163.down c_n02w339.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n226, n02n227, n02n228]) (by decide)) (runD V_n02r163.down c_n02w343.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n229, n02n230, n02n231]) (by decide)) (runD V_n02r163.down c_n02w347.down (by decide) (by decide))) (ext_split (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n232, n02n233, n02n234]) (by decide)) (runD V_n02r163.down c_n02w351.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n235, n02n236, n02n237]) (by decide)) (runD V_n02r163.down c_n02w355.down (by decide) (by decide))) (ext_split (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n238, n02n239, n02n240]) (by decide)) (runD V_n02r163.down c_n02w359.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n02r163.down c_n02w360.down (by decide) (by decide)) (runD V_n02r163.down c_n02w361.down (by decide) (by decide))) (ext_split (runD V_n02r163.down c_n02w362.down (by decide) (by decide)) (runD V_n02r163.down c_n02w363.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (runD V_n02r163.down c_n02w364.down (by decide) (by decide)) (runD V_n02r163.down c_n02w365.down (by decide) (by decide))) (ext_split (runD V_n02r163.down c_n02w366.down (by decide) (by decide)) (runD V_n02r163.down c_n02w367.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n02r163.down c_n02w368.down (by decide) (by decide)) (runD V_n02r163.down c_n02w369.down (by decide) (by decide))) (ext_split (runD V_n02r163.down c_n02w370.down (by decide) (by decide)) (runD V_n02r163.down c_n02w371.down (by decide) (by decide))))))))

private def F_n02r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3)]
private def I_n02r242 : List (ℕ × ℕ) := [(0, 1), (3, 4925764428), (4925764430, 4925764431), (4981174065, 4981174066), (4981174068, 9906938493), (9906938495, 9906938496)]
private def V_n02r242 : PLift (RootOK F_n02r242 I_n02r242 = true) := ⟨by decide +kernel⟩
private def c_n02w372 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 253 257 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (257, 1)]
private def I_n02r243 : List (ℕ × ℕ) := [(0, 1), (3, 1275828397260), (1275828397262, 1275828397263), (1280161734705, 1280161734706), (1280161734708, 2555990131965), (2555990131967, 2555990131968)]
private def V_n02r243 : PLift (RootOK F_n02r243 I_n02r243 = true) := ⟨by decide +kernel⟩
private def c_n02w373 : PLift ((go 2 F_n02r243 (pp F_n02r243) (ps F_n02r243) 259 0 I_n02r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n242 : Ext F_n02r243 259 0 2 :=
  (runD V_n02r243.down c_n02w373.down (by decide) (by decide))

private def F_n02r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (257, 2)]
private def I_n02r244 : List (ℕ × ℕ) := [(0, 1), (3, 327897805035084), (327897805035086, 327897805035087), (329001565819185, 329001565819186), (329001565819188, 656899370854269), (656899370854271, 656899370854272)]
private def V_n02r244 : PLift (RootOK F_n02r244 I_n02r244 = true) := ⟨by decide +kernel⟩
private def c_n02w374 : PLift ((go 2 F_n02r244 (pp F_n02r244) (ps F_n02r244) 259 0 I_n02r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n243 : Ext F_n02r244 259 0 2 :=
  (runD V_n02r244.down c_n02w374.down (by decide) (by decide))

private def c_n02w375 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 259 263 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (263, 1)]
private def I_n02r245 : List (ℕ × ℕ) := [(0, 1), (3, 1305382983846), (1305382983848, 1305382983849), (1310048779095, 1310048779096), (1310048779098, 2615431762941), (2615431762943, 2615431762944)]
private def V_n02r245 : PLift (RootOK F_n02r245 I_n02r245 = true) := ⟨by decide +kernel⟩
private def c_n02w376 : PLift ((go 2 F_n02r245 (pp F_n02r245) (ps F_n02r245) 265 0 I_n02r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n244 : Ext F_n02r245 265 0 2 :=
  (runD V_n02r245.down c_n02w376.down (by decide) (by decide))

private def F_n02r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (263, 2)]
private def I_n02r246 : List (ℕ × ℕ) := [(0, 1), (3, 343325631690780), (343325631690782, 343325631690783), (344542828901985, 344542828901986), (344542828901988, 687868460592765), (687868460592767, 687868460592768)]
private def V_n02r246 : PLift (RootOK F_n02r246 I_n02r246 = true) := ⟨by decide +kernel⟩
private def c_n02w377 : PLift ((go 2 F_n02r246 (pp F_n02r246) (ps F_n02r246) 265 0 I_n02r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n245 : Ext F_n02r246 265 0 2 :=
  (runD V_n02r246.down c_n02w377.down (by decide) (by decide))

private def c_n02w378 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 265 269 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (269, 1)]
private def I_n02r247 : List (ℕ × ℕ) := [(0, 1), (3, 1334937570432), (1334937570434, 1334937570435), (1339935823485, 1339935823486), (1339935823488, 2674873393917), (2674873393919, 2674873393920)]
private def V_n02r247 : PLift (RootOK F_n02r247 I_n02r247 = true) := ⟨by decide +kernel⟩
private def c_n02w379 : PLift ((go 2 F_n02r247 (pp F_n02r247) (ps F_n02r247) 271 0 I_n02r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n246 : Ext F_n02r247 271 0 2 :=
  (runD V_n02r247.down c_n02w379.down (by decide) (by decide))

private def F_n02r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (269, 2)]
private def I_n02r248 : List (ℕ × ℕ) := [(0, 1), (3, 359108113385508), (359108113385510, 359108113385511), (360442736517465, 360442736517466), (360442736517468, 719550849902973), (719550849902975, 719550849902976)]
private def V_n02r248 : PLift (RootOK F_n02r248 I_n02r248 = true) := ⟨by decide +kernel⟩
private def c_n02w380 : PLift ((go 2 F_n02r248 (pp F_n02r248) (ps F_n02r248) 271 0 I_n02r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n247 : Ext F_n02r248 271 0 2 :=
  (runD V_n02r248.down c_n02w380.down (by decide) (by decide))

private def F_n02r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (271, 1)]
private def I_n02r249 : List (ℕ × ℕ) := [(0, 1), (3, 1344789099294), (1344789099296, 1344789099297), (1349898171615, 1349898171616), (1349898171618, 2694687270909), (2694687270911, 2694687270912)]
private def V_n02r249 : PLift (RootOK F_n02r249 I_n02r249 = true) := ⟨by decide +kernel⟩
private def c_n02w381 : PLift ((go 2 F_n02r249 (pp F_n02r249) (ps F_n02r249) 273 0 I_n02r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n248 : Ext F_n02r249 273 0 2 :=
  (runD V_n02r249.down c_n02w381.down (by decide) (by decide))

private def F_n02r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (271, 2)]
private def I_n02r250 : List (ℕ × ℕ) := [(0, 1), (3, 364447752847980), (364447752847982, 364447752847983), (365822404507665, 365822404507666), (365822404507668, 730270157355645), (730270157355647, 730270157355648)]
private def V_n02r250 : PLift (RootOK F_n02r250 I_n02r250 = true) := ⟨by decide +kernel⟩
private def c_n02w382 : PLift ((go 2 F_n02r250 (pp F_n02r250) (ps F_n02r250) 273 0 I_n02r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n249 : Ext F_n02r250 273 0 2 :=
  (runD V_n02r250.down c_n02w382.down (by decide) (by decide))

private def c_n02w383 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 273 277 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (277, 1)]
private def I_n02r251 : List (ℕ × ℕ) := [(0, 1), (3, 1374343685880), (1374343685882, 1374343685883), (1379785216005, 1379785216006), (1379785216008, 2754128901885), (2754128901887, 2754128901888)]
private def V_n02r251 : PLift (RootOK F_n02r251 I_n02r251 = true) := ⟨by decide +kernel⟩
private def c_n02w384 : PLift ((go 2 F_n02r251 (pp F_n02r251) (ps F_n02r251) 279 0 I_n02r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n250 : Ext F_n02r251 279 0 2 :=
  (runD V_n02r251.down c_n02w384.down (by decide) (by decide))

private def F_n02r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (277, 2)]
private def I_n02r252 : List (ℕ × ℕ) := [(0, 1), (3, 380703107928084), (380703107928086, 380703107928087), (382200504833385, 382200504833386), (382200504833388, 762903612761469), (762903612761471, 762903612761472)]
private def V_n02r252 : PLift (RootOK F_n02r252 I_n02r252 = true) := ⟨by decide +kernel⟩
private def c_n02w385 : PLift ((go 2 F_n02r252 (pp F_n02r252) (ps F_n02r252) 279 0 I_n02r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n251 : Ext F_n02r252 279 0 2 :=
  (runD V_n02r252.down c_n02w385.down (by decide) (by decide))

private def c_n02w386 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 279 281 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (281, 1)]
private def I_n02r253 : List (ℕ × ℕ) := [(0, 1), (3, 1394046743604), (1394046743606, 1394046743607), (1399709912265, 1399709912266), (1399709912268, 2793756655869), (2793756655871, 2793756655872)]
private def V_n02r253 : PLift (RootOK F_n02r253 I_n02r253 = true) := ⟨by decide +kernel⟩
private def c_n02w387 : PLift ((go 2 F_n02r253 (pp F_n02r253) (ps F_n02r253) 283 0 I_n02r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n252 : Ext F_n02r253 283 0 2 :=
  (runD V_n02r253.down c_n02w387.down (by decide) (by decide))

private def F_n02r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (281, 2)]
private def I_n02r254 : List (ℕ × ℕ) := [(0, 1), (3, 391737041892060), (391737041892062, 391737041892063), (393318485346465, 393318485346466), (393318485346468, 785055527238525), (785055527238527, 785055527238528)]
private def V_n02r254 : PLift (RootOK F_n02r254 I_n02r254 = true) := ⟨by decide +kernel⟩
private def c_n02w388 : PLift ((go 2 F_n02r254 (pp F_n02r254) (ps F_n02r254) 283 0 I_n02r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n253 : Ext F_n02r254 283 0 2 :=
  (runD V_n02r254.down c_n02w388.down (by decide) (by decide))

private def F_n02r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (283, 1)]
private def I_n02r255 : List (ℕ × ℕ) := [(0, 1), (3, 1403898272466), (1403898272468, 1403898272469), (1409672260395, 1409672260396), (1409672260398, 2813570532861), (2813570532863, 2813570532864)]
private def V_n02r255 : PLift (RootOK F_n02r255 I_n02r255 = true) := ⟨by decide +kernel⟩
private def c_n02w389 : PLift ((go 2 F_n02r255 (pp F_n02r255) (ps F_n02r255) 285 0 I_n02r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n254 : Ext F_n02r255 285 0 2 :=
  (runD V_n02r255.down c_n02w389.down (by decide) (by decide))

private def F_n02r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (283, 2)]
private def I_n02r256 : List (ℕ × ℕ) := [(0, 1), (3, 397313118047220), (397313118047222, 397313118047223), (398937249691785, 398937249691786), (398937249691788, 796250367739005), (796250367739007, 796250367739008)]
private def V_n02r256 : PLift (RootOK F_n02r256 I_n02r256 = true) := ⟨by decide +kernel⟩
private def c_n02w390 : PLift ((go 2 F_n02r256 (pp F_n02r256) (ps F_n02r256) 285 0 I_n02r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n255 : Ext F_n02r256 285 0 2 :=
  (runD V_n02r256.down c_n02w390.down (by decide) (by decide))

private def c_n02w391 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 285 293 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (293, 1)]
private def I_n02r257 : List (ℕ × ℕ) := [(0, 1), (3, 1453155916776), (1453155916778, 1453155916779), (1459484001045, 1459484001046), (1459484001048, 2912639917821), (2912639917823, 2912639917824)]
private def V_n02r257 : PLift (RootOK F_n02r257 I_n02r257 = true) := ⟨by decide +kernel⟩
private def c_n02w392 : PLift ((go 2 F_n02r257 (pp F_n02r257) (ps F_n02r257) 295 0 I_n02r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n256 : Ext F_n02r257 295 0 2 :=
  (runD V_n02r257.down c_n02w392.down (by decide) (by decide))

private def F_n02r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (293, 2)]
private def I_n02r258 : List (ℕ × ℕ) := [(0, 1), (3, 425784590554740), (425784590554742, 425784590554743), (427628812306185, 427628812306186), (427628812306188, 853413402860925), (853413402860927, 853413402860928)]
private def V_n02r258 : PLift (RootOK F_n02r258 I_n02r258 = true) := ⟨by decide +kernel⟩
private def c_n02w393 : PLift ((go 2 F_n02r258 (pp F_n02r258) (ps F_n02r258) 295 0 I_n02r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n257 : Ext F_n02r258 295 0 2 :=
  (runD V_n02r258.down c_n02w393.down (by decide) (by decide))

private def c_n02w394 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 295 307 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (307, 1)]
private def I_n02r259 : List (ℕ × ℕ) := [(0, 1), (3, 1522116618810), (1522116618812, 1522116618813), (1529220437955, 1529220437956), (1529220437958, 3051337056765), (3051337056767, 3051337056768)]
private def V_n02r259 : PLift (RootOK F_n02r259 I_n02r259 = true) := ⟨by decide +kernel⟩
private def c_n02w395 : PLift ((go 2 F_n02r259 (pp F_n02r259) (ps F_n02r259) 309 0 I_n02r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n258 : Ext F_n02r259 309 0 2 :=
  (runD V_n02r259.down c_n02w395.down (by decide) (by decide))

private def F_n02r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (307, 2)]
private def I_n02r260 : List (ℕ × ℕ) := [(0, 1), (3, 467299708914084), (467299708914086, 467299708914087), (469470674452185, 469470674452186), (469470674452188, 936770383366269), (936770383366271, 936770383366272)]
private def V_n02r260 : PLift (RootOK F_n02r260 I_n02r260 = true) := ⟨by decide +kernel⟩
private def c_n02w396 : PLift ((go 2 F_n02r260 (pp F_n02r260) (ps F_n02r260) 309 0 I_n02r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n259 : Ext F_n02r260 309 0 2 :=
  (runD V_n02r260.down c_n02w396.down (by decide) (by decide))

private def c_n02w397 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 309 311 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (311, 1)]
private def I_n02r261 : List (ℕ × ℕ) := [(0, 1), (3, 1541819676534), (1541819676536, 1541819676537), (1549145134215, 1549145134216), (1549145134218, 3090964810749), (3090964810751, 3090964810752)]
private def V_n02r261 : PLift (RootOK F_n02r261 I_n02r261 = true) := ⟨by decide +kernel⟩
private def c_n02w398 : PLift ((go 2 F_n02r261 (pp F_n02r261) (ps F_n02r261) 313 0 I_n02r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n260 : Ext F_n02r261 313 0 2 :=
  (runD V_n02r261.down c_n02w398.down (by decide) (by decide))

private def F_n02r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (311, 2)]
private def I_n02r262 : List (ℕ × ℕ) := [(0, 1), (3, 479515826341500), (479515826341502, 479515826341503), (481784136740865, 481784136740866), (481784136740868, 961299963082365), (961299963082367, 961299963082368)]
private def V_n02r262 : PLift (RootOK F_n02r262 I_n02r262 = true) := ⟨by decide +kernel⟩
private def c_n02w399 : PLift ((go 2 F_n02r262 (pp F_n02r262) (ps F_n02r262) 313 0 I_n02r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n261 : Ext F_n02r262 313 0 2 :=
  (runD V_n02r262.down c_n02w399.down (by decide) (by decide))

private def F_n02r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (313, 1)]
private def I_n02r263 : List (ℕ × ℕ) := [(0, 1), (3, 1551671205396), (1551671205398, 1551671205399), (1559107482345, 1559107482346), (1559107482348, 3110778687741), (3110778687743, 3110778687744)]
private def V_n02r263 : PLift (RootOK F_n02r263 I_n02r263 = true) := ⟨by decide +kernel⟩
private def c_n02w400 : PLift ((go 2 F_n02r263 (pp F_n02r263) (ps F_n02r263) 315 0 I_n02r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n262 : Ext F_n02r263 315 0 2 :=
  (runD V_n02r263.down c_n02w400.down (by decide) (by decide))

private def F_n02r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (313, 2)]
private def I_n02r264 : List (ℕ × ℕ) := [(0, 1), (3, 485682994228380), (485682994228382, 485682994228383), (488000641973985, 488000641973986), (488000641973988, 973683636202365), (973683636202367, 973683636202368)]
private def V_n02r264 : PLift (RootOK F_n02r264 I_n02r264 = true) := ⟨by decide +kernel⟩
private def c_n02w401 : PLift ((go 2 F_n02r264 (pp F_n02r264) (ps F_n02r264) 315 0 I_n02r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n263 : Ext F_n02r264 315 0 2 :=
  (runD V_n02r264.down c_n02w401.down (by decide) (by decide))

private def c_n02w402 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 315 317 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (317, 1)]
private def I_n02r265 : List (ℕ × ℕ) := [(0, 1), (3, 1571374263120), (1571374263122, 1571374263123), (1579032178605, 1579032178606), (1579032178608, 3150406441725), (3150406441727, 3150406441728)]
private def V_n02r265 : PLift (RootOK F_n02r265 I_n02r265 = true) := ⟨by decide +kernel⟩
private def c_n02w403 : PLift ((go 2 F_n02r265 (pp F_n02r265) (ps F_n02r265) 319 0 I_n02r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n264 : Ext F_n02r265 319 0 2 :=
  (runD V_n02r265.down c_n02w403.down (by decide) (by decide))

private def F_n02r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (317, 2)]
private def I_n02r266 : List (ℕ × ℕ) := [(0, 1), (3, 498135548348484), (498135548348486, 498135548348487), (500553200617785, 500553200617786), (500553200617788, 998688748966269), (998688748966271, 998688748966272)]
private def V_n02r266 : PLift (RootOK F_n02r266 I_n02r266 = true) := ⟨by decide +kernel⟩
private def c_n02w404 : PLift ((go 2 F_n02r266 (pp F_n02r266) (ps F_n02r266) 319 0 I_n02r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n265 : Ext F_n02r266 319 0 2 :=
  (runD V_n02r266.down c_n02w404.down (by decide) (by decide))

private def c_n02w405 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 319 331 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (331, 1)]
private def I_n02r267 : List (ℕ × ℕ) := [(0, 1), (3, 1640334965154), (1640334965156, 1640334965157), (1648768615515, 1648768615516), (1648768615518, 3289103580669), (3289103580671, 3289103580672)]
private def V_n02r267 : PLift (RootOK F_n02r267 I_n02r267 = true) := ⟨by decide +kernel⟩
private def c_n02w406 : PLift ((go 2 F_n02r267 (pp F_n02r267) (ps F_n02r267) 333 0 I_n02r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n266 : Ext F_n02r267 333 0 2 :=
  (runD V_n02r267.down c_n02w406.down (by decide) (by decide))

private def F_n02r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (331, 2)]
private def I_n02r268 : List (ℕ × ℕ) := [(0, 1), (3, 542960780405460), (542960780405462, 542960780405463), (545742411735465, 545742411735466), (545742411735468, 1088703192140925), (1088703192140927, 1088703192140928)]
private def V_n02r268 : PLift (RootOK F_n02r268 I_n02r268 = true) := ⟨by decide +kernel⟩
private def c_n02w407 : PLift ((go 2 F_n02r268 (pp F_n02r268) (ps F_n02r268) 333 0 I_n02r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n267 : Ext F_n02r268 333 0 2 :=
  (runD V_n02r268.down c_n02w407.down (by decide) (by decide))

private def c_n02w408 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 333 337 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (337, 1)]
private def I_n02r269 : List (ℕ × ℕ) := [(0, 1), (3, 1669889551740), (1669889551742, 1669889551743), (1678655659905, 1678655659906), (1678655659908, 3348545211645), (3348545211647, 3348545211648)]
private def V_n02r269 : PLift (RootOK F_n02r269 I_n02r269 = true) := ⟨by decide +kernel⟩
private def c_n02w409 : PLift ((go 2 F_n02r269 (pp F_n02r269) (ps F_n02r269) 339 0 I_n02r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n268 : Ext F_n02r269 339 0 2 :=
  (runD V_n02r269.down c_n02w409.down (by decide) (by decide))

private def F_n02r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (337, 2)]
private def I_n02r270 : List (ℕ × ℕ) := [(0, 1), (3, 562762685875884), (562762685875886, 562762685875887), (565706957387985, 565706957387986), (565706957387988, 1128469643263869), (1128469643263871, 1128469643263872)]
private def V_n02r270 : PLift (RootOK F_n02r270 I_n02r270 = true) := ⟨by decide +kernel⟩
private def c_n02w410 : PLift ((go 2 F_n02r270 (pp F_n02r270) (ps F_n02r270) 339 0 I_n02r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n269 : Ext F_n02r270 339 0 2 :=
  (runD V_n02r270.down c_n02w410.down (by decide) (by decide))

private def c_n02w411 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 339 347 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (347, 1)]
private def I_n02r271 : List (ℕ × ℕ) := [(0, 1), (3, 1719147196050), (1719147196052, 1719147196053), (1728467400555, 1728467400556), (1728467400558, 3447614596605), (3447614596607, 3447614596608)]
private def V_n02r271 : PLift (RootOK F_n02r271 I_n02r271 = true) := ⟨by decide +kernel⟩
private def c_n02w412 : PLift ((go 2 F_n02r271 (pp F_n02r271) (ps F_n02r271) 349 0 I_n02r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n270 : Ext F_n02r271 349 0 2 :=
  (runD V_n02r271.down c_n02w412.down (by decide) (by decide))

private def F_n02r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (347, 2)]
private def I_n02r272 : List (ℕ × ℕ) := [(0, 1), (3, 596553983968884), (596553983968886, 596553983968887), (599778187992585, 599778187992586), (599778187992588, 1196332171961469), (1196332171961471, 1196332171961472)]
private def V_n02r272 : PLift (RootOK F_n02r272 I_n02r272 = true) := ⟨by decide +kernel⟩
private def c_n02w413 : PLift ((go 2 F_n02r272 (pp F_n02r272) (ps F_n02r272) 349 0 I_n02r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n271 : Ext F_n02r272 349 0 2 :=
  (runD V_n02r272.down c_n02w413.down (by decide) (by decide))

private def F_n02r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (349, 1)]
private def I_n02r273 : List (ℕ × ℕ) := [(0, 1), (3, 1728998724912), (1728998724914, 1728998724915), (1738429748685, 1738429748686), (1738429748688, 3467428473597), (3467428473599, 3467428473600)]
private def V_n02r273 : PLift (RootOK F_n02r273 I_n02r273 = true) := ⟨by decide +kernel⟩
private def c_n02w414 : PLift ((go 2 F_n02r273 (pp F_n02r273) (ps F_n02r273) 351 0 I_n02r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n272 : Ext F_n02r273 351 0 2 :=
  (runD V_n02r273.down c_n02w414.down (by decide) (by decide))

private def F_n02r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (349, 2)]
private def I_n02r274 : List (ℕ × ℕ) := [(0, 1), (3, 603430461933828), (603430461933830, 603430461933831), (606711982291065, 606711982291066), (606711982291068, 1210142444224893), (1210142444224895, 1210142444224896)]
private def V_n02r274 : PLift (RootOK F_n02r274 I_n02r274 = true) := ⟨by decide +kernel⟩
private def c_n02w415 : PLift ((go 2 F_n02r274 (pp F_n02r274) (ps F_n02r274) 351 0 I_n02r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n273 : Ext F_n02r274 351 0 2 :=
  (runD V_n02r274.down c_n02w415.down (by decide) (by decide))

private def c_n02w416 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 351 353 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (353, 1)]
private def I_n02r275 : List (ℕ × ℕ) := [(0, 1), (3, 1748701782636), (1748701782638, 1748701782639), (1758354444945, 1758354444946), (1758354444948, 3507056227581), (3507056227583, 3507056227584)]
private def V_n02r275 : PLift (RootOK F_n02r275 I_n02r275 = true) := ⟨by decide +kernel⟩
private def c_n02w417 : PLift ((go 2 F_n02r275 (pp F_n02r275) (ps F_n02r275) 355 0 I_n02r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n274 : Ext F_n02r275 355 0 2 :=
  (runD V_n02r275.down c_n02w417.down (by decide) (by decide))

private def F_n02r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (353, 2)]
private def I_n02r276 : List (ℕ × ℕ) := [(0, 1), (3, 617301636210060), (617301636210062, 617301636210063), (620699119065585, 620699119065586), (620699119065588, 1238000755275645), (1238000755275647, 1238000755275648)]
private def V_n02r276 : PLift (RootOK F_n02r276 I_n02r276 = true) := ⟨by decide +kernel⟩
private def c_n02w418 : PLift ((go 2 F_n02r276 (pp F_n02r276) (ps F_n02r276) 355 0 I_n02r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n275 : Ext F_n02r276 355 0 2 :=
  (runD V_n02r276.down c_n02w418.down (by decide) (by decide))

private def c_n02w419 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 355 359 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n02r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (359, 1)]
private def I_n02r277 : List (ℕ × ℕ) := [(0, 1), (3, 1778256369222), (1778256369224, 1778256369225), (1788241489335, 1788241489336), (1788241489338, 3566497858557), (3566497858559, 3566497858560)]
private def V_n02r277 : PLift (RootOK F_n02r277 I_n02r277 = true) := ⟨by decide +kernel⟩
private def c_n02w420 : PLift ((go 2 F_n02r277 (pp F_n02r277) (ps F_n02r277) 361 0 I_n02r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n276 : Ext F_n02r277 361 0 2 :=
  (runD V_n02r277.down c_n02w420.down (by decide) (by decide))

private def F_n02r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 3), (359, 2)]
private def I_n02r278 : List (ℕ × ℕ) := [(0, 1), (3, 638403943490268), (638403943490270, 638403943490271), (641978694671265, 641978694671266), (641978694671268, 1280382638161533), (1280382638161535, 1280382638161536)]
private def V_n02r278 : PLift (RootOK F_n02r278 I_n02r278 = true) := ⟨by decide +kernel⟩
private def c_n02w421 : PLift ((go 2 F_n02r278 (pp F_n02r278) (ps F_n02r278) 361 0 I_n02r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n277 : Ext F_n02r278 361 0 2 :=
  (runD V_n02r278.down c_n02w421.down (by decide) (by decide))

private def c_n02w422 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 361 373 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w423 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 373 379 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w424 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 379 383 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w425 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 383 389 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w426 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 389 397 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w427 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 397 401 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w428 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 401 409 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w429 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 409 419 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w430 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 419 421 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w431 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 421 431 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w432 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 431 433 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w433 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 433 439 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w434 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 439 449 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w435 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 449 461 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w436 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 461 479 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w437 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 479 503 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w438 : PLift ((go 3 F_n02r242 (pp F_n02r242) (ps F_n02r242) 503 0 I_n02r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n278 : Ext F_n02r242 253 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n02r242.down c_n02w372.down (by decide) (by decide)) (ext_split (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n242, n02n243]) (by decide)) (runD V_n02r242.down c_n02w375.down (by decide) (by decide)))) (ext_split (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n244, n02n245]) (by decide)) (ext_split (runD V_n02r242.down c_n02w378.down (by decide) (by decide)) (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n246, n02n247]) (by decide))))) (ext_split (ext_split (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n248, n02n249]) (by decide)) (ext_split (runD V_n02r242.down c_n02w383.down (by decide) (by decide)) (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n250, n02n251]) (by decide)))) (ext_split (runD V_n02r242.down c_n02w386.down (by decide) (by decide)) (ext_split (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n252, n02n253]) (by decide)) (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n254, n02n255]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n02r242.down c_n02w391.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n256, n02n257]) (by decide)) (runD V_n02r242.down c_n02w394.down (by decide) (by decide)))) (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n258, n02n259]) (by decide)) (ext_split (runD V_n02r242.down c_n02w397.down (by decide) (by decide)) (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n260, n02n261]) (by decide))))) (ext_split (ext_split (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n262, n02n263]) (by decide)) (ext_split (runD V_n02r242.down c_n02w402.down (by decide) (by decide)) (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n264, n02n265]) (by decide)))) (ext_split (runD V_n02r242.down c_n02w405.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n266, n02n267]) (by decide)) (runD V_n02r242.down c_n02w408.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n268, n02n269]) (by decide)) (ext_split (runD V_n02r242.down c_n02w411.down (by decide) (by decide)) (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n270, n02n271]) (by decide)))) (ext_split (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n272, n02n273]) (by decide)) (ext_split (runD V_n02r242.down c_n02w416.down (by decide) (by decide)) (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n274, n02n275]) (by decide))))) (ext_split (ext_split (runD V_n02r242.down c_n02w419.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n02n276, n02n277]) (by decide)) (runD V_n02r242.down c_n02w422.down (by decide) (by decide)))) (ext_split (runD V_n02r242.down c_n02w423.down (by decide) (by decide)) (ext_split (runD V_n02r242.down c_n02w424.down (by decide) (by decide)) (runD V_n02r242.down c_n02w425.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n02r242.down c_n02w426.down (by decide) (by decide)) (ext_split (runD V_n02r242.down c_n02w427.down (by decide) (by decide)) (runD V_n02r242.down c_n02w428.down (by decide) (by decide)))) (ext_split (runD V_n02r242.down c_n02w429.down (by decide) (by decide)) (ext_split (runD V_n02r242.down c_n02w430.down (by decide) (by decide)) (runD V_n02r242.down c_n02w431.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n02r242.down c_n02w432.down (by decide) (by decide)) (ext_split (runD V_n02r242.down c_n02w433.down (by decide) (by decide)) (runD V_n02r242.down c_n02w434.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n02r242.down c_n02w435.down (by decide) (by decide)) (runD V_n02r242.down c_n02w436.down (by decide) (by decide))) (ext_split (runD V_n02r242.down c_n02w437.down (by decide) (by decide)) (runD V_n02r242.down c_n02w438.down (by decide) (by decide))))))))

private def F_n02r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (251, 4)]
private def I_n02r279 : List (ℕ × ℕ) := [(0, 1), (3, 1236366872802), (1236366872804, 1236366872805), (1250274690315, 1250274690316), (1250274690318, 2486641563117), (2486641563119, 2486641563120)]
private def V_n02r279 : PLift (RootOK F_n02r279 I_n02r279 = true) := ⟨by decide +kernel⟩
private def c_n02w439 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 253 263 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w440 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 263 269 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w441 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 269 271 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w442 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 271 277 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w443 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 277 281 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w444 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 281 283 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w445 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 283 293 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w446 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 293 307 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w447 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 307 311 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w448 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 311 313 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w449 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 313 317 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w450 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 317 331 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w451 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 331 337 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w452 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 337 347 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w453 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 347 349 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w454 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 349 353 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w455 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 353 367 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w456 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 367 379 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w457 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 379 389 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w458 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 389 401 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w459 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 401 421 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w460 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 421 439 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w461 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 439 463 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n02w462 : PLift ((go 3 F_n02r279 (pp F_n02r279) (ps F_n02r279) 463 0 I_n02r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n02n279 : Ext F_n02r279 253 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (runD V_n02r279.down c_n02w439.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w440.down (by decide) (by decide)) (runD V_n02r279.down c_n02w441.down (by decide) (by decide)))) (ext_split (runD V_n02r279.down c_n02w442.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w443.down (by decide) (by decide)) (runD V_n02r279.down c_n02w444.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n02r279.down c_n02w445.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w446.down (by decide) (by decide)) (runD V_n02r279.down c_n02w447.down (by decide) (by decide)))) (ext_split (runD V_n02r279.down c_n02w448.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w449.down (by decide) (by decide)) (runD V_n02r279.down c_n02w450.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n02r279.down c_n02w451.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w452.down (by decide) (by decide)) (runD V_n02r279.down c_n02w453.down (by decide) (by decide)))) (ext_split (runD V_n02r279.down c_n02w454.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w455.down (by decide) (by decide)) (runD V_n02r279.down c_n02w456.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n02r279.down c_n02w457.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w458.down (by decide) (by decide)) (runD V_n02r279.down c_n02w459.down (by decide) (by decide)))) (ext_split (runD V_n02r279.down c_n02w460.down (by decide) (by decide)) (ext_split (runD V_n02r279.down c_n02w461.down (by decide) (by decide)) (runD V_n02r279.down c_n02w462.down (by decide) (by decide)))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (181, 2, true)] 183 0 3 (10 ^ 21) :=
  linkI (p := 181) (a := 2) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n02n162)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (251, 2, false)] 253 0 3 (10 ^ 21) :=
  linkI (p := 251) (a := 2) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n02n241, n02n278, n02n279]) e hae)

end Erdos470S173Ln02

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H1_R1.H3]
  exact ⟨Erdos470S173Ln02.k_0, Erdos470S173Ln02.k_1⟩

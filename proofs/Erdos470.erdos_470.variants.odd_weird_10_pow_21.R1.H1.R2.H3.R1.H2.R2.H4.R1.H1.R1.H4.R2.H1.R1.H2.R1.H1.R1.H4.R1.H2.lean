import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H1.R1.H2.R1.H1.R1.H4.R1.H2: odd weird numbers below 10^21 with prefix 3^2*5*7 and first new prime and exponent as listed in the statement. A kernel-checked exhaustive search over the remaining primes with abundance and size caps, ending at every abundant end in a pseudoperfect witness or a non-deficient proper divisor; the last prime is handled through subset-sum interval lists; the search is cut into small PLift checks joined by window-split and peel lemmas. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023). -/
namespace Erdos470S173Ln19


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

private def F_n19r0 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2)]
private def I_n19r0 : List (ℕ × ℕ) := [(0, 1), (3, 16064730), (16064732, 16064733), (16231635, 16231636), (16231638, 32296365), (32296367, 32296368)]
private def V_n19r0 : PLift (RootOK F_n19r0 I_n19r0 = true) := ⟨by decide +kernel⟩
private def F_n19r1 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (229, 1)]
private def I_n19r1 : List (ℕ × ℕ) := [(0, 1), (3, 3711120222), (3711120224, 3711120225), (3717044415, 3717044416), (3717044418, 7428164637), (7428164639, 7428164640)]
private def V_n19r1 : PLift (RootOK F_n19r1 I_n19r1 = true) := ⟨by decide +kernel⟩
private def c_n19w0 : PLift ((go 2 F_n19r1 (pp F_n19r1) (ps F_n19r1) 231 0 I_n19r1 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n0 : Ext F_n19r1 231 0 2 :=
  (runD V_n19r1.down c_n19w0.down (by decide) (by decide))

private def F_n19r2 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (229, 2)]
private def I_n19r2 : List (ℕ × ℕ) := [(0, 1), (3, 849878827890), (849878827892, 849878827893), (851203171035, 851203171036), (851203171038, 1701081998925), (1701081998927, 1701081998928)]
private def V_n19r2 : PLift (RootOK F_n19r2 I_n19r2 = true) := ⟨by decide +kernel⟩
private def c_n19w1 : PLift ((go 2 F_n19r2 (pp F_n19r2) (ps F_n19r2) 231 0 I_n19r2 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n1 : Ext F_n19r2 231 0 2 :=
  (runD V_n19r2.down c_n19w1.down (by decide) (by decide))

private def F_n19r3 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (229, 3)]
private def I_n19r3 : List (ℕ × ℕ) := [(0, 1), (3, 194622283883862), (194622283883864, 194622283883865), (194925526167015, 194925526167016), (194925526167018, 389547810050877), (389547810050879, 389547810050880)]
private def V_n19r3 : PLift (RootOK F_n19r3 I_n19r3 = true) := ⟨by decide +kernel⟩
private def c_n19w2 : PLift ((go 2 F_n19r3 (pp F_n19r3) (ps F_n19r3) 231 0 I_n19r3 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n2 : Ext F_n19r3 231 0 2 :=
  (runD V_n19r3.down c_n19w2.down (by decide) (by decide))

private def c_n19w3 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 231 233 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r4 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (233, 1)]
private def I_n19r4 : List (ℕ × ℕ) := [(0, 1), (3, 3775379154), (3775379156, 3775379157), (3781970955, 3781970956), (3781970958, 7557350109), (7557350111, 7557350112)]
private def V_n19r4 : PLift (RootOK F_n19r4 I_n19r4 = true) := ⟨by decide +kernel⟩
private def c_n19w4 : PLift ((go 2 F_n19r4 (pp F_n19r4) (ps F_n19r4) 235 0 I_n19r4 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n3 : Ext F_n19r4 235 0 2 :=
  (runD V_n19r4.down c_n19w4.down (by decide) (by decide))

private def F_n19r5 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (233, 2)]
private def I_n19r5 : List (ℕ × ℕ) := [(0, 1), (3, 879695639946), (879695639948, 879695639949), (881199232515, 881199232516), (881199232518, 1760894872461), (1760894872463, 1760894872464)]
private def V_n19r5 : PLift (RootOK F_n19r5 I_n19r5 = true) := ⟨by decide +kernel⟩
private def c_n19w5 : PLift ((go 2 F_n19r5 (pp F_n19r5) (ps F_n19r5) 235 0 I_n19r5 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n4 : Ext F_n19r5 235 0 2 :=
  (runD V_n19r5.down c_n19w5.down (by decide) (by decide))

private def F_n19r6 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (233, 3)]
private def I_n19r6 : List (ℕ × ℕ) := [(0, 1), (3, 204969116404482), (204969116404484, 204969116404485), (205319421175995, 205319421175996), (205319421175998, 410288537580477), (410288537580479, 410288537580480)]
private def V_n19r6 : PLift (RootOK F_n19r6 I_n19r6 = true) := ⟨by decide +kernel⟩
private def c_n19w6 : PLift ((go 2 F_n19r6 (pp F_n19r6) (ps F_n19r6) 235 0 I_n19r6 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n5 : Ext F_n19r6 235 0 2 :=
  (runD V_n19r6.down c_n19w6.down (by decide) (by decide))

private def c_n19w7 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 235 239 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r7 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (239, 1)]
private def I_n19r7 : List (ℕ × ℕ) := [(0, 1), (3, 3871767552), (3871767554, 3871767555), (3879360765, 3879360766), (3879360768, 7751128317), (7751128319, 7751128320)]
private def V_n19r7 : PLift (RootOK F_n19r7 I_n19r7 = true) := ⟨by decide +kernel⟩
private def c_n19w8 : PLift ((go 2 F_n19r7 (pp F_n19r7) (ps F_n19r7) 241 0 I_n19r7 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n6 : Ext F_n19r7 241 0 2 :=
  (runD V_n19r7.down c_n19w8.down (by decide) (by decide))

private def F_n19r8 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (239, 2)]
private def I_n19r8 : List (ℕ × ℕ) := [(0, 1), (3, 925384742010), (925384742012, 925384742013), (927167222835, 927167222836), (927167222838, 1852551964845), (1852551964847, 1852551964848)]
private def V_n19r8 : PLift (RootOK F_n19r8 I_n19r8 = true) := ⟨by decide +kernel⟩
private def c_n19w9 : PLift ((go 2 F_n19r8 (pp F_n19r8) (ps F_n19r8) 241 0 I_n19r8 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n7 : Ext F_n19r8 241 0 2 :=
  (runD V_n19r8.down c_n19w9.down (by decide) (by decide))

private def F_n19r9 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (239, 3)]
private def I_n19r9 : List (ℕ × ℕ) := [(0, 1), (3, 221166985637472), (221166985637474, 221166985637475), (221592966257565, 221592966257566), (221592966257568, 442759951895037), (442759951895039, 442759951895040)]
private def V_n19r9 : PLift (RootOK F_n19r9 I_n19r9 = true) := ⟨by decide +kernel⟩
private def c_n19w10 : PLift ((go 2 F_n19r9 (pp F_n19r9) (ps F_n19r9) 241 0 I_n19r9 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n8 : Ext F_n19r9 241 0 2 :=
  (runD V_n19r9.down c_n19w10.down (by decide) (by decide))

private def F_n19r10 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (241, 1)]
private def I_n19r10 : List (ℕ × ℕ) := [(0, 1), (3, 3903897018), (3903897020, 3903897021), (3911824035, 3911824036), (3911824038, 7815721053), (7815721055, 7815721056)]
private def V_n19r10 : PLift (RootOK F_n19r10 I_n19r10 = true) := ⟨by decide +kernel⟩
private def c_n19w11 : PLift ((go 2 F_n19r10 (pp F_n19r10) (ps F_n19r10) 243 0 I_n19r10 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n9 : Ext F_n19r10 243 0 2 :=
  (runD V_n19r10.down c_n19w11.down (by decide) (by decide))

private def F_n19r11 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (241, 2)]
private def I_n19r11 : List (ℕ × ℕ) := [(0, 1), (3, 940871478426), (940871478428, 940871478429), (942749592435, 942749592436), (942749592438, 1883621070861), (1883621070863, 1883621070864)]
private def V_n19r11 : PLift (RootOK F_n19r11 I_n19r11 = true) := ⟨by decide +kernel⟩
private def c_n19w12 : PLift ((go 2 F_n19r11 (pp F_n19r11) (ps F_n19r11) 243 0 I_n19r11 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n10 : Ext F_n19r11 243 0 2 :=
  (runD V_n19r11.down c_n19w12.down (by decide) (by decide))

private def F_n19r12 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (241, 3)]
private def I_n19r12 : List (ℕ × ℕ) := [(0, 1), (3, 226750058597754), (226750058597756, 226750058597757), (227202651776835, 227202651776836), (227202651776838, 453952710374589), (453952710374591, 453952710374592)]
private def V_n19r12 : PLift (RootOK F_n19r12 I_n19r12 = true) := ⟨by decide +kernel⟩
private def c_n19w13 : PLift ((go 2 F_n19r12 (pp F_n19r12) (ps F_n19r12) 243 0 I_n19r12 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n11 : Ext F_n19r12 243 0 2 :=
  (runD V_n19r12.down c_n19w13.down (by decide) (by decide))

private def c_n19w14 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 243 251 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r13 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (251, 1)]
private def I_n19r13 : List (ℕ × ℕ) := [(0, 1), (3, 4064544348), (4064544350, 4064544351), (4074140385, 4074140386), (4074140388, 8138684733), (8138684735, 8138684736)]
private def V_n19r13 : PLift (RootOK F_n19r13 I_n19r13 = true) := ⟨by decide +kernel⟩
private def c_n19w15 : PLift ((go 2 F_n19r13 (pp F_n19r13) (ps F_n19r13) 253 0 I_n19r13 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n12 : Ext F_n19r13 253 0 2 :=
  (runD V_n19r13.down c_n19w15.down (by decide) (by decide))

private def F_n19r14 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (251, 2)]
private def I_n19r14 : List (ℕ × ℕ) := [(0, 1), (3, 1020232928466), (1020232928468, 1020232928469), (1022609236635, 1022609236636), (1022609236638, 2042842165101), (2042842165103, 2042842165104)]
private def V_n19r14 : PLift (RootOK F_n19r14 I_n19r14 = true) := ⟨by decide +kernel⟩
private def c_n19w16 : PLift ((go 2 F_n19r14 (pp F_n19r14) (ps F_n19r14) 253 0 I_n19r14 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n13 : Ext F_n19r14 253 0 2 :=
  (runD V_n19r14.down c_n19w16.down (by decide) (by decide))

private def F_n19r15 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (251, 3)]
private def I_n19r15 : List (ℕ × ℕ) := [(0, 1), (3, 256078497342084), (256078497342086, 256078497342087), (256674918395385, 256674918395386), (256674918395388, 512753415737469), (512753415737471, 512753415737472)]
private def V_n19r15 : PLift (RootOK F_n19r15 I_n19r15 = true) := ⟨by decide +kernel⟩
private def c_n19w17 : PLift ((go 2 F_n19r15 (pp F_n19r15) (ps F_n19r15) 253 0 I_n19r15 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n14 : Ext F_n19r15 253 0 2 :=
  (runD V_n19r15.down c_n19w17.down (by decide) (by decide))

private def c_n19w18 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 253 257 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r16 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (257, 1)]
private def I_n19r16 : List (ℕ × ℕ) := [(0, 1), (3, 4160932746), (4160932748, 4160932749), (4171530195, 4171530196), (4171530198, 8332462941), (8332462943, 8332462944)]
private def V_n19r16 : PLift (RootOK F_n19r16 I_n19r16 = true) := ⟨by decide +kernel⟩
private def c_n19w19 : PLift ((go 2 F_n19r16 (pp F_n19r16) (ps F_n19r16) 259 0 I_n19r16 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n15 : Ext F_n19r16 259 0 2 :=
  (runD V_n19r16.down c_n19w19.down (by decide) (by decide))

private def F_n19r17 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (257, 2)]
private def I_n19r17 : List (ℕ × ℕ) := [(0, 1), (3, 1069392012858), (1069392012860, 1069392012861), (1072083260115, 1072083260116), (1072083260118, 2141475272973), (2141475272975, 2141475272976)]
private def V_n19r17 : PLift (RootOK F_n19r17 I_n19r17 = true) := ⟨by decide +kernel⟩
private def c_n19w20 : PLift ((go 2 F_n19r17 (pp F_n19r17) (ps F_n19r17) 259 0 I_n19r17 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n16 : Ext F_n19r17 259 0 2 :=
  (runD V_n19r17.down c_n19w20.down (by decide) (by decide))

private def F_n19r18 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (257, 3)]
private def I_n19r18 : List (ℕ × ℕ) := [(0, 1), (3, 274833779601642), (274833779601644, 274833779601645), (275525397849555, 275525397849556), (275525397849558, 550359177451197), (550359177451199, 550359177451200)]
private def V_n19r18 : PLift (RootOK F_n19r18 I_n19r18 = true) := ⟨by decide +kernel⟩
private def c_n19w21 : PLift ((go 2 F_n19r18 (pp F_n19r18) (ps F_n19r18) 259 0 I_n19r18 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n17 : Ext F_n19r18 259 0 2 :=
  (runD V_n19r18.down c_n19w21.down (by decide) (by decide))

private def c_n19w22 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 259 263 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r19 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (263, 1)]
private def I_n19r19 : List (ℕ × ℕ) := [(0, 1), (3, 4257321144), (4257321146, 4257321147), (4268920005, 4268920006), (4268920008, 8526241149), (8526241151, 8526241152)]
private def V_n19r19 : PLift (RootOK F_n19r19 I_n19r19 = true) := ⟨by decide +kernel⟩
private def c_n19w23 : PLift ((go 2 F_n19r19 (pp F_n19r19) (ps F_n19r19) 265 0 I_n19r19 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n18 : Ext F_n19r19 265 0 2 :=
  (runD V_n19r19.down c_n19w23.down (by decide) (by decide))

private def F_n19r20 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (263, 2)]
private def I_n19r20 : List (ℕ × ℕ) := [(0, 1), (3, 1119707758026), (1119707758028, 1119707758029), (1122725961315, 1122725961316), (1122725961318, 2242433719341), (2242433719343, 2242433719344)]
private def V_n19r20 : PLift (RootOK F_n19r20 I_n19r20 = true) := ⟨by decide +kernel⟩
private def c_n19w24 : PLift ((go 2 F_n19r20 (pp F_n19r20) (ps F_n19r20) 265 0 I_n19r20 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n19 : Ext F_n19r20 265 0 2 :=
  (runD V_n19r20.down c_n19w24.down (by decide) (by decide))

private def F_n19r21 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (263, 3)]
private def I_n19r21 : List (ℕ × ℕ) := [(0, 1), (3, 294483172657992), (294483172657994, 294483172657995), (295276927825845, 295276927825846), (295276927825848, 589760100483837), (589760100483839, 589760100483840)]
private def V_n19r21 : PLift (RootOK F_n19r21 I_n19r21 = true) := ⟨by decide +kernel⟩
private def c_n19w25 : PLift ((go 2 F_n19r21 (pp F_n19r21) (ps F_n19r21) 265 0 I_n19r21 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n20 : Ext F_n19r21 265 0 2 :=
  (runD V_n19r21.down c_n19w25.down (by decide) (by decide))

private def c_n19w26 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 265 269 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r22 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (269, 1)]
private def I_n19r22 : List (ℕ × ℕ) := [(0, 1), (3, 4353709542), (4353709544, 4353709545), (4366309815, 4366309816), (4366309818, 8720019357), (8720019359, 8720019360)]
private def V_n19r22 : PLift (RootOK F_n19r22 I_n19r22 = true) := ⟨by decide +kernel⟩
private def c_n19w27 : PLift ((go 2 F_n19r22 (pp F_n19r22) (ps F_n19r22) 271 0 I_n19r22 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n21 : Ext F_n19r22 271 0 2 :=
  (runD V_n19r22.down c_n19w27.down (by decide) (by decide))

private def F_n19r23 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (269, 2)]
private def I_n19r23 : List (ℕ × ℕ) := [(0, 1), (3, 1171180163970), (1171180163972, 1171180163973), (1174537340235, 1174537340236), (1174537340238, 2345717504205), (2345717504207, 2345717504208)]
private def V_n19r23 : PLift (RootOK F_n19r23 I_n19r23 = true) := ⟨by decide +kernel⟩
private def c_n19w28 : PLift ((go 2 F_n19r23 (pp F_n19r23) (ps F_n19r23) 271 0 I_n19r23 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n22 : Ext F_n19r23 271 0 2 :=
  (runD V_n19r23.down c_n19w28.down (by decide) (by decide))

private def F_n19r24 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (269, 3)]
private def I_n19r24 : List (ℕ × ℕ) := [(0, 1), (3, 315047496405102), (315047496405104, 315047496405105), (315950544523215, 315950544523216), (315950544523218, 630998040928317), (630998040928319, 630998040928320)]
private def V_n19r24 : PLift (RootOK F_n19r24 I_n19r24 = true) := ⟨by decide +kernel⟩
private def c_n19w29 : PLift ((go 2 F_n19r24 (pp F_n19r24) (ps F_n19r24) 271 0 I_n19r24 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n23 : Ext F_n19r24 271 0 2 :=
  (runD V_n19r24.down c_n19w29.down (by decide) (by decide))

private def F_n19r25 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (271, 1)]
private def I_n19r25 : List (ℕ × ℕ) := [(0, 1), (3, 4385839008), (4385839010, 4385839011), (4398773085, 4398773086), (4398773088, 8784612093), (8784612095, 8784612096)]
private def V_n19r25 : PLift (RootOK F_n19r25 I_n19r25 = true) := ⟨by decide +kernel⟩
private def c_n19w30 : PLift ((go 2 F_n19r25 (pp F_n19r25) (ps F_n19r25) 273 0 I_n19r25 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n24 : Ext F_n19r25 273 0 2 :=
  (runD V_n19r25.down c_n19w30.down (by decide) (by decide))

private def F_n19r26 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (271, 2)]
private def I_n19r26 : List (ℕ × ℕ) := [(0, 1), (3, 1188594668346), (1188594668348, 1188594668349), (1192067506035, 1192067506036), (1192067506038, 2380662174381), (2380662174383, 2380662174384)]
private def V_n19r26 : PLift (RootOK F_n19r26 I_n19r26 = true) := ⟨by decide +kernel⟩
private def c_n19w31 : PLift ((go 2 F_n19r26 (pp F_n19r26) (ps F_n19r26) 273 0 I_n19r26 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n25 : Ext F_n19r26 273 0 2 :=
  (runD V_n19r26.down c_n19w31.down (by decide) (by decide))

private def F_n19r27 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (271, 3)]
private def I_n19r27 : List (ℕ × ℕ) := [(0, 1), (3, 322109187418944), (322109187418946, 322109187418947), (323050294135485, 323050294135486), (323050294135488, 645159481554429), (645159481554431, 645159481554432)]
private def V_n19r27 : PLift (RootOK F_n19r27 I_n19r27 = true) := ⟨by decide +kernel⟩
private def c_n19w32 : PLift ((go 2 F_n19r27 (pp F_n19r27) (ps F_n19r27) 273 0 I_n19r27 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n26 : Ext F_n19r27 273 0 2 :=
  (runD V_n19r27.down c_n19w32.down (by decide) (by decide))

private def c_n19w33 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 273 277 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r28 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (277, 1)]
private def I_n19r28 : List (ℕ × ℕ) := [(0, 1), (3, 4482227406), (4482227408, 4482227409), (4496162895, 4496162896), (4496162898, 8978390301), (8978390303, 8978390304)]
private def V_n19r28 : PLift (RootOK F_n19r28 I_n19r28 = true) := ⟨by decide +kernel⟩
private def c_n19w34 : PLift ((go 2 F_n19r28 (pp F_n19r28) (ps F_n19r28) 279 0 I_n19r28 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n27 : Ext F_n19r28 279 0 2 :=
  (runD V_n19r28.down c_n19w34.down (by decide) (by decide))

private def F_n19r29 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (277, 2)]
private def I_n19r29 : List (ℕ × ℕ) := [(0, 1), (3, 1241609288658), (1241609288660, 1241609288661), (1245437121915, 1245437121916), (1245437121918, 2487046410573), (2487046410575, 2487046410576)]
private def V_n19r29 : PLift (RootOK F_n19r29 I_n19r29 = true) := ⟨by decide +kernel⟩
private def c_n19w35 : PLift ((go 2 F_n19r29 (pp F_n19r29) (ps F_n19r29) 279 0 I_n19r29 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n28 : Ext F_n19r29 279 0 2 :=
  (runD V_n19r29.down c_n19w35.down (by decide) (by decide))

private def F_n19r30 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (277, 3)]
private def I_n19r30 : List (ℕ × ℕ) := [(0, 1), (3, 343925805255462), (343925805255464, 343925805255465), (344986082770455, 344986082770456), (344986082770458, 688911888025917), (688911888025919, 688911888025920)]
private def V_n19r30 : PLift (RootOK F_n19r30 I_n19r30 = true) := ⟨by decide +kernel⟩
private def c_n19w36 : PLift ((go 2 F_n19r30 (pp F_n19r30) (ps F_n19r30) 279 0 I_n19r30 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n29 : Ext F_n19r30 279 0 2 :=
  (runD V_n19r30.down c_n19w36.down (by decide) (by decide))

private def c_n19w37 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 279 281 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r31 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (281, 1)]
private def I_n19r31 : List (ℕ × ℕ) := [(0, 1), (3, 4546486338), (4546486340, 4546486341), (4561089435, 4561089436), (4561089438, 9107575773), (9107575775, 9107575776)]
private def V_n19r31 : PLift (RootOK F_n19r31 I_n19r31 = true) := ⟨by decide +kernel⟩
private def c_n19w38 : PLift ((go 2 F_n19r31 (pp F_n19r31) (ps F_n19r31) 283 0 I_n19r31 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n30 : Ext F_n19r31 283 0 2 :=
  (runD V_n19r31.down c_n19w38.down (by decide) (by decide))

private def F_n19r32 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (281, 2)]
private def I_n19r32 : List (ℕ × ℕ) := [(0, 1), (3, 1277594958186), (1277594958188, 1277594958189), (1281666131235, 1281666131236), (1281666131238, 2559261089421), (2559261089423, 2559261089424)]
private def V_n19r32 : PLift (RootOK F_n19r32 I_n19r32 = true) := ⟨by decide +kernel⟩
private def c_n19w39 : PLift ((go 2 F_n19r32 (pp F_n19r32) (ps F_n19r32) 283 0 I_n19r32 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n31 : Ext F_n19r32 283 0 2 :=
  (runD V_n19r32.down c_n19w39.down (by decide) (by decide))

private def F_n19r33 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (281, 3)]
private def I_n19r33 : List (ℕ × ℕ) := [(0, 1), (3, 359004215547474), (359004215547476, 359004215547477), (360148182877035, 360148182877036), (360148182877038, 719152398424509), (719152398424511, 719152398424512)]
private def V_n19r33 : PLift (RootOK F_n19r33 I_n19r33 = true) := ⟨by decide +kernel⟩
private def c_n19w40 : PLift ((go 2 F_n19r33 (pp F_n19r33) (ps F_n19r33) 283 0 I_n19r33 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n32 : Ext F_n19r33 283 0 2 :=
  (runD V_n19r33.down c_n19w40.down (by decide) (by decide))

private def F_n19r34 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (283, 1)]
private def I_n19r34 : List (ℕ × ℕ) := [(0, 1), (3, 4578615804), (4578615806, 4578615807), (4593552705, 4593552706), (4593552708, 9172168509), (9172168511, 9172168512)]
private def V_n19r34 : PLift (RootOK F_n19r34 I_n19r34 = true) := ⟨by decide +kernel⟩
private def c_n19w41 : PLift ((go 2 F_n19r34 (pp F_n19r34) (ps F_n19r34) 285 0 I_n19r34 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n33 : Ext F_n19r34 285 0 2 :=
  (runD V_n19r34.down c_n19w41.down (by decide) (by decide))

private def F_n19r35 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (283, 2)]
private def I_n19r35 : List (ℕ × ℕ) := [(0, 1), (3, 1295780569746), (1295780569748, 1295780569749), (1299975415515, 1299975415516), (1299975415518, 2595755985261), (2595755985263, 2595755985264)]
private def V_n19r35 : PLift (RootOK F_n19r35 I_n19r35 = true) := ⟨by decide +kernel⟩
private def c_n19w42 : PLift ((go 2 F_n19r35 (pp F_n19r35) (ps F_n19r35) 285 0 I_n19r35 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n34 : Ext F_n19r35 285 0 2 :=
  (runD V_n19r35.down c_n19w42.down (by decide) (by decide))

private def F_n19r36 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (283, 3)]
private def I_n19r36 : List (ℕ × ℕ) := [(0, 1), (3, 366705933535332), (366705933535334, 366705933535335), (367893042590745, 367893042590746), (367893042590748, 734598976126077), (734598976126079, 734598976126080)]
private def V_n19r36 : PLift (RootOK F_n19r36 I_n19r36 = true) := ⟨by decide +kernel⟩
private def c_n19w43 : PLift ((go 2 F_n19r36 (pp F_n19r36) (ps F_n19r36) 285 0 I_n19r36 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n35 : Ext F_n19r36 285 0 2 :=
  (runD V_n19r36.down c_n19w43.down (by decide) (by decide))

private def c_n19w44 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 285 293 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r37 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (293, 1)]
private def I_n19r37 : List (ℕ × ℕ) := [(0, 1), (3, 4739263134), (4739263136, 4739263137), (4755869055, 4755869056), (4755869058, 9495132189), (9495132191, 9495132192)]
private def V_n19r37 : PLift (RootOK F_n19r37 I_n19r37 = true) := ⟨by decide +kernel⟩
private def c_n19w45 : PLift ((go 2 F_n19r37 (pp F_n19r37) (ps F_n19r37) 295 0 I_n19r37 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n36 : Ext F_n19r37 295 0 2 :=
  (runD V_n19r37.down c_n19w45.down (by decide) (by decide))

private def F_n19r38 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (293, 2)]
private def I_n19r38 : List (ℕ × ℕ) := [(0, 1), (3, 1388636395506), (1388636395508, 1388636395509), (1393469633115, 1393469633116), (1393469633118, 2782106028621), (2782106028623, 2782106028624)]
private def V_n19r38 : PLift (RootOK F_n19r38 I_n19r38 = true) := ⟨by decide +kernel⟩
private def c_n19w46 : PLift ((go 2 F_n19r38 (pp F_n19r38) (ps F_n19r38) 295 0 I_n19r38 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n37 : Ext F_n19r38 295 0 2 :=
  (runD V_n19r38.down c_n19w46.down (by decide) (by decide))

private def F_n19r39 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (293, 3)]
private def I_n19r39 : List (ℕ × ℕ) := [(0, 1), (3, 406870496180502), (406870496180504, 406870496180505), (408286602502695, 408286602502696), (408286602502698, 815157098683197), (815157098683199, 815157098683200)]
private def V_n19r39 : PLift (RootOK F_n19r39 I_n19r39 = true) := ⟨by decide +kernel⟩
private def c_n19w47 : PLift ((go 2 F_n19r39 (pp F_n19r39) (ps F_n19r39) 295 0 I_n19r39 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n38 : Ext F_n19r39 295 0 2 :=
  (runD V_n19r39.down c_n19w47.down (by decide) (by decide))

private def c_n19w48 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 295 307 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r40 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (307, 1)]
private def I_n19r40 : List (ℕ × ℕ) := [(0, 1), (3, 4964169396), (4964169398, 4964169399), (4983111945, 4983111946), (4983111948, 9947281341), (9947281343, 9947281344)]
private def V_n19r40 : PLift (RootOK F_n19r40 I_n19r40 = true) := ⟨by decide +kernel⟩
private def c_n19w49 : PLift ((go 2 F_n19r40 (pp F_n19r40) (ps F_n19r40) 309 0 I_n19r40 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n39 : Ext F_n19r40 309 0 2 :=
  (runD V_n19r40.down c_n19w49.down (by decide) (by decide))

private def F_n19r41 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (307, 2)]
private def I_n19r41 : List (ℕ × ℕ) := [(0, 1), (3, 1524032301858), (1524032301860, 1524032301861), (1529815367115, 1529815367116), (1529815367118, 3053847668973), (3053847668975, 3053847668976)]
private def V_n19r41 : PLift (RootOK F_n19r41 I_n19r41 = true) := ⟨by decide +kernel⟩
private def c_n19w50 : PLift ((go 2 F_n19r41 (pp F_n19r41) (ps F_n19r41) 309 0 I_n19r41 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n40 : Ext F_n19r41 309 0 2 :=
  (runD V_n19r41.down c_n19w50.down (by decide) (by decide))

private def F_n19r42 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (307, 3)]
private def I_n19r42 : List (ℕ × ℕ) := [(0, 1), (3, 467877948967692), (467877948967694, 467877948967695), (469653317704305, 469653317704306), (469653317704308, 937531266671997), (937531266671999, 937531266672000)]
private def V_n19r42 : PLift (RootOK F_n19r42 I_n19r42 = true) := ⟨by decide +kernel⟩
private def c_n19w51 : PLift ((go 2 F_n19r42 (pp F_n19r42) (ps F_n19r42) 309 0 I_n19r42 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n41 : Ext F_n19r42 309 0 2 :=
  (runD V_n19r42.down c_n19w51.down (by decide) (by decide))

private def c_n19w52 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 309 311 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r43 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (311, 1)]
private def I_n19r43 : List (ℕ × ℕ) := [(0, 1), (3, 5028428328), (5028428330, 5028428331), (5048038485, 5048038486), (5048038488, 10076466813), (10076466815, 10076466816)]
private def V_n19r43 : PLift (RootOK F_n19r43 I_n19r43 = true) := ⟨by decide +kernel⟩
private def c_n19w53 : PLift ((go 2 F_n19r43 (pp F_n19r43) (ps F_n19r43) 313 0 I_n19r43 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n42 : Ext F_n19r43 313 0 2 :=
  (runD V_n19r43.down c_n19w53.down (by decide) (by decide))

private def F_n19r44 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (311, 2)]
private def I_n19r44 : List (ℕ × ℕ) := [(0, 1), (3, 1563873507306), (1563873507308, 1563873507309), (1569939968835, 1569939968836), (1569939968838, 3133813476141), (3133813476143, 3133813476144)]
private def V_n19r44 : PLift (RootOK F_n19r44 I_n19r44 = true) := ⟨by decide +kernel⟩
private def c_n19w54 : PLift ((go 2 F_n19r44 (pp F_n19r44) (ps F_n19r44) 313 0 I_n19r44 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n43 : Ext F_n19r44 313 0 2 :=
  (runD V_n19r44.down c_n19w54.down (by decide) (by decide))

private def F_n19r45 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (311, 3)]
private def I_n19r45 : List (ℕ × ℕ) := [(0, 1), (3, 486364693069464), (486364693069466, 486364693069467), (488251330307685, 488251330307686), (488251330307688, 974616023377149), (974616023377151, 974616023377152)]
private def V_n19r45 : PLift (RootOK F_n19r45 I_n19r45 = true) := ⟨by decide +kernel⟩
private def c_n19w55 : PLift ((go 2 F_n19r45 (pp F_n19r45) (ps F_n19r45) 313 0 I_n19r45 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n44 : Ext F_n19r45 313 0 2 :=
  (runD V_n19r45.down c_n19w55.down (by decide) (by decide))

private def F_n19r46 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (313, 1)]
private def I_n19r46 : List (ℕ × ℕ) := [(0, 1), (3, 5060557794), (5060557796, 5060557797), (5080501755, 5080501756), (5080501758, 10141059549), (10141059551, 10141059552)]
private def V_n19r46 : PLift (RootOK F_n19r46 I_n19r46 = true) := ⟨by decide +kernel⟩
private def c_n19w56 : PLift ((go 2 F_n19r46 (pp F_n19r46) (ps F_n19r46) 315 0 I_n19r46 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n45 : Ext F_n19r46 315 0 2 :=
  (runD V_n19r46.down c_n19w56.down (by decide) (by decide))

private def F_n19r47 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (313, 2)]
private def I_n19r47 : List (ℕ × ℕ) := [(0, 1), (3, 1583986886826), (1583986886828, 1583986886829), (1590197049315, 1590197049316), (1590197049318, 3174183936141), (3174183936143, 3174183936144)]
private def V_n19r47 : PLift (RootOK F_n19r47 I_n19r47 = true) := ⟨by decide +kernel⟩
private def c_n19w57 : PLift ((go 2 F_n19r47 (pp F_n19r47) (ps F_n19r47) 315 0 I_n19r47 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n46 : Ext F_n19r47 315 0 2 :=
  (runD V_n19r47.down c_n19w57.down (by decide) (by decide))

private def F_n19r48 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (313, 3)]
private def I_n19r48 : List (ℕ × ℕ) := [(0, 1), (3, 495787927873842), (495787927873844, 495787927873845), (497731676435595, 497731676435596), (497731676435598, 993519604309437), (993519604309439, 993519604309440)]
private def V_n19r48 : PLift (RootOK F_n19r48 I_n19r48 = true) := ⟨by decide +kernel⟩
private def c_n19w58 : PLift ((go 2 F_n19r48 (pp F_n19r48) (ps F_n19r48) 315 0 I_n19r48 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n47 : Ext F_n19r48 315 0 2 :=
  (runD V_n19r48.down c_n19w58.down (by decide) (by decide))

private def c_n19w59 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 315 317 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r49 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (317, 1)]
private def I_n19r49 : List (ℕ × ℕ) := [(0, 1), (3, 5124816726), (5124816728, 5124816729), (5145428295, 5145428296), (5145428298, 10270245021), (10270245023, 10270245024)]
private def V_n19r49 : PLift (RootOK F_n19r49 I_n19r49 = true) := ⟨by decide +kernel⟩
private def c_n19w60 : PLift ((go 2 F_n19r49 (pp F_n19r49) (ps F_n19r49) 319 0 I_n19r49 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n48 : Ext F_n19r49 319 0 2 :=
  (runD V_n19r49.down c_n19w60.down (by decide) (by decide))

private def F_n19r50 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (317, 2)]
private def I_n19r50 : List (ℕ × ℕ) := [(0, 1), (3, 1624599199458), (1624599199460, 1624599199461), (1631100769515, 1631100769516), (1631100769518, 3255699968973), (3255699968975, 3255699968976)]
private def V_n19r50 : PLift (RootOK F_n19r50 I_n19r50 = true) := ⟨by decide +kernel⟩
private def c_n19w61 : PLift ((go 2 F_n19r50 (pp F_n19r50) (ps F_n19r50) 319 0 I_n19r50 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n49 : Ext F_n19r50 319 0 2 :=
  (runD V_n19r50.down c_n19w61.down (by decide) (by decide))

private def F_n19r51 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (317, 3)]
private def I_n19r51 : List (ℕ × ℕ) := [(0, 1), (3, 514997978525502), (514997978525504, 514997978525505), (517058943936255, 517058943936256), (517058943936258, 1032056922461757), (1032056922461759, 1032056922461760)]
private def V_n19r51 : PLift (RootOK F_n19r51 I_n19r51 = true) := ⟨by decide +kernel⟩
private def c_n19w62 : PLift ((go 2 F_n19r51 (pp F_n19r51) (ps F_n19r51) 319 0 I_n19r51 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n50 : Ext F_n19r51 319 0 2 :=
  (runD V_n19r51.down c_n19w62.down (by decide) (by decide))

private def c_n19w63 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 319 331 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r52 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (331, 1)]
private def I_n19r52 : List (ℕ × ℕ) := [(0, 1), (3, 5349722988), (5349722990, 5349722991), (5372671185, 5372671186), (5372671188, 10722394173), (10722394175, 10722394176)]
private def V_n19r52 : PLift (RootOK F_n19r52 I_n19r52 = true) := ⟨by decide +kernel⟩
private def c_n19w64 : PLift ((go 2 F_n19r52 (pp F_n19r52) (ps F_n19r52) 333 0 I_n19r52 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n51 : Ext F_n19r52 333 0 2 :=
  (runD V_n19r52.down c_n19w64.down (by decide) (by decide))

private def F_n19r53 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (331, 2)]
private def I_n19r53 : List (ℕ × ℕ) := [(0, 1), (3, 1770790606386), (1770790606388, 1770790606389), (1778354162235, 1778354162236), (1778354162238, 3549144768621), (3549144768623, 3549144768624)]
private def V_n19r53 : PLift (RootOK F_n19r53 I_n19r53 = true) := ⟨by decide +kernel⟩
private def c_n19w65 : PLift ((go 2 F_n19r53 (pp F_n19r53) (ps F_n19r53) 333 0 I_n19r53 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n52 : Ext F_n19r53 333 0 2 :=
  (runD V_n19r53.down c_n19w65.down (by decide) (by decide))

private def F_n19r54 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (331, 3)]
private def I_n19r54 : List (ℕ × ℕ) := [(0, 1), (3, 586131723011124), (586131723011126, 586131723011127), (588635227699785, 588635227699786), (588635227699788, 1174766950710909), (1174766950710911, 1174766950710912)]
private def V_n19r54 : PLift (RootOK F_n19r54 I_n19r54 = true) := ⟨by decide +kernel⟩
private def c_n19w66 : PLift ((go 2 F_n19r54 (pp F_n19r54) (ps F_n19r54) 333 0 I_n19r54 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n53 : Ext F_n19r54 333 0 2 :=
  (runD V_n19r54.down c_n19w66.down (by decide) (by decide))

private def c_n19w67 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 333 337 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r55 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (337, 1)]
private def I_n19r55 : List (ℕ × ℕ) := [(0, 1), (3, 5446111386), (5446111388, 5446111389), (5470060995, 5470060996), (5470060998, 10916172381), (10916172383, 10916172384)]
private def V_n19r55 : PLift (RootOK F_n19r55 I_n19r55 = true) := ⟨by decide +kernel⟩
private def c_n19w68 : PLift ((go 2 F_n19r55 (pp F_n19r55) (ps F_n19r55) 339 0 I_n19r55 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n54 : Ext F_n19r55 339 0 2 :=
  (runD V_n19r55.down c_n19w68.down (by decide) (by decide))

private def F_n19r56 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (337, 2)]
private def I_n19r56 : List (ℕ × ℕ) := [(0, 1), (3, 1835371834458), (1835371834460, 1835371834461), (1843410555315, 1843410555316), (1843410555318, 3678782389773), (3678782389775, 3678782389776)]
private def V_n19r56 : PLift (RootOK F_n19r56 I_n19r56 = true) := ⟨by decide +kernel⟩
private def c_n19w69 : PLift ((go 2 F_n19r56 (pp F_n19r56) (ps F_n19r56) 339 0 I_n19r56 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n55 : Ext F_n19r56 339 0 2 :=
  (runD V_n19r56.down c_n19w69.down (by decide) (by decide))

private def F_n19r57 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (337, 3)]
private def I_n19r57 : List (ℕ × ℕ) := [(0, 1), (3, 618520340509722), (618520340509724, 618520340509725), (621229357141155, 621229357141156), (621229357141158, 1239749697650877), (1239749697650879, 1239749697650880)]
private def V_n19r57 : PLift (RootOK F_n19r57 I_n19r57 = true) := ⟨by decide +kernel⟩
private def c_n19w70 : PLift ((go 2 F_n19r57 (pp F_n19r57) (ps F_n19r57) 339 0 I_n19r57 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n56 : Ext F_n19r57 339 0 2 :=
  (runD V_n19r57.down c_n19w70.down (by decide) (by decide))

private def c_n19w71 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 339 347 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r58 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (347, 1)]
private def I_n19r58 : List (ℕ × ℕ) := [(0, 1), (3, 5606758716), (5606758718, 5606758719), (5632377345, 5632377346), (5632377348, 11239136061), (11239136063, 11239136064)]
private def V_n19r58 : PLift (RootOK F_n19r58 I_n19r58 = true) := ⟨by decide +kernel⟩
private def c_n19w72 : PLift ((go 2 F_n19r58 (pp F_n19r58) (ps F_n19r58) 349 0 I_n19r58 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n57 : Ext F_n19r58 349 0 2 :=
  (runD V_n19r58.down c_n19w72.down (by decide) (by decide))

private def F_n19r59 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (347, 2)]
private def I_n19r59 : List (ℕ × ℕ) := [(0, 1), (3, 1945577571858), (1945577571860, 1945577571861), (1954434938715, 1954434938716), (1954434938718, 3900012510573), (3900012510575, 3900012510576)]
private def V_n19r59 : PLift (RootOK F_n19r59 I_n19r59 = true) := ⟨by decide +kernel⟩
private def c_n19w73 : PLift ((go 2 F_n19r59 (pp F_n19r59) (ps F_n19r59) 349 0 I_n19r59 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n58 : Ext F_n19r59 349 0 2 :=
  (runD V_n19r59.down c_n19w73.down (by decide) (by decide))

private def F_n19r60 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (347, 3)]
private def I_n19r60 : List (ℕ × ℕ) := [(0, 1), (3, 675115449732132), (675115449732134, 675115449732135), (678188923734105, 678188923734106), (678188923734108, 1353304373466237), (1353304373466239, 1353304373466240)]
private def V_n19r60 : PLift (RootOK F_n19r60 I_n19r60 = true) := ⟨by decide +kernel⟩
private def c_n19w74 : PLift ((go 2 F_n19r60 (pp F_n19r60) (ps F_n19r60) 349 0 I_n19r60 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n59 : Ext F_n19r60 349 0 2 :=
  (runD V_n19r60.down c_n19w74.down (by decide) (by decide))

private def F_n19r61 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (349, 1)]
private def I_n19r61 : List (ℕ × ℕ) := [(0, 1), (3, 5638888182), (5638888184, 5638888185), (5664840615, 5664840616), (5664840618, 11303728797), (11303728799, 11303728800)]
private def V_n19r61 : PLift (RootOK F_n19r61 I_n19r61 = true) := ⟨by decide +kernel⟩
private def c_n19w75 : PLift ((go 2 F_n19r61 (pp F_n19r61) (ps F_n19r61) 351 0 I_n19r61 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n60 : Ext F_n19r61 351 0 2 :=
  (runD V_n19r61.down c_n19w75.down (by decide) (by decide))

private def F_n19r62 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (349, 2)]
private def I_n19r62 : List (ℕ × ℕ) := [(0, 1), (3, 1968004272930), (1968004272932, 1968004272933), (1977029374635, 1977029374636), (1977029374638, 3945033647565), (3945033647567, 3945033647568)]
private def V_n19r62 : PLift (RootOK F_n19r62 I_n19r62 = true) := ⟨by decide +kernel⟩
private def c_n19w76 : PLift ((go 2 F_n19r62 (pp F_n19r62) (ps F_n19r62) 351 0 I_n19r62 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n61 : Ext F_n19r62 351 0 2 :=
  (runD V_n19r62.down c_n19w76.down (by decide) (by decide))

private def F_n19r63 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (349, 3)]
private def I_n19r63 : List (ℕ × ℕ) := [(0, 1), (3, 686833523549982), (686833523549984, 686833523549985), (689983251747615, 689983251747616), (689983251747618, 1376816775297597), (1376816775297599, 1376816775297600)]
private def V_n19r63 : PLift (RootOK F_n19r63 I_n19r63 = true) := ⟨by decide +kernel⟩
private def c_n19w77 : PLift ((go 2 F_n19r63 (pp F_n19r63) (ps F_n19r63) 351 0 I_n19r63 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n62 : Ext F_n19r63 351 0 2 :=
  (runD V_n19r63.down c_n19w77.down (by decide) (by decide))

private def c_n19w78 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 351 353 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r64 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (353, 1)]
private def I_n19r64 : List (ℕ × ℕ) := [(0, 1), (3, 5703147114), (5703147116, 5703147117), (5729767155, 5729767156), (5729767158, 11432914269), (11432914271, 11432914272)]
private def V_n19r64 : PLift (RootOK F_n19r64 I_n19r64 = true) := ⟨by decide +kernel⟩
private def c_n19w79 : PLift ((go 2 F_n19r64 (pp F_n19r64) (ps F_n19r64) 355 0 I_n19r64 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n63 : Ext F_n19r64 355 0 2 :=
  (runD V_n19r64.down c_n19w79.down (by decide) (by decide))

private def F_n19r65 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (353, 2)]
private def I_n19r65 : List (ℕ × ℕ) := [(0, 1), (3, 2013243228666), (2013243228668, 2013243228669), (2022607805715, 2022607805716), (2022607805718, 4035851034381), (4035851034383, 4035851034384)]
private def V_n19r65 : PLift (RootOK F_n19r65 I_n19r65 = true) := ⟨by decide +kernel⟩
private def c_n19w80 : PLift ((go 2 F_n19r65 (pp F_n19r65) (ps F_n19r65) 355 0 I_n19r65 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n64 : Ext F_n19r65 355 0 2 :=
  (runD V_n19r65.down c_n19w80.down (by decide) (by decide))

private def F_n19r66 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (353, 3)]
private def I_n19r66 : List (ℕ × ℕ) := [(0, 1), (3, 710674892016522), (710674892016524, 710674892016525), (713980555417395, 713980555417396), (713980555417398, 1424655447433917), (1424655447433919, 1424655447433920)]
private def V_n19r66 : PLift (RootOK F_n19r66 I_n19r66 = true) := ⟨by decide +kernel⟩
private def c_n19w81 : PLift ((go 2 F_n19r66 (pp F_n19r66) (ps F_n19r66) 355 0 I_n19r66 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n65 : Ext F_n19r66 355 0 2 :=
  (runD V_n19r66.down c_n19w81.down (by decide) (by decide))

private def c_n19w82 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 355 359 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r67 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (359, 1)]
private def I_n19r67 : List (ℕ × ℕ) := [(0, 1), (3, 5799535512), (5799535514, 5799535515), (5827156965, 5827156966), (5827156968, 11626692477), (11626692479, 11626692480)]
private def V_n19r67 : PLift (RootOK F_n19r67 I_n19r67 = true) := ⟨by decide +kernel⟩
private def c_n19w83 : PLift ((go 2 F_n19r67 (pp F_n19r67) (ps F_n19r67) 361 0 I_n19r67 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n66 : Ext F_n19r67 361 0 2 :=
  (runD V_n19r67.down c_n19w83.down (by decide) (by decide))

private def F_n19r68 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (359, 2)]
private def I_n19r68 : List (ℕ × ℕ) := [(0, 1), (3, 2082065546250), (2082065546252, 2082065546253), (2091949350435, 2091949350436), (2091949350438, 4174014896685), (4174014896687, 4174014896688)]
private def V_n19r68 : PLift (RootOK F_n19r68 I_n19r68 = true) := ⟨by decide +kernel⟩
private def c_n19w84 : PLift ((go 2 F_n19r68 (pp F_n19r68) (ps F_n19r68) 361 0 I_n19r68 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n67 : Ext F_n19r68 361 0 2 :=
  (runD V_n19r68.down c_n19w84.down (by decide) (by decide))

private def F_n19r69 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (359, 3)]
private def I_n19r69 : List (ℕ × ℕ) := [(0, 1), (3, 747461563401192), (747461563401194, 747461563401195), (751009816806165, 751009816806166), (751009816806168, 1498471380207357), (1498471380207359, 1498471380207360)]
private def V_n19r69 : PLift (RootOK F_n19r69 I_n19r69 = true) := ⟨by decide +kernel⟩
private def c_n19w85 : PLift ((go 2 F_n19r69 (pp F_n19r69) (ps F_n19r69) 361 0 I_n19r69 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n68 : Ext F_n19r69 361 0 2 :=
  (runD V_n19r69.down c_n19w85.down (by decide) (by decide))

private def c_n19w86 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 361 367 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r70 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (367, 1)]
private def I_n19r70 : List (ℕ × ℕ) := [(0, 1), (3, 5928053376), (5928053378, 5928053379), (5957010045, 5957010046), (5957010048, 11885063421), (11885063423, 11885063424)]
private def V_n19r70 : PLift (RootOK F_n19r70 I_n19r70 = true) := ⟨by decide +kernel⟩
private def c_n19w87 : PLift ((go 2 F_n19r70 (pp F_n19r70) (ps F_n19r70) 369 0 I_n19r70 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n69 : Ext F_n19r70 369 0 2 :=
  (runD V_n19r70.down c_n19w87.down (by decide) (by decide))

private def F_n19r71 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (367, 2)]
private def I_n19r71 : List (ℕ × ℕ) := [(0, 1), (3, 2175627886458), (2175627886460, 2175627886461), (2186222686515, 2186222686516), (2186222686518, 4361850572973), (4361850572975, 4361850572976)]
private def V_n19r71 : PLift (RootOK F_n19r71 I_n19r71 = true) := ⟨by decide +kernel⟩
private def c_n19w88 : PLift ((go 2 F_n19r71 (pp F_n19r71) (ps F_n19r71) 369 0 I_n19r71 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n70 : Ext F_n19r71 369 0 2 :=
  (runD V_n19r71.down c_n19w88.down (by decide) (by decide))

private def F_n19r72 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (367, 3)]
private def I_n19r72 : List (ℕ × ℕ) := [(0, 1), (3, 798455466627552), (798455466627554, 798455466627555), (802343725951005, 802343725951006), (802343725951008, 1600799192578557), (1600799192578559, 1600799192578560)]
private def V_n19r72 : PLift (RootOK F_n19r72 I_n19r72 = true) := ⟨by decide +kernel⟩
private def c_n19w89 : PLift ((go 2 F_n19r72 (pp F_n19r72) (ps F_n19r72) 369 0 I_n19r72 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n71 : Ext F_n19r72 369 0 2 :=
  (runD V_n19r72.down c_n19w89.down (by decide) (by decide))

private def c_n19w90 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 369 373 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r73 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (373, 1)]
private def I_n19r73 : List (ℕ × ℕ) := [(0, 1), (3, 6024441774), (6024441776, 6024441777), (6054399855, 6054399856), (6054399858, 12078841629), (12078841631, 12078841632)]
private def V_n19r73 : PLift (RootOK F_n19r73 I_n19r73 = true) := ⟨by decide +kernel⟩
private def c_n19w91 : PLift ((go 2 F_n19r73 (pp F_n19r73) (ps F_n19r73) 375 0 I_n19r73 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n72 : Ext F_n19r73 375 0 2 :=
  (runD V_n19r73.down c_n19w91.down (by decide) (by decide))

private def F_n19r74 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (373, 2)]
private def I_n19r74 : List (ℕ × ℕ) := [(0, 1), (3, 2247149079186), (2247149079188, 2247149079189), (2258291145915, 2258291145916), (2258291145918, 4505440225101), (4505440225103, 4505440225104)]
private def V_n19r74 : PLift (RootOK F_n19r74 I_n19r74 = true) := ⟨by decide +kernel⟩
private def c_n19w92 : PLift ((go 2 F_n19r74 (pp F_n19r74) (ps F_n19r74) 375 0 I_n19r74 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n73 : Ext F_n19r74 375 0 2 :=
  (runD V_n19r74.down c_n19w92.down (by decide) (by decide))

private def F_n19r75 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (373, 3)]
private def I_n19r75 : List (ℕ × ℕ) := [(0, 1), (3, 838186638833862), (838186638833864, 838186638833865), (842342597426295, 842342597426296), (842342597426298, 1680529236260157), (1680529236260159, 1680529236260160)]
private def V_n19r75 : PLift (RootOK F_n19r75 I_n19r75 = true) := ⟨by decide +kernel⟩
private def c_n19w93 : PLift ((go 2 F_n19r75 (pp F_n19r75) (ps F_n19r75) 375 0 I_n19r75 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n74 : Ext F_n19r75 375 0 2 :=
  (runD V_n19r75.down c_n19w93.down (by decide) (by decide))

private def c_n19w94 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 375 379 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r76 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (379, 1)]
private def I_n19r76 : List (ℕ × ℕ) := [(0, 1), (3, 6120830172), (6120830174, 6120830175), (6151789665, 6151789666), (6151789668, 12272619837), (12272619839, 12272619840)]
private def V_n19r76 : PLift (RootOK F_n19r76 I_n19r76 = true) := ⟨by decide +kernel⟩
private def c_n19w95 : PLift ((go 2 F_n19r76 (pp F_n19r76) (ps F_n19r76) 381 0 I_n19r76 [[403, 266, 131, 124, 60, 46, 10, 2, 6, 0]]).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n75 : Ext F_n19r76 381 0 2 :=
  (runD V_n19r76.down c_n19w95.down (by decide) (by decide))

private def F_n19r77 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (379, 2)]
private def I_n19r77 : List (ℕ × ℕ) := [(0, 1), (3, 2319826932690), (2319826932692, 2319826932693), (2331528283035, 2331528283036), (2331528283038, 4651355215725), (4651355215727, 4651355215728)]
private def V_n19r77 : PLift (RootOK F_n19r77 I_n19r77 = true) := ⟨by decide +kernel⟩
private def c_n19w96 : PLift ((go 2 F_n19r77 (pp F_n19r77) (ps F_n19r77) 381 0 I_n19r77 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n76 : Ext F_n19r77 381 0 2 :=
  (runD V_n19r77.down c_n19w96.down (by decide) (by decide))

private def F_n19r78 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (379, 3)]
private def I_n19r78 : List (ℕ × ℕ) := [(0, 1), (3, 879214439787012), (879214439787014, 879214439787015), (883649219270265, 883649219270266), (883649219270268, 1762863659057277), (1762863659057279, 1762863659057280)]
private def V_n19r78 : PLift (RootOK F_n19r78 I_n19r78 = true) := ⟨by decide +kernel⟩
private def c_n19w97 : PLift ((go 2 F_n19r78 (pp F_n19r78) (ps F_n19r78) 381 0 I_n19r78 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n77 : Ext F_n19r78 381 0 2 :=
  (runD V_n19r78.down c_n19w97.down (by decide) (by decide))

private def c_n19w98 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 381 383 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r79 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (383, 1)]
private def I_n19r79 : List (ℕ × ℕ) := [(0, 1), (3, 6185089104), (6185089106, 6185089107), (6216716205, 6216716206), (6216716208, 12401805309), (12401805311, 12401805312)]
private def V_n19r79 : PLift (RootOK F_n19r79 I_n19r79 = true) := ⟨by decide +kernel⟩
private def c_n19w99 : PLift ((go 2 F_n19r79 (pp F_n19r79) (ps F_n19r79) 385 0 I_n19r79 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n78 : Ext F_n19r79 385 0 2 :=
  (runD V_n19r79.down c_n19w99.down (by decide) (by decide))

private def F_n19r80 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (383, 2)]
private def I_n19r80 : List (ℕ × ℕ) := [(0, 1), (3, 2368921424346), (2368921424348, 2368921424349), (2381002306515, 2381002306516), (2381002306518, 4749923730861), (4749923730863, 4749923730864)]
private def V_n19r80 : PLift (RootOK F_n19r80 I_n19r80 = true) := ⟨by decide +kernel⟩
private def c_n19w100 : PLift ((go 2 F_n19r80 (pp F_n19r80) (ps F_n19r80) 385 0 I_n19r80 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n79 : Ext F_n19r80 385 0 2 :=
  (runD V_n19r80.down c_n19w100.down (by decide) (by decide))

private def F_n19r81 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (383, 3)]
private def I_n19r81 : List (ℕ × ℕ) := [(0, 1), (3, 907296937822032), (907296937822034, 907296937822035), (911923883395245, 911923883395246), (911923883395248, 1819220821217277), (1819220821217279, 1819220821217280)]
private def V_n19r81 : PLift (RootOK F_n19r81 I_n19r81 = true) := ⟨by decide +kernel⟩
private def c_n19w101 : PLift ((go 2 F_n19r81 (pp F_n19r81) (ps F_n19r81) 385 0 I_n19r81 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n80 : Ext F_n19r81 385 0 2 :=
  (runD V_n19r81.down c_n19w101.down (by decide) (by decide))

private def c_n19w102 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 385 389 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r82 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (389, 1)]
private def I_n19r82 : List (ℕ × ℕ) := [(0, 1), (3, 6281477502), (6281477504, 6281477505), (6314106015, 6314106016), (6314106018, 12595583517), (12595583519, 12595583520)]
private def V_n19r82 : PLift (RootOK F_n19r82 I_n19r82 = true) := ⟨by decide +kernel⟩
private def c_n19w103 : PLift ((go 2 F_n19r82 (pp F_n19r82) (ps F_n19r82) 391 0 I_n19r82 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n81 : Ext F_n19r82 391 0 2 :=
  (runD V_n19r82.down c_n19w103.down (by decide) (by decide))

private def F_n19r83 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (389, 2)]
private def I_n19r83 : List (ℕ × ℕ) := [(0, 1), (3, 2443527045810), (2443527045812, 2443527045813), (2456187239835, 2456187239836), (2456187239838, 4899714285645), (4899714285647, 4899714285648)]
private def V_n19r83 : PLift (RootOK F_n19r83 I_n19r83 = true) := ⟨by decide +kernel⟩
private def c_n19w104 : PLift ((go 2 F_n19r83 (pp F_n19r83) (ps F_n19r83) 391 0 I_n19r83 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n82 : Ext F_n19r83 391 0 2 :=
  (runD V_n19r83.down c_n19w104.down (by decide) (by decide))

private def F_n19r84 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (389, 3)]
private def I_n19r84 : List (ℕ × ℕ) := [(0, 1), (3, 950532053117622), (950532053117624, 950532053117625), (955456836295815, 955456836295816), (955456836295818, 1905988889413437), (1905988889413439, 1905988889413440)]
private def V_n19r84 : PLift (RootOK F_n19r84 I_n19r84 = true) := ⟨by decide +kernel⟩
private def c_n19w105 : PLift ((go 2 F_n19r84 (pp F_n19r84) (ps F_n19r84) 391 0 I_n19r84 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n83 : Ext F_n19r84 391 0 2 :=
  (runD V_n19r84.down c_n19w105.down (by decide) (by decide))

private def c_n19w106 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 391 397 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r85 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (397, 1)]
private def I_n19r85 : List (ℕ × ℕ) := [(0, 1), (3, 6409995366), (6409995368, 6409995369), (6443959095, 6443959096), (6443959098, 12853954461), (12853954463, 12853954464)]
private def V_n19r85 : PLift (RootOK F_n19r85 I_n19r85 = true) := ⟨by decide +kernel⟩
private def c_n19w107 : PLift ((go 2 F_n19r85 (pp F_n19r85) (ps F_n19r85) 399 0 I_n19r85 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n84 : Ext F_n19r85 399 0 2 :=
  (runD V_n19r85.down c_n19w107.down (by decide) (by decide))

private def F_n19r86 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (397, 2)]
private def I_n19r86 : List (ℕ × ℕ) := [(0, 1), (3, 2544800457858), (2544800457860, 2544800457861), (2558251760715, 2558251760716), (2558251760718, 5103052218573), (5103052218575, 5103052218576)]
private def V_n19r86 : PLift (RootOK F_n19r86 I_n19r86 = true) := ⟨by decide +kernel⟩
private def c_n19w108 : PLift ((go 2 F_n19r86 (pp F_n19r86) (ps F_n19r86) 399 0 I_n19r86 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n85 : Ext F_n19r86 399 0 2 :=
  (runD V_n19r86.down c_n19w108.down (by decide) (by decide))

private def F_n19r87 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (397, 3)]
private def I_n19r87 : List (ℕ × ℕ) := [(0, 1), (3, 1010285814067182), (1010285814067184, 1010285814067185), (1015625949003855, 1015625949003856), (1015625949003858, 2025911763071037), (2025911763071039, 2025911763071040)]
private def V_n19r87 : PLift (RootOK F_n19r87 I_n19r87 = true) := ⟨by decide +kernel⟩
private def c_n19w109 : PLift ((go 2 F_n19r87 (pp F_n19r87) (ps F_n19r87) 399 0 I_n19r87 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n86 : Ext F_n19r87 399 0 2 :=
  (runD V_n19r87.down c_n19w109.down (by decide) (by decide))

private def c_n19w110 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 399 401 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r88 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (401, 1)]
private def I_n19r88 : List (ℕ × ℕ) := [(0, 1), (3, 6474254298), (6474254300, 6474254301), (6508885635, 6508885636), (6508885638, 12983139933), (12983139935, 12983139936)]
private def V_n19r88 : PLift (RootOK F_n19r88 I_n19r88 = true) := ⟨by decide +kernel⟩
private def c_n19w111 : PLift ((go 2 F_n19r88 (pp F_n19r88) (ps F_n19r88) 403 0 I_n19r88 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n87 : Ext F_n19r88 403 0 2 :=
  (runD V_n19r88.down c_n19w111.down (by decide) (by decide))

private def F_n19r89 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (401, 2)]
private def I_n19r89 : List (ℕ × ℕ) := [(0, 1), (3, 2596208271066), (2596208271068, 2596208271069), (2610063139635, 2610063139636), (2610063139638, 5206271410701), (5206271410703, 5206271410704)]
private def V_n19r89 : PLift (RootOK F_n19r89 I_n19r89 = true) := ⟨by decide +kernel⟩
private def c_n19w112 : PLift ((go 2 F_n19r89 (pp F_n19r89) (ps F_n19r89) 403 0 I_n19r89 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n88 : Ext F_n19r89 403 0 2 :=
  (runD V_n19r89.down c_n19w112.down (by decide) (by decide))

private def F_n19r90 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (401, 3)]
private def I_n19r90 : List (ℕ × ℕ) := [(0, 1), (3, 1041079548995034), (1041079548995036, 1041079548995037), (1046635318993635, 1046635318993636), (1046635318993638, 2087714867988669), (2087714867988671, 2087714867988672)]
private def V_n19r90 : PLift (RootOK F_n19r90 I_n19r90 = true) := ⟨by decide +kernel⟩
private def c_n19w113 : PLift ((go 2 F_n19r90 (pp F_n19r90) (ps F_n19r90) 403 0 I_n19r90 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n89 : Ext F_n19r90 403 0 2 :=
  (runD V_n19r90.down c_n19w113.down (by decide) (by decide))

private def c_n19w114 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 403 409 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r91 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (409, 1)]
private def I_n19r91 : List (ℕ × ℕ) := [(0, 1), (3, 6602772162), (6602772164, 6602772165), (6638738715, 6638738716), (6638738718, 13241510877), (13241510879, 13241510880)]
private def V_n19r91 : PLift (RootOK F_n19r91 I_n19r91 = true) := ⟨by decide +kernel⟩
private def c_n19w115 : PLift ((go 2 F_n19r91 (pp F_n19r91) (ps F_n19r91) 411 0 I_n19r91 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n90 : Ext F_n19r91 411 0 2 :=
  (runD V_n19r91.down c_n19w115.down (by decide) (by decide))

private def F_n19r92 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (409, 2)]
private def I_n19r92 : List (ℕ × ℕ) := [(0, 1), (3, 2700566111850), (2700566111852, 2700566111853), (2715244134435, 2715244134436), (2715244134438, 5415810246285), (5415810246287, 5415810246288)]
private def V_n19r92 : PLift (RootOK F_n19r92 I_n19r92 = true) := ⟨by decide +kernel⟩
private def c_n19w116 : PLift ((go 2 F_n19r92 (pp F_n19r92) (ps F_n19r92) 411 0 I_n19r92 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n91 : Ext F_n19r92 411 0 2 :=
  (runD V_n19r92.down c_n19w116.down (by decide) (by decide))

private def F_n19r93 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (409, 3)]
private def I_n19r93 : List (ℕ × ℕ) := [(0, 1), (3, 1104531572044242), (1104531572044244, 1104531572044245), (1110534850983915, 1110534850983916), (1110534850983918, 2215066423028157), (2215066423028159, 2215066423028160)]
private def V_n19r93 : PLift (RootOK F_n19r93 I_n19r93 = true) := ⟨by decide +kernel⟩
private def c_n19w117 : PLift ((go 2 F_n19r93 (pp F_n19r93) (ps F_n19r93) 411 0 I_n19r93 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n92 : Ext F_n19r93 411 0 2 :=
  (runD V_n19r93.down c_n19w117.down (by decide) (by decide))

private def c_n19w118 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 411 419 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r94 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (419, 1)]
private def I_n19r94 : List (ℕ × ℕ) := [(0, 1), (3, 6763419492), (6763419494, 6763419495), (6801055065, 6801055066), (6801055068, 13564474557), (13564474559, 13564474560)]
private def V_n19r94 : PLift (RootOK F_n19r94 I_n19r94 = true) := ⟨by decide +kernel⟩
private def c_n19w119 : PLift ((go 2 F_n19r94 (pp F_n19r94) (ps F_n19r94) 421 0 I_n19r94 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n93 : Ext F_n19r94 421 0 2 :=
  (runD V_n19r94.down c_n19w119.down (by decide) (by decide))

private def F_n19r95 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (419, 2)]
private def I_n19r95 : List (ℕ × ℕ) := [(0, 1), (3, 2833905064770), (2833905064772, 2833905064773), (2849642072235, 2849642072236), (2849642072238, 5683547137005), (5683547137007, 5683547137008)]
private def V_n19r95 : PLift (RootOK F_n19r95 I_n19r95 = true) := ⟨by decide +kernel⟩
private def c_n19w120 : PLift ((go 2 F_n19r95 (pp F_n19r95) (ps F_n19r95) 421 0 I_n19r95 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n94 : Ext F_n19r95 421 0 2 :=
  (runD V_n19r95.down c_n19w120.down (by decide) (by decide))

private def F_n19r96 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (419, 3)]
private def I_n19r96 : List (ℕ × ℕ) := [(0, 1), (3, 1187406254436252), (1187406254436254, 1187406254436255), (1194000028266465, 1194000028266466), (1194000028266468, 2381406282702717), (2381406282702719, 2381406282702720)]
private def V_n19r96 : PLift (RootOK F_n19r96 I_n19r96 = true) := ⟨by decide +kernel⟩
private def c_n19w121 : PLift ((go 2 F_n19r96 (pp F_n19r96) (ps F_n19r96) 421 0 I_n19r96 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n95 : Ext F_n19r96 421 0 2 :=
  (runD V_n19r96.down c_n19w121.down (by decide) (by decide))

private def F_n19r97 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (421, 1)]
private def I_n19r97 : List (ℕ × ℕ) := [(0, 1), (3, 6795548958), (6795548960, 6795548961), (6833518335, 6833518336), (6833518338, 13629067293), (13629067295, 13629067296)]
private def V_n19r97 : PLift (RootOK F_n19r97 I_n19r97 = true) := ⟨by decide +kernel⟩
private def c_n19w122 : PLift ((go 2 F_n19r97 (pp F_n19r97) (ps F_n19r97) 423 0 I_n19r97 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n96 : Ext F_n19r97 423 0 2 :=
  (runD V_n19r97.down c_n19w122.down (by decide) (by decide))

private def F_n19r98 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (421, 2)]
private def I_n19r98 : List (ℕ × ℕ) := [(0, 1), (3, 2860958408946), (2860958408948, 2860958408949), (2876911219035, 2876911219036), (2876911219038, 5737869627981), (5737869627983, 5737869627984)]
private def V_n19r98 : PLift (RootOK F_n19r98 I_n19r98 = true) := ⟨by decide +kernel⟩
private def c_n19w123 : PLift ((go 2 F_n19r98 (pp F_n19r98) (ps F_n19r98) 423 0 I_n19r98 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n97 : Ext F_n19r98 423 0 2 :=
  (runD V_n19r98.down c_n19w123.down (by decide) (by decide))

private def F_n19r99 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (421, 3)]
private def I_n19r99 : List (ℕ × ℕ) := [(0, 1), (3, 1204463522463894), (1204463522463896, 1204463522463897), (1211179623213735, 1211179623213736), (1211179623213738, 2415643145677629), (2415643145677631, 2415643145677632)]
private def V_n19r99 : PLift (RootOK F_n19r99 I_n19r99 = true) := ⟨by decide +kernel⟩
private def c_n19w124 : PLift ((go 2 F_n19r99 (pp F_n19r99) (ps F_n19r99) 423 0 I_n19r99 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n98 : Ext F_n19r99 423 0 2 :=
  (runD V_n19r99.down c_n19w124.down (by decide) (by decide))

private def c_n19w125 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 423 431 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r100 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (431, 1)]
private def I_n19r100 : List (ℕ × ℕ) := [(0, 1), (3, 6956196288), (6956196290, 6956196291), (6995834685, 6995834686), (6995834688, 13952030973), (13952030975, 13952030976)]
private def V_n19r100 : PLift (RootOK F_n19r100 I_n19r100 = true) := ⟨by decide +kernel⟩
private def c_n19w126 : PLift ((go 2 F_n19r100 (pp F_n19r100) (ps F_n19r100) 433 0 I_n19r100 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n99 : Ext F_n19r100 433 0 2 :=
  (runD V_n19r100.down c_n19w126.down (by decide) (by decide))

private def F_n19r101 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (431, 2)]
private def I_n19r101 : List (ℕ × ℕ) := [(0, 1), (3, 2998152897786), (2998152897788, 2998152897789), (3015204749235, 3015204749236), (3015204749238, 6013357647021), (6013357647023, 6013357647024)]
private def V_n19r101 : PLift (RootOK F_n19r101 I_n19r101 = true) := ⟨by decide +kernel⟩
private def c_n19w127 : PLift ((go 2 F_n19r101 (pp F_n19r101) (ps F_n19r101) 433 0 I_n19r101 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n100 : Ext F_n19r101 433 0 2 :=
  (runD V_n19r101.down c_n19w127.down (by decide) (by decide))

private def F_n19r102 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (431, 3)]
private def I_n19r102 : List (ℕ × ℕ) := [(0, 1), (3, 1292203931243424), (1292203931243426, 1292203931243427), (1299553246920285, 1299553246920286), (1299553246920288, 2591757178163709), (2591757178163711, 2591757178163712)]
private def V_n19r102 : PLift (RootOK F_n19r102 I_n19r102 = true) := ⟨by decide +kernel⟩
private def c_n19w128 : PLift ((go 2 F_n19r102 (pp F_n19r102) (ps F_n19r102) 433 0 I_n19r102 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n101 : Ext F_n19r102 433 0 2 :=
  (runD V_n19r102.down c_n19w128.down (by decide) (by decide))

private def F_n19r103 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (433, 1)]
private def I_n19r103 : List (ℕ × ℕ) := [(0, 1), (3, 6988325754), (6988325756, 6988325757), (7028297955, 7028297956), (7028297958, 14016623709), (14016623711, 14016623712)]
private def V_n19r103 : PLift (RootOK F_n19r103 I_n19r103 = true) := ⟨by decide +kernel⟩
private def c_n19w129 : PLift ((go 2 F_n19r103 (pp F_n19r103) (ps F_n19r103) 435 0 I_n19r103 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n102 : Ext F_n19r103 435 0 2 :=
  (runD V_n19r103.down c_n19w129.down (by decide) (by decide))

private def F_n19r104 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (433, 2)]
private def I_n19r104 : List (ℕ × ℕ) := [(0, 1), (3, 3025977349146), (3025977349148, 3025977349149), (3043253014515, 3043253014516), (3043253014518, 6069230363661), (6069230363663, 6069230363664)]
private def V_n19r104 : PLift (RootOK F_n19r104 I_n19r104 = true) := ⟨by decide +kernel⟩
private def c_n19w130 : PLift ((go 2 F_n19r104 (pp F_n19r104) (ps F_n19r104) 435 0 I_n19r104 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n103 : Ext F_n19r104 435 0 2 :=
  (runD V_n19r104.down c_n19w130.down (by decide) (by decide))

private def F_n19r105 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (433, 3)]
private def I_n19r105 : List (ℕ × ℕ) := [(0, 1), (3, 1310248224477882), (1310248224477884, 1310248224477885), (1317728555284995, 1317728555284996), (1317728555284998, 2627976779762877), (2627976779762879, 2627976779762880)]
private def V_n19r105 : PLift (RootOK F_n19r105 I_n19r105 = true) := ⟨by decide +kernel⟩
private def c_n19w131 : PLift ((go 2 F_n19r105 (pp F_n19r105) (ps F_n19r105) 435 0 I_n19r105 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n104 : Ext F_n19r105 435 0 2 :=
  (runD V_n19r105.down c_n19w131.down (by decide) (by decide))

private def c_n19w132 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 435 439 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r106 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (439, 1)]
private def I_n19r106 : List (ℕ × ℕ) := [(0, 1), (3, 7084714152), (7084714154, 7084714155), (7125687765, 7125687766), (7125687768, 14210401917), (14210401919, 14210401920)]
private def V_n19r106 : PLift (RootOK F_n19r106 I_n19r106 = true) := ⟨by decide +kernel⟩
private def c_n19w133 : PLift ((go 2 F_n19r106 (pp F_n19r106) (ps F_n19r106) 441 0 I_n19r106 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n105 : Ext F_n19r106 441 0 2 :=
  (runD V_n19r106.down c_n19w133.down (by decide) (by decide))

private def F_n19r107 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (439, 2)]
private def I_n19r107 : List (ℕ × ℕ) := [(0, 1), (3, 3110221810410), (3110221810412, 3110221810413), (3128176928835, 3128176928836), (3128176928838, 6238398739245), (6238398739247, 6238398739248)]
private def V_n19r107 : PLift (RootOK F_n19r107 I_n19r107 = true) := ⟨by decide +kernel⟩
private def c_n19w134 : PLift ((go 2 F_n19r107 (pp F_n19r107) (ps F_n19r107) 441 0 I_n19r107 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n106 : Ext F_n19r107 441 0 2 :=
  (runD V_n19r107.down c_n19w134.down (by decide) (by decide))

private def F_n19r108 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (439, 3)]
private def I_n19r108 : List (ℕ × ℕ) := [(0, 1), (3, 1365387407067672), (1365387407067674, 1365387407067675), (1373269671758565, 1373269671758566), (1373269671758568, 2738657078826237), (2738657078826239, 2738657078826240)]
private def V_n19r108 : PLift (RootOK F_n19r108 I_n19r108 = true) := ⟨by decide +kernel⟩
private def c_n19w135 : PLift ((go 2 F_n19r108 (pp F_n19r108) (ps F_n19r108) 441 0 I_n19r108 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n107 : Ext F_n19r108 441 0 2 :=
  (runD V_n19r108.down c_n19w135.down (by decide) (by decide))

private def c_n19w136 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 441 443 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r109 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (443, 1)]
private def I_n19r109 : List (ℕ × ℕ) := [(0, 1), (3, 7148973084), (7148973086, 7148973087), (7190614305, 7190614306), (7190614308, 14339587389), (14339587391, 14339587392)]
private def V_n19r109 : PLift (RootOK F_n19r109 I_n19r109 = true) := ⟨by decide +kernel⟩
private def c_n19w137 : PLift ((go 2 F_n19r109 (pp F_n19r109) (ps F_n19r109) 445 0 I_n19r109 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n108 : Ext F_n19r109 445 0 2 :=
  (runD V_n19r109.down c_n19w137.down (by decide) (by decide))

private def F_n19r110 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (443, 2)]
private def I_n19r110 : List (ℕ × ℕ) := [(0, 1), (3, 3167027373906), (3167027373908, 3167027373909), (3185442137115, 3185442137116), (3185442137118, 6352469511021), (6352469511023, 6352469511024)]
private def V_n19r110 : PLift (RootOK F_n19r110 I_n19r110 = true) := ⟨by decide +kernel⟩
private def c_n19w138 : PLift ((go 2 F_n19r110 (pp F_n19r110) (ps F_n19r110) 445 0 I_n19r110 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n109 : Ext F_n19r110 445 0 2 :=
  (runD V_n19r110.down c_n19w138.down (by decide) (by decide))

private def F_n19r111 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (443, 3)]
private def I_n19r111 : List (ℕ × ℕ) := [(0, 1), (3, 1402993158938052), (1402993158938054, 1402993158938055), (1411150866741945, 1411150866741946), (1411150866741948, 2814144025679997), (2814144025679999, 2814144025680000)]
private def V_n19r111 : PLift (RootOK F_n19r111 I_n19r111 = true) := ⟨by decide +kernel⟩
private def c_n19w139 : PLift ((go 2 F_n19r111 (pp F_n19r111) (ps F_n19r111) 445 0 I_n19r111 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n110 : Ext F_n19r111 445 0 2 :=
  (runD V_n19r111.down c_n19w139.down (by decide) (by decide))

private def c_n19w140 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 445 449 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r112 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (449, 1)]
private def I_n19r112 : List (ℕ × ℕ) := [(0, 1), (3, 7245361482), (7245361484, 7245361485), (7288004115, 7288004116), (7288004118, 14533365597), (14533365599, 14533365600)]
private def V_n19r112 : PLift (RootOK F_n19r112 I_n19r112 = true) := ⟨by decide +kernel⟩
private def c_n19w141 : PLift ((go 2 F_n19r112 (pp F_n19r112) (ps F_n19r112) 451 0 I_n19r112 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n111 : Ext F_n19r112 451 0 2 :=
  (runD V_n19r112.down c_n19w141.down (by decide) (by decide))

private def F_n19r113 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (449, 2)]
private def I_n19r113 : List (ℕ × ℕ) := [(0, 1), (3, 3253199603130), (3253199603132, 3253199603133), (3272313847635, 3272313847636), (3272313847638, 6525513450765), (6525513450767, 6525513450768)]
private def V_n19r113 : PLift (RootOK F_n19r113 I_n19r113 = true) := ⟨by decide +kernel⟩
private def c_n19w142 : PLift ((go 2 F_n19r113 (pp F_n19r113) (ps F_n19r113) 451 0 I_n19r113 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n112 : Ext F_n19r113 451 0 2 :=
  (runD V_n19r113.down c_n19w142.down (by decide) (by decide))

private def F_n19r114 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (449, 3)]
private def I_n19r114 : List (ℕ × ℕ) := [(0, 1), (3, 1460686654103082), (1460686654103084, 1460686654103085), (1469268917588115, 1469268917588116), (1469268917588118, 2929955571691197), (2929955571691199, 2929955571691200)]
private def V_n19r114 : PLift (RootOK F_n19r114 I_n19r114 = true) := ⟨by decide +kernel⟩
private def c_n19w143 : PLift ((go 2 F_n19r114 (pp F_n19r114) (ps F_n19r114) 451 0 I_n19r114 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n113 : Ext F_n19r114 451 0 2 :=
  (runD V_n19r114.down c_n19w143.down (by decide) (by decide))

private def c_n19w144 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 451 457 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r115 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (457, 1)]
private def I_n19r115 : List (ℕ × ℕ) := [(0, 1), (3, 7373879346), (7373879348, 7373879349), (7417857195, 7417857196), (7417857198, 14791736541), (14791736543, 14791736544)]
private def V_n19r115 : PLift (RootOK F_n19r115 I_n19r115 = true) := ⟨by decide +kernel⟩
private def c_n19w145 : PLift ((go 2 F_n19r115 (pp F_n19r115) (ps F_n19r115) 459 0 I_n19r115 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n114 : Ext F_n19r115 459 0 2 :=
  (runD V_n19r115.down c_n19w145.down (by decide) (by decide))

private def F_n19r116 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (457, 2)]
private def I_n19r116 : List (ℕ × ℕ) := [(0, 1), (3, 3369895158858), (3369895158860, 3369895158861), (3389960738115, 3389960738116), (3389960738118, 6759855896973), (6759855896975, 6759855896976)]
private def V_n19r116 : PLift (RootOK F_n19r116 I_n19r116 = true) := ⟨by decide +kernel⟩
private def c_n19w146 : PLift ((go 2 F_n19r116 (pp F_n19r116) (ps F_n19r116) 459 0 I_n19r116 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n115 : Ext F_n19r116 459 0 2 :=
  (runD V_n19r116.down c_n19w146.down (by decide) (by decide))

private def F_n19r117 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 2), (457, 3)]
private def I_n19r117 : List (ℕ × ℕ) := [(0, 1), (3, 1540042119895842), (1540042119895844, 1540042119895845), (1549212057318555, 1549212057318556), (1549212057318558, 3089254177214397), (3089254177214399, 3089254177214400)]
private def V_n19r117 : PLift (RootOK F_n19r117 I_n19r117 = true) := ⟨by decide +kernel⟩
private def c_n19w147 : PLift ((go 2 F_n19r117 (pp F_n19r117) (ps F_n19r117) 459 0 I_n19r117 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n116 : Ext F_n19r117 459 0 2 :=
  (runD V_n19r117.down c_n19w147.down (by decide) (by decide))

private def c_n19w148 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 459 463 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w149 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 463 467 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w150 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 467 479 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w151 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 479 487 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w152 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 487 491 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w153 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 491 499 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w154 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 499 503 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w155 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 503 509 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w156 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 509 521 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w157 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 521 541 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w158 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 541 573 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w159 : PLift ((go 3 F_n19r0 (pp F_n19r0) (ps F_n19r0) 573 0 I_n19r0 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n117 : Ext F_n19r0 229 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 229) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n0, n19n1, n19n2]) (by decide)) (runD V_n19r0.down c_n19w3.down (by decide) (by decide))) (ext_split (ext_peel (p := 233) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n3, n19n4, n19n5]) (by decide)) (ext_split (runD V_n19r0.down c_n19w7.down (by decide) (by decide)) (ext_peel (p := 239) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n6, n19n7, n19n8]) (by decide))))) (ext_split (ext_split (ext_peel (p := 241) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n9, n19n10, n19n11]) (by decide)) (runD V_n19r0.down c_n19w14.down (by decide) (by decide))) (ext_split (ext_peel (p := 251) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n12, n19n13, n19n14]) (by decide)) (ext_split (runD V_n19r0.down c_n19w18.down (by decide) (by decide)) (ext_peel (p := 257) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n15, n19n16, n19n17]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r0.down c_n19w22.down (by decide) (by decide)) (ext_peel (p := 263) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n18, n19n19, n19n20]) (by decide))) (ext_split (runD V_n19r0.down c_n19w26.down (by decide) (by decide)) (ext_split (ext_peel (p := 269) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n21, n19n22, n19n23]) (by decide)) (ext_peel (p := 271) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n24, n19n25, n19n26]) (by decide))))) (ext_split (ext_split (runD V_n19r0.down c_n19w33.down (by decide) (by decide)) (ext_peel (p := 277) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n27, n19n28, n19n29]) (by decide))) (ext_split (runD V_n19r0.down c_n19w37.down (by decide) (by decide)) (ext_split (ext_peel (p := 281) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n30, n19n31, n19n32]) (by decide)) (ext_peel (p := 283) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n33, n19n34, n19n35]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n19r0.down c_n19w44.down (by decide) (by decide)) (ext_peel (p := 293) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n36, n19n37, n19n38]) (by decide))) (ext_split (runD V_n19r0.down c_n19w48.down (by decide) (by decide)) (ext_split (ext_peel (p := 307) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n39, n19n40, n19n41]) (by decide)) (runD V_n19r0.down c_n19w52.down (by decide) (by decide))))) (ext_split (ext_split (ext_peel (p := 311) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n42, n19n43, n19n44]) (by decide)) (ext_peel (p := 313) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n45, n19n46, n19n47]) (by decide))) (ext_split (runD V_n19r0.down c_n19w59.down (by decide) (by decide)) (ext_split (ext_peel (p := 317) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n48, n19n49, n19n50]) (by decide)) (runD V_n19r0.down c_n19w63.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 331) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n51, n19n52, n19n53]) (by decide)) (runD V_n19r0.down c_n19w67.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n54, n19n55, n19n56]) (by decide)) (ext_split (runD V_n19r0.down c_n19w71.down (by decide) (by decide)) (ext_peel (p := 347) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n57, n19n58, n19n59]) (by decide))))) (ext_split (ext_split (ext_peel (p := 349) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n60, n19n61, n19n62]) (by decide)) (ext_split (runD V_n19r0.down c_n19w78.down (by decide) (by decide)) (ext_peel (p := 353) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n63, n19n64, n19n65]) (by decide)))) (ext_split (runD V_n19r0.down c_n19w82.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n66, n19n67, n19n68]) (by decide)) (runD V_n19r0.down c_n19w86.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 367) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n69, n19n70, n19n71]) (by decide)) (runD V_n19r0.down c_n19w90.down (by decide) (by decide))) (ext_split (ext_peel (p := 373) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n72, n19n73, n19n74]) (by decide)) (ext_split (runD V_n19r0.down c_n19w94.down (by decide) (by decide)) (ext_peel (p := 379) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n75, n19n76, n19n77]) (by decide))))) (ext_split (ext_split (runD V_n19r0.down c_n19w98.down (by decide) (by decide)) (ext_peel (p := 383) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n78, n19n79, n19n80]) (by decide))) (ext_split (runD V_n19r0.down c_n19w102.down (by decide) (by decide)) (ext_split (ext_peel (p := 389) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n81, n19n82, n19n83]) (by decide)) (runD V_n19r0.down c_n19w106.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 397) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n84, n19n85, n19n86]) (by decide)) (runD V_n19r0.down c_n19w110.down (by decide) (by decide))) (ext_split (ext_peel (p := 401) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n87, n19n88, n19n89]) (by decide)) (ext_split (runD V_n19r0.down c_n19w114.down (by decide) (by decide)) (ext_peel (p := 409) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n90, n19n91, n19n92]) (by decide))))) (ext_split (ext_split (runD V_n19r0.down c_n19w118.down (by decide) (by decide)) (ext_peel (p := 419) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n93, n19n94, n19n95]) (by decide))) (ext_split (ext_peel (p := 421) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n96, n19n97, n19n98]) (by decide)) (ext_split (runD V_n19r0.down c_n19w125.down (by decide) (by decide)) (ext_peel (p := 431) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n99, n19n100, n19n101]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 433) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n102, n19n103, n19n104]) (by decide)) (runD V_n19r0.down c_n19w132.down (by decide) (by decide))) (ext_split (ext_peel (p := 439) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n105, n19n106, n19n107]) (by decide)) (ext_split (runD V_n19r0.down c_n19w136.down (by decide) (by decide)) (ext_peel (p := 443) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n108, n19n109, n19n110]) (by decide))))) (ext_split (ext_split (runD V_n19r0.down c_n19w140.down (by decide) (by decide)) (ext_peel (p := 449) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n111, n19n112, n19n113]) (by decide))) (ext_split (runD V_n19r0.down c_n19w144.down (by decide) (by decide)) (ext_split (ext_peel (p := 457) (E := 3) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n114, n19n115, n19n116]) (by decide)) (runD V_n19r0.down c_n19w148.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r0.down c_n19w149.down (by decide) (by decide)) (runD V_n19r0.down c_n19w150.down (by decide) (by decide))) (ext_split (runD V_n19r0.down c_n19w151.down (by decide) (by decide)) (ext_split (runD V_n19r0.down c_n19w152.down (by decide) (by decide)) (runD V_n19r0.down c_n19w153.down (by decide) (by decide))))) (ext_split (ext_split (runD V_n19r0.down c_n19w154.down (by decide) (by decide)) (ext_split (runD V_n19r0.down c_n19w155.down (by decide) (by decide)) (runD V_n19r0.down c_n19w156.down (by decide) (by decide)))) (ext_split (runD V_n19r0.down c_n19w157.down (by decide) (by decide)) (ext_split (runD V_n19r0.down c_n19w158.down (by decide) (by decide)) (runD V_n19r0.down c_n19w159.down (by decide) (by decide)))))))))

private def F_n19r118 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3)]
private def I_n19r118 : List (ℕ × ℕ) := [(0, 1), (3, 3646695012), (3646695014, 3646695015), (3684581145, 3684581146), (3684581148, 7331276157), (7331276159, 7331276160)]
private def V_n19r118 : PLift (RootOK F_n19r118 I_n19r118 = true) := ⟨by decide +kernel⟩
private def F_n19r119 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (229, 1)]
private def I_n19r119 : List (ℕ × ℕ) := [(0, 1), (3, 842424434592), (842424434594, 842424434595), (843769082205, 843769082206), (843769082208, 1686193516797), (1686193516799, 1686193516800)]
private def V_n19r119 : PLift (RootOK F_n19r119 I_n19r119 = true) := ⟨by decide +kernel⟩
private def c_n19w160 : PLift ((go 2 F_n19r119 (pp F_n19r119) (ps F_n19r119) 231 0 I_n19r119 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n118 : Ext F_n19r119 231 0 2 :=
  (runD V_n19r119.down c_n19w160.down (by decide) (by decide))

private def F_n19r120 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (229, 2)]
private def I_n19r120 : List (ℕ × ℕ) := [(0, 1), (3, 192922526798412), (192922526798414, 192922526798415), (193223119824945, 193223119824946), (193223119824948, 386145646623357), (386145646623359, 386145646623360)]
private def V_n19r120 : PLift (RootOK F_n19r120 I_n19r120 = true) := ⟨by decide +kernel⟩
private def c_n19w161 : PLift ((go 2 F_n19r120 (pp F_n19r120) (ps F_n19r120) 231 0 I_n19r120 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n119 : Ext F_n19r120 231 0 2 :=
  (runD V_n19r120.down c_n19w161.down (by decide) (by decide))

private def c_n19w162 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 231 233 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r121 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (233, 1)]
private def I_n19r121 : List (ℕ × ℕ) := [(0, 1), (3, 857011214652), (857011214654, 857011214655), (858507406785, 858507406786), (858507406788, 1715518621437), (1715518621439, 1715518621440)]
private def V_n19r121 : PLift (RootOK F_n19r121 I_n19r121 = true) := ⟨by decide +kernel⟩
private def c_n19w163 : PLift ((go 2 F_n19r121 (pp F_n19r121) (ps F_n19r121) 235 0 I_n19r121 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n120 : Ext F_n19r121 235 0 2 :=
  (runD V_n19r121.down c_n19w163.down (by decide) (by decide))

private def F_n19r122 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (233, 2)]
private def I_n19r122 : List (ℕ × ℕ) := [(0, 1), (3, 199690944290772), (199690944290774, 199690944290775), (200032225780905, 200032225780906), (200032225780908, 399723170071677), (399723170071679, 399723170071680)]
private def V_n19r122 : PLift (RootOK F_n19r122 I_n19r122 = true) := ⟨by decide +kernel⟩
private def c_n19w164 : PLift ((go 2 F_n19r122 (pp F_n19r122) (ps F_n19r122) 235 0 I_n19r122 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n121 : Ext F_n19r122 235 0 2 :=
  (runD V_n19r122.down c_n19w164.down (by decide) (by decide))

private def c_n19w165 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 235 239 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r123 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (239, 1)]
private def I_n19r123 : List (ℕ × ℕ) := [(0, 1), (3, 878891384742), (878891384744, 878891384745), (880614893655, 880614893656), (880614893658, 1759506278397), (1759506278399, 1759506278400)]
private def V_n19r123 : PLift (RootOK F_n19r123 I_n19r123 = true) := ⟨by decide +kernel⟩
private def c_n19w166 : PLift ((go 2 F_n19r123 (pp F_n19r123) (ps F_n19r123) 241 0 I_n19r123 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n122 : Ext F_n19r123 241 0 2 :=
  (runD V_n19r123.down c_n19w166.down (by decide) (by decide))

private def F_n19r124 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (239, 2)]
private def I_n19r124 : List (ℕ × ℕ) := [(0, 1), (3, 210062372230212), (210062372230214, 210062372230215), (210466959583545, 210466959583546), (210466959583548, 420529331813757), (420529331813759, 420529331813760)]
private def V_n19r124 : PLift (RootOK F_n19r124 I_n19r124 = true) := ⟨by decide +kernel⟩
private def c_n19w167 : PLift ((go 2 F_n19r124 (pp F_n19r124) (ps F_n19r124) 241 0 I_n19r124 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n123 : Ext F_n19r124 241 0 2 :=
  (runD V_n19r124.down c_n19w167.down (by decide) (by decide))

private def F_n19r125 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (241, 1)]
private def I_n19r125 : List (ℕ × ℕ) := [(0, 1), (3, 886184774772), (886184774774, 886184774775), (887984055945, 887984055946), (887984055948, 1774168830717), (1774168830719, 1774168830720)]
private def V_n19r125 : PLift (RootOK F_n19r125 I_n19r125 = true) := ⟨by decide +kernel⟩
private def c_n19w168 : PLift ((go 2 F_n19r125 (pp F_n19r125) (ps F_n19r125) 243 0 I_n19r125 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n124 : Ext F_n19r125 243 0 2 :=
  (runD V_n19r125.down c_n19w168.down (by decide) (by decide))

private def F_n19r126 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (241, 2)]
private def I_n19r126 : List (ℕ × ℕ) := [(0, 1), (3, 213577861996932), (213577861996934, 213577861996935), (214004157482745, 214004157482746), (214004157482748, 427582019479677), (427582019479679, 427582019479680)]
private def V_n19r126 : PLift (RootOK F_n19r126 I_n19r126 = true) := ⟨by decide +kernel⟩
private def c_n19w169 : PLift ((go 2 F_n19r126 (pp F_n19r126) (ps F_n19r126) 243 0 I_n19r126 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n125 : Ext F_n19r126 243 0 2 :=
  (runD V_n19r126.down c_n19w169.down (by decide) (by decide))

private def c_n19w170 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 243 251 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r127 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (251, 1)]
private def I_n19r127 : List (ℕ × ℕ) := [(0, 1), (3, 922651724922), (922651724924, 922651724925), (924829867395, 924829867396), (924829867398, 1847481592317), (1847481592319, 1847481592320)]
private def V_n19r127 : PLift (RootOK F_n19r127 I_n19r127 = true) := ⟨by decide +kernel⟩
private def c_n19w171 : PLift ((go 2 F_n19r127 (pp F_n19r127) (ps F_n19r127) 253 0 I_n19r127 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n126 : Ext F_n19r127 253 0 2 :=
  (runD V_n19r127.down c_n19w171.down (by decide) (by decide))

private def F_n19r128 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (251, 2)]
private def I_n19r128 : List (ℕ × ℕ) := [(0, 1), (3, 231592914232332), (231592914232334, 231592914232335), (232132296716145, 232132296716146), (232132296716148, 463725210948477), (463725210948479, 463725210948480)]
private def V_n19r128 : PLift (RootOK F_n19r128 I_n19r128 = true) := ⟨by decide +kernel⟩
private def c_n19w172 : PLift ((go 2 F_n19r128 (pp F_n19r128) (ps F_n19r128) 253 0 I_n19r128 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n127 : Ext F_n19r128 253 0 2 :=
  (runD V_n19r128.down c_n19w172.down (by decide) (by decide))

private def c_n19w173 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 253 257 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r129 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (257, 1)]
private def I_n19r129 : List (ℕ × ℕ) := [(0, 1), (3, 944531895012), (944531895014, 944531895015), (946937354265, 946937354266), (946937354268, 1891469249277), (1891469249279, 1891469249280)]
private def V_n19r129 : PLift (RootOK F_n19r129 I_n19r129 = true) := ⟨by decide +kernel⟩
private def c_n19w174 : PLift ((go 2 F_n19r129 (pp F_n19r129) (ps F_n19r129) 259 0 I_n19r129 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n128 : Ext F_n19r129 259 0 2 :=
  (runD V_n19r129.down c_n19w174.down (by decide) (by decide))

private def F_n19r130 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (257, 2)]
private def I_n19r130 : List (ℕ × ℕ) := [(0, 1), (3, 242752028295012), (242752028295014, 242752028295015), (243362900046105, 243362900046106), (243362900046108, 486114928341117), (486114928341119, 486114928341120)]
private def V_n19r130 : PLift (RootOK F_n19r130 I_n19r130 = true) := ⟨by decide +kernel⟩
private def c_n19w175 : PLift ((go 2 F_n19r130 (pp F_n19r130) (ps F_n19r130) 259 0 I_n19r130 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n129 : Ext F_n19r130 259 0 2 :=
  (runD V_n19r130.down c_n19w175.down (by decide) (by decide))

private def c_n19w176 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 259 263 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r131 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (263, 1)]
private def I_n19r131 : List (ℕ × ℕ) := [(0, 1), (3, 966412065102), (966412065104, 966412065105), (969044841135, 969044841136), (969044841138, 1935456906237), (1935456906239, 1935456906240)]
private def V_n19r131 : PLift (RootOK F_n19r131 I_n19r131 = true) := ⟨by decide +kernel⟩
private def c_n19w177 : PLift ((go 2 F_n19r131 (pp F_n19r131) (ps F_n19r131) 265 0 I_n19r131 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n130 : Ext F_n19r131 265 0 2 :=
  (runD V_n19r131.down c_n19w177.down (by decide) (by decide))

private def F_n19r132 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (263, 2)]
private def I_n19r132 : List (ℕ × ℕ) := [(0, 1), (3, 254173704398772), (254173704398774, 254173704398775), (254858793218505, 254858793218506), (254858793218508, 509032497617277), (509032497617279, 509032497617280)]
private def V_n19r132 : PLift (RootOK F_n19r132 I_n19r132 = true) := ⟨by decide +kernel⟩
private def c_n19w178 : PLift ((go 2 F_n19r132 (pp F_n19r132) (ps F_n19r132) 265 0 I_n19r132 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n131 : Ext F_n19r132 265 0 2 :=
  (runD V_n19r132.down c_n19w178.down (by decide) (by decide))

private def c_n19w179 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 265 269 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r133 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (269, 1)]
private def I_n19r133 : List (ℕ × ℕ) := [(0, 1), (3, 988292235192), (988292235194, 988292235195), (991152328005, 991152328006), (991152328008, 1979444563197), (1979444563199, 1979444563200)]
private def V_n19r133 : PLift (RootOK F_n19r133 I_n19r133 = true) := ⟨by decide +kernel⟩
private def c_n19w180 : PLift ((go 2 F_n19r133 (pp F_n19r133) (ps F_n19r133) 271 0 I_n19r133 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n132 : Ext F_n19r133 271 0 2 :=
  (runD V_n19r133.down c_n19w180.down (by decide) (by decide))

private def F_n19r134 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (269, 2)]
private def I_n19r134 : List (ℕ × ℕ) := [(0, 1), (3, 265857942543612), (265857942543614, 265857942543615), (266619976233345, 266619976233346), (266619976233348, 532477918776957), (532477918776959, 532477918776960)]
private def V_n19r134 : PLift (RootOK F_n19r134 I_n19r134 = true) := ⟨by decide +kernel⟩
private def c_n19w181 : PLift ((go 2 F_n19r134 (pp F_n19r134) (ps F_n19r134) 271 0 I_n19r134 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n133 : Ext F_n19r134 271 0 2 :=
  (runD V_n19r134.down c_n19w181.down (by decide) (by decide))

private def F_n19r135 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (271, 1)]
private def I_n19r135 : List (ℕ × ℕ) := [(0, 1), (3, 995585625222), (995585625224, 995585625225), (998521490295, 998521490296), (998521490298, 1994107115517), (1994107115519, 1994107115520)]
private def V_n19r135 : PLift (RootOK F_n19r135 I_n19r135 = true) := ⟨by decide +kernel⟩
private def c_n19w182 : PLift ((go 2 F_n19r135 (pp F_n19r135) (ps F_n19r135) 273 0 I_n19r135 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n134 : Ext F_n19r135 273 0 2 :=
  (runD V_n19r135.down c_n19w182.down (by decide) (by decide))

private def F_n19r136 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (271, 2)]
private def I_n19r136 : List (ℕ × ℕ) := [(0, 1), (3, 269811035712132), (269811035712134, 269811035712135), (270599323869945, 270599323869946), (270599323869948, 540410359582077), (540410359582079, 540410359582080)]
private def V_n19r136 : PLift (RootOK F_n19r136 I_n19r136 = true) := ⟨by decide +kernel⟩
private def c_n19w183 : PLift ((go 2 F_n19r136 (pp F_n19r136) (ps F_n19r136) 273 0 I_n19r136 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n135 : Ext F_n19r136 273 0 2 :=
  (runD V_n19r136.down c_n19w183.down (by decide) (by decide))

private def c_n19w184 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 273 277 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r137 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (277, 1)]
private def I_n19r137 : List (ℕ × ℕ) := [(0, 1), (3, 1017465795312), (1017465795314, 1017465795315), (1020628977165, 1020628977166), (1020628977168, 2038094772477), (2038094772479, 2038094772480)]
private def V_n19r137 : PLift (RootOK F_n19r137 I_n19r137 = true) := ⟨by decide +kernel⟩
private def c_n19w185 : PLift ((go 2 F_n19r137 (pp F_n19r137) (ps F_n19r137) 279 0 I_n19r137 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n136 : Ext F_n19r137 279 0 2 :=
  (runD V_n19r137.down c_n19w185.down (by decide) (by decide))

private def F_n19r138 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (277, 2)]
private def I_n19r138 : List (ℕ × ℕ) := [(0, 1), (3, 281845356578412), (281845356578414, 281845356578415), (282714226674705, 282714226674706), (282714226674708, 564559583253117), (564559583253119, 564559583253120)]
private def V_n19r138 : PLift (RootOK F_n19r138 I_n19r138 = true) := ⟨by decide +kernel⟩
private def c_n19w186 : PLift ((go 2 F_n19r138 (pp F_n19r138) (ps F_n19r138) 279 0 I_n19r138 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n137 : Ext F_n19r138 279 0 2 :=
  (runD V_n19r138.down c_n19w186.down (by decide) (by decide))

private def c_n19w187 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 279 281 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r139 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (281, 1)]
private def I_n19r139 : List (ℕ × ℕ) := [(0, 1), (3, 1032052575372), (1032052575374, 1032052575375), (1035367301745, 1035367301746), (1035367301748, 2067419877117), (2067419877119, 2067419877120)]
private def V_n19r139 : PLift (RootOK F_n19r139 I_n19r139 = true) := ⟨by decide +kernel⟩
private def c_n19w188 : PLift ((go 2 F_n19r139 (pp F_n19r139) (ps F_n19r139) 283 0 I_n19r139 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n138 : Ext F_n19r139 283 0 2 :=
  (runD V_n19r139.down c_n19w188.down (by decide) (by decide))

private def F_n19r140 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (281, 2)]
private def I_n19r140 : List (ℕ × ℕ) := [(0, 1), (3, 290014104956532), (290014104956534, 290014104956535), (290938211790345, 290938211790346), (290938211790348, 580952316746877), (580952316746879, 580952316746880)]
private def V_n19r140 : PLift (RootOK F_n19r140 I_n19r140 = true) := ⟨by decide +kernel⟩
private def c_n19w189 : PLift ((go 2 F_n19r140 (pp F_n19r140) (ps F_n19r140) 283 0 I_n19r140 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n139 : Ext F_n19r140 283 0 2 :=
  (runD V_n19r140.down c_n19w189.down (by decide) (by decide))

private def F_n19r141 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (283, 1)]
private def I_n19r141 : List (ℕ × ℕ) := [(0, 1), (3, 1039345965402), (1039345965404, 1039345965405), (1042736464035, 1042736464036), (1042736464038, 2082082429437), (2082082429439, 2082082429440)]
private def V_n19r141 : PLift (RootOK F_n19r141 I_n19r141 = true) := ⟨by decide +kernel⟩
private def c_n19w190 : PLift ((go 2 F_n19r141 (pp F_n19r141) (ps F_n19r141) 285 0 I_n19r141 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n140 : Ext F_n19r141 285 0 2 :=
  (runD V_n19r141.down c_n19w190.down (by decide) (by decide))

private def F_n19r142 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (283, 2)]
private def I_n19r142 : List (ℕ × ℕ) := [(0, 1), (3, 294142239485772), (294142239485774, 294142239485775), (295094419321905, 295094419321906), (295094419321908, 589236658807677), (589236658807679, 589236658807680)]
private def V_n19r142 : PLift (RootOK F_n19r142 I_n19r142 = true) := ⟨by decide +kernel⟩
private def c_n19w191 : PLift ((go 2 F_n19r142 (pp F_n19r142) (ps F_n19r142) 285 0 I_n19r142 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n141 : Ext F_n19r142 285 0 2 :=
  (runD V_n19r142.down c_n19w191.down (by decide) (by decide))

private def c_n19w192 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 285 293 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r143 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (293, 1)]
private def I_n19r143 : List (ℕ × ℕ) := [(0, 1), (3, 1075812915552), (1075812915554, 1075812915555), (1079582275485, 1079582275486), (1079582275488, 2155395191037), (2155395191039, 2155395191040)]
private def V_n19r143 : PLift (RootOK F_n19r143 I_n19r143 = true) := ⟨by decide +kernel⟩
private def c_n19w193 : PLift ((go 2 F_n19r143 (pp F_n19r143) (ps F_n19r143) 295 0 I_n19r143 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n142 : Ext F_n19r143 295 0 2 :=
  (runD V_n19r143.down c_n19w193.down (by decide) (by decide))

private def F_n19r144 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (293, 2)]
private def I_n19r144 : List (ℕ × ℕ) := [(0, 1), (3, 315220515533772), (315220515533774, 315220515533775), (316317606717105, 316317606717106), (316317606717108, 631538122250877), (631538122250879, 631538122250880)]
private def V_n19r144 : PLift (RootOK F_n19r144 I_n19r144 = true) := ⟨by decide +kernel⟩
private def c_n19w194 : PLift ((go 2 F_n19r144 (pp F_n19r144) (ps F_n19r144) 295 0 I_n19r144 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n143 : Ext F_n19r144 295 0 2 :=
  (runD V_n19r144.down c_n19w194.down (by decide) (by decide))

private def c_n19w195 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 295 307 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r145 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (307, 1)]
private def I_n19r145 : List (ℕ × ℕ) := [(0, 1), (3, 1126866645762), (1126866645764, 1126866645765), (1131166411515, 1131166411516), (1131166411518, 2258033057277), (2258033057279, 2258033057280)]
private def V_n19r145 : PLift (RootOK F_n19r145 I_n19r145 = true) := ⟨by decide +kernel⟩
private def c_n19w196 : PLift ((go 2 F_n19r145 (pp F_n19r145) (ps F_n19r145) 309 0 I_n19r145 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n144 : Ext F_n19r145 309 0 2 :=
  (runD V_n19r145.down c_n19w196.down (by decide) (by decide))

private def F_n19r146 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (307, 2)]
private def I_n19r146 : List (ℕ × ℕ) := [(0, 1), (3, 345955391526012), (345955391526014, 345955391526015), (347268088335105, 347268088335106), (347268088335108, 693223479861117), (693223479861119, 693223479861120)]
private def V_n19r146 : PLift (RootOK F_n19r146 I_n19r146 = true) := ⟨by decide +kernel⟩
private def c_n19w197 : PLift ((go 2 F_n19r146 (pp F_n19r146) (ps F_n19r146) 309 0 I_n19r146 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n145 : Ext F_n19r146 309 0 2 :=
  (runD V_n19r146.down c_n19w197.down (by decide) (by decide))

private def c_n19w198 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 309 311 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r147 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (311, 1)]
private def I_n19r147 : List (ℕ × ℕ) := [(0, 1), (3, 1141453425822), (1141453425824, 1141453425825), (1145904736095, 1145904736096), (1145904736098, 2287358161917), (2287358161919, 2287358161920)]
private def V_n19r147 : PLift (RootOK F_n19r147 I_n19r147 = true) := ⟨by decide +kernel⟩
private def c_n19w199 : PLift ((go 2 F_n19r147 (pp F_n19r147) (ps F_n19r147) 313 0 I_n19r147 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n146 : Ext F_n19r147 313 0 2 :=
  (runD V_n19r147.down c_n19w199.down (by decide) (by decide))

private def F_n19r148 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (311, 2)]
private def I_n19r148 : List (ℕ × ℕ) := [(0, 1), (3, 354999346707732), (354999346707734, 354999346707735), (356376372925545, 356376372925546), (356376372925548, 711375719633277), (711375719633279, 711375719633280)]
private def V_n19r148 : PLift (RootOK F_n19r148 I_n19r148 = true) := ⟨by decide +kernel⟩
private def c_n19w200 : PLift ((go 2 F_n19r148 (pp F_n19r148) (ps F_n19r148) 313 0 I_n19r148 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n147 : Ext F_n19r148 313 0 2 :=
  (runD V_n19r148.down c_n19w200.down (by decide) (by decide))

private def F_n19r149 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (313, 1)]
private def I_n19r149 : List (ℕ × ℕ) := [(0, 1), (3, 1148746815852), (1148746815854, 1148746815855), (1153273898385, 1153273898386), (1153273898388, 2302020714237), (2302020714239, 2302020714240)]
private def V_n19r149 : PLift (RootOK F_n19r149 I_n19r149 = true) := ⟨by decide +kernel⟩
private def c_n19w201 : PLift ((go 2 F_n19r149 (pp F_n19r149) (ps F_n19r149) 315 0 I_n19r149 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n148 : Ext F_n19r149 315 0 2 :=
  (runD V_n19r149.down c_n19w201.down (by decide) (by decide))

private def F_n19r150 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (313, 2)]
private def I_n19r150 : List (ℕ × ℕ) := [(0, 1), (3, 359565084638772), (359565084638774, 359565084638775), (360974730194505, 360974730194506), (360974730194508, 720539814833277), (720539814833279, 720539814833280)]
private def V_n19r150 : PLift (RootOK F_n19r150 I_n19r150 = true) := ⟨by decide +kernel⟩
private def c_n19w202 : PLift ((go 2 F_n19r150 (pp F_n19r150) (ps F_n19r150) 315 0 I_n19r150 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n149 : Ext F_n19r150 315 0 2 :=
  (runD V_n19r150.down c_n19w202.down (by decide) (by decide))

private def c_n19w203 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 315 317 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r151 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (317, 1)]
private def I_n19r151 : List (ℕ × ℕ) := [(0, 1), (3, 1163333595912), (1163333595914, 1163333595915), (1168012222965, 1168012222966), (1168012222968, 2331345818877), (2331345818879, 2331345818880)]
private def V_n19r151 : PLift (RootOK F_n19r151 I_n19r151 = true) := ⟨by decide +kernel⟩
private def c_n19w204 : PLift ((go 2 F_n19r151 (pp F_n19r151) (ps F_n19r151) 319 0 I_n19r151 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n150 : Ext F_n19r151 319 0 2 :=
  (runD V_n19r151.down c_n19w204.down (by decide) (by decide))

private def F_n19r152 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (317, 2)]
private def I_n19r152 : List (ℕ × ℕ) := [(0, 1), (3, 368784081181212), (368784081181214, 368784081181215), (370259874679905, 370259874679906), (370259874679908, 739043955861117), (739043955861119, 739043955861120)]
private def V_n19r152 : PLift (RootOK F_n19r152 I_n19r152 = true) := ⟨by decide +kernel⟩
private def c_n19w205 : PLift ((go 2 F_n19r152 (pp F_n19r152) (ps F_n19r152) 319 0 I_n19r152 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n151 : Ext F_n19r152 319 0 2 :=
  (runD V_n19r152.down c_n19w205.down (by decide) (by decide))

private def c_n19w206 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 319 331 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r153 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (331, 1)]
private def I_n19r153 : List (ℕ × ℕ) := [(0, 1), (3, 1214387326122), (1214387326124, 1214387326125), (1219596358995, 1219596358996), (1219596358998, 2433983685117), (2433983685119, 2433983685120)]
private def V_n19r153 : PLift (RootOK F_n19r153 I_n19r153 = true) := ⟨by decide +kernel⟩
private def c_n19w207 : PLift ((go 2 F_n19r153 (pp F_n19r153) (ps F_n19r153) 333 0 I_n19r153 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n152 : Ext F_n19r153 333 0 2 :=
  (runD V_n19r153.down c_n19w207.down (by decide) (by decide))

private def F_n19r154 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (331, 2)]
private def I_n19r154 : List (ℕ × ℕ) := [(0, 1), (3, 401969536223532), (401969536223534, 401969536223535), (403686394827345, 403686394827346), (403686394827348, 805655931050877), (805655931050879, 805655931050880)]
private def V_n19r154 : PLift (RootOK F_n19r154 I_n19r154 = true) := ⟨by decide +kernel⟩
private def c_n19w208 : PLift ((go 2 F_n19r154 (pp F_n19r154) (ps F_n19r154) 333 0 I_n19r154 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n153 : Ext F_n19r154 333 0 2 :=
  (runD V_n19r154.down c_n19w208.down (by decide) (by decide))

private def c_n19w209 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 333 337 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r155 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (337, 1)]
private def I_n19r155 : List (ℕ × ℕ) := [(0, 1), (3, 1236267496212), (1236267496214, 1236267496215), (1241703845865, 1241703845866), (1241703845868, 2477971342077), (2477971342079, 2477971342080)]
private def V_n19r155 : PLift (RootOK F_n19r155 I_n19r155 = true) := ⟨by decide +kernel⟩
private def c_n19w210 : PLift ((go 2 F_n19r155 (pp F_n19r155) (ps F_n19r155) 339 0 I_n19r155 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n154 : Ext F_n19r155 339 0 2 :=
  (runD V_n19r155.down c_n19w210.down (by decide) (by decide))

private def F_n19r156 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (337, 2)]
private def I_n19r156 : List (ℕ × ℕ) := [(0, 1), (3, 416629477500612), (416629477500614, 416629477500615), (418454196056505, 418454196056506), (418454196056508, 835083673557117), (835083673557119, 835083673557120)]
private def V_n19r156 : PLift (RootOK F_n19r156 I_n19r156 = true) := ⟨by decide +kernel⟩
private def c_n19w211 : PLift ((go 2 F_n19r156 (pp F_n19r156) (ps F_n19r156) 339 0 I_n19r156 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n155 : Ext F_n19r156 339 0 2 :=
  (runD V_n19r156.down c_n19w211.down (by decide) (by decide))

private def c_n19w212 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 339 347 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r157 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (347, 1)]
private def I_n19r157 : List (ℕ × ℕ) := [(0, 1), (3, 1272734446362), (1272734446364, 1272734446365), (1278549657315, 1278549657316), (1278549657318, 2551284103677), (2551284103679, 2551284103680)]
private def V_n19r157 : PLift (RootOK F_n19r157 I_n19r157 = true) := ⟨by decide +kernel⟩
private def c_n19w213 : PLift ((go 2 F_n19r157 (pp F_n19r157) (ps F_n19r157) 349 0 I_n19r157 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n156 : Ext F_n19r157 349 0 2 :=
  (runD V_n19r157.down c_n19w213.down (by decide) (by decide))

private def F_n19r158 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (347, 2)]
private def I_n19r158 : List (ℕ × ℕ) := [(0, 1), (3, 441646184164812), (441646184164814, 441646184164815), (443656731088305, 443656731088306), (443656731088308, 885302915253117), (885302915253119, 885302915253120)]
private def V_n19r158 : PLift (RootOK F_n19r158 I_n19r158 = true) := ⟨by decide +kernel⟩
private def c_n19w214 : PLift ((go 2 F_n19r158 (pp F_n19r158) (ps F_n19r158) 349 0 I_n19r158 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n157 : Ext F_n19r158 349 0 2 :=
  (runD V_n19r158.down c_n19w214.down (by decide) (by decide))

private def F_n19r159 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (349, 1)]
private def I_n19r159 : List (ℕ × ℕ) := [(0, 1), (3, 1280027836392), (1280027836394, 1280027836395), (1285918819605, 1285918819606), (1285918819608, 2565946655997), (2565946655999, 2565946656000)]
private def V_n19r159 : PLift (RootOK F_n19r159 I_n19r159 = true) := ⟨by decide +kernel⟩
private def c_n19w215 : PLift ((go 2 F_n19r159 (pp F_n19r159) (ps F_n19r159) 351 0 I_n19r159 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n158 : Ext F_n19r159 351 0 2 :=
  (runD V_n19r159.down c_n19w215.down (by decide) (by decide))

private def F_n19r160 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (349, 2)]
private def I_n19r160 : List (ℕ × ℕ) := [(0, 1), (3, 446737046178012), (446737046178014, 446737046178015), (448785668042145, 448785668042146), (448785668042148, 895522714220157), (895522714220159, 895522714220160)]
private def V_n19r160 : PLift (RootOK F_n19r160 I_n19r160 = true) := ⟨by decide +kernel⟩
private def c_n19w216 : PLift ((go 2 F_n19r160 (pp F_n19r160) (ps F_n19r160) 351 0 I_n19r160 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n159 : Ext F_n19r160 351 0 2 :=
  (runD V_n19r160.down c_n19w216.down (by decide) (by decide))

private def c_n19w217 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 351 353 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r161 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (353, 1)]
private def I_n19r161 : List (ℕ × ℕ) := [(0, 1), (3, 1294614616452), (1294614616454, 1294614616455), (1300657144185, 1300657144186), (1300657144188, 2595271760637), (2595271760639, 2595271760640)]
private def V_n19r161 : PLift (RootOK F_n19r161 I_n19r161 = true) := ⟨by decide +kernel⟩
private def c_n19w218 : PLift ((go 2 F_n19r161 (pp F_n19r161) (ps F_n19r161) 355 0 I_n19r161 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n160 : Ext F_n19r161 355 0 2 :=
  (runD V_n19r161.down c_n19w218.down (by decide) (by decide))

private def F_n19r162 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (353, 2)]
private def I_n19r162 : List (ℕ × ℕ) := [(0, 1), (3, 457006290884772), (457006290884774, 457006290884775), (459131971897305, 459131971897306), (459131971897308, 916138262782077), (916138262782079, 916138262782080)]
private def V_n19r162 : PLift (RootOK F_n19r162 I_n19r162 = true) := ⟨by decide +kernel⟩
private def c_n19w219 : PLift ((go 2 F_n19r162 (pp F_n19r162) (ps F_n19r162) 355 0 I_n19r162 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n161 : Ext F_n19r162 355 0 2 :=
  (runD V_n19r162.down c_n19w219.down (by decide) (by decide))

private def c_n19w220 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 355 359 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r163 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (359, 1)]
private def I_n19r163 : List (ℕ × ℕ) := [(0, 1), (3, 1316494786542), (1316494786544, 1316494786545), (1322764631055, 1322764631056), (1322764631058, 2639259417597), (2639259417599, 2639259417600)]
private def V_n19r163 : PLift (RootOK F_n19r163 I_n19r163 = true) := ⟨by decide +kernel⟩
private def c_n19w221 : PLift ((go 2 F_n19r163 (pp F_n19r163) (ps F_n19r163) 361 0 I_n19r163 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n162 : Ext F_n19r163 361 0 2 :=
  (runD V_n19r163.down c_n19w221.down (by decide) (by decide))

private def F_n19r164 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (359, 2)]
private def I_n19r164 : List (ℕ × ℕ) := [(0, 1), (3, 472628959645812), (472628959645814, 472628959645815), (474872502548745, 474872502548746), (474872502548748, 947501462194557), (947501462194559, 947501462194560)]
private def V_n19r164 : PLift (RootOK F_n19r164 I_n19r164 = true) := ⟨by decide +kernel⟩
private def c_n19w222 : PLift ((go 2 F_n19r164 (pp F_n19r164) (ps F_n19r164) 361 0 I_n19r164 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n163 : Ext F_n19r164 361 0 2 :=
  (runD V_n19r164.down c_n19w222.down (by decide) (by decide))

private def c_n19w223 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 361 367 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r165 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (367, 1)]
private def I_n19r165 : List (ℕ × ℕ) := [(0, 1), (3, 1345668346662), (1345668346664, 1345668346665), (1352241280215, 1352241280216), (1352241280218, 2697909626877), (2697909626879, 2697909626880)]
private def V_n19r165 : PLift (RootOK F_n19r165 I_n19r165 = true) := ⟨by decide +kernel⟩
private def c_n19w224 : PLift ((go 2 F_n19r165 (pp F_n19r165) (ps F_n19r165) 369 0 I_n19r165 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n164 : Ext F_n19r165 369 0 2 :=
  (runD V_n19r165.down c_n19w224.down (by decide) (by decide))

private def F_n19r166 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (367, 2)]
private def I_n19r166 : List (ℕ × ℕ) := [(0, 1), (3, 493867614502212), (493867614502214, 493867614502215), (496272549838905, 496272549838906), (496272549838908, 990140164341117), (990140164341119, 990140164341120)]
private def V_n19r166 : PLift (RootOK F_n19r166 I_n19r166 = true) := ⟨by decide +kernel⟩
private def c_n19w225 : PLift ((go 2 F_n19r166 (pp F_n19r166) (ps F_n19r166) 369 0 I_n19r166 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n165 : Ext F_n19r166 369 0 2 :=
  (runD V_n19r166.down c_n19w225.down (by decide) (by decide))

private def c_n19w226 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 369 373 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r167 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (373, 1)]
private def I_n19r167 : List (ℕ × ℕ) := [(0, 1), (3, 1367548516752), (1367548516754, 1367548516755), (1374348767085, 1374348767086), (1374348767088, 2741897283837), (2741897283839, 2741897283840)]
private def V_n19r167 : PLift (RootOK F_n19r167 I_n19r167 = true) := ⟨by decide +kernel⟩
private def c_n19w227 : PLift ((go 2 F_n19r167 (pp F_n19r167) (ps F_n19r167) 375 0 I_n19r167 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n166 : Ext F_n19r167 375 0 2 :=
  (runD V_n19r167.down c_n19w227.down (by decide) (by decide))

private def F_n19r168 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (373, 2)]
private def I_n19r168 : List (ℕ × ℕ) := [(0, 1), (3, 510102928025772), (510102928025774, 510102928025775), (512632090122705, 512632090122706), (512632090122708, 1022735018148477), (1022735018148479, 1022735018148480)]
private def V_n19r168 : PLift (RootOK F_n19r168 I_n19r168 = true) := ⟨by decide +kernel⟩
private def c_n19w228 : PLift ((go 2 F_n19r168 (pp F_n19r168) (ps F_n19r168) 375 0 I_n19r168 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n167 : Ext F_n19r168 375 0 2 :=
  (runD V_n19r168.down c_n19w228.down (by decide) (by decide))

private def c_n19w229 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 375 379 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r169 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (379, 1)]
private def I_n19r169 : List (ℕ × ℕ) := [(0, 1), (3, 1389428686842), (1389428686844, 1389428686845), (1396456253955, 1396456253956), (1396456253958, 2785884940797), (2785884940799, 2785884940800)]
private def V_n19r169 : PLift (RootOK F_n19r169 I_n19r169 = true) := ⟨by decide +kernel⟩
private def c_n19w230 : PLift ((go 2 F_n19r169 (pp F_n19r169) (ps F_n19r169) 381 0 I_n19r169 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n168 : Ext F_n19r169 381 0 2 :=
  (runD V_n19r169.down c_n19w230.down (by decide) (by decide))

private def F_n19r170 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (379, 2)]
private def I_n19r170 : List (ℕ × ℕ) := [(0, 1), (3, 526600803590412), (526600803590414, 526600803590415), (529256920248945, 529256920248946), (529256920248948, 1055857723839357), (1055857723839359, 1055857723839360)]
private def V_n19r170 : PLift (RootOK F_n19r170 I_n19r170 = true) := ⟨by decide +kernel⟩
private def c_n19w231 : PLift ((go 2 F_n19r170 (pp F_n19r170) (ps F_n19r170) 381 0 I_n19r170 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n169 : Ext F_n19r170 381 0 2 :=
  (runD V_n19r170.down c_n19w231.down (by decide) (by decide))

private def c_n19w232 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 381 383 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r171 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (383, 1)]
private def I_n19r171 : List (ℕ × ℕ) := [(0, 1), (3, 1404015466902), (1404015466904, 1404015466905), (1411194578535, 1411194578536), (1411194578538, 2815210045437), (2815210045439, 2815210045440)]
private def V_n19r171 : PLift (RootOK F_n19r171 I_n19r171 = true) := ⟨by decide +kernel⟩
private def c_n19w233 : PLift ((go 2 F_n19r171 (pp F_n19r171) (ps F_n19r171) 385 0 I_n19r171 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n170 : Ext F_n19r171 385 0 2 :=
  (runD V_n19r171.down c_n19w233.down (by decide) (by decide))

private def F_n19r172 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (383, 2)]
private def I_n19r172 : List (ℕ × ℕ) := [(0, 1), (3, 537745255100772), (537745255100774, 537745255100775), (540487523578905, 540487523578906), (540487523578908, 1078232778679677), (1078232778679679, 1078232778679680)]
private def V_n19r172 : PLift (RootOK F_n19r172 I_n19r172 = true) := ⟨by decide +kernel⟩
private def c_n19w234 : PLift ((go 2 F_n19r172 (pp F_n19r172) (ps F_n19r172) 385 0 I_n19r172 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n171 : Ext F_n19r172 385 0 2 :=
  (runD V_n19r172.down c_n19w234.down (by decide) (by decide))

private def c_n19w235 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 385 389 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r173 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (389, 1)]
private def I_n19r173 : List (ℕ × ℕ) := [(0, 1), (3, 1425895636992), (1425895636994, 1425895636995), (1433302065405, 1433302065406), (1433302065408, 2859197702397), (2859197702399, 2859197702400)]
private def V_n19r173 : PLift (RootOK F_n19r173 I_n19r173 = true) := ⟨by decide +kernel⟩
private def c_n19w236 : PLift ((go 2 F_n19r173 (pp F_n19r173) (ps F_n19r173) 391 0 I_n19r173 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n172 : Ext F_n19r173 391 0 2 :=
  (runD V_n19r173.down c_n19w236.down (by decide) (by decide))

private def F_n19r174 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (389, 2)]
private def I_n19r174 : List (ℕ × ℕ) := [(0, 1), (3, 554680734067212), (554680734067214, 554680734067215), (557554503442545, 557554503442546), (557554503442548, 1112235237509757), (1112235237509759, 1112235237509760)]
private def V_n19r174 : PLift (RootOK F_n19r174 I_n19r174 = true) := ⟨by decide +kernel⟩
private def c_n19w237 : PLift ((go 2 F_n19r174 (pp F_n19r174) (ps F_n19r174) 391 0 I_n19r174 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n173 : Ext F_n19r174 391 0 2 :=
  (runD V_n19r174.down c_n19w237.down (by decide) (by decide))

private def c_n19w238 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 391 397 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r175 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (397, 1)]
private def I_n19r175 : List (ℕ × ℕ) := [(0, 1), (3, 1455069197112), (1455069197114, 1455069197115), (1462778714565, 1462778714566), (1462778714568, 2917847911677), (2917847911679, 2917847911680)]
private def V_n19r175 : PLift (RootOK F_n19r175 I_n19r175 = true) := ⟨by decide +kernel⟩
private def c_n19w239 : PLift ((go 2 F_n19r175 (pp F_n19r175) (ps F_n19r175) 399 0 I_n19r175 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n174 : Ext F_n19r175 399 0 2 :=
  (runD V_n19r175.down c_n19w239.down (by decide) (by decide))

private def F_n19r176 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (397, 2)]
private def I_n19r176 : List (ℕ × ℕ) := [(0, 1), (3, 577669802530812), (577669802530814, 577669802530815), (580723149682305, 580723149682306), (580723149682308, 1158392952213117), (1158392952213119, 1158392952213120)]
private def V_n19r176 : PLift (RootOK F_n19r176 I_n19r176 = true) := ⟨by decide +kernel⟩
private def c_n19w240 : PLift ((go 2 F_n19r176 (pp F_n19r176) (ps F_n19r176) 399 0 I_n19r176 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n175 : Ext F_n19r176 399 0 2 :=
  (runD V_n19r176.down c_n19w240.down (by decide) (by decide))

private def c_n19w241 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 399 401 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r177 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (401, 1)]
private def I_n19r177 : List (ℕ × ℕ) := [(0, 1), (3, 1469655977172), (1469655977174, 1469655977175), (1477517039145, 1477517039146), (1477517039148, 2947173016317), (2947173016319, 2947173016320)]
private def V_n19r177 : PLift (RootOK F_n19r177 I_n19r177 = true) := ⟨by decide +kernel⟩
private def c_n19w242 : PLift ((go 2 F_n19r177 (pp F_n19r177) (ps F_n19r177) 403 0 I_n19r177 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n176 : Ext F_n19r177 403 0 2 :=
  (runD V_n19r177.down c_n19w242.down (by decide) (by decide))

private def F_n19r178 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 3), (401, 2)]
private def I_n19r178 : List (ℕ × ℕ) := [(0, 1), (3, 589339378123332), (589339378123334, 589339378123335), (592484332697145, 592484332697146), (592484332697148, 1181823710820477), (1181823710820479, 1181823710820480)]
private def V_n19r178 : PLift (RootOK F_n19r178 I_n19r178 = true) := ⟨by decide +kernel⟩
private def c_n19w243 : PLift ((go 2 F_n19r178 (pp F_n19r178) (ps F_n19r178) 403 0 I_n19r178 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n177 : Ext F_n19r178 403 0 2 :=
  (runD V_n19r178.down c_n19w243.down (by decide) (by decide))

private def c_n19w244 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 403 419 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w245 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 419 421 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w246 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 421 431 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w247 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 431 433 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w248 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 433 439 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w249 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 439 443 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w250 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 443 449 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w251 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 449 457 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w252 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 457 461 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w253 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 461 463 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w254 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 463 467 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w255 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 467 479 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w256 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 479 489 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w257 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 489 503 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w258 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 503 521 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w259 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 521 557 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w260 : PLift ((go 3 F_n19r118 (pp F_n19r118) (ps F_n19r118) 557 0 I_n19r118 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n178 : Ext F_n19r118 229 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 229) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n118, n19n119]) (by decide)) (runD V_n19r118.down c_n19w162.down (by decide) (by decide))) (ext_split (ext_peel (p := 233) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n120, n19n121]) (by decide)) (runD V_n19r118.down c_n19w165.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 239) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n122, n19n123]) (by decide)) (ext_peel (p := 241) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n124, n19n125]) (by decide))) (ext_split (runD V_n19r118.down c_n19w170.down (by decide) (by decide)) (ext_peel (p := 251) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n126, n19n127]) (by decide))))) (ext_split (ext_split (ext_split (runD V_n19r118.down c_n19w173.down (by decide) (by decide)) (ext_peel (p := 257) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n128, n19n129]) (by decide))) (ext_split (runD V_n19r118.down c_n19w176.down (by decide) (by decide)) (ext_peel (p := 263) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n130, n19n131]) (by decide)))) (ext_split (ext_split (runD V_n19r118.down c_n19w179.down (by decide) (by decide)) (ext_peel (p := 269) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n132, n19n133]) (by decide))) (ext_split (ext_peel (p := 271) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n134, n19n135]) (by decide)) (ext_split (runD V_n19r118.down c_n19w184.down (by decide) (by decide)) (ext_peel (p := 277) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n136, n19n137]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n19r118.down c_n19w187.down (by decide) (by decide)) (ext_peel (p := 281) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n138, n19n139]) (by decide))) (ext_split (ext_peel (p := 283) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n140, n19n141]) (by decide)) (runD V_n19r118.down c_n19w192.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 293) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n142, n19n143]) (by decide)) (runD V_n19r118.down c_n19w195.down (by decide) (by decide))) (ext_split (ext_peel (p := 307) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n144, n19n145]) (by decide)) (ext_split (runD V_n19r118.down c_n19w198.down (by decide) (by decide)) (ext_peel (p := 311) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n146, n19n147]) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 313) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n148, n19n149]) (by decide)) (runD V_n19r118.down c_n19w203.down (by decide) (by decide))) (ext_split (ext_peel (p := 317) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n150, n19n151]) (by decide)) (runD V_n19r118.down c_n19w206.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 331) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n152, n19n153]) (by decide)) (runD V_n19r118.down c_n19w209.down (by decide) (by decide))) (ext_split (ext_peel (p := 337) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n154, n19n155]) (by decide)) (ext_split (runD V_n19r118.down c_n19w212.down (by decide) (by decide)) (ext_peel (p := 347) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n156, n19n157]) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 349) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n158, n19n159]) (by decide)) (runD V_n19r118.down c_n19w217.down (by decide) (by decide))) (ext_split (ext_peel (p := 353) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n160, n19n161]) (by decide)) (runD V_n19r118.down c_n19w220.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 359) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n162, n19n163]) (by decide)) (runD V_n19r118.down c_n19w223.down (by decide) (by decide))) (ext_split (ext_peel (p := 367) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n164, n19n165]) (by decide)) (ext_split (runD V_n19r118.down c_n19w226.down (by decide) (by decide)) (ext_peel (p := 373) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n166, n19n167]) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r118.down c_n19w229.down (by decide) (by decide)) (ext_peel (p := 379) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n168, n19n169]) (by decide))) (ext_split (runD V_n19r118.down c_n19w232.down (by decide) (by decide)) (ext_peel (p := 383) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n170, n19n171]) (by decide)))) (ext_split (ext_split (runD V_n19r118.down c_n19w235.down (by decide) (by decide)) (ext_peel (p := 389) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n172, n19n173]) (by decide))) (ext_split (runD V_n19r118.down c_n19w238.down (by decide) (by decide)) (ext_split (ext_peel (p := 397) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n174, n19n175]) (by decide)) (runD V_n19r118.down c_n19w241.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 401) (E := 2) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n176, n19n177]) (by decide)) (runD V_n19r118.down c_n19w244.down (by decide) (by decide))) (ext_split (runD V_n19r118.down c_n19w245.down (by decide) (by decide)) (runD V_n19r118.down c_n19w246.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r118.down c_n19w247.down (by decide) (by decide)) (runD V_n19r118.down c_n19w248.down (by decide) (by decide))) (ext_split (runD V_n19r118.down c_n19w249.down (by decide) (by decide)) (ext_split (runD V_n19r118.down c_n19w250.down (by decide) (by decide)) (runD V_n19r118.down c_n19w251.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r118.down c_n19w252.down (by decide) (by decide)) (runD V_n19r118.down c_n19w253.down (by decide) (by decide))) (ext_split (runD V_n19r118.down c_n19w254.down (by decide) (by decide)) (runD V_n19r118.down c_n19w255.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r118.down c_n19w256.down (by decide) (by decide)) (runD V_n19r118.down c_n19w257.down (by decide) (by decide))) (ext_split (runD V_n19r118.down c_n19w258.down (by decide) (by decide)) (ext_split (runD V_n19r118.down c_n19w259.down (by decide) (by decide)) (runD V_n19r118.down c_n19w260.down (by decide) (by decide)))))))))

private def F_n19r179 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (227, 4)]
private def I_n19r179 : List (ℕ × ℕ) := [(0, 1), (3, 827799769026), (827799769028, 827799769029), (836399919915, 836399919916), (836399919918, 1664199688941), (1664199688943, 1664199688944)]
private def V_n19r179 : PLift (RootOK F_n19r179 I_n19r179 = true) := ⟨by decide +kernel⟩
private def c_n19w261 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 229 233 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w262 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 233 239 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w263 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 239 241 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w264 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 241 251 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w265 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 251 257 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w266 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 257 263 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w267 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 263 269 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w268 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 269 271 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w269 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 271 277 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w270 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 277 281 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w271 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 281 283 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w272 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 283 293 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w273 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 293 307 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w274 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 307 311 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w275 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 311 313 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w276 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 313 317 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w277 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 317 331 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w278 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 331 337 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w279 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 337 347 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w280 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 347 349 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w281 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 349 353 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w282 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 353 359 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w283 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 359 367 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w284 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 367 373 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w285 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 373 379 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w286 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 379 383 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w287 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 383 389 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w288 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 389 397 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w289 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 397 409 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w290 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 409 421 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w291 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 421 433 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w292 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 433 443 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w293 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 443 461 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w294 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 461 479 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w295 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 479 503 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w296 : PLift ((go 3 F_n19r179 (pp F_n19r179) (ps F_n19r179) 503 0 I_n19r179 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n179 : Ext F_n19r179 229 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n19r179.down c_n19w261.down (by decide) (by decide)) (runD V_n19r179.down c_n19w262.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w263.down (by decide) (by decide)) (runD V_n19r179.down c_n19w264.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r179.down c_n19w265.down (by decide) (by decide)) (runD V_n19r179.down c_n19w266.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w267.down (by decide) (by decide)) (ext_split (runD V_n19r179.down c_n19w268.down (by decide) (by decide)) (runD V_n19r179.down c_n19w269.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r179.down c_n19w270.down (by decide) (by decide)) (runD V_n19r179.down c_n19w271.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w272.down (by decide) (by decide)) (runD V_n19r179.down c_n19w273.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r179.down c_n19w274.down (by decide) (by decide)) (runD V_n19r179.down c_n19w275.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w276.down (by decide) (by decide)) (ext_split (runD V_n19r179.down c_n19w277.down (by decide) (by decide)) (runD V_n19r179.down c_n19w278.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (runD V_n19r179.down c_n19w279.down (by decide) (by decide)) (runD V_n19r179.down c_n19w280.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w281.down (by decide) (by decide)) (runD V_n19r179.down c_n19w282.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r179.down c_n19w283.down (by decide) (by decide)) (runD V_n19r179.down c_n19w284.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w285.down (by decide) (by decide)) (ext_split (runD V_n19r179.down c_n19w286.down (by decide) (by decide)) (runD V_n19r179.down c_n19w287.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (runD V_n19r179.down c_n19w288.down (by decide) (by decide)) (runD V_n19r179.down c_n19w289.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w290.down (by decide) (by decide)) (runD V_n19r179.down c_n19w291.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r179.down c_n19w292.down (by decide) (by decide)) (runD V_n19r179.down c_n19w293.down (by decide) (by decide))) (ext_split (runD V_n19r179.down c_n19w294.down (by decide) (by decide)) (ext_split (runD V_n19r179.down c_n19w295.down (by decide) (by decide)) (runD V_n19r179.down c_n19w296.down (by decide) (by decide))))))))

private def F_n19r180 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1)]
private def I_n19r180 : List (ℕ × ℕ) := [(0, 1), (3, 75090), (75092, 75093), (75915, 75916), (75918, 151005), (151007, 151008)]
private def V_n19r180 : PLift (RootOK F_n19r180 I_n19r180 = true) := ⟨by decide +kernel⟩
private def c_n19w297 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 243 251 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r181 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (251, 1)]
private def I_n19r181 : List (ℕ × ℕ) := [(0, 1), (3, 18999348), (18999350, 18999351), (19054665, 19054666), (19054668, 38054013), (38054015, 38054016)]
private def V_n19r181 : PLift (RootOK F_n19r181 I_n19r181 = true) := ⟨by decide +kernel⟩
private def c_n19w298 : PLift ((go 2 F_n19r181 (pp F_n19r181) (ps F_n19r181) 253 0 I_n19r181 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n180 : Ext F_n19r181 253 0 2 :=
  (runD V_n19r181.down c_n19w298.down (by decide) (by decide))

private def F_n19r182 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (251, 2)]
private def I_n19r182 : List (ℕ × ℕ) := [(0, 1), (3, 4768988106), (4768988108, 4768988109), (4782720915, 4782720916), (4782720918, 9551709021), (9551709023, 9551709024)]
private def V_n19r182 : PLift (RootOK F_n19r182 I_n19r182 = true) := ⟨by decide +kernel⟩
private def c_n19w299 : PLift ((go 2 F_n19r182 (pp F_n19r182) (ps F_n19r182) 253 0 I_n19r182 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n181 : Ext F_n19r182 253 0 2 :=
  (runD V_n19r182.down c_n19w299.down (by decide) (by decide))

private def F_n19r183 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (251, 3)]
private def I_n19r183 : List (ℕ × ℕ) := [(0, 1), (3, 1197016166364), (1197016166366, 1197016166367), (1200462949665, 1200462949666), (1200462949668, 2397479116029), (2397479116031, 2397479116032)]
private def V_n19r183 : PLift (RootOK F_n19r183 I_n19r183 = true) := ⟨by decide +kernel⟩
private def c_n19w300 : PLift ((go 2 F_n19r183 (pp F_n19r183) (ps F_n19r183) 253 0 I_n19r183 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n182 : Ext F_n19r183 253 0 2 :=
  (runD V_n19r183.down c_n19w300.down (by decide) (by decide))

private def F_n19r184 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (251, 4)]
private def I_n19r184 : List (ℕ × ℕ) := [(0, 1), (3, 300451057909122), (300451057909124, 300451057909125), (301316200365915, 301316200365916), (301316200365918, 601767258275037), (601767258275039, 601767258275040)]
private def V_n19r184 : PLift (RootOK F_n19r184 I_n19r184 = true) := ⟨by decide +kernel⟩
private def c_n19w301 : PLift ((go 2 F_n19r184 (pp F_n19r184) (ps F_n19r184) 253 0 I_n19r184 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n183 : Ext F_n19r184 253 0 2 :=
  (runD V_n19r184.down c_n19w301.down (by decide) (by decide))

private def c_n19w302 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 253 257 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r185 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (257, 1)]
private def I_n19r185 : List (ℕ × ℕ) := [(0, 1), (3, 19449906), (19449908, 19449909), (19510155, 19510156), (19510158, 38960061), (38960063, 38960064)]
private def V_n19r185 : PLift (RootOK F_n19r185 I_n19r185 = true) := ⟨by decide +kernel⟩
private def c_n19w303 : PLift ((go 2 F_n19r185 (pp F_n19r185) (ps F_n19r185) 259 0 I_n19r185 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n184 : Ext F_n19r185 259 0 2 :=
  (runD V_n19r185.down c_n19w303.down (by decide) (by decide))

private def F_n19r186 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (257, 2)]
private def I_n19r186 : List (ℕ × ℕ) := [(0, 1), (3, 4998777618), (4998777620, 4998777621), (5014109835, 5014109836), (5014109838, 10012887453), (10012887455, 10012887456)]
private def V_n19r186 : PLift (RootOK F_n19r186 I_n19r186 = true) := ⟨by decide +kernel⟩
private def c_n19w304 : PLift ((go 2 F_n19r186 (pp F_n19r186) (ps F_n19r186) 259 0 I_n19r186 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n185 : Ext F_n19r186 259 0 2 :=
  (runD V_n19r186.down c_n19w304.down (by decide) (by decide))

private def F_n19r187 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (257, 3)]
private def I_n19r187 : List (ℕ × ℕ) := [(0, 1), (3, 1284685999602), (1284685999604, 1284685999605), (1288626227595, 1288626227596), (1288626227598, 2573312227197), (2573312227199, 2573312227200)]
private def V_n19r187 : PLift (RootOK F_n19r187 I_n19r187 = true) := ⟨by decide +kernel⟩
private def c_n19w305 : PLift ((go 2 F_n19r187 (pp F_n19r187) (ps F_n19r187) 259 0 I_n19r187 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n186 : Ext F_n19r187 259 0 2 :=
  (runD V_n19r187.down c_n19w305.down (by decide) (by decide))

private def F_n19r188 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (257, 4)]
private def I_n19r188 : List (ℕ × ℕ) := [(0, 1), (3, 330164302049490), (330164302049492, 330164302049493), (331176940491915, 331176940491916), (331176940491918, 661341242541405), (661341242541407, 661341242541408)]
private def V_n19r188 : PLift (RootOK F_n19r188 I_n19r188 = true) := ⟨by decide +kernel⟩
private def c_n19w306 : PLift ((go 2 F_n19r188 (pp F_n19r188) (ps F_n19r188) 259 0 I_n19r188 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n187 : Ext F_n19r188 259 0 2 :=
  (runD V_n19r188.down c_n19w306.down (by decide) (by decide))

private def c_n19w307 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 259 263 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r189 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (263, 1)]
private def I_n19r189 : List (ℕ × ℕ) := [(0, 1), (3, 19900464), (19900466, 19900467), (19965645, 19965646), (19965648, 39866109), (39866111, 39866112)]
private def V_n19r189 : PLift (RootOK F_n19r189 I_n19r189 = true) := ⟨by decide +kernel⟩
private def c_n19w308 : PLift ((go 2 F_n19r189 (pp F_n19r189) (ps F_n19r189) 265 0 I_n19r189 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n188 : Ext F_n19r189 265 0 2 :=
  (runD V_n19r189.down c_n19w308.down (by decide) (by decide))

private def F_n19r190 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (263, 2)]
private def I_n19r190 : List (ℕ × ℕ) := [(0, 1), (3, 5233973826), (5233973828, 5233973829), (5250964635, 5250964636), (5250964638, 10484938461), (10484938463, 10484938464)]
private def V_n19r190 : PLift (RootOK F_n19r190 I_n19r190 = true) := ⟨by decide +kernel⟩
private def c_n19w309 : PLift ((go 2 F_n19r190 (pp F_n19r190) (ps F_n19r190) 265 0 I_n19r190 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n189 : Ext F_n19r190 265 0 2 :=
  (runD V_n19r190.down c_n19w309.down (by decide) (by decide))

private def F_n19r191 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (263, 3)]
private def I_n19r191 : List (ℕ × ℕ) := [(0, 1), (3, 1376535268032), (1376535268034, 1376535268035), (1381003699005, 1381003699006), (1381003699008, 2757538967037), (2757538967039, 2757538967040)]
private def V_n19r191 : PLift (RootOK F_n19r191 I_n19r191 = true) := ⟨by decide +kernel⟩
private def c_n19w310 : PLift ((go 2 F_n19r191 (pp F_n19r191) (ps F_n19r191) 265 0 I_n19r191 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n190 : Ext F_n19r191 265 0 2 :=
  (runD V_n19r191.down c_n19w310.down (by decide) (by decide))

private def F_n19r192 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (263, 4)]
private def I_n19r192 : List (ℕ × ℕ) := [(0, 1), (3, 362028775644210), (362028775644212, 362028775644213), (363203972838315, 363203972838316), (363203972838318, 725232748482525), (725232748482527, 725232748482528)]
private def V_n19r192 : PLift (RootOK F_n19r192 I_n19r192 = true) := ⟨by decide +kernel⟩
private def c_n19w311 : PLift ((go 2 F_n19r192 (pp F_n19r192) (ps F_n19r192) 265 0 I_n19r192 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n191 : Ext F_n19r192 265 0 2 :=
  (runD V_n19r192.down c_n19w311.down (by decide) (by decide))

private def c_n19w312 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 265 269 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r193 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (269, 1)]
private def I_n19r193 : List (ℕ × ℕ) := [(0, 1), (3, 20351022), (20351024, 20351025), (20421135, 20421136), (20421138, 40772157), (40772159, 40772160)]
private def V_n19r193 : PLift (RootOK F_n19r193 I_n19r193 = true) := ⟨by decide +kernel⟩
private def c_n19w313 : PLift ((go 2 F_n19r193 (pp F_n19r193) (ps F_n19r193) 271 0 I_n19r193 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n192 : Ext F_n19r193 271 0 2 :=
  (runD V_n19r193.down c_n19w313.down (by decide) (by decide))

private def F_n19r194 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (269, 2)]
private def I_n19r194 : List (ℕ × ℕ) := [(0, 1), (3, 5474576730), (5474576732, 5474576733), (5493285315, 5493285316), (5493285318, 10967862045), (10967862047, 10967862048)]
private def V_n19r194 : PLift (RootOK F_n19r194 I_n19r194 = true) := ⟨by decide +kernel⟩
private def c_n19w314 : PLift ((go 2 F_n19r194 (pp F_n19r194) (ps F_n19r194) 271 0 I_n19r194 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n193 : Ext F_n19r194 271 0 2 :=
  (runD V_n19r194.down c_n19w314.down (by decide) (by decide))

private def F_n19r195 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (269, 3)]
private def I_n19r195 : List (ℕ × ℕ) := [(0, 1), (3, 1472661292182), (1472661292184, 1472661292185), (1477693749735, 1477693749736), (1477693749738, 2950355041917), (2950355041919, 2950355041920)]
private def V_n19r195 : PLift (RootOK F_n19r195 I_n19r195 = true) := ⟨by decide +kernel⟩
private def c_n19w315 : PLift ((go 2 F_n19r195 (pp F_n19r195) (ps F_n19r195) 271 0 I_n19r195 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n194 : Ext F_n19r195 271 0 2 :=
  (runD V_n19r195.down c_n19w315.down (by decide) (by decide))

private def F_n19r196 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (269, 4)]
private def I_n19r196 : List (ℕ × ℕ) := [(0, 1), (3, 396145887748770), (396145887748772, 396145887748773), (397499618678715, 397499618678716), (397499618678718, 793645506427485), (793645506427487, 793645506427488)]
private def V_n19r196 : PLift (RootOK F_n19r196 I_n19r196 = true) := ⟨by decide +kernel⟩
private def c_n19w316 : PLift ((go 2 F_n19r196 (pp F_n19r196) (ps F_n19r196) 271 0 I_n19r196 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n195 : Ext F_n19r196 271 0 2 :=
  (runD V_n19r196.down c_n19w316.down (by decide) (by decide))

private def F_n19r197 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (271, 1)]
private def I_n19r197 : List (ℕ × ℕ) := [(0, 1), (3, 20501208), (20501210, 20501211), (20572965, 20572966), (20572968, 41074173), (41074175, 41074176)]
private def V_n19r197 : PLift (RootOK F_n19r197 I_n19r197 = true) := ⟨by decide +kernel⟩
private def c_n19w317 : PLift ((go 2 F_n19r197 (pp F_n19r197) (ps F_n19r197) 273 0 I_n19r197 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n196 : Ext F_n19r197 273 0 2 :=
  (runD V_n19r197.down c_n19w317.down (by decide) (by decide))

private def F_n19r198 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (271, 2)]
private def I_n19r198 : List (ℕ × ℕ) := [(0, 1), (3, 5555979186), (5555979188, 5555979189), (5575273515, 5575273516), (5575273518, 11131252701), (11131252703, 11131252704)]
private def V_n19r198 : PLift (RootOK F_n19r198 I_n19r198 = true) := ⟨by decide +kernel⟩
private def c_n19w318 : PLift ((go 2 F_n19r198 (pp F_n19r198) (ps F_n19r198) 273 0 I_n19r198 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n197 : Ext F_n19r198 273 0 2 :=
  (runD V_n19r198.down c_n19w318.down (by decide) (by decide))

private def F_n19r199 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (271, 3)]
private def I_n19r199 : List (ℕ × ℕ) := [(0, 1), (3, 1505670511224), (1505670511226, 1505670511227), (1510899122565, 1510899122566), (1510899122568, 3016569633789), (3016569633791, 3016569633792)]
private def V_n19r199 : PLift (RootOK F_n19r199 I_n19r199 = true) := ⟨by decide +kernel⟩
private def c_n19w319 : PLift ((go 2 F_n19r199 (pp F_n19r199) (ps F_n19r199) 273 0 I_n19r199 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n198 : Ext F_n19r199 273 0 2 :=
  (runD V_n19r199.down c_n19w319.down (by decide) (by decide))

private def F_n19r200 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (271, 4)]
private def I_n19r200 : List (ℕ × ℕ) := [(0, 1), (3, 408036708693522), (408036708693524, 408036708693525), (409453662215115, 409453662215116), (409453662215118, 817490370908637), (817490370908639, 817490370908640)]
private def V_n19r200 : PLift (RootOK F_n19r200 I_n19r200 = true) := ⟨by decide +kernel⟩
private def c_n19w320 : PLift ((go 2 F_n19r200 (pp F_n19r200) (ps F_n19r200) 273 0 I_n19r200 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n199 : Ext F_n19r200 273 0 2 :=
  (runD V_n19r200.down c_n19w320.down (by decide) (by decide))

private def c_n19w321 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 273 277 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r201 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (277, 1)]
private def I_n19r201 : List (ℕ × ℕ) := [(0, 1), (3, 20951766), (20951768, 20951769), (21028455, 21028456), (21028458, 41980221), (41980223, 41980224)]
private def V_n19r201 : PLift (RootOK F_n19r201 I_n19r201 = true) := ⟨by decide +kernel⟩
private def c_n19w322 : PLift ((go 2 F_n19r201 (pp F_n19r201) (ps F_n19r201) 279 0 I_n19r201 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n200 : Ext F_n19r201 279 0 2 :=
  (runD V_n19r201.down c_n19w322.down (by decide) (by decide))

private def F_n19r202 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (277, 2)]
private def I_n19r202 : List (ℕ × ℕ) := [(0, 1), (3, 5803791018), (5803791020, 5803791021), (5824882035, 5824882036), (5824882038, 11628673053), (11628673055, 11628673056)]
private def V_n19r202 : PLift (RootOK F_n19r202 I_n19r202 = true) := ⟨by decide +kernel⟩
private def c_n19w323 : PLift ((go 2 F_n19r202 (pp F_n19r202) (ps F_n19r202) 279 0 I_n19r202 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n201 : Ext F_n19r202 279 0 2 :=
  (runD V_n19r202.down c_n19w323.down (by decide) (by decide))

private def F_n19r203 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (277, 3)]
private def I_n19r203 : List (ℕ × ℕ) := [(0, 1), (3, 1607650263822), (1607650263824, 1607650263825), (1613492323695, 1613492323696), (1613492323698, 3221142587517), (3221142587519, 3221142587520)]
private def V_n19r203 : PLift (RootOK F_n19r203 I_n19r203 = true) := ⟨by decide +kernel⟩
private def c_n19w324 : PLift ((go 2 F_n19r203 (pp F_n19r203) (ps F_n19r203) 279 0 I_n19r203 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n202 : Ext F_n19r203 279 0 2 :=
  (runD V_n19r203.down c_n19w324.down (by decide) (by decide))

private def F_n19r204 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (277, 4)]
private def I_n19r204 : List (ℕ × ℕ) := [(0, 1), (3, 445319123230530), (445319123230532, 445319123230533), (446937373663515, 446937373663516), (446937373663518, 892256496894045), (892256496894047, 892256496894048)]
private def V_n19r204 : PLift (RootOK F_n19r204 I_n19r204 = true) := ⟨by decide +kernel⟩
private def c_n19w325 : PLift ((go 2 F_n19r204 (pp F_n19r204) (ps F_n19r204) 279 0 I_n19r204 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n203 : Ext F_n19r204 279 0 2 :=
  (runD V_n19r204.down c_n19w325.down (by decide) (by decide))

private def c_n19w326 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 279 281 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r205 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (281, 1)]
private def I_n19r205 : List (ℕ × ℕ) := [(0, 1), (3, 21252138), (21252140, 21252141), (21332115, 21332116), (21332118, 42584253), (42584255, 42584256)]
private def V_n19r205 : PLift (RootOK F_n19r205 I_n19r205 = true) := ⟨by decide +kernel⟩
private def c_n19w327 : PLift ((go 2 F_n19r205 (pp F_n19r205) (ps F_n19r205) 283 0 I_n19r205 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n204 : Ext F_n19r205 283 0 2 :=
  (runD V_n19r205.down c_n19w327.down (by decide) (by decide))

private def F_n19r206 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (281, 2)]
private def I_n19r206 : List (ℕ × ℕ) := [(0, 1), (3, 5972002626), (5972002628, 5972002629), (5994324315, 5994324316), (5994324318, 11966326941), (11966326943, 11966326944)]
private def V_n19r206 : PLift (RootOK F_n19r206 I_n19r206 = true) := ⟨by decide +kernel⟩
private def c_n19w328 : PLift ((go 2 F_n19r206 (pp F_n19r206) (ps F_n19r206) 283 0 I_n19r206 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n205 : Ext F_n19r206 283 0 2 :=
  (runD V_n19r206.down c_n19w328.down (by decide) (by decide))

private def F_n19r207 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (281, 3)]
private def I_n19r207 : List (ℕ × ℕ) := [(0, 1), (3, 1678132889754), (1678132889756, 1678132889757), (1684405132515, 1684405132516), (1684405132518, 3362538022269), (3362538022271, 3362538022272)]
private def V_n19r207 : PLift (RootOK F_n19r207 I_n19r207 = true) := ⟨by decide +kernel⟩
private def c_n19w329 : PLift ((go 2 F_n19r207 (pp F_n19r207) (ps F_n19r207) 283 0 I_n19r207 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n206 : Ext F_n19r207 283 0 2 :=
  (runD V_n19r207.down c_n19w329.down (by decide) (by decide))

private def F_n19r208 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (281, 4)]
private def I_n19r208 : List (ℕ × ℕ) := [(0, 1), (3, 471555342172722), (471555342172724, 471555342172725), (473317842236715, 473317842236716), (473317842236718, 944873184409437), (944873184409439, 944873184409440)]
private def V_n19r208 : PLift (RootOK F_n19r208 I_n19r208 = true) := ⟨by decide +kernel⟩
private def c_n19w330 : PLift ((go 2 F_n19r208 (pp F_n19r208) (ps F_n19r208) 283 0 I_n19r208 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n207 : Ext F_n19r208 283 0 2 :=
  (runD V_n19r208.down c_n19w330.down (by decide) (by decide))

private def F_n19r209 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (283, 1)]
private def I_n19r209 : List (ℕ × ℕ) := [(0, 1), (3, 21402324), (21402326, 21402327), (21483945, 21483946), (21483948, 42886269), (42886271, 42886272)]
private def V_n19r209 : PLift (RootOK F_n19r209 I_n19r209 = true) := ⟨by decide +kernel⟩
private def c_n19w331 : PLift ((go 2 F_n19r209 (pp F_n19r209) (ps F_n19r209) 285 0 I_n19r209 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n208 : Ext F_n19r209 285 0 2 :=
  (runD V_n19r209.down c_n19w331.down (by decide) (by decide))

private def F_n19r210 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (283, 2)]
private def I_n19r210 : List (ℕ × ℕ) := [(0, 1), (3, 6057009546), (6057009548, 6057009549), (6079956435, 6079956436), (6079956438, 12136965981), (12136965983, 12136965984)]
private def V_n19r210 : PLift (RootOK F_n19r210 I_n19r210 = true) := ⟨by decide +kernel⟩
private def c_n19w332 : PLift ((go 2 F_n19r210 (pp F_n19r210) (ps F_n19r210) 285 0 I_n19r210 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n209 : Ext F_n19r210 285 0 2 :=
  (runD V_n19r210.down c_n19w332.down (by decide) (by decide))

private def F_n19r211 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (283, 3)]
private def I_n19r211 : List (ℕ × ℕ) := [(0, 1), (3, 1714133853372), (1714133853374, 1714133853375), (1720627671105, 1720627671106), (1720627671108, 3434761524477), (3434761524479, 3434761524480)]
private def V_n19r211 : PLift (RootOK F_n19r211 I_n19r211 = true) := ⟨by decide +kernel⟩
private def c_n19w333 : PLift ((go 2 F_n19r211 (pp F_n19r211) (ps F_n19r211) 285 0 I_n19r211 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n210 : Ext F_n19r211 285 0 2 :=
  (runD V_n19r211.down c_n19w333.down (by decide) (by decide))

private def F_n19r212 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (283, 4)]
private def I_n19r212 : List (ℕ × ℕ) := [(0, 1), (3, 485099880656130), (485099880656132, 485099880656133), (486937630922715, 486937630922716), (486937630922718, 972037511578845), (972037511578847, 972037511578848)]
private def V_n19r212 : PLift (RootOK F_n19r212 I_n19r212 = true) := ⟨by decide +kernel⟩
private def c_n19w334 : PLift ((go 2 F_n19r212 (pp F_n19r212) (ps F_n19r212) 285 0 I_n19r212 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n211 : Ext F_n19r212 285 0 2 :=
  (runD V_n19r212.down c_n19w334.down (by decide) (by decide))

private def c_n19w335 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 285 293 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r213 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (293, 1)]
private def I_n19r213 : List (ℕ × ℕ) := [(0, 1), (3, 22153254), (22153256, 22153257), (22243095, 22243096), (22243098, 44396349), (44396351, 44396352)]
private def V_n19r213 : PLift (RootOK F_n19r213 I_n19r213 = true) := ⟨by decide +kernel⟩
private def c_n19w336 : PLift ((go 2 F_n19r213 (pp F_n19r213) (ps F_n19r213) 295 0 I_n19r213 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n212 : Ext F_n19r213 295 0 2 :=
  (runD V_n19r213.down c_n19w336.down (by decide) (by decide))

private def F_n19r214 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (293, 2)]
private def I_n19r214 : List (ℕ × ℕ) := [(0, 1), (3, 6491055306), (6491055308, 6491055309), (6517226835, 6517226836), (6517226838, 13008282141), (13008282143, 13008282144)]
private def V_n19r214 : PLift (RootOK F_n19r214 I_n19r214 = true) := ⟨by decide +kernel⟩
private def c_n19w337 : PLift ((go 2 F_n19r214 (pp F_n19r214) (ps F_n19r214) 295 0 I_n19r214 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n213 : Ext F_n19r214 295 0 2 :=
  (runD V_n19r214.down c_n19w337.down (by decide) (by decide))

private def F_n19r215 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (293, 3)]
private def I_n19r215 : List (ℕ × ℕ) := [(0, 1), (3, 1901879356542), (1901879356544, 1901879356545), (1909547462655, 1909547462656), (1909547462658, 3811426819197), (3811426819199, 3811426819200)]
private def V_n19r215 : PLift (RootOK F_n19r215 I_n19r215 = true) := ⟨by decide +kernel⟩
private def c_n19w338 : PLift ((go 2 F_n19r215 (pp F_n19r215) (ps F_n19r215) 295 0 I_n19r215 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n214 : Ext F_n19r215 295 0 2 :=
  (runD V_n19r215.down c_n19w338.down (by decide) (by decide))

private def F_n19r216 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (293, 4)]
private def I_n19r216 : List (ℕ × ℕ) := [(0, 1), (3, 557250651618690), (557250651618692, 557250651618693), (559497406557915, 559497406557916), (559497406557918, 1116748058176605), (1116748058176607, 1116748058176608)]
private def V_n19r216 : PLift (RootOK F_n19r216 I_n19r216 = true) := ⟨by decide +kernel⟩
private def c_n19w339 : PLift ((go 2 F_n19r216 (pp F_n19r216) (ps F_n19r216) 295 0 I_n19r216 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n215 : Ext F_n19r216 295 0 2 :=
  (runD V_n19r216.down c_n19w339.down (by decide) (by decide))

private def c_n19w340 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 295 307 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r217 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (307, 1)]
private def I_n19r217 : List (ℕ × ℕ) := [(0, 1), (3, 23204556), (23204558, 23204559), (23305905, 23305906), (23305908, 46510461), (46510463, 46510464)]
private def V_n19r217 : PLift (RootOK F_n19r217 I_n19r217 = true) := ⟨by decide +kernel⟩
private def c_n19w341 : PLift ((go 2 F_n19r217 (pp F_n19r217) (ps F_n19r217) 309 0 I_n19r217 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n216 : Ext F_n19r217 309 0 2 :=
  (runD V_n19r217.down c_n19w341.down (by decide) (by decide))

private def F_n19r218 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (307, 2)]
private def I_n19r218 : List (ℕ × ℕ) := [(0, 1), (3, 7123950618), (7123950620, 7123950621), (7154912835, 7154912836), (7154912838, 14278863453), (14278863455, 14278863456)]
private def V_n19r218 : PLift (RootOK F_n19r218 I_n19r218 = true) := ⟨by decide +kernel⟩
private def c_n19w342 : PLift ((go 2 F_n19r218 (pp F_n19r218) (ps F_n19r218) 309 0 I_n19r218 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n217 : Ext F_n19r218 309 0 2 :=
  (runD V_n19r218.down c_n19w342.down (by decide) (by decide))

private def F_n19r219 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (307, 3)]
private def I_n19r219 : List (ℕ × ℕ) := [(0, 1), (3, 2187052991652), (2187052991654, 2187052991655), (2196558240345, 2196558240346), (2196558240348, 4383611231997), (4383611231999, 4383611232000)]
private def V_n19r219 : PLift (RootOK F_n19r219 I_n19r219 = true) := ⟨by decide +kernel⟩
private def c_n19w343 : PLift ((go 2 F_n19r219 (pp F_n19r219) (ps F_n19r219) 309 0 I_n19r219 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n218 : Ext F_n19r219 309 0 2 :=
  (runD V_n19r219.down c_n19w343.down (by decide) (by decide))

private def F_n19r220 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (307, 4)]
private def I_n19r220 : List (ℕ × ℕ) := [(0, 1), (3, 671425268589090), (671425268589092, 671425268589093), (674343379785915, 674343379785916), (674343379785918, 1345768648375005), (1345768648375007, 1345768648375008)]
private def V_n19r220 : PLift (RootOK F_n19r220 I_n19r220 = true) := ⟨by decide +kernel⟩
private def c_n19w344 : PLift ((go 2 F_n19r220 (pp F_n19r220) (ps F_n19r220) 309 0 I_n19r220 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n219 : Ext F_n19r220 309 0 2 :=
  (runD V_n19r220.down c_n19w344.down (by decide) (by decide))

private def c_n19w345 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 309 311 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r221 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (311, 1)]
private def I_n19r221 : List (ℕ × ℕ) := [(0, 1), (3, 23504928), (23504930, 23504931), (23609565, 23609566), (23609568, 47114493), (47114495, 47114496)]
private def V_n19r221 : PLift (RootOK F_n19r221 I_n19r221 = true) := ⟨by decide +kernel⟩
private def c_n19w346 : PLift ((go 2 F_n19r221 (pp F_n19r221) (ps F_n19r221) 313 0 I_n19r221 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n220 : Ext F_n19r221 313 0 2 :=
  (runD V_n19r221.down c_n19w346.down (by decide) (by decide))

private def F_n19r222 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (311, 2)]
private def I_n19r222 : List (ℕ × ℕ) := [(0, 1), (3, 7310184546), (7310184548, 7310184549), (7342574715, 7342574716), (7342574718, 14652759261), (14652759263, 14652759264)]
private def V_n19r222 : PLift (RootOK F_n19r222 I_n19r222 = true) := ⟨by decide +kernel⟩
private def c_n19w347 : PLift ((go 2 F_n19r222 (pp F_n19r222) (ps F_n19r222) 313 0 I_n19r222 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n221 : Ext F_n19r222 313 0 2 :=
  (runD V_n19r222.down c_n19w347.down (by decide) (by decide))

private def F_n19r223 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (311, 3)]
private def I_n19r223 : List (ℕ × ℕ) := [(0, 1), (3, 2273467545744), (2273467545746, 2273467545747), (2283540736365, 2283540736366), (2283540736368, 4557008282109), (4557008282111, 4557008282112)]
private def V_n19r223 : PLift (RootOK F_n19r223 I_n19r223 = true) := ⟨by decide +kernel⟩
private def c_n19w348 : PLift ((go 2 F_n19r223 (pp F_n19r223) (ps F_n19r223) 313 0 I_n19r223 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n222 : Ext F_n19r223 313 0 2 :=
  (runD V_n19r223.down c_n19w348.down (by decide) (by decide))

private def F_n19r224 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (311, 4)]
private def I_n19r224 : List (ℕ × ℕ) := [(0, 1), (3, 707048406878322), (707048406878324, 707048406878325), (710181169009515, 710181169009516), (710181169009518, 1417229575887837), (1417229575887839, 1417229575887840)]
private def V_n19r224 : PLift (RootOK F_n19r224 I_n19r224 = true) := ⟨by decide +kernel⟩
private def c_n19w349 : PLift ((go 2 F_n19r224 (pp F_n19r224) (ps F_n19r224) 313 0 I_n19r224 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n223 : Ext F_n19r224 313 0 2 :=
  (runD V_n19r224.down c_n19w349.down (by decide) (by decide))

private def F_n19r225 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (313, 1)]
private def I_n19r225 : List (ℕ × ℕ) := [(0, 1), (3, 23655114), (23655116, 23655117), (23761395, 23761396), (23761398, 47416509), (47416511, 47416512)]
private def V_n19r225 : PLift (RootOK F_n19r225 I_n19r225 = true) := ⟨by decide +kernel⟩
private def c_n19w350 : PLift ((go 2 F_n19r225 (pp F_n19r225) (ps F_n19r225) 315 0 I_n19r225 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n224 : Ext F_n19r225 315 0 2 :=
  (runD V_n19r225.down c_n19w350.down (by decide) (by decide))

private def F_n19r226 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (313, 2)]
private def I_n19r226 : List (ℕ × ℕ) := [(0, 1), (3, 7404202626), (7404202628, 7404202629), (7437316635, 7437316636), (7437316638, 14841519261), (14841519263, 14841519264)]
private def V_n19r226 : PLift (RootOK F_n19r226 I_n19r226 = true) := ⟨by decide +kernel⟩
private def c_n19w351 : PLift ((go 2 F_n19r226 (pp F_n19r226) (ps F_n19r226) 315 0 I_n19r226 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n225 : Ext F_n19r226 315 0 2 :=
  (runD V_n19r226.down c_n19w351.down (by decide) (by decide))

private def F_n19r227 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (313, 3)]
private def I_n19r227 : List (ℕ × ℕ) := [(0, 1), (3, 2317515573882), (2317515573884, 2317515573885), (2327880106755, 2327880106756), (2327880106758, 4645395680637), (4645395680639, 4645395680640)]
private def V_n19r227 : PLift (RootOK F_n19r227 I_n19r227 = true) := ⟨by decide +kernel⟩
private def c_n19w352 : PLift ((go 2 F_n19r227 (pp F_n19r227) (ps F_n19r227) 315 0 I_n19r227 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n226 : Ext F_n19r227 315 0 2 :=
  (runD V_n19r227.down c_n19w352.down (by decide) (by decide))

private def F_n19r228 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (313, 4)]
private def I_n19r228 : List (ℕ × ℕ) := [(0, 1), (3, 725382374777010), (725382374777012, 725382374777013), (728626473414315, 728626473414316), (728626473414318, 1454008848191325), (1454008848191327, 1454008848191328)]
private def V_n19r228 : PLift (RootOK F_n19r228 I_n19r228 = true) := ⟨by decide +kernel⟩
private def c_n19w353 : PLift ((go 2 F_n19r228 (pp F_n19r228) (ps F_n19r228) 315 0 I_n19r228 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n227 : Ext F_n19r228 315 0 2 :=
  (runD V_n19r228.down c_n19w353.down (by decide) (by decide))

private def c_n19w354 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 315 317 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r229 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (317, 1)]
private def I_n19r229 : List (ℕ × ℕ) := [(0, 1), (3, 23955486), (23955488, 23955489), (24065055, 24065056), (24065058, 48020541), (48020543, 48020544)]
private def V_n19r229 : PLift (RootOK F_n19r229 I_n19r229 = true) := ⟨by decide +kernel⟩
private def c_n19w355 : PLift ((go 2 F_n19r229 (pp F_n19r229) (ps F_n19r229) 319 0 I_n19r229 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n228 : Ext F_n19r229 319 0 2 :=
  (runD V_n19r229.down c_n19w355.down (by decide) (by decide))

private def F_n19r230 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (317, 2)]
private def I_n19r230 : List (ℕ × ℕ) := [(0, 1), (3, 7594041018), (7594041020, 7594041021), (7628622435, 7628622436), (7628622438, 15222663453), (15222663455, 15222663456)]
private def V_n19r230 : PLift (RootOK F_n19r230 I_n19r230 = true) := ⟨by decide +kernel⟩
private def c_n19w356 : PLift ((go 2 F_n19r230 (pp F_n19r230) (ps F_n19r230) 319 0 I_n19r230 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n229 : Ext F_n19r230 319 0 2 :=
  (runD V_n19r230.down c_n19w356.down (by decide) (by decide))

private def F_n19r231 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (317, 3)]
private def I_n19r231 : List (ℕ × ℕ) := [(0, 1), (3, 2407311154662), (2407311154664, 2407311154665), (2418273311895, 2418273311896), (2418273311898, 4825584466557), (4825584466559, 4825584466560)]
private def V_n19r231 : PLift (RootOK F_n19r231 I_n19r231 = true) := ⟨by decide +kernel⟩
private def c_n19w357 : PLift ((go 2 F_n19r231 (pp F_n19r231) (ps F_n19r231) 319 0 I_n19r231 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n230 : Ext F_n19r231 319 0 2 :=
  (runD V_n19r231.down c_n19w357.down (by decide) (by decide))

private def F_n19r232 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (317, 4)]
private def I_n19r232 : List (ℕ × ℕ) := [(0, 1), (3, 763117636179810), (763117636179812, 763117636179813), (766592639870715, 766592639870716), (766592639870718, 1529710276050525), (1529710276050527, 1529710276050528)]
private def V_n19r232 : PLift (RootOK F_n19r232 I_n19r232 = true) := ⟨by decide +kernel⟩
private def c_n19w358 : PLift ((go 2 F_n19r232 (pp F_n19r232) (ps F_n19r232) 319 0 I_n19r232 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n231 : Ext F_n19r232 319 0 2 :=
  (runD V_n19r232.down c_n19w358.down (by decide) (by decide))

private def c_n19w359 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 319 331 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r233 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (331, 1)]
private def I_n19r233 : List (ℕ × ℕ) := [(0, 1), (3, 25006788), (25006790, 25006791), (25127865, 25127866), (25127868, 50134653), (50134655, 50134656)]
private def V_n19r233 : PLift (RootOK F_n19r233 I_n19r233 = true) := ⟨by decide +kernel⟩
private def c_n19w360 : PLift ((go 2 F_n19r233 (pp F_n19r233) (ps F_n19r233) 333 0 I_n19r233 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n232 : Ext F_n19r233 333 0 2 :=
  (runD V_n19r233.down c_n19w360.down (by decide) (by decide))

private def F_n19r234 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (331, 2)]
private def I_n19r234 : List (ℕ × ℕ) := [(0, 1), (3, 8277398826), (8277398828, 8277398829), (8317323315, 8317323316), (8317323318, 16594722141), (16594722143, 16594722144)]
private def V_n19r234 : PLift (RootOK F_n19r234 I_n19r234 = true) := ⟨by decide +kernel⟩
private def c_n19w361 : PLift ((go 2 F_n19r234 (pp F_n19r234) (ps F_n19r234) 333 0 I_n19r234 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n233 : Ext F_n19r234 333 0 2 :=
  (runD V_n19r234.down c_n19w361.down (by decide) (by decide))

private def F_n19r235 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (331, 3)]
private def I_n19r235 : List (ℕ × ℕ) := [(0, 1), (3, 2739819163404), (2739819163406, 2739819163407), (2753034017265, 2753034017266), (2753034017268, 5492853180669), (5492853180671, 5492853180672)]
private def V_n19r235 : PLift (RootOK F_n19r235 I_n19r235 = true) := ⟨by decide +kernel⟩
private def c_n19w362 : PLift ((go 2 F_n19r235 (pp F_n19r235) (ps F_n19r235) 333 0 I_n19r235 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n234 : Ext F_n19r235 333 0 2 :=
  (runD V_n19r235.down c_n19w362.down (by decide) (by decide))

private def F_n19r236 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (331, 4)]
private def I_n19r236 : List (ℕ × ℕ) := [(0, 1), (3, 906880143238722), (906880143238724, 906880143238725), (911254259714715, 911254259714716), (911254259714718, 1818134402953437), (1818134402953439, 1818134402953440)]
private def V_n19r236 : PLift (RootOK F_n19r236 I_n19r236 = true) := ⟨by decide +kernel⟩
private def c_n19w363 : PLift ((go 2 F_n19r236 (pp F_n19r236) (ps F_n19r236) 333 0 I_n19r236 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n235 : Ext F_n19r236 333 0 2 :=
  (runD V_n19r236.down c_n19w363.down (by decide) (by decide))

private def c_n19w364 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 333 337 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r237 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (337, 1)]
private def I_n19r237 : List (ℕ × ℕ) := [(0, 1), (3, 25457346), (25457348, 25457349), (25583355, 25583356), (25583358, 51040701), (51040703, 51040704)]
private def V_n19r237 : PLift (RootOK F_n19r237 I_n19r237 = true) := ⟨by decide +kernel⟩
private def c_n19w365 : PLift ((go 2 F_n19r237 (pp F_n19r237) (ps F_n19r237) 339 0 I_n19r237 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n236 : Ext F_n19r237 339 0 2 :=
  (runD V_n19r237.down c_n19w365.down (by decide) (by decide))

private def F_n19r238 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (337, 2)]
private def I_n19r238 : List (ℕ × ℕ) := [(0, 1), (3, 8579277618), (8579277620, 8579277621), (8621590635, 8621590636), (8621590638, 17200868253), (17200868255, 17200868256)]
private def V_n19r238 : PLift (RootOK F_n19r238 I_n19r238 = true) := ⟨by decide +kernel⟩
private def c_n19w366 : PLift ((go 2 F_n19r238 (pp F_n19r238) (ps F_n19r238) 339 0 I_n19r238 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n237 : Ext F_n19r238 339 0 2 :=
  (runD V_n19r238.down c_n19w366.down (by decide) (by decide))

private def F_n19r239 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (337, 3)]
private def I_n19r239 : List (ℕ × ℕ) := [(0, 1), (3, 2891216709282), (2891216709284, 2891216709285), (2905476043995, 2905476043996), (2905476043998, 5796692753277), (5796692753279, 5796692753280)]
private def V_n19r239 : PLift (RootOK F_n19r239 I_n19r239 = true) := ⟨by decide +kernel⟩
private def c_n19w367 : PLift ((go 2 F_n19r239 (pp F_n19r239) (ps F_n19r239) 339 0 I_n19r239 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n238 : Ext F_n19r239 339 0 2 :=
  (runD V_n19r239.down c_n19w367.down (by decide) (by decide))

private def F_n19r240 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (337, 4)]
private def I_n19r240 : List (ℕ × ℕ) := [(0, 1), (3, 974340031180050), (974340031180052, 974340031180053), (979145426826315, 979145426826316), (979145426826318, 1953485458006365), (1953485458006367, 1953485458006368)]
private def V_n19r240 : PLift (RootOK F_n19r240 I_n19r240 = true) := ⟨by decide +kernel⟩
private def c_n19w368 : PLift ((go 2 F_n19r240 (pp F_n19r240) (ps F_n19r240) 339 0 I_n19r240 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n239 : Ext F_n19r240 339 0 2 :=
  (runD V_n19r240.down c_n19w368.down (by decide) (by decide))

private def c_n19w369 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 339 347 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r241 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (347, 1)]
private def I_n19r241 : List (ℕ × ℕ) := [(0, 1), (3, 26208276), (26208278, 26208279), (26342505, 26342506), (26342508, 52550781), (52550783, 52550784)]
private def V_n19r241 : PLift (RootOK F_n19r241 I_n19r241 = true) := ⟨by decide +kernel⟩
private def c_n19w370 : PLift ((go 2 F_n19r241 (pp F_n19r241) (ps F_n19r241) 349 0 I_n19r241 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n240 : Ext F_n19r241 349 0 2 :=
  (runD V_n19r241.down c_n19w370.down (by decide) (by decide))

private def F_n19r242 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (347, 2)]
private def I_n19r242 : List (ℕ × ℕ) := [(0, 1), (3, 9094423818), (9094423820, 9094423821), (9140849235, 9140849236), (9140849238, 18235273053), (18235273055, 18235273056)]
private def V_n19r242 : PLift (RootOK F_n19r242 I_n19r242 = true) := ⟨by decide +kernel⟩
private def c_n19w371 : PLift ((go 2 F_n19r242 (pp F_n19r242) (ps F_n19r242) 349 0 I_n19r242 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n241 : Ext F_n19r242 349 0 2 :=
  (runD V_n19r242.down c_n19w371.down (by decide) (by decide))

private def F_n19r243 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (347, 3)]
private def I_n19r243 : List (ℕ × ℕ) := [(0, 1), (3, 3155765216892), (3155765216894, 3155765216895), (3171874684545, 3171874684546), (3171874684548, 6327639901437), (6327639901439, 6327639901440)]
private def V_n19r243 : PLift (RootOK F_n19r243 I_n19r243 = true) := ⟨by decide +kernel⟩
private def c_n19w372 : PLift ((go 2 F_n19r243 (pp F_n19r243) (ps F_n19r243) 349 0 I_n19r243 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n242 : Ext F_n19r243 349 0 2 :=
  (runD V_n19r243.down c_n19w372.down (by decide) (by decide))

private def F_n19r244 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (347, 4)]
private def I_n19r244 : List (ℕ × ℕ) := [(0, 1), (3, 1095050530413570), (1095050530413572, 1095050530413573), (1100640515537115, 1100640515537116), (1100640515537118, 2195691045950685), (2195691045950687, 2195691045950688)]
private def V_n19r244 : PLift (RootOK F_n19r244 I_n19r244 = true) := ⟨by decide +kernel⟩
private def c_n19w373 : PLift ((go 2 F_n19r244 (pp F_n19r244) (ps F_n19r244) 349 0 I_n19r244 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n243 : Ext F_n19r244 349 0 2 :=
  (runD V_n19r244.down c_n19w373.down (by decide) (by decide))

private def F_n19r245 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (349, 1)]
private def I_n19r245 : List (ℕ × ℕ) := [(0, 1), (3, 26358462), (26358464, 26358465), (26494335, 26494336), (26494338, 52852797), (52852799, 52852800)]
private def V_n19r245 : PLift (RootOK F_n19r245 I_n19r245 = true) := ⟨by decide +kernel⟩
private def c_n19w374 : PLift ((go 2 F_n19r245 (pp F_n19r245) (ps F_n19r245) 351 0 I_n19r245 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n244 : Ext F_n19r245 351 0 2 :=
  (runD V_n19r245.down c_n19w374.down (by decide) (by decide))

private def F_n19r246 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (349, 2)]
private def I_n19r246 : List (ℕ × ℕ) := [(0, 1), (3, 9199255290), (9199255292, 9199255293), (9246522915, 9246522916), (9246522918, 18445778205), (18445778207, 18445778208)]
private def V_n19r246 : PLift (RootOK F_n19r246 I_n19r246 = true) := ⟨by decide +kernel⟩
private def c_n19w375 : PLift ((go 2 F_n19r246 (pp F_n19r246) (ps F_n19r246) 351 0 I_n19r246 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n245 : Ext F_n19r246 351 0 2 :=
  (runD V_n19r246.down c_n19w375.down (by decide) (by decide))

private def F_n19r247 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (349, 3)]
private def I_n19r247 : List (ℕ × ℕ) := [(0, 1), (3, 3210540248262), (3210540248264, 3210540248265), (3227036497335, 3227036497336), (3227036497338, 6437576745597), (6437576745599, 6437576745600)]
private def V_n19r247 : PLift (RootOK F_n19r247 I_n19r247 = true) := ⟨by decide +kernel⟩
private def c_n19w376 : PLift ((go 2 F_n19r247 (pp F_n19r247) (ps F_n19r247) 351 0 I_n19r247 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n246 : Ext F_n19r247 351 0 2 :=
  (runD V_n19r247.down c_n19w376.down (by decide) (by decide))

private def F_n19r248 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (349, 4)]
private def I_n19r248 : List (ℕ × ℕ) := [(0, 1), (3, 1120478546795490), (1120478546795492, 1120478546795493), (1126235737569915, 1126235737569916), (1126235737569918, 2246714284365405), (2246714284365407, 2246714284365408)]
private def V_n19r248 : PLift (RootOK F_n19r248 I_n19r248 = true) := ⟨by decide +kernel⟩
private def c_n19w377 : PLift ((go 2 F_n19r248 (pp F_n19r248) (ps F_n19r248) 351 0 I_n19r248 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n247 : Ext F_n19r248 351 0 2 :=
  (runD V_n19r248.down c_n19w377.down (by decide) (by decide))

private def c_n19w378 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 351 353 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r249 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (353, 1)]
private def I_n19r249 : List (ℕ × ℕ) := [(0, 1), (3, 26658834), (26658836, 26658837), (26797995, 26797996), (26797998, 53456829), (53456831, 53456832)]
private def V_n19r249 : PLift (RootOK F_n19r249 I_n19r249 = true) := ⟨by decide +kernel⟩
private def c_n19w379 : PLift ((go 2 F_n19r249 (pp F_n19r249) (ps F_n19r249) 355 0 I_n19r249 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n248 : Ext F_n19r249 355 0 2 :=
  (runD V_n19r249.down c_n19w379.down (by decide) (by decide))

private def F_n19r250 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (353, 2)]
private def I_n19r250 : List (ℕ × ℕ) := [(0, 1), (3, 9410720466), (9410720468, 9410720469), (9459692235, 9459692236), (9459692238, 18870412701), (18870412703, 18870412704)]
private def V_n19r250 : PLift (RootOK F_n19r250 I_n19r250 = true) := ⟨by decide +kernel⟩
private def c_n19w380 : PLift ((go 2 F_n19r250 (pp F_n19r250) (ps F_n19r250) 355 0 I_n19r250 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n249 : Ext F_n19r250 355 0 2 :=
  (runD V_n19r250.down c_n19w380.down (by decide) (by decide))

private def F_n19r251 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (353, 3)]
private def I_n19r251 : List (ℕ × ℕ) := [(0, 1), (3, 3321984476562), (3321984476564, 3321984476565), (3339271358955, 3339271358956), (3339271358958, 6661255835517), (6661255835519, 6661255835520)]
private def V_n19r251 : PLift (RootOK F_n19r251 I_n19r251 = true) := ⟨by decide +kernel⟩
private def c_n19w381 : PLift ((go 2 F_n19r251 (pp F_n19r251) (ps F_n19r251) 355 0 I_n19r251 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n250 : Ext F_n19r251 355 0 2 :=
  (runD V_n19r251.down c_n19w381.down (by decide) (by decide))

private def F_n19r252 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (353, 4)]
private def I_n19r252 : List (ℕ × ℕ) := [(0, 1), (3, 1172660520378450), (1172660520378452, 1172660520378453), (1178762789711115, 1178762789711116), (1178762789711118, 2351423310089565), (2351423310089567, 2351423310089568)]
private def V_n19r252 : PLift (RootOK F_n19r252 I_n19r252 = true) := ⟨by decide +kernel⟩
private def c_n19w382 : PLift ((go 2 F_n19r252 (pp F_n19r252) (ps F_n19r252) 355 0 I_n19r252 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n251 : Ext F_n19r252 355 0 2 :=
  (runD V_n19r252.down c_n19w382.down (by decide) (by decide))

private def c_n19w383 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 355 359 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r253 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (359, 1)]
private def I_n19r253 : List (ℕ × ℕ) := [(0, 1), (3, 27109392), (27109394, 27109395), (27253485, 27253486), (27253488, 54362877), (54362879, 54362880)]
private def V_n19r253 : PLift (RootOK F_n19r253 I_n19r253 = true) := ⟨by decide +kernel⟩
private def c_n19w384 : PLift ((go 2 F_n19r253 (pp F_n19r253) (ps F_n19r253) 361 0 I_n19r253 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n252 : Ext F_n19r253 361 0 2 :=
  (runD V_n19r253.down c_n19w384.down (by decide) (by decide))

private def F_n19r254 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (359, 2)]
private def I_n19r254 : List (ℕ × ℕ) := [(0, 1), (3, 9732423810), (9732423812, 9732423813), (9784001115, 9784001116), (9784001118, 19516424925), (19516424927, 19516424928)]
private def V_n19r254 : PLift (RootOK F_n19r254 I_n19r254 = true) := ⟨by decide +kernel⟩
private def c_n19w385 : PLift ((go 2 F_n19r254 (pp F_n19r254) (ps F_n19r254) 361 0 I_n19r254 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n253 : Ext F_n19r254 361 0 2 :=
  (runD V_n19r254.down c_n19w385.down (by decide) (by decide))

private def F_n19r255 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (359, 3)]
private def I_n19r255 : List (ℕ × ℕ) := [(0, 1), (3, 3493940299872), (3493940299874, 3493940299875), (3512456400285, 3512456400286), (3512456400288, 7006396700157), (7006396700159, 7006396700160)]
private def V_n19r255 : PLift (RootOK F_n19r255 I_n19r255 = true) := ⟨by decide +kernel⟩
private def c_n19w386 : PLift ((go 2 F_n19r255 (pp F_n19r255) (ps F_n19r255) 361 0 I_n19r255 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n254 : Ext F_n19r255 361 0 2 :=
  (runD V_n19r255.down c_n19w386.down (by decide) (by decide))

private def F_n19r256 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (359, 4)]
private def I_n19r256 : List (ℕ × ℕ) := [(0, 1), (3, 1254324567806130), (1254324567806132, 1254324567806133), (1260971847702315, 1260971847702316), (1260971847702318, 2515296415508445), (2515296415508447, 2515296415508448)]
private def V_n19r256 : PLift (RootOK F_n19r256 I_n19r256 = true) := ⟨by decide +kernel⟩
private def c_n19w387 : PLift ((go 2 F_n19r256 (pp F_n19r256) (ps F_n19r256) 361 0 I_n19r256 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n255 : Ext F_n19r256 361 0 2 :=
  (runD V_n19r256.down c_n19w387.down (by decide) (by decide))

private def c_n19w388 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 361 367 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r257 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (367, 1)]
private def I_n19r257 : List (ℕ × ℕ) := [(0, 1), (3, 27710136), (27710138, 27710139), (27860805, 27860806), (27860808, 55570941), (55570943, 55570944)]
private def V_n19r257 : PLift (RootOK F_n19r257 I_n19r257 = true) := ⟨by decide +kernel⟩
private def c_n19w389 : PLift ((go 2 F_n19r257 (pp F_n19r257) (ps F_n19r257) 369 0 I_n19r257 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n256 : Ext F_n19r257 369 0 2 :=
  (runD V_n19r257.down c_n19w389.down (by decide) (by decide))

private def F_n19r258 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (367, 2)]
private def I_n19r258 : List (ℕ × ℕ) := [(0, 1), (3, 10169772018), (10169772020, 10169772021), (10224915435, 10224915436), (10224915438, 20394687453), (20394687455, 20394687456)]
private def V_n19r258 : PLift (RootOK F_n19r258 I_n19r258 = true) := ⟨by decide +kernel⟩
private def c_n19w390 : PLift ((go 2 F_n19r258 (pp F_n19r258) (ps F_n19r258) 369 0 I_n19r258 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n257 : Ext F_n19r258 369 0 2 :=
  (runD V_n19r258.down c_n19w390.down (by decide) (by decide))

private def F_n19r259 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (367, 3)]
private def I_n19r259 : List (ℕ × ℕ) := [(0, 1), (3, 3732306482712), (3732306482714, 3732306482715), (3752543964645, 3752543964646), (3752543964648, 7484850447357), (7484850447359, 7484850447360)]
private def V_n19r259 : PLift (RootOK F_n19r259 I_n19r259 = true) := ⟨by decide +kernel⟩
private def c_n19w391 : PLift ((go 2 F_n19r259 (pp F_n19r259) (ps F_n19r259) 369 0 I_n19r259 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n258 : Ext F_n19r259 369 0 2 :=
  (runD V_n19r259.down c_n19w391.down (by decide) (by decide))

private def F_n19r260 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (367, 4)]
private def I_n19r260 : List (ℕ × ℕ) := [(0, 1), (3, 1369756479307410), (1369756479307412, 1369756479307413), (1377183635024715, 1377183635024716), (1377183635024718, 2746940114332125), (2746940114332127, 2746940114332128)]
private def V_n19r260 : PLift (RootOK F_n19r260 I_n19r260 = true) := ⟨by decide +kernel⟩
private def c_n19w392 : PLift ((go 2 F_n19r260 (pp F_n19r260) (ps F_n19r260) 369 0 I_n19r260 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n259 : Ext F_n19r260 369 0 2 :=
  (runD V_n19r260.down c_n19w392.down (by decide) (by decide))

private def c_n19w393 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 369 373 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r261 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (373, 1)]
private def I_n19r261 : List (ℕ × ℕ) := [(0, 1), (3, 28160694), (28160696, 28160697), (28316295, 28316296), (28316298, 56476989), (56476991, 56476992)]
private def V_n19r261 : PLift (RootOK F_n19r261 I_n19r261 = true) := ⟨by decide +kernel⟩
private def c_n19w394 : PLift ((go 2 F_n19r261 (pp F_n19r261) (ps F_n19r261) 375 0 I_n19r261 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n260 : Ext F_n19r261 375 0 2 :=
  (runD V_n19r261.down c_n19w394.down (by decide) (by decide))

private def F_n19r262 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (373, 2)]
private def I_n19r262 : List (ℕ × ℕ) := [(0, 1), (3, 10504090986), (10504090988, 10504090989), (10561978035, 10561978036), (10561978038, 21066069021), (21066069023, 21066069024)]
private def V_n19r262 : PLift (RootOK F_n19r262 I_n19r262 = true) := ⟨by decide +kernel⟩
private def c_n19w395 : PLift ((go 2 F_n19r262 (pp F_n19r262) (ps F_n19r262) 375 0 I_n19r262 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n261 : Ext F_n19r262 375 0 2 :=
  (runD V_n19r262.down c_n19w395.down (by decide) (by decide))

private def F_n19r263 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (373, 3)]
private def I_n19r263 : List (ℕ × ℕ) := [(0, 1), (3, 3918026089902), (3918026089904, 3918026089905), (3939617807055, 3939617807056), (3939617807058, 7857643896957), (7857643896959, 7857643896960)]
private def V_n19r263 : PLift (RootOK F_n19r263 I_n19r263 = true) := ⟨by decide +kernel⟩
private def c_n19w396 : PLift ((go 2 F_n19r263 (pp F_n19r263) (ps F_n19r263) 375 0 I_n19r263 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n262 : Ext F_n19r263 375 0 2 :=
  (runD V_n19r263.down c_n19w396.down (by decide) (by decide))

private def F_n19r264 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (373, 4)]
private def I_n19r264 : List (ℕ × ℕ) := [(0, 1), (3, 1461423731685570), (1461423731685572, 1461423731685573), (1469477442031515, 1469477442031516), (1469477442031518, 2930901173717085), (2930901173717087, 2930901173717088)]
private def V_n19r264 : PLift (RootOK F_n19r264 I_n19r264 = true) := ⟨by decide +kernel⟩
private def c_n19w397 : PLift ((go 2 F_n19r264 (pp F_n19r264) (ps F_n19r264) 375 0 I_n19r264 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n263 : Ext F_n19r264 375 0 2 :=
  (runD V_n19r264.down c_n19w397.down (by decide) (by decide))

private def c_n19w398 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 375 379 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r265 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (379, 1)]
private def I_n19r265 : List (ℕ × ℕ) := [(0, 1), (3, 28611252), (28611254, 28611255), (28771785, 28771786), (28771788, 57383037), (57383039, 57383040)]
private def V_n19r265 : PLift (RootOK F_n19r265 I_n19r265 = true) := ⟨by decide +kernel⟩
private def c_n19w399 : PLift ((go 2 F_n19r265 (pp F_n19r265) (ps F_n19r265) 381 0 I_n19r265 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n264 : Ext F_n19r265 381 0 2 :=
  (runD V_n19r265.down c_n19w399.down (by decide) (by decide))

private def F_n19r266 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (379, 2)]
private def I_n19r266 : List (ℕ × ℕ) := [(0, 1), (3, 10843816650), (10843816652, 10843816653), (10904506515, 10904506516), (10904506518, 21748323165), (21748323167, 21748323168)]
private def V_n19r266 : PLift (RootOK F_n19r266 I_n19r266 = true) := ⟨by decide +kernel⟩
private def c_n19w400 : PLift ((go 2 F_n19r266 (pp F_n19r266) (ps F_n19r266) 381 0 I_n19r266 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n265 : Ext F_n19r266 381 0 2 :=
  (runD V_n19r266.down c_n19w400.down (by decide) (by decide))

private def F_n19r267 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (379, 3)]
private def I_n19r267 : List (ℕ × ℕ) := [(0, 1), (3, 4109806662492), (4109806662494, 4109806662495), (4132807969185, 4132807969186), (4132807969188, 8242614631677), (8242614631679, 8242614631680)]
private def V_n19r267 : PLift (RootOK F_n19r267 I_n19r267 = true) := ⟨by decide +kernel⟩
private def c_n19w401 : PLift ((go 2 F_n19r267 (pp F_n19r267) (ps F_n19r267) 381 0 I_n19r267 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n266 : Ext F_n19r267 381 0 2 :=
  (runD V_n19r267.down c_n19w401.down (by decide) (by decide))

private def F_n19r268 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (379, 4)]
private def I_n19r268 : List (ℕ × ℕ) := [(0, 1), (3, 1557616725236610), (1557616725236612, 1557616725236613), (1566334220321115, 1566334220321116), (1566334220321118, 3123950945557725), (3123950945557727, 3123950945557728)]
private def V_n19r268 : PLift (RootOK F_n19r268 I_n19r268 = true) := ⟨by decide +kernel⟩
private def c_n19w402 : PLift ((go 2 F_n19r268 (pp F_n19r268) (ps F_n19r268) 381 0 I_n19r268 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n267 : Ext F_n19r268 381 0 2 :=
  (runD V_n19r268.down c_n19w402.down (by decide) (by decide))

private def c_n19w403 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 381 383 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r269 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (383, 1)]
private def I_n19r269 : List (ℕ × ℕ) := [(0, 1), (3, 28911624), (28911626, 28911627), (29075445, 29075446), (29075448, 57987069), (57987071, 57987072)]
private def V_n19r269 : PLift (RootOK F_n19r269 I_n19r269 = true) := ⟨by decide +kernel⟩
private def c_n19w404 : PLift ((go 2 F_n19r269 (pp F_n19r269) (ps F_n19r269) 385 0 I_n19r269 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n268 : Ext F_n19r269 385 0 2 :=
  (runD V_n19r269.down c_n19w404.down (by decide) (by decide))

private def F_n19r270 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (383, 2)]
private def I_n19r270 : List (ℕ × ℕ) := [(0, 1), (3, 11073304146), (11073304148, 11073304149), (11135895435, 11135895436), (11135895438, 22209199581), (22209199583, 22209199584)]
private def V_n19r270 : PLift (RootOK F_n19r270 I_n19r270 = true) := ⟨by decide +kernel⟩
private def c_n19w405 : PLift ((go 2 F_n19r270 (pp F_n19r270) (ps F_n19r270) 385 0 I_n19r270 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n269 : Ext F_n19r270 385 0 2 :=
  (runD V_n19r270.down c_n19w405.down (by decide) (by decide))

private def F_n19r271 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (383, 3)]
private def I_n19r271 : List (ℕ × ℕ) := [(0, 1), (3, 4241075640072), (4241075640074, 4241075640075), (4265047951605, 4265047951606), (4265047951608, 8506123591677), (8506123591679, 8506123591680)]
private def V_n19r271 : PLift (RootOK F_n19r271 I_n19r271 = true) := ⟨by decide +kernel⟩
private def c_n19w406 : PLift ((go 2 F_n19r271 (pp F_n19r271) (ps F_n19r271) 385 0 I_n19r271 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n270 : Ext F_n19r271 385 0 2 :=
  (runD V_n19r271.down c_n19w406.down (by decide) (by decide))

private def F_n19r272 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (383, 4)]
private def I_n19r272 : List (ℕ × ℕ) := [(0, 1), (3, 1624331970299730), (1624331970299732, 1624331970299733), (1633513365464715, 1633513365464716), (1633513365464718, 3257845335764445), (3257845335764447, 3257845335764448)]
private def V_n19r272 : PLift (RootOK F_n19r272 I_n19r272 = true) := ⟨by decide +kernel⟩
private def c_n19w407 : PLift ((go 2 F_n19r272 (pp F_n19r272) (ps F_n19r272) 385 0 I_n19r272 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n271 : Ext F_n19r272 385 0 2 :=
  (runD V_n19r272.down c_n19w407.down (by decide) (by decide))

private def c_n19w408 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 385 389 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r273 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (389, 1)]
private def I_n19r273 : List (ℕ × ℕ) := [(0, 1), (3, 29362182), (29362184, 29362185), (29530935, 29530936), (29530938, 58893117), (58893119, 58893120)]
private def V_n19r273 : PLift (RootOK F_n19r273 I_n19r273 = true) := ⟨by decide +kernel⟩
private def c_n19w409 : PLift ((go 2 F_n19r273 (pp F_n19r273) (ps F_n19r273) 391 0 I_n19r273 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n272 : Ext F_n19r273 391 0 2 :=
  (runD V_n19r273.down c_n19w409.down (by decide) (by decide))

private def F_n19r274 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (389, 2)]
private def I_n19r274 : List (ℕ × ℕ) := [(0, 1), (3, 11422040970), (11422040972, 11422040973), (11487533715, 11487533716), (11487533718, 22909574685), (22909574687, 22909574688)]
private def V_n19r274 : PLift (RootOK F_n19r274 I_n19r274 = true) := ⟨by decide +kernel⟩
private def c_n19w410 : PLift ((go 2 F_n19r274 (pp F_n19r274) (ps F_n19r274) 391 0 I_n19r274 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n273 : Ext F_n19r274 391 0 2 :=
  (runD V_n19r274.down c_n19w410.down (by decide) (by decide))

private def F_n19r275 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (389, 3)]
private def I_n19r275 : List (ℕ × ℕ) := [(0, 1), (3, 4443174089502), (4443174089504, 4443174089505), (4468650615135, 4468650615136), (4468650615138, 8911824704637), (8911824704639, 8911824704640)]
private def V_n19r275 : PLift (RootOK F_n19r275 I_n19r275 = true) := ⟨by decide +kernel⟩
private def c_n19w411 : PLift ((go 2 F_n19r275 (pp F_n19r275) (ps F_n19r275) 391 0 I_n19r275 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n274 : Ext F_n19r275 391 0 2 :=
  (runD V_n19r275.down c_n19w411.down (by decide) (by decide))

private def F_n19r276 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (389, 4)]
private def I_n19r276 : List (ℕ × ℕ) := [(0, 1), (3, 1728394720968450), (1728394720968452, 1728394720968453), (1738305089287515, 1738305089287516), (1738305089287518, 3466699810255965), (3466699810255967, 3466699810255968)]
private def V_n19r276 : PLift (RootOK F_n19r276 I_n19r276 = true) := ⟨by decide +kernel⟩
private def c_n19w412 : PLift ((go 2 F_n19r276 (pp F_n19r276) (ps F_n19r276) 391 0 I_n19r276 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n275 : Ext F_n19r276 391 0 2 :=
  (runD V_n19r276.down c_n19w412.down (by decide) (by decide))

private def c_n19w413 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 391 397 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r277 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (397, 1)]
private def I_n19r277 : List (ℕ × ℕ) := [(0, 1), (3, 29962926), (29962928, 29962929), (30138255, 30138256), (30138258, 60101181), (60101183, 60101184)]
private def V_n19r277 : PLift (RootOK F_n19r277 I_n19r277 = true) := ⟨by decide +kernel⟩
private def c_n19w414 : PLift ((go 2 F_n19r277 (pp F_n19r277) (ps F_n19r277) 399 0 I_n19r277 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n276 : Ext F_n19r277 399 0 2 :=
  (runD V_n19r277.down c_n19w414.down (by decide) (by decide))

private def F_n19r278 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (397, 2)]
private def I_n19r278 : List (ℕ × ℕ) := [(0, 1), (3, 11895433818), (11895433820, 11895433821), (11964887235, 11964887236), (11964887238, 23860321053), (23860321055, 23860321056)]
private def V_n19r278 : PLift (RootOK F_n19r278 I_n19r278 = true) := ⟨by decide +kernel⟩
private def c_n19w415 : PLift ((go 2 F_n19r278 (pp F_n19r278) (ps F_n19r278) 399 0 I_n19r278 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n277 : Ext F_n19r278 399 0 2 :=
  (runD V_n19r278.down c_n19w415.down (by decide) (by decide))

private def F_n19r279 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (397, 3)]
private def I_n19r279 : List (ℕ × ℕ) := [(0, 1), (3, 4722487377942), (4722487377944, 4722487377945), (4750060232295, 4750060232296), (4750060232298, 9472547610237), (9472547610239, 9472547610240)]
private def V_n19r279 : PLift (RootOK F_n19r279 I_n19r279 = true) := ⟨by decide +kernel⟩
private def c_n19w416 : PLift ((go 2 F_n19r279 (pp F_n19r279) (ps F_n19r279) 399 0 I_n19r279 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n278 : Ext F_n19r279 399 0 2 :=
  (runD V_n19r279.down c_n19w416.down (by decide) (by decide))

private def F_n19r280 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (397, 4)]
private def I_n19r280 : List (ℕ × ℕ) := [(0, 1), (3, 1874827489195170), (1874827489195172, 1874827489195173), (1885773912221115, 1885773912221116), (1885773912221118, 3760601401416285), (3760601401416287, 3760601401416288)]
private def V_n19r280 : PLift (RootOK F_n19r280 I_n19r280 = true) := ⟨by decide +kernel⟩
private def c_n19w417 : PLift ((go 2 F_n19r280 (pp F_n19r280) (ps F_n19r280) 399 0 I_n19r280 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n279 : Ext F_n19r280 399 0 2 :=
  (runD V_n19r280.down c_n19w417.down (by decide) (by decide))

private def c_n19w418 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 399 401 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r281 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (401, 1)]
private def I_n19r281 : List (ℕ × ℕ) := [(0, 1), (3, 30263298), (30263300, 30263301), (30441915, 30441916), (30441918, 60705213), (60705215, 60705216)]
private def V_n19r281 : PLift (RootOK F_n19r281 I_n19r281 = true) := ⟨by decide +kernel⟩
private def c_n19w419 : PLift ((go 2 F_n19r281 (pp F_n19r281) (ps F_n19r281) 403 0 I_n19r281 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n280 : Ext F_n19r281 403 0 2 :=
  (runD V_n19r281.down c_n19w419.down (by decide) (by decide))

private def F_n19r282 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (401, 2)]
private def I_n19r282 : List (ℕ × ℕ) := [(0, 1), (3, 12135734706), (12135734708, 12135734709), (12207207915, 12207207916), (12207207918, 24342942621), (24342942623, 24342942624)]
private def V_n19r282 : PLift (RootOK F_n19r282 I_n19r282 = true) := ⟨by decide +kernel⟩
private def c_n19w420 : PLift ((go 2 F_n19r282 (pp F_n19r282) (ps F_n19r282) 403 0 I_n19r282 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n281 : Ext F_n19r282 403 0 2 :=
  (runD V_n19r282.down c_n19w420.down (by decide) (by decide))

private def F_n19r283 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (401, 3)]
private def I_n19r283 : List (ℕ × ℕ) := [(0, 1), (3, 4866429769314), (4866429769316, 4866429769317), (4895090373915, 4895090373916), (4895090373918, 9761520143229), (9761520143231, 9761520143232)]
private def V_n19r283 : PLift (RootOK F_n19r283 I_n19r283 = true) := ⟨by decide +kernel⟩
private def c_n19w421 : PLift ((go 2 F_n19r283 (pp F_n19r283) (ps F_n19r283) 403 0 I_n19r283 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n282 : Ext F_n19r283 403 0 2 :=
  (runD V_n19r283.down c_n19w421.down (by decide) (by decide))

private def F_n19r284 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (401, 4)]
private def I_n19r284 : List (ℕ × ℕ) := [(0, 1), (3, 1951438337647122), (1951438337647124, 1951438337647125), (1962931239939915, 1962931239939916), (1962931239939918, 3914369577587037), (3914369577587039, 3914369577587040)]
private def V_n19r284 : PLift (RootOK F_n19r284 I_n19r284 = true) := ⟨by decide +kernel⟩
private def c_n19w422 : PLift ((go 2 F_n19r284 (pp F_n19r284) (ps F_n19r284) 403 0 I_n19r284 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n283 : Ext F_n19r284 403 0 2 :=
  (runD V_n19r284.down c_n19w422.down (by decide) (by decide))

private def c_n19w423 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 403 409 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r285 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (409, 1)]
private def I_n19r285 : List (ℕ × ℕ) := [(0, 1), (3, 30864042), (30864044, 30864045), (31049235, 31049236), (31049238, 61913277), (61913279, 61913280)]
private def V_n19r285 : PLift (RootOK F_n19r285 I_n19r285 = true) := ⟨by decide +kernel⟩
private def c_n19w424 : PLift ((go 2 F_n19r285 (pp F_n19r285) (ps F_n19r285) 411 0 I_n19r285 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n284 : Ext F_n19r285 411 0 2 :=
  (runD V_n19r285.down c_n19w424.down (by decide) (by decide))

private def F_n19r286 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (409, 2)]
private def I_n19r286 : List (ℕ × ℕ) := [(0, 1), (3, 12623545410), (12623545412, 12623545413), (12699137115, 12699137116), (12699137118, 25322682525), (25322682527, 25322682528)]
private def V_n19r286 : PLift (RootOK F_n19r286 I_n19r286 = true) := ⟨by decide +kernel⟩
private def c_n19w425 : PLift ((go 2 F_n19r286 (pp F_n19r286) (ps F_n19r286) 411 0 I_n19r286 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n285 : Ext F_n19r286 411 0 2 :=
  (runD V_n19r286.down c_n19w425.down (by decide) (by decide))

private def F_n19r287 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (409, 3)]
private def I_n19r287 : List (ℕ × ℕ) := [(0, 1), (3, 5163030224922), (5163030224924, 5163030224925), (5193947080035, 5193947080036), (5193947080038, 10356977304957), (10356977304959, 10356977304960)]
private def V_n19r287 : PLift (RootOK F_n19r287 I_n19r287 = true) := ⟨by decide +kernel⟩
private def c_n19w426 : PLift ((go 2 F_n19r287 (pp F_n19r287) (ps F_n19r287) 411 0 I_n19r287 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n286 : Ext F_n19r287 411 0 2 :=
  (runD V_n19r287.down c_n19w426.down (by decide) (by decide))

private def F_n19r288 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (409, 4)]
private def I_n19r288 : List (ℕ × ℕ) := [(0, 1), (3, 2111679362145330), (2111679362145332, 2111679362145333), (2124324355734315, 2124324355734316), (2124324355734318, 4236003717879645), (4236003717879647, 4236003717879648)]
private def V_n19r288 : PLift (RootOK F_n19r288 I_n19r288 = true) := ⟨by decide +kernel⟩
private def c_n19w427 : PLift ((go 2 F_n19r288 (pp F_n19r288) (ps F_n19r288) 411 0 I_n19r288 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n287 : Ext F_n19r288 411 0 2 :=
  (runD V_n19r288.down c_n19w427.down (by decide) (by decide))

private def c_n19w428 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 411 419 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r289 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (419, 1)]
private def I_n19r289 : List (ℕ × ℕ) := [(0, 1), (3, 31614972), (31614974, 31614975), (31808385, 31808386), (31808388, 63423357), (63423359, 63423360)]
private def V_n19r289 : PLift (RootOK F_n19r289 I_n19r289 = true) := ⟨by decide +kernel⟩
private def c_n19w429 : PLift ((go 2 F_n19r289 (pp F_n19r289) (ps F_n19r289) 421 0 I_n19r289 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n288 : Ext F_n19r289 421 0 2 :=
  (runD V_n19r289.down c_n19w429.down (by decide) (by decide))

private def F_n19r290 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (419, 2)]
private def I_n19r290 : List (ℕ × ℕ) := [(0, 1), (3, 13246825530), (13246825532, 13246825533), (13327713315, 13327713316), (13327713318, 26574538845), (26574538847, 26574538848)]
private def V_n19r290 : PLift (RootOK F_n19r290 I_n19r290 = true) := ⟨by decide +kernel⟩
private def c_n19w430 : PLift ((go 2 F_n19r290 (pp F_n19r290) (ps F_n19r290) 421 0 I_n19r290 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n289 : Ext F_n19r290 421 0 2 :=
  (runD V_n19r290.down c_n19w430.down (by decide) (by decide))

private def F_n19r291 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (419, 3)]
private def I_n19r291 : List (ℕ × ℕ) := [(0, 1), (3, 5550420049332), (5550420049334, 5550420049335), (5584311878985, 5584311878986), (5584311878988, 11134731928317), (11134731928319, 11134731928320)]
private def V_n19r291 : PLift (RootOK F_n19r291 I_n19r291 = true) := ⟨by decide +kernel⟩
private def c_n19w431 : PLift ((go 2 F_n19r291 (pp F_n19r291) (ps F_n19r291) 421 0 I_n19r291 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n290 : Ext F_n19r291 421 0 2 :=
  (runD V_n19r291.down c_n19w431.down (by decide) (by decide))

private def F_n19r292 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (419, 4)]
private def I_n19r292 : List (ℕ × ℕ) := [(0, 1), (3, 2325626000822370), (2325626000822372, 2325626000822373), (2339826677294715, 2339826677294716), (2339826677294718, 4665452678117085), (4665452678117087, 4665452678117088)]
private def V_n19r292 : PLift (RootOK F_n19r292 I_n19r292 = true) := ⟨by decide +kernel⟩
private def c_n19w432 : PLift ((go 2 F_n19r292 (pp F_n19r292) (ps F_n19r292) 421 0 I_n19r292 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n291 : Ext F_n19r292 421 0 2 :=
  (runD V_n19r292.down c_n19w432.down (by decide) (by decide))

private def F_n19r293 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (421, 1)]
private def I_n19r293 : List (ℕ × ℕ) := [(0, 1), (3, 31765158), (31765160, 31765161), (31960215, 31960216), (31960218, 63725373), (63725375, 63725376)]
private def V_n19r293 : PLift (RootOK F_n19r293 I_n19r293 = true) := ⟨by decide +kernel⟩
private def c_n19w433 : PLift ((go 2 F_n19r293 (pp F_n19r293) (ps F_n19r293) 423 0 I_n19r293 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n292 : Ext F_n19r293 423 0 2 :=
  (runD V_n19r293.down c_n19w433.down (by decide) (by decide))

private def F_n19r294 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (421, 2)]
private def I_n19r294 : List (ℕ × ℕ) := [(0, 1), (3, 13373283786), (13373283788, 13373283789), (13455250515, 13455250516), (13455250518, 26828534301), (26828534303, 26828534304)]
private def V_n19r294 : PLift (RootOK F_n19r294 I_n19r294 = true) := ⟨by decide +kernel⟩
private def c_n19w434 : PLift ((go 2 F_n19r294 (pp F_n19r294) (ps F_n19r294) 423 0 I_n19r294 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n293 : Ext F_n19r294 423 0 2 :=
  (runD V_n19r294.down c_n19w434.down (by decide) (by decide))

private def F_n19r295 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (421, 3)]
private def I_n19r295 : List (ℕ × ℕ) := [(0, 1), (3, 5630152626174), (5630152626176, 5630152626177), (5664660466815, 5664660466816), (5664660466818, 11294813092989), (11294813092991, 11294813092992)]
private def V_n19r295 : PLift (RootOK F_n19r295 I_n19r295 = true) := ⟨by decide +kernel⟩
private def c_n19w435 : PLift ((go 2 F_n19r295 (pp F_n19r295) (ps F_n19r295) 423 0 I_n19r295 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n294 : Ext F_n19r295 423 0 2 :=
  (runD V_n19r295.down c_n19w435.down (by decide) (by decide))

private def F_n19r296 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (421, 4)]
private def I_n19r296 : List (ℕ × ℕ) := [(0, 1), (3, 2370294255771522), (2370294255771524, 2370294255771525), (2384822056529115, 2384822056529116), (2384822056529118, 4755116312300637), (4755116312300639, 4755116312300640)]
private def V_n19r296 : PLift (RootOK F_n19r296 I_n19r296 = true) := ⟨by decide +kernel⟩
private def c_n19w436 : PLift ((go 2 F_n19r296 (pp F_n19r296) (ps F_n19r296) 423 0 I_n19r296 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n295 : Ext F_n19r296 423 0 2 :=
  (runD V_n19r296.down c_n19w436.down (by decide) (by decide))

private def c_n19w437 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 423 431 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r297 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (431, 1)]
private def I_n19r297 : List (ℕ × ℕ) := [(0, 1), (3, 32516088), (32516090, 32516091), (32719365, 32719366), (32719368, 65235453), (65235455, 65235456)]
private def V_n19r297 : PLift (RootOK F_n19r297 I_n19r297 = true) := ⟨by decide +kernel⟩
private def c_n19w438 : PLift ((go 2 F_n19r297 (pp F_n19r297) (ps F_n19r297) 433 0 I_n19r297 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n296 : Ext F_n19r297 433 0 2 :=
  (runD V_n19r297.down c_n19w438.down (by decide) (by decide))

private def F_n19r298 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (431, 2)]
private def I_n19r298 : List (ℕ × ℕ) := [(0, 1), (3, 14014586226), (14014586228, 14014586229), (14102046315, 14102046316), (14102046318, 28116632541), (28116632543, 28116632544)]
private def V_n19r298 : PLift (RootOK F_n19r298 I_n19r298 = true) := ⟨by decide +kernel⟩
private def c_n19w439 : PLift ((go 2 F_n19r298 (pp F_n19r298) (ps F_n19r298) 433 0 I_n19r298 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n297 : Ext F_n19r298 433 0 2 :=
  (runD V_n19r298.down c_n19w439.down (by decide) (by decide))

private def F_n19r299 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (431, 3)]
private def I_n19r299 : List (ℕ × ℕ) := [(0, 1), (3, 6040286815704), (6040286815706, 6040286815707), (6077981961765, 6077981961766), (6077981961768, 12118268777469), (12118268777471, 12118268777472)]
private def V_n19r299 : PLift (RootOK F_n19r299 I_n19r299 = true) := ⟨by decide +kernel⟩
private def c_n19w440 : PLift ((go 2 F_n19r299 (pp F_n19r299) (ps F_n19r299) 433 0 I_n19r299 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n298 : Ext F_n19r299 433 0 2 :=
  (runD V_n19r299.down c_n19w440.down (by decide) (by decide))

private def F_n19r300 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (431, 4)]
private def I_n19r300 : List (ℕ × ℕ) := [(0, 1), (3, 2603363617720722), (2603363617720724, 2603363617720725), (2619610225520715, 2619610225520716), (2619610225520718, 5222973843241437), (5222973843241439, 5222973843241440)]
private def V_n19r300 : PLift (RootOK F_n19r300 I_n19r300 = true) := ⟨by decide +kernel⟩
private def c_n19w441 : PLift ((go 2 F_n19r300 (pp F_n19r300) (ps F_n19r300) 433 0 I_n19r300 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n299 : Ext F_n19r300 433 0 2 :=
  (runD V_n19r300.down c_n19w441.down (by decide) (by decide))

private def F_n19r301 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (433, 1)]
private def I_n19r301 : List (ℕ × ℕ) := [(0, 1), (3, 32666274), (32666276, 32666277), (32871195, 32871196), (32871198, 65537469), (65537471, 65537472)]
private def V_n19r301 : PLift (RootOK F_n19r301 I_n19r301 = true) := ⟨by decide +kernel⟩
private def c_n19w442 : PLift ((go 2 F_n19r301 (pp F_n19r301) (ps F_n19r301) 435 0 I_n19r301 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n300 : Ext F_n19r301 435 0 2 :=
  (runD V_n19r301.down c_n19w442.down (by decide) (by decide))

private def F_n19r302 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (433, 2)]
private def I_n19r302 : List (ℕ × ℕ) := [(0, 1), (3, 14144648946), (14144648948, 14144648949), (14233227435, 14233227436), (14233227438, 28377876381), (28377876383, 28377876384)]
private def V_n19r302 : PLift (RootOK F_n19r302 I_n19r302 = true) := ⟨by decide +kernel⟩
private def c_n19w443 : PLift ((go 2 F_n19r302 (pp F_n19r302) (ps F_n19r302) 435 0 I_n19r302 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n301 : Ext F_n19r302 435 0 2 :=
  (runD V_n19r302.down c_n19w443.down (by decide) (by decide))

private def F_n19r303 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (433, 3)]
private def I_n19r303 : List (ℕ × ℕ) := [(0, 1), (3, 6124633145922), (6124633145924, 6124633145925), (6162987479355, 6162987479356), (6162987479358, 12287620625277), (12287620625279, 12287620625280)]
private def V_n19r303 : PLift (RootOK F_n19r303 I_n19r303 = true) := ⟨by decide +kernel⟩
private def c_n19w444 : PLift ((go 2 F_n19r303 (pp F_n19r303) (ps F_n19r303) 435 0 I_n19r303 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n302 : Ext F_n19r303 435 0 2 :=
  (runD V_n19r303.down c_n19w444.down (by decide) (by decide))

private def F_n19r304 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (433, 4)]
private def I_n19r304 : List (ℕ × ℕ) := [(0, 1), (3, 2651966152336530), (2651966152336532, 2651966152336533), (2668573578560715, 2668573578560716), (2668573578560718, 5320539730897245), (5320539730897247, 5320539730897248)]
private def V_n19r304 : PLift (RootOK F_n19r304 I_n19r304 = true) := ⟨by decide +kernel⟩
private def c_n19w445 : PLift ((go 2 F_n19r304 (pp F_n19r304) (ps F_n19r304) 435 0 I_n19r304 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n303 : Ext F_n19r304 435 0 2 :=
  (runD V_n19r304.down c_n19w445.down (by decide) (by decide))

private def c_n19w446 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 435 439 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r305 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (439, 1)]
private def I_n19r305 : List (ℕ × ℕ) := [(0, 1), (3, 33116832), (33116834, 33116835), (33326685, 33326686), (33326688, 66443517), (66443519, 66443520)]
private def V_n19r305 : PLift (RootOK F_n19r305 I_n19r305 = true) := ⟨by decide +kernel⟩
private def c_n19w447 : PLift ((go 2 F_n19r305 (pp F_n19r305) (ps F_n19r305) 441 0 I_n19r305 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n304 : Ext F_n19r305 441 0 2 :=
  (runD V_n19r305.down c_n19w447.down (by decide) (by decide))

private def F_n19r306 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (439, 2)]
private def I_n19r306 : List (ℕ × ℕ) := [(0, 1), (3, 14538441570), (14538441572, 14538441573), (14630414715, 14630414716), (14630414718, 29168856285), (29168856287, 29168856288)]
private def V_n19r306 : PLift (RootOK F_n19r306 I_n19r306 = true) := ⟨by decide +kernel⟩
private def c_n19w448 : PLift ((go 2 F_n19r306 (pp F_n19r306) (ps F_n19r306) 441 0 I_n19r306 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n305 : Ext F_n19r306 441 0 2 :=
  (runD V_n19r306.down c_n19w448.down (by decide) (by decide))

private def F_n19r307 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (439, 3)]
private def I_n19r307 : List (ℕ × ℕ) := [(0, 1), (3, 6382376001552), (6382376001554, 6382376001555), (6422752059885, 6422752059886), (6422752059888, 12805128061437), (12805128061439, 12805128061440)]
private def V_n19r307 : PLift (RootOK F_n19r307 I_n19r307 = true) := ⟨by decide +kernel⟩
private def c_n19w449 : PLift ((go 2 F_n19r307 (pp F_n19r307) (ps F_n19r307) 441 0 I_n19r307 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n306 : Ext F_n19r307 441 0 2 :=
  (runD V_n19r307.down c_n19w449.down (by decide) (by decide))

private def F_n19r308 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (439, 4)]
private def I_n19r308 : List (ℕ × ℕ) := [(0, 1), (3, 2801863064833650), (2801863064833652, 2801863064833653), (2819588154289515, 2819588154289516), (2819588154289518, 5621451219123165), (5621451219123167, 5621451219123168)]
private def V_n19r308 : PLift (RootOK F_n19r308 I_n19r308 = true) := ⟨by decide +kernel⟩
private def c_n19w450 : PLift ((go 2 F_n19r308 (pp F_n19r308) (ps F_n19r308) 441 0 I_n19r308 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n307 : Ext F_n19r308 441 0 2 :=
  (runD V_n19r308.down c_n19w450.down (by decide) (by decide))

private def c_n19w451 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 441 443 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r309 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (443, 1)]
private def I_n19r309 : List (ℕ × ℕ) := [(0, 1), (3, 33417204), (33417206, 33417207), (33630345, 33630346), (33630348, 67047549), (67047551, 67047552)]
private def V_n19r309 : PLift (RootOK F_n19r309 I_n19r309 = true) := ⟨by decide +kernel⟩
private def c_n19w452 : PLift ((go 2 F_n19r309 (pp F_n19r309) (ps F_n19r309) 445 0 I_n19r309 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n308 : Ext F_n19r309 445 0 2 :=
  (runD V_n19r309.down c_n19w452.down (by decide) (by decide))

private def F_n19r310 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (443, 2)]
private def I_n19r310 : List (ℕ × ℕ) := [(0, 1), (3, 14803973706), (14803973708, 14803973709), (14898242835, 14898242836), (14898242838, 29702216541), (29702216543, 29702216544)]
private def V_n19r310 : PLift (RootOK F_n19r310 I_n19r310 = true) := ⟨by decide +kernel⟩
private def c_n19w453 : PLift ((go 2 F_n19r310 (pp F_n19r310) (ps F_n19r310) 445 0 I_n19r310 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n309 : Ext F_n19r310 445 0 2 :=
  (runD V_n19r310.down c_n19w453.down (by decide) (by decide))

private def F_n19r311 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (443, 3)]
private def I_n19r311 : List (ℕ × ℕ) := [(0, 1), (3, 6558160504092), (6558160504094, 6558160504095), (6599921575905, 6599921575906), (6599921575908, 13158082079997), (13158082079999, 13158082080000)]
private def V_n19r311 : PLift (RootOK F_n19r311 I_n19r311 = true) := ⟨by decide +kernel⟩
private def c_n19w454 : PLift ((go 2 F_n19r311 (pp F_n19r311) (ps F_n19r311) 445 0 I_n19r311 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n310 : Ext F_n19r311 445 0 2 :=
  (runD V_n19r311.down c_n19w454.down (by decide) (by decide))

private def F_n19r312 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (443, 4)]
private def I_n19r312 : List (ℕ × ℕ) := [(0, 1), (3, 2905265103465090), (2905265103465092, 2905265103465093), (2923765258125915, 2923765258125916), (2923765258125918, 5829030361591005), (5829030361591007, 5829030361591008)]
private def V_n19r312 : PLift (RootOK F_n19r312 I_n19r312 = true) := ⟨by decide +kernel⟩
private def c_n19w455 : PLift ((go 2 F_n19r312 (pp F_n19r312) (ps F_n19r312) 445 0 I_n19r312 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n311 : Ext F_n19r312 445 0 2 :=
  (runD V_n19r312.down c_n19w455.down (by decide) (by decide))

private def c_n19w456 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 445 449 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def F_n19r313 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (449, 1)]
private def I_n19r313 : List (ℕ × ℕ) := [(0, 1), (3, 33867762), (33867764, 33867765), (34085835, 34085836), (34085838, 67953597), (67953599, 67953600)]
private def V_n19r313 : PLift (RootOK F_n19r313 I_n19r313 = true) := ⟨by decide +kernel⟩
private def c_n19w457 : PLift ((go 2 F_n19r313 (pp F_n19r313) (ps F_n19r313) 451 0 I_n19r313 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n312 : Ext F_n19r313 451 0 2 :=
  (runD V_n19r313.down c_n19w457.down (by decide) (by decide))

private def F_n19r314 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (449, 2)]
private def I_n19r314 : List (ℕ × ℕ) := [(0, 1), (3, 15206777490), (15206777492, 15206777493), (15304539915, 15304539916), (15304539918, 30511317405), (30511317407, 30511317408)]
private def V_n19r314 : PLift (RootOK F_n19r314 I_n19r314 = true) := ⟨by decide +kernel⟩
private def c_n19w458 : PLift ((go 2 F_n19r314 (pp F_n19r314) (ps F_n19r314) 451 0 I_n19r314 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n313 : Ext F_n19r314 451 0 2 :=
  (runD V_n19r314.down c_n19w458.down (by decide) (by decide))

private def F_n19r315 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (449, 3)]
private def I_n19r315 : List (ℕ × ℕ) := [(0, 1), (3, 6827843245362), (6827843245364, 6827843245365), (6871738421835, 6871738421836), (6871738421838, 13699581667197), (13699581667199, 13699581667200)]
private def V_n19r315 : PLift (RootOK F_n19r315 I_n19r315 = true) := ⟨by decide +kernel⟩
private def c_n19w459 : PLift ((go 2 F_n19r315 (pp F_n19r315) (ps F_n19r315) 451 0 I_n19r315 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n314 : Ext F_n19r315 451 0 2 :=
  (runD V_n19r315.down c_n19w459.down (by decide) (by decide))

private def F_n19r316 : List (ℕ × ℕ) := [(3, 2), (5, 1), (7, 1), (241, 1), (449, 4)]
private def I_n19r316 : List (ℕ × ℕ) := [(0, 1), (3, 3065701617319890), (3065701617319892, 3065701617319893), (3085410551403915, 3085410551403916), (3085410551403918, 6151112168723805), (6151112168723807, 6151112168723808)]
private def V_n19r316 : PLift (RootOK F_n19r316 I_n19r316 = true) := ⟨by decide +kernel⟩
private def c_n19w460 : PLift ((go 2 F_n19r316 (pp F_n19r316) (ps F_n19r316) 451 0 I_n19r316 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n315 : Ext F_n19r316 451 0 2 :=
  (runD V_n19r316.down c_n19w460.down (by decide) (by decide))

private def c_n19w461 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 451 461 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w462 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 461 463 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w463 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 463 467 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w464 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 467 479 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w465 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 479 487 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w466 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 487 499 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w467 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 499 509 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private def c_n19w468 : PLift ((go 3 F_n19r180 (pp F_n19r180) (ps F_n19r180) 509 0 I_n19r180 []).isSome = true) := ⟨by decide +kernel⟩
private lemma n19n316 : Ext F_n19r180 243 0 3 :=
  (ext_split (ext_split (ext_split (ext_split (ext_split (ext_split (runD V_n19r180.down c_n19w297.down (by decide) (by decide)) (ext_peel (p := 251) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n180, n19n181, n19n182, n19n183]) (by decide))) (ext_split (runD V_n19r180.down c_n19w302.down (by decide) (by decide)) (ext_peel (p := 257) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n184, n19n185, n19n186, n19n187]) (by decide)))) (ext_split (ext_split (runD V_n19r180.down c_n19w307.down (by decide) (by decide)) (ext_peel (p := 263) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n188, n19n189, n19n190, n19n191]) (by decide))) (ext_split (runD V_n19r180.down c_n19w312.down (by decide) (by decide)) (ext_peel (p := 269) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n192, n19n193, n19n194, n19n195]) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 271) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n196, n19n197, n19n198, n19n199]) (by decide)) (runD V_n19r180.down c_n19w321.down (by decide) (by decide))) (ext_split (ext_peel (p := 277) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n200, n19n201, n19n202, n19n203]) (by decide)) (runD V_n19r180.down c_n19w326.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 281) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n204, n19n205, n19n206, n19n207]) (by decide)) (ext_peel (p := 283) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n208, n19n209, n19n210, n19n211]) (by decide))) (ext_split (runD V_n19r180.down c_n19w335.down (by decide) (by decide)) (ext_split (ext_peel (p := 293) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n212, n19n213, n19n214, n19n215]) (by decide)) (runD V_n19r180.down c_n19w340.down (by decide) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 307) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n216, n19n217, n19n218, n19n219]) (by decide)) (runD V_n19r180.down c_n19w345.down (by decide) (by decide))) (ext_split (ext_peel (p := 311) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n220, n19n221, n19n222, n19n223]) (by decide)) (ext_peel (p := 313) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n224, n19n225, n19n226, n19n227]) (by decide)))) (ext_split (ext_split (runD V_n19r180.down c_n19w354.down (by decide) (by decide)) (ext_peel (p := 317) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n228, n19n229, n19n230, n19n231]) (by decide))) (ext_split (runD V_n19r180.down c_n19w359.down (by decide) (by decide)) (ext_split (ext_peel (p := 331) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n232, n19n233, n19n234, n19n235]) (by decide)) (runD V_n19r180.down c_n19w364.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 337) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n236, n19n237, n19n238, n19n239]) (by decide)) (runD V_n19r180.down c_n19w369.down (by decide) (by decide))) (ext_split (ext_peel (p := 347) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n240, n19n241, n19n242, n19n243]) (by decide)) (ext_peel (p := 349) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n244, n19n245, n19n246, n19n247]) (by decide)))) (ext_split (ext_split (runD V_n19r180.down c_n19w378.down (by decide) (by decide)) (ext_peel (p := 353) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n248, n19n249, n19n250, n19n251]) (by decide))) (ext_split (runD V_n19r180.down c_n19w383.down (by decide) (by decide)) (ext_split (ext_peel (p := 359) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n252, n19n253, n19n254, n19n255]) (by decide)) (runD V_n19r180.down c_n19w388.down (by decide) (by decide)))))))) (ext_split (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 367) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n256, n19n257, n19n258, n19n259]) (by decide)) (runD V_n19r180.down c_n19w393.down (by decide) (by decide))) (ext_split (ext_peel (p := 373) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n260, n19n261, n19n262, n19n263]) (by decide)) (runD V_n19r180.down c_n19w398.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 379) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n264, n19n265, n19n266, n19n267]) (by decide)) (runD V_n19r180.down c_n19w403.down (by decide) (by decide))) (ext_split (ext_peel (p := 383) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n268, n19n269, n19n270, n19n271]) (by decide)) (runD V_n19r180.down c_n19w408.down (by decide) (by decide))))) (ext_split (ext_split (ext_split (ext_peel (p := 389) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n272, n19n273, n19n274, n19n275]) (by decide)) (runD V_n19r180.down c_n19w413.down (by decide) (by decide))) (ext_split (ext_peel (p := 397) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n276, n19n277, n19n278, n19n279]) (by decide)) (runD V_n19r180.down c_n19w418.down (by decide) (by decide)))) (ext_split (ext_split (ext_peel (p := 401) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n280, n19n281, n19n282, n19n283]) (by decide)) (runD V_n19r180.down c_n19w423.down (by decide) (by decide))) (ext_split (ext_peel (p := 409) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n284, n19n285, n19n286, n19n287]) (by decide)) (ext_split (runD V_n19r180.down c_n19w428.down (by decide) (by decide)) (ext_peel (p := 419) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n288, n19n289, n19n290, n19n291]) (by decide))))))) (ext_split (ext_split (ext_split (ext_split (ext_peel (p := 421) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n292, n19n293, n19n294, n19n295]) (by decide)) (runD V_n19r180.down c_n19w437.down (by decide) (by decide))) (ext_split (ext_peel (p := 431) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n296, n19n297, n19n298, n19n299]) (by decide)) (ext_peel (p := 433) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n300, n19n301, n19n302, n19n303]) (by decide)))) (ext_split (ext_split (runD V_n19r180.down c_n19w446.down (by decide) (by decide)) (ext_peel (p := 439) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n304, n19n305, n19n306, n19n307]) (by decide))) (ext_split (runD V_n19r180.down c_n19w451.down (by decide) (by decide)) (ext_split (ext_peel (p := 443) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n308, n19n309, n19n310, n19n311]) (by decide)) (runD V_n19r180.down c_n19w456.down (by decide) (by decide)))))) (ext_split (ext_split (ext_split (ext_peel (p := 449) (E := 4) (by norm_num) (by decide) (ext_empty (by norm_num)) (ext_empty (by norm_num)) (fun e he0 heE => by interval_cases e; exacts [n19n312, n19n313, n19n314, n19n315]) (by decide)) (runD V_n19r180.down c_n19w461.down (by decide) (by decide))) (ext_split (runD V_n19r180.down c_n19w462.down (by decide) (by decide)) (runD V_n19r180.down c_n19w463.down (by decide) (by decide)))) (ext_split (ext_split (runD V_n19r180.down c_n19w464.down (by decide) (by decide)) (runD V_n19r180.down c_n19w465.down (by decide) (by decide))) (ext_split (runD V_n19r180.down c_n19w466.down (by decide) (by decide)) (ext_split (runD V_n19r180.down c_n19w467.down (by decide) (by decide)) (runD V_n19r180.down c_n19w468.down (by decide) (by decide)))))))))

private lemma k_0 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (227, 2, false)] 229 0 3 (10 ^ 21) :=
  linkI (p := 227) (a := 2) (ex := false) (fun e hae _ => ext_from (E := 4) (by norm_num) (by decide) (fun e h1 h2 => by interval_cases e; exacts [n19n117, n19n178, n19n179]) e hae)

private lemma k_1 : ClosesW [(3, 2, true), (5, 1, true), (7, 1, true), (241, 1, true)] 243 0 3 (10 ^ 21) :=
  linkI (p := 241) (a := 1) (ex := true) (fun e _ hex => by obtain rfl := hex rfl; exact n19n316)

end Erdos470S173Ln19

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H1_R1_H4_R1.H2]
  exact ⟨Erdos470S173Ln19.k_0, Erdos470S173Ln19.k_1⟩

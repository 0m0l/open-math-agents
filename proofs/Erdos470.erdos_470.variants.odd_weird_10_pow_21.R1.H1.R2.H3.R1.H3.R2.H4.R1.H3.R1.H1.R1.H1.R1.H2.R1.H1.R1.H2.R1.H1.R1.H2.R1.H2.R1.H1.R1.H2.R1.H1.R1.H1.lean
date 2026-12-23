import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
-- Credit: @KOTATOYADA
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.lean
-- Reusing divisor sum, interval and complement lemmas from the cited proof
-- and bdolan02 (PRs 235310 and 235023). The residue lift below permits repeated primes.
namespace Pair41
private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT : ℕ := 10 ^ 21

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

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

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

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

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



private def seed : List ℕ :=
  [29601, 9867, 8073, 6831, 3861, 3289, 2691, 2277, 1287, 897, 759, 621, 429, 351, 299, 297, 253, 207, 143, 117, 99, 69, 39, 33, 27, 23, 13, 11, 9, 3, 1]

private def small (p : ℕ) : List ℕ :=
  [143, 117, 99, 69, 39, 33, 27, 23, 13, 11, 9, 3, 1].filter (fun d => d%p != 0)

private def Good (n : ℕ) : Prop :=
  88803 ∣ n ∧ 88803 ≤ n ∧
  ∀ t : ℕ, 36 ≤ t → 2*t ≤ n → ∃ S ⊆ n.properDivisors, ∑ x ∈ S, x = t

private theorem start : Good 88803 := by
  have cert : nodupBool seed = true ∧
      (∀ d ∈ seed, d ∣ 88803 ∧ d < 88803) ∧
      (subsetSumIvs seed).any (fun iv => decide (iv.1 ≤ 36 ∧ 44401 ≤ iv.2)) = true := by
    decide +kernel
  obtain ⟨iv,hi,b⟩ := List.any_eq_true.mp cert.2.2
  simp only [decide_eq_true_eq] at b
  refine ⟨dvd_refl _,le_rfl,?_⟩
  intro t ht hu
  obtain ⟨S,hS,e⟩ := validIvs_subsetSumIvs seed (nodup_of_nodupBool cert.1) iv hi t
    (by omega) (by omega)
  exact ⟨S, fun d hd => Nat.mem_properDivisors.mpr (cert.2.1 d (List.mem_toFinset.mp (hS hd))), e⟩

private def residueTest (p : ℕ) : Bool :=
  let xs := small p
  let ivs := subsetSumIvs xs
  nodupBool xs && xs.all (fun d => decide (88803 % d = 0 ∧ d < 88803 ∧ d%p ≠ 0)) &&
  (List.range p).all fun r => (List.range 6).any fun k =>
    ivs.any fun iv => decide (iv.1 ≤ r + p*k ∧ r + p*k ≤ iv.2)

set_option maxHeartbeats 6000000 in
private theorem residues : (List.range 193).all (fun p => decide (p < 2) || residueTest p) = true := by
  decide +kernel

private theorem remSet {p r : ℕ} (hp : 2 ≤ p) (hu : p < 193) (hr : r < p) :
    ∃ k < 6, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 88803 ∧ d < 88803 ∧ ¬ p ∣ d) ∧
      ∑ d ∈ S, d = r+p*k := by
  have h := List.all_eq_true.mp residues p (List.mem_range.mpr hu)
  simp only [residueTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨nd,ok⟩,all⟩ := h.resolve_left (by omega)
  obtain ⟨k,hk,hk'⟩ := List.any_eq_true.mp (List.all_eq_true.mp all r (List.mem_range.mpr hr))
  obtain ⟨iv,hiv,he⟩ := List.any_eq_true.mp hk'
  simp only [decide_eq_true_eq] at he
  obtain ⟨S,hs,e⟩ := validIvs_subsetSumIvs _ (nodup_of_nodupBool nd) iv hiv _ he.1 he.2
  refine ⟨k,List.mem_range.mp hk,S,?_,e⟩
  intro d hd
  have h' := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp (hs hd)))
  exact ⟨Nat.dvd_of_mod_eq_zero h'.1,h'.2.1, fun x => h'.2.2 (Nat.mod_eq_zero_of_dvd x)⟩

private def Res (m p : ℕ) :=
  ∀ r < p, ∃ k < 6, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ m ∧ d < m ∧ ¬ p ∣ d) ∧
    ∑ d ∈ S, d = r+p*k

private theorem liftOne {n p m : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : 84*p ≤ n)
    (hm : m ∣ n) (hmn : m ≤ n) (res : Res m p) :
    Good (n*p) := by
  have hn := h.2.1
  have le : n ≤ n*p := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨dvd_mul_of_dvd_left h.1 _,hn.trans le,?_⟩
  intro t ht ht'
  by_cases low : 2*t ≤ n
  · obtain ⟨S,hS,e⟩ := h.2.2 t ht low
    refine ⟨S,?_,e⟩
    intro d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hS hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le le⟩
  obtain ⟨k,hk,S,hS,e⟩ := res _ (Nat.mod_lt t (by omega : 0 < p))
  have large : 42 ≤ t / p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
  let q := t/p-k
  have eq : t%p + p*k + q*p = t := by
    rw [mul_comm q,add_assoc,← mul_add,show k+q=t/p by unfold q; omega]
    exact Nat.mod_add_div t p
  have b : 2*q ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
    rw [mul_assoc]; omega
  obtain ⟨T,hT,htq⟩ := h.2.2 q (by unfold q; omega) b
  let U := T.image (· * p)
  have disj : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro d hd hU
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hU
    exact (hS _ hd).2.2 (dvd_mul_left _ _)
  refine ⟨S ∪ U,?_,?_⟩
  · intro d hd
    rw [Nat.mem_properDivisors]
    rcases Finset.mem_union.mp hd with hs | hu'
    · exact ⟨(hS d hs).1.trans (dvd_mul_of_dvd_left hm _), (hS d hs).2.1.trans_le (hmn.trans le)⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hT hx)
      exact ⟨mul_dvd_mul_right dv _,Nat.mul_lt_mul_of_pos_right lt (by omega)⟩
  · rw [Finset.sum_union disj,e]
    unfold U
    rw [Finset.sum_image (fun x _ y _ eq' => Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) eq'),
      ← Finset.sum_mul,htq]
    exact eq


private theorem liftMany {n p m : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : 84*p ≤ n)
    (hm : m ∣ n) (hmn : m ≤ n) (res : Res m p) (e : ℕ) : Good (n*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    have nn : n ≤ n*p^e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [pow_succ,← mul_assoc]
    exact liftOne ih hp (hu.trans nn) (dvd_mul_of_dvd_left hm _) (hmn.trans nn) res

private theorem liftPow {n p : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : p < 193) (e : ℕ) :
    Good (n*p^e) := by
  have hn := h.2.1
  exact liftMany h hp (by omega) h.1 hn (fun _ hr => remSet hp hu hr) e

/-- For the unrestricted last prime, use the prefix itself for the small remainders. -/
private theorem lastLift {m v : ℕ} (g : Good m) (room : 84*v ≤ m)
    (hv : 43 ≤ v) (nd : ¬ v ∣ m) (j : ℕ) : Good (m*v^j) := by
  apply liftMany g (by omega) room (dvd_refl m) le_rfl _ j
  intro r hr
  obtain ⟨S,hS,e⟩ := g.2.2 (r+v) (by omega) (by omega)
  refine ⟨1,by decide,S,?_,by simpa using e⟩
  intro d hd
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hS hd)
  exact ⟨dv,lt,fun h => nd (h.trans dv)⟩


private def Ratio (s n u v : ℕ) : Prop := s*v ≤ n*u

private theorem joinRatio {s n u v a b c d : ℕ} (x : Ratio s n u v) (y : Ratio a b c d) :
    Ratio (s*a) (n*b) (u*c) (v*d) := by
  unfold Ratio at *
  simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul x y

private theorem singleRatio {p b : ℕ} (hb : 2 ≤ b) (hp : b ≤ p) (e : ℕ) :
    Ratio (sigmaPE p e) (p^e) b (b-1) :=
  (sigmaPE_mul_sub_lt_of_le hb hp e).le

private def num (xs : List (ℕ × ℕ)) := (xs.map fun x => x.1^x.2).prod
private def sig (xs : List (ℕ × ℕ)) := (xs.map fun x => sigmaPE x.1 x.2).prod
private def bases (xs : List (ℕ × ℕ)) := xs.map Prod.fst
private def den (l : List ℕ) := (l.map fun p => p-1).prod
private def legal (xs : List (ℕ × ℕ)) := ∀ x ∈ xs, 2 ≤ x.1 ∧ 1 ≤ x.2

private theorem bounds (xs : List (ℕ × ℕ)) (h : legal xs) :
    (bases xs).prod ≤ num xs ∧ 0 < den (bases xs) ∧ 0 < (bases xs).prod ∧
    Ratio (sig xs) (num xs) (bases xs).prod (den (bases xs)) := by
  induction xs with
  | nil => simp [num,bases,sig,den,Ratio]
  | cons x xs ih =>
    obtain ⟨hp,he⟩ := h x (List.mem_cons_self ..)
    obtain ⟨u,v,w,z⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨Nat.mul_le_mul (Nat.le_self_pow (by omega) _) u,
      Nat.mul_pos (by omega : 0 < x.1-1) v, Nat.mul_pos (by omega : 0 < x.1) w,
      joinRatio (singleRatio hp le_rfl x.2) z⟩

private def scan (p cost : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | i+1,a => if LIMIT ≤ cost*p^a then true else f a && scan p cost f i (a+1)

private theorem scan_ok {p cost e : ℕ} (hp : 2 ≤ p) (h : cost*p^e < LIMIT)
    (f : ℕ → Bool) (i a : ℕ) (ha : a ≤ e) (hi : e < a+i)
    (ok : scan p cost f i a = true) : f e = true := by
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    have hs : cost*p^a < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ha)) h
    rw [scan,if_neg (not_le.mpr hs),Bool.and_eq_true] at ok
    by_cases hx : a=e
    · exact hx ▸ ok.1
    exact ih (a+1) (by omega) (by omega) ok.2


private theorem expBound {n v j : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (h : n*v^j < LIMIT) :
    j < 1+70 := by
  by_contra! hb
  have bd := calc
    LIMIT ≤ 2^71 := by decide
    _ ≤ v^71 := Nat.pow_le_pow_left hv _
    _ ≤ v^j := Nat.pow_le_pow_right (by omega) hb
    _ ≤ n*v^j := Nat.le_mul_of_pos_left _ hn
  exact (not_lt_of_ge bd) h

/-- When d = 2n - s is positive, every last prime v except floor(s/d)+1 can
be handled at all exponents just by comparing s with d*v and d*(v-1). -/
private def endTest (n s : ℕ) : Bool :=
  if 2*n ≤ s then decide (36 ≤ s) else
  let d := 2*n-s
  let q := s/d
  decide (36 + d*q ≤ s) &&
    scan (q+1) n (fun e => decide (s*sigmaPE (q+1) e ≤ 2*(n*(q+1)^e) ∨
      2*(n*(q+1)^e)+36 ≤ s*sigmaPE (q+1) e)) 70 1

private theorem surplus {v j n s : ℕ} (hv : 2 ≤ v) (hj : 1 ≤ j)
    (slack : 36 + (2*n-s)*v ≤ s) :
    2*(n*v^j)+36 ≤ s*sigmaPE v j := by
  cases j with
  | zero => omega
  | succ e =>
    have h1 := Nat.mul_le_mul_right (v^e) slack
    have h2 := Nat.mul_le_mul_left s (sigmaPE_ge_pow v e)
    have h3 := Nat.mul_le_mul_right (v^(e+1)) (show 2*n ≤ s + (2*n-s) by omega)
    have h4 : 36 ≤ 36 * v^e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [sigmaPE,pow_succ']
    rw [pow_succ'] at h3
    nlinarith only [h1,h2,h3,h4]

private theorem endTest_ok {n s v j : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (hj : 1 ≤ j)
    (hu : n*v^j < LIMIT) (ha : 2*(n*v^j) < s*sigmaPE v j)
    (ok : endTest n s = true) :
    2*(n*v^j)+36 ≤ s*sigmaPE v j := by
  unfold endTest at ok
  split at ok
  · have hb := of_decide_eq_true ok
    apply surplus hv hj
    rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    omega
  · rename_i hs
    let d := 2*n-s
    let q := s/d
    have hd : 0 < d := by unfold d; omega
    have eqd : 2*n = s+d := by unfold d; omega
    simp only [Bool.and_eq_true] at ok
    obtain ⟨hsmall,hscan⟩ := ok
    have small : 36+d*q ≤ s := of_decide_eq_true hsmall
    by_cases le : v ≤ q
    · apply surplus hv hj
      change 36 + d*v ≤ s
      have := Nat.mul_le_mul_left d le
      omega
    by_cases eq : v = q+1
    · subst v
      have hh := of_decide_eq_true (scan_ok hv hu _ 70 1 hj (expBound hn hv hu) hscan)
      exact hh.resolve_left (not_le.mpr ha)
    have hq : s / d < v-1 := by change q < v-1; omega
    have hlt : s < (v-1)*d := (Nat.div_lt_iff_lt_mul hd).mp hq
    have rat : Ratio s (2*n) (v-1) v := by
      unfold Ratio
      rw [eqd]
      have aux : s*v = s*(v-1)+s := by
        rw [← Nat.mul_succ, show (v-1).succ = v by omega]
      rw [aux,add_mul,mul_comm d]
      omega
    have bad := joinRatio rat (singleRatio hv le_rfl j)
    unfold Ratio at bad
    rw [mul_comm (v-1),mul_assoc 2] at bad
    exact False.elim ((not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right ha
      (Nat.mul_pos (by omega : 0 < v) (by omega : 0 < v-1))))

private def checkExps (b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],n,s => endTest n s
  | p::ps,n,s =>
    if s % 11 = 0 ∨ s % 13 = 0 then true else
    if s * ((p::ps).prod*b) ≤ 2*n * (den (p::ps)*(b-1)) then true else
    scan p (n*(ps.prod*b)) (fun e => checkExps b ps (n*p^e) (s*sigmaPE p e)) 70 1

private theorem checkExps_ok {b v j : ℕ} (hb : 2 ≤ b) (hv : b ≤ v) (hj : 1 ≤ j)
    (xs : List (ℕ × ℕ)) (h : legal xs) (n s : ℕ) (hn : 0 < n)
    (hu : n*(num xs*v^j) < LIMIT) (ha : 2*(n*(num xs*v^j)) < s*(sig xs*sigmaPE v j))
    (h11 : ¬ 11 ∣ s*(sig xs*sigmaPE v j)) (h13 : ¬ 13 ∣ s*(sig xs*sigmaPE v j))
    (ok : checkExps b (bases xs) n s = true) :
    2*(n*(num xs*v^j))+36 ≤ s*(sig xs*sigmaPE v j) := by
  induction xs generalizing n s with
  | nil =>
    simp only [num,sig,List.map_nil,List.prod_nil,one_mul] at hu ha ⊢
    exact endTest_ok hn (hb.trans hv) hj hu ha ok
  | cons x xs ih =>
    obtain ⟨hp,he⟩ := h x (List.mem_cons_self ..)
    have ht : legal xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := bounds (x::xs) h
    have skip : ¬ (s * ((bases (x::xs)).prod*b) ≤ 2*n * (den (bases (x::xs))*(b-1))) := by
      intro low
      have rat := joinRatio hx.2.2.2 (singleRatio hb hv j)
      have bad := joinRatio
        (show Ratio s (2*n) (den (bases (x::xs))*(b-1)) ((bases (x::xs)).prod*b) from low) rat
      unfold Ratio at bad
      rw [mul_comm (den _ * (b-1)),mul_assoc 2] at bad
      exact (not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right ha
        (Nat.mul_pos (Nat.mul_pos hx.2.2.1 (by omega)) (Nat.mul_pos hx.2.1 (by omega))))
    change checkExps b (x.1 :: bases xs) n s = true at ok
    change ¬ (s * ((x.1 :: bases xs).prod*b) ≤ 2*n * (den (x.1 :: bases xs)*(b-1))) at skip
    have notSmall : ¬ (s % 11 = 0 ∨ s % 13 = 0) := by
      rintro (a|a)
      · exact h11 (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero a) _)
      · exact h13 (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero a) _)
    rw [checkExps, if_neg notSmall, if_neg skip] at ok
    change n*((x.1^x.2*num xs)*v^j) < LIMIT at hu
    change 2*(n*((x.1^x.2*num xs)*v^j)) < s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at ha
    change 2*(n*((x.1^x.2*num xs)*v^j))+36 ≤ s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j)
    rw [mul_assoc (x.1^x.2), ← mul_assoc n] at hu ha ⊢
    rw [mul_assoc (sigmaPE x.1 x.2), ← mul_assoc s] at ha ⊢
    have cost : n*((bases xs).prod*b)*x.1^x.2 < LIMIT := by
      rw [mul_right_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (bounds xs ht).1
        (hv.trans (Nat.le_self_pow (by omega) _)))) hu
    have pos := Nat.mul_pos hn (Nat.mul_pos (bounds xs ht).2.2.1 (by omega : 0 < b))
    have recOK := scan_ok hp cost _ 70 1 he (expBound pos hp cost) ok
    change ¬ 11 ∣ s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at h11
    change ¬ 13 ∣ s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at h13
    rw [mul_assoc (sigmaPE x.1 x.2), ← mul_assoc s] at h11 h13
    exact ih ht _ _ (Nat.mul_pos hn (pow_pos (by omega) _)) hu ha h11 h13 recOK

private def options (lo hi : ℕ) := (List.range hi).filter fun p => decide (lo ≤ p ∧ p.Prime)
private def checkSize (b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],n,s => decide (300000000000 ≤ n ∨ s*b ≤ 2*n*(b-1))
  | p::ps,n,s =>
    if s * ((p::ps).prod*b) ≤ 2*n * (den (p::ps)*(b-1)) then true else
    scan p (n*(ps.prod*b)) (fun e => checkSize b ps (n*p^e) (s*sigmaPE p e)) 70 1

private theorem checkSize_ok {b v j : ℕ} (hb : 2 ≤ b) (hv : b ≤ v) (hj : 1 ≤ j)
    (xs : List (ℕ × ℕ)) (h : legal xs) (n s : ℕ) (hn : 0 < n)
    (hu : n*(num xs*v^j) < LIMIT) (ha : 2*(n*(num xs*v^j)) < s*(sig xs*sigmaPE v j))
    (ok : checkSize b (bases xs) n s = true) :
    300000000000 ≤ n*num xs := by
  induction xs generalizing n s with
  | nil =>
    simp only [num,sig,List.map_nil,List.prod_nil,one_mul] at hu ha
    change decide (300000000000 ≤ n ∨ s*b ≤ 2*n*(b-1)) = true at ok
    rcases of_decide_eq_true ok with h0|h0
    · simpa [num] using h0
    · have bad := joinRatio (show Ratio s (2*n) (b-1) b from h0) (singleRatio hb hv j)
      unfold Ratio at bad
      rw [mul_comm (b-1),mul_assoc 2] at bad
      exact False.elim ((not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right ha
        (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < b-1))))
  | cons x xs ih =>
    obtain ⟨hp,he⟩ := h x (List.mem_cons_self ..)
    have ht : legal xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := bounds (x::xs) h
    have skip : ¬ (s * ((bases (x::xs)).prod*b) ≤ 2*n * (den (bases (x::xs))*(b-1))) := by
      intro low
      have rat := joinRatio hx.2.2.2 (singleRatio hb hv j)
      have bad := joinRatio
        (show Ratio s (2*n) (den (bases (x::xs))*(b-1)) ((bases (x::xs)).prod*b) from low) rat
      unfold Ratio at bad
      rw [mul_comm (den _ * (b-1)),mul_assoc 2] at bad
      exact (not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right ha
        (Nat.mul_pos (Nat.mul_pos hx.2.2.1 (by omega)) (Nat.mul_pos hx.2.1 (by omega))))
    change checkSize b (x.1 :: bases xs) n s = true at ok
    change ¬ (s * ((x.1 :: bases xs).prod*b) ≤ 2*n * (den (x.1 :: bases xs)*(b-1))) at skip
    rw [checkSize, if_neg skip] at ok
    change n*((x.1^x.2*num xs)*v^j) < LIMIT at hu
    change 2*(n*((x.1^x.2*num xs)*v^j)) < s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at ha
    change 300000000000 ≤ n*(x.1^x.2*num xs)
    rw [← mul_assoc n]
    rw [mul_assoc (x.1^x.2), ← mul_assoc n] at hu ha
    rw [mul_assoc (sigmaPE x.1 x.2), ← mul_assoc s] at ha
    have cost : n*((bases xs).prod*b)*x.1^x.2 < LIMIT := by
      rw [mul_right_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (bounds xs ht).1
        (hv.trans (Nat.le_self_pow (by omega) _)))) hu
    have pos := Nat.mul_pos hn (Nat.mul_pos (bounds xs ht).2.2.1 (by omega : 0 < b))
    have recOK := scan_ok hp cost _ 70 1 he (expBound pos hp cost) ok
    exact ih ht _ _ (Nat.mul_pos hn (pow_pos (by omega) _)) hu ha recOK

private def row (k u : ℕ) :=
  let xs := [3,11,13,23,31,k,u]
  checkSize 50000000 xs 1 1 && checkExps (u+2) xs 1 1
private def sweep (k : ℕ) := (options (k+2) 193).all (row k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_47 : row 43 47 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_53 : row 43 53 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_59 : row 43 59 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_61 : row 43 61 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_67 : row 43 67 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_71 : row 43 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_73 : row 43 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_79 : row 43 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_83 : row 43 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_89 : row 43 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_97 : row 43 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_101 : row 43 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_103 : row 43 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_107 : row 43 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_109 : row 43 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_113 : row 43 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_127 : row 43 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_131 : row 43 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_137 : row 43 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_139 : row 43 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_149 : row 43 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_151 : row 43 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_157 : row 43 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_163 : row 43 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_167 : row 43 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_173 : row 43 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_179 : row 43 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_181 : row 43 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c43_191 : row 43 191 = true := by decide +kernel
private theorem sweep43 : sweep 43 = true := by
  unfold sweep
  rw [show options (43+2) 193 = [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c43_47,c43_53,c43_59,c43_61,c43_67,c43_71,c43_73,c43_79,c43_83,c43_89,c43_97,c43_101,c43_103,c43_107,c43_109,c43_113,c43_127,c43_131,c43_137,c43_139,c43_149,c43_151,c43_157,c43_163,c43_167,c43_173,c43_179,c43_181,c43_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_59 : row 53 59 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_61 : row 53 61 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_67 : row 53 67 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_71 : row 53 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_73 : row 53 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_79 : row 53 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_83 : row 53 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_89 : row 53 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_97 : row 53 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_101 : row 53 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_103 : row 53 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_107 : row 53 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_109 : row 53 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_113 : row 53 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_127 : row 53 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_131 : row 53 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_137 : row 53 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_139 : row 53 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_149 : row 53 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_151 : row 53 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_157 : row 53 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_163 : row 53 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_167 : row 53 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_173 : row 53 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_179 : row 53 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_181 : row 53 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c53_191 : row 53 191 = true := by decide +kernel
private theorem sweep53 : sweep 53 = true := by
  unfold sweep
  rw [show options (53+2) 193 = [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c53_59,c53_61,c53_67,c53_71,c53_73,c53_79,c53_83,c53_89,c53_97,c53_101,c53_103,c53_107,c53_109,c53_113,c53_127,c53_131,c53_137,c53_139,c53_149,c53_151,c53_157,c53_163,c53_167,c53_173,c53_179,c53_181,c53_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_61 : row 59 61 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_67 : row 59 67 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_71 : row 59 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_73 : row 59 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_79 : row 59 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_83 : row 59 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_89 : row 59 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_97 : row 59 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_101 : row 59 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_103 : row 59 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_107 : row 59 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_109 : row 59 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_113 : row 59 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_127 : row 59 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_131 : row 59 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_137 : row 59 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_139 : row 59 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_149 : row 59 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_151 : row 59 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_157 : row 59 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_163 : row 59 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_167 : row 59 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_173 : row 59 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_179 : row 59 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_181 : row 59 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c59_191 : row 59 191 = true := by decide +kernel
private theorem sweep59 : sweep 59 = true := by
  unfold sweep
  rw [show options (59+2) 193 = [61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c59_61,c59_67,c59_71,c59_73,c59_79,c59_83,c59_89,c59_97,c59_101,c59_103,c59_107,c59_109,c59_113,c59_127,c59_131,c59_137,c59_139,c59_149,c59_151,c59_157,c59_163,c59_167,c59_173,c59_179,c59_181,c59_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_67 : row 61 67 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_71 : row 61 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_73 : row 61 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_79 : row 61 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_83 : row 61 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_89 : row 61 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_97 : row 61 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_101 : row 61 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_103 : row 61 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_107 : row 61 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_109 : row 61 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_113 : row 61 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_127 : row 61 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_131 : row 61 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_137 : row 61 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_139 : row 61 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_149 : row 61 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_151 : row 61 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_157 : row 61 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_163 : row 61 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_167 : row 61 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_173 : row 61 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_179 : row 61 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_181 : row 61 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c61_191 : row 61 191 = true := by decide +kernel
private theorem sweep61 : sweep 61 = true := by
  unfold sweep
  rw [show options (61+2) 193 = [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c61_67,c61_71,c61_73,c61_79,c61_83,c61_89,c61_97,c61_101,c61_103,c61_107,c61_109,c61_113,c61_127,c61_131,c61_137,c61_139,c61_149,c61_151,c61_157,c61_163,c61_167,c61_173,c61_179,c61_181,c61_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_71 : row 67 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_73 : row 67 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_79 : row 67 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_83 : row 67 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_89 : row 67 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_97 : row 67 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_101 : row 67 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_103 : row 67 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_107 : row 67 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_109 : row 67 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_113 : row 67 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_127 : row 67 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_131 : row 67 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_137 : row 67 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_139 : row 67 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_149 : row 67 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_151 : row 67 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_157 : row 67 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_163 : row 67 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_167 : row 67 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_173 : row 67 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_179 : row 67 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_181 : row 67 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c67_191 : row 67 191 = true := by decide +kernel
private theorem sweep67 : sweep 67 = true := by
  unfold sweep
  rw [show options (67+2) 193 = [71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c67_71,c67_73,c67_79,c67_83,c67_89,c67_97,c67_101,c67_103,c67_107,c67_109,c67_113,c67_127,c67_131,c67_137,c67_139,c67_149,c67_151,c67_157,c67_163,c67_167,c67_173,c67_179,c67_181,c67_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_73 : row 71 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_79 : row 71 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_83 : row 71 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_89 : row 71 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_97 : row 71 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_101 : row 71 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_103 : row 71 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_107 : row 71 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_109 : row 71 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_113 : row 71 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_127 : row 71 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_131 : row 71 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_137 : row 71 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_139 : row 71 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_149 : row 71 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_151 : row 71 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_157 : row 71 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_163 : row 71 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_167 : row 71 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_173 : row 71 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_179 : row 71 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_181 : row 71 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c71_191 : row 71 191 = true := by decide +kernel
private theorem sweep71 : sweep 71 = true := by
  unfold sweep
  rw [show options (71+2) 193 = [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c71_73,c71_79,c71_83,c71_89,c71_97,c71_101,c71_103,c71_107,c71_109,c71_113,c71_127,c71_131,c71_137,c71_139,c71_149,c71_151,c71_157,c71_163,c71_167,c71_173,c71_179,c71_181,c71_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_79 : row 73 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_83 : row 73 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_89 : row 73 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_97 : row 73 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_101 : row 73 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_103 : row 73 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_107 : row 73 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_109 : row 73 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_113 : row 73 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_127 : row 73 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_131 : row 73 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_137 : row 73 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_139 : row 73 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_149 : row 73 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_151 : row 73 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_157 : row 73 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_163 : row 73 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_167 : row 73 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_173 : row 73 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_179 : row 73 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_181 : row 73 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c73_191 : row 73 191 = true := by decide +kernel
private theorem sweep73 : sweep 73 = true := by
  unfold sweep
  rw [show options (73+2) 193 = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c73_79,c73_83,c73_89,c73_97,c73_101,c73_103,c73_107,c73_109,c73_113,c73_127,c73_131,c73_137,c73_139,c73_149,c73_151,c73_157,c73_163,c73_167,c73_173,c73_179,c73_181,c73_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_83 : row 79 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_89 : row 79 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_97 : row 79 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_101 : row 79 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_103 : row 79 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_107 : row 79 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_109 : row 79 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_113 : row 79 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_127 : row 79 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_131 : row 79 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_137 : row 79 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_139 : row 79 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_149 : row 79 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_151 : row 79 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_157 : row 79 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_163 : row 79 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_167 : row 79 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_173 : row 79 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_179 : row 79 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_181 : row 79 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c79_191 : row 79 191 = true := by decide +kernel
private theorem sweep79 : sweep 79 = true := by
  unfold sweep
  rw [show options (79+2) 193 = [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c79_83,c79_89,c79_97,c79_101,c79_103,c79_107,c79_109,c79_113,c79_127,c79_131,c79_137,c79_139,c79_149,c79_151,c79_157,c79_163,c79_167,c79_173,c79_179,c79_181,c79_191]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_89 : row 83 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_97 : row 83 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_101 : row 83 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_103 : row 83 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_107 : row 83 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_109 : row 83 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_113 : row 83 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_127 : row 83 127 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_131 : row 83 131 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_137 : row 83 137 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_139 : row 83 139 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_149 : row 83 149 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_151 : row 83 151 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_157 : row 83 157 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_163 : row 83 163 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_167 : row 83 167 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_173 : row 83 173 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_179 : row 83 179 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_181 : row 83 181 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem c83_191 : row 83 191 = true := by decide +kernel
private theorem sweep83 : sweep 83 = true := by
  unfold sweep
  rw [show options (83+2) 193 = [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,c83_89,c83_97,c83_101,c83_103,c83_107,c83_109,c83_113,c83_127,c83_131,c83_137,c83_139,c83_149,c83_151,c83_157,c83_163,c83_167,c83_173,c83_179,c83_181,c83_191]
private theorem sweeps : ((options 39 87).filter fun k => decide (k ≠ 41 ∧ k ≠ 47)).all sweep = true := by
  rw [show ((options 39 87).filter fun k => decide (k ≠ 41 ∧ k ≠ 47)) = [43, 53, 59, 61, 67, 71, 73, 79, 83] by decide +kernel]
  simp only [List.all_cons,List.all_nil,Bool.true_and,sweep43,sweep53,sweep59,sweep61,sweep67,sweep71,sweep73,sweep79,sweep83]


/-- Small multiples of 11 and 13 have direct witnesses among seed divisors.
We can skip the rest of a branch when its current divisor sum is divisible
by either of these primes. -/
private theorem coverAll {n s : ℕ} (h : Good n) (ab : 2*n < s) (up : 2*(s-2*n) ≤ n)
    (gap : ¬ 11 ∣ s → ¬ 13 ∣ s → 2*n+36 ≤ s) :
    ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = s-2*n := by
  by_cases big : 36 ≤ s-2*n
  · exact h.2.2 _ big up
  have h11 : 11 ∣ n := dvd_trans (by decide : 11 ∣ 88803) h.1
  have h13 : 13 ∣ n := dvd_trans (by decide : 13 ∣ 88803) h.1
  have cases' : s-2*n = 11 ∨ s-2*n = 22 ∨ s-2*n = 33 ∨ s-2*n = 13 ∨ s-2*n = 26 := by
    by_cases yes : 11 ∣ s
    · have t := Nat.dvd_sub yes (dvd_mul_of_dvd_right h11 2)
      omega
    by_cases yes' : 13 ∣ s
    · have t := Nat.dvd_sub yes' (dvd_mul_of_dvd_right h13 2)
      omega
    have := gap yes yes'
    omega
  have sub : ({1,3,9,11,13,33} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    have ok : ∀ d ∈ ({1,3,9,11,13,33} : Finset ℕ), d ∣ 88803 ∧ d < 88803 := by decide +kernel
    exact Nat.mem_properDivisors.mpr ⟨(ok d hd).1.trans h.1, (ok d hd).2.trans_le h.2.1⟩
  rcases cases' with a|a|a|a|a <;> rw [a]
  · exact ⟨{11},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{9,13},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{33},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{13},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩

  · exact ⟨{1,3,9,13},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem finish (a b c d e f i j k u v : ℕ)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (low : 41 ≤ k) (high : k < 193)
    (ku : k+2 ≤ u) (uv : u+2 ≤ v) (hu : u.Prime) (hv : v.Prime)
    (cert : sweep k = true) (hn : num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] < LIMIT) (ab : 2*num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] < sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) :
    ∃ S ⊆ (num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]).properDivisors, ∑ d ∈ S, d = sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] - 2*num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] := by
  have hiu : u < 193 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by omega) a)
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by omega) b)
      (joinRatio (singleRatio (by decide : 2 ≤ 13) (show 13 ≤ 13 from by omega) c)
      (joinRatio (singleRatio (by decide : 2 ≤ 23) (show 23 ≤ 23 from by omega) d)
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ 31 from by omega) e)
      (joinRatio (singleRatio (by decide : 2 ≤ 41) (show 41 ≤ k from by omega) f)
      (joinRatio (singleRatio (by decide : 2 ≤ 193) (show 193 ≤ u from by omega) i)
      (joinRatio (singleRatio (by decide : 2 ≤ 193) (show 193 ≤ v from by omega) j)
      (show Ratio 1 1 1 1 from le_rfl)))))))))
    change Ratio (sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) (num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    clear * - bound ab
    omega
  have top : 2*(sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] - 2*num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) ≤ num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] := by
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by omega) a)
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by omega) b)
      (joinRatio (singleRatio (by decide : 2 ≤ 13) (show 13 ≤ 13 from by omega) c)
      (joinRatio (singleRatio (by decide : 2 ≤ 23) (show 23 ≤ 23 from by omega) d)
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ 31 from by omega) e)
      (joinRatio (singleRatio (by decide : 2 ≤ 41) (show 41 ≤ k from by omega) f)
      (joinRatio (singleRatio (by decide : 2 ≤ 43) (show 43 ≤ u from by omega) i)
      (joinRatio (singleRatio (by decide : 2 ≤ 45) (show 45 ≤ v from by omega) j)
      (show Ratio 1 1 1 1 from le_rfl)))))))))
    change Ratio (sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) (num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    clear * - bound ab
    omega
  have ok := List.all_eq_true.mp cert u (List.mem_filter.mpr
    ⟨List.mem_range.mpr hiu,decide_eq_true ⟨ku,hu⟩⟩)
  simp only [row,Bool.and_eq_true] at ok
  have leg : legal [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  have numEq : num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] = 1*(num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)]*v^j) := by
    simp only [num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,mul_assoc]
  have sigEq : sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] = 1*(sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)]*sigmaPE v j) := by
    simp only [sig,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,mul_assoc]
  have hn' := hn
  have ab' := ab
  rw [numEq] at hn ab
  rw [sigEq] at ab
  refine coverAll ?_ ab' top ?_
  swap
  · rw [numEq,sigEq]
    intro h11 h13
    exact checkExps_ok (by omega : 2 ≤ u+2) uv hj [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)] leg 1 1 (by decide) hn ab h11 h13 ok.2
  rw [numEq,one_mul]
  let m := num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)]
  have splitM : m = 3^a*11^b*13^c*23^d*31^e*k^f*u^i := by
    simp only [m,num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have big : 4853350359 ≤ m := by
    rw [splitM]
    have a3 := Nat.pow_le_pow_right (by decide : 0 < 3) ha
    have b1 : 11 ≤ 11^b := Nat.le_self_pow (by omega) _
    have c1 : 13 ≤ 13^c := Nat.le_self_pow (by omega) _
    have d1 : 23 ≤ 23^d := Nat.le_self_pow (by omega) _
    have e1 : 31 ≤ 31^e := Nat.le_self_pow (by omega) _
    have f1 : 41 ≤ k^f := low.trans (Nat.le_self_pow (by omega) _)
    have i1 : 43 ≤ u^i := le_trans (by omega : 43 ≤ u) (Nat.le_self_pow (by omega) _)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a3 b1) c1) d1) e1) f1) i1
  have room : 84*v ≤ m := by
    by_cases huge : 50000000 ≤ v
    · have more := checkSize_ok (by decide : 2 ≤ 50000000) huge hj [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i)] leg 1 1 (by decide) hn ab ok.1
      have mm : 300000000000 ≤ m := by simpa only [one_mul] using more
      have size : m*v^j < 10^21 := by simpa only [one_mul,LIMIT] using hn
      have lim : 300000000000*v < 10^21 :=
        lt_of_le_of_lt (Nat.mul_le_mul mm (Nat.le_self_pow (by omega) _)) size
      omega
    omega
  have nd : ¬ v ∣ m := by
    have ex : ∀ w z : ℕ, 0 < w → w < v → ¬ v ∣ w^z := by
      intro w z pos lt h
      exact (not_le.mpr lt) (Nat.le_of_dvd pos (hv.dvd_of_dvd_pow h))
    rw [splitM]
    simp only [hv.dvd_mul]
    intro bad
    clear * - bad ex low ku uv
    rcases bad with (((((z|z)|z)|z)|z)|z)|z <;> exact ex _ _ (by omega) (by omega) z
  refine lastLift (m:=m) ?_ room (by omega) nd j
  clear * - ha hb hc hd low high ku hiu splitM
  have t0 := liftPow start (by decide : 2 ≤ 3) (by decide : 3 < 193) (a-3)
  have t1 := liftPow t0 (by decide : 2 ≤ 11) (by decide : 11 < 193) (b-1)
  have t2 := liftPow t1 (by decide : 2 ≤ 13) (by decide : 13 < 193) (c-1)
  have t3 := liftPow t2 (by decide : 2 ≤ 23) (by decide : 23 < 193) (d-1)
  have t4 := liftPow t3 (by decide : 2 ≤ 31) (by decide : 31 < 193) e
  have t5 := liftPow t4 (by omega : 2 ≤ k) (by omega : k < 193) f
  have t6 := liftPow t5 (by omega : 2 ≤ u) (by omega : u < 193) i
  have same : m = 88803*3^(a-3)*11^(b-1)*13^(c-1)*23^(d-1)*31^e*k^f*u^i := by
    rw [splitM,show 3^a = 3^3*3^(a-3) by rw [← pow_add,Nat.add_sub_of_le ha],
        show 11^b = 11^1*11^(b-1) by rw [← pow_add,Nat.add_sub_of_le hb],
        show 13^c = 13^1*13^(c-1) by rw [← pow_add,Nat.add_sub_of_le hc],
        show 23^d = 23^1*23^(d-1) by rw [← pow_add,Nat.add_sub_of_le hd]]
    ring
  rw [same]
  exact t6

set_option maxHeartbeats 3000000 in
private theorem close
    (h41 : Closes [(3,3,false),(11,1,false),(13,1,false),(23,1,false),(31,1,false),(41,1,false)] 43 2 (10^21))
    (h47 : Closes [(3,3,false),(11,1,false),(13,1,false),(23,1,false),(31,1,false),(47,1,false)] 49 2 (10^21)) :
    Closes [(3,3,false),(11,1,false),(13,1,false),(23,1,false),(31,1,false)] 39 3 (10^21) := by
  intro xs ys ⟨hx0,hy,len⟩ ⟨prime,pair⟩ n hn weird minimal
  rcases List.forall₂_cons_left_iff.mp hx0 with ⟨⟨xa,a⟩,xs1,itema,hx1,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx1 with ⟨⟨xb,b⟩,xs2,itemb,hx2,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx2 with ⟨⟨xc,c⟩,xs3,itemc,hx3,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx3 with ⟨⟨xd,d⟩,xs4,itemd,hx4,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx4 with ⟨⟨xe,e⟩,xs5,iteme,hx5,rfl⟩
  rcases List.forall₂_nil_left_iff.mp hx5 with rfl
  rcases itema with ⟨_,rfl,ha,_⟩
  rcases itemb with ⟨_,rfl,hb,_⟩
  rcases itemc with ⟨_,rfl,hc,_⟩
  rcases itemd with ⟨_,rfl,hd,_⟩
  rcases iteme with ⟨_,rfl,he,_⟩
  rcases ys with _ | ⟨⟨k,f⟩, _ | ⟨⟨u,i⟩, _ | ⟨⟨v,j⟩, _ | _⟩⟩⟩ <;> simp at len
  simp only [List.foldr] at hy
  have ⟨first,_,hk,_,hf,ku,_,hu,_,hi,uv,_,hv,_,hj,_⟩ := hy
  change 39 ≤ k at first
  change Nat.Prime k at hk
  change k+2 ≤ u at ku
  change u+2 ≤ v at uv
  by_cases ne41 : k = 41
  · subst k
    refine h41 [(3,a),(11,b),(13,c),(23,d),(31,e),(41,f)] [(u,i),(v,j)]
      ⟨?_,hy.2.2.2.2.2,rfl⟩ ⟨prime,pair⟩ hn weird minimal
    exact .cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hd,by simp⟩ (.cons ⟨by dsimp; decide,rfl,he,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hf,by simp⟩ (.nil))))))
  by_cases ne47 : k = 47
  · subst k
    refine h47 [(3,a),(11,b),(13,c),(23,d),(31,e),(47,f)] [(u,i),(v,j)]
      ⟨?_,hy.2.2.2.2.2,rfl⟩ ⟨prime,pair⟩ hn weird minimal
    exact .cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hb,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hc,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hd,by simp⟩ (.cons ⟨by dsimp; decide,rfl,he,by simp⟩ (.cons ⟨by dsimp; decide,rfl,hf,by simp⟩ (.nil))))))
  have low : 41 ≤ k := by
    by_contra! h
    interval_cases k <;> revert hk <;> decide
  have hpos : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    have hA : n < ∑ d ∈ n.properDivisors, d := weird.1
    simp [h0] at hA
  have hsig : ∑ d ∈ n.divisors, d = sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] := sum_divisors_eq_prod_sigmaPE _ prime pair
  have hs : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hpos.ne',Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have abund : 2*n < ∑ d ∈ n.divisors, d := by
    have ha' : n < ∑ d ∈ n.properDivisors, d := weird.1
    omega
  have ab := abund
  rw [hsig] at ab
  have cap : k < 87 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by omega) a)
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by omega) b)
      (joinRatio (singleRatio (by decide : 2 ≤ 13) (show 13 ≤ 13 from by omega) c)
      (joinRatio (singleRatio (by decide : 2 ≤ 23) (show 23 ≤ 23 from by omega) d)
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ 31 from by omega) e)
      (joinRatio (singleRatio (by decide : 2 ≤ 87) (show 87 ≤ k from by omega) f)
      (joinRatio (singleRatio (by decide : 2 ≤ 87) (show 87 ≤ u from by omega) i)
      (joinRatio (singleRatio (by decide : 2 ≤ 87) (show 87 ≤ v from by omega) j)
      (show Ratio 1 1 1 1 from le_rfl)))))))))
    change Ratio (sig [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) (num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    change 2*num [(3,a),(11,b),(13,c),(23,d),(31,e),(k,f),(u,i),(v,j)] < _ at ab
    clear * - bound ab
    omega
  have high : k < 193 := by omega
  have cert := List.all_eq_true.mp sweeps k (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_range.mpr cap,decide_eq_true ⟨first,hk⟩⟩,decide_eq_true ⟨ne41,ne47⟩⟩)
  obtain ⟨T,ht,eq⟩ := finish a b c d e f i j k u v ha hb hc hd he hf hi hj low high ku uv hu hv cert hn ab
  apply weird.2 (pseudoperfect_of_complement hpos abund ht ?_)
  rw [hsig]
  exact eq

end Pair41

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h
  exact Pair41.close h.1 h.2

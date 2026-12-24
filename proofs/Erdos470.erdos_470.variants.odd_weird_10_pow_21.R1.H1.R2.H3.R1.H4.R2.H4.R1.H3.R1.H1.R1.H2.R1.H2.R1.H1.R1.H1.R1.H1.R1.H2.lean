import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
-- Credit: @KOTATOYADA
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.lean
-- Reusing divisor sum, interval and complement lemmas from the cited proof
-- and bdolan02 (PRs 235310 and 235023). The residue lift below permits repeated primes.
namespace Link29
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
  [54549, 18183, 14877, 8613, 6061, 5643, 4959, 2871, 1881, 1653, 957, 783, 627, 551, 513, 319, 297, 261, 209, 171, 99, 87, 57, 33, 29, 27, 19, 11, 9, 3, 1]

private def small (p : ℕ) : List ℕ :=
  [87,57,33,29,27,19,11,9,3,1].filter (fun d => d%p != 0)

private def Good (n : ℕ) : Prop :=
  163647 ∣ n ∧ 163647 ≤ n ∧
  ∀ t : ℕ, 36 ≤ t → 2*t ≤ n → ∃ S ⊆ n.properDivisors, ∑ x ∈ S, x = t

private theorem start : Good 163647 := by
  have cert : nodupBool seed = true ∧
      (∀ d ∈ seed, d ∣ 163647 ∧ d < 163647) ∧
      (subsetSumIvs seed).any (fun iv => decide (iv.1 ≤ 36 ∧ 81823 ≤ iv.2)) = true := by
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
  nodupBool xs && xs.all (fun d => decide (163647 % d = 0 ∧ d < 163647 ∧ d%p ≠ 0)) &&
  (List.range p).all fun r => (List.range 6).any fun k =>
    ivs.any fun iv => decide (iv.1 ≤ r + p*k ∧ r + p*k ≤ iv.2)

set_option maxHeartbeats 6000000 in
private theorem residues : (List.range 120).all (fun p => decide (p < 2) || residueTest p) = true := by
  decide +kernel

private theorem remSet {p r : ℕ} (hp : 2 ≤ p) (hu : p < 120) (hr : r < p) :
    ∃ k < 6, ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 163647 ∧ d < 163647 ∧ ¬ p ∣ d) ∧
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

private theorem liftPow {n p : ℕ} (h : Good n) (hp : 2 ≤ p) (hu : p < 120) (e : ℕ) :
    Good (n*p^e) := by
  have hn := h.2.1
  exact liftMany h hp (by omega) h.1 hn (fun _ hr => remSet hp hu hr) e

/-- For the unrestricted last prime, use the prefix itself for the small remainders. -/
private theorem lastLift {m v : ℕ} (g : Good m) (big : 330920581167 ≤ m)
    (hv : 47 ≤ v) (nd : ¬ v ∣ m) (j : ℕ) (hj : 1 ≤ j) (size : m*v^j < LIMIT) :
    Good (m*v^j) := by
  have sm : 330920581167 * v < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul big (Nat.le_self_pow (by omega) _)) size
  have room : 84*v ≤ m := by omega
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
    if s % 11 = 0 ∨ s % 19 = 0 then true else
    if s * ((p::ps).prod*b) ≤ 2*n * (den (p::ps)*(b-1)) then true else
    scan p (n*(ps.prod*b)) (fun e => checkExps b ps (n*p^e) (s*sigmaPE p e)) 70 1

private theorem checkExps_ok {b v j : ℕ} (hb : 2 ≤ b) (hv : b ≤ v) (hj : 1 ≤ j)
    (xs : List (ℕ × ℕ)) (h : legal xs) (n s : ℕ) (hn : 0 < n)
    (hu : n*(num xs*v^j) < LIMIT) (ha : 2*(n*(num xs*v^j)) < s*(sig xs*sigmaPE v j))
    (h11 : ¬ 11 ∣ s*(sig xs*sigmaPE v j)) (h19 : ¬ 19 ∣ s*(sig xs*sigmaPE v j))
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
    have notSmall : ¬ (s % 11 = 0 ∨ s % 19 = 0) := by
      rintro (a|a)
      · exact h11 (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero a) _)
      · exact h19 (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero a) _)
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
    change ¬ 19 ∣ s*((sigmaPE x.1 x.2*sig xs)*sigmaPE v j) at h19
    rw [mul_assoc (sigmaPE x.1 x.2), ← mul_assoc s] at h11 h19
    exact ih ht _ _ (Nat.mul_pos hn (pow_pos (by omega) _)) hu ha h11 h19 recOK

private def options (lo hi : ℕ) := (List.range hi).filter fun p => decide (lo ≤ p ∧ p.Prime)
private def checkFour (p q r u : ℕ) : Bool :=
  if p < q ∧ q < r ∧ r < u then checkExps (u+2) [3,11,19,29,p,q,r,u] 1 1
  else true

-- Separate kernel checks keep the evaluation of different prefixes independent.
private def forR (p q r : ℕ) := (options 43 110).all fun u => checkFour p q r u
private def forQ (p q : ℕ) := (options 41 71).all fun r => forR p q r
private def forP (p : ℕ) := (options 37 58).all fun q => forQ p q
private def sweep := (options 31 49).all fun p => forP p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_43 : checkFour 31 37 41 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_47 : checkFour 31 37 41 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_53 : checkFour 31 37 41 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_59 : checkFour 31 37 41 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_61 : checkFour 31 37 41 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_67 : checkFour 31 37 41 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_71 : checkFour 31 37 41 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_73 : checkFour 31 37 41 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_79 : checkFour 31 37 41 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_83 : checkFour 31 37 41 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_89 : checkFour 31 37 41 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_97 : checkFour 31 37 41 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_101 : checkFour 31 37 41 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_103 : checkFour 31 37 41 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_107 : checkFour 31 37 41 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_41_109 : checkFour 31 37 41 109 = true := by
  decide +kernel

private theorem row_31_37_41 : forR 31 37 41 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_37_41_43, row_31_37_41_47, row_31_37_41_53, row_31_37_41_59, row_31_37_41_61, row_31_37_41_67, row_31_37_41_71, row_31_37_41_73, row_31_37_41_79, row_31_37_41_83, row_31_37_41_89, row_31_37_41_97, row_31_37_41_101, row_31_37_41_103, row_31_37_41_107, row_31_37_41_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_43 : checkFour 31 37 43 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_47 : checkFour 31 37 43 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_53 : checkFour 31 37 43 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_59 : checkFour 31 37 43 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_61 : checkFour 31 37 43 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_67 : checkFour 31 37 43 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_71 : checkFour 31 37 43 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_73 : checkFour 31 37 43 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_79 : checkFour 31 37 43 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_83 : checkFour 31 37 43 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_89 : checkFour 31 37 43 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_97 : checkFour 31 37 43 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_101 : checkFour 31 37 43 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_103 : checkFour 31 37 43 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_107 : checkFour 31 37 43 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_43_109 : checkFour 31 37 43 109 = true := by
  decide +kernel

private theorem row_31_37_43 : forR 31 37 43 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_37_43_43, row_31_37_43_47, row_31_37_43_53, row_31_37_43_59, row_31_37_43_61, row_31_37_43_67, row_31_37_43_71, row_31_37_43_73, row_31_37_43_79, row_31_37_43_83, row_31_37_43_89, row_31_37_43_97, row_31_37_43_101, row_31_37_43_103, row_31_37_43_107, row_31_37_43_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_43 : checkFour 31 37 47 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_47 : checkFour 31 37 47 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_53 : checkFour 31 37 47 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_59 : checkFour 31 37 47 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_61 : checkFour 31 37 47 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_67 : checkFour 31 37 47 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_71 : checkFour 31 37 47 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_73 : checkFour 31 37 47 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_79 : checkFour 31 37 47 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_83 : checkFour 31 37 47 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_89 : checkFour 31 37 47 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_97 : checkFour 31 37 47 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_101 : checkFour 31 37 47 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_103 : checkFour 31 37 47 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_107 : checkFour 31 37 47 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_47_109 : checkFour 31 37 47 109 = true := by
  decide +kernel

private theorem row_31_37_47 : forR 31 37 47 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_37_47_43, row_31_37_47_47, row_31_37_47_53, row_31_37_47_59, row_31_37_47_61, row_31_37_47_67, row_31_37_47_71, row_31_37_47_73, row_31_37_47_79, row_31_37_47_83, row_31_37_47_89, row_31_37_47_97, row_31_37_47_101, row_31_37_47_103, row_31_37_47_107, row_31_37_47_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_53 : forR 31 37 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_59 : forR 31 37 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_61 : forR 31 37 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_37_67 : forR 31 37 67 = true := by
  decide +kernel

private theorem row_31_37 : forQ 31 37 = true := by
  unfold forQ
  rw [show options 41 71 = [41, 43, 47, 53, 59, 61, 67] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_37_41, row_31_37_43, row_31_37_47, row_31_37_53, row_31_37_59, row_31_37_61, row_31_37_67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_41 : forR 31 41 41 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_43 : checkFour 31 41 43 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_47 : checkFour 31 41 43 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_53 : checkFour 31 41 43 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_59 : checkFour 31 41 43 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_61 : checkFour 31 41 43 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_67 : checkFour 31 41 43 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_71 : checkFour 31 41 43 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_73 : checkFour 31 41 43 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_79 : checkFour 31 41 43 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_83 : checkFour 31 41 43 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_89 : checkFour 31 41 43 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_97 : checkFour 31 41 43 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_101 : checkFour 31 41 43 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_103 : checkFour 31 41 43 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_107 : checkFour 31 41 43 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_43_109 : checkFour 31 41 43 109 = true := by
  decide +kernel

private theorem row_31_41_43 : forR 31 41 43 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_41_43_43, row_31_41_43_47, row_31_41_43_53, row_31_41_43_59, row_31_41_43_61, row_31_41_43_67, row_31_41_43_71, row_31_41_43_73, row_31_41_43_79, row_31_41_43_83, row_31_41_43_89, row_31_41_43_97, row_31_41_43_101, row_31_41_43_103, row_31_41_43_107, row_31_41_43_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_43 : checkFour 31 41 47 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_47 : checkFour 31 41 47 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_53 : checkFour 31 41 47 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_59 : checkFour 31 41 47 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_61 : checkFour 31 41 47 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_67 : checkFour 31 41 47 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_71 : checkFour 31 41 47 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_73 : checkFour 31 41 47 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_79 : checkFour 31 41 47 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_83 : checkFour 31 41 47 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_89 : checkFour 31 41 47 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_97 : checkFour 31 41 47 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_101 : checkFour 31 41 47 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_103 : checkFour 31 41 47 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_107 : checkFour 31 41 47 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_47_109 : checkFour 31 41 47 109 = true := by
  decide +kernel

private theorem row_31_41_47 : forR 31 41 47 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_41_47_43, row_31_41_47_47, row_31_41_47_53, row_31_41_47_59, row_31_41_47_61, row_31_41_47_67, row_31_41_47_71, row_31_41_47_73, row_31_41_47_79, row_31_41_47_83, row_31_41_47_89, row_31_41_47_97, row_31_41_47_101, row_31_41_47_103, row_31_41_47_107, row_31_41_47_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_53 : forR 31 41 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_59 : forR 31 41 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_61 : forR 31 41 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_41_67 : forR 31 41 67 = true := by
  decide +kernel

private theorem row_31_41 : forQ 31 41 = true := by
  unfold forQ
  rw [show options 41 71 = [41, 43, 47, 53, 59, 61, 67] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_41_41, row_31_41_43, row_31_41_47, row_31_41_53, row_31_41_59, row_31_41_61, row_31_41_67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_41 : forR 31 43 41 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_43 : forR 31 43 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_43 : checkFour 31 43 47 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_47 : checkFour 31 43 47 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_53 : checkFour 31 43 47 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_59 : checkFour 31 43 47 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_61 : checkFour 31 43 47 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_67 : checkFour 31 43 47 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_71 : checkFour 31 43 47 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_73 : checkFour 31 43 47 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_79 : checkFour 31 43 47 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_83 : checkFour 31 43 47 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_89 : checkFour 31 43 47 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_97 : checkFour 31 43 47 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_101 : checkFour 31 43 47 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_103 : checkFour 31 43 47 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_107 : checkFour 31 43 47 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_47_109 : checkFour 31 43 47 109 = true := by
  decide +kernel

private theorem row_31_43_47 : forR 31 43 47 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_43_47_43, row_31_43_47_47, row_31_43_47_53, row_31_43_47_59, row_31_43_47_61, row_31_43_47_67, row_31_43_47_71, row_31_43_47_73, row_31_43_47_79, row_31_43_47_83, row_31_43_47_89, row_31_43_47_97, row_31_43_47_101, row_31_43_47_103, row_31_43_47_107, row_31_43_47_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_53 : forR 31 43 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_59 : forR 31 43 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_61 : forR 31 43 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_43_67 : forR 31 43 67 = true := by
  decide +kernel

private theorem row_31_43 : forQ 31 43 = true := by
  unfold forQ
  rw [show options 41 71 = [41, 43, 47, 53, 59, 61, 67] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_43_41, row_31_43_43, row_31_43_47, row_31_43_53, row_31_43_59, row_31_43_61, row_31_43_67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_47 : forQ 31 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_31_53 : forQ 31 53 = true := by
  decide +kernel

private theorem row_31 : forP 31 = true := by
  unfold forP
  rw [show options 37 58 = [37, 41, 43, 47, 53] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31_37, row_31_41, row_31_43, row_31_47, row_31_53]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_37 : forQ 37 37 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_41 : forR 37 41 41 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_43 : checkFour 37 41 43 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_47 : checkFour 37 41 43 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_53 : checkFour 37 41 43 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_59 : checkFour 37 41 43 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_61 : checkFour 37 41 43 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_67 : checkFour 37 41 43 67 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_71 : checkFour 37 41 43 71 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_73 : checkFour 37 41 43 73 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_79 : checkFour 37 41 43 79 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_83 : checkFour 37 41 43 83 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_89 : checkFour 37 41 43 89 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_97 : checkFour 37 41 43 97 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_101 : checkFour 37 41 43 101 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_103 : checkFour 37 41 43 103 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_107 : checkFour 37 41 43 107 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_43_109 : checkFour 37 41 43 109 = true := by
  decide +kernel

private theorem row_37_41_43 : forR 37 41 43 = true := by
  unfold forR
  rw [show options 43 110 = [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_37_41_43_43, row_37_41_43_47, row_37_41_43_53, row_37_41_43_59, row_37_41_43_61, row_37_41_43_67, row_37_41_43_71, row_37_41_43_73, row_37_41_43_79, row_37_41_43_83, row_37_41_43_89, row_37_41_43_97, row_37_41_43_101, row_37_41_43_103, row_37_41_43_107, row_37_41_43_109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_47 : forR 37 41 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_53 : forR 37 41 53 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_59 : forR 37 41 59 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_61 : forR 37 41 61 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_41_67 : forR 37 41 67 = true := by
  decide +kernel

private theorem row_37_41 : forQ 37 41 = true := by
  unfold forQ
  rw [show options 41 71 = [41, 43, 47, 53, 59, 61, 67] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_37_41_41, row_37_41_43, row_37_41_47, row_37_41_53, row_37_41_59, row_37_41_61, row_37_41_67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_43 : forQ 37 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_47 : forQ 37 47 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_37_53 : forQ 37 53 = true := by
  decide +kernel

private theorem row_37 : forP 37 = true := by
  unfold forP
  rw [show options 37 58 = [37, 41, 43, 47, 53] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_37_37, row_37_41, row_37_43, row_37_47, row_37_53]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_41 : forP 41 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_43 : forP 43 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
private theorem row_47 : forP 47 = true := by
  decide +kernel

private theorem sweep_ok : sweep = true := by
  unfold sweep
  rw [show options 31 49 = [31, 37, 41, 43, 47] by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    row_31, row_37, row_41, row_43, row_47]

private theorem memOptions {p lo hi : ℕ} (low : lo ≤ p) (high : p < hi) (pr : p.Prime) :
    p ∈ options lo hi :=
  List.mem_filter.mpr ⟨List.mem_range.mpr high,decide_eq_true ⟨low,pr⟩⟩



/-- Small multiples of 11 and 19 have direct witnesses among seed divisors.
We can skip the rest of a branch when its current divisor sum is divisible
by either of these primes. -/
private theorem coverAll {n s : ℕ} (h : Good n) (ab : 2*n < s) (up : 2*(s-2*n) ≤ n)
    (gap : ¬ 11 ∣ s → ¬ 19 ∣ s → 2*n+36 ≤ s) :
    ∃ S ⊆ n.properDivisors, ∑ d ∈ S, d = s-2*n := by
  by_cases big : 36 ≤ s-2*n
  · exact h.2.2 _ big up
  have h11 : 11 ∣ n := dvd_trans (by decide : 11 ∣ 163647) h.1
  have h19 : 19 ∣ n := dvd_trans (by decide : 19 ∣ 163647) h.1
  have cases' : s-2*n = 11 ∨ s-2*n = 22 ∨ s-2*n = 33 ∨ s-2*n = 19 := by
    by_cases yes : 11 ∣ s
    · have t := Nat.dvd_sub yes (dvd_mul_of_dvd_right h11 2)
      omega
    by_cases yes' : 19 ∣ s
    · have t := Nat.dvd_sub yes' (dvd_mul_of_dvd_right h19 2)
      omega
    have := gap yes yes'
    omega
  have sub : ({3,11,19,33} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    have ok : ∀ d ∈ ({3,11,19,33} : Finset ℕ), d ∣ 163647 ∧ d < 163647 := by decide +kernel
    exact Nat.mem_properDivisors.mpr ⟨(ok d hd).1.trans h.1, (ok d hd).2.trans_le h.2.1⟩
  rcases cases' with a|a|a|a <;> rw [a]
  · exact ⟨{11},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{3,19},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{33},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩
  · exact ⟨{19},Finset.Subset.trans (by decide +kernel) sub,by decide +kernel⟩

set_option maxHeartbeats 2500000 in
private theorem finish (a b c d e f g i j p q r u v : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hu : u.Prime) (hv : v.Prime)
    (he1 : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (first : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (ru : r+2 ≤ u) (uv : u+2 ≤ v)
    (hn : num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] < LIMIT)
    (ab : 2*num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] < sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) :
    Good (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) ∧ (¬ 11 ∣ sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] → ¬ 19 ∣ sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] → 2*num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]+36 ≤ sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) ∧ 2*(sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] - 2*num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) ≤ num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] := by
  have lop : 31 ≤ p := by
    omega
  have loq : 37 ≤ q := by
    by_contra! h
    have lb : 33 ≤ q := by omega
    interval_cases q <;> revert hq <;> decide
  have lor : 41 ≤ r := by
    by_contra! h
    have lb : 39 ≤ r := by omega
    interval_cases r <;> revert hr <;> decide
  have lou : 43 ≤ u := by
    omega
  have lov : 47 ≤ v := by
    by_contra! h
    have lb : 45 ≤ v := by omega
    interval_cases v <;> revert hv <;> decide
  have top : 2*(sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] - 2*num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) ≤ num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] := by
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by decide) a) 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ p from lop) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 37) (show 37 ≤ q from loq) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 41) (show 41 ≤ r from lor) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 43) (show 43 ≤ u from lou) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 47) (show 47 ≤ v from lov) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  have three : 3 ≤ a := by
    by_contra! h
    have he : Ratio (sigmaPE 3 a) (3^a) 13 9 := by
      interval_cases a
      unfold Ratio
      decide
    have bound := (joinRatio he 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ p from lop) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 37) (show 37 ≤ q from loq) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 41) (show 41 ≤ r from lor) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 43) (show 43 ≤ u from lou) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 47) (show 47 ≤ v from lov) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  have hip : p < 49 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by decide) a) 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 49) (show 49 ≤ p from by omega) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 49) (show 49 ≤ q from by omega) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 49) (show 49 ≤ r from by omega) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 49) (show 49 ≤ u from by omega) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 49) (show 49 ≤ v from by omega) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  have hiq : q < 58 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by decide) a) 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ p from lop) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 58) (show 58 ≤ q from by omega) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 58) (show 58 ≤ r from by omega) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 58) (show 58 ≤ u from by omega) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 58) (show 58 ≤ v from by omega) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  have hir : r < 71 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by decide) a) 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ p from lop) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 37) (show 37 ≤ q from loq) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 71) (show 71 ≤ r from by omega) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 71) (show 71 ≤ u from by omega) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 71) (show 71 ≤ v from by omega) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  have hiu : u < 110 := by
    by_contra! h
    have bound := (joinRatio (singleRatio (by decide : 2 ≤ 3) (show 3 ≤ 3 from by decide) a) 
      (joinRatio (singleRatio (by decide : 2 ≤ 11) (show 11 ≤ 11 from by decide) b) 
      (joinRatio (singleRatio (by decide : 2 ≤ 19) (show 19 ≤ 19 from by decide) c) 
      (joinRatio (singleRatio (by decide : 2 ≤ 29) (show 29 ≤ 29 from by decide) d) 
      (joinRatio (singleRatio (by decide : 2 ≤ 31) (show 31 ≤ p from lop) e) 
      (joinRatio (singleRatio (by decide : 2 ≤ 37) (show 37 ≤ q from loq) f) 
      (joinRatio (singleRatio (by decide : 2 ≤ 41) (show 41 ≤ r from lor) g) 
      (joinRatio (singleRatio (by decide : 2 ≤ 110) (show 110 ≤ u from by omega) i) 
      (joinRatio (singleRatio (by decide : 2 ≤ 110) (show 110 ≤ v from by omega) j) 
      (show Ratio 1 1 1 1 from le_rfl))))))))))
    change Ratio (sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) (num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)]) _ _ at bound
    unfold Ratio at bound
    omega
  refine ⟨?_,?_,top⟩
  · have base := start
    have t0 := liftPow base (by decide : 2 ≤ 3) (by decide : 3 < 120) (a-3)
    have t1 := liftPow t0 (by decide : 2 ≤ 11) (by decide : 11 < 120) (b-1)
    have t2 := liftPow t1 (by decide : 2 ≤ 19) (by decide : 19 < 120) (c-1)
    have t3 := liftPow t2 (by decide : 2 ≤ 29) (by decide : 29 < 120) (d-1)
    have t4 := liftPow t3 (by omega : 2 ≤ p) (by omega : p < 120) e
    have t5 := liftPow t4 (by omega : 2 ≤ q) (by omega : q < 120) f
    have t6 := liftPow t5 (by omega : 2 ≤ r) (by omega : r < 120) g
    have t7 := liftPow t6 (by omega : 2 ≤ u) (by omega : u < 120) i
    let m := 3^a*11^b*19^c*29^d*p^e*q^f*r^g*u^i
    have splitN : num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] = m*v^j := by
      simp only [m,num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
      ring
    have same : m = 163647*3^(a-3)*11^(b-1)*19^(c-1)*29^(d-1)*p^e*q^f*r^g*u^i := by
      unfold m
      rw [show 3^a = 3^3*3^(a-3) by rw [← pow_add,Nat.add_sub_of_le three],
          show 11^b = 11^1*11^(b-1) by rw [← pow_add,Nat.add_sub_of_le hb],
          show 19^c = 19^1*19^(c-1) by rw [← pow_add,Nat.add_sub_of_le hc],
          show 29^d = 29^1*29^(d-1) by rw [← pow_add,Nat.add_sub_of_le hd]]
      ring
    have gm : Good m := same.symm ▸ t7
    have big : 330920581167 ≤ m := by
      have a3 := Nat.pow_le_pow_right (by decide : 0 < 3) three
      have b1 : 11 ≤ 11^b := Nat.le_self_pow (by omega) _
      have c1 : 19 ≤ 19^c := Nat.le_self_pow (by omega) _
      have d1 : 29 ≤ 29^d := Nat.le_self_pow (by omega) _
      have e1 : 31 ≤ p^e := lop.trans (Nat.le_self_pow (by omega) _)
      have f1 : 37 ≤ q^f := loq.trans (Nat.le_self_pow (by omega) _)
      have g1 : 41 ≤ r^g := lor.trans (Nat.le_self_pow (by omega) _)
      have i1 : 43 ≤ u^i := lou.trans (Nat.le_self_pow (by omega) _)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a3 b1) c1) d1) e1) f1) g1) i1
    have nd : ¬ v ∣ m := by
      have ex : ∀ w k : ℕ, 0 < w → w < v → ¬ v ∣ w^k := by
        intro w k pos lt h
        exact (not_le.mpr lt) (Nat.le_of_dvd pos (hv.dvd_of_dvd_pow h))
      unfold m
      simp only [hv.dvd_mul]
      intro bad
      rcases bad with ((((((z|z)|z)|z)|z)|z)|z)|z <;> exact ex _ _ (by omega) (by omega) z
    rw [splitN] at hn ⊢
    exact lastLift gm big lov nd j hj hn
  · have ok0 := sweep_ok
    have ok1 := List.all_eq_true.mp ok0 p (memOptions lop hip hp)
    have ok2 := List.all_eq_true.mp ok1 q (memOptions loq hiq hq)
    have ok3 := List.all_eq_true.mp ok2 r (memOptions lor hir hr)
    have ok4 := List.all_eq_true.mp ok3 u (memOptions lou hiu hu)
    rw [checkFour, if_pos (by omega)] at ok4
    have leg : legal [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i)] := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
    have numEq : num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] = 1*(num [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i)]*v^j) := by
      simp only [num,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,mul_assoc]
    have sigEq : sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] = 1*(sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i)]*sigmaPE v j) := by
      simp only [sig,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,mul_assoc]
    rw [numEq] at hn ab ⊢
    rw [sigEq] at ab ⊢
    intro h11 h19
    exact checkExps_ok (by omega : 2 ≤ u+2) uv hj [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i)] leg 1 1 (by decide) hn ab h11 h19 ok4

private theorem close29 :
    Closes [(3,2,false),(11,1,false),(19,1,false),(29,1,false)] 31 5 (10^21) := by
  intro xs ys ⟨hx0,hy,len⟩ ⟨prime,pair⟩ n hn weird _
  rcases List.forall₂_cons_left_iff.mp hx0 with ⟨⟨xa,a⟩,xs1,itema,hx1,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx1 with ⟨⟨xb,b⟩,xs2,itemb,hx2,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx2 with ⟨⟨xc,c⟩,xs3,itemc,hx3,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hx3 with ⟨⟨xd,d⟩,xs4,itemd,hx4,rfl⟩
  rcases List.forall₂_nil_left_iff.mp hx4 with rfl
  rcases itema with ⟨_,rfl,ha,_⟩
  rcases itemb with ⟨_,rfl,hb,_⟩
  rcases itemc with ⟨_,rfl,hc,_⟩
  rcases itemd with ⟨_,rfl,hd,_⟩
  rcases ys with _ | ⟨⟨p,e⟩, _ | ⟨⟨q,f⟩, _ | ⟨⟨r,g⟩, _ | ⟨⟨u,i⟩, _ | ⟨⟨v,j⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at len
  simp only [List.foldr] at hy
  obtain ⟨fp,_,hp,_,he,pq,_,hq,_,hf,qr,_,hr,_,hg,ru,_,hu,_,hi,uv,_,hv,_,hj,_⟩ := hy
  have hpos : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    have hA : n < ∑ d ∈ n.properDivisors, d := weird.1
    simp [h0] at hA
  have hsig : ∑ d ∈ n.divisors, d = sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] := sum_divisors_eq_prod_sigmaPE _ prime pair
  have hs : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hpos.ne',Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have abund : 2*n < ∑ d ∈ n.divisors, d := by
    have ha' : n < ∑ d ∈ n.properDivisors, d := weird.1
    omega
  have ab := abund
  rw [hsig] at ab
  obtain ⟨cov,gap,upper⟩ := finish a b c d e f g i j p q r u v ha hb hc hd hp hq hr hu hv
    he hf hg hi hj fp pq qr ru uv hn ab
  change Good n at cov
  change 2*(sig [(3,a),(11,b),(19,c),(29,d),(p,e),(q,f),(r,g),(u,i),(v,j)] - 2*n) ≤ n at upper
  obtain ⟨T,ht,eq⟩ := coverAll cov ab upper gap
  apply weird.2 (pseudoperfect_of_complement hpos abund ht ?_)
  rw [hsig]
  exact eq

end Link29

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro _
  exact Link29.close29
